# ABOUTME: Phase 4 Live Legislative CI runner for the Romanian Fiscal Code Lean 4 verification pipeline.
# ABOUTME: Supports local provenance/proof verification (--verify-local), live Portal diffing (--check-live), and in-memory OUG dry-run simulation (--simulate-oug).

from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import unicodedata
import xml.etree.ElementTree as ET
import urllib.error
import urllib.request
from fractions import Fraction
from html.parser import HTMLParser
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
RAW_HTML = ROOT / "data/raw/legislatie_just_ro_171282.html"
MANIFEST_JSONL = ROOT / "provenance/manifest.jsonl"
AMENDMENT_EVENTS_JSONL = ROOT / "data/processed/amendment_events.jsonl"
OFFICIAL_JSON = ROOT / "data/processed/fiscal_code_official.json"
CPF_JSON = ROOT / "data/processed/cpf_207_2015.json"
CPF_RAW_HTML = ROOT / "data/raw/legea_207_2015_cpf.html"
NORME_JSON = ROOT / "data/processed/hg_1_2016_norme.json"
NORME_RAW_HTML = ROOT / "data/raw/hg_1_2016_norme.html"
EU_VAT_JSON = ROOT / "data/processed/eu_vat_directive_2006_112.json"
EU_VAT_RAW_XHTML = ROOT / "data/raw/eu_vat_directive_02006L0112_20250414.xhtml"
ANAF_EXAMPLES_JSON = ROOT / "data/processed/anaf_d212_examples.json"
ANAF_GUIDE_PDF = ROOT / "data/raw/oracles/anaf_du_2026_exemple.pdf"
HISTORICAL_2025_JSON = ROOT / "data/processed/historical_2025_regimes.json"
TRIAGED_JSON = ROOT / "data/processed/l1_triaged_refs.json"
BATCH_A_RAW_DIR = ROOT / "data/raw/batch_a"
BATCH_A_ACTS_JSON = ROOT / "data/processed/batch_a_acts.json"
FX_OFFICIAL_FEEDS_JSON = ROOT / "data/processed/fx_official_feeds.json"
BATCH_B_RAW_DIR = ROOT / "data/raw/batch_b"
BATCH_B_ACTS_JSON = ROOT / "data/processed/batch_b_acts.json"
BATCH_B_TITLE8_JSON = ROOT / "data/processed/batch_b_title8.json"
BATCH_C_RAW_DIR = ROOT / "data/raw/batch_c"
BATCH_C_ACTS_JSON = ROOT / "data/processed/batch_c_acts.json"
BATCH_C_LAWS_JSON = ROOT / "data/processed/batch_c_laws.json"
BATCH_C_DTT_JSON = ROOT / "data/processed/batch_c_dtt.json"
BATCH_D_RAW_DIR = ROOT / "data/raw/batch_d"
BATCH_D_ACTS_JSON = ROOT / "data/processed/batch_d_acts.json"
BATCH_D_LAWS_JSON = ROOT / "data/processed/batch_d_laws.json"
LEAN_DIR = ROOT / "lean"
BATCH_A_PROVENANCE_LEAN = LEAN_DIR / "RoFiscal/Corpus/BatchAProvenance.lean"
BATCH_B_PROVENANCE_LEAN = LEAN_DIR / "RoFiscal/Corpus/BatchBProvenance.lean"
BATCH_C_PROVENANCE_LEAN = LEAN_DIR / "RoFiscal/Corpus/BatchCProvenance.lean"
BATCH_D_PROVENANCE_LEAN = LEAN_DIR / "RoFiscal/Corpus/BatchDProvenance.lean"
CPF_BRIDGE_LEAN = LEAN_DIR / "RoFiscal/Procedure/CpfBridge.lean"
NORME_BRIDGE_LEAN = LEAN_DIR / "RoFiscal/Examples/MethodologicalNormsBridge.lean"
VAT_BRIDGE_LEAN = LEAN_DIR / "RoFiscal/OtherActs/VatDirectiveBridge.lean"
ANAF_ORACLE_LEAN = LEAN_DIR / "RoFiscal/Examples/Anaf.lean"
HG111_ORACLE_LEAN = LEAN_DIR / "RoFiscal/Examples/Hg111Examples.lean"
CHECKS_LEAN = LEAN_DIR / "RoFiscal/Checks.lean"
L3_ORACLE_PIN_FILES = [
    ANAF_ORACLE_LEAN,
    CPF_BRIDGE_LEAN,
    NORME_BRIDGE_LEAN,
    VAT_BRIDGE_LEAN,
]
DEFAULT_SIM_OUT = ROOT / "reports/oug_ci_simulation.json"
PORTAL_URL = "https://legislatie.just.ro/Public/DetaliiDocument/171282"

BNR_EUR_2025_12_31 = Fraction(50985, 10000)  # 5.0985 RON/EUR
MW_2026_LEI = 4050
EXPECTED_ROOT_ACTIVE_CITE_KEYS = 3009
REPEALED_SENTINEL_ART_NUM = 2700

LEAN_IMPORT_RE = re.compile(r"^\s*import\s+(RoFiscal(?:\.[A-Za-z0-9_']+)+)\b", re.MULTILINE)
CITE_LIST_DEF_RE = re.compile(
    r"\bdef\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*List\s+(?:RoFiscal\.Corpus\.)?Cite\s*:=\s*\["
)
CITE_STRUCT_RE = re.compile(
    r"\{\s*art\s*:=\s*(\d+)\s*,\s*para\s*:=\s*(\d+)\s*,\s*textSha\s*:=\s*(0[xX][0-9a-fA-F]+|\d+)\s*\}"
)
ANAF_HIST_PIN_RE = re.compile(
    r"\{\s*art\s*:=\s*(\d+)\s*.*?shaOfficial2026_12_10\s*:=\s*(0[xX][0-9a-fA-F]+|\d+)\s*\}",
    re.DOTALL,
)


def normalize_v1(text: str) -> str:
    """Canonical normalization matching scripts/process_fiscal_code.py (normalize_v1)."""
    s = unicodedata.normalize("NFC", text)
    s = s.replace("\u015f", "\u0219").replace("\u015e", "\u0218")
    s = s.replace("\u0163", "\u021b").replace("\u0162", "\u021a")
    s = s.replace("\xa0", " ")
    return re.sub(r"\s+", " ", s).strip()


def sha256_normalize_v1(text: str) -> str:
    return hashlib.sha256(normalize_v1(text).encode("utf-8")).hexdigest()


def desig_str_to_num(desig: str) -> int:
    """Convert article/paragraph designation like '18^1' or '97' into base * 100 + sup."""
    s = desig.strip()
    if not s:
        return 0
    if "^" in s:
        base_s, sup_s = s.split("^", 1)
        return int(base_s) * 100 + int(sup_s)
    return int(s) * 100


def desig_num_to_str(num: int) -> str:
    if num == 0:
        return ""
    base, sup = divmod(num, 100)
    return f"{base}^{sup}" if sup else str(base)


def run_env() -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:/opt/homebrew/bin:{env.get('PATH', '')}"
    return env


S_ALN_BDY_RE = re.compile(
    r'<span[^>]*class="[^"]*\bS_ALN_BDY\b[^"]*"[^>]*>(.*)</span>\s*</span>\s*$',
    re.DOTALL,
)


def extract_paragraph_body_text(raw_slice_bytes: bytes) -> str:
    """Extract stripped normalized body text from a raw HTML paragraph byte slice."""
    sl = raw_slice_bytes.decode("utf-8", errors="replace")
    m = S_ALN_BDY_RE.search(sl)
    body_html = m.group(1) if m else sl
    body_html = re.sub(r"<sup>\s*([^<]+?)\s*</sup>", r"^\1", body_html)
    body_txt = re.sub(r"<[^>]+>", " ", body_html)
    body_txt = re.sub(r"\s+", " ", body_txt).strip()
    return re.sub(r"^\(\d+(?:\^\d+)?\)\s*", "", body_txt)


def check_manifest_spans() -> dict[str, Any]:
    """Verify every byte-span SHA-256 and legal-status consistency in provenance/manifest.jsonl against raw HTML bytes."""
    if not RAW_HTML.exists():
        raise RuntimeError(f"Missing raw HTML snapshot: {RAW_HTML}")
    if not MANIFEST_JSONL.exists():
        raise RuntimeError(f"Missing provenance manifest: {MANIFEST_JSONL}")

    raw_bytes = RAW_HTML.read_bytes()
    actual_raw_sha = hashlib.sha256(raw_bytes).hexdigest()

    total_records = 0
    articles = 0
    paragraphs = 0
    raw_sha_mismatches = 0
    span_sha_mismatches: list[dict[str, Any]] = []
    out_of_bounds: list[dict[str, Any]] = []
    legal_status_mismatches: list[dict[str, Any]] = []
    eliminated_paragraphs_checked = 0
    repealed_paragraphs_checked = 0

    repealed_articles: set[str] = set()
    manifest_lines = [
        (lineno, json.loads(line.strip()))
        for lineno, line in enumerate(MANIFEST_JSONL.read_text(encoding="utf-8").splitlines(), 1)
        if line.strip()
    ]
    for _lineno, rec in manifest_lines:
        if rec.get("kind") == "article" and rec.get("repealed") is True:
            repealed_articles.add(str(rec.get("art") or ""))

    for lineno, rec in manifest_lines:
        total_records += 1
        kind = rec.get("kind")
        if kind == "article":
            articles += 1
        elif kind == "paragraph":
            paragraphs += 1

        if str(rec.get("raw_html_sha256", "")).lower() != actual_raw_sha:
            raw_sha_mismatches += 1

        b_start = int(rec["byte_start"])
        b_end = int(rec["byte_end"])
        if b_start < 0 or b_end > len(raw_bytes) or b_start >= b_end:
            out_of_bounds.append({"line": lineno, "art": rec.get("art"), "para": rec.get("para")})
            continue

        slice_bytes = raw_bytes[b_start:b_end]
        actual_span_sha = hashlib.sha256(slice_bytes).hexdigest()
        expected_span_sha = str(rec.get("span_sha256", "")).lower()
        if actual_span_sha != expected_span_sha:
            span_sha_mismatches.append(
                {
                    "line": lineno,
                    "kind": kind,
                    "art": rec.get("art"),
                    "para": rec.get("para"),
                    "expected": expected_span_sha,
                    "actual": actual_span_sha,
                }
            )

        # Verify internal legal-status / operative flag consistency
        legal_status = rec.get("legal_status")
        operative = rec.get("operative")
        repealed_flag = rec.get("repealed")
        eliminated_flag = rec.get("eliminated")
        if (
            legal_status not in ("active", "repealed", "eliminated")
            or operative is not (legal_status == "active")
            or repealed_flag is not (legal_status == "repealed")
            or eliminated_flag is not (legal_status == "eliminated")
        ):
            legal_status_mismatches.append(
                {
                    "line": lineno,
                    "kind": kind,
                    "art": rec.get("art"),
                    "para": rec.get("para"),
                    "dom_id": rec.get("dom_id"),
                    "reason": "inconsistent_status_flags",
                    "legal_status": legal_status,
                    "operative": operative,
                    "repealed": repealed_flag,
                    "eliminated": eliminated_flag,
                }
            )

        # Verify paragraph legal_status bidirectionally against raw HTML byte slice text
        if kind == "paragraph":
            body_txt = extract_paragraph_body_text(slice_bytes)
            if body_txt.startswith("Eliminat prin abrogarea"):
                eliminated_paragraphs_checked += 1
                if legal_status != "eliminated" or operative is not False or eliminated_flag is not True:
                    legal_status_mismatches.append(
                        {
                            "line": lineno,
                            "kind": kind,
                            "art": rec.get("art"),
                            "para": rec.get("para"),
                            "dom_id": rec.get("dom_id"),
                            "reason": "eliminated_text_status_mismatch",
                            "expected_legal_status": "eliminated",
                            "expected_operative": False,
                            "actual_legal_status": legal_status,
                            "actual_operative": operative,
                            "text_prefix": body_txt[:80],
                        }
                    )
            elif body_txt.startswith("Abrogat"):
                repealed_paragraphs_checked += 1
                if legal_status != "repealed" or operative is not False or repealed_flag is not True:
                    legal_status_mismatches.append(
                        {
                            "line": lineno,
                            "kind": kind,
                            "art": rec.get("art"),
                            "para": rec.get("para"),
                            "dom_id": rec.get("dom_id"),
                            "reason": "repealed_text_status_mismatch",
                            "expected_legal_status": "repealed",
                            "expected_operative": False,
                            "actual_legal_status": legal_status,
                            "actual_operative": operative,
                            "text_prefix": body_txt[:80],
                        }
                    )
            else:
                if legal_status == "eliminated":
                    legal_status_mismatches.append(
                        {
                            "line": lineno,
                            "kind": kind,
                            "art": rec.get("art"),
                            "para": rec.get("para"),
                            "dom_id": rec.get("dom_id"),
                            "reason": "eliminated_status_without_eliminated_text",
                            "text_prefix": body_txt[:80],
                        }
                    )
                elif legal_status == "repealed" and str(rec.get("art") or "") not in repealed_articles:
                    legal_status_mismatches.append(
                        {
                            "line": lineno,
                            "kind": kind,
                            "art": rec.get("art"),
                            "para": rec.get("para"),
                            "dom_id": rec.get("dom_id"),
                            "reason": "repealed_status_without_abrogat_text",
                            "text_prefix": body_txt[:80],
                        }
                    )

    passed = (
        raw_sha_mismatches == 0
        and len(span_sha_mismatches) == 0
        and len(out_of_bounds) == 0
        and len(legal_status_mismatches) == 0
        and eliminated_paragraphs_checked >= 1
    )
    return {
        "passed": passed,
        "raw_html_path": str(RAW_HTML),
        "raw_html_size_bytes": len(raw_bytes),
        "raw_html_sha256": actual_raw_sha,
        "total_manifest_records": total_records,
        "articles": articles,
        "paragraphs": paragraphs,
        "raw_sha_mismatches": raw_sha_mismatches,
        "span_sha_mismatches_count": len(span_sha_mismatches),
        "span_sha_mismatches_sample": span_sha_mismatches[:10],
        "out_of_bounds_count": len(out_of_bounds),
        "eliminated_paragraphs_checked": eliminated_paragraphs_checked,
        "repealed_paragraphs_checked": repealed_paragraphs_checked,
        "legal_status_mismatches_count": len(legal_status_mismatches),
        "legal_status_mismatches_sample": legal_status_mismatches[:10],
    }


HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
BNR_YEAR_END_FEED_RE = re.compile(r"^bnr_\d{4}_annual_eur_xml$")
LEAN_IDENT_ASSIGN_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*:=")
LEAN_NAT_LITERAL_RE = re.compile(r"^(?:0[xX][0-9a-fA-F]+|[0-9]+)$")
LEAN_YMD_RE = re.compile(r"^ymd\s+(\d+)\s+(\d+)\s+(\d+)$")


def _strip_lean_comments(src: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments while preserving string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    in_str = False
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch == "-" and nxt == "-":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _extract_lean_def_list_body(clean_src: str, def_name: str) -> tuple[str | None, str | None]:
    """Extract the inner text of `def <def_name> : List <Type> := [ ... ]` with balanced bracket matching."""
    pat = re.compile(rf"\bdef\s+{re.escape(def_name)}\b(?:\s*:\s*[A-Za-z0-9_.\s()]+?)?\s*:=\s*\[")
    matches = list(pat.finditer(clean_src))
    if len(matches) == 0:
        return None, f"missing_def_{def_name}"
    if len(matches) > 1:
        return None, f"duplicate_def_{def_name}"

    start_idx = matches[0].end()
    depth = 1
    in_str = False
    i = start_idx
    n = len(clean_src)
    while i < n:
        ch = clean_src[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
        elif ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return clean_src[start_idx:i], None
        i += 1
    return None, f"unclosed_list_in_def_{def_name}"


def _split_lean_record_blocks(
    list_body: str, def_name: str, scope: str = "batch_a_provenance_lean"
) -> tuple[list[str], list[dict[str, Any]]]:
    """Split a Lean list literal body into its top-level `{ ... }` record blocks."""
    blocks: list[str] = []
    parse_errors: list[dict[str, Any]] = []
    i = 0
    n = len(list_body)
    in_str = False
    depth = 0
    block_start = -1
    stray_chars: list[str] = []

    while i < n:
        ch = list_body[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            if depth == 0:
                stray_chars.append(ch)
            in_str = True
            i += 1
            continue
        if ch == "{":
            if depth == 0:
                if stray_chars:
                    parse_errors.append(
                        {
                            "scope": scope,
                            "def_name": def_name,
                            "reason": "unexpected_tokens_outside_record",
                            "tokens": "".join(stray_chars).strip(),
                        }
                    )
                    stray_chars = []
                block_start = i + 1
            depth += 1
            i += 1
            continue
        if ch == "}":
            if depth == 0:
                parse_errors.append(
                    {
                        "scope": scope,
                        "def_name": def_name,
                        "reason": "unmatched_closing_brace",
                    }
                )
            else:
                depth -= 1
                if depth == 0:
                    blocks.append(list_body[block_start:i])
                    block_start = -1
            i += 1
            continue
        if depth == 0 and ch not in " \t\r\n,":
            stray_chars.append(ch)
        i += 1

    if in_str or depth != 0:
        parse_errors.append(
            {
                "scope": scope,
                "def_name": def_name,
                "reason": "unclosed_record_or_string",
            }
        )
    if stray_chars:
        parse_errors.append(
            {
                "scope": scope,
                "def_name": def_name,
                "reason": "unexpected_trailing_tokens_outside_record",
                "tokens": "".join(stray_chars).strip(),
            }
        )
    return blocks, parse_errors


def _parse_lean_record_fields(
    block: str, def_name: str, rec_idx: int, scope: str = "batch_a_provenance_lean"
) -> tuple[dict[str, str], list[dict[str, Any]]]:
    """Parse `field := expr` bindings from a single Lean `{ ... }` structure literal."""
    parse_errors: list[dict[str, Any]] = []
    # Find all top-level `field :=` positions outside string literals and nested delimiters.
    spans: list[tuple[str, int, int]] = []
    i = 0
    n = len(block)
    in_str = False
    nest = 0
    while i < n:
        ch = block[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{":
            nest += 1
            i += 1
            continue
        if ch in ")]}":
            nest = max(0, nest - 1)
            i += 1
            continue
        if nest == 0 and (ch.isalpha() or ch == "_"):
            m = LEAN_IDENT_ASSIGN_RE.match(block, i)
            if m and (i == 0 or not (block[i - 1].isalnum() or block[i - 1] in "_'")):
                spans.append((m.group(1), m.start(), m.end()))
                i = m.end()
                continue
        i += 1

    fields: dict[str, str] = {}
    if not spans:
        parse_errors.append(
            {
                "scope": scope,
                "def_name": def_name,
                "record_index": rec_idx,
                "reason": "empty_or_unparseable_record",
            }
        )
        return fields, parse_errors

    leading = block[: spans[0][1]].strip(" \t\r\n,")
    if leading:
        parse_errors.append(
            {
                "scope": scope,
                "def_name": def_name,
                "record_index": rec_idx,
                "reason": "unexpected_leading_text_in_record",
                "text": leading,
            }
        )

    for idx, (fname, _start, val_start) in enumerate(spans):
        val_end = spans[idx + 1][1] if idx + 1 < len(spans) else n
        val_expr = block[val_start:val_end].strip()
        if val_expr.endswith(","):
            val_expr = val_expr[:-1].strip()
        if fname in fields:
            parse_errors.append(
                {
                    "scope": scope,
                    "def_name": def_name,
                    "record_index": rec_idx,
                    "field": fname,
                    "reason": "duplicate_field_in_record",
                }
            )
            continue
        fields[fname] = val_expr
    return fields, parse_errors


def _parse_lean_string_literal(expr: str) -> str | None:
    """Parse a strict single Lean string literal `\"...\"`."""
    s = expr.strip()
    if len(s) < 2 or not (s.startswith('"') and s.endswith('"')):
        return None
    out: list[str] = []
    i = 1
    end = len(s) - 1
    while i < end:
        ch = s[i]
        if ch == '"':
            return None
        if ch == "\\":
            if i + 1 >= end:
                return None
            esc = s[i + 1]
            if esc == "n":
                out.append("\n")
            elif esc == "t":
                out.append("\t")
            elif esc == "r":
                out.append("\r")
            elif esc in ('"', "\\"):
                out.append(esc)
            else:
                out.append(esc)
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _parse_lean_nat_literal(expr: str) -> int | None:
    """Parse a strict Lean Nat literal (`0x...` hex or decimal digits)."""
    s = expr.strip()
    if not LEAN_NAT_LITERAL_RE.match(s):
        return None
    return int(s, 16) if s.lower().startswith("0x") else int(s, 10)


def _parse_lean_ymd_literal(expr: str) -> tuple[int, int, int] | None:
    """Parse `ymd YYYY M D` into `(year, month, day)`."""
    m = LEAN_YMD_RE.match(expr.strip())
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def _iso_date_to_ymd(iso_date: Any) -> tuple[int, int, int] | None:
    if not isinstance(iso_date, str):
        return None
    m = re.fullmatch(r"(\d{4})-(\d{2})-(\d{2})", iso_date.strip())
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def _resolve_batch_a_raw_path(path_str: str) -> Path:
    """Resolve a Batch A raw_path against ROOT, re-anchoring canonical checkout suffixes (`data/raw/batch_a/...`) on relocated checkouts."""
    p = Path(path_str)
    if not p.is_absolute():
        return (ROOT / p).resolve()
    resolved = p.resolve()
    raw_dir_resolved = BATCH_A_RAW_DIR.resolve()
    if resolved.is_relative_to(raw_dir_resolved):
        return resolved
    posix = p.as_posix()
    marker = "/data/raw/batch_a/"
    if marker in posix:
        rel_suffix = posix.split(marker, 1)[1]
        if rel_suffix and ".." not in Path(rel_suffix).parts:
            return (BATCH_A_RAW_DIR / rel_suffix).resolve()
    return resolved


def _to_repo_rel_posix(path_str: str) -> str | None:
    """Normalize a local path string to a POSIX path relative to ROOT."""
    if not path_str:
        return None
    resolved = _resolve_batch_a_raw_path(path_str)
    root_resolved = ROOT.resolve()
    if not resolved.is_relative_to(root_resolved):
        return None
    return resolved.relative_to(root_resolved).as_posix()


def parse_batch_a_provenance_lean(
    src: str,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    """Structurally parse `batchAActPins` and `fxOfficialFeedPins` from `RoFiscal/BatchA/Provenance.lean`."""
    clean = _strip_lean_comments(src)
    parse_errors: list[dict[str, Any]] = []
    act_records: list[dict[str, Any]] = []
    fx_records: list[dict[str, Any]] = []

    acts_body, acts_err = _extract_lean_def_list_body(clean, "batchAActPins")
    if acts_err is not None or acts_body is None:
        parse_errors.append(
            {"scope": "batch_a_provenance_lean", "def_name": "batchAActPins", "reason": acts_err or "missing_body"}
        )
    else:
        act_blocks, block_errs = _split_lean_record_blocks(acts_body, "batchAActPins")
        parse_errors.extend(block_errs)
        for idx, block in enumerate(act_blocks):
            raw_fields, field_errs = _parse_lean_record_fields(block, "batchAActPins", idx)
            parse_errors.extend(field_errs)
            required_str_fields = ("actId", "relRawPath", "rawSha256Hex", "keyExtractSha256Hex")
            required_nat_fields = ("rawSha256", "keyExtractSha256")
            parsed_rec: dict[str, Any] = {"_record_index": idx}
            rec_ok = True
            for fname in required_str_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": "batch_a_provenance_lean",
                            "def_name": "batchAActPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    sval = _parse_lean_string_literal(raw_fields[fname])
                    if sval is None:
                        parse_errors.append(
                            {
                                "scope": "batch_a_provenance_lean",
                                "def_name": "batchAActPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_string_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = sval
            for fname in required_nat_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": "batch_a_provenance_lean",
                            "def_name": "batchAActPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    nval = _parse_lean_nat_literal(raw_fields[fname])
                    if nval is None:
                        parse_errors.append(
                            {
                                "scope": "batch_a_provenance_lean",
                                "def_name": "batchAActPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_nat_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = nval
            if rec_ok:
                act_records.append(parsed_rec)

    fx_body, fx_err = _extract_lean_def_list_body(clean, "fxOfficialFeedPins")
    if fx_err is not None or fx_body is None:
        parse_errors.append(
            {"scope": "batch_a_provenance_lean", "def_name": "fxOfficialFeedPins", "reason": fx_err or "missing_body"}
        )
    else:
        fx_blocks, block_errs = _split_lean_record_blocks(fx_body, "fxOfficialFeedPins")
        parse_errors.extend(block_errs)
        for idx, block in enumerate(fx_blocks):
            raw_fields, field_errs = _parse_lean_record_fields(block, "fxOfficialFeedPins", idx)
            parse_errors.extend(field_errs)
            required_str_fields = ("feedId", "relRawPath", "rawSha256Hex", "textSha256Hex")
            required_nat_fields = ("rawSha256", "textSha256", "rateRon4")
            parsed_rec = {"_record_index": idx}
            rec_ok = True
            for fname in required_str_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": "batch_a_provenance_lean",
                            "def_name": "fxOfficialFeedPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    sval = _parse_lean_string_literal(raw_fields[fname])
                    if sval is None:
                        parse_errors.append(
                            {
                                "scope": "batch_a_provenance_lean",
                                "def_name": "fxOfficialFeedPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_string_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = sval
            for fname in required_nat_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": "batch_a_provenance_lean",
                            "def_name": "fxOfficialFeedPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    nval = _parse_lean_nat_literal(raw_fields[fname])
                    if nval is None:
                        parse_errors.append(
                            {
                                "scope": "batch_a_provenance_lean",
                                "def_name": "fxOfficialFeedPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_nat_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = nval
            if "rateDay" not in raw_fields:
                parse_errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "def_name": "fxOfficialFeedPins",
                        "record_index": idx,
                        "field": "rateDay",
                        "reason": "missing_required_field",
                    }
                )
                rec_ok = False
            else:
                ymd_val = _parse_lean_ymd_literal(raw_fields["rateDay"])
                if ymd_val is None:
                    parse_errors.append(
                        {
                            "scope": "batch_a_provenance_lean",
                            "def_name": "fxOfficialFeedPins",
                            "record_index": idx,
                            "field": "rateDay",
                            "reason": "invalid_ymd_literal",
                            "raw_expr": raw_fields["rateDay"],
                        }
                    )
                    rec_ok = False
                else:
                    parsed_rec["rateDay"] = ymd_val
            if rec_ok:
                fx_records.append(parsed_rec)

    return act_records, fx_records, parse_errors


def _bnr_year_end_eur_rate(source: Any) -> dict[str, Any] | None:
    """The last business day and its euro rate in a stored BNR annual XML, in the fields of a feed record."""
    if not isinstance(source, dict) or not source.get("raw_path"):
        return None
    raw = _resolve_batch_a_raw_path(source["raw_path"])
    if not raw.is_file():
        return None
    ns = {"b": "http://www.bnr.ro/xsd"}
    cubes = ET.fromstring(raw.read_bytes()).findall(".//b:Body/b:Cube", ns)
    if not cubes:
        return None
    rate = next((r.text.strip() for r in cubes[-1].findall("b:Rate", ns) if r.attrib.get("currency") == "EUR" and r.text), "")
    if not rate:
        return None
    return {"last_business_day": cubes[-1].attrib.get("date"), "rate_str": rate, "ron4": int(Fraction(rate) * 10000)}


def check_batch_a_provenance(provenance_lean_path: Path | None = None) -> dict[str, Any]:
    """Verify Batch A acts (14), official FX feeds (two ECB, one BNR per stored year end), raw/extract SHA-256 digests, verified rates, and structural Lean pins."""
    prov_path = provenance_lean_path if provenance_lean_path is not None else BATCH_A_PROVENANCE_LEAN
    errors: list[dict[str, Any]] = []
    raw_dir_resolved = BATCH_A_RAW_DIR.resolve()
    expected_lean_digests: list[dict[str, str]] = []
    expected_acts_by_id: dict[str, dict[str, Any]] = {}
    expected_fx_by_id: dict[str, dict[str, Any]] = {}

    # 1. Verify data/processed/batch_a_acts.json (14 acts)
    acts_checked = 0
    acts_raw_ok = 0
    acts_extract_ok = 0
    if not BATCH_A_ACTS_JSON.is_file():
        errors.append({"scope": "batch_a_acts", "reason": "missing_file", "path": str(BATCH_A_ACTS_JSON)})
    else:
        try:
            acts_doc = json.loads(BATCH_A_ACTS_JSON.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_a_acts", "reason": "invalid_json", "error": str(exc)})
            acts_doc = {}

        acts_list = acts_doc.get("acts")
        declared_count = acts_doc.get("act_count")
        if not isinstance(acts_list, list):
            errors.append({"scope": "batch_a_acts", "reason": "missing_acts_list"})
            acts_list = []
        elif len(acts_list) != 14 or declared_count != 14:
            errors.append(
                {
                    "scope": "batch_a_acts",
                    "reason": "act_count_mismatch",
                    "expected": 14,
                    "actual_len": len(acts_list),
                    "declared_act_count": declared_count,
                }
            )

        for idx, act in enumerate(acts_list):
            if not isinstance(act, dict):
                errors.append({"scope": "batch_a_acts", "index": idx, "reason": "invalid_act_entry"})
                continue
            act_id = str(act.get("act_id") or f"act_{idx}")
            acts_checked += 1
            if act_id in expected_acts_by_id:
                errors.append({"scope": "batch_a_acts", "act_id": act_id, "reason": "duplicate_act_id_in_json"})

            src = act.get("source") if isinstance(act.get("source"), dict) else {}
            raw_path_str = src.get("raw_path") or act.get("raw_file") or act.get("local_path") or ""
            expected_raw_sha = str(src.get("raw_sha256") or act.get("raw_sha256") or "").lower()
            rel_raw_path = _to_repo_rel_posix(raw_path_str)

            if not raw_path_str:
                errors.append({"scope": "batch_a_acts", "act_id": act_id, "reason": "missing_raw_path"})
            else:
                raw_resolved = _resolve_batch_a_raw_path(raw_path_str)
                if not raw_resolved.is_relative_to(raw_dir_resolved):
                    errors.append(
                        {
                            "scope": "batch_a_acts",
                            "act_id": act_id,
                            "reason": "raw_path_outside_batch_a_dir",
                            "path": str(raw_path_str),
                        }
                    )
                elif not raw_resolved.is_file():
                    errors.append(
                        {
                            "scope": "batch_a_acts",
                            "act_id": act_id,
                            "reason": "missing_raw_file",
                            "path": str(raw_resolved),
                        }
                    )
                else:
                    actual_raw_sha = hashlib.sha256(raw_resolved.read_bytes()).hexdigest()
                    if not HEX64_RE.match(expected_raw_sha) or actual_raw_sha != expected_raw_sha:
                        errors.append(
                            {
                                "scope": "batch_a_acts",
                                "act_id": act_id,
                                "reason": "raw_sha256_mismatch",
                                "expected": expected_raw_sha,
                                "actual": actual_raw_sha,
                            }
                        )
                    else:
                        acts_raw_ok += 1

            if HEX64_RE.match(expected_raw_sha):
                expected_lean_digests.append(
                    {"kind": "act_raw_sha256", "id": act_id, "sha256": expected_raw_sha}
                )
            else:
                errors.append({"scope": "batch_a_acts", "act_id": act_id, "reason": "invalid_raw_sha256_format"})

            # Verify normalize_v1 SHA-256 on key_extracts / key_extract
            expected_key_sha = str(act.get("key_extract_sha256") or "").lower()
            key_extracts = act.get("key_extracts")
            key_extract_single = act.get("key_extract")
            act_extract_valid = False

            if isinstance(key_extracts, dict) and len(key_extracts) > 0:
                per_extract_ok = True
                norm_parts: list[str] = []
                for ek, ev in key_extracts.items():
                    if not isinstance(ev, dict) or not isinstance(ev.get("text"), str):
                        errors.append(
                            {
                                "scope": "batch_a_acts",
                                "act_id": act_id,
                                "extract_key": ek,
                                "reason": "malformed_key_extract_entry",
                            }
                        )
                        per_extract_ok = False
                        continue
                    norm_txt = normalize_v1(ev["text"])
                    norm_parts.append(norm_txt)
                    actual_part_sha = hashlib.sha256(norm_txt.encode("utf-8")).hexdigest()
                    expected_part_sha = str(ev.get("text_sha256") or "").lower()
                    if expected_part_sha and actual_part_sha != expected_part_sha:
                        errors.append(
                            {
                                "scope": "batch_a_acts",
                                "act_id": act_id,
                                "extract_key": ek,
                                "reason": "extract_text_sha256_mismatch",
                                "expected": expected_part_sha,
                                "actual": actual_part_sha,
                            }
                        )
                        per_extract_ok = False

                combined_extract = normalize_v1("\n\n".join(norm_parts))
                actual_key_sha = hashlib.sha256(combined_extract.encode("utf-8")).hexdigest()
                if not HEX64_RE.match(expected_key_sha) or actual_key_sha != expected_key_sha:
                    errors.append(
                        {
                            "scope": "batch_a_acts",
                            "act_id": act_id,
                            "reason": "key_extract_sha256_mismatch",
                            "expected": expected_key_sha,
                            "actual": actual_key_sha,
                        }
                    )
                elif per_extract_ok:
                    act_extract_valid = True
            elif isinstance(key_extract_single, str) and key_extract_single.strip():
                actual_key_sha = sha256_normalize_v1(key_extract_single)
                if not HEX64_RE.match(expected_key_sha) or actual_key_sha != expected_key_sha:
                    errors.append(
                        {
                            "scope": "batch_a_acts",
                            "act_id": act_id,
                            "reason": "key_extract_sha256_mismatch",
                            "expected": expected_key_sha,
                            "actual": actual_key_sha,
                        }
                    )
                else:
                    act_extract_valid = True
            else:
                errors.append({"scope": "batch_a_acts", "act_id": act_id, "reason": "missing_key_extracts"})

            if act_extract_valid:
                acts_extract_ok += 1

            if HEX64_RE.match(expected_key_sha):
                expected_lean_digests.append(
                    {"kind": "act_key_extract_sha256", "id": act_id, "sha256": expected_key_sha}
                )
            else:
                errors.append(
                    {"scope": "batch_a_acts", "act_id": act_id, "reason": "invalid_key_extract_sha256_format"}
                )

            expected_acts_by_id[act_id] = {
                "act_id": act_id,
                "rel_raw_path": rel_raw_path,
                "raw_sha256": expected_raw_sha,
                "key_extract_sha256": expected_key_sha,
            }

    # 2. Verify data/processed/fx_official_feeds.json (the ECB feeds and every stored BNR year-end feed:
    #    raw files, text digests and the rate each record states)
    fx_feeds_checked = 0
    fx_raw_ok = 0
    fx_text_ok = 0
    fx_rates_verified: dict[str, bool] = {"ecb_2018_01_18_eq_4_6480": False}
    bnr_feed_ids: list[str] = []
    if not FX_OFFICIAL_FEEDS_JSON.is_file():
        errors.append({"scope": "fx_official_feeds", "reason": "missing_file", "path": str(FX_OFFICIAL_FEEDS_JSON)})
    else:
        try:
            fx_doc = json.loads(FX_OFFICIAL_FEEDS_JSON.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "fx_official_feeds", "reason": "invalid_json", "error": str(exc)})
            fx_doc = {}

        feeds = fx_doc.get("feeds") if isinstance(fx_doc.get("feeds"), dict) else {}
        ecb_entry = feeds.get("ecb_2018_01_18_ron_eur") if isinstance(feeds.get("ecb_2018_01_18_ron_eur"), dict) else {}
        bnr_feed_ids = sorted(fid for fid, entry in feeds.items() if BNR_YEAR_END_FEED_RE.match(fid) and isinstance(entry, dict))
        if "bnr_2025_annual_eur_xml" not in bnr_feed_ids:
            errors.append({"scope": "fx_official_feeds", "feed_id": "bnr_2025_annual_eur_xml", "reason": "missing_feed"})
        ecb_sources = ecb_entry.get("sources") if isinstance(ecb_entry.get("sources"), dict) else {}

        feed_items: list[tuple[str, Any, Any, Any]] = [
            ("ecb_2018_01_18_csv", ecb_sources.get("csv"), ecb_entry.get("ron4"), ecb_entry.get("observation_date")),
            (
                "ecb_2018_01_18_sdmx_xml",
                ecb_sources.get("sdmx_xml"),
                ecb_entry.get("ron4"),
                ecb_entry.get("observation_date"),
            ),
        ]
        feed_items += [
            (fid, feeds[fid].get("source"), feeds[fid].get("ron4"), feeds[fid].get("last_business_day"))
            for fid in bnr_feed_ids
        ]

        for feed_id, meta, rate_ron4, rate_date_str in feed_items:
            if not isinstance(meta, dict):
                errors.append({"scope": "fx_official_feeds", "feed_id": feed_id, "reason": "missing_feed_metadata"})
                continue
            fx_feeds_checked += 1
            raw_path_str = meta.get("raw_path") or meta.get("raw_file") or meta.get("local_path") or ""
            rel_raw_path = _to_repo_rel_posix(raw_path_str)
            expected_raw_sha = str(meta.get("raw_sha256") or "").lower()
            expected_text_sha = str(meta.get("text_sha256") or "").lower()

            if not raw_path_str:
                errors.append({"scope": "fx_official_feeds", "feed_id": feed_id, "reason": "missing_raw_path"})
            else:
                raw_resolved = _resolve_batch_a_raw_path(raw_path_str)
                if not raw_resolved.is_relative_to(raw_dir_resolved):
                    errors.append(
                        {
                            "scope": "fx_official_feeds",
                            "feed_id": feed_id,
                            "reason": "raw_path_outside_batch_a_dir",
                            "path": str(raw_path_str),
                        }
                    )
                elif not raw_resolved.is_file():
                    errors.append(
                        {
                            "scope": "fx_official_feeds",
                            "feed_id": feed_id,
                            "reason": "missing_raw_file",
                            "path": str(raw_resolved),
                        }
                    )
                else:
                    raw_bytes = raw_resolved.read_bytes()
                    actual_raw_sha = hashlib.sha256(raw_bytes).hexdigest()
                    if not HEX64_RE.match(expected_raw_sha) or actual_raw_sha != expected_raw_sha:
                        errors.append(
                            {
                                "scope": "fx_official_feeds",
                                "feed_id": feed_id,
                                "reason": "raw_sha256_mismatch",
                                "expected": expected_raw_sha,
                                "actual": actual_raw_sha,
                            }
                        )
                    else:
                        fx_raw_ok += 1

                    actual_text_sha = sha256_normalize_v1(raw_bytes.decode("utf-8", errors="replace"))
                    if not HEX64_RE.match(expected_text_sha) or actual_text_sha != expected_text_sha:
                        errors.append(
                            {
                                "scope": "fx_official_feeds",
                                "feed_id": feed_id,
                                "reason": "text_sha256_mismatch",
                                "expected": expected_text_sha,
                                "actual": actual_text_sha,
                            }
                        )
                    else:
                        fx_text_ok += 1

            if HEX64_RE.match(expected_raw_sha):
                expected_lean_digests.append(
                    {"kind": "fx_raw_sha256", "id": feed_id, "sha256": expected_raw_sha}
                )
            else:
                errors.append(
                    {"scope": "fx_official_feeds", "feed_id": feed_id, "reason": "invalid_raw_sha256_format"}
                )

            if HEX64_RE.match(expected_text_sha):
                expected_lean_digests.append(
                    {"kind": "fx_text_sha256", "id": feed_id, "sha256": expected_text_sha}
                )
            else:
                errors.append(
                    {"scope": "fx_official_feeds", "feed_id": feed_id, "reason": "invalid_text_sha256_format"}
                )

            expected_fx_by_id[feed_id] = {
                "feed_id": feed_id,
                "rel_raw_path": rel_raw_path,
                "raw_sha256": expected_raw_sha,
                "text_sha256": expected_text_sha,
                "rate_ron4": int(rate_ron4) if isinstance(rate_ron4, int) else None,
                "rate_ymd": _iso_date_to_ymd(rate_date_str),
            }

        ecb_rate_ok = (
            ecb_entry.get("observation_date") == "2018-01-18"
            and str(ecb_entry.get("rate_str", "")).strip() == "4.6480"
            and ecb_entry.get("ron4") == 46480
        )
        fx_rates_verified["ecb_2018_01_18_eq_4_6480"] = ecb_rate_ok
        if not ecb_rate_ok:
            errors.append(
                {
                    "scope": "fx_official_feeds",
                    "reason": "verified_rate_mismatch",
                    "feed": "ecb_2018_01_18_ron_eur",
                    "expected": {"observation_date": "2018-01-18", "rate_str": "4.6480", "ron4": 46480},
                    "actual": {
                        "observation_date": ecb_entry.get("observation_date"),
                        "rate_str": ecb_entry.get("rate_str"),
                        "ron4": ecb_entry.get("ron4"),
                    },
                }
            )
        for fid in bnr_feed_ids:
            entry = feeds[fid]
            stated = {
                "last_business_day": entry.get("last_business_day"),
                "rate_str": str(entry.get("rate_str", "")).strip(),
                "ron4": entry.get("ron4"),
            }
            in_file = _bnr_year_end_eur_rate(entry.get("source"))
            fx_rates_verified[f"{fid}_eq_stored_xml"] = in_file is not None and stated == in_file
            if stated != in_file:
                errors.append(
                    {
                        "scope": "fx_official_feeds",
                        "reason": "verified_rate_mismatch",
                        "feed": fid,
                        "expected": in_file,
                        "actual": stated,
                    }
                )

    # 3. Structurally parse and bind EVERY record inside `batchAActPins` (14) and `fxOfficialFeedPins` (one per feed)
    lean_exists = prov_path.is_file()
    lean_missing_digests: list[dict[str, str]] = []
    lean_matched_count = 0
    lean_act_records_parsed = 0
    lean_act_records_verified = 0
    lean_fx_records_parsed = 0
    lean_fx_records_verified = 0
    if not lean_exists:
        errors.append(
            {
                "scope": "batch_a_provenance_lean",
                "reason": "missing_file",
                "path": str(prov_path),
            }
        )
    else:
        prov_src = prov_path.read_text(encoding="utf-8")
        lean_act_list, lean_fx_list, parse_errs = parse_batch_a_provenance_lean(prov_src)
        errors.extend(parse_errs)
        lean_act_records_parsed = len(lean_act_list)
        lean_fx_records_parsed = len(lean_fx_list)

        # Index `batchAActPins` by `actId`, rejecting duplicates
        lean_acts_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_act_list:
            aid = rec["actId"]
            if aid in lean_acts_by_id:
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "batchAActPins",
                        "act_id": aid,
                        "reason": "duplicate_act_id",
                    }
                )
                continue
            lean_acts_by_id[aid] = rec

        missing_act_ids = sorted(set(expected_acts_by_id) - set(lean_acts_by_id))
        extra_act_ids = sorted(set(lean_acts_by_id) - set(expected_acts_by_id))
        for aid in missing_act_ids:
            errors.append(
                {
                    "scope": "batch_a_provenance_lean",
                    "record_kind": "batchAActPins",
                    "act_id": aid,
                    "reason": "missing_act_record",
                }
            )
            exp = expected_acts_by_id[aid]
            if HEX64_RE.match(exp["raw_sha256"]):
                lean_missing_digests.append({"kind": "act_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})
            if HEX64_RE.match(exp["key_extract_sha256"]):
                lean_missing_digests.append(
                    {"kind": "act_key_extract_sha256", "id": aid, "sha256": exp["key_extract_sha256"]}
                )
        for aid in extra_act_ids:
            errors.append(
                {
                    "scope": "batch_a_provenance_lean",
                    "record_kind": "batchAActPins",
                    "act_id": aid,
                    "reason": "extra_act_record",
                }
            )

        for aid in sorted(set(expected_acts_by_id) & set(lean_acts_by_id)):
            exp = expected_acts_by_id[aid]
            got = lean_acts_by_id[aid]
            rec_ok = True

            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "batchAActPins",
                        "act_id": aid,
                        "field": "relRawPath",
                        "reason": "field_mismatch",
                        "expected": exp["rel_raw_path"],
                        "actual": got["relRawPath"],
                    }
                )

            raw_hex_ok = got["rawSha256Hex"] == exp["raw_sha256"]
            if not raw_hex_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "batchAActPins",
                        "act_id": aid,
                        "field": "rawSha256Hex",
                        "reason": "field_mismatch",
                        "expected": exp["raw_sha256"],
                        "actual": got["rawSha256Hex"],
                    }
                )

            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            raw_nat_ok = exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int
            if not raw_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "batchAActPins",
                        "act_id": aid,
                        "field": "rawSha256",
                        "reason": "field_mismatch",
                        "expected": f"0x{exp['raw_sha256']}",
                        "actual": f"0x{got['rawSha256']:064x}",
                    }
                )

            if raw_hex_ok and raw_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp["raw_sha256"]):
                lean_missing_digests.append({"kind": "act_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})

            key_hex_ok = got["keyExtractSha256Hex"] == exp["key_extract_sha256"]
            if not key_hex_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "batchAActPins",
                        "act_id": aid,
                        "field": "keyExtractSha256Hex",
                        "reason": "field_mismatch",
                        "expected": exp["key_extract_sha256"],
                        "actual": got["keyExtractSha256Hex"],
                    }
                )

            exp_key_int = int(exp["key_extract_sha256"], 16) if HEX64_RE.match(exp["key_extract_sha256"]) else -1
            key_nat_ok = exp_key_int >= 0 and got["keyExtractSha256"] == exp_key_int
            if not key_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "batchAActPins",
                        "act_id": aid,
                        "field": "keyExtractSha256",
                        "reason": "field_mismatch",
                        "expected": f"0x{exp['key_extract_sha256']}",
                        "actual": f"0x{got['keyExtractSha256']:064x}",
                    }
                )

            if key_hex_ok and key_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp["key_extract_sha256"]):
                lean_missing_digests.append(
                    {"kind": "act_key_extract_sha256", "id": aid, "sha256": exp["key_extract_sha256"]}
                )

            if rec_ok:
                lean_act_records_verified += 1

        # Index `fxOfficialFeedPins` by `feedId`, rejecting duplicates
        lean_fx_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_fx_list:
            fid = rec["feedId"]
            if fid in lean_fx_by_id:
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "reason": "duplicate_feed_id",
                    }
                )
                continue
            lean_fx_by_id[fid] = rec

        missing_fx_ids = sorted(set(expected_fx_by_id) - set(lean_fx_by_id))
        extra_fx_ids = sorted(set(lean_fx_by_id) - set(expected_fx_by_id))
        for fid in missing_fx_ids:
            errors.append(
                {
                    "scope": "batch_a_provenance_lean",
                    "record_kind": "fxOfficialFeedPins",
                    "feed_id": fid,
                    "reason": "missing_fx_record",
                }
            )
            exp = expected_fx_by_id[fid]
            if HEX64_RE.match(exp["raw_sha256"]):
                lean_missing_digests.append({"kind": "fx_raw_sha256", "id": fid, "sha256": exp["raw_sha256"]})
            if HEX64_RE.match(exp["text_sha256"]):
                lean_missing_digests.append({"kind": "fx_text_sha256", "id": fid, "sha256": exp["text_sha256"]})
        for fid in extra_fx_ids:
            errors.append(
                {
                    "scope": "batch_a_provenance_lean",
                    "record_kind": "fxOfficialFeedPins",
                    "feed_id": fid,
                    "reason": "extra_fx_record",
                }
            )

        for fid in sorted(set(expected_fx_by_id) & set(lean_fx_by_id)):
            exp = expected_fx_by_id[fid]
            got = lean_fx_by_id[fid]
            rec_ok = True

            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "relRawPath",
                        "reason": "field_mismatch",
                        "expected": exp["rel_raw_path"],
                        "actual": got["relRawPath"],
                    }
                )

            raw_hex_ok = got["rawSha256Hex"] == exp["raw_sha256"]
            if not raw_hex_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "rawSha256Hex",
                        "reason": "field_mismatch",
                        "expected": exp["raw_sha256"],
                        "actual": got["rawSha256Hex"],
                    }
                )

            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            raw_nat_ok = exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int
            if not raw_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "rawSha256",
                        "reason": "field_mismatch",
                        "expected": f"0x{exp['raw_sha256']}",
                        "actual": f"0x{got['rawSha256']:064x}",
                    }
                )

            if raw_hex_ok and raw_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp["raw_sha256"]):
                lean_missing_digests.append({"kind": "fx_raw_sha256", "id": fid, "sha256": exp["raw_sha256"]})

            text_hex_ok = got["textSha256Hex"] == exp["text_sha256"]
            if not text_hex_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "textSha256Hex",
                        "reason": "field_mismatch",
                        "expected": exp["text_sha256"],
                        "actual": got["textSha256Hex"],
                    }
                )

            exp_text_int = int(exp["text_sha256"], 16) if HEX64_RE.match(exp["text_sha256"]) else -1
            text_nat_ok = exp_text_int >= 0 and got["textSha256"] == exp_text_int
            if not text_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "textSha256",
                        "reason": "field_mismatch",
                        "expected": f"0x{exp['text_sha256']}",
                        "actual": f"0x{got['textSha256']:064x}",
                    }
                )

            if text_hex_ok and text_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp["text_sha256"]):
                lean_missing_digests.append({"kind": "fx_text_sha256", "id": fid, "sha256": exp["text_sha256"]})

            if got["rateRon4"] != exp["rate_ron4"]:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "rateRon4",
                        "reason": "field_mismatch",
                        "expected": exp["rate_ron4"],
                        "actual": got["rateRon4"],
                    }
                )

            if exp["rate_ymd"] is None or got["rateDay"] != exp["rate_ymd"]:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_a_provenance_lean",
                        "record_kind": "fxOfficialFeedPins",
                        "feed_id": fid,
                        "field": "rateDay",
                        "reason": "field_mismatch",
                        "expected": list(exp["rate_ymd"]) if exp["rate_ymd"] is not None else None,
                        "actual": list(got["rateDay"]),
                    }
                )

            if rec_ok:
                lean_fx_records_verified += 1

    fx_feeds_expected = 2 + len(bnr_feed_ids)
    digests_expected = 2 * (14 + fx_feeds_expected)
    passed = (
        acts_checked == 14
        and acts_raw_ok == 14
        and acts_extract_ok == 14
        and fx_feeds_checked == fx_feeds_expected
        and fx_raw_ok == fx_feeds_expected
        and fx_text_ok == fx_feeds_expected
        and all(fx_rates_verified.values())
        and lean_exists
        and lean_act_records_parsed == 14
        and lean_act_records_verified == 14
        and lean_fx_records_parsed == fx_feeds_expected
        and lean_fx_records_verified == fx_feeds_expected
        and len(expected_lean_digests) == digests_expected
        and lean_matched_count == digests_expected
        and len(lean_missing_digests) == 0
        and len(errors) == 0
    )
    return {
        "passed": passed,
        "acts_expected": 14,
        "acts_checked": acts_checked,
        "acts_raw_sha256_ok": acts_raw_ok,
        "acts_key_extract_sha256_ok": acts_extract_ok,
        "fx_feeds_expected": fx_feeds_expected,
        "fx_feeds_checked": fx_feeds_checked,
        "fx_raw_sha256_ok": fx_raw_ok,
        "fx_text_sha256_ok": fx_text_ok,
        "fx_rates_verified": fx_rates_verified,
        "lean_provenance_path": str(prov_path),
        "lean_provenance_exists": lean_exists,
        "lean_binding_mode": "structural_record_binding",
        "lean_act_records_expected": 14,
        "lean_act_records_parsed": lean_act_records_parsed,
        "lean_act_records_verified": lean_act_records_verified,
        "lean_fx_records_expected": fx_feeds_expected,
        "lean_fx_records_parsed": lean_fx_records_parsed,
        "lean_fx_records_verified": lean_fx_records_verified,
        "lean_digests_expected": digests_expected,
        "lean_digests_checked": len(expected_lean_digests),
        "lean_digests_matched": lean_matched_count,
        "lean_missing_digests": lean_missing_digests,
        "error_count": len(errors),
        "errors": errors,
    }


def _resolve_batch_b_raw_path(path_str: str) -> Path:
    """Resolve a Batch B raw_path against ROOT, re-anchoring canonical checkout suffixes (`data/raw/batch_b/...`) on relocated checkouts."""
    p = Path(path_str)
    if not p.is_absolute():
        return (ROOT / p).resolve()
    resolved = p.resolve()
    raw_dir_resolved = BATCH_B_RAW_DIR.resolve()
    if resolved.is_relative_to(raw_dir_resolved):
        return resolved
    posix = p.as_posix()
    marker = "/data/raw/batch_b/"
    if marker in posix:
        rel_suffix = posix.split(marker, 1)[1]
        if rel_suffix and ".." not in Path(rel_suffix).parts:
            return (BATCH_B_RAW_DIR / rel_suffix).resolve()
    return resolved


def _to_batch_b_repo_rel_posix(path_str: str) -> str | None:
    """Normalize a Batch B local path string to a POSIX path relative to ROOT."""
    if not path_str:
        return None
    resolved = _resolve_batch_b_raw_path(path_str)
    root_resolved = ROOT.resolve()
    if not resolved.is_relative_to(root_resolved):
        return None
    return resolved.relative_to(root_resolved).as_posix()


def parse_batch_b_provenance_lean(
    src: str,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], list[dict[str, Any]]]:
    """Structurally parse `batchBActPins`, `title8AnnexPins`, and `insCpi2026*` defs from `RoFiscal/BatchB/Provenance.lean`."""
    clean = _strip_lean_comments(src)
    scope = "batch_b_provenance_lean"
    parse_errors: list[dict[str, Any]] = []
    act_records: list[dict[str, Any]] = []
    annex_records: list[dict[str, Any]] = []

    acts_body, acts_err = _extract_lean_def_list_body(clean, "batchBActPins")
    if acts_err is not None or acts_body is None:
        parse_errors.append(
            {"scope": scope, "def_name": "batchBActPins", "reason": acts_err or "missing_body"}
        )
    else:
        act_blocks, block_errs = _split_lean_record_blocks(acts_body, "batchBActPins", scope=scope)
        parse_errors.extend(block_errs)
        for idx, block in enumerate(act_blocks):
            raw_fields, field_errs = _parse_lean_record_fields(block, "batchBActPins", idx, scope=scope)
            parse_errors.extend(field_errs)
            required_str_fields = ("actId", "relRawPath", "rawSha256Hex", "keyExtractSha256Hex")
            required_nat_fields = ("rawSha256", "keyExtractSha256")
            parsed_rec: dict[str, Any] = {"_record_index": idx}
            rec_ok = True
            for fname in required_str_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": scope,
                            "def_name": "batchBActPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    sval = _parse_lean_string_literal(raw_fields[fname])
                    if sval is None:
                        parse_errors.append(
                            {
                                "scope": scope,
                                "def_name": "batchBActPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_string_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = sval
            for fname in required_nat_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": scope,
                            "def_name": "batchBActPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    nval = _parse_lean_nat_literal(raw_fields[fname])
                    if nval is None:
                        parse_errors.append(
                            {
                                "scope": scope,
                                "def_name": "batchBActPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_nat_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = nval
            if rec_ok:
                act_records.append(parsed_rec)

    annex_body, annex_err = _extract_lean_def_list_body(clean, "title8AnnexPins")
    if annex_err is not None or annex_body is None:
        parse_errors.append(
            {"scope": scope, "def_name": "title8AnnexPins", "reason": annex_err or "missing_body"}
        )
    else:
        annex_blocks, block_errs = _split_lean_record_blocks(annex_body, "title8AnnexPins", scope=scope)
        parse_errors.extend(block_errs)
        for idx, block in enumerate(annex_blocks):
            raw_fields, field_errs = _parse_lean_record_fields(block, "title8AnnexPins", idx, scope=scope)
            parse_errors.extend(field_errs)
            required_str_fields = ("annexId", "domId", "rawSpanSha256Hex", "textSha256Hex")
            required_nat_fields = ("byteStart", "byteEnd", "rawSpanSha256", "textSha256")
            parsed_rec = {"_record_index": idx}
            rec_ok = True
            for fname in required_str_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": scope,
                            "def_name": "title8AnnexPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    sval = _parse_lean_string_literal(raw_fields[fname])
                    if sval is None:
                        parse_errors.append(
                            {
                                "scope": scope,
                                "def_name": "title8AnnexPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_string_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = sval
            for fname in required_nat_fields:
                if fname not in raw_fields:
                    parse_errors.append(
                        {
                            "scope": scope,
                            "def_name": "title8AnnexPins",
                            "record_index": idx,
                            "field": fname,
                            "reason": "missing_required_field",
                        }
                    )
                    rec_ok = False
                else:
                    nval = _parse_lean_nat_literal(raw_fields[fname])
                    if nval is None:
                        parse_errors.append(
                            {
                                "scope": scope,
                                "def_name": "title8AnnexPins",
                                "record_index": idx,
                                "field": fname,
                                "reason": "invalid_nat_literal",
                                "raw_expr": raw_fields[fname],
                            }
                        )
                        rec_ok = False
                    else:
                        parsed_rec[fname] = nval
            if rec_ok:
                annex_records.append(parsed_rec)

    ins_scalars: dict[str, Any] = {
        "insCpi2026SeriesSha256Hex": _extract_lean_scalar_str_def(clean, "insCpi2026SeriesSha256Hex"),
        "insCpi2026SeriesSha256": _extract_lean_scalar_nat_def(clean, "insCpi2026SeriesSha256"),
        "insCpi2026RefSum100": _extract_lean_scalar_nat_def(clean, "insCpi2026RefSum100"),
        "insCpi2026CurSum100": _extract_lean_scalar_nat_def(clean, "insCpi2026CurSum100"),
        "insCpi2026FactorBps": _extract_lean_scalar_nat_def(clean, "insCpi2026FactorBps"),
    }
    for k, v in ins_scalars.items():
        if v is None:
            parse_errors.append({"scope": scope, "def_name": k, "reason": f"missing_or_invalid_scalar_{k}"})

    return act_records, annex_records, ins_scalars, parse_errors


INS_CPI_BASE_PERIOD = "1990 - Octombrie"
INS_RO_MONTH_TO_NUM: dict[str, int] = {
    "Ianuarie": 1,
    "Februarie": 2,
    "Martie": 3,
    "Aprilie": 4,
    "Mai": 5,
    "Iunie": 6,
    "Iulie": 7,
    "August": 8,
    "Septembrie": 9,
    "Octombrie": 10,
    "Noiembrie": 11,
    "Decembrie": 12,
}
INS_NUM_TO_RO_MONTH: dict[int, str] = {v: k for k, v in INS_RO_MONTH_TO_NUM.items()}
INS_CPI_2026_EXPECTED_REFERENCE_SLOTS: tuple[tuple[str, int, int, str, str], ...] = tuple(
    (
        f"{yr % 100:02d}{mo:02d}",
        yr,
        mo,
        f"{yr} - {INS_NUM_TO_RO_MONTH[mo]}",
        f"ipc_{yr % 100:02d}{mo:02d}_vs_9010.html",
    )
    for yr, mo in (
        (2014, 10),
        (2014, 11),
        (2014, 12),
        (2015, 1),
        (2015, 2),
        (2015, 3),
        (2015, 4),
        (2015, 5),
        (2015, 6),
        (2015, 7),
        (2015, 8),
        (2015, 9),
    )
)
INS_CPI_2026_EXPECTED_CURRENT_SLOTS: tuple[tuple[str, int, int, str, str], ...] = tuple(
    (
        f"{yr % 100:02d}{mo:02d}",
        yr,
        mo,
        f"{yr} - {INS_NUM_TO_RO_MONTH[mo]}",
        f"ipc_{yr % 100:02d}{mo:02d}_vs_9010.html",
    )
    for yr, mo in (
        (2024, 10),
        (2024, 11),
        (2024, 12),
        (2025, 1),
        (2025, 2),
        (2025, 3),
        (2025, 4),
        (2025, 5),
        (2025, 6),
        (2025, 7),
        (2025, 8),
        (2025, 9),
    )
)
INS_IPC_DECIMAL_RE = re.compile(r"^(\d+),(\d{2})$")
INS_PERIOD_LABEL_RE = re.compile(r"^(\d{4})\s*-\s*([A-Za-z]+)$")


class _InsIpcResultsTableParser(HTMLParser):
    """Extract top-level rows from the rendered `<table class="results">` in an INSSE monthly IPC HTML file."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.in_results_table = False
        self.table_depth = 0
        self.in_tr = False
        self.in_cell = False
        self.cur_cell: list[str] = []
        self.cur_row: list[str] = []
        self.rows: list[list[str]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        tag_l = tag.lower()
        attrs_d = {k.lower(): (v or "") for k, v in attrs}
        if tag_l == "table":
            if not self.in_results_table and "results" in attrs_d.get("class", "").split():
                self.in_results_table = True
                self.table_depth = 1
            elif self.in_results_table:
                self.table_depth += 1
        elif self.in_results_table and self.table_depth == 1:
            if tag_l == "tr":
                self.in_tr = True
                self.cur_row = []
            elif self.in_tr and tag_l in ("td", "th"):
                self.in_cell = True
                self.cur_cell = []

    def handle_endtag(self, tag: str) -> None:
        tag_l = tag.lower()
        if tag_l == "table" and self.in_results_table:
            self.table_depth -= 1
            if self.table_depth == 0:
                self.in_results_table = False
        elif self.in_results_table and self.table_depth == 1:
            if tag_l in ("td", "th") and self.in_cell:
                self.in_cell = False
                self.cur_row.append(re.sub(r"\s+", " ", "".join(self.cur_cell)).strip())
            elif tag_l == "tr" and self.in_tr:
                self.in_tr = False
                if self.cur_row:
                    self.rows.append(self.cur_row)

    def handle_data(self, data: str) -> None:
        if self.in_cell:
            self.cur_cell.append(data)


def parse_ins_ipc_monthly_html(raw_bytes: bytes) -> tuple[dict[str, Any] | None, str | None]:
    """Parse the dated monthly `(year, month, reference_base, ipc_total_raw, ipc_total_scaled_100)` row from raw INSSE HTML."""
    parser = _InsIpcResultsTableParser()
    parser.feed(raw_bytes.decode("utf-8", errors="replace"))
    parser.close()

    header_idx = -1
    for idx, row in enumerate(parser.rows):
        if len(row) == 3 and [c.lower() for c in row] == [
            "perioada curenta",
            "perioada de referinta",
            "total ipc (%)",
        ]:
            header_idx = idx
            break
    if header_idx < 0:
        return None, "missing_ins_results_table_header"

    data_rows = [r for r in parser.rows[header_idx + 1 :] if len(r) == 3]
    if len(data_rows) != 1:
        return None, f"expected_single_ins_data_row_found_{len(data_rows)}"

    period_cell, ref_base_cell, ipc_cell = data_rows[0]
    m_period = INS_PERIOD_LABEL_RE.match(period_cell)
    if not m_period:
        return None, f"invalid_ins_period_label:{period_cell}"
    year = int(m_period.group(1))
    month_name = m_period.group(2)
    month = INS_RO_MONTH_TO_NUM.get(month_name)
    if month is None:
        return None, f"unknown_ins_month_name:{month_name}"

    m_ipc = INS_IPC_DECIMAL_RE.match(ipc_cell)
    if not m_ipc:
        return None, f"invalid_ins_ipc_decimal:{ipc_cell}"
    ipc_scaled_100 = int(m_ipc.group(1)) * 100 + int(m_ipc.group(2))

    return (
        {
            "year": year,
            "month": month,
            "period_code": f"{year % 100:02d}{month:02d}",
            "period_label": f"{year} - {month_name}",
            "reference_base": ref_base_cell,
            "ipc_total_raw": ipc_cell,
            "ipc_total_scaled_100": ipc_scaled_100,
        },
        None,
    )


def _verify_ins_cpi_2026_block(
    ins_doc: dict[str, Any],
    scope: str,
    raw_dir_resolved: Path,
    errors: list[dict[str, Any]],
) -> dict[str, Any]:
    """Bind every parsed INS 2026 CPI monthly entry to its dated raw HTML row and regenerate the canonical series."""
    ref_months = ins_doc.get("reference_months") if isinstance(ins_doc.get("reference_months"), list) else []
    cur_months = ins_doc.get("current_months") if isinstance(ins_doc.get("current_months"), list) else []
    if len(ref_months) != 12 or len(cur_months) != 12:
        errors.append(
            {
                "scope": scope,
                "reason": "month_count_mismatch",
                "expected_ref": 12,
                "actual_ref": len(ref_months),
                "expected_cur": 12,
                "actual_cur": len(cur_months),
            }
        )

    months_checked = 0
    raw_ok = 0
    html_rows_bound_ok = 0
    json_ref_sum = 0
    json_cur_sum = 0
    html_ref_sum = 0
    html_cur_sum = 0
    html_ref_pairs: list[str] = []
    html_cur_pairs: list[str] = []

    buckets = (
        ("reference", ref_months, INS_CPI_2026_EXPECTED_REFERENCE_SLOTS),
        ("current", cur_months, INS_CPI_2026_EXPECTED_CURRENT_SLOTS),
    )
    for bucket, entries, expected_slots in buckets:
        for idx, m in enumerate(entries):
            if not isinstance(m, dict):
                errors.append({"scope": scope, "bucket": bucket, "index": idx, "reason": "invalid_month_entry"})
                continue
            months_checked += 1
            exp_slot = expected_slots[idx] if idx < len(expected_slots) else None
            pcode = str(m.get("period_code") or "")
            plabel = str(m.get("period_label") or "")
            ref_base = str(m.get("reference_base") or "")
            ipc_raw_str = str(m.get("ipc_total_raw") or "").strip()
            raw_path_str = m.get("rel_raw_path") or m.get("raw_path") or ""
            expected_m_sha = str(m.get("raw_sha256") or "").lower()
            val_100 = m.get("ipc_total_scaled_100")

            slot_ok = True
            if exp_slot is not None:
                exp_pcode, exp_year, exp_month, exp_label, exp_fname = exp_slot
                if pcode != exp_pcode:
                    slot_ok = False
                    errors.append(
                        {
                            "scope": scope,
                            "bucket": bucket,
                            "index": idx,
                            "reason": "expected_period_code_mismatch",
                            "expected": exp_pcode,
                            "actual": pcode,
                        }
                    )
                if plabel != exp_label:
                    slot_ok = False
                    errors.append(
                        {
                            "scope": scope,
                            "bucket": bucket,
                            "period_code": pcode,
                            "reason": "expected_period_label_mismatch",
                            "expected": exp_label,
                            "actual": plabel,
                        }
                    )
            else:
                exp_pcode, exp_year, exp_month, exp_label, exp_fname = "", 0, 0, "", ""
                slot_ok = False

            if ref_base != INS_CPI_BASE_PERIOD:
                slot_ok = False
                errors.append(
                    {
                        "scope": scope,
                        "bucket": bucket,
                        "period_code": pcode,
                        "reason": "reference_base_mismatch",
                        "expected": INS_CPI_BASE_PERIOD,
                        "actual": ref_base,
                    }
                )

            m_json_ipc = INS_IPC_DECIMAL_RE.match(ipc_raw_str)
            json_parsed_100 = (
                int(m_json_ipc.group(1)) * 100 + int(m_json_ipc.group(2)) if m_json_ipc else None
            )
            if isinstance(val_100, int) and not isinstance(val_100, bool):
                if bucket == "reference":
                    json_ref_sum += val_100
                else:
                    json_cur_sum += val_100
                if json_parsed_100 is None or json_parsed_100 != val_100:
                    slot_ok = False
                    errors.append(
                        {
                            "scope": scope,
                            "bucket": bucket,
                            "period_code": pcode,
                            "reason": "json_ipc_raw_vs_scaled_100_mismatch",
                            "ipc_total_raw": ipc_raw_str,
                            "ipc_total_scaled_100": val_100,
                        }
                    )
            else:
                slot_ok = False
                errors.append({"scope": scope, "period_code": pcode, "reason": "invalid_ipc_scaled_100"})

            raw_resolved = _resolve_batch_b_raw_path(raw_path_str) if raw_path_str else Path("")
            if not raw_path_str or not raw_resolved.is_relative_to(raw_dir_resolved):
                errors.append(
                    {
                        "scope": scope,
                        "period_code": pcode,
                        "reason": "raw_path_outside_batch_b_dir",
                        "path": str(raw_path_str),
                    }
                )
            elif not raw_resolved.is_file():
                errors.append(
                    {
                        "scope": scope,
                        "period_code": pcode,
                        "reason": "missing_raw_file",
                        "path": str(raw_resolved),
                    }
                )
            else:
                if exp_fname and raw_resolved.name != exp_fname:
                    slot_ok = False
                    errors.append(
                        {
                            "scope": scope,
                            "bucket": bucket,
                            "period_code": pcode,
                            "reason": "raw_filename_period_mismatch",
                            "expected": exp_fname,
                            "actual": raw_resolved.name,
                        }
                    )
                raw_bytes = raw_resolved.read_bytes()
                actual_m_sha = hashlib.sha256(raw_bytes).hexdigest()
                if not HEX64_RE.match(expected_m_sha) or actual_m_sha != expected_m_sha:
                    errors.append(
                        {
                            "scope": scope,
                            "period_code": pcode,
                            "reason": "raw_sha256_mismatch",
                            "expected": expected_m_sha,
                            "actual": actual_m_sha,
                        }
                    )
                else:
                    raw_ok += 1

                declared_bytes = m.get("bytes")
                if declared_bytes is not None and declared_bytes != len(raw_bytes):
                    slot_ok = False
                    errors.append(
                        {
                            "scope": scope,
                            "period_code": pcode,
                            "reason": "raw_byte_length_mismatch",
                            "expected": declared_bytes,
                            "actual": len(raw_bytes),
                        }
                    )

                html_row, html_err = parse_ins_ipc_monthly_html(raw_bytes)
                if html_err is not None or html_row is None:
                    slot_ok = False
                    errors.append(
                        {
                            "scope": scope,
                            "bucket": bucket,
                            "period_code": pcode,
                            "reason": "ins_html_parse_error",
                            "detail": html_err or "unknown_parse_error",
                            "path": str(raw_resolved),
                        }
                    )
                else:
                    if bucket == "reference":
                        html_ref_sum += html_row["ipc_total_scaled_100"]
                        html_ref_pairs.append(f"{html_row['period_code']}={html_row['ipc_total_raw']}")
                    else:
                        html_cur_sum += html_row["ipc_total_scaled_100"]
                        html_cur_pairs.append(f"{html_row['period_code']}={html_row['ipc_total_raw']}")

                    if exp_slot is not None and (
                        html_row["year"] != exp_year
                        or html_row["month"] != exp_month
                        or html_row["period_code"] != exp_pcode
                    ):
                        slot_ok = False
                        errors.append(
                            {
                                "scope": scope,
                                "bucket": bucket,
                                "period_code": pcode,
                                "reason": "html_dated_period_mismatch",
                                "expected": {"year": exp_year, "month": exp_month, "period_code": exp_pcode},
                                "actual": {
                                    "year": html_row["year"],
                                    "month": html_row["month"],
                                    "period_code": html_row["period_code"],
                                },
                            }
                        )
                    if html_row["period_label"] != plabel:
                        slot_ok = False
                        errors.append(
                            {
                                "scope": scope,
                                "bucket": bucket,
                                "period_code": pcode,
                                "reason": "html_period_label_mismatch",
                                "expected_from_html": html_row["period_label"],
                                "actual_in_json": plabel,
                            }
                        )
                    if html_row["reference_base"] != INS_CPI_BASE_PERIOD or html_row["reference_base"] != ref_base:
                        slot_ok = False
                        errors.append(
                            {
                                "scope": scope,
                                "bucket": bucket,
                                "period_code": pcode,
                                "reason": "html_reference_base_mismatch",
                                "expected_from_html": html_row["reference_base"],
                                "actual_in_json": ref_base,
                            }
                        )
                    if html_row["ipc_total_raw"] != ipc_raw_str:
                        slot_ok = False
                        errors.append(
                            {
                                "scope": scope,
                                "bucket": bucket,
                                "period_code": pcode,
                                "reason": "html_ipc_raw_mismatch",
                                "expected_from_html": html_row["ipc_total_raw"],
                                "actual_in_json": ipc_raw_str,
                            }
                        )
                    if html_row["ipc_total_scaled_100"] != val_100:
                        slot_ok = False
                        errors.append(
                            {
                                "scope": scope,
                                "bucket": bucket,
                                "period_code": pcode,
                                "reason": "html_ipc_scaled_100_mismatch",
                                "expected_from_html": html_row["ipc_total_scaled_100"],
                                "actual_in_json": val_100,
                            }
                        )
                    if slot_ok:
                        html_rows_bound_ok += 1

    decl_ref_sum = ins_doc.get("sum_reference_scaled_100")
    decl_cur_sum = ins_doc.get("sum_current_scaled_100")
    decl_factor = ins_doc.get("factor_scaled_10000")
    decl_num = ins_doc.get("exact_ratio_numerator")
    decl_den = ins_doc.get("exact_ratio_denominator")
    series_txt = ins_doc.get("canonical_series_text")
    expected_series_sha = str(ins_doc.get("canonical_series_sha256") or "").lower()

    html_factor_bps = (
        (html_cur_sum * 10000 * 2 + html_ref_sum) // (2 * html_ref_sum) if html_ref_sum > 0 else 0
    )

    sums_ok = (
        html_rows_bound_ok == 24
        and len(html_ref_pairs) == 12
        and len(html_cur_pairs) == 12
        and html_ref_sum == 487816535
        and html_cur_sum == 790361762
        and json_ref_sum == html_ref_sum
        and json_cur_sum == html_cur_sum
        and decl_ref_sum == html_ref_sum
        and decl_cur_sum == html_cur_sum
        and (decl_num is None or decl_num == html_cur_sum)
        and (decl_den is None or decl_den == html_ref_sum)
        and html_factor_bps == 16202
        and decl_factor == html_factor_bps
    )
    if not sums_ok:
        errors.append(
            {
                "scope": scope,
                "reason": "cpi_sum_or_factor_mismatch",
                "html_rows_bound_ok": html_rows_bound_ok,
                "html_ref_sum": html_ref_sum,
                "html_cur_sum": html_cur_sum,
                "html_factor_bps": html_factor_bps,
                "json_ref_sum": json_ref_sum,
                "json_cur_sum": json_cur_sum,
                "declared_ref_sum": decl_ref_sum,
                "declared_cur_sum": decl_cur_sum,
                "declared_factor": decl_factor,
            }
        )

    rebuilt_series_text = ""
    rebuilt_series_sha = ""
    rebuilt_ok = False
    if len(html_ref_pairs) == 12 and len(html_cur_pairs) == 12 and html_ref_sum > 0:
        rebuilt_series_text = (
            f"INSSE IPC TOTAL (base {INS_CPI_BASE_PERIOD} = 100) \u2014 Art. 342(1),(3),(4) 2026 indexation | "
            f"Reference (Oct 2014 - Sep 2015): {', '.join(html_ref_pairs)} | "
            f"Current (Oct 2024 - Sep 2025): {', '.join(html_cur_pairs)} | "
            f"SumRef={html_ref_sum}/100 SumCur={html_cur_sum}/100 "
            f"RatioPct={html_factor_bps / 100:.2f}% Factor={html_factor_bps / 10000:.4f}"
        )
        rebuilt_series_sha = sha256_normalize_v1(rebuilt_series_text)

    series_sha_ok = False
    if isinstance(series_txt, str) and series_txt.strip():
        actual_series_sha = sha256_normalize_v1(series_txt)
        if rebuilt_series_text and series_txt == rebuilt_series_text:
            rebuilt_ok = True
        else:
            errors.append(
                {
                    "scope": scope,
                    "reason": "canonical_series_text_mismatch_vs_raw_html",
                    "rebuilt_from_html_sha256": rebuilt_series_sha,
                    "actual_json_sha256": actual_series_sha,
                }
            )
        if (
            HEX64_RE.match(expected_series_sha)
            and actual_series_sha == expected_series_sha
            and rebuilt_series_sha == expected_series_sha
        ):
            series_sha_ok = True
        else:
            errors.append(
                {
                    "scope": scope,
                    "reason": "canonical_series_sha256_mismatch",
                    "expected": expected_series_sha,
                    "actual_json": actual_series_sha,
                    "rebuilt_from_html": rebuilt_series_sha,
                }
            )
    else:
        errors.append({"scope": scope, "reason": "missing_canonical_series_text"})

    series_ok = months_checked == 24 and raw_ok == 24 and html_rows_bound_ok == 24 and sums_ok and rebuilt_ok and series_sha_ok
    return {
        "months_checked": months_checked,
        "raw_ok": raw_ok,
        "html_rows_bound_ok": html_rows_bound_ok,
        "rebuilt_ok": rebuilt_ok,
        "series_ok": series_ok,
        "series_sha256": rebuilt_series_sha or expected_series_sha,
        "ref_sum": html_ref_sum,
        "cur_sum": html_cur_sum,
        "factor_bps": html_factor_bps,
    }


def verify_batch_b_provenance(
    provenance_lean_path: Path | None = None,
    batch_b_acts_path: Path | None = None,
    batch_b_title8_path: Path | None = None,
) -> dict[str, Any]:
    """Verify Batch B acts (19), Title VIII annex byte spans (2), INS IPC monthly HTML rows (24), and structural Lean pins."""
    prov_path = provenance_lean_path if provenance_lean_path is not None else BATCH_B_PROVENANCE_LEAN
    acts_json_path = batch_b_acts_path if batch_b_acts_path is not None else BATCH_B_ACTS_JSON
    title8_json_path = batch_b_title8_path if batch_b_title8_path is not None else BATCH_B_TITLE8_JSON
    errors: list[dict[str, Any]] = []
    raw_dir_resolved = BATCH_B_RAW_DIR.resolve()
    expected_lean_digests: list[dict[str, str]] = []
    expected_acts_by_id: dict[str, dict[str, Any]] = {}
    expected_annexes_by_id: dict[str, dict[str, Any]] = {}
    expected_ins: dict[str, Any] = {}

    acts_checked = 0
    acts_raw_ok = 0
    acts_extract_ok = 0
    annexes_checked = 0
    annexes_span_ok = 0
    annexes_text_ok = 0
    ins_months_checked = 0
    ins_raw_ok = 0
    ins_html_rows_ok = 0
    ins_rebuilt_ok = False
    ins_series_ok = False
    t8_ins_months_checked = 0
    t8_ins_html_rows_ok = 0
    t8_ins_ok = False

    if not acts_json_path.is_file():
        errors.append({"scope": "batch_b_acts", "reason": "missing_file", "path": str(acts_json_path)})
        doc: dict[str, Any] = {}
    else:
        try:
            doc = json.loads(acts_json_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_b_acts", "reason": "invalid_json", "error": str(exc)})
            doc = {}

    # 1. Verify all 19 Batch B official acts on disk + key_extract normalize_v1 SHA-256
    acts_list = doc.get("acts")
    declared_act_count = doc.get("act_count")
    if not isinstance(acts_list, list):
        errors.append({"scope": "batch_b_acts", "reason": "missing_acts_list"})
        acts_list = []
    elif len(acts_list) != 19 or declared_act_count != 19:
        errors.append(
            {
                "scope": "batch_b_acts",
                "reason": "act_count_mismatch",
                "expected": 19,
                "actual_len": len(acts_list),
                "declared_act_count": declared_act_count,
            }
        )

    for idx, act in enumerate(acts_list):
        if not isinstance(act, dict):
            errors.append({"scope": "batch_b_acts", "index": idx, "reason": "invalid_act_entry"})
            continue
        act_id = str(act.get("act_id") or f"act_{idx}")
        acts_checked += 1
        if act_id in expected_acts_by_id:
            errors.append({"scope": "batch_b_acts", "act_id": act_id, "reason": "duplicate_act_id_in_json"})

        src = act.get("source") if isinstance(act.get("source"), dict) else {}
        raw_path_str = act.get("rel_raw_path") or src.get("rel_raw_path") or src.get("raw_path") or ""
        expected_raw_sha = str(act.get("raw_sha256") or src.get("raw_sha256") or "").lower()
        rel_raw_path = _to_batch_b_repo_rel_posix(raw_path_str)

        if not raw_path_str:
            errors.append({"scope": "batch_b_acts", "act_id": act_id, "reason": "missing_raw_path"})
        else:
            raw_resolved = _resolve_batch_b_raw_path(raw_path_str)
            if not raw_resolved.is_relative_to(raw_dir_resolved):
                errors.append(
                    {
                        "scope": "batch_b_acts",
                        "act_id": act_id,
                        "reason": "raw_path_outside_batch_b_dir",
                        "path": str(raw_path_str),
                    }
                )
            elif not raw_resolved.is_file():
                errors.append(
                    {
                        "scope": "batch_b_acts",
                        "act_id": act_id,
                        "reason": "missing_raw_file",
                        "path": str(raw_resolved),
                    }
                )
            else:
                actual_raw_sha = hashlib.sha256(raw_resolved.read_bytes()).hexdigest()
                if not HEX64_RE.match(expected_raw_sha) or actual_raw_sha != expected_raw_sha:
                    errors.append(
                        {
                            "scope": "batch_b_acts",
                            "act_id": act_id,
                            "reason": "raw_sha256_mismatch",
                            "expected": expected_raw_sha,
                            "actual": actual_raw_sha,
                        }
                    )
                else:
                    acts_raw_ok += 1

        if HEX64_RE.match(expected_raw_sha):
            expected_lean_digests.append({"kind": "act_raw_sha256", "id": act_id, "sha256": expected_raw_sha})
        else:
            errors.append({"scope": "batch_b_acts", "act_id": act_id, "reason": "invalid_raw_sha256_format"})

        expected_key_sha = str(act.get("key_extract_sha256") or "").lower()
        key_extract_single = act.get("key_extract")
        key_extracts = act.get("key_extracts")
        act_extract_valid = False

        if isinstance(key_extract_single, str) and key_extract_single.strip():
            actual_key_sha = sha256_normalize_v1(key_extract_single)
            if not HEX64_RE.match(expected_key_sha) or actual_key_sha != expected_key_sha:
                errors.append(
                    {
                        "scope": "batch_b_acts",
                        "act_id": act_id,
                        "reason": "key_extract_sha256_mismatch",
                        "expected": expected_key_sha,
                        "actual": actual_key_sha,
                    }
                )
            else:
                per_extract_ok = True
                if isinstance(key_extracts, dict) and len(key_extracts) > 0:
                    norm_parts: list[str] = []
                    for ek, ev in key_extracts.items():
                        if not isinstance(ev, dict) or not isinstance(ev.get("text"), str):
                            errors.append(
                                {
                                    "scope": "batch_b_acts",
                                    "act_id": act_id,
                                    "extract_key": ek,
                                    "reason": "malformed_key_extract_entry",
                                }
                            )
                            per_extract_ok = False
                            continue
                        norm_txt = normalize_v1(ev["text"])
                        norm_parts.append(norm_txt)
                        actual_part_sha = hashlib.sha256(norm_txt.encode("utf-8")).hexdigest()
                        expected_part_sha = str(ev.get("text_sha256") or "").lower()
                        if expected_part_sha and actual_part_sha != expected_part_sha:
                            errors.append(
                                {
                                    "scope": "batch_b_acts",
                                    "act_id": act_id,
                                    "extract_key": ek,
                                    "reason": "extract_text_sha256_mismatch",
                                    "expected": expected_part_sha,
                                    "actual": actual_part_sha,
                                }
                            )
                            per_extract_ok = False
                    combined_sha = sha256_normalize_v1("\n\n".join(norm_parts))
                    if combined_sha != expected_key_sha:
                        errors.append(
                            {
                                "scope": "batch_b_acts",
                                "act_id": act_id,
                                "reason": "key_extracts_combined_sha256_mismatch",
                                "expected": expected_key_sha,
                                "actual": combined_sha,
                            }
                        )
                        per_extract_ok = False
                if per_extract_ok:
                    act_extract_valid = True
        else:
            errors.append({"scope": "batch_b_acts", "act_id": act_id, "reason": "missing_key_extract"})

        if act_extract_valid:
            acts_extract_ok += 1

        if HEX64_RE.match(expected_key_sha):
            expected_lean_digests.append(
                {"kind": "act_key_extract_sha256", "id": act_id, "sha256": expected_key_sha}
            )
        else:
            errors.append({"scope": "batch_b_acts", "act_id": act_id, "reason": "invalid_key_extract_sha256_format"})

        expected_acts_by_id[act_id] = {
            "act_id": act_id,
            "rel_raw_path": rel_raw_path,
            "raw_sha256": expected_raw_sha,
            "key_extract_sha256": expected_key_sha,
        }

    # 2. Verify both Title VIII annex byte spans inside data/raw/legislatie_just_ro_171282.html
    annex_list = doc.get("title8_annexes")
    declared_annex_count = doc.get("annex_count")
    if not isinstance(annex_list, list):
        errors.append({"scope": "title8_annexes", "reason": "missing_title8_annexes_list"})
        annex_list = []
    elif len(annex_list) != 2 or declared_annex_count != 2:
        errors.append(
            {
                "scope": "title8_annexes",
                "reason": "annex_count_mismatch",
                "expected": 2,
                "actual_len": len(annex_list),
                "declared_annex_count": declared_annex_count,
            }
        )

    if not RAW_HTML.is_file():
        errors.append({"scope": "title8_annexes", "reason": "missing_raw_html", "path": str(RAW_HTML)})
        raw_html_bytes = b""
        raw_html_sha = ""
    else:
        raw_html_bytes = RAW_HTML.read_bytes()
        raw_html_sha = hashlib.sha256(raw_html_bytes).hexdigest()

    for idx, ax in enumerate(annex_list):
        if not isinstance(ax, dict):
            errors.append({"scope": "title8_annexes", "index": idx, "reason": "invalid_annex_entry"})
            continue
        annex_id = str(ax.get("annex_id") or f"annex_{idx}")
        dom_id = str(ax.get("dom_id") or "")
        annexes_checked += 1
        b_start = ax.get("byte_start")
        b_end = ax.get("byte_end")
        expected_span_sha = str(ax.get("span_sha256") or "").lower()
        expected_text_sha = str(ax.get("normalized_text_sha256") or "").lower()
        declared_src_sha = str(ax.get("source_raw_html_sha256") or "").lower()

        if raw_html_sha and declared_src_sha != raw_html_sha:
            errors.append(
                {
                    "scope": "title8_annexes",
                    "annex_id": annex_id,
                    "reason": "source_raw_html_sha256_mismatch",
                    "expected": declared_src_sha,
                    "actual": raw_html_sha,
                }
            )
        if not isinstance(b_start, int) or not isinstance(b_end, int) or b_start < 0 or b_end > len(raw_html_bytes) or b_start >= b_end:
            errors.append(
                {
                    "scope": "title8_annexes",
                    "annex_id": annex_id,
                    "reason": "invalid_byte_span",
                    "byte_start": b_start,
                    "byte_end": b_end,
                    "raw_html_len": len(raw_html_bytes),
                }
            )
        else:
            actual_span_sha = hashlib.sha256(raw_html_bytes[b_start:b_end]).hexdigest()
            if not HEX64_RE.match(expected_span_sha) or actual_span_sha != expected_span_sha:
                errors.append(
                    {
                        "scope": "title8_annexes",
                        "annex_id": annex_id,
                        "reason": "span_sha256_mismatch",
                        "expected": expected_span_sha,
                        "actual": actual_span_sha,
                    }
                )
            else:
                annexes_span_ok += 1

        norm_txt = ax.get("normalized_text")
        if isinstance(norm_txt, str) and norm_txt.strip():
            actual_text_sha = sha256_normalize_v1(norm_txt)
            if not HEX64_RE.match(expected_text_sha) or actual_text_sha != expected_text_sha:
                errors.append(
                    {
                        "scope": "title8_annexes",
                        "annex_id": annex_id,
                        "reason": "normalized_text_sha256_mismatch",
                        "expected": expected_text_sha,
                        "actual": actual_text_sha,
                    }
                )
            else:
                annexes_text_ok += 1
        else:
            errors.append({"scope": "title8_annexes", "annex_id": annex_id, "reason": "missing_normalized_text"})

        if HEX64_RE.match(expected_span_sha):
            expected_lean_digests.append({"kind": "annex_span_sha256", "id": annex_id, "sha256": expected_span_sha})
        if HEX64_RE.match(expected_text_sha):
            expected_lean_digests.append({"kind": "annex_text_sha256", "id": annex_id, "sha256": expected_text_sha})

        expected_annexes_by_id[annex_id] = {
            "annex_id": annex_id,
            "dom_id": dom_id,
            "byte_start": b_start,
            "byte_end": b_end,
            "span_sha256": expected_span_sha,
            "text_sha256": expected_text_sha,
        }

    # 3. Verify all 24 INS IPC monthly raw HTML rows + exact sums + regenerated canonical series SHA-256
    ins_doc = doc.get("ins_cpi_2026")
    if not isinstance(ins_doc, dict):
        errors.append({"scope": "ins_cpi_2026", "reason": "missing_ins_cpi_2026"})
    else:
        ins_res = _verify_ins_cpi_2026_block(ins_doc, "ins_cpi_2026", raw_dir_resolved, errors)
        ins_months_checked = ins_res["months_checked"]
        ins_raw_ok = ins_res["raw_ok"]
        ins_html_rows_ok = ins_res["html_rows_bound_ok"]
        ins_rebuilt_ok = ins_res["rebuilt_ok"]
        ins_series_ok = ins_res["series_ok"]
        if HEX64_RE.match(ins_res["series_sha256"]):
            expected_lean_digests.append(
                {"kind": "ins_cpi_series_sha256", "id": "ins_cpi_2026", "sha256": ins_res["series_sha256"]}
            )
        expected_ins = {
            "series_sha256": ins_res["series_sha256"],
            "ref_sum": ins_res["ref_sum"],
            "cur_sum": ins_res["cur_sum"],
            "factor_bps": ins_res["factor_bps"],
        }

    # 3b. Cross-verify data/processed/batch_b_title8.json INS monthly CPI block against the same 24 raw HTML rows
    if not title8_json_path.is_file():
        errors.append({"scope": "batch_b_title8_ins_cpi_2026", "reason": "missing_file", "path": str(title8_json_path)})
    else:
        try:
            t8_doc = json.loads(title8_json_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_b_title8_ins_cpi_2026", "reason": "invalid_json", "error": str(exc)})
            t8_doc = {}
        t8_cpi_tbl = t8_doc.get("cpi_and_mf_table") if isinstance(t8_doc.get("cpi_and_mf_table"), dict) else {}
        t8_ins_doc = t8_cpi_tbl.get("ins_monthly_cpi_2026")
        if not isinstance(t8_ins_doc, dict):
            errors.append({"scope": "batch_b_title8_ins_cpi_2026", "reason": "missing_ins_monthly_cpi_2026"})
        else:
            t8_ins_res = _verify_ins_cpi_2026_block(
                t8_ins_doc, "batch_b_title8_ins_cpi_2026", raw_dir_resolved, errors
            )
            t8_ins_months_checked = t8_ins_res["months_checked"]
            t8_ins_html_rows_ok = t8_ins_res["html_rows_bound_ok"]
            t8_ins_ok = t8_ins_res["series_ok"]
            if expected_ins and (
                t8_ins_res["series_sha256"] != expected_ins["series_sha256"]
                or t8_ins_res["ref_sum"] != expected_ins["ref_sum"]
                or t8_ins_res["cur_sum"] != expected_ins["cur_sum"]
                or t8_ins_res["factor_bps"] != expected_ins["factor_bps"]
            ):
                t8_ins_ok = False
                errors.append(
                    {
                        "scope": "batch_b_title8_ins_cpi_2026",
                        "reason": "title8_vs_batch_b_acts_ins_mismatch",
                        "batch_b_acts": expected_ins,
                        "batch_b_title8": {
                            "series_sha256": t8_ins_res["series_sha256"],
                            "ref_sum": t8_ins_res["ref_sum"],
                            "cur_sum": t8_ins_res["cur_sum"],
                            "factor_bps": t8_ins_res["factor_bps"],
                        },
                    }
                )

    # 4. Structurally parse and bind EVERY record in RoFiscal/BatchB/Provenance.lean
    lean_exists = prov_path.is_file()
    lean_missing_digests: list[dict[str, str]] = []
    lean_matched_count = 0
    lean_act_records_parsed = 0
    lean_act_records_verified = 0
    lean_annex_records_parsed = 0
    lean_annex_records_verified = 0
    lean_ins_verified = False

    if not lean_exists:
        errors.append(
            {
                "scope": "batch_b_provenance_lean",
                "reason": "missing_file",
                "path": str(prov_path),
            }
        )
    else:
        prov_src = prov_path.read_text(encoding="utf-8")
        lean_act_list, lean_annex_list, lean_ins_scalars, parse_errs = parse_batch_b_provenance_lean(prov_src)
        errors.extend(parse_errs)
        lean_act_records_parsed = len(lean_act_list)
        lean_annex_records_parsed = len(lean_annex_list)

        # Bind batchBActPins (19 records)
        lean_acts_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_act_list:
            aid = rec["actId"]
            if aid in lean_acts_by_id:
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "batchBActPins",
                        "act_id": aid,
                        "reason": "duplicate_act_id",
                    }
                )
                continue
            lean_acts_by_id[aid] = rec

        for aid in sorted(set(expected_acts_by_id) - set(lean_acts_by_id)):
            errors.append(
                {
                    "scope": "batch_b_provenance_lean",
                    "record_kind": "batchBActPins",
                    "act_id": aid,
                    "reason": "missing_act_record",
                }
            )
            exp = expected_acts_by_id[aid]
            if HEX64_RE.match(exp["raw_sha256"]):
                lean_missing_digests.append({"kind": "act_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})
            if HEX64_RE.match(exp["key_extract_sha256"]):
                lean_missing_digests.append(
                    {"kind": "act_key_extract_sha256", "id": aid, "sha256": exp["key_extract_sha256"]}
                )
        for aid in sorted(set(lean_acts_by_id) - set(expected_acts_by_id)):
            errors.append(
                {
                    "scope": "batch_b_provenance_lean",
                    "record_kind": "batchBActPins",
                    "act_id": aid,
                    "reason": "extra_act_record",
                }
            )

        for aid in sorted(set(expected_acts_by_id) & set(lean_acts_by_id)):
            exp = expected_acts_by_id[aid]
            got = lean_acts_by_id[aid]
            rec_ok = True

            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "batchBActPins",
                        "act_id": aid,
                        "field": "relRawPath",
                        "reason": "field_mismatch",
                        "expected": exp["rel_raw_path"],
                        "actual": got["relRawPath"],
                    }
                )

            raw_hex_ok = got["rawSha256Hex"] == exp["raw_sha256"]
            if not raw_hex_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "batchBActPins",
                        "act_id": aid,
                        "field": "rawSha256Hex",
                        "reason": "field_mismatch",
                        "expected": exp["raw_sha256"],
                        "actual": got["rawSha256Hex"],
                    }
                )

            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            raw_nat_ok = exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int
            if not raw_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "batchBActPins",
                        "act_id": aid,
                        "field": "rawSha256",
                        "reason": "field_mismatch",
                        "expected": f"0x{exp['raw_sha256']}",
                        "actual": f"0x{got['rawSha256']:064x}",
                    }
                )

            if raw_hex_ok and raw_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp["raw_sha256"]):
                lean_missing_digests.append({"kind": "act_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})

            key_hex_ok = got["keyExtractSha256Hex"] == exp["key_extract_sha256"]
            if not key_hex_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "batchBActPins",
                        "act_id": aid,
                        "field": "keyExtractSha256Hex",
                        "reason": "field_mismatch",
                        "expected": exp["key_extract_sha256"],
                        "actual": got["keyExtractSha256Hex"],
                    }
                )

            exp_key_int = int(exp["key_extract_sha256"], 16) if HEX64_RE.match(exp["key_extract_sha256"]) else -1
            key_nat_ok = exp_key_int >= 0 and got["keyExtractSha256"] == exp_key_int
            if not key_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "batchBActPins",
                        "act_id": aid,
                        "field": "keyExtractSha256",
                        "reason": "field_mismatch",
                        "expected": f"0x{exp['key_extract_sha256']}",
                        "actual": f"0x{got['keyExtractSha256']:064x}",
                    }
                )

            if key_hex_ok and key_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp["key_extract_sha256"]):
                lean_missing_digests.append(
                    {"kind": "act_key_extract_sha256", "id": aid, "sha256": exp["key_extract_sha256"]}
                )

            if rec_ok:
                lean_act_records_verified += 1

        # Bind title8AnnexPins (2 records)
        lean_annex_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_annex_list:
            axid = rec["annexId"]
            if axid in lean_annex_by_id:
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "title8AnnexPins",
                        "annex_id": axid,
                        "reason": "duplicate_annex_id",
                    }
                )
                continue
            lean_annex_by_id[axid] = rec

        for axid in sorted(set(expected_annexes_by_id) - set(lean_annex_by_id)):
            errors.append(
                {
                    "scope": "batch_b_provenance_lean",
                    "record_kind": "title8AnnexPins",
                    "annex_id": axid,
                    "reason": "missing_annex_record",
                }
            )
            exp = expected_annexes_by_id[axid]
            if HEX64_RE.match(exp["span_sha256"]):
                lean_missing_digests.append({"kind": "annex_span_sha256", "id": axid, "sha256": exp["span_sha256"]})
            if HEX64_RE.match(exp["text_sha256"]):
                lean_missing_digests.append({"kind": "annex_text_sha256", "id": axid, "sha256": exp["text_sha256"]})
        for axid in sorted(set(lean_annex_by_id) - set(expected_annexes_by_id)):
            errors.append(
                {
                    "scope": "batch_b_provenance_lean",
                    "record_kind": "title8AnnexPins",
                    "annex_id": axid,
                    "reason": "extra_annex_record",
                }
            )

        for axid in sorted(set(expected_annexes_by_id) & set(lean_annex_by_id)):
            exp = expected_annexes_by_id[axid]
            got = lean_annex_by_id[axid]
            rec_ok = True

            for lean_f, exp_k in (("domId", "dom_id"), ("byteStart", "byte_start"), ("byteEnd", "byte_end")):
                if got[lean_f] != exp[exp_k]:
                    rec_ok = False
                    errors.append(
                        {
                            "scope": "batch_b_provenance_lean",
                            "record_kind": "title8AnnexPins",
                            "annex_id": axid,
                            "field": lean_f,
                            "reason": "field_mismatch",
                            "expected": exp[exp_k],
                            "actual": got[lean_f],
                        }
                    )

            span_hex_ok = got["rawSpanSha256Hex"] == exp["span_sha256"]
            exp_span_int = int(exp["span_sha256"], 16) if HEX64_RE.match(exp["span_sha256"]) else -1
            span_nat_ok = exp_span_int >= 0 and got["rawSpanSha256"] == exp_span_int
            if not span_hex_ok or not span_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "title8AnnexPins",
                        "annex_id": axid,
                        "field": "rawSpanSha256",
                        "reason": "field_mismatch",
                        "expected": exp["span_sha256"],
                        "actual_hex": got["rawSpanSha256Hex"],
                        "actual_nat": f"0x{got['rawSpanSha256']:064x}",
                    }
                )
                if HEX64_RE.match(exp["span_sha256"]):
                    lean_missing_digests.append(
                        {"kind": "annex_span_sha256", "id": axid, "sha256": exp["span_sha256"]}
                    )
            else:
                lean_matched_count += 1

            text_hex_ok = got["textSha256Hex"] == exp["text_sha256"]
            exp_text_int = int(exp["text_sha256"], 16) if HEX64_RE.match(exp["text_sha256"]) else -1
            text_nat_ok = exp_text_int >= 0 and got["textSha256"] == exp_text_int
            if not text_hex_ok or not text_nat_ok:
                rec_ok = False
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "title8AnnexPins",
                        "annex_id": axid,
                        "field": "textSha256",
                        "reason": "field_mismatch",
                        "expected": exp["text_sha256"],
                        "actual_hex": got["textSha256Hex"],
                        "actual_nat": f"0x{got['textSha256']:064x}",
                    }
                )
                if HEX64_RE.match(exp["text_sha256"]):
                    lean_missing_digests.append(
                        {"kind": "annex_text_sha256", "id": axid, "sha256": exp["text_sha256"]}
                    )
            else:
                lean_matched_count += 1

            if rec_ok:
                lean_annex_records_verified += 1

        # Bind INS CPI 2026 scalar pins
        if expected_ins:
            exp_s_hex = expected_ins["series_sha256"]
            exp_s_int = int(exp_s_hex, 16) if HEX64_RE.match(exp_s_hex) else -1
            s_hex_ok = lean_ins_scalars["insCpi2026SeriesSha256Hex"] == exp_s_hex
            s_nat_ok = exp_s_int >= 0 and lean_ins_scalars["insCpi2026SeriesSha256"] == exp_s_int
            ref_ok = lean_ins_scalars["insCpi2026RefSum100"] == expected_ins["ref_sum"]
            cur_ok = lean_ins_scalars["insCpi2026CurSum100"] == expected_ins["cur_sum"]
            fac_ok = lean_ins_scalars["insCpi2026FactorBps"] == expected_ins["factor_bps"]
            if s_hex_ok and s_nat_ok:
                lean_matched_count += 1
            elif HEX64_RE.match(exp_s_hex):
                lean_missing_digests.append({"kind": "ins_cpi_series_sha256", "id": "ins_cpi_2026", "sha256": exp_s_hex})
            if not (s_hex_ok and s_nat_ok and ref_ok and cur_ok and fac_ok):
                errors.append(
                    {
                        "scope": "batch_b_provenance_lean",
                        "record_kind": "insCpi2026",
                        "reason": "ins_scalar_mismatch",
                        "expected": expected_ins,
                        "actual": lean_ins_scalars,
                    }
                )
            else:
                lean_ins_verified = True

    passed = (
        acts_checked == 19
        and acts_raw_ok == 19
        and acts_extract_ok == 19
        and annexes_checked == 2
        and annexes_span_ok == 2
        and annexes_text_ok == 2
        and ins_months_checked == 24
        and ins_raw_ok == 24
        and ins_html_rows_ok == 24
        and ins_rebuilt_ok
        and ins_series_ok
        and t8_ins_months_checked == 24
        and t8_ins_html_rows_ok == 24
        and t8_ins_ok
        and lean_exists
        and lean_act_records_parsed == 19
        and lean_act_records_verified == 19
        and lean_annex_records_parsed == 2
        and lean_annex_records_verified == 2
        and lean_ins_verified
        and len(expected_lean_digests) == 43
        and lean_matched_count == 43
        and len(lean_missing_digests) == 0
        and len(errors) == 0
    )
    return {
        "passed": passed,
        "acts_expected": 19,
        "acts_checked": acts_checked,
        "acts_raw_sha256_ok": acts_raw_ok,
        "acts_key_extract_sha256_ok": acts_extract_ok,
        "annexes_expected": 2,
        "annexes_checked": annexes_checked,
        "annexes_span_sha256_ok": annexes_span_ok,
        "annexes_text_sha256_ok": annexes_text_ok,
        "ins_cpi_months_expected": 24,
        "ins_cpi_months_checked": ins_months_checked,
        "ins_cpi_raw_sha256_ok": ins_raw_ok,
        "ins_cpi_html_rows_bound_ok": ins_html_rows_ok,
        "ins_cpi_canonical_series_rebuilt_ok": ins_rebuilt_ok,
        "ins_cpi_series_verified": ins_series_ok,
        "batch_b_title8_ins_cpi_months_checked": t8_ins_months_checked,
        "batch_b_title8_ins_cpi_html_rows_bound_ok": t8_ins_html_rows_ok,
        "batch_b_title8_ins_cpi_verified": t8_ins_ok,
        "lean_provenance_path": str(prov_path),
        "lean_provenance_exists": lean_exists,
        "lean_binding_mode": "structural_record_binding",
        "lean_act_records_expected": 19,
        "lean_act_records_parsed": lean_act_records_parsed,
        "lean_act_records_verified": lean_act_records_verified,
        "lean_annex_records_expected": 2,
        "lean_annex_records_parsed": lean_annex_records_parsed,
        "lean_annex_records_verified": lean_annex_records_verified,
        "lean_ins_cpi_verified": lean_ins_verified,
        "lean_digests_expected": 43,
        "lean_digests_checked": len(expected_lean_digests),
        "lean_digests_matched": lean_matched_count,
        "lean_missing_digests": lean_missing_digests,
        "error_count": len(errors),
        "errors": errors,
    }


def _resolve_batch_c_raw_path(path_str: str) -> Path:
    """Resolve a Batch C raw_path against ROOT, re-anchoring canonical checkout suffixes (`data/raw/batch_c/...`) on relocated checkouts."""
    p = Path(path_str)
    if not p.is_absolute():
        return (ROOT / p).resolve()
    resolved = p.resolve()
    raw_dir_resolved = BATCH_C_RAW_DIR.resolve()
    if resolved.is_relative_to(raw_dir_resolved):
        return resolved
    posix = p.as_posix()
    marker = "/data/raw/batch_c/"
    if marker in posix:
        rel_suffix = posix.split(marker, 1)[1]
        if rel_suffix and ".." not in Path(rel_suffix).parts:
            return (BATCH_C_RAW_DIR / rel_suffix).resolve()
    return resolved


def _to_batch_c_repo_rel_posix(path_str: str) -> str | None:
    """Normalize a Batch C local path string to a POSIX path relative to ROOT."""
    if not path_str:
        return None
    resolved = _resolve_batch_c_raw_path(path_str)
    root_resolved = ROOT.resolve()
    if not resolved.is_relative_to(root_resolved):
        return None
    return resolved.relative_to(root_resolved).as_posix()


def _parse_lean_record_list_typed(
    clean_src: str,
    def_name: str,
    scope: str,
    required_str_fields: tuple[str, ...],
    required_nat_fields: tuple[str, ...],
    required_ymd_fields: tuple[str, ...] = (),
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Structurally parse a typed Lean `List` of `{ field := value }` records with strict literal validation."""
    parse_errors: list[dict[str, Any]] = []
    records: list[dict[str, Any]] = []
    list_body, list_err = _extract_lean_def_list_body(clean_src, def_name)
    if list_err is not None or list_body is None:
        parse_errors.append({"scope": scope, "def_name": def_name, "reason": list_err or "missing_body"})
        return records, parse_errors

    blocks, block_errs = _split_lean_record_blocks(list_body, def_name, scope=scope)
    parse_errors.extend(block_errs)
    for idx, block in enumerate(blocks):
        raw_fields, field_errs = _parse_lean_record_fields(block, def_name, idx, scope=scope)
        parse_errors.extend(field_errs)
        parsed_rec: dict[str, Any] = {"_record_index": idx}
        rec_ok = True
        for fname in required_str_fields:
            if fname not in raw_fields:
                parse_errors.append(
                    {"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "missing_required_field"}
                )
                rec_ok = False
            else:
                sval = _parse_lean_string_literal(raw_fields[fname])
                if sval is None:
                    parse_errors.append(
                        {"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "invalid_string_literal", "raw_expr": raw_fields[fname]}
                    )
                    rec_ok = False
                else:
                    parsed_rec[fname] = sval
        for fname in required_nat_fields:
            if fname not in raw_fields:
                parse_errors.append(
                    {"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "missing_required_field"}
                )
                rec_ok = False
            else:
                nval = _parse_lean_nat_literal(raw_fields[fname])
                if nval is None:
                    parse_errors.append(
                        {"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "invalid_nat_literal", "raw_expr": raw_fields[fname]}
                    )
                    rec_ok = False
                else:
                    parsed_rec[fname] = nval
        for fname in required_ymd_fields:
            if fname not in raw_fields:
                parse_errors.append(
                    {"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "missing_required_field"}
                )
                rec_ok = False
            else:
                dval = _parse_lean_ymd_literal(raw_fields[fname])
                if dval is None:
                    parse_errors.append(
                        {"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "invalid_ymd_literal", "raw_expr": raw_fields[fname]}
                    )
                    rec_ok = False
                else:
                    parsed_rec[fname] = dval
        if rec_ok:
            records.append(parsed_rec)
    return records, parse_errors


def parse_batch_c_provenance_lean(
    src: str,
) -> tuple[
    list[dict[str, Any]],
    list[dict[str, Any]],
    list[dict[str, Any]],
    list[dict[str, Any]],
    dict[str, Any],
    list[dict[str, Any]],
]:
    """Structurally parse `batchCLawPins`, `batchCSuppActPins`, `batchCFxPins`, `batchCEuDttPins`, and scalar pins from `RoFiscal/BatchC/Provenance.lean`."""
    clean = _strip_lean_comments(src)
    scope = "batch_c_provenance_lean"
    parse_errors: list[dict[str, Any]] = []

    law_records, errs = _parse_lean_record_list_typed(
        clean,
        "batchCLawPins",
        scope,
        required_str_fields=("actId", "docId", "relRawPath", "rawSha256Hex", "keyExtractSha256Hex"),
        required_nat_fields=("rawSha256", "keyExtractSha256"),
    )
    parse_errors.extend(errs)

    supp_records, errs = _parse_lean_record_list_typed(
        clean,
        "batchCSuppActPins",
        scope,
        required_str_fields=("actId", "docId", "relRawPath", "rawSha256Hex"),
        required_nat_fields=("rawSha256",),
    )
    parse_errors.extend(errs)

    fx_records, errs = _parse_lean_record_list_typed(
        clean,
        "batchCFxPins",
        scope,
        required_str_fields=("feedId", "relRawPath", "rawSha256Hex"),
        required_nat_fields=("rawSha256", "rateRon4"),
        required_ymd_fields=("rateDay",),
    )
    parse_errors.extend(errs)

    eu_dtt_records, errs = _parse_lean_record_list_typed(
        clean,
        "batchCEuDttPins",
        scope,
        required_str_fields=("pinId", "relRawPath", "rawSha256Hex"),
        required_nat_fields=("rawSha256",),
    )
    parse_errors.extend(errs)

    scalars: dict[str, Any] = {
        "batchCDttJsonSha256Hex": _extract_lean_scalar_str_def(clean, "batchCDttJsonSha256Hex"),
        "batchCDttJsonSha256": _extract_lean_scalar_nat_def(clean, "batchCDttJsonSha256"),
        "bnrEurRon2026Dec11Ron4": _extract_lean_scalar_nat_def(clean, "bnrEurRon2026Dec11Ron4"),
        "ecbEurRon2026Dec11Ron4": _extract_lean_scalar_nat_def(clean, "ecbEurRon2026Dec11Ron4"),
        "bnr2026AnnualBusinessDaysYtd": _extract_lean_scalar_nat_def(clean, "bnr2026AnnualBusinessDaysYtd"),
        "dttTotalCount": _extract_lean_scalar_nat_def(clean, "dttTotalCount"),
        "dttActiveCount": _extract_lean_scalar_nat_def(clean, "dttActiveCount"),
        "dttSuspendedCount": _extract_lean_scalar_nat_def(clean, "dttSuspendedCount"),
        "dttPinnedTreatyFilesCount": _extract_lean_scalar_nat_def(clean, "dttPinnedTreatyFilesCount"),
    }
    for k, v in scalars.items():
        if v is None:
            parse_errors.append({"scope": scope, "def_name": k, "reason": f"missing_or_invalid_scalar_{k}"})

    return law_records, supp_records, fx_records, eu_dtt_records, scalars, parse_errors


def verify_batch_c_provenance(
    provenance_lean_path: Path | None = None,
    batch_c_acts_path: Path | None = None,
    batch_c_laws_path: Path | None = None,
    batch_c_dtt_path: Path | None = None,
) -> dict[str, Any]:
    """Verify Batch C primary laws (12), 2025-2026 supplemental acts (24), live/historical FX feeds (5), ANAF DTT index + 100 individual treaty/protocol/OMAE files + 2 EUR-Lex files, live refresh zero-diff check, and structural Lean pins (57 digests)."""
    prov_path = provenance_lean_path if provenance_lean_path is not None else BATCH_C_PROVENANCE_LEAN
    acts_json_path = batch_c_acts_path if batch_c_acts_path is not None else BATCH_C_ACTS_JSON
    laws_json_path = batch_c_laws_path if batch_c_laws_path is not None else BATCH_C_LAWS_JSON
    dtt_json_path = batch_c_dtt_path if batch_c_dtt_path is not None else BATCH_C_DTT_JSON
    errors: list[dict[str, Any]] = []
    raw_dir_resolved = BATCH_C_RAW_DIR.resolve()
    expected_lean_digests: list[dict[str, str]] = []

    expected_laws_by_id: dict[str, dict[str, Any]] = {}
    expected_supp_by_id: dict[str, dict[str, Any]] = {}
    expected_fx_by_id: dict[str, dict[str, Any]] = {}
    expected_eu_dtt_by_id: dict[str, dict[str, Any]] = {}

    primary_laws_checked = 0
    primary_laws_raw_ok = 0
    primary_laws_key_extract_ok = 0
    supp_acts_checked = 0
    supp_acts_raw_ok = 0
    fx_feeds_checked = 0
    fx_feeds_raw_ok = 0
    fx_content_ok = 0
    anaf_dtt_index_ok = False
    dtt_treaties_count = 0
    dtt_active_count = 0
    dtt_suspended_count = 0
    dtt_individual_files_checked = 0
    dtt_individual_files_ok = 0
    dtt_json_sha_ok = False
    eu_social_checked = 0
    eu_social_raw_ok = 0
    live_refresh_ok = False

    if not acts_json_path.is_file():
        errors.append({"scope": "batch_c_acts", "reason": "missing_file", "path": str(acts_json_path)})
        doc: dict[str, Any] = {}
    else:
        try:
            doc = json.loads(acts_json_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_c_acts", "reason": "invalid_json", "error": str(exc)})
            doc = {}

    laws_by_id_detail: dict[str, dict[str, Any]] = {}
    if not laws_json_path.is_file():
        errors.append({"scope": "batch_c_laws", "reason": "missing_file", "path": str(laws_json_path)})
    else:
        try:
            laws_doc = json.loads(laws_json_path.read_text(encoding="utf-8"))
            for item in laws_doc.get("acts", []):
                if isinstance(item, dict) and item.get("act_id"):
                    laws_by_id_detail[str(item["act_id"])] = item
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_c_laws", "reason": "invalid_json", "error": str(exc)})

    def _verify_raw_file(scope: str, item_id: str, raw_path_str: str, expected_sha: str, expected_bytes: int | None) -> tuple[bool, str | None, bytes | None]:
        if not raw_path_str:
            errors.append({"scope": scope, "id": item_id, "reason": "missing_raw_path"})
            return False, None, None
        rel_path = _to_batch_c_repo_rel_posix(raw_path_str)
        raw_resolved = _resolve_batch_c_raw_path(raw_path_str)
        if not raw_resolved.is_relative_to(raw_dir_resolved):
            errors.append({"scope": scope, "id": item_id, "reason": "raw_path_outside_batch_c_dir", "path": raw_path_str})
            return False, rel_path, None
        if not raw_resolved.is_file():
            errors.append({"scope": scope, "id": item_id, "reason": "missing_raw_file", "path": str(raw_resolved)})
            return False, rel_path, None
        raw_bytes = raw_resolved.read_bytes()
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        if not HEX64_RE.match(expected_sha) or actual_sha != expected_sha:
            errors.append(
                {"scope": scope, "id": item_id, "reason": "raw_sha256_mismatch", "expected": expected_sha, "actual": actual_sha}
            )
            return False, rel_path, raw_bytes
        if expected_bytes is not None and len(raw_bytes) != expected_bytes:
            errors.append(
                {"scope": scope, "id": item_id, "reason": "byte_length_mismatch", "expected": expected_bytes, "actual": len(raw_bytes)}
            )
            return False, rel_path, raw_bytes
        return True, rel_path, raw_bytes

    # 1. Verify all 12 primary & companion laws on disk + key_extract normalize_v1 SHA-256
    primary_list = doc.get("primary_laws")
    if not isinstance(primary_list, list) or len(primary_list) != 12:
        errors.append(
            {"scope": "batch_c_primary_laws", "reason": "count_mismatch", "expected": 12, "actual": len(primary_list) if isinstance(primary_list, list) else None}
        )
        primary_list = primary_list if isinstance(primary_list, list) else []

    for idx, act in enumerate(primary_list):
        if not isinstance(act, dict):
            errors.append({"scope": "batch_c_primary_laws", "index": idx, "reason": "invalid_entry"})
            continue
        act_id = str(act.get("act_id") or f"law_{idx}")
        doc_id = str(act.get("doc_id") or "")
        primary_laws_checked += 1
        if act_id in expected_laws_by_id:
            errors.append({"scope": "batch_c_primary_laws", "act_id": act_id, "reason": "duplicate_act_id"})
        expected_raw_sha = str(act.get("raw_sha256") or "").lower()
        expected_key_sha = str(act.get("key_extract_sha256") or "").lower()
        expected_bytes = act.get("byte_length") if isinstance(act.get("byte_length"), int) else None
        raw_ok, rel_path, _ = _verify_raw_file("batch_c_primary_laws", act_id, str(act.get("raw_path") or ""), expected_raw_sha, expected_bytes)
        if raw_ok:
            primary_laws_raw_ok += 1

        detail = laws_by_id_detail.get(act_id)
        if not detail or not isinstance(detail.get("key_extracts"), dict) or not detail["key_extracts"]:
            errors.append({"scope": "batch_c_primary_laws", "act_id": act_id, "reason": "missing_key_extracts_in_batch_c_laws_json"})
        else:
            norm_parts: list[str] = []
            parts_ok = True
            for ek, ev in detail["key_extracts"].items():
                if not isinstance(ev, dict) or not isinstance(ev.get("text"), str):
                    errors.append({"scope": "batch_c_primary_laws", "act_id": act_id, "extract_key": ek, "reason": "malformed_key_extract"})
                    parts_ok = False
                    continue
                norm_txt = normalize_v1(ev["text"])
                norm_parts.append(norm_txt)
                part_sha = hashlib.sha256(norm_txt.encode("utf-8")).hexdigest()
                exp_part_sha = str(ev.get("text_sha256") or "").lower()
                if exp_part_sha and part_sha != exp_part_sha:
                    errors.append(
                        {"scope": "batch_c_primary_laws", "act_id": act_id, "extract_key": ek, "reason": "part_sha256_mismatch", "expected": exp_part_sha, "actual": part_sha}
                    )
                    parts_ok = False
            combined_sha = sha256_normalize_v1("\n\n".join(norm_parts))
            if not HEX64_RE.match(expected_key_sha) or combined_sha != expected_key_sha:
                errors.append(
                    {"scope": "batch_c_primary_laws", "act_id": act_id, "reason": "key_extract_sha256_mismatch", "expected": expected_key_sha, "actual": combined_sha}
                )
            elif parts_ok:
                primary_laws_key_extract_ok += 1

        if HEX64_RE.match(expected_raw_sha):
            expected_lean_digests.append({"kind": "law_raw_sha256", "id": act_id, "sha256": expected_raw_sha})
        if HEX64_RE.match(expected_key_sha):
            expected_lean_digests.append({"kind": "law_key_extract_sha256", "id": act_id, "sha256": expected_key_sha})

        expected_laws_by_id[act_id] = {
            "act_id": act_id,
            "doc_id": doc_id,
            "rel_raw_path": rel_path,
            "raw_sha256": expected_raw_sha,
            "key_extract_sha256": expected_key_sha,
        }

    # 2. Verify all 24 supplemental 2025-2026 acts & binding ICCJ decisions on disk
    supp_list = doc.get("supplemental_2025_2026_acts")
    if not isinstance(supp_list, list) or len(supp_list) != 24:
        errors.append(
            {"scope": "batch_c_supp_acts", "reason": "count_mismatch", "expected": 24, "actual": len(supp_list) if isinstance(supp_list, list) else None}
        )
        supp_list = supp_list if isinstance(supp_list, list) else []

    for idx, act in enumerate(supp_list):
        if not isinstance(act, dict):
            errors.append({"scope": "batch_c_supp_acts", "index": idx, "reason": "invalid_entry"})
            continue
        act_id = str(act.get("act_id") or f"supp_{idx}")
        doc_id = str(act.get("doc_id") or "")
        supp_acts_checked += 1
        if act_id in expected_supp_by_id:
            errors.append({"scope": "batch_c_supp_acts", "act_id": act_id, "reason": "duplicate_act_id"})
        expected_raw_sha = str(act.get("raw_sha256") or "").lower()
        expected_bytes = act.get("byte_length") if isinstance(act.get("byte_length"), int) else None
        raw_ok, rel_path, _ = _verify_raw_file("batch_c_supp_acts", act_id, str(act.get("raw_path") or ""), expected_raw_sha, expected_bytes)
        if raw_ok:
            supp_acts_raw_ok += 1
        if HEX64_RE.match(expected_raw_sha):
            expected_lean_digests.append({"kind": "supp_raw_sha256", "id": act_id, "sha256": expected_raw_sha})
        expected_supp_by_id[act_id] = {
            "act_id": act_id,
            "doc_id": doc_id,
            "rel_raw_path": rel_path,
            "raw_sha256": expected_raw_sha,
        }

    # 3. Verify all 5 live & historical FX feeds on disk + rate content checks
    fx_list = doc.get("fx_feeds_live_2026_12_11")
    if not isinstance(fx_list, list) or len(fx_list) != 5:
        errors.append(
            {"scope": "batch_c_fx_feeds", "reason": "count_mismatch", "expected": 5, "actual": len(fx_list) if isinstance(fx_list, list) else None}
        )
        fx_list = fx_list if isinstance(fx_list, list) else []

    for idx, feed in enumerate(fx_list):
        if not isinstance(feed, dict):
            errors.append({"scope": "batch_c_fx_feeds", "index": idx, "reason": "invalid_entry"})
            continue
        feed_id = str(feed.get("feed_id") or f"fx_{idx}")
        fx_feeds_checked += 1
        if feed_id in expected_fx_by_id:
            errors.append({"scope": "batch_c_fx_feeds", "feed_id": feed_id, "reason": "duplicate_feed_id"})
        expected_raw_sha = str(feed.get("raw_sha256") or "").lower()
        expected_bytes = feed.get("byte_length") if isinstance(feed.get("byte_length"), int) else None
        raw_ok, rel_path, raw_bytes = _verify_raw_file("batch_c_fx_feeds", feed_id, str(feed.get("raw_path") or ""), expected_raw_sha, expected_bytes)
        if raw_ok:
            fx_feeds_raw_ok += 1

        # Verify expected rate value directly from the raw FX feed payload on disk
        if raw_bytes is not None:
            raw_txt = raw_bytes.decode("utf-8", errors="replace")
            obs_date = str(feed.get("observation_date") or "")
            rate_str = str(feed.get("eur_ron") or "")
            content_ok = False
            if feed_id == "bnr_daily_2026_12_11":
                content_ok = f'date="{obs_date}"' in raw_txt and f'<Rate currency="EUR">{rate_str}</Rate>' in raw_txt
            elif feed_id == "bnr_2026_annual_ytd":
                cube_count = len(re.findall(r'<Cube\s+date="2026-\d{2}-\d{2}">', raw_txt))
                content_ok = (
                    cube_count == int(feed.get("business_days_ytd") or -1)
                    and f'date="{obs_date}"' in raw_txt
                    and f'<Rate currency="EUR">{rate_str}</Rate>' in raw_txt
                )
            elif feed_id == "bnr_2025_closing_verification":
                content_ok = f'date="{obs_date}"' in raw_txt and f'<Rate currency="EUR">{rate_str}</Rate>' in raw_txt
            elif feed_id == "ecb_daily_2026_12_11":
                content_ok = f"time='{obs_date}'" in raw_txt and f"currency='RON' rate='{rate_str}'" in raw_txt
            elif feed_id == "ecb_2018_01_18_verification":
                content_ok = obs_date in raw_txt and "4.648" in raw_txt
            if content_ok:
                fx_content_ok += 1
            else:
                errors.append({"scope": "batch_c_fx_feeds", "feed_id": feed_id, "reason": "fx_payload_rate_verification_failed"})

        if HEX64_RE.match(expected_raw_sha):
            expected_lean_digests.append({"kind": "fx_raw_sha256", "id": feed_id, "sha256": expected_raw_sha})
        expected_fx_by_id[feed_id] = {
            "feed_id": feed_id,
            "rel_raw_path": rel_path,
            "raw_sha256": expected_raw_sha,
            "rate_ron4": feed.get("eur_ron4"),
            "rate_ymd": _iso_date_to_ymd(feed.get("observation_date")),
        }

    # 4. Verify ANAF DTT index, batch_c_dtt.json (90 treaties + 100 individual files), and 2 EUR-Lex files
    dtt_sec = doc.get("dtt_and_eu_social") if isinstance(doc.get("dtt_and_eu_social"), dict) else {}
    anaf_idx = dtt_sec.get("anaf_dtt_index") if isinstance(dtt_sec.get("anaf_dtt_index"), dict) else {}
    idx_sha = str(anaf_idx.get("raw_sha256") or "").lower()
    idx_bytes = anaf_idx.get("byte_length") if isinstance(anaf_idx.get("byte_length"), int) else None
    anaf_dtt_index_ok, idx_rel, _ = _verify_raw_file("batch_c_dtt_index", "anaf_dtt_index", str(anaf_idx.get("raw_path") or ""), idx_sha, idx_bytes)
    if HEX64_RE.match(idx_sha):
        expected_lean_digests.append({"kind": "eu_dtt_raw_sha256", "id": "anaf_dtt_index", "sha256": idx_sha})
    expected_eu_dtt_by_id["anaf_dtt_index"] = {
        "pin_id": "anaf_dtt_index",
        "rel_raw_path": idx_rel,
        "raw_sha256": idx_sha,
    }

    eu_regs = dtt_sec.get("eu_social_security_regulations")
    if not isinstance(eu_regs, list) or len(eu_regs) != 2:
        errors.append(
            {"scope": "batch_c_eu_social", "reason": "count_mismatch", "expected": 2, "actual": len(eu_regs) if isinstance(eu_regs, list) else None}
        )
        eu_regs = eu_regs if isinstance(eu_regs, list) else []

    for idx, reg in enumerate(eu_regs):
        if not isinstance(reg, dict):
            errors.append({"scope": "batch_c_eu_social", "index": idx, "reason": "invalid_entry"})
            continue
        pin_id = str(reg.get("pin_id") or f"eu_{idx}")
        eu_social_checked += 1
        reg_sha = str(reg.get("raw_sha256") or "").lower()
        reg_bytes = reg.get("byte_length") if isinstance(reg.get("byte_length"), int) else None
        ok, rel_path, _ = _verify_raw_file("batch_c_eu_social", pin_id, str(reg.get("raw_path") or ""), reg_sha, reg_bytes)
        if ok:
            eu_social_raw_ok += 1
        if HEX64_RE.match(reg_sha):
            expected_lean_digests.append({"kind": "eu_dtt_raw_sha256", "id": pin_id, "sha256": reg_sha})
        expected_eu_dtt_by_id[pin_id] = {
            "pin_id": pin_id,
            "rel_raw_path": rel_path,
            "raw_sha256": reg_sha,
        }

    expected_dtt_json_sha = str(dtt_sec.get("batch_c_dtt_json_sha256") or "").lower()
    if not dtt_json_path.is_file():
        errors.append({"scope": "batch_c_dtt_json", "reason": "missing_file", "path": str(dtt_json_path)})
    else:
        dtt_bytes = dtt_json_path.read_bytes()
        actual_dtt_json_sha = hashlib.sha256(dtt_bytes).hexdigest()
        if not HEX64_RE.match(expected_dtt_json_sha) or actual_dtt_json_sha != expected_dtt_json_sha:
            errors.append(
                {"scope": "batch_c_dtt_json", "reason": "sha256_mismatch", "expected": expected_dtt_json_sha, "actual": actual_dtt_json_sha}
            )
        else:
            dtt_json_sha_ok = True
        if HEX64_RE.match(expected_dtt_json_sha):
            expected_lean_digests.append({"kind": "batch_c_dtt_json_sha256", "id": "batch_c_dtt_json", "sha256": expected_dtt_json_sha})

        try:
            dtt_doc = json.loads(dtt_bytes.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_c_dtt_json", "reason": "invalid_json", "error": str(exc)})
            dtt_doc = {}

        treaties = dtt_doc.get("treaties") if isinstance(dtt_doc.get("treaties"), list) else []
        dtt_treaties_count = len(treaties)
        suspended_isos: list[str] = []
        seen_treaty_files: set[str] = set()
        for t in treaties:
            if not isinstance(t, dict):
                errors.append({"scope": "batch_c_dtt_treaties", "reason": "invalid_treaty_entry"})
                continue
            iso2 = str(t.get("iso2") or "")
            status = str(t.get("status") or "")
            if status == "active":
                dtt_active_count += 1
            elif status == "suspended":
                dtt_suspended_count += 1
                suspended_isos.append(iso2)
            else:
                errors.append({"scope": "batch_c_dtt_treaties", "iso2": iso2, "reason": f"unknown_status:{status}"})

            # Verify primary treaty file
            t_raw = str(t.get("raw_file") or "")
            t_sha = str(t.get("raw_sha256") or "").lower()
            if t_raw and t_raw not in seen_treaty_files:
                seen_treaty_files.add(t_raw)
                dtt_individual_files_checked += 1
                ok, _, _ = _verify_raw_file("batch_c_dtt_treaty_file", iso2, t_raw, t_sha, None)
                if ok:
                    dtt_individual_files_ok += 1

            # Verify amending protocol files
            for pidx, pr in enumerate(t.get("amending_protocols") or []):
                if not isinstance(pr, dict):
                    continue
                pr_raw = str(pr.get("raw_file") or "")
                pr_sha = str(pr.get("raw_sha256") or "").lower()
                if pr_raw and pr_raw not in seen_treaty_files:
                    seen_treaty_files.add(pr_raw)
                    dtt_individual_files_checked += 1
                    ok, _, _ = _verify_raw_file("batch_c_dtt_protocol_file", f"{iso2}_proto_{pidx}", pr_raw, pr_sha, None)
                    if ok:
                        dtt_individual_files_ok += 1

            # Verify OMAE suspension order files (BY, RU)
            so_raw = str(t.get("suspension_order_file") or "")
            so_sha = str(t.get("suspension_order_sha256") or "").lower()
            if so_raw and so_raw not in seen_treaty_files:
                seen_treaty_files.add(so_raw)
                dtt_individual_files_checked += 1
                ok, _, _ = _verify_raw_file("batch_c_dtt_suspension_file", f"{iso2}_omae", so_raw, so_sha, None)
                if ok:
                    dtt_individual_files_ok += 1

        if dtt_treaties_count != 90 or dtt_active_count != 88 or dtt_suspended_count != 2 or sorted(suspended_isos) != ["BY", "RU"]:
            errors.append(
                {
                    "scope": "batch_c_dtt_treaties",
                    "reason": "treaty_count_or_suspended_mismatch",
                    "total": dtt_treaties_count,
                    "active": dtt_active_count,
                    "suspended": dtt_suspended_count,
                    "suspended_isos": sorted(suspended_isos),
                }
            )
        if dtt_individual_files_checked != 100:
            errors.append(
                {
                    "scope": "batch_c_dtt_treaty_file",
                    "reason": "pinned_treaty_file_count_mismatch",
                    "expected": 100,
                    "actual": dtt_individual_files_checked,
                }
            )

    # 5. Verify live_refresh_2026_12_11 zero statutory diffs + live check files on disk
    live_ref = doc.get("live_refresh_2026_12_11") if isinstance(doc.get("live_refresh_2026_12_11"), dict) else {}
    cf_ref = live_ref.get("legea_227_2015_171282") if isinstance(live_ref.get("legea_227_2015_171282"), dict) else {}
    norme_ref = live_ref.get("hg_1_2016_norme_174823") if isinstance(live_ref.get("hg_1_2016_norme_174823"), dict) else {}
    cf_live_ok, _, _ = _verify_raw_file(
        "batch_c_live_refresh", "live_check_171282", str(cf_ref.get("live_raw_path") or ""), str(cf_ref.get("live_raw_sha256") or "").lower(), None
    )
    norme_live_ok, _, _ = _verify_raw_file(
        "batch_c_live_refresh", "live_check_174823", str(norme_ref.get("live_raw_path") or ""), str(norme_ref.get("live_raw_sha256") or "").lower(), None
    )
    live_refresh_ok = (
        live_ref.get("overall_statutory_text_changed") is False
        and cf_ref.get("statutory_text_identical") is True
        and cf_ref.get("changed_article_count") == 0
        and cf_ref.get("changed_paragraph_count") == 0
        and norme_ref.get("statutory_text_identical") is True
        and norme_ref.get("changed_article_count") == 0
        and norme_ref.get("changed_paragraph_count") == 0
        and HEX64_RE.match(str(cf_ref.get("normalized_text_sha256") or "").lower()) is not None
        and HEX64_RE.match(str(norme_ref.get("normalized_text_sha256") or "").lower()) is not None
        and cf_live_ok
        and norme_live_ok
    )
    if not live_refresh_ok:
        errors.append({"scope": "batch_c_live_refresh", "reason": "live_refresh_verification_failed"})

    # 6. Structurally parse and bind EVERY record and scalar in RoFiscal/BatchC/Provenance.lean
    lean_exists = prov_path.is_file()
    lean_missing_digests: list[dict[str, str]] = []
    lean_matched_count = 0
    lean_law_records_parsed = 0
    lean_law_records_verified = 0
    lean_supp_records_parsed = 0
    lean_supp_records_verified = 0
    lean_fx_records_parsed = 0
    lean_fx_records_verified = 0
    lean_eu_dtt_records_parsed = 0
    lean_eu_dtt_records_verified = 0
    lean_scalars_verified = False

    if not lean_exists:
        errors.append({"scope": "batch_c_provenance_lean", "reason": "missing_file", "path": str(prov_path)})
    else:
        prov_src = prov_path.read_text(encoding="utf-8")
        (
            lean_law_list,
            lean_supp_list,
            lean_fx_list,
            lean_eu_dtt_list,
            lean_scalars,
            parse_errs,
        ) = parse_batch_c_provenance_lean(prov_src)
        errors.extend(parse_errs)
        lean_law_records_parsed = len(lean_law_list)
        lean_supp_records_parsed = len(lean_supp_list)
        lean_fx_records_parsed = len(lean_fx_list)
        lean_eu_dtt_records_parsed = len(lean_eu_dtt_list)

        # 6a. Bind batchCLawPins (12 records, 24 digests)
        lean_laws_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_law_list:
            aid = rec["actId"]
            if aid in lean_laws_by_id:
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "reason": "duplicate_act_id"})
                continue
            lean_laws_by_id[aid] = rec
        for aid in sorted(set(expected_laws_by_id) - set(lean_laws_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "reason": "missing_law_record"})
            exp = expected_laws_by_id[aid]
            lean_missing_digests.append({"kind": "law_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})
            lean_missing_digests.append({"kind": "law_key_extract_sha256", "id": aid, "sha256": exp["key_extract_sha256"]})
        for aid in sorted(set(lean_laws_by_id) - set(expected_laws_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "reason": "extra_law_record"})
        for aid in sorted(set(expected_laws_by_id) & set(lean_laws_by_id)):
            exp = expected_laws_by_id[aid]
            got = lean_laws_by_id[aid]
            rec_ok = True
            if got["docId"] != exp["doc_id"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "field": "docId", "reason": "field_mismatch", "expected": exp["doc_id"], "actual": got["docId"]})
            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "field": "relRawPath", "reason": "field_mismatch", "expected": exp["rel_raw_path"], "actual": got["relRawPath"]})
            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            if got["rawSha256Hex"] == exp["raw_sha256"] and exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int:
                lean_matched_count += 1
            else:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "field": "rawSha256", "reason": "field_mismatch", "expected": exp["raw_sha256"], "actual": got["rawSha256Hex"]})
                lean_missing_digests.append({"kind": "law_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})
            exp_key_int = int(exp["key_extract_sha256"], 16) if HEX64_RE.match(exp["key_extract_sha256"]) else -1
            if got["keyExtractSha256Hex"] == exp["key_extract_sha256"] and exp_key_int >= 0 and got["keyExtractSha256"] == exp_key_int:
                lean_matched_count += 1
            else:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCLawPins", "act_id": aid, "field": "keyExtractSha256", "reason": "field_mismatch", "expected": exp["key_extract_sha256"], "actual": got["keyExtractSha256Hex"]})
                lean_missing_digests.append({"kind": "law_key_extract_sha256", "id": aid, "sha256": exp["key_extract_sha256"]})
            if rec_ok:
                lean_law_records_verified += 1

        # 6b. Bind batchCSuppActPins (24 records, 24 digests)
        lean_supp_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_supp_list:
            aid = rec["actId"]
            if aid in lean_supp_by_id:
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCSuppActPins", "act_id": aid, "reason": "duplicate_act_id"})
                continue
            lean_supp_by_id[aid] = rec
        for aid in sorted(set(expected_supp_by_id) - set(lean_supp_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCSuppActPins", "act_id": aid, "reason": "missing_supp_record"})
            lean_missing_digests.append({"kind": "supp_raw_sha256", "id": aid, "sha256": expected_supp_by_id[aid]["raw_sha256"]})
        for aid in sorted(set(lean_supp_by_id) - set(expected_supp_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCSuppActPins", "act_id": aid, "reason": "extra_supp_record"})
        for aid in sorted(set(expected_supp_by_id) & set(lean_supp_by_id)):
            exp = expected_supp_by_id[aid]
            got = lean_supp_by_id[aid]
            rec_ok = True
            if got["docId"] != exp["doc_id"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCSuppActPins", "act_id": aid, "field": "docId", "reason": "field_mismatch", "expected": exp["doc_id"], "actual": got["docId"]})
            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCSuppActPins", "act_id": aid, "field": "relRawPath", "reason": "field_mismatch", "expected": exp["rel_raw_path"], "actual": got["relRawPath"]})
            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            if got["rawSha256Hex"] == exp["raw_sha256"] and exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int:
                lean_matched_count += 1
            else:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCSuppActPins", "act_id": aid, "field": "rawSha256", "reason": "field_mismatch", "expected": exp["raw_sha256"], "actual": got["rawSha256Hex"]})
                lean_missing_digests.append({"kind": "supp_raw_sha256", "id": aid, "sha256": exp["raw_sha256"]})
            if rec_ok:
                lean_supp_records_verified += 1

        # 6c. Bind batchCFxPins (5 records, 5 digests)
        lean_fx_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_fx_list:
            fid = rec["feedId"]
            if fid in lean_fx_by_id:
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "reason": "duplicate_feed_id"})
                continue
            lean_fx_by_id[fid] = rec
        for fid in sorted(set(expected_fx_by_id) - set(lean_fx_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "reason": "missing_fx_record"})
            lean_missing_digests.append({"kind": "fx_raw_sha256", "id": fid, "sha256": expected_fx_by_id[fid]["raw_sha256"]})
        for fid in sorted(set(lean_fx_by_id) - set(expected_fx_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "reason": "extra_fx_record"})
        for fid in sorted(set(expected_fx_by_id) & set(lean_fx_by_id)):
            exp = expected_fx_by_id[fid]
            got = lean_fx_by_id[fid]
            rec_ok = True
            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "field": "relRawPath", "reason": "field_mismatch", "expected": exp["rel_raw_path"], "actual": got["relRawPath"]})
            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            if got["rawSha256Hex"] == exp["raw_sha256"] and exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int:
                lean_matched_count += 1
            else:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "field": "rawSha256", "reason": "field_mismatch", "expected": exp["raw_sha256"], "actual": got["rawSha256Hex"]})
                lean_missing_digests.append({"kind": "fx_raw_sha256", "id": fid, "sha256": exp["raw_sha256"]})
            if got["rateRon4"] != exp["rate_ron4"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "field": "rateRon4", "reason": "field_mismatch", "expected": exp["rate_ron4"], "actual": got["rateRon4"]})
            if exp["rate_ymd"] is None or got["rateDay"] != exp["rate_ymd"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCFxPins", "feed_id": fid, "field": "rateDay", "reason": "field_mismatch", "expected": list(exp["rate_ymd"]) if exp["rate_ymd"] else None, "actual": list(got["rateDay"])})
            if rec_ok:
                lean_fx_records_verified += 1

        # 6d. Bind batchCEuDttPins (3 records, 3 digests)
        lean_eu_dtt_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_eu_dtt_list:
            pid = rec["pinId"]
            if pid in lean_eu_dtt_by_id:
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCEuDttPins", "pin_id": pid, "reason": "duplicate_pin_id"})
                continue
            lean_eu_dtt_by_id[pid] = rec
        for pid in sorted(set(expected_eu_dtt_by_id) - set(lean_eu_dtt_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCEuDttPins", "pin_id": pid, "reason": "missing_eu_dtt_record"})
            lean_missing_digests.append({"kind": "eu_dtt_raw_sha256", "id": pid, "sha256": expected_eu_dtt_by_id[pid]["raw_sha256"]})
        for pid in sorted(set(lean_eu_dtt_by_id) - set(expected_eu_dtt_by_id)):
            errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCEuDttPins", "pin_id": pid, "reason": "extra_eu_dtt_record"})
        for pid in sorted(set(expected_eu_dtt_by_id) & set(lean_eu_dtt_by_id)):
            exp = expected_eu_dtt_by_id[pid]
            got = lean_eu_dtt_by_id[pid]
            rec_ok = True
            if got["relRawPath"] != exp["rel_raw_path"]:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCEuDttPins", "pin_id": pid, "field": "relRawPath", "reason": "field_mismatch", "expected": exp["rel_raw_path"], "actual": got["relRawPath"]})
            exp_raw_int = int(exp["raw_sha256"], 16) if HEX64_RE.match(exp["raw_sha256"]) else -1
            if got["rawSha256Hex"] == exp["raw_sha256"] and exp_raw_int >= 0 and got["rawSha256"] == exp_raw_int:
                lean_matched_count += 1
            else:
                rec_ok = False
                errors.append({"scope": "batch_c_provenance_lean", "record_kind": "batchCEuDttPins", "pin_id": pid, "field": "rawSha256", "reason": "field_mismatch", "expected": exp["raw_sha256"], "actual": got["rawSha256Hex"]})
                lean_missing_digests.append({"kind": "eu_dtt_raw_sha256", "id": pid, "sha256": exp["raw_sha256"]})
            if rec_ok:
                lean_eu_dtt_records_verified += 1

        # 6e. Bind batchCDttJsonSha256 + key statutory scalar counts/rates (1 digest + scalars)
        exp_dtt_int = int(expected_dtt_json_sha, 16) if HEX64_RE.match(expected_dtt_json_sha) else -1
        dtt_hex_ok = lean_scalars["batchCDttJsonSha256Hex"] == expected_dtt_json_sha
        dtt_nat_ok = exp_dtt_int >= 0 and lean_scalars["batchCDttJsonSha256"] == exp_dtt_int
        if dtt_hex_ok and dtt_nat_ok:
            lean_matched_count += 1
        elif HEX64_RE.match(expected_dtt_json_sha):
            lean_missing_digests.append({"kind": "batch_c_dtt_json_sha256", "id": "batch_c_dtt_json", "sha256": expected_dtt_json_sha})

        scalars_ok = (
            dtt_hex_ok
            and dtt_nat_ok
            and lean_scalars["bnrEurRon2026Dec11Ron4"] == 53496
            and lean_scalars["ecbEurRon2026Dec11Ron4"] == 53491
            and lean_scalars["bnr2026AnnualBusinessDaysYtd"] == 237
            and lean_scalars["dttTotalCount"] == 90
            and lean_scalars["dttActiveCount"] == 88
            and lean_scalars["dttSuspendedCount"] == 2
            and lean_scalars["dttPinnedTreatyFilesCount"] == 100
        )
        if not scalars_ok:
            errors.append(
                {
                    "scope": "batch_c_provenance_lean",
                    "record_kind": "batchCScalars",
                    "reason": "scalar_mismatch",
                    "expected_dtt_json_sha256": expected_dtt_json_sha,
                    "actual": lean_scalars,
                }
            )
        else:
            lean_scalars_verified = True

    total_raw_files_verified = (
        primary_laws_raw_ok
        + supp_acts_raw_ok
        + fx_feeds_raw_ok
        + (1 if anaf_dtt_index_ok else 0)
        + dtt_individual_files_ok
        + eu_social_raw_ok
    )
    passed = (
        primary_laws_checked == 12
        and primary_laws_raw_ok == 12
        and primary_laws_key_extract_ok == 12
        and supp_acts_checked == 24
        and supp_acts_raw_ok == 24
        and fx_feeds_checked == 5
        and fx_feeds_raw_ok == 5
        and fx_content_ok == 5
        and anaf_dtt_index_ok
        and dtt_json_sha_ok
        and dtt_treaties_count == 90
        and dtt_active_count == 88
        and dtt_suspended_count == 2
        and dtt_individual_files_checked == 100
        and dtt_individual_files_ok == 100
        and eu_social_checked == 2
        and eu_social_raw_ok == 2
        and total_raw_files_verified == 144
        and live_refresh_ok
        and lean_exists
        and lean_law_records_parsed == 12
        and lean_law_records_verified == 12
        and lean_supp_records_parsed == 24
        and lean_supp_records_verified == 24
        and lean_fx_records_parsed == 5
        and lean_fx_records_verified == 5
        and lean_eu_dtt_records_parsed == 3
        and lean_eu_dtt_records_verified == 3
        and lean_scalars_verified
        and len(expected_lean_digests) == 57
        and lean_matched_count == 57
        and len(lean_missing_digests) == 0
        and len(errors) == 0
    )
    return {
        "passed": passed,
        "primary_laws_expected": 12,
        "primary_laws_checked": primary_laws_checked,
        "primary_laws_raw_sha256_ok": primary_laws_raw_ok,
        "primary_laws_key_extract_sha256_ok": primary_laws_key_extract_ok,
        "supplemental_acts_expected": 24,
        "supplemental_acts_checked": supp_acts_checked,
        "supplemental_acts_raw_sha256_ok": supp_acts_raw_ok,
        "fx_feeds_expected": 5,
        "fx_feeds_checked": fx_feeds_checked,
        "fx_feeds_raw_sha256_ok": fx_feeds_raw_ok,
        "fx_feeds_payload_verified": fx_content_ok,
        "anaf_dtt_index_raw_sha256_ok": anaf_dtt_index_ok,
        "dtt_json_sha256_ok": dtt_json_sha_ok,
        "dtt_treaties_total": dtt_treaties_count,
        "dtt_treaties_active": dtt_active_count,
        "dtt_treaties_suspended": dtt_suspended_count,
        "dtt_individual_files_expected": 100,
        "dtt_individual_files_checked": dtt_individual_files_checked,
        "dtt_individual_files_raw_sha256_ok": dtt_individual_files_ok,
        "eu_social_expected": 2,
        "eu_social_checked": eu_social_checked,
        "eu_social_raw_sha256_ok": eu_social_raw_ok,
        "total_raw_files_expected": 144,
        "total_raw_files_verified": total_raw_files_verified,
        "live_refresh_2026_12_11_verified": live_refresh_ok,
        "lean_provenance_path": str(prov_path),
        "lean_provenance_exists": lean_exists,
        "lean_binding_mode": "structural_record_binding",
        "lean_law_records_expected": 12,
        "lean_law_records_parsed": lean_law_records_parsed,
        "lean_law_records_verified": lean_law_records_verified,
        "lean_supp_records_expected": 24,
        "lean_supp_records_parsed": lean_supp_records_parsed,
        "lean_supp_records_verified": lean_supp_records_verified,
        "lean_fx_records_expected": 5,
        "lean_fx_records_parsed": lean_fx_records_parsed,
        "lean_fx_records_verified": lean_fx_records_verified,
        "lean_eu_dtt_records_expected": 3,
        "lean_eu_dtt_records_parsed": lean_eu_dtt_records_parsed,
        "lean_eu_dtt_records_verified": lean_eu_dtt_records_verified,
        "lean_scalars_verified": lean_scalars_verified,
        "lean_digests_expected": 57,
        "lean_digests_checked": len(expected_lean_digests),
        "lean_digests_matched": lean_matched_count,
        "lean_missing_digests": lean_missing_digests,
        "error_count": len(errors),
        "errors": errors,
    }


def _resolve_batch_d_raw_path(path_str: str) -> Path:
    """Resolve a Batch D raw_path against ROOT, re-anchoring canonical checkout suffixes (`data/raw/batch_d/...`) on relocated checkouts."""
    p = Path(path_str)
    if not p.is_absolute():
        return (ROOT / p).resolve()
    resolved = p.resolve()
    raw_dir_resolved = BATCH_D_RAW_DIR.resolve()
    if resolved.is_relative_to(raw_dir_resolved):
        return resolved
    posix = p.as_posix()
    marker = "/data/raw/batch_d/"
    if marker in posix:
        rel_suffix = posix.split(marker, 1)[1]
        if rel_suffix and ".." not in Path(rel_suffix).parts:
            return (BATCH_D_RAW_DIR / rel_suffix).resolve()
    return resolved


def _to_batch_d_repo_rel_posix(path_str: str) -> str | None:
    if not path_str:
        return None
    resolved = _resolve_batch_d_raw_path(path_str)
    root_resolved = ROOT.resolve()
    if not resolved.is_relative_to(root_resolved):
        return None
    return resolved.relative_to(root_resolved).as_posix()


def _parse_lean_bool_literal(expr: str) -> bool | None:
    s = expr.strip()
    if s == "true":
        return True
    if s == "false":
        return False
    return None


def parse_batch_d_provenance_lean(
    src: str,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any], list[dict[str, Any]]]:
    """Structurally parse `batchDLawPins`, `batchDArticlePins`, and repealed canonical scalars from `RoFiscal/BatchD/Provenance.lean`."""
    clean = _strip_lean_comments(src)
    scope = "batch_d_provenance_lean"
    parse_errors: list[dict[str, Any]] = []
    scalars: dict[str, Any] = {}

    def _parse_list(
        def_name: str,
        str_fields: tuple[str, ...],
        nat_fields: tuple[str, ...],
        bool_fields: tuple[str, ...],
    ) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        body, err = _extract_lean_def_list_body(clean, def_name)
        if err is not None or body is None:
            parse_errors.append({"scope": scope, "def_name": def_name, "reason": err or "missing_body"})
            return out
        blocks, block_errs = _split_lean_record_blocks(body, def_name, scope=scope)
        parse_errors.extend(block_errs)
        for idx, block in enumerate(blocks):
            raw_fields, field_errs = _parse_lean_record_fields(block, def_name, idx, scope=scope)
            parse_errors.extend(field_errs)
            rec: dict[str, Any] = {"_record_index": idx}
            ok = True
            for fname in str_fields:
                if fname not in raw_fields:
                    parse_errors.append({"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "missing_required_field"})
                    ok = False
                else:
                    sval = _parse_lean_string_literal(raw_fields[fname])
                    if sval is None:
                        parse_errors.append({"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "invalid_string_literal"})
                        ok = False
                    else:
                        rec[fname] = sval
            for fname in nat_fields:
                if fname not in raw_fields:
                    parse_errors.append({"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "missing_required_field"})
                    ok = False
                else:
                    nval = _parse_lean_nat_literal(raw_fields[fname])
                    if nval is None:
                        parse_errors.append({"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "invalid_nat_literal"})
                        ok = False
                    else:
                        rec[fname] = nval
            for fname in bool_fields:
                if fname not in raw_fields:
                    parse_errors.append({"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "missing_required_field"})
                    ok = False
                else:
                    bval = _parse_lean_bool_literal(raw_fields[fname])
                    if bval is None:
                        parse_errors.append({"scope": scope, "def_name": def_name, "record_index": idx, "field": fname, "reason": "invalid_bool_literal"})
                        ok = False
                    else:
                        rec[fname] = bval
            if ok:
                out.append(rec)
        return out

    law_records = _parse_list(
        "batchDLawPins",
        ("actId", "docId", "label", "consolidatedAsOf", "relRawPath", "rawSha256Hex", "keyExtractSha256Hex"),
        ("rawSha256", "keyExtractSha256"),
        (),
    )
    art_records = _parse_list(
        "batchDArticlePins",
        ("pinId", "actId", "docId", "desig", "domId", "textSha256Hex"),
        ("textSha256",),
        ("repealed",),
    )

    m_hex = re.search(r'\bdef\s+repealedAbrogatSha256Hex\s*:\s*String\s*:=\s*"([^"]+)"', clean)
    if m_hex:
        scalars["repealedAbrogatSha256Hex"] = m_hex.group(1)
    else:
        parse_errors.append({"scope": scope, "def_name": "repealedAbrogatSha256Hex", "reason": "missing_scalar"})

    m_nat = re.search(r"\bdef\s+repealedAbrogatSha256\s*:\s*Nat\s*:=\s*(0[xX][0-9a-fA-F]+|\d+)", clean)
    if m_nat:
        scalars["repealedAbrogatSha256"] = _parse_lean_nat_literal(m_nat.group(1))
    else:
        parse_errors.append({"scope": scope, "def_name": "repealedAbrogatSha256", "reason": "missing_scalar"})

    return law_records, art_records, scalars, parse_errors


def verify_batch_d_provenance(
    provenance_lean_path: Path | None = None,
    batch_d_acts_path: Path | None = None,
    batch_d_laws_path: Path | None = None,
) -> dict[str, Any]:
    """Gate 11: Verify all 9 Batch D raw files, batch_d_acts.json, batch_d_laws.json (9 key extracts + 39 article pins), and RoFiscal/BatchD/Provenance.lean."""
    prov_path = provenance_lean_path if provenance_lean_path is not None else BATCH_D_PROVENANCE_LEAN
    acts_json_path = batch_d_acts_path if batch_d_acts_path is not None else BATCH_D_ACTS_JSON
    laws_json_path = batch_d_laws_path if batch_d_laws_path is not None else BATCH_D_LAWS_JSON
    errors: list[dict[str, Any]] = []
    raw_dir_resolved = BATCH_D_RAW_DIR.resolve()

    acts_doc: dict[str, Any] = {}
    if not acts_json_path.is_file():
        errors.append({"scope": "batch_d_acts", "reason": "missing_file", "path": str(acts_json_path)})
    else:
        try:
            acts_doc = json.loads(acts_json_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_d_acts", "reason": "invalid_json", "error": str(exc)})

    laws_by_id: dict[str, dict[str, Any]] = {}
    if not laws_json_path.is_file():
        errors.append({"scope": "batch_d_laws", "reason": "missing_file", "path": str(laws_json_path)})
    else:
        try:
            laws_doc = json.loads(laws_json_path.read_text(encoding="utf-8"))
            for item in laws_doc.get("acts", []):
                if isinstance(item, dict) and item.get("act_id"):
                    laws_by_id[str(item["act_id"])] = item
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "batch_d_laws", "reason": "invalid_json", "error": str(exc)})

    raw_files_checked = 0
    raw_files_ok = 0
    key_extracts_ok = 0
    expected_laws_by_id: dict[str, dict[str, Any]] = {}

    primary_list = acts_doc.get("primary_laws")
    if not isinstance(primary_list, list) or len(primary_list) != 9:
        errors.append(
            {
                "scope": "batch_d_primary_laws",
                "reason": "count_mismatch",
                "expected": 9,
                "actual": len(primary_list) if isinstance(primary_list, list) else None,
            }
        )
        primary_list = primary_list if isinstance(primary_list, list) else []

    for idx, act in enumerate(primary_list):
        if not isinstance(act, dict):
            errors.append({"scope": "batch_d_primary_laws", "index": idx, "reason": "invalid_entry"})
            continue
        act_id = str(act.get("act_id") or f"law_{idx}")
        doc_id = str(act.get("doc_id") or "")
        consolidated = str(act.get("consolidated_as_of") or "")
        raw_path_str = str(act.get("raw_path") or "")
        exp_raw_sha = str(act.get("raw_sha256") or "").lower()
        exp_key_sha = str(act.get("key_extract_sha256") or "").lower()
        exp_bytes = act.get("byte_length") if isinstance(act.get("byte_length"), int) else None
        raw_files_checked += 1

        rel_path = _to_batch_d_repo_rel_posix(raw_path_str)
        raw_resolved = _resolve_batch_d_raw_path(raw_path_str)
        if not raw_resolved.is_relative_to(raw_dir_resolved):
            errors.append({"scope": "batch_d_primary_laws", "act_id": act_id, "reason": "raw_path_outside_batch_d_dir", "path": raw_path_str})
        elif not raw_resolved.is_file():
            errors.append({"scope": "batch_d_primary_laws", "act_id": act_id, "reason": "missing_raw_file", "path": str(raw_resolved)})
        else:
            raw_bytes = raw_resolved.read_bytes()
            actual_sha = hashlib.sha256(raw_bytes).hexdigest()
            sha_ok = bool(HEX64_RE.match(exp_raw_sha)) and actual_sha == exp_raw_sha
            len_ok = exp_bytes is None or len(raw_bytes) == exp_bytes
            if not sha_ok:
                errors.append({"scope": "batch_d_primary_laws", "act_id": act_id, "reason": "raw_sha256_mismatch", "expected": exp_raw_sha, "actual": actual_sha})
            if not len_ok:
                errors.append({"scope": "batch_d_primary_laws", "act_id": act_id, "reason": "byte_length_mismatch", "expected": exp_bytes, "actual": len(raw_bytes)})
            if sha_ok and len_ok:
                raw_files_ok += 1

        detail = laws_by_id.get(act_id)
        if not detail:
            errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "missing_in_batch_d_laws_json"})
        else:
            if str(detail.get("raw_sha256") or "").lower() != exp_raw_sha:
                errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "laws_json_raw_sha_mismatch"})
            if detail.get("byte_length") != exp_bytes:
                errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "laws_json_byte_length_mismatch"})
            if str(detail.get("doc_id") or "") != doc_id:
                errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "laws_json_doc_id_mismatch"})
            if str(detail.get("consolidated_as_of") or "") != consolidated:
                errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "laws_json_consolidated_mismatch"})
            key_extracts = detail.get("key_extracts")
            if not isinstance(key_extracts, dict) or not key_extracts:
                errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "missing_key_extracts"})
            else:
                norm_parts: list[str] = []
                parts_ok = True
                for ek, ev in key_extracts.items():
                    if not isinstance(ev, dict) or not isinstance(ev.get("text"), str):
                        errors.append({"scope": "batch_d_laws", "act_id": act_id, "extract_key": ek, "reason": "malformed_key_extract"})
                        parts_ok = False
                        continue
                    norm_txt = normalize_v1(ev["text"])
                    norm_parts.append(norm_txt)
                    part_sha = hashlib.sha256(norm_txt.encode("utf-8")).hexdigest()
                    exp_part_sha = str(ev.get("text_sha256") or "").lower()
                    if exp_part_sha and part_sha != exp_part_sha:
                        errors.append({"scope": "batch_d_laws", "act_id": act_id, "extract_key": ek, "reason": "part_sha256_mismatch", "expected": exp_part_sha, "actual": part_sha})
                        parts_ok = False
                combined_sha = sha256_normalize_v1("\n\n".join(norm_parts))
                if not HEX64_RE.match(exp_key_sha) or combined_sha != exp_key_sha:
                    errors.append({"scope": "batch_d_laws", "act_id": act_id, "reason": "key_extract_sha256_mismatch", "expected": exp_key_sha, "actual": combined_sha})
                elif parts_ok:
                    key_extracts_ok += 1

        expected_laws_by_id[act_id] = {
            "act_id": act_id,
            "doc_id": doc_id,
            "consolidated_as_of": consolidated,
            "rel_raw_path": rel_path,
            "raw_sha256": exp_raw_sha,
            "key_extract_sha256": exp_key_sha,
        }

    # Verify all 39 key article pins against batch_d_laws.json unit texts
    canonical_rep_sha = str(acts_doc.get("canonical_repealed_text_sha256") or "").lower()
    if canonical_rep_sha != sha256_normalize_v1("Abrogat."):
        errors.append(
            {
                "scope": "batch_d_acts",
                "reason": "canonical_repealed_sha_mismatch",
                "expected": sha256_normalize_v1("Abrogat."),
                "actual": canonical_rep_sha,
            }
        )

    article_pins_checked = 0
    article_pins_ok = 0
    repealed_pins_ok = 0
    expected_pins_by_id: dict[str, dict[str, Any]] = {}
    pin_list = acts_doc.get("key_article_pins")
    if not isinstance(pin_list, list) or len(pin_list) != 39:
        errors.append(
            {
                "scope": "batch_d_article_pins",
                "reason": "count_mismatch",
                "expected": 39,
                "actual": len(pin_list) if isinstance(pin_list, list) else None,
            }
        )
        pin_list = pin_list if isinstance(pin_list, list) else []

    for idx, pin in enumerate(pin_list):
        if not isinstance(pin, dict):
            errors.append({"scope": "batch_d_article_pins", "index": idx, "reason": "invalid_entry"})
            continue
        pin_id = str(pin.get("pin_id") or f"pin_{idx}")
        act_id = str(pin.get("act_id") or "")
        doc_id = str(pin.get("doc_id") or "")
        desig = str(pin.get("desig") or "")
        dom_id = str(pin.get("dom_id") or "")
        repealed = bool(pin.get("repealed", False))
        exp_sha = str(pin.get("text_sha256") or "").lower()
        article_pins_checked += 1

        detail = laws_by_id.get(act_id)
        if not detail:
            errors.append({"scope": "batch_d_article_pins", "pin_id": pin_id, "reason": "unknown_act_id", "act_id": act_id})
        else:
            units = [u for u in detail.get("articles", []) if isinstance(u, dict) and u.get("dom_id") == dom_id]
            if len(units) != 1:
                errors.append({"scope": "batch_d_article_pins", "pin_id": pin_id, "reason": "dom_id_lookup_failed", "dom_id": dom_id, "matches": len(units)})
            else:
                unit = units[0]
                recomp = sha256_normalize_v1(str(unit.get("text") or ""))
                unit_rep = bool(unit.get("repealed", False))
                pin_ok = True
                if not HEX64_RE.match(exp_sha) or recomp != exp_sha:
                    errors.append({"scope": "batch_d_article_pins", "pin_id": pin_id, "reason": "text_sha256_mismatch", "expected": exp_sha, "actual": recomp})
                    pin_ok = False
                if unit_rep != repealed:
                    errors.append({"scope": "batch_d_article_pins", "pin_id": pin_id, "reason": "repealed_flag_mismatch", "expected": repealed, "actual": unit_rep})
                    pin_ok = False
                if repealed and exp_sha != canonical_rep_sha:
                    errors.append({"scope": "batch_d_article_pins", "pin_id": pin_id, "reason": "repealed_pin_not_canonical_abrogat"})
                    pin_ok = False
                if pin_ok:
                    article_pins_ok += 1
                    if repealed:
                        repealed_pins_ok += 1

        expected_pins_by_id[pin_id] = {
            "pin_id": pin_id,
            "act_id": act_id,
            "doc_id": doc_id,
            "desig": desig,
            "dom_id": dom_id,
            "repealed": repealed,
            "text_sha256": exp_sha,
        }

    # Verify RoFiscal/BatchD/Provenance.lean structurally
    lean_exists = prov_path.is_file()
    lean_laws_verified = 0
    lean_articles_verified = 0
    lean_scalars_ok = False
    if not lean_exists:
        errors.append({"scope": "batch_d_provenance_lean", "reason": "missing_file", "path": str(prov_path)})
    else:
        lean_laws, lean_arts, lean_scalars, parse_errs = parse_batch_d_provenance_lean(
            prov_path.read_text(encoding="utf-8")
        )
        errors.extend(parse_errs)

        lean_laws_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_laws:
            aid = rec["actId"]
            if aid in lean_laws_by_id:
                errors.append({"scope": "batch_d_provenance_lean", "record_kind": "batchDLawPins", "act_id": aid, "reason": "duplicate_act_id"})
            lean_laws_by_id[aid] = rec
        for aid in sorted(set(expected_laws_by_id) - set(lean_laws_by_id)):
            errors.append({"scope": "batch_d_provenance_lean", "record_kind": "batchDLawPins", "act_id": aid, "reason": "missing_law_record"})
        for aid in sorted(set(lean_laws_by_id) - set(expected_laws_by_id)):
            errors.append({"scope": "batch_d_provenance_lean", "record_kind": "batchDLawPins", "act_id": aid, "reason": "extra_law_record"})
        for aid, exp in expected_laws_by_id.items():
            got = lean_laws_by_id.get(aid)
            if not got:
                continue
            ok = True
            if got["docId"] != exp["doc_id"]:
                errors.append({"scope": "batch_d_provenance_lean", "act_id": aid, "field": "docId", "reason": "mismatch"})
                ok = False
            if got["consolidatedAsOf"] != exp["consolidated_as_of"]:
                errors.append({"scope": "batch_d_provenance_lean", "act_id": aid, "field": "consolidatedAsOf", "reason": "mismatch"})
                ok = False
            if got["relRawPath"] != exp["rel_raw_path"]:
                errors.append({"scope": "batch_d_provenance_lean", "act_id": aid, "field": "relRawPath", "reason": "mismatch"})
                ok = False
            if got["rawSha256Hex"].lower() != exp["raw_sha256"] or got["rawSha256"] != int(exp["raw_sha256"], 16):
                errors.append({"scope": "batch_d_provenance_lean", "act_id": aid, "field": "rawSha256", "reason": "mismatch"})
                ok = False
            if got["keyExtractSha256Hex"].lower() != exp["key_extract_sha256"] or got["keyExtractSha256"] != int(exp["key_extract_sha256"], 16):
                errors.append({"scope": "batch_d_provenance_lean", "act_id": aid, "field": "keyExtractSha256", "reason": "mismatch"})
                ok = False
            if ok:
                lean_laws_verified += 1

        lean_arts_by_id: dict[str, dict[str, Any]] = {}
        for rec in lean_arts:
            pid = rec["pinId"]
            if pid in lean_arts_by_id:
                errors.append({"scope": "batch_d_provenance_lean", "record_kind": "batchDArticlePins", "pin_id": pid, "reason": "duplicate_pin_id"})
            lean_arts_by_id[pid] = rec
        for pid in sorted(set(expected_pins_by_id) - set(lean_arts_by_id)):
            errors.append({"scope": "batch_d_provenance_lean", "record_kind": "batchDArticlePins", "pin_id": pid, "reason": "missing_article_record"})
        for pid in sorted(set(lean_arts_by_id) - set(expected_pins_by_id)):
            errors.append({"scope": "batch_d_provenance_lean", "record_kind": "batchDArticlePins", "pin_id": pid, "reason": "extra_article_record"})
        for pid, exp in expected_pins_by_id.items():
            got = lean_arts_by_id.get(pid)
            if not got:
                continue
            ok = True
            for lf, jf in (("actId", "act_id"), ("docId", "doc_id"), ("desig", "desig"), ("domId", "dom_id"), ("repealed", "repealed")):
                if got[lf] != exp[jf]:
                    errors.append({"scope": "batch_d_provenance_lean", "pin_id": pid, "field": lf, "reason": "mismatch"})
                    ok = False
            if got["textSha256Hex"].lower() != exp["text_sha256"] or got["textSha256"] != int(exp["text_sha256"], 16):
                errors.append({"scope": "batch_d_provenance_lean", "pin_id": pid, "field": "textSha256", "reason": "mismatch"})
                ok = False
            if ok:
                lean_articles_verified += 1

        lean_scalars_ok = (
            str(lean_scalars.get("repealedAbrogatSha256Hex") or "").lower() == canonical_rep_sha
            and lean_scalars.get("repealedAbrogatSha256") == int(canonical_rep_sha, 16)
        )
        if not lean_scalars_ok:
            errors.append({"scope": "batch_d_provenance_lean", "reason": "repealed_abrogat_scalar_mismatch"})

    passed = (
        raw_files_checked == 9
        and raw_files_ok == 9
        and key_extracts_ok == 9
        and article_pins_checked == 39
        and article_pins_ok == 39
        and repealed_pins_ok == 4
        and lean_exists
        and lean_laws_verified == 9
        and lean_articles_verified == 39
        and lean_scalars_ok
        and len(errors) == 0
    )
    return {
        "passed": passed,
        "raw_files_expected": 9,
        "raw_files_verified": raw_files_ok,
        "key_extracts_verified": key_extracts_ok,
        "article_pins_expected": 39,
        "article_pins_verified": article_pins_ok,
        "repealed_article_pins_verified": repealed_pins_ok,
        "lean_provenance_path": str(prov_path),
        "lean_law_records_verified": lean_laws_verified,
        "lean_article_records_verified": lean_articles_verified,
        "lean_repealed_scalar_verified": lean_scalars_ok,
        "error_count": len(errors),
        "errors": errors,
    }


def parse_hg111_examples_lean(
    src: str,
) -> tuple[int | None, list[dict[str, Any]], list[dict[str, Any]]]:
    """Structurally parse `hg1NormeRawSha256` and `hg111Examples` from `RoFiscal/Oracles/HG111Examples.lean`."""
    clean = _strip_lean_comments(src)
    scope = "hg111_examples_lean"
    parse_errors: list[dict[str, Any]] = []

    raw_sha_nat: int | None = None
    m_raw = re.search(r"\bdef\s+hg1NormeRawSha256\s*:\s*Nat\s*:=\s*(0[xX][0-9a-fA-F]+|\d+)", clean)
    if m_raw:
        raw_sha_nat = _parse_lean_nat_literal(m_raw.group(1))
    else:
        parse_errors.append({"scope": scope, "def_name": "hg1NormeRawSha256", "reason": "missing_scalar"})

    records: list[dict[str, Any]] = []
    body, err = _extract_lean_def_list_body(clean, "hg111Examples")
    if err is not None or body is None:
        parse_errors.append({"scope": scope, "def_name": "hg111Examples", "reason": err or "missing_body"})
        return raw_sha_nat, records, parse_errors

    blocks, block_errs = _split_lean_record_blocks(body, "hg111Examples", scope=scope)
    parse_errors.extend(block_errs)
    for idx, block in enumerate(blocks):
        raw_fields, field_errs = _parse_lean_record_fields(block, "hg111Examples", idx, scope=scope)
        parse_errors.extend(field_errs)
        rec: dict[str, Any] = {"_record_index": idx}
        ok = True
        for fname in ("id", "textSha256"):
            nval = _parse_lean_nat_literal(raw_fields.get(fname, ""))
            if nval is None:
                parse_errors.append({"scope": scope, "record_index": idx, "field": fname, "reason": "invalid_nat_literal"})
                ok = False
            else:
                rec[fname] = nval
        for fname in ("leanOracleReady", "ownLawSubstantiveDefect"):
            bval = _parse_lean_bool_literal(raw_fields.get(fname, ""))
            if bval is None:
                parse_errors.append({"scope": scope, "record_index": idx, "field": fname, "reason": "invalid_bool_literal"})
                ok = False
            else:
                rec[fname] = bval
        cls_expr = raw_fields.get("classification", "").strip()
        if cls_expr not in (".liveValid", ".staleRate", ".staleLaw"):
            parse_errors.append({"scope": scope, "record_index": idx, "field": "classification", "reason": "invalid_classification", "raw": cls_expr})
            ok = False
        else:
            rec["classification"] = cls_expr
        title_expr = raw_fields.get("title", "").strip()
        if not title_expr.startswith(".title"):
            parse_errors.append({"scope": scope, "record_index": idx, "field": "title", "reason": "invalid_title", "raw": title_expr})
            ok = False
        else:
            rec["title"] = title_expr
        if ok:
            records.append(rec)

    return raw_sha_nat, records, parse_errors


def verify_hg111_examples_oracle(
    oracle_lean_path: Path | None = None,
    norme_json_path: Path | None = None,
) -> dict[str, Any]:
    """Gate 12: Verify RoFiscal/Oracles/HG111Examples.lean (111/111 SHAs, 53/34/24 census, 23 oracle-ready, 5 official defects) against hg_1_2016_norme.json."""
    lean_path = oracle_lean_path if oracle_lean_path is not None else HG111_ORACLE_LEAN
    json_path = norme_json_path if norme_json_path is not None else NORME_JSON
    errors: list[dict[str, Any]] = []

    norme_doc: dict[str, Any] = {}
    if not json_path.is_file():
        errors.append({"scope": "hg111_norme_json", "reason": "missing_file", "path": str(json_path)})
    else:
        try:
            norme_doc = json.loads(json_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": "hg111_norme_json", "reason": "invalid_json", "error": str(exc)})

    json_raw_sha = str((norme_doc.get("metadata") or {}).get("raw_sha256") or "").lower()
    raw_html_sha_ok = False
    if NORME_RAW_HTML.is_file():
        actual_raw_sha = hashlib.sha256(NORME_RAW_HTML.read_bytes()).hexdigest()
        raw_html_sha_ok = bool(HEX64_RE.match(json_raw_sha)) and actual_raw_sha == json_raw_sha
        if not raw_html_sha_ok:
            errors.append({"scope": "hg111_raw_html", "reason": "raw_sha256_mismatch", "expected": json_raw_sha, "actual": actual_raw_sha})
    else:
        errors.append({"scope": "hg111_raw_html", "reason": "missing_file", "path": str(NORME_RAW_HTML)})

    examples_json = norme_doc.get("worked_examples")
    if not isinstance(examples_json, list) or len(examples_json) != 111:
        errors.append(
            {
                "scope": "hg111_norme_json",
                "reason": "worked_examples_count_mismatch",
                "expected": 111,
                "actual": len(examples_json) if isinstance(examples_json, list) else None,
            }
        )
        examples_json = examples_json if isinstance(examples_json, list) else []

    json_shas_by_id: dict[int, str] = {}
    json_recomputed_ok = 0
    for idx, ex in enumerate(examples_json, 1):
        if not isinstance(ex, dict) or not isinstance(ex.get("text"), str):
            errors.append({"scope": "hg111_norme_json", "example_id": idx, "reason": "malformed_example"})
            continue
        recomp = hashlib.sha256(ex["text"].encode("utf-8")).hexdigest()
        exp_sha = str(ex.get("text_sha256") or "").lower()
        if not HEX64_RE.match(exp_sha) or recomp != exp_sha:
            errors.append({"scope": "hg111_norme_json", "example_id": idx, "reason": "json_text_sha256_mismatch", "expected": exp_sha, "actual": recomp})
        else:
            json_recomputed_ok += 1
        json_shas_by_id[idx] = exp_sha

    lean_exists = lean_path.is_file()
    lean_raw_sha_ok = False
    lean_shas_matched = 0
    live_valid_count = 0
    stale_rate_count = 0
    stale_law_count = 0
    oracle_ready_count = 0
    defect_ids: list[int] = []

    if not lean_exists:
        errors.append({"scope": "hg111_examples_lean", "reason": "missing_file", "path": str(lean_path)})
    else:
        lean_raw_sha, lean_recs, parse_errs = parse_hg111_examples_lean(lean_path.read_text(encoding="utf-8"))
        errors.extend(parse_errs)
        if HEX64_RE.match(json_raw_sha) and lean_raw_sha == int(json_raw_sha, 16):
            lean_raw_sha_ok = True
        else:
            errors.append({"scope": "hg111_examples_lean", "reason": "hg1NormeRawSha256_mismatch"})

        if len(lean_recs) != 111:
            errors.append({"scope": "hg111_examples_lean", "reason": "record_count_mismatch", "expected": 111, "actual": len(lean_recs)})

        ids_seen: list[int] = []
        for rec in lean_recs:
            eid = rec["id"]
            ids_seen.append(eid)
            exp_hex = json_shas_by_id.get(eid)
            if exp_hex and HEX64_RE.match(exp_hex) and rec["textSha256"] == int(exp_hex, 16):
                lean_shas_matched += 1
            else:
                errors.append({"scope": "hg111_examples_lean", "example_id": eid, "reason": "lean_text_sha256_mismatch"})

            cls = rec["classification"]
            if cls == ".liveValid":
                live_valid_count += 1
            elif cls == ".staleRate":
                stale_rate_count += 1
            elif cls == ".staleLaw":
                stale_law_count += 1
            if rec["leanOracleReady"]:
                oracle_ready_count += 1
                if cls != ".liveValid":
                    errors.append({"scope": "hg111_examples_lean", "example_id": eid, "reason": "oracle_ready_not_live_valid"})
            if rec["ownLawSubstantiveDefect"]:
                defect_ids.append(eid)
                if cls == ".liveValid":
                    errors.append({"scope": "hg111_examples_lean", "example_id": eid, "reason": "defect_marked_live_valid"})

        if ids_seen != list(range(1, 112)):
            errors.append({"scope": "hg111_examples_lean", "reason": "ids_not_1_to_111"})

    expected_defects = [25, 26, 60, 89, 100]
    census_ok = (
        live_valid_count == 53
        and stale_rate_count == 34
        and stale_law_count == 24
        and oracle_ready_count == 23
        and defect_ids == expected_defects
    )
    if not census_ok:
        errors.append(
            {
                "scope": "hg111_examples_lean",
                "reason": "census_mismatch",
                "live_valid": live_valid_count,
                "stale_rate": stale_rate_count,
                "stale_law": stale_law_count,
                "oracle_ready": oracle_ready_count,
                "defect_ids": defect_ids,
            }
        )

    passed = (
        raw_html_sha_ok
        and json_recomputed_ok == 111
        and lean_exists
        and lean_raw_sha_ok
        and lean_shas_matched == 111
        and census_ok
        and len(errors) == 0
    )
    return {
        "passed": passed,
        "raw_html_sha256_verified": raw_html_sha_ok,
        "json_worked_examples_sha256_ok": json_recomputed_ok,
        "lean_raw_sha256_verified": lean_raw_sha_ok,
        "lean_examples_sha256_matched": lean_shas_matched,
        "census": {
            "total": live_valid_count + stale_rate_count + stale_law_count,
            "live_valid": live_valid_count,
            "stale_rate": stale_rate_count,
            "stale_law": stale_law_count,
            "lean_oracle_ready": oracle_ready_count,
            "official_own_law_defects": len(defect_ids),
            "official_own_law_defect_ids": defect_ids,
        },
        "error_count": len(errors),
        "errors": errors,
    }


ROMAN_TITLES = {
    1: "Titlul I",
    2: "Titlul II",
    3: "Titlul III",
    4: "Titlul IV",
    5: "Titlul V",
    6: "Titlul VI",
    7: "Titlul VII",
    8: "Titlul VIII",
    9: "Titlul IX",
    10: "Titlul X",
}
LEAN_MK_DESIG_RE = re.compile(r"^mkDesig\s+(\d+)(?:\s+(\d+))?$")


def _parse_lean_desig_expr(expr: str) -> int | None:
    """Parse either a raw Nat literal (e.g. `4500`) or `mkDesig <base> [<sup>]` into base*100 + sup."""
    s = expr.strip()
    if s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    nat_val = _parse_lean_nat_literal(s)
    if nat_val is not None:
        return nat_val
    m = LEAN_MK_DESIG_RE.match(s)
    if not m:
        return None
    base = int(m.group(1))
    sup = int(m.group(2)) if m.group(2) is not None else 0
    return base * 100 + sup


def _extract_lean_scalar_nat_def(clean_src: str, def_name: str) -> int | None:
    pat = re.compile(
        rf"\bdef\s+{re.escape(def_name)}\b\s*:\s*Nat\s*:=\s*(0[xX][0-9a-fA-F]+|[0-9]+)\b"
    )
    matches = list(pat.finditer(clean_src))
    if len(matches) != 1:
        return None
    return _parse_lean_nat_literal(matches[0].group(1))


def _extract_lean_scalar_str_def(clean_src: str, def_name: str) -> str | None:
    pat = re.compile(
        rf'\bdef\s+{re.escape(def_name)}\b\s*:\s*String\s*:=\s*("(?:\\.|[^"\\])*")'
    )
    matches = list(pat.finditer(clean_src))
    if len(matches) != 1:
        return None
    return _parse_lean_string_literal(matches[0].group(1))


def _iter_lean_brace_blocks(clean_src: str) -> list[tuple[int, str]]:
    """Return `(start_offset, inner_text)` for every balanced `{ ... }` block in comment-stripped Lean source."""
    blocks: list[tuple[int, str]] = []
    stack: list[int] = []
    in_str = False
    i = 0
    n = len(clean_src)
    while i < n:
        ch = clean_src[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
        elif ch == "{":
            stack.append(i)
        elif ch == "}" and stack:
            start = stack.pop()
            blocks.append((start, clean_src[start + 1 : i]))
        i += 1
    return blocks


def _format_ymd_iso(ymd_tuple: tuple[int, int, int]) -> str:
    return f"{ymd_tuple[0]:04d}-{ymd_tuple[1]:02d}-{ymd_tuple[2]:02d}"


EXPECTED_CPF_ARTS: list[int] = [75, 110, 111, 154, 155, 156, 174, 175, 176, 181]

# Opus F4: Exact expected pin inventory for RoFiscal/L3/NormeBridge.lean
# (`1` raw HTML SHA + `45` NormRef SHA pins + `8` WorkedExampleMeta SHA pins = `54` total).
EXPECTED_NORME_RAW_PINS = 1
EXPECTED_NORME_REF_PINS = 45
EXPECTED_NORME_EXAMPLE_PINS = 8
EXPECTED_NORME_TOTAL_PINS = (
    EXPECTED_NORME_RAW_PINS + EXPECTED_NORME_REF_PINS + EXPECTED_NORME_EXAMPLE_PINS
)
EXPECTED_NORME_LIST_DEFS: dict[str, int] = {
    "targetExistsActiveNormRefs": 6,
    "substantivelyConflictingNormRefs": 3,
    "staleRepealedArticleNormRefs": 18,
    "staleRepealedParaOperativeRefs": 6,
    "staleRepealedParaHistoricalRefs": 3,
    "missingParaNormRefs": 6,
}
EXPECTED_NORME_SCALAR_DEFS: tuple[str, ...] = (
    "anchoredArt27NormRef",
    "metaEx9ReinvestedProfit",
    "metaEx16MicroLinkedChains",
    "metaEx21ForeignInterestCredit",
    "metaEx82VatCapitalGoodsAdj",
    "metaEx5ImcaStale1Pct",
    "metaEx17MicroStale500k",
    "metaEx20DividendStale5Pct",
    "metaEx52VatStale20And9",
)

# Explicit synthetic negative-control theorem fixtures in MethodologicalNormsBridge.lean that intentionally use
# `normTextSha := 0` on fabricated targets (`Art. 999`, `Art. 17(99)`, `Art. 45(24)`).
# ALL pinned `def` records and all other blocks MUST carry a non-zero SHA-256 digest (Opus R8).
_NORME_SYNTHETIC_NEG_CONTROLS: dict[tuple[str, str], set[tuple[int, int]]] = {
    ("theorem", "missing_article_detected"): {(99900, 0)},
    ("theorem", "unnumbered_article_para_ref_detected"): {(1700, 9900)},
    ("theorem", "norme_reg_d6_art45_24_eliminated_rejected"): {(4500, 2400)},
}

_TOP_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?(def|theorem|lemma)\s+([A-Za-z0-9_.']+)",
    re.MULTILINE,
)


def _enclosing_lean_decl(clean_src: str, offset: int) -> tuple[str, str]:
    """Return `(kind, name)` of the nearest preceding top-level Lean declaration before `offset`."""
    last_kind = ""
    last_name = ""
    for m in _TOP_DECL_RE.finditer(clean_src, 0, offset):
        last_kind = m.group(1)
        last_name = m.group(2)
    return last_kind, last_name


def _load_local_parse_external_acts() -> Any:
    """Load `ROOT/scripts/parse_external_acts.py` without writing bytecode (safe in read-only checkouts)."""
    script_path = ROOT / "scripts/parse_external_acts.py"
    spec = importlib.util.spec_from_file_location("_rofiscal_local_parse_external_acts", script_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load module spec from {script_path}")
    prev_flag = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.dont_write_bytecode = prev_flag


def check_l3_and_anaf_pins() -> dict[str, Any]:
    """Verify all L3/ANAF Lean SHA-256 pins against processed JSONs and raw files, pypdf non-empty text, and Art. 45(24) dates."""
    errors: list[dict[str, Any]] = []
    counts: dict[str, int] = {
        "cpf_pins_checked": 0,
        "cpf_pins_ok": 0,
        "norme_pins_checked": 0,
        "norme_pins_ok": 0,
        "vat_pins_checked": 0,
        "vat_pins_ok": 0,
        "anaf_pins_checked": 0,
        "anaf_pins_ok": 0,
        "anaf_pdf_pages": 0,
        "anaf_pdf_nonempty_pages": 0,
        "art45_24_checks_ok": 0,
    }

    def load_json_or_err(path: Path, scope: str) -> dict[str, Any] | None:
        if not path.is_file():
            errors.append({"scope": scope, "reason": "missing_file", "path": str(path)})
            return None
        try:
            return json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append({"scope": scope, "reason": "invalid_json", "path": str(path), "error": str(exc)})
            return None

    official_doc = load_json_or_err(OFFICIAL_JSON, "fiscal_code_official")
    cpf_doc = load_json_or_err(CPF_JSON, "cpf_bridge")
    norme_doc = load_json_or_err(NORME_JSON, "norme_bridge")
    eu_vat_doc = load_json_or_err(EU_VAT_JSON, "vat_directive_bridge")
    anaf_doc = load_json_or_err(ANAF_EXAMPLES_JSON, "anaf_oracle")
    hist_doc = load_json_or_err(HISTORICAL_2025_JSON, "historical_2025_regimes")

    official_by_art: dict[str, dict[str, Any]] = {}
    official_by_dom: dict[str, dict[str, Any]] = {}
    if isinstance(official_doc, dict):
        for art in official_doc.get("articles", []):
            official_by_art[str(art.get("desig_str") or "")] = art
            if art.get("dom_id"):
                official_by_dom[str(art["dom_id"])] = art

    # -------------------------------------------------------------------------
    # 1. RoFiscal/L3/CPFBridge.lean vs data/processed/cpf_207_2015.json + raw HTML
    # -------------------------------------------------------------------------
    if not CPF_BRIDGE_LEAN.is_file():
        errors.append({"scope": "cpf_bridge", "reason": "missing_lean_file", "path": str(CPF_BRIDGE_LEAN)})
    elif isinstance(cpf_doc, dict):
        cpf_clean = _strip_lean_comments(CPF_BRIDGE_LEAN.read_text(encoding="utf-8"))
        cpf_raw_pin = _extract_lean_scalar_nat_def(cpf_clean, "cpfRawSha256")
        counts["cpf_pins_checked"] += 1
        json_raw_sha = str((cpf_doc.get("metadata") or {}).get("raw_sha256") or "").lower()
        disk_raw_sha = hashlib.sha256(CPF_RAW_HTML.read_bytes()).hexdigest() if CPF_RAW_HTML.is_file() else ""
        if cpf_raw_pin is None:
            errors.append({"scope": "cpf_bridge", "pin": "cpfRawSha256", "reason": "missing_or_unparseable_pin"})
        else:
            pin_hex = f"{cpf_raw_pin:064x}"
            if pin_hex != json_raw_sha or (disk_raw_sha and pin_hex != disk_raw_sha) or not disk_raw_sha:
                errors.append(
                    {
                        "scope": "cpf_bridge",
                        "pin": "cpfRawSha256",
                        "reason": "sha256_mismatch",
                        "lean": pin_hex,
                        "json": json_raw_sha,
                        "disk": disk_raw_sha,
                    }
                )
            else:
                counts["cpf_pins_ok"] += 1

        cpf_by_art = {str(a.get("desig_str") or ""): a for a in cpf_doc.get("articles", [])}
        cpf_body, cpf_err = _extract_lean_def_list_body(cpf_clean, "cpfCites")
        if cpf_err is not None or cpf_body is None:
            errors.append({"scope": "cpf_bridge", "pin": "cpfCites", "reason": cpf_err or "missing_body"})
        else:
            blocks, b_errs = _split_lean_record_blocks(cpf_body, "cpfCites")
            errors.extend(b_errs)
            if not blocks:
                errors.append({"scope": "cpf_bridge", "pin": "cpfCites", "reason": "empty_pin_list"})
            seen_cpf_arts: set[int] = set()
            seen_cpf_doms: set[str] = set()
            for idx, block in enumerate(blocks):
                fields, f_errs = _parse_lean_record_fields(block, "cpfCites", idx)
                errors.extend(f_errs)
                counts["cpf_pins_checked"] += 1
                art_val = _parse_lean_nat_literal(fields.get("art", ""))
                dom_val = _parse_lean_string_literal(fields.get("domId", ""))
                sha_val = _parse_lean_nat_literal(fields.get("textSha", ""))
                if art_val is None or dom_val is None or sha_val is None:
                    errors.append({"scope": "cpf_bridge", "pin": f"cpfCites[{idx}]", "reason": "unparseable_fields"})
                    continue
                if art_val in seen_cpf_arts:
                    errors.append(
                        {
                            "scope": "cpf_bridge",
                            "art": str(art_val),
                            "pin": f"cpfCites[{idx}]",
                            "reason": "duplicate_cpf_art_pin",
                        }
                    )
                    continue
                seen_cpf_arts.add(art_val)
                if dom_val in seen_cpf_doms:
                    errors.append(
                        {
                            "scope": "cpf_bridge",
                            "art": str(art_val),
                            "domId": dom_val,
                            "pin": f"cpfCites[{idx}]",
                            "reason": "duplicate_cpf_dom_id_pin",
                        }
                    )
                    continue
                seen_cpf_doms.add(dom_val)
                art_obj = cpf_by_art.get(str(art_val))
                if art_obj is None:
                    errors.append({"scope": "cpf_bridge", "art": str(art_val), "reason": "article_missing_in_json"})
                    continue
                pin_hex = f"{sha_val:064x}"
                json_sha = str(art_obj.get("text_sha256") or "").lower()
                recomp_sha = sha256_normalize_v1(str(art_obj.get("text") or ""))
                if art_obj.get("dom_id") != dom_val or pin_hex != json_sha or json_sha != recomp_sha:
                    errors.append(
                        {
                            "scope": "cpf_bridge",
                            "art": str(art_val),
                            "reason": "cite_pin_mismatch",
                            "expected_dom_id": dom_val,
                            "actual_dom_id": art_obj.get("dom_id"),
                            "lean_sha": pin_hex,
                            "json_sha": json_sha,
                            "recomputed_sha": recomp_sha,
                        }
                    )
                else:
                    counts["cpf_pins_ok"] += 1

            # Astra D13: verify exact expected set of 10 unique CPF articles so duplicating Art. 75
            # in place of Art. 110 fails loudly.
            expected_set = set(EXPECTED_CPF_ARTS)
            missing_cpf = sorted(expected_set - seen_cpf_arts)
            unexpected_cpf = sorted(seen_cpf_arts - expected_set)
            if missing_cpf or unexpected_cpf or len(blocks) != len(EXPECTED_CPF_ARTS):
                errors.append(
                    {
                        "scope": "cpf_bridge",
                        "pin": "cpfCites",
                        "reason": "cpf_art_inventory_mismatch",
                        "expected_arts": EXPECTED_CPF_ARTS,
                        "actual_unique_arts": sorted(seen_cpf_arts),
                        "missing_arts": missing_cpf,
                        "unexpected_arts": unexpected_cpf,
                        "record_count": len(blocks),
                    }
                )

    # -------------------------------------------------------------------------
    # 2. RoFiscal/L3/NormeBridge.lean vs data/processed/hg_1_2016_norme.json + raw HTML
    # -------------------------------------------------------------------------
    if not NORME_BRIDGE_LEAN.is_file():
        errors.append({"scope": "norme_bridge", "reason": "missing_lean_file", "path": str(NORME_BRIDGE_LEAN)})
    elif isinstance(norme_doc, dict):
        norme_clean = _strip_lean_comments(NORME_BRIDGE_LEAN.read_text(encoding="utf-8"))
        hg_raw_pin = _extract_lean_scalar_nat_def(norme_clean, "hgRawHtmlSha256")
        counts["norme_pins_checked"] += 1
        json_raw_sha = str((norme_doc.get("metadata") or {}).get("raw_sha256") or "").lower()
        disk_raw_sha = hashlib.sha256(NORME_RAW_HTML.read_bytes()).hexdigest() if NORME_RAW_HTML.is_file() else ""
        if hg_raw_pin is None:
            errors.append({"scope": "norme_bridge", "pin": "hgRawHtmlSha256", "reason": "missing_or_unparseable_pin"})
        else:
            pin_hex = f"{hg_raw_pin:064x}"
            if pin_hex != json_raw_sha or (disk_raw_sha and pin_hex != disk_raw_sha) or not disk_raw_sha:
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "pin": "hgRawHtmlSha256",
                        "reason": "sha256_mismatch",
                        "lean": pin_hex,
                        "json": json_raw_sha,
                        "disk": disk_raw_sha,
                    }
                )
            else:
                counts["norme_pins_ok"] += 1

        points_by_key: dict[tuple[str, int], dict[str, Any]] = {}
        for pt in norme_doc.get("points", []):
            points_by_key[(str(pt.get("title_label") or ""), int(pt.get("desig_num", -1)))] = pt
        examples_by_idx: dict[int, dict[str, Any]] = {}
        for ex in norme_doc.get("worked_examples", []):
            if isinstance(ex.get("index"), int):
                examples_by_idx[ex["index"]] = ex

        norm_ref_blocks_found = 0
        example_blocks_found = 0
        for blk_idx, (blk_off, block) in enumerate(_iter_lean_brace_blocks(norme_clean)):
            if "normTextSha" in block and ":=" in block:
                decl_kind, decl_name = _enclosing_lean_decl(norme_clean, blk_off)
                fields, f_errs = _parse_lean_record_fields(block, "NormRef", blk_idx)
                if f_errs or "normTextSha" not in fields:
                    counts["norme_pins_checked"] += 1
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "reason": "normref_field_parse_error",
                            "field_errors": f_errs,
                        }
                    )
                    continue
                sha_val = _parse_lean_nat_literal(fields["normTextSha"])
                if sha_val is None:
                    counts["norme_pins_checked"] += 1
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "reason": "unparseable_normTextSha",
                        }
                    )
                    continue
                if sha_val == 0:
                    # Opus R8: NEVER blindly skip `normTextSha == 0`! Only the 3 explicit synthetic
                    # negative-control theorem fixtures (fabricated Art. 999 / 17(99) / 45(24)) are exempt;
                    # ANY zero digest in any pinned NormRef def or other block MUST fail loudly.
                    tgt_desig = _parse_lean_desig_expr(fields.get("target", ""))
                    tgt_para = _parse_lean_desig_expr(fields.get("targetPara", "0"))
                    allowed_targets = _NORME_SYNTHETIC_NEG_CONTROLS.get((decl_kind, decl_name), set())
                    if (
                        tgt_desig is not None
                        and tgt_para is not None
                        and (tgt_desig, tgt_para) in allowed_targets
                    ):
                        continue
                    counts["norme_pins_checked"] += 1
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "reason": "zero_normTextSha_pin",
                        }
                    )
                    continue
                norm_ref_blocks_found += 1
                counts["norme_pins_checked"] += 1
                title_idx = _parse_lean_nat_literal(fields.get("titleIdx", ""))
                pt_desig = _parse_lean_desig_expr(fields.get("pointDesig", ""))
                title_lbl = ROMAN_TITLES.get(title_idx or -1)
                if title_lbl is None or pt_desig is None:
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "reason": "unparseable_title_or_point",
                            "titleIdx": fields.get("titleIdx"),
                            "pointDesig": fields.get("pointDesig"),
                        }
                    )
                    continue
                pt_obj = points_by_key.get((title_lbl, pt_desig))
                if pt_obj is None:
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "point": f"{title_lbl} pct. {desig_num_to_str(pt_desig)}",
                            "reason": "point_missing_in_json",
                        }
                    )
                    continue
                pin_hex = f"{sha_val:064x}"
                json_sha = str(pt_obj.get("text_sha256") or "").lower()
                recomp_sha = sha256_normalize_v1(str(pt_obj.get("text") or ""))
                if pin_hex != json_sha or json_sha != recomp_sha:
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "point": f"{title_lbl} pct. {desig_num_to_str(pt_desig)}",
                            "reason": "normTextSha_mismatch",
                            "lean_sha": pin_hex,
                            "json_sha": json_sha,
                            "recomputed_sha": recomp_sha,
                        }
                    )
                else:
                    counts["norme_pins_ok"] += 1

            elif "exampleTextSha" in block and ":=" in block:
                decl_kind, decl_name = _enclosing_lean_decl(norme_clean, blk_off)
                fields, f_errs = _parse_lean_record_fields(block, "WorkedExampleMeta", blk_idx)
                if f_errs or "exampleTextSha" not in fields:
                    counts["norme_pins_checked"] += 1
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "reason": "worked_example_field_parse_error",
                            "field_errors": f_errs,
                        }
                    )
                    continue
                example_blocks_found += 1
                counts["norme_pins_checked"] += 1
                audit_idx = _parse_lean_nat_literal(fields.get("auditIndex", ""))
                sha_val = _parse_lean_nat_literal(fields["exampleTextSha"])
                if audit_idx is None or sha_val is None:
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "reason": "unparseable_worked_example_pin",
                        }
                    )
                    continue
                if sha_val == 0:
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "block": blk_idx,
                            "decl": decl_name,
                            "auditIndex": audit_idx,
                            "reason": "zero_exampleTextSha_pin",
                        }
                    )
                    continue
                ex_obj = examples_by_idx.get(audit_idx)
                if ex_obj is None:
                    errors.append(
                        {"scope": "norme_bridge", "auditIndex": audit_idx, "reason": "worked_example_missing_in_json"}
                    )
                    continue
                pin_hex = f"{sha_val:064x}"
                json_sha = str(ex_obj.get("text_sha256") or "").lower()
                recomp_sha = sha256_normalize_v1(str(ex_obj.get("text") or ""))
                if pin_hex != json_sha or json_sha != recomp_sha:
                    errors.append(
                        {
                            "scope": "norme_bridge",
                            "auditIndex": audit_idx,
                            "reason": "exampleTextSha_mismatch",
                            "lean_sha": pin_hex,
                            "json_sha": json_sha,
                            "recomputed_sha": recomp_sha,
                        }
                    )
                else:
                    counts["norme_pins_ok"] += 1

        # Opus F4: reject positional `NormRef.mk` / `WorkedExampleMeta.mk` constructors anywhere in MethodologicalNormsBridge.lean
        # and reject positional `⟨...⟩` / `.mk` or malformed entries inside every pinned NormRef / WorkedExampleMeta def.
        for mk_name in ("NormRef.mk", "WorkedExampleMeta.mk"):
            if re.search(rf"\b{re.escape(mk_name)}\b", norme_clean):
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "reason": "positional_constructor_forbidden",
                        "constructor": mk_name,
                    }
                )

        for list_def, expected_len in EXPECTED_NORME_LIST_DEFS.items():
            list_body, list_err = _extract_lean_def_list_body(norme_clean, list_def)
            if list_err is not None or list_body is None:
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "pin": list_def,
                        "reason": list_err or "missing_body",
                    }
                )
                continue
            if "⟨" in list_body or "NormRef.mk" in list_body:
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "pin": list_def,
                        "reason": "positional_normref_in_pinned_def",
                    }
                )
            list_blocks, list_b_errs = _split_lean_record_blocks(list_body, list_def)
            for b_err in list_b_errs:
                err_copy = dict(b_err)
                err_copy["scope"] = "norme_bridge"
                errors.append(err_copy)
            if len(list_blocks) != expected_len:
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "pin": list_def,
                        "reason": "norme_pin_inventory_mismatch",
                        "expected_records": expected_len,
                        "actual_records": len(list_blocks),
                    }
                )

        top_decl_matches = list(_TOP_DECL_RE.finditer(norme_clean))
        for scalar_def in EXPECTED_NORME_SCALAR_DEFS:
            matching_indices = [
                i for i, m in enumerate(top_decl_matches) if m.group(1) == "def" and m.group(2) == scalar_def
            ]
            if len(matching_indices) != 1:
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "pin": scalar_def,
                        "reason": "norme_pin_inventory_mismatch",
                        "matches_found": len(matching_indices),
                    }
                )
                continue
            idx_m = matching_indices[0]
            start_pos = top_decl_matches[idx_m].start()
            end_pos = top_decl_matches[idx_m + 1].start() if idx_m + 1 < len(top_decl_matches) else len(norme_clean)
            def_slice = norme_clean[start_pos:end_pos]
            if "⟨" in def_slice or "NormRef.mk" in def_slice or "WorkedExampleMeta.mk" in def_slice:
                errors.append(
                    {
                        "scope": "norme_bridge",
                        "pin": scalar_def,
                        "reason": "positional_normref_in_pinned_def",
                    }
                )

        if (
            norm_ref_blocks_found != EXPECTED_NORME_REF_PINS
            or example_blocks_found != EXPECTED_NORME_EXAMPLE_PINS
            or counts["norme_pins_checked"] != EXPECTED_NORME_TOTAL_PINS
        ):
            errors.append(
                {
                    "scope": "norme_bridge",
                    "reason": "norme_pin_inventory_mismatch",
                    "expected_total_pins": EXPECTED_NORME_TOTAL_PINS,
                    "actual_total_pins": counts["norme_pins_checked"],
                    "expected_norm_ref_pins": EXPECTED_NORME_REF_PINS,
                    "actual_norm_ref_pins": norm_ref_blocks_found,
                    "expected_example_pins": EXPECTED_NORME_EXAMPLE_PINS,
                    "actual_example_pins": example_blocks_found,
                }
            )

    # -------------------------------------------------------------------------
    # 3. RoFiscal/L3/VATDirectiveBridge.lean vs EU VAT / FC / Historical 2025 JSONs
    # -------------------------------------------------------------------------
    if not VAT_BRIDGE_LEAN.is_file():
        errors.append({"scope": "vat_directive_bridge", "reason": "missing_lean_file", "path": str(VAT_BRIDGE_LEAN)})
    elif isinstance(eu_vat_doc, dict) and isinstance(official_doc, dict) and isinstance(hist_doc, dict):
        vat_clean = _strip_lean_comments(VAT_BRIDGE_LEAN.read_text(encoding="utf-8"))

        # euDirectiveRawSha256
        eu_raw_pin = _extract_lean_scalar_str_def(vat_clean, "euDirectiveRawSha256")
        counts["vat_pins_checked"] += 1
        eu_json_raw = str((eu_vat_doc.get("metadata") or {}).get("raw_sha256") or "").lower()
        eu_disk_raw = hashlib.sha256(EU_VAT_RAW_XHTML.read_bytes()).hexdigest() if EU_VAT_RAW_XHTML.is_file() else ""
        if not eu_raw_pin or eu_raw_pin.lower() != eu_json_raw or not eu_disk_raw or eu_raw_pin.lower() != eu_disk_raw:
            errors.append(
                {
                    "scope": "vat_directive_bridge",
                    "pin": "euDirectiveRawSha256",
                    "reason": "sha256_mismatch",
                    "lean": eu_raw_pin,
                    "json": eu_json_raw,
                    "disk": eu_disk_raw,
                }
            )
        else:
            counts["vat_pins_ok"] += 1

        # roFiscalCodeRawSha256
        ro_raw_pin = _extract_lean_scalar_str_def(vat_clean, "roFiscalCodeRawSha256")
        counts["vat_pins_checked"] += 1
        ro_json_raw = str(official_doc.get("raw_sha256") or "").lower()
        ro_disk_raw = hashlib.sha256(RAW_HTML.read_bytes()).hexdigest() if RAW_HTML.is_file() else ""
        if not ro_raw_pin or ro_raw_pin.lower() != ro_json_raw or not ro_disk_raw or ro_raw_pin.lower() != ro_disk_raw:
            errors.append(
                {
                    "scope": "vat_directive_bridge",
                    "pin": "roFiscalCodeRawSha256",
                    "reason": "sha256_mismatch",
                    "lean": ro_raw_pin,
                    "json": ro_json_raw,
                    "disk": ro_disk_raw,
                }
            )
        else:
            counts["vat_pins_ok"] += 1

        # historical2025TreeSha
        tree_pin = _extract_lean_scalar_str_def(vat_clean, "historical2025TreeSha")
        counts["vat_pins_checked"] += 1
        hist_tree_sha = str(hist_doc.get("pre_rename_tree_sha") or "").lower()
        if not tree_pin or tree_pin.lower() != hist_tree_sha:
            errors.append(
                {
                    "scope": "vat_directive_bridge",
                    "pin": "historical2025TreeSha",
                    "reason": "sha_mismatch",
                    "lean": tree_pin,
                    "json": hist_tree_sha,
                }
            )
        else:
            counts["vat_pins_ok"] += 1

        # pinnedSources
        ps_body, ps_err = _extract_lean_def_list_body(vat_clean, "pinnedSources")
        if ps_err is not None or ps_body is None:
            errors.append({"scope": "vat_directive_bridge", "pin": "pinnedSources", "reason": ps_err or "missing_body"})
        else:
            blocks, b_errs = _split_lean_record_blocks(ps_body, "pinnedSources")
            errors.extend(b_errs)
            if not blocks:
                errors.append({"scope": "vat_directive_bridge", "pin": "pinnedSources", "reason": "empty_pin_list"})
            eu_arts = eu_vat_doc.get("articles") if isinstance(eu_vat_doc.get("articles"), dict) else {}
            hist_arts = hist_doc.get("articles") if isinstance(hist_doc.get("articles"), dict) else {}
            for idx, block in enumerate(blocks):
                fields, f_errs = _parse_lean_record_fields(block, "pinnedSources", idx)
                errors.extend(f_errs)
                counts["vat_pins_checked"] += 1
                corpus_name = _parse_lean_string_literal(fields.get("corpus", ""))
                provision = _parse_lean_string_literal(fields.get("provision", ""))
                ident = _parse_lean_string_literal(fields.get("identifier", ""))
                sha_hex = _parse_lean_string_literal(fields.get("sha256", ""))
                if not corpus_name or not provision or not ident or not sha_hex or not HEX64_RE.match(sha_hex.lower()):
                    errors.append(
                        {"scope": "vat_directive_bridge", "pin": f"pinnedSources[{idx}]", "reason": "unparseable_fields"}
                    )
                    continue
                sha_low = sha_hex.lower()
                if corpus_name == "eu_vat_directive_2006_112":
                    art_key = ident[4:] if ident.startswith("art_") else ident
                    art_obj = eu_arts.get(art_key)
                    if not isinstance(art_obj, dict):
                        errors.append(
                            {
                                "scope": "vat_directive_bridge",
                                "pin": provision,
                                "reason": "eu_article_missing_in_json",
                                "identifier": ident,
                            }
                        )
                        continue
                    json_sha = str(art_obj.get("text_sha256") or "").lower()
                    recomp_sha = sha256_normalize_v1(str(art_obj.get("verbatim_text") or ""))
                    if sha_low != json_sha or json_sha != recomp_sha:
                        errors.append(
                            {
                                "scope": "vat_directive_bridge",
                                "pin": provision,
                                "reason": "eu_article_sha256_mismatch",
                                "lean": sha_low,
                                "json": json_sha,
                                "recomputed": recomp_sha,
                            }
                        )
                    else:
                        counts["vat_pins_ok"] += 1
                elif corpus_name == "fiscal_code_official":
                    art_obj = official_by_dom.get(ident)
                    if art_obj is None:
                        errors.append(
                            {
                                "scope": "vat_directive_bridge",
                                "pin": provision,
                                "reason": "fc_dom_id_missing_in_json",
                                "identifier": ident,
                            }
                        )
                        continue
                    recomp_sha = sha256_normalize_v1(str(art_obj.get("text") or ""))
                    json_sha = str(art_obj.get("text_sha256") or recomp_sha).lower()
                    if sha_low != recomp_sha or sha_low != json_sha:
                        errors.append(
                            {
                                "scope": "vat_directive_bridge",
                                "pin": provision,
                                "reason": "fc_article_sha256_mismatch",
                                "lean": sha_low,
                                "json": json_sha,
                                "recomputed": recomp_sha,
                            }
                        )
                    else:
                        counts["vat_pins_ok"] += 1
                elif corpus_name == "historical_2025_regimes":
                    m_art = re.search(r"Art\.\s*(\d+(?:\^\d+)?)", provision)
                    art_key = m_art.group(1) if m_art else ""
                    hist_entry = hist_arts.get(art_key)
                    versions = hist_entry.get("versions", []) if isinstance(hist_entry, dict) else []
                    ver = next((v for v in versions if v.get("commit_sha") == ident), None)
                    if ver is None:
                        errors.append(
                            {
                                "scope": "vat_directive_bridge",
                                "pin": provision,
                                "reason": "historical_commit_missing_in_json",
                                "identifier": ident,
                            }
                        )
                        continue
                    json_sha = str(ver.get("normalize_v1_sha256") or "").lower()
                    recomp_sha = sha256_normalize_v1(str(ver.get("markdown") or ""))
                    if sha_low != json_sha or json_sha != recomp_sha:
                        errors.append(
                            {
                                "scope": "vat_directive_bridge",
                                "pin": provision,
                                "reason": "historical_sha256_mismatch",
                                "lean": sha_low,
                                "json": json_sha,
                                "recomputed": recomp_sha,
                            }
                        )
                    else:
                        counts["vat_pins_ok"] += 1
                else:
                    errors.append(
                        {
                            "scope": "vat_directive_bridge",
                            "pin": provision,
                            "reason": "unknown_corpus",
                            "corpus": corpus_name,
                        }
                    )

    # -------------------------------------------------------------------------
    # 4. RoFiscal/Oracles/ANAF.lean vs anaf_d212_examples.json, PDF (pypdf!), historical_2025_regimes.json
    # -------------------------------------------------------------------------
    if not ANAF_ORACLE_LEAN.is_file():
        errors.append({"scope": "anaf_oracle", "reason": "missing_lean_file", "path": str(ANAF_ORACLE_LEAN)})
    elif isinstance(anaf_doc, dict) and isinstance(hist_doc, dict):
        anaf_clean = _strip_lean_comments(ANAF_ORACLE_LEAN.read_text(encoding="utf-8"))

        # 4a. anafGuidePdfSha256 + raw PDF disk SHA-256 + pypdf non-empty text extraction (Astra B4)
        pdf_pin = _extract_lean_scalar_nat_def(anaf_clean, "anafGuidePdfSha256")
        counts["anaf_pins_checked"] += 1
        src_meta = anaf_doc.get("source") if isinstance(anaf_doc.get("source"), dict) else {}
        json_pdf_sha = str(src_meta.get("sha256") or "").lower()
        disk_pdf_sha = hashlib.sha256(ANAF_GUIDE_PDF.read_bytes()).hexdigest() if ANAF_GUIDE_PDF.is_file() else ""
        if pdf_pin is None:
            errors.append({"scope": "anaf_oracle", "pin": "anafGuidePdfSha256", "reason": "missing_or_unparseable_pin"})
        else:
            pin_hex = f"{pdf_pin:064x}"
            if pin_hex != json_pdf_sha or not disk_pdf_sha or pin_hex != disk_pdf_sha:
                errors.append(
                    {
                        "scope": "anaf_oracle",
                        "pin": "anafGuidePdfSha256",
                        "reason": "pdf_sha256_mismatch",
                        "lean": pin_hex,
                        "json": json_pdf_sha,
                        "disk": disk_pdf_sha,
                    }
                )
            else:
                counts["anaf_pins_ok"] += 1

        if not ANAF_GUIDE_PDF.is_file():
            errors.append({"scope": "anaf_oracle", "reason": "missing_anaf_pdf", "path": str(ANAF_GUIDE_PDF)})
        else:
            try:
                import pypdf  # type: ignore[import-not-found]
            except ImportError as exc:
                errors.append({"scope": "anaf_oracle", "reason": "pypdf_import_failed", "error": str(exc)})
            else:
                try:
                    reader = pypdf.PdfReader(str(ANAF_GUIDE_PDF))
                    page_texts = [(page.extract_text() or "").strip() for page in reader.pages]
                except Exception as exc:  # noqa: BLE001
                    errors.append({"scope": "anaf_oracle", "reason": "pypdf_read_failed", "error": str(exc)})
                    page_texts = []
                counts["anaf_pdf_pages"] = len(page_texts)
                counts["anaf_pdf_nonempty_pages"] = sum(1 for t in page_texts if t)
                expected_pages = src_meta.get("page_count")
                if len(page_texts) == 0 or counts["anaf_pdf_nonempty_pages"] == 0:
                    errors.append(
                        {
                            "scope": "anaf_oracle",
                            "reason": "blank_or_unreadable_anaf_pdf",
                            "pages": len(page_texts),
                            "nonempty_pages": counts["anaf_pdf_nonempty_pages"],
                        }
                    )
                elif isinstance(expected_pages, int) and len(page_texts) != expected_pages:
                    errors.append(
                        {
                            "scope": "anaf_oracle",
                            "reason": "anaf_pdf_page_count_mismatch",
                            "expected": expected_pages,
                            "actual": len(page_texts),
                        }
                    )
                else:
                    # Verify every example's cited pages have non-empty extracted text in BOTH PDF and JSON
                    for ex in anaf_doc.get("examples", []):
                        ex_num = ex.get("example_number")
                        for pg in ex.get("pages", []):
                            if not isinstance(pg, int) or pg < 1 or pg > len(page_texts) or not page_texts[pg - 1]:
                                errors.append(
                                    {
                                        "scope": "anaf_oracle",
                                        "reason": "blank_or_missing_example_pdf_page",
                                        "example": ex_num,
                                        "page": pg,
                                    }
                                )
                        vpages = ex.get("verbatim_pages")
                        if not isinstance(vpages, list) or len(vpages) == 0:
                            errors.append(
                                {"scope": "anaf_oracle", "reason": "missing_json_verbatim_pages", "example": ex_num}
                            )
                        else:
                            for vp in vpages:
                                if not str(vp.get("raw_text") or "").strip() or not str(vp.get("normalized_text") or "").strip():
                                    errors.append(
                                        {
                                            "scope": "anaf_oracle",
                                            "reason": "blank_json_verbatim_page",
                                            "example": ex_num,
                                            "page": vp.get("page"),
                                        }
                                    )

                    # Astra D13: Cross-check on-disk `anaf_d212_examples.json` against in-memory regeneration
                    # from `parse_external_acts.build_anaf_d212_examples(ANAF_GUIDE_PDF)` so tampering derived
                    # oracle figures (e.g. Ex. 3 `26530 -> 99999`) fails loudly.
                    try:
                        pea_mod = _load_local_parse_external_acts()
                        regen_anaf = pea_mod.build_anaf_d212_examples(ANAF_GUIDE_PDF)
                    except Exception as exc:  # noqa: BLE001
                        errors.append(
                            {
                                "scope": "anaf_oracle",
                                "reason": "anaf_examples_regeneration_failed",
                                "error": str(exc),
                            }
                        )
                    else:
                        def _anaf_cmp_view(payload: dict[str, Any]) -> dict[str, Any]:
                            view = copy.deepcopy(payload)
                            for ex_item in view.get("examples", []):
                                if isinstance(ex_item, dict) and isinstance(ex_item.get("verbatim_pages"), list):
                                    for vp_item in ex_item["verbatim_pages"]:
                                        if isinstance(vp_item, dict):
                                            for txt_k in ("raw_text", "normalized_text"):
                                                if isinstance(vp_item.get(txt_k), str):
                                                    vp_item[txt_k] = re.sub(r"\s+", "", vp_item[txt_k])
                            return view

                        disk_view = _anaf_cmp_view(anaf_doc)
                        regen_view = _anaf_cmp_view(regen_anaf)
                        if disk_view != regen_view:
                            diff_keys = sorted(
                                k for k in (set(disk_view.keys()) | set(regen_view.keys()))
                                if disk_view.get(k) != regen_view.get(k)
                            )
                            diff_examples: list[int] = []
                            disk_ex_by_num = {
                                ex.get("example_number"): ex
                                for ex in disk_view.get("examples", [])
                                if isinstance(ex, dict)
                            }
                            regen_ex_by_num = {
                                ex.get("example_number"): ex
                                for ex in regen_view.get("examples", [])
                                if isinstance(ex, dict)
                            }
                            for ex_n in sorted(set(disk_ex_by_num.keys()) | set(regen_ex_by_num.keys())):
                                if disk_ex_by_num.get(ex_n) != regen_ex_by_num.get(ex_n):
                                    if isinstance(ex_n, int):
                                        diff_examples.append(ex_n)
                            errors.append(
                                {
                                    "scope": "anaf_oracle",
                                    "reason": "anaf_examples_json_drift_vs_pdf_regeneration",
                                    "diff_top_level_keys": diff_keys,
                                    "diff_example_numbers": diff_examples,
                                }
                            )

        # 4b. historical2025vs2026Pins (5 records x 3 digests) + art97_2025_08_01_sha (1 digest)
        hist_arts = hist_doc.get("articles") if isinstance(hist_doc.get("articles"), dict) else {}
        h_body, h_err = _extract_lean_def_list_body(anaf_clean, "historical2025vs2026Pins")
        if h_err is not None or h_body is None:
            errors.append({"scope": "anaf_oracle", "pin": "historical2025vs2026Pins", "reason": h_err or "missing_body"})
        else:
            blocks, b_errs = _split_lean_record_blocks(h_body, "historical2025vs2026Pins")
            errors.extend(b_errs)
            if not blocks:
                errors.append({"scope": "anaf_oracle", "pin": "historical2025vs2026Pins", "reason": "empty_pin_list"})
            for idx, block in enumerate(blocks):
                fields, f_errs = _parse_lean_record_fields(block, "historical2025vs2026Pins", idx)
                errors.extend(f_errs)
                art_num = _parse_lean_desig_expr(fields.get("art", ""))
                eff2025_ymd = _parse_lean_ymd_literal(fields.get("effective2025Day", ""))
                obs_ymd = _parse_lean_ymd_literal(fields.get("mirrorObservationDay", ""))
                sha2025 = _parse_lean_nat_literal(fields.get("sha2025NormalizeV1", ""))
                sha_amend = _parse_lean_nat_literal(fields.get("shaAmendedNormalizeV1", ""))
                sha_off = _parse_lean_nat_literal(fields.get("shaOfficial2026_12_10", ""))
                counts["anaf_pins_checked"] += 3
                if (
                    art_num is None
                    or eff2025_ymd is None
                    or obs_ymd is None
                    or sha2025 is None
                    or sha_amend is None
                    or sha_off is None
                ):
                    errors.append(
                        {"scope": "anaf_oracle", "pin": f"historical2025vs2026Pins[{idx}]", "reason": "unparseable_fields"}
                    )
                    continue
                art_str = desig_num_to_str(art_num)
                h_art = hist_arts.get(art_str)
                if not isinstance(h_art, dict):
                    errors.append(
                        {"scope": "anaf_oracle", "art": art_str, "reason": "article_missing_in_historical_json"}
                    )
                    continue
                vers_by_date = {
                    str(v.get("observed_commit_date") or ""): v for v in h_art.get("versions", []) if isinstance(v, dict)
                }

                # sha2025NormalizeV1
                d2025 = _format_ymd_iso(eff2025_ymd)
                v2025 = vers_by_date.get(d2025)
                if v2025 is None:
                    errors.append({"scope": "anaf_oracle", "art": art_str, "date": d2025, "reason": "missing_2025_version"})
                else:
                    pin_hex = f"{sha2025:064x}"
                    json_sha = str(v2025.get("normalize_v1_sha256") or "").lower()
                    recomp_sha = sha256_normalize_v1(str(v2025.get("markdown") or ""))
                    if pin_hex != json_sha or json_sha != recomp_sha:
                        errors.append(
                            {
                                "scope": "anaf_oracle",
                                "art": art_str,
                                "field": "sha2025NormalizeV1",
                                "reason": "sha256_mismatch",
                                "lean": pin_hex,
                                "json": json_sha,
                                "recomputed": recomp_sha,
                            }
                        )
                    else:
                        counts["anaf_pins_ok"] += 1

                # shaAmendedNormalizeV1
                d_obs = _format_ymd_iso(obs_ymd)
                v_obs = vers_by_date.get(d_obs)
                if v_obs is None:
                    errors.append({"scope": "anaf_oracle", "art": art_str, "date": d_obs, "reason": "missing_amended_version"})
                else:
                    pin_hex = f"{sha_amend:064x}"
                    json_sha = str(v_obs.get("normalize_v1_sha256") or "").lower()
                    recomp_sha = sha256_normalize_v1(str(v_obs.get("markdown") or ""))
                    if pin_hex != json_sha or json_sha != recomp_sha:
                        errors.append(
                            {
                                "scope": "anaf_oracle",
                                "art": art_str,
                                "field": "shaAmendedNormalizeV1",
                                "reason": "sha256_mismatch",
                                "lean": pin_hex,
                                "json": json_sha,
                                "recomputed": recomp_sha,
                            }
                        )
                    else:
                        counts["anaf_pins_ok"] += 1

                # shaOfficial2026_12_10
                pin_off_hex = f"{sha_off:064x}"
                hist_off_sha = str(h_art.get("official_2026_12_10_text_sha256") or "").lower()
                fc_art = official_by_art.get(art_str)
                fc_off_sha = sha256_normalize_v1(str(fc_art.get("text") or "")) if fc_art else ""
                if pin_off_hex != hist_off_sha or not fc_off_sha or pin_off_hex != fc_off_sha:
                    errors.append(
                        {
                            "scope": "anaf_oracle",
                            "art": art_str,
                            "field": "shaOfficial2026_12_10",
                            "reason": "sha256_mismatch",
                            "lean": pin_off_hex,
                            "historical_json": hist_off_sha,
                            "official_json": fc_off_sha,
                        }
                    )
                else:
                    counts["anaf_pins_ok"] += 1

        # art97_2025_08_01_sha
        art97_mid_pin = _extract_lean_scalar_nat_def(anaf_clean, "art97_2025_08_01_sha")
        counts["anaf_pins_checked"] += 1
        h97 = hist_arts.get("97") if isinstance(hist_arts.get("97"), dict) else {}
        v97_aug = next(
            (v for v in h97.get("versions", []) if isinstance(v, dict) and v.get("observed_commit_date") == "2025-08-01"),
            None,
        )
        if art97_mid_pin is None or v97_aug is None:
            errors.append(
                {"scope": "anaf_oracle", "pin": "art97_2025_08_01_sha", "reason": "missing_pin_or_json_version"}
            )
        else:
            pin_hex = f"{art97_mid_pin:064x}"
            json_sha = str(v97_aug.get("normalize_v1_sha256") or "").lower()
            recomp_sha = sha256_normalize_v1(str(v97_aug.get("markdown") or ""))
            if pin_hex != json_sha or json_sha != recomp_sha:
                errors.append(
                    {
                        "scope": "anaf_oracle",
                        "pin": "art97_2025_08_01_sha",
                        "reason": "sha256_mismatch",
                        "lean": pin_hex,
                        "json": json_sha,
                        "recomputed": recomp_sha,
                    }
                )
            else:
                counts["anaf_pins_ok"] += 1

    # -------------------------------------------------------------------------
    # 5. Art. 45(24) exact date pair in manifest.jsonl AND amendment_events.jsonl (Astra D13)
    # -------------------------------------------------------------------------
    if not MANIFEST_JSONL.is_file():
        errors.append({"scope": "art45_24_dates", "reason": "missing_manifest_jsonl", "path": str(MANIFEST_JSONL)})
    else:
        m45_24 = [
            json.loads(line)
            for line in MANIFEST_JSONL.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        m45_24 = [
            r for r in m45_24 if r.get("kind") == "paragraph" and str(r.get("art")) == "45" and str(r.get("para")) == "24"
        ]
        if len(m45_24) != 1:
            errors.append(
                {
                    "scope": "art45_24_dates",
                    "source": "manifest.jsonl",
                    "reason": "expected_single_art45_24_record",
                    "count": len(m45_24),
                }
            )
        else:
            rec = m45_24[0]
            if (
                rec.get("legal_status") != "eliminated"
                or rec.get("eliminated") is not True
                or rec.get("operative") is not False
                or rec.get("repealed") is not False
                or rec.get("eliminated_on") != "2026-01-01"
                or rec.get("eliminated_published_on") != "2025-12-24"
            ):
                errors.append(
                    {
                        "scope": "art45_24_dates",
                        "source": "manifest.jsonl",
                        "reason": "art45_24_date_or_status_mismatch",
                        "expected": {
                            "legal_status": "eliminated",
                            "eliminated_on": "2026-01-01",
                            "eliminated_published_on": "2025-12-24",
                        },
                        "actual": {
                            "legal_status": rec.get("legal_status"),
                            "eliminated": rec.get("eliminated"),
                            "operative": rec.get("operative"),
                            "repealed": rec.get("repealed"),
                            "eliminated_on": rec.get("eliminated_on"),
                            "eliminated_published_on": rec.get("eliminated_published_on"),
                        },
                    }
                )
            else:
                counts["art45_24_checks_ok"] += 1

    if not AMENDMENT_EVENTS_JSONL.is_file():
        errors.append(
            {"scope": "art45_24_dates", "reason": "missing_amendment_events_jsonl", "path": str(AMENDMENT_EVENTS_JSONL)}
        )
    else:
        ev45_24 = [
            json.loads(line)
            for line in AMENDMENT_EVENTS_JSONL.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        ev45_24 = [
            r
            for r in ev45_24
            if str(r.get("art")) == "45" and str(r.get("para")) == "24" and r.get("op") == "eliminat"
        ]
        if len(ev45_24) != 1:
            errors.append(
                {
                    "scope": "art45_24_dates",
                    "source": "amendment_events.jsonl",
                    "reason": "expected_single_art45_24_elimination_event",
                    "count": len(ev45_24),
                }
            )
        else:
            ev = ev45_24[0]
            if ev.get("effective_date") != "2026-01-01" or ev.get("published_date") != "2025-12-24":
                errors.append(
                    {
                        "scope": "art45_24_dates",
                        "source": "amendment_events.jsonl",
                        "reason": "art45_24_event_date_mismatch",
                        "expected": {"effective_date": "2026-01-01", "published_date": "2025-12-24"},
                        "actual": {
                            "effective_date": ev.get("effective_date"),
                            "published_date": ev.get("published_date"),
                        },
                    }
                )
            else:
                counts["art45_24_checks_ok"] += 1

    total_pins_checked = (
        counts["cpf_pins_checked"]
        + counts["norme_pins_checked"]
        + counts["vat_pins_checked"]
        + counts["anaf_pins_checked"]
    )
    total_pins_ok = (
        counts["cpf_pins_ok"]
        + counts["norme_pins_ok"]
        + counts["vat_pins_ok"]
        + counts["anaf_pins_ok"]
    )
    passed = (
        len(errors) == 0
        and total_pins_checked > 0
        and total_pins_ok == total_pins_checked
        and counts["anaf_pdf_nonempty_pages"] > 0
        and counts["art45_24_checks_ok"] == 2
    )
    return {
        "passed": passed,
        "total_pins_checked": total_pins_checked,
        "total_pins_ok": total_pins_ok,
        **counts,
        "error_count": len(errors),
        "errors": errors,
    }


def run_subprocess_step(cmd: list[str], cwd: Path) -> dict[str, Any]:
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=run_env(),
        capture_output=True,
        text=True,
    )
    return {
        "passed": proc.returncode == 0,
        "returncode": proc.returncode,
        "command": " ".join(cmd),
        "stdout_tail": proc.stdout.strip().splitlines()[-12:],
        "stderr_tail": proc.stderr.strip().splitlines()[-12:],
    }


def check_oug52_provenance() -> dict[str, Any]:
    """Bind the enacted changes to the archived portal document and Art. 331 proof."""
    source = ROOT / "data/raw/legislatie_just_ro_317178.html"
    gold = LEAN_DIR / "RoFiscal/Articles/TitleVII.lean"
    expected = "89183bb4fb30fe030f1304c5743093c28de276025fd80e22540631a488014eb9"
    actual = hashlib.sha256(source.read_bytes()).hexdigest() if source.is_file() else None
    pin = f"def art331Oug52PortalSha256 : Nat := 0x{expected}"
    pinned = pin in " ".join(gold.read_text(encoding="utf-8").split())
    return {
        "passed": actual == expected and pinned,
        "document_id": 317178,
        "sha256": actual,
        "gold_pin_matches": pinned,
    }


def verify_local() -> dict[str, Any]:
    """Run full offline CI verification (13 gates, including OUG 52/2026): manifest spans & legal status, Batch A / B / C / D provenance, HG 1/2016 111-example oracle, L3/ANAF pins & Art. 45(24) dates, triage quotes, lake build, root citation inventory parity, leanchecker, and roundtrip."""
    oug52_res = check_oug52_provenance()
    manifest_res = check_manifest_spans()
    batch_a_res = check_batch_a_provenance()
    batch_b_res = verify_batch_b_provenance()
    batch_c_res = verify_batch_c_provenance()
    batch_d_res = verify_batch_d_provenance()
    hg111_res = verify_hg111_examples_oracle()
    l3_anaf_res = check_l3_and_anaf_pins()
    triage_res = run_subprocess_step([sys.executable, str(ROOT / "scripts/verify_triage_quotes.py")], ROOT)
    lake_build_res = run_subprocess_step(["lake", "build"], LEAN_DIR)
    root_cite_parity_res = check_root_citation_inventory_parity()
    leanchecker_res = run_subprocess_step(["lake", "env", "leanchecker", "RoFiscal"], LEAN_DIR)
    roundtrip_res = run_subprocess_step(
        [
            sys.executable,
            str(ROOT / "scripts/verify_roundtrip.py"),
            "--manifest",
            str(MANIFEST_JSONL),
            "--lean-dir",
            str(LEAN_DIR),
        ],
        ROOT,
    )

    all_passed = (
        manifest_res["passed"]
        and oug52_res["passed"]
        and batch_a_res["passed"]
        and batch_b_res["passed"]
        and batch_c_res["passed"]
        and batch_d_res["passed"]
        and hg111_res["passed"]
        and l3_anaf_res["passed"]
        and triage_res["passed"]
        and lake_build_res["passed"]
        and root_cite_parity_res["passed"]
        and leanchecker_res["passed"]
        and roundtrip_res["passed"]
    )
    return {
        "mode": "verify_local",
        "passed": all_passed,
        "steps": {
            "manifest_byte_span_sha256_and_legal_status": manifest_res,
            "oug52_provenance": oug52_res,
            "batch_a_provenance": batch_a_res,
            "batch_b_provenance": batch_b_res,
            "batch_c_provenance": batch_c_res,
            "batch_d_provenance": batch_d_res,
            "hg111_examples_oracle": hg111_res,
            "l3_and_anaf_pins_and_art45_24": l3_anaf_res,
            "verify_triage_quotes": triage_res,
            "lake_build": lake_build_res,
            "root_citation_inventory_parity": root_cite_parity_res,
            "leanchecker_RoFiscal": leanchecker_res,
            "verify_roundtrip": roundtrip_res,
        },
    }


class _CanonicalArticleParser(HTMLParser):
    """Extract canonical S_ART elements strictly inside `<div id="div_Formaconsolidata">`, skipping `_SHORT` previews and `S_NTA` notes."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.in_forma = False
        self.forma_div_depth = 0
        self.in_art = False
        self.art_span_depth = 0
        self.in_ttl = False
        self.ttl_span_depth = 0
        self.skip_span_depth = 0
        self.in_sup = False
        self.cur_ttl: list[str] = []
        self.cur_body: list[str] = []
        self.articles: list[tuple[str, str]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_map = dict(attrs)
        if not self.in_forma:
            if tag == "div" and attr_map.get("id") == "div_Formaconsolidata":
                self.in_forma = True
                self.forma_div_depth = 1
            return

        if tag == "div":
            self.forma_div_depth += 1

        if tag == "span":
            classes = (attr_map.get("class") or "").split()
            if not self.in_art:
                if "S_ART" in classes:
                    self.in_art = True
                    self.art_span_depth = 1
                    self.skip_span_depth = 0
                    self.cur_ttl = []
                    self.cur_body = []
                return
            self.art_span_depth += 1
            if self.skip_span_depth > 0:
                self.skip_span_depth += 1
                return
            if any(c == "S_NTA" or c.endswith("_SHORT") for c in classes):
                self.skip_span_depth = 1
                return
            if not self.in_ttl and "S_ART_TTL" in classes:
                self.in_ttl = True
                self.ttl_span_depth = 1
            elif self.in_ttl:
                self.ttl_span_depth += 1
            self.cur_body.append(" ")
            if self.in_ttl:
                self.cur_ttl.append(" ")
        elif self.in_art and self.skip_span_depth == 0:
            if tag == "sup":
                self.in_sup = True
                self.cur_body.append("^")
                if self.in_ttl:
                    self.cur_ttl.append("^")
            else:
                self.cur_body.append(" ")
                if self.in_ttl:
                    self.cur_ttl.append(" ")

    def handle_endtag(self, tag: str) -> None:
        if not self.in_forma:
            return

        if tag == "sup" and self.in_art and self.skip_span_depth == 0:
            self.in_sup = False
        elif tag == "span" and self.in_art:
            if self.skip_span_depth > 0:
                self.skip_span_depth -= 1
            elif self.in_ttl:
                self.ttl_span_depth -= 1
                if self.ttl_span_depth == 0:
                    self.in_ttl = False
            self.art_span_depth -= 1
            if self.art_span_depth == 0:
                self.in_art = False
                self.skip_span_depth = 0
                self.articles.append(("".join(self.cur_ttl), "".join(self.cur_body)))
        elif tag == "div":
            self.forma_div_depth -= 1
            if self.forma_div_depth == 0:
                self.in_forma = False

    def handle_data(self, data: str) -> None:
        if not self.in_art or self.skip_span_depth > 0:
            return
        chunk = data.strip() if self.in_sup else data
        self.cur_body.append(chunk)
        if self.in_ttl:
            self.cur_ttl.append(chunk)


def extract_html_article_digests(html_bytes: bytes) -> dict[str, str]:
    """Extract per-article normalize_v1 SHA-256 digests strictly from canonical `div_Formaconsolidata` `S_ART` bodies."""
    text = html_bytes.decode("utf-8", errors="replace")
    parser = _CanonicalArticleParser()
    parser.feed(text)
    parser.close()

    art_hashes: dict[str, str] = {}
    desig_re = re.compile(r"Articolul\s+(\d+(?:\^\d+)?)", re.IGNORECASE)
    for ttl_clean, body_clean in parser.articles:
        desig_m = desig_re.search(ttl_clean)
        if not desig_m:
            continue
        desig = desig_m.group(1)
        art_hashes[desig] = sha256_normalize_v1(body_clean)
    return art_hashes


def check_live(timeout_sec: int = 15) -> dict[str, Any]:
    """Check live legislatie.just.ro DetaliiDocument/171282 against local snapshot SHA-256."""
    if not RAW_HTML.exists():
        raise RuntimeError(f"Missing local raw HTML snapshot: {RAW_HTML}")

    local_bytes = RAW_HTML.read_bytes()
    local_sha = hashlib.sha256(local_bytes).hexdigest()
    headers = {"User-Agent": "RoFiscal-Legislative-CI/1.0 (+https://legislatie.just.ro)"}

    head_meta: dict[str, Any] = {}
    try:
        head_req = urllib.request.Request(PORTAL_URL, method="HEAD", headers=headers)
        with urllib.request.urlopen(head_req, timeout=timeout_sec) as resp:
            head_meta = {
                "status": getattr(resp, "status", None),
                "etag": resp.headers.get("ETag"),
                "last_modified": resp.headers.get("Last-Modified"),
                "content_length": resp.headers.get("Content-Length"),
            }
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        head_meta = {"error": f"{type(exc).__name__}: {exc}"}

    try:
        get_req = urllib.request.Request(PORTAL_URL, method="GET", headers=headers)
        with urllib.request.urlopen(get_req, timeout=timeout_sec) as resp:
            live_bytes = resp.read()
            live_status = getattr(resp, "status", None)
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        return {
            "mode": "check_live",
            "url": PORTAL_URL,
            "network_reachable": False,
            "error": f"{type(exc).__name__}: {exc}",
            "head": head_meta,
            "local_sha256": local_sha,
            "local_size_bytes": len(local_bytes),
        }

    live_sha = hashlib.sha256(live_bytes).hexdigest()
    identical = live_sha == local_sha
    diff_report: dict[str, Any] = {
        "added_articles": [],
        "removed_articles": [],
        "changed_articles": [],
    }
    if not identical:
        local_arts = extract_html_article_digests(local_bytes)
        live_arts = extract_html_article_digests(live_bytes)
        local_keys = set(local_arts)
        live_keys = set(live_arts)
        diff_report["added_articles"] = sorted(live_keys - local_keys, key=desig_str_to_num)
        diff_report["removed_articles"] = sorted(local_keys - live_keys, key=desig_str_to_num)
        diff_report["changed_articles"] = sorted(
            (k for k in (local_keys & live_keys) if local_arts[k] != live_arts[k]),
            key=desig_str_to_num,
        )

    return {
        "mode": "check_live",
        "url": PORTAL_URL,
        "network_reachable": True,
        "http_status": live_status,
        "head": head_meta,
        "local_sha256": local_sha,
        "live_sha256": live_sha,
        "local_size_bytes": len(local_bytes),
        "live_size_bytes": len(live_bytes),
        "unchanged": identical,
        "article_diff": diff_report,
    }


def discover_checks_citation_files(checks_path: Path | None = None) -> tuple[list[Path], list[str]]:
    """Derive root citation modules directly from `RoFiscal/Checks.lean` and its `import RoFiscal.<Mod>` declarations."""
    target = checks_path if checks_path is not None else CHECKS_LEAN
    if not target.exists():
        raise RuntimeError(f"Missing root Checks module: {target}")

    clean = _strip_lean_comments(target.read_text(encoding="utf-8"))
    discovered: list[Path] = [target]
    seen: set[Path] = {target.resolve()}
    missing_imports: list[str] = []

    for mod_name in LEAN_IMPORT_RE.findall(clean):
        mod_path = LEAN_DIR / Path(*mod_name.split(".")).with_suffix(".lean")
        if not mod_path.exists():
            missing_imports.append(mod_name)
            continue
        resolved = mod_path.resolve()
        if resolved not in seen:
            seen.add(resolved)
            discovered.append(mod_path)
    return discovered, missing_imports


def discover_lean_cite_files(checks_path: Path | None = None) -> list[Path]:
    """Return all root `Checks.lean` citation modules plus L3/Oracle bridge files, deduplicated in deterministic order."""
    checks_files, _missing = discover_checks_citation_files(checks_path)
    ordered: list[Path] = list(checks_files)
    seen: set[Path] = {p.resolve() for p in ordered}
    for extra in L3_ORACLE_PIN_FILES:
        if extra.exists() and extra.resolve() not in seen:
            seen.add(extra.resolve())
            ordered.append(extra)
    return ordered


def _iter_lean_cite_list_blocks(clean_src: str) -> list[tuple[str, int, str]]:
    """Extract every `def <name> : List Cite := [ ... ]` literal block with its start offset in comment-stripped source."""
    blocks: list[tuple[str, int, str]] = []
    n = len(clean_src)
    for m in CITE_LIST_DEF_RE.finditer(clean_src):
        def_name = m.group(1)
        body_start = m.end()
        depth = 1
        in_str = False
        i = body_start
        while i < n and depth > 0:
            ch = clean_src[i]
            if in_str:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
            elif ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    blocks.append((def_name, body_start, clean_src[body_start:i]))
                    break
            i += 1
    return blocks


def parse_lean_pinned_cites(cite_files: list[Path] | None = None) -> list[dict[str, Any]]:
    """Extract all active root `Cite` pins from `Checks.lean` + its imports, plus ANAF/L3 Fiscal Code pins."""
    pins: list[dict[str, Any]] = []
    scan_files = cite_files if cite_files is not None else discover_lean_cite_files()

    for path in scan_files:
        if not path.exists():
            continue
        rel = str(path.relative_to(ROOT))
        text = path.read_text(encoding="utf-8")

        if "Cite" in text:
            clean = _strip_lean_comments(text)
            for def_name, body_start, body in _iter_lean_cite_list_blocks(clean):
                for m in CITE_STRUCT_RE.finditer(body):
                    art_num = int(m.group(1))
                    para_num = int(m.group(2))
                    sha_int = int(m.group(3), 0)
                    # Exclude intentional repealed Art. 27 sentinel and any negative-control test literals
                    if art_num == REPEALED_SENTINEL_ART_NUM or sha_int < (1 << 128):
                        continue
                    lineno = clean.count("\n", 0, body_start + m.start()) + 1
                    pins.append(
                        {
                            "file": rel,
                            "line": lineno,
                            "list_name": def_name,
                            "pin_kind": "Cite",
                            "art_num": art_num,
                            "para_num": para_num,
                            "art_str": desig_num_to_str(art_num),
                            "para_str": desig_num_to_str(para_num),
                            "pinned_sha256": f"{sha_int:064x}",
                        }
                    )

        if path.name == "Anaf.lean":
            for m in ANAF_HIST_PIN_RE.finditer(text):
                art_num = int(m.group(1))
                sha_int = int(m.group(2), 0)
                lineno = text.count("\n", 0, m.start()) + 1
                pins.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "pin_kind": "HistoricalAmendmentPin.shaOfficial2026_12_10",
                        "art_num": art_num,
                        "para_num": 0,
                        "art_str": desig_num_to_str(art_num),
                        "para_str": "",
                        "pinned_sha256": f"{sha_int:064x}",
                    }
                )

        if path.name == "VatDirectiveBridge.lean":
            clean = _strip_lean_comments(text)
            ps_body, ps_err = _extract_lean_def_list_body(clean, "pinnedSources")
            if ps_err is None and ps_body is not None:
                blocks, _ = _split_lean_record_blocks(ps_body, "pinnedSources")
                for idx, block in enumerate(blocks):
                    fields, f_errs = _parse_lean_record_fields(block, "pinnedSources", idx)
                    if f_errs:
                        continue
                    corpus_name = _parse_lean_string_literal(fields.get("corpus", ""))
                    provision = _parse_lean_string_literal(fields.get("provision", ""))
                    sha_hex = _parse_lean_string_literal(fields.get("sha256", ""))
                    if corpus_name != "fiscal_code_official" or not provision or not sha_hex:
                        continue
                    m_art = re.search(r"Art\.\s*(\d+(?:\^\d+)?)", provision)
                    if not m_art:
                        continue
                    art_str = m_art.group(1)
                    art_num = desig_str_to_num(art_str)
                    pos = text.find(sha_hex)
                    lineno = text.count("\n", 0, pos) + 1 if pos >= 0 else 1
                    pins.append(
                        {
                            "file": rel,
                            "line": lineno,
                            "pin_kind": "VatDirectiveBridge.SourceDigestPin",
                            "art_num": art_num,
                            "para_num": 0,
                            "art_str": art_str,
                            "para_str": "",
                            "pinned_sha256": sha_hex.lower(),
                        }
                    )

        if path.name == "MethodologicalNormsBridge.lean":
            clean = _strip_lean_comments(text)
            # Active-target NormRef lists (targetExistsActiveNormRefs, substantivelyConflictingNormRefs)
            for list_name in ("targetExistsActiveNormRefs", "substantivelyConflictingNormRefs"):
                body, err = _extract_lean_def_list_body(clean, list_name)
                if err is not None or body is None:
                    continue
                blocks, _ = _split_lean_record_blocks(body, list_name)
                for idx, block in enumerate(blocks):
                    fields, f_errs = _parse_lean_record_fields(block, list_name, idx)
                    if f_errs:
                        continue
                    art_num = _parse_lean_desig_expr(fields.get("target", ""))
                    para_num = _parse_lean_desig_expr(fields.get("targetPara", "0")) if "targetPara" in fields else 0
                    sha_lit = fields.get("normTextSha", "")
                    if art_num is None or para_num is None:
                        continue
                    pos = text.find(sha_lit) if sha_lit else -1
                    lineno = text.count("\n", 0, pos) + 1 if pos >= 0 else 1
                    pins.append(
                        {
                            "file": rel,
                            "line": lineno,
                            "pin_kind": f"MethodologicalNormsBridge.{list_name}",
                            "art_num": art_num,
                            "para_num": para_num,
                            "art_str": desig_num_to_str(art_num),
                            "para_str": desig_num_to_str(para_num),
                            "pinned_sha256": None,
                        }
                    )
            # WorkedExampleMeta records citing live Fiscal Code articles
            for blk_idx, (_off, block) in enumerate(_iter_lean_brace_blocks(clean)):
                if "exampleTextSha" not in block or "targetArt" not in block:
                    continue
                fields, f_errs = _parse_lean_record_fields(block, "WorkedExampleMeta", blk_idx)
                if f_errs:
                    continue
                art_num = _parse_lean_desig_expr(fields.get("targetArt", ""))
                sha_lit = fields.get("exampleTextSha", "")
                if art_num is None:
                    continue
                pos = text.find(sha_lit) if sha_lit else -1
                lineno = text.count("\n", 0, pos) + 1 if pos >= 0 else 1
                pins.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "pin_kind": "MethodologicalNormsBridge.WorkedExampleMeta",
                        "art_num": art_num,
                        "para_num": 0,
                        "art_str": desig_num_to_str(art_num),
                        "para_str": "",
                        "pinned_sha256": None,
                    }
                )
    return pins


def check_root_citation_inventory_parity() -> dict[str, Any]:
    """Verify exact set parity between Python-discovered root `Cite` keys and Lean `Checks.distinctActiveCiteKeysMergedEstate`."""
    checks_files, missing_imports = discover_checks_citation_files()
    all_pins = parse_lean_pinned_cites()
    cite_pins = [p for p in all_pins if p["pin_kind"] == "Cite"]

    python_keys: set[tuple[int, int]] = {(p["art_num"], p["para_num"]) for p in cite_pins}
    sentinel_leaks = [p for p in cite_pins if p["art_num"] == REPEALED_SENTINEL_ART_NUM]

    # Verify every `{ ... }` record block inside every `def ... : List Cite := [ ... ]` parsed cleanly
    unparsed_cite_blocks: list[dict[str, Any]] = []
    cite_counts_by_file: dict[str, int] = {}
    for p in cite_pins:
        cite_counts_by_file[p["file"]] = cite_counts_by_file.get(p["file"], 0) + 1

    for path in checks_files:
        text = path.read_text(encoding="utf-8")
        if "Cite" not in text:
            continue
        clean = _strip_lean_comments(text)
        rel = str(path.relative_to(ROOT))
        for def_name, _body_start, body in _iter_lean_cite_list_blocks(clean):
            blocks, errs = _split_lean_record_blocks(body, def_name, scope=rel)
            matched = list(CITE_STRUCT_RE.finditer(body))
            if errs or len(blocks) != len(matched):
                unparsed_cite_blocks.append(
                    {
                        "file": rel,
                        "def_name": def_name,
                        "record_blocks": len(blocks),
                        "matched_cites": len(matched),
                        "parse_errors": errs[:5],
                    }
                )

    # Evaluate the authoritative Lean `RoFiscal.Checks.distinctActiveCiteKeysMergedEstate` registry
    lean_probe = (
        "import RoFiscal.Checks\n"
        "#eval IO.println (String.intercalate \"\\n\" "
        "(RoFiscal.Checks.distinctActiveCiteKeysMergedEstate.map fun (a, p) => s!\"{a},{p}\"))\n"
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_probe,
        cwd=LEAN_DIR,
        env=run_env(),
        capture_output=True,
        text=True,
    )
    lean_keys: set[tuple[int, int]] = set()
    lean_parse_errors: list[str] = []
    if proc.returncode == 0:
        for line in proc.stdout.splitlines():
            s = line.strip()
            if not s:
                continue
            m = re.fullmatch(r"(\d+),(\d+)", s)
            if not m:
                lean_parse_errors.append(s)
                continue
            lean_keys.add((int(m.group(1)), int(m.group(2))))

    missing_from_python = sorted(lean_keys - python_keys)
    extra_in_python = sorted(python_keys - lean_keys)

    # Verify every discovered root Cite SHA-256 matches `fiscal_code_official.json`
    digest_mismatches: list[dict[str, Any]] = []
    if OFFICIAL_JSON.exists():
        fc_doc = json.loads(OFFICIAL_JSON.read_text(encoding="utf-8"))
        official_sha: dict[tuple[int, int], tuple[str, bool]] = {}
        for a in fc_doc["articles"]:
            a_num = desig_str_to_num(a["desig_str"])
            a_rep = bool(a.get("repealed", False))
            official_sha[(a_num, 0)] = (sha256_normalize_v1(a["text"]), a_rep)
            for para in a["paragraphs"]:
                p_num = desig_str_to_num(para["desig_str"])
                p_rep = a_rep or bool(para.get("repealed", False))
                official_sha[(a_num, p_num)] = (sha256_normalize_v1(para["text"]), p_rep)
        for p in cite_pins:
            key = (p["art_num"], p["para_num"])
            entry = official_sha.get(key)
            if entry is None:
                digest_mismatches.append({"file": p["file"], "line": p["line"], "key": key, "reason": "missing_node"})
            else:
                actual_sha, is_rep = entry
                if is_rep:
                    digest_mismatches.append({"file": p["file"], "line": p["line"], "key": key, "reason": "repealed_node"})
                elif actual_sha != p["pinned_sha256"]:
                    digest_mismatches.append(
                        {
                            "file": p["file"],
                            "line": p["line"],
                            "key": key,
                            "reason": "sha256_mismatch",
                            "pinned": p["pinned_sha256"],
                            "official": actual_sha,
                        }
                    )
    else:
        digest_mismatches.append({"reason": f"missing_official_json:{OFFICIAL_JSON}"})

    def _fmt_keys(keys: list[tuple[int, int]]) -> list[str]:
        return [
            f"Art. {desig_num_to_str(a)}" + (f"({desig_num_to_str(pa)})" if pa else "")
            for a, pa in keys[:20]
        ]

    passed = (
        proc.returncode == 0
        and len(lean_parse_errors) == 0
        and len(missing_imports) == 0
        and len(unparsed_cite_blocks) == 0
        and len(sentinel_leaks) == 0
        and len(digest_mismatches) == 0
        and len(lean_keys) == EXPECTED_ROOT_ACTIVE_CITE_KEYS
        and len(python_keys) == EXPECTED_ROOT_ACTIVE_CITE_KEYS
        and len(missing_from_python) == 0
        and len(extra_in_python) == 0
    )
    return {
        "passed": passed,
        "expected_distinct_keys": EXPECTED_ROOT_ACTIVE_CITE_KEYS,
        "lean_registry_distinct_keys": len(lean_keys),
        "python_discovered_distinct_keys": len(python_keys),
        "python_discovered_cite_entries": len(cite_pins),
        "checks_imported_files_count": len(checks_files),
        "cite_entries_by_file": dict(sorted(cite_counts_by_file.items())),
        "missing_imported_files": missing_imports,
        "unparsed_cite_blocks_count": len(unparsed_cite_blocks),
        "unparsed_cite_blocks_sample": unparsed_cite_blocks[:10],
        "sentinel_leaks_count": len(sentinel_leaks),
        "digest_mismatches_count": len(digest_mismatches),
        "digest_mismatches_sample": digest_mismatches[:10],
        "missing_from_python_count": len(missing_from_python),
        "missing_from_python_sample": _fmt_keys(missing_from_python),
        "extra_in_python_count": len(extra_in_python),
        "extra_in_python_sample": _fmt_keys(extra_in_python),
        "lean_eval_returncode": proc.returncode,
        "lean_eval_error_tail": (
            (proc.stderr.strip().splitlines() or proc.stdout.strip().splitlines())[-10:]
            if proc.returncode != 0
            else []
        ),
    }


LEAN_CITE_FILES = discover_lean_cite_files()


def find_target_mentions_in_text(text: str, target_art: str) -> list[str]:
    """Find both direct ('art. 46^2') and chained ('art. 46^1 și 46^2') references to target_art."""
    esc = re.escape(target_art)
    # Match direct 'art. X' or chained 'art. A (si|sau|,) X'
    pat = re.compile(
        rf"(?:\bart\.?\s*(?:\d+(?:\^\d+)?\s*(?:,|și|si|sau)\s*)*{esc}(?![\d\^]))",
        re.IGNORECASE,
    )
    return [m.group(0) for m in pat.finditer(text)]


def compute_cass_band_exact(net_div_lei: Fraction, mw_lei: int = MW_2026_LEI) -> tuple[str, int]:
    """Art. 170 alin. (3)-(4) lit. d) c)-h) CASS band and annual due in lei."""
    if net_div_lei < 6 * mw_lei:
        return "< 6 MW", 0
    if net_div_lei < 12 * mw_lei:
        return "6-12 MW", int(6 * mw_lei // 10)
    if net_div_lei < 24 * mw_lei:
        return "12-24 MW", int(12 * mw_lei // 10)
    return ">= 24 MW", int(24 * mw_lei // 10)


def simulate_dividend_profile(gross_lei: int, mw_lei: int = MW_2026_LEI) -> dict[str, Any]:
    """Compare exact-rational 16% vs 18% dividend withholding + Art. 170(4)(d) CASS."""
    g = Fraction(gross_lei, 1)
    tax_16 = g * Fraction(16, 100)
    net_16 = g - tax_16
    band_16, cass_16 = compute_cass_band_exact(net_16, mw_lei)
    kept_16 = net_16 - cass_16

    tax_18 = g * Fraction(18, 100)
    net_18 = g - tax_18
    band_18, cass_18 = compute_cass_band_exact(net_18, mw_lei)
    kept_18 = net_18 - cass_18

    delta_kept = kept_18 - kept_16
    paradoxical_gain = delta_kept > 0
    return {
        "gross_dividend_lei": gross_lei,
        "at_16pct": {
            "withholding_tax_lei": float(tax_16),
            "net_dividend_lei": float(net_16),
            "cass_band": band_16,
            "cass_due_lei": cass_16,
            "total_tax_and_cass_lei": float(tax_16 + cass_16),
            "net_cash_kept_lei": float(kept_16),
        },
        "at_18pct": {
            "withholding_tax_lei": float(tax_18),
            "net_dividend_lei": float(net_18),
            "cass_band": band_18,
            "cass_due_lei": cass_18,
            "total_tax_and_cass_lei": float(tax_18 + cass_18),
            "net_cash_kept_lei": float(kept_18),
        },
        "delta_withholding_tax_lei": float(tax_18 - tax_16),
        "delta_cass_lei": cass_18 - cass_16,
        "delta_net_cash_kept_lei": float(delta_kept),
        "paradoxical_band_drop": paradoxical_gain,
    }


def simulate_oug() -> dict[str, Any]:
    """
    Non-destructive in-memory OUG dry-run simulation (`OUG_SIM_2026_999`, effective `2027-01-01`).
    NEVER modifies files under data/ or lean/.
    """
    if not OFFICIAL_JSON.exists():
        raise RuntimeError(f"Missing official corpus JSON: {OFFICIAL_JSON}")
    if not NORME_JSON.exists():
        raise RuntimeError(f"Missing HG 1/2016 Norme JSON: {NORME_JSON}")

    fc_orig = json.loads(OFFICIAL_JSON.read_text(encoding="utf-8"))
    norme_orig = json.loads(NORME_JSON.read_text(encoding="utf-8"))
    triage_doc = json.loads(TRIAGED_JSON.read_text(encoding="utf-8")) if TRIAGED_JSON.exists() else {"records": []}
    triage_by_src = {
        (r["src_art"], r["src_para"], r["dst_art"]): r
        for r in triage_doc.get("records", [])
        if r.get("group") == "sunset_18_1"
    }

    # Deep copy in memory ONLY
    fc_sim = copy.deepcopy(fc_orig)
    sim_art_map: dict[str, dict[str, Any]] = {a["desig_str"]: a for a in fc_sim["articles"]}

    # Verify target articles exist before applying synthetic OUG edits
    for required_art in ("18^1", "46^2", "97", "47"):
        if required_art not in sim_art_map:
            raise RuntimeError(f"Required target article Art. {required_art} missing from corpus")

    # =========================================================================
    # Edit 1: Repeal Art. 18^1 (IMCA) and Art. 46^2 (ICAS)
    # =========================================================================
    repealed_targets = ("18^1", "46^2")
    repealed_art_stats: dict[str, Any] = {}
    for target in repealed_targets:
        art_obj = sim_art_map[target]
        art_obj["repealed"] = True
        for p in art_obj["paragraphs"]:
            p["repealed"] = True
        repealed_art_stats[target] = {
            "article_desig": target,
            "paragraphs_repealed": len(art_obj["paragraphs"]),
            "orig_article_sha256": sha256_normalize_v1(art_obj["text"]),
        }

    # Scan Fiscal Code active paragraphs for broken references to newly repealed 18^1 and 46^2
    fc_broken_refs: list[dict[str, Any]] = []
    for a in fc_sim["articles"]:
        ad = a["desig_str"]
        if a.get("repealed") or ad in repealed_targets:
            continue
        for p in a["paragraphs"]:
            if p.get("repealed"):
                continue
            pd = p["desig_str"]
            for tgt in repealed_targets:
                hits = find_target_mentions_in_text(p["text"], tgt)
                if hits:
                    triage_rec = triage_by_src.get((ad, pd, tgt))
                    fc_broken_refs.append(
                        {
                            "corpus": "fiscal_code_official.json",
                            "src_art": ad,
                            "src_para": pd,
                            "dst_art": tgt,
                            "occurrence_count": len(hits),
                            "matched_tokens": hits,
                            "pre_repeal_triage_status": (
                                triage_rec["classification"] if triage_rec else "unclassified_46_2_ref"
                            ),
                            "has_2026_12_31_anchor": "31 decembrie 2026" in normalize_v1(p["text"]),
                            "self_anchored": "pe perioada aplicării acestor prevederi" in normalize_v1(p["text"]),
                        }
                    )

    # Scan HG 1/2016 Norme active points & worked examples for references to 18^1 and 46^2
    norme_broken_points: list[dict[str, Any]] = []
    for pt in norme_orig.get("points", []):
        if pt.get("repealed"):
            continue
        hits = [
            r
            for r in pt.get("fiscal_code_refs", [])
            if r.get("fiscal_code_article") in repealed_targets
        ]
        if hits:
            norme_broken_points.append(
                {
                    "corpus": "hg_1_2016_norme.json",
                    "point_key": pt["point_key"],
                    "title_label": pt.get("title_label"),
                    "section_name": pt.get("section_name"),
                    "broken_ref_count": len(hits),
                    "targets": sorted(
                        {
                            r["fiscal_code_article"]
                            + (f"({r['fiscal_code_paragraph']})" if r.get("fiscal_code_paragraph") else "")
                            for r in hits
                        }
                    ),
                }
            )

    norme_broken_examples: list[dict[str, Any]] = []
    for ex in norme_orig.get("worked_examples", []):
        hit_arts = [a for a in ex.get("fiscal_code_articles_referenced", []) if a in repealed_targets]
        if hit_arts:
            norme_broken_examples.append(
                {
                    "corpus": "hg_1_2016_norme.json (worked_examples)",
                    "label": ex.get("label"),
                    "parent_point": ex.get("parent_point"),
                    "title_label": ex.get("title_label"),
                    "targets": hit_arts,
                }
            )

    edit1_fc_total_occ = sum(r["occurrence_count"] for r in fc_broken_refs)
    edit1_fc_unique_paras = len({(r["src_art"], r["src_para"]) for r in fc_broken_refs})
    edit1_norme_total_occ = sum(r["broken_ref_count"] for r in norme_broken_points)

    # =========================================================================
    # Edit 2: Amend Art. 97 alin. (7) dividend tax rate 16% -> 18%
    # =========================================================================
    art97 = sim_art_map["97"]
    art97_p7 = next((p for p in art97["paragraphs"] if p["desig_str"] == "7"), None)
    if art97_p7 is None:
        raise RuntimeError("Art. 97 alin. (7) not found in corpus")
    old_97_7_phrase = "se impozitează cu o cotă de 16% din suma acestora"
    new_97_7_phrase = "se impozitează cu o cotă de 18% din suma acestora"
    if old_97_7_phrase not in art97_p7["text"]:
        raise RuntimeError(f"Expected phrase {old_97_7_phrase!r} not found in Art. 97 alin. (7)")

    orig_97_7_sha = sha256_normalize_v1(art97_p7["text"])
    orig_97_art_sha = sha256_normalize_v1(art97["text"])
    art97_p7["text"] = art97_p7["text"].replace(old_97_7_phrase, new_97_7_phrase, 1)
    art97["text"] = art97["text"].replace(old_97_7_phrase, new_97_7_phrase, 1)
    sim_97_7_sha = sha256_normalize_v1(art97_p7["text"])
    sim_97_art_sha = sha256_normalize_v1(art97["text"])
    if sim_97_7_sha == orig_97_7_sha or sim_97_art_sha == orig_97_art_sha:
        raise RuntimeError("Synthetic Art. 97(7) edit did not change SHA-256 digest")

    # Taxpayer impact across standard profiles + paradoxical band-drop witnesses
    standard_profiles_lei = [
        20_000,
        28_929,   # Just above 6 MW cliff at 16% -> drops below 6 MW at 18% (paradoxical!)
        29_000,   # Clean round paradoxical 6 MW band-drop profile
        50_000,
        58_000,   # Clean round paradoxical 12 MW band-drop profile
        100_000,
        116_000,  # Clean round paradoxical 24 MW band-drop profile
        200_000,
        500_000,
    ]
    dividend_impacts = [simulate_dividend_profile(g) for g in standard_profiles_lei]
    paradoxical_windows = []
    for mult, prev_mult in [(6, 0), (12, 6), (24, 12)]:
        threshold_bani = mult * MW_2026_LEI * 100
        # Exact rational band-drop window [threshold*100/84, threshold*100/82) in bani:
        # At 16%, net = 84/100 * g >= threshold iff g >= threshold*100/84 (closed lower endpoint).
        # At 18%, net = 82/100 * g <  threshold iff g <  threshold*100/82 (open upper endpoint).
        lo_rat_bani = Fraction(threshold_bani * 100, 84)
        hi_rat_bani = Fraction(threshold_bani * 100, 82)
        lo_rat_lei = lo_rat_bani / 100
        hi_rat_lei = hi_rat_bani / 100
        # Integer-bani grid endpoints: ceil(lo_rat_bani) and ceil(hi_rat_bani) - 1
        min_gross_bani_int = (lo_rat_bani.numerator + lo_rat_bani.denominator - 1) // lo_rat_bani.denominator
        max_gross_bani_int = (hi_rat_bani.numerator - 1) // hi_rat_bani.denominator
        paradoxical_windows.append(
            {
                "cass_threshold": f"{mult} MW ({mult * MW_2026_LEI:,} lei net)",
                "threshold_bani": threshold_bani,
                "rational_lower_bound_bani": f"{lo_rat_bani.numerator}/{lo_rat_bani.denominator}",
                "rational_lower_bound_bani_decimal": f"{float(lo_rat_bani):.6f}",
                "rational_upper_bound_bani": f"{hi_rat_bani.numerator}/{hi_rat_bani.denominator}",
                "rational_upper_bound_bani_decimal": f"{float(hi_rat_bani):.6f}",
                "rational_band_drop_interval_bani": (
                    f"[{lo_rat_bani.numerator}/{lo_rat_bani.denominator}, "
                    f"{hi_rat_bani.numerator}/{hi_rat_bani.denominator})"
                ),
                "rational_band_drop_interval_lei": (
                    f"[{lo_rat_lei.numerator}/{lo_rat_lei.denominator}, "
                    f"{hi_rat_lei.numerator}/{hi_rat_lei.denominator})"
                ),
                "rational_16pct_threshold_open_bani": f"({float(lo_rat_bani):.6f}..., inf)",
                "min_gross_bani_int": min_gross_bani_int,
                "max_gross_bani_int": max_gross_bani_int,
                "min_gross_lei_ban_grid": f"{min_gross_bani_int // 100}.{min_gross_bani_int % 100:02d}",
                "max_gross_lei_ban_grid": f"{max_gross_bani_int // 100}.{max_gross_bani_int % 100:02d}",
                "cass_saved_lei": (mult * MW_2026_LEI // 10) - ((prev_mult * MW_2026_LEI // 10) if prev_mult else 0),
            }
        )

    # =========================================================================
    # Edit 3: Amend Art. 47 alin. (1) lit. c) microenterprise cap 100.000 -> 80.000 euro
    # =========================================================================
    art47 = sim_art_map["47"]
    art47_p1 = next((p for p in art47["paragraphs"] if p["desig_str"] == "1"), None)
    if art47_p1 is None:
        raise RuntimeError("Art. 47 alin. (1) not found in corpus")
    old_47_1_phrase = "echivalentul în lei a 100.000 euro"
    new_47_1_phrase = "echivalentul în lei a 80.000 euro"
    if old_47_1_phrase not in art47_p1["text"]:
        raise RuntimeError(f"Expected phrase {old_47_1_phrase!r} not found in Art. 47 alin. (1)")

    orig_47_1_sha = sha256_normalize_v1(art47_p1["text"])
    orig_47_art_sha = sha256_normalize_v1(art47["text"])
    art47_p1["text"] = art47_p1["text"].replace(old_47_1_phrase, new_47_1_phrase, 1)
    art47["text"] = art47["text"].replace(old_47_1_phrase, new_47_1_phrase, 1)
    sim_47_1_sha = sha256_normalize_v1(art47_p1["text"])
    sim_47_art_sha = sha256_normalize_v1(art47["text"])
    if sim_47_1_sha == orig_47_1_sha or sim_47_art_sha == orig_47_art_sha:
        raise RuntimeError("Synthetic Art. 47(1) edit did not change SHA-256 digest")

    cap_old_ron = Fraction(100_000, 1) * BNR_EUR_2025_12_31
    cap_new_ron = Fraction(80_000, 1) * BNR_EUR_2025_12_31
    affected_band_ron = cap_old_ron - cap_new_ron
    # Regime impact at midpoint 90,000 EUR = 458,865 RON across profit margins
    sample_rev_ron = Fraction(90_000, 1) * BNR_EUR_2025_12_31
    micro_exit_margin_profiles = []
    for margin_pct in (5, 10, 25, 50, 80):
        micro_tax = sample_rev_ron * Fraction(1, 100)
        cit_tax = sample_rev_ron * Fraction(margin_pct, 100) * Fraction(16, 100)
        micro_exit_margin_profiles.append(
            {
                "turnover_eur": 90_000,
                "turnover_ron": float(sample_rev_ron),
                "profit_margin_pct": margin_pct,
                "micro_tax_1pct_ron": round(float(micro_tax), 2),
                "corporate_profit_tax_16pct_ron": round(float(cit_tax), 2),
                "delta_tax_ron": round(float(cit_tax - micro_tax), 2),
            }
        )

    # =========================================================================
    # Build baseline & simulated lookup indexes and evaluate ALL Lean Cite / L3 pins!
    # =========================================================================
    orig_node_sha: dict[tuple[int, int], str] = {}
    for a in fc_orig["articles"]:
        a_num = desig_str_to_num(a["desig_str"])
        orig_node_sha[(a_num, 0)] = sha256_normalize_v1(a["text"])
        for p in a["paragraphs"]:
            p_num = desig_str_to_num(p["desig_str"])
            orig_node_sha[(a_num, p_num)] = sha256_normalize_v1(p["text"])

    sim_node_status: dict[tuple[int, int], dict[str, Any]] = {}
    for a in fc_sim["articles"]:
        a_num = desig_str_to_num(a["desig_str"])
        sim_node_status[(a_num, 0)] = {
            "repealed": bool(a.get("repealed", False)),
            "sha256": sha256_normalize_v1(a["text"]),
        }
        for p in a["paragraphs"]:
            p_num = desig_str_to_num(p["desig_str"])
            sim_node_status[(a_num, p_num)] = {
                "repealed": bool(a.get("repealed", False)) or bool(p.get("repealed", False)),
                "sha256": sha256_normalize_v1(p["text"]),
            }

    all_pins = parse_lean_pinned_cites()
    root_cite_pins = [p for p in all_pins if p["pin_kind"] == "Cite"]
    distinct_root_cite_keys = {(p["art_num"], p["para_num"]) for p in root_cite_pins}
    stale_by_edit: dict[str, list[dict[str, Any]]] = {
        "edit_1_repeal_18_1_and_46_2": [],
        "edit_2_amend_97_7_dividend_18pct": [],
        "edit_3_amend_47_1_micro_80k": [],
        "other_preexisting_or_unrelated": [],
    }
    stale_by_file: dict[str, int] = {}

    for pin in all_pins:
        key = (pin["art_num"], pin["para_num"])
        node = sim_node_status.get(key)
        expected_sha = pin["pinned_sha256"] if pin["pinned_sha256"] is not None else orig_node_sha.get(key)
        if node is None:
            reason = "missing_node"
            stale = True
            new_sha = None
        elif node["repealed"]:
            reason = "target_repealed"
            stale = True
            new_sha = node["sha256"]
        elif expected_sha is not None and node["sha256"] != expected_sha:
            reason = "sha256_digest_changed" if pin["pinned_sha256"] is not None else "target_text_changed_by_oug"
            stale = True
            new_sha = node["sha256"]
        else:
            stale = False
            reason = "fresh"
            new_sha = node["sha256"]

        if stale:
            entry = {
                "file": pin["file"],
                "line": pin["line"],
                "pin_kind": pin["pin_kind"],
                "citation": f"Art. {pin['art_str']}" + (f"({pin['para_str']})" if pin["para_str"] else ""),
                "reason": reason,
                "pinned_sha256": pin["pinned_sha256"],
                "simulated_sha256": new_sha,
            }
            if pin["art_str"] in ("18^1", "46^2"):
                stale_by_edit["edit_1_repeal_18_1_and_46_2"].append(entry)
                stale_by_file[pin["file"]] = stale_by_file.get(pin["file"], 0) + 1
            elif pin["art_str"] == "97":
                stale_by_edit["edit_2_amend_97_7_dividend_18pct"].append(entry)
                stale_by_file[pin["file"]] = stale_by_file.get(pin["file"], 0) + 1
            elif pin["art_str"] == "47":
                stale_by_edit["edit_3_amend_47_1_micro_80k"].append(entry)
                stale_by_file[pin["file"]] = stale_by_file.get(pin["file"], 0) + 1
            else:
                stale_by_edit["other_preexisting_or_unrelated"].append(entry)

    total_oug_stale_cites = (
        len(stale_by_edit["edit_1_repeal_18_1_and_46_2"])
        + len(stale_by_edit["edit_2_amend_97_7_dividend_18pct"])
        + len(stale_by_edit["edit_3_amend_47_1_micro_80k"])
    )

    return {
        "mode": "simulate_oug",
        "synthetic_act": {
            "id": "OUG_SIM_2026_999",
            "effective_date": "2027-01-01",
            "in_memory_only": True,
            "workspace_mutated": False,
            "baseline_snapshot_date": fc_orig.get("snapshot_date"),
            "baseline_raw_sha256": fc_orig.get("raw_sha256"),
            "simulation_assumptions": {
                "minimum_wage_lei": MW_2026_LEI,
                "minimum_wage_note": (
                    "Explicit simulation assumption: reuses the 2026 Jan-1 statutory minimum wage "
                    "(4,050 lei) as a proxy for hypothetical 2027-01-01 impacts."
                ),
                "bnr_rate_ron_per_eur": float(BNR_EUR_2025_12_31),
                "bnr_rate_note": (
                    "Explicit simulation assumption: reuses the 2025-12-31 BNR year-end fixing "
                    "(5.0985 RON/EUR) as a proxy for hypothetical 2027-01-01 impacts."
                ),
                "art_52_exit_cap_note": (
                    "Edit 3 amends Art. 47(1)(c) entry ceiling from EUR 100,000 to EUR 80,000; "
                    "Art. 52(1),(5^1) in-year exit remains EUR 100,000 unless amended separately."
                ),
            },
        },
        "summary": {
            "total_lean_pins_scanned": len(all_pins),
            "total_root_cite_entries_scanned": len(root_cite_pins),
            "distinct_root_cite_keys_scanned": len(distinct_root_cite_keys),
            "total_lean_pins_invalidated_by_oug": total_oug_stale_cites,
            "invalidated_pins_by_file": stale_by_file,
            "edit1_fiscal_code_broken_occurrences": edit1_fc_total_occ,
            "edit1_fiscal_code_unique_paragraphs": edit1_fc_unique_paras,
            "edit1_norme_broken_point_refs": edit1_norme_total_occ,
            "edit1_norme_broken_worked_examples": len(norme_broken_examples),
            "edit2_paradoxical_band_drop_profiles_triggered": sum(
                1 for x in dividend_impacts if x["paradoxical_band_drop"]
            ),
            "edit3_affected_turnover_band_eur": [80_000, 100_000],
            "edit3_affected_turnover_band_ron_at_5_0985": [float(cap_new_ron), float(cap_old_ron)],
            "ci_gate_status": "RED_ACTION_REQUIRED" if total_oug_stale_cites > 0 else "GREEN",
        },
        "edits": {
            "edit_1_repeal_art_18_1_and_art_46_2": {
                "description": "Repeal Art. 18^1 (IMCA) and Art. 46^2 (ICAS) effective 2027-01-01",
                "repealed_articles": repealed_art_stats,
                "l1_broken_ref_diff": {
                    "fiscal_code_official": {
                        "total_occurrences": edit1_fc_total_occ,
                        "unique_active_paragraphs": edit1_fc_unique_paras,
                        "by_target": {
                            "18^1": sum(r["occurrence_count"] for r in fc_broken_refs if r["dst_art"] == "18^1"),
                            "46^2": sum(r["occurrence_count"] for r in fc_broken_refs if r["dst_art"] == "46^2"),
                        },
                        "items": fc_broken_refs,
                    },
                    "hg_1_2016_norme": {
                        "total_point_ref_occurrences": edit1_norme_total_occ,
                        "affected_points_count": len(norme_broken_points),
                        "affected_worked_examples_count": len(norme_broken_examples),
                        "points": norme_broken_points,
                        "worked_examples": norme_broken_examples,
                    },
                },
                "stale_lean_cites": stale_by_edit["edit_1_repeal_18_1_and_46_2"],
            },
            "edit_2_amend_art_97_7_dividend_16pct_to_18pct": {
                "description": "Amend Art. 97 alin. (7) dividend withholding rate from 16% to 18%",
                "text_change": {
                    "old": old_97_7_phrase,
                    "new": new_97_7_phrase,
                    "orig_para_sha256": orig_97_7_sha,
                    "simulated_para_sha256": sim_97_7_sha,
                    "orig_article_sha256": orig_97_art_sha,
                    "simulated_article_sha256": sim_97_art_sha,
                },
                "stale_lean_cites": stale_by_edit["edit_2_amend_97_7_dividend_18pct"],
                "taxpayer_impact_mw_4050": {
                    "minimum_wage_lei": MW_2026_LEI,
                    "parameter_assumption": "2026 Jan-1 minimum wage (4,050 lei) reused as simulation assumption for 2027-01-01",
                    "paradoxical_band_drop_windows_16pct_to_18pct": paradoxical_windows,
                    "profiles": dividend_impacts,
                },
            },
            "edit_3_amend_art_47_1_c_micro_cap_100k_to_80k": {
                "description": "Amend Art. 47 alin. (1) lit. c) microenterprise revenue cap from 100.000 euro to 80.000 euro",
                "text_change": {
                    "old": old_47_1_phrase,
                    "new": new_47_1_phrase,
                    "orig_para_sha256": orig_47_1_sha,
                    "simulated_para_sha256": sim_47_1_sha,
                    "orig_article_sha256": orig_47_art_sha,
                    "simulated_article_sha256": sim_47_art_sha,
                },
                "stale_lean_cites": stale_by_edit["edit_3_amend_47_1_micro_80k"],
                "affected_turnover_band": {
                    "bnr_rate_ron_per_eur": float(BNR_EUR_2025_12_31),
                    "parameter_assumption": "2025-12-31 BNR closing rate (5.0985 RON/EUR) reused as simulation assumption for 2027-01-01",
                    "scope_note": "Amends Art. 47(1)(c) entry ceiling; Art. 52(1),(5^1) in-year exit remains EUR 100,000 unless amended.",
                    "old_cap_eur": 100_000,
                    "new_cap_eur": 80_000,
                    "old_cap_ron": float(cap_old_ron),
                    "new_cap_ron": float(cap_new_ron),
                    "band_width_eur": 20_000,
                    "band_width_ron": float(affected_band_ron),
                    "affected_interval_ron": f"({float(cap_new_ron):,.2f}, {float(cap_old_ron):,.2f}]",
                    "affected_interval_bani": [40_788_001, 50_985_000],
                    "breakeven_profit_margin_pct_1pct_micro_vs_16pct_cit": 6.25,
                    "sample_90k_eur_margin_profiles": micro_exit_margin_profiles,
                },
            },
        },
        "preexisting_non_oug_notes": {
            "count": len(stale_by_edit["other_preexisting_or_unrelated"]),
            "items": stale_by_edit["other_preexisting_or_unrelated"],
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Phase 4 Live Legislative CI for the Romanian Fiscal Code Lean 4 project."
    )
    parser.add_argument(
        "--verify-local",
        action="store_true",
        help="Run offline CI pipeline: manifest byte-span SHA-256, Batch A provenance, triage quotes, lake build, leanchecker, roundtrip.",
    )
    parser.add_argument(
        "--check-live",
        action="store_true",
        help="Fetch live legislatie.just.ro DetaliiDocument/171282 and diff SHA-256 / articles against local snapshot.",
    )
    parser.add_argument(
        "--simulate-oug",
        action="store_true",
        help="Run non-destructive in-memory OUG_SIM_2026_999 dry-run and write reports/oug_ci_simulation.json.",
    )
    parser.add_argument(
        "--out",
        "--report-out",
        dest="out",
        type=Path,
        default=None,
        help="Optional output JSON path (defaults to stdout; --simulate-oug writes reports/oug_ci_simulation.json).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=15,
        help="HTTP timeout in seconds for --check-live (default: 15).",
    )
    args = parser.parse_args()

    selected = sum([bool(args.verify_local), bool(args.check_live), bool(args.simulate_oug)])
    if selected == 0:
        parser.error("Specify at least one of --verify-local, --check-live, or --simulate-oug.")

    results: dict[str, Any] = {}
    exit_code = 0

    if args.verify_local:
        res_local = verify_local()
        results["verify_local"] = res_local
        if not res_local["passed"]:
            exit_code = 1

    if args.check_live:
        results["check_live"] = check_live(timeout_sec=args.timeout)

    if args.simulate_oug:
        res_sim = simulate_oug()
        results["simulate_oug"] = res_sim
        sim_out = args.out if (args.out is not None and selected == 1) else DEFAULT_SIM_OUT
        sim_out.parent.mkdir(parents=True, exist_ok=True)
        sim_out.write_text(json.dumps(res_sim, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    payload = next(iter(results.values())) if selected == 1 else results
    rendered = json.dumps(payload, indent=2, ensure_ascii=False)
    if args.out is not None and not (args.simulate_oug and selected == 1):
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)

    if exit_code != 0:
        sys.exit(exit_code)


if __name__ == "__main__":
    main()
