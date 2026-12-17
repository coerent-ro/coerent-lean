# ABOUTME: Verifies that every verbatim_quote in l1_triaged_refs.json appears verbatim in fiscal_code_official.json after normalize_v1.
# ABOUTME: Audits schema integrity, group coverage (34+8+40=82), and computes exact Level 1 precision and false-negative metrics.

from __future__ import annotations

import argparse
import datetime
import json
import math
import re
import sys
import unicodedata
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
OFFICIAL_JSON = ROOT / "data/processed/fiscal_code_official.json"
STRUCTURAL_JSON = ROOT / "data/processed/structural_analysis.json"
TRIAGED_JSON = ROOT / "data/processed/l1_triaged_refs.json"

ALLOWED_GROUPS = {"flagged_34", "sunset_18_1", "passing_sample_40"}
ALLOWED_CLASSIFICATIONS = {
    "true_broken_live",
    "redirected_by_saving_clause",
    "anchored_historical",
    "cohort_transitional",
    "parser_false_positive_external",
    "parser_false_positive_range_or_self",
    "sunset_2027_candidate_live",
    "sunset_2027_exhausted_cohort",
    "sunset_2027_anchored_ok",
    "verified_ok",
}
REQUIRED_FIELDS = {
    "id",
    "group",
    "src_art",
    "src_para",
    "dst_art",
    "dst_para",
    "classification",
    "anchor_date",
    "cohort_year",
    "saving_clause_cite",
    "verbatim_quote",
    "rationale",
}
ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
ALIN_CUE_RE = re.compile(r"\b(?:alin\.?|alineatul(?:ui)?)\b")


def is_valid_iso_date(value: Any) -> bool:
    """Validate strict YYYY-MM-DD format AND real calendar date via datetime.date.fromisoformat."""
    if not isinstance(value, str) or not ISO_DATE_RE.match(value):
        return False
    try:
        datetime.date.fromisoformat(value)
    except ValueError:
        return False
    return True


def quote_matches_destination(norm_quote: str, src_art: str, dst_art: str, dst_para: str) -> tuple[bool, str]:
    """Verify that norm_quote actually cites dst_art and every paragraph listed in dst_para."""
    q_low = norm_quote.lower()
    sa_low = src_art.lower()
    da_low = dst_art.lower()

    art_cite_re = re.compile(
        r"\b(?:art\.?|articolul(?:ui)?)\s*(?:\d+(?:\^\d+)?\s*(?:,|și|si|sau|-|–)\s*)*"
        + re.escape(da_low)
        + r"(?![\d\^])"
    )
    if da_low != sa_low:
        if not art_cite_re.search(q_low):
            return False, f"quote does not cite dst_art {dst_art!r}"
    else:
        if not (art_cite_re.search(q_low) or ALIN_CUE_RE.search(q_low)):
            return False, f"self-ref quote does not cite art. {dst_art!r} or alin."

    if dst_para:
        parts = [p.strip() for p in dst_para.split(",")]
        if any(not p for p in parts):
            return False, f"malformed dst_para {dst_para!r}"
        if not ALIN_CUE_RE.search(q_low):
            return False, f"quote missing 'alin.' cue for dst_para {dst_para!r}"
        for part in parts:
            if f"({part.lower()})" not in q_low:
                return False, f"quote does not cite dst_para ({part})"
    return True, ""


def inspect_destination_status(
    art_map: dict[str, dict[str, Any]],
    para_map: dict[tuple[str, str], dict[str, Any]],
    dst_art: str,
    dst_para: str,
) -> tuple[bool, str]:
    """Return (is_live_in_official, status_desc) for (dst_art, dst_para) in fiscal_code_official.json."""
    dst_art_obj = art_map.get(dst_art)
    if dst_art_obj is None:
        return False, f"missing_article:{dst_art}"
    if dst_art_obj.get("repealed", False):
        return False, f"repealed_article:{dst_art}"
    if not dst_para:
        return True, f"active_article:{dst_art}"

    parts = [p.strip() for p in dst_para.split(",") if p.strip()]
    if not parts:
        return False, f"malformed_para:{dst_para}"
    for part in parts:
        p_obj = para_map.get((dst_art, part))
        if p_obj is None:
            return False, f"missing_paragraph:{dst_art}({part})"
        if p_obj.get("repealed", False):
            return False, f"repealed_paragraph:{dst_art}({part})"
        if p_obj.get("eliminated", False):
            return False, f"eliminated_paragraph:{dst_art}({part})"
    return True, f"active_paragraph:{dst_art}({dst_para})"


def normalize_v1(text: str) -> str:
    """Canonical normalization matching scripts/process_fiscal_code.py (normalize_v1)."""
    s = unicodedata.normalize("NFC", text)
    s = s.replace("\u015f", "\u0219").replace("\u015e", "\u0218")
    s = s.replace("\u0163", "\u021b").replace("\u0162", "\u021a")
    s = s.replace("\xa0", " ")
    return re.sub(r"\s+", " ", s).strip()


def clopper_pearson_ci(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact two-sided Clopper-Pearson binomial confidence interval via bisection on binomial CDF."""
    def binom_cdf(p: float, x: int) -> float:
        total = 0.0
        for i in range(x + 1):
            total += math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i))
        return total

    def binom_sf(p: float, x: int) -> float:
        # P(X >= x)
        total = 0.0
        for i in range(x, n + 1):
            total += math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i))
        return total

    if k == 0:
        low = 0.0
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if binom_sf(mid, k) < alpha / 2.0:
                lo = mid
            else:
                hi = mid
        low = hi

    if k == n:
        high = 1.0
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if binom_cdf(mid, k) > alpha / 2.0:
                lo = mid
            else:
                hi = mid
        high = lo
    return low, high


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Verify L1 triage verbatim quotes, destination status consistency, calendar dates, and occurrence coverage."
    )
    parser.add_argument("--official", type=Path, default=OFFICIAL_JSON, help="Path to fiscal_code_official.json")
    parser.add_argument("--structural", type=Path, default=STRUCTURAL_JSON, help="Path to structural_analysis.json")
    parser.add_argument("--triaged", type=Path, default=TRIAGED_JSON, help="Path to l1_triaged_refs.json")
    args = parser.parse_args()

    official = json.loads(args.official.read_text(encoding="utf-8"))
    structural = json.loads(args.structural.read_text(encoding="utf-8"))
    triaged_doc = json.loads(args.triaged.read_text(encoding="utf-8"))
    records: list[dict[str, Any]] = triaged_doc["records"] if isinstance(triaged_doc, dict) else triaged_doc

    # Index official corpus by (art_str, para_str)
    art_map: dict[str, dict[str, Any]] = {a["desig_str"]: a for a in official["articles"]}
    para_map: dict[tuple[str, str], dict[str, Any]] = {}
    for a in official["articles"]:
        for p in a["paragraphs"]:
            para_map[(a["desig_str"], p["desig_str"])] = p

    errors: list[str] = []
    seen_ids: set[str] = set()
    seen_occ_keys: dict[tuple[str, str, str, str, str], str] = {}
    seen_sunset_keys: dict[tuple[str, str, str, str], str] = {}
    quotes_verified = 0

    for rec in records:
        rid = rec.get("id", "<missing>")
        missing = REQUIRED_FIELDS - set(rec.keys())
        if missing:
            errors.append(f"{rid}: missing fields {sorted(missing)}")
            continue
        if rid in seen_ids:
            errors.append(f"{rid}: duplicate id")
        seen_ids.add(rid)

        grp = rec["group"]
        cls = rec["classification"]
        if grp not in ALLOWED_GROUPS:
            errors.append(f"{rid}: invalid group {grp!r}")
        if cls not in ALLOWED_CLASSIFICATIONS:
            errors.append(f"{rid}: invalid classification {cls!r}")
        if rec["anchor_date"] is not None and not is_valid_iso_date(rec["anchor_date"]):
            errors.append(f"{rid}: invalid calendar anchor_date {rec['anchor_date']!r}")
        if rec["cohort_year"] is not None and (
            not isinstance(rec["cohort_year"], int) or isinstance(rec["cohort_year"], bool)
        ):
            errors.append(f"{rid}: non-int cohort_year {rec['cohort_year']!r}")
        if rec["saving_clause_cite"] is not None and not isinstance(rec["saving_clause_cite"], str):
            errors.append(f"{rid}: non-str saving_clause_cite {rec['saving_clause_cite']!r}")

        src_art = rec["src_art"]
        src_para = rec["src_para"]
        dst_art = rec["dst_art"]
        dst_para = rec["dst_para"]
        quote = rec["verbatim_quote"]
        if not isinstance(src_art, str) or not src_art.strip():
            errors.append(f"{rid}: invalid src_art {src_art!r}")
            continue
        if not isinstance(src_para, str):
            errors.append(f"{rid}: non-str src_para {src_para!r}")
            continue
        if not isinstance(dst_art, str) or not dst_art.strip():
            errors.append(f"{rid}: invalid dst_art {dst_art!r}")
            continue
        if not isinstance(dst_para, str):
            errors.append(f"{rid}: non-str dst_para {dst_para!r}")
            continue
        if not isinstance(quote, str) or len(quote.strip()) < 10:
            errors.append(f"{rid}: verbatim_quote missing or too short")
            continue

        if src_art not in art_map:
            errors.append(f"{rid}: unknown src_art {src_art!r}")
            continue

        if src_para:
            p_obj = para_map.get((src_art, src_para))
            if p_obj is None:
                errors.append(f"{rid}: unknown src_para ({src_art}, {src_para})")
                continue
            target_text = p_obj["text"]
        else:
            if len(art_map[src_art]["paragraphs"]) > 0:
                errors.append(f"{rid}: empty src_para for numbered-paragraph article Art. {src_art}")
                continue
            target_text = art_map[src_art]["text"]

        norm_quote = normalize_v1(quote)
        norm_text = normalize_v1(target_text)
        if norm_quote in norm_text:
            quotes_verified += 1
        else:
            errors.append(f"{rid} ({src_art}({src_para})): verbatim_quote NOT found after normalize_v1")

        # Validate that verbatim_quote actually cites dst_art and dst_para
        cite_ok, cite_reason = quote_matches_destination(norm_quote, src_art, dst_art, dst_para)
        if not cite_ok:
            errors.append(f"{rid} ({src_art}({src_para})->{dst_art}({dst_para})): {cite_reason}")

        # Validate destination existence and status consistency against fiscal_code_official.json
        dst_is_live, dst_status = inspect_destination_status(art_map, para_map, dst_art, dst_para)
        if cls == "verified_ok":
            if grp != "passing_sample_40":
                errors.append(f"{rid}: classification 'verified_ok' invalid in group {grp!r}")
            if not dst_is_live:
                errors.append(
                    f"{rid}: classification 'verified_ok' contradicts official destination status ({dst_status})"
                )
        elif cls.startswith("sunset_2027_"):
            if grp != "sunset_18_1":
                errors.append(f"{rid}: classification {cls!r} invalid in group {grp!r}")
            if dst_art != "18^1":
                errors.append(f"{rid}: sunset_2027 record must target dst_art '18^1', got {dst_art!r}")
            if not dst_is_live:
                errors.append(
                    f"{rid}: sunset_2027 record target must be active in 2026 official corpus ({dst_status})"
                )
        elif cls in {"redirected_by_saving_clause", "anchored_historical", "cohort_transitional"}:
            if grp != "flagged_34":
                errors.append(f"{rid}: classification {cls!r} invalid in group {grp!r}")
            if dst_is_live:
                errors.append(
                    f"{rid}: classification {cls!r} contradicts active official destination ({dst_status})"
                )
        elif cls == "true_broken_live":
            if grp not in {"flagged_34", "passing_sample_40"}:
                errors.append(f"{rid}: classification 'true_broken_live' invalid in group {grp!r}")
            if dst_is_live:
                errors.append(
                    f"{rid}: classification 'true_broken_live' contradicts active official destination ({dst_status})"
                )
        elif cls in {"parser_false_positive_external", "parser_false_positive_range_or_self"}:
            if grp not in {"flagged_34", "passing_sample_40"}:
                errors.append(f"{rid}: classification {cls!r} invalid in group {grp!r}")
            if grp == "flagged_34" and dst_is_live:
                errors.append(
                    f"{rid}: flagged_34 record {cls!r} unexpectedly has live official destination ({dst_status})"
                )

        if grp == "sunset_18_1" and not cls.startswith("sunset_2027_"):
            errors.append(f"{rid}: sunset_18_1 record has non-sunset classification {cls!r}")

        # Reject duplicate occurrence keys
        occ_key = (src_art, src_para, dst_art, dst_para, norm_quote)
        if occ_key in seen_occ_keys:
            errors.append(
                f"{rid}: duplicate occurrence key ({src_art}({src_para})->{dst_art}({dst_para})) "
                f"identical to {seen_occ_keys[occ_key]}"
            )
        else:
            seen_occ_keys[occ_key] = rid

        if grp == "sunset_18_1":
            s_key = (src_art, src_para, dst_art, dst_para)
            if s_key in seen_sunset_keys:
                errors.append(
                    f"{rid}: duplicate sunset_18_1 key {s_key} matching {seen_sunset_keys[s_key]}"
                )
            else:
                seen_sunset_keys[s_key] = rid

    # Cross-check exact group cardinalities and metadata integrity
    by_group: dict[str, list[dict[str, Any]]] = {g: [] for g in sorted(ALLOWED_GROUPS)}
    for r in records:
        if r.get("group") in by_group:
            by_group[r["group"]].append(r)

    if isinstance(triaged_doc, dict) and isinstance(triaged_doc.get("metadata"), dict):
        meta = triaged_doc["metadata"]
        if "total_records" in meta and meta["total_records"] != len(records):
            errors.append(f"metadata.total_records {meta['total_records']!r} != actual {len(records)}")
        if isinstance(meta.get("group_counts"), dict):
            for g in ALLOWED_GROUPS:
                if meta["group_counts"].get(g) != len(by_group[g]):
                    errors.append(
                        f"metadata.group_counts[{g!r}] {meta['group_counts'].get(g)!r} != actual {len(by_group[g])}"
                    )

    expected_faults: list[dict[str, Any]] = (
        structural["candidate_faults"]["repealed_article"]
        + structural["candidate_faults"]["repealed_paragraph"]
        + structural["candidate_faults"]["missing_paragraph"]
    )
    expected_flagged = len(expected_faults)
    if len(by_group["flagged_34"]) != expected_flagged:
        errors.append(f"flagged_34 count {len(by_group['flagged_34'])} != {expected_flagged}")
    if len(by_group["sunset_18_1"]) != 8:
        errors.append(f"sunset_18_1 count {len(by_group['sunset_18_1'])} != 8")
    if len(by_group["passing_sample_40"]) != 40:
        errors.append(f"passing_sample_40 count {len(by_group['passing_sample_40'])} != 40")

    # Cross-check flagged_34 exact multiset AND positional occurrence alignment against structural_analysis.json
    st_counter = Counter(
        (c["src_art"], c.get("src_para") or "", c["target_art"], c.get("target_para") or "")
        for c in expected_faults
    )
    f34_counter = Counter(
        (r.get("src_art") or "", r.get("src_para") or "", r.get("dst_art") or "", r.get("dst_para") or "")
        for r in by_group["flagged_34"]
    )
    if f34_counter != st_counter:
        missing_occ = dict(st_counter - f34_counter)
        extra_occ = dict(f34_counter - st_counter)
        errors.append(
            f"flagged_34 occurrence multiset mismatch vs structural_analysis.json: "
            f"missing={missing_occ}, extra={extra_occ}"
        )

    if len(by_group["flagged_34"]) == len(expected_faults):
        for idx, (rec, fault) in enumerate(zip(by_group["flagged_34"], expected_faults), 1):
            expected_id = f"F{idx:02d}"
            rid = rec.get("id", "<missing>")
            if rid != expected_id:
                errors.append(f"flagged_34[{idx - 1}]: expected id {expected_id!r}, got {rid!r}")
            rec_key = (
                rec.get("src_art") or "",
                rec.get("src_para") or "",
                rec.get("dst_art") or "",
                rec.get("dst_para") or "",
            )
            fault_key = (
                fault["src_art"],
                fault.get("src_para") or "",
                fault["target_art"],
                fault.get("target_para") or "",
            )
            if rec_key != fault_key:
                errors.append(
                    f"{rid}: occurrence key {rec_key} does not align with structural candidate #{idx} {fault_key} "
                    "(possible swapped or replaced entry)"
                )
                continue

            # Verify quote span overlaps the structural snippet span in the source text
            sa = rec_key[0]
            sp = rec_key[1]
            src_obj = para_map.get((sa, sp)) if sp else art_map.get(sa)
            if src_obj is not None and isinstance(rec.get("verbatim_quote"), str) and isinstance(fault.get("snippet"), str):
                norm_src = normalize_v1(src_obj["text"])
                norm_q = normalize_v1(rec["verbatim_quote"])
                norm_s = normalize_v1(fault["snippet"])
                q_pos = norm_src.find(norm_q)
                s_pos = norm_src.find(norm_s)
                if q_pos != -1 and s_pos != -1:
                    if not (max(q_pos, s_pos) < min(q_pos + len(norm_q), s_pos + len(norm_s))):
                        errors.append(
                            f"{rid}: verbatim_quote span ({q_pos}..{q_pos + len(norm_q)}) does not overlap "
                            f"structural candidate #{idx} snippet span ({s_pos}..{s_pos + len(norm_s)})"
                        )

    # Verify passing_sample_40 covers all 13 Titles
    titles_covered = {
        art_map[r["src_art"]]["title_label"]
        for r in by_group["passing_sample_40"]
        if r.get("src_art") in art_map
    }
    all_titles = {t["label"] for t in official["titles"]}
    if titles_covered != all_titles:
        errors.append(f"passing_sample_40 missing titles: {sorted(all_titles - titles_covered)}")

    # Compute counts & statistics
    overall_counts = Counter(r["classification"] for r in records)
    group_counts = {g: Counter(r["classification"] for r in recs) for g, recs in by_group.items()}

    f34 = by_group["flagged_34"]
    tp_live = sum(1 for r in f34 if r["classification"] == "true_broken_live")
    f34_parser_fp = sum(
        1
        for r in f34
        if r["classification"] in {"parser_false_positive_external", "parser_false_positive_range_or_self"}
    )
    f34_valid_temporal = sum(
        1
        for r in f34
        if r["classification"] in {"redirected_by_saving_clause", "anchored_historical", "cohort_transitional"}
    )
    precision_live = tp_live / len(f34) if f34 else 0.0

    p40 = by_group["passing_sample_40"]
    fn_broken = sum(1 for r in p40 if r["classification"] == "true_broken_live")
    p40_ext_leak = sum(1 for r in p40 if r["classification"] == "parser_false_positive_external")
    p40_verified_ok = sum(1 for r in p40 if r["classification"] == "verified_ok")
    fn_ci_lo, fn_ci_hi = clopper_pearson_ci(fn_broken, len(p40))
    leak_ci_lo, leak_ci_hi = clopper_pearson_ci(p40_ext_leak, len(p40))

    print("=== L1 Triage Quote & Census Verification ===")
    print(f"Total records:       {len(records)} (expected 82)")
    print(f"Verbatim quotes OK:  {quotes_verified} / {len(records)} (after normalize_v1)")
    print(f"Titles in sample_40: {len(titles_covered)} / {len(all_titles)}")
    print(f"Errors:              {len(errors)}")
    for e in errors:
        print(f"  ERROR: {e}")

    print("\n--- Overall Classification Counts ---")
    for cls in sorted(ALLOWED_CLASSIFICATIONS):
        if overall_counts[cls]:
            print(f"  {cls:38s}: {overall_counts[cls]:2d}")

    print("\n--- Breakdown by Group ---")
    for g in ("flagged_34", "sunset_18_1", "passing_sample_40"):
        print(f"  [{g}] (n={len(by_group[g])})")
        for cls, cnt in sorted(group_counts[g].items()):
            print(f"    {cls:36s}: {cnt:2d}")

    print("\n--- Precision & False-Negative Measurements ---")
    print(f"  Naive scanner flagged_34 live-broken precision: {tp_live}/{len(f34)} = {precision_live:.2%}")
    print(f"    - Legally valid temporal/saving refs:         {f34_valid_temporal}/{len(f34)} = {f34_valid_temporal/len(f34):.2%}")
    print(f"    - Pure regex parser false positives:          {f34_parser_fp}/{len(f34)} = {f34_parser_fp/len(f34):.2%}")
    print(f"  Passing sample (n=40, all 13 Titles, seed 20261210):")
    print(f"    - Verified OK internal references:            {p40_verified_ok}/40 = {p40_verified_ok/40:.2%}")
    print(
        f"    - Missed broken internal refs (FN rate):      {fn_broken}/40 = {fn_broken/40:.2%} "
        f"(95% exact Clopper-Pearson CI: [{fn_ci_lo:.2%}, {fn_ci_hi:.2%}])"
    )
    print(
        f"    - External citations leaked into OK pool:     {p40_ext_leak}/40 = {p40_ext_leak/40:.2%} "
        f"(95% exact Clopper-Pearson CI: [{leak_ci_lo:.2%}, {leak_ci_hi:.2%}])"
    )

    if errors:
        sys.exit(1)


if __name__ == "__main__":
    main()
