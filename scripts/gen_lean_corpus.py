# ABOUTME: Generates Lean 4 balanced BST corpus modules and provenance manifests from parsed Legea 227/2015 JSON.
# ABOUTME: Emits 645 articles with normalized SHA-256 digests and keeps original DOM duplicate observations.

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
OFFICIAL_JSON = ROOT / "data/processed/fiscal_code_official.json"
MANIFEST_JSONL = ROOT / "provenance/manifest.jsonl"


def resolve_output_path(lean_root: Path | None = None) -> Path:
    ro = (lean_root if lean_root is not None else ROOT / "lean") / "RoFiscal"
    if (ro / "Corpus/CF.lean").is_file() or (ro / "Corpus/CF").is_dir():
        return ro / "Corpus/CF.lean"
    if (ro / "Generated/CF.lean").is_file() or (ro / "Generated/CF").is_dir():
        return ro / "Generated/CF.lean"
    if (ro / "Resolve").is_dir() or (ro / "Articles").is_dir():
        return ro / "Corpus/CF.lean"
    return ro / "Generated/CF.lean"


OUT_LEAN = resolve_output_path()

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

# Verified statutory commencement & effective elimination dates for paragraphs where
# the amending act expressly defers entry into force beyond the Art. 78 3-day rule:
# - Art. 45(24) (`id_litA1000508401`):
#   * Inserted by Legea nr. 239/2025 Art. XII pct. 2 (MO nr. 1160 / 2025-12-15), whose
#     Art. XIII alin. (1) lit. a) expressly schedules entry into force on 2026-01-01.
#   * Repealed before taking effect by OUG nr. 89/2025 Art. VI pct. 1 (published MO nr. 1203 /
#     2025-12-24, preserved as publication provenance in manifest.jsonl), whose Art. VIII alin. (1)
#     makes Art. VI effective on 2026-01-01 — coinciding with Legea 239/2025's scheduled
#     commencement, so Art. 45(24) was never operative on any calendar day.
PARA_VALID_FROM_BY_DOM: dict[str, str] = {
    "id_litA1000508401": "2026-01-01",
    # Art. 123(1^1), Law 153/2020 I.5 and IV, applicable the month after entry into force.
    "id_litA1000470739": "2020-08-01",
}
# The corpus tables are one consolidated projection. A repeal in them has a legal day and no knowledge day, so a lookup
# returns it for every `knowledgeCut`, also for one before the act was published. Only saving clauses and version pins
# carry a `knownFrom` day.
# Art. 460(1),(4), Law 239/2025 XII.32 and XIII(1)(c) as amended by OUG 52/2026 III.2 and XV(2).
# Art. 220^8(4), OUG 54/2026 Art. 10(1) pct. 6 and Art. 69(3).
SCHEDULED_REPEALS = {
    "id_litA8627": "2028-01-01",
    "id_litA8632": "2028-01-01",
    "id_litA1000505669": "2028-01-01",
}
PARA_ELIMINATED_ON_OVERRIDE_BY_DOM: dict[str, str] = {
    "id_litA1000508401": "2026-01-01",
}
# Fiscal years an article applies to, for articles that stop without a repeal of their stored text:
# - Art. 18^1 alin. (17): IMCA applies through 2026-12-31 / end of modified FY ending in 2027.
# - Art. 46^1 alin. (1) lit. a)-c): bank turnover tax applies through 2028-12-31 inclusive (OUG 54/2026 Art. 10(1) pct. 1).
# - Art. 46^2 alin. (10): ICAS applies through 2028-12-31 / end of modified FY ending in 2029 (OUG 54/2026 Art. 10(1) pct. 2),
#   from FY 2025 / modified FY starting in 2025 (OG 3/2025 Art. III alin. (2)).
ARTICLE_APPLICABILITY: dict[str, str] = {
    "18^1": ".untilEnd 2026 2027",
    "46^1": ".untilEnd 2028 2028",
    "46^2": ".startingFromUntilEnd 2025 2028 2029",
}
# Titlul X is repealed from calendar year 2029 and from a modified FY that starts in 2029
# (OUG 89/2025 Art. I pct. 52, as changed by OUG 54/2026 Art. 11).
TITLE_APPLICABILITY: dict[str, str] = {"Titlul X": ".fiscalYearsStartingUntil 2028"}


def article_applicability(desig_str: str, title_label: str) -> str:
    """Return the Lean `Applicability` of an article, which its internal references share as sources."""
    return ARTICLE_APPLICABILITY.get(desig_str) or TITLE_APPLICABILITY.get(title_label, ".always")


def dom_id_num(dom_id: str) -> int:
    m = re.search(r"(\d+)$", dom_id or "")
    return int(m.group(1)) if m else 0


def sha_to_nat(hex_str: str) -> str:
    return str(int(hex_str, 16)) if hex_str else "0"


def iso_to_ymd_expr(iso: str | None) -> str:
    if not iso or len(iso) != 10:
        return "none"
    y, m, d = int(iso[:4]), int(iso[5:7]), int(iso[8:10])
    return f"some (ymd {y} {m} {d})"


def load_manifest_para_status(path: Path) -> dict[str, dict[str, Any]]:
    """Load paragraph elimination metadata from provenance/manifest.jsonl keyed by dom_id."""
    if not path.exists():
        raise FileNotFoundError(f"Manifest not found: {path}")
    status_by_dom: dict[str, dict[str, Any]] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        rec = json.loads(line)
        if rec.get("kind") == "paragraph":
            status_by_dom[rec["dom_id"]] = rec
    return status_by_dom


def build_ptree_expr(
    paras: list[dict[str, Any]],
    manifest_para_status: dict[str, dict[str, Any]],
    indent: str = "",
) -> str:
    if not paras:
        return ".leaf"
    mid = len(paras) // 2
    p = paras[mid]
    left = build_ptree_expr(paras[:mid], manifest_para_status, indent)
    right = build_ptree_expr(paras[mid + 1 :], manifest_para_status, indent)
    rep = "true" if p["repealed"] else "false"
    mrec = manifest_para_status.get(p["dom_id"], {})
    rep_on_iso = p["last_note_date"] or mrec.get("repealed_on")
    rep_on = iso_to_ymd_expr(rep_on_iso if p["repealed"] else SCHEDULED_REPEALS.get(p["dom_id"]))
    is_elim = bool(mrec.get("eliminated", False)) or (mrec.get("legal_status") == "eliminated")
    valid_from_iso = PARA_VALID_FROM_BY_DOM.get(p["dom_id"])
    valid_from_expr = iso_to_ymd_expr(valid_from_iso)
    if is_elim or valid_from_iso is not None:
        elim_bool = "true" if is_elim else "false"
        elim_on_iso = PARA_ELIMINATED_ON_OVERRIDE_BY_DOM.get(p["dom_id"], mrec.get("eliminated_on")) if is_elim else None
        elim_on = iso_to_ymd_expr(elim_on_iso) if is_elim else "none"
        rec = (
            f"{{ desig := {p['desig_num']}, repealed := {rep}, repealedOn := {rep_on}, "
            f"textSha := {sha_to_nat(p['text_sha256'])}, domId := {dom_id_num(p['dom_id'])}, "
            f"eliminated := {elim_bool}, eliminatedOn := {elim_on}, validFrom := {valid_from_expr} }}"
        )
    else:
        rec = f"⟨{p['desig_num']}, {rep}, {rep_on}, {sha_to_nat(p['text_sha256'])}, {dom_id_num(p['dom_id'])}, false, none, none⟩"
    return f"(.node {left} {rec} {right})"


def build_atree_refs(arts: list[dict[str, Any]], depth: int = 0) -> str:
    if not arts:
        return ".leaf"
    mid = len(arts) // 2
    a = arts[mid]
    left = build_atree_refs(arts[:mid], depth + 1)
    right = build_atree_refs(arts[mid + 1 :], depth + 1)
    pad = "  " * min(depth, 5)
    return f"(.node {left} a_{a['desig_num']} {right})"


def legal_paragraphs(a: dict[str, Any]) -> list[dict[str, Any]]:
    """Preserve raw designators for export and correct the portal's mislabeled 168(9^3) in the index."""
    seen_p: set[int] = set()
    uniq_paras = []
    for p in a["paragraphs"]:
        if p["dom_id"] == "id_litA100002106":
            if (a["desig_num"], p["desig_num"], p["repealed"]) != (16800, 902, True):
                raise ValueError("Recheck Art. 168(9^3) against the portal and repeal note id_parA13864717")
            p = {**p, "desig_str": "9^3", "desig_num": 903}
        if p["desig_num"] > 0 and p["desig_num"] not in seen_p:
            seen_p.add(p["desig_num"])
            uniq_paras.append(p)
    return sorted(uniq_paras, key=lambda x: x["desig_num"])


def build_art_def(a: dict[str, Any], manifest_para_status: dict[str, dict[str, Any]]) -> str:
    uniq_paras = legal_paragraphs(a)
    ptree = build_ptree_expr(uniq_paras, manifest_para_status)
    t_idx = TITLE_INDEX.get(a["title_label"], 0)
    rep = "true" if a["repealed"] else "false"
    rep_on = iso_to_ymd_expr(a["last_amended"]) if a["repealed"] else "none"
    app = article_applicability(a["desig_str"], a["title_label"])
    num_p = "true" if uniq_paras else "false"

    return (
        f"private def a_{a['desig_num']} : ArtRec :=\n"
        f"  ⟨{a['desig_num']}, {t_idx}, {rep}, {rep_on}, {app}, {num_p}, "
        f"{ptree}, {sha_to_nat(a['text_sha256'])}, {dom_id_num(a['dom_id'])}⟩"
    )


def render_lean(
    data: dict[str, Any],
    manifest_para_status: dict[str, dict[str, Any]],
) -> tuple[str, int, int, int]:
    articles = sorted(data["articles"], key=lambda x: x["desig_num"])
    arts_by_str = {a["desig_str"]: a for a in articles}

    # Build duplicate operative paragraphs list directly from parsed data
    dup_records: list[dict[str, Any]] = []
    for a in articles:
        first_seen: dict[int, dict[str, Any]] = {}
        for p in a["paragraphs"]:
            dn = p["desig_num"]
            if dn == 0:
                continue
            if dn in first_seen:
                dup_records.append(
                    {
                        "art": a["desig_num"],
                        "art_str": a["desig_str"],
                        "para": dn,
                        "para_str": p["desig_str"],
                        "first_dom": dom_id_num(first_seen[dn]["dom_id"]),
                        "second_dom": dom_id_num(p["dom_id"]),
                        "active": (not first_seen[dn]["repealed"]) and (not p["repealed"]),
                    }
                )
            else:
                first_seen[dn] = p

    # Build DOM ownership records for Art. 46^2 (operative alin. (2) + quarantined note paragraphs)
    owner_recs: list[str] = []
    art46_2 = arts_by_str["46^2"]
    for p in art46_2["paragraphs"]:
        if p["desig_str"] in ("2", "7"):
            owner_recs.append(
                f"  ⟨{dom_id_num(p['dom_id'])}, {art46_2['desig_num']}, {p['desig_num']}, .operativeArticle {art46_2['desig_num']}⟩"
            )
    for q in art46_2["quarantined_note_paragraphs"]:
        owner_recs.append(
            f"  ⟨{dom_id_num(q['dom_id'])}, {art46_2['desig_num']}, {q['desig_num']}, .editorialNote {dom_id_num(q['owner_note_id'])}⟩"
        )

    # Scan exact Art. 18^1 incoming citations from live active paragraphs
    art18_1_refs: list[tuple[int, str, str, int, int, bool]] = []
    rid = 100
    for a in articles:
        if a["repealed"] or a["desig_str"] == "18^1":
            continue
        for p in a["paragraphs"]:
            mrec = manifest_para_status.get(p["dom_id"], {})
            if p["repealed"] or bool(mrec.get("eliminated", False)) or mrec.get("legal_status") == "eliminated":
                continue
            if re.search(r"\bart\.?\s*18\^1\b", p["text"], re.I):
                anchored = bool(re.search(r"în vigoare până la data de 31 decembrie 2026", p["text"], re.I))
                art18_1_refs.append((rid, a["desig_str"], p["desig_str"], a["desig_num"], p["desig_num"], anchored))
                rid += 1

    raw_sha_nat = sha_to_nat(data["raw_sha256"])

    lines: list[str] = [
        "-- ABOUTME: Generated Lean 4 corpus for Legea 227/2015 (Codul fiscal) from live legislatie.just.ro snapshot.",
        "-- ABOUTME: Contains all 645 articles and 3,016 indexed paragraph keys with normalize_v1 SHA-256 digests.",
        "",
        "import RoFiscal.Corpus.Model",
        "",
        "namespace RoFiscal.Generated.CF",
        "",
        "open RoFiscal.Core",
        "open RoFiscal.Corpus",
        "",
        f"/-- Snapshot date: {data['snapshot_date']} (source: {data['source']}). -/",
        "def snapshotDay : Day := ymd {} {} {}".format(*map(int, data["snapshot_date"].split("-"))),
        "",
        f"/-- Raw HTML SHA-256 ({data['raw_sha256']}) as GMP Nat literal. -/",
        f"def rawHtmlSha256 : Nat := {raw_sha_nat}",
        "",
        "/-- Individual article records (emitted flat to keep elaborator recursion depth O(log n) = 10!). -/",
        "\n".join(build_art_def(a, manifest_para_status) for a in articles),
        "",
        "/-- Balanced binary search tree of ALL 645 articles of Legea 227/2015. -/",
        "def corpus : ATree :=",
        "  " + build_atree_refs(articles),
        "",
        "/-- DOM ownership records for Art. 46^2 (operative alin. (2)/(7) vs note-owned id_ntaA1000505342). -/",
        "def art46_2_ownership : List DomOwnershipRec := [",
        ",\n".join(owner_recs),
        "]",
        "",
        "/-- Duplicate operative paragraphs caught by the parser gate on live legislatie.just.ro. -/",
        "def duplicateOperativeParas : List DupParaRec := [",
    ]
    dup_lines = []
    for dr in dup_records:
        act = "true" if dr["active"] else "false"
        dup_lines.append(
            f"  ⟨{dr['art']}, {dr['para']}, {dr['first_dom']}, {dr['second_dom']}, {act}⟩"
        )
    lines.append(",\n".join(dup_lines))
    lines += [
        "]",
        "",
        "/-- Reviewed saving / deeming clause register (explicitly scoped!). -/",
        "def reviewedSavingClauses : List SavingClause := [",
        "  -- ID 1: Art. 45 alin. (23) (inserted by OUG 138/2024 Art. VI pct. 2, MO 1222 / 05.12.2024)",
        "  -- Redirects Art. 40^2 -> Art. 18^3(2),(9) to Art. 46^2(2),(7) for FYs starting >= 2025.",
        "  { id := 1",
        "    authorityArt := mkDesig 45, authorityRef := mkDesig 23",
        "    scopeSrcArt := mkDesig 40 2, fromTargetArt := mkDesig 18 3",
        "    app := .fiscalYearsStartingFrom 2025",
        "    knownFrom := ymd 2024 12 5",
        "    requiresPriorScope := false",
        "    action := .redirect (mkDesig 46 2) [(mkDesig 2, mkDesig 2), (mkDesig 9, mkDesig 7)] },",
        "  -- ID 2: OG 3/2025 Art. IV (MO 92 / 31.01.2025, cited in chapter note id_ntaA1000505340)",
        "  -- Conditionally preserves Art. 18^3 as in force on 2024-12-31 for modified FYs begun in 2024",
        "  -- ONLY for taxpayers who had entered Art. 18^3 scope prior to 2025-01-01 (`requiresPriorScope := true`).",
        "  { id := 2",
        "    authorityArt := 0, authorityRef := 1000505340",
        "    scopeSrcArt := mkDesig 40 2, fromTargetArt := mkDesig 18 3",
        "    app := .modifiedFiscalYearStartedIn 2024",
        "    knownFrom := ymd 2025 1 31",
        "    requiresPriorScope := true",
        "    action := .preserveHistorical (ymd 2024 12 31) }",
        "]",
        "",
        "/-- Data-driven register of repealed articles whose external amending acts carry transitional",
        "    provisions not yet ingested into this snapshot (replaces any hardcoded article logic in resolve!). -/",
        "def unreviewedTransitionalRepeals : List Desig := [mkDesig 18 3]",
        "",
        "/-- Reviewed structural cross-reference slice extracted from the 2026-12-10 snapshot. -/",
        "def ref_68_5_n : RefOcc :=",
        "  { id := 1, src := { art := mkDesig 68, para := mkDesig 5, lit := 14 }",
        "    dst := { art := mkDesig 27, para := mkDesig 7, lit := 2 }, anchor := .live }",
        "",
        "def ref_40_2_4_to_18_3_2 : RefOcc :=",
        "  { id := 2, src := { art := mkDesig 40 2, para := mkDesig 4 }",
        "    dst := { art := mkDesig 18 3, para := mkDesig 2 }, anchor := .live }",
        "",
        "def ref_40_2_4_to_18_3_9 : RefOcc :=",
        "  { id := 3, src := { art := mkDesig 40 2, para := mkDesig 4 }",
        "    dst := { art := mkDesig 18 3, para := mkDesig 9 }, anchor := .live }",
        "",
        "def ref_40_2_7_1_to_18_3_2 : RefOcc :=",
        "  { id := 4, src := { art := mkDesig 40 2, para := mkDesig 7 1 }",
        "    dst := { art := mkDesig 18 3, para := mkDesig 2 }, anchor := .live }",
        "",
        "def ref_40_2_7_1_to_18_3_9 : RefOcc :=",
        "  { id := 5, src := { art := mkDesig 40 2, para := mkDesig 7 1 }",
        "    dst := { art := mkDesig 18 3, para := mkDesig 9 }, anchor := .live }",
        "",
        "def ref_40_2_9_to_27_anchored : RefOcc :=",
        "  { id := 6, src := { art := mkDesig 40 2, para := mkDesig 9 }",
        "    dst := { art := mkDesig 27 }, anchor := .asInForceUntil (ymd 2018 1 1) }",
        "",
        "def ref_133_28_to_130_10_cohort : RefOcc :=",
        "  { id := 7, src := { art := mkDesig 133, para := mkDesig 28 }",
        "    dst := { art := mkDesig 130, para := mkDesig 10 }",
        "    anchor := .asInForceUntil (ymd 2024 1 1)",
        "    srcApp := .cohortIncomeYear 2023 }",
        "",
        "def reviewedSliceRefs : List RefOcc := [",
        "  ref_68_5_n, ref_40_2_4_to_18_3_2, ref_40_2_4_to_18_3_9,",
        "  ref_40_2_7_1_to_18_3_2, ref_40_2_7_1_to_18_3_9,",
        "  ref_40_2_9_to_27_anchored, ref_133_28_to_130_10_cohort",
        "]",
        "",
        "/-- All 8 live paragraphs in the 2026-12-10 snapshot citing Art. 18^1 (IMCA, sunset 31.12.2026). -/",
        "def art18_1_incomingRefs : List RefOcc := [",
    ]
    r18_lines = []
    for (r_id, a_str, p_str, a_num, p_num, anchored) in art18_1_refs:
        anc = ".asInForceUntil (ymd 2027 1 1)" if anchored else ".live"
        r18_lines.append(
            f"  -- Art. {a_str} alin. ({p_str}) [anchored2026={anchored}]\n"
            f"  {{ id := {r_id}, src := {{ art := {a_num}, para := {p_num} }}, "
            f"dst := {{ art := mkDesig 18 1 }}, anchor := {anc} }}"
        )
    lines.append(",\n".join(r18_lines))
    lines += [
        "]",
        "",
        "end RoFiscal.Generated.CF",
        "",
    ]

    return "\n".join(lines), len(articles), len(dup_records), len(art18_1_refs)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Generate or check RoFiscal CF corpus Lean module.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    data = json.loads(OFFICIAL_JSON.read_text(encoding="utf-8"))
    manifest_para_status = load_manifest_para_status(MANIFEST_JSONL)
    rendered, art_count, dup_count, ref18_count = render_lean(data, manifest_para_status)
    out_lean = resolve_output_path()

    if args.check:
        if not out_lean.exists() or out_lean.read_text(encoding="utf-8") != rendered:
            raise ValueError(f"Regenerate {out_lean}")
    else:
        out_lean.parent.mkdir(parents=True, exist_ok=True)
        out_lean.write_text(rendered, encoding="utf-8")

    elim_count = sum(
        1 for rec in manifest_para_status.values()
        if bool(rec.get("eliminated", False)) or rec.get("legal_status") == "eliminated"
    )
    verb = "Verified" if args.check else "Generated"
    print(
        f"{verb} {out_lean} ({art_count} articles, {dup_count} duplicates, "
        f"{ref18_count} Art. 18^1 refs, {elim_count} eliminated para(s) from {MANIFEST_JSONL.name})"
    )


if __name__ == "__main__":
    main()
