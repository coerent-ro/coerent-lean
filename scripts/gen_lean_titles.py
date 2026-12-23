# ABOUTME: Generates modular per-Title Lean 4 corpus modules (T01..T13) and unified All.lean from verified Phase 1 data.
# ABOUTME: Partitioned flat defs with chunked reference lists, compound 2027 sunset metadata, and certified portal defects.

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import process_fiscal_code as pfc  # noqa: E402
from gen_fc_versions import generate_version_pins  # noqa: E402
from gen_lean_corpus import (  # noqa: E402
    ARTICLE_APPLICABILITY,
    PARA_VALID_FROM_BY_DOM,
    SCHEDULED_REPEALS,
    article_applicability,
    legal_paragraphs,
)

OFFICIAL_JSON = ROOT / "data/processed/fiscal_code_official.json"
MANIFEST_JSONL = ROOT / "provenance/manifest.jsonl"
PORTAL_DEFECTS_JSON = ROOT / "data/processed/portal_defects.json"
TRIAGED_REFS_JSON = ROOT / "data/processed/l1_triaged_refs.json"


def resolve_cf_layout(lean_root: Path | None = None) -> tuple[Path, str]:
    """Return (out_dir, module_prefix) for the active legacy or Wave 5 CF layout."""
    ro = (lean_root if lean_root is not None else ROOT / "lean") / "RoFiscal"
    if (ro / "Corpus/CF").is_dir() or (ro / "Corpus/CF.lean").is_file():
        return ro / "Corpus/CF", "RoFiscal.Corpus.CF"
    if (ro / "Generated/CF").is_dir() or (ro / "Generated/CF.lean").is_file():
        return ro / "Generated/CF", "RoFiscal.Generated.CF"
    if (ro / "Resolve").is_dir() or (ro / "Articles").is_dir():
        return ro / "Corpus/CF", "RoFiscal.Corpus.CF"
    return ro / "Generated/CF", "RoFiscal.Generated.CF"


OUT_DIR, CF_MODULE_PREFIX = resolve_cf_layout()

TITLES: list[tuple[int, str, str]] = [
    (1, "T01", "Titlul I"),
    (2, "T02", "Titlul II"),
    (3, "T03", "Titlul II^1"),
    (4, "T04", "Titlul III"),
    (5, "T05", "Titlul IV"),
    (6, "T06", "Titlul V"),
    (7, "T07", "Titlul VI"),
    (8, "T08", "Titlul VII"),
    (9, "T09", "Titlul VIII"),
    (10, "T10", "Titlul IX"),
    (11, "T11", "Titlul X"),
    (12, "T12", "Titlul X^1"),
    (13, "T13", "Titlul XI"),
]
TITLE_LABEL_TO_IDX = {label: idx for idx, _, label in TITLES}
TITLE_IDX_TO_MOD = {idx: mod for idx, mod, _ in TITLES}

# Verified statutory commencement & effective elimination dates for paragraphs where
# the amending act expressly defers entry into force beyond the Art. 78 3-day rule:
# - Art. 45(24) (`id_litA1000508401`):
#   * Inserted by Legea nr. 239/2025 Art. XII pct. 2 (MO nr. 1160 / 2025-12-15), whose
#     Art. XIII alin. (1) lit. a) expressly schedules entry into force on 2026-01-01.
#   * Repealed before taking effect by OUG nr. 89/2025 Art. VI pct. 1 (published MO nr. 1203 /
#     2025-12-24, preserved as publication provenance in manifest.jsonl), whose Art. VIII alin. (1)
#     makes Art. VI effective on 2026-01-01 — coinciding with Legea 239/2025's scheduled
#     commencement, so Art. 45(24) was never operative on any calendar day.
PARA_ELIMINATED_ON_OVERRIDE_BY_DOM: dict[str, str] = {
    "id_litA1000508401": "2026-01-01",
}


# Reviewed citations that continue without a repeated article marker, by source text digest: "art. 46^1 și 46^2" in
# Arts. 25(4)(v), 45(22), and "art. 18^1 alin. (3) și (12) ... art. 18^3 alin. (2) și (9)" once in Art. 40^2(4) and
# four times in Art. 40^2(7^1), whose second paragraph the extraction does not see.
REVIEWED_CONTINUATIONS: tuple[tuple[str, str, str, tuple[tuple[str, str], ...]], ...] = (
    ("25", "4", "3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead", (("46^2", ""),)),
    ("45", "22", "2685a1ec6abd104634e3575f1e05b4b66705d8eb481f12a53238aee148e2e2e9", (("46^2", ""),)),
    ("40^2", "4", "a2be2fcdd942dffe355dc7b1d8a9b6bd10760ea8e89e43eafb69066d4c55567c", (("18^1", "12"), ("18^3", "9"))),
    ("40^2", "7^1", "c176fbeff1ea7034c98b90927de5d59770f406c85ac6e98c0d123f6ceaf65747", (("18^1", "12"), ("18^3", "9")) * 4),
)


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


def parse_desig_str(s: str) -> int:
    if not s:
        return 0
    if "^" in s:
        a, b = s.split("^", 1)
        return int(a) * 100 + int(b)
    return int(s) * 100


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


def format_pararec(
    desig_num_expr: str,
    repealed: bool,
    rep_on_expr: str,
    text_sha256: str,
    dom_id: str,
    manifest_para_status: dict[str, dict[str, Any]],
) -> str:
    rep = "true" if repealed else "false"
    mrec = manifest_para_status.get(dom_id, {})
    is_elim = bool(mrec.get("eliminated", False)) or (mrec.get("legal_status") == "eliminated")
    valid_from_iso = PARA_VALID_FROM_BY_DOM.get(dom_id)
    valid_from_expr = iso_to_ymd_expr(valid_from_iso)
    if is_elim or valid_from_iso is not None:
        elim_bool = "true" if is_elim else "false"
        elim_on_iso = PARA_ELIMINATED_ON_OVERRIDE_BY_DOM.get(dom_id, mrec.get("eliminated_on")) if is_elim else None
        elim_on = iso_to_ymd_expr(elim_on_iso) if is_elim else "none"
        return (
            f"{{ desig := {desig_num_expr}, repealed := {rep}, repealedOn := {rep_on_expr}, "
            f"textSha := {sha_to_nat(text_sha256)}, domId := {dom_id_num(dom_id)}, "
            f"eliminated := {elim_bool}, eliminatedOn := {elim_on}, validFrom := {valid_from_expr} }}"
        )
    return f"⟨{desig_num_expr}, {rep}, {rep_on_expr}, {sha_to_nat(text_sha256)}, {dom_id_num(dom_id)}, false, none, none⟩"


def build_ptree_expr(
    paras: list[dict[str, Any]],
    manifest_para_status: dict[str, dict[str, Any]],
) -> str:
    if not paras:
        return ".leaf"
    mid = len(paras) // 2
    p = paras[mid]
    left = build_ptree_expr(paras[:mid], manifest_para_status)
    right = build_ptree_expr(paras[mid + 1 :], manifest_para_status)
    mrec = manifest_para_status.get(p["dom_id"], {})
    rep_on_iso = p["last_note_date"] or mrec.get("repealed_on")
    rep_on = iso_to_ymd_expr(rep_on_iso if p["repealed"] else SCHEDULED_REPEALS.get(p["dom_id"]))
    rec = format_pararec(
        str(p["desig_num"]),
        bool(p["repealed"]),
        rep_on,
        p["text_sha256"],
        p["dom_id"],
        manifest_para_status,
    )
    return f"(.node {left} {rec} {right})"


def build_atree_refs(arts: list[dict[str, Any]], prefix: str = "") -> str:
    if not arts:
        return ".leaf"
    mid = len(arts) // 2
    a = arts[mid]
    left = build_atree_refs(arts[:mid], prefix)
    right = build_atree_refs(arts[mid + 1 :], prefix)
    ref = f"{prefix}a_{a['desig_num']}"
    return f"(.node {left} {ref} {right})"


def build_atree_global(arts: list[dict[str, Any]]) -> str:
    if not arts:
        return ".leaf"
    mid = len(arts) // 2
    a = arts[mid]
    left = build_atree_global(arts[:mid])
    right = build_atree_global(arts[mid + 1 :])
    t_idx = TITLE_LABEL_TO_IDX[a["title_label"]]
    mod = TITLE_IDX_TO_MOD[t_idx]
    return f"(.node {left} {mod}.a_{a['desig_num']} {right})"


def build_art_def(a: dict[str, Any], manifest_para_status: dict[str, dict[str, Any]]) -> str:
    uniq_paras = legal_paragraphs(a)

    ptree = build_ptree_expr(uniq_paras, manifest_para_status)
    t_idx = TITLE_LABEL_TO_IDX[a["title_label"]]
    rep = "true" if a["repealed"] else "false"
    rep_on = iso_to_ymd_expr(a["last_amended"]) if a["repealed"] else "none"
    app = article_applicability(a["desig_str"], a["title_label"])
    num_p = "true" if uniq_paras else "false"

    return (
        f"def a_{a['desig_num']} : ArtRec :=\n"
        f"  ⟨{a['desig_num']}, {t_idx}, {rep}, {rep_on}, {app}, {num_p}, "
        f"{ptree}, {sha_to_nat(a['text_sha256'])}, {dom_id_num(a['dom_id'])}⟩"
    )


def extract_internal_refs(articles: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Reproduce exact 3,494 internal cross-references from process_fiscal_code.py."""
    art_by_num = {a["desig_num"]: a for a in articles}
    para_map = {
        a["desig_num"]: {p["desig_num"]: p for p in a["paragraphs"] if p["desig_num"] > 0}
        for a in articles
    }

    internal_refs: list[dict[str, Any]] = []

    def scan_text_unit(src_art: dict[str, Any], src_para: str, src_para_num: int, text: str) -> None:
        for rm in pfc.INTERNAL_ART_REF_RE.finditer(text):
            after = text[rm.end() : rm.end() + 120]
            after_stripped = re.sub(
                r"^(?:\s*(?:lit\.?\s*[a-z](?:\^\d+)?\)?|pct\.?\s*\d+(?:\^\d+)?|teza\s+\w+|și\s+alin\.?\s*\(\d+(?:\^\d+)?\)|,\s*|\s*și\s+\d+(?:\^\d+)?))+",
                "",
                after,
                flags=re.IGNORECASE,
            )
            if pfc.EXTERNAL_CUE_RE.match(after_stripped) and not pfc.SELF_ACT_RE.match(after_stripped):
                continue

            before = text[max(0, rm.start() - 80) : rm.start()]
            if re.search(
                r"(?:Directivei|Regulamentului|Legii\s+nr|O\.?U\.?G\.?\s*nr|Codului\s+(?:de\s+procedură|civil|penal|muncii))\s*$",
                before,
                re.IGNORECASE,
            ):
                continue

            t_base = int(rm.group(1))
            t_sup = int(rm.group(2)) if rm.group(2) else 0
            t_art_num = pfc.encode_desig(t_base, t_sup)
            t_art_str = pfc.format_desig(t_base, t_sup)

            p_base = int(rm.group(3)) if rm.group(3) else 0
            p_sup = int(rm.group(4)) if rm.group(4) else 0
            t_para_num = pfc.encode_desig(p_base, p_sup) if p_base else 0
            t_para_str = pfc.format_desig(p_base, p_sup) if p_base else ""

            target = art_by_num.get(t_art_num)
            if target is None:
                if t_base <= 550 and not re.search(
                    r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)",
                    after[:100],
                    re.IGNORECASE,
                ):
                    outcome = "target_article_missing"
                else:
                    continue
            elif target["repealed"]:
                if not re.search(
                    r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)",
                    after[:100],
                    re.IGNORECASE,
                ):
                    outcome = "target_article_repealed"
                else:
                    continue
            elif t_para_num > 0 and target["numbered_paragraphs"]:
                t_para_obj = para_map[t_art_num].get(t_para_num)
                if t_para_obj is None:
                    if not re.search(
                        r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)",
                        after[:100],
                        re.IGNORECASE,
                    ):
                        outcome = "target_paragraph_missing"
                    else:
                        continue
                elif t_para_obj["repealed"]:
                    if not re.search(
                        r"\bdin\s+(?:Legea|Ordonanța|Hotărârea|Codul|Directiva|Regulamentul)",
                        after[:100],
                        re.IGNORECASE,
                    ):
                        outcome = "target_paragraph_repealed"
                    else:
                        continue
                else:
                    outcome = "ok"
            else:
                outcome = "ok"

            internal_refs.append(
                {
                    "id": len(internal_refs) + 1,
                    "match_kind": "art",
                    "src_title_idx": TITLE_LABEL_TO_IDX[src_art["title_label"]],
                    "src_art": src_art["desig_str"],
                    "src_art_num": src_art["desig_num"],
                    "src_para": src_para,
                    "src_para_num": src_para_num,
                    "dst_art": t_art_str,
                    "dst_art_num": t_art_num,
                    "dst_para": t_para_str,
                    "dst_para_num": t_para_num,
                    "outcome": outcome,
                    "target_numbered": bool(target and target["numbered_paragraphs"]),
                    "target_repealed": bool(target and target["repealed"]),
                    "before_ctx": text[max(0, rm.start() - 80) : rm.start()],
                    "after_ctx": text[rm.end() : rm.end() + 240],
                    "snippet": text[max(0, rm.start() - 45) : min(len(text), rm.end() + 80)],
                }
            )

        if src_art["numbered_paragraphs"]:
            src_pmap = para_map.get(src_art["desig_num"], {})
            for sm in pfc.SAME_ART_ALN_REF_RE.finditer(text):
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
                t_para_num = pfc.encode_desig(p_base, p_sup)
                t_para_str = pfc.format_desig(p_base, p_sup)
                t_para_obj = src_pmap.get(t_para_num)
                if t_para_obj is None:
                    outcome = "target_paragraph_missing"
                elif t_para_obj["repealed"]:
                    outcome = "target_paragraph_repealed"
                else:
                    outcome = "ok"
                internal_refs.append(
                    {
                        "id": len(internal_refs) + 1,
                        "match_kind": "same_aln",
                        "src_title_idx": TITLE_LABEL_TO_IDX[src_art["title_label"]],
                        "src_art": src_art["desig_str"],
                        "src_art_num": src_art["desig_num"],
                        "src_para": src_para,
                        "src_para_num": src_para_num,
                        "dst_art": src_art["desig_str"],
                        "dst_art_num": src_art["desig_num"],
                        "dst_para": t_para_str,
                        "dst_para_num": t_para_num,
                        "outcome": outcome,
                        "target_numbered": True,
                        "target_repealed": False,
                        "before_ctx": text[max(0, sm.start() - 80) : sm.start()],
                        "after_ctx": text[sm.end() : sm.end() + 240],
                        "snippet": text[max(0, sm.start() - 40) : min(len(text), sm.end() + 60)],
                    }
                )

    for a in articles:
        if a["repealed"]:
            continue
        if a["paragraphs"]:
            for p in a["paragraphs"]:
                if p["repealed"]:
                    continue
                scan_text_unit(a, p["desig_str"], p["desig_num"], p["text"])
        else:
            scan_text_unit(a, "", 0, a["text"])

    return internal_refs


_EXT_ACT_BODY = (
    r"(?:"
    r"Legea(?:-cadru)?\b(?!\s+nr\.?\s*227/2015)|Legii(?:-cadru)?\b(?!\s+nr\.?\s*227/2015)|"
    r"Ordonanța\b|Ordonanței\b|O\.?U\.?G\.?\b|O\.?G\.?\b|"
    r"Hotărârea\b|Hotărârii\b|H\.?G\.?\b|"
    r"Decretul(?:-lege)?\b|Decretului(?:-lege)?\b|"
    r"Directiva\b|Directivei\b|"
    r"Regulamentul\b|Regulamentului\b|"
    r"Tratatul\b|Tratatului\b|TFUE\b|"
    r"Codul(?:ui)?\s+(?:de\s+procedură|civil|penal|muncii|vamal|administrativ)\b|"
    r"Decizia\b|Deciziei\b|Ordinul\b|Ordinului\b|Constituția\b|Constituției\b|"
    r"Convenția\b|Convenției\b|Statutul\b|Acordul\b|Protocolul\b|"
    r"Normelor\b|actului\s+normativ\b"
    r")"
)
_EXT_ACT_LINK_RE = re.compile(r"^\s*(?:din|al|ale|a|de\s+la|la)\s+" + _EXT_ACT_BODY, re.IGNORECASE)
_SELF_ACT_LINK_RE = re.compile(
    r"^(?:din|al|ale)\s+(?:(?:prezentul(?:ui)?\s+)?Cod(?:ul|ului)?\s+fiscal|Leg(?:ea|ii)\s+nr\.?\s*227/2015)",
    re.IGNORECASE,
)
_EXT_CONT_TOK_RE = re.compile(
    r"^(?:"
    r"lit\.?\s*\(?[a-zA-Z](?:\^\d+)?\)?(?:\s*[-–]\s*\(?[a-zA-Z](?:\^\d+)?\)?)?"
    r"|pct\.?\s*\d+(?:\^\d+)?(?:\s*[-–]\s*\d+(?:\^\d+)?)?"
    r"|alin\.?\s*\(\d+(?:\^\d+)?\)(?:\s*[-–]\s*\(\d+(?:\^\d+)?\))?"
    r"|art\.?\s*\d+(?:\^\d+)?[a-z]?(?:\s*[-–]\s*\d+(?:\^\d+)?[a-z]?)?"
    r"|paragrafele?\s+\d+(?:\s*[-–]\s*\d+)?(?:\s+și\s+\d+)?"
    r"|(?:primul|al\s+doilea|al\s+treilea)\s+paragraf"
    r"|teza\s+\w+"
    r"|cap\.?\s*[IVXLCDM]+"
    r"|secțiunea\s+(?:a\s+)?\d+(?:-a)?"
    r"|anex(?:a|ei)\s+nr\.?\s*[IVXLCDM\d]+"
    r"|\(\d+(?:\^\d+)?\)"
    r"|[a-zA-Z](?:\^\d+)?\)"
    r"|\d+(?:\^\d+)?"
    r"|[a-z]\b(?=\s*(?:alin\.?|din\b|al\b|ale\b))"
    r"|[-–,]"
    r"|(?:și|sau|respectiv|ori|la|al|ale|din)\b"
    r")",
    re.IGNORECASE,
)
_ROMAN_ART_BEFORE_RE = re.compile(r"\bart\.?\s+[IVXLCDM]+\s*$", re.IGNORECASE)


def is_external_act_collision(ref: dict[str, Any]) -> bool:
    """Detect external-act citations whose numeric `(art, para)` collides with an active Fiscal Code article (C-BLK-04)."""
    # Art. 502 is the Fiscal Code's external-act repeal schedule.
    if ref["src_art"] == "502":
        return True
    if ref.get("match_kind") == "same_aln":
        # e.g., Art. 45(12) citing "art. I alin. (13) lit. a) ale acestei ordonanțe" (OUG 153/2020)
        return bool(_ROMAN_ART_BEFORE_RE.search(ref.get("before_ctx", "")))
    s = ref.get("after_ctx", "")
    # Strip EU article letter suffix attached directly to digits (e.g., "art. 288a", "art. 105a")
    if re.match(r"^[a-z]\b", s):
        s = s[1:]
    for _ in range(40):
        s = s.lstrip()
        if _EXT_ACT_LINK_RE.match(s):
            return True
        if _SELF_ACT_LINK_RE.match(s):
            return False
        m = _EXT_CONT_TOK_RE.match(s)
        if not m or m.end() == 0:
            break
        s = s[m.end() :]
    return bool(_EXT_ACT_LINK_RE.match(s.lstrip()))


def classify_ref_for_lean(
    ref: dict[str, Any],
    triaged_flagged_by_key: dict[tuple[str, str, str, str], list[dict[str, Any]]],
    triaged_external_keys: set[tuple[str, str, str, str]],
) -> tuple[str, str, str, int]:
    """
    Classify an extracted reference using structured triage data from l1_triaged_refs.json
    and corpus structural fields.

    Returns (bucket, anchor_expr, src_app_expr, excluded_reason_code):
      bucket = "valid" | "excluded"
      excluded_reason_code:
        0 = not excluded
        1 = rangeOrSelf (flagged_34)
        2 = externalAct (flagged_34)
        3 = externalActUnnumberedTarget (l1_triaged_refs P25/P40 + strict numberedParas gate)
        4 = externalActCollision (C-BLK-04: external act citation colliding with an active CF article number, incl. Art. 502)
        5 = repealedTargetLitera (Art. 154(1)(d), Law 141/2025 II.14)
        6 = missingTargetPoint (Art. 291(2)(m) point 3 ceased to exist on 2025-08-01)
    """
    key = (ref["src_art"], ref["src_para"], ref["dst_art"], ref["dst_para"])

    # 1. Flagged_34 structured triage lookup
    if ref["outcome"] != "ok":
        recs = triaged_flagged_by_key.get(key)
        if not recs:
            raise ValueError(f"Untriaged non-OK reference: {key} ({ref['outcome']})")
        rec = recs[0]
        cls = rec["classification"]
        if cls == "parser_false_positive_range_or_self":
            return ("excluded", ".live", ".always", 1)
        if cls == "parser_false_positive_external":
            return ("excluded", ".live", ".always", 2)
        if cls == "true_broken_live":
            return ("valid", ".live", ".always", 0)
        if cls == "redirected_by_saving_clause":
            # Opus R7 & F3: Art. 56(2^3) (Ref #545, F17) applies up through FY 2023 (upper bound per Art. 56(2^5)
            # "Ultimul an fiscal ... este anul fiscal 2023") and is historically anchored to the text in force
            # until 2023-12-31 (`Art. 56(2^4)`), so FY 2022 and FY 2023 (even when filed/rectified on/after
            # 2024-01-01) resolve `.okAnchoredHistorical (ymd 2024 1 1)` while FY 2026 resolves `.outsideCohort`.
            if ref["src_art"] == "56" and ref["src_para"] in ("1^3", "2^3"):
                return ("valid", ".asInForceUntil (ymd 2024 1 1)", ".untilEnd 2023 2023", 0)
            cy_raw = rec.get("cohort_year")
            if cy_raw is not None:
                cy = int(cy_raw)
                ad = rec.get("anchor_date")
                anc = ".asInForceUntil (ymd 2024 1 1)" if ad == "2023-12-31" else f".asInForceUntil (ymd {cy + 1} 1 1)"
                return ("valid", anc, f".cohortIncomeYear {cy}", 0)
            return ("valid", ".live", ".always", 0)
        if cls == "anchored_historical":
            # 2017-12-31 inclusive => stopExcl = 2018-01-01
            if rec["anchor_date"] != "2017-12-31":
                raise ValueError(f"Unexpected anchor date {rec}")
            return ("valid", ".asInForceUntil (ymd 2018 1 1)", ".always", 0)
        if cls == "cohort_transitional":
            # Opus R7 & F3: Art. 56(1^3) (Refs #543-#544, F15-F16) has upper bound FY 2023 per Art. 56(2^5)
            # ("Ultimul an fiscal ... este anul fiscal 2023") and is historically anchored to the text in force
            # until 2023-12-31 (`Art. 56(2^4)`), so FY 2022 and FY 2023 (even when filed/rectified on/after
            # 2024-01-01) resolve `.okAnchoredHistorical (ymd 2024 1 1)` while FY 2026 resolves `.outsideCohort`.
            if ref["src_art"] == "56" and ref["src_para"] in ("1^3", "2^3"):
                return ("valid", ".asInForceUntil (ymd 2024 1 1)", ".untilEnd 2023 2023", 0)
            ad = rec.get("anchor_date")
            cy_raw = rec.get("cohort_year")
            if cy_raw is not None:
                cy = int(cy_raw)
                if ad == "2023-12-31":
                    anc = ".asInForceUntil (ymd 2024 1 1)"
                else:
                    anc = f".asInForceUntil (ymd {cy + 1} 1 1)"
                return ("valid", anc, f".cohortIncomeYear {cy}", 0)
            if ad and len(ad) >= 4:
                # Open-ended commencement rule (cohort_year is null, e.g., Art. 133(15^3)
                # "pentru veniturile realizate incepand cu data de 1 ianuarie 2021"):
                # applies for all years >= start_y (NOT single-year == start_y!).
                start_y = int(ad[:4])
                # The exclusive upper bound is the day after the commencement date.
                return ("valid", f".asInForceUntil (ymd {start_y} 1 2)", f".fiscalYearsStartingFrom {start_y}", 0)
            raise ValueError(f"cohort_transitional record missing both cohort_year and anchor_date: {rec}")
        raise ValueError(f"Unexpected flagged classification: {cls}")

    # 2. Strict Lean numberedParas check: target_para > 0 on an unnumbered active article!
    #    - Art. 133(15^3) -> Art. 89(2) is part of the same open-ended >= 2021 commencement sentence as F13/F14/F27.
    #    - All other 8 such hits are verified external-act citations (OUG 158/2005, Directiva 112 [P25], Reg 952/2013,
    #      OUG 195/2002, Tratatul [P40]) leaked by the regex lookahead.
    if ref["dst_para_num"] > 0 and (not ref["target_numbered"]) and (not ref["target_repealed"]):
        if ref["src_art"] == "133" and ref["src_para"] == "15^3":
            return ("valid", ".asInForceUntil (ymd 2021 1 2)", ".fiscalYearsStartingFrom 2021", 0)
        return ("excluded", ".live", ".always", 3)

    if key in triaged_external_keys:
        return ("excluded", ".live", ".always", 3)

    # 2b. Carbon R-2 / Opus R24 (C-BLK-04): exclude all external-act collisions (OUG 158/2005, Directiva 112,
    #     TFUE, EU Regulations 282/2011 / 389/2012 / 904/2010, CPF 207/2015, Decretul-lege 118/1990,
    #     Legea 74/2015 / 153/2017 / 209/2019 / 168/2020, OUG 32/2012 / 111/2010 / 153/2020, and Art. 502 repeal schedule).
    if is_external_act_collision(ref):
        return ("excluded", ".live", ".always", 4)

    # 2c. Carbon R-2 (C-BLK-04): Ref #1111 (Art. 154(2) -> Art. 154(1) lit. d)-ș)) targets repealed lit. d)
    #     (repealed 2025-08-01 by Legea nr. 141/2025 II.14). This is only the first endpoint.
    if ref["id"] == 1111 and ref["src_art"] == "154" and ref["src_para"] == "2" and ref["dst_art"] == "154" and ref["dst_para"] == "1":
        return ("excluded", ".live", ".always", 5)

    # All four Art. 291(3^8) housing references require point 3 under (2)(m).
    # The current (2)(m) governs accommodation. A paragraph-only match would silently pass.
    if key == ("291", "3^8", "291", "2"):
        return ("excluded", ".live", ".always", 6)

    # 3. Statutory applicability / explicit 2026-12-31 historical anchors from sunset_18_1 triage:
    #    - Intra-article refs inside Art. 18^1, Art. 46^1 and Art. 46^2 and refs from Titlul X share the applicability
    #      of their article (Carbon R-5).
    src_applicability = article_applicability(ref["src_art"], TITLES[ref["src_title_idx"] - 1][2])
    if src_applicability != ".always":
        return ("valid", ".live", src_applicability, 0)
    #    - Art. 45(20): exhausted FY 2024 cohort (S05 in l1_triaged_refs.json)
    if ref["src_art"] == "45" and ref["src_para"] == "20":
        return ("valid", ".live", ".cohortIncomeYear 2024", 0)
    #    - Art. 45(21) exempts the taxpayers of Art. 46^1/46^2 "pe perioada aplicarii acestor prevederi", so its refs to the
    #      two articles follow their periods. The exemption from Art. 18^1 (S06 in l1_triaged_refs.json) and
    #      Art. 45(21^1), Art. 45(21^2) (S07, S08) are anchored to 2026-12-31.
    if ref["src_art"] == "45" and ref["src_para"] == "21" and ref["dst_art"] in ("46^1", "46^2"):
        return ("valid", ".live", ARTICLE_APPLICABILITY[ref["dst_art"]], 0)
    if ref["src_art"] == "45" and ref["src_para"] in ("21", "21^1", "21^2") and ref["dst_art"] in ("18^1", "46^1", "46^2"):
        return ("valid", ".asInForceUntil (ymd 2027 1 1)", ".always", 0)

    return ("valid", ".live", ".always", 0)


def chunk_list(items: list[str], size: int = 40) -> list[list[str]]:
    return [items[i : i + size] for i in range(0, len(items), size)]


def emit_title_module(
    t_idx: int,
    mod_name: str,
    title_label: str,
    arts: list[dict[str, Any]],
    valid_refs: list[tuple[dict[str, Any], str, str]],
    excl_refs: list[tuple[dict[str, Any], int]],
    manifest_para_status: dict[str, dict[str, Any]],
) -> str:
    arts_sorted = sorted(arts, key=lambda a: a["desig_num"])
    lines: list[str] = [
        f"-- ABOUTME: Generated Lean 4 corpus module for {title_label} of Legea 227/2015 ({len(arts_sorted)} articles).",
        f"-- ABOUTME: Contains flat ArtRec definitions, balanced ATree BST, and {len(valid_refs)} valid internal cross-references.",
        "",
        "import RoFiscal.Corpus.Model",
        "",
        f"namespace RoFiscal.Generated.CF.{mod_name}",
        "",
        "open RoFiscal.Core",
        "open RoFiscal.Corpus",
        "",
        f"def titleIdx : Nat := {t_idx}",
        f"def titleLabel : String := \"{title_label}\"",
        f"def expectedArticleCount : Nat := {len(arts_sorted)}",
        "",
    ]

    for a in arts_sorted:
        lines.append(build_art_def(a, manifest_para_status))
        lines.append("")

    lines.append(f"/-- Balanced binary search tree of all {len(arts_sorted)} articles in {title_label}. -/")
    lines.append("def tree : ATree :=")
    lines.append("  " + build_atree_refs(arts_sorted))
    lines.append("")
    lines.append("def articles : List ArtRec := tree.toList")
    lines.append("")
    lines.append("def paragraphs : List (Desig × ParaRec) :=")
    lines.append("  tree.toList.flatMap fun a => a.paras.toList.map fun p => (a.desig, p)")
    lines.append("")

    # Emit chunked internalRefs to keep elaborator recursion depth <= 40
    ref_exprs: list[str] = []
    for r, anchor_expr, src_app_expr in valid_refs:
        ref_exprs.append(
            f"  {{ id := {r['id']}, src := {{ art := {r['src_art_num']}, para := {r['src_para_num']} }}, "
            f"dst := {{ art := {r['dst_art_num']}, para := {r['dst_para_num']} }}, "
            f"anchor := {anchor_expr}, srcApp := {src_app_expr} }}"
        )

    chunks = chunk_list(ref_exprs, 40)
    if not chunks:
        lines.append("def internalRefs : List RefOcc := []")
    else:
        chunk_names: list[str] = []
        for ci, ch in enumerate(chunks):
            cname = f"refs_c{ci}"
            chunk_names.append(cname)
            lines.append(f"private def {cname} : List RefOcc := [")
            lines.append(",\n".join(ch))
            lines.append("]")
            lines.append("")
        lines.append(f"/-- All {len(valid_refs)} valid internal cross-references originating in {title_label}. -/")
        lines.append("def internalRefs : List RefOcc :=")
        lines.append("  [" + ", ".join(chunk_names) + "].flatten")
    lines.append("")

    # Emit parser-excluded records (id, srcArt, srcPara, dstArt, dstPara, reasonCode)
    if not excl_refs:
        lines.append("def parserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := []")
    else:
        excl_lines = [
            f"  ({r['id']}, {r['src_art_num']}, {r['src_para_num']}, {r['dst_art_num']}, {r['dst_para_num']}, {code})"
            for r, code in excl_refs
        ]
        lines.append("/-- Parser-excluded false positives recorded explicitly with provenance (never silently dropped). -/")
        lines.append("def parserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := [")
        lines.append(",\n".join(excl_lines))
        lines.append("]")
    lines.append("")
    lines.append(f"end RoFiscal.Generated.CF.{mod_name}")
    lines.append("")
    return "\n".join(lines)


def emit_all_module(
    data: dict[str, Any],
    portal_defects: dict[str, Any],
    articles: list[dict[str, Any]],
    triaged_data: dict[str, Any],
    manifest_para_status: dict[str, dict[str, Any]],
    cf_module_prefix: str = "RoFiscal.Generated.CF",
) -> str:
    arts_sorted = sorted(articles, key=lambda a: a["desig_num"])
    raw_sha_nat = sha_to_nat(data["raw_sha256"])

    # Extract portal defect details directly from portal_defects.json
    d168 = next(d for d in portal_defects["defects"] if d["defect_id"] == "PORTAL_DEFECT_ART_168_PARA_9_3")
    d342 = next(d for d in portal_defects["defects"] if d["defect_id"] == "PORTAL_DEFECT_ART_342_PARA_1_3")

    d168_adj = d168["adjacent_true_node"]
    d168_def = d168["defective_node"]
    d342_first = d342["first_node"]
    d342_dup = d342["duplicate_node"]

    # Build curated 8-paragraph Art. 18^1 sunset set directly from l1_triaged_refs.json (S01..S08)
    s_recs = [r for r in triaged_data["records"] if r["group"] == "sunset_18_1"]
    s_lines: list[str] = []
    for idx, r in enumerate(s_recs, 201):
        sa = parse_desig_str(r["src_art"])
        sp = parse_desig_str(r["src_para"])
        da = parse_desig_str(r["dst_art"])
        # For comma-separated dst_para like "3,12", take first paragraph designation (3) as primary target
        dp_str = r["dst_para"].split(",")[0].strip() if r["dst_para"] else ""
        dp = parse_desig_str(dp_str)
        if r["classification"] == "sunset_2027_anchored_ok":
            anc = ".asInForceUntil (ymd 2027 1 1)"
            sapp = ".always"
        elif r["classification"] == "sunset_2027_exhausted_cohort":
            anc = ".live"
            sapp = f".cohortIncomeYear {int(r['cohort_year'])}"
        else:
            anc = ".live"
            sapp = ".always"
        s_lines.append(
            f"  -- {r['id']}: Art. {r['src_art']}({r['src_para']}) -> Art. {r['dst_art']}({r['dst_para']}) [{r['classification']}]\n"
            f"  {{ id := {idx}, src := {{ art := {sa}, para := {sp} }}, "
            f"dst := {{ art := {da}, para := {dp} }}, anchor := {anc}, srcApp := {sapp} }}"
        )

    imports = "\n".join(f"import {cf_module_prefix}.{mod}" for _, mod, _ in TITLES)
    title_trees_items = ",\n".join(f"  ({idx}, {mod}.tree)" for idx, mod, _ in TITLES)
    title_art_lists = ", ".join(f"{mod}.articles" for _, mod, _ in TITLES)
    title_para_lists = ", ".join(f"{mod}.paragraphs" for _, mod, _ in TITLES)
    title_ref_lists = ", ".join(f"{mod}.internalRefs" for _, mod, _ in TITLES)
    title_ref_pairs = ",\n".join(f"  ({idx}, {mod}.internalRefs)" for idx, mod, _ in TITLES)
    title_excl_lists = ", ".join(f"{mod}.parserExcludedRefs" for _, mod, _ in TITLES)

    lines: list[str] = [
        "-- ABOUTME: Unified aggregator importing all 13 Title modules (T01..T13) of Legea 227/2015 (Codul fiscal).",
        "-- ABOUTME: Exports balanced 645-article corpus13, per-Title lists, all internal refs, and certified portal defects.",
        "",
        "import RoFiscal.Corpus.Model",
        imports,
        "",
        "namespace RoFiscal.Generated.CF.All",
        "",
        "open RoFiscal.Core",
        "open RoFiscal.Corpus",
        "",
        f"/-- Snapshot date: {data['snapshot_date']} (source: {data['source']}). -/",
        "def snapshotDay : Day := ymd 2026 12 10",
        "",
        f"/-- Raw HTML SHA-256 ({data['raw_sha256']}) as GMP Nat literal. -/",
        f"def rawHtmlSha256 : Nat := {raw_sha_nat}",
        "",
        "/-- All 13 per-Title balanced BSTs in statutory Title order (Titlul I .. Titlul XI). -/",
        "def titleTrees : List (Nat × ATree) := [",
        title_trees_items,
        "]",
        "",
        "/-- Exact per-Title article counts computed directly from the 13 Title BSTs. -/",
        "def titleArticleCounts : List (Nat × Nat) :=",
        "  titleTrees.map fun (i, t) => (i, t.count)",
        "",
        "/-- Unified balanced BST of all 645 articles. Art. 18^1 (IMCA) applies until 31 December 2026 or a modified FY ending in 2027,",
        "    Art. 46^1 (bank turnover) until 31 December 2028, Art. 46^2 (ICAS) from FY 2025 until 31 December 2028 or a modified FY ending in 2029,",
        "    and Titlul X (construction tax) to fiscal years that start until 2028. -/",
        "def corpus13 : ATree :=",
        "  " + build_atree_global(arts_sorted),
        "",
        "/-- All 645 articles concatenated across all 13 Titles. -/",
        f"def allArticles : List ArtRec := [{title_art_lists}].flatten",
        "",
        "/-- The legal index includes the corrected Art. 168(9^3) designation. -/",
        f"def legalParagraphs : List (Desig × ParaRec) := [{title_para_lists}].flatten",
        "/-- Distinct displayed keys for DOM round-trip. Both duplicate nodes are exported separately. -/",
        f"def allParagraphs := legalParagraphs.filter (fun p => p.2.domId != {dom_id_num(d168_def['dom_id'])})",
        "",
        "/-- Per-Title slices of valid internal cross-references. -/",
        "def allInternalRefsByTitle : List (Nat × List RefOcc) := [",
        title_ref_pairs,
        "]",
        "",
        "/-- All valid internal cross-references across all 13 Titles. -/",
        f"def allInternalRefs : List RefOcc := [{title_ref_lists}].flatten",
        "",
        "/-- Exclusions: 1=rangeOrSelf, 2=externalFlagged, 3=externalUnnumbered, 4=externalActCollision, 5=repealedTargetLitera, 6=missingTargetPoint. -/",
        f"def allParserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := [{title_excl_lists}].flatten",
        "",
        "/-- Saving/deeming clause register for the full 13-Title census (extends CF.reviewedSavingClauses with F08 self-meta). -/",
        "def censusSavingClauses : List SavingClause := [",
        "  -- ID 1: Art. 45 alin. (23) redirecting Art. 40^2 -> Art. 18^3(2),(9) to Art. 46^2(2),(7) from FY 2025.",
        "  { id := 1",
        "    authorityArt := mkDesig 45, authorityRef := mkDesig 23",
        "    scopeSrcArt := mkDesig 40 2, fromTargetArt := mkDesig 18 3",
        "    app := .fiscalYearsStartingFrom 2025",
        "    knownFrom := ymd 2024 12 5",
        "    requiresPriorScope := false",
        "    action := .redirect (mkDesig 46 2) [(mkDesig 2, mkDesig 2), (mkDesig 9, mkDesig 7)] },",
        "  -- ID 2: OG 3/2025 Art. IV conditional historical preservation for modified FY started in 2024.",
        "  { id := 2",
        "    authorityArt := 0, authorityRef := 1000505340",
        "    scopeSrcArt := mkDesig 40 2, fromTargetArt := mkDesig 18 3",
        "    app := .modifiedFiscalYearStartedIn 2024",
        "    knownFrom := ymd 2025 1 31",
        "    requiresPriorScope := true",
        "    action := .preserveHistorical (ymd 2024 12 31) },",
        "  -- ID 3: Art. 45 alin. (23) meta-deeming self-reference (F08) naming Art. 18^3(2),(9) to redirect Art. 40^2.",
        "  { id := 3",
        "    authorityArt := mkDesig 45, authorityRef := mkDesig 23",
        "    scopeSrcArt := mkDesig 45, fromTargetArt := mkDesig 18 3",
        "    app := .fiscalYearsStartingFrom 2025",
        "    knownFrom := ymd 2024 12 5",
        "    requiresPriorScope := false",
        "    action := .redirect (mkDesig 46 2) [(mkDesig 2, mkDesig 2), (mkDesig 9, mkDesig 7)] }",
        "]",
        "",
        "def unreviewedTransitionalRepeals13 : List Desig := [mkDesig 18 3]",
        "",
        "/-- Curated 8-paragraph Art. 18^1 sunset reference set from l1_triaged_refs.json (S01..S08). -/",
        "def sunset18_1_triagedRefs : List RefOcc := [",
        ",\n".join(s_lines),
        "]",
        "",
        "/-- All 4 Art. 40^2(4),(7^1) -> Art. 18^3(2),(9) references redirected to Art. 46^2(2),(7) by Art. 45(23). -/",
        "def sunset40_2_redirectRefs : List RefOcc := [",
        "  { id := 211, src := { art := mkDesig 40 2, para := mkDesig 4 }, dst := { art := mkDesig 18 3, para := mkDesig 2 }, anchor := .live },",
        "  { id := 212, src := { art := mkDesig 40 2, para := mkDesig 4 }, dst := { art := mkDesig 18 3, para := mkDesig 9 }, anchor := .live },",
        "  { id := 213, src := { art := mkDesig 40 2, para := mkDesig 7 1 }, dst := { art := mkDesig 18 3, para := mkDesig 2 }, anchor := .live },",
        "  { id := 214, src := { art := mkDesig 40 2, para := mkDesig 7 1 }, dst := { art := mkDesig 18 3, para := mkDesig 9 }, anchor := .live }",
        "]",
        "",
        "/-- Category of certified Portalul Legislativ consolidation defect. -/",
        "inductive PortalDefectKind where",
        "  | mislabelledParagraph (reconstructedPara : Desig)",
        "  | duplicateActiveSibling (suppressedDuplicate : Bool)",
        "deriving DecidableEq, Repr",
        "",
        "/-- Certified provenance record for a Portalul Legislativ DOM consolidation defect. -/",
        "structure PortalDefectRec where",
        "  art : Desig",
        "  displayedPara : Desig",
        "  canonicalDomId : Nat",
        "  defectiveDomId : Nat",
        "  embeddedNoteDomId : Nat",
        "  byteStart : Nat",
        "  byteEnd : Nat",
        "  textSha : Nat",
        "  spanSha : Nat",
        "  bothRepealed : Bool",
        "  kind : PortalDefectKind",
        "deriving DecidableEq, Repr",
        "",
        "/-- Certified Portalul Legislativ defects from data/processed/portal_defects.json and provenance/manifest.jsonl. -/",
        "def portalDefects : List PortalDefectRec := [",
        "  -- PORTAL_DEFECT_ART_168_PARA_9_3: Art. 168(9^3) mislabelled as (9^2) at id_litA100002106.",
        f"  {{ art := mkDesig 168",
        f"    displayedPara := mkDesig 9 2",
        f"    canonicalDomId := {dom_id_num(d168_adj['dom_id'])}",
        f"    defectiveDomId := {dom_id_num(d168_def['dom_id'])}",
        f"    embeddedNoteDomId := {dom_id_num(d168_def['embedded_notes'][0]['dom_id'])}",
        f"    byteStart := {d168_def['byte_start']}",
        f"    byteEnd := {d168_def['byte_end']}",
        f"    textSha := {sha_to_nat(d168_def['text_sha256'])}",
        f"    spanSha := {sha_to_nat(d168_def['span_sha256'])}",
        f"    bothRepealed := true",
        f"    kind := .mislabelledParagraph (mkDesig 9 3) }},",
        "  -- PORTAL_DEFECT_ART_342_PARA_1_3: Art. 342(1^3) contiguous active sibling duplicate at id_litA38066496.",
        f"  {{ art := mkDesig 342",
        f"    displayedPara := mkDesig 1 3",
        f"    canonicalDomId := {dom_id_num(d342_first['dom_id'])}",
        f"    defectiveDomId := {dom_id_num(d342_dup['dom_id'])}",
        f"    embeddedNoteDomId := {dom_id_num(d342_dup['embedded_notes'][0]['dom_id'])}",
        f"    byteStart := {d342_dup['byte_start']}",
        f"    byteEnd := {d342_dup['byte_end']}",
        f"    textSha := {sha_to_nat(d342_dup['text_sha256'])}",
        f"    spanSha := {sha_to_nat(d342_dup['span_sha256'])}",
        f"    bothRepealed := false",
        f"    kind := .duplicateActiveSibling true }}",
        "]",
        "",
        "/-- The 2 Portal-defect DOM paragraph nodes (3,015 distinct + 2 defect nodes = 3,017 manifest DOM nodes). -/",
        "def portalDefectDomParas : List (Desig × ParaRec) := [",
        f"  (mkDesig 168, {format_pararec('mkDesig 9 2', True, 'some (ymd 2018 1 1)', d168_def['text_sha256'], d168_def['dom_id'], manifest_para_status)}),",
        f"  (mkDesig 342, {format_pararec('mkDesig 1 3', False, 'none', d342_dup['text_sha256'], d342_dup['dom_id'], manifest_para_status)})",
        "]",
        "",
        generate_version_pins(articles),
        "end RoFiscal.Generated.CF.All",
        "",
    ]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Generate or check per-Title CF Lean corpus modules and All.lean.")
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args(argv).check

    data = json.loads(OFFICIAL_JSON.read_text(encoding="utf-8"))
    manifest_para_status = load_manifest_para_status(MANIFEST_JSONL)
    portal_defects = json.loads(PORTAL_DEFECTS_JSON.read_text(encoding="utf-8"))
    triaged_data = json.loads(TRIAGED_REFS_JSON.read_text(encoding="utf-8"))

    articles = data["articles"]
    if len(articles) != 645:
        raise ValueError(f"Expected 645 articles, got {len(articles)}")

    # Index triaged flagged_34 records and passing_sample external records
    triaged_flagged_by_key: dict[tuple[str, str, str, str], list[dict[str, Any]]] = {}
    triaged_external_keys: set[tuple[str, str, str, str]] = set()
    for rec in triaged_data["records"]:
        key = (rec["src_art"], rec["src_para"], rec["dst_art"], rec["dst_para"])
        if rec["group"] == "flagged_34":
            triaged_flagged_by_key.setdefault(key, []).append(rec)
        elif rec["classification"] == "parser_false_positive_external":
            triaged_external_keys.add(key)

    # Extract all 3,494 internal cross-references and classify
    raw_refs = extract_internal_refs(articles)
    if len(raw_refs) != 3494:
        raise ValueError(f"Expected 3494 extracted refs, got {len(raw_refs)}")

    valid_by_title: dict[int, list[tuple[dict[str, Any], str, str]]] = {idx: [] for idx, _, _ in TITLES}
    excl_by_title: dict[int, list[tuple[dict[str, Any], int]]] = {idx: [] for idx, _, _ in TITLES}
    excl_reason_counts: Counter[int] = Counter()

    for r in raw_refs:
        bucket, anc, sapp, code = classify_ref_for_lean(r, triaged_flagged_by_key, triaged_external_keys)
        t_idx = r["src_title_idx"]
        if bucket == "valid":
            valid_by_title[t_idx].append((r, anc, sapp))
        else:
            excl_by_title[t_idx].append((r, code))
            excl_reason_counts[code] += 1

    # Keep the original occurrence IDs stable. Re-review these annotations when their sources change.
    continuation_id = len(raw_refs)
    for src_art, src_para, expected_sha, targets in REVIEWED_CONTINUATIONS:
        article = next(a for a in articles if a["desig_str"] == src_art)
        para = next(p for p in article["paragraphs"] if p["desig_str"] == src_para)
        if para["text_sha256"] != expected_sha:
            raise ValueError(f"Review the citation continuations in Art. {src_art}({src_para})")
        for dst_art, dst_para in targets:
            continuation_id += 1
            occurrence = {
                "id": continuation_id,
                "src_art_num": article["desig_num"],
                "src_para_num": para["desig_num"],
                "dst_art_num": parse_desig_str(dst_art),
                "dst_para_num": parse_desig_str(dst_para),
            }
            valid_by_title[2].append((occurrence, ".live", ".always"))

    # Group articles by title
    arts_by_title: dict[int, list[dict[str, Any]]] = {idx: [] for idx, _, _ in TITLES}
    for a in articles:
        arts_by_title[TITLE_LABEL_TO_IDX[a["title_label"]]].append(a)

    out_dir, cf_module_prefix = resolve_cf_layout()
    if not check:
        out_dir.mkdir(parents=True, exist_ok=True)
    total_valid = 0
    total_excl = 0
    for idx, mod, label in TITLES:
        mod_src = emit_title_module(
            idx,
            mod,
            label,
            arts_by_title[idx],
            valid_by_title[idx],
            excl_by_title[idx],
            manifest_para_status,
        )
        out_path = out_dir / f"{mod}.lean"
        if check:
            if not out_path.exists() or out_path.read_text(encoding="utf-8") != mod_src:
                raise ValueError(f"Regenerate {out_path}")
        elif not out_path.exists() or out_path.read_text(encoding="utf-8") != mod_src:
            out_path.write_text(mod_src, encoding="utf-8")
        total_valid += len(valid_by_title[idx])
        total_excl += len(excl_by_title[idx])
        print(
            f"  {mod}.lean ({label:11s}): {len(arts_by_title[idx]):3d} arts, "
            f"{len(valid_by_title[idx]):4d} valid refs, {len(excl_by_title[idx]):2d} excluded"
        )

    all_src = emit_all_module(
        data,
        portal_defects,
        articles,
        triaged_data,
        manifest_para_status,
        cf_module_prefix=cf_module_prefix,
    )
    all_path = out_dir / "All.lean"
    if check:
        if not all_path.exists() or all_path.read_text(encoding="utf-8") != all_src:
            raise ValueError(f"Regenerate {all_path}")
    elif not all_path.exists() or all_path.read_text(encoding="utf-8") != all_src:
        all_path.write_text(all_src, encoding="utf-8")

    verb = "Verified" if check else "Generated"
    print(
        f"{verb} 13 Title modules + All.lean in {out_dir}: 645 articles, {total_valid} valid refs + "
        f"{total_excl} excluded = {total_valid + total_excl} total reviewed occurrences "
        f"(excluded by code: {dict(excl_reason_counts)})."
    )


if __name__ == "__main__":
    main()
