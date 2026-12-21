# ABOUTME: Verifies bilingual blocker text completeness and formatting across all Lean modules.
# ABOUTME: Guards against duplicate keys, raw Lean identifiers, em dashes, and uncovered blocker IDs.

from __future__ import annotations

import json
import re
import sys
from collections import defaultdict
from pathlib import Path

LAW_ROOT = Path(__file__).resolve().parents[1]
if str(LAW_ROOT) not in sys.path:
    sys.path.insert(0, str(LAW_ROOT))

from app.backend.rules.blockers import describe_blocker_text  # noqa: E402

BLOCKERS_JSON = LAW_ROOT / "app/backend/rules/blockers.json"
LEAN_ROOT = LAW_ROOT / "lean/RoFiscal"

NAME = r"\b[A-Za-z][A-Za-z0-9]*_[A-Za-z0-9_]+\b|\b[a-z]+[A-Z]\w*|(?<![\w.])\.[a-z]\w+|RoFiscal\."
IDENTIFIER = re.compile(NAME + r"|\b[a-z]{2,}\d+\b(?!:)|\b(?:conflict|disputed) \d|#\d|\b\d{5,}\b")
UNACCENTED = re.compile(
    r"\b(?:si|in|intr|fara|daca|pana|dupa|catre|plateste|ramane|tara|situatie|locuintei|hotararii|"
    r"cladiri|rezidentiale|contributii|obligatii|declaratie|exceptie|exceptia|numarul|"
    r"bacau|bistrita|botosani|braila|brasov|bucuresti|buzau|calarasi|constanta|focsani|galati|iasi|"
    r"neamt|pitesti|ploiesti|ramnicu|valcea|resita|sfantu|targoviste|targu|mures|timisoara|zalau)\b"
)
QUOTED = re.compile(r"„[^”]*”|'[^']*'|`[^`]*`")

_HELPER_PATTERNS = (
    (r"\b(?:requireHistoricalFact|needCode|blockerMissingFact|Ev\.ofOption)\s+(\d+)\s+(\d+)", "missing",
     lambda m: f"historicalText:{m.group(1)}:{m.group(2)}"),
    (r"\bneedAct\s+(\d+)", "missing", lambda m: f"transitionalAct:{m.group(1)}"),
    (r"\b(?:requireKnown|requireDisputedFact|evalTimely|blockerMissingHclDecision)\s+(\d+)", "blocker",
     lambda m: ("disputed", int(m.group(1)))),
    (r"\b(?:invalidArg|evalPositiveVal)\s+(\d+)", "blocker",
     lambda m: ("conflict", int(m.group(1)), int(m.group(1)))),
    (r"\brequireInBand\s+(\d+)", "both_dc", lambda m: int(m.group(1))),
    (r"\bwithoutVat\s+(\d+)", "both_dc", lambda m: int(m.group(1))),
    (r"\bart489AdditionalRate\s+(\d+)\s+(\d+)", "art489add",
     lambda m: (int(m.group(1)), int(m.group(2)))),
    (r"\b(?:evalIndexedBandWithArt489|evalPercentRateWithArt489|evalRateWithArt489)\s+(\d+)", "art489eval",
     lambda m: int(m.group(1))),
    (r"\bEv\.unresolvedRef\s+(\d+)", "blocker", lambda m: ("unresolvedRef", int(m.group(1)))),
)


def _strip_comments_with_lines(text: str) -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    in_block = False
    for i, line in enumerate(text.splitlines(), 1):
        cur = line
        if in_block:
            if "-/" in cur:
                cur = cur.split("-/", 1)[1]
                in_block = False
            else:
                out.append((i, ""))
                continue
        while "/-" in cur:
            before, rest = cur.split("/-", 1)
            if "-/" in rest:
                cur = before + " " + rest.split("-/", 1)[1]
            else:
                cur = before
                in_block = True
                break
        idx = cur.find("--")
        if idx != -1:
            cur = cur[:idx]
        out.append((i, cur))
    return out


def _collect_emitted_lean_blockers() -> tuple[set[str], set[tuple[object, ...]]]:
    lean_files = sorted(
        p for p in LEAN_ROOT.rglob("*.lean")
        if "CrossCheck/" not in str(p) and "Corpus/" not in str(p)
    )
    global_nats: dict[str, int] = {}
    short_nats: dict[str, list[tuple[Path, int]]] = defaultdict(list)

    for path in lean_files:
        ns_stack: list[str] = []
        for _, code in _strip_comments_with_lines(path.read_text(encoding="utf-8")):
            stripped = code.strip()
            if m_ns := re.match(r"^namespace\s+([A-Za-z0-9_.]+)", stripped):
                ns_stack.append(m_ns.group(1))
                continue
            if m_end := re.match(r"^end\s+([A-Za-z0-9_.]+)", stripped):
                if ns_stack and ns_stack[-1] == m_end.group(1):
                    ns_stack.pop()
                continue
            if m_def := re.match(
                r"^(?:private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z0-9_'.]+)\s*:\s*Nat\s*:=\s*(\d+)",
                stripped,
            ):
                name, val = m_def.group(1), int(m_def.group(2))
                full = ".".join((*ns_stack, name)) if ns_stack else name
                global_nats[full] = val
                parts = full.split(".")
                for k in range(len(parts)):
                    short_nats[".".join(parts[k:])].append((path, val))

    def resolve_nat(path: Path, token: str) -> int | None:
        tok = token.strip("()[]{},")
        if tok.isdigit():
            return int(tok)
        if tok in global_nats:
            return global_nats[tok]
        cands = short_nats.get(tok, [])
        same = {val for p, val in cands if p == path}
        if len(same) == 1:
            return next(iter(same))
        vals = {val for _, val in cands}
        if len(vals) == 1:
            return next(iter(vals))
        return None

    emitted_missing: set[str] = set()
    emitted_blockers: set[tuple[object, ...]] = set()

    for path in lean_files:
        for _, code in _strip_comments_with_lines(path.read_text(encoding="utf-8")):
            rhs = code.split("=>", 1)[1] if (re.match(r"^\s*\|\s*", code) and "=>" in code) else code
            for kw in ("bnrFixingCloseFiscalYear", "dividendPaidStatus", "dividendWithholdingEvidence"):
                if re.search(rf"\.{kw}\b", rhs):
                    emitted_missing.add(kw)
            for m in re.finditer(r"\.historicalText\s+([^\s\)\],]+)\s+([^\s\)\],]+)", rhs):
                av, pv = resolve_nat(path, m.group(1)), resolve_nat(path, m.group(2))
                if av is not None and pv is not None:
                    emitted_missing.add(f"historicalText:{av}:{pv}")
            for m in re.finditer(r"\.transitionalAct\s+([^\s\)\],]+)", rhs):
                nv = resolve_nat(path, m.group(1))
                if nv is not None:
                    emitted_missing.add(f"transitionalAct:{nv}")
            for m in re.finditer(r"\.conflict\s+([^\s\)\],]+)\s+([^\s\)\],]+)", rhs):
                av, bv = resolve_nat(path, m.group(1)), resolve_nat(path, m.group(2))
                if av is not None and bv is not None:
                    emitted_blockers.add(("conflict", av, bv))
            for kind in ("disputed", "outOfScope", "unresolvedRef"):
                for m in re.finditer(rf"\.{kind}\s+([^\s\)\],]+)", rhs):
                    nv = resolve_nat(path, m.group(1))
                    if nv is not None:
                        emitted_blockers.add((kind, nv))
            for pat, mode, fn in _HELPER_PATTERNS:
                for m in re.finditer(pat, rhs):
                    if mode == "missing":
                        emitted_missing.add(fn(m))
                    elif mode == "blocker":
                        emitted_blockers.add(fn(m))
                    elif mode == "both_dc":
                        code_id = fn(m)
                        emitted_blockers.add(("disputed", code_id))
                        emitted_blockers.add(("conflict", code_id, code_id))
                    elif mode == "art489add":
                        ask_id, c_art = fn(m)
                        emitted_blockers.add(("disputed", ask_id))
                        emitted_blockers.add(("conflict", c_art, 48902))
                    elif mode == "art489eval":
                        code_id = fn(m)
                        emitted_blockers.add(("disputed", code_id))
                        emitted_blockers.add(("conflict", code_id, code_id))
                        emitted_blockers.add(("conflict", code_id, 491))
                        emitted_blockers.add(("conflict", code_id, 48902))

    # Enumerated dynamic branches in Lean evaluators
    emitted_missing.update({"historicalText:290:100", "historicalText:290:200"})
    for q in (1, 2, 3, 4):
        emitted_blockers.add(("conflict", 4601, q))
    emitted_blockers.update({
        ("disputed", 32401),
        ("disputed", 32422),
        ("outOfScope", 710001),
        ("outOfScope", 710002),
        ("unresolvedRef", 680514),
        ("outOfScope", 2025),
        ("outOfScope", 2026),
        ("outOfScope", 2027),
    })
    return emitted_missing, emitted_blockers


def test_blockers_json_has_no_duplicate_keys_and_valid_bilingual_text():
    def reject_duplicates(pairs: list[tuple[str, object]]) -> dict[str, object]:
        result: dict[str, object] = {}
        for key, value in pairs:
            assert key not in result, f"Duplicate JSON key in blockers.json: {key!r}"
            result[key] = value
        return result

    data = json.loads(BLOCKERS_JSON.read_text(encoding="utf-8"), object_pairs_hook=reject_duplicates)
    expected_sections = {
        "missing",
        "missing_combinations",
        "unresolvedRef",
        "conflict",
        "disputed",
        "outOfScope",
        "fallback",
    }
    assert set(data) == expected_sections

    for section, table in data.items():
        assert isinstance(table, dict) and table, section
        for key, entry in table.items():
            assert set(entry) == {"en", "ro"}, (section, key)
            en, ro = entry["en"], entry["ro"]
            assert en.strip() and ro.strip(), (section, key)
            assert en.startswith("Blocked"), (section, key, en)
            assert ro.startswith("Blocat"), (section, key, ro)
            assert "—" not in en and "—" not in ro, (section, key)
            editorial_ro = QUOTED.sub("", ro)
            assert not re.search(r"[\ufffdşţŞŢ]", editorial_ro), (section, key, ro)
            assert not UNACCENTED.search(editorial_ro.lower()), (section, key, ro)
            assert not IDENTIFIER.search(en), (section, key, en)
            assert not IDENTIFIER.search(ro), (section, key, ro)


def test_every_emitted_lean_blocker_resolves_to_specific_bilingual_text():
    data = json.loads(BLOCKERS_JSON.read_text(encoding="utf-8"))
    generic_texts = {(v["en"], v["ro"]) for v in data["fallback"].values()}
    emitted_missing, emitted_blockers = _collect_emitted_lean_blockers()

    assert len(emitted_missing) > 300
    assert len(emitted_blockers) > 1200

    uncovered: list[object] = []
    for fact_key in sorted(emitted_missing):
        res = describe_blocker_text({"kind": "missing", "keys": [fact_key]})
        if (res["en"], res["ro"]) in generic_texts:
            uncovered.append(("missing", fact_key))
        for variant in (res["en"], res["ro"]):
            assert variant.startswith(("Blocked", "Blocat")) and not IDENTIFIER.search(variant), (fact_key, variant)

    for tup in sorted(emitted_blockers):
        kind = tup[0]
        if kind == "conflict":
            blocker = {"kind": "conflict", "clause_a": tup[1], "clause_b": tup[2]}
        elif kind == "disputed":
            blocker = {"kind": "disputed", "interp_id": tup[1]}
        elif kind == "outOfScope":
            blocker = {"kind": "outOfScope", "scope_id": tup[1]}
        else:
            blocker = {"kind": "unresolvedRef", "ref_id": tup[1]}
        res = describe_blocker_text(blocker)
        if (res["en"], res["ro"]) in generic_texts:
            uncovered.append(tup)
        for variant in (res["en"], res["ro"]):
            assert variant.startswith(("Blocked", "Blocat")) and not IDENTIFIER.search(variant), (tup, variant)

    assert not uncovered, f"Uncovered Lean blockers ({len(uncovered)}): {uncovered[:20]}"


def test_multi_fact_missing_blockers_render_cleanly_in_both_languages():
    # Composite OG 22/2025 transition pair keeps its exact authored transition text
    og22 = describe_blocker_text({"kind": "missing", "keys": ["historicalText:310:1", "transitionalAct:222025"]})
    assert "OG 22/2025" in og22["en"] and "OG 22/2025" in og22["ro"]
    assert og22["en"].count("Blocked") == 1 and og22["ro"].count("Blocat") == 1

    # General multi-fact missing list combines both reasons cleanly without repeating Blocked/Blocat
    multi = describe_blocker_text({"kind": "missing", "keys": ["historicalText:278:2", "historicalText:278:3"]})
    assert multi["en"].startswith("Blocked:") and multi["en"].count("Blocked") == 1
    assert multi["ro"].startswith("Blocat:") and multi["ro"].count("Blocat") == 1
    assert "278(2)" in multi["en"] and "278(3)" in multi["en"]
    assert "278 alin. (2)" in multi["ro"] and "278 alin. (3)" in multi["ro"]
    assert not IDENTIFIER.search(multi["en"]) and not IDENTIFIER.search(multi["ro"])
