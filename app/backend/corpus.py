# ABOUTME: Reads the Fiscal Code corpus and the Lean proofs as data: the law graph, the proof graph, the coverage areas
# ABOUTME: and the findings feed. Shared by the API (/api/graph, /api/feed, MCP), app/backend/facts.py and site/build.py.

from __future__ import annotations

import hashlib
import json
import re
import unicodedata
from collections import Counter
from datetime import date
from functools import lru_cache
from pathlib import Path
from typing import Any

ROOT = Path(__file__).absolute().parent.parent.parent
LEAN = ROOT / "lean"
FC_OFFICIAL_PATH = ROOT / "data/processed/fiscal_code_official.json"
# The day the last amendment applied to dated lookups took effect; amendment_act names it from the version data.
FC_LOOKUP_KNOWLEDGE_CUT = date(2026, 12, 19)

# Group 9 is the last calendar year of an article whose application ends (RoFiscal.Core.Applicability).
ART_RE = re.compile(
    r"def a_\d+ : ArtRec :=\s*⟨(\d+), (\d+), (true|false), (none|some \(ymd (\d+) (\d+) (\d+)\)), "
    r"(\.always|\.(?:untilEnd|startingFromUntilEnd \d+|fiscalYearsStartingUntil) (\d+))"
)
REF_RE = re.compile(
    r"\{ id := (\d+), src := \{ art := (\d+), para := (\d+) \}, dst := \{ art := (\d+), para := (\d+) \}, "
    r"anchor := (\.live|\.asInForceUntil \(ymd \d+ \d+ \d+\)), srcApp := ([^}]*?) \}"
)
LABEL_RE = re.compile(r'def titleLabel : String := "([^"]+)"')
IDX_RE = re.compile(r"def titleIdx : Nat := (\d+)")

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance|class)\b\s*([^\s:({\[⦃]+)?",
    re.M,
)
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
KINDS = ["theorem", "def", "structure", "inductive", "instance"]


@lru_cache(maxsize=1)
def fiscal_code_official() -> dict[str, Any]:
    """The Fiscal Code as captured on its snapshot date, from which the Lean corpus is generated."""
    return json.loads(FC_OFFICIAL_PATH.read_text(encoding="utf-8"))


@lru_cache(maxsize=1)
def snapshot_date() -> date:
    return date.fromisoformat(fiscal_code_official()["snapshot_date"])


@lru_cache(maxsize=1)
def fiscal_code_versions() -> list[dict[str, Any]]:
    """Read the dated texts used by both the certificate generator and the law viewer."""
    return _versions("fiscal_code_versions.json")


@lru_cache(maxsize=1)
def cpf_versions() -> list[dict[str, Any]]:
    """The Fiscal Procedure Code's texts from acts published after its snapshot."""
    return _versions("cpf_versions.json")


def _versions(name: str) -> list[dict[str, Any]]:
    versions = json.loads((ROOT / "data/processed" / name).read_text(encoding="utf-8"))
    for v in versions:
        if hashlib.sha256(v["text"].encode("utf-8")).hexdigest() != v["text_sha256"]:
            raise ValueError(f"Incorrect reviewed digest for Art. {v['art']} ({v['para']})")
    return versions


def amendment_act() -> str:
    """The act whose amendments in force from FC_LOOKUP_KNOWLEDGE_CUT the dated texts apply, such as "OUG 52/2026"."""
    cut = FC_LOOKUP_KNOWLEDGE_CUT.isoformat()
    acts = {act.split(" Art.")[0] for v in fiscal_code_versions() if v["effective_date"] == cut for act in v.get("acts") or []}
    if len(acts) != 1:
        raise ValueError(f"the texts in force from {cut} should come from one act, not {sorted(acts)}")
    return acts.pop()


@lru_cache(maxsize=2)
def fiscal_code_archives(*, include_reader_sources: bool = False) -> list[dict[str, Any]]:
    """Keep the Lean lookup limited to its own archives. Readers can also display pinned consolidations."""
    data = ROOT / "data/processed"
    archives = json.loads((data / "fiscal_code_archives.json").read_text(encoding="utf-8"))
    windows = {(s["snapshot_date"], s["valid_until_exclusive"]): s for s in archives}
    sources = json.loads((data / "fiscal_code_dated_articles.json").read_text(encoding="utf-8")) if include_reader_sources else []
    for source in sources:
        window = source["snapshot_date"], source["valid_until_exclusive"]
        if window not in windows:
            snapshot = {
                "source_url": source["source_url"], "source_blob_sha256": source["raw_sha256"],
                "snapshot_date": window[0], "valid_until_exclusive": window[1], "articles": {},
            }
            archives.append(snapshot)
            windows[window] = snapshot
        snapshot = windows[window]
        if source["raw_sha256"] != snapshot["source_blob_sha256"] or source["source_url"] != snapshot["source_url"]:
            raise ValueError(f"Conflicting Fiscal Code consolidations for {window}")
        for key, article in source["articles"].items():
            if key in snapshot["articles"] or article["repealed"]:
                raise ValueError(f"Check Art. {key} in the consolidation for {window}")
            number, _, suffix = key.partition("^")
            snapshot["articles"][key] = dict(article, desig_num=int(number) * 100 + int(suffix or 0))
    for snapshot in archives:
        for key, article in snapshot["articles"].items():
            for node in (article, *article["paragraphs"].values()):
                if hashlib.sha256(node["text"].encode("utf-8")).hexdigest() != node["text_sha256"]:
                    raise ValueError(f"Incorrect archived digest in Art. {key} on {snapshot['snapshot_date']}")
    return archives


def archived_fiscal_article(article: str, day: date, *, include_reader_sources: bool = False) -> tuple[dict, dict] | None:
    iso = day.isoformat()
    for snapshot in fiscal_code_archives(include_reader_sources=include_reader_sources):
        if snapshot["snapshot_date"] <= iso < snapshot["valid_until_exclusive"]:
            if article in snapshot["articles"]:
                return snapshot, snapshot["articles"][article]
    return None


def plain(text: str) -> str:
    """Normalize lookup keys for matching against unaccented indexes."""
    return "".join(c for c in unicodedata.normalize("NFD", text) if unicodedata.category(c) != "Mn")


def art_label(desig: int) -> str:
    base, sup = divmod(desig, 100)
    return f"Art. {base}" + (f"^{sup}" if sup else "")


MODULE_FALLBACK_AREAS = (
    "Articles",
    "Procedure",
    "OtherActs",
    "Calculations",
    "Resolve",
    "Corpus",
    "Parameters",
    "Findings",
    "CrossCheck",
    "Examples",
    "L1",
    "L2",
    "L3",
    "Oracles",
    "Registry",
)
GENERATED_CF_PREFIXES = (
    "RoFiscal.Corpus.Generated.CF",
    "RoFiscal.Corpus.CF",
    "RoFiscal.Generated.CF",
)
MODULE_RENAMES = {
    "RoFiscal.Corpus.BatchAProvenance": "RoFiscal.Corpus.BatchAProvenance",
    "RoFiscal.Corpus.BatchBProvenance": "RoFiscal.Corpus.BatchBProvenance",
    "RoFiscal.Corpus.BatchCProvenance": "RoFiscal.Corpus.BatchCProvenance",
    "RoFiscal.Corpus.BatchDProvenance": "RoFiscal.Corpus.BatchDProvenance",
    "RoFiscal.Findings.StructuralFindings": "RoFiscal.Findings.StructuralFindings",
    "RoFiscal.Calculations.CompanyPayout": "RoFiscal.Calculations.CompanyPayout",
    "RoFiscal.Calculations.AnnualReturn": "RoFiscal.Calculations.AnnualReturn",
    "RoFiscal.Calculations.Payslip": "RoFiscal.Calculations.Payslip",
}
MODULE_ALIASES = {
    **MODULE_RENAMES,
    **{new: old for old, new in MODULE_RENAMES.items()},
}


def generated_cf_dir(lean_root: Path | None = None) -> Path:
    """Return the generated Fiscal Code titles directory across Wave 5 and legacy layouts."""
    base = lean_root if lean_root is not None else LEAN
    candidates = (
        base / "RoFiscal/Corpus/Generated/CF",
        base / "RoFiscal/Corpus/CF",
        base / "RoFiscal/Generated/CF",
    )
    for candidate in candidates:
        if candidate.is_dir() and any(candidate.glob("T*.lean")):
            return candidate
    for candidate in candidates:
        if candidate.is_dir():
            return candidate
    return candidates[-1]


def is_generated_corpus_path(path: Path, lean_root: Path | None = None) -> bool:
    """Return True for generated Fiscal Code corpus files under Generated/, Corpus/Generated/, or Corpus/CF."""
    base = lean_root if lean_root is not None else LEAN
    try:
        parts = path.relative_to(base / "RoFiscal").parts
    except ValueError:
        parts = path.parts
        if "RoFiscal" in parts:
            parts = parts[parts.index("RoFiscal") + 1 :]
    if "Generated" in parts:
        return True
    return len(parts) >= 2 and parts[0] == "Corpus" and parts[1] in ("CF", "CF.lean")


def module_source_path(module: str, lean_root: Path | None = None) -> Path:
    """Resolve a dotted Lean module name to its `.lean` file across legacy and Wave 5 directory layouts."""
    base = lean_root if lean_root is not None else LEAN
    direct = base / (module.replace(".", "/") + ".lean")
    if direct.is_file():
        return direct
    alias = MODULE_ALIASES.get(module)
    if alias is not None:
        candidate = base / (alias.replace(".", "/") + ".lean")
        if candidate.is_file():
            return candidate
    for prefix in GENERATED_CF_PREFIXES:
        if module == prefix or module.startswith(prefix + "."):
            suffix = module[len(prefix) :]
            for alt_prefix in GENERATED_CF_PREFIXES:
                candidate = base / ((alt_prefix + suffix).replace(".", "/") + ".lean")
                if candidate.is_file():
                    return candidate
            return direct
    parts = module.split(".")
    if len(parts) >= 3 and parts[0] == "RoFiscal":
        stem = parts[-1]
        stems = [stem, stem.removesuffix("_Gold") if stem.endswith("_Gold") else f"{stem}_Gold"]
        for candidate_stem in stems:
            tail = Path(*parts[2:-1], candidate_stem + ".lean")
            for area in MODULE_FALLBACK_AREAS:
                candidate = base / "RoFiscal" / area / tail
                if candidate.is_file():
                    return candidate
    return direct


def law_layer(lean_root: Path | None = None) -> dict:
    english = json.loads((ROOT / "app/data/fiscal_headings.en.json").read_text(encoding="utf-8"))
    headings = {}
    official = fiscal_code_official()
    snapshot = snapshot_date()
    for a in official["articles"]:
        headings[a["desig_num"]] = a.get("heading") or ""
    title_names = {t["label"]: t["name"] for t in official.get("titles", [])}

    titles, arts, refs = [], {}, []
    for path in sorted(generated_cf_dir(lean_root).glob("T*.lean"), key=lambda p: int(p.stem[1:])):
        src = path.read_text(encoding="utf-8")
        idx = int(IDX_RE.search(src).group(1))
        label = LABEL_RE.search(src).group(1)
        titles.append({"idx": idx, "label": label, "name": title_names[label], **english["titles"][label]})
        for m in ART_RE.finditer(src):
            desig = int(m.group(1))
            repealed_on = date(int(m.group(5)), int(m.group(6)), int(m.group(7))) if m.group(5) else None
            arts[desig] = {
                "desig": desig,
                "title": int(m.group(2)),
                "repealed": m.group(3) == "true" and (repealed_on is None or repealed_on <= snapshot),
                "sunset": int(m.group(9)) if m.group(9) else None,
            }
        for m in REF_RE.finditer(src):
            refs.append(
                {
                    "id": int(m.group(1)),
                    "src": int(m.group(2)),
                    "dst": int(m.group(4)),
                    "live": m.group(6) == ".live",
                    "always": m.group(7).strip() == ".always",
                }
            )

    order = sorted(arts)
    missing = [d for d in order if headings.get(d) and not english["headings"].get(str(d), "").strip()]
    if missing:
        raise ValueError(f"Missing English Fiscal Code headings in app/data/fiscal_headings.en.json for {missing}")
    index = {d: i for i, d in enumerate(order)}
    edges: dict[tuple[int, int], int] = {}
    flags = Counter()
    for r in refs:
        if r["src"] not in index or r["dst"] not in index or r["src"] == r["dst"]:
            continue
        s, d = arts[r["src"]], arts[r["dst"]]
        flag = 0
        if r["live"] and r["always"] and not s["repealed"]:
            if d["repealed"]:
                flag = 1  # cites an article that is no longer in force
            elif d["sunset"] == 2026:
                flag = 2  # cites a regime that expires on 2026-12-31
        key = (index[r["src"]], index[r["dst"]])
        edges[key] = max(edges.get(key, 0), flag)
        flags[flag] += 1

    return {
        "titles": titles,
        # Retain the source heading and append its English translation at the end of each row.
        "arts": [
            [
                d, arts[d]["title"], int(arts[d]["repealed"]), int(arts[d]["sunset"] == 2026),
                art_label(d), headings.get(d, ""), english["headings"][str(d)] if headings.get(d) else "",
            ]
            for d in order
        ],
        # flat [src, dst, flag, ...]; flag 0 = live reference, 1 = cites repealed text, 2 = breaks on 2027-01-01
        "refs": [v for (s, d), f in sorted(edges.items()) for v in (s, d, f)],
        "ref_occurrences": len(refs),
        "flag_occurrences": {"ok": flags[0], "repealed_target": flags[1], "sunset_2027": flags[2]},
        # What each position of the arrays above holds, for readers of /api/graph.
        "fields": {
            "arts": ["desig (article number * 100 + superscript)", "title idx", "repealed 0/1", "sunset 2026-12-31 0/1", "label", "heading", "heading_en"],
            "refs": ["source index into arts", "target index into arts", "flag"],
            "flags": ["ok", "repealed_target", "sunset_2027"],
        },
    }


def lean_files() -> list[Path]:
    """Every Lean source file of the project, as the audit scans them."""
    return sorted(p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts)


def strip_comments(src: str) -> str:
    """Blank out line comments (-- ...) and nested block comments (/- ... -/), keeping line numbers and strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append(src[i : i + 2])
                i += 2
            else:
                in_str = ch != '"'
                out.append(ch)
                i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        else:
            in_str = ch == '"'
            out.append(ch)
            i += 1
    return "".join(out)


def proof_layer(lean_root: Path | None = None) -> dict:
    base = lean_root if lean_root is not None else LEAN
    decls = []
    for path in sorted((base / "RoFiscal").rglob("*.lean")):
        if is_generated_corpus_path(path, base):
            continue
        raw = path.read_text(encoding="utf-8")
        module = ".".join(path.relative_to(base).with_suffix("").parts)
        src = strip_comments(raw)
        ns_stack: list[str] = []
        ns_events = [(m.start(), m.group(1), (m.group(2) or "").strip()) for m in re.finditer(r"^(namespace|end|section)\b[ \t]*([^\n]*)", src, re.M)]
        found = list(DECL_RE.finditer(src))
        ev = 0
        for i, m in enumerate(found):
            while ev < len(ns_events) and ns_events[ev][0] < m.start():
                kind, name = ns_events[ev][1], ns_events[ev][2]
                if kind == "namespace":
                    ns_stack.append(name)
                elif kind == "section":
                    ns_stack.append("§")
                elif ns_stack:
                    ns_stack.pop()
                ev += 1
            kind = {"lemma": "theorem", "abbrev": "def", "class": "structure"}.get(m.group(1), m.group(1))
            name = m.group(2) or ""
            if not name or kind == "instance":
                name = name or f"inst{i}"
            prefix = ".".join(p for p in ns_stack if p != "§")
            full = name[6:] if name.startswith("_root_.") else (f"{prefix}.{name}" if prefix else name)
            end = found[i + 1].start() if i + 1 < len(found) else len(src)
            decls.append({"name": full, "kind": kind, "module": module, "body": src[m.end() : end]})

    by_suffix: dict[str, list[int]] = {}
    for i, d in enumerate(decls):
        parts = d["name"].split(".")
        for k in range(len(parts)):
            by_suffix.setdefault(".".join(parts[k:]), []).append(i)

    edges = set()
    for i, d in enumerate(decls):
        ns = d["name"].rsplit(".", 1)[0]
        for tok in set(IDENT_RE.findall(d["body"])):
            cands = by_suffix.get(tok)
            if not cands:
                continue
            if len(cands) > 1:
                ns_prefix = ns + "."
                cands = [c for c in cands if decls[c]["name"].startswith(ns_prefix)] or [
                    c for c in cands if decls[c]["module"] == d["module"]
                ]
            if len(cands) == 1 and cands[0] != i:
                edges.add((i, cands[0]))

    modules = sorted({d["module"] for d in decls})
    mod_index = {m: k for k, m in enumerate(modules)}
    kind_counts = Counter(d["kind"] for d in decls)
    return {
        "modules": modules,
        # [full name, kind index into KINDS, module index]
        "decls": [[d["name"], KINDS.index(d["kind"]), mod_index[d["module"]]] for d in decls],
        "edges": [v for e in sorted(edges) for v in e],
        "kinds": KINDS,
        "counts": dict(kind_counts),
        # What each position of the arrays above holds, for readers of /api/graph.
        "fields": {
            "decls": ["full name", "kind index into kinds", "module index into modules"],
            "edges": ["index into decls of the declaration that uses", "index into decls of the declaration used"],
        },
    }


def check_languages(label: str, pair: dict | None) -> None:
    """Keep translated page content complete at its source, before it is published."""
    for language in ("ro", "en"):
        if not isinstance(pair, dict) or not isinstance(pair.get(language), str) or not pair[language].strip():
            raise ValueError(f"{label} needs a {language} translation")


def coverage(proof: dict) -> list[dict]:
    """Each area of app/data/coverage.json with its theorem and calculation counts, whether it was written twice and
    the two versions proved equivalent (an _Equiv module exists), and the publication date recorded for that area.

    Every Lean module and every catalog calculation belongs to exactly one area, so the areas' theorems and
    calculations add up to the whole proof graph and catalog. Raises ValueError when a module or catalog calculation
    belongs to no area or to two, or when an area matches no module.
    """
    from app.backend.rules.contract import NAMES

    areas = json.loads((ROOT / "app/data/coverage.json").read_text(encoding="utf-8"))["areas"]

    def _matches(module: str, spec: str) -> bool:
        if spec.endswith((".", "_")):
            return module.startswith(spec)
        return module == spec or module.startswith(spec + ".")

    owners = {m: [a["id"] for a in areas if any(_matches(m, s) for s in a["modules"])] for m in proof["modules"]}
    wrong = {m: ids for m, ids in owners.items() if len(ids) != 1}
    if wrong:
        raise ValueError(f"coverage.json: each Lean module needs exactly one area, these have {wrong}")

    decl_module = {d[0]: proof["modules"][d[2]] for d in proof["decls"]}
    unowned = {
        rule: decl
        for rule, decl in NAMES.items()
        if decl not in decl_module or len(owners.get(decl_module[decl], ())) != 1
    }
    if unowned:
        raise ValueError(f"coverage.json: each catalog calculation needs one owning area, these do not: {unowned}")

    area_rules: dict[str, list[str]] = {a["id"]: [] for a in areas}
    for rule, decl in NAMES.items():
        area_rules[owners[decl_module[decl]][0]].append(rule)

    theorem = proof["kinds"].index("theorem")
    out = []
    for area in areas:
        for field in ("label", "detail", "law"):
            check_languages(f"coverage.{area['id']}.{field}", area.get(field))
        modules = [i for i, m in enumerate(proof["modules"]) if owners[m] == [area["id"]]]
        if not modules:
            raise ValueError(f"coverage area {area['id']}: no Lean module starts with {area['modules']}")
        names = [proof["modules"][i] for i in modules]
        out.append(
            {
                **{k: area[k] for k in ("id", "label", "detail", "law", "modules")},
                "shared": area.get("shared", False),
                "calculations": len(area_rules[area["id"]]),
                "theorems": sum(1 for d in proof["decls"] if d[1] == theorem and d[2] in modules),
                "twice": any(m.endswith("_Equiv") for m in names),
                "added": date.fromisoformat(area["added"]).isoformat(),
            }
        )
    return out


def theorem_source(full_name: str, module: str, lean_root: Path | None = None) -> dict:
    """Include the whole finding theorem through its last indented step, excluding development notes."""
    path = module_source_path(module, lean_root)
    lines = path.read_text(encoding="utf-8").split("\n")
    short = full_name.split(".")[-1]
    start = next(i for i, l in enumerate(lines) if re.match(rf"^(?:private |protected )?(theorem|lemma) {re.escape(short)}\b", l))
    body = [lines[start].rstrip()]
    for line in strip_comments("\n".join(lines[start + 1:])).splitlines():
        if line and not line[0].isspace():
            break
        body.append(line.rstrip())
    rel_base = lean_root.parent if lean_root is not None else ROOT
    try:
        lean_file = str(path.relative_to(rel_base))
    except ValueError:
        lean_file = str(path)
    return {"lean_src": "\n".join(body).rstrip(), "lean_file": lean_file, "lean_line": start + 1}


def join_feed(items: list[dict], issues: list[dict], law: dict, proof: dict) -> list[dict]:
    """Each finding with its theorem's graph node and Lean source and its articles' graph nodes.

    Reject unknown citations and catalog entries that were withdrawn or corrected.
    """
    statuses = {issue["id"]: issue["status"] for issue in issues}
    decl_index = {d[0]: i for i, d in enumerate(proof["decls"])}
    art_index = {a[0]: i for i, a in enumerate(law["arts"])}
    joined = []
    for item in items:
        for entry in item["catalog"]:
            status = statuses.get(entry)
            if not status or status.startswith(("withdrawn", "corrected")):
                raise ValueError(f"{item['id']}: cannot cite {entry} ({status or 'unknown catalog id'})")
        if item["lean"] not in decl_index:
            raise ValueError(f"{item['id']}: theorem {item['lean']} not found in the Lean sources")
        if not all(a in art_index for a in item["arts"]):
            raise ValueError(f"{item['id']}: unknown article in {item['arts']}")
        node = decl_index[item["lean"]]
        joined.append(
            {
                **item,
                "lean_node": node,
                "art_nodes": [art_index[a] for a in item["arts"]],
                **theorem_source(item["lean"], proof["modules"][proof["decls"][node][2]]),
            }
        )
    return joined
