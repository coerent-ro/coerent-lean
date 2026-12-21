# ABOUTME: Generates deterministic TSV rename maps (kind, old, new) for Phase 3 naming waves from the Lean source tree.
# ABOUTME: Supports --wave 3b (modules and namespaces) and --wave 3c (types and constructors).
"""Run from the law repository root:

    python -m scripts.build_rename_map --wave 3b
    python -m scripts.build_rename_map --wave 3c
    python -m scripts.build_rename_map --wave 3c --out consolidation/maps/wave-3c-types.tsv
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import re
import sys
from pathlib import Path

from scripts import naming_lint

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MAPS_DIR = ROOT / "consolidation/maps"

TOP_NAMESPACE_RE = re.compile(r"^[ \t]*(?:(?:public|private)[ \t]+)?namespace[ \t]+(RoFiscal(?:\.[A-Za-z_][\w']*)*)", re.M)
MODEL_SUFFIX_RE = re.compile(r"_(?:Opus|Astra\d*|Neon|Carbon)(?=_|$)")

# Module-level glossary replacements (verified against data/glossary.tsv via naming_lint.rejected_forms).
MODULE_GLOSSARY_REPLACEMENTS: tuple[tuple[str, str], ...] = (
    ("CapGains", "CapitalGains"),
    ("VAT", "Vat"),
    ("Sme", "SmallEnterprise"),
    ("ANAF", "Anaf"),
    ("HG", "Hg"),
    ("Norme", "MethodologicalNorms"),
    ("Dtt", "Treaty"),
    ("CPF", "Cpf"),
)

# Explicit module stem overrides where removing a numbered layer requires a descriptive subject name.
MODULE_STEM_OVERRIDES: dict[str, str] = {
    "L1Findings": "StructuralFindings",
}

# Explicit namespace mappings where the legacy namespace does not share the Wave 5 module stem.
NAMESPACE_OVERRIDES: dict[str, str] = {
    "RoFiscal.L1": "RoFiscal.Resolve",
    "RoFiscal.L1.Census13": "RoFiscal.Resolve.Census13",
    "RoFiscal.L1.Findings": "RoFiscal.Findings.StructuralFindings",
    "RoFiscal.BatchA.Provenance": "RoFiscal.Corpus.BatchAProvenance",
    "RoFiscal.BatchB.Provenance": "RoFiscal.Corpus.BatchBProvenance",
    "RoFiscal.BatchC.Provenance": "RoFiscal.Corpus.BatchCProvenance",
    "RoFiscal.BatchD.Provenance": "RoFiscal.Corpus.BatchDProvenance",
    "RoFiscal.BlindD212Opus": "RoFiscal.CrossCheck.D212_SpecB",
    "RoFiscal.L2.CompanyPayout_Gold": "RoFiscal.Calculations.CompanyPayout",
    "RoFiscal.L2.D212_Gold": "RoFiscal.Calculations.AnnualReturn",
    "RoFiscal.L2.Payroll_Gold": "RoFiscal.Calculations.Payslip",
    "RoFiscal.L2.PfaOrMicro_Gold": "RoFiscal.Calculations.PfaOrMicro",
}

LEGACY_NAMESPACE_AREAS = frozenset({"L2", "L3", "Oracles"})


def clean_module_stem(stem: str) -> str:
    """Apply Wave 3.3b mechanical cleanup to a Lean module stem."""
    if stem in MODULE_STEM_OVERRIDES:
        return MODULE_STEM_OVERRIDES[stem]
    cleaned = stem
    if cleaned.endswith("_Gold"):
        cleaned = cleaned.removesuffix("_Gold")
    cleaned = MODEL_SUFFIX_RE.sub("", cleaned)
    if naming_lint.time_scoped(cleaned):
        cleaned = naming_lint.YEAR.sub("", cleaned)
    for old_tok, new_tok in MODULE_GLOSSARY_REPLACEMENTS:
        cleaned = re.sub(rf"(?<![A-Za-z]){re.escape(old_tok)}(?![a-z])", new_tok, cleaned)
    cleaned = re.sub(r"__+", "_", cleaned).strip("_")
    return cleaned


def discover_modules(lean_root: Path = LEAN) -> dict[str, Path]:
    """Return `{RoFiscal.* module: path}` for all modules under `lean/RoFiscal/`."""
    modules: dict[str, Path] = {}
    for path in sorted((lean_root / "RoFiscal").rglob("*.lean")):
        rel = path.relative_to(lean_root).with_suffix("")
        modules[".".join(rel.parts)] = path
    return modules


def discover_top_namespaces(modules: dict[str, Path]) -> list[str]:
    """Return sorted unique top-level `RoFiscal.*` namespaces declared in module sources."""
    seen: set[str] = set()
    for path in modules.values():
        source = naming_lint.COMMENT.sub("", path.read_text(encoding="utf-8"))
        for match in TOP_NAMESPACE_RE.finditer(source):
            seen.add(match.group(1))
    return sorted(seen)


def build_wave_3b(lean_root: Path = LEAN) -> list[tuple[str, str, str]]:
    """Build `(kind, old, new)` rows for Wave 3.3b (modules and namespaces only)."""
    modules = discover_modules(lean_root)
    chosen, rejected = naming_lint.glossary()

    module_map: dict[str, str] = {}
    stem_to_module: dict[str, list[str]] = {}
    for mod in sorted(modules):
        parts = mod.split(".")
        stem = parts[-1]
        stem_to_module.setdefault(stem, []).append(mod)
        new_stem = clean_module_stem(stem)
        if new_stem != stem:
            held = naming_lint.rejected_forms(new_stem, chosen, rejected)
            if held:
                raise ValueError(f"Cleaned stem {new_stem!r} for {mod} still has glossary findings: {held}")
            module_map[mod] = ".".join([*parts[:-1], new_stem])

    rows: list[tuple[str, str, str]] = []
    for old_mod, new_mod in sorted(module_map.items()):
        rows.append(("module", old_mod, new_mod))

    namespace_map: dict[str, str] = {}
    for ns in discover_top_namespaces(modules):
        if ns in NAMESPACE_OVERRIDES:
            target = NAMESPACE_OVERRIDES[ns]
        else:
            parts = ns.split(".")
            if len(parts) == 3 and parts[0] == "RoFiscal" and parts[1] in LEGACY_NAMESPACE_AREAS:
                old_stem = parts[2]
                owners = stem_to_module.get(old_stem, [])
                if len(owners) != 1:
                    raise ValueError(f"Expected unique module for namespace {ns}, found {owners}")
                owner = owners[0]
                target = module_map.get(owner, owner)
            elif ns in module_map:
                target = module_map[ns]
            else:
                continue
        if target != ns:
            held = naming_lint.rejected_forms(target, chosen, rejected)
            if held:
                raise ValueError(f"Target namespace {target!r} for {ns} still has glossary findings: {held}")
            namespace_map[ns] = target

    # Guard against collapsing two distinct namespaces onto the same target.
    reverse_ns: dict[str, list[str]] = {}
    for old_ns, new_ns in namespace_map.items():
        reverse_ns.setdefault(new_ns, []).append(old_ns)
    collisions = {new_ns: olds for new_ns, olds in reverse_ns.items() if len(olds) > 1}
    if collisions:
        raise ValueError(f"Namespace target collisions: {collisions}")

    for old_ns, new_ns in sorted(namespace_map.items()):
        rows.append(("namespace", old_ns, new_ns))

    return rows


# Domain-meaningful overrides for Wave 3.3c where mechanical suffix/year cleanup would collide or read awkwardly.
TYPE_OVERRIDES: dict[str, str] = {
    "RoFiscal.Articles.Art499.Art499BonificatieOutcome": "Art499BonusDisposition",
    "RoFiscal.Articles.Art133.Art133SecLoss2022_2024Result": "Art133SecLossResult",
    "RoFiscal.Articles.Art28_29.Art28TaxpayerFyRegime2026": "Art28TaxpayerFiscalYearRegime",
    "RoFiscal.Articles.CitIntlPillar2.Fy2026AcceleratedWindow": "FiscalYearAcceleratedWindow",
    "RoFiscal.Articles.TitleIX_Exemptions.Regularization2026Result": "RegularizationResult",
    "RoFiscal.Examples.Anaf.OptionalCass2026Amounts": "OptionalCassAmounts",
    "RoFiscal.Procedure.CpfBridge.PrescriptionState": "PrescriptionWindow",
    "RoFiscal.Articles.Art76.Art76SubCapState": "Art76SubCapUsage",
    "RoFiscal.Articles.LocalProperty.Assessment": "PropertyTaxResult",
    "RoFiscal.Articles.Art13_19.Art19FiscalResultOutput": "Art19FiscalResult",
    "RoFiscal.Articles.CitResidual.ForeignPeState": "ForeignPermanentEstablishmentFacts",
    "RoFiscal.Articles.Art460.Art460SubmittedReport": "Art460ValuationSubmission",
    "RoFiscal.Examples.Hg111Examples.MemberState": "MemberCountry",
    "RoFiscal.OtherActs.TreatyCrossBorder.CoordMemberState": "CoordMemberCountry",
    "RoFiscal.Articles.Art442.OralNicotineSubstrateInput": "OralNicotineSubstrateFacts",
    "RoFiscal.Articles.TitleIX_X.FloorAreaInput": "FloorAreaFacts",
    "RoFiscal.Articles.Art457.Art457AreaInput": "Art457AreaFacts",
    "RoFiscal.Articles.Art457.Art457FabricInput": "Art457FabricFacts",
    "RoFiscal.Articles.Art499.Art499EarlySettlementInput": "Art499EarlySettlementFacts",
    "RoFiscal.Articles.CitIntlPillar2.GroupImcaFloorInput": "GroupImcaFloorFacts",
    "RoFiscal.Calculations.AnnualReturn.D212GoldInput": "AnnualReturnFacts",
    "RoFiscal.Calculations.AnnualReturn.GoldMinWageSchedule": "D212MinimumWageSchedule",
}

CONSTRUCTOR_OVERRIDES: dict[str, str] = {
    "RoFiscal.Calculations.Payslip.WorkingConditions.deosebite": "particularConditions",
    "RoFiscal.Calculations.Payslip.WorkingConditions.speciale": "specialConditions",
}


def _blank_comments(match: re.Match[str]) -> str:
    return re.sub(r"[^\n]", " ", match.group(0))


def _load_ilean_definitions(lean_root: Path = LEAN) -> tuple[dict[tuple[str, int], list[tuple[int, str]]], dict[str, set[str]]]:
    """Read compiled `.ilean` files to map `(rel_path, 1-based line)` to qualified user names and list all leaves per namespace."""
    build_lib = lean_root / ".lake/build/lib/lean/RoFiscal"
    ilean_files = sorted(build_lib.rglob("*.ilean"))
    if not ilean_files:
        raise ValueError(f"No compiled .ilean files under {build_lib}; run (cd lean && lake build RoFiscal rofiscal) first")
    defs_by_file_line: dict[tuple[str, int], list[tuple[int, str]]] = defaultdict(list)
    all_decls_by_ns: dict[str, set[str]] = defaultdict(set)
    for path in ilean_files:
        data = json.loads(path.read_text(encoding="utf-8"))
        rel = data["module"].replace(".", "/") + ".lean"
        for key, value in data.get("references", {}).items():
            defn = value.get("definition")
            if defn is None:
                continue
            ident = json.loads(key)
            if "c" not in ident:
                continue
            qname = ident["c"]["n"]
            uname = qname.split(".0.", 1)[1] if qname.startswith("_private.") and ".0." in qname else qname
            defs_by_file_line[(rel, defn[0] + 1)].append((defn[1], uname))
            ns, _, leaf = uname.rpartition(".")
            all_decls_by_ns[ns].add(leaf)
    return defs_by_file_line, all_decls_by_ns


def _has_process_gold(leaf: str, stem: str) -> bool:
    return bool(
        naming_lint.GOLD.search(leaf)
        and (
            naming_lint.GOLD_PROCESS.search(leaf)
            or (not naming_lint.GOLD_SUBJECT_STEM.search(stem) and not naming_lint.DOMAIN_GOLD.search(leaf))
        )
    )


def _replace_superscript(name: str) -> str:
    cleaned = re.sub(r"_sup(\d+)_(?=[A-Z])", r"s\1", name)
    return re.sub(r"_sup(\d+)", r"s\1", cleaned)


def apply_glossary_leaf(name: str, chosen: dict, rejected: dict) -> str:
    """Replace rejected glossary forms in a single leaf identifier using longest-matching spans and deduplicating bilingual repeats."""
    cur = name
    for _ in range(5):
        matches = list(naming_lint.SEGMENT.finditer(cur))
        parts = [m.group(0) for m in matches]
        if not parts:
            return cur
        lowered = [p.lower() for p in parts]
        cased = [p[:1].upper() + p[1:] if p.islower() else p for p in parts]

        def at(entry: naming_lint.GlossaryForm, i: int) -> bool:
            window = cased[i : i + len(entry.key)] if entry.exact else lowered[i : i + len(entry.key)]
            return tuple(window) == entry.key

        covered: set[int] = set()
        for i, part in enumerate(lowered):
            for entry in chosen.get(part, ()):
                if at(entry, i):
                    covered.update(range(i, i + len(entry.key)))

        cands: list[tuple[int, int, naming_lint.GlossaryForm]] = []
        for i, part in enumerate(lowered):
            for entry in rejected.get(part, ()):
                j = i + len(entry.key)
                span = set(range(i, j))
                if at(entry, i) and (entry.exact or not span & covered):
                    cands.append((i, j, entry))
        if not cands:
            return cur

        cands.sort(key=lambda item: (-(item[1] - item[0]), not item[2].exact, item[0]))
        chosen_spans: list[tuple[int, int, naming_lint.GlossaryForm]] = []
        used: set[int] = set()
        for i, j, entry in cands:
            if not (set(range(i, j)) & used):
                chosen_spans.append((i, j, entry))
                used.update(range(i, j))
        chosen_spans.sort(key=lambda item: item[0])

        is_snake = "_" in cur and cur == cur.lower()
        out: list[str] = []
        pos = 0
        for i, j, entry in chosen_spans:
            start_char = matches[i].start()
            end_char = matches[j - 1].end()
            prefix = cur[pos:start_char]
            rep_segs = naming_lint.segments(entry.use)

            prev_text = "".join(out) + prefix
            if prev_text and not prev_text.endswith("_"):
                prev_low = [s.lower() for s in naming_lint.segments(prev_text)]
                rep_low = [s.lower() for s in rep_segs]
                overlap = 0
                for k in range(min(len(prev_low), len(rep_low)), 0, -1):
                    if prev_low[-k:] == rep_low[:k] and not any(s.isdigit() for s in rep_low[:k]):
                        overlap = k
                        break
                if overlap:
                    rep_segs = rep_segs[overlap:]

            suffix_text = cur[end_char:]
            if rep_segs and suffix_text and not suffix_text.startswith("_"):
                next_m = naming_lint.SEGMENT.match(suffix_text)
                if next_m and not next_m.group(0).isdigit():
                    if rep_segs[-1].lower() + "s" == next_m.group(0).lower():
                        rep_segs = rep_segs[:-1]

            out.append(prefix)
            if rep_segs:
                if is_snake:
                    rep = "_".join(s.lower() for s in rep_segs)
                else:
                    rep = "".join(rep_segs)
                    if parts[i][0].islower() and (not prev_text or prev_text.endswith("_")):
                        rep = rep[:1].lower() + rep[1:]
                out.append(rep)
            pos = end_char
        out.append(cur[pos:])
        nxt = "".join(out)
        if nxt == cur:
            break
        cur = nxt
    return cur


def clean_type_leaf(qname: str, kind: str, leaf: str, stem: str, chosen: dict, rejected: dict) -> str:
    """Compute the Wave 3.3c target leaf name for a Lean structure or inductive declaration."""
    if qname in TYPE_OVERRIDES:
        return TYPE_OVERRIDES[qname]
    cur = leaf
    if _has_process_gold(cur, stem):
        cur = re.sub(r"(?i)gold", "", cur)
        cur = re.sub(r"__+", "_", cur).strip("_")
    if naming_lint.SUPERSCRIPT.search(cur):
        cur = _replace_superscript(cur)
    if naming_lint.time_scoped(cur):
        cur = naming_lint.YEAR.sub("", cur)
        cur = re.sub(r"__+", "_", cur).strip("_")
    match = naming_lint.RETIRED_TYPE_SUFFIX.search(cur)
    if match:
        suf = match.group(1)
        base = cur[: -len(suf)]
        if kind == "structure":
            if suf in ("Input", "Inputs"):
                new_suf = "Facts"
            elif suf in ("Output", "Outcome", "Decision", "Assessment", "Report"):
                new_suf = "Result"
            elif suf == "Type":
                new_suf = "Kind"
            elif suf == "State":
                new_suf = "Status"
            else:
                new_suf = suf
        else:
            if suf in ("Outcome", "Decision", "Assessment", "Report", "State"):
                new_suf = "Status"
            elif suf in ("Type", "Output"):
                new_suf = "Kind"
            elif suf in ("Input", "Inputs"):
                new_suf = "Facts"
            else:
                new_suf = suf
        cur = base if base.endswith(new_suf) else (base + new_suf)
    if naming_lint.rejected_forms(cur, chosen, rejected):
        cur = apply_glossary_leaf(cur, chosen, rejected)
    return cur


def clean_constructor_leaf(cqname: str, leaf: str, chosen: dict, rejected: dict) -> str:
    """Compute the Wave 3.3c target leaf name for an inductive constructor."""
    if cqname in CONSTRUCTOR_OVERRIDES:
        return CONSTRUCTOR_OVERRIDES[cqname]
    cur = leaf
    if naming_lint.SUPERSCRIPT.search(cur):
        cur = _replace_superscript(cur)
    if naming_lint.rejected_forms(cur, chosen, rejected):
        cur = apply_glossary_leaf(cur, chosen, rejected)
    return cur


def build_wave_3c(lean_root: Path = LEAN) -> list[tuple[str, str, str]]:
    """Build `(kind, old, new)` rows for Wave 3.3c (types and constructors only)."""
    defs_by_file_line, all_decls_by_ns = _load_ilean_definitions(lean_root)
    chosen, rejected = naming_lint.glossary()

    type_rows: list[tuple[str, str, str]] = []
    ctor_rows: list[tuple[str, str, str]] = []
    type_new_map: dict[tuple[str, str], str] = {}
    ctor_new_map: dict[tuple[str, str], str] = {}

    for path in sorted((lean_root / "RoFiscal").rglob("*.lean")):
        rel = path.relative_to(lean_root).as_posix()
        source = naming_lint.COMMENT.sub(_blank_comments, path.read_text(encoding="utf-8"))
        stem = path.stem

        for m in naming_lint.DECLARATION.finditer(source):
            kind, decl_name = m.groups()
            if kind not in ("structure", "inductive"):
                continue
            leaf = decl_name.rsplit(".", 1)[-1]
            line_no = source.count("\n", 0, m.start(2)) + 1
            cands = [
                u for _, u in defs_by_file_line.get((rel, line_no), ()) if u.endswith("." + decl_name) or u == decl_name
            ]
            if not cands:
                raise ValueError(f"Could not resolve compiled name for {kind} {decl_name} at {rel}:{line_no}")
            qname = cands[0]
            ns = qname.rpartition(".")[0]

            new_leaf = clean_type_leaf(qname, kind, leaf, stem, chosen, rejected)
            if new_leaf != leaf:
                if naming_lint.RETIRED_TYPE_SUFFIX.search(new_leaf):
                    raise ValueError(f"Target type {new_leaf!r} for {qname} still has retired suffix")
                if _has_process_gold(new_leaf, stem):
                    raise ValueError(f"Target type {new_leaf!r} for {qname} still has process Gold")
                if naming_lint.time_scoped(new_leaf):
                    raise ValueError(f"Target type {new_leaf!r} for {qname} still has year")
                if naming_lint.SUPERSCRIPT.search(new_leaf):
                    raise ValueError(f"Target type {new_leaf!r} for {qname} still has superscript")
                held = naming_lint.rejected_forms(new_leaf, chosen, rejected)
                if held:
                    raise ValueError(f"Target type {new_leaf!r} for {qname} still has glossary findings: {held}")
                type_rows.append(("type", qname, new_leaf))
                type_new_map[(ns, leaf)] = new_leaf

            if kind == "inductive":
                next_m = naming_lint.DECLARATION.search(source, m.end())
                stop = next_m.start() if next_m else len(source)
                top_level = naming_lint.NEXT_TOP_LEVEL_LINE.search(source, m.end(), stop)
                region = source[m.end() : (top_level.start() if top_level else stop)]
                for cm in naming_lint.CONSTRUCTOR.finditer(region):
                    cname = cm.group(1)
                    c_line = source.count("\n", 0, m.end() + cm.start(1)) + 1
                    ccands = [
                        u
                        for _, u in defs_by_file_line.get((rel, c_line), ())
                        if u == f"{qname}.{cname}" or u.endswith("." + cname)
                    ]
                    if not ccands:
                        raise ValueError(f"Could not resolve compiled name for constructor {qname}.{cname} at {rel}:{c_line}")
                    cqname = ccands[0]
                    cleaf = cqname.rsplit(".", 1)[-1]
                    new_cleaf = clean_constructor_leaf(cqname, cleaf, chosen, rejected)
                    if new_cleaf != cleaf:
                        held = naming_lint.rejected_forms(new_cleaf, chosen, rejected)
                        if held:
                            raise ValueError(f"Target constructor {new_cleaf!r} for {cqname} still has glossary findings: {held}")
                        if naming_lint.SUPERSCRIPT.search(new_cleaf):
                            raise ValueError(f"Target constructor {new_cleaf!r} for {cqname} still has superscript")
                        ctor_rows.append(("constructor", cqname, new_cleaf))
                        ctor_new_map[(qname, cleaf)] = new_cleaf

    # Guard against same-namespace collisions among types and existing declarations.
    collisions: list[str] = []
    for ns, leaves in sorted(all_decls_by_ns.items()):
        by_target: dict[str, list[str]] = defaultdict(list)
        for leaf in leaves:
            by_target[type_new_map.get((ns, leaf), leaf)].append(leaf)
        for target, origs in sorted(by_target.items()):
            if len(origs) > 1:
                collisions.append(f"type collision in {ns}: {sorted(origs)} -> {target}")

    for qname in sorted({q for q, _ in ctor_new_map}):
        by_target = defaultdict(list)
        for leaf in all_decls_by_ns.get(qname, set()):
            by_target[ctor_new_map.get((qname, leaf), leaf)].append(leaf)
        for target, origs in sorted(by_target.items()):
            if len(origs) > 1:
                collisions.append(f"constructor collision in {qname}: {sorted(origs)} -> {target}")

    if collisions:
        raise ValueError("Wave 3.3c collisions detected:\n" + "\n".join(collisions))

    type_rows.sort(key=lambda row: row[1])
    ctor_rows.sort(key=lambda row: row[1])
    return type_rows + ctor_rows


WAVES = {
    "3b": ("wave-3b-modules.tsv", build_wave_3b),
    "3c": ("wave-3c-types.tsv", build_wave_3c),
}


def format_tsv(rows: list[tuple[str, str, str]]) -> str:
    lines = ["kind\told\tnew"]
    lines.extend(f"{kind}\t{old}\t{new}" for kind, old, new in rows)
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--wave", required=True, choices=sorted(WAVES))
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    default_name, builder = WAVES[args.wave]
    out_path = args.out if args.out is not None else (MAPS_DIR / default_name)
    rows = builder()
    content = format_tsv(rows)

    if args.check:
        if not out_path.is_file() or out_path.read_text(encoding="utf-8") != content:
            print(f"DRIFT: regenerate {out_path} with python -m scripts.build_rename_map --wave {args.wave}", file=sys.stderr)
            return 1
        print(f"OK: {out_path} ({len(rows)} rows)")
        return 0

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(content, encoding="utf-8")
    counts = Counter(kind for kind, _, _ in rows)
    summary = ", ".join(f"{counts[k]} {k}" for k in sorted(counts))
    print(f"Wrote {out_path.relative_to(ROOT)}: {len(rows)} rows ({summary})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
