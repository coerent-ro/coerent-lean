# ABOUTME: Generates deterministic TSV rename maps (kind, old, new) for Phase 3 naming waves from the Lean source tree.
# ABOUTME: Supports --wave 3b (modules/namespaces), 3c (types/constructors), 3d (functions), 3e (fields/binders), and 3f (theorems).
"""Run from the law repository root:

    python -m scripts.build_rename_map --wave 3b
    python -m scripts.build_rename_map --wave 3c
    python -m scripts.build_rename_map --wave 3d
    python -m scripts.build_rename_map --wave 3e
    python -m scripts.build_rename_map --wave 3f
    python -m scripts.build_rename_map --wave 3f --out consolidation/maps/wave-3f-theorems.tsv
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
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
    """Read compiled `.ilean` files for existing Lean modules to map `(rel_path, 1-based line)` to qualified user names and list all leaves per namespace."""
    build_lib = lean_root / ".lake/build/lib/lean/RoFiscal"
    ilean_files = sorted(build_lib.rglob("*.ilean"))
    if not ilean_files:
        raise ValueError(f"No compiled .ilean files under {build_lib}; run (cd lean && lake build RoFiscal rofiscal) first")
    defs_by_file_line: dict[tuple[str, int], list[tuple[int, str]]] = defaultdict(list)
    all_decls_by_ns: dict[str, set[str]] = defaultdict(set)
    for path in ilean_files:
        data = json.loads(path.read_text(encoding="utf-8"))
        rel = data["module"].replace(".", "/") + ".lean"
        if not (lean_root / rel).is_file():
            continue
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


# Parameter schedules generated atomically by build_parameters.py alongside their _wellFormed theorems and Schedule.name string literals.
SKIP_GENERATED_PARAMETERS: frozenset[str] = frozenset({
    "RoFiscal.Parameters.Companies.microenterpriseRevenueCeiling",
    "RoFiscal.Parameters.Companies.microenterpriseExitRevenueCeiling",
    "RoFiscal.Parameters.Companies.microenterpriseHigherTaxRate",
    "RoFiscal.Parameters.Companies.microenterpriseLowerRateRevenueLimit",
    "RoFiscal.Parameters.Income.healthContributionCeilingInMinimumWages",
})

# Domain-meaningful overrides for Wave 3.3d functions where mechanical cleanup would collide, lose legal detail, or read awkwardly.
FUNCTION_OVERRIDES: dict[str, str] = {
    # declaration-gold overrides
    "RoFiscal.Calculations.AnnualReturn.evalD212Gold": "evalAnnualReturn",
    "RoFiscal.Calculations.AnnualReturn.evalD212GoldAtJanuaryWage": "evalAnnualReturnAtJanuaryWage",
    "RoFiscal.Calculations.AnnualReturn.evalD212GoldFiling": "evalAnnualReturnFiling",
    "RoFiscal.Calculations.AnnualReturn.computeGoldCasBase": "computeD212CasBase",
    "RoFiscal.Calculations.AnnualReturn.evalGoldCore": "evalD212Core",
    "RoFiscal.Calculations.AnnualReturn.goldCasRate": "d212CasRate",
    "RoFiscal.Calculations.AnnualReturn.goldCassRate": "d212CassRate",
    "RoFiscal.Calculations.AnnualReturn.goldIncomeTaxRate": "evalD212IncomeTaxRate",
    "RoFiscal.Calculations.AnnualReturn.goldLossCapRate": "d212LossCapRate",
    "RoFiscal.Calculations.AnnualReturn.goldMw4050": "d212MinimumWage4050",
    "RoFiscal.Articles.TitleIX_Exemptions.mkGoldGrant": "mkCouncilGrant",
    "RoFiscal.Examples.Anaf.ex2GoldInput": "ex2D212Facts",
    "RoFiscal.Examples.Anaf.ex3GoldInput": "ex3D212Facts",
    # glossary-term overrides (prevent doubled segments, cross-module collisions, or awkward wording)
    "RoFiscal.Core.calendarFY": "mkCalendarFiscalYear",
    "RoFiscal.Core.modifiedFY": "mkModifiedFiscalYear",
    "RoFiscal.Articles.Art84.scopeIdArt84AgriculturalLeaseUseArenda": "scopeIdArt84UseAgriculturalLease",
    "RoFiscal.Articles.Art496_503.fyYearMonth": "fiscalYearMonth",
    "RoFiscal.Articles.Art499.fyYearMonth": "fiscalYearMonth",
    "RoFiscal.Articles.Art135_150_Cas.jan1MinWageBani": "evalJan1MinimumWageBani",
    "RoFiscal.Corpus.BatchDProvenance.disabilityOptionBMinMwPct": "disabilityOptionBLowerMinimumWagePct",
    # Namespace / catalog collision and precision overrides
    "RoFiscal.Articles.TitleIIs1_Xs1.icasCumulativeTax": "evalIcasCumulativeTaxExactBani",
    "RoFiscal.Articles.TitleIIs1_Xs1.askBankTurnoverTax": "evalBankTurnoverTaxQuote",
    "RoFiscal.Articles.TitleIIs1_Xs1.askIcasTurnoverTax": "evalIcasTurnoverTaxQuote",
    "RoFiscal.Articles.TitleIIs1_Xs1.askBuildingSpecialTax": "evalBuildingSpecialTaxQuote",
    "RoFiscal.Articles.TitleIIs1_Xs1.askCarSpecialTax": "evalCarSpecialTaxQuote",
    "RoFiscal.Articles.PitSscResidual.evalArt68_sup3_Accommodation": "evalArt68s3ShortTermAccommodation",
    "RoFiscal.Articles.TitleII_III.profitTaxRate": "evalArt17StandardProfitTaxRate",
    "RoFiscal.Articles.TitleII_III.microRate2026": "evalMicroRate",
    "RoFiscal.Examples.Anaf.microEligible2025": "isAnafMicroEligible",
    "RoFiscal.Examples.Anaf.microRate2025": "evalAnafMicroRate",
    "RoFiscal.Examples.Anaf.microTax2025QuarterlyScheduleAux": "anafMicroTaxQuarterlyScheduleAux",
    "RoFiscal.Examples.Anaf.microTax2025QuarterlyScheduleRat": "evalAnafMicroTaxQuarterlyScheduleRat",
    "RoFiscal.Examples.Anaf.microTax2025Rat": "evalAnafMicroTaxRat",
    "RoFiscal.Examples.Anaf.optionalCass2026": "evalAnafOptionalCass",
    "RoFiscal.Examples.Anaf.bonificatie3PctEligibleOn": "isAnafBonus3PctEligibleOn",
    # Article notation and public-id verb overrides
    "RoFiscal.Articles.Art412_419.evalArt414_7OriginRefund": "evalArt414Para7OriginRefund",
    "RoFiscal.Articles.Art219_220s8.evalArt220_6_7RetroactiveCamAndRectifyingD112": "evalArt220s6And220s7RetroactiveCamAndRectifyingD112",
    "RoFiscal.Articles.Art135_150_Cas.evalArt139_1_147_1ForeignBoardCasAndD212": "evalArt139s1And147s1ForeignBoardCasAndD212",
    "RoFiscal.Articles.Art20_31.evalArt20_20s1RdIncentivesAndTaxCredit": "evalArt20And20s1RdIncentivesAndTaxCredit",
    "RoFiscal.Articles.Art58_72s1.evalArt67_67s1IndependentDefAndSource": "evalArt67And67s1IndependentDefAndSource",
    "RoFiscal.Articles.Art58_72s1.evalArt70_72s1IntellectualProperty": "evalArt70To72s1IntellectualProperty",
    "RoFiscal.Articles.Art489_495s2.evalArt489_1And489_2LocalReliefAnd2026AdoptionTransferSuspension": "evalArt489s1And489s2LocalReliefAndAdoptionTransferSuspension",
    "RoFiscal.Articles.TitleIX_Exemptions.art495_1_2016FirstPaymentProrog": "evalArt495s1FirstPaymentProrog",
    "RoFiscal.Articles.TitleIX_Exemptions.evalDeFactoPossessorHP94": "evalIccjHp94DeFactoPossessor",
    "RoFiscal.Articles.TitleIX_Exemptions.evalInformationOffence494_12": "evalArt494Para12InformationOffence",
    "RoFiscal.Articles.TitleIX_Exemptions.mayRecordAndSanction493": "canArt493RecordAndSanction",
    "RoFiscal.Articles.TitleIX_X.vehicleDisabilityMult469": "evalArt469VehicleDisabilityMult",
    "RoFiscal.Articles.VatResidual.d390Assuming25": "evalArt325D390DeadlineDefault",
    "RoFiscal.Articles.VatResidual.basketVat291": "evalArt291BasketVat",
    "RoFiscal.Articles.VatResidual.cashAccountingExit282": "evalArt282CashAccountingExit",
    "RoFiscal.Articles.VatResidual.cashTrancheApplies282": "isArt282CashTrancheApplicable",
    "RoFiscal.Articles.VatResidual.classifyTreatment268": "evalArt268Treatment",
    "RoFiscal.Articles.VatResidual.classifyVoucher274_1": "evalArt274s1VoucherKind",
    "RoFiscal.Articles.VatResidual.computeAdjustment304": "evalArt304Adjustment",
    "RoFiscal.Articles.VatResidual.computeProRata300": "evalArt300ProRata",
    "RoFiscal.Articles.VatResidual.crossesSmeCeiling310": "isArt310SmallEnterpriseCeilingCrossed",
    "RoFiscal.Articles.VatResidual.deductibleInput300": "evalArt300DeductibleInput",
    "RoFiscal.Articles.VatResidual.euCeilingBreachDue310_1": "evalArt310s1EuCeilingBreachDue",
    "RoFiscal.Articles.VatResidual.exCodeAssignDue310_1": "evalArt310s1ExCodeAssignDue",
    "RoFiscal.Articles.VatResidual.excludedGift270": "isArt270ExcludedGift",
    "RoFiscal.Articles.VatResidual.fiscalRecordApplies316": "isArt316FiscalRecordApplicable",
    "RoFiscal.Articles.VatResidual.importRefund273_4": "isArt273Para4ImportRefund",
    "RoFiscal.Articles.VatResidual.meetsHgRefundThresholds302": "hasArt302HgRefundThresholdsMet",
    "RoFiscal.Articles.VatResidual.payerForImport309": "evalArt309PayerForImport",
    "RoFiscal.Articles.VatResidual.platformIsSupplier270": "isArt270PlatformSupplier",
    "RoFiscal.Articles.VatResidual.quarterlyReportDue310_1": "evalArt310s1QuarterlyReportDue",
    "RoFiscal.Articles.VatResidual.redeemVoucher274_1": "evalArt274s1RedeemVoucher",
    "RoFiscal.Articles.VatResidual.retailNetExcludingSgr315_5": "evalArt315s5RetailNetExcludingSgr",
    "RoFiscal.Articles.VatResidual.summaryInvoiceValid319_17": "isArt319Para17SummaryInvoiceValid",
    "RoFiscal.Articles.VatResidual.thirdPartyBillingAllowed319_19": "isArt319Para19ThirdPartyBillingAllowed",
    "RoFiscal.Articles.VatResidual.transferVoucher274_1": "evalArt274s1TransferVoucher",
    "RoFiscal.Articles.VatResidual.voluntaryCessationExDay310_1": "evalArt310s1VoluntaryCessationExDay",
    "RoFiscal.Articles.VatResidual.voucherChargeDay274_1": "evalArt274s1VoucherChargeDay",
    "RoFiscal.Articles.VatResidual.canDeregisterToSme310_7": "canArt310Para7DeregisterToSmallEnterprise",
    "RoFiscal.Articles.TitleVII.evalCrossBorderSme310_2": "evalArt310s2CrossBorderSmallEnterprise",
    "RoFiscal.Articles.TitleVIII.eligibleForCommercialDieselRefundArt342_9": "isArt342Para9CommercialDieselRefundEligible",
    "RoFiscal.Articles.TitleVIII.exceedsCigaretteForestallingCap": "isCigaretteForestallingCapExceeded",
    "RoFiscal.Articles.TitleVIII.mayDispatchArt345": "evalArt345MayDispatch",
    "RoFiscal.Articles.TitleVIII.triggersAuthSuspensionArt433": "isArt433AuthSuspensionTriggered",
    "RoFiscal.Articles.CitResidual.triggersImcaRecapture": "isImcaRecaptureTriggered",
    "RoFiscal.Articles.PitSscResidual.mustFileD212": "isD212FilingRequired",
    "RoFiscal.Articles.TitleII_III.meetsEmployeeCondition": "hasEmployeeConditionMet",
    "RoFiscal.Articles.TitleVI.AssociationLegs.meets2Years": "hasTwoYearHoldingMet",
    "RoFiscal.Articles.TitleVI.HoldingLeg.meetsYears": "hasHoldingYearsMet",
    "RoFiscal.Procedure.Cpf_Full.respectsNonReformatioInPeius": "isNonReformatioInPeiusRespected",
    "RoFiscal.Articles.VatSpecial.FarmerBuyerRecovery.isDeductibleArt315_1_17": "isArt315s1Para17Deductible",
    "RoFiscal.Calculations.AnnualReturn.isCasExemptArt150_1": "isArt150Para1CasExempt",
    "RoFiscal.Procedure.Cpf_Full.art121_1SelectionAllowedVerdict": "evalArt121s1SelectionAllowedVerdict",
    "RoFiscal.Procedure.Cpf_Full.art278_5SuspensionLapsedVerdict": "evalArt278Para5SuspensionLapsedVerdict",
    "RoFiscal.Procedure.Cpf_Full.assetExemptFromSeizureArt238_7": "isArt238Para7AssetExemptFromSeizure",
    "RoFiscal.Procedure.Cpf_Full.canRequestProvisionalDecisionArt133_1_1": "canArt133Para1s1RequestProvisionalDecision",
    "RoFiscal.Procedure.Cpf_Full.docCheckDecisionNotNullArt149_4": "isArt149Para4DocCheckDecisionNotNull",
    "RoFiscal.Procedure.Cpf_Full.inspectionPreservesArt111_2_b_Suspension": "isArt111Para2LitBSuspensionPreservedByInspection",
    "RoFiscal.Procedure.ProcSanctions.evalAmefEarlyPaymentArt12_3": "evalArt12Para3AmefEarlyPayment",
    "RoFiscal.Procedure.ProcSanctions.evalDac3IndividualRuling291_sup1": "evalArt291s1Dac3IndividualRuling",
    "RoFiscal.Procedure.ProcSanctions.evalDac6Window291_sup4": "evalArt291s4Dac6Window",
    "RoFiscal.Procedure.ProcSanctions.evalDividendRefundArt170_sup1": "evalArt170s1DividendRefund",
    "RoFiscal.Procedure.ProcSanctions.evalTillArt4_sup2": "evalArt4s2Till",
    "RoFiscal.Procedure.ProcSanctions.aggregateCpfFinesArt339": "evalArt339AggregateCpfFines",
    "RoFiscal.Procedure.ProcSanctions.compensateArt167": "evalArt167Compensate",
    "RoFiscal.Procedure.ProcSanctions.confiscatedCurrencyRefundArt168": "evalArt168ConfiscatedCurrencyRefund",
    "RoFiscal.Procedure.ProcSanctions.cpfContraventionImpositionLimit339": "evalArt339CpfContraventionImpositionLimit",
    "RoFiscal.Procedure.ProcSanctions.eligibleVatOffsetDebt167": "isArt167VatOffsetDebtEligible",
    "RoFiscal.Procedure.ProcSanctions.refundDeadlineArt168": "evalArt168RefundDeadline",
    "RoFiscal.Procedure.ProcSanctions.evalFinancingFinesHp51_2026": "evalFinancingFinesIccjHp51",
    "RoFiscal.Articles.CapitalGains.dayArt101_1Repealed": "evalArt101s1RepealedDay",
    "RoFiscal.Articles.CapitalGains.notaryGridFloorArt111": "evalArt111NotaryGridFloor",
    "RoFiscal.Articles.CapitalGains.transferTaxRateArt111": "evalArt111TransferTaxRate",
    "RoFiscal.Articles.CitResidual.art45_8_Oug153Active": "isArt45Para8Oug153Active",
    "RoFiscal.Articles.CitResidual.evalArt45_1_InstalmentExpense": "evalArt45Para1InstalmentExpense",
    "RoFiscal.Articles.CitResidual.evalArt45_21_sup3_LowValueMonthly": "evalArt45Para21s3LowValueMonthly",
    "RoFiscal.Articles.ProfitDeep.evalArt26_9_sup1": "evalArt26Para9s1",
    "RoFiscal.Articles.ProfitDeep.evalArt45_21_sup3_Transitional": "evalArt45Para21s3Transitional",
    "RoFiscal.Articles.Art45.evalArt45_21_sup3_Transitional": "evalArt45Para21s3Transitional",
    "RoFiscal.Articles.TitleIIs1_Xs1.art45_21_sup2_AtadCapEur": "evalArt45Para21s2AtadCapEur",
    "RoFiscal.Articles.TitleIIs1_Xs1.art45_21_sup1_consequence": "art45Para21s1Consequence",
    "RoFiscal.Articles.TitleIIs1_Xs1.art46_sup2_11_consequence": "art46s2Para11Consequence",
    "RoFiscal.Articles.TitleIIs1_Xs1.evalPara1_sup3_Exemption": "evalPara1s3Exemption",
    "RoFiscal.Articles.TitleIIs1_Xs1.art40_sup2_CeilingRemaining": "evalArt40s2CeilingRemaining",
    "RoFiscal.Articles.PitSscResidual.art174_sup1_SinglePayerWithholdsCass": "evalArt174s1SinglePayerWithholdsCass",
    "RoFiscal.Articles.PitSscResidual.art220_sup8_HistoricalRealizationRulesApply": "isArt220s8HistoricalRealizationRulesApplied",
    # declaration-year overrides (non-colliding semantic names backed by stored acts/roles)
    "RoFiscal.Articles.Art133.day2025Jan1": "dayCoverageStart",
    "RoFiscal.Articles.Art133.day2026Jan1": "dayReformStart",
    "RoFiscal.Articles.Art133.evalArt133DismembermentAndTourist2024_2026": "evalArt133DismembermentAndTourist",
    "RoFiscal.Articles.Art133.evalArt133LeasesNotariesAndRealOption2023_2025": "evalArt133LeasesNotariesAndRealOption",
    "RoFiscal.Articles.Art133.evalArt133SecuritiesAndLosses2022_2024": "evalArt133SecuritiesAndLosses",
    "RoFiscal.Articles.Art133.missingLeaseRegistrationBefore2025": "missingLeaseRegistrationBeforeCoverage",
    "RoFiscal.Articles.Art133.scopeIdArt133TouristYearNot2025": "scopeIdArt133TouristYearMismatch",
    "RoFiscal.Articles.Art133.tourist2025Loss": "touristTransitionalLoss",
    "RoFiscal.Articles.Art310_310s2_SmallEnterprise.og22August2025StartDay": "og22_2025StartDay",
    "RoFiscal.Articles.Art412_419.d2026_01_10": "testDateJan10",
    "RoFiscal.Articles.Art412_419.d2026_06_01": "testDateJun01",
    "RoFiscal.Articles.Art60.day2024Dec5": "dayOug138Start",
    "RoFiscal.Articles.Art60.day2025Jan1": "dayCoverageStart",
    "RoFiscal.Articles.Art76.scopeIdArt76OccupationalPreMar2026": "scopeIdArt76OccupationalBeforeStart",
    "RoFiscal.Articles.TitleIX_Exemptions.dApr2026": "testDateQuarterTwoStart",
    "RoFiscal.Articles.TitleIX_Exemptions.dDec2025": "testDatePriorYearEnd",
    "RoFiscal.Articles.TitleIX_Exemptions.dDec2026": "testDateYearEnd",
    "RoFiscal.Articles.TitleIX_Exemptions.dJan2026": "testDateYearStart",
    "RoFiscal.Articles.TitleIX_Exemptions.dJun2026": "testDateMidYear",
    "RoFiscal.Articles.TitleIX_Exemptions.dMar2026": "testDateQuarterOneEnd",
    "RoFiscal.Articles.TitleIX_Rem.ctx2026Missing": "ctxLocalMissing",
    "RoFiscal.Articles.TitleIX_Rem.ctx2026_125_hcl": "ctxLocal125Hcl",
    "RoFiscal.Articles.TitleIX_Rem.ctx2026_125_noHcl": "ctxLocal125NoHcl",
    "RoFiscal.Articles.TitleIX_Rem.ctx2026_125_quota0": "ctxLocal125Quota0",
    "RoFiscal.Articles.TitleIX_Rem.ctx2026_125_quota150": "ctxLocal125Quota150",
    "RoFiscal.Articles.TitleIX_Rem.ctx2026_125_quota50": "ctxLocal125Quota50",
    "RoFiscal.Articles.TitleVI.jan2026": "testDateJanStart",
    "RoFiscal.Articles.TitleVI.jul2026": "testDateJulStart",
    "RoFiscal.Articles.TitleVI.validCert2026": "validTestCert",
    "RoFiscal.Articles.TitleVII.cashCapMar2026Bani": "cashCapPostReformBani",
    "RoFiscal.Articles.TitleVII.cashCapPreMar2026Bani": "cashCapPreReformBani",
    "RoFiscal.Articles.TitleVII.fkOg22Aug2025Crossing": "fkOg22_2025Crossing",
    "RoFiscal.Articles.TitleVII.og22Aug2025RegDeadlineDay": "og22_2025RegDeadlineDay",
    "RoFiscal.Articles.TitleVII.og22Aug2025StartDay": "og22_2025StartDay",
    "RoFiscal.Articles.TitleVIII.g2024Jun01": "testDateBeforeCoverage",
    "RoFiscal.Articles.TitleVIII.g2025Mar01": "testDateFirstYearMar01",
    "RoFiscal.Articles.TitleVIII.g2025May01": "testDateFirstYearMay01",
    "RoFiscal.Articles.TitleVIII.g2025Jul31": "testDatePreLaw141End",
    "RoFiscal.Articles.TitleVIII.g2025Aug01": "testDateLaw141Start",
    "RoFiscal.Articles.TitleVIII.g2025Sep01": "testDateFirstYearSep01",
    "RoFiscal.Articles.TitleVIII.g2025Dec14": "testDateFirstYearDec14",
    "RoFiscal.Articles.TitleVIII.g2025Dec19": "testDateFirstYearDec19",
    "RoFiscal.Articles.TitleVIII.g2026Feb01": "testDateSecondYearFeb01",
    "RoFiscal.Articles.TitleVIII.g2026Apr06": "testDateSecondYearApr06",
    "RoFiscal.Articles.TitleVIII.g2026May04": "testDateSecondYearMay04",
    "RoFiscal.Articles.TitleVIII.g2026May08": "testDateSecondYearMay08",
    "RoFiscal.Articles.TitleVIII.g2026Dec19": "testDateSecondYearDec19",
    "RoFiscal.Articles.TitleVIII.g2027Feb01": "testDateProjectedFeb01",
    "RoFiscal.Articles.TitleVIII.ins2026": "insCpiEvidence",
    "RoFiscal.Articles.TitleVIII.isExemptFrom2026CpiIndexation": "isExemptFromCpiIndexation",
    "RoFiscal.Articles.TitleVIII.isLegea141Aug2025EnactedFuelRate": "isLaw141_2025EnactedFuelRate",
    "RoFiscal.Calculations.AnnualReturn.hasHistoricalPre2025DividendMissingEvidence": "hasHistoricalPreCoverageDividendMissingEvidence",
    "RoFiscal.Calculations.CompanyPayout.clauseMicro2025QuarterlySumMismatch": "clauseMicroTransitionalQuarterlySumMismatch",
    "RoFiscal.Calculations.CompanyPayout.factKeyMicro2025ActivityStatus": "factKeyMicroTransitionalActivityStatus",
    "RoFiscal.Calculations.CompanyPayout.factKeyMicro2025QuarterlySplit": "factKeyMicroTransitionalQuarterlySplit",
    "RoFiscal.Calculations.CompanyPayout.micro2025QuarterlyTaxRat": "microTransitionalQuarterlyTaxRat",
    "RoFiscal.Calculations.CompanyPayout.mkCleanBudget2026": "mkCleanBudget",
    "RoFiscal.Calculations.CompanyPayout.mkCleanTarget2026": "mkCleanTarget",
    "RoFiscal.Calculations.Payslip.day2025Jan1": "dayCoverageStart",
    "RoFiscal.Calculations.Payslip.day2026Jan1": "dayOug89Start",
    "RoFiscal.Calculations.Payslip.day2026Mar1": "dayOccupationalPensionStart",
    "RoFiscal.Calculations.Payslip.day2026Jul1": "dayMinimumWageH2Start",
    "RoFiscal.Calculations.Payslip.day2027Jan1": "dayCeiStart",
    "RoFiscal.Calculations.Payslip.mwInput2025": "minimumWageBaselineFacts",
    "RoFiscal.Calculations.Payslip.mwInputH2_2026": "minimumWageH2Facts",
    "RoFiscal.Corpus.BatchAProvenance.bnr2025CloseEurRon4": "bnrPriorYearEndEurRon4",
    "RoFiscal.Corpus.BatchAProvenance.mw2025GrossLei": "minimumWageHg1506_2024GrossLei",
    "RoFiscal.Corpus.BatchAProvenance.mw2026Jul1GrossLei": "minimumWageH2GrossLei",
    "RoFiscal.Corpus.BatchBProvenance.agriFoodMinWage2025Bani": "agriFoodMinimumWageBani",
    "RoFiscal.Corpus.BatchBProvenance.constructionMinWage2025Bani": "constructionMinimumWageBani",
    "RoFiscal.Corpus.BatchBProvenance.annex2Row7Chewing2025Bani": "annex2Row7ChewingPriorBani",
    "RoFiscal.Corpus.BatchBProvenance.annex2Row7Chewing2026Bani": "annex2Row7ChewingCurrentBani",
    "RoFiscal.Corpus.BatchBProvenance.insCpi2026CurSum100": "insCpiCurSum100",
    "RoFiscal.Corpus.BatchBProvenance.insCpi2026FactorBps": "insCpiFactorBps",
    "RoFiscal.Corpus.BatchBProvenance.insCpi2026RefSum100": "insCpiRefSum100",
    "RoFiscal.Corpus.BatchBProvenance.insCpi2026SeriesSha256": "insCpiSeriesSha256",
    "RoFiscal.Corpus.BatchBProvenance.insCpi2026SeriesSha256Hex": "insCpiSeriesSha256Hex",
    "RoFiscal.Corpus.BatchBProvenance.oug156GrossCap2025Bani": "oug156_2024GrossCapBani",
    "RoFiscal.Corpus.BatchBProvenance.oug156NonTaxableSlice2025Bani": "oug156_2024NonTaxableSliceBani",
    "RoFiscal.Corpus.BatchBProvenance.oug89GrossCapH1_2026Bani": "oug89_2025GrossCapH1Bani",
    "RoFiscal.Corpus.BatchBProvenance.oug89GrossCapH2_2026Bani": "oug89_2025GrossCapH2Bani",
    "RoFiscal.Corpus.BatchBProvenance.oug89NonTaxableSliceH1_2026Bani": "oug89_2025NonTaxableSliceH1Bani",
    "RoFiscal.Corpus.BatchBProvenance.oug89NonTaxableSliceH2_2026Bani": "oug89_2025NonTaxableSliceH2Bani",
    "RoFiscal.Corpus.BatchCProvenance.bnr2026AnnualBusinessDaysYtd": "bnrAnnualBusinessDaysYtd",
    "RoFiscal.Corpus.BatchCProvenance.bnrEurRon2025Dec31Ron4": "bnrYearEndEurRon4",
    "RoFiscal.Corpus.BatchCProvenance.bnrEurRon2026Dec11Ron4": "bnrSnapshotEurRon4",
    "RoFiscal.Corpus.BatchCProvenance.ecbEurRon2026Dec11Ron4": "ecbSnapshotEurRon4",
    "RoFiscal.CrossCheck.VatDirectiveBridge_SpecB.pinCodArt291From20250101": "pinCodArt291Prior",
    "RoFiscal.CrossCheck.VatDirectiveBridge_SpecB.pinCodArt291From20250801": "pinCodArt291FromLaw141",
    "RoFiscal.CrossCheck.VatDirectiveBridge_SpecB.roSchedule2025H1": "roSchedulePrior",
    "RoFiscal.CrossCheck.VatDirectiveBridge_SpecB.roScheduleCodeFromAug2025": "roScheduleCodeFromLaw141",
    "RoFiscal.Examples.Anaf.art97_2025_08_01_sha": "art97Law141_2025Sha",
    "RoFiscal.Examples.Anaf.historical2025vs2026Pins": "historicalAmendmentPins",
    "RoFiscal.Examples.Hg111Examples.fc2026BaselineDay": "fcBaselineDay",
    "RoFiscal.Examples.Hg111Examples.live2026VatRatePct": "liveVatRatePct",
    "RoFiscal.Examples.Hg111Examples.sunsetEnd2026Window": "sunsetEndWindow",
    "RoFiscal.Examples.Hg111Examples.vatReducedRate2026": "vatReducedRateCurrent",
    "RoFiscal.Examples.Hg111Examples.vatStandardRate2026": "vatStandardRateCurrent",
    "RoFiscal.Findings.StructuralFindings.ctx2026Cal": "ctxCurrentCal",
    "RoFiscal.Findings.StructuralFindings.ctx2027Cal": "ctxNextCal",
    "RoFiscal.Findings.StructuralFindings.ctxModFY2026": "ctxModifiedFiscalYear",
    "RoFiscal.OtherActs.TreatyCrossBorder.cert2024": "testCertBeforeCoverage",
    "RoFiscal.OtherActs.TreatyCrossBorder.cert2025Jan1": "testCertFirstYearJan1",
    "RoFiscal.OtherActs.TreatyCrossBorder.cert2025Jan15": "testCertFirstYearJan15",
    "RoFiscal.OtherActs.TreatyCrossBorder.cert2026": "testCertSecondYearFeb1",
    "RoFiscal.OtherActs.TreatyCrossBorder.cert2026Jan1": "testCertSecondYearJan1",
    "RoFiscal.OtherActs.TreatyCrossBorder.cert2027Jan1": "testCertProjectedJan1",
    "RoFiscal.OtherActs.TreatyCrossBorder.eu2028DeferredDay": "euDeferredDirectiveDay",
    "RoFiscal.OtherActs.TreatyCrossBorder.eu2036TransitionalEndDay": "euTransitionalEndDay",
    "RoFiscal.OtherActs.TreatyCrossBorder.fkEu883Pre2028Rule": "fkEu883PreDeferredRule",
    "RoFiscal.OtherActs.VatDirectiveBridge.historical2025TreeSha": "historicalTreeSha",
    "RoFiscal.OtherActs.VatDirectiveBridge.postAug2025Window": "postLaw141Window",
    "RoFiscal.OtherActs.VatDirectiveBridge.preAug2025Municipality9PctWindow": "preLaw141Municipality9PctWindow",
    "RoFiscal.OtherActs.VatDirectiveBridge.preAug2025Window": "preLaw141Window",
    "RoFiscal.OtherActs.VatDirectiveBridge.roSchedule2025PostAug": "roScheduleFromLaw141",
    "RoFiscal.OtherActs.VatDirectiveBridge.roSchedule2025PreAug": "roScheduleBeforeLaw141",
    "RoFiscal.Articles.LocalProperty.schedule2026": "municipalSchedule",
    "RoFiscal.Procedure.CpfBridge.roHolidays2025": "roHolidaysYear1",
    "RoFiscal.Procedure.CpfBridge.roHolidays2026": "roHolidaysYear2",
    "RoFiscal.Procedure.CpfBridge.roHolidays2027": "roHolidaysYear3",
    "RoFiscal.Procedure.CpfBridge.roHolidays2028": "roHolidaysYear4",
    "RoFiscal.Procedure.CpfBridge.roHolidays2029": "roHolidaysYear5",
    "RoFiscal.Procedure.CpfBridge.roHolidays2030": "roHolidaysYear6",
    "RoFiscal.Procedure.CpfBridge.roHolidays2031": "roHolidaysYear7",
    "RoFiscal.Procedure.CpfBridge.roHolidays2032": "roHolidaysYear8",
    "RoFiscal.Procedure.CpfBridge.roHolidays2025_2026": "roHolidaysTwoYearSpan",
    "RoFiscal.Procedure.CpfBridge.roHolidays2025_2027": "roHolidaysThreeYearSpan",
    "RoFiscal.Procedure.CpfBridge.roHolidays2025_2032": "roHolidaysFullSpan",
    "RoFiscal.Resolve.Census13.ctx2025Dec01": "ctxPriorDec01",
    "RoFiscal.Resolve.Census13.ctx2025Dec20": "ctxPriorDec20",
    "RoFiscal.Resolve.Census13.ctx2026Jan01": "ctxCurrentJan01",
    "RoFiscal.Resolve.Census13.ctx2026Cal": "ctxCurrentCal",
    "RoFiscal.Resolve.Census13.ctx2027Cal": "ctxNextCal",
    "RoFiscal.Resolve.Census13.ctx2028Cal": "ctxFutureCal",
    "RoFiscal.Resolve.Census13.ctxModFY2026": "ctxModifiedFiscalYear",
    "RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeCeiPre2027": "outOfScopeCeiBeforeStart",
    "RoFiscal.Articles.Art116_131.factKeyArt125MicroRate2025": "factKeyArt125MicroRate",
    "RoFiscal.Articles.TitleIIs1_Xs1.bank2025SplitBaseAnnualTax": "bankSplitBaseAnnualTax",
    "RoFiscal.Articles.TitleIIs1_Xs1.evalBank2025H1Adjustment": "evalBankH1Adjustment",
    "RoFiscal.Articles.CapitalGains.day2026ReformStart": "dayReformStart",
    "RoFiscal.Articles.Art28_29.superAccelerated2026SubsequentAnnual": "superAcceleratedSubsequentAnnual",
    "RoFiscal.Articles.Art28_29.superAccelerated2026Year1Depreciation": "superAcceleratedYear1Depreciation",
}


def _cap_first(text: str) -> str:
    return text[:1].upper() + text[1:] if text else text


def _to_snake_case(name: str) -> str:
    step = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name)
    step = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", step)
    return step.lower()


def _load_corpus_superscripts() -> tuple[set[str], set[str]]:
    fc = json.loads((ROOT / "data/processed/fiscal_code_official.json").read_text(encoding="utf-8"))
    cpf = json.loads((ROOT / "data/processed/cpf_207_2015.json").read_text(encoding="utf-8"))
    fc_sup = {a["desig_str"] for a in fc["articles"] if "^" in a["desig_str"]}
    cpf_sup = {a["desig_str"] for a in cpf["articles"] if "^" in a["desig_str"]}
    return fc_sup, cpf_sup


def _fix_article_notation(name: str, is_cpf: bool, fc_sup: set[str], cpf_sup: set[str]) -> str:
    cur = re.sub(r"Art(\d+)_(\d+)_sup(\d+)_(?=[A-Z])", r"Art\1Para\2s\3", name)
    cur = re.sub(r"Art(\d+)_(\d+)_sup(\d+)", r"Art\1Para\2s\3", cur)
    cur = _replace_superscript(cur)
    sup_set = cpf_sup if is_cpf else fc_sup

    def repl_art_pair(match: re.Match[str]) -> str:
        prefix, first, second = match.group(1), match.group(2), match.group(3)
        ia, ib = int(first), int(second)
        if f"{first}^{second}" in sup_set:
            return f"{prefix}{first}s{second}"
        if ib == ia + 1:
            return f"{prefix}{first}And{second}"
        if ib > ia and ib - ia <= 30:
            return f"{prefix}{first}To{second}"
        return f"{prefix}{first}Para{second}"

    for _ in range(4):
        nxt = re.sub(r"(Art)(\d+)_(?!\d+Days?(?=[A-Z_]|$))(\d+)", repl_art_pair, cur)
        nxt = re.sub(
            r"((?:To|And))(\d+)_(\d+)",
            lambda m: f"{m.group(1)}{m.group(2)}s{m.group(3)}" if f"{m.group(2)}^{m.group(3)}" in sup_set else m.group(0),
            nxt,
        )
        if nxt == cur:
            break
        cur = nxt
    return re.sub(r"__+", "_", cur).strip("_")


def _move_trailing_article(name: str, res_type: str) -> str:
    match = re.match(r"^(eval|is|has|can|resolve|check|compute|apply|classify|assess|determine|ask)?([A-Za-z_][\w]*?)(\d{2,3})$", name)
    if not match:
        return name
    verb, body, num = match.group(1), match.group(2), match.group(3)
    if naming_lint.FORM_OR_ACT_NUMBER.search(name) or re.search(r"Art\d+(s\d+)?$", name):
        return name
    if verb in ("resolve", "check", "compute", "apply", "classify", "assess", "determine", "ask"):
        verb = "eval"
    elif not verb:
        verb = (
            "is"
            if res_type == "Bool"
            and body.startswith((
                "eligible", "excluded", "fiscal", "invoice", "normal", "platform",
                "simplified", "summary", "thirdParty", "cashTranche", "domesticScope",
            ))
            else "eval"
        )
    return f"{verb}Art{num}{_cap_first(body)}"


def _add_public_verb(name: str, res_type: str) -> str:
    if re.match(r"^(eval|is|has|can)[A-Z]", name):
        return name
    match = naming_lint.OTHER_VERB.match(name)
    if match:
        return "eval" + _cap_first(name[match.end():].lstrip("_"))
    if re.match(r"^may[A-Z]", name):
        return "can" + name[3:]
    if res_type == "Bool":
        if re.match(r"^meets[A-Z0-9]", name):
            return "has" + _cap_first(name)
        if re.match(
            r"^(exceeds|triggers|crosses|respects|must|appeal|bankFreeze|buyerDeduction|cashAccountingApplies"
            r"|centralPenalties|exitInstalment|guaranteeAuto|imcaApplicable|inspectionMay|iossIntermediary"
            r"|peDuration|practicalGuide|travelerLuggage|uncapped|vehicle|boundAndJointly|feeDue|art\d)",
            name,
        ):
            return "is" + _cap_first(name)
    return "eval" + _cap_first(name)


def clean_function_leaf(
    qname: str,
    kind: str,
    leaf: str,
    stem: str,
    rel: str,
    is_catalog: bool,
    declared_type: str,
    res_type: str,
    chosen: dict,
    rejected: dict,
    fc_sup: set[str],
    cpf_sup: set[str],
) -> str:
    """Compute the Wave 3.3d target leaf name for a Lean def or abbrev declaration."""
    if qname in SKIP_GENERATED_PARAMETERS:
        return leaf
    if qname in FUNCTION_OVERRIDES:
        return FUNCTION_OVERRIDES[qname]

    cur = leaf
    is_cpf = "Cpf" in rel or "ProcSanctions" in rel

    if _has_process_gold(cur, stem):
        cur = re.sub(r"_gold(?=_|$)", "", cur, flags=re.I)
        cur = re.sub(r"(?i)gold", "", cur)
        cur = re.sub(r"__+", "_", cur).strip("_")
        if leaf[0].islower() and cur and cur[0].isupper():
            cur = cur[0].lower() + cur[1:]

    if naming_lint.SUPERSCRIPT.search(cur):
        cur = re.sub(r"Art(\d+)_(\d+)_sup(\d+)_(?=[A-Z])", r"Art\1Para\2s\3", cur)
        cur = re.sub(r"Art(\d+)_(\d+)_sup(\d+)", r"Art\1Para\2s\3", cur)
        cur = _replace_superscript(cur)

    if naming_lint.time_scoped(cur):
        cur = naming_lint.YEAR.sub("", cur)
        cur = re.sub(r"__+", "_", cur).strip("_")

    if kind == "def" and naming_lint.OTHER_VERB.search(cur) and naming_lint.VERDICT_HEAD.match(res_type):
        match = naming_lint.OTHER_VERB.match(cur)
        if match:
            cur = "eval" + _cap_first(cur[match.end():].lstrip("_"))

    if is_catalog:
        if (
            re.search(r"(?<![A-Za-z]t)(?<!\d)\d{2,3}$", cur)
            and not re.search(r"Art\d+(s\d+)?$", cur)
            and not naming_lint.FORM_OR_ACT_NUMBER.search(cur)
        ):
            cur = _move_trailing_article(cur, res_type)
        cur = _add_public_verb(cur, res_type)
        if re.search(r"Art\d+_(?!\d+Days?(?=[A-Z_]|$))\d", cur):
            cur = _fix_article_notation(cur, is_cpf, fc_sup, cpf_sup)

    if declared_type == "Rat" and cur.endswith("Bani") and not naming_lint.EXACT_BANI.search(cur):
        cur = cur[:-4] + "ExactBani"

    if naming_lint.rejected_forms(cur, chosen, rejected):
        cur = apply_glossary_leaf(cur, chosen, rejected)

    return cur


def build_wave_3d(lean_root: Path = LEAN) -> list[tuple[str, str, str]]:
    """Build `(kind, old, new)` rows for Wave 3.3d (Lean def/abbrev functions only)."""
    defs_by_file_line, all_decls_by_ns = _load_ilean_definitions(lean_root)
    chosen, rejected = naming_lint.glossary()
    fc_sup, cpf_sup = _load_corpus_superscripts()

    catalog_decls: set[str] = set()
    for filename in ("entries.tsv", "exports.tsv"):
        with (naming_lint.RULES / filename).open(encoding="utf-8", newline="") as file:
            for row in csv.DictReader(file, delimiter="\t"):
                if row["coverage"] == "catalog":
                    catalog_decls.add(row["declaration"])

    fn_map: dict[str, str] = {}
    fn_new_by_ns: dict[tuple[str, str], str] = {}
    lint_errors: list[str] = []

    for path in sorted((lean_root / "RoFiscal").rglob("*.lean")):
        rel = path.relative_to(lean_root).as_posix()
        stem = path.stem
        source = naming_lint.COMMENT.sub(_blank_comments, path.read_text(encoding="utf-8"))

        for match in naming_lint.DECLARATION.finditer(source):
            kind, decl_name = match.groups()
            if kind not in ("def", "abbrev"):
                continue
            leaf = decl_name.rsplit(".", 1)[-1]
            line_no = source.count("\n", 0, match.start(2)) + 1
            cands = [
                u for _, u in defs_by_file_line.get((rel, line_no), ()) if u.endswith("." + decl_name) or u == decl_name
            ]
            if not cands:
                continue
            qname = cands[0]
            ns = qname.rpartition(".")[0]

            next_m = naming_lint.DECLARATION.search(source, match.end())
            stop = next_m.start() if next_m else len(source)
            top_level = naming_lint.NEXT_TOP_LEVEL_LINE.search(source, match.end(), stop)
            region = source[match.end() : (top_level.start() if top_level else stop)]
            _, declared_type, _ = naming_lint.split_header(region)
            res_type = naming_lint.result_type(declared_type).strip()
            is_catalog = qname in catalog_decls

            new_leaf = clean_function_leaf(
                qname, kind, leaf, stem, rel, is_catalog, declared_type, res_type, chosen, rejected, fc_sup, cpf_sup
            )
            if qname in SKIP_GENERATED_PARAMETERS:
                continue

            if new_leaf != leaf:
                if qname in fn_map and fn_map[qname] != new_leaf:
                    raise ValueError(f"Conflicting Wave 3.3d target for {qname}: {fn_map[qname]} vs {new_leaf}")
                fn_map[qname] = new_leaf
                fn_new_by_ns[(ns, leaf)] = new_leaf

            if kind == "def" and naming_lint.OTHER_VERB.search(new_leaf) and naming_lint.VERDICT_HEAD.match(res_type):
                lint_errors.append(f"function-verb: {qname} -> {new_leaf}")
            if _has_process_gold(new_leaf, stem):
                lint_errors.append(f"declaration-gold: {qname} -> {new_leaf}")
            if naming_lint.time_scoped(new_leaf):
                lint_errors.append(f"declaration-year: {qname} -> {new_leaf}")
            if naming_lint.SUPERSCRIPT.search(new_leaf):
                lint_errors.append(f"superscript-notation: {qname} -> {new_leaf}")
            if declared_type == "Rat" and new_leaf.endswith("Bani") and not naming_lint.EXACT_BANI.search(new_leaf):
                lint_errors.append(f"bani-name-typed-rat: {qname} -> {new_leaf}")
            held = naming_lint.rejected_forms(new_leaf, chosen, rejected)
            if held:
                lint_errors.append(f"glossary-term: {qname} -> {new_leaf} ({held})")
            if is_catalog:
                if naming_lint.SUPERSCRIPT.search(new_leaf) or re.search(r"Art\d+_(?!\d+Days?(?=[A-Z_]|$))\d", new_leaf):
                    lint_errors.append(f"public-id-article-notation: {qname} -> {new_leaf}")
                elif (
                    re.search(r"(?<![A-Za-z]t)(?<!\d)\d{2,3}$", new_leaf)
                    and not re.search(r"Art\d+(s\d+)?$", new_leaf)
                    and not naming_lint.FORM_OR_ACT_NUMBER.search(new_leaf)
                ):
                    lint_errors.append(f"public-id-trailing-article-number: {qname} -> {new_leaf}")
                if naming_lint.time_scoped(new_leaf):
                    lint_errors.append(f"public-id-year: {qname} -> {new_leaf}")
                if not re.match(r"(eval|is|has|can)[A-Z]", new_leaf):
                    lint_errors.append(f"public-id-verb: {qname} -> {new_leaf}")

    if lint_errors:
        raise ValueError("Wave 3.3d target lint errors:\n" + "\n".join(lint_errors))

    # Guard against same-namespace collisions among all declarations.
    collisions: list[str] = []
    for ns, leaves in sorted(all_decls_by_ns.items()):
        by_target: dict[str, list[str]] = defaultdict(list)
        for leaf in leaves:
            by_target[fn_new_by_ns.get((ns, leaf), leaf)].append(leaf)
        for target, origs in sorted(by_target.items()):
            if len(origs) > 1:
                collisions.append(f"namespace collision in {ns}: {sorted(origs)} -> {target}")

    # Guard against catalog leaf collisions and catalog snake_case collisions (both with and without leading eval).
    cat_by_leaf: dict[str, list[str]] = defaultdict(list)
    cat_by_snake: dict[str, list[tuple[str, str]]] = defaultdict(list)
    cat_by_snake_no_eval: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for qname in sorted(catalog_decls):
        old_leaf = qname.rsplit(".", 1)[-1]
        new_leaf = fn_map.get(qname, old_leaf)
        cat_by_leaf[new_leaf].append(qname)
        cat_by_snake[_to_snake_case(new_leaf)].append((qname, new_leaf))
        stripped = new_leaf[4:] if new_leaf.startswith("eval") and len(new_leaf) > 4 and new_leaf[4].isupper() else new_leaf
        cat_by_snake_no_eval[_to_snake_case(stripped)].append((qname, new_leaf))

    for target, origs in sorted(cat_by_leaf.items()):
        if len(origs) > 1:
            collisions.append(f"catalog selector collision on {target}: {origs}")
    for target, origs in sorted(cat_by_snake.items()):
        if len(origs) > 1:
            collisions.append(f"catalog snake_case collision on {target}: {origs}")
    for target, origs in sorted(cat_by_snake_no_eval.items()):
        if len(origs) > 1:
            collisions.append(f"catalog public-id snake_case collision on {target}: {origs}")

    if collisions:
        raise ValueError("Wave 3.3d collisions detected:\n" + "\n".join(collisions))

    return [("function", qname, new_leaf) for qname, new_leaf in sorted(fn_map.items())]


# Overrides for Wave 3.3e fields where mechanical glossary substitution would double a word segment.
FIELD_OVERRIDES: dict[str, str] = {
    "RoFiscal.Articles.Art146.Art146FloorFacts.isCimContract": "isEmploymentContract",
    "RoFiscal.Articles.Art168.Art168FloorFacts.isCimContract": "isEmploymentContract",
    "RoFiscal.Articles.Art226_237.Art226_227RegularizationResult.whtWithholdingObligorIsIncomePayer": "withholdingObligorIsIncomePayer",
    "RoFiscal.Calculations.Payslip.PartTimeFloorFacts.cimContractCount": "employmentContractCount",
}

CTOR_BINDER_DECL_RE = re.compile(r"^\s*\|\s*([\w'.]+)((?:\s*[(\[{⦃][^()\[\]{}⦃⦄]*[)\]}⦄])*)", re.M)


def clean_field_or_binder_leaf(qname: str, leaf: str, is_rat: bool, chosen: dict, rejected: dict) -> str:
    """Compute the Wave 3.3e target leaf name for a structure field, function parameter, or constructor argument."""
    if qname in FIELD_OVERRIDES:
        return FIELD_OVERRIDES[qname]
    cur = leaf
    if is_rat and cur.endswith("Bani") and not naming_lint.EXACT_BANI.search(cur):
        cur = cur[:-4] + "ExactBani"
    if naming_lint.rejected_forms(cur, chosen, rejected):
        cur = apply_glossary_leaf(cur, chosen, rejected)
    return cur


def build_wave_3e(lean_root: Path = LEAN) -> list[tuple[str, str, str]]:
    """Build `(kind, old, new)` rows for Wave 3.3e (structure fields, def/abbrev parameters, and inductive constructor arguments)."""
    defs_by_file_line, all_decls_by_ns = _load_ilean_definitions(lean_root)
    chosen, rejected = naming_lint.glossary()

    field_map: dict[str, str] = {}
    param_map: dict[str, str] = {}
    ctor_arg_map: dict[str, str] = {}
    all_params_by_owner: dict[str, list[str]] = {}
    all_ctor_args_by_owner: dict[str, list[str]] = {}
    lint_errors: list[str] = []

    for path in sorted((lean_root / "RoFiscal").rglob("*.lean")):
        rel = path.relative_to(lean_root).as_posix()
        source = naming_lint.COMMENT.sub(_blank_comments, path.read_text(encoding="utf-8"))

        for match in naming_lint.DECLARATION.finditer(source):
            kind, decl_name = match.groups()
            if kind not in ("structure", "def", "abbrev", "inductive"):
                continue
            line_no = source.count("\n", 0, match.start(2)) + 1
            cands = [
                u for _, u in defs_by_file_line.get((rel, line_no), ()) if u.endswith("." + decl_name) or u == decl_name
            ]
            if not cands:
                continue
            qname = cands[0]

            next_m = naming_lint.DECLARATION.search(source, match.end())
            stop = next_m.start() if next_m else len(source)
            top_level = naming_lint.NEXT_TOP_LEVEL_LINE.search(source, match.end(), stop)
            region = source[match.end() : (top_level.start() if top_level else stop)]
            groups, _, end = naming_lint.split_header(region)
            body = region[end:]

            if kind == "structure":
                for names, ftype in naming_lint.STRUCTURE_FIELD.findall(body):
                    is_rat = ftype == "Rat"
                    for fname in names.split():
                        fqname = f"{qname}.{fname}"
                        new_leaf = clean_field_or_binder_leaf(fqname, fname, is_rat, chosen, rejected)
                        if new_leaf != fname:
                            if is_rat and new_leaf.endswith("Bani") and not naming_lint.EXACT_BANI.search(new_leaf):
                                lint_errors.append(f"bani-name-typed-rat: {fqname} -> {new_leaf}")
                            held = naming_lint.rejected_forms(new_leaf, chosen, rejected)
                            if held:
                                lint_errors.append(f"glossary-term: {fqname} -> {new_leaf} ({held})")
                            field_map[fqname] = new_leaf

            elif kind in ("def", "abbrev"):
                param_names: list[str] = []
                for names, ptype in naming_lint.binders(groups):
                    is_rat = ptype == "Rat"
                    for pname in names:
                        param_names.append(pname)
                        pqname = f"{qname}.{pname}"
                        new_leaf = clean_field_or_binder_leaf(pqname, pname, is_rat, chosen, rejected)
                        if new_leaf != pname:
                            if is_rat and new_leaf.endswith("Bani") and not naming_lint.EXACT_BANI.search(new_leaf):
                                lint_errors.append(f"bani-name-typed-rat: {pqname} -> {new_leaf}")
                            held = naming_lint.rejected_forms(new_leaf, chosen, rejected)
                            if held:
                                lint_errors.append(f"glossary-term: {pqname} -> {new_leaf} ({held})")
                            param_map[pqname] = new_leaf
                all_params_by_owner[qname] = param_names

            elif kind == "inductive":
                for cm in CTOR_BINDER_DECL_RE.finditer(body):
                    cname, cgroups = cm.group(1), cm.group(2)
                    cqname = f"{qname}.{cname}"
                    arg_names: list[str] = []
                    for names, atype in naming_lint.binders(naming_lint.BINDER_GROUP.findall(cgroups)):
                        is_rat = atype == "Rat"
                        for aname in names:
                            arg_names.append(aname)
                            aqname = f"{cqname}.{aname}"
                            new_leaf = clean_field_or_binder_leaf(aqname, aname, is_rat, chosen, rejected)
                            if new_leaf != aname:
                                if is_rat and new_leaf.endswith("Bani") and not naming_lint.EXACT_BANI.search(new_leaf):
                                    lint_errors.append(f"bani-name-typed-rat: {aqname} -> {new_leaf}")
                                held = naming_lint.rejected_forms(new_leaf, chosen, rejected)
                                if held:
                                    lint_errors.append(f"glossary-term: {aqname} -> {new_leaf} ({held})")
                                ctor_arg_map[aqname] = new_leaf
                    all_ctor_args_by_owner[cqname] = arg_names

    if lint_errors:
        raise ValueError("Wave 3.3e target lint errors:\n" + "\n".join(lint_errors))

    # Guard against collisions within each structure, function signature, and inductive constructor.
    collisions: list[str] = []
    for owner in sorted({fq.rpartition(".")[0] for fq in field_map}):
        by_target: dict[str, list[str]] = defaultdict(list)
        for leaf in all_decls_by_ns.get(owner, set()):
            by_target[field_map.get(f"{owner}.{leaf}", leaf)].append(leaf)
        for target, origs in sorted(by_target.items()):
            if len(origs) > 1:
                collisions.append(f"field collision in {owner}: {sorted(origs)} -> {target}")

    for kind_label, bmap, owners_map in (
        ("parameter", param_map, all_params_by_owner),
        ("constructor_argument", ctor_arg_map, all_ctor_args_by_owner),
    ):
        for owner in sorted({q.rpartition(".")[0] for q in bmap}):
            by_target = defaultdict(list)
            for leaf in owners_map.get(owner, ()):
                by_target[bmap.get(f"{owner}.{leaf}", leaf)].append(leaf)
            for target, origs in sorted(by_target.items()):
                if len(origs) > 1:
                    collisions.append(f"{kind_label} collision in {owner}: {sorted(origs)} -> {target}")

    if collisions:
        raise ValueError("Wave 3.3e collisions detected:\n" + "\n".join(collisions))

    rows: list[tuple[str, str, str]] = []
    rows.extend(("field", q, new_leaf) for q, new_leaf in sorted(field_map.items()))
    rows.extend(("parameter", q, new_leaf) for q, new_leaf in sorted(param_map.items()))
    rows.extend(("constructor_argument", q, new_leaf) for q, new_leaf in sorted(ctor_arg_map.items()))
    return rows


# Generated _wellFormed theorems owned by build_parameters.py alongside their schedules.
SKIP_GENERATED_PARAMETER_THEOREMS: frozenset[str] = frozenset({
    f"{qname}_wellFormed" for qname in SKIP_GENERATED_PARAMETERS
})

# Domain-meaningful overrides for Wave 3.3f theorems where mechanical cleanup would collide or mislabel statutory tiers.
THEOREM_OVERRIDES: dict[str, str] = {
    "RoFiscal.Articles.Art151.art151_opus_final_regressions": "art151_ip_credit_and_base_checks",
    "RoFiscal.Articles.Art151.art151_astra3_final_regressions": "art151_zero_estimate_payer_checks",
    "RoFiscal.Articles.VatSpecial.gold_div07_and_div08_gold_coin_notice_date_raw325_and_intermediary_conflict": (
        "div07_and_div08_goldCoin_notice_date_raw325_and_intermediary_conflict"
    ),
    "RoFiscal.Checks.citations_fresh_tier1_full_estate": "citations_fresh_extended_estate",
    "RoFiscal.Procedure.Cpf_Full.art278_tier1_le_100k": "art278_bracket1_le_100k",
    "RoFiscal.Procedure.Cpf_Full.art278_tier2_bounds": "art278_bracket2_bounds",
    "RoFiscal.Procedure.Cpf_Full.art278_tier3_bounds": "art278_bracket3_bounds",
    "RoFiscal.Procedure.Cpf_Full.art278_tier4_lower": "art278_bracket4_lower",
}


def apply_glossary_theorem_leaf(name: str, chosen: dict, rejected: dict) -> str:
    """Replace rejected glossary forms in a theorem leaf, using snake_case for lowercase underscore-delimited tokens."""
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

        out: list[str] = []
        pos = 0
        for i, j, entry in chosen_spans:
            start_char = matches[i].start()
            end_char = matches[j - 1].end()
            prefix = cur[pos:start_char]
            rep_segs = naming_lint.segments(entry.use)
            prev_text = "".join(out) + prefix
            before_ch = cur[start_char - 1] if start_char > 0 else ""
            after_ch = cur[end_char] if end_char < len(cur) else ""
            token_is_snake = (
                "_" in cur
                and all(p.islower() or p.isdigit() for p in parts[i:j])
                and before_ch in ("", "_")
                and (after_ch in ("", "_") or after_ch.isdigit())
            )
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
                if token_is_snake:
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


def clean_theorem_leaf(qname: str, leaf: str, stem: str, chosen: dict, rejected: dict) -> str:
    """Compute the Wave 3.3f target leaf name for a Lean theorem or lemma declaration."""
    if qname in SKIP_GENERATED_PARAMETER_THEOREMS:
        return leaf
    if qname in THEOREM_OVERRIDES:
        return THEOREM_OVERRIDES[qname]

    cur = leaf
    was_lower = bool(leaf and leaf[0].islower())

    if _has_process_gold(cur, stem):
        cur = re.sub(r"_gold(?=_|$)", "", cur, flags=re.I)
        cur = re.sub(r"^gold_", "", cur, flags=re.I)
        cur = re.sub(r"(?i)^gold(?=[A-Z])", "", cur)
        if _has_process_gold(cur, stem):
            cur = re.sub(r"(?i)gold", "", cur)

    if naming_lint.PROCESS_WORDS.search(cur):
        cur = re.sub(r"(?i)regressions(?=_|$)", "checks", cur)
        cur = re.sub(r"(?i)regression(?=_|$)", "check", cur)
        cur = re.sub(r"(?i)(?:^|_)(?:opus|astra\d*|neon|carbon)(?=_|$)", "", cur)
        cur = re.sub(r"(?i)(?:opus|astra\d*|neon|carbon)", "", cur)
        cur = re.sub(r"(?i)(?:^|_)audit(?=_|$)", "", cur)
        cur = re.sub(r"(?i)audit", "", cur)
        cur = re.sub(r"(?i)(?:^|_)lane_[a-z](?=_|$)", "", cur)
        cur = re.sub(r"(?i)(?:^|_)blocker\d+(?=_|$)", "", cur)
        cur = re.sub(r"(?i)blocker\d+", "", cur)
        cur = re.sub(r"(?i)(?:^|_)tier\d+(?=_|$)", "", cur)
        cur = re.sub(r"(?i)(?:^|_)phase\d+(?=_|$)", "", cur)
        cur = re.sub(r"(?i)(?:^|_)round\d+(?=_|$)", "", cur)
        cur = re.sub(r"(?i)(?:^|_)wave\d*(?=_|$)", "", cur)
        cur = re.sub(r"(?i)_v(\d+)(?=_|$)", r"_case\1", cur)
        cur = re.sub(r"(?i)(?:^|_)reg_", "_", cur)
        cur = re.sub(r"(?i)^reg(?=[A-Z0-9])", "case_", cur)

    if naming_lint.SUPERSCRIPT.search(cur):
        cur = _replace_superscript(cur)

    cur = re.sub(r"__+", "_", cur).strip("_")

    if naming_lint.rejected_forms(cur, chosen, rejected):
        cur = apply_glossary_theorem_leaf(cur, chosen, rejected)

    cur = re.sub(r"__+", "_", cur).strip("_")

    if cur and cur[0].isdigit():
        cur = "check_" + cur
    elif was_lower and cur and cur[0].isupper():
        if "_" in cur and (re.match(r"^[A-Z]+\d", cur) or re.match(r"^Bug\d", cur)):
            cur = "check_" + cur
        else:
            cur = cur[0].lower() + cur[1:]

    return cur


def build_wave_3f(lean_root: Path = LEAN) -> list[tuple[str, str, str]]:
    """Build `(kind, old, new)` rows for Wave 3.3f (Lean theorem/lemma declarations only)."""
    defs_by_file_line, all_decls_by_ns = _load_ilean_definitions(lean_root)
    chosen, rejected = naming_lint.glossary()

    thm_map: dict[str, str] = {}
    thm_new_by_ns: dict[tuple[str, str], str] = {}
    lint_errors: list[str] = []

    for path in sorted((lean_root / "RoFiscal").rglob("*.lean")):
        rel = path.relative_to(lean_root).as_posix()
        stem = path.stem
        source = naming_lint.COMMENT.sub(_blank_comments, path.read_text(encoding="utf-8"))

        for match in naming_lint.DECLARATION.finditer(source):
            kind, decl_name = match.groups()
            if kind not in ("theorem", "lemma"):
                continue
            leaf = decl_name.rsplit(".", 1)[-1]
            line_no = source.count("\n", 0, match.start(2)) + 1
            cands = [
                u for _, u in defs_by_file_line.get((rel, line_no), ()) if u.endswith("." + decl_name) or u == decl_name
            ]
            if not cands:
                continue
            qname = cands[0]
            if qname in SKIP_GENERATED_PARAMETER_THEOREMS:
                continue
            ns = qname.rpartition(".")[0]

            flagged = (
                bool(naming_lint.PROCESS_WORDS.search(leaf))
                or _has_process_gold(leaf, stem)
                or bool(naming_lint.rejected_forms(leaf, chosen, rejected))
                or bool(naming_lint.SUPERSCRIPT.search(leaf))
            )
            if not flagged:
                continue

            new_leaf = clean_theorem_leaf(qname, leaf, stem, chosen, rejected)
            if not new_leaf or not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", new_leaf):
                lint_errors.append(f"invalid-ident: {qname} -> {new_leaf!r}")
            if naming_lint.PROCESS_WORDS.search(new_leaf):
                lint_errors.append(f"theorem-process-word: {qname} -> {new_leaf}")
            if _has_process_gold(new_leaf, stem):
                lint_errors.append(f"declaration-gold: {qname} -> {new_leaf}")
            if naming_lint.SUPERSCRIPT.search(new_leaf):
                lint_errors.append(f"superscript-notation: {qname} -> {new_leaf}")
            held = naming_lint.rejected_forms(new_leaf, chosen, rejected)
            if held:
                lint_errors.append(f"glossary-term: {qname} -> {new_leaf} ({held})")

            if new_leaf != leaf:
                if qname in thm_map and thm_map[qname] != new_leaf:
                    raise ValueError(f"Conflicting Wave 3.3f target for {qname}: {thm_map[qname]} vs {new_leaf}")
                thm_map[qname] = new_leaf
                thm_new_by_ns[(ns, leaf)] = new_leaf

    if lint_errors:
        raise ValueError("Wave 3.3f target lint errors:\n" + "\n".join(lint_errors))

    # Guard against same-namespace collisions among all declarations.
    collisions: list[str] = []
    for ns, leaves in sorted(all_decls_by_ns.items()):
        by_target: dict[str, list[str]] = defaultdict(list)
        for leaf in leaves:
            by_target[thm_new_by_ns.get((ns, leaf), leaf)].append(leaf)
        for target, origs in sorted(by_target.items()):
            if len(origs) > 1:
                collisions.append(f"namespace collision in {ns}: {sorted(origs)} -> {target}")

    if collisions:
        raise ValueError("Wave 3.3f collisions detected:\n" + "\n".join(collisions))

    return [("theorem", qname, new_leaf) for qname, new_leaf in sorted(thm_map.items())]


WAVES = {
    "3b": ("wave-3b-modules.tsv", build_wave_3b),
    "3c": ("wave-3c-types.tsv", build_wave_3c),
    "3d": ("wave-3d-functions.tsv", build_wave_3d),
    "3e": ("wave-3e-fields-binders.tsv", build_wave_3e),
    "3f": ("wave-3f-theorems.tsv", build_wave_3f),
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
