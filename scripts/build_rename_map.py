# ABOUTME: Generates deterministic TSV rename maps (kind, old, new) for Phase 3 naming waves from the Lean source tree.
# ABOUTME: Supports --wave 3b (modules and namespaces) with a wave registry structured for subsequent declaration waves.
"""Run from the law repository root:

    python -m scripts.build_rename_map --wave 3b
    python -m scripts.build_rename_map --wave 3b --out consolidation/maps/wave-3b-modules.tsv
"""

from __future__ import annotations

import argparse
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


WAVES = {
    "3b": ("wave-3b-modules.tsv", build_wave_3b),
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
    mod_count = sum(1 for k, _, _ in rows if k == "module")
    ns_count = sum(1 for k, _, _ in rows if k == "namespace")
    print(f"Wrote {out_path.relative_to(ROOT)}: {len(rows)} rows ({mod_count} module, {ns_count} namespace)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
