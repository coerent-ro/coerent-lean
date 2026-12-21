# ABOUTME: Compiles the reviewed chat rule list against Lean's own function and constructor signatures.
# ABOUTME: Follows type dependencies, preserving declaration order and fully qualified names in the contract.
import argparse
import csv
import json
import os
import re
import subprocess
import tempfile
from collections import deque
from pathlib import Path

from app.backend.corpus import proof_layer

ROOT = Path(__file__).resolve().parents[1]
RULES = ROOT / "app/backend/rules"

WAVE5_RULE_AREAS = frozenset({"Articles", "Procedure", "OtherActs", "Calculations"})
EXCLUDED_SPEC_RE = re.compile(r"_(?:Spec(?:[A-Z0-9]|_|$)|Equiv(?:_|$)|CrossCheck(?:_|$))")
EXTRA_CATALOG_MODULES = frozenset(
    {
        "RoFiscal.Parameters.LocalTypes",
        # Legacy paths retained while L2/L3/Oracles modules are still in place.
        "RoFiscal.L2.Dividend",
        "RoFiscal.L2.Rounding",
        "RoFiscal.L3.CPFBridge",
        "RoFiscal.L3.VATDirectiveBridge",
        "RoFiscal.Oracles.ANAF",
        "RoFiscal.Oracles.HG111Examples",
        # Wave 5 destinations for oracle modules that still host catalog rules.
        "RoFiscal.Examples.ANAF",
        "RoFiscal.Examples.HG111Examples",
    }
)


def is_catalog_module(module: str) -> bool:
    """Return True when `module` belongs to the cataloged rule/type inspection set
    in either the current L1/L2/L3 layout or the Wave 5 layered layout."""
    parts = module.split(".")
    if len(parts) < 2 or parts[0] != "RoFiscal":
        return False
    area = parts[1]
    stem = parts[-1]
    if area == "Core":
        return True
    if module in EXTRA_CATALOG_MODULES:
        return True
    if area in WAVE5_RULE_AREAS:
        return not EXCLUDED_SPEC_RE.search(stem)
    if area == "L2" and stem.endswith("_Gold"):
        return True
    return False


def select_declarations(graph: dict) -> list[str]:
    """Select declarations to inspect from a proof graph across both legacy and Wave 5 layouts."""
    return [
        name
        for name, kind, module in graph["decls"]
        if graph["kinds"][kind] in ("def", "structure", "inductive")
        and (
            name.startswith("RoFiscal.Core.")
            or is_catalog_module(graph["modules"][module])
        )
    ]


def resolve_adapter(name: str, route: str, functions: dict[str, dict]) -> str | None:
    """Resolve an adapter declaration in the same module (or enclosing namespace) as `name`."""
    module = functions[name].get("module")
    if module:
        candidate = f"{module}.{route}"
        if candidate in functions:
            return candidate
    parts = name.split(".")
    for end in range(len(parts) - 1, 0, -1):
        candidate = ".".join(parts[:end]) + "." + route
        if candidate in functions:
            return candidate
    return None


def inspect_rules():
    graph = proof_layer()
    declarations = select_declarations(graph)
    module_by_decl = {
        name: graph["modules"][module]
        for name, kind, module in graph["decls"]
        if graph["kinds"][kind] == "def"
        and (
            name.startswith("RoFiscal.Core.")
            or is_catalog_module(graph["modules"][module])
        )
    }
    with tempfile.NamedTemporaryFile(mode="w") as names:
        names.write("\n".join(declarations))
        names.flush()
        result = subprocess.run(
            ["lake", "env", "lean", "../scripts/inspect_rules.lean"],
            cwd=ROOT / "lean-poc",
            env={**os.environ, "ROFISCAL_DECLARATIONS": names.name},
            text=True,
            stdout=subprocess.PIPE,
        )
    if result.returncode:
        raise RuntimeError(result.stdout)
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    for row in rows:
        if "name" in row and row["name"] in module_by_decl:
            row["module"] = module_by_decl[row["name"]]
    return rows


def catalog(rows):
    types = {
        row["type"]: {name: data["args"] for name, data in row["ctors"]}
        for row in rows
        if "type" in row
    }
    functions = {row["name"]: row for row in rows if "name" in row}
    coverage = {}
    for filename in ("entries.tsv", "exports.tsv"):
        with (RULES / filename).open() as source:
            for row in csv.DictReader(source, delimiter="\t"):
                name = row["declaration"]
                if name in coverage:
                    raise ValueError(f"Duplicate rule disposition for {name}")
                coverage[name] = row["coverage"]
    for name, route in coverage.items():
        if route == "private proof check":
            if name in functions:
                raise ValueError(f"Revisit newly public declaration {name}")
        elif name not in functions:
            raise ValueError(f"Missing Lean declaration {name}")
        elif route in {
            "evalIoss",
            "evalPrescriptionOutcome",
            "evalConsolidatedGroupTax",
        }:
            adapter = resolve_adapter(name, route, functions)
            if adapter is None or name not in functions[adapter]["deps"]:
                raise ValueError(f"Review the {route} adapter for {name}")
        elif route not in {
            "catalog",
            "dedicated",
            "internal",
            "worked example",
            "source metadata",
            "adapter reference",
            "polymorphic list map",
        }:
            raise ValueError(f"Unknown disposition for {name}")
    # Keep one shortest, reproducible path back to a real chat calculation for
    # every helper. A definition called solely by a proof fixture is not covered.
    roots = sorted(
        name
        for name, route in coverage.items()
        if route in {"catalog", "dedicated", "adapter reference"}
    )
    paths = {name: (name,) for name in roots}
    queue = deque(roots)
    while queue:
        caller = queue.popleft()
        for name in sorted(functions[caller]["deps"]):
            if name in functions and name not in paths:
                paths[name] = paths[caller] + (name,)
                queue.append(name)
    # Include the additional fiscal bridges and worked examples selected by inspect_rules.
    # Core provides shared types and primitives, outside the fiscal calculation catalog.
    public = {name for name in functions if not name.startswith("RoFiscal.Core.")}
    if new := public - paths.keys() - coverage.keys():
        raise ValueError(
            f"Classify these public Lean definitions in exports.tsv: {sorted(new)}"
        )
    dependencies = "declaration\tcaller\tcalculation\n" + "".join(
        f"{name}\t{paths[name][-2]}\t{paths[name][0]}\n"
        for name in sorted(public.intersection(paths) - set(roots))
    )
    rules = {
        name: functions[name]["signature"]
        for name, route in coverage.items()
        if route == "catalog"
    }
    modules = {}
    for name in rules:
        module = functions[name].get("module")
        if not module:
            raise ValueError(f"Missing declaring module for catalog rule {name}")
        modules[name] = module
    constructors = {}

    def visit(ty):
        for name in re.findall(r"[\w.]+", ty):
            if (
                name in types
                and name not in constructors
                and not name.endswith(".Verdict")
            ):
                constructors[name] = types[name]
                for fields in types[name].values():
                    for _, arg in fields:
                        visit(arg)

    for signature in rules.values():
        for _, arg in signature["args"]:
            visit(arg)
        visit(signature["out"])
    return {"rules": rules, "modules": modules, "constructors": constructors}, dependencies


def build_catalog(*, check: bool):
    data, dependencies = catalog(inspect_rules())
    content = (
        "{\n"
        + ",\n".join(
            f'  "{section}": {{\n'
            + ",\n".join(
                f'    "{name}": {json.dumps(value, ensure_ascii=False)}'
                for name, value in sorted(items.items())
            )
            + "\n  }"
            for section, items in data.items()
        )
        + "\n}\n"
    )
    for filename, generated in (
        ("types.json", content),
        ("dependencies.tsv", dependencies),
    ):
        target = RULES / filename
        if check:
            if not target.is_file() or target.read_text() != generated:
                raise SystemExit(
                    f"Regenerate {filename} with python -m scripts.build_rule_catalog"
                )
        else:
            target.write_text(generated)
    print(
        f"{len(data['rules'])} calculations, {len(data['constructors'])} related Lean types"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    build_catalog(check=parser.parse_args().check)
