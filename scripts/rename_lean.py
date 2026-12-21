# ABOUTME: Applies a reviewed rename map to Lean sources, the rule catalog and every text that names a Lean declaration.
# ABOUTME: Proves afterwards that compiled signatures, the proof graph and the public keys differ by the map alone.
"""Run from the repository root with Lean built (cd lean && lake build RoFiscal rofiscal).

    python -m scripts.rename_lean plan MAP      # say what would change and what blocks it, write nothing
    python -m scripts.rename_lean apply MAP     # record the compiled state, then rewrite
    python -m scripts.rename_lean verify MAP    # build, regenerate the catalog tables, compare with the record

MAP is a tab-separated table with the header `kind old new`, one row per name.

    module                RoFiscal.Old.Subject                RoFiscal.Area.Subject   moves the file, rewrites imports and paths
    namespace             RoFiscal.Old.Subject                RoFiscal.Area.Subject   renames every declaration under it
    type                  RoFiscal.Old.Subject.SaleInput      SaleFacts               structure or inductive
    constructor           RoFiscal.Old.Subject.SaleKind.b2b   businessToBusiness
    field                 RoFiscal.Old.Subject.SaleInput.amt  amountBani
    function              RoFiscal.Old.Subject.computeSale    evalSale                def, abbrev or instance
    theorem               RoFiscal.Old.Subject.sale_gold_ok   sale_total_le_price
    parameter             RoFiscal.Old.Subject.evalSale.amt   amountBani              function parameter
    constructor_argument  RoFiscal.Old.Subject.SaleKind.b2b.x amountBani              inductive constructor argument

A declaration or binder row gives the new last component only, so a row cannot move a declaration to
another namespace or a binder to another owner. A module that is also a namespace needs both rows,
with the same new name.

How references are found. In Lean sources, from the reference tables Lean writes next to each compiled
module (.ilean): for every identifier the elaborator resolved, the constant and the exact source range.
A token is rewritten only when Lean itself resolved it to a renamed constant, so a field and a local
variable of the same spelling are told apart. `import`, `namespace`, `end` and `open` name no constant
and are read as commands. Outside Lean there is no resolver. There a fully qualified name, a module path,
a calculation ID and a field key of the catalog (whole, or its leading or trailing components) are
rewritten wherever they stand. So is the end of a module path such as `Old/Subject`, when one module ends
so and the directories above it stay. A bare short name is rewritten only when every declaration that carries it
gets the same new name and it is a compound identifier. A plain word such as `duty` is read as a name only
where it is written as one: a whole JSON value or table cell, between quotes or backticks, after a dot or
before `:=`. Each such place is listed with file, line and column and blocks `apply` until a placements
file settles it: the listed lines with one more column, `rename` or `keep`. JSON under a typed field key
is the exception: there the catalog says which enum the value belongs to, so it is renamed without review.
Python is read in its string literals and comments. A keyword argument that spells a field key or the end
of one is listed for review too, because a program can turn keyword names into keys.

Limits. Function parameters and inductive constructor arguments are not in .ilean; when the map
includes `parameter` or `constructor_argument` rows, `scripts/find_binders.lean` elaborates only
their defining modules and referencing files with named arguments via Lean's InfoTree to locate every
binder, shadowed local reference, struct-literal pun, and named call or pattern argument (`(arg := ...)`).
A name inside a Lean string literal is reported, never rewritten. A name that a macro builds is not
seen. `verify` is the judge of both: a missed or wrong rewrite fails the build or the comparison. A
Python class, variable or attribute that has the spelling of a Lean name is a Python name and is
neither rewritten nor listed.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import tokenize
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from app.backend import corpus  # noqa: E402

LEAN = corpus.LEAN.resolve()
BUILD = LEAN / ".lake/build"
RULES = ROOT / "app/backend/rules"
STATE = LEAN / ".lake/rename"
DISPOSITIONS = (RULES / "entries.tsv", RULES / "exports.tsv")
GENERATED = (RULES / "types.json", RULES / "dependencies.tsv")

COMPONENT = r"[A-Za-z_][A-Za-z0-9_'!?]*"
NAME = re.compile(rf"{COMPONENT}(?:\.{COMPONENT})*")
QUALIFIED = re.compile(rf"RoFiscal(?:\.{COMPONENT})+")
TEXT_TOKEN = re.compile(
    rf"(?<![A-Za-z0-9_'])(?:RoFiscal(?:/{COMPONENT})+(?:\.[a-z]+)?|{COMPONENT}(?:\.{COMPONENT})*)"
)
STRING = r'"[^"\\]*(?:\\.[^"\\]*)*"'
JSON_TOKEN = re.compile(STRING + r"|[{}\[\]]")
TYPE_TOKEN = re.compile(" @?" + STRING)
KEY_COLON = re.compile(r"\s*:")
COMPOUND = re.compile(r"^(?=.*[a-z_]).+[A-Z0-9_]")
IMPORT = re.compile(rf"^(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?({NAME.pattern})", re.M)
COMMAND = re.compile(
    r"^[ \t]*(?:(?:noncomputable|public|private)[ \t]+)*(namespace|section|mutual|end)\b[ \t]*([^\s]*)"
    r"|\b(open|export)\b[ \t]+([^\n]*)",
    re.M,
)
BACKTICKS = re.compile(r"`[^`\n]*`")

MAP_KINDS = (
    "module",
    "namespace",
    "type",
    "constructor",
    "field",
    "function",
    "theorem",
    "parameter",
    "constructor_argument",
)
BINDER_KINDS = ("parameter", "constructor_argument")
PARAMETER_OWNER_KINDS = {"def", "abbrev"}
COMPILED_KINDS = {
    "type": {"structure", "inductive"},
    "constructor": {"ctor"},
    "field": {"field"},
    "function": {"def", "abbrev", "instance", "opaque"},
    "theorem": {"theorem"},
}
TEXT_SUFFIXES = {
    ".py", ".lean", ".js", ".mjs", ".html", ".md", ".txt", ".json", ".jsonl", ".tsv", ".csv",
    ".sh", ".yml", ".yaml", ".toml", ".jsonc", ".css", ".sql",
}
PROSE_SUFFIXES = {".md", ".txt", ".html"}


@dataclass(frozen=True)
class Row:
    kind: str
    old: str
    new: str


@dataclass(frozen=True)
class Hit:
    """A reference the tool will not rewrite on its own. A reviewer settles it in the placements file."""

    path: str
    line: int
    column: int
    token: str
    why: str
    file: Path | None = None
    span: tuple = ()
    renamed: str | None = None  # what to write when the reviewer says rename, None when the tool cannot tell
    kept: str | None = None  # what to write when the reviewer says keep, None to leave the text as it is

    @property
    def place(self):
        return (self.path, self.line, self.column, self.token)


@dataclass
class Tree:
    """One git repository whose text names Lean declarations."""

    root: Path
    label: str = ""  # prefix of its paths in reports and placements
    skip: tuple[str, ...] = ()  # historical records and sources that never change
    qualified_only: tuple[str, ...] = ()  # law data: only fully qualified names and module paths
    columns: dict = field(default_factory=dict)  # table -> the columns that hold Lean names, where others hold none

    def shown(self, path):
        return self.label + str(path.relative_to(self.root))


LAW = Tree(
    ROOT,
    skip=(
        "reports/",
        "provenance/",
        "references/",
        "data/raw/",
        "lean/.lake/",
        "consolidation/maps/",
        "scripts/rename_lean.py",
        "scripts/build_rename_map.py",
    ),
    qualified_only=("data/",),
    columns={"app/backend/rules/entries.tsv": ("declaration",), "app/backend/rules/exports.tsv": ("declaration",)},
)


class Names:
    """The rename map, answering the new name of any Lean name by its renamed prefixes."""

    def __init__(self, rows):
        self.rows = rows
        self.modules = {row.old: row.new for row in rows if row.kind == "module"}
        self.namespaces = {row.old: row.new for row in rows if row.kind == "namespace"}
        self.last = {row.old: row.new for row in rows if row.kind in COMPILED_KINDS}
        self.binders = {row.old: row.new for row in rows if row.kind in BINDER_KINDS}
        self.binder_kinds = {row.old: row.kind for row in rows if row.kind in BINDER_KINDS}
        self._memo = {}

    def name(self, old):
        if old in self._memo:
            return self._memo[old]
        if old.startswith("_private.") and ".0." in old:
            # Lean private names carry the module and the user name separately.
            module, user = old.removeprefix("_private.").split(".0.", 1)
            new = f"_private.{self.modules.get(module, module)}.0.{self.name(user)}"
        elif old in self.namespaces:
            new = self.namespaces[old]
        else:
            parent, dot, last = old.rpartition(".")
            last = self.last.get(old, last)
            new = self.name(parent) + "." + last if dot else last
        self._memo[old] = new
        return new

    def binder(self, old):
        """The new qualified name of a parameter or constructor argument (including Prod descendants), or of any declaration."""
        if old in self.binders:
            parent, _, _ = old.rpartition(".")
            return self.name(parent) + "." + self.binders[old]
        if self.binders:
            head, tail = old, []
            while "." in head:
                parent, _, last = head.rpartition(".")
                if last not in ("first", "second"):
                    break
                tail.append(last)
                head = parent
                if head in self.binders:
                    owner, _, _ = head.rpartition(".")
                    return self.name(owner) + "." + self.binders[head] + "." + ".".join(reversed(tail))
        return self.name(old)

    def derive(self, old, new):
        """Adds the name of a declaration that Lean generates from a renamed one."""
        self.namespaces[old] = new
        self._memo.clear()

    def qualified(self, old):
        """The new spelling of a fully qualified token, which may name a module, declaration or binder."""
        new = self.binder(old)
        return self.modules.get(old, old) if new == old else new


def read_map(path):
    rows = []
    with Path(path).open(encoding="utf-8", newline="") as source:
        reader = csv.DictReader(source, delimiter="\t")
        if reader.fieldnames != ["kind", "old", "new"]:
            raise ValueError(f"{path}: the header must be kind, old, new separated by tabs")
        for row in reader:
            rows.append(Row(row["kind"], row["old"], row["new"]))
    return Names(rows)


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def read_json(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as source:
        return json.load(source, object_pairs_hook=unique)


# --- The compiled state -------------------------------------------------------------------------


def require_current_build():
    if subprocess.run(["lake", "--no-build", "--quiet", "build", "RoFiscal"], cwd=LEAN).returncode:
        raise ValueError("build the current sources first with (cd lean && lake build RoFiscal rofiscal)")


def compiled_declarations():
    """Every RoFiscal constant of the compiled environment by kernel name: kind, module, type and dependencies."""
    rows = {}
    cmd = ["lake", "env", "lean", "../scripts/export_lean_types.lean"]
    env = {**os.environ, "ROFISCAL_MODULE_DECLS": "1"}
    with subprocess.Popen(cmd, cwd=LEAN, env=env, stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            try:
                row = json.loads(line)
            except ValueError as exc:
                raise ValueError(f"Lean exporter: {line.decode().strip()}") from exc
            name = row.pop("kernel_name", row["name"])
            del row["name"]
            if name in rows:
                raise ValueError(f"duplicate kernel declaration {name}")
            rows[name] = row
        if proc.wait() or not rows:
            raise ValueError("Lean type export failed or produced no declarations")
    return rows


def user_name(kernel):
    return kernel.split(".0.", 1)[1] if kernel.startswith("_private.") and ".0." in kernel else kernel


def proof_graph():
    graph = corpus.proof_layer()
    identities = [(graph["modules"][module], name) for name, _, module in graph["decls"]]
    nodes = unique(
        (f"{module}:{name}", [graph["kinds"][kind], module, name])
        for (module, name), (_, kind, _) in zip(identities, graph["decls"], strict=True)
    )
    endpoints = iter(graph["edges"])
    edges = sorted(
        [[identities[i][0], identities[i][1]], [identities[j][0], identities[j][1]]]
        for i, j in zip(endpoints, endpoints, strict=True)
    )
    return {"nodes": nodes, "edges": edges}


def mutant_status(nodes):
    from scripts import audit_full

    targets = {}
    for kind, module, name in nodes.values():
        if kind == "theorem":
            targets.setdefault((module, name.split(".")[-1]), []).append(name)

    def status(spec):
        path = audit_full.LEAN_DIR / spec["file"]
        source = path.read_text(encoding="utf-8") if path.is_file() else ""
        return {
            "file": spec["file"],
            "module": spec["target_module"],
            "count": source.count(spec["old"]),
            "expected_failure": spec["expected_failure"],
            "targets": targets.get((spec["target_module"], spec["expected_failure"]), []),
        }

    return unique((spec["id"], status(spec)) for spec in audit_full.MUTANTS)


def table(path):
    with path.open(encoding="utf-8", newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))


def catalog_references():
    """The Lean names each catalog file holds, as written."""
    refs = {path.name: [row["declaration"] for row in table(path)] for path in DISPOSITIONS}
    for filename in ("terms.json", "defaults.json"):
        refs[filename] = list(read_json(RULES / filename))
    types_data = read_json(RULES / "types.json")
    modules = types_data.pop("modules", {})
    rules_sigs = [
        [
            "rule",
            rule_name,
            sig["args"],
            sorted([k, v] for k, v in sig.get("defaults", {}).items()),
            sig["out"],
        ]
        for rule_name, sig in sorted(types_data.get("rules", {}).items())
    ]
    ctor_sigs = [
        ["ctor", type_name, ctor_name, args]
        for type_name, ctors in sorted(types_data.get("constructors", {}).items())
        for ctor_name, args in sorted(ctors.items())
    ]
    refs["types.json"] = QUALIFIED.findall(json.dumps(types_data, sort_keys=True, ensure_ascii=False))
    refs = {key: sorted(items) for key, items in refs.items()}
    refs["types.json:modules"] = sorted([decl, module] for decl, module in modules.items())
    refs["types.json:signatures"] = rules_sigs + ctor_sigs
    refs["dependencies.tsv"] = [[row["declaration"], row["caller"], row["calculation"]] for row in table(RULES / "dependencies.tsv")]
    return refs


def public_positions():
    """Every calculation ID and field key of the catalog, with the Lean name behind each component of the key."""
    from app.backend.rules import contract

    def walk(position, components):
        head = contract.parts(position.ty)[0]
        if head in ("Proof", "Function", contract.WORK_CALENDAR):
            return
        if head in ("List", "Option", contract.VERDICT):
            yield from walk(position.inner(), components)
            return
        constructors = contract.choices(position.ty)
        tags = [ctor for ctor in constructors if ctor != position.ty + ".mk"]
        yield position, components, tags
        if (
            head.rsplit(".", 1)[-1] in contract.DATES
            or head in (contract.RATIO, contract.BNR)
            or head.endswith(".CivilMonth")
        ):
            return
        for ctor, fields in constructors.items():
            parent, tag = ctor.rsplit(".", 1)
            base = components if tag == "mk" else [*components, [tag, ctor]]
            for child, (name, _) in zip(position.children(ctor), fields, strict=True):
                if child.ty != position.ty:
                    yield from walk(child, [*base, [name, None if parent in ("Sum", "Prod") else child.ref]])

    rows = []
    for rule, full in contract.NAMES.items():
        lean_rule = full.rsplit(".", 1)[1]
        expected = [position.path for position in contract.words(rule)]
        found = []
        roots = [
            (
                contract.Position(full + "." + key, lean_rule + "_" + key, ty, contract.to_snake_case(key)),
                [[lean_rule, full], [key, full + "." + key]],
            )
            for key, ty in contract.RULES[full]["args"]
        ]
        roots.append((contract.output(rule), [[lean_rule, full], ["answer", None]]))
        for root, components in roots:
            for position, parts, tags in walk(root, components):
                if "_".join(text for text, _ in parts) != position.path:
                    raise ValueError(f"{position.path}: the key does not follow from its components")
                found.append(position.path)
                unit = f"_{position._key_suffix}" if position._key_suffix else ""
                rows.append({"parts": parts, "unit": unit, "tags": tags, "type": position.ty})
        if found != expected:
            raise ValueError(f"{rule}: the catalog walks other positions than this tool")
    return rows


def snapshot():
    declarations = compiled_declarations()
    graph = proof_graph()
    return {
        "version": 7,
        "declarations": declarations,
        "graph": graph,
        "mutants": mutant_status(graph["nodes"]),
        "catalog": catalog_references(),
        "public": public_positions(),
    }


def write_snapshot(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(path, "wt", encoding="utf-8") as out:
        json.dump(data, out, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def summary(data):
    graph = data["graph"]
    return (
        f"{len(data['declarations'])} declarations, {len(graph['nodes'])} graph nodes, "
        f"{len(graph['edges'])} edges, {len(data['mutants'])} mutants, {len(data['public'])} public keys"
    )


# --- What the map means for this repository ---------------------------------------------------


class World:
    """The compiled names the map is read against."""

    def __init__(self, names, declarations):
        self.names = names
        self.kinds = {}
        self.source_modules = {}
        self.used_consts = {}
        self.user_binders = defaultdict(list)  # user_name -> [(module, kind, binders, is_struct_ctor)]
        for kernel, row in declarations.items():
            self.kinds[kernel] = row["kind"]
            self.source_modules[kernel] = row.get("module", "")
            if row["kind"] == "field":
                self.used_consts[user_name(kernel)] = set(row.get("used_consts", ()))
            if "binders" in row:
                self.user_binders[user_name(kernel)].append(
                    (row.get("module", ""), row["kind"], row["binders"], bool(row.get("is_struct_ctor")))
                )
        self.users = {user_name(kernel) for kernel in declarations}
        self.namespaces = set()
        for name in self.users:
            while "." in name:
                name = name.rpartition(".")[0]
                if name in self.namespaces:
                    break
                self.namespaces.add(name)
        self.module_files = {
            ".".join(path.resolve().relative_to(LEAN).with_suffix("").parts): path.resolve()
            for path in corpus.lean_files()
        }
        self.module_tails = defaultdict(set)  # `Old/Subject`, the end of a module path -> the modules that end so
        for module in self.module_files:
            parts = module.split(".")
            for depth in range(2, len(parts)):
                self.module_tails["/".join(parts[-depth:])].add(module)
        self.by_last = defaultdict(set)
        self.changing = set()  # short names that at least one renamed declaration, namespace or module carries
        self.public = None

    def index(self, declared):
        """Indexes what a short name in text could mean: a written declaration, a namespace or a module."""
        for name in declared | self.namespaces | set(self.module_files):
            self.by_last[name.rsplit(".", 1)[-1]].add(name)
            if self.new(name) != name:
                self.changing.add(name.rsplit(".", 1)[-1])

    def new(self, entity):
        new = self.names.binder(entity)
        return self.names.modules.get(entity, entity) if new == entity else new


def is_case_only_move(old_path, new_path):
    """True when `old_path` and `new_path` name the same path differing only in letter case."""
    if str(old_path) == str(new_path):
        return False
    if str(old_path).lower() == str(new_path).lower():
        return True
    return old_path.exists() and new_path.exists() and os.path.samefile(old_path, new_path)


def problems(names, world):
    """Why the map cannot be applied as written."""
    user_kinds = defaultdict(set)
    for kernel, kind in world.kinds.items():
        user_kinds[user_name(kernel)].add(kind)
    for row in names.rows:
        if row.kind not in MAP_KINDS:
            yield f"{row.old}: unknown kind {row.kind!r}, expected one of {', '.join(MAP_KINDS)}"
            continue
        if row.kind in ("module", "namespace"):
            if not QUALIFIED.fullmatch(row.old) or not QUALIFIED.fullmatch(row.new):
                yield f"{row.kind} {row.old}: both names must be full RoFiscal paths"
            elif row.old == row.new:
                yield f"{row.kind} {row.old}: the new name equals the old one"
        elif not re.fullmatch(COMPONENT, row.new):
            yield f"{row.kind} {row.old}: the new name {row.new!r} must be one component without dots"
        elif row.new == row.old.rsplit(".", 1)[-1]:
            yield f"{row.kind} {row.old}: the new name equals the old one"
        if row.kind == "module":
            source = world.module_files.get(row.old)
            if source is None:
                yield f"module {row.old}: no such file under {LEAN.name}"
            target = LEAN / (row.new.replace(".", "/") + ".lean")
            same_file = source is not None and is_case_only_move(source, target)
            if target.exists() and not same_file and row.new not in names.modules:
                yield f"module {row.old}: {target.relative_to(ROOT)} already exists"
            if (row.old in world.namespaces or row.old in world.users) and names.namespaces.get(row.old) != row.new:
                yield f"module {row.old}: it is a namespace too, add a namespace row with the same new name"
        elif row.kind == "namespace":
            if row.old in world.users:
                yield f"namespace {row.old}: it is a declaration, use a type row"
            elif row.old not in world.namespaces:
                yield f"namespace {row.old}: no declaration lives under it"
            if row.old in world.module_files and names.modules.get(row.old) != row.new:
                yield f"namespace {row.old}: it is a module too, add a module row with the same new name"
        elif row.kind in BINDER_KINDS:
            owner, dot, arg = row.old.rpartition(".")
            if not dot or not QUALIFIED.fullmatch(row.old):
                yield f"{row.kind} {row.old}: must be a qualified owner followed by the argument name"
                continue
            entries = world.user_binders.get(owner, [])
            if row.kind == "parameter":
                matching = [entry for entry in entries if entry[1] in COMPILED_KINDS["function"]]
                if not matching:
                    yield f"{row.kind} {row.old}: no such function {owner} in the compiled RoFiscal"
                elif len(matching) > 1:
                    yield f"{row.kind} {row.old}: {owner} is defined in several modules"
                elif matching[0][1] not in PARAMETER_OWNER_KINDS:
                    yield f"{row.kind} {row.old}: cannot rename parameter of {matching[0][1]} {owner} (body/binder verification only covers def and abbrev)"
                else:
                    binders = matching[0][2]
                    count = binders.count(arg)
                    if count == 0:
                        yield f"{row.kind} {row.old}: {owner} has no parameter {arg!r} (has {binders})"
                    elif count > 1:
                        yield f"{row.kind} {row.old}: {owner} has {count} parameters named {arg!r}"
            else:
                matching = [entry for entry in entries if entry[1] == "ctor"]
                if not matching:
                    yield f"{row.kind} {row.old}: no such constructor {owner} in the compiled RoFiscal"
                elif len(matching) > 1:
                    yield f"{row.kind} {row.old}: {owner} is defined in several modules"
                elif matching[0][3]:
                    owner_type = owner.rpartition(".")[0]
                    yield f"{row.kind} {row.old}: {owner} is a structure constructor, use a field row ({owner_type}.{arg})"
                else:
                    binders = matching[0][2]
                    count = binders.count(arg)
                    if count == 0:
                        yield f"{row.kind} {row.old}: {owner} has no argument {arg!r} (has {binders})"
                    elif count > 1:
                        yield f"{row.kind} {row.old}: {owner} has {count} arguments named {arg!r}"
        else:
            kinds = user_kinds.get(row.old)
            if not kinds:
                yield f"{row.kind} {row.old}: no such declaration in the compiled RoFiscal"
            elif not kinds & COMPILED_KINDS[row.kind]:
                yield f"{row.kind} {row.old}: Lean compiled it as {', '.join(sorted(kinds))}"
    for old, count in Counter((row.kind == "module", row.kind in BINDER_KINDS, row.old) for row in names.rows).items():
        if count > 1:
            yield f"{old[2]}: {count} rows rename it"
    binder_owners = defaultdict(list)
    for row in names.rows:
        if row.kind in BINDER_KINDS:
            owner, _, arg = row.old.rpartition(".")
            binder_owners[(row.kind, owner)].append((arg, row.new))
    for (kind, owner), renames in sorted(binder_owners.items()):
        entries = [
            entry
            for entry in world.user_binders.get(owner, [])
            if (entry[1] in PARAMETER_OWNER_KINDS if kind == "parameter" else entry[1] == "ctor" and not entry[3])
        ]
        if len(entries) != 1:
            continue
        binders = entries[0][2]
        mapped = [names.binders.get(f"{owner}.{b}", b) for b in binders]
        counts = Counter(mapped)
        for arg, new in renames:
            if counts[new] > 1:
                yield f"collision: {kind} {owner}.{arg} -> {new} collides with another binder of {owner}"
    owners = defaultdict(list)
    for kernel in world.kinds:
        owners[names.name(kernel)].append(kernel)
    collisions = {new: olds for new, olds in owners.items() if len(olds) > 1}
    for new, olds in sorted(collisions.items()):
        # The names Lean generates under two colliding declarations collide too and add nothing.
        if not any(user_name(new).startswith(other + ".") for other in collisions):
            yield f"collision: {' and '.join(sorted(olds))} would both be named {new}"
    targets = Counter(names.modules.get(module, module) for module in world.module_files)
    for module, count in sorted(targets.items()):
        if count > 1:
            yield f"collision: {count} modules would be named {module}"


# --- Edits ---------------------------------------------------------------------------------------


class Plan:
    def __init__(self):
        self.edits = defaultdict(dict)  # file -> {(start, end): new text}
        self.hits = []
        self.counts = Counter()  # (file kind, what) -> rewrites
        self.short = []  # short names rewritten in text, for review
        self.moves = {}

    def put(self, path, start, end, new, kind, shown):
        known = self.edits[path].get((start, end))
        if known is None:
            self.edits[path][(start, end)] = new
            self.counts[kind] += 1
        elif known != new:
            self.hits.append(Hit(*shown, f"two rewrites disagree: {known} and {new}"))


def utf16_offset(line, units):
    """The index in `line` of a column that Lean counts in UTF-16 code units."""
    if line.isascii():
        return units
    count = 0
    for index, char in enumerate(line):
        if count >= units:
            return index
        count += 2 if ord(char) > 0xFFFF else 1
    return len(line)


def respell(token, old, names):
    """The new spelling of a source token that Lean resolved to `old`, None when the token does not spell that name."""
    lead = token[: len(token) - len(token.lstrip("@."))]
    body = token[len(lead) :]
    root = "_root_." if body.startswith("_root_.") else ""
    body = body[len(root) :]
    if not NAME.fullmatch(body):
        return None
    parts, old_parts = body.split("."), old.split(".")
    if len(parts) > len(old_parts) or parts != old_parts[-len(parts) :]:
        # Handle `export`-aliased qualified references (e.g. `TitleVII_Gold.decl` resolving to `VATSpecial_Gold.decl`).
        if len(parts) >= 2 and parts[-1] == old_parts[-1]:
            return lead + root + names.name(old)
        return None
    new = names.name(old)
    outer = ".".join(old_parts[: -len(parts)])
    outer_new = names.name(outer) if outer else ""
    if not outer_new:
        spelled = new
    elif new.startswith(outer_new + "."):
        spelled = new[len(outer_new) + 1 :]
    else:
        spelled = new
    return lead + root + spelled


def line_starts(text):
    starts = [0]
    for match in re.finditer("\n", text):
        starts.append(match.end())
    return starts


def locate(starts, offset):
    import bisect

    line = bisect.bisect_right(starts, offset) - 1
    return line + 1, offset - starts[line] + 1


def byte_to_char_offsets(text):
    """Maps UTF-8 byte offsets of `text` to Python character indices."""
    mapping = {}
    byte_pos = 0
    for char_pos, ch in enumerate(text):
        mapping[byte_pos] = char_pos
        byte_pos += len(ch.encode("utf-8"))
    mapping[byte_pos] = len(text)
    return mapping


def find_binders(targets, files, *, cwd=LEAN, script=None):
    """Runs scripts/find_binders.lean on `files` for `targets` and returns its parsed occurrence records."""
    script_path = Path(script) if script is not None else (ROOT / "scripts/find_binders.lean")
    request = {"targets": targets, "files": files}
    with tempfile.NamedTemporaryFile(mode="w", suffix=".json", encoding="utf-8", delete=False) as req_file:
        json.dump(request, req_file, ensure_ascii=False)
        req_path = Path(req_file.name)
    try:
        env = {**os.environ, "ROFISCAL_BINDER_REQUEST": str(req_path)}
        proc = subprocess.run(
            ["lake", "env", "lean", str(script_path)],
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode:
            detail = (proc.stderr or proc.stdout).strip()
            raise ValueError(f"Lean binder locator failed:\n{detail}")
        rows = []
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            try:
                rows.append(json.loads(line))
            except ValueError as exc:
                raise ValueError(f"Lean binder locator: {line}") from exc
        return rows
    finally:
        req_path.unlink(missing_ok=True)


def plan_binders(names, world, plan, const_files):
    """Rewrites function parameters and inductive constructor arguments via Lean's InfoTree."""
    targets = []
    files_by_path = {}
    path_to_module = {path: mod for mod, path in world.module_files.items()}
    for old, new in sorted(names.binders.items()):
        owner, _, arg = old.rpartition(".")
        kind = names.binder_kinds[old]
        targets.append({"owner": owner, "arg": arg, "kind": kind})
        entries = [
            entry
            for entry in world.user_binders.get(owner, [])
            if (entry[1] in PARAMETER_OWNER_KINDS if kind == "parameter" else entry[1] == "ctor" and not entry[3])
        ]
        if len(entries) == 1:
            module = entries[0][0]
            if module in world.module_files:
                path = world.module_files[module]
                files_by_path[path] = module
        named_re = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(arg)}\s*:=")
        for path in sorted(const_files.get(owner, ())):
            if path in files_by_path or not path.is_file():
                continue
            # Another module can only name a foreign parameter or constructor argument with `(arg := ...)`.
            if named_re.search(corpus.strip_comments(path.read_text(encoding="utf-8"))):
                if path in path_to_module:
                    module = path_to_module[path]
                elif path.is_relative_to(LEAN):
                    module = ".".join(path.relative_to(LEAN).with_suffix("").parts)
                else:
                    module = path.stem
                files_by_path[path] = module
    if not targets or not files_by_path:
        return
    file_specs = [
        {"module": module, "path": str(path.relative_to(LEAN)) if path.is_relative_to(LEAN) else str(path)}
        for path, module in sorted(files_by_path.items())
    ]
    occurrences = find_binders(targets, file_specs)
    cache = {}
    found_binders = set()
    for occ in occurrences:
        occ_path = Path(occ["path"])
        path = occ_path if occ_path.is_absolute() else LEAN / occ_path
        if path not in cache:
            text = path.read_text(encoding="utf-8")
            shown = LAW.shown(path) if path.is_relative_to(ROOT) else path.name
            cache[path] = (text, line_starts(text), byte_to_char_offsets(text), shown)
        text, starts, b2c, shown = cache[path]
        start, end = b2c[occ["start"]], b2c[occ["stop"]]
        owner, arg, role = occ["owner"], occ["arg"], occ["role"]
        old = f"{owner}.{arg}"
        new = names.binders[old]
        if text[start:end] != arg:
            place = (shown, *locate(starts, start), text[start:end])
            plan.hits.append(Hit(*place, f"binder locator matched {text[start:end]!r}, expected {arg!r}"))
            continue
        if role == "binder":
            found_binders.add(old)
        place = (shown, *locate(starts, start), arg)
        punned_field = occ.get("punned_field")
        if punned_field:
            field_new = names.name(punned_field).rsplit(".", 1)[-1]
            replacement = new if field_new == new else f"{field_new} := {new}"
            existing = plan.edits.get(path, {}).get((start, end))
            if existing is not None and existing == field_new and replacement != field_new:
                plan.edits[path][(start, end)] = replacement
                plan.counts["Lean source", "binder pun"] += 1
            else:
                plan.put(path, start, end, replacement, ("Lean source", "binder pun"), place)
        else:
            plan.put(path, start, end, new, ("Lean source", f"binder {role}"), place)
    for old in sorted(names.binders):
        if old not in found_binders:
            plan.hits.append(Hit(old, 0, 0, old.rpartition(".")[2], "no binder declaration found in Lean source"))


def plan_centered_dot_refs(path, text, code, names, world, plan):
    """Rewrites unambiguous dotted references inside `(· ...)` centered-dot lambdas whose `.ilean` spans Lean drops."""
    if "·" not in code:
        return
    # Collect short names where every declaration carrying the short name maps to the same new leaf.
    dotted_target = {}
    for row in names.rows:
        if row.kind in ("constructor", "field"):
            short = row.old.rsplit(".", 1)[-1]
            if short in dotted_target:
                continue
            owners = world.by_last.get(short, set()) | {row.old}
            targets = {names.name(owner).rsplit(".", 1)[-1] for owner in owners}
            if len(targets) == 1 and next(iter(targets)) != short:
                dotted_target[short] = next(iter(targets))
    if not dotted_target:
        return
    starts = line_starts(text)
    shown = LAW.shown(path)
    existing = plan.edits.get(path, {})
    # Find minimal balanced `(...)` regions containing `·` and scan them for `.token`.
    stack = []
    regions = []
    for idx, ch in enumerate(code):
        if ch == "(":
            stack.append(idx)
        elif ch == ")" and stack:
            open_idx = stack.pop()
            if "·" in code[open_idx : idx + 1]:
                regions.append((open_idx, idx + 1))
    seen = set()
    for reg_start, reg_end in regions:
        for match in re.finditer(rf"(?<![A-Za-z0-9_'])\.({COMPONENT})", code[reg_start:reg_end]):
            tok = match.group(1)
            new_tok = dotted_target.get(tok)
            if not new_tok:
                continue
            s = reg_start + match.start()
            e = reg_start + match.end()
            if (s, e) in seen or any(not (e <= es or s >= ee) for es, ee in existing):
                continue
            seen.add((s, e))
            place = (shown, *locate(starts, s), "." + tok)
            plan.put(path, s, e, "." + new_tok, ("Lean source", "centered-dot reference"), place)


def plan_lean(names, world, plan):
    """Rewrites every token of a Lean source that Lean resolved to a renamed constant, and the commands that name none."""
    # Pre-derive structure parent projection fields (`Child.toOldParent` -> `Child.toNewParent`)
    # that Lean auto-generates for `structure Child extends OldParent`.
    renamed_types = defaultdict(list)
    for row in names.rows:
        if row.kind == "type":
            renamed_types[row.old.rsplit(".", 1)[-1]].append((row.old, row.new))
    if renamed_types:
        for field_name, used in world.used_consts.items():
            owner, dot, leaf = field_name.rpartition(".")
            if not dot or not leaf.startswith("to"):
                continue
            for old_type, new_type in renamed_types.get(leaf[2:], ()):
                if old_type in used:
                    names.derive(field_name, f"{names.name(owner)}.to{new_type}")
                    break
    declared = set()
    const_files = defaultdict(set)
    for ilean in sorted((BUILD / "lib/lean").rglob("*.ilean")):
        data = json.loads(ilean.read_bytes())
        path = LEAN / (data["module"].replace(".", "/") + ".lean")
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        lines, starts = text.split("\n"), line_starts(text)
        shown = LAW.shown(path)
        for key, ref in data["references"].items():
            constant = json.loads(key).get("c")
            if not constant:
                continue
            old = user_name(constant["n"])
            const_files[old].add(path)
            if ref["definition"]:
                declared.add(old)
            if names.name(old) == old:
                continue
            for span in ([ref["definition"]] if ref["definition"] else []) + ref["usages"]:
                if span[0] != span[2]:
                    continue
                line = lines[span[0]]
                start, end = utf16_offset(line, span[1]), utf16_offset(line, span[3])
                new = respell(line[start:end], old, names)
                if new is None:
                    plan.counts["Lean source", "reference that spells no name"] += 1
                elif new != line[start:end]:
                    place = (shown, span[0] + 1, start + 1, line[start:end])
                    plan.put(path, starts[span[0]] + start, starts[span[0]] + end, new, ("Lean source", "reference"), place)
    if names.binders:
        plan_binders(names, world, plan, const_files)
    world.index(declared)
    for module, path in world.module_files.items():
        text = path.read_text(encoding="utf-8")
        code = corpus.strip_comments(text)
        plan_centered_dot_refs(path, text, code, names, world, plan)
        plan_commands(path, text, code, names, world, plan)
        if module in names.modules:
            plan.moves[path] = LEAN / (names.modules[module].replace(".", "/") + ".lean")


def namespace_token(outer, ident, names):
    """The new spelling of a namespace written as `ident` inside the namespace `outer`."""
    new = names.name(outer + "." + ident if outer else ident)
    outer_new = names.name(outer) if outer else ""
    if not outer_new:
        return new
    return new[len(outer_new) + 1 :] if new.startswith(outer_new + ".") else None


def plan_commands(path, text, code, names, world, plan):
    """Rewrites import, namespace, end and open, which name modules and namespaces and no constant."""
    shown = LAW.shown(path)
    starts = line_starts(text)

    def put(start, old, new, what):
        if new is None:
            plan.hits.append(Hit(shown, *locate(starts, start), old, f"{what}: the new name leaves its enclosing namespace"))
        elif new != old:
            place = (shown, *locate(starts, start), old)
            plan.put(path, start, start + len(old), new, ("Lean source", what), place)

    for match in IMPORT.finditer(code):
        put(match.start(1), match[1], names.modules.get(match[1], match[1]), "import")
    stack = []
    for match in COMMAND.finditer(code):
        current = ".".join(name for kind, name, _ in stack if kind == "namespace")
        if match[1] == "namespace":
            new = namespace_token(current, match[2], names)
            put(match.start(2), match[2], new, "namespace")
            stack.append(("namespace", match[2], new))
        elif match[1] in ("section", "mutual"):
            stack.append((match[1], match[2] if match[1] == "section" else "", None))
        elif match[1] == "end":
            kind, name, new = stack.pop() if stack else ("", "", None)
            if name != match[2]:
                why = f"end {match[2]} does not close {kind} {name}, so the namespaces of this file are not known"
                plan.hits.append(Hit(shown, *locate(starts, match.start(1)), "end", why))
            elif kind == "namespace":
                put(match.start(2), match[2], new, "namespace")
        else:
            outer_parts = current.split(".") if current else []
            offset = match.start(4)
            for word in re.finditer(r"\S+", match[4]):
                if not NAME.fullmatch(word[0]) or word[0] in ("in", "hiding", "renaming"):
                    break
                found = set()
                for depth in range(len(outer_parts), -1, -1):
                    outer = ".".join(outer_parts[:depth])
                    full = outer + "." + word[0] if outer else word[0]
                    if full in world.namespaces:
                        spelled = namespace_token(outer, word[0], names)
                        found.add(spelled if spelled is not None else names.name(full))
                if len(found) == 1:
                    put(offset + word.start(), word[0], found.pop(), match[3])
                elif len(found) > 1:
                    plan.hits.append(
                        Hit(shown, *locate(starts, offset + word.start()), word[0], f"{match[3]}: several namespaces match")
                    )


def text_respell(token, world, plain, keys_only=False):
    """Reads one token outside Lean code: (new spelling, why it cannot be placed, the spelling a reviewer may choose).

    `plain` says whether a plain word that stands first in the token is read as a name at all.
    With `keys_only` the token is read as a field key or a part of one, never as a declaration.
    """
    names = world.names
    public = world.public
    if "." not in token and "/" not in token and "_" not in token and token not in world.changing:
        return None, None, None
    if "/" in token:
        *folders, last = token.split("/")
        stem, dot, extension = last.partition(".")
        module = ".".join([*folders, stem])
        if module in names.modules:
            return names.modules[module].replace(".", "/") + dot + extension, None, None
        return None, None, None
    if token.startswith("RoFiscal."):
        new = names.qualified(token)
        if new != token:
            return new, None, None
        if token not in world.users and token not in world.namespaces and token not in world.module_files:
            for row in names.rows:
                rest, target = row.old[len(token) :], world.new(row.old)
                if row.old.startswith(token) and not target.startswith(token):
                    return None, f"a prefix of the renamed {row.old}", target[: -len(rest)] if target.endswith(rest) else None
        return None, None, None
    if "." not in token and public:
        if token in public.keys:
            return public.keys[token], None, None
        starts = (token[:i] for i, c in enumerate(token) if c == "_" and token[:i] in public.selectors)
        selector = max(starts, key=len, default=None)
        if selector:
            stem = token.rstrip("_")
            if stem in public.prefixes:
                return public.prefixes[stem] + token[len(stem) :], None, None
            if public.selectors[selector] != selector:
                return public.selectors[selector] + token[len(selector) :], None, None
            return None, None, None
        tails = public.suffixes.get(token, ()) if "_" in token else ()
        if len(tails) == 1:
            return (None if token in tails else next(iter(tails))), None, None
        if tails:
            changed = tails - {token}
            return None, "the end of field keys that change and of field keys that stay", changed.pop() if len(changed) == 1 else None
    if keys_only:
        return None, None, None
    if "." in token:
        last = token.rsplit(".", 1)[-1]
        matches = {name for name in world.by_last.get(last, ()) if name == token or name.endswith("." + token)}
        if matches:
            depth = token.count(".") + 1
            targets = {".".join(world.new(name).split(".")[-depth:]) for name in matches}
            if len(targets) == 1:
                target = targets.pop()
                return (target if target != token else None), None, None
            return None, f"could be {', '.join(sorted(matches)[:4])}", None
    pieces, proposal, reasons = [], [], []
    for position, piece in enumerate(token.split(".")):
        matches = world.by_last.get(piece, ()) if piece in world.changing else ()
        targets = {world.new(name).rsplit(".", 1)[-1] for name in matches}
        if targets <= {piece} or (position == 0 and not plain and not COMPOUND.match(piece)):
            pieces.append(piece)
            proposal.append(piece)
        elif len(targets) == 1 and COMPOUND.match(piece):
            pieces.append(targets.pop())
            proposal.append(pieces[-1])
        else:
            changed = sorted(name for name in matches if world.new(name) != name)
            pieces.append(piece)
            proposal.append((targets - {piece}).pop() if len(targets - {piece}) == 1 else None)
            reasons.append(
                f"{piece} is a plain word, {changed[0]} carries it"
                if len(targets) == 1
                else f"{piece} names {changed[0]} and {len(matches) - len(changed)} declarations that keep it"
            )
    new = ".".join(pieces)
    if not reasons:
        return (new if new != token else None), None, None
    return (new if new != token else None), "; ".join(reasons), (None if None in proposal else ".".join(proposal))


OPEN_PREFIX = re.compile(r"\.(?![A-Za-z_])")


def moved_out(old, prefix, world):
    return old.startswith(prefix) and not world.new(old).startswith(prefix)


DIRECTORIES_BEFORE = re.compile(rf"((?:{COMPONENT}/)+)$")


def module_tail(text, low, match, world):
    """Reads `Old/Subject`, the end of a module path that a program completes with the directories above it."""
    first = match[0].split(".", 1)[0]
    directories = DIRECTORIES_BEFORE.search(text, max(low, match.start() - 200), match.start())
    if not directories or not re.fullmatch(r"(\.[a-z]+)?", match[0][len(first) :]):
        return None
    pieces = [*directories[1].rstrip("/").split("/"), first]
    for depth in range(len(pieces), 1, -1):
        tail = "/".join(pieces[-depth:])
        owners = world.module_tails.get(tail, ())
        moving = sorted(module for module in owners if world.names.modules.get(module, module) != module)
        if not moving:
            continue
        span = (match.start() + len(first) - len(tail), match.start() + len(first))
        old, new = moving[0].split("."), world.names.modules[moving[0]].split(".")
        base = len(old) - depth
        if len(owners) > 1:
            return *span, None, f"the end of the paths of {len(owners)} modules, and {moving[0]} moves", None
        if old[:base] != new[:base]:
            return *span, None, f"the end of the path of {moving[0]}, and the directories above it change too", None
        return *span, "/".join(new[base:]), None, None
    return None


NAME_BEFORE = re.compile(r"[\"'`\t\n]$|^$")
NAME_AFTER = re.compile(r"[\"'`\t\n]|\s*:=|$")


def respellings(text, low, high, world, *, prose=False, qualified_only=False, keys_only=False):
    """Yields (start, end, new spelling, reason, reviewer's spelling) for the tokens of text[low:high] that name something renamed.

    In `prose` a plain word is read as a name only where it is written as one: between quotes, backticks or tabs,
    or before `:=`. Everywhere else it is an ordinary word of the sentence.
    """
    for match in TEXT_TOKEN.finditer(text, low, high):
        token = match[0]
        if qualified_only and not token.startswith("RoFiscal"):
            continue
        if text[match.start() - 1 : match.start()] == "/" and (moved := module_tail(text, low, match, world)):
            yield moved
            continue
        plain = not prose or text[match.start() - 1 : match.start()] == "." or (
            NAME_BEFORE.search(text[max(low, match.start() - 1) : match.start()]) is not None
            and NAME_AFTER.match(text, match.end(), high) is not None
        )
        new, reason, choice = text_respell(token, world, plain and not keys_only, keys_only)
        if new is None and reason is None and token.startswith("RoFiscal") and OPEN_PREFIX.match(text, match.end(), high):
            # "RoFiscal.L2." + module: the rest of the name is added when the program runs.
            leaving = [row.old for row in world.names.rows if moved_out(row.old, token + ".", world)]
            if leaving:
                reason = f"the start of a name completed at run time, and {leaving[0]} leaves it"
        if new is not None or reason is not None:
            yield match.start(), match.end(), new, reason, choice


def is_short(token, world):
    """A name the tool rewrote on the strength of its spelling alone, which the plan lists for review."""
    return not token.startswith("RoFiscal") and not (world.public and token in world.public.keys)


def plan_text(path, shown, text, spans, world, plan, kind, *, report_only=None, ask=None, **mode):
    """Rewrites the tokens of `text` inside `spans` that name something renamed.

    `report_only` lists them instead, with that reason. `ask` lists them for a reviewer to rename or keep.
    """
    starts = None
    for low, high in spans:
        for start, end, new, reason, choice in respellings(text, low, high, world, **mode):
            starts = starts or line_starts(text)
            place = (shown, *locate(starts, start), text[start:end])
            if report_only:
                plan.hits.append(Hit(*place, report_only))
            elif reason:
                plan.hits.append(Hit(*place, reason, path, (start, end), choice, new))
            elif ask:
                plan.hits.append(Hit(*place, ask, path, (start, end), new))
            else:
                plan.put(path, start, end, new, (kind, "name"), place)
                if is_short(text[start:end], world):
                    plan.short.append((*place, new))


def python_spans(text):
    """The places of a Python source that can name a Lean declaration: (string literals and comments, keyword names)."""
    starts = line_starts(text)
    wanted = {
        tokenize.STRING,
        tokenize.COMMENT,
        getattr(tokenize, "FSTRING_MIDDLE", -1),
        getattr(tokenize, "TSTRING_MIDDLE", -1),
    }
    literals, keywords, depth, name = [], [], 0, None
    try:
        for token in tokenize.generate_tokens(io.StringIO(text).readline):
            span = (starts[token.start[0] - 1] + token.start[1], starts[token.end[0] - 1] + token.end[1])
            if token.type in wanted:
                literals.append(span)
            elif token.type == tokenize.OP:
                depth += (token.string in "([{") - (token.string in ")]}")
                if token.string == "=" and depth and name:
                    keywords.append(name)
            name = span if token.type == tokenize.NAME else None
    except (tokenize.TokenError, SyntaxError, IndentationError):
        return [(0, len(text))], []
    return literals, keywords


def plan_json(path, shown, text, world, plan, kind):
    """Rewrites JSON keys and values as fields: a value under a typed key is an enum value, a whole name is a name."""
    enums = world.public.enums if world.public else {}
    starts = None
    stack = []  # [is an object, the key that holds this container, the key last read in it]

    def owner():
        if not stack:
            return None
        is_object, holder, current = stack[-1]
        return current if is_object else holder

    for match in JSON_TOKEN.finditer(text):
        token = match[0]
        if token in "{[":
            stack.append([token == "{", owner(), None])
            continue
        if token in "}]":
            if stack:
                stack.pop()
            continue
        value = json.loads(token)
        is_key = bool(stack) and stack[-1][0] and KEY_COLON.match(text, match.end()) is not None
        typed = None if is_key else enums.get(owner(), {}).get(value)
        if is_key:
            stack[-1][2] = value
        new, choice, reasons, short = value, value, [], []
        if typed:
            new = typed
        else:
            whole = NAME.fullmatch(value) is not None
            parts, chosen, position = [], [], 0
            for start, end, spelled, reason, proposed in respellings(value, 0, len(value), world, prose=not whole):
                if reason:
                    reasons.append(f"{value[start:end]}: {reason}")
                elif is_short(value[start:end], world):
                    short.append((value[start:end], spelled))
                parts.extend((value[position:start], spelled if spelled is not None else value[start:end]))
                chosen.extend((value[position:start], proposed if reason else spelled))
                position = end
            new = "".join(parts) + value[position:]
            choice = None if None in chosen else "".join(chosen) + value[position:]
        if new == value and not reasons:
            continue
        starts = starts or line_starts(text)
        place = (shown, *locate(starts, match.start()), value)
        encode = lambda text: json.dumps(text, ensure_ascii=token.isascii())  # noqa: E731
        if reasons:
            kept = encode(new) if new != value else None
            plan.hits.append(Hit(*place, "; ".join(reasons), path, match.span(), encode(choice) if choice else None, kept))
        else:
            plan.put(path, match.start(), match.end(), encode(new), (kind, "enum value" if typed else "name"), place)
            plan.short.extend((*place[:3], old, spelled) for old, spelled in short)


@dataclass
class Public:
    selectors: dict = field(default_factory=dict)  # every calculation ID -> its new ID
    keys: dict = field(default_factory=dict)  # field keys and paths that change
    prefixes: dict = field(default_factory=dict)  # leading components of a key that change
    suffixes: dict = field(default_factory=dict)  # trailing components of any key -> the spellings they get
    enums: dict = field(default_factory=dict)  # old key -> {old constructor tag: new tag}
    changed_selectors: tuple = ()
    affected: dict = field(default_factory=dict)  # the new IDs of the calculations whose names, keys or types change


def rename_qualified(text, names):
    return QUALIFIED.sub(lambda match: names.name(match[0]), text)


def new_parts(parts, names):
    return [names.binder(ref).rsplit(".", 1)[-1] if ref else text for text, ref in parts]


def public_names(positions, names):
    public = Public()
    for row in positions:
        old = [text for text, _ in row["parts"]]
        new = new_parts(row["parts"], names)
        rule_ref = row["parts"][0][1]
        public.selectors[old[0]] = new[0]
        tags = {tag.rsplit(".", 1)[-1]: names.name(tag).rsplit(".", 1)[-1] for tag in row["tags"]}
        tags = {a: b for a, b in tags.items() if a != b}
        old_path, new_path = "_".join(old), "_".join(new)
        if tags:
            public.enums[old_path] = public.enums[old_path + row["unit"]] = tags
        if old != new or tags or names.name(rule_ref) != rule_ref or rename_qualified(row["type"], names) != row["type"]:
            public.affected[new[0]] = True
        for depth in range(1, len(old)):
            for unit in {"", row["unit"]}:
                tail = public.suffixes.setdefault("_".join(old[depth:]) + unit, set())
                tail.add("_".join(new[depth:]) + unit)
        if old == new:
            continue
        public.keys[old_path] = new_path
        public.keys[old_path + row["unit"]] = new_path + row["unit"]
        public.keys[old_path + "_ro"] = new_path + "_ro"
        public.keys[old_path + row["unit"] + "_ro"] = new_path + row["unit"] + "_ro"
        for depth in range(1, len(old)):
            if old[:depth] != new[:depth]:
                public.prefixes["_".join(old[:depth])] = "_".join(new[:depth])
    public.changed_selectors = tuple(a for a, b in public.selectors.items() if a != b)
    return public


def file_kind(relative):
    if relative.endswith(".lean"):
        return "Lean comment"
    if "/rules/" in relative and relative.endswith((".json", ".tsv")):
        return "catalog table"
    if relative.startswith("golden/"):
        return "golden record"
    if relative.startswith("site/") or "/frontend/" in relative:
        return "site"
    if "/tests/" in relative:
        return "test fixture" if not relative.endswith(".py") else "test code"
    if relative.endswith(".py"):
        return "Python"
    return "other text"


def tracked(tree):
    names = subprocess.check_output(["git", "ls-files", "-z"], cwd=tree.root).decode().split("\0")
    for relative in sorted(filter(None, names)):
        path = tree.root / relative
        suffixes = path.suffixes[-2:] if path.suffix == ".gz" else path.suffixes[-1:]
        if path.is_symlink() or not path.is_file() or not suffixes or suffixes[0] not in TEXT_SUFFIXES:
            continue
        if (tree.skip and relative.startswith(tree.skip)) or path in GENERATED:
            continue
        yield relative, path


def read_text(path):
    if path.suffix == ".gz":
        return gzip.decompress(path.read_bytes()).decode("utf-8")
    return path.read_bytes().decode("utf-8")


def write_text(path, text):
    data = text.encode("utf-8")
    path.write_bytes(gzip.compress(data, mtime=0) if path.suffix == ".gz" else data)


def comment_spans(text, code):
    """The stretches of a Lean source that corpus.strip_comments blanked."""
    mask = "".join("\n" if b == "\n" else "c" if a != b else "s" if b in " \t" else "x" for a, b in zip(code, text))
    return [m.span() for m in re.finditer(r"c[cs]*", mask)]


def column_spans(text, columns):
    """The cells of the named columns of a tab-separated table."""
    header = text.split("\n", 1)[0].rstrip("\r").split("\t")
    wanted = [header.index(column) for column in columns]
    spans = []
    for line in re.finditer(r"[^\r\n]+", text):
        cells, offset = line[0].split("\t"), line.start()
        for index, cell in enumerate(cells):
            if index in wanted and line.start() > 0:
                spans.append((offset, offset + len(cell)))
            offset += len(cell) + 1
    return spans


def plan_tree(tree, world, plan):
    for relative, path in tracked(tree):
        try:
            text = read_text(path)
        except UnicodeDecodeError:
            continue
        shown, kind = tree.shown(path), file_kind(relative)
        only = relative.startswith(tree.qualified_only) if tree.qualified_only else False
        suffix = path.suffixes[-2] if path.suffix == ".gz" else path.suffix
        if suffix == ".lean" and LEAN in path.parents:
            code = corpus.strip_comments(text)
            plan_text(path, shown, text, comment_spans(text, code), world, plan, kind, prose=True)
            strings = [m.span() for m in re.finditer(STRING, code)]
            literal = "inside a Lean string literal, which the compiled value holds"
            plan_text(path, shown, text, strings, world, plan, kind, report_only=literal)
        elif suffix in (".json", ".jsonl") and not only:
            plan_json(path, shown, text, world, plan, kind)
        elif suffix == ".py":
            literals, keywords = python_spans(text)
            plan_text(path, shown, text, literals, world, plan, kind, prose=True, qualified_only=only)
            if not only:
                keyword = "a keyword argument, which the program can turn into a field key"
                plan_text(path, shown, text, keywords, world, plan, kind, ask=keyword, keys_only=True)
        elif relative in tree.columns:
            plan_text(path, shown, text, column_spans(text, tree.columns[relative]), world, plan, kind)
        else:
            prose = suffix in PROSE_SUFFIXES or suffix == ".lean"
            plan_text(path, shown, text, [(0, len(text))], world, plan, kind, prose=prose, qualified_only=only)


def read_placements(path):
    """The reviewed decisions for references the tool will not place on its own: the reported line plus `rename` or `keep`."""
    decisions = {}
    if path is None:
        return decisions
    with Path(path).open(encoding="utf-8", newline="") as source:
        for row in csv.reader(source, delimiter="\t"):
            if not row or row[0].startswith("#"):
                continue
            if len(row) < 6 or row[-1] not in ("rename", "keep"):
                raise ValueError(f"{path}: every line needs file, line, column, token, reason and then rename or keep")
            decisions[(row[0], int(row[1]), int(row[2]), row[3])] = row[-1]
    return decisions


def build_plan(names, declarations, trees, placements):
    world = World(names, declarations)
    faults = list(problems(names, world))
    plan = Plan()
    if faults:
        return world, plan, faults
    plan_lean(names, world, plan)
    world.public = public_names(public_positions(), names)
    for tree in trees:
        plan_tree(tree, world, plan)
    decisions = read_placements(placements)
    open_hits = []
    for hit in plan.hits:
        decision = decisions.get(hit.place)
        written = hit.renamed if decision == "rename" else hit.kept
        if decision is None:
            open_hits.append(hit)
        elif decision == "rename" and written is None:
            faults.append(f"{hit.path}:{hit.line}:{hit.column} {hit.token}: marked rename, but the new spelling does not follow from the map")
        elif written is not None:
            plan.put(hit.file, *hit.span, written, ("placed by review", decision), hit.place)
    plan.hits = open_hits
    return world, plan, faults


def report(plan, faults, names):
    for (kind, what), count in sorted(plan.counts.items()):
        print(f"{count:7d}  {kind}: {what}")
    print(f"{len(plan.edits)} files change, {len(plan.moves)} modules move, {len(names.rows)} rows in the map")
    if plan.short:
        print(f"{len(plan.short)} short names rewritten outside Lean code (file, line, column, old, new):")
        for item in plan.short:
            print("  " + "\t".join(map(str, item)))
    for fault in faults:
        print(f"REFUSED  {fault}")
    if plan.hits:
        print(f"{len(plan.hits)} references the tool will not place (file, line, column, token, reason):")
        for hit in plan.hits:
            print("\t".join(map(str, (*hit.place, hit.why))))


def move_module_file(old, new, *, root=ROOT):
    """Moves a tracked file with git mv, using a two-step move for case-only renames on case-insensitive filesystems."""
    old_rel = str(old.relative_to(root))
    new_rel = str(new.relative_to(root))
    if is_case_only_move(old, new):
        suffix = 0
        while True:
            tag = f".{old.stem}.rename-tmp{suffix or ''}{old.suffix}"
            tmp = old.with_name(tag)
            if not tmp.exists():
                break
            suffix += 1
        tmp_rel = str(tmp.relative_to(root))
        subprocess.run(["git", "mv", old_rel, tmp_rel], cwd=root, check=True)
        new.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "mv", tmp_rel, new_rel], cwd=root, check=True)
    else:
        new.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "mv", old_rel, new_rel], cwd=root, check=True)


def write_plan(plan):
    for path, edits in plan.edits.items():
        text = read_text(path)
        parts, position = [], 0
        for (start, end), new in sorted(edits.items()):
            if start < position:
                raise ValueError(f"{path}: overlapping rewrites at offset {start}")
            parts.extend((text[position:start], new))
            position = end
        write_text(path, "".join(parts) + text[position:])
    for old, new in plan.moves.items():
        move_module_file(old, new, root=ROOT)
        # A moved module would leave its compiled files behind under the old name.
        stem = old.relative_to(LEAN).with_suffix("")
        for folder in (BUILD / "lib/lean", BUILD / "ir"):
            for stale in (folder / stem.parent).glob(stem.name + ".*"):
                stale.unlink()


# --- The comparison ------------------------------------------------------------------------------


def rename_type(text, names):
    # Only constants and projection owners carry the @ marker in export_lean_types.lean.
    def replace(match):
        token = match[0]
        if not token.startswith(' @"'):
            return token
        old = json.loads(token[2:])
        new = names.name(old)
        return token if new == old else " @" + json.dumps(new, ensure_ascii=False)

    return TYPE_TOKEN.sub(replace, text)


def differences(label, expected, actual):
    left, right = Counter(expected), Counter(actual)
    for action, changes in (("removed", left - right), ("added", right - left)):
        for item, count in sorted(changes.items()):
            yield f"{label} {action}: {item}" + (f" ({count} times)" if count > 1 else "")


def derive_generated(before, after, names):
    """Pairs the names Lean generates from a renamed declaration, such as instReprOld with instReprNew.

    A pair is only a proposal: the comparison of types and dependencies that follows accepts or rejects it.
    """
    derived = {}
    remaining = set(after) - {names.name(old) for old in before}
    shorts = sorted(((old.rsplit(".", 1)[-1], new) for old, new in names.last.items()), key=lambda pair: -len(pair[0]))
    for old in sorted(before, key=len):
        if names.name(old) in after:
            continue
        candidate = names.name(old)
        parent, _, last = candidate.rpartition(".")
        for short, new in shorts:
            if short in last and parent + "." + last.replace(short, new) in remaining:
                candidate = parent + "." + last.replace(short, new)
                break
        else:
            continue
        derived[user_name(old)] = user_name(candidate)
        names.derive(user_name(old), user_name(candidate))
        remaining = set(after) - {names.name(name) for name in before}
    return derived


def is_generated_repr_helper(name):
    """Whether `name` is a compiler-generated Repr / reprPrec helper."""
    parts = user_name(name).split(".")
    return (
        any(part.startswith("instRepr") for part in parts)
        or parts[-1] == "reprPrec"
        or (len(parts) >= 2 and parts[-2] == "reprPrec")
    )


def compare(before, after, names):
    """Yields every difference between the two recorded states that the map does not explain."""
    for mutant, spec in before["mutants"].items():
        actual = after["mutants"].get(mutant)
        if actual is None:
            yield f"missing mutant {mutant}"
            continue
        if [names.name(target) for target in spec["targets"]] != actual["targets"]:
            yield f"mutant {mutant}: the theorem it must break is {actual['targets']}, expected {spec['targets']} renamed"
        if names.modules.get(spec["module"], spec["module"]) != actual["module"]:
            yield f"mutant {mutant}: target module {actual['module']}"
        if spec["count"] != actual["count"]:
            yield f"mutant {mutant}: its pattern matches {actual['count']} times in {actual['file']}, was {spec['count']}"

    short = {(old.rsplit(".", 1)[-1], new) for old, new in names.last.items()} | {
        (old.rsplit(".", 1)[-1], new.rsplit(".", 1)[-1])
        for old, new in names.namespaces.items()
        if old.rsplit(".", 1)[-1] != new.rsplit(".", 1)[-1]
    }
    before_user_decls = {(module, name) for _, module, name in before["graph"]["nodes"].values()}
    binder_owners = {old.rpartition(".")[0] for old in names.binders}
    printing, widened = [], []
    remaining = set(after["declarations"])
    for old, declaration in before["declarations"].items():
        name = names.name(old)
        if name not in remaining:
            yield f"missing or colliding declaration: {old} -> {name}"
            continue
        remaining.remove(name)
        actual = after["declarations"][name]
        if declaration["kind"] != actual["kind"]:
            yield f"{name}: kind changed from {declaration['kind']} to {actual['kind']}"
        if names.modules.get(declaration["module"], declaration["module"]) != actual["module"]:
            yield f"{name}: module {actual['module']}, expected {declaration['module']} under the map"
        expected, found = rename_type(declaration["type_pp"], names), actual["type_pp"]
        if expected != found:
            i = next((i for i, (a, b) in enumerate(zip(expected, found)) if a != b), min(len(expected), len(found)))
            window = slice(max(0, i - 30), i + 100)
            yield f"{declaration['kind']} {name}: elaborated type changed at {i}\n  expected {expected[window]}\n  found    {found[window]}"
        old_user = user_name(old)
        if old_user in binder_owners and declaration["kind"] in ("opaque", "instance"):
            yield f"{declaration['kind']} {name}: binder rename on {declaration['kind']} is rejected because body/binder verification is uncovered"
        if "binders" in declaration and (
            declaration["kind"] == "ctor"
            or (
                declaration["kind"] in PARAMETER_OWNER_KINDS
                and ((declaration["module"], old_user) in before_user_decls or old_user in binder_owners)
            )
        ):
            if declaration["kind"] == "ctor" and declaration.get("is_struct_ctor"):
                owner_type = old_user.rpartition(".")[0]
                expected_binders = [names.name(f"{owner_type}.{b}").rsplit(".", 1)[-1] for b in declaration["binders"]]
            else:
                expected_binders = [names.binder(f"{old_user}.{b}").rsplit(".", 1)[-1] for b in declaration["binders"]]
            actual_binders = actual.get("binders", [])
            if expected_binders != actual_binders:
                yield f"{declaration['kind']} {name}: binders changed, expected {expected_binders}, found {actual_binders}"
        dependencies = sorted(names.name(used) for used in declaration["used_consts"])
        if dependencies != actual["used_consts"]:
            yield from differences(f"{name} dependency", dependencies, actual["used_consts"])
        if [names.name(used) for used in declaration.get("value_consts", [])] != actual.get("value_consts", []):
            yield f"{declaration['kind']} {name}: the compiled body names other constants, or in another order"
        strings, found = declaration.get("value_strings", []), actual.get("value_strings", [])
        printed = [(a, b) for a, b in zip(strings, found, strict=False) if a != b]
        is_repr = is_generated_repr_helper(old) and is_generated_repr_helper(name)
        if len(strings) != len(found) or any(
            names.name(a) != b and rename_qualified(a, names) != b and (a, b) not in short for a, b in printed
        ):
            yield f"{declaration['kind']} {name}: a string in the compiled body changed, and not from an old name to its new name"
        elif printed:
            if not is_repr:
                yield f"{declaration['kind']} {name}: a string in the compiled body changed outside a generated Repr helper"
            else:
                printing.append(name)
        if declaration.get("value") != actual.get("value"):
            # A derived Repr instance indents each field by `len(name) + 4` (for `name := `), and export_lean_types
            # deduplicates value_numbers in first-seen order. Only numbers matching a renamed string's old/new width
            # may appear, disappear, or change first-seen order; all other numeric literals must keep exact order.
            widths = {len(b) - len(a) for a, b in printed if len(b) != len(a)}
            old_widths = {n for a, b in printed if len(b) != len(a) for n in (len(a), len(a) + 4)}
            new_widths = {n for a, b in printed if len(b) != len(a) for n in (len(b), len(b) + 4)}
            changed_widths = old_widths | new_widths
            was_list, now_list = declaration.get("value_numbers", []), actual.get("value_numbers", [])
            was_set, now_set = set(was_list), set(now_list)
            if len(was_list) == len(now_list) and all(y == x or (y - x) in widths for x, y in zip(was_list, now_list)):
                numbers_ok = True
            else:
                numbers_ok = (
                    bool(widths)
                    and [x for x in was_list if x not in changed_widths]
                    == [x for x in now_list if x not in changed_widths]
                    and all(n in new_widths and any((n - w) in was_set for w in widths) for n in now_set - was_set)
                    and all(r in old_widths and any((r + w) in now_set for w in widths) for r in was_set - now_set)
                )
            if (
                is_repr
                and name in printing[-1:]
                and declaration.get("value_layout") == actual.get("value_layout")
                and numbers_ok
            ):
                widened.append(name)
            else:
                yield f"{declaration['kind']} {name}: the compiled body changed in more than names"
    for name in sorted(remaining):
        yield f"unexpected declaration: {name}"
    if printing:
        yield (
            f"note: {len(printing)} compiled bodies print a renamed name, as a derived Repr instance does, and in "
            f"{len(widened)} of them a layout width follows the length of that name. The first is {printing[0]}"
        )

    def nodes(graph, renamed):
        for kind, module, name in graph["nodes"].values():
            yield (names.name(name), kind, names.modules.get(module, module)) if renamed else (name, kind, module)

    after_modules_by_name = defaultdict(list)
    for _, module, name in after["graph"]["nodes"].values():
        after_modules_by_name[name].append(module)

    def uses(user, used, user_module=None, used_module=None):
        """Whether the compiled `user` depends on `used`. The source graph is read from text and can miss that."""
        modules = [user_module] if user_module else after_modules_by_name.get(user, [""])
        for module in modules:
            for candidate in (f"_private.{module}.0.{user}", user) if module else (user,):
                compiled = after["declarations"].get(candidate)
                if compiled is not None and (not user_module or compiled.get("module") == user_module):
                    for dep_kernel in compiled["used_consts"]:
                        if user_name(dep_kernel) != used:
                            continue
                        if used_module is None:
                            return True
                        dep_decl = after["declarations"].get(dep_kernel)
                        if dep_decl is not None:
                            if dep_decl.get("module") == used_module:
                                if not (dep_kernel.startswith("_private.") and ".0." in dep_kernel):
                                    return True
                                priv_mod = dep_kernel.removeprefix("_private.").split(".0.", 1)[0]
                                if priv_mod == used_module:
                                    return True
                        elif dep_kernel.startswith(f"_private.{used_module}.0."):
                            return True
        return False

    def uses_with_private(user, used):
        """Whether compiled `user` depends on `used` directly or through private helpers in the same module."""
        if uses(user, used):
            return True
        compiled = after["declarations"].get(user)
        if compiled is None:
            return False
        mod = compiled.get("module")
        if not mod:
            return False
        prefix = f"_private.{mod}.0."
        seen = set()
        stack = [c for c in compiled["used_consts"] if c.startswith(prefix)]
        while stack:
            helper = stack.pop()
            if helper in seen:
                continue
            seen.add(helper)
            hdecl = after["declarations"].get(helper)
            if hdecl is None:
                continue
            for dep in hdecl["used_consts"]:
                if user_name(dep) == used:
                    return True
                if dep.startswith(prefix) and dep not in seen:
                    stack.append(dep)
        return False

    yield from differences("graph node", nodes(before["graph"], True), nodes(after["graph"], False))
    renamed_edges = Counter(
        ((names.modules.get(am, am), names.name(a)), (names.modules.get(bm, bm), names.name(b)))
        for (am, a), (bm, b) in before["graph"]["edges"]
    )
    edges = Counter(((am, a), (bm, b)) for (am, a), (bm, b) in after["graph"]["edges"])
    for (user_mod, user), (used_mod, used) in sorted((renamed_edges - edges).elements()):
        if not uses(user, used, user_mod, used_mod):
            yield f"note: the source graph drops the false edge {user} -> {used}, which the compiled {user} never had"
        else:
            yield f"graph edge removed: {((user_mod, user), (used_mod, used))}"
    new_short_targets = {v.rsplit(".", 1)[-1] for v in names.last.values()} | set(names.binders.values())
    for (user_mod, user), (used_mod, used) in sorted((edges - renamed_edges).elements()):
        if uses(user, used, user_mod, used_mod):
            yield f"note: the source graph gains the edge {user} -> {used}, which the compiled {user} has: the new name is no longer ambiguous in the text"
        elif used.rsplit(".", 1)[-1] in new_short_targets:
            yield f"note: the source graph adds the false edge {user} -> {used}, which the compiled {user} does not have: a renamed field or binder now shares its short name"
        else:
            yield f"graph edge added: {((user_mod, user), (used_mod, used))}"

    catalog_before, catalog_after = dict(before["catalog"]), dict(after["catalog"])
    modules_before = (
        (names.name(decl), names.modules.get(module, module))
        for decl, module in catalog_before.pop("types.json:modules", [])
    )
    modules_after = (tuple(pair) for pair in catalog_after.pop("types.json:modules", []))
    yield from differences("catalog types.json modules", modules_before, modules_after)

    def normalize_sig(entry, renamed):
        if entry[0] == "rule":
            _, rule_name, args, defaults, out = entry
            if renamed:
                param_map = {
                    a: names.binders[f"{rule_name}.{a}"]
                    for a, _ in args
                    if f"{rule_name}.{a}" in names.binders
                }

                def rename_default_expr(expr):
                    expr = rename_qualified(expr, names)
                    if param_map:
                        pattern = "|".join(re.escape(k) for k in sorted(param_map, key=len, reverse=True))
                        expr = re.sub(
                            rf"(?<![A-Za-z0-9_'.])({pattern})(?![A-Za-z0-9_'])",
                            lambda m: param_map[m[1]],
                            expr,
                        )
                    return expr

                return (
                    "rule",
                    names.name(rule_name),
                    tuple(
                        (names.binder(f"{rule_name}.{a}").rsplit(".", 1)[-1], rename_qualified(ty, names))
                        for a, ty in args
                    ),
                    tuple(
                        sorted(
                            (names.binder(f"{rule_name}.{a}").rsplit(".", 1)[-1], rename_default_expr(expr))
                            for a, expr in defaults
                        )
                    ),
                    rename_qualified(out, names),
                )
            return (
                "rule",
                rule_name,
                tuple(tuple(pair) for pair in args),
                tuple(sorted(tuple(pair) for pair in defaults)),
                out,
            )
        _, type_name, ctor_name, args = entry
        if renamed:
            is_struct = bool(before["declarations"].get(ctor_name, {}).get("is_struct_ctor"))
            return (
                "ctor",
                names.name(type_name),
                names.name(ctor_name),
                tuple(
                    (
                        (names.name(f"{type_name}.{a}") if is_struct else names.binder(f"{ctor_name}.{a}")).rsplit(".", 1)[-1],
                        rename_qualified(ty, names),
                    )
                    for a, ty in args
                ),
            )
        return ("ctor", type_name, ctor_name, tuple(tuple(pair) for pair in args))

    sigs_before = (normalize_sig(entry, True) for entry in catalog_before.pop("types.json:signatures", []))
    sigs_after = (normalize_sig(entry, False) for entry in catalog_after.pop("types.json:signatures", []))
    yield from differences("catalog types.json signatures", sigs_before, sigs_after)
    paths_before = {names.name(d): (names.name(c), names.name(r)) for d, c, r in catalog_before.pop("dependencies.tsv")}
    paths_after = {d: (c, r) for d, c, r in catalog_after.pop("dependencies.tsv")}
    yield from differences("catalog dependencies.tsv declaration", list(paths_before), list(paths_after))
    for helper in sorted(paths_before.keys() & paths_after.keys()):
        was, now = paths_before[helper], paths_after[helper]
        if was != now and uses_with_private(was[0], helper) and uses_with_private(now[0], helper):
            yield f"note: dependencies.tsv reaches {helper} through {now[0]} of {now[1]}, before through {was[0]} of {was[1]}: both call it, the table takes the first in name order"
        elif was != now:
            yield f"catalog dependencies.tsv: {helper} is reached through {now}, expected {was}"
    for key in sorted(catalog_before.keys() | catalog_after.keys()):
        mapper = names.binder if key in ("terms.json", "defaults.json") else names.name
        yield from differences(
            f"catalog {key}",
            (mapper(name) for name in catalog_before.get(key, [])),
            catalog_after.get(key, []),
        )

    def keys(rows, renamed):
        for row in rows:
            parts = new_parts(row["parts"], names) if renamed else [text for text, _ in row["parts"]]
            tags = sorted(names.name(tag) if renamed else tag for tag in row["tags"])
            kind = rename_qualified(row["type"], names) if renamed else row["type"]
            yield "_".join(parts) + row["unit"] + " " + kind + " " + ",".join(tag.rsplit(".", 1)[-1] for tag in tags)

    yield from differences("public key", keys(before["public"], True), keys(after["public"], False))


def run(label, command, cwd, log):
    """Runs one check with its full output in the log and returns whether it passed."""
    with log.open("a", encoding="utf-8") as out:
        out.write(f"\n== {label}: {' '.join(command)}\n")
        out.flush()
        code = subprocess.run(command, cwd=cwd, stdout=out, stderr=subprocess.STDOUT).returncode
        out.write(f"== exit {code}\n")
    print(f"{'ok    ' if code == 0 else 'FAILED'}  {label}" + ("" if code == 0 else f" (exit {code}, see {log})"))
    return code == 0


def verify(names, state):
    """Builds the renamed sources, regenerates the catalog tables and compares the compiled state with the record."""
    log = state / "verify.log"
    log.write_text("", encoding="utf-8")
    python = [sys.executable]
    if not run("Lean build", ["lake", "build", "RoFiscal", "rofiscal"], LEAN, log):
        return False
    passed = run("regenerate types.json and dependencies.tsv", [*python, "-m", "scripts.build_rule_catalog"], ROOT, log)
    before = read_json(state / "before.json.gz")
    after = snapshot()
    if before["version"] != after["version"]:
        raise ValueError(f"{state / 'before.json.gz'} was recorded by another version of this tool: restore the sources and apply again")
    write_snapshot(state / "after.json.gz", after)
    derived = derive_generated(before["declarations"], after["declarations"], names)
    for old, new in sorted(derived.items()):
        print(f"generated  {old} -> {new}")
    found = list(compare(before, after, names))
    notes = [line for line in found if line.startswith("note: ")]
    failures = len(found) - len(notes)
    for line in notes[:60]:
        print(f"{line[:4]}       {line[6:]}")
    for line in [line for line in found if not line.startswith("note: ")][:60]:
        print(f"DIFFERENT  {line}")
    print(
        f"{'ok    ' if not failures else 'FAILED'}  compiled signatures and bodies, proof graph, catalog names and public keys "
        f"equal under the map: {failures} differences, {len(notes)} notes, {len(derived)} generated names paired ({summary(after)})"
    )
    for label, command in (
        ("catalog check", [*python, "-m", "scripts.build_rule_catalog", "--check"]),
        ("parameter tables check", [*python, "-m", "scripts.build_parameters", "--check"]),
        ("model inputs test", [*python, "-m", "unittest", "scripts.test_model_inputs"]),
        ("coverage areas", [*python, "-c", "from app.backend import corpus; corpus.coverage(corpus.proof_layer())"]),
    ):
        passed &= run(label, command, ROOT, log)
    return passed and not failures


def main(trees=(LAW,), after_verify=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("plan", "apply", "verify"))
    parser.add_argument("map", type=Path)
    parser.add_argument("--placements", type=Path, help="reviewed decisions for the references the plan could not place")
    parser.add_argument("--state", type=Path, default=STATE, help="where apply keeps the record that verify compares with")
    args = parser.parse_args()
    try:
        names = read_map(args.map)
        if args.command == "verify":
            passed = verify(names, args.state)
            if passed and after_verify:
                passed = after_verify(names, read_json(args.state / "before.json.gz"), args.state)
            print("VERIFIED: only names changed" if passed else "NOT VERIFIED")
            return 0 if passed else 1
        require_current_build()
        before = snapshot()
        world, plan, faults = build_plan(names, before["declarations"], trees, args.placements)
        report(plan, faults, names)
        if faults or plan.hits:
            print("REFUSED: nothing was written")
            return 1
        if args.command == "apply":
            write_snapshot(args.state / "before.json.gz", before)
            write_plan(plan)
            if plan.moves:
                print(f"{len(plan.moves)} module files were moved with git mv, so the moves are staged: the next commit takes them")
            print(f"applied, the record is in {args.state}. Now run verify with the same map.")
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    return 0


if __name__ == "__main__":
    sys.exit(main())
