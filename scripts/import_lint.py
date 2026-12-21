# ABOUTME: Enforces the Wave 5 layered import architecture and acyclicity across RoFiscal Lean modules.
# ABOUTME: Exits 0 when every import respects layer order and no cycle exists, or 1 with exact violation lines.
"""Run from the repository root.

    python -m scripts.import_lint [--root <dir>] [--check] [--allow-legacy]

Enforced layers (imports may only go downward or within the same layer without cycles):

    Layer 0: Core
    Layer 1: Corpus, Parameters
    Layer 2: Resolve
    Layer 3: Articles, Procedure, OtherActs
    Layer 4: Calculations
    Layer 5: Findings, CrossCheck, Examples

Exempt aggregation roots:
    RoFiscal (lean-poc/RoFiscal.lean) and RoFiscal.Checks (lean-poc/RoFiscal/Checks.lean).
    No regular module may import either root; only RoFiscal may import RoFiscal.Checks.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

LAYERS: dict[str, int] = {
    "Core": 0,
    "Corpus": 1,
    "Parameters": 1,
    "Resolve": 2,
    "Articles": 3,
    "Procedure": 3,
    "OtherActs": 3,
    "Calculations": 4,
    "Findings": 5,
    "CrossCheck": 5,
    "Examples": 5,
}

AGGREGATION_ROOTS: frozenset[str] = frozenset({"RoFiscal", "RoFiscal.Checks"})

HEADER_PREAMBLE: frozenset[str] = frozenset({"module", "prelude"})
IMPORT_MODIFIERS: frozenset[str] = frozenset({"public", "meta", "private"})
ROFISCAL_MODULE_RE = re.compile(r"^RoFiscal(?:\.[A-Za-z0-9_']+)*$")


def normalize_module_name(token: str) -> str:
    """Strip Lean guillemet quotes (`«...»`) from module path segments."""
    segments: list[str] = []
    for part in token.split("."):
        if len(part) >= 2 and part.startswith("«") and part.endswith("»"):
            part = part[1:-1]
        segments.append(part)
    return ".".join(segments)


def default_lean_root() -> Path:
    for candidate in (ROOT / "lean", ROOT / "lean-poc"):
        if candidate.is_dir():
            return candidate
    return ROOT / "lean-poc"


def resolve_lean_root(root: Path) -> Path:
    if (root / "RoFiscal").is_dir() or (root / "RoFiscal.lean").is_file():
        return root
    for candidate in (root / "lean", root / "lean-poc"):
        if (candidate / "RoFiscal").is_dir() or (candidate / "RoFiscal.lean").is_file():
            return candidate
    return root


def strip_comments(text: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments while respecting strings."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_string:
            out.append("\n" if ch == "\n" else " ")
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def parse_rofiscal_imports(text: str) -> list[str]:
    """Return ordered unique `RoFiscal` / `RoFiscal.*` module imports from a Lean file header."""
    cleaned = strip_comments(text)
    tokens = cleaned.split()
    imports: list[str] = []
    i = 0
    n = len(tokens)

    while i < n and tokens[i] in HEADER_PREAMBLE:
        i += 1

    while i < n:
        j = i
        while j < n and tokens[j] in IMPORT_MODIFIERS:
            j += 1
        if j >= n or tokens[j] != "import":
            break
        j += 1
        if j < n and tokens[j] == "all":
            j += 1
        if j >= n:
            break
        target = normalize_module_name(tokens[j])
        if ROFISCAL_MODULE_RE.fullmatch(target) and target not in imports:
            imports.append(target)
        i = j + 1

    return imports


def path_to_module(rel_path: Path) -> str:
    return ".".join(rel_path.with_suffix("").parts)


def module_area(module: str) -> str | None:
    parts = module.split(".")
    if len(parts) < 2 or parts[0] != "RoFiscal":
        return None
    return parts[1]


def module_layer(module: str) -> int | None:
    area = module_area(module)
    if area is None:
        return None
    return LAYERS.get(area)


def collect_graph(root: Path) -> dict[str, list[str]]:
    """Collect `{module: [imported_rofiscal_modules]}` for `RoFiscal.lean` and `RoFiscal/**/*.lean`."""
    lean_root = resolve_lean_root(root)
    files: list[Path] = []
    umbrella = lean_root / "RoFiscal.lean"
    if umbrella.is_file():
        files.append(umbrella)
    pkg_dir = lean_root / "RoFiscal"
    if pkg_dir.is_dir():
        files.extend(sorted(pkg_dir.rglob("*.lean")))

    graph: dict[str, list[str]] = {}
    for file_path in sorted(set(files)):
        rel = file_path.relative_to(lean_root)
        mod = path_to_module(rel)
        graph[mod] = parse_rofiscal_imports(file_path.read_text(encoding="utf-8"))
    return graph


def _find_cycles(graph: dict[str, list[str]]) -> list[list[str]]:
    """Find a deterministic cycle for every cyclic strongly connected component (including self-loops)."""
    nodes = sorted(set(graph.keys()) | {dst for dsts in graph.values() for dst in dsts})
    adj: dict[str, list[str]] = {n: sorted(set(graph.get(n, []))) for n in nodes}

    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    on_stack: set[str] = set()
    stack: list[str] = []
    sccs: list[list[str]] = []

    def strongconnect(start: str) -> None:
        nonlocal index_counter
        # Iterative Tarjan to avoid Python recursion limits on deep import graphs.
        call_stack: list[tuple[str, int]] = [(start, 0)]
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack.add(start)

        while call_stack:
            v, edge_idx = call_stack[-1]
            neighbors = adj[v]
            if edge_idx < len(neighbors):
                call_stack[-1] = (v, edge_idx + 1)
                w = neighbors[edge_idx]
                if w not in indices:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, 0))
                elif w in on_stack:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    scc: list[str] = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        scc.append(w)
                        if w == v:
                            break
                    sccs.append(sorted(scc))

    for node in nodes:
        if node not in indices:
            strongconnect(node)

    cycles: list[list[str]] = []
    for scc in sorted(sccs):
        scc_set = set(scc)
        if len(scc) == 1:
            only = scc[0]
            if only in adj[only]:
                cycles.append([only, only])
            continue

        # Extract a shortest deterministic cycle starting at the lexicographically smallest node.
        start = scc[0]
        queue: deque[list[str]] = deque()
        visited: set[str] = set()
        for nxt in adj[start]:
            if nxt in scc_set:
                if nxt == start:
                    cycles.append([start, start])
                    queue.clear()
                    break
                queue.append([start, nxt])
                visited.add(nxt)
        while queue:
            path = queue.popleft()
            tail = path[-1]
            for nxt in adj[tail]:
                if nxt == start:
                    cycles.append(path + [start])
                    queue.clear()
                    break
                if nxt in scc_set and nxt not in visited:
                    visited.add(nxt)
                    queue.append(path + [nxt])

    return cycles


def check_graph(graph: dict[str, list[str]], *, allow_legacy: bool = False) -> list[str]:
    """Validate a `RoFiscal` module import graph against Wave 5 layer and acyclicity rules."""
    violations: list[str] = []

    for src in sorted(graph):
        is_src_root = src in AGGREGATION_ROOTS
        src_layer = None if is_src_root else module_layer(src)

        if not is_src_root and src_layer is None and not allow_legacy:
            area = module_area(src) or "<root>"
            violations.append(
                f"unknown-layer: {src} (area '{area}' is outside Wave 5 layers)"
            )

        for dst in graph[src]:
            if dst == "RoFiscal":
                violations.append(
                    f"forbidden-root-import: {src} -> {dst} (umbrella root RoFiscal may not be imported inside RoFiscal)"
                )
                continue

            if dst == "RoFiscal.Checks":
                if src != "RoFiscal":
                    violations.append(
                        f"forbidden-root-import: {src} -> {dst} (only RoFiscal may import RoFiscal.Checks)"
                    )
                elif dst not in graph:
                    violations.append(
                        f"missing-module: {src} -> {dst} (imported RoFiscal module file does not exist)"
                    )
                continue

            if dst not in graph:
                violations.append(
                    f"missing-module: {src} -> {dst} (imported RoFiscal module file does not exist)"
                )
                continue

            dst_layer = module_layer(dst)
            if dst_layer is None:
                if not allow_legacy:
                    area = module_area(dst) or "<root>"
                    violations.append(
                        f"unknown-import-layer: {src} -> {dst} (area '{area}' is outside Wave 5 layers)"
                    )
                continue

            if is_src_root or src_layer is None:
                continue

            if src_layer < dst_layer:
                violations.append(
                    f"upward-import: {src} -> {dst} (layer {src_layer} -> layer {dst_layer})"
                )

    for cycle in _find_cycles(graph):
        violations.append(f"cycle: {' -> '.join(cycle)}")

    return violations


def lint_root(root: Path, *, allow_legacy: bool = False) -> tuple[dict[str, list[str]], list[str]]:
    graph = collect_graph(root)
    return graph, check_graph(graph, allow_legacy=allow_legacy)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Check RoFiscal Lean module imports against Wave 5 layer and acyclicity rules."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="Lean source root containing RoFiscal/ (default: auto-detected lean/ or lean-poc/).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check mode (default behavior; exits 1 on any violation).",
    )
    parser.add_argument(
        "--allow-legacy",
        action="store_true",
        help="Allow files outside the Wave 5 layer directories (still enforces known layers, root bans, and acyclicity).",
    )
    args = parser.parse_args(argv)

    root = args.root if args.root is not None else default_lean_root()
    graph, violations = lint_root(root, allow_legacy=args.allow_legacy)

    if not graph:
        print(f"import_lint: ERROR no RoFiscal Lean modules found under {root}")
        return 1

    if violations:
        for line in violations:
            print(line)
        print(
            f"import_lint: FAILED ({len(violations)} violation(s) across {len(graph)} modules)"
        )
        return 1

    print(f"import_lint: OK ({len(graph)} modules checked)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
