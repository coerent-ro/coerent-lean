# ABOUTME: Writes consolidation/owners.tsv, every computing Lean declaration placed on the Fiscal Code article it implements,
# ABOUTME: with one owning module per article, and consolidation/owners-summary.md. With --check it fails on drift.
"""Run from the repository root.

    python -m scripts.build_owners           # write consolidation/owners.tsv and consolidation/owners-summary.md
    python -m scripts.build_owners --check   # write nothing, fail when either file differs

The script reads the Lean sources as text and the committed catalog tables, so it needs no Lean build.

Declarations counted: every `def` and `abbrev` outside generated Fiscal Code corpus files (`RoFiscal.Generated`,
`RoFiscal.Corpus.Generated`, `RoFiscal.Corpus.CF`), minus the ones that only pin
law text (type `List Cite`, a `Nat` SHA-256 digest literal, or catalog disposition "source metadata") and the worked examples (catalog
disposition "worked example"). Theorems, examples, structures and inductives are not counted.

Each declaration is placed by the strongest signal that names at least one article, in this order:

1. parameter: a dated parameter of `data/parameters/*.json` whose step cites the Fiscal Code
   (act "Legea nr. 227/2015" or "Codul fiscal"), or an amending act whose `provision` ends with the
   amended article ("art. LXIV pct. 2, art. 47 alin. (1) lit. c)"). The article comes from `provision`.
2. card: the reviewed English name of the declaration's card in `app/backend/rules/cards.json`, when the
   name starts with an article citation ("Art. 282 ...", "Arts. 225-227 ...").
3. name: the declaration's own name holds `Art<N>`, `Art<N>s<M>` or `Art<N>_sup<M>` (`evalArt111DationInPayment`).
   `Art<N>_<M>` is `N^M` when the Code has that article and the comments do not cite only `N`; otherwise
   `_<M>` is a range end or a paragraph and is not read.
4. doc: the declaration's doc comment cites an article ("`Art. 76(4^1) lit. c)`", "Arts. 223, 228").
5. section: the nearest `/-! ... -/` section header above the declaration cites an article.
6. module: the declaration sits in an article module named after one article (`Art76`).

A citation counts for the Fiscal Code only when no other act is written right before it ("CPF Art. 75",
"OUG 8/2026 Art. 10(11)", "Law 82 Art. 36") or right after it ("Art. 14 of OG 2/1996"), and only when the
article exists in `data/processed/fiscal_code_official.json`. A range of more than five articles is an
overview, not an implementation, and places nothing; so does a comment or card that names more than five
articles. The paragraph and letter come from the same citation.

Rounds: early (the first L2 modules), article (`L2/Art<N>..._Gold` or `Articles/Art<N>...`), topic (the other
L2 `_Gold` and non-article `Articles/` modules), procedure (`Procedure/`), other_act (`OtherActs/`), calculation
(`Calculations/`), spec (second specifications `_SpecA`, `_SpecB_Opus`, `_Equiv`, `_CrossCheck`, `CrossCheck/`),
parameter (`RoFiscal.Parameters`) and foundation (everything else: Core, Corpus, Resolve, Findings, Examples, L1, L3,
Oracles, Registry).

Owner, per article, is one module:
1. the article module whose name range covers the article and holds a row for it, the narrowest range first;
2. else an article module that holds a row for it (reason noted);
3. else the topic, procedure, other_act, calculation, early or foundation module with the most catalog rules for it,
   then the most rows (reason noted).
Ties go to more catalog rules, then more checked rows, then more rows, then the module name. Spec modules never own. Parameter
rows are marked "shared": the dated value is read by the owner and is not a copy to delete.

Review: "checked" for the signals whose sampled rows were right at least 9 times in 10, "lead" for doc and
section, whose samples were not. A lead row is an unreviewed lead: read the source before acting on it.
Phase 2 deletes only rows with owner "no" and review "checked", after reading both copies.

Not counted: `RoFiscal.Procedure.Cpf_Full` / `RoFiscal.Procedure.Cpf_Full` (and `CPF_Full`), which implement the
Fiscal Procedure Code (Legea nr. 207/2015), so their article numbers are not the Fiscal Code's.

Callers counts the counted declarations whose body names this one, from the text graph of
`app.backend.corpus.proof_layer`. Catalog is the disposition from `entries.tsv` or `exports.tsv`,
"dependency" for a helper listed in `dependencies.tsv`, and empty otherwise.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from app.backend.corpus import DECL_RE, KINDS, LEAN, is_generated_corpus_path, proof_layer, strip_comments

ROOT = Path(__file__).resolve().parents[1]
RULES = ROOT / "app/backend/rules"
OUT = ROOT / "consolidation"
SIGNALS = ("parameter", "card", "name", "doc", "section", "module")
# Modules that implement another act than the Fiscal Code. Their article numbers are that act's.
OTHER_ACT_MODULES = {
    "RoFiscal.Procedure.Cpf_Full",
    "RoFiscal.Procedure.Cpf_Full",
    "RoFiscal.Procedure.CPF_Full",
}  # Legea nr. 207/2015, Codul de procedură fiscală
# Signals whose sampled rows were right fewer than 9 times in 10: their rows are unreviewed leads.
LEAD_SIGNALS = {"doc", "section"}
EARLY = {"MunicipalRates"}
SPEC_SUFFIX_RE = re.compile(r"_(?:Spec(?:[A-Z0-9]|_|$)|Equiv(?:_|$)|CrossCheck(?:_|$))")
FALLBACK_ROUNDS = ("topic", "procedure", "other_act", "calculation", "early", "foundation")
FISCAL_CODE_ACTS = {"Legea nr. 227/2015", "Codul fiscal"}
LARGEST_RANGE = 5

# Groups of articles that the popular questions touch, as the brief lists them.
POPULAR = {
    "Salary": [(76, 78), (135, 150), (156, 156), (168, 168), (220, 220)],
    "Annual return": [(68, 68), (118, 118), (148, 154), (170, 180)],
    "Investment and property": [(93, 123)],
    "Micro and profit": [(7, 57)],
    "VAT": [(268, 331)],
    "Local taxes": [(455, 499)],
}


@dataclass(frozen=True, order=True)
class Article:
    base: int
    sup: int = 0

    def __str__(self) -> str:
        return f"{self.base}^{self.sup}" if self.sup else str(self.base)


@dataclass(frozen=True)
class Placement:
    article: Article
    provision: str
    signal: str


@dataclass(frozen=True)
class Declaration:
    name: str
    module: str
    round: str
    catalog: str
    callers: int
    placements: tuple[Placement, ...]


@cache
def fiscal_code_articles() -> list[Article]:
    data = json.loads((ROOT / "data/processed/fiscal_code_official.json").read_text(encoding="utf-8"))
    return sorted(Article(a["base_num"], a["sup_num"]) for a in data["articles"])


# Citation grammar: `Art.`/`Arts.`/`art.`, then articles with optional paragraphs and letters, joined by
# commas, `&`, `and`, `și` or a dash for a range. Regexes here read the format of a legal reference.
HEAD = re.compile(r"\b(?:Arts?|art)\.\s*")
ITEM = re.compile(
    r"(\d+)(?:\^(\d+))?"
    r"((?:\s?(?:\(\d+(?:\^\d+)?\)|lit\.\s*[a-z](?:\^\d+)?\)|\([a-z](?:\^\d+)?\)|[-–]\(\d+(?:\^\d+)?\)))*)"
)
MORE_PARAGRAPHS = re.compile(r"\s*,\s*((?:\(\d+(?:\^\d+)?\)(?:[-–]\(\d+(?:\^\d+)?\))?)+)")
SEPARATOR = re.compile(r"\s*(,|&|\band\b|\bși\b|[-–])\s*")
ACT_BEFORE = re.compile(
    r"(?:\b(?:CPF|CPC|Law|Legea|Lege|OUG|OG|HG|GEO|GO|Directive|Directiva|Regulation|Regulamentul|Order|Ordinul"
    r"|OPANAF|Convention|MLI|Treaty|Norms|Norme)(?:\s+(?:nr\.\s*)?[\w/]+)?|\b\d+/\d{2,4}(?:/[A-Z]+)?)\s*$"
)
ACT_AFTER = re.compile(
    r"\s*(?:of|din|al|from)\s+(?:the\s+)?(?:CPF|CPC|Law|Legea|OUG|OG|HG|GEO|GO|Directive|Directiva|Regulation"
    r"|Order|Ordinul|OPANAF|Convention|MLI|Treaty|Norms|Norme|Fiscal Procedure)\b"
)


CONTINUATION = re.compile(r"[`\s,;&]*(?:and|și|&)?[`\s]*")


def is_fiscal_code_act(before: str) -> bool:
    found = ACT_BEFORE.search(before)
    return found is None or "227/2015" in found.group(0)


def all_citations(text: str, *, leading: bool = False) -> list[tuple[Article, str, bool]]:
    """Articles cited in `text`, each with the paragraph and letter written with it and whether the citation
    belongs to the Fiscal Code. A citation joined by a comma or `&` to one of another act belongs to that act."""
    found: list[tuple[Article, str, bool]] = []
    previous_end, previous_fiscal = 0, True
    for head in HEAD.finditer(text):
        if leading and text[: head.start()].strip():
            break
        fiscal = is_fiscal_code_act(text[max(0, head.start() - 40) : head.start()])
        if not previous_fiscal and CONTINUATION.fullmatch(text, previous_end, head.start()):
            fiscal = False
        group: list[tuple[Article, str]] = []
        position = head.end()
        joiner = None
        while item := ITEM.match(text, position):
            article = Article(int(item.group(1)), int(item.group(2) or 0))
            provision = item.group(3).strip()
            position = item.end()
            while more := MORE_PARAGRAPHS.match(text, position):
                provision = f"{provision}, {more.group(1)}"
                position = more.end()
            if joiner in ("-", "–") and group:
                start = group.pop()[0]
                span = [a for a in fiscal_code_articles() if start <= a <= article]
                group.extend((a, "") for a in span if len(span) <= LARGEST_RANGE)
            else:
                group.append((article, provision))
            separator = SEPARATOR.match(text, position)
            if not separator or not ITEM.match(text, separator.end()):
                break
            joiner = separator.group(1)
            position = separator.end()
        fiscal = fiscal and not ACT_AFTER.match(text, position)
        found.extend((a, p, fiscal) for a, p in group)
        previous_end, previous_fiscal = position, fiscal
        if leading:
            break
    return found


def citations(text: str, *, leading: bool = False) -> list[tuple[Article, str]]:
    """Fiscal Code articles cited in `text` that exist in the stored code."""
    known = set(fiscal_code_articles())
    return [(a, p) for a, p, fiscal in all_citations(text, leading=leading) if fiscal and a in known]


def other_act_articles(*texts: str) -> set[int]:
    """Article numbers that `texts` cite only for another act, so a name holding them does not point at the Code."""
    cited = [c for text in texts for c in all_citations(text)]
    return {a.base for a, _, fiscal in cited if not fiscal} - {a.base for a, _, fiscal in cited if fiscal}


FOREIGN_NAME = re.compile(r"(?:Cpf|Cpc|Oug|Og|Hg|Law|Lege|Directive|Dir|Order|Pillar)Art\d", re.I)


def name_articles(short: str, cited: set[Article]) -> list[Article]:
    """Articles in a declaration name. `Art<N>_<M>` reads as `N^M` when the Code has that article, unless the
    declaration's comments cite `N` and not `N^M`; `_<M>` is otherwise a range end or a paragraph."""
    if FOREIGN_NAME.search(short):
        return []
    known = set(fiscal_code_articles())
    out = []
    for found in re.finditer(r"Art(\d+)(?:s(\d+)|_sup(\d+)|_(\d+)(?![0-9]))?", short):
        base = int(found.group(1))
        article = Article(base, int(found.group(2) or found.group(3) or 0))
        if found.group(4):
            superscript = Article(base, int(found.group(4)))
            plain_only = Article(base) in cited and superscript not in cited
            article = superscript if superscript in known and not plain_only else Article(base)
        if article in known and article not in out:
            out.append(article)
    return out


def module_range(module: str) -> tuple[Article, Article] | None:
    """First and last article in an article module's name: `Art157_220s5_CassCam` spans 157 to 220^5."""
    parts = module.split(".")
    area = parts[1] if len(parts) > 1 else ""
    stem = parts[-1]
    if area == "Articles":
        if not re.match(r"Art\d", stem) or SPEC_SUFFIX_RE.search(stem):
            return None
    elif not re.fullmatch(r"Art\d.*_Gold", stem):
        return None
    numbers = re.match(r"Art((?:\d+(?:s\d+)?_?)+)", stem).group(1).strip("_").split("_")
    designations = [Article(int(n.split("s")[0]), int(n.split("s")[1]) if "s" in n else 0) for n in numbers]
    return designations[0], designations[-1]


def module_round(module: str) -> str:
    parts = module.split(".")
    area = parts[1] if len(parts) > 1 else ""
    stem = parts[-1]
    if area == "Parameters":
        return "parameter"
    if area == "CrossCheck" or SPEC_SUFFIX_RE.search(stem):
        return "spec"
    if area == "Procedure":
        return "procedure"
    if area == "OtherActs":
        return "other_act"
    if area == "Calculations":
        return "calculation"
    if area == "Articles":
        if module_range(module):
            return "article"
        return "topic"
    if area == "L2" and stem in EARLY:
        return "early"
    if module_range(module):
        return "article"
    if area == "L2" and (stem.endswith("_Gold") or stem == "LocalProperty"):
        return "topic"
    return "foundation"


def catalog_dispositions() -> dict[str, str]:
    out = {}
    for filename in ("entries.tsv", "exports.tsv"):
        with (RULES / filename).open(encoding="utf-8") as source:
            for row in csv.DictReader(source, delimiter="\t"):
                out[row["declaration"]] = row["coverage"]
    with (RULES / "dependencies.tsv").open(encoding="utf-8") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            out.setdefault(row["declaration"], "dependency")
    return out


def card_names() -> dict[str, str]:
    """English card name per qualified rule; cards.json is keyed by the rule's public ID, unique in types.json."""
    from app.backend.rules.contract import public_rule_id

    cards = json.loads((RULES / "cards.json").read_text(encoding="utf-8"))
    rules = json.loads((RULES / "types.json").read_text(encoding="utf-8"))["rules"]
    return {
        name: cards[key]["en"]["name"]
        for name in rules
        if (key := public_rule_id(name.rsplit(".", 1)[1])) in cards
    }


def parameter_placements() -> dict[str, list[Placement]]:
    """Fiscal Code articles of each dated parameter, keyed by its Lean name."""
    out: dict[str, list[Placement]] = {}
    for path in sorted((ROOT / "data/parameters").glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        for parameter in data["parameters"]:
            placements: list[Placement] = []
            for step in parameter["steps"]:
                found = citations(step["provision"])
                if step["act"] not in FISCAL_CODE_ACTS:
                    # An amending act's provision names its own article first and the amended article last:
                    # "art. LXIV pct. 2, art. 47 alin. (1) lit. c)".
                    cited = all_citations(step["provision"])
                    amends = len(HEAD.findall(step["provision"])) > 1 and found and cited[-1][0] == found[-1][0]
                    found = found[-1:] if amends else []
                for article, provision in found:
                    placement = Placement(article, provision, "parameter")
                    if placement not in placements:
                        placements.append(placement)
            out[f"RoFiscal.Parameters.{data['module']}.{parameter['name']}"] = placements
    return out


def doc_comment(raw: str, start: int) -> str:
    """The `/-- ... -/` comment that ends right before the declaration at `start`, or ''."""
    before = raw[:start].rstrip()
    if not before.endswith("-/"):
        return ""
    opening = before.rfind("/--")
    return before[opening:] if opening >= 0 and before.rfind("/-!") < opening else ""


def section_header(raw: str, start: int) -> str:
    opening = raw.rfind("/-!", 0, start)
    return raw[opening : raw.find("-/", opening) + 2] if opening >= 0 else ""


def source_texts(lean_root: Path | None = None) -> dict[str, list[tuple[str, str, str, str]]]:
    """Per module, in file order, each declaration's keyword, doc comment, section header and signature start."""
    base = lean_root if lean_root is not None else LEAN
    out = {}
    for path in sorted((base / "RoFiscal").rglob("*.lean")):
        if is_generated_corpus_path(path, base):
            continue
        raw = path.read_text(encoding="utf-8")
        module = ".".join(path.relative_to(base).with_suffix("").parts)
        out[module] = [
            (
                found.group(1),
                doc_comment(raw, found.start()),
                section_header(raw, found.start()),
                raw[found.end() : found.end() + 400],
            )
            for found in DECL_RE.finditer(strip_comments(raw))
        ]
    return out


def declarations() -> list[Declaration]:
    graph = proof_layer()
    texts = source_texts()
    dispositions = catalog_dispositions()
    cards = card_names()
    parameters = parameter_placements()
    counted_kind = KINDS.index("def")
    per_module: dict[str, list[int]] = defaultdict(list)
    for index, (_, _, module) in enumerate(graph["decls"]):
        per_module[graph["modules"][module]].append(index)
    callers: Counter[int] = Counter()
    edges = graph["edges"]
    for user, used in zip(edges[::2], edges[1::2]):
        if graph["decls"][user][1] == counted_kind:
            callers[used] += 1
    out = []
    for module, indices in sorted(per_module.items()):
        if len(indices) != len(texts[module]):
            raise SystemExit(f"{module}: the declaration scan disagrees with app.backend.corpus.proof_layer")
        round_ = module_round(module)
        span = module_range(module)
        for index, (keyword, doc, section, head) in zip(indices, texts[module]):
            name, kind, _ = graph["decls"][index]
            catalog = dispositions.get(name, "")
            if (
                module in OTHER_ACT_MODULES
                or kind != counted_kind
                or keyword not in ("def", "abbrev")
                or catalog in ("source metadata", "worked example")
                or re.match(r"[^:=]*:\s*List\s+Cite\b", head)
                or re.match(r"[^:=]*:\s*Nat\s*:=\s*0x[0-9a-fA-F]{64}\b", head)
            ):
                continue
            short = name.rsplit(".", 1)[1]
            candidates = {
                "parameter": parameters.get(name, []),
                "card": [Placement(a, p, "card") for a, p in citations(cards.get(name, ""), leading=True)],
                "name": [
                    Placement(a, "", "name")
                    for a in name_articles(short, {a for a, _ in citations(doc + "\n" + section)})
                    if a.base not in other_act_articles(doc, section)
                ],
                "doc": [Placement(a, p, "doc") for a, p in citations(doc)],
                "section": [Placement(a, p, "section") for a, p in citations(section)],
                "module": [Placement(span[0], "", "module")] if span and span[0] == span[1] else [],
            }
            # A text that names more articles than a short range is an overview and places nothing.
            placements = next(
                (candidates[s] for s in SIGNALS if 0 < len({p.article for p in candidates[s]}) <= LARGEST_RANGE), []
            )
            out.append(Declaration(name, module, round_, catalog, callers[index], tuple(dict.fromkeys(placements))))
    return out


def owners(rows: dict[Article, list[tuple[Declaration, Placement]]]) -> dict[Article, tuple[str, str]]:
    """The owning module of each article and the reason, empty when it is the article module named for it."""
    out = {}
    for article, placed in rows.items():
        by_module: dict[str, list[tuple[Declaration, Placement]]] = defaultdict(list)
        for declaration, placement in placed:
            by_module[declaration.module].append((declaration, placement))

        def weight(module: str) -> tuple:
            members = by_module[module]
            return (
                -sum(d.catalog in ("catalog", "dedicated") for d, _ in members),
                -sum(p.signal not in LEAD_SIGNALS for _, p in members),
                -len(members),
                module,
            )

        rounds = {module: members[0][0].round for module, members in by_module.items()}
        covering = []
        for module in by_module:
            span = module_range(module)
            if span and span[0] <= article <= span[1]:
                width = sum(span[0] <= a <= span[1] for a in fiscal_code_articles())
                covering.append(((width,) + weight(module), module))
        articles = sorted((weight(m), m) for m, r in rounds.items() if r == "article")
        others = sorted((weight(m), m) for m, r in rounds.items() if r in FALLBACK_ROUNDS and r != "foundation")
        foundations = sorted((weight(m), m) for m, r in rounds.items() if r == "foundation")
        if covering:
            out[article] = (min(covering)[1], "")
        elif articles:
            out[article] = (articles[0][1], f"no article module named for Art. {article} implements it")
        elif others:
            out[article] = (others[0][1], f"no article module implements Art. {article}")
        elif foundations:
            out[article] = (foundations[0][1], f"no article module implements Art. {article}")
        else:
            out[article] = ("", f"only parameters or second specifications implement Art. {article}")
        owner, reason = out[article]
        if owner and all(p.signal in LEAD_SIGNALS for _, p in by_module[owner]):
            out[article] = (owner, "; ".join(filter(None, (reason, "the owner's rows are leads only"))))
    return out


def tables(found: list[Declaration]) -> tuple[str, str]:
    rows: dict[Article, list[tuple[Declaration, Placement]]] = defaultdict(list)
    for declaration in found:
        for placement in declaration.placements:
            rows[placement.article].append((declaration, placement))
    owned = owners(rows)
    lines = ["article\tprovision\tdeclaration\tmodule\tround\tcatalog\tcallers\towner\treason\tsignal\treview"]
    for article in sorted(rows):
        owner, reason = owned[article]
        ordered = sorted(rows[article], key=lambda r: (r[0].module != owner, r[0].module, r[0].name, r[1].provision))
        for declaration, placement in ordered:
            if declaration.round == "parameter":
                status, why = "shared", "dated parameter read by the owner, not a copy"
            elif declaration.module == owner:
                status, why = "yes", reason
            else:
                status, why = "no", ""
            lines.append(
                f"{article}\t{placement.provision}\t{declaration.name}\t{declaration.module}\t{declaration.round}\t"
                f"{declaration.catalog}\t{declaration.callers}\t{status}\t{why}\t{placement.signal}\t"
                f"{'lead' if placement.signal in LEAD_SIGNALS else 'checked'}"
            )
    return "\n".join(lines) + "\n", summary(found, rows, owned)


def summary(
    found: list[Declaration],
    rows: dict[Article, list[tuple[Declaration, Placement]]],
    owned: dict[Article, tuple[str, str]],
) -> str:
    def modules(article: Article, *, checked: bool) -> list[str]:
        return sorted(
            {
                d.module
                for d, p in rows[article]
                if d.round != "parameter" and not (checked and p.signal in LEAD_SIGNALS)
            }
        )

    every = {article: modules(article, checked=False) for article in rows}
    checked = {article: modules(article, checked=True) for article in rows}
    sizes = Counter(min(len(m), 3) for m in every.values())
    checked_sizes = Counter(min(len(m), 3) for m in checked.values())
    unplaced = Counter(d.module.rsplit(".", 1)[-1] for d in found if not d.placements)
    signal_rows = Counter(p.signal for d in found for p in d.placements)

    def short(module: str) -> str:
        return module.rsplit(".", 1)[-1]

    text = [
        "# Owners of the Fiscal Code articles in the Lean tree",
        "",
        "Generated by `python -m scripts.build_owners` from the Lean sources and `app/backend/rules`. Do not edit.",
        "The method and its signals are in the docstring of `scripts/build_owners.py`.",
        "",
        f"Counted declarations: {len(found)}. Placed on at least one article: {len(found) - sum(unplaced.values())}. "
        f"Unplaced: {sum(unplaced.values())}. Rows: {sum(len(v) for v in rows.values())}. Articles: {len(rows)}.",
        "",
        "Rows per signal, strongest first: "
        + ", ".join(f"{signal} {signal_rows[signal]}" for signal in SIGNALS)
        + ". Doc and section rows are unreviewed leads.",
        "",
        "An implementation is a module, other than a parameter module, that holds at least one declaration placed on",
        "the article. \"All rows\" counts leads too, \"checked rows\" counts only the checked signals. Two declarations",
        "of one article in two modules are not always the same provision twice: Phase 2 reads both before it deletes one.",
        "",
        "| Implementations | Articles, all rows | Articles, checked rows |",
        "| --- | --- | --- |",
        f"| 0 | {sizes[0]} | {checked_sizes[0]} |",
        f"| 1 | {sizes[1]} | {checked_sizes[1]} |",
        f"| 2 | {sizes[2]} | {checked_sizes[2]} |",
        f"| 3 or more | {sizes[3]} | {checked_sizes[3]} |",
        "",
        "## The 30 articles with the most implementations",
        "",
        "| Article | Modules, all rows | Modules, checked rows | Owner | Rows |",
        "| --- | --- | --- | --- | --- |",
    ]
    for article in sorted(every, key=lambda a: (-len(every[a]), -len(checked[a]), a))[:30]:
        text.append(
            f"| {article} | {len(every[article])} | {len(checked[article])} | {short(owned[article][0])} "
            f"| {len(rows[article])} |"
        )
    text += ["", "## Articles the popular questions touch", ""]
    for label, spans in POPULAR.items():
        text += [
            f"### {label}",
            "",
            "| Article | Modules, all rows | Modules, checked rows | Owner | Owner reason |",
            "| --- | --- | --- | --- | --- |",
        ]
        for article in sorted(rows):
            if any(low <= article.base <= high for low, high in spans):
                owner, reason = owned[article]
                text.append(
                    f"| {article} | {len(every[article])} | {len(checked[article])} | {short(owner)} | {reason} |"
                )
        text.append("")
    text += [
        "## Articles with no article module",
        "",
        "No declaration of an article module is placed on these articles.",
        "",
        "| Article | Owner | Modules |",
        "| --- | --- | --- |",
    ]
    for article in sorted(rows):
        if not any(d.round == "article" for d, _ in rows[article]):
            listed = ", ".join(short(m) for m in every[article]) or "parameters only"
            text.append(f"| {article} | {short(owned[article][0])} | {listed} |")
    text += [
        "",
        "## Modules with the most unplaced declarations",
        "",
        "No signal names an article for these declarations, so they have no row. Most are shared helpers.",
        "",
        "| Module | Unplaced |",
        "| --- | --- |",
    ]
    text += [f"| {module} | {count} |" for module, count in sorted(unplaced.items(), key=lambda i: (-i[1], i[0]))[:20]]
    return "\n".join(text) + "\n"


def build(*, check: bool) -> None:
    owners_tsv, summary_md = tables(declarations())
    for filename, generated in (("owners.tsv", owners_tsv), ("owners-summary.md", summary_md)):
        target = OUT / filename
        if check:
            if not target.is_file() or target.read_text(encoding="utf-8") != generated:
                raise SystemExit(f"Regenerate consolidation/{filename} with python -m scripts.build_owners")
        else:
            OUT.mkdir(exist_ok=True)
            target.write_text(generated, encoding="utf-8")
    print(f"{owners_tsv.count(chr(10)) - 1} rows")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    build(check=parser.parse_args().check)
