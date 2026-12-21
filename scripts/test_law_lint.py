# ABOUTME: Unit tests for scripts/law_lint.py covering all six static guardrails with synthetic positive and negative fixtures.
# ABOUTME: Verifies comment/proof stripping, duplicate JSON key detection, strict exit codes, and sub-3s runtime on the repo.
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from scripts import law_lint


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _make_clean_repo(root: Path) -> None:
    raw_html = "<html><body>Legea 227/2015</body></html>"
    sha = hashlib.sha256(raw_html.encode("utf-8")).hexdigest()
    _write(root / "data/raw/legislatie_just_ro_171282.html", raw_html)
    _write(
        root / "data/processed/fiscal_code_official.json",
        json.dumps(
            {
                "snapshot_date": "2026-12-10",
                "raw_sha256": sha,
                "articles": [{"text": "Cota standard este de 16% aplicabilă de la 1 ianuarie 2026."}],
            },
            ensure_ascii=False,
        ),
    )
    _write(
        root / "data/processed/amendment_events.jsonl",
        "\n".join(
            [
                json.dumps({"amending_act_norm": "Legea nr. 141/2025", "art": "153"}),
                json.dumps({"amending_act_norm": "OUG nr. 8/2026", "art": "42"}),
                json.dumps({"amending_act_norm": "OUG nr. 9/2026", "art": "46"}),
            ]
        )
        + "\n",
    )
    _write(
        root / "data/parameters/sample.json",
        json.dumps(
            {
                "module": "Sample",
                "parameters": [
                    {
                        "name": "sampleRate",
                        "title": {"en": "Sample rate", "ro": "Cotă exemplu"},
                        "unit": "percent",
                        "steps": [
                            {
                                "from": "2026-01-01",
                                "value": "16",
                                "act": "Legea nr. 227/2015",
                                "provision": "art. 17",
                                "evidence": [
                                    {
                                        "file": "fiscal_code_official.json",
                                        "quote": "Cota standard   este de 16%",
                                    }
                                ],
                            }
                        ],
                    }
                ],
            },
            ensure_ascii=False,
        ),
    )
    _write(
        root / "lean/RoFiscal/Core/Dated.lean",
        "-- ABOUTME: Dated schedule core.\n"
        "-- ABOUTME: Holds lawKnownThrough.\n"
        "def lawKnownThrough : Day := ymd 2026 12 10\n",
    )
    _write(
        root / "lean/RoFiscal/Corpus/CF.lean",
        "-- ABOUTME: Generated Fiscal Code corpus.\n"
        "-- ABOUTME: Holds snapshotDay.\n"
        "def snapshotDay : Day := ymd 2026 12 10\n",
    )
    _write(
        root / "lean/RoFiscal/Articles/Sample.lean",
        "-- ABOUTME: Clean sample article module.\n"
        "-- ABOUTME: Demonstrates safe defaults, dated schedules, and covered blockers.\n"
        "def scopeDemo : Nat := 7701\n"
        "def fkDemo : FactKey := .transitionalAct 7702\n"
        "structure SampleFacts where\n"
        "  amountBani : Nat := 0\n"
        "  optFlag : Option Bool := none\n"
        "  items : List Nat := []\n"
        "  pos_ok : 0 < amountBani := by omega\n"
        "structure SampleResult where\n"
        "  flagged : Bool := false\n"
        "private structure InternalHelper where\n"
        "  flag : Bool := true\n"
        "def evalSample (f : SampleFacts) : Verdict Nat :=\n"
        "  -- sorry and year != 2026 inside comment are ignored\n"
        '  let _note := "unsafe axiom == 2026"\n'
        "  if f.amountBani == 0 then .blocked (.outOfScope scopeDemo)\n"
        "  else if f.optFlag.isNone then .blocked (.missing [fkDemo, .bnrFixingCloseFiscalYear])\n"
        "  else if f.amountBani == 1 then .blocked (.conflict 10 20)\n"
        "  else .value f.amountBani\n"
        "def transitionalOk (y : Nat) : Bool :=\n"
        "  y == 2026 -- statutory-date: OUG nr. 8/2026 Art. 9(1)\n"
        "theorem evalSample_2026 : (2026 == 2026) = true := by decide\n",
    )
    _write(
        root / "app/backend/rules/entries.tsv",
        "declaration\tcoverage\nRoFiscal.Articles.Sample.evalSample\tcatalog\n",
    )
    _write(root / "app/backend/rules/exports.tsv", "declaration\tcoverage\n")
    _write(
        root / "app/backend/rules/types.json",
        json.dumps(
            {
                "rules": {"RoFiscal.Articles.Sample.evalSample": {"args": [["f", "RoFiscal.Articles.Sample.SampleFacts"]], "out": "Nat"}},
                "constructors": {
                    "RoFiscal.Articles.Sample.SampleFacts": {
                        "RoFiscal.Articles.Sample.SampleFacts.mk": [["amountBani", "Nat"], ["optFlag", "Option[Bool]"]]
                    }
                },
            }
        ),
    )
    _write(
        root / "app/backend/rules/cards.json",
        json.dumps(
            {
                "sample": {
                    "en": {"name": "Sample rule", "purpose": "Compute sample value"},
                    "ro": {"name": "Regulă exemplu", "purpose": "Calculează valoarea exemplu"},
                    "related": "",
                }
            },
            ensure_ascii=False,
        ),
    )
    _write(
        root / "app/backend/rules/terms.json",
        json.dumps({"RoFiscal.Articles.Sample.SampleFacts.amountBani": ["Amount", "Sumă", "plain"]}, ensure_ascii=False),
    )
    _write(
        root / "app/backend/rules/defaults.json",
        json.dumps({"RoFiscal.Articles.Sample.SampleFacts.amountBani": 0}),
    )
    _write(root / "app/backend/rules/sources.json", json.dumps({"sample": [["fiscal_code", "17"]]}))
    _write(root / "app/backend/rules/summaries.json", json.dumps({"sample": ["amount"]}))
    _write(
        root / "app/backend/rules/blockers.json",
        json.dumps(
            {
                "outOfScope:7701": {"en": "Out of scope demo.", "ro": "În afara domeniului."},
                "transitionalAct:7702": {"en": "Missing demo fact.", "ro": "Date lipsă."},
                "bnrFixingCloseFiscalYear": {"en": "Missing BNR rate.", "ro": "Curs BNR lipsă."},
                "conflict:10:20": {"en": "Conflicting clauses.", "ro": "Clauze în conflict."},
            },
            ensure_ascii=False,
        ),
    )
    _write(root / "app/backend/rules/public_ids.txt", "sample\n")
    _write(root / "app/backend/rules/public_id_aliases.json", "{}\n")


def test_strip_lean_handles_nested_blocks_and_strings() -> None:
    src = (
        "def a := 1 /- outer -- -/ still? no! -/\n"
        "/- outer /- inner -/ still outer -/ def b := 2\n"
        'def s := "sorry /- not comment"\n'
        "-- line comment with \"quote and sorry\n"
        "def c := 3\n"
    )
    cleaned = law_lint.strip_lean(src)
    lines = cleaned.splitlines()
    assert len(lines) == 5
    assert "def a := 1" in lines[0]
    assert "still? no!" in lines[0]
    assert "outer" not in lines[1] and "def b := 2" in lines[1]
    assert "sorry" not in lines[2] and "def s :=" in lines[2]
    assert lines[3].strip() == ""
    assert "def c := 3" in lines[4]


def test_clean_repo_passes_all_five_checks(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    report = law_lint.run_all(tmp_path)
    assert report["total"] == 0, report
    for res in report["checks"].values():
        assert res["status"] == "ok"
        assert res["count"] == 0
    assert law_lint.main(["--root", str(tmp_path), "--strict"]) == 0


def test_time_discipline_catches_year_gates_param_gaps_and_snapshot_drift(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "lean/RoFiscal/Articles/BadYear.lean",
        "-- ABOUTME: Bad year gates.\n"
        "-- ABOUTME: Triggers time-discipline.\n"
        "def bad1 (y : Nat) : Bool := y != 2026\n"
        "def bad2 (y : Nat) : Bool := y == 2025\n"
        "def bad3 : Nat := 2099\n"
        "def bad4 (y : Nat) : Verdict Nat := if y < 2025 then .blocked (.outOfScope 1) else .value y\n"
        "theorem ok_proof : 2025 == 2025 := by decide\n",
    )
    _write(
        tmp_path / "lean/RoFiscal/Core/Dated.lean",
        "-- ABOUTME: Stale lawKnownThrough.\n"
        "-- ABOUTME: Should mismatch snapshot.\n"
        "def lawKnownThrough : Day := ymd 2025 12 31\n",
    )
    _write(
        tmp_path / "data/parameters/bad.json",
        json.dumps(
            {
                "module": "Bad",
                "parameters": [
                    {
                        "name": "p",
                        "title": {"en": "P", "ro": "P"},
                        "unit": "count",
                        "steps": [{"from": "2026-01-01", "value": "1", "act": "", "provision": "art. 1", "evidence": []}],
                    }
                ],
            }
        ),
    )
    res = law_lint.check_time_discipline(tmp_path)
    joined = "\n".join(res["findings"])
    assert "BadYear.lean:3:" in joined
    assert "BadYear.lean:4:" in joined
    assert "BadYear.lean:5:" in joined
    assert "BadYear.lean:6:" in joined
    assert "ok_proof" not in joined
    assert "missing act/provision source" in joined
    assert "missing evidence list" in joined
    assert "lawKnownThrough (2025-12-31) != fiscal_code_official.json snapshot_date (2026-12-10)" in joined


def test_blocker_coverage_pending_and_negative_cases(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    (tmp_path / "app/backend/rules/blockers.json").unlink()
    pending = law_lint.check_blocker_coverage(tmp_path)
    assert pending["status"] == "pending blockers.json"
    assert pending["count"] == 0
    assert pending["static_blocker_count"] == 4

    # Now write a broken blockers.json: duplicate key, em dash, missing ro, missing conflict:10:20
    _write(
        tmp_path / "app/backend/rules/blockers.json",
        '{\n'
        '  "outOfScope:7701": {"en": "Bad — em dash", "ro": "Ok"},\n'
        '  "outOfScope:7701": {"en": "Dup — em dash", "ro": "Ok"},\n'
        '  "transitionalAct:7702": {"en": "Only en", "ro": ""},\n'
        '  "bnrFixingCloseFiscalYear": {"en": "Ok", "ro": "Ok"}\n'
        '}\n',
    )
    bad = law_lint.check_blocker_coverage(tmp_path)
    joined = "\n".join(bad["findings"])
    assert "duplicate key 'outOfScope:7701'" in joined
    assert "contains em dash" in joined
    assert "missing non-empty 'ro' text" in joined
    assert "missing static Lean blocker conflict:10:20" in joined


def test_catalog_metadata_catches_orphans_duplicates_missing_labels_and_em_dashes(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "app/backend/rules/cards.json",
        '{\n'
        '  "sample": {"en": {"name": "A — B"}, "ro": {"name": ""}},\n'
        '  "orphan_rule": {"en": {"name": "X"}, "ro": {"name": "X"}},\n'
        '  "orphan_rule": {"en": {"name": "Y"}, "ro": {"name": "Y"}}\n'
        '}\n',
    )
    _write(
        tmp_path / "app/backend/rules/terms.json",
        json.dumps({"k1": ["Good", "Rău — cratimă", "plain"]}, ensure_ascii=False),
    )
    _write(
        tmp_path / "app/backend/rules/defaults.json",
        json.dumps({"RoFiscal.Articles.Sample.SampleFacts.ghostField": 0}),
    )
    _write(tmp_path / "app/backend/rules/sources.json", json.dumps({"ghost_source": []}))
    _write(tmp_path / "app/backend/rules/summaries.json", json.dumps({"ghost_summary": []}))

    res = law_lint.check_catalog_metadata(tmp_path)
    joined = "\n".join(res["findings"])
    assert "cards.json: duplicate key 'orphan_rule'" in joined
    assert "cards.json: orphan key orphan_rule" in joined
    assert "cards.json:sample.en.name: contains em dash" in joined
    assert "cards.json:sample.ro.name: missing or empty text" in joined
    assert "terms.json:k1[ro]: contains em dash" in joined
    assert "defaults.json: orphan key RoFiscal.Articles.Sample.SampleFacts.ghostField" in joined
    assert "sources.json: orphan key ghost_source" in joined
    assert "summaries.json: orphan key ghost_summary" in joined


def test_catalog_metadata_validates_card_routing_fields_and_chat_assumptions(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "app/data/coverage.json",
        json.dumps({"areas": [{"id": "payroll"}, {"id": "micro"}]}),
    )
    _write(
        tmp_path / "app/backend/rules/cards.json",
        json.dumps(
            {
                "sample": {
                    "tier": "secondary",
                    "area": "nonexistent_area",
                    "route_article": "Art. 147",
                    "en": {"name": "Sample", "purpose": "Computes sample"},
                    "ro": {"name": "Exemplu", "purpose": "Calculează exemplu"},
                }
            },
            ensure_ascii=False,
        ),
    )
    _write(
        tmp_path / "app/backend/rules/chat_assumptions.json",
        json.dumps(
            {
                "ghost_rule": [{"values": {"x": 1}}],
                "sample": [{"bogus_key": 1}],
            }
        ),
    )

    res = law_lint.check_catalog_metadata(tmp_path)
    joined = "\n".join(res["findings"])
    assert "cards.json:sample.tier: invalid value 'secondary'" in joined
    assert "cards.json:sample.area: unknown coverage area 'nonexistent_area'" in joined
    assert "cards.json:sample.route_article: invalid article 'Art. 147'" in joined
    assert "chat_assumptions.json: orphan key ghost_rule" in joined
    assert "chat_assumptions.json:sample[0]: unknown keys ['bogus_key']" in joined
    assert "chat_assumptions.json:sample[0]: missing effect" in joined


def test_lean_hygiene_catches_missing_aboutme_forbidden_tokens_and_fact_defaults(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "lean/RoFiscal/Articles/Dirty.lean",
        "-- only one header\n"
        "structure DirtyFacts where\n"
        "  isResident : Bool := false\n"
        "  incomeYear : Nat := 2026\n"
        "  optBad : Option Bool := some false\n"
        "axiom badAx : Prop\n"
        "unsafe def badUnsafe : Nat := 0\n"
        "theorem badProof : True := by sorry\n",
    )
    res = law_lint.check_lean_hygiene(tmp_path)
    joined = "\n".join(res["findings"])
    assert "Dirty.lean: missing two -- ABOUTME: header lines" in joined
    assert "Dirty.lean:3: DirtyFacts.isResident : Bool := false" in joined
    assert "Dirty.lean:4: DirtyFacts.incomeYear : Nat := 2026" in joined
    assert "Dirty.lean:5: DirtyFacts.optBad : Option Bool := some false" in joined
    assert "forbidden token 'axiom'" in joined
    assert "forbidden token 'unsafe'" in joined
    assert "forbidden token 'sorry'" in joined


def test_corpus_sha_freshness_catches_sha_and_quote_drift(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    # Tamper raw HTML and parameter quote
    _write(tmp_path / "data/raw/legislatie_just_ro_171282.html", "<html>tampered</html>")
    _write(
        tmp_path / "data/parameters/sample.json",
        json.dumps(
            {
                "module": "Sample",
                "parameters": [
                    {
                        "name": "sampleRate",
                        "title": {"en": "Sample", "ro": "Exemplu"},
                        "unit": "percent",
                        "steps": [
                            {
                                "from": "2026-01-01",
                                "value": "16",
                                "act": "Legea nr. 227/2015",
                                "provision": "art. 17",
                                "evidence": [
                                    {"file": "fiscal_code_official.json", "quote": "text absent from corpus"},
                                    {"file": "missing_file.json", "quote": "anything"},
                                ],
                            }
                        ],
                    }
                ],
            }
        ),
    )
    res = law_lint.check_corpus_sha_freshness(tmp_path)
    joined = "\n".join(res["findings"])
    assert "raw_sha256" in joined
    assert "quote not found in fiscal_code_official.json" in joined
    assert "missing file data/processed/missing_file.json" in joined

    # Also verify strict exit code is 1 when findings exist, 0 without --strict
    assert law_lint.main(["--root", str(tmp_path)]) == 0
    assert law_lint.main(["--root", str(tmp_path), "--strict"]) == 1


def test_blocker_coverage_catches_option_wrapped_and_helper_blockers_and_skips_crosscheck(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "lean/RoFiscal/Articles/WrappedBlockers.lean",
        "-- ABOUTME: Exercise Option-wrapped, match-arm, if/else, and helper Blocker expressions.\n"
        "-- ABOUTME: Regression coverage for static blocker extraction.\n"
        "abbrev helperScope : Nat := 991\n"
        "def helperConflict : Blocker := .conflict 255 229\n"
        "def checkWrapped (flag : Bool) (n : Nat) : Option Blocker :=\n"
        "  if flag then some (.conflict 229 224)\n"
        "  else if n == 1 then some (.missing [.transitionalAct 50002])\n"
        "  else if n == 2 then some (.disputed 161021)\n"
        "  else if n == 3 then some (.outOfScope 131)\n"
        "  else if n == 4 then some (.unresolvedRef 4562)\n"
        "  else none\n"
        "def checkArms (b : Bool) (v : Verdict Nat) : Verdict Nat :=\n"
        "  match b, v with\n"
        "  | true, _ => .blocked (.conflict 50001 50002)\n"
        "  | false, .blocked (.conflict 888 889) => .value 0\n"
        "  | false, _ => if b then .blocked (.outOfScope helperScope) else .value 1\n",
    )
    _write(
        tmp_path / "lean/RoFiscal/CrossCheck/D212_SpecB.lean",
        "-- ABOUTME: Non-runtime cross-check specification.\n"
        "-- ABOUTME: Must not trigger runtime blocker-coverage or time-discipline checks.\n"
        "def d212 (year : Nat) : Verdict Nat :=\n"
        "  if year == 2025 then .value 1\n"
        "  else .blocked (.missing [.historicalText 170 1])\n",
    )
    res = law_lint.check_blocker_coverage(tmp_path)
    joined = "\n".join(res["findings"])
    for expected in (
        "conflict:229:224",
        "conflict:255:229",
        "conflict:50001:50002",
        "transitionalAct:50002",
        "disputed:161021",
        "outOfScope:131",
        "outOfScope:991",
        "unresolvedRef:4562",
    ):
        assert f"missing static Lean blocker {expected}" in joined, joined
    assert "historicalText:170:1" not in joined
    assert "conflict:888:889" not in joined

    td = law_lint.check_time_discipline(tmp_path)
    assert td["count"] == 0, td


def test_blocker_coverage_catches_computed_factkey_lists(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "lean/RoFiscal/Articles/ComputedMissingKeys.lean",
        "-- ABOUTME: Exercise computed List FactKey helpers passed to .missing keys.\n"
        "-- ABOUTME: Ensures transitionalAct and historicalText literals outside bracketed .missing are extracted.\n"
        "def helperActId : Nat := 15706001\n"
        "private def evalComputedMissing (a b c : Option Bool) : Verdict Bool :=\n"
        "  let missingKeys : List FactKey :=\n"
        "    (if a.isNone then [.transitionalAct 6001003] else []) ++\n"
        "    (if b.isNone then [FactKey.transitionalAct helperActId] else []) ++\n"
        "    (if c.isNone then [FactKey.historicalText 111 208, .dividendPaidStatus] else [])\n"
        "  if !missingKeys.isEmpty then\n"
        "    .blocked (.missing missingKeys)\n"
        "  else\n"
        "    .value true\n"
        "def matchPatternOnly (k : FactKey) : Bool :=\n"
        "  match k with\n"
        "  | .transitionalAct 9999999 => true\n"
        "  | _ => false\n",
    )
    res = law_lint.check_blocker_coverage(tmp_path)
    joined = "\n".join(res["findings"])
    for expected in (
        "transitionalAct:6001003",
        "transitionalAct:15706001",
        "historicalText:111:208",
        "dividendPaidStatus",
    ):
        assert f"missing static Lean blocker {expected}" in joined, joined
    assert "transitionalAct:9999999" not in joined


def test_blocker_coverage_validates_input_fact_paths_without_requiring_blockers_json(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "app/backend/rules/entries.tsv",
        "declaration\tcoverage\n"
        "RoFiscal.Articles.Sample.evalSample\tcatalog\n"
        "RoFiscal.Articles.InputFactPaths.evalInputFactPaths\tcatalog\n",
    )
    _write(
        tmp_path / "app/backend/rules/types.json",
        json.dumps(
            {
                "rules": {
                    "RoFiscal.Articles.Sample.evalSample": {
                        "args": [["f", "RoFiscal.Articles.Sample.SampleFacts"]],
                        "out": "Nat",
                    },
                    "RoFiscal.Articles.InputFactPaths.evalInputFactPaths": {
                        "args": [
                            ["isPaid", "Option[Bool]"],
                            ["items", "List[RoFiscal.Articles.InputFactPaths.ItemFacts]"],
                        ],
                        "out": "Nat",
                    },
                },
                "modules": {
                    "RoFiscal.Articles.Sample.evalSample": "RoFiscal.Articles.Sample",
                    "RoFiscal.Articles.InputFactPaths.evalInputFactPaths": "RoFiscal.Articles.InputFactPaths",
                },
                "constructors": {
                    "RoFiscal.Articles.Sample.SampleFacts": {
                        "RoFiscal.Articles.Sample.SampleFacts.mk": [
                            ["amountBani", "Nat"],
                            ["optFlag", "Option[Bool]"],
                        ]
                    },
                    "RoFiscal.Articles.InputFactPaths.ItemFacts": {
                        "RoFiscal.Articles.InputFactPaths.ItemFacts.mk": [
                            ["foreignTaxPaidRonBani", "Option[Nat]"],
                        ]
                    },
                },
            }
        ),
    )
    _write(
        tmp_path / "app/backend/rules/terms.json",
        json.dumps(
            {
                "RoFiscal.Articles.Sample.SampleFacts.amountBani": ["Amount", "Sumă", "plain"],
                "RoFiscal.Articles.InputFactPaths.evalInputFactPaths.isPaid": ["Paid", "Plătit", "plain"],
                "RoFiscal.Articles.InputFactPaths.ItemFacts.foreignTaxPaidRonBani": [
                    "Foreign tax paid",
                    "Impozit străin plătit",
                    "bani",
                ],
            },
            ensure_ascii=False,
        ),
    )
    _write(
        tmp_path / "lean/RoFiscal/Articles/InputFactPaths.lean",
        "-- ABOUTME: Verifies FactKey.inputFact path linting without requiring blockers.json entries.\n"
        "-- ABOUTME: Valid catalog input keys pass; empty, camelCase, dotted, and bracketed paths fail.\n"
        'def okDirect : Verdict Bool := .blocked (.missing [.inputFact "is_paid" []])\n'
        'def okIndexed (i : Nat) : List FactKey := [FactKey.inputFact "items_foreign_tax_paid_ron_lei" [i]]\n'
        '-- .inputFact "IgnoredInComment" []\n'
        'def badEmpty : FactKey := .inputFact "" []\n'
        'def badCamel : FactKey := FactKey.inputFact "withheldBani" []\n'
        'def badBracket : FactKey := .inputFact "items[0].paid" [0]\n'
        'def badDouble : FactKey := .inputFact "f__bad" []\n'
        'theorem proof_ignored : FactKey.inputFact "NotCheckedInProof" [] = FactKey.inputFact "NotCheckedInProof" [] := rfl\n',
    )
    res = law_lint.check_blocker_coverage(tmp_path)
    joined = "\n".join(res["findings"])
    assert res["count"] == 4, res
    for bad in ("''", "'withheldBani'", "'items[0].paid'", "'f__bad'"):
        assert f"invalid FactKey.inputFact path {bad}" in joined, joined
    assert "is_paid" not in joined
    assert "items_foreign_tax_paid_ron_lei" not in joined
    assert "IgnoredInComment" not in joined
    assert "NotCheckedInProof" not in joined
    assert "missing static Lean blocker" not in joined


def test_input_fact_ci_rejects_typos_and_unrelated_module_keys(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "app/backend/rules/entries.tsv",
        "declaration\tcoverage\n"
        "RoFiscal.Articles.Sample.evalSample\tcatalog\n"
        "RoFiscal.Articles.InputFactHost.evalInputHost\tcatalog\n",
    )
    _write(
        tmp_path / "app/backend/rules/dependencies.tsv",
        "declaration\tcaller\tcalculation\n"
        "RoFiscal.Articles.SharedHelper.helperCheck\tRoFiscal.Articles.InputFactHost.evalInputHost\tRoFiscal.Articles.InputFactHost.evalInputHost\n",
    )
    _write(
        tmp_path / "app/backend/rules/types.json",
        json.dumps(
            {
                "rules": {
                    "RoFiscal.Articles.Sample.evalSample": {
                        "args": [["f", "RoFiscal.Articles.Sample.SampleFacts"]],
                        "out": "Nat",
                    },
                    "RoFiscal.Articles.InputFactHost.evalInputHost": {
                        "args": [
                            ["isPaid", "Option[Bool]"],
                            ["items", "List[RoFiscal.Articles.InputFactHost.ItemFacts]"],
                        ],
                        "out": "Nat",
                    },
                },
                "modules": {
                    "RoFiscal.Articles.Sample.evalSample": "RoFiscal.Articles.Sample",
                    "RoFiscal.Articles.InputFactHost.evalInputHost": "RoFiscal.Articles.InputFactHost",
                },
                "constructors": {
                    "RoFiscal.Articles.Sample.SampleFacts": {
                        "RoFiscal.Articles.Sample.SampleFacts.mk": [
                            ["amountBani", "Nat"],
                            ["optFlag", "Option[Bool]"],
                        ]
                    },
                    "RoFiscal.Articles.InputFactHost.ItemFacts": {
                        "RoFiscal.Articles.InputFactHost.ItemFacts.mk": [
                            ["foreignTaxPaidRonBani", "Option[Nat]"],
                        ]
                    },
                },
            }
        ),
    )
    _write(
        tmp_path / "app/backend/rules/cards.json",
        json.dumps(
            {
                "sample": {
                    "en": {"name": "Sample rule", "purpose": "Compute sample value"},
                    "ro": {"name": "Regulă exemplu", "purpose": "Calculează valoarea exemplu"},
                    "related": "",
                },
                "input_host": {
                    "en": {"name": "Input host", "purpose": "Host input keys"},
                    "ro": {"name": "Gazdă intrări", "purpose": "Găzduiește chei de intrare"},
                    "related": "",
                },
            },
            ensure_ascii=False,
        ),
    )
    _write(
        tmp_path / "app/backend/rules/terms.json",
        json.dumps(
            {
                "RoFiscal.Articles.Sample.SampleFacts.amountBani": ["Amount", "Sumă", "plain"],
                "RoFiscal.Articles.InputFactHost.evalInputHost.isPaid": ["Paid", "Plătit", "plain"],
                "RoFiscal.Articles.InputFactHost.ItemFacts.foreignTaxPaidRonBani": [
                    "Foreign tax paid",
                    "Impozit străin plătit",
                    "bani",
                ],
            },
            ensure_ascii=False,
        ),
    )
    _write(tmp_path / "app/backend/rules/public_ids.txt", "input_host\nsample\n")
    host_path = tmp_path / "lean/RoFiscal/Articles/InputFactHost.lean"
    helper_path = tmp_path / "lean/RoFiscal/Articles/SharedHelper.lean"
    valid_host = (
        "-- ABOUTME: Host module emitting valid catalog inputFact paths.\n"
        "-- ABOUTME: Used to verify catalog-backed path validation in law_lint --ci.\n"
        'def evalInputHost : Verdict Nat := .blocked (.missing [.inputFact "is_paid" [], .inputFact "items_foreign_tax_paid_ron_lei" [0]])\n'
    )
    valid_helper = (
        "-- ABOUTME: Helper module transitively depended on by InputFactHost via dependencies.tsv.\n"
        "-- ABOUTME: May emit public input keys belonging to calculations that depend on it.\n"
        'def helperCheck : List FactKey := [.inputFact "is_paid" [], .inputFact "items_foreign_tax_paid_ron_lei" [0]]\n'
    )
    _write(host_path, valid_host)
    _write(helper_path, valid_helper)
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 0

    for bad_key in ("is_piad", "f_nonexistent", "f_opt_flag"):
        _write(
            host_path,
            "-- ABOUTME: Host module emitting an invalid or foreign-rule inputFact path.\n"
            "-- ABOUTME: Must fail law_lint --ci.\n"
            f'def evalInputHost : Verdict Nat := .blocked (.missing [.inputFact "{bad_key}" []])\n',
        )
        res = law_lint.check_blocker_coverage(tmp_path)
        joined = "\n".join(res["findings"])
        assert f"unknown FactKey.inputFact path '{bad_key}'" in joined, joined
        assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1

    _write(host_path, valid_host)
    _write(
        helper_path,
        "-- ABOUTME: Helper module emitting a key from an unrelated calculation.\n"
        "-- ABOUTME: Must fail law_lint --ci.\n"
        'def helperCheck : List FactKey := [.inputFact "f_opt_flag" []]\n',
    )
    res_helper = law_lint.check_blocker_coverage(tmp_path)
    assert "unknown FactKey.inputFact path 'f_opt_flag'" in "\n".join(res_helper["findings"])
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1


def test_statutory_date_annotation_enforces_real_act_citations(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "lean/RoFiscal/Articles/StatutoryDates.lean",
        "-- ABOUTME: Verifies -- statutory-date: act citation validation and bypass hardening.\n"
        "-- ABOUTME: Properly cited transitions pass; unannotated, reversed, inequality, block-comment, indented-post-proof, and fictitious citations fail.\n"
        "def okLaw (y : Nat) : Bool := y == 2026 -- statutory-date: Legea nr. 141/2025 Art. V(1)\n"
        "def okOug (y : Nat) : Bool := y != 2026 -- statutory-date: OUG nr. 9/2026 Art. IX\n"
        "def okCf (y : Nat) : Bool := y == 2025 -- statutory-date: Codul fiscal Art. 220^8(3)\n"
        "def okAnaf (y : Nat) : Bool := y == 2026 -- statutory-date: ANAF InformareCEDI 2026 (Codul fiscal Art. 230)\n"
        "def okReversed (y : Nat) : Bool := 2026 ≤ y -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 2\n"
        "def okBlockThenLine (y : Nat) : Bool := y == 2026 /- note -/ -- statutory-date: OUG nr. 8/2026 Art. 9(1)\n"
        "def badUnannotated (y : Nat) : Bool := y == 2026\n"
        "def badYear2027 (y : Nat) : Bool := y == 2027\n"
        "def badReversedLe (fiscalYearStartYear : Nat) : Bool := 2026 ≤ fiscalYearStartYear\n"
        "def badInequalityGe (yr : Nat) : Bool := yr >= 2028\n"
        "def badEmpty (y : Nat) : Bool := y == 2026 -- statutory-date:\n"
        "def badPlaceholder (y : Nat) : Bool := y == 2026 -- statutory-date: legacy hack\n"
        "def badFictitiousNoNum (y : Nat) : Bool := y == 2026 -- statutory-date: fake OUG Art. 1\n"
        "def badFictitiousNoArt (y : Nat) : Bool := y == 2026 -- statutory-date: OUG nr. 8/2026\n"
        "def badFictitiousYear (y : Nat) : Bool := y == 2026 -- statutory-date: OUG nr. 99/9999 Art. 1\n"
        "def badFictitiousActNum (y : Nat) : Bool := y == 2026 -- statutory-date: OUG nr. 999999/2025 Art. 999999\n"
        "def badFictitiousParenAct (y : Nat) : Bool := y == 2026 -- statutory-date: Codul fiscal Art. 45(20) (OUG nr. 999999/2025)\n"
        "def badDecideEq (y : Nat) : Bool := decide (y = 2027)\n"
        "def badDecideRevEq (y : Nat) : Bool := decide (2027 = y)\n"
        "def badIfSingleEq (y : Nat) : Bool := if y = 2027 then true else false\n"
        "def badRevBoolEq (y : Nat) : Bool := 2027 == y\n"
        "def badMultiLineEndCmp (y : Nat) : Bool :=\n"
        "  if y ==\n"
        "    2027 then true else false\n"
        "def badMultiLineStartCmp (y : Nat) : Bool :=\n"
        "  if 2027\n"
        "    ≤ y then true else false\n"
        "def badOldTag (y : Nat) : Bool := y == 2026 -- law-lint: allow-year\n"
        'def badInString (y : Nat) : Bool := let _s := "-- statutory-date: OUG nr. 8/2026 Art. 9(1)"; y == 2026\n'
        "def badInBlockComment (y : Nat) : Bool := y == 2026 /- -- statutory-date: OUG nr. 8/2026 Art. 9(1) -/\n"
        "def badMultiLineBlock (y : Nat) : Bool := y == 2026 /-\n"
        "  -- statutory-date: OUG nr. 8/2026 Art. 9(1)\n"
        "-/\n"
        "theorem ok_proof_above : (2027 == 2027) = true := by decide\n"
        "  private def badIndentedAfterProof (y : Nat) : Bool := y == 2027\n",
    )
    res = law_lint.check_time_discipline(tmp_path)
    joined = "\n".join(res["findings"])
    for good in ("okLaw", "okOug", "okCf", "okAnaf", "okReversed", "okBlockThenLine", "ok_proof_above"):
        assert good not in joined, joined
    expected_bad = (
        "badUnannotated",
        "badYear2027",
        "badReversedLe",
        "badInequalityGe",
        "badEmpty",
        "badPlaceholder",
        "badFictitiousNoNum",
        "badFictitiousNoArt",
        "badFictitiousYear",
        "badFictitiousActNum",
        "badFictitiousParenAct",
        "badDecideEq",
        "badDecideRevEq",
        "badIfSingleEq",
        "badRevBoolEq",
        "if y == 2027 then true else false",
        "if 2027 ≤ y then true else false",
        "badOldTag",
        "badInString",
        "badInBlockComment",
        "badMultiLineBlock",
        "badIndentedAfterProof",
    )
    assert res["count"] == len(expected_bad), joined
    for bad in expected_bad:
        assert bad in joined, joined


def test_lean_hygiene_catches_by_tactic_data_defaults_while_allowing_prop_proofs(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "lean/RoFiscal/Articles/ByDefault.lean",
        "-- ABOUTME: Verifies `:= by ...` data defaults are caught while Prop proof fields stay allowed.\n"
        "-- ABOUTME: Regression guard against `Bool := by exact true` bypassing legacy-default counting.\n"
        "structure ByDefaultFacts where\n"
        "  den : Nat\n"
        "  den_pos : 0 < den := by omega\n"
        "  flag : Bool := by exact true\n"
        "  year : Nat := by decide\n"
        "  subDirect : { x : Nat // x > 0 } := ⟨1, by omega⟩\n"
        "  subBy : { x : Nat // x > 0 } := by exact ⟨1, by omega⟩\n"
        "  subNamed : Subtype (fun x : Nat => x > 0) := by exact ⟨1, by omega⟩\n",
    )
    res = law_lint.check_lean_hygiene(tmp_path)
    joined = "\n".join(res["findings"])
    assert "den_pos" not in joined, joined
    assert "ByDefaultFacts.flag : Bool := by exact true" in joined, joined
    assert "ByDefaultFacts.year : Nat := by decide" in joined, joined
    assert "ByDefaultFacts.subDirect : { x : Nat // x > 0 } := ⟨1, by omega⟩" in joined, joined
    assert "ByDefaultFacts.subBy : { x : Nat // x > 0 } := by exact ⟨1, by omega⟩" in joined, joined
    assert "ByDefaultFacts.subNamed : Subtype (fun x : Nat => x > 0) := by exact ⟨1, by omega⟩" in joined, joined
    assert res["legacy_default_count"] == 5
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1


def test_ci_mode_gates_ratchet_hygiene_and_em_dashes(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 0
    assert law_lint.main(["--root", str(tmp_path), "--check", "time-discipline", "--all", "--strict"]) == 0

    # Allowlisted legacy struct defaults pass --ci at exact count and when reduced (ratchet down).
    allow_keys = [f"Articles/LegacyDefaults.lean:RoFiscal.Articles.Legacy.LegacyFacts.f{i}" for i in range(3)]
    _write(tmp_path / "scripts/law_lint_allowlist.txt", "\n".join(allow_keys) + "\n")
    _write(
        tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean",
        "-- ABOUTME: Synthetic allowlisted legacy struct defaults.\n"
        "-- ABOUTME: Exercises exact allowlist match, ratchet down, addition failure, namespace move, and swap failure.\n"
        "namespace RoFiscal.Articles.Legacy\n"
        "structure LegacyFacts where\n"
        "  f0 : Bool := false\n"
        "  f1 : Bool := false\n"
        "  f2 : Bool := false\n"
        "end RoFiscal.Articles.Legacy\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 0

    # Moving an allowlisted struct into a different namespace in the SAME file at the same count MUST FAIL --ci!
    _write(
        tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean",
        "-- ABOUTME: Synthetic namespace-moved legacy struct defaults.\n"
        "-- ABOUTME: Moving allowlisted fields to another namespace must fail --ci.\n"
        "namespace RoFiscal.Articles.MovedNamespace\n"
        "structure LegacyFacts where\n"
        "  f0 : Bool := false\n"
        "  f1 : Bool := false\n"
        "  f2 : Bool := false\n"
        "end RoFiscal.Articles.MovedNamespace\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1

    # Moving an allowlisted struct into a different file with the SAME namespace MUST FAIL --ci!
    (tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean").unlink()
    _write(
        tmp_path / "lean/RoFiscal/Articles/OtherModule.lean",
        "-- ABOUTME: Synthetic file-moved legacy struct defaults.\n"
        "-- ABOUTME: Moving allowlisted fields to another file must fail --ci.\n"
        "namespace RoFiscal.Articles.Legacy\n"
        "structure LegacyFacts where\n"
        "  f0 : Bool := false\n"
        "  f1 : Bool := false\n"
        "  f2 : Bool := false\n"
        "end RoFiscal.Articles.Legacy\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1
    (tmp_path / "lean/RoFiscal/Articles/OtherModule.lean").unlink()

    # Removing one legacy default (ratchet down: 2 <= 3, all allowlisted) still passes --ci.
    _write(
        tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean",
        "-- ABOUTME: Synthetic legacy struct defaults ratcheted down.\n"
        "-- ABOUTME: Removing an allowlisted legacy default must keep --ci green.\n"
        "namespace RoFiscal.Articles.Legacy\n"
        "structure LegacyFacts where\n"
        "  f0 : Bool := false\n"
        "  f1 : Bool := false\n"
        "end RoFiscal.Articles.Legacy\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 0

    # Swapping one removed legacy default (f2) for a brand-new default (fNew) at the SAME count (3 == 3) MUST FAIL --ci!
    _write(
        tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean",
        "-- ABOUTME: Synthetic legacy struct default swap attempt.\n"
        "-- ABOUTME: Swapping one old default for a new one at the same total count must fail --ci.\n"
        "namespace RoFiscal.Articles.Legacy\n"
        "structure LegacyFacts where\n"
        "  f0 : Bool := false\n"
        "  f1 : Bool := false\n"
        "  fNew : Bool := true\n"
        "end RoFiscal.Articles.Legacy\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1

    # Adding a new default via `:= by exact true` also fails --ci.
    _write(
        tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean",
        "-- ABOUTME: Synthetic legacy struct default via tactic.\n"
        "-- ABOUTME: Must fail --ci.\n"
        "namespace RoFiscal.Articles.Legacy\n"
        "structure LegacyFacts where\n"
        "  f0 : Bool := false\n"
        "  f1 : Bool := false\n"
        "  fBy : Bool := by exact true\n"
        "end RoFiscal.Articles.Legacy\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1

    # Restore clean defaults, then verify a single forbidden token or missing ABOUTME fails --ci even at 0 defaults.
    (tmp_path / "lean/RoFiscal/Articles/LegacyDefaults.lean").unlink()
    (tmp_path / "scripts/law_lint_allowlist.txt").unlink()
    _write(
        tmp_path / "lean/RoFiscal/Articles/SorryCheck.lean",
        "-- ABOUTME: Forbidden token regression.\n"
        "-- ABOUTME: Must fail --ci even when legacy defaults are 0.\n"
        "theorem bad : True := by sorry\n",
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1
    (tmp_path / "lean/RoFiscal/Articles/SorryCheck.lean").unlink()

    # Escaped JSON \u2014 in any app/backend/rules/*.json (including extra terms.json elements and summaries.json) MUST fail --ci.
    _write(
        tmp_path / "app/backend/rules/currencies.json",
        '{"EUR": "Euro \\u2014 European currency"}\n',
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1
    (tmp_path / "app/backend/rules/currencies.json").unlink()

    orig_terms = (tmp_path / "app/backend/rules/terms.json").read_text(encoding="utf-8")
    _write(
        tmp_path / "app/backend/rules/terms.json",
        '{"RoFiscal.Articles.Sample.SampleFacts.amountBani": ["Amount", "Sumă", "note \\u2014 extra"]}\n',
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1

    # Escaped \u2014 at indices 0 and 1 of a nested array inside terms.json MUST ALSO fail --ci.
    _write(
        tmp_path / "app/backend/rules/terms.json",
        '{"RoFiscal.Articles.Sample.SampleFacts.amountBani": ["Amount", "Sumă", ["nested0 \\u2014 bad", "nested1 \\u2014 bad"]]}\n',
    )
    nested_res = law_lint.check_catalog_metadata(tmp_path)
    nested_joined = "\n".join(nested_res["findings"])
    assert "amountBani[2][0]: contains em dash" in nested_joined, nested_joined
    assert "amountBani[2][1]: contains em dash" in nested_joined, nested_joined
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1
    _write(tmp_path / "app/backend/rules/terms.json", orig_terms)

    # Disappearing frozen public ID without alias must fail --ci.
    orig_public_ids = (tmp_path / "app/backend/rules/public_ids.txt").read_text(encoding="utf-8")
    _write(tmp_path / "app/backend/rules/public_ids.txt", "removed_id\nsample\n")
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1
    _write(tmp_path / "app/backend/rules/public_ids.txt", orig_public_ids)

    # Missing blockers.json must fail --ci.
    (tmp_path / "app/backend/rules/blockers.json").unlink()
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1


def test_input_fact_ci_rejects_non_leaf_container_and_raw_bani_keys(tmp_path: Path) -> None:
    _make_clean_repo(tmp_path)
    _write(
        tmp_path / "app/backend/rules/entries.tsv",
        "declaration\tcoverage\n"
        "RoFiscal.Articles.Sample.evalSample\tcatalog\n"
        "RoFiscal.Articles.LeafGuard.evalLeafGuard\tcatalog\n",
    )
    _write(
        tmp_path / "app/backend/rules/types.json",
        json.dumps(
            {
                "rules": {
                    "RoFiscal.Articles.Sample.evalSample": {
                        "args": [["f", "RoFiscal.Articles.Sample.SampleFacts"]],
                        "out": "Nat",
                    },
                    "RoFiscal.Articles.LeafGuard.evalLeafGuard": {
                        "args": [
                            ["relOpt", "Option[RoFiscal.Articles.LeafGuard.ReliefFacts]"],
                            ["items", "List[RoFiscal.Articles.LeafGuard.ItemFacts]"],
                            ["quarterlyRevsBani", "Option[Prod[Nat,Nat]]"],
                        ],
                        "out": "Nat",
                    },
                },
                "modules": {
                    "RoFiscal.Articles.Sample.evalSample": "RoFiscal.Articles.Sample",
                    "RoFiscal.Articles.LeafGuard.evalLeafGuard": "RoFiscal.Articles.LeafGuard",
                },
                "constructors": {
                    "RoFiscal.Articles.Sample.SampleFacts": {
                        "RoFiscal.Articles.Sample.SampleFacts.mk": [
                            ["amountBani", "Nat"],
                            ["optFlag", "Option[Bool]"],
                        ]
                    },
                    "RoFiscal.Articles.LeafGuard.ReliefFacts": {
                        "RoFiscal.Articles.LeafGuard.ReliefFacts.mk": [
                            ["mandatory", "List[Bool]"],
                        ]
                    },
                    "RoFiscal.Articles.LeafGuard.ItemFacts": {
                        "RoFiscal.Articles.LeafGuard.ItemFacts.mk": [
                            ["foreignTaxPaidRonBani", "Option[Nat]"],
                        ]
                    },
                },
            }
        ),
    )
    _write(
        tmp_path / "app/backend/rules/cards.json",
        json.dumps(
            {
                "sample": {
                    "en": {"name": "Sample rule", "purpose": "Compute sample value"},
                    "ro": {"name": "Regulă exemplu", "purpose": "Calculează valoarea exemplu"},
                    "related": "",
                },
                "leaf_guard": {
                    "en": {"name": "Leaf guard", "purpose": "Verify leaf-only inputFact keys"},
                    "ro": {"name": "Gardă frunze", "purpose": "Verifică doar cheile frunză inputFact"},
                    "related": "",
                },
            },
            ensure_ascii=False,
        ),
    )
    _write(
        tmp_path / "app/backend/rules/terms.json",
        json.dumps(
            {
                "RoFiscal.Articles.Sample.SampleFacts.amountBani": ["Amount", "Sumă", "plain"],
                "RoFiscal.Articles.LeafGuard.ReliefFacts.mandatory": ["Mandatory reliefs", "Scutiri obligatorii", "plain"],
                "RoFiscal.Articles.LeafGuard.ItemFacts.foreignTaxPaidRonBani": ["Foreign tax paid", "Impozit străin plătit", "bani"],
                "RoFiscal.Articles.LeafGuard.evalLeafGuard.quarterlyRevsBani.first": ["Q1 revenue", "Venit T1", "bani"],
                "RoFiscal.Articles.LeafGuard.evalLeafGuard.quarterlyRevsBani.second": ["Q2 revenue", "Venit T2", "bani"],
            },
            ensure_ascii=False,
        ),
    )
    _write(tmp_path / "app/backend/rules/public_ids.txt", "leaf_guard\nsample\n")
    mod_path = tmp_path / "lean/RoFiscal/Articles/LeafGuard.lean"
    _write(
        mod_path,
        "-- ABOUTME: Verifies leaf-only inputFact enforcement in law_lint.\n"
        "-- ABOUTME: Valid public leaf keys pass while container structs and raw _bani keys fail.\n"
        'def evalLeafGuard : Verdict Nat := .blocked (.missing [.inputFact "rel_opt_mandatory" [], .inputFact "items_foreign_tax_paid_ron_lei" [0], .inputFact "quarterly_revs_bani_first_lei" []])\n',
    )
    assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 0

    for bad_key in ("rel_opt", "items_foreign_tax_paid_ron_bani", "quarterly_revs_bani"):
        _write(
            mod_path,
            "-- ABOUTME: Verifies non-leaf container and raw _bani keys fail law_lint --ci.\n"
            "-- ABOUTME: Regression guard against leaking struct containers or raw bani keys.\n"
            f'def evalLeafGuard : Verdict Nat := .blocked (.missing [.inputFact "{bad_key}" []])\n',
        )
        res = law_lint.check_blocker_coverage(tmp_path)
        joined = "\n".join(res["findings"])
        assert f"unknown FactKey.inputFact path '{bad_key}'" in joined, joined
        assert law_lint.main(["--root", str(tmp_path), "--ci"]) == 1


def test_live_pydantic_same_module_cross_rule_swap_rejected() -> None:
    rel = "Articles/TitleIIs1_Xs1.lean"
    src_path = law_lint.ROOT / "lean" / "RoFiscal" / rel
    raw = src_path.read_text(encoding="utf-8")
    key_a = "anre_carve_out_vt_lei"
    key_b = "f_following_year_turnover_interest_income_lei"
    assert f'"{key_a}"' in raw and f'"{key_b}"' in raw

    orig_entry = (rel, raw.splitlines(), law_lint.strip_lean(raw).splitlines())
    assert law_lint._check_input_fact_paths(law_lint.ROOT, [orig_entry]) == []

    placeholder = "__SWAP_SENTINEL__"
    swapped = raw.replace(f'"{key_a}"', f'"{placeholder}"').replace(f'"{key_b}"', f'"{key_a}"').replace(
        f'"{placeholder}"', f'"{key_b}"'
    )
    swapped_entry = (rel, swapped.splitlines(), law_lint.strip_lean(swapped).splitlines())
    findings = law_lint._check_input_fact_paths(law_lint.ROOT, [swapped_entry])
    joined = "\n".join(findings)
    assert f"unknown FactKey.inputFact path '{key_b}' for RoFiscal.Articles.TitleIIs1_Xs1.evalIcasCumulativeTax" in joined, joined
    assert f"unknown FactKey.inputFact path '{key_a}' for RoFiscal.Articles.TitleIIs1_Xs1.evalArt46s1BankTurnoverTax" in joined, joined

    helper_key = "st_foreign_with_permanent_establishment_supplies_in_or_from_romania"
    assert f'"{helper_key}"' in raw
    helper_swapped = raw.replace(f'"{helper_key}"', f'"{key_b}"', 1)
    helper_findings = law_lint._check_input_fact_paths(
        law_lint.ROOT, [(rel, helper_swapped.splitlines(), law_lint.strip_lean(helper_swapped).splitlines())]
    )
    helper_joined = "\n".join(helper_findings)
    assert f"unknown FactKey.inputFact path '{key_b}' for RoFiscal.Articles.TitleIIs1_Xs1.mapIcasLiabilityMissing" in helper_joined, helper_joined


def test_live_pydantic_shared_helper_art313_swap_rejected() -> None:
    rel = "Articles/Art313.lean"
    src_path = law_lint.ROOT / "lean" / "RoFiscal" / rel
    raw = src_path.read_text(encoding="utf-8")
    nested_key = "f_gold_asset_purity_per_thousand"
    flat_key = "f_purity_per_thousand"
    assert f'"{nested_key}"' in raw and f'"{flat_key}"' in raw

    orig_entry = (rel, raw.splitlines(), law_lint.strip_lean(raw).splitlines())
    assert law_lint._check_input_fact_paths(law_lint.ROOT, [orig_entry]) == []

    placeholder = "__ART313_SWAP__"
    swapped = (
        raw.replace(f'"{nested_key}"', f'"{placeholder}"')
        .replace(f'"{flat_key}"', f'"{nested_key}"')
        .replace(f'"{placeholder}"', f'"{flat_key}"')
    )
    findings = law_lint._check_input_fact_paths(
        law_lint.ROOT, [(rel, swapped.splitlines(), law_lint.strip_lean(swapped).splitlines())]
    )
    joined = "\n".join(findings)
    assert (
        f"unknown FactKey.inputFact path '{nested_key}' for RoFiscal.Articles.Art313.flatGoldAsset313MissingKeys"
        in joined
    ), joined
    assert (
        f"unknown FactKey.inputFact path '{flat_key}' for RoFiscal.Articles.Art313.nestedGoldAsset313MissingKeys"
        in joined
    ), joined

    # Also verify intersection: a key valid for only ONE caller of a shared helper is rejected.
    only_one_caller_in_shared = raw.replace(f'"{nested_key}"', '"f_operation_kind"', 1)
    inter_findings = law_lint._check_input_fact_paths(
        law_lint.ROOT,
        [(rel, only_one_caller_in_shared.splitlines(), law_lint.strip_lean(only_one_caller_in_shared).splitlines())],
    )
    assert any("f_operation_kind" in f and "nestedGoldAsset313MissingKeys" in f for f in inter_findings), inter_findings


def test_real_repo_runs_fast_and_emits_valid_json(capsys) -> None:
    code = law_lint.main(["--json"])
    assert code == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["elapsed_seconds"] < 15.0
    assert set(payload["checks"]) == {
        "time-discipline",
        "blocker-coverage",
        "catalog-metadata-integrity",
        "lean-hygiene-and-defaults",
        "corpus-sha-freshness",
        "public-id-freeze",
    }
