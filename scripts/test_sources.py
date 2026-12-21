# ABOUTME: Verifies the extracted rule source citations in app/backend/rules/sources.json.
# ABOUTME: Checks duplicate keys, catalog membership, processed law corpus resolution, and extraction parity.
from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from app.backend.law_sources import PROCESSED_DIR, RELATED_ACTS, VALID_LAW_SOURCES
from app.backend.rules import cards, contract

SOURCES_PATH = Path(contract.__file__).resolve().parent / "sources.json"
PRE_EXTRACTION_RULE_SOURCES_SHA256 = "9c5403a7116a4fd6be895c3c605407fa6de167e9ddcd9a831dde7d92f44de8b6"
PRE_EXTRACTION_ALL_CARDS_SOURCES_SHA256 = "b89cd28fe72bd11f393729862690a3780358a66b5b77d83ef4a2634d224a3de6"


def _load_without_duplicate_keys(path: Path) -> dict[str, list[list[str]]]:
    duplicates: list[str] = []

    def check_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
        seen: set[str] = set()
        result: dict[str, object] = {}
        for key, value in pairs:
            if key in seen:
                duplicates.append(key)
            seen.add(key)
            result[key] = value
        return result

    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=check_pairs)
    if duplicates:
        raise AssertionError(f"Duplicate keys in {path.name}: {duplicates}")
    return data


def _canonical_sha256(obj: object) -> str:
    payload = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


class RuleSourcesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_sources = _load_without_duplicate_keys(SOURCES_PATH)

    def test_sources_json_has_no_duplicate_keys_and_valid_shape(self) -> None:
        self.assertIsInstance(self.raw_sources, dict)
        self.assertEqual(len(self.raw_sources), len(contract.RULE_SOURCES))
        for rule, refs in self.raw_sources.items():
            self.assertIsInstance(refs, list, rule)
            seen_refs: set[tuple[str, str]] = set()
            for pair in refs:
                self.assertIsInstance(pair, list, (rule, pair))
                self.assertEqual(len(pair), 2, (rule, pair))
                source, designation = pair
                self.assertIsInstance(source, str, (rule, pair))
                self.assertIsInstance(designation, str, (rule, pair))
                self.assertTrue(source.strip() and designation.strip(), (rule, pair))
                key = (source, designation)
                self.assertNotIn(key, seen_refs, f"Duplicate citation {key} in {rule}")
                seen_refs.add(key)
            self.assertEqual(contract.RULE_SOURCES[rule], tuple((s, d) for s, d in refs), rule)

    def test_every_calculation_id_in_sources_exists_in_names(self) -> None:
        unknown = sorted(set(self.raw_sources) - set(contract.NAMES))
        self.assertEqual(unknown, [], f"Unknown calculation IDs in sources.json: {unknown}")
        self.assertEqual(
            contract.DEADLINE_SOURCES,
            (("cpf", "75"), ("cpc_134_2010", "181"), ("codul_muncii", "139")),
        )
        for group_name in ("EXCISE_SOURCES", "CONSIGNEE_SOURCES", "CONSIGNOR_SOURCES", "EXPORTER_SOURCES"):
            group = getattr(contract, group_name)
            self.assertTrue(group, group_name)
            for rule, refs in group.items():
                self.assertIn(rule, contract.RULE_SOURCES, (group_name, rule))
                self.assertEqual(refs, contract.RULE_SOURCES[rule], (group_name, rule))

    def test_every_source_ref_resolves_in_processed_law_corpus(self) -> None:
        fc = json.loads((PROCESSED_DIR / "fiscal_code_official.json").read_text(encoding="utf-8"))
        fc_articles = (
            {str(a["desig_str"]) for a in fc["articles"]}
            if isinstance(fc["articles"], list)
            else set(fc["articles"].keys())
        )
        hg = json.loads((PROCESSED_DIR / "hg_1_2016_norme.json").read_text(encoding="utf-8"))
        hg_points = {p["point_key"] for p in hg["points"]}
        cpf = json.loads((PROCESSED_DIR / "cpf_207_2015.json").read_text(encoding="utf-8"))
        cpf_articles = (
            {str(a["desig_str"]) for a in cpf["articles"]}
            if isinstance(cpf["articles"], list)
            else set(cpf["articles"].keys())
        )
        law_texts_dir = PROCESSED_DIR / "law_texts"
        act_sections: dict[str, set[str]] = {}

        def has_act_section(act_id: str, designation: str) -> bool:
            if act_id not in act_sections:
                path = law_texts_dir / f"{act_id}.json"
                self.assertTrue(path.exists(), f"Missing processed law text file for {act_id}")
                data = json.loads(path.read_text(encoding="utf-8"))
                act_sections[act_id] = set(data.get("sections", {}).keys()) | {"overview"}
            return designation in act_sections[act_id]

        unresolved: list[tuple[str, str, str]] = []
        for rule in contract.NAMES:
            en_sources = cards.card(rule, "en")["sources"]
            ro_sources = cards.card(rule, "ro")["sources"]
            self.assertEqual(en_sources, ro_sources, rule)
            for item in en_sources:
                source, designation = item["source"], item["designation"]
                if source not in VALID_LAW_SOURCES:
                    unresolved.append((rule, source, designation))
                elif source == "fiscal_code":
                    if designation not in fc_articles:
                        unresolved.append((rule, source, designation))
                elif source == "hg_norme":
                    if designation not in hg_points and designation not in fc_articles:
                        unresolved.append((rule, source, designation))
                elif source == "cpf":
                    if designation not in cpf_articles:
                        unresolved.append((rule, source, designation))
                else:
                    act_id = RELATED_ACTS.get(source, source)
                    if not has_act_section(act_id, designation):
                        unresolved.append((rule, source, designation))
        self.assertEqual(unresolved, [], f"Unresolved citations: {unresolved[:10]}")

    def test_resolved_sources_match_pre_extraction_snapshot(self) -> None:
        self.assertEqual(len(contract.NAMES), 1242)
        self.assertEqual(len(contract.RULE_SOURCES), 551)
        # Preserve conditional citations and the art467_land_fee_contract_schedule superset resolution.
        attire_refs = {(s["source"], s["designation"]) for s in cards.card("art68_attire")["sources"]}
        self.assertTrue({("legea_51_1995", "46"), ("legea_36_1995", "72")} <= attire_refs)
        self.assertIn(("hg_norme", "Titlul IX | pct. 66"), contract.RULE_SOURCES["art467_land_fee_contract_schedule"])
        self.assertIn(("hg_norme", "Titlul IX | pct. 85"), contract.RULE_SOURCES["art467_land_fee_contract_schedule"])

        rule_sources_serial = {k: [list(p) for p in v] for k, v in contract.RULE_SOURCES.items()}
        self.assertEqual(_canonical_sha256(rule_sources_serial), PRE_EXTRACTION_RULE_SOURCES_SHA256)

        all_cards_sources = {rule: cards.card(rule, "en")["sources"] for rule in contract.NAMES}
        self.assertEqual(_canonical_sha256(all_cards_sources), PRE_EXTRACTION_ALL_CARDS_SOURCES_SHA256)


if __name__ == "__main__":
    unittest.main()
