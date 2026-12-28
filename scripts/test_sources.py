# ABOUTME: Verifies the extracted rule source citations in app/backend/rules/sources.json.
# ABOUTME: Checks duplicate keys, catalog membership, processed law corpus resolution, and extraction parity.
from __future__ import annotations

import json
import unittest
from datetime import date
from pathlib import Path

from app.backend.corpus import archived_fiscal_article
from app.backend.law_sources import PROCESSED_DIR, RELATED_ACTS, VALID_LAW_SOURCES
from app.backend.rules import cards, contract
from app.backend.treaty_texts import treaty_record

SOURCES_PATH = Path(contract.__file__).resolve().parent / "sources.json"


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
                elif source == "fiscal_code" and "." in designation:
                    number, _, day = designation.partition(".")
                    if not archived_fiscal_article(number, date.fromisoformat(day), include_reader_sources=True):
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
                elif source == "dtt":
                    if not treaty_record(designation):
                        unresolved.append((rule, source, designation))
                else:
                    act_id = RELATED_ACTS.get(source, source)
                    if not has_act_section(act_id, designation):
                        unresolved.append((rule, source, designation))
        self.assertEqual(unresolved, [], f"Unresolved citations: {unresolved[:10]}")

    def test_resolved_sources_preserve_conditional_citations_and_catalog_coverage(self) -> None:
        self.assertGreaterEqual(len(contract.NAMES), 1379)
        self.assertGreaterEqual(len(contract.RULE_SOURCES), 688)
        # Preserve conditional citations and the art467_land_fee_contract_schedule superset resolution.
        attire_refs = {(s["source"], s["designation"]) for s in cards.card("art68_attire")["sources"]}
        self.assertTrue({("legea_51_1995", "46"), ("legea_36_1995", "72")} <= attire_refs)
        self.assertIn(("hg_norme", "Titlul IX | pct. 66"), contract.RULE_SOURCES["art467_land_fee_contract_schedule"])
        self.assertIn(("hg_norme", "Titlul IX | pct. 85"), contract.RULE_SOURCES["art467_land_fee_contract_schedule"])
        # Every rule listed in sources.json must resolve to non-empty processed-corpus citations.
        empty_sources = [rule for rule in contract.RULE_SOURCES if not cards.card(rule, "en")["sources"]]
        self.assertEqual(empty_sources, [], f"Rules in sources.json with empty resolved sources: {empty_sources[:10]}")

    def test_only_calculations_without_a_served_authority_have_no_source(self) -> None:
        # Two EU coordination rules, a non-binding practical guide and the Romanian
        # MLI commencement date have no served instrument. A single treaty is not
        # the source of the country-wide earliest effective date.
        missing = {key for key in contract.NAMES if not cards.card(key)["sources"]}
        self.assertEqual(missing, {
            "eu_art13_projection_months", "eu_cooling_off_min_months",
            "is_practical_guide_marginal_indicator", "ro_mli_earliest_withholding_effective_day",
        })

    def test_cei_withdrawal_opens_the_amendment_and_its_commencement(self) -> None:
        # Art. 19 point 13 introduces Art. 96^2. The served Art. 96 concerns ordinary securities.
        refs = contract.RULE_SOURCES["cei_withdrawal"]
        self.assertIn(("legea_202_2026", "19"), refs)
        self.assertIn(("legea_202_2026", "20"), refs)
        self.assertNotIn(("fiscal_code", "96"), refs)
        law = json.loads((PROCESSED_DIR / "law_texts/legea_202_2026.json").read_text(encoding="utf-8"))
        self.assertIn("Articolul 96^2", law["sections"]["19"]["text"])

    def test_greenhouse_relief_links_the_2026_exemption_and_its_extension(self) -> None:
        for rule in ("art456_building_exemptions_and_greenhouse", "art456_relief_multiplier", "greenhouse_silo456_3"):
            with self.subTest(rule=rule):
                refs = contract.RULE_SOURCES[rule]
                self.assertIn(("oug_89_2025", "page_18"), refs)
                self.assertIn(("oug_52_2026", "I"), refs)
                self.assertIn(("oug_52_2026", "XV"), refs)

    def test_pension_excise_and_relief_rules_open_the_amendment_with_its_start_date(self) -> None:
        # Art. 69 dates the changes. The amounts and scope come from Art. 10 and the annexes.
        groups = {
            None: (
                "public_monthly_pension",
                "art154_and155_cass_exemption_and_scope",
                "art168_cass_duty_and_deadline",
                "art168_retroactive_cass",
                "art168_special_base_cass",
                "art220s8_transitional_regime_and_deadlines",
                "art435_alcohol_and_marking_restrictions",
                "art449_excise_contravention_sanction",
                "building_mandatory_exemption",
                "land_mandatory_exemption",
                "vehicle_mandatory_exemption",
            ),
            "annex_1": (
                "art342_cpi_indexation",
                "art343_cigarette_wap_and_retail_pricing",
                "cigarette_excise",
                "energy_excise_unit_rate",
                "section4_small_producer_annual_obligations",
            ),
            "annex_2": ("art442_single_product_excise", "non_harmonized_excise_lei"),
        }
        for annex, rules in groups.items():
            required = {"10", "69"}
            if annex:
                required.add(annex)
            for rule in rules:
                with self.subTest(rule=rule):
                    refs = contract.RULE_SOURCES.get(rule, ())
                    cited = {article for source, article in refs if source == "oug_54_2026"}
                    self.assertFalse(required - cited, (rule, required - cited))

    def test_title_x_links_the_original_repeal_and_the_amended_start_year(self) -> None:
        # Point 52 on page 16 originally said 2027. Article 11 replaces it with 2029.
        for rule in (
            "construction_asset_tax",
            "construction_tax_bill",
            "art496_and497_construction_scope_and_asset_eligibility",
            "art498_construction_base_mid_year_and_cit_deductibility",
            "art499_administration_and_budget",
            "art499_construction_tax_schedule",
            "art499_early_payment_bonus",
            "art499_modified_fiscal_year_eligibility",
        ):
            with self.subTest(rule=rule):
                refs = contract.RULE_SOURCES[rule]
                self.assertIn(("oug_89_2025", "page_16"), refs)
                self.assertIn(("oug_54_2026", "11"), refs)

    def test_transport_and_vat_thresholds_open_the_governing_provisions(self) -> None:
        refs = contract.RULE_SOURCES["e_transport_summary"]
        self.assertIn(("opanaf_1337_2024_order", "1"), refs)
        self.assertIn(("opanaf_1337_2024", "13"), refs)
        self.assertIn(("opanaf_1337_2024", "14"), refs)
        self.assertIn(("og_22_2025", "I"), contract.RULE_SOURCES["eu_small_enterprise_headroom"])

    def test_historical_rates_and_lease_duty_open_a_captured_text(self) -> None:
        for key in ("anaf_micro_rate", "anaf_micro_tax_rat", "anaf_micro_tax_quarterly_schedule_rat"):
            self.assertIn(("fiscal_code", "51.2025-01-01"), contract.RULE_SOURCES[key])
            self.assertNotIn(("fiscal_code", "51"), contract.RULE_SOURCES[key])
        self.assertIn(("fiscal_code", "83.2025-12-31"), contract.RULE_SOURCES["lease_registration"])
        self.assertIsNone(archived_fiscal_article("83", date(2025, 11, 2), include_reader_sources=True))
        self.assertIsNotNone(archived_fiscal_article("83", date(2025, 12, 31), include_reader_sources=True))
        self.assertIsNone(archived_fiscal_article("83", date(2025, 12, 31)))

    def test_registration_proof_selects_the_art_83_text_for_the_lease_event(self) -> None:
        rule = "lease_registration"
        self.assertIn("event_date", {field.key for field in contract.words(rule)})
        refs = set(cards.card_sources(rule))
        current = ("fiscal_code", "83")
        prior = ("fiscal_code", "83.2025-12-31")
        self.assertLessEqual({prior, current}, refs)
        for day, other in (("2025-11-02", current), ("2026-03-02", prior)):
            with self.subTest(day=day):
                self.assertEqual(set(cards.card_sources(rule, {"event_date": day})), refs - {other})
        self.assertEqual(set(cards.card_sources(rule, {"event_date": None})), refs)

    def test_income_year_selects_the_cass_ceiling_text_only_for_paired_articles(self) -> None:
        for rule, field, value in (
            ("income_norm_d212_verdict", "tax_year", "y2025"),
            ("d212_filing", "facts_income_year", 2025),
            ("company_payout_budget_summary", "facts_tax_year", 2025),
            ("target_net_payout_summary", "facts_tax_year", 2025),
            ("pfa_vs_micro", "facts_tax_year", 2025),
            ("art170_annual_cass_base_composition", "f_income_year", 2025),
            ("art174_independent_cass_and_reconciliation", "f_income_year", 2025),
            ("art174_sports_withholding_d112_and_feb_statement", "f_income_year", 2025),
            ("art174_bucket_a_cass", "f_income_year", 2025),
            ("art68s1_sports", "f_income_year", 2025),
            ("art68s1_sports_contract", "inp_payment_date", "2025-11-15"),
        ):
            with self.subTest(rule=rule):
                self.assertIn(field, {position.key for position in contract.words(rule)})
                refs = set(cards.card_sources(rule))
                current = refs & {("fiscal_code", "170"), ("fiscal_code", "174")}
                self.assertTrue(current)
                historical = {(source, f"{n}.2025-12-31") for source, n in current}
                self.assertLessEqual(historical, refs)
                self.assertEqual(set(cards.card_sources(rule, {field: "unknown"})), refs)
                self.assertEqual(set(cards.card_sources(rule, {field: "y2025-11-15"})), refs)
                self.assertEqual(set(cards.card_sources(rule, {field: value})), refs - current)
                later = 2026 if value == 2025 else value.replace("2025", "2026")
                self.assertEqual(set(cards.card_sources(rule, {field: later})), refs - historical)
        self.assertEqual(cards.card_sources("lease_registration", {"income_year": 2025}),
                         cards.card_sources("lease_registration"))
        self.assertIsNone(archived_fiscal_article("170", date(2025, 12, 31)))
        self.assertIsNone(archived_fiscal_article("170", date(2025, 11, 15), include_reader_sources=True))


if __name__ == "__main__":
    unittest.main()
