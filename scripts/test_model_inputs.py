# ABOUTME: Exercises the entire calculation export without the hosted application.
# ABOUTME: Checks field identity, bilingual metadata, statutory defaults and public references.
from datetime import date
import typing
import unittest

from pydantic import BaseModel, ValidationError

from app.backend.corpus import coverage, proof_layer
from app.backend.model_inputs import model_input_schema
from app.backend.rules.arguments import chat_assumptions_for, model_for
from app.backend.rules.cards import card_area, card_route_article, card_tier
from app.backend.rules.contract import NAMES, public_rule_id, words
from app.backend.schema_common import Calendar, calendar_of, dated_value
from scripts.export_model_inputs import model_inputs

# Whole-number inputs whose name holds "year" and that are not calendar years: ages, durations, counts and months
# within a year, and the place of a year within a period, by Lean field name.
NOT_CALENDAR_YEARS = frozenset({
    "activeDaysInYear", "activeLettingDaysInYear", "activeMonthsInRegYear", "adjustmentPeriodYears", "ageYears",
    "antiqueAgeYears", "childAgeYears", "commitmentYears", "completedConsolidationYears",
    "consecutiveUncultivatedYears", "consecutiveUnworkedYears", "councilReliefDurationYearsArt489_1_1",
    "cumulatedDaysInYear", "durationFiscalYears", "durationYears", "electionDurationYears", "employeeAgeYears",
    "firstFilingMonthInCurrentYear", "firstModifiedFiscalYearStartMonth", "fiscalYearAfterAdmission",
    "fullMonthsInYear", "grantDurationYears", "groupCommitmentYears", "holderAgeYears",
    "incorporationMonthInYear", "longestYearlyStayDays", "maintenancesThisCalendarYear",
    "midYearArt150ExemptionMonth", "midYearExemptionMonths", "offenceCountInCalendarYear",
    "offenceCountInYear", "operationsCountInCalendarYear", "payerFiscalYearStartMonth",
    "periodYears", "priorYearOperatingMonthsCount", "recipientAgeYears", "renewalContinuationYears",
    "resaleTransactionsInCalendarYear", "taxYearDays", "totalDaysInYear", "totalYearDays",
    "usefulLifeYears", "yearIndexInScope",
    "years", "yearsHeldAfterConstitution", "yearsSinceLastRecalculation",
})


def whole_number_fields(model, seen=None):
    """Every whole-number field of a model and of the records nested in it, as (key, field)."""
    seen = set() if seen is None else seen
    if model in seen:
        return
    seen.add(model)
    for key, field in model.model_fields.items():
        kinds = list(_kinds(field.annotation))
        for kind in kinds:
            if isinstance(kind, type) and issubclass(kind, BaseModel):
                yield from whole_number_fields(kind, seen)
        if int in kinds:
            yield key, field


def _kinds(annotation):
    yield annotation
    for arg in typing.get_args(annotation):
        yield from _kinds(arg)


class ModelInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = model_inputs()

    def test_selectors_resolve_to_the_correct_declarations(self):
        rules = self.data["rules"]
        selector = self.data["selector_schema"]["properties"]["rule"]
        self.assertListEqual(selector["enum"], list(rules))
        for rule, entry in rules.items():
            self.assertEqual(public_rule_id(entry["declaration"].rsplit(".", 1)[-1]), rule)
            self.assertEqual(entry["schema"]["properties"]["rule"]["const"], rule)
            fields = {position["key"] for position in entry["positions"]}
            self.assertLessEqual(fields, entry["labels"].keys())
            for node in [entry["schema"], *entry["schema"].get("$defs", {}).values()]:
                self.assertLessEqual(node.get("properties", {}).keys(), fields | {"rule"}, rule)

    def test_every_rule_field_and_choice_has_both_languages(self):
        for lang in ("en", "ro"):
            for name, entry in self.data["rules"].items():
                card = entry["card"][lang]
                for field in ("name", "purpose", "evidence", "result", "excludes"):
                    self.assertTrue(card[field].strip(), (name, field, lang))
                for ref in card["sources"]:
                    self.assertIn(ref["source"], self.data["law"]["sources"], name)
                for key, label in entry["labels"].items():
                    self.assertTrue(label[lang].strip(), (name, key, lang))
                for key, choices in entry["options"].items():
                    for choice, label in choices.items():
                        self.assertTrue(label[lang].strip(), (name, key, choice, lang))
            for name, label in self.data["labels"].items():
                self.assertTrue(label[lang].strip(), (name, lang))
            for name, choices in self.data["options"].items():
                for key, label in choices.items():
                    self.assertTrue(label[lang].strip(), (name, key, lang))

    def test_model_defaults_and_dated_parameters_preserve_proof_requirements(self):
        self.assertEqual(dated_value("minimumGrossWage", date(2026, 1, 1)), "4050")
        rule = self.data["rules"]["minimum_wage"]
        self.assertEqual(model_input_schema("minimum_wage"), rule["schema"])
        self.assertEqual([arg[0] for arg in rule["signature"]["args"]], ["s", "d"])
        self.assertEqual(rule["schema"]["properties"]["s"]["x-confirmation-default"], "general")
        self.assertEqual(rule["positions"][-1]["unit"], "bani")
        areas = coverage(proof_layer())
        self.assertEqual(sum(area["calculations"] for area in areas), len(NAMES))

    def test_every_whole_number_named_after_a_year_says_whether_it_is_one(self):
        # The proof response marks an answer as projected from the years declared here, never from a key's spelling.
        undeclared = []
        for rule in NAMES:
            positions = {position.key: position for position in words(rule)}
            for key, field in whole_number_fields(model_for(rule)):
                position = positions[key]
                name = position.ref.rsplit(".", 1)[-1]
                self.assertEqual(calendar_of(field) is Calendar.YEAR, position.unit == "year", key)
                if "year" in name.lower() and position.unit == "plain" and name not in NOT_CALENDAR_YEARS:
                    undeclared.append(f"{rule}: {position.ref}")
        self.assertEqual(undeclared, [], "Declare each as a calendar year (CalendarYear, or unit \"year\" in "
                         "terms.json) or list it in NOT_CALENDAR_YEARS")

    def test_all_catalog_rules_build_input_models_and_string_validators(self):
        self.assertEqual(len(NAMES), 1379)
        for rule in NAMES:
            model = model_for(rule)
            self.assertIn("rule", model.model_fields, rule)
        # art69_income_norm accepts a 64-char lowercase hex SHA-256 schedule digest and rejects invalid text.
        art69_model = model_for("art69_income_norm")
        valid_sha = "a1b2c3d4" * 8
        base_art69 = {
            "rule": "art69_income_norm",
            "facts_is_liberal_profession": False,
            "facts_has_mixed_non_norm_activity": False,
            "facts_prior_year_gross_lei": "0",
            "facts_eval_year": 2026,
        }
        ok = art69_model.model_validate({
            **base_art69,
            "facts_activities": [
                {
                    "facts_activities_schedule_sha256": valid_sha,
                    "facts_activities_in_norm_nomenclature": True,
                    "facts_activities_schedule_checked": True,
                }
            ],
        })
        self.assertEqual(ok.facts_activities[0].facts_activities_schedule_sha256, valid_sha)
        ok_empty = art69_model.model_validate({
            **base_art69,
            "facts_eval_year": 2025,
            "facts_activities": [
                {
                    "facts_activities_schedule_sha256": "",
                    "facts_activities_in_norm_nomenclature": True,
                    "facts_activities_schedule_checked": True,
                }
            ],
        })
        self.assertEqual(ok_empty.facts_activities[0].facts_activities_schedule_sha256, "")
        with self.assertRaises(ValidationError):
            art69_model.model_validate({
                **base_art69,
                "facts_activities": [
                    {
                        "facts_activities_schedule_sha256": "RO",
                        "facts_activities_in_norm_nomenclature": True,
                        "facts_activities_schedule_checked": True,
                    }
                ],
            })
        # ISO-2 country-code String fields still enforce ^[A-Z]{2}$.
        treaty_model = model_for("consulting_treaty")
        base_treaty = {
            "rule": "consulting_treaty",
            "f_iso2": "DE",
            "f_payment_date": "2026-03-15",
            "f_gross_lei": "10000",
            "f_ordinary_consultancy": True,
            "f_performed_in_romania": False,
            "f_romanian_permanent_establishment": "none",
            "f_certificate_valid_at_payment": True,
            "f_business_profits": "exclusive_residence",
            "f_anti_abuse_passed": True,
        }
        ok_cc = treaty_model.model_validate(base_treaty)
        self.assertEqual(ok_cc.f_iso2, "DE")
        with self.assertRaises(ValidationError):
            treaty_model.model_validate({**base_treaty, "f_iso2": valid_sha})

    def test_input_rules_json_valid_and_enforced(self):
        import json
        from pathlib import Path

        from app.backend.rules.contract import CTORS, RULES

        rules_dir = Path(__file__).resolve().parents[1] / "app/backend/rules"
        cfg = json.loads((rules_dir / "input_rules.json").read_text(encoding="utf-8"))
        all_paths = {pos.path for rule in NAMES for pos in words(rule)}
        all_refs = {pos.ref for rule in NAMES for pos in words(rule)}
        all_field_names = {
            fname
            for ctor_map in CTORS.values()
            for fields in ctor_map.values()
            for fname, _ in fields
        } | {
            aname
            for rsig in RULES.values()
            for aname, _ in rsig.get("args", ())
        }

        for ref in cfg["iso_fields"]:
            self.assertIn(ref, all_refs, ref)
        for fmt_list in cfg["string_formats"].values():
            for fname in fmt_list:
                self.assertIn(fname, all_field_names, fname)
        sc = cfg["scalar_constraints"]
        for path in sc["by_path"]:
            self.assertIn(path, all_paths, path)
        for ref in sc["by_ref"]:
            self.assertIn(ref, all_refs, ref)
        for item in sc["by_module_field"]:
            prefix = item["module_prefix"]
            for fname in item["fields"]:
                self.assertTrue(
                    any(r.startswith(prefix) and r.rsplit(".", 1)[-1] == fname for r in all_refs),
                    (prefix, fname),
                )
        for prefix in sc["date_bounds_by_path_prefix"]:
            self.assertTrue(any(p.startswith(prefix) for p in all_paths), prefix)
        for path in sc["locked_default_paths"]:
            self.assertIn(path, all_paths, path)
        for suffix in (*sc["hundredths_positive_ref_suffixes"], *sc["positive_int_ref_suffixes"]):
            self.assertTrue(any(r.endswith(suffix) for r in all_refs), suffix)
        for path in cfg["list_lengths"]:
            self.assertIn(path, all_paths, path)
        for ref in cfg["function_arguments"]:
            rule_name, param = ref.rsplit(".", 1)
            self.assertIn(rule_name, RULES, ref)
            self.assertIn(param, {p for p, _ in RULES[rule_name]["args"]}, ref)
        for ty, spec in cfg["record_conflicts"].items():
            self.assertIn(ty, CTORS, ty)
            self.assertTrue(spec["en"].strip() and spec["ro"].strip(), (ty, spec))
            self.assertNotIn("\u2014", spec["en"] + spec["ro"], (ty, spec))
        for rule, specs in cfg["missing_priority"].items():
            self.assertIn(rule, NAMES, rule)
            mfields = set(model_for(rule).model_fields)
            for spec in specs:
                self.assertIn(spec["when"]["field"], mfields, (rule, spec))
                for fld in spec["fields"]:
                    self.assertIn(fld, mfields, (rule, fld))
        for rule, specs in cfg["conflicts"].items():
            self.assertIn(rule, NAMES, rule)
            mfields = set(model_for(rule).model_fields)
            for spec in specs:
                self.assertTrue(spec["en"].strip() and spec["ro"].strip(), (rule, spec))
                self.assertNotIn("\u2014", spec["en"] + spec["ro"], (rule, spec))
                if "when" in spec:
                    self.assertIn(spec["when"]["field"], mfields, (rule, spec))
                for key in ("field", "limit_field", "factor_field"):
                    if key in spec:
                        self.assertIn(spec[key], mfields, (rule, key, spec))
                for fld in spec.get("fields", ()):
                    self.assertIn(fld, mfields, (rule, fld))
        # Spot-check real constraint enforcement through model_for:
        with self.assertRaises(ValidationError):
            model_for("dividend_cass_base").model_validate({
                "rule": "dividend_cass_base",
                "gross_lei": "10000",
                "withheld_lei": "15000",
                "is_paid": True,
            })
        with self.assertRaises(ValidationError):
            model_for("d212_bonus").model_validate({
                "rule": "d212_bonus",
                "income_year": 2026,
                "annual_income_tax_rounded_lei": "1000",
                "filing_date": "2026-04-01",
                "payment_date": "2026-04-01",
                "all_obligations_incl_art180_paid": True,
            })
        with self.assertRaises(ValidationError):
            model_for("anaf_micro_tax_quarterly_schedule_rat").model_validate({
                "rule": "anaf_micro_tax_quarterly_schedule_rat",
                "quarterly_bases_lei": ["1000", "2000", "3000"],
                "has_listed_caen": False,
                "rate": "4.9770",
            })
        with self.assertRaises(ValidationError):
            model_for("has_holding_years_met").model_validate({
                "rule": "has_holding_years_met",
                "leg_share_num": 3,
                "leg_share_den": 2,
                "leg_held_since_date": "2024-01-01",
                "at_date": "2026-01-01",
                "years": 1,
            })

    def test_rules_python_modules_contain_zero_fiscal_literals(self):
        import ast
        from pathlib import Path

        from app.backend.rules.contract import CTORS, ENTITY, RULES

        rules_dir = Path(__file__).resolve().parents[1] / "app/backend/rules"
        generic_protocol = frozenset({
            "answer", "area", "bani", "cents", "date", "declaration", "evidence", "facts",
            "field", "fields", "first", "items", "keys", "kind", "lei", "pct",
            "purpose", "rate", "ref", "required", "ron4", "source", "sources",
            "status", "tier", "value", "year",
        })
        allowed_lean_prefixes = frozenset({ENTITY, "eval"})
        allowed_ref_suffixes = frozenset({".title", ".answer", ".mk"})
        calc_ids = set(NAMES)
        field_keys = {pos.key for rule in NAMES for pos in words(rule)} - generic_protocol
        lean_paths = {pos.path for rule in NAMES for pos in words(rule)}
        lean_refs = {pos.ref for rule in NAMES for pos in words(rule)}
        lean_field_names = (
            {
                fname
                for ctor_map in CTORS.values()
                for fields in ctor_map.values()
                for fname, _ in fields
            }
            | {
                aname
                for rsig in RULES.values()
                for aname, _ in rsig.get("args", ())
            }
        ) - generic_protocol
        for fname in ("contract.py", "cards.py", "arguments.py", "blockers.py"):
            tree = ast.parse((rules_dir / fname).read_text(encoding="utf-8"))
            calc_hits = []
            field_hits = []
            lean_hits = []
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, str):
                    val = node.value
                    if val in calc_ids:
                        calc_hits.append((node.lineno, val))
                    if val in field_keys:
                        field_hits.append((node.lineno, val))
                    if val in lean_paths or val in lean_refs or val in lean_field_names:
                        lean_hits.append((node.lineno, val))
                    elif val not in allowed_lean_prefixes and (
                        val.startswith(("RoFiscal.Articles.", "RoFiscal.Calculations.", "eval"))
                        or (
                            val.startswith(".")
                            and val not in allowed_ref_suffixes
                            and any(r.endswith(val) for r in lean_refs)
                        )
                    ):
                        lean_hits.append((node.lineno, val))
                elif isinstance(node, ast.Attribute) and node.attr in field_keys:
                    field_hits.append((node.lineno, f".{node.attr}"))
            self.assertEqual(calc_hits, [], f"{fname} contains calculation ID literals: {calc_hits}")
            self.assertEqual(field_hits, [], f"{fname} contains fiscal field key literals: {field_hits}")
            self.assertEqual(lean_hits, [], f"{fname} contains Lean field/path literals: {lean_hits}")

    def test_chat_assumptions_json_valid_and_safe(self):
        import json
        from pathlib import Path
        from pydantic import TypeAdapter

        rules_dir = Path(__file__).resolve().parents[1] / "app/backend/rules"
        cfg = json.loads((rules_dir / "chat_assumptions.json").read_text(encoding="utf-8"))
        self.assertTrue(cfg)
        for rule, specs in cfg.items():
            self.assertIn(rule, NAMES, rule)
            model = model_for(rule)
            mfields = set(model.model_fields) - {"rule"}
            for spec in specs:
                for k, v in spec.get("values", {}).items():
                    self.assertIn(k, mfields, (rule, k))
                    TypeAdapter(model.model_fields[k].annotation).validate_python(v)
                for k in spec.get("when", {}):
                    self.assertIn(k, mfields, (rule, k))
                for list_k in ("when_present", "when_present_any", "unless_any", "unless_unknown"):
                    for k in spec.get(list_k, ()):
                        self.assertIn(k, mfields, (rule, list_k, k))
                for dst, src in spec.get("copy_from", {}).items():
                    self.assertIn(dst, mfields, (rule, dst))
                    self.assertIn(src, mfields, (rule, src))
                yb = spec.get("year_bounds_from")
                if yb is not None:
                    for yk, fv in yb.items():
                        self.assertIn(fv, mfields, (rule, yk, fv))

        # Omitted inputs: chat_assumptions_for supplies confirmation baselines.
        payslip_omitted = chat_assumptions_for("payslip", {}, set())
        self.assertEqual(payslip_omitted["facts_sector"], "general")
        self.assertEqual(payslip_omitted["facts_working_conditions"], "normal")
        self.assertEqual(payslip_omitted["facts_pit_exemption"], "none")
        self.assertFalse(payslip_omitted["facts_exempt_from_cas_art141"])
        self.assertNotIn("facts_is_base_function", payslip_omitted)
        self.assertNotIn("facts_fringe_benefits33", payslip_omitted)

        # Explicitly unknown inputs: never populated, and unless_any / unless_unknown rules are skipped.
        payslip_unknown = chat_assumptions_for(
            "payslip", {}, {"facts_sector", "facts_personal_dependants"}
        )
        self.assertNotIn("facts_sector", payslip_unknown)
        self.assertNotIn("facts_personal_dependants", payslip_unknown)
        self.assertNotIn("facts_personal_school_children", payslip_unknown)

        # Explicitly contrary inputs: never overridden.
        payslip_contrary = chat_assumptions_for(
            "payslip",
            {"facts_sector": "it", "facts_meal_vouchers_lei": ["40"]},
            set(),
        )
        self.assertNotIn("facts_sector", payslip_contrary)
        self.assertNotIn("facts_meal_vouchers_lei", payslip_contrary)
        self.assertNotIn("facts_receives_meal_vouchers", payslip_contrary)

        # Direct proof validation remains strict for statutory attestations & conditional inputs.
        with self.assertRaises(ValidationError):
            model_for("cigarette_excise").model_validate({
                "rule": "cigarette_excise",
                "d_date": "2026-04-01",
                "op": "exit_from_suspension",
                "lot_physical_packs": 1,
                "lot_rolls_per_pack": 20,
                "lot_roll_length_mm_excl_filter": 65,
                "lot_declared_retail_price_per_pack_lei": "30",
            })
        cig_assumed = chat_assumptions_for("cigarette_excise", {}, set())
        self.assertEqual(
            cig_assumed,
            {
                "lot_is_confiscated_unknown_rsp": False,
                "lot_is_non_tobacco_medical": False,
                "lot_is_scientific_quality_test": False,
            },
        )
        cig_contrary = chat_assumptions_for(
            "cigarette_excise", {"lot_is_non_tobacco_medical": True}, {"lot_is_scientific_quality_test"}
        )
        self.assertEqual(cig_contrary, {"lot_is_confiscated_unknown_rsp": False})

        with self.assertRaises(ValidationError):
            model_for("vehicle_tax_and_instalments").model_validate({
                "rule": "vehicle_tax_and_instalments",
                "facts_tax_year": 2026,
                "facts_vehicle_class": "car",
                "facts_propulsion": "electric",
                "facts_exempt_vehicle": False,
            })
        self.assertEqual(
            chat_assumptions_for("vehicle_tax_and_instalments", {}, set()),
            {"facts_disability": "none"},
        )
        self.assertEqual(
            chat_assumptions_for("vehicle_tax_and_instalments", {"facts_disability": "severe"}, set()),
            {},
        )

        # Requested-output and year-bounds derivation checks.
        self.assertEqual(chat_assumptions_for("art76_fringe_order_and_cap", {}, set()), {})
        self.assertEqual(
            chat_assumptions_for("art76_fringe_order_and_cap", {}, set(), requested_output="ceiling"),
            {"ordered_items": [], "receives_meal_vouchers": False, "receives_holiday_vouchers": False},
        )
        div_bounds = chat_assumptions_for(
            "dividend_withholding",
            {"inp_approved_date": "2026-11-09", "inp_paid_date": "2026-11-09"},
            set(),
        )
        self.assertEqual(div_bounds["inp_approval_fiscal_year_first_date"], "2026-01-01")
        self.assertEqual(div_bounds["inp_approval_fiscal_year_last_date"], "2026-12-31")
        self.assertFalse(div_bounds["inp_at_payment_recipient_is_pension_fund"])
        self.assertNotIn("inp_at_close_recipient_is_pension_fund", div_bounds)

        # List[Scalar] with [] default must accept both omitted and populated lists.
        d212_empty = model_for("d212_filing").model_validate({"rule": "d212_filing", "facts_income_year": 2026})
        self.assertEqual(d212_empty.facts_return_facts_independent_activities_net_lei, [])
        d212_filled = model_for("d212_filing").model_validate({
            "rule": "d212_filing",
            "facts_income_year": 2026,
            "facts_return_facts_independent_activities_net_lei": ["10000"],
        })
        self.assertEqual(len(d212_filled.facts_return_facts_independent_activities_net_lei), 1)

    def test_cards_routing_metadata_valid(self):
        import json
        import re
        from pathlib import Path

        root = Path(__file__).resolve().parents[1]
        cov_areas = {
            a["id"]
            for a in json.loads((root / "app/data/coverage.json").read_text(encoding="utf-8"))["areas"]
        }
        primaries = [r for r in NAMES if card_tier(r) == "primary"]
        self.assertGreaterEqual(len(primaries), 40)
        for rule in NAMES:
            tier = card_tier(rule)
            if tier is not None:
                self.assertEqual(tier, "primary", rule)
            area = card_area(rule)
            if area is not None:
                self.assertIn(area, cov_areas, (rule, area))
            rart = card_route_article(rule)
            if rart is not None:
                self.assertRegex(rart, r"^\d+(?:\^\d+)?$", (rule, rart))
        self.assertEqual(card_route_article("salary_filing_deadline"), "147")
        self.assertEqual(card_route_article("vat_price_breakdown"), "291")
        self.assertEqual(card_area("art59_departure_form_due"), "nonresidents")
        self.assertEqual(card_area("dividend_rate_for_distributed_year"), "capgains")
        self.assertEqual(card_area("pfa_vs_micro"), "micro")
        self.assertEqual(card_route_article("imca_advance_quarterly"), "41")
        self.assertEqual(card_area("art123s1_redirection"), "d212")


if __name__ == "__main__":
    unittest.main()
