# ABOUTME: Exercises the entire calculation export without the hosted application.
# ABOUTME: Checks field identity, bilingual metadata, statutory defaults and public references.
import typing
import unittest

from pydantic import BaseModel, ValidationError

from app.backend.engine_inputs import ENGINE_INPUT_MODELS
from app.backend.model_inputs import model_input_schema
from app.backend.rules.arguments import model_for
from app.backend.rules.contract import NAMES, public_rule_id, words
from app.backend.schema_common import Calendar, calendar_of
from scripts.export_model_inputs import model_inputs

# Whole-number inputs whose name holds "year" and that are not calendar years: ages, durations, counts and months
# within a year, and the place of a year within a period. Engine inputs by key, catalog inputs by Lean field name.
NOT_CALENDAR_YEARS = frozenset({
    "antique_age_years", "duration_years", "employee_age_years", "grant_duration_years", "group_commitment_years",
    "holder_age_years", "longest_yearly_stay_days", "tax_year_days", "useful_life_years",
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
        selector = self.data["engines"]["fiscal_rule"]["schema"]["properties"]["rule"]
        self.assertListEqual(selector["enum"], list(rules))
        for rule, entry in rules.items():
            self.assertEqual(public_rule_id(entry["declaration"].rsplit(".", 1)[-1]), rule)
            self.assertEqual(entry["schema"]["properties"]["rule"]["const"], rule)
            fields = {position["key"] for position in entry["positions"]}
            self.assertLessEqual(fields, entry["labels"].keys())
            for node in [entry["schema"], *entry["schema"].get("$defs", {}).values()]:
                self.assertLessEqual(node.get("properties", {}).keys(), fields | {"rule"}, rule)

    def test_every_engine_rule_field_and_choice_has_both_languages(self):
        for lang in ("en", "ro"):
            for name, entry in self.data["engines"].items():
                self.assertTrue(entry["label"][lang].strip(), name)
                schema = entry["schema"]
                for node in [schema, *schema.get("$defs", {}).values()]:
                    self.assertLessEqual(node.get("properties", {}).keys(), self.data["labels"].keys())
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

    def test_model_defaults_preserve_proof_requirements(self):
        schema = self.data["engines"]["pfa_vs_micro"]["schema"]
        self.assertEqual(schema["properties"]["minimum_wage_jan1_lei"]["default"], "4050")
        self.assertNotIn("minimum_wage_jan1_lei", schema["required"])
        self.assertIn("minimum_wage_jan1_lei", ENGINE_INPUT_MODELS["pfa_vs_micro"].model_json_schema()["required"])
        annual_return = self.data["engines"]["d212"]["schema"]
        self.assertIsNone(annual_return["properties"]["minimum_wage_jan1_lei"].get("default"))
        self.assertNotIn("minimum_wage_jan1_lei", annual_return["required"])
        local = model_input_schema("title9_10_local_construction")
        self.assertEqual(local["required"].count("start_year"), 1)
        rule = self.data["rules"]["minimum_wage"]
        self.assertEqual([arg[0] for arg in rule["signature"]["args"]], ["s", "d"])
        self.assertEqual(rule["schema"]["properties"]["s"]["x-confirmation-default"], "general")
        self.assertEqual(rule["positions"][-1]["unit"], "bani")

    def test_every_whole_number_named_after_a_year_says_whether_it_is_one(self):
        # The proof response marks an answer as projected from the years declared here, never from a key's spelling.
        undeclared = []
        for engine, model in ENGINE_INPUT_MODELS.items():
            for key, field in whole_number_fields(model):
                if "year" in key and calendar_of(field) is not Calendar.YEAR and key not in NOT_CALENDAR_YEARS:
                    undeclared.append(f"{engine}: {key}")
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


if __name__ == "__main__":
    unittest.main()
