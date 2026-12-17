# ABOUTME: Exercises the entire calculation export without the hosted application.
# ABOUTME: Checks field identity, bilingual metadata, statutory defaults and public references.
import unittest

from app.backend.engine_inputs import ENGINE_INPUT_MODELS
from app.backend.model_inputs import model_input_schema
from scripts.export_model_inputs import model_inputs


class ModelInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = model_inputs()

    def test_selectors_resolve_to_the_correct_declarations(self):
        rules = self.data["rules"]
        selector = self.data["engines"]["fiscal_rule"]["schema"]["properties"]["rule"]
        self.assertListEqual(selector["enum"], list(rules))
        for rule, entry in rules.items():
            self.assertEqual(entry["declaration"].rsplit(".", 1)[-1], rule)
            self.assertEqual(entry["schema"]["properties"]["rule"]["const"], rule)
            fields = {position["key"] for position in entry["positions"]}
            self.assertLessEqual(fields, self.data["labels"].keys())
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
            for name, label in self.data["labels"].items():
                self.assertTrue(label[lang].strip(), (name, lang))
            for name, choices in self.data["options"].items():
                for key, label in choices.items():
                    self.assertTrue(label[lang].strip(), (name, key, lang))

    def test_model_defaults_preserve_proof_requirements(self):
        schema = self.data["engines"]["pfa_vs_micro"]["schema"]
        self.assertEqual(schema["properties"]["min_wage_jan1_lei"]["default"], "4050")
        self.assertNotIn("min_wage_jan1_lei", schema["required"])
        self.assertIn("min_wage_jan1_lei", ENGINE_INPUT_MODELS["pfa_vs_micro"].model_json_schema()["required"])
        annual_return = self.data["engines"]["d212"]["schema"]
        self.assertIsNone(annual_return["properties"]["min_wage_jan1_lei"].get("default"))
        self.assertNotIn("min_wage_jan1_lei", annual_return["required"])
        local = model_input_schema("title9_10_local_construction")
        self.assertEqual(local["required"].count("start_year"), 1)
        rule = self.data["rules"]["evalMinWage"]
        self.assertEqual([arg[0] for arg in rule["signature"]["args"]], ["s", "d"])
        self.assertEqual(rule["schema"]["properties"]["evalMinWage_s"]["x-confirmation-default"], "general")
        self.assertEqual(rule["positions"][-1]["unit"], "bani")


if __name__ == "__main__":
    unittest.main()
