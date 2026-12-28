# ABOUTME: Exercises the entire calculation export without the hosted application.
# ABOUTME: Checks field identity, bilingual metadata, statutory defaults and public references.
from datetime import date
import typing
import unittest

from pydantic import BaseModel, ValidationError

from app.backend.corpus import coverage, proof_layer
from app.backend.counties import county_directory, county_record
from app.backend.model_inputs import model_input_schema
from app.backend.rules.arguments import (
    _alternatives,
    _scalar,
    chat_assumption_replaces_null,
    chat_assumptions_for,
    model_for,
)
from app.backend.rules.cards import card, card_area, card_route_article, card_tier
from app.backend.rules.contract import NAMES, VERDICT, inputs, parts, public_rule_id, words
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

    def test_related_calculations_use_distinct_public_ids(self):
        for rule in NAMES:
            with self.subTest(rule=rule):
                related = card(rule, "en")["related"]
                self.assertEqual(related, card(rule, "ro")["related"])
                if not related:
                    continue
                targets = [part.strip() for part in related.split(",")]
                self.assertEqual(len(targets), len(set(targets)))
                self.assertNotIn(rule, targets)
                self.assertEqual(set(targets) - NAMES.keys(), set())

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
        self.assertEqual(len(NAMES), 1382)
        for rule in NAMES:
            model = model_for(rule)
            self.assertIn("rule", model.model_fields, rule)
        # A stored digest identifies a PDF. Well-formed strings alone cannot establish that reference.
        art69_model = model_for("art69_income_norm")
        valid_sha = county_directory()["CJ"]["raw_sha256"]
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
        with self.assertRaises(ValidationError):
            art69_model.model_validate({
                **base_art69,
                "facts_activities": [
                    {**ok.facts_activities[0].model_dump(), "facts_activities_schedule_sha256": "a1b2c3d4" * 8}
                ],
            })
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

    def test_regional_copy_does_not_replace_national_schedule_or_proof_references(self):
        schedules = self.data["law"]["county_norms"]
        self.assertEqual(len(schedules), 42)
        bt = schedules["BT"]
        regional = bt["regional_schedule"]
        self.assertEqual(bt["pages"], 8)
        self.assertEqual(regional["pages"], 15)
        self.assertEqual(county_record("BT.page_2")["regional_schedule"], regional)
        self.assertEqual(county_record("BT.page_2")["text"], "")
        self.assertIsNone(county_record("BT.page_9"))
        self.assertNotIn("regional_schedule", county_record("TM"))
        model = model_for("art69_income_norm")
        facts = {
            "rule": "art69_income_norm", "facts_eval_year": 2026,
            "facts_is_liberal_profession": False, "facts_has_mixed_non_norm_activity": False,
            "facts_prior_year_gross_lei": "0",
        }
        row = {
            "facts_activities_schedule_sha256": bt["raw_sha256"],
            "facts_activities_in_norm_nomenclature": True, "facts_activities_schedule_checked": True,
        }
        for rows in ([row], [row, {**row, "facts_activities_schedule_page": 2}]):
            validated = model.model_validate({**facts, "facts_activities": rows})
            for lang in ("en", "ro"):
                notes = " ".join(note[lang] for note in validated.evidence_notes)
                self.assertIn(regional[f"note_{lang}"], notes)
                self.assertEqual(notes.count(regional["source_url"]), 1)
        with self.assertRaises(ValidationError):
            model.model_validate({**facts, "facts_activities": [
                {**row, "facts_activities_schedule_sha256": regional["raw_sha256"]},
            ]})

    def test_blank_pages_remain_readable_but_cannot_support_a_declared_norm(self):
        schedules = self.data["law"]["county_norms"]
        blanks = {code: doc["blank_pages"] for code, doc in schedules.items() if "blank_pages" in doc}
        self.assertEqual(blanks, {"CV": [10, 11], "IF": list(range(20, 43)), "MS": [11, 12]})
        model = model_for("art69_income_norm")
        for code, pages in blanks.items():
            for page in pages:
                ref = f"{code}.page_{page}"
                with self.subTest(page=ref):
                    self.assertEqual(county_record(ref)["raw_sha256"], schedules[code]["raw_sha256"])
                    with self.assertRaises(ValidationError) as error:
                        model.model_validate({
                            "rule": "art69_income_norm", "facts_eval_year": 2026,
                            "facts_is_liberal_profession": False, "facts_has_mixed_non_norm_activity": False,
                            "facts_prior_year_gross_lei": "0",
                            "facts_activities": [{
                                "facts_activities_schedule_sha256": schedules[code]["raw_sha256"],
                                "facts_activities_schedule_page": page,
                                "facts_activities_in_norm_nomenclature": True, "facts_activities_schedule_checked": True,
                            }],
                        })
                    reason = error.exception.errors()[0]
                    self.assertEqual(reason["type"], "fact_conflict")
                    self.assertIn(ref, reason["msg"])
                    self.assertIn(ref, reason["ctx"]["ro"])

    def test_due25_next_month_requires_a_calendar_month(self):
        model = model_for("due25_next_month")
        facts = {"rule": "due25_next_month", "y_year": 2026}
        for month in (1, 11, 12):
            self.assertEqual(model.model_validate({**facts, "m": month}).m, month)
        for month in (0, 13, 123, True):
            with self.assertRaises(ValidationError, msg=month):
                model.model_validate({**facts, "m": month})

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
        import types
        import typing
        from datetime import date
        from pathlib import Path
        from pydantic import TypeAdapter

        def _base_type(ann):
            origin = typing.get_origin(ann)
            if origin in (typing.Union, types.UnionType):
                args = [a for a in typing.get_args(ann) if a is not type(None)]
                if len(args) == 1:
                    return _base_type(args[0])
            if origin is typing.Annotated:
                return _base_type(typing.get_args(ann)[0])
            return ann

        def _option_destinations(rule_name: str) -> frozenset[str]:
            def walk(f, in_option: bool = False):
                head = parts(f.ty)[0]
                if head == "Option":
                    yield from walk(f.inner(), in_option=True)
                elif head == VERDICT:
                    yield from walk(f.inner(), in_option=in_option)
                elif head == "List" or _scalar(f) is not None:
                    if in_option:
                        yield f.key
                else:
                    variants = _alternatives(f)
                    if len(variants) > 1 and in_option:
                        yield f.key
                    for ctor in variants:
                        for child in f.children(ctor):
                            yield from walk(child, in_option=in_option)

            return frozenset(k for f in inputs(rule_name) for k in walk(f))

        allowed_spec_keys = frozenset({
            "requested_output",
            "when",
            "when_present",
            "when_present_any",
            "unless_any",
            "unless_unknown",
            "values",
            "copy_from",
            "year_bounds_from",
            "replace_null",
        })
        allowed_yb_keys = frozenset({
            "from_field",
            "first_day",
            "last_day",
            "next_year_first_day",
            "begin_year",
            "end_year",
        })

        rules_dir = Path(__file__).resolve().parents[1] / "app/backend/rules"
        cfg = json.loads((rules_dir / "chat_assumptions.json").read_text(encoding="utf-8"))
        self.assertTrue(cfg)
        for rule, specs in cfg.items():
            self.assertIn(rule, NAMES, rule)
            model = model_for(rule)
            mfields = set(model.model_fields) - {"rule"}
            for spec in specs:
                self.assertTrue(set(spec) <= allowed_spec_keys, (rule, set(spec) - allowed_spec_keys))
                for k, v in spec.get("values", {}).items():
                    self.assertIn(k, mfields, (rule, k))
                    self.assertIsNotNone(v, (rule, k))
                    TypeAdapter(model.model_fields[k].annotation).validate_python(v)
                for k, v in spec.get("when", {}).items():
                    self.assertIn(k, mfields, (rule, "when", k))
                    if v is not None:
                        TypeAdapter(model.model_fields[k].annotation).validate_python(v)
                for list_k in ("when_present", "when_present_any", "unless_any", "unless_unknown"):
                    for k in spec.get(list_k, ()):
                        self.assertIn(k, mfields, (rule, list_k, k))
                for dst, src in spec.get("copy_from", {}).items():
                    self.assertIn(dst, mfields, (rule, "copy_from", dst))
                    self.assertIn(src, mfields, (rule, "copy_from", src))
                    src_base = _base_type(model.model_fields[src].annotation)
                    dst_base = _base_type(model.model_fields[dst].annotation)
                    self.assertEqual(src_base, dst_base, (rule, dst, src, src_base, dst_base))
                    sample = date(2026, 6, 1) if src_base is date else 2026 if src_base is int else None
                    if sample is not None:
                        if "month" in src:
                            sample = 6
                        TypeAdapter(model.model_fields[src].annotation).validate_python(sample)
                        TypeAdapter(model.model_fields[dst].annotation).validate_python(sample)
                yb = spec.get("year_bounds_from")
                if yb is not None:
                    self.assertTrue(set(yb) <= allowed_yb_keys, (rule, set(yb) - allowed_yb_keys))
                    self.assertIn("from_field", yb, rule)
                    for yk, fv in yb.items():
                        self.assertIn(fv, mfields, (rule, yk, fv))
                        if yk == "from_field":
                            src_base = _base_type(model.model_fields[fv].annotation)
                            self.assertIn(src_base, (int, date), (rule, yk, fv, src_base))
                            TypeAdapter(model.model_fields[fv].annotation).validate_python(
                                "2026-06-01" if src_base is date else 2026
                            )
                        elif yk in ("first_day", "last_day", "next_year_first_day"):
                            TypeAdapter(model.model_fields[fv].annotation).validate_python("2026-01-01")
                        elif yk in ("begin_year", "end_year"):
                            TypeAdapter(model.model_fields[fv].annotation).validate_python(2026)

                # Explicit null supplied for any destination must never be replaced unless replace_null is opted in
                # (which is restricted strictly to Lean Option destinations).
                all_dsts = set(spec.get("values", ())) | set(spec.get("copy_from", ()))
                if yb is not None:
                    all_dsts |= {fv for yk, fv in yb.items() if yk != "from_field"}
                if "replace_null" in spec:
                    self.assertIsInstance(spec["replace_null"], bool, (rule, spec))
                replaces_null = spec.get("replace_null") is True
                if replaces_null:
                    opt_dsts = _option_destinations(rule)
                    self.assertTrue(all_dsts, (rule, spec))
                    self.assertLessEqual(all_dsts, opt_dsts, (rule, sorted(all_dsts - opt_dsts)))
                req_out = spec.get("requested_output")
                base_params: dict = {}
                for k, v in spec.get("when", {}).items():
                    if v is not None:
                        base_params[k] = v
                for k in spec.get("when_present", ()):
                    if k not in base_params:
                        base_params[k] = "2026-06-01" if _base_type(model.model_fields[k].annotation) is date else 2026
                for k in spec.get("when_present_any", ())[:1]:
                    if k not in base_params:
                        base_params[k] = "2026-06-01" if _base_type(model.model_fields[k].annotation) is date else True
                for dst in all_dsts:
                    probe = dict(base_params)
                    probe[dst] = None
                    res = chat_assumptions_for(rule, probe, set(), requested_output=req_out)
                    if replaces_null:
                        self.assertIn(dst, res, (rule, dst, probe))
                        if dst in spec.get("values", ()):
                            val = spec["values"][dst]
                            self.assertEqual(res[dst], val, (rule, dst))
                            self.assertTrue(chat_assumption_replaces_null(rule, dst), (rule, dst))
                            # Explicit unknown still blocks even when replace_null is True.
                            self.assertNotIn(
                                dst,
                                chat_assumptions_for(rule, probe, {dst}, requested_output=req_out),
                                (rule, dst),
                            )
                            self.assertNotIn(
                                dst,
                                chat_assumptions_for(rule, dict(base_params), {dst}, requested_output=req_out),
                                (rule, dst),
                            )
                            # Non-None contrary or identical values are never overwritten.
                            if isinstance(val, bool):
                                probe_contrary = {**base_params, dst: not val}
                                self.assertNotIn(
                                    dst,
                                    chat_assumptions_for(rule, probe_contrary, set(), requested_output=req_out),
                                    (rule, dst, probe_contrary),
                                )
                            probe_same = {**base_params, dst: val}
                            self.assertNotIn(
                                dst,
                                chat_assumptions_for(rule, probe_same, set(), requested_output=req_out),
                                (rule, dst, probe_same),
                            )
                    else:
                        self.assertNotIn(dst, res, (rule, dst, probe))
                        self.assertFalse(chat_assumption_replaces_null(rule, dst), (rule, dst))
                wpa = list(spec.get("when_present_any", ()))
                if len(wpa) > 1:
                    # Mixed known + unknown in when_present_any must block the rule.
                    for unk in wpa[1:]:
                        res = chat_assumptions_for(rule, base_params, {unk}, requested_output=req_out)
                        for dst in all_dsts:
                            self.assertNotIn(dst, res, (rule, unk, dst))

        # Omitted inputs: chat_assumptions_for supplies confirmation baselines.
        payslip_omitted = chat_assumptions_for("payslip", {}, set())
        self.assertEqual(payslip_omitted["facts_sector"], "general")
        self.assertEqual(payslip_omitted["facts_working_conditions"], "normal")
        self.assertEqual(payslip_omitted["facts_pit_exemption"], "none")
        self.assertFalse(payslip_omitted["facts_exempt_from_cas_art141"])
        self.assertFalse(payslip_omitted["facts_personal_permanent_mission_abroad"])
        self.assertNotIn("facts_is_base_function", payslip_omitted)
        self.assertNotIn("facts_fringe_benefits33", payslip_omitted)

        # Explicitly unknown inputs: never populated, and dependent rules are skipped.
        payslip_unknown = chat_assumptions_for(
            "payslip", {}, {"facts_sector", "facts_personal_dependants"}
        )
        self.assertNotIn("facts_sector", payslip_unknown)
        self.assertNotIn("facts_personal_dependants", payslip_unknown)
        self.assertNotIn("facts_personal_school_children", payslip_unknown)

        # Dependent unknown or explicit null on modified fiscal year must block calendar bounds.
        imca_unknown_fy = chat_assumptions_for(
            "profit_imca",
            {"f_assessment_date": "2026-06-01"},
            {"f_fiscal_year_is_modified"},
        )
        self.assertNotIn("f_fiscal_year_is_modified", imca_unknown_fy)
        self.assertNotIn("f_fiscal_year_start_date", imca_unknown_fy)
        self.assertNotIn("f_fiscal_year_end_day_excl_date", imca_unknown_fy)
        self.assertNotIn("f_fiscal_year_start_year", imca_unknown_fy)
        self.assertNotIn("f_fiscal_year_end_year", imca_unknown_fy)

        imca_null_fy = chat_assumptions_for(
            "profit_imca",
            {"f_assessment_date": "2026-06-01", "f_fiscal_year_is_modified": None},
            set(),
        )
        self.assertNotIn("f_fiscal_year_is_modified", imca_null_fy)
        self.assertNotIn("f_fiscal_year_start_date", imca_null_fy)

        imca_cal_fy = chat_assumptions_for(
            "profit_imca",
            {"f_assessment_date": "2026-06-01"},
            set(),
        )
        self.assertFalse(imca_cal_fy["f_fiscal_year_is_modified"])
        self.assertEqual(imca_cal_fy["f_fiscal_year_start_date"], "2026-01-01")
        self.assertEqual(imca_cal_fy["f_fiscal_year_end_day_excl_date"], "2027-01-01")

        # copy_from source in unknown must block firing the rule.
        div_unknown_year = chat_assumptions_for(
            "dividend_annual",
            {"facts_income_year": 2026},
            {"facts_income_year"},
        )
        self.assertNotIn("facts_distributed_year", div_unknown_year)

        # Never invent fictional 1 lei gross payment on treaty_withholding_quote.
        for t_params, t_unknown in (
            ({}, set()),
            ({"req_payer_bears_tax": False}, set()),
            ({"req_payer_bears_tax": None}, set()),
            ({}, {"req_payer_bears_tax"}),
        ):
            self.assertNotIn(
                "req_gross_amount_minor_lei",
                chat_assumptions_for("treaty_withholding_quote", t_params, t_unknown),
            )

        # Explicitly contrary inputs: never overridden.
        payslip_contrary = chat_assumptions_for(
            "payslip",
            {"facts_sector": "it", "facts_meal_vouchers_lei": ["40"]},
            set(),
        )
        self.assertNotIn("facts_sector", payslip_contrary)
        self.assertNotIn("facts_meal_vouchers_lei", payslip_contrary)
        self.assertNotIn("facts_receives_meal_vouchers", payslip_contrary)

        # Direct proof validation remains strict for statutory attestations, conditional evidence & material inputs.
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

        # Year-only D212, excise refund without prior refunds, linked micro without controls,
        # German interest without Chapter V, dividend/payout explicit contracts, cash advances,
        # and Art. 123^1 employer agreement must ALL be rejected directly as fact_missing.
        strict_rejections = [
            (
                "d212_filing",
                {"rule": "d212_filing", "facts_income_year": 2026},
                "facts_return_facts_pfa_gross_lei",
            ),
            (
                "relief_ceiling_lei",
                {
                    "rule": "relief_ceiling_lei",
                    "c_ground": "exported_or_delivered_eu_art400_3",
                    "c_eligible": True,
                    "c_within_prescription": True,
                    "c_requested_lei": "100",
                    "c_paid_in_romania_lei": "100",
                    "c_outstanding_unpaid_lei": "0",
                    "relief_mode": "refund",
                },
                "c_previously_refunded_lei",
            ),
            (
                "micro_eligibility_summary",
                {
                    "rule": "micro_eligibility_summary",
                    "inp_facts_is_romanian_legal_person": True,
                    "inp_facts_opted_in": True,
                    "inp_facts_minimum_wage_lei": "4050",
                    "inp_facts_contracts": [],
                    "inp_facts_route": "annual",
                    "inp_facts_route_annual_tax_year": 2026,
                    "inp_facts_route_annual_in_dissolution_with_liquidation": False,
                    "inp_facts_route_annual_has_filing_obligation": True,
                    "inp_facts_route_annual_filed_on_time": True,
                    "inp_facts_earlier_micro_tax_payer": False,
                    "inp_facts_linked_graph_nodes": [
                        {
                            "inp_facts_linked_graph_nodes_id": 1,
                            "inp_facts_linked_graph_nodes_kind": "romanian_legal_person",
                            "inp_facts_linked_graph_nodes_turnover_lei": "400000",
                        },
                        {
                            "inp_facts_linked_graph_nodes_id": 2,
                            "inp_facts_linked_graph_nodes_kind": "romanian_legal_person",
                            "inp_facts_linked_graph_nodes_turnover_lei": "400000",
                        },
                    ],
                },
                "inp_facts_linked_graph_controls",
            ),
            (
                "treaty_withholding_quote",
                {
                    "rule": "treaty_withholding_quote",
                    "req_partner_iso2": "DE",
                    "req_income_category": "interest",
                    "req_beneficiary_kind": "legal_person",
                    "req_payment_date": "2026-05-01",
                    "req_as_of_date": "2026-05-01",
                    "req_gross_amount_minor_lei": "10000",
                    "req_payer_prior_tax_year": "unknown",
                    "req_tax_residency_cert": "confirmed_for",
                    "req_tax_residency_cert_confirmed_for_event_date": "2026-05-01",
                    "req_payer_bears_tax": True,
                    "req_has_romanian_permanent_establishment": False,
                    "req_directive_claim": "none",
                    "req_excess_relief_basis": "none",
                    "req_specific_exemption": "none",
                },
                "req_chapter_v_interest",
            ),
            (
                "dividend_annual",
                {
                    "rule": "dividend_annual",
                    "facts_income_year": 2026,
                    "facts_distributed_year": 2026,
                    "facts_gross_dividend_lei": "10000",
                },
                "facts_is_interim_distribution",
            ),
            (
                "target_net_payout_summary",
                {
                    "rule": "target_net_payout_summary",
                    "facts_tax_year": 2026,
                    "facts_dividend_distribution_year": 2026,
                    "facts_target_net_lei": "100000",
                    "facts_annual_deductible_expenses_lei": "0",
                    "facts_minimum_wage_jan1_lei": "4050",
                    "facts_other_bucket_b_income_lei": "0",
                    "facts_has_qualifying_salary_at_least6_minimum_wage": False,
                    "facts_is_pensioner": False,
                    "facts_has_art174_7_other_exemption": False,
                    "facts_linked_enterprise_revenue_lei": "0",
                    "facts_prior_micro_revenue_lei": "0",
                    "facts_eligible_bonus3_pct": False,
                    "facts_micro_use_employment_contract_instead_of_mandate": False,
                },
                "facts_primary_job",
            ),
            (
                "company_payout_budget_summary",
                {
                    "rule": "company_payout_budget_summary",
                    "facts_tax_year": 2026,
                    "facts_dividend_distribution_year": 2026,
                    "facts_annual_revenue_lei": "200000",
                    "facts_annual_deductible_expenses_lei": "0",
                    "facts_minimum_wage_jan1_lei": "4050",
                    "facts_other_bucket_b_income_lei": "0",
                    "facts_has_qualifying_salary_at_least6_minimum_wage": False,
                    "facts_is_pensioner": False,
                    "facts_has_art174_7_other_exemption": False,
                    "facts_linked_enterprise_revenue_lei": "0",
                    "facts_eligible_bonus3_pct": False,
                    "facts_micro_use_employment_contract_instead_of_mandate": False,
                    "facts_salary_slice_eligible": False,
                    "facts_working_days_per_month": 20,
                    "facts_monthly_fringe_benefits_lei": "0",
                    "facts_meal_vouchers_monthly_lei": "0",
                    "facts_reinvested_profit_lei": "0",
                    "facts_legal_reserve_attributable_lei": "0",
                    "facts_sponsorship_lei": "0",
                },
                "facts_primary_job",
            ),
            (
                "daily_cash_discipline",
                {
                    "rule": "daily_cash_discipline",
                    "facts_on_date": "2026-05-01",
                    "facts_channel": "payment_b2_b",
                    "facts_channel_payment_b2_b_to_cash_carry": False,
                    "facts_by_counterparty_lei": [],
                    "facts_financing_by_resolution_lei": [],
                    "facts_split_above_ceiling": False,
                    "facts_is_crime": False,
                },
                "facts_advances_against_payment_cap_lei",
            ),
            (
                "art123s1_redirection",
                {
                    "rule": "art123s1_redirection",
                    "f_is_salary_or_assimilated_art78_82": True,
                    "f_beneficiary_type": "nonprofit_or_religious_unit",
                    "f_annual_salary_pit_lei": "5000",
                    "f_duration_years": 1,
                    "f_beneficiary_in_anaf_registry_at_payment": True,
                    "f_already_redirected_same_period_source": False,
                    "f_filing_date": "2026-05-01",
                    "f_income_year": 2025,
                    "f_via_employer_withholding_option": True,
                },
                "f_has_written_employer_agreement",
            ),
        ]
        for rule_name, payload, expected_missing in strict_rejections:
            with self.assertRaises(ValidationError, msg=rule_name) as ctx:
                model_for(rule_name).model_validate(payload)
            err = ctx.exception.errors()[0]
            self.assertEqual(err["type"], "fact_missing", (rule_name, err))
            self.assertIn(expected_missing, err["msg"], (rule_name, err))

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

        # Mutable default isolation: mutating a defaulted list on one model or chat call must not leak.
        permit_base = {
            "rule": "sanitary_permit_fee",
            "ctx_fiscal_year": 2026,
            "ctx_cumulative_index_factor": "1",
            "ctx_hcl_adopted_indexation": False,
            "ctx_hcl_additional_quota_rate_pct": "0",
        }
        permit1 = model_for("sanitary_permit_fee").model_validate(permit_base)
        self.assertEqual(permit1.rel_mandatory, [])
        permit1.rel_mandatory.append("natural_disaster_art476_1_k")
        permit2 = model_for("sanitary_permit_fee").model_validate(permit_base)
        self.assertEqual(permit2.rel_mandatory, [])
        self.assertNotIn("naturalDisasterArt476_1_k", permit2.application)
        permit_filled = model_for("sanitary_permit_fee").model_validate({
            **permit_base,
            "rel_mandatory": ["natural_disaster_art476_1_k"],
        })
        self.assertEqual(permit_filled.rel_mandatory, ["natural_disaster_art476_1_k"])

        chat_p1 = chat_assumptions_for("payslip", {}, set())
        self.assertEqual(chat_p1["facts_occasional_gifts"], [])
        chat_p1["facts_occasional_gifts"].append({"mutated": True})
        chat_p2 = chat_assumptions_for("payslip", {}, set())
        self.assertEqual(chat_p2["facts_occasional_gifts"], [])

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
        self.assertEqual(card_tier("d300"), "primary")
        self.assertEqual(card_tier("art130_foreign_pension_pit"), "primary")
        self.assertEqual(card_route_article("d212_filing"), "122")
        self.assertEqual(card_route_article("is_anaf_bonus3_pct_eligible_on"), "121")


if __name__ == "__main__":
    unittest.main()
