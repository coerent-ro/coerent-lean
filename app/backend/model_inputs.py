# ABOUTME: Supplies dated Fiscal Code facts and typed calculation inputs to model clients.
# ABOUTME: Derives schemas from the same validators that check a selected calculation.
from datetime import date
from typing import Any

from app.backend.corpus import FC_LOOKUP_KNOWLEDGE_CUT, amendment_act, snapshot_date
from app.backend.engine_inputs import ENGINE_INPUT_MODELS, dated_value, input_model

SNAPSHOT = snapshot_date().isoformat()
AMENDMENT = amendment_act()
AMENDED = FC_LOOKUP_KNOWLEDGE_CUT.isoformat()

LOCAL_ASSESSMENT_YEAR = {
    "title9_10_local_construction": "start_year",
    "title9_permits_ads_shows": "fiscal_year",
    "title9_full_exemptions": "tax_year",
}

# Art. 135^1(3) and HG 1506/2024. Each of these schemas rejects any other January
# wage for the 2025 and 2026 assessments, even after the July 2026 change. The payout
# comparison covers later years, so it takes the January wage of its fiscal year.
# The annual return is not listed: its Lean rule reads the January wage of the income year.
JANUARY_WAGE = dated_value("minimumGrossWage", date(2026, 1, 1))
JANUARY_WAGE_ENGINES = {"dividend_2025_vs_2026", "pfa_vs_micro", "company_payout_comparison"}


def model_input_schema(engine: str, rule: str | None = None) -> dict[str, Any]:
    """Apply the statutory defaults and required dates before formatting a tool for a provider."""
    model = input_model(engine, {"rule": rule}) if rule is not None else ENGINE_INPUT_MODELS[engine]
    schema = model.model_json_schema()
    if engine in JANUARY_WAGE_ENGINES:
        schema["required"].remove("minimum_wage_jan1_lei")
        if engine == "company_payout_comparison":
            schema["properties"]["minimum_wage_jan1_lei"]["description"] = (
                "Leave out. It defaults to the general minimum wage in force on 1 January of tax_year."
            )
        else:
            schema["properties"]["minimum_wage_jan1_lei"]["default"] = JANUARY_WAGE
    if year := LOCAL_ASSESSMENT_YEAR.get(engine):
        required = schema.setdefault("required", [])
        if year not in required:
            required.append(year)
    return schema
