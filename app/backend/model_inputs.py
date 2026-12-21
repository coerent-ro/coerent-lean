# ABOUTME: Supplies dated Fiscal Code metadata and typed catalog calculation schemas to model clients.
# ABOUTME: Derives schemas from the same validators that check a selected calculation.
from typing import Any

from app.backend.corpus import FC_LOOKUP_KNOWLEDGE_CUT, amendment_act, snapshot_date
from app.backend.rules.arguments import RESERVED_SELECTORS, RuleSelection, model_for

SNAPSHOT = snapshot_date().isoformat()
AMENDMENT = amendment_act()
AMENDED = FC_LOOKUP_KNOWLEDGE_CUT.isoformat()

CALCULATION_SELECTORS = RESERVED_SELECTORS


def input_model(rule: str | None = None):
    """Return the validated Pydantic model for a catalog calculation, or RuleSelection when omitted."""
    if rule is None:
        return RuleSelection
    selected = RuleSelection.model_validate({"rule": rule})
    return model_for(selected.rule)


def model_input_schema(rule: str | None = None) -> dict[str, Any]:
    """Return the JSON schema for a selected catalog calculation, or the selector schema when omitted."""
    return input_model(rule).model_json_schema()
