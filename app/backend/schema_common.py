# ABOUTME: Shared Pydantic base model, dated-parameter lookup, and exact numeric/tri-boolean helpers for RoFiscal schemas.
# ABOUTME: Kept dependency-free of calculation models so callers have zero circular imports.

from __future__ import annotations

import json
import typing
from datetime import date
from decimal import Decimal, InvalidOperation
from enum import Enum
from functools import cache
from pathlib import Path
from typing import Annotated, Any

from pydantic import BaseModel, ConfigDict, model_validator
from pydantic.fields import FieldInfo
from pydantic_core import PydanticCustomError

ROOT = Path(__file__).resolve().parent.parent.parent
MAX_MONEY_LEI = Decimal("10000000000")  # 10 billion lei upper bound
MAX_FX_RATE = Decimal("50.0000")


@cache
def _dated_parameters() -> dict[str, dict[str, Any]]:
    """Each dated parameter of data/parameters by the name of its schedule. Lean reads the same tables."""
    return {
        parameter["name"]: parameter
        for path in sorted((ROOT / "data" / "parameters").glob("*.json"))
        for parameter in json.loads(path.read_text(encoding="utf-8"))["parameters"]
    }


def dated_value(name: str, day: date) -> str | None:
    """The value of a dated parameter on a day, as its table writes it. None before the first value, where the
    law holds none, and from the first day an act has not published."""
    parameter = _dated_parameters()[name]
    stop = parameter.get("published_before")
    if stop and day >= date.fromisoformat(stop):
        return None
    started = [step for step in parameter["steps"] if date.fromisoformat(step["from"]) <= day]
    return started[-1]["value"] if started else None


class Calendar(Enum):
    """What an input that is not a `date` says about time. The proof response reads it to tell whether an answer is
    for a time after the law snapshot."""

    YEAR = "a whole number that is a calendar year"
    MONTH = "text YYYY-MM that names a calendar month"
    DAY = "text YYYY-MM-DD that names a day"


CalendarYear = Annotated[int, Calendar.YEAR]
DayText = Annotated[str, Calendar.DAY]


def calendar_of(field: FieldInfo) -> Calendar | None:
    """The calendar unit a model field declares, on the field or inside an optional, a list or a union."""

    def declared(annotation: Any) -> Calendar | None:
        if typing.get_origin(annotation) is Annotated:
            _, *metadata = typing.get_args(annotation)
            found = next((item for item in metadata if isinstance(item, Calendar)), None)
            return found or declared(typing.get_args(annotation)[0])
        return next(filter(None, map(declared, typing.get_args(annotation))), None)

    return next((item for item in field.metadata if isinstance(item, Calendar)), None) or declared(field.annotation)


def fact_conflict(en: str, ro: str) -> PydanticCustomError:
    """A validation error that names the conflicting facts in words; the API sends `ro` as the Romanian message."""
    return PydanticCustomError("fact_conflict", en, {"ro": ro})


def fact_missing(*inputs: str) -> PydanticCustomError:
    """A validation error for inputs the stated facts require but leave out. The chat asks the user for them."""
    return PydanticCustomError("fact_missing", "Missing: {names}", {"inputs": list(inputs), "names": ", ".join(inputs)})


def check_union_turnover(union_eur: Decimal, ro_lei: Decimal) -> None:
    if ro_lei > union_eur * Decimal("4.6480"):
        raise ValueError("Romanian turnover cannot exceed Union turnover at the Directive conversion rate.")


def lei_to_bani(value: Decimal) -> int:
    """Convert an exact RON Decimal (at most 2 decimal places) to signed integer bani."""
    scaled = value * Decimal(100)
    if scaled != scaled.to_integral_value():
        raise ValueError(f"Monetary amount {value} RON has more than 2 decimal places (sub-ban precision).")
    return int(scaled)


def eur_to_cents(value: Decimal) -> int:
    """Convert an exact EUR Decimal (at most 2 decimal places) to signed integer euro-cents."""
    scaled = value * Decimal(100)
    if scaled != scaled.to_integral_value():
        raise ValueError(f"EUR amount {value} has more than 2 decimal places.")
    return int(scaled)


def fx_to_ron4(value: Decimal) -> int:
    """Convert a 4-decimal RON/EUR FX rate (e.g. 5.0985) to integer ron4 (50985)."""
    scaled = value * Decimal(10000)
    if scaled != scaled.to_integral_value():
        raise ValueError(f"Exchange rate {value} has more than 4 decimal places.")
    ron4 = int(scaled)
    if ron4 <= 0:
        raise ValueError("Exchange rate must be strictly positive.")
    return ron4


def _safe_pos_decimal(val: Any) -> bool:
    """Test a conditional requirement before validation, including amounts supplied as decimal strings."""
    if val is None:
        return False
    try:
        return Decimal(str(val)) > 0
    except (InvalidOperation, ValueError):
        return False


def _check_decimal_2dp(v: Any) -> Decimal:
    try:
        d = Decimal(str(v))
    except (InvalidOperation, ValueError) as exc:
        raise ValueError(f"Invalid decimal number: {v!r}") from exc
    if not d.is_finite():
        raise ValueError("Value must be finite.")
    scaled = d * Decimal(100)
    if scaled != scaled.to_integral_value():
        raise ValueError(f"Amount {d} must have at most 2 decimal places (exact bani).")
    return d


def _check_fx_4dp(v: Any) -> Decimal:
    try:
        d = Decimal(str(v))
    except (InvalidOperation, ValueError) as exc:
        raise ValueError(f"Invalid FX decimal: {v!r}") from exc
    if not d.is_finite() or d <= 0 or d > MAX_FX_RATE:
        raise ValueError(f"FX rate {d} must be in (0, {MAX_FX_RATE}].")
    scaled = d * Decimal(10000)
    if scaled != scaled.to_integral_value():
        raise ValueError(f"FX rate {d} must have at most 4 decimal places.")
    return d


def _coerce_tribool(v: Any) -> bool | None:
    """Explicit 3-way boolean coercion: yes/true -> True, no/false -> False, unknown/null -> None."""
    if v is None:
        return None
    if isinstance(v, bool):
        return v
    if isinstance(v, str):
        norm = v.strip().lower()
        if norm in ("", "unknown", "null", "none"):
            return None
        if norm in ("yes", "true", "da"):
            return True
        if norm in ("no", "false", "nu"):
            return False
    raise ValueError(f"Expected boolean or 'yes'/'no'/'unknown', got {v!r}")


class StrictModel(BaseModel):
    model_config = ConfigDict(extra="forbid")


class FactInput(StrictModel):
    @staticmethod
    def conditional_facts(get):
        return ()

    @model_validator(mode="before")
    @classmethod
    def _omit_unstated(cls, data: Any) -> Any:
        if not isinstance(data, dict):
            return data
        return {key: value for key, value in data.items()
                if value is not None or key not in cls.model_fields or cls.model_fields[key].default is not None}

    @model_validator(mode="after")
    def _require_facts(self):
        missing = [key for key in self.conditional_facts(vars(self).get) if getattr(self, key) is None]
        if missing:
            raise fact_missing(*missing)
        return self

    def reject_fields(self, *keys: str) -> None:
        conflicts = [key for key in keys if getattr(self, key) is not None]
        if conflicts:
            raise ValueError(f"These inputs do not apply here: {', '.join(conflicts)}.")
