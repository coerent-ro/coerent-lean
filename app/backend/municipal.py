# ABOUTME: Bind exact city names to the SIRUTA keys and council decisions for the property calculator.
# ABOUTME: Share one eligibility check between the public coverage list, chat schema and Lean generator.

import csv
from pathlib import Path

from app.backend.corpus import plain

YEAR = "2026"
DATA = Path(__file__).resolve().parents[2] / "data" / "local_tax"


def schedules() -> dict[str, dict[str, str]]:
    cities = {}
    codes = set()
    with (DATA / f"cities_{YEAR}.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            if plain(row["display_name"]) != row["city"]:
                raise ValueError(f"Incorrect display name for {row['city']}")
            if not row["home_rule"] or row["land_rule"] != "published":
                continue
            city, code = row["city"], row["uat_siruta"]
            if not city or city in cities or not code.isdecimal() or code in codes:
                raise ValueError(f"Invalid or duplicate municipality: {city} ({code})")
            if row["rank"] not in ("0", "I", "II") or row["home_rule"] not in (
                "standard",
                "permit",
                "domicile",
                "ordinal",
            ):
                raise ValueError(f"Unknown rank or home rule for {city}")
            if not all(
                row[key] for key in ("decision", "home_pct", "prior_pct", "land_a", "land_b", "land_c", "land_d")
            ):
                raise ValueError(f"Incomplete published property rates for {city}")
            cities[city] = row
            codes.add(code)
    return cities


CITIES = schedules()


def sources() -> dict[str, list[dict[str, str]]]:
    decisions = {city: [] for city in CITIES}
    with (DATA / f"sources_{YEAR}.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            city, citation, url = row["city"], row["citation"], row["url"]
            if not citation:
                continue
            if (
                row["assessment_year"] != YEAR
                or row["uat_siruta"] != CITIES[city]["uat_siruta"]
                or not url.startswith("https://")
            ):
                raise ValueError(f"Incorrect municipal reference for {city}")
            decisions[city].append({"label": f"{CITIES[city]['display_name']} · {citation}", "url": url})
    if not all(decisions.values()):
        raise ValueError("Missing council decision for a supported city")
    return decisions


SOURCES = sources()
