# ABOUTME: Bind exact city names to the SIRUTA keys and council decisions for the property calculator.
# ABOUTME: Share one eligibility check between the public coverage list, chat schema and Lean generator.

import csv
import json
from fractions import Fraction
from pathlib import Path

from app.backend.corpus import plain

YEAR = "2026"
DATA = Path(__file__).resolve().parents[2] / "data" / "local_tax"

# Art. 465(2) unindexed lei/ha. The generator checks each pair against builtUpAreaConstrBand465_2.
LAND_BANDS = {
    "0": {"A": (8282, 20706), "B": (6878, 17194), "C": (5199, 12998), "D": (3558, 8894)},
    "I": {"A": (6878, 17194), "B": (5199, 12998), "C": (3558, 8894), "D": (1690, 4226)},
    "II": {"A": (6042, 15106), "B": (4215, 10538), "C": (2668, 6670), "D": (1410, 3526)},
}


def _reviewed_land() -> set[tuple[str, str, str, str, str, int]]:
    """Bind each recorded final tariff above the printed band to its council schedule."""
    citations: dict[tuple[str, str], set[str]] = {}
    with (DATA / f"sources_{YEAR}.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            if row["assessment_year"] == YEAR and row["citation"] and row["url"].startswith("https://"):
                citations.setdefault((row["uat_siruta"], row["city"]), set()).add(row["citation"])
    reviewed = set()
    for row in json.loads((DATA / f"reviewed_land_{YEAR}.json").read_text(encoding="utf-8")):
        code, city = row["uat_siruta"], row["city"]
        if not row["citations"] or set(row["citations"]) != citations.get((code, city)):
            raise ValueError(f"Council decisions do not match the reviewed land tariff in {city}")
        for zone, amount in row["lei_per_ha"].items():
            cell = (code, city, row["decision"], row["rank"], zone, amount)
            if cell in reviewed:
                raise ValueError(f"Duplicate land tariff review for {city}, zone {zone}")
            reviewed.add(cell)
    return reviewed


def schedules() -> dict[str, dict[str, str]]:
    cities = {}
    codes = set()
    reviewed = _reviewed_land()
    with (DATA / f"cities_{YEAR}.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            if plain(row["display_name"]) != row["city"]:
                raise ValueError(f"Incorrect display name for {row['city']}")
            if not row["home_rule"] or row["land_rule"] != "published":
                continue
            city, code = row["city"], row["uat_siruta"]
            if not city or city in cities or not code.isdecimal() or code in codes:
                raise ValueError(f"Invalid or duplicate municipality: {city} ({code})")
            if row["rank"] not in LAND_BANDS or row["home_rule"] not in (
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
            for zone, (low, high) in LAND_BANDS[row["rank"]].items():
                tariff = Fraction(row[f"land_{zone.lower()}"])
                cell = (code, city, row["decision"], row["rank"], zone, tariff)
                if tariff < low or (tariff > high and cell not in reviewed):
                    raise ValueError(f"Unreviewed Art. 465(2) tariff for {city}, zone {zone}: {tariff} lei/ha")
                if tariff > high:
                    reviewed.remove(cell)
            cities[city] = row
            codes.add(code)
    if reviewed:
        raise ValueError(f"Stale land tariff reviews: {sorted(reviewed)}")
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
