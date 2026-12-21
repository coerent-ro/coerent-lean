# ABOUTME: Guards the frozen public calculation ID registry and its alias map against unaliased removals or drift.
# ABOUTME: Exercises the live catalog and synthetic positive/negative cases for scripts/law_lint.py public-id-freeze.
from __future__ import annotations

import json
from pathlib import Path

from app.backend.rules import contract
from scripts import law_lint


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _make_freeze_repo(
    root: Path,
    *,
    active_decls: list[str],
    frozen_text: str,
    aliases_text: str = "{}\n",
) -> None:
    rules_dir = root / "app" / "backend" / "rules"
    _write(
        rules_dir / "types.json",
        json.dumps(
            {
                "rules": {decl: {"args": [], "out": "Nat"} for decl in active_decls},
                "modules": {},
                "constructors": {},
            }
        ),
    )
    _write(rules_dir / "public_ids.txt", frozen_text)
    _write(rules_dir / "public_id_aliases.json", aliases_text)


def test_real_catalog_passes_public_id_freeze() -> None:
    rules_dir = law_lint.ROOT / "app" / "backend" / "rules"
    frozen_lines = (rules_dir / "public_ids.txt").read_text(encoding="utf-8").splitlines()
    aliases = json.loads((rules_dir / "public_id_aliases.json").read_text(encoding="utf-8"))

    assert len(contract.NAMES) == 1379
    assert len(frozen_lines) == 1379
    assert frozen_lines == sorted(contract.NAMES)
    assert aliases == {}

    res = law_lint.check_public_id_freeze(law_lint.ROOT)
    assert res["status"] == "ok", res
    assert res["count"] == 0, res
    assert law_lint.main(["--check", "public-id-freeze", "--strict"]) == 0


def test_removing_frozen_id_without_alias_fails(tmp_path: Path) -> None:
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\nbeta\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert res["status"] == "findings"
    assert any("frozen public ID 'beta' disappeared without an alias" in f for f in res["findings"]), res
    assert law_lint.main(["--root", str(tmp_path), "--check", "public-id-freeze", "--strict"]) == 1


def test_removing_frozen_id_with_valid_alias_passes(tmp_path: Path) -> None:
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\nbeta\n",
        aliases_text=json.dumps({"beta": "alpha"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert res["status"] == "ok", res
    assert res["count"] == 0, res
    assert law_lint.main(["--root", str(tmp_path), "--check", "public-id-freeze", "--strict"]) == 0


def test_invalid_aliases_fail_dangling_self_active_chain_cycle_and_unfrozen_key(tmp_path: Path) -> None:
    # Dangling target not in active IDs
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\nbeta\n",
        aliases_text=json.dumps({"beta": "nonexistent"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("alias target is not an active public ID" in f for f in res["findings"]), res

    # Self-alias
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\nbeta\n",
        aliases_text=json.dumps({"beta": "beta"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("self-alias is not allowed" in f for f in res["findings"]), res

    # Alias of an active ID
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha", "RoFiscal.Articles.Demo.evalBeta"],
        frozen_text="alpha\nbeta\n",
        aliases_text=json.dumps({"beta": "alpha"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("cannot alias an active public ID" in f for f in res["findings"]), res

    # Alias chain (gamma -> beta -> alpha)
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\nbeta\ngamma\n",
        aliases_text=json.dumps({"beta": "alpha", "gamma": "beta"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("alias chain/cycle is not allowed" in f for f in res["findings"]), res

    # Alias cycle (beta -> gamma, gamma -> beta)
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\nbeta\ngamma\n",
        aliases_text=json.dumps({"beta": "gamma", "gamma": "beta"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("alias chain/cycle is not allowed" in f for f in res["findings"]), res

    # Alias key not recorded in public_ids.txt
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha"],
        frozen_text="alpha\n",
        aliases_text=json.dumps({"ghost": "alpha"}) + "\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("alias key is not recorded in public_ids.txt" in f for f in res["findings"]), res


def test_unsorted_duplicate_blank_or_unfrozen_new_id_fails(tmp_path: Path) -> None:
    # Unsorted public_ids.txt
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha", "RoFiscal.Articles.Demo.evalBeta"],
        frozen_text="beta\nalpha\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("IDs must be sorted lexicographically" in f for f in res["findings"]), res

    # Duplicate and blank entries
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha", "RoFiscal.Articles.Demo.evalBeta"],
        frozen_text="alpha\n\nalpha\nbeta\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("blank or untrimmed entry" in f for f in res["findings"]), res
    assert any("duplicate frozen ID 'alpha'" in f for f in res["findings"]), res

    # Unrecorded newly added active ID
    _make_freeze_repo(
        tmp_path,
        active_decls=["RoFiscal.Articles.Demo.evalAlpha", "RoFiscal.Articles.Demo.evalGamma"],
        frozen_text="alpha\n",
    )
    res = law_lint.check_public_id_freeze(tmp_path)
    assert any("active public ID 'gamma' is not frozen in public_ids.txt" in f for f in res["findings"]), res
    assert law_lint.main(["--root", str(tmp_path), "--check", "public-id-freeze", "--strict"]) == 1
