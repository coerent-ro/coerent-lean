# ABOUTME: Unit tests for Wave 5 layout detection and emitted imports across the Lean code generators.
# ABOUTME: Verifies legacy byte-identical output and Wave 5 target paths/imports for all five generators.

from __future__ import annotations

import importlib.util
import json
import tempfile
import unittest
from pathlib import Path
from types import ModuleType

from scripts import (
    build_fc_archives,
    build_municipal_rates,
    gen_lean_corpus,
    gen_lean_titles,
)


def _write_files(root: Path, files: dict[str, str]) -> Path:
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    return root


def _load_web_residual_pins() -> ModuleType | None:
    web_script = gen_lean_corpus.ROOT.parent / "scripts/gen_fc_residual_pins.py"
    if not web_script.is_file():
        return None
    spec = importlib.util.spec_from_file_location("gen_fc_residual_pins", web_script)
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    import sys

    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


class Wave5GeneratorLayoutTests(unittest.TestCase):
    def test_law_generators_detect_legacy_partial_and_wave5_trees(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)

            legacy = _write_files(
                base / "legacy/lean-poc",
                {
                    "RoFiscal/Corpus/Model.lean": "",
                    "RoFiscal/Generated/CF.lean": "",
                    "RoFiscal/Generated/CF/T01.lean": "",
                    "RoFiscal/Generated/CF/Archives.lean": "",
                    "RoFiscal/L1/Resolve.lean": "",
                    "RoFiscal/L2/MunicipalRates.lean": "",
                },
            )
            self.assertEqual(gen_lean_corpus.resolve_output_path(legacy), legacy / "RoFiscal/Generated/CF.lean")
            self.assertEqual(
                gen_lean_titles.resolve_cf_layout(legacy),
                (legacy / "RoFiscal/Generated/CF", "RoFiscal.Generated.CF"),
            )
            self.assertEqual(
                build_fc_archives.resolve_lean_output(legacy),
                legacy / "RoFiscal/Generated/CF/Archives.lean",
            )
            self.assertEqual(
                build_municipal_rates.resolve_output_path(legacy),
                legacy / "RoFiscal/L2/MunicipalRates.lean",
            )

            partial = _write_files(
                base / "partial/lean-poc",
                {
                    "RoFiscal/Corpus/Model.lean": "",
                    "RoFiscal/Corpus/CF.lean": "",
                    "RoFiscal/Corpus/CF/T01.lean": "",
                    "RoFiscal/Corpus/CF/Archives.lean": "",
                    "RoFiscal/Resolve/Resolve.lean": "",
                    "RoFiscal/L2/MunicipalRates.lean": "",
                },
            )
            self.assertEqual(gen_lean_corpus.resolve_output_path(partial), partial / "RoFiscal/Corpus/CF.lean")
            self.assertEqual(
                gen_lean_titles.resolve_cf_layout(partial),
                (partial / "RoFiscal/Corpus/CF", "RoFiscal.Corpus.CF"),
            )
            self.assertEqual(
                build_fc_archives.resolve_lean_output(partial),
                partial / "RoFiscal/Corpus/CF/Archives.lean",
            )
            self.assertEqual(
                build_municipal_rates.resolve_output_path(partial),
                partial / "RoFiscal/L2/MunicipalRates.lean",
            )

            wave5 = _write_files(
                base / "wave5/lean-poc",
                {
                    "RoFiscal/Corpus/Model.lean": "",
                    "RoFiscal/Corpus/CF.lean": "",
                    "RoFiscal/Corpus/CF/T01.lean": "",
                    "RoFiscal/Corpus/CF/Archives.lean": "",
                    "RoFiscal/Resolve/Resolve.lean": "",
                    "RoFiscal/Parameters/MunicipalRates.lean": "",
                    "RoFiscal/Articles/Art76_Gold.lean": "",
                },
            )
            self.assertEqual(gen_lean_corpus.resolve_output_path(wave5), wave5 / "RoFiscal/Corpus/CF.lean")
            self.assertEqual(
                gen_lean_titles.resolve_cf_layout(wave5),
                (wave5 / "RoFiscal/Corpus/CF", "RoFiscal.Corpus.CF"),
            )
            self.assertEqual(
                build_fc_archives.resolve_lean_output(wave5),
                wave5 / "RoFiscal/Corpus/CF/Archives.lean",
            )
            self.assertEqual(
                build_municipal_rates.resolve_output_path(wave5),
                wave5 / "RoFiscal/Parameters/MunicipalRates.lean",
            )

            fresh_wave5 = _write_files(
                base / "fresh_wave5/lean-poc",
                {
                    "RoFiscal/Corpus/Model.lean": "",
                    "RoFiscal/Resolve/Resolve.lean": "",
                    "RoFiscal/Articles/Art76_Gold.lean": "",
                },
            )
            self.assertEqual(
                gen_lean_corpus.resolve_output_path(fresh_wave5),
                fresh_wave5 / "RoFiscal/Corpus/CF.lean",
            )
            self.assertEqual(
                gen_lean_titles.resolve_cf_layout(fresh_wave5),
                (fresh_wave5 / "RoFiscal/Corpus/CF", "RoFiscal.Corpus.CF"),
            )
            self.assertEqual(
                build_fc_archives.resolve_lean_output(fresh_wave5),
                fresh_wave5 / "RoFiscal/Corpus/CF/Archives.lean",
            )
            self.assertEqual(
                build_municipal_rates.resolve_output_path(fresh_wave5),
                fresh_wave5 / "RoFiscal/Parameters/MunicipalRates.lean",
            )

    def test_emitted_wave5_imports_and_preserved_namespaces(self) -> None:
        data = json.loads(gen_lean_titles.OFFICIAL_JSON.read_text(encoding="utf-8"))
        manifest = gen_lean_titles.load_manifest_para_status(gen_lean_titles.MANIFEST_JSONL)
        defects = json.loads(gen_lean_titles.PORTAL_DEFECTS_JSON.read_text(encoding="utf-8"))
        triaged = json.loads(gen_lean_titles.TRIAGED_REFS_JSON.read_text(encoding="utf-8"))

        all_legacy = gen_lean_titles.emit_all_module(
            data, defects, data["articles"], triaged, manifest, cf_module_prefix="RoFiscal.Generated.CF"
        )
        all_wave5 = gen_lean_titles.emit_all_module(
            data, defects, data["articles"], triaged, manifest, cf_module_prefix="RoFiscal.Corpus.CF"
        )

        self.assertIn("import RoFiscal.Generated.CF.T01", all_legacy)
        self.assertIn("import RoFiscal.Generated.CF.T13", all_legacy)
        self.assertNotIn("import RoFiscal.Corpus.CF.", all_legacy)

        self.assertIn("import RoFiscal.Corpus.CF.T01", all_wave5)
        self.assertIn("import RoFiscal.Corpus.CF.T13", all_wave5)
        self.assertNotIn("import RoFiscal.Generated.CF.", all_wave5)
        self.assertIn("namespace RoFiscal.Generated.CF.All", all_wave5)
        self.assertIn("end RoFiscal.Generated.CF.All", all_wave5)
        self.assertEqual(
            all_wave5.replace("import RoFiscal.Corpus.CF.", "import RoFiscal.Generated.CF."),
            all_legacy,
        )

        muni = build_municipal_rates.generate()
        self.assertIn("import RoFiscal.Parameters.LocalTypes", muni)
        self.assertIn("namespace RoFiscal.L2.LocalProperty", muni)
        self.assertIn("open RoFiscal.L2.TitleIX_X_Gold", muni)

    def test_current_repo_check_flags_pass_without_drift(self) -> None:
        build_municipal_rates.main(["--check"])
        build_fc_archives.main(["--check"])
        gen_lean_corpus.main(["--check"])
        gen_lean_titles.main(["--check"])

    def test_web_residual_pins_layout_imports_and_overlap_scan(self) -> None:
        mod = _load_web_residual_pins()
        if mod is None:
            self.skipTest("coerent-web/scripts/gen_fc_residual_pins.py not present in standalone law checkout")

        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            legacy = _write_files(
                base / "legacy/lean-poc",
                {
                    "RoFiscal/Generated/CF/T01.lean": "",
                    "RoFiscal/L1/Resolve.lean": "",
                    "RoFiscal/Registry/FcResidualPins.lean": "",
                    "RoFiscal/L2/Art76_Gold.lean": "def x : List Cite := []\n",
                    "RoFiscal/L2/D212_SpecA.lean": "def y : List Cite := []\n",
                    "RoFiscal/Checks.lean": "",
                },
            )
            legacy_layout = mod.resolve_layout(legacy)
            self.assertEqual(legacy_layout.cf_dir, legacy / "RoFiscal/Generated/CF")
            self.assertEqual(legacy_layout.out_lean, legacy / "RoFiscal/Registry/FcResidualPins.lean")
            self.assertEqual(legacy_layout.cf_import_prefix, "RoFiscal.Generated.CF")
            self.assertEqual(legacy_layout.resolve_import, "RoFiscal.L1.Resolve")
            self.assertEqual(
                mod.gold_cite_files(legacy),
                [
                    legacy / "RoFiscal/L2/Art76_Gold.lean",
                    legacy / "RoFiscal/Checks.lean",
                    legacy / "RoFiscal/L2/D212_SpecA.lean",
                ],
            )

            wave5 = _write_files(
                base / "wave5/lean-poc",
                {
                    "RoFiscal/Corpus/CF/T01.lean": "",
                    "RoFiscal/Resolve/Resolve.lean": "",
                    "RoFiscal/Resolve/FcResidualPins.lean": "",
                    "RoFiscal/Articles/Art76_Gold.lean": "def aCites : List Cite := []\n",
                    "RoFiscal/Calculations/Payslip.lean": (
                        "def pCites : List Cite := [\n"
                        "  { art := 7600, para := 100, textSha := 1 }\n"
                        "]\n"
                    ),
                    "RoFiscal/CrossCheck/D212_SpecA.lean": "def sCites : List Cite := []\n",
                    "RoFiscal/Checks.lean": "",
                },
            )
            wave5_layout = mod.resolve_layout(wave5)
            self.assertEqual(wave5_layout.cf_dir, wave5 / "RoFiscal/Corpus/CF")
            self.assertEqual(wave5_layout.out_lean, wave5 / "RoFiscal/Resolve/FcResidualPins.lean")
            self.assertEqual(wave5_layout.cf_import_prefix, "RoFiscal.Corpus.CF")
            self.assertEqual(wave5_layout.resolve_import, "RoFiscal.Resolve.Resolve")
            self.assertEqual(
                mod.gold_cite_files(wave5),
                [
                    wave5 / "RoFiscal/Articles/Art76_Gold.lean",
                    wave5 / "RoFiscal/Calculations/Payslip.lean",
                    wave5 / "RoFiscal/Checks.lean",
                    wave5 / "RoFiscal/CrossCheck/D212_SpecA.lean",
                ],
            )
            with self.assertRaises(ValueError):
                mod.verify_zero_overlap_with_golds({(7600, 100)}, lean_root=wave5)

        lean_arts = mod.parse_lean_cf_modules(mod.CF_GEN_DIR)
        pins_by_mod, stats_by_mod = mod.extract_pins(mod.OFFICIAL_JSON, lean_arts)
        full_keys = {(e.art_desig, e.para_desig) for es in pins_by_mod.values() for e in es}
        partial_by_mod, partial_stats = mod.extract_partial_pins(mod.OFFICIAL_JSON, lean_arts, full_keys)

        legacy_rendered = mod.render_lean(
            pins_by_mod,
            stats_by_mod,
            partial_by_mod,
            partial_stats,
            cf_import_prefix="RoFiscal.Generated.CF",
            resolve_import="RoFiscal.L1.Resolve",
        )
        wave5_rendered = mod.render_lean(
            pins_by_mod,
            stats_by_mod,
            partial_by_mod,
            partial_stats,
            cf_import_prefix="RoFiscal.Corpus.CF",
            resolve_import="RoFiscal.Resolve.Resolve",
        )
        expected_rendered = wave5_rendered if mod.OUT_LEAN.parent.name == "Resolve" else legacy_rendered
        self.assertEqual(expected_rendered, mod.OUT_LEAN.read_text(encoding="utf-8"))
        self.assertIn("import RoFiscal.Corpus.CF.T01", wave5_rendered)
        self.assertIn("import RoFiscal.Corpus.CF.All", wave5_rendered)
        self.assertIn("import RoFiscal.Resolve.Resolve", wave5_rendered)
        self.assertNotIn("import RoFiscal.Generated.CF.", wave5_rendered)
        self.assertNotIn("import RoFiscal.L1.Resolve", wave5_rendered)
        self.assertIn("namespace RoFiscal.Registry.FcResidualPins", wave5_rendered)
        self.assertIn("open RoFiscal.Generated.CF.All", wave5_rendered)
        self.assertIn("open RoFiscal.L1", wave5_rendered)
        self.assertIn("RoFiscal.Generated.CF.T01.tree", wave5_rendered)
        self.assertEqual(
            wave5_rendered.replace("import RoFiscal.Corpus.CF.", "import RoFiscal.Generated.CF.").replace(
                "import RoFiscal.Resolve.Resolve", "import RoFiscal.L1.Resolve"
            ),
            legacy_rendered,
        )


if __name__ == "__main__":
    unittest.main()
