# ABOUTME: Unit tests for scripts/import_lint.py covering Wave 5 layer rules, cycles, roots, and comments.
# ABOUTME: Drives the real CLI entry point on temporary Lean fixture trees without modifying the repository.
from __future__ import annotations

import io
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from scripts import import_lint


def _write_files(root: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")


def _run_cli(root: Path, *extra_args: str) -> tuple[int, str]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        code = import_lint.main(["--root", str(root), "--check", *extra_args])
    return code, buf.getvalue()


class ImportLintTests(unittest.TestCase):
    def test_valid_layered_graph_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Core/Time.lean": "def day := 1\n",
                    "RoFiscal/Core/Money.lean": "import RoFiscal.Core.Time\n",
                    "RoFiscal/Corpus/Model.lean": "import RoFiscal.Core.Time\n",
                    "RoFiscal/Parameters/Payroll.lean": "import RoFiscal.Core.Money\n",
                    "RoFiscal/Parameters.lean": "import RoFiscal.Parameters.Payroll\n",
                    "RoFiscal/Resolve/Resolve.lean": (
                        "import RoFiscal.Core.Time\n"
                        "import RoFiscal.Corpus.Model\n"
                    ),
                    "RoFiscal/Procedure/CPFBridge.lean": "import RoFiscal.Core.Time\n",
                    "RoFiscal/OtherActs/VATDirectiveBridge.lean": (
                        "import RoFiscal.Core.Money\n"
                        "import RoFiscal.Parameters.Payroll\n"
                    ),
                    "RoFiscal/Articles/Art76.lean": (
                        "import RoFiscal.Core.Money\n"
                        "import RoFiscal.Parameters\n"
                        "import RoFiscal.Resolve.Resolve\n"
                        "import RoFiscal.Procedure.CPFBridge\n"
                    ),
                    "RoFiscal/Articles/Art78.lean": (
                        "import RoFiscal.Articles.Art76\n"
                        "import RoFiscal.OtherActs.VATDirectiveBridge\n"
                    ),
                    "RoFiscal/Calculations/Payslip.lean": (
                        "import RoFiscal.Articles.Art76\n"
                        "import RoFiscal.Articles.Art78\n"
                    ),
                    "RoFiscal/Calculations/CompanyPayout.lean": (
                        "import RoFiscal.Calculations.Payslip\n"
                    ),
                    "RoFiscal/Findings/Findings.lean": (
                        "import RoFiscal.Resolve.Resolve\n"
                        "import RoFiscal.Calculations.Payslip\n"
                    ),
                    "RoFiscal/CrossCheck/D212.lean": (
                        "import RoFiscal.Calculations.CompanyPayout\n"
                    ),
                    "RoFiscal/Examples/ANAF.lean": (
                        "import RoFiscal.Calculations.Payslip\n"
                    ),
                    "RoFiscal/Checks.lean": (
                        "import RoFiscal.Findings.Findings\n"
                        "import RoFiscal.CrossCheck.D212\n"
                        "import RoFiscal.Examples.ANAF\n"
                    ),
                    "RoFiscal.lean": (
                        "import RoFiscal.Core.Time\n"
                        "import RoFiscal.Parameters\n"
                        "import RoFiscal.Calculations.CompanyPayout\n"
                        "import RoFiscal.Checks\n"
                    ),
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 0, out)
            self.assertIn("import_lint: OK", out)

    def test_upward_imports_fail(self) -> None:
        cases = [
            (
                "RoFiscal/Articles/Art76.lean",
                "RoFiscal/Calculations/Payslip.lean",
                "RoFiscal.Articles.Art76 -> RoFiscal.Calculations.Payslip (layer 3 -> layer 4)",
            ),
            (
                "RoFiscal/Parameters/Payroll.lean",
                "RoFiscal/Articles/Art76.lean",
                "RoFiscal.Parameters.Payroll -> RoFiscal.Articles.Art76 (layer 1 -> layer 3)",
            ),
            (
                "RoFiscal/Calculations/AnnualReturn.lean",
                "RoFiscal/CrossCheck/D212.lean",
                "RoFiscal.Calculations.AnnualReturn -> RoFiscal.CrossCheck.D212 (layer 4 -> layer 5)",
            ),
        ]
        for src_path, dst_path, expected in cases:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                dst_mod = import_lint.path_to_module(Path(dst_path))
                _write_files(
                    root,
                    {
                        dst_path: "def x := 1\n",
                        src_path: f"import {dst_mod}\n",
                    },
                )
                code, out = _run_cli(root)
                self.assertEqual(code, 1, out)
                self.assertIn(f"upward-import: {expected}", out)

    def test_two_node_same_layer_cycle_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Articles/A.lean": "import RoFiscal.Articles.B\n",
                    "RoFiscal/Articles/B.lean": "import RoFiscal.Articles.A\n",
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 1, out)
            self.assertIn(
                "cycle: RoFiscal.Articles.A -> RoFiscal.Articles.B -> RoFiscal.Articles.A",
                out,
            )

    def test_three_node_cycle_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Articles/A.lean": "import RoFiscal.Articles.B\n",
                    "RoFiscal/Articles/B.lean": "import RoFiscal.Articles.C\n",
                    "RoFiscal/Articles/C.lean": "import RoFiscal.Articles.A\n",
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 1, out)
            self.assertIn(
                "cycle: RoFiscal.Articles.A -> RoFiscal.Articles.B -> RoFiscal.Articles.C -> RoFiscal.Articles.A",
                out,
            )

    def test_importing_aggregation_roots_from_regular_modules_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal.lean": "import RoFiscal.Checks\n",
                    "RoFiscal/Checks.lean": "import RoFiscal.Core.Time\n",
                    "RoFiscal/Core/Time.lean": "def t := 0\n",
                    "RoFiscal/Articles/Bad1.lean": "import RoFiscal\n",
                    "RoFiscal/Examples/Bad2.lean": "import RoFiscal.Checks\n",
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 1, out)
            self.assertIn("forbidden-root-import: RoFiscal.Articles.Bad1 -> RoFiscal", out)
            self.assertIn(
                "forbidden-root-import: RoFiscal.Examples.Bad2 -> RoFiscal.Checks",
                out,
            )

    def test_checks_importing_umbrella_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal.lean": "import RoFiscal.Checks\n",
                    "RoFiscal/Checks.lean": "import RoFiscal\n",
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 1, out)
            self.assertIn("forbidden-root-import: RoFiscal.Checks -> RoFiscal", out)

    def test_unknown_top_level_directory_fails_without_allow_legacy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Core/Time.lean": "def t := 0\n",
                    "RoFiscal/L2/Legacy.lean": "import RoFiscal.Core.Time\n",
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 1, out)
            self.assertIn("unknown-layer: RoFiscal.L2.Legacy", out)

            code_legacy, out_legacy = _run_cli(root, "--allow-legacy")
            self.assertEqual(code_legacy, 0, out_legacy)

    def test_comments_and_strings_are_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Core/Time.lean": (
                        "-- import RoFiscal.Calculations.Payslip\n"
                        "/- import RoFiscal.Examples.ANAF -/\n"
                        "/- outer /- import RoFiscal.Findings.Findings -/ still comment\n"
                        "import RoFiscal.Checks\n"
                        "-/\n"
                        "def note : String := \"\\nimport RoFiscal.Calculations.Payslip\\n\"\n"
                    ),
                    "RoFiscal/Calculations/Payslip.lean": (
                        "import RoFiscal.Core.Time -- trailing comment\n"
                    ),
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 0, out)

    def test_missing_destination_module_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Articles/Art76.lean": "import RoFiscal.Core.DoesNotExist\n",
                    "RoFiscal/L2/Legacy.lean": "import RoFiscal.Foo.DoesNotExist\n",
                    "RoFiscal.lean": "import RoFiscal.Checks\n",
                },
            )
            code, out = _run_cli(root)
            self.assertEqual(code, 1, out)
            self.assertIn("missing-module: RoFiscal.Articles.Art76 -> RoFiscal.Core.DoesNotExist", out)
            self.assertIn("missing-module: RoFiscal.L2.Legacy -> RoFiscal.Foo.DoesNotExist", out)
            self.assertIn("missing-module: RoFiscal -> RoFiscal.Checks", out)

            code_legacy, out_legacy = _run_cli(root, "--allow-legacy")
            self.assertEqual(code_legacy, 1, out_legacy)
            self.assertIn("missing-module: RoFiscal.L2.Legacy -> RoFiscal.Foo.DoesNotExist", out_legacy)

    def test_multiline_and_inline_comment_imports_are_parsed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal/Core/Time.lean": "def t := 0\n",
                    "RoFiscal/Core/Money.lean": "def m := 0\n",
                    "RoFiscal/Parameters/Payroll.lean": "def p := 0\n",
                    "RoFiscal/Calculations/Payslip.lean": (
                        "import\n"
                        "  RoFiscal.Core.Time\n"
                        "import /- inline comment -/ RoFiscal.Core.Money\n"
                        "import/- tight block comment -/RoFiscal.Parameters.Payroll\n"
                    ),
                },
            )
            code_ok, out_ok = _run_cli(root)
            self.assertEqual(code_ok, 0, out_ok)

            # Upward imports hidden behind multiline or inline-comment separators must still fail.
            _write_files(
                root,
                {
                    "RoFiscal/Core/Time.lean": (
                        "import\n"
                        "  RoFiscal.Calculations.Payslip\n"
                    ),
                    "RoFiscal/Core/Money.lean": (
                        "import/- inline -/RoFiscal.Calculations.Payslip\n"
                    ),
                    "RoFiscal/Parameters/Payroll.lean": (
                        "public\n"
                        "import -- line comment\n"
                        "  all\n"
                        "  RoFiscal.Calculations.Payslip\n"
                    ),
                },
            )
            code_bad, out_bad = _run_cli(root)
            self.assertEqual(code_bad, 1, out_bad)
            self.assertIn(
                "upward-import: RoFiscal.Core.Time -> RoFiscal.Calculations.Payslip (layer 0 -> layer 4)",
                out_bad,
            )
            self.assertIn(
                "upward-import: RoFiscal.Core.Money -> RoFiscal.Calculations.Payslip (layer 0 -> layer 4)",
                out_bad,
            )
            self.assertIn(
                "upward-import: RoFiscal.Parameters.Payroll -> RoFiscal.Calculations.Payslip (layer 1 -> layer 4)",
                out_bad,
            )

    def test_guillemet_quoted_imports_are_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_files(
                root,
                {
                    "RoFiscal.lean": "import RoFiscal.Checks\n",
                    "RoFiscal/Checks.lean": "import RoFiscal.Core.Time\n",
                    "RoFiscal/Core/Time.lean": "def t := 0\n",
                    "RoFiscal/Articles/Art76.lean": "import RoFiscal.Core.Time\n",
                    "RoFiscal/Calculations/PfaOrMicro.lean": (
                        "import RoFiscal.«Articles».Art76\n"
                        "import «RoFiscal».«Core».«Time»\n"
                    ),
                },
            )
            code_ok, out_ok = _run_cli(root)
            self.assertEqual(code_ok, 0, out_ok)

            _write_files(
                root,
                {
                    "RoFiscal/Articles/Art76.lean": "import RoFiscal.«Calculations».PfaOrMicro\n",
                    "RoFiscal/Core/Time.lean": "import «RoFiscal».«Checks»\n",
                },
            )
            code_bad, out_bad = _run_cli(root)
            self.assertEqual(code_bad, 1, out_bad)
            self.assertIn(
                "upward-import: RoFiscal.Articles.Art76 -> RoFiscal.Calculations.PfaOrMicro (layer 3 -> layer 4)",
                out_bad,
            )
            self.assertIn(
                "forbidden-root-import: RoFiscal.Core.Time -> RoFiscal.Checks",
                out_bad,
            )


if __name__ == "__main__":
    unittest.main()
