# ABOUTME: Unit tests for Wave 5 directory-aware discovery in corpus, build_rule_catalog, and build_owners.
# ABOUTME: Exercises both current L1/L2/L3 and Wave 5 layered trees on temporary Lean fixtures.

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from app.backend import corpus
from scripts import build_owners, build_rule_catalog


def _write_files(root: Path, files: dict[str, str]) -> Path:
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    return root


class Wave5CorpusTests(unittest.TestCase):
    def test_generated_cf_and_proof_layer_across_legacy_and_wave5_layouts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)

            legacy = _write_files(
                base / "legacy" / "lean",
                {
                    "RoFiscal/Generated/CF/T01.lean": "def titleIdx : Nat := 1\n",
                    "RoFiscal/Generated/CF.lean": "import RoFiscal.Generated.CF.T01\n",
                    "RoFiscal/Corpus/Model.lean": "namespace RoFiscal.Corpus\nstructure ArtRec where\n  id : Nat\nend RoFiscal.Corpus\n",
                    "RoFiscal/L1/Findings.lean": "namespace RoFiscal.Findings.StructuralFindings\ntheorem f1 : True := by\n  trivial\nend RoFiscal.Findings.StructuralFindings\n",
                    "RoFiscal/L2/Art76_Gold.lean": "namespace RoFiscal.Articles.Art76\ndef evalSalary : Nat := 1\nend RoFiscal.Articles.Art76\n",
                },
            )
            self.assertEqual(corpus.generated_cf_dir(legacy), legacy / "RoFiscal/Generated/CF")
            legacy_proof = corpus.proof_layer(legacy)
            self.assertEqual(
                legacy_proof["modules"],
                ["RoFiscal.Corpus.Model", "RoFiscal.L1.Findings", "RoFiscal.L2.Art76_Gold"],
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Corpus.Generated.CF.T01", legacy),
                legacy / "RoFiscal/Generated/CF/T01.lean",
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Articles.Art76_Gold", legacy),
                legacy / "RoFiscal/L2/Art76_Gold.lean",
            )

            wave5_gen = _write_files(
                base / "wave5_gen" / "lean",
                {
                    "RoFiscal/Corpus/Generated/CF/T01.lean": "def titleIdx : Nat := 1\n",
                    "RoFiscal/Corpus/Generated/CF.lean": "import RoFiscal.Corpus.Generated.CF.T01\n",
                    "RoFiscal/Corpus/Model.lean": "namespace RoFiscal.Corpus\nstructure ArtRec where\n  id : Nat\nend RoFiscal.Corpus\n",
                    "RoFiscal/Articles/Art76.lean": "namespace RoFiscal.Articles.Art76\ndef evalSalary : Nat := 1\nend RoFiscal.Articles.Art76\n",
                    "RoFiscal/Findings/StructuralFindings.lean": "namespace RoFiscal.Findings.StructuralFindings\ntheorem f1 : True := by\n  trivial\nend RoFiscal.Findings.StructuralFindings\n",
                },
            )
            self.assertEqual(corpus.generated_cf_dir(wave5_gen), wave5_gen / "RoFiscal/Corpus/Generated/CF")
            gen_proof = corpus.proof_layer(wave5_gen)
            self.assertEqual(
                gen_proof["modules"],
                ["RoFiscal.Articles.Art76", "RoFiscal.Corpus.Model", "RoFiscal.Findings.StructuralFindings"],
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Generated.CF.T01", wave5_gen),
                wave5_gen / "RoFiscal/Corpus/Generated/CF/T01.lean",
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.L2.Art76", wave5_gen),
                wave5_gen / "RoFiscal/Articles/Art76.lean",
            )
            src = corpus.theorem_source("RoFiscal.Findings.L1Findings.f1", "RoFiscal.Findings.StructuralFindings", wave5_gen)
            self.assertEqual(src["lean_file"], "lean/RoFiscal/Findings/StructuralFindings.lean")
            self.assertEqual(src["lean_line"], 2)
            self.assertIn("theorem f1", src["lean_src"])

            wave5_cf = _write_files(
                base / "wave5_cf" / "lean",
                {
                    "RoFiscal/Corpus/CF/T01.lean": "def titleIdx : Nat := 1\n",
                    "RoFiscal/Corpus/CF.lean": "import RoFiscal.Corpus.CF.T01\n",
                    "RoFiscal/Corpus/Model.lean": "namespace RoFiscal.Corpus\nstructure ArtRec where\n  id : Nat\nend RoFiscal.Corpus\n",
                    "RoFiscal/Corpus/BatchAProvenance.lean": "namespace RoFiscal.Corpus.BatchAProvenance\ndef sha : Nat := 1\nend RoFiscal.Corpus.BatchAProvenance\n",
                    "RoFiscal/Calculations/CompanyPayout.lean": "namespace RoFiscal.Calculations.CompanyPayout\ndef route : Nat := 1\nend RoFiscal.Calculations.CompanyPayout\n",
                    "RoFiscal/Resolve/Census13.lean": "namespace RoFiscal.Resolve.Census13\ndef total : Nat := 1\nend RoFiscal.Resolve.Census13\n",
                },
            )
            self.assertEqual(corpus.generated_cf_dir(wave5_cf), wave5_cf / "RoFiscal/Corpus/CF")
            cf_proof = corpus.proof_layer(wave5_cf)
            self.assertEqual(
                cf_proof["modules"],
                [
                    "RoFiscal.Calculations.CompanyPayout",
                    "RoFiscal.Corpus.BatchAProvenance",
                    "RoFiscal.Corpus.Model",
                    "RoFiscal.Resolve.Census13",
                ],
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Generated.CF.T01", wave5_cf),
                wave5_cf / "RoFiscal/Corpus/CF/T01.lean",
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Corpus.BatchAProvenance", wave5_cf),
                wave5_cf / "RoFiscal/Corpus/BatchAProvenance.lean",
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Calculations.CompanyPayout", wave5_cf),
                wave5_cf / "RoFiscal/Calculations/CompanyPayout.lean",
            )
            self.assertEqual(
                corpus.module_source_path("RoFiscal.Resolve.Census13", wave5_cf),
                wave5_cf / "RoFiscal/Resolve/Census13.lean",
            )


class Wave5RuleCatalogTests(unittest.TestCase):
    def test_select_declarations_on_wave5_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean_root = _write_files(
                Path(tmp) / "lean",
                {
                    "RoFiscal/Core/Money.lean": "namespace RoFiscal.Core\ndef Bani := Int\nend RoFiscal.Core\n",
                    "RoFiscal/Corpus/Model.lean": "namespace RoFiscal.Corpus\ndef artCount : Nat := 1\nend RoFiscal.Corpus\n",
                    "RoFiscal/Parameters/LocalTypes.lean": "namespace RoFiscal.Parameters.LocalTypes\ninductive LocalityRank | rank0\nend RoFiscal.Parameters.LocalTypes\n",
                    "RoFiscal/Parameters/Payroll.lean": "namespace RoFiscal.Parameters.Payroll\ndef rate : Nat := 25\nend RoFiscal.Parameters.Payroll\n",
                    "RoFiscal/Resolve/Resolve.lean": "namespace RoFiscal.Resolve\ndef lookup : Nat := 1\nend RoFiscal.Resolve\n",
                    "RoFiscal/Articles/Art76.lean": "namespace RoFiscal.Articles.Art76\ndef evalArt76 : Nat := 1\nend RoFiscal.Articles.Art76\n",
                    "RoFiscal/Articles/Art311_315s6_SpecialVat.lean": "namespace RoFiscal.Articles.Art311_315s6_SpecialVat\ndef evalSpecialVat : Nat := 1\nend RoFiscal.Articles.Art311_315s6_SpecialVat\n",
                    "RoFiscal/Articles/Art76_SpecB_Opus.lean": "namespace RoFiscal.Articles.Art76_SpecB_Opus\ndef specHelper : Nat := 1\nend RoFiscal.Articles.Art76_SpecB_Opus\n",
                    "RoFiscal/Procedure/CpfBridge.lean": "namespace RoFiscal.Procedure.CpfBridge\ndef evalCpf : Nat := 1\nend RoFiscal.Procedure.CpfBridge\n",
                    "RoFiscal/OtherActs/VatDirectiveBridge.lean": "namespace RoFiscal.OtherActs.VatDirectiveBridge\ndef evalDir : Nat := 1\nend RoFiscal.OtherActs.VatDirectiveBridge\n",
                    "RoFiscal/Calculations/Payslip.lean": "namespace RoFiscal.Calculations.Payslip\ndef evalPayslip : Nat := 1\nend RoFiscal.Calculations.Payslip\n",
                    "RoFiscal/Findings/NewFindings.lean": "namespace RoFiscal.Findings.NewFindings\ndef witness : Nat := 1\nend RoFiscal.Findings.NewFindings\n",
                    "RoFiscal/CrossCheck/D212_Equiv.lean": "namespace RoFiscal.CrossCheck.D212_Equiv\ndef check : Nat := 1\nend RoFiscal.CrossCheck.D212_Equiv\n",
                    "RoFiscal/Examples/MethodologicalNormsBridge.lean": "namespace RoFiscal.Examples.MethodologicalNormsBridge\ndef normeHelper : Nat := 1\nend RoFiscal.Examples.MethodologicalNormsBridge\n",
                    "RoFiscal/Examples/Anaf.lean": "namespace RoFiscal.Examples.Anaf\ndef evalD212Bonus : Nat := 1\nend RoFiscal.Examples.Anaf\n",
                },
            )
            selected = set(build_rule_catalog.select_declarations(corpus.proof_layer(lean_root)))
            self.assertEqual(
                selected,
                {
                    "RoFiscal.Core.Bani",
                    "RoFiscal.Parameters.LocalTypes.LocalityRank",
                    "RoFiscal.Articles.Art76.evalArt76",
                    "RoFiscal.Articles.Art311_315s6_SpecialVat.evalSpecialVat",
                    "RoFiscal.Procedure.CpfBridge.evalCpf",
                    "RoFiscal.OtherActs.VatDirectiveBridge.evalDir",
                    "RoFiscal.Calculations.Payslip.evalPayslip",
                    "RoFiscal.Examples.Anaf.evalD212Bonus",
                },
            )

    def test_resolve_adapter_without_gold_suffix_and_with_subnamespace(self) -> None:
        functions = {
            "RoFiscal.Articles.VATSpecial.evalIoss": {"deps": ["RoFiscal.Articles.VATSpecial.IossSupplierRoute.evalEligibility"]},
            "RoFiscal.Articles.VATSpecial.IossSupplierRoute.evalEligibility": {"module": "RoFiscal.Articles.VATSpecial", "deps": []},
            "RoFiscal.Procedure.ProcSanctions.evalPrescriptionOutcome": {"deps": ["RoFiscal.Procedure.ProcSanctions.evalPrescriptionEffect"]},
            "RoFiscal.Procedure.ProcSanctions.evalPrescriptionEffect": {"deps": []},
        }
        self.assertEqual(
            build_rule_catalog.resolve_adapter(
                "RoFiscal.Articles.VATSpecial.IossSupplierRoute.evalEligibility", "evalIoss", functions
            ),
            "RoFiscal.Articles.VATSpecial.evalIoss",
        )
        self.assertEqual(
            build_rule_catalog.resolve_adapter(
                "RoFiscal.Procedure.ProcSanctions.evalPrescriptionEffect", "evalPrescriptionOutcome", functions
            ),
            "RoFiscal.Procedure.ProcSanctions.evalPrescriptionOutcome",
        )
        self.assertIsNone(
            build_rule_catalog.resolve_adapter(
                "RoFiscal.Procedure.ProcSanctions.evalPrescriptionEffect", "missingAdapter", functions
            )
        )


class Wave5OwnersTests(unittest.TestCase):
    def test_module_range_and_round_classification(self) -> None:
        Art = build_owners.Article
        self.assertEqual(
            build_owners.module_range("RoFiscal.Articles.Art157_220s5_CassCam"),
            (Art(157), Art(220, 5)),
        )
        self.assertEqual(
            build_owners.module_range("RoFiscal.Articles.Art311_315s6_SpecialVat"),
            (Art(311), Art(315, 6)),
        )
        self.assertIsNone(build_owners.module_range("RoFiscal.Articles.TitleII_III"))
        self.assertIsNone(build_owners.module_range("RoFiscal.Articles.Art76_SpecA"))

        expected_rounds = {
            "RoFiscal.Articles.Art76": "article",
            "RoFiscal.Articles.Art311_315s6_SpecialVat": "article",
            "RoFiscal.Articles.TitleII_III": "topic",
            "RoFiscal.Articles.LocalProperty": "topic",
            "RoFiscal.Procedure.CpfBridge": "procedure",
            "RoFiscal.Procedure.ProcSanctions": "procedure",
            "RoFiscal.OtherActs.VatDirectiveBridge": "other_act",
            "RoFiscal.OtherActs.Compliance": "other_act",
            "RoFiscal.Calculations.Payslip": "calculation",
            "RoFiscal.Calculations.AnnualReturn": "calculation",
            "RoFiscal.CrossCheck.D212_CrossCheck": "spec",
            "RoFiscal.CrossCheck.D212_Equiv": "spec",
            "RoFiscal.Parameters.MunicipalRates": "parameter",
            "RoFiscal.Parameters.Payroll": "parameter",
            "RoFiscal.Resolve.Resolve": "foundation",
            "RoFiscal.Corpus.Model": "foundation",
            "RoFiscal.Findings.NewFindings": "foundation",
            "RoFiscal.Examples.Anaf": "foundation",
            "RoFiscal.L2.Art76_Gold": "article",
            "RoFiscal.L2.Payroll_Gold": "topic",
            "RoFiscal.L2.LocalProperty": "topic",
            "RoFiscal.L2.MunicipalRates": "early",
        }
        for mod, expected in expected_rounds.items():
            self.assertEqual(build_owners.module_round(mod), expected, mod)

        self.assertIn("RoFiscal.Procedure.Cpf_Full", build_owners.OTHER_ACT_MODULES)
        self.assertIn("RoFiscal.Procedure.CPF_Full", build_owners.OTHER_ACT_MODULES)

    def test_wave5_fallback_ownership_and_generated_source_exclusions(self) -> None:
        Art = build_owners.Article
        Declaration = build_owners.Declaration
        Placement = build_owners.Placement

        art76 = Art(76)
        p = Placement(art76, "(1)", "name")
        rows = {
            art76: [
                (Declaration("RoFiscal.CrossCheck.D212_Equiv.f", "RoFiscal.CrossCheck.D212_Equiv", "spec", "", 0, (p,)), p),
                (Declaration("RoFiscal.Calculations.Payslip.f", "RoFiscal.Calculations.Payslip", "calculation", "catalog", 1, (p,)), p),
            ],
            Art(268): [
                (Declaration("RoFiscal.OtherActs.VATDirectiveBridge.g", "RoFiscal.OtherActs.VatDirectiveBridge", "other_act", "catalog", 1, (Placement(Art(268), "", "name"),)), Placement(Art(268), "", "name")),
            ],
            Art(499): [
                (Declaration("RoFiscal.Procedure.ProcSanctions.h", "RoFiscal.Procedure.ProcSanctions", "procedure", "catalog", 1, (Placement(Art(499), "", "name"),)), Placement(Art(499), "", "name")),
            ],
            Art(283): [
                (Declaration("RoFiscal.Examples.HG111Examples.a", "RoFiscal.Examples.Hg111Examples", "foundation", "catalog", 1, (Placement(Art(283), "", "doc"),)), Placement(Art(283), "", "doc")),
                (Declaration("RoFiscal.Examples.HG111Examples.b", "RoFiscal.Examples.Hg111Examples", "foundation", "dependency", 1, (Placement(Art(283), "", "doc"),)), Placement(Art(283), "", "doc")),
                (Declaration("RoFiscal.Articles.VatResidual_Gold.c", "RoFiscal.Articles.VatResidual", "topic", "dependency", 1, (Placement(Art(283), "", "doc"),)), Placement(Art(283), "", "doc")),
            ],
        }
        owned = build_owners.owners(rows)
        self.assertEqual(owned[art76][0], "RoFiscal.Calculations.Payslip")
        self.assertEqual(owned[Art(268)][0], "RoFiscal.OtherActs.VatDirectiveBridge")
        self.assertEqual(owned[Art(499)][0], "RoFiscal.Procedure.ProcSanctions")
        self.assertEqual(owned[Art(283)][0], "RoFiscal.Articles.VatResidual")

        with tempfile.TemporaryDirectory() as tmp:
            lean_root = _write_files(
                Path(tmp) / "lean",
                {
                    "RoFiscal/Corpus/Generated/CF/T01.lean": "def ignored1 : Nat := 1\n",
                    "RoFiscal/Corpus/CF/T02.lean": "def ignored2 : Nat := 2\n",
                    "RoFiscal/Corpus/Model.lean": "def kept : Nat := 3\n",
                    "RoFiscal/Articles/Art76.lean": "def evalArt76 : Nat := 4\n",
                },
            )
            texts = build_owners.source_texts(lean_root)
            self.assertEqual(sorted(texts), ["RoFiscal.Articles.Art76", "RoFiscal.Corpus.Model"])


if __name__ == "__main__":
    unittest.main()
