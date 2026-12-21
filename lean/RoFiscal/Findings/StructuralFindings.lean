-- ABOUTME: Kernel-verified Level 1 structural findings over the full 645-article generated Fiscal Code corpus.
-- ABOUTME: Includes all Round 3 adversarial regression theorems (Astra & Opus probes) with zero sorry/native_decide.

import RoFiscal.Corpus.CF
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Findings.StructuralFindings

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Generated.CF
open RoFiscal.Resolve

/-- 1. Full 645-article BST well-formedness (enables ATree.find_eq_listSpec soundness for every lookup!). -/
theorem corpus_tree_wellFormed : corpus.wellFormed = true := by
  decide +kernel

/-- 2. Exact generated corpus size: all 645 articles of Legea 227/2015 from live legislatie.just.ro. -/
theorem corpus_article_count : corpus.count = 645 := by
  decide +kernel

/-- 3. DOM ownership check asserted DIRECTLY over `corpus` (not just the side table!):
       `corpus.find (mkDesig 46 2)` has operative alin. (2) = `id_litA1000503517`, excludes note-owned `1000505346..1000505349`,
       and the ownership manifest attributes `1000505347` to `id_ntaA1000505342`. -/
theorem art46_2_para2_owner :
    ((corpus.find (mkDesig 46 2)).bind (fun a => a.paras.find (mkDesig 2))).map (·.domId) = some 1000503517 ∧
    ((corpus.find (mkDesig 46 2)).map (fun a => a.paras.toList.all (fun p => p.domId != 1000505347))) = some true ∧
    (art46_2_ownership.find? (fun r => r.domId == 1000505347)).map (·.owner) = some (.editorialNote 1000505342) := by
  decide +kernel

/-- 4. Portal consolidation observations caught by the parser gate on live legislatie.just.ro:
       - Art. 168: second repealed `(9^2)` (`id_litA100002106`) is mislabeled `(9^3)` per its own note.
       - Art. 342: sibling verbatim duplicate of active alin. `(1^3)` (`id_litA11447093` and `id_litA38066496`). -/
theorem portal_duplicate_observations :
    duplicateOperativeParas =
      [ ⟨mkDesig 168, mkDesig 9 2, 100002105, 100002106, false⟩,
        ⟨mkDesig 342, mkDesig 1 3, 11447093, 38066496, true⟩ ] := by
  decide +kernel

def ctxCurrentCal : EvalCtx :=
  { evalDay := ymd 2026 12 10
    fiscalYear := mkCalendarFiscalYear 2026
    incomeYear := 2026
    knowledgeCut := ymd 2026 12 10 }

def ctxNextCal : EvalCtx :=
  { evalDay := ymd 2027 1 1
    fiscalYear := mkCalendarFiscalYear 2027
    incomeYear := 2027
    knowledgeCut := ymd 2026 12 10 }

def ctxModifiedFiscalYear : EvalCtx :=
  { evalDay := ymd 2027 3 1
    fiscalYear := mkModifiedFiscalYear 2026 7 1 2027 7 1
    incomeYear := 2026
    knowledgeCut := ymd 2026 12 10 }

/-- 5. Live unanchored statutory defect: Art. 68 alin. (5) lit. n) cites repealed Art. 27 alin. (7) lit. b),
       with zero matching saving clauses in `reviewedSavingClauses`. -/
theorem art68_5_n_repealed_ancestor :
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_68_5_n
      = .value (.brokenRepealedAncestor (mkDesig 27)) ∧
    findSavingClauses reviewedSavingClauses ctxCurrentCal ref_68_5_n = [] := by
  decide +kernel

/-- 6. Deeming/redirection clause verification (Art. 45 alin. (23), OUG 138/2024):
       Both Art. 40^2(4) and (7^1) redirect (2) -> Art. 46^2(2) and (9) -> Art. 46^2(7) (NOT (9) -> (9)!). -/
theorem art40_2_redirects_both :
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_40_2_4_to_18_3_2
      = .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2)) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_40_2_4_to_18_3_9
      = .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7)) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_40_2_7_1_to_18_3_2
      = .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2)) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_40_2_7_1_to_18_3_9
      = .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7)) := by
  decide +kernel

/-- 7. Round 3 Regression (Astra & Opus Probe 1A.2):
       Unmapped paragraph `Art. 18^3 alin. (5)` is NOT redirected by Art. 45(23) (strict pmap membership!). -/
theorem art40_2_unmapped_para_not_redirected :
    let refUnmapped : RefOcc :=
      { id := 99, src := { art := mkDesig 40 2, para := mkDesig 4 }
        dst := { art := mkDesig 18 3, para := mkDesig 5 }, anchor := .live }
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal refUnmapped
      = .value (.brokenRepealedAncestor (mkDesig 18 3)) := by
  decide +kernel

/-- 8. Three-statute modified-FY interaction + knowledge-cut replay + conditional `priorScopeOg3` + Round 3 probes (1A.3, 1A.6, 1A.7):
       For modified FY [2024-07-01, 2025-07-01):
       - On 2024-09-01 (Art. 18^3 STILL IN FORCE, Opus probe 1A.3): article-level ref resolves `.value .ok` (NOT `needsTransitionalCheck`!).
       - On 2025-03-01 at Jan 15, 2025 knowledge cut (before OG 3/2025): returns `.value (.needsTransitionalCheck 1803)`.
       - On 2025-03-01 at Feb 1, 2025 knowledge cut (after OG 3/2025): returns `.ask .priorScopeOg3` (article-level preserved if in prior scope; broken otherwise!).
       - Fabricated paragraph `Art. 18^3(999)` (Astra probe): returns `.unverifiableHistorical` even in the `yes` branch (NEVER evidence-free `okPreservedHistorical`!). -/
theorem og3_saved_modified_fiscal_year_and_checks :
    let fyMod24 := mkModifiedFiscalYear 2024 7 1 2025 7 1
    let refArtLevel : RefOcc := { id := 90, src := { art := mkDesig 40 2, para := mkDesig 4 }, dst := { art := mkDesig 18 3 }, anchor := .live }
    let refFab999 : RefOcc := { id := 91, src := { art := mkDesig 40 2, para := mkDesig 4 }, dst := { art := mkDesig 18 3, para := mkDesig 999 }, anchor := .live }
    let ctxSep24 : EvalCtx := { evalDay := ymd 2024 9 1, fiscalYear := fyMod24, incomeYear := 2024, knowledgeCut := ymd 2024 9 1 }
    let ctxJan15 : EvalCtx := { evalDay := ymd 2025 3 1, fiscalYear := fyMod24, incomeYear := 2024, knowledgeCut := ymd 2025 1 15 }
    let ctxFeb01 : EvalCtx := { evalDay := ymd 2025 3 1, fiscalYear := fyMod24, incomeYear := 2024, knowledgeCut := ymd 2025 2 1 }
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxSep24 refArtLevel
      = .value .ok ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxJan15 refArtLevel
      = .value (.needsTransitionalCheck (mkDesig 18 3)) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxFeb01 refArtLevel
      = .ask .priorScopeOg3 (.value (.okPreservedHistorical 2 (ymd 2024 12 31))) (.value (.brokenRepealedAncestor (mkDesig 18 3))) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxFeb01 refFab999
      = .ask .priorScopeOg3 (.value (.unverifiableHistorical (mkDesig 18 3) (mkDesig 999))) (.value (.brokenRepealedAncestor (mkDesig 18 3))) := by
  decide +kernel

/-- 9. Round 3 Regression (Opus Probe 1A.4 & Astra pre-enactment probe):
       - Art. 291 alin. (3) repealed on 2025-08-01: resolves `.value .ok` on 2024-01-01 and `.value (.brokenRepealedPara 29100 300)` on 2026-12-10!
       - Pre-enactment anchor (< 2016-01-01, e.g. 1899-12-31) returns `.value (.unverifiableHistorical ...)`! -/
theorem para_repeal_date_and_enactment_bound :
    let ref291_3 : RefOcc := { id := 92, src := { art := mkDesig 291, para := mkDesig 3 5 }, dst := { art := mkDesig 291, para := mkDesig 3 }, anchor := .live }
    let ctx2024 : EvalCtx := { evalDay := ymd 2024 1 1, fiscalYear := mkCalendarFiscalYear 2024, incomeYear := 2024, knowledgeCut := ymd 2026 12 10 }
    let refPre1900 : RefOcc := { id := 93, src := { art := mkDesig 40 2, para := mkDesig 9 }, dst := { art := mkDesig 46 2, para := mkDesig 2 }, anchor := .asInForceUntil (ymd 1900 1 1) }
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctx2024 ref291_3 = .value .ok ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref291_3 = .value (.brokenRepealedPara (mkDesig 291) (mkDesig 3)) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal refPre1900 = .value (.unverifiableHistorical (mkDesig 46 2) (mkDesig 2)) := by
  decide +kernel

/-- 10. Anchored historical reference vs unanchored control:
        Art. 40^2(9) cites Art. 27 "in vigoare pana la 31.12.2017 inclusiv" -> valid anchored historical;
        stripping its anchor yields `brokenRepealedAncestor`. -/
theorem art40_2_9_anchored_ok_and_control :
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_40_2_9_to_27_anchored
      = .value (.okAnchoredHistorical (ymd 2018 1 1)) ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal { ref_40_2_9_to_27_anchored with anchor := .live }
      = .value (.brokenRepealedAncestor (mkDesig 27)) := by
  decide +kernel

/-- 11. Cohort applicability for Art. 133 alin. (28):
        Outside cohort for 2026 income; inside cohort for 2023 income, and because Art. 130 alin. (10)
        now carries its paragraph repeal date (`2024-01-01`), on `2023-12-31` it resolves `.okAnchoredHistorical`! -/
theorem art133_28_cohort :
    let ctx2023Inc : EvalCtx := { evalDay := ymd 2026 12 10, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2023, knowledgeCut := ymd 2026 12 10 }
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal ref_133_28_to_130_10_cohort
      = .value .outsideCohort ∧
    evalVerdict corpus reviewedSavingClauses unreviewedTransitionalRepeals ctx2023Inc ref_133_28_to_130_10_cohort
      = .value (.okAnchoredHistorical (ymd 2024 1 1)) := by
  decide +kernel

/-- 12. Prospective 2027-01-01 forward-lint candidates on Art. 18^1 (IMCA sunset per Art. 18^1 alin. (17)):
        - 6 unanchored candidate occurrences (IDs 100..105: Art. 20^1(4), 25(4), 40^2(4), 40^2(7^1), 45(20), 45(21))
          stop resolving `.ok` on 2027-01-01 for calendar FY 2027 (candidates pending cohort/exhaustion review, e.g. Art. 45(20) targets FY 2024).
        - For modified FY [2026-07-01, 2027-07-01), ZERO candidates break on 2027-03-01. -/
theorem breaks_on_2027_01_01_calendar_and_modFiscalYear :
    breaksOn corpus reviewedSavingClauses unreviewedTransitionalRepeals art18_1_incomingRefs ctxCurrentCal ctxNextCal = [100, 101, 102, 103, 104, 105] ∧
    breaksOn corpus reviewedSavingClauses unreviewedTransitionalRepeals art18_1_incomingRefs ctxCurrentCal ctxModifiedFiscalYear = [] := by
  decide +kernel

/-- 13. Closed-world census over the reviewed 7-occurrence structural slice (15 occurrences total with the 8 Art. 18^1 refs). -/
theorem findings_in_scope_2026_12_10 :
    census corpus reviewedSavingClauses unreviewedTransitionalRepeals ctxCurrentCal reviewedSliceRefs =
      [ (1, .value (.brokenRepealedAncestor (mkDesig 27))),
        (2, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (3, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))),
        (4, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (5, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))),
        (6, .value (.okAnchoredHistorical (ymd 2018 1 1))),
        (7, .value .outsideCohort) ] := by
  decide +kernel

end RoFiscal.Findings.StructuralFindings
