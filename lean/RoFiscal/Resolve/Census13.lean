-- ABOUTME: Kernel-verified 13-Title structural census, closed-world L1 resolution, and 2027 and 2029 sunset proofs.
-- ABOUTME: Proves per-Title BST well-formedness, closed-world census with reviewed continuations, the ends of applicability, and portal defects.

import RoFiscal.Corpus.Model
import RoFiscal.Resolve.Resolve
import RoFiscal.Corpus.CF
import RoFiscal.Corpus.CF.All

namespace RoFiscal.Resolve.Census13

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Resolve
open RoFiscal.Generated.CF
open RoFiscal.Generated.CF.All

/-- Evaluation context on `2025-12-01` (before `Legea nr. 239/2025` publication on `2025-12-15`
    and scheduled `Art. 45(24)` commencement on `2026-01-01`). -/
def ctxPriorDec01 : EvalCtx :=
  { evalDay := ymd 2025 12 1
    fiscalYear := mkCalendarFiscalYear 2025
    incomeYear := 2025
    knowledgeCut := ymd 2026 12 10 }

/-- Evaluation context on `2025-12-20` (between `Legea nr. 239/2025` publication `2025-12-15` and
    `OUG nr. 89/2025` publication `2025-12-24`; `Art. 45(24)` still not yet in force because
    `Legea nr. 239/2025 Art. XIII(1)(a)` deferred commencement to `2026-01-01`). -/
def ctxPriorDec20 : EvalCtx :=
  { evalDay := ymd 2025 12 20
    fiscalYear := mkCalendarFiscalYear 2025
    incomeYear := 2025
    knowledgeCut := ymd 2026 12 10 }

/-- Evaluation context on `2026-01-01` (effective date of both `Legea nr. 239/2025 Art. XIII(1)(a)`
    and `OUG nr. 89/2025 Art. VIII(1)`, eliminating `Art. 45(24)` before it ever took effect). -/
def ctxCurrentJan01 : EvalCtx :=
  { evalDay := ymd 2026 1 1
    fiscalYear := mkCalendarFiscalYear 2026
    incomeYear := 2026
    knowledgeCut := ymd 2026 12 10 }

/-- Evaluation context for live 2026-12-10 snapshot (calendar FY 2026). -/
def ctxCurrentCal : EvalCtx :=
  { evalDay := ymd 2026 12 10
    fiscalYear := mkCalendarFiscalYear 2026
    incomeYear := 2026
    knowledgeCut := ymd 2026 12 10 }

/-- Evaluation context for 2027-01-01 calendar FY 2027 (after the IMCA sunset). The law known on it includes
    `OUG 54/2026`, published on 19 December 2026. -/
def ctxNextCal : EvalCtx :=
  { evalDay := ymd 2027 1 1
    fiscalYear := mkCalendarFiscalYear 2027
    incomeYear := 2027
    knowledgeCut := ymd 2026 12 19 }

/-- Projection to 2028 under `OUG 52/2026 Art. III` and `OUG 54/2026`. -/
def ctxFutureCal : EvalCtx :=
  { evalDay := ymd 2028 1 1
    fiscalYear := mkCalendarFiscalYear 2028
    incomeYear := 2028
    knowledgeCut := ymd 2026 12 19 }

/-- Evaluation context for modified FY [2026-07-01, 2027-07-01) evaluated on 2027-03-01 (still inside sunset window).
    The bank and ICAS periods it reads are those of `OUG 54/2026`, published on 19 December 2026. -/
def ctxModifiedFiscalYear : EvalCtx :=
  { evalDay := ymd 2027 3 1
    fiscalYear := mkModifiedFiscalYear 2026 7 1 2027 7 1
    incomeYear := 2026
    knowledgeCut := ymd 2026 12 19 }

/-- Evaluation context for 2029-01-01 calendar FY 2029, the first calendar year without Titlul X
    (`OUG 89/2025 Art. I pct. 52`, as changed by `OUG 54/2026 Art. 11`). -/
def ctxAfterConstructionTaxRepeal : EvalCtx :=
  { evalDay := ymd 2029 1 1
    fiscalYear := mkCalendarFiscalYear 2029
    incomeYear := 2029
    knowledgeCut := ymd 2026 12 19 }

-- ============================================================================
-- 1. Per-Title Article Counts & Sum = 645
-- ============================================================================

theorem title01_count : RoFiscal.Generated.CF.T01.tree.count = 13 := by decide +kernel
theorem title02_count : RoFiscal.Generated.CF.T02.tree.count = 61 := by decide +kernel
theorem title03_count : RoFiscal.Generated.CF.T03.tree.count = 2 := by decide +kernel
theorem title04_count : RoFiscal.Generated.CF.T04.tree.count = 12 := by decide +kernel
theorem title05_count : RoFiscal.Generated.CF.T05.tree.count = 93 := by decide +kernel
theorem title06_count : RoFiscal.Generated.CF.T06.tree.count = 116 := by decide +kernel
theorem title07_count : RoFiscal.Generated.CF.T07.tree.count = 44 := by decide +kernel
theorem title08_count : RoFiscal.Generated.CF.T08.tree.count = 85 := by decide +kernel
theorem title09_count : RoFiscal.Generated.CF.T09.tree.count = 160 := by decide +kernel
theorem title10_count : RoFiscal.Generated.CF.T10.tree.count = 48 := by decide +kernel
theorem title11_count : RoFiscal.Generated.CF.T11.tree.count = 5 := by decide +kernel
theorem title12_count : RoFiscal.Generated.CF.T12.tree.count = 3 := by decide +kernel
theorem title13_count : RoFiscal.Generated.CF.T13.tree.count = 3 := by decide +kernel

/-- Exact 13-Title partition sums to all 645 articles and 3,015 distinct displayed `(article, paragraph)` keys
    (`2,831` operative + `183` repealed + `1` eliminated in `allParagraphs`; adding the 2 portal defect DOM nodes
    yields `2,832` operative + `184` repealed + `1` eliminated = `3,017` manifest DOM nodes, `BUG-10` fix). -/
theorem sum_of_13_titles_eq_645 :
    titleArticleCounts =
      [(1, 13), (2, 61), (3, 2), (4, 12), (5, 93), (6, 116), (7, 44),
       (8, 85), (9, 160), (10, 48), (11, 5), (12, 3), (13, 3)] ∧
    (titleArticleCounts.map Prod.snd).sum = 645 ∧
    corpus13.count = 645 ∧
    allArticles.length = 645 ∧
    allParagraphs.length = 3015 ∧
    (allParagraphs.filter (fun p => !p.2.repealed && !p.2.eliminated)).length +
      (portalDefectDomParas.filter (fun p => !p.2.repealed && !p.2.eliminated)).length = 2832 ∧
    (allParagraphs.filter (fun p => p.2.repealed)).length +
      (portalDefectDomParas.filter (fun p => p.2.repealed)).length = 184 ∧
    (allParagraphs.filter (fun p => p.2.eliminated)).length +
      (portalDefectDomParas.filter (fun p => p.2.eliminated)).length = 1 := by
  decide +kernel

/-- The 13-Title unified BST `corpus13` covers the exact same 645 ordered article keys as `CF.corpus`,
    and BOTH trees agree on `Art. 46^2` (ICAS) carrying `.startingFromUntilEnd 2025 2028 2029` applicability (`C-BUG-03`,
    extended by `OUG 54/2026 Art. 10(1) pct. 2`). -/
theorem corpus13_matches_CF_desigs :
    corpus13.toList.map (·.desig) = RoFiscal.Generated.CF.corpus.toList.map (·.desig) ∧
    (corpus13.find (mkDesig 46 1)).map (·.app) = some (.untilEnd 2028 2028) ∧
    (RoFiscal.Generated.CF.corpus.find (mkDesig 46 1)).map (·.app) = some (.untilEnd 2028 2028) ∧
    (corpus13.find (mkDesig 46 2)).map (·.app) = some (.startingFromUntilEnd 2025 2028 2029) ∧
    (RoFiscal.Generated.CF.corpus.find (mkDesig 46 2)).map (·.app) = some (.startingFromUntilEnd 2025 2028 2029) ∧
    evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal
      RoFiscal.Generated.CF.ref_40_2_4_to_18_3_2 = .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2)) ∧
    evalVerdict RoFiscal.Generated.CF.corpus RoFiscal.Generated.CF.reviewedSavingClauses
      RoFiscal.Generated.CF.unreviewedTransitionalRepeals ctxNextCal
      RoFiscal.Generated.CF.ref_40_2_4_to_18_3_2 = .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2)) := by
  decide +kernel

-- ============================================================================
-- 2. Per-Title & Global BST Well-Formedness (`ATree.wellFormed` + `PTree.wellFormed`)
-- ============================================================================

theorem wellFormed_T01 : RoFiscal.Generated.CF.T01.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T02 : RoFiscal.Generated.CF.T02.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T03 : RoFiscal.Generated.CF.T03.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T04 : RoFiscal.Generated.CF.T04.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T05 : RoFiscal.Generated.CF.T05.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T06 : RoFiscal.Generated.CF.T06.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T07 : RoFiscal.Generated.CF.T07.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T08 : RoFiscal.Generated.CF.T08.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T09 : RoFiscal.Generated.CF.T09.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T10 : RoFiscal.Generated.CF.T10.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T11 : RoFiscal.Generated.CF.T11.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T12 : RoFiscal.Generated.CF.T12.tree.wellFormed = true := by decide +kernel
theorem wellFormed_T13 : RoFiscal.Generated.CF.T13.tree.wellFormed = true := by decide +kernel
theorem wellFormed_corpus13 : corpus13.wellFormed = true := by decide +kernel

-- ============================================================================
-- 3. Per-Title & Closed-World L1 Resolution Census (3,494 Extracted Refs and Twelve Reviewed Continuations)
-- ============================================================================

/-- Exact L1 resolution bucket totals over a reference slice. -/
structure CensusSummary where
  total : Nat := 0
  ok : Nat := 0
  okViaRedirect : Nat := 0
  okAnchored2018 : Nat := 0
  okAnchored2021 : Nat := 0
  okAnchored2027 : Nat := 0
  unverifiableHistorical : Nat := 0
  outsideCohort : Nat := 0
  brokenRepealedAncestor : Nat := 0
  brokenRepealedPara : Nat := 0
  brokenEliminatedPara : Nat := 0
  brokenNotYetInForcePara : Nat := 0
  sunset18_1 : Nat := 0
  sunset46_1 : Nat := 0
  sunset46_2 : Nat := 0
  other : Nat := 0
deriving DecidableEq, Repr

def CensusSummary.add (a b : CensusSummary) : CensusSummary :=
  { total := a.total + b.total
    ok := a.ok + b.ok
    okViaRedirect := a.okViaRedirect + b.okViaRedirect
    okAnchored2018 := a.okAnchored2018 + b.okAnchored2018
    okAnchored2021 := a.okAnchored2021 + b.okAnchored2021
    okAnchored2027 := a.okAnchored2027 + b.okAnchored2027
    unverifiableHistorical := a.unverifiableHistorical + b.unverifiableHistorical
    outsideCohort := a.outsideCohort + b.outsideCohort
    brokenRepealedAncestor := a.brokenRepealedAncestor + b.brokenRepealedAncestor
    brokenRepealedPara := a.brokenRepealedPara + b.brokenRepealedPara
    brokenEliminatedPara := a.brokenEliminatedPara + b.brokenEliminatedPara
    brokenNotYetInForcePara := a.brokenNotYetInForcePara + b.brokenNotYetInForcePara
    sunset18_1 := a.sunset18_1 + b.sunset18_1
    sunset46_1 := a.sunset46_1 + b.sunset46_1
    sunset46_2 := a.sunset46_2 + b.sunset46_2
    other := a.other + b.other }

def singleVerdict (v : Verdict ResolveStatus) : CensusSummary :=
  match v with
  | .value .ok => { total := 1, ok := 1 }
  | .value (.okViaRedirect _ _ _) => { total := 1, okViaRedirect := 1 }
  | .value (.okAnchoredHistorical d) =>
      if d == ymd 2018 1 1 then { total := 1, okAnchored2018 := 1 }
      else if d == ymd 2021 1 2 then { total := 1, okAnchored2021 := 1 }
      else if d == ymd 2027 1 1 then { total := 1, okAnchored2027 := 1 }
      else { total := 1, other := 1 }
  | .value (.unverifiableHistorical _ _) => { total := 1, unverifiableHistorical := 1 }
  | .value .outsideCohort => { total := 1, outsideCohort := 1 }
  | .value (.brokenRepealedAncestor _) => { total := 1, brokenRepealedAncestor := 1 }
  | .value (.brokenRepealedPara _ _) => { total := 1, brokenRepealedPara := 1 }
  | .value (.brokenEliminatedPara _ _) => { total := 1, brokenEliminatedPara := 1 }
  | .value (.brokenNotYetInForcePara _ _) => { total := 1, brokenNotYetInForcePara := 1 }
  | .value (.sunsetForFiscalYear art) =>
      if art == mkDesig 18 1 then { total := 1, sunset18_1 := 1 }
      else if art == mkDesig 46 1 then { total := 1, sunset46_1 := 1 }
      else if art == mkDesig 46 2 then { total := 1, sunset46_2 := 1 }
      else { total := 1, other := 1 }
  | _ => { total := 1, other := 1 }

def classifyVerdict (acc : CensusSummary) (v : Verdict ResolveStatus) : CensusSummary :=
  acc.add (singleVerdict v)

def summarizeRefs (t : ATree) (clauses : List SavingClause) (unrev : List Desig)
    (ctx : EvalCtx) (refs : List RefOcc) : CensusSummary :=
  refs.foldl (fun acc r => classifyVerdict acc (evalVerdict t clauses unrev ctx r)) {}

private theorem CensusSummary.add_assoc (a b c : CensusSummary) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [CensusSummary.add, Nat.add_assoc]

private theorem foldl_classifyVerdict_add (f : RefOcc → Verdict ResolveStatus)
    (acc1 acc2 : CensusSummary) (rs : List RefOcc) :
    rs.foldl (fun acc r => classifyVerdict acc (f r)) (acc1.add acc2) =
      acc1.add (rs.foldl (fun acc r => classifyVerdict acc (f r)) acc2) := by
  induction rs generalizing acc2 with
  | nil => rfl
  | cons r tl ih =>
      simp only [List.foldl_cons, classifyVerdict, CensusSummary.add_assoc]
      exact ih (acc2.add (singleVerdict (f r)))

private theorem summarizeRefs_append (t : ATree) (clauses : List SavingClause) (unrev : List Desig)
    (ctx : EvalCtx) (xs ys : List RefOcc) :
    summarizeRefs t clauses unrev ctx (xs ++ ys) =
      (summarizeRefs t clauses unrev ctx xs).add (summarizeRefs t clauses unrev ctx ys) := by
  unfold summarizeRefs
  rw [List.foldl_append]
  have hzero : ∀ s : CensusSummary, s.add {} = s := by
    intro s; cases s; simp [CensusSummary.add]
  have h0 := foldl_classifyVerdict_add (evalVerdict t clauses unrev ctx)
    (xs.foldl (fun acc r => classifyVerdict acc (evalVerdict t clauses unrev ctx r)) {}) {} ys
  rw [hzero] at h0
  exact h0

-- Per-Title closed-world L1 resolution theorems on 2026-12-10 (`ctxCurrentCal`)
theorem census_T01 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T01.internalRefs =
      { total := 33, ok := 33 } := by decide +kernel

theorem census_T02 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T02.internalRefs =
      { total := 429, ok := 408, okViaRedirect := 11, okAnchored2018 := 2, okAnchored2027 := 7, outsideCohort := 1 } := by
  decide +kernel

theorem census_T03 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T03.internalRefs =
      { total := 45, ok := 45 } := by decide +kernel

theorem census_T04 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T04.internalRefs =
      { total := 49, ok := 46, outsideCohort := 3 } := by decide +kernel

theorem census_T05 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T05.internalRefs =
      { total := 402, ok := 388, okAnchored2021 := 1, unverifiableHistorical := 2, outsideCohort := 9, brokenRepealedAncestor := 2 } := by
  decide +kernel

theorem census_T06 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T06.internalRefs =
      { total := 393, ok := 393 } := by decide +kernel

theorem census_T07 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T07.internalRefs =
      { total := 65, ok := 65 } := by decide +kernel

theorem census_T08 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T08.internalRefs =
      { total := 1157, ok := 1153, outsideCohort := 4 } := by decide +kernel

theorem census_T09 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T09.internalRefs =
      { total := 705, ok := 705 } := by decide +kernel

theorem census_T10 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T10.internalRefs =
      { total := 127, ok := 127 } := by decide +kernel

theorem census_T11 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T11.internalRefs =
      { total := 19, ok := 19 } := by decide +kernel

theorem census_T12 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T12.internalRefs =
      { total := 11, ok := 11 } := by decide +kernel

theorem census_T13 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T13.internalRefs =
      {} := by decide +kernel

/-- Master 13-Title L1 resolution census on 2026-12-10 (aligned with `data/processed/l1_triaged_refs.json`,
    Carbon `R-2` / `C-BLK-04`, Carbon `R-5`, and Opus `R7` / `R24`):
    - 3,494 extracted refs + 12 reviewed continuations = 3,435 retained + 71 tracked exclusions.
    - Exclusions (never silently dropped): `5` range/self (`code 1`) + `1` flagged external (`code 2`) +
      `8` external unnumbered (`code 3`) + `52` external-act collisions (`code 4`, incl. OUG 158/2005,
      Directiva 112, TFUE, EU Regs 282/2011 / 389/2012 / 904/2010, CPF 207/2015, Decretul-lege 118/1990,
      and Art. 502 repeal schedule) + `1` repealed target `litera` (`code 5`: Ref `#1111`,
      `Art. 154(2) -> Art. 154(1) lit. d)` repealed `2025-08-01` by `Legea nr. 141/2025 Art. II pct. 14`;
      note that `Art. 154(2)` cites the range `lit. d)–ș)`, whose first endpoint d and several interior letters were repealed under Laws 141/2025 and 296/2023), and 4 missing point targets (code 6).
    - 3,393 `.ok`, 11 `.okViaRedirect`, 2 `.okAnchoredHistorical (2018-01-01)`,
      1 anchor to 1 January 2021 (Art. 87), 1 repeal effective that day (Art. 86, Law 296/2020 I.55–56),
      7 `.okAnchoredHistorical (2027-01-01)` (incl. `S06` `Art. 45(21)` -> `Art. 18^1`),
      2 `.unverifiableHistorical` (`F27` `Art. 133(15^3) -> 85(8^1)` & `89(2)`, deleted/rewritten targets),
      17 `.outsideCohort` (`1` `Art. 45(20)` FY 2024 + `3` spent/rescued `<= FY 2023` `Art. 56(1^3),(2^3)` (`F15`–`F17`) +
      `9` Titlul IV FY 2018/2023 cohorts (`F10`–`F12`, `F18`–`F22`, `F28`) + `4` superseded pre-2024 `Art. 291(3^5)` (`F23`–`F26`)),
      and **exactly `1` firm `true_broken_live`** (`F09`: `Art. 68(5) lit. n) -> repealed Art. 27(7) lit. b)`), ZERO `other`. -/
theorem closedWorld_census_2026 :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal allInternalRefs =
      { total := 3435
        ok := 3393
        okViaRedirect := 11
        okAnchored2018 := 2
        okAnchored2021 := 1
        okAnchored2027 := 7
        unverifiableHistorical := 2
        outsideCohort := 17
        brokenRepealedAncestor := 2
        brokenRepealedPara := 0
        sunset18_1 := 0
        sunset46_1 := 0
        sunset46_2 := 0
        other := 0 } ∧
    allParserExcludedRefs.length = 71 ∧
    allInternalRefs.length + allParserExcludedRefs.length = 3506 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold allInternalRefs
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, summarizeRefs_append,
    census_T01, census_T02, census_T03, census_T04, census_T05, census_T06, census_T07,
    census_T08, census_T09, census_T10, census_T11, census_T12, census_T13]
  decide +kernel

/-- Collect all broken live references across a list and return `(src.art, src.para)` pairs. -/
def brokenLiveSources (t : ATree) (clauses : List SavingClause) (unrev : List Desig)
    (ctx : EvalCtx) (refs : List RefOcc) : List (Desig × Desig) :=
  refs.filterMap fun r =>
    if r.anchor != .live then none else
    match evalVerdict t clauses unrev ctx r with
    | .value (.brokenRepealedAncestor _)
    | .value (.brokenRepealedPara _ _)
    | .value (.brokenEliminatedPara _ _)
    | .value (.brokenNotYetInForcePara _ _) =>
        some (r.src.art, r.src.para)
    | _ => none

/-- Exact audit of the single firm `true_broken_live` occurrence (`F09`) and the 7 spent/rescued/superseded
    transitional references previously mislabelled as `true_broken_live` (Opus `D-1`, `R7`, & `F3`):
    - **1 firm `true_broken_live`:** `F09` (`Art. 68(5) lit. n) -> repealed Art. 27(7) lit. b)` in `T05`).
    - **3 spent/rescued `<= FY 2023` micro refs (`T04`, NOT `true_broken_live`, `.asInForceUntil (ymd 2024 1 1)` + `.untilEnd 2023 2023`):**
      `F15`/`F16` (`Art. 56(1^3)`, closed by `Art. 56(2^5)`) and `F17` (`Art. 56(2^3)`, rescued by `Art. 56(2^4)`) —
      all 3 resolve `.value (.okAnchoredHistorical (ymd 2024 1 1))` across FY 2022 (`evalDay = 2023-03-01`),
      FY 2023 filed in 2024 (`evalDay = 2024-03-01`), AND FY 2023 rectified in 2026 (`evalDay = 2026-12-10`)
      (NEVER `.brokenRepealedPara`!), and `.value .outsideCohort` for FY 2026 (`ctxCurrentCal`).
    - **4 superseded pre-2024 VAT registry refs (`T08`, NOT `true_broken_live`):**
      `F23`–`F26` (`Art. 291(3^5)`, superseded since `2024-01-01` by `Art. 291(3^8)`) —
      all 4 resolve `.outsideCohort` in 2026 and `.okAnchoredHistorical (ymd 2024 1 1)` for `incomeYear = 2023`. -/
theorem brokenLive_single_firm_F09_and_7_transitional :
    let ctxFY2022 : EvalCtx :=
      { evalDay := ymd 2023 3 1, fiscalYear := mkCalendarFiscalYear 2022, incomeYear := 2022, knowledgeCut := ymd 2026 12 10 }
    let ctxFY2023Filed2024 : EvalCtx :=
      { evalDay := ymd 2024 3 1, fiscalYear := mkCalendarFiscalYear 2023, incomeYear := 2023, knowledgeCut := ymd 2026 12 10 }
    let ctxFY2023On2026 : EvalCtx :=
      { evalDay := ymd 2026 12 10, fiscalYear := mkCalendarFiscalYear 2023, incomeYear := 2023, knowledgeCut := ymd 2026 12 10 }
    let ctxInc2023 : EvalCtx :=
      { evalDay := ymd 2026 12 10, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2023, knowledgeCut := ymd 2026 12 10 }
    brokenLiveSources corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T04.internalRefs = [] ∧
    brokenLiveSources corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFY2023Filed2024
      RoFiscal.Generated.CF.T04.internalRefs = [] ∧
    brokenLiveSources corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T05.internalRefs = [(mkDesig 68, mkDesig 5)] ∧
    brokenLiveSources corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal
      RoFiscal.Generated.CF.T08.internalRefs = [] ∧
    (RoFiscal.Generated.CF.T04.internalRefs.filter (fun r => r.id == 543 || r.id == 544 || r.id == 545)).map
      (fun r => (r.id, evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFY2022 r,
                       evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFY2023Filed2024 r,
                       evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFY2023On2026 r,
                       evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal r)) =
      [ (543, .value (.okAnchoredHistorical (ymd 2024 1 1)), .value (.okAnchoredHistorical (ymd 2024 1 1)),
              .value (.okAnchoredHistorical (ymd 2024 1 1)), .value .outsideCohort),
        (544, .value (.okAnchoredHistorical (ymd 2024 1 1)), .value (.okAnchoredHistorical (ymd 2024 1 1)),
              .value (.okAnchoredHistorical (ymd 2024 1 1)), .value .outsideCohort),
        (545, .value (.okAnchoredHistorical (ymd 2024 1 1)), .value (.okAnchoredHistorical (ymd 2024 1 1)),
              .value (.okAnchoredHistorical (ymd 2024 1 1)), .value .outsideCohort) ] ∧
    (RoFiscal.Generated.CF.T08.internalRefs.filter (fun r => r.id == 1676 || r.id == 1677 || r.id == 1678 || r.id == 1679)).map
      (fun r => (r.id, evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal r,
                       evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxInc2023 r)) =
      [ (1676, .value .outsideCohort, .value (.okAnchoredHistorical (ymd 2024 1 1))),
        (1677, .value .outsideCohort, .value (.okAnchoredHistorical (ymd 2024 1 1))),
        (1678, .value .outsideCohort, .value (.okAnchoredHistorical (ymd 2024 1 1))),
        (1679, .value .outsideCohort, .value (.okAnchoredHistorical (ymd 2024 1 1))) ] := by
  decide +kernel

/-- Exact breakdown of all 71 explicitly excluded records:
    - `5` range/self (`code 1`)
    - `1` external flagged (`code 2`)
    - `8` external unnumbered (`code 3`)
    - `52` external-act collisions (`code 4`, Carbon `R-2` / Opus `R24`)
    - `1` repealed target `litera` (`code 5`, Ref `#1111` `Art. 154(2) -> Art. 154(1) lit. d)`, Carbon `R-2`).
    - `4` Art. 291(3^8) references to the former (2)(m) point 3, absent since 1 August 2025. -/
theorem parserExcluded_census :
    (allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 1)).length = 5 ∧
    (allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 2)).length = 1 ∧
    (allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 3)).length = 8 ∧
    (allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 4)).length = 52 ∧
    (allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 5)).length = 1 ∧
    (allParserExcludedRefs.filter (fun r => r.2.2.2.2.2 == 6)).map (·.1) = [1680, 1681, 1682, 1683] := by
  decide +kernel

/-- Carbon `R-2` / Opus `R24` (`C-BLK-04`, `BUG-2` fix) closure theorem:
    NONE of the external-act collision sample `[954, 1927, 1928, 2627, 3352, 3490]` nor the repealed-`litera`
    Ref `#1111` (`Art. 154(2) -> Art. 154(1) lit. d)`, repealed `2025-08-01` by `Legea nr. 141/2025 Art. II pct. 14`;
    `Art. 154(2)` cites the range `lit. d)–ș)` whose first endpoint d and several interior letters were repealed)
    appears in `allInternalRefs` (zero certified as `.value .ok`), and ALL 7 are explicitly recorded in
    `allParserExcludedRefs` with their exact reason codes (`4` = external-act collision, `5` = repealed target `litera`). -/
theorem external_collisions_and_repealed_lit_1111_excluded_from_census :
    let sampleIds : List Nat := [954, 1111, 1927, 1928, 2627, 3352, 3490]
    (allInternalRefs.filter (fun r => r.id ∈ sampleIds)) = [] ∧
    (allParserExcludedRefs.filter (fun r => r.1 ∈ sampleIds)).map (fun r => (r.1, r.2.2.2.2.2)) =
      [(954, 4), (1111, 5), (1927, 4), (1928, 4), (2627, 4), (3352, 4), (3490, 4)] := by
  decide +kernel

/-- Opus `D-7` & `D-8` regressions:
    1. `Art. 40^3(8)` (`repealedOn = 2021-09-03`) and `Art. 123(1^1)` (`repealedOn = 2021-01-01`) carry exact
       manifest fallback repeal dates on BOTH `corpus13` and `CF.corpus`, and both are repealed by 2026. Only Art. 40^3(8) existed in June 2019.
       Law 153/2020 I.5 and IV first applied Art. 123(1^1) in August 2020.
    2. `Art. 133(15^3)` (*"începând cu data de 1 ianuarie 2021"*) uses open-ended `.fiscalYearsStartingFrom 2021`
       (NOT closed single-year `.cohortIncomeYear 2021`), so `2020` is `.outsideCohort` while `2021`, `2023`, and `2026`
       are active commencement queries using the exclusive bound 2 January. Law 296/2020 I.55 repealed Art. 86 on 1 January
       and I.56 amended Art. 87. The transition dates the repeal itself, not a live Art. 86 rule. -/
theorem repealedOn_manifest_fallback_and_art133_15_3_ge_2021 :
    let ctx2019 : EvalCtx :=
      { evalDay := ymd 2019 6 1, fiscalYear := mkCalendarFiscalYear 2019, incomeYear := 2019, knowledgeCut := ymd 2026 12 10 }
    let ctx2020 : EvalCtx :=
      { evalDay := ymd 2020 6 1, fiscalYear := mkCalendarFiscalYear 2020, incomeYear := 2020, knowledgeCut := ymd 2026 12 10 }
    let ctx2023 : EvalCtx :=
      { evalDay := ymd 2023 6 1, fiscalYear := mkCalendarFiscalYear 2023, incomeYear := 2023, knowledgeCut := ymd 2026 12 10 }
    ((corpus13.find (mkDesig 40 3)).bind (fun a => a.paras.find (mkDesig 8))).map (·.repealedOn) = some (some (ymd 2021 9 3)) ∧
    ((RoFiscal.Generated.CF.corpus.find (mkDesig 40 3)).bind (fun a => a.paras.find (mkDesig 8))).map (·.repealedOn) = some (some (ymd 2021 9 3)) ∧
    ((corpus13.find (mkDesig 123)).bind (fun a => a.paras.find (mkDesig 1 1))).map (·.repealedOn) = some (some (ymd 2021 1 1)) ∧
    ((RoFiscal.Generated.CF.corpus.find (mkDesig 123)).bind (fun a => a.paras.find (mkDesig 1 1))).map (·.repealedOn) = some (some (ymd 2021 1 1)) ∧
    lookupLiteral corpus13 ctx2019 (mkDesig 40 3) (mkDesig 8) = .ok ∧
    lookupLiteral corpus13 ctx2019 12300 101 = .brokenNotYetInForcePara 12300 101 ∧
    lookupLiteral corpus13 {ctx2020 with evalDay := ymd 2020 8 1} 12300 101 = .ok ∧
    lookupLiteral corpus13 ctxCurrentCal (mkDesig 40 3) (mkDesig 8) = .brokenRepealedPara (mkDesig 40 3) (mkDesig 8) ∧
    lookupLiteral corpus13 ctxCurrentCal (mkDesig 123) (mkDesig 1 1) = .brokenRepealedPara (mkDesig 123) (mkDesig 1 1) ∧
    (RoFiscal.Generated.CF.T05.internalRefs.filter (fun r => r.id == 920 || r.id == 924)).map
      (fun r => (r.id, evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctx2020 r,
                       evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctx2023 r,
                       evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal r)) =
      [ (920, .value .outsideCohort, .value (.okAnchoredHistorical (ymd 2021 1 2)), .value (.okAnchoredHistorical (ymd 2021 1 2))),
        (924, .value .outsideCohort, .value (.brokenRepealedAncestor 8600), .value (.brokenRepealedAncestor 8600)) ] := by
  decide +kernel

-- ============================================================================
-- 4. 2027-01-01 Sunset Census (IMCA Art. 18^1(17))
-- ============================================================================

/-- 2027-01-01 Sunset Census (aligned with `l1_triaged_refs.json`, `reports/2027_sunset_and_l1_census.md`,
    Opus `D-2`, and Carbon `C-BUG-03`):
    `Art. 18^1` (IMCA, `Art. 18^1(17)`) expires on `2026-12-31`. `Art. 46^1` and `Art. 46^2` apply until `2028-12-31`
    (`OUG 54/2026 Art. 10(1) pct. 1-2`):
    1. Exactly **4** (NOT 5) unanchored live paragraphs citing `Art. 18^1` (`Art. 20^1(4)` [201], `Art. 25(4)` [202],
       `Art. 40^2(4)` [203], `Art. 40^2(7^1)` [204]) break on `2027-01-01` with `.sunsetForFiscalYear (mkDesig 18 1)`.
    2. `S06` (`Art. 45(21)` [206]), the exemption from `Art. 18^1`, ends with that article and stays
       `.okAnchoredHistorical (ymd 2027 1 1)` (**NO BREAK**), alongside `Art. 45(21^1)` [207] & `Art. 45(21^2)` [208],
       while `Art. 45(20)` [205] (exhausted FY 2024 cohort) stays `.outsideCohort`.
    3. `Art. 40^2(4)` and `Art. 40^2(7^1)` keep their `Art. 45(23)` redirect target (`Art. 46^2(2),(7)`): the 4 redirected
       citations `[211, 212, 213, 214]` stay `.okViaRedirect 1 4602 ...` on `2027-01-01`.
    4. For modified FY `[2026-07-01, 2027-07-01)` (`ctxModifiedFiscalYear`), ZERO citations break. -/
theorem sunset_2027_compound_census :
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      sunset18_1_triagedRefs ctxCurrentCal ctxNextCal = [201, 202, 203, 204] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal sunset18_1_triagedRefs =
      [ (201, .value (.sunsetForFiscalYear (mkDesig 18 1))),
        (202, .value (.sunsetForFiscalYear (mkDesig 18 1))),
        (203, .value (.sunsetForFiscalYear (mkDesig 18 1))),
        (204, .value (.sunsetForFiscalYear (mkDesig 18 1))),
        (205, .value .outsideCohort),
        (206, .value (.okAnchoredHistorical (ymd 2027 1 1))),
        (207, .value (.okAnchoredHistorical (ymd 2027 1 1))),
        (208, .value (.okAnchoredHistorical (ymd 2027 1 1))) ] ∧
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      sunset40_2_redirectRefs ctxCurrentCal ctxNextCal = [] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxCurrentCal sunset40_2_redirectRefs =
      [ (211, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (212, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))),
        (213, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (214, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))) ] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal sunset40_2_redirectRefs =
      [ (211, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (212, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))),
        (213, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (214, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))) ] ∧
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      sunset18_1_triagedRefs ctxCurrentCal ctxModifiedFiscalYear = [] ∧
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      sunset40_2_redirectRefs ctxCurrentCal ctxModifiedFiscalYear = [] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxModifiedFiscalYear sunset40_2_redirectRefs =
      [ (211, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (212, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))),
        (213, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2))),
        (214, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7))) ] := by
  decide +kernel

/-- Full Titlul II (`T02`) 2027-01-01 sunset census (`BUG-1` closure):
    - `12` direct `Art. 18^1` occurrences (across the 4 unanchored live paragraphs), five of which are the reviewed
      continuations to `Art. 18^1(12)` in `Art. 40^2(4)` and `(7^1)`
    - `2` direct `Art. 46^1` occurrences (`Art. 25(4) lit. v)` `#146` & `Art. 45(22)` `#449`, Carbon `R-5`)
      plus the two reviewed Art. 46^2 continuations (#3495, #3496) in both sources. They resolve in 2027.
    - The ten Art. 40^2 citations of `Art. 18^3` redirect through `Art. 45(23)`: paragraph (2) to `Art. 46^2(2)` and
      paragraph (9) to `Art. 46^2(7)`. The Art. 45(23) self-reference is the eleventh redirect.
    - **Modified FY `[2026-07-01, 2027-07-01)` on `2027-03-01` (`ctxModifiedFiscalYear`, `BUG-1(c)`)**:
      `Art. 18^1` has a modified-FY extension (`.untilEnd 2026 2027`), `Art. 46^1` and `Art. 46^2` apply through 2028,
      so the structural sweep returns no break.
    - Meanwhile `Art. 45(21)` (`S06`, NO BREAK) stays `.okAnchoredHistorical (ymd 2027 1 1)` for `Art. 18^1`, alongside
      `Art. 45(21^1),(21^2)` (`7` total). Its references to `Art. 46^1` (#436) and `Art. 46^2` (#437) follow the periods of
      the two taxes (*"pe perioada aplicării acestor prevederi"*) and resolve. The `33` intra-article `Art. 18^1`
      references transition cleanly to `.outsideCohort` (ZERO false breaks in `breaksOn`). -/
theorem sunset_2027_T02_full_sweep :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal
      RoFiscal.Generated.CF.T02.internalRefs =
      { total := 429
        ok := 363
        okViaRedirect := 11
        okAnchored2018 := 2
        okAnchored2027 := 7
        outsideCohort := 34
        brokenRepealedAncestor := 0
        brokenRepealedPara := 0
        sunset18_1 := 12
        sunset46_1 := 0
        sunset46_2 := 0
        other := 0 } ∧
    (breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      RoFiscal.Generated.CF.T02.internalRefs ctxCurrentCal ctxNextCal).length = 12 ∧
    -- BUG-1(b): the ten Art. 40^2 -> Art. 18^3 refs resolve in 2027 through Art. 45(23), each to its own paragraph
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal
      (RoFiscal.Generated.CF.T02.internalRefs.filter (fun r => r.src.art == mkDesig 40 2 && r.dst.art == mkDesig 18 3)) =
        [253, 259, 261, 263, 265].map (fun id => (id, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 2)))) ++
        [3498, 3500, 3502, 3504, 3506].map (fun id => (id, .value (.okViaRedirect 1 (mkDesig 46 2) (mkDesig 7)))) ∧
    -- BUG-1(c): modified FY 2026-2027 on 2027-03-01 breaks on no reference
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      RoFiscal.Generated.CF.T02.internalRefs ctxCurrentCal ctxModifiedFiscalYear = [] := by
  decide +kernel

/-- Titlul II^1 (`T03`, containing `Art. 46^1` and `Art. 46^2`) on 2027-01-01:
    all 45 intra-article `Art. 46^1` (`.untilEnd 2028 2028`) and `Art. 46^2` (`.startingFromUntilEnd 2025 2028 2029`) references
    still apply and resolve, and `breaksOn` reports `[]` (`C-BUG-03`, `R-5`). -/
theorem sunset_2027_T03_clean :
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal
      RoFiscal.Generated.CF.T03.internalRefs = { total := 45, ok := 45 } ∧
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      RoFiscal.Generated.CF.T03.internalRefs ctxCurrentCal ctxNextCal = [] := by
  decide +kernel

/-- Carbon `R-5` closure theorem: `T03.a_4601` (`Art. 46^1` bank turnover tax) carries `.untilEnd 2028 2028`
    per `Art. 46^1(1) lit. a)-c)` ending `31 decembrie 2028 inclusiv` (`OUG 54/2026 Art. 10(1) pct. 1`), so `lookupLiteral` resolves `.ok` in
    FY 2026, FY 2027 and FY 2028 and `.sunsetForFiscalYear 4601` in FY 2029. -/
theorem bankTurnoverTax_lookup_matches_applicability_window :
    (corpus13.find (mkDesig 46 1)).map (·.app) = some (.untilEnd 2028 2028) ∧
    lookupLiteral corpus13 ctxCurrentCal 4601 100 = .ok ∧
    lookupLiteral corpus13 ctxNextCal 4601 100 = .ok ∧
    lookupLiteral corpus13 ctxFutureCal 4601 100 = .ok ∧
    lookupLiteral corpus13 { ctxFutureCal with evalDay := ymd 2029 1 1, fiscalYear := mkCalendarFiscalYear 2029 } 4601 100 =
      .sunsetForFiscalYear 4601 := by
  decide +kernel

/-- `Art. 45(21)` exempts the taxpayers of `Art. 46^1` and `Art. 46^2` "pe perioada aplicării acestor prevederi": its
    references #436 and #437 resolve in 2028, are retired with their tax in the calendar year 2029, and the ICAS one
    still resolves in a modified fiscal year that ends in 2029. The ICAS one starts with fiscal year 2025 (`OG 3/2025
    Art. III(2)`): on 1 March 2025 it resolves in the calendar year 2025 and not in the modified year that began in
    2024, where the article itself does not apply either. -/
theorem art45_21_references_follow_the_sector_taxes :
    let refs := RoFiscal.Generated.CF.T02.internalRefs.filter (fun r => r.id == 436 || r.id == 437)
    let modifiedYearEnding2029 :=
      { ctxAfterConstructionTaxRepeal with fiscalYear := mkModifiedFiscalYear 2028 7 1 2029 7 1, incomeYear := 2028 }
    let icasRef := refs.filter (fun r => r.id == 437)
    let march2025 := { ctxNextCal with evalDay := ymd 2025 3 1, fiscalYear := mkCalendarFiscalYear 2025, incomeYear := 2025 }
    let modifiedYearFrom2024 := { march2025 with fiscalYear := mkModifiedFiscalYear 2024 7 1 2025 7 1, incomeYear := 2024 }
    refs.map (fun r => (r.id, r.src.para, r.dst.art)) = [(436, 2100, 4601), (437, 2100, 4602)] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 march2025 icasRef = [(437, .value .ok)] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 modifiedYearFrom2024 icasRef =
      [(437, .value .outsideCohort)] ∧
    lookupLiteral corpus13 march2025 4602 100 = .ok ∧
    lookupLiteral corpus13 modifiedYearFrom2024 4602 100 = .sunsetForFiscalYear 4602 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus modifiedYearFrom2024 4602 100 = .sunsetForFiscalYear 4602 ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFutureCal refs =
      [(436, .value .ok), (437, .value .ok)] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxAfterConstructionTaxRepeal refs =
      [(436, .value .outsideCohort), (437, .value .outsideCohort)] ∧
    census corpus13 censusSavingClauses unreviewedTransitionalRepeals13 modifiedYearEnding2029 refs =
      [(436, .value .outsideCohort), (437, .value .ok)] := by
  decide +kernel

/-- Titlul X stops with the calendar year 2029 and with a modified fiscal year that starts in 2029 (`OUG 89/2025
    Art. I pct. 52`, as changed by `OUG 54/2026 Art. 11`). Both trees and all 19 references of the title say so, and
    a modified year that starts in 2028 stays covered on a day of 2029. -/
theorem constructionTax_lookup_stops_with_years_that_start_after_the_repeal :
    let refs := RoFiscal.Generated.CF.T11.internalRefs
    let withFiscalYear := fun fy => { ctxAfterConstructionTaxRepeal with fiscalYear := fy }
    let startedIn2028 := withFiscalYear (mkModifiedFiscalYear 2028 7 1 2029 7 1)
    let startsIn2029 := withFiscalYear (mkModifiedFiscalYear 2029 7 1 2030 7 1)
    (∀ art ∈ [49600, 49700, 49800, 49900],
      lookupLiteral corpus13 ctxFutureCal art 0 = .ok ∧
      lookupLiteral corpus13 ctxAfterConstructionTaxRepeal art 0 = .sunsetForFiscalYear art ∧
      lookupLiteral RoFiscal.Generated.CF.corpus ctxFutureCal art 0 = .ok ∧
      lookupLiteral RoFiscal.Generated.CF.corpus ctxAfterConstructionTaxRepeal art 0 = .sunsetForFiscalYear art) ∧
    lookupLiteral corpus13 startedIn2028 49800 100 = .ok ∧
    lookupLiteral corpus13 startsIn2029 49800 100 = .sunsetForFiscalYear 49800 ∧
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFutureCal refs = { total := 19, ok := 19 } ∧
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 startedIn2028 refs = { total := 19, ok := 19 } ∧
    summarizeRefs corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxAfterConstructionTaxRepeal refs =
      { total := 19, outsideCohort := 19 } := by
  decide +kernel

/-- `Art. 220^8(4)` is repealed on 1 January 2028 (`OUG 54/2026 Art. 10(1) pct. 6` and `Art. 69(3)`): both trees resolve
    it on 31 December 2027 and refuse it the day after, with and without the version pins. The trees carry no knowledge
    day for a repeal, so the answer is the same for a `knowledgeCut` before 19 December 2026, when the ordinance was
    published. -/
theorem pensioner_health_transition_paragraph_is_repealed_on_its_scheduled_day :
    let lastDay := { ctxNextCal with evalDay := ymd 2027 12 31 }
    lookupLiteral corpus13 lastDay 22008 400 = .ok ∧
    lookupLiteral corpus13 ctxFutureCal 22008 400 = .brokenRepealedPara 22008 400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus lastDay 22008 400 = .ok ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxFutureCal 22008 400 = .brokenRepealedPara 22008 400 ∧
    lookupLiteralWithPins corpus13 versionPins ctxFutureCal 22008 400 (ymd 2028 1 1) (ymd 2026 12 19) =
      .brokenRepealedPara 22008 400 := by
  decide +kernel

-- ============================================================================
-- 5. Certified Portalul Legislativ Consolidation Defects
-- ============================================================================

/-- Certifies BOTH Portalul Legislativ DOM consolidation defects against `corpus13` and `manifest.jsonl`:
    1. `Art. 168(9^3)` mislabelled as `(9^2)` at `id_litA100002106` (reconstructed `mkDesig 9 3`, adjacent to canonical
       `(9^2)` at `id_litA100002105` in `corpus13`, identical `textSha`, embedded repeal note `id_parA13864717`).
    2. `Art. 342(1^3)` contiguous active sibling duplicate at `id_litA38066496` (suppressed duplicate of canonical active
       `(1^3)` at `id_litA11447093` in `corpus13`, identical `textSha`, embedded note `id_parA26143850`).
    3. Reconciles `3,015` distinct `(article, paragraph)` keys (`2,831` operative + `183` repealed + `1` eliminated)
       + `2` defect DOM nodes (`1` operative + `1` repealed) = `3,017` manifest DOM nodes (`2,832` operative + `184`
       repealed + `1` eliminated, `BUG-10` fix). -/
theorem portal_defects_certified :
    portalDefects.length = 2 ∧
    allParagraphs.length + portalDefectDomParas.length = 3017 ∧
    legalParagraphs.length = 3016 ∧
    lookupLiteral corpus13 ctxCurrentCal 16800 903 = .brokenRepealedPara 16800 903 ∧
    (match portalDefects with
     | [d168, d342] =>
         let canon168 := (corpus13.find (mkDesig 168)).bind (fun a => a.paras.find (mkDesig 9 2))
         let corrected168 := (corpus13.find 16800).bind (fun a => a.paras.find 903)
         let canon342 := (corpus13.find (mkDesig 342)).bind (fun a => a.paras.find (mkDesig 1 3))
         decide (d168.art = mkDesig 168) &&
         decide (d168.displayedPara = mkDesig 9 2) &&
         decide (d168.kind = .mislabelledParagraph (mkDesig 9 3)) &&
         decide (d168.canonicalDomId = 100002105) &&
         decide (d168.defectiveDomId = 100002106) &&
         decide (d168.embeddedNoteDomId = 13864717) &&
         decide (d168.byteStart = 3297819) &&
         decide (d168.byteEnd = 3298629) &&
         decide (d168.bothRepealed = true) &&
         (canon168.map (fun p => p.domId == d168.canonicalDomId && p.textSha == d168.textSha && p.repealed) == some true) &&
         decide (d342.art = mkDesig 342) &&
         decide (d342.displayedPara = mkDesig 1 3) &&
         decide (d342.kind = .duplicateActiveSibling true) &&
         decide (d342.canonicalDomId = 11447093) &&
         decide (d342.defectiveDomId = 38066496) &&
         decide (d342.embeddedNoteDomId = 26143850) &&
         decide (d342.byteStart = 5590918) &&
         decide (d342.byteEnd = 5592033) &&
         decide (d342.bothRepealed = false) &&
         (corrected168.map (fun p => p.domId == d168.defectiveDomId && p.textSha == d168.textSha && p.repealed) == some true) &&
         (canon342.map (fun p => p.domId == d342.canonicalDomId && p.textSha == d342.textSha && !p.repealed) == some true)
     | _ => false) = true := by
  decide +kernel

-- ============================================================================
-- 6. Eliminated Paragraph Status Closure (`Art. 45(24)`, never operative on any day)
-- ============================================================================

/-- Certifies `Art. 45(24)` (`id_litA1000508401`) across BOTH `corpus13` (`CF/T02.lean`) and `CF.corpus` (`CF.lean`):
    - `Legea nr. 239/2025` Art. XII pct. 2 (MO nr. 1160 / `2025-12-15`) inserted `Art. 45(24)`, and
      Art. XIII alin. (1) lit. a) expressly scheduled its entry into force for `2026-01-01` (NOT `2025-12-18`).
    - `OUG nr. 89/2025` Art. VI pct. 1 (MO nr. 1203 / `2025-12-24`) repealed `Legea nr. 239/2025` Art. XII pct. 2,
      and Art. VIII alin. (1) made Art. VI effective on `2026-01-01` — coinciding with `Legea nr. 239/2025`'s
      scheduled commencement so `Art. 45(24)` was NEVER operative on any calendar day.
    - Before `2026-01-01` (`2025-12-01`, `2025-12-17`, `2025-12-18`, `2025-12-20`, `2025-12-23`, `2025-12-24`,
      `2025-12-31`): `lookupLiteral` returns `.brokenNotYetInForcePara 4500 2400` (NOT `.ok`) on BOTH trees.
    - On and after `2026-01-01` (`2026-01-01`, `2026-12-10`): `lookupLiteral` returns `.brokenEliminatedPara 4500 2400`
      (NOT `.ok`) on BOTH trees.
    - `citeFresh` rejects the eliminated paragraph even when its `normalize_v1` SHA-256 digest matches verbatim. -/
theorem art45_24_eliminated_in_corpus13_and_cf :
    -- 1. All pre-2026-01-01 dates (`2025-12-01`, `12-17`, `12-18`, `12-20`, `12-23`, `12-24`, `12-31`):
    --    `.brokenNotYetInForcePara 4500 2400` (`≠ .ok`) on BOTH `corpus13` and `CF.corpus`
    lookupLiteral corpus13 ctxPriorDec01 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral corpus13 ctxPriorDec01 4500 2400 ≠ .ok ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxPriorDec01 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxPriorDec01 4500 2400 ≠ .ok ∧
    lookupLiteral corpus13 { ctxPriorDec01 with evalDay := ymd 2025 12 17 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus { ctxPriorDec01 with evalDay := ymd 2025 12 17 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral corpus13 { ctxPriorDec20 with evalDay := ymd 2025 12 18 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus { ctxPriorDec20 with evalDay := ymd 2025 12 18 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral corpus13 ctxPriorDec20 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral corpus13 ctxPriorDec20 4500 2400 ≠ .ok ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxPriorDec20 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxPriorDec20 4500 2400 ≠ .ok ∧
    lookupLiteral corpus13 { ctxPriorDec20 with evalDay := ymd 2025 12 23 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus { ctxPriorDec20 with evalDay := ymd 2025 12 23 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral corpus13 { ctxPriorDec20 with evalDay := ymd 2025 12 24 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus { ctxPriorDec20 with evalDay := ymd 2025 12 24 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral corpus13 { ctxPriorDec20 with evalDay := ymd 2025 12 31 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus { ctxPriorDec20 with evalDay := ymd 2025 12 31 } 4500 2400 = .brokenNotYetInForcePara 4500 2400 ∧
    -- 2. On and after `2026-01-01` (`2026-01-01`, `2026-12-10`): `.brokenEliminatedPara 4500 2400` (`≠ .ok`)
    lookupLiteral corpus13 ctxCurrentJan01 4500 2400 = .brokenEliminatedPara 4500 2400 ∧
    lookupLiteral corpus13 ctxCurrentJan01 4500 2400 ≠ .ok ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxCurrentJan01 4500 2400 = .brokenEliminatedPara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxCurrentJan01 4500 2400 ≠ .ok ∧
    lookupLiteral corpus13 ctxCurrentCal 4500 2400 = .brokenEliminatedPara 4500 2400 ∧
    lookupLiteral corpus13 ctxCurrentCal 4500 2400 ≠ .ok ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxCurrentCal 4500 2400 = .brokenEliminatedPara 4500 2400 ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctxCurrentCal 4500 2400 ≠ .ok ∧
    -- 3. Pinned corpus record metadata on both trees (`validFrom = eliminatedOn = 2026-01-01`)
    ((corpus13.find 4500).bind (fun a => a.paras.find 2400)).map
      (fun p => (p.domId, p.repealed, p.eliminated, p.eliminatedOn, p.validFrom)) =
      some (1000508401, false, true, some (ymd 2026 1 1), some (ymd 2026 1 1)) ∧
    ((RoFiscal.Generated.CF.corpus.find 4500).bind (fun a => a.paras.find 2400)).map
      (fun p => (p.domId, p.repealed, p.eliminated, p.eliminatedOn, p.validFrom)) =
      some (1000508401, false, true, some (ymd 2026 1 1), some (ymd 2026 1 1)) ∧
    -- 4. Legislative CI rejects eliminated paragraph even with verbatim digest
    citeFresh corpus13
      { art := 4500, para := 2400
        textSha := 109999515801807540152169275264329763285508798423894932038944345666731196259660 } = false ∧
    citeFresh RoFiscal.Generated.CF.corpus
      { art := 4500, para := 2400
        textSha := 109999515801807540152169275264329763285508798423894932038944345666731196259660 } = false := by
  repeat' (first | (constructor; decide +kernel) | decide +kernel)

private theorem lookupLiteral_never_operative_of_coincident_elim
    (t : ATree) (art para : Desig) (d0 : Day)
    (hParaPos : (para == 0) = false)
    (hMeta :
      ((t.find art).bind fun a =>
        if !a.repealed && a.app == .always && a.numberedParas then
          (a.paras.find para).map fun p => (p.eliminated, p.eliminatedOn, p.validFrom)
        else none) = some (true, some d0, some d0))
    (ctx : EvalCtx) :
    lookupLiteral t ctx art para ≠ .ok := by
  unfold lookupLiteral
  split
  · intro h; cases h
  · cases hArt : t.find art with
    | none => simp [hArt] at hMeta
    | some a =>
      simp only [hArt, Option.bind_some] at hMeta
      cases hCond : (!a.repealed && a.app == .always && a.numberedParas) with
      | false => simp [hCond] at hMeta
      | true =>
        simp only [hCond, ↓reduceIte] at hMeta
        have hNotRep : a.repealed = false := by
          cases h : a.repealed <;> simp [h] at hCond ⊢
        have hApp : a.app = .always := by
          have h1 : (a.app == .always) = true := by
            cases h : (a.app == .always) <;> simp [h] at hCond ⊢
          exact eq_of_beq h1
        have hNum : a.numberedParas = true := by
          cases h : a.numberedParas <;> simp [h] at hCond ⊢
        cases hPara : a.paras.find para with
        | none => simp [hPara] at hMeta
        | some p =>
          simp only [hPara, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMeta
          rcases hMeta with ⟨hElim, hElimOn, hValidFrom⟩
          simp only [isRepealedOn, hNotRep, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            hApp, Applicability.matches, Bool.not_true, hParaPos, hNum, hPara,
            isParaNotYetInForceOn, isParaEliminatedOn, hValidFrom, hElim, hElimOn]
          by_cases hlt : ctx.evalDay < d0
          · simp [hlt]
          · have hle : d0 ≤ ctx.evalDay := Int.not_lt.mp hlt
            by_cases hpr : isParaRepealedOn p ctx.evalDay = true
            · simp [hlt, hpr]
            · simp [hlt, hpr, hle]

/-- Universal theorem: `Art. 45(24)` (`id_litA1000508401`) is NEVER operative on ANY day `ctx.evalDay`
    or under ANY evaluation context `ctx : EvalCtx` (calendar or modified FY, any knowledge cut) on
    BOTH `corpus13` and `CF.corpus`, because `Legea nr. 239/2025 Art. XIII(1)(a)` scheduled entry into
    force for `2026-01-01` and `OUG nr. 89/2025 Art. VI pct. 1` + `Art. VIII(1)` repealed it effective
    the exact same day `2026-01-01`. -/
theorem art45_24_never_operative_on_any_day (ctx : EvalCtx) :
    lookupLiteral corpus13 ctx 4500 2400 ≠ .ok ∧
    lookupLiteral RoFiscal.Generated.CF.corpus ctx 4500 2400 ≠ .ok := by
  have h13 :
      ((corpus13.find 4500).bind fun a =>
        if !a.repealed && a.app == .always && a.numberedParas then
          (a.paras.find 2400).map fun p => (p.eliminated, p.eliminatedOn, p.validFrom)
        else none) = some (true, some (ymd 2026 1 1), some (ymd 2026 1 1)) := by
    decide +kernel
  have hcf :
      ((RoFiscal.Generated.CF.corpus.find 4500).bind fun a =>
        if !a.repealed && a.app == .always && a.numberedParas then
          (a.paras.find 2400).map fun p => (p.eliminated, p.eliminatedOn, p.validFrom)
        else none) = some (true, some (ymd 2026 1 1), some (ymd 2026 1 1)) := by
    decide +kernel
  exact ⟨
    lookupLiteral_never_operative_of_coincident_elim corpus13 4500 2400 (ymd 2026 1 1) (by decide) h13 ctx,
    lookupLiteral_never_operative_of_coincident_elim RoFiscal.Generated.CF.corpus 4500 2400 (ymd 2026 1 1) (by decide) hcf ctx
  ⟩

-- ============================================================================
-- 7. OUG 52/2026 changes dated texts and postpones the Art. 460 repeal.
-- ============================================================================

/-- Art. I points 1 and 3, effective on publication under Art. XV(1).
    The inserted Art. 456(3^1) reuses the number of an earlier repealed paragraph. -/
theorem oug52_publication_versions :
    let day := ymd 2026 12 11
    let ctx := { ctxCurrentCal with evalDay := day, knowledgeCut := day }
    let reintroduced := versionDigest 45600 301 day
    versionDigest 33100 600 day = some 0x50f96e2e122e0fbd4e0b62450954b7eb1eeca50ee043e90ab11d3570ebc6f6d3 ∧
    reintroduced = some 0x8b9336421bf58fb6a9aa9c1519f74882da411b2fcbe5901d3aad322e21878e86 ∧
    lookupLiteralVersioned corpus13 ctxCurrentCal 45600 301 day reintroduced = .brokenRepealedPara 45600 301 ∧
    lookupLiteralVersioned corpus13 ctx 45600 301 day none = .brokenRepealedPara 45600 301 ∧
    lookupLiteralVersioned corpus13 ctx 45600 301 day reintroduced = .ok := by
  decide +kernel

/-- OUG 52/2026 Art. I.6 replaces (10) on publication. Art. III, effective 1 January 2027
    per XV(2), repeals L239/2025 XII.33 and defers XII.32 to 1 January 2028.
    Both (8) and the amended (10) retain a reference to (1). #3342 originates inside (4).
    The occurrence list is the 10 December structural snapshot. -/
theorem art460_scheduled_2028_repeal_forward_break :
    let ref460_8_to_1 := RoFiscal.Generated.CF.T10.internalRefs.filter (fun r => r.id == 3347)
    let ref460_10_to_1 := RoFiscal.Generated.CF.T10.internalRefs.filter (fun r => r.id == 3349)
    lookupLiteral corpus13 ctxNextCal 46000 100 = .ok ∧
    lookupLiteral corpus13 ctxNextCal 46000 400 = .ok ∧
    lookupLiteral corpus13 ctxFutureCal 46000 100 = .brokenRepealedPara 46000 100 ∧
    lookupLiteral corpus13 ctxFutureCal 46000 400 = .brokenRepealedPara 46000 400 ∧
    versionDigest 46000 1000 (ymd 2026 12 11) = some 0xebadef951cf8173e2b414298449f545157a19c4801816244bdce92069969b0a9 ∧
    versionDigest 46000 1000 (ymd 2027 1 1) = none ∧
    ref460_8_to_1.map (evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal) =
      [.value .ok] ∧
    ref460_8_to_1.map (evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFutureCal) =
      [.value (.brokenRepealedPara 46000 100)] ∧
    ref460_10_to_1.map (evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxNextCal) =
      [.value .ok] ∧
    ref460_10_to_1.map (evalVerdict corpus13 censusSavingClauses unreviewedTransitionalRepeals13 ctxFutureCal) =
      [.value (.brokenRepealedPara 46000 100)] ∧
    breaksOn corpus13 censusSavingClauses unreviewedTransitionalRepeals13
      RoFiscal.Generated.CF.T10.internalRefs ctxNextCal ctxFutureCal = [3342, 3347, 3349] := by
  decide +kernel

end RoFiscal.Resolve.Census13
