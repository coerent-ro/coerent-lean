-- ABOUTME: Level 1 structural cross-reference resolver supporting temporal anchors, saving clauses, and knowledge cuts.
-- ABOUTME: Zero hardcoded article IDs; enforces enactment bounds, paragraph repeal dates, strict redirects, and conflict checks.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model

namespace RoFiscal.Resolve

open RoFiscal.Core
open RoFiscal.Corpus

/-- Entry-into-force date of Legea nr. 227/2015 (1 January 2016). -/
def enactmentDay : Day := ymd 2016 1 1

/-- Legal resolution outcome of a statutory cross-reference occurrence. -/
inductive ResolveStatus where
  | ok
  | okAnchoredHistorical (asOfExcl : Day)
  | okViaRedirect (clauseId : Nat) (resolvedArt : Desig) (resolvedPara : Desig)
  | okPreservedHistorical (clauseId : Nat) (asOfDay : Day)
  | outsideCohort
  | sunsetForFiscalYear (art : Desig)
  | brokenRepealedAncestor (art : Desig)
  | brokenRepealedPara (art : Desig) (para : Desig)
  | brokenEliminatedPara (art : Desig) (para : Desig)
  | brokenNotYetInForcePara (art : Desig) (para : Desig)
  | brokenMissingArt (art : Desig)
  | brokenMissingPara (art : Desig) (para : Desig)
  | unverifiableHistorical (art : Desig) (para : Desig)
  | needsTransitionalCheck (art : Desig)
deriving DecidableEq, Repr

/-- Evaluation context carrying all 4 time axes (evalDay, fiscalYear, incomeYear, knowledgeCut). -/
structure EvalCtx where
  evalDay : Day
  fiscalYear : FiscalYear
  incomeYear : Nat
  knowledgeCut : Day
deriving DecidableEq, Repr

/-- Check whether an article is repealed on a given `day`. -/
def isRepealedOn (a : ArtRec) (d : Day) : Bool :=
  if !a.repealed then false
  else match a.repealedOn with
    | none => true
    | some rd => decide (rd ≤ d)

/-- A scheduled repeal can postdate the snapshot. Use the snapshot flag only when no date is known. -/
def isParaRepealedOn (p : ParaRec) (d : Day) : Bool :=
  match p.repealedOn with
  | none => p.repealed
  | some rd => decide (rd ≤ d)

/-- Check whether a paragraph is eliminated on a given `day`
    (e.g. Art. 45(24): effective 2026-01-01 per OUG nr. 89/2025 Art. VIII(1), published 2025-12-24). -/
def isParaEliminatedOn (p : ParaRec) (d : Day) : Bool :=
  if !p.eliminated then false
  else match p.eliminatedOn with
    | none => true
    | some ed => decide (ed ≤ d)

/-- Check whether a paragraph is not yet in force on a given `day`
    (e.g. Art. 45(24): scheduled entry into force 2026-01-01 per Legea nr. 239/2025 Art. XIII(1)(a)). -/
def isParaNotYetInForceOn (p : ParaRec) (d : Day) : Bool :=
  match p.validFrom with
  | some vf => decide (d < vf)
  | none => false

/-- Check whether a saving clause matches `r` (including strict paragraph-map membership for redirects!). -/
def clauseMatches (c : SavingClause) (ctx : EvalCtx) (r : RefOcc) : Bool :=
  decide (c.knownFrom ≤ ctx.knowledgeCut) &&
  (c.scopeSrcArt == 0 || c.scopeSrcArt == r.src.art) &&
  c.fromTargetArt == r.dst.art &&
  c.app.matches ctx.fiscalYear ctx.incomeYear &&
  match c.action with
  | .redirect _ pmap =>
      if r.dst.para == 0 then true
      else pmap.any (fun kv => kv.1 == r.dst.para)
  | .preserveHistorical _ => true

/-- Find ALL matching saving/deeming clauses visible at `ctx.knowledgeCut` (detects conflicts!). -/
def findSavingClauses (clauses : List SavingClause) (ctx : EvalCtx) (r : RefOcc) :
    List SavingClause :=
  clauses.filter (fun c => clauseMatches c ctx r)

/-- Lookup a literal target (article + optional paragraph) on `ctx.evalDay` within `ctx.fiscalYear`.
    Never returns evidence-free `.ok` when a paragraph is requested on a repealed/unnumbered historical article! -/
def lookupLiteral (t : ATree) (ctx : EvalCtx) (art para : Desig) : ResolveStatus :=
  if ctx.evalDay < enactmentDay then .unverifiableHistorical art para
  else match t.find art with
  | none => .brokenMissingArt art
  | some a =>
      if isRepealedOn a ctx.evalDay then .brokenRepealedAncestor art
      else if !a.app.matches ctx.fiscalYear ctx.incomeYear then .sunsetForFiscalYear art
      else if para == 0 then .ok
      else if !a.numberedParas then .unverifiableHistorical art para
      else match a.paras.find para with
        | none => .brokenMissingPara art para
        | some p =>
            if isParaNotYetInForceOn p ctx.evalDay then .brokenNotYetInForcePara art para
            else if isParaRepealedOn p ctx.evalDay then .brokenRepealedPara art para
            else if isParaEliminatedOn p ctx.evalDay then .brokenEliminatedPara art para
            else .ok

/-- A dated lookup may use an independently pinned consolidation for earlier text or
    scheduled insertions absent from the source tree. Never infer historical existence
    or absence solely from a later snapshot. For targets absent from the snapshot tree
    (`brokenMissingArt` / `brokenMissingPara`), a pinned digest is accepted only when
    `currentFrom ≤ ctx.evalDay` AND `knownFrom ≤ ctx.knowledgeCut`. A paragraph number
    can be reused after repeal only with evidence of a strictly later effective version. -/
def lookupLiteralVersioned (t : ATree) (ctx : EvalCtx) (art para : Desig)
    (currentFrom : Day) (versionSha : Option Nat)
    (knownFrom : Day := currentFrom) : ResolveStatus :=
  match lookupLiteral t ctx art para with
  | .ok =>
      if ctx.evalDay < currentFrom then
        if versionSha.isSome && decide (ctx.evalDay ≤ ctx.knowledgeCut) then .ok
        else .unverifiableHistorical art para
      else .ok
  | .brokenMissingArt a =>
      if versionSha.isSome && decide (currentFrom ≤ ctx.evalDay) && decide (knownFrom ≤ ctx.knowledgeCut) then .ok
      else .brokenMissingArt a
  | .brokenMissingPara a p =>
      if versionSha.isSome && decide (currentFrom ≤ ctx.evalDay) && decide (knownFrom ≤ ctx.knowledgeCut) then .ok
      else .brokenMissingPara a p
  | .brokenRepealedPara _ _ =>
      let prior := (t.find art).bind (fun a => a.paras.find para)
      match prior, versionSha with
      | some p, some digest =>
          if p.repealed && p.textSha != digest && p.repealedOn.any (· < currentFrom) &&
             currentFrom ≤ ctx.evalDay && knownFrom ≤ ctx.knowledgeCut then .ok
          else .brokenRepealedPara art para
      | _, _ => .brokenRepealedPara art para
  | other => other

/-- Pin-verified versioned lookup: resolves `(art, para, currentFrom)` against an explicit
    table of reviewed version digests so unpinned targets (e.g. non-existent Art. 999(1))
    cannot succeed even when `currentFrom ≤ ctx.evalDay` and `knownFrom ≤ ctx.knowledgeCut`. -/
def lookupLiteralWithPins (t : ATree) (pins : List (Desig × Desig × Day × Nat))
    (ctx : EvalCtx) (art para : Desig) (currentFrom : Day)
    (knownFrom : Day := currentFrom) : ResolveStatus :=
  let pinned := (pins.find? (fun p => p.1 == art && p.2.1 == para && p.2.2.1 == currentFrom)).map (·.2.2.2)
  lookupLiteralVersioned t ctx art para currentFrom pinned knownFrom

/-- Resolve a cross-reference returning a `Verdict ResolveStatus` (surfaces `priorScopeOg3` questions and clause conflicts!). -/
def evalVerdict (t : ATree) (clauses : List SavingClause) (unreviewedRepeals : List Desig)
    (ctx : EvalCtx) (r : RefOcc) : Verdict ResolveStatus :=
  if !r.srcApp.matches ctx.fiscalYear ctx.incomeYear then .value .outsideCohort
  else match r.anchor with
  | .asInForceUntil stopExcl =>
      -- Reject pre-enactment anchors (e.g. before 2016-01-01) as unverifiable rather than falsely `.ok`!
      if stopExcl ≤ enactmentDay then .value (.unverifiableHistorical r.dst.art r.dst.para)
      else match t.find r.dst.art with
      | none => .value (.brokenMissingArt r.dst.art)
      | some a =>
          if !isRepealedOn a (stopExcl - 1) then
            if r.dst.para == 0 then .value (.okAnchoredHistorical stopExcl)
            else if !a.numberedParas then .value (.unverifiableHistorical r.dst.art r.dst.para)
            else match a.paras.find r.dst.para with
              | some p =>
                  if isParaNotYetInForceOn p (stopExcl - 1) || isParaRepealedOn p (stopExcl - 1) || isParaEliminatedOn p (stopExcl - 1) then
                    .value (.unverifiableHistorical r.dst.art r.dst.para)
                  else .value (.okAnchoredHistorical stopExcl)
              | none => .value (.unverifiableHistorical r.dst.art r.dst.para)
          else .value (.brokenRepealedAncestor r.dst.art)
  | .live =>
      let literal := lookupLiteral t ctx r.dst.art r.dst.para
      match findSavingClauses clauses ctx r with
      | c1 :: c2 :: _ => .blocked (.conflict c1.id c2.id)
      | [c] =>
          let applyClause : ResolveStatus :=
            match c.action with
            | .redirect toArt pmap =>
                let mappedPara :=
                  if r.dst.para == 0 then 0
                  else match pmap.find? (fun kv => kv.1 == r.dst.para) with
                    | some (_, dstP) => dstP
                    | none => 0
                match lookupLiteral t ctx toArt mappedPara with
                | .ok => .okViaRedirect c.id toArt mappedPara
                | other => other
            | .preserveHistorical asOfDay =>
                if asOfDay < enactmentDay then .unverifiableHistorical r.dst.art r.dst.para
                else match t.find r.dst.art with
                | none => .brokenMissingArt r.dst.art
                | some a =>
                    if isRepealedOn a asOfDay then .brokenRepealedAncestor r.dst.art
                    else if r.dst.para == 0 then .okPreservedHistorical c.id asOfDay
                    else if !a.numberedParas then .unverifiableHistorical r.dst.art r.dst.para
                    else match a.paras.find r.dst.para with
                      | some p =>
                          if isParaNotYetInForceOn p asOfDay then .brokenNotYetInForcePara r.dst.art r.dst.para
                          else if isParaRepealedOn p asOfDay then .brokenRepealedPara r.dst.art r.dst.para
                          else if isParaEliminatedOn p asOfDay then .brokenEliminatedPara r.dst.art r.dst.para
                          else .okPreservedHistorical c.id asOfDay
                      | none => .unverifiableHistorical r.dst.art r.dst.para
          if c.requiresPriorScope then
            Verdict.ask .priorScopeOg3 (.value applyClause) (.value literal)
          else
            .value applyClause
      | [] =>
          -- Data-driven transitional guard: fires ONLY when target IS repealed on `ctx.evalDay`
          -- AND the repealed article is registered in `unreviewedRepeals` for a modified FY!
          match literal with
          | .brokenRepealedAncestor art =>
              if ctx.fiscalYear.isModified && unreviewedRepeals.contains art then
                .value (.needsTransitionalCheck art)
              else .value (.brokenRepealedAncestor art)
          | other => .value other

/-- Convenience wrapper for unconditional resolution when callers expect `.value out`. -/
def resolve (t : ATree) (clauses : List SavingClause) (unreviewedRepeals : List Desig)
    (ctx : EvalCtx) (r : RefOcc) : ResolveStatus :=
  match evalVerdict t clauses unreviewedRepeals ctx r with
  | .value o => o
  | _ => .needsTransitionalCheck r.dst.art

/-- Whether an outcome represents an actively live-resolving reference (direct `.ok` or redirected `.okViaRedirect`). -/
def ResolveStatus.isLiveOk : ResolveStatus → Bool
  | .ok => true
  | .okViaRedirect _ _ _ => true
  | _ => false

/-- Whether an outcome in a future evaluation context is non-breaking
    (still live/redirected, preserved/anchored historically, or cleanly retired via `.outsideCohort`). -/
def ResolveStatus.isNonBreakingFuture : ResolveStatus → Bool
  | .ok => true
  | .okViaRedirect _ _ _ => true
  | .okAnchoredHistorical _ => true
  | .okPreservedHistorical _ _ => true
  | .outsideCohort => true
  | _ => false

/-- Prospective forward lint: unanchored references that resolve live (`.ok` or `.okViaRedirect`) in `ctxNow`
    and transition to a genuinely broken/sunset outcome in `ctxFuture` (excluding clean `.outsideCohort` retirements). -/
def breaksOn (t : ATree) (clauses : List SavingClause) (unreviewedRepeals : List Desig)
    (refs : List RefOcc) (ctxNow ctxFuture : EvalCtx) : List Nat :=
  refs.filterMap fun r =>
    if r.anchor == .live then
      match evalVerdict t clauses unreviewedRepeals ctxNow r,
            evalVerdict t clauses unreviewedRepeals ctxFuture r with
      | .value oNow, .value oFut =>
          if oNow.isLiveOk && !oFut.isNonBreakingFuture then some r.id else none
      | .value oNow, _ =>
          if oNow.isLiveOk then some r.id else none
      | _, _ => none
    else none

/-- Closed-world census of verdicts over a reviewed reference slice. -/
def census (t : ATree) (clauses : List SavingClause) (unreviewedRepeals : List Desig)
    (ctx : EvalCtx) (refs : List RefOcc) : List (Nat × Verdict ResolveStatus) :=
  refs.map fun r => (r.id, evalVerdict t clauses unreviewedRepeals ctx r)

/-- Legislative CI: verify a pinned `Cite` still matches the live generated corpus's `normalize_v1` SHA-256 digest! -/
def citeFresh (t : ATree) (c : Cite) : Bool :=
  RoFiscal.Corpus.citeFresh t c

/-- Soundness regressions for `lookupLiteralVersioned` (Opus M-2):
    - Art. 456(1^1) inserted by OUG 52/2026 on `2026-12-11` is NOT `.ok` on `2026-12-10` even if passed its digest;
    - Art. 456(1^1) with `knowledgeCut = 2026-12-01` (prior to publication) is NOT `.ok`;
    - Art. 456(1^1) on `2026-12-11` with `knowledgeCut = 2026-12-11` IS `.ok`;
    - Non-existent Art. 999(1) with bogus digest `some 1` is NOT `.ok` before `currentFrom` or `knowledgeCut`,
      and `lookupLiteralWithPins` rejects Art. 999(1) even on `2026-12-11`;
    - Scheduled insertion Art. 68(4^3) (`effective = 2027-01-01`, `knownFrom = 2026-12-10`) is `.brokenMissingPara`
      on `2026-12-31` and `.ok` on `2027-01-01` at `knowledgeCut = 2026-12-11`. -/
theorem lookupLiteralVersioned_m2_soundness_regressions :
    let art68 : ArtRec :=
      { desig := 6800, titleIdx := 5, repealed := false, repealedOn := none,
        app := .always, numberedParas := true, paras := .leaf, textSha := 68, domId := 68 }
    let art456 : ArtRec :=
      { desig := 45600, titleIdx := 10, repealed := false, repealedOn := none,
        app := .always, numberedParas := true, paras := .leaf, textSha := 456, domId := 456 }
    let miniTree : ATree := .node (.node .leaf art68 .leaf) art456 .leaf
    let d456_1_1 : Nat := 0x7bf5ed2dee95e48ccc2afae80c5c7459c28cd5aa39f91f05a10fa94b4293a0fd
    let d68_4_3 : Nat := 0xbf5c294d2a124b54d7ee7890e6195559970239d5f5c6d3ff3a6a2c586697821d
    let pins : List (Desig × Desig × Day × Nat) :=
      [(45600, 101, ymd 2026 12 11, d456_1_1), (6800, 403, ymd 2027 1 1, d68_4_3)]
    let ctxDec10 : EvalCtx :=
      { evalDay := ymd 2026 12 10, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2026, knowledgeCut := ymd 2026 12 11 }
    let ctxDec11CutDec01 : EvalCtx :=
      { evalDay := ymd 2026 12 11, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2026, knowledgeCut := ymd 2026 12 1 }
    let ctxDec11 : EvalCtx :=
      { evalDay := ymd 2026 12 11, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2026, knowledgeCut := ymd 2026 12 11 }
    let ctxDec31 : EvalCtx :=
      { evalDay := ymd 2026 12 31, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2026, knowledgeCut := ymd 2026 12 11 }
    let ctxJan01 : EvalCtx :=
      { evalDay := ymd 2027 1 1, fiscalYear := mkCalendarFiscalYear 2027, incomeYear := 2027, knowledgeCut := ymd 2026 12 11 }
    lookupLiteralVersioned miniTree ctxDec10 45600 101 (ymd 2026 12 11) (some d456_1_1) = .brokenMissingPara 45600 101 ∧
    lookupLiteralVersioned miniTree ctxDec11CutDec01 45600 101 (ymd 2026 12 11) (some d456_1_1) = .brokenMissingPara 45600 101 ∧
    lookupLiteralVersioned miniTree ctxDec11 45600 101 (ymd 2026 12 11) (some d456_1_1) = .ok ∧
    lookupLiteralVersioned miniTree ctxDec10 99900 100 (ymd 2026 12 11) (some 1) = .brokenMissingArt 99900 ∧
    lookupLiteralVersioned miniTree ctxDec11CutDec01 99900 100 (ymd 2026 12 11) (some 1) = .brokenMissingArt 99900 ∧
    lookupLiteralWithPins miniTree pins ctxDec11 99900 100 (ymd 2026 12 11) = .brokenMissingArt 99900 ∧
    lookupLiteralWithPins miniTree pins ctxDec31 6800 403 (ymd 2027 1 1) (ymd 2026 12 10) = .brokenMissingPara 6800 403 ∧
    lookupLiteralWithPins miniTree pins ctxJan01 6800 403 (ymd 2027 1 1) (ymd 2026 12 10) = .ok := by
  decide +kernel

end RoFiscal.Resolve
