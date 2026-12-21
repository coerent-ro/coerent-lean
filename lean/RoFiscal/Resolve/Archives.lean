-- ABOUTME: Resolves reviewed Fiscal Code consolidations by their effective interval and the query knowledge cut.
-- ABOUTME: Distinguishes an omitted paragraph in a complete historical article from an unavailable archive.

import RoFiscal.Corpus.CF.Archives
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Resolve
open RoFiscal.Core RoFiscal.Corpus RoFiscal.Generated.CF.Archives

def archiveAt (ctx : EvalCtx) (art : Desig) : Option Archive :=
  archives.find? fun a =>
    a.art == art && decide (a.startDay ≤ ctx.evalDay ∧ ctx.evalDay < a.stopExcl ∧ ctx.evalDay ≤ ctx.knowledgeCut)

def archiveDigest (ctx : EvalCtx) (art para : Desig) : Option Nat := do
  let a ← archiveAt ctx art
  if para == 0 then return a.articleSha
  else (a.paragraphs.find? fun p => p.1 == para).map (·.2)

def lookupArchive (ctx : EvalCtx) (art para : Desig) : ResolveStatus :=
  if (archiveAt ctx art).isNone then .unverifiableHistorical art para
  else if (archiveDigest ctx art para).isNone then .brokenMissingPara art para
  else .ok

theorem archiveBoundaries :
    let ctx : EvalCtx :=
      { evalDay := ymd 2025 3 15, fiscalYear := mkCalendarFiscalYear 2025, incomeYear := 2025, knowledgeCut := ymd 2026 12 11 }
    let feb : EvalCtx :=
      { evalDay := ymd 2026 2 28, fiscalYear := mkCalendarFiscalYear 2026, incomeYear := 2026, knowledgeCut := ymd 2026 12 11 }
    archiveDigest ctx 6800 500 = some 0xa24288bde5751e9c7b01831897a59df14857b43f1d31747dd7ea3058585f13eb ∧
    lookupArchive ctx 6800 500 = .ok ∧
    lookupArchive { ctx with evalDay := ymd 2025 3 14 } 6800 500 = .unverifiableHistorical 6800 500 ∧
    lookupArchive { ctx with evalDay := ymd 2025 4 4 } 6800 500 = .unverifiableHistorical 6800 500 ∧
    lookupArchive { ctx with knowledgeCut := ymd 2025 3 14 } 6800 500 = .unverifiableHistorical 6800 500 ∧
    lookupArchive feb 28200 300 = .ok ∧
    lookupArchive feb 28200 301 = .brokenMissingPara 28200 301 ∧
    archiveDigest feb 28200 301 = none ∧
    lookupArchive { feb with evalDay := ymd 2026 3 1 } 28200 301 = .unverifiableHistorical 28200 301 := by
  decide +kernel

end RoFiscal.Resolve
