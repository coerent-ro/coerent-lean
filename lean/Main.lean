-- ABOUTME: Executable CLI entrypoint (`lake exe rofiscal`) sharing the exact Lean definitions used in proofs.
-- ABOUTME: Supports default verification JSON summary and `--roundtrip` bit-for-bit JSONL corpus export.

import RoFiscal
import RoFiscal.Corpus.CF.All

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Generated.CF
open RoFiscal.Resolve
open RoFiscal.Findings.StructuralFindings
open RoFiscal.Articles.Art153_183_Cass (D212Facts bandBase groupCHAggregate annualChargeLei groupCHSettlementLei)
open RoFiscal.Articles.Art58_72s1 (evalTitleIVTaxRounded)

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def natToHex64 (n : Nat) : String :=
  let rec go (k : Nat) (x : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (x / 16) (hexDigit (x % 16) :: acc)
  String.ofList (go 64 n [])

private def paraLegalStatus (p : ParaRec) : String :=
  if p.repealed then "repealed"
  else if p.eliminated then "eliminated"
  else "active"

private def outcomeTag : ResolveStatus → String
  | .ok => "ok"
  | .okAnchoredHistorical _ => "okAnchoredHistorical"
  | .okViaRedirect _ _ _ => "okViaRedirect"
  | .okPreservedHistorical _ _ => "okPreservedHistorical"
  | .outsideCohort => "outsideCohort"
  | .sunsetForFiscalYear _ => "sunsetForFiscalYear"
  | .brokenRepealedAncestor _ => "brokenRepealedAncestor"
  | .brokenRepealedPara _ _ => "brokenRepealedPara"
  | .brokenEliminatedPara _ _ => "brokenEliminatedPara"
  | .brokenNotYetInForcePara _ _ => "brokenNotYetInForcePara"
  | .brokenMissingArt _ => "brokenMissingArt"
  | .brokenMissingPara _ _ => "brokenMissingPara"
  | .unverifiableHistorical _ _ => "unverifiableHistorical"
  | .needsTransitionalCheck _ => "needsTransitionalCheck"

private def emitRoundtrip : IO Unit := do
  for a in RoFiscal.Generated.CF.All.allArticles do
    let shaHex := natToHex64 a.textSha
    IO.println s!"\{\"kind\":\"article\",\"desig\":{a.desig},\"title_idx\":{a.titleIdx},\"repealed\":{a.repealed},\"dom_id\":{a.domId},\"text_sha256\":\"{shaHex}\"}"
  for (artDesig, p) in RoFiscal.Generated.CF.All.allParagraphs do
    let shaHex := natToHex64 p.textSha
    let status := paraLegalStatus p
    let lookup2026 := outcomeTag (lookupLiteral RoFiscal.Generated.CF.All.corpus13 RoFiscal.Resolve.Census13.ctxCurrentCal artDesig p.desig)
    IO.println s!"\{\"kind\":\"paragraph\",\"art_desig\":{artDesig},\"para_desig\":{p.desig},\"repealed\":{p.repealed},\"eliminated\":{p.eliminated},\"legal_status\":\"{status}\",\"lookup_2026\":\"{lookup2026}\",\"dom_id\":{p.domId},\"text_sha256\":\"{shaHex}\"}"
  for (artDesig, p) in RoFiscal.Generated.CF.All.portalDefectDomParas do
    let shaHex := natToHex64 p.textSha
    let status := paraLegalStatus p
    let lookup2026 := outcomeTag (lookupLiteral RoFiscal.Generated.CF.All.corpus13 RoFiscal.Resolve.Census13.ctxCurrentCal artDesig p.desig)
    IO.println s!"\{\"kind\":\"paragraph\",\"art_desig\":{artDesig},\"para_desig\":{p.desig},\"repealed\":{p.repealed},\"eliminated\":{p.eliminated},\"legal_status\":\"{status}\",\"lookup_2026\":\"{lookup2026}\",\"dom_id\":{p.domId},\"text_sha256\":\"{shaHex}\"}"

def main (args : List String) : IO Unit := do
  if args.contains "--roundtrip" then
    emitRoundtrip
    return
  let artCount := corpus.count
  let wf := corpus.wellFormed
  let fresh := RoFiscal.Checks.allRuleCitations.all (citeFresh corpus)
  let b2027 := breaksOn corpus reviewedSavingClauses unreviewedTransitionalRepeals art18_1_incomingRefs ctxCurrentCal ctxNextCal
  let ex3 : D212Facts :=
    { januaryMinimumWage := 405000
      pfaNetBani := 6800000
      ipNetBani := 5000000
      dividendsNetPaidBani := 4800000
      otherCHBani := 0
      cassAlreadyWithheldLei := 4860 }
  let ex3Base := bandBase ex3.januaryMinimumWage (groupCHAggregate ex3)
  let ex3Due := annualChargeLei ex3.januaryMinimumWage (groupCHAggregate ex3)
  let ex3Bal := groupCHSettlementLei ex3
  let trap := evalTitleIVTaxRounded 1234500
  let trap501 := evalTitleIVTaxRounded 501
  IO.println "{"
  IO.println s!"  \"toolchain\": \"leanprover/lean4:v4.36.0\","
  IO.println s!"  \"corpus_articles\": {artCount},"
  IO.println s!"  \"bst_well_formed\": {wf},"
  IO.println s!"  \"l2_citations_fresh\": {fresh},"
  IO.println s!"  \"l2_citations_count\": {RoFiscal.Checks.allRuleCitations.length},"
  IO.println s!"  \"duplicate_operative_paras_count\": {duplicateOperativeParas.length},"
  IO.println s!"  \"art18_1_2027_sunset_unanchored_ids\": {b2027},"
  IO.println s!"  \"anaf_ex3_base_bani\": {ex3Base},"
  IO.println s!"  \"anaf_ex3_annual_cass_lei\": \"{ex3Due}\","
  IO.println s!"  \"anaf_ex3_balance_due_lei\": \"{ex3Bal}\","
  let trapStr := (reprStr trap).replace "\n" " "
  let trap501Str := (reprStr trap501).replace "\n" " "
  IO.println s!"  \"art66_trap_verdict\": \"{trapStr}\","
  IO.println s!"  \"art66_501_exact_rat_verdict\": \"{trap501Str}\""
  IO.println "}"
