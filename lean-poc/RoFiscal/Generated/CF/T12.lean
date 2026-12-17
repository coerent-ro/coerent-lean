-- ABOUTME: Generated Lean 4 corpus module for Titlul X^1 of Legea 227/2015 (3 articles).
-- ABOUTME: Contains flat ArtRec definitions, balanced ATree BST, and 11 valid internal cross-references.

import RoFiscal.Corpus.Model

namespace RoFiscal.Generated.CF.T12

open RoFiscal.Core
open RoFiscal.Corpus

def titleIdx : Nat := 12
def titleLabel : String := "Titlul X^1"
def expectedArticleCount : Nat := 3

def a_50001 : ArtRec :=
  ⟨50001, 12, false, none, .always, true, (.node (.node .leaf ⟨100, false, none, 33376536335394849057756650833603936686639048584278738917090767723101113463029, 1000499107, false, none, none⟩ .leaf) ⟨200, false, none, 113192584548235201196079226098016835358611700528309321280003129614158742332939, 1000501179, false, none, none⟩ .leaf), 15530848205693174045010375978029465199827489261384908208119403769897965197863, 1000499105⟩

def a_50002 : ArtRec :=
  ⟨50002, 12, false, none, .always, false, .leaf, 25133992410603981465486298132884778680881302655892439970114805674718096040097, 1000499111⟩

def a_50003 : ArtRec :=
  ⟨50003, 12, false, none, .always, true, (.node (.node (.node .leaf ⟨100, false, none, 59855379946850558713733885741679420785175468953298611289505226909668612318871, 1000499090, false, none, none⟩ .leaf) ⟨200, false, none, 43654668187934014222516740285133028999551106909801661877979652621173067797520, 1000499091, false, none, none⟩ .leaf) ⟨300, false, none, 33486765741457139992276187314490510114157489829815568504818831849861428064668, 1000501189, false, none, none⟩ (.node (.node .leaf ⟨400, false, none, 66342787508590014839392477298242872227489454746488831260547103120289367285660, 1000499095, false, none, none⟩ .leaf) ⟨500, false, none, 823279838450372057772956424410916074348626620041604687227956496797331997381, 1000501193, false, none, none⟩ .leaf)), 41557578795321367396241694106902342022658725116435748696007291857675418889090, 1000499088⟩

/-- Balanced binary search tree of all 3 articles in Titlul X^1. -/
def tree : ATree :=
  (.node (.node .leaf a_50001 .leaf) a_50002 (.node .leaf a_50003 .leaf))

def articles : List ArtRec := tree.toList

def paragraphs : List (Desig × ParaRec) :=
  tree.toList.flatMap fun a => a.paras.toList.map fun p => (a.desig, p)

private def refs_c0 : List RefOcc := [
  { id := 3478, src := { art := 50001, para := 100 }, dst := { art := 45300, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3479, src := { art := 50001, para := 100 }, dst := { art := 45700, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3480, src := { art := 50001, para := 100 }, dst := { art := 45700, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3481, src := { art := 50001, para := 200 }, dst := { art := 45700, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3482, src := { art := 50002, para := 0 }, dst := { art := 50001, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3483, src := { art := 50003, para := 100 }, dst := { art := 50001, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3484, src := { art := 50003, para := 200 }, dst := { art := 50001, para := 100 }, anchor := .live, srcApp := .always },
  { id := 3485, src := { art := 50003, para := 200 }, dst := { art := 50001, para := 0 }, anchor := .live, srcApp := .always },
  { id := 3486, src := { art := 50003, para := 300 }, dst := { art := 50001, para := 100 }, anchor := .live, srcApp := .always },
  { id := 3487, src := { art := 50003, para := 300 }, dst := { art := 50001, para := 100 }, anchor := .live, srcApp := .always },
  { id := 3488, src := { art := 50003, para := 500 }, dst := { art := 50001, para := 200 }, anchor := .live, srcApp := .always }
]

/-- All 11 valid internal cross-references originating in Titlul X^1. -/
def internalRefs : List RefOcc :=
  [refs_c0].flatten

def parserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := []

end RoFiscal.Generated.CF.T12
