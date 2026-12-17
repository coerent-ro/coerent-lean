-- ABOUTME: Generated Lean 4 corpus module for Titlul XI of Legea 227/2015 (3 articles).
-- ABOUTME: Contains flat ArtRec definitions, balanced ATree BST, and 0 valid internal cross-references.

import RoFiscal.Corpus.Model

namespace RoFiscal.Generated.CF.T13

open RoFiscal.Core
open RoFiscal.Corpus

def titleIdx : Nat := 13
def titleLabel : String := "Titlul XI"
def expectedArticleCount : Nat := 3

def a_50100 : ArtRec :=
  ⟨50100, 13, false, none, .always, false, .leaf, 44298178426095302736746174204614222627551284369955757116519758383796910333260, 9817⟩

def a_50200 : ArtRec :=
  ⟨50200, 13, false, none, .always, true, (.node (.node (.node .leaf ⟨100, false, none, 42552697892265552603431058129402766948901997895632942183809360172889852675049, 9824, false, none, none⟩ .leaf) ⟨101, false, none, 3958953973866005215774638132539249248894628998730150760440488625629841187121, 1000509049, false, none, none⟩ .leaf) ⟨200, false, none, 100820216152723384409233073751604832784494834503348505183530737756490681866677, 9841, false, none, none⟩ (.node .leaf ⟨300, false, none, 83079712386353790883364263338527137406515413892313859714631780451465245438314, 95023595, false, none, none⟩ .leaf)), 114217990213864857599839115875054026739937702184255153737687324176369342941812, 9821⟩

def a_50300 : ArtRec :=
  ⟨50300, 13, false, none, .always, false, .leaf, 95791550502973711542871851719567970487749236769148478327980508042075687252557, 9842⟩

/-- Balanced binary search tree of all 3 articles in Titlul XI. -/
def tree : ATree :=
  (.node (.node .leaf a_50100 .leaf) a_50200 (.node .leaf a_50300 .leaf))

def articles : List ArtRec := tree.toList

def paragraphs : List (Desig × ParaRec) :=
  tree.toList.flatMap fun a => a.paras.toList.map fun p => (a.desig, p)

def internalRefs : List RefOcc := []

/-- Parser-excluded false positives recorded explicitly with provenance (never silently dropped). -/
def parserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := [
  (3489, 50200, 100, 800, 100, 4),
  (3490, 50200, 100, 1000, 0, 4),
  (3491, 50200, 100, 4100, 100, 4),
  (3492, 50200, 100, 50200, 500, 2),
  (3493, 50200, 101, 7600, 100, 4),
  (3494, 50300, 0, 300, 100, 3)
]

end RoFiscal.Generated.CF.T13
