-- ABOUTME: Generated Lean 4 corpus module for Titlul X of Legea 227/2015 (5 articles).
-- ABOUTME: Contains flat ArtRec definitions, balanced ATree BST, and 19 valid internal cross-references.

import RoFiscal.Corpus.Model

namespace RoFiscal.Generated.CF.T11

open RoFiscal.Core
open RoFiscal.Corpus

def titleIdx : Nat := 11
def titleLabel : String := "Titlul X"
def expectedArticleCount : Nat := 5

def a_49600 : ArtRec :=
  ⟨49600, 11, false, none, .fiscalYearsStartingUntil 2028, true, (.node (.node .leaf ⟨100, false, none, 79314068397933347437611509571818790558688329603590113401157458093662395632453, 9769, false, none, none⟩ .leaf) ⟨200, false, none, 7851138818842576373450703824866569980391592204633230830921482348953750761357, 9773, false, none, none⟩ .leaf), 111227096672876286084715464338410454937928904224355421916843909891154789295674, 9766⟩

def a_49700 : ArtRec :=
  ⟨49700, 11, false, none, .fiscalYearsStartingUntil 2028, false, .leaf, 43326578569139719725569699752271396594040486850629482312217775638673576323352, 9774⟩

def a_49800 : ArtRec :=
  ⟨49800, 11, false, none, .fiscalYearsStartingUntil 2028, true, (.node (.node (.node (.node .leaf ⟨100, false, none, 8786921680123415096593080771674374102786951565759092575950229982992951807008, 1000505408, false, none, none⟩ .leaf) ⟨101, false, none, 14790303074329452693817111814783491768504927920839657606606935165235239088358, 1000505412, false, none, none⟩ .leaf) ⟨102, false, none, 20497302415043255910890535021248610600291000299736800800724128341528936400382, 1000505414, false, none, none⟩ (.node (.node .leaf ⟨103, false, none, 15416695711509947794923405391437216561808367586509377171982847679066847209517, 1000505416, false, none, none⟩ .leaf) ⟨104, false, none, 44916809472534715662362929318686713998015492026182782332652649646838022565502, 1000505418, false, none, none⟩ .leaf)) ⟨200, false, none, 44929742527100535559000856934478045391613047809811856034877675225403565246564, 1000505059, false, none, none⟩ (.node (.node (.node .leaf ⟨201, false, none, 85689979652154136923622662939608758691572648994037769424173279926580523821723, 1000505420, false, none, none⟩ .leaf) ⟨202, false, none, 89037421180490854052712998605411754061176907545295539635535623766292547609444, 1000505422, false, none, none⟩ .leaf) ⟨300, false, none, 97958300768596688475762376101729571229276959288286808169561862885784453829873, 9801, false, none, none⟩ (.node .leaf ⟨400, false, none, 6209800844555035694737583715225190299266782955591360257901509045612748763607, 1000505061, false, none, none⟩ .leaf))), 91127706102459346845125445735865108364632586383641523061053899561033922217500, 9781⟩

def a_49900 : ArtRec :=
  ⟨49900, 11, false, none, .fiscalYearsStartingUntil 2028, true, (.node (.node (.node (.node .leaf ⟨100, false, none, 72605852669521155329596186273689703797595220293612722752033829332051147012231, 9805, false, none, none⟩ .leaf) ⟨200, false, none, 37319847508607670191325786560576369598778378021177259561101706854863970793331, 1000505063, false, none, none⟩ .leaf) ⟨201, false, none, 26864848745788123721412598934270697831373703062006687904345876223765333709520, 1000505424, false, none, none⟩ (.node .leaf ⟨300, false, none, 101010722455476331867607441920913560051692811164649605532475304234013688515893, 1000505428, false, none, none⟩ .leaf)) ⟨400, false, none, 108776281803023162790671406518142554892680699600194041993122932153974932100077, 1000505430, false, none, none⟩ (.node (.node (.node .leaf ⟨401, false, none, 104678700681503217159717228285005247945121372580028628183737631056734444890387, 1000505432, false, none, none⟩ .leaf) ⟨402, false, none, 72552465192657359405831537684466753357453336017781910751321500458163361597085, 1000505434, false, none, none⟩ .leaf) ⟨500, false, none, 88200729979543949882295988947181436399990453053325776142813771215158023689684, 9809, false, none, none⟩ (.node .leaf ⟨600, false, none, 86462311812425188794066035213674131816152372816566903528068967492637443111878, 9810, false, none, none⟩ .leaf))), 92407182093994391001838469533331031810935493128368511111244663935982850003830, 9802⟩

def a_50000 : ArtRec :=
  ⟨50000, 11, true, some (ymd 2025 1 1), .fiscalYearsStartingUntil 2028, false, .leaf, 23233897054438782923467709436354827918122585280201258000011219158357351545445, 1000505065⟩

/-- Balanced binary search tree of all 5 articles in Titlul X. -/
def tree : ATree :=
  (.node (.node (.node .leaf a_49600 .leaf) a_49700 .leaf) a_49800 (.node (.node .leaf a_49900 .leaf) a_50000 .leaf))

def articles : List ArtRec := tree.toList

def paragraphs : List (Desig × ParaRec) :=
  tree.toList.flatMap fun a => a.paras.toList.map fun p => (a.desig, p)

private def refs_c0 : List RefOcc := [
  { id := 3459, src := { art := 49800, para := 101 }, dst := { art := 49800, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3460, src := { art := 49800, para := 102 }, dst := { art := 49800, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3461, src := { art := 49800, para := 103 }, dst := { art := 49700, para := 0 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3462, src := { art := 49800, para := 103 }, dst := { art := 49800, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3463, src := { art := 49800, para := 200 }, dst := { art := 49700, para := 0 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3464, src := { art := 49800, para := 200 }, dst := { art := 49800, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3465, src := { art := 49800, para := 300 }, dst := { art := 49800, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3466, src := { art := 49800, para := 400 }, dst := { art := 1600, para := 500 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3467, src := { art := 49900, para := 100 }, dst := { art := 49600, para := 0 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3468, src := { art := 49900, para := 200 }, dst := { art := 49900, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3469, src := { art := 49900, para := 201 }, dst := { art := 1600, para := 500 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3470, src := { art := 49900, para := 300 }, dst := { art := 49800, para := 0 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3471, src := { art := 49900, para := 300 }, dst := { art := 49900, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3472, src := { art := 49900, para := 300 }, dst := { art := 49900, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3473, src := { art := 49900, para := 300 }, dst := { art := 49900, para := 201 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3474, src := { art := 49900, para := 400 }, dst := { art := 49800, para := 0 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3475, src := { art := 49900, para := 400 }, dst := { art := 49900, para := 100 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3476, src := { art := 49900, para := 402 }, dst := { art := 49800, para := 201 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 },
  { id := 3477, src := { art := 49900, para := 402 }, dst := { art := 49900, para := 401 }, anchor := .live, srcApp := .fiscalYearsStartingUntil 2028 }
]

/-- All 19 valid internal cross-references originating in Titlul X. -/
def internalRefs : List RefOcc :=
  [refs_c0].flatten

def parserExcludedRefs : List (Nat × Desig × Desig × Desig × Desig × Nat) := []

end RoFiscal.Generated.CF.T11
