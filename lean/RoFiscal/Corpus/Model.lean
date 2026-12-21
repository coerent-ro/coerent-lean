-- ABOUTME: Structural corpus model for Romanian Fiscal Code articles, paragraphs, BSTs, and references.
-- ABOUTME: Proves generic BST lookup equivalence against unique sorted list specs (zero sorry/native_decide).

import RoFiscal.Core.Time

namespace RoFiscal.Corpus

open RoFiscal.Core

/-- Designation encoded as `base * 100 + superscript` (largest superscript in live Legea 227/2015 is `^18`). -/
abbrev Desig := Nat

def mkDesig (base : Nat) (sup : Nat := 0) : Desig := base * 100 + sup

structure NodePath where
  art : Desig
  para : Desig := 0
  lit : Nat := 0   -- 0 = none, 1..26 = 'a'..'z'
deriving DecidableEq, Repr

/-- Provenance citation pinned by an L2 rule (compared against generated corpus Nat SHA-256 digests). -/
structure Cite where
  art : Desig
  para : Desig := 0
  textSha : Nat       -- 256-bit Nat digest of normalize_v1(text)
deriving DecidableEq, Repr

/-- Balanced binary search tree of paragraph records (ordered by `desig`). -/
structure ParaRec where
  desig : Desig
  repealed : Bool
  repealedOn : Option Day     -- effective repeal date from amendment note (e.g. Art. 291(3): 2025-08-01)
  textSha : Nat
  domId : Nat         -- numeric suffix of DOM id for compact kernel comparison
  eliminated : Bool := false
  eliminatedOn : Option Day := none -- effective elimination date (e.g. Art. 45(24): 2026-01-01 via OUG 89/2025 Art. VIII(1), published 2025-12-24)
  validFrom : Option Day := none -- statutory entry-into-force date when later than enactmentDay (e.g. Art. 45(24): 2026-01-01 via Legea 239/2025 Art. XIII(1)(a))
deriving DecidableEq, Repr

inductive PTree where
  | leaf
  | node (l : PTree) (p : ParaRec) (r : PTree)
deriving DecidableEq, Repr

def PTree.find : PTree → Desig → Option ParaRec
  | .leaf, _ => none
  | .node l p r, x =>
      if x < p.desig then l.find x
      else if p.desig < x then r.find x
      else some p

def PTree.toList : PTree → List ParaRec
  | .leaf => []
  | .node l p r => l.toList ++ [p] ++ r.toList

def PTree.bounded (lo hi : Option Desig) : PTree → Bool
  | .leaf => true
  | .node l p r =>
      (match lo with | none => true | some a => decide (a < p.desig)) &&
      (match hi with | none => true | some b => decide (p.desig < b)) &&
      l.bounded lo (some p.desig) &&
      r.bounded (some p.desig) hi

def PTree.wellFormed (t : PTree) : Bool := t.bounded none none

/-- An article node in the generated Fiscal Code corpus. -/
structure ArtRec where
  desig : Desig
  titleIdx : Nat            -- 1..13 corresponding to Titlul I..XI (including II^1, X^1)
  repealed : Bool
  repealedOn : Option Day   -- e.g. Art. 27 repealed 2018-01-01, Art. 18^3 repealed 2025-01-01
  app : Applicability       -- e.g. Art. 18^1(17) sunset untilEnd 2026 2027
  numberedParas : Bool
  paras : PTree
  textSha : Nat
  domId : Nat
deriving DecidableEq, Repr

/-- Balanced binary search tree of articles (ordered by `desig`). -/
inductive ATree where
  | leaf
  | node (l : ATree) (a : ArtRec) (r : ATree)
deriving DecidableEq, Repr

def ATree.find : ATree → Desig → Option ArtRec
  | .leaf, _ => none
  | .node l a r, x =>
      if x < a.desig then l.find x
      else if a.desig < x then r.find x
      else some a

/-- Check a citation's digest against the live article or paragraph. Qualified to keep
    unqualified calls to `Resolve.citeFresh` unambiguous when both namespaces are open. -/
protected def citeFresh (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

def ATree.count : ATree → Nat
  | .leaf => 0
  | .node l _ r => l.count + 1 + r.count

def ATree.toList : ATree → List ArtRec
  | .leaf => []
  | .node l a r => l.toList ++ [a] ++ r.toList

def ATree.bounded (lo hi : Option Desig) : ATree → Bool
  | .leaf => true
  | .node l a r =>
      (match lo with | none => true | some x => decide (x < a.desig)) &&
      (match hi with | none => true | some y => decide (a.desig < y)) &&
      a.paras.wellFormed &&
      l.bounded lo (some a.desig) &&
      r.bounded (some a.desig) hi

def ATree.wellFormed (t : ATree) : Bool := t.bounded none none

/-- Simple linear list specification for lookup (the trusted reference semantics for BST soundness!). -/
def listFindArt (xs : List ArtRec) (x : Desig) : Option ArtRec :=
  xs.find? (fun a => a.desig == x)

private theorem listFindArt_append (xs ys : List ArtRec) (x : Desig) :
    listFindArt (xs ++ ys) x =
      match listFindArt xs x with
      | some a => some a
      | none => listFindArt ys x := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
      simp only [List.cons_append, listFindArt, List.find?_cons]
      cases h.desig == x <;> simp [listFindArt] at ih ⊢ <;> exact ih

private theorem bounded_all_gt (t : ATree) (lo hi : Option Desig) (hb : t.bounded lo hi = true)
    (a : ArtRec) (hmem : a ∈ t.toList) :
    (∀ x, lo = some x → x < a.desig) ∧ (∀ y, hi = some y → a.desig < y) := by
  induction t generalizing lo hi with
  | leaf => simp [ATree.toList] at hmem
  | node l v r ihl ihr =>
      simp only [ATree.bounded, Bool.and_eq_true] at hb
      rcases hb with ⟨⟨⟨⟨hlo, hhi⟩, _⟩, hl⟩, hr⟩
      simp only [ATree.toList, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hlm | rfl) | hrm
      · have ⟨h1, h2⟩ := ihl lo (some v.desig) hl hlm
        refine ⟨h1, fun y hy => ?_⟩
        have hlt : a.desig < v.desig := h2 v.desig rfl
        rw [hy] at hhi
        simp only [decide_eq_true_eq] at hhi
        grind
      · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rw [hx] at hlo; simp only [decide_eq_true_eq] at hlo; exact hlo
        · rw [hy] at hhi; simp only [decide_eq_true_eq] at hhi; exact hhi
      · have ⟨h1, h2⟩ := ihr (some v.desig) hi hr hrm
        refine ⟨fun x hx => ?_, h2⟩
        have hgt : v.desig < a.desig := h1 v.desig rfl
        rw [hx] at hlo
        simp only [decide_eq_true_eq] at hlo
        grind

private theorem listFindArt_none_of_not_mem (xs : List ArtRec) (x : Desig)
    (h : ∀ a ∈ xs, a.desig ≠ x) : listFindArt xs x = none := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
      simp only [listFindArt, List.find?_cons]
      have hne : a.desig ≠ x := h a (by simp)
      have hbeq : (a.desig == x) = false := by simp [hne]
      rw [hbeq]
      exact ih (fun b hb => h b (by simp [hb]))

private theorem find_eq_listSpec_aux (t : ATree) (lo hi : Option Desig)
    (hb : t.bounded lo hi = true) (x : Desig) :
    t.find x = listFindArt t.toList x := by
  induction t generalizing lo hi with
  | leaf => rfl
  | node l v r ihl ihr =>
      simp only [ATree.bounded, Bool.and_eq_true] at hb
      rcases hb with ⟨⟨⟨⟨_, _⟩, _⟩, hl⟩, hr⟩
      simp only [ATree.find, ATree.toList, listFindArt_append]
      by_cases hlt : x < v.desig
      · simp only [hlt, ↓reduceIte]
        rw [ihl lo (some v.desig) hl]
        cases hfl : listFindArt l.toList x with
        | some res => simp
        | none =>
            have hne : (v.desig == x) = false := by
              have : v.desig ≠ x := by grind
              simp [this]
            have hrnone : listFindArt r.toList x = none :=
              listFindArt_none_of_not_mem _ _ fun a ha => by
                have hgt := (bounded_all_gt r (some v.desig) hi hr a ha).1 v.desig rfl
                grind
            simp only [listFindArt, List.find?_cons, hne]
            exact hrnone.symm
      · simp only [hlt, ↓reduceIte]
        have hlnone : listFindArt l.toList x = none :=
          listFindArt_none_of_not_mem _ _ fun a ha => by
            have hlt' := (bounded_all_gt l lo (some v.desig) hl a ha).2 v.desig rfl
            grind
        rw [hlnone]
        by_cases hgt : v.desig < x
        · simp only [hgt, ↓reduceIte]
          rw [ihr (some v.desig) hi hr]
          have hne : (v.desig == x) = false := by
            have : v.desig ≠ x := by grind
            simp [this]
          simp [listFindArt, hne]
        · simp only [hgt, ↓reduceIte]
          have heq : v.desig = x := by grind
          simp [listFindArt, heq]

/-- Master BST soundness theorem (agreed in Round 2): for ANY well-formed `ATree`,
    fast O(log n) kernel lookup `t.find x` is provably identical to scanning `t.toList`! -/
theorem ATree.find_eq_listSpec (t : ATree) (hwf : t.wellFormed = true) (x : Desig) :
    t.find x = listFindArt t.toList x :=
  find_eq_listSpec_aux t none none hwf x

/-- Record of DOM ownership for verifying note-embedded paragraphs (e.g., Art. 46^2). -/
inductive OwnerKind where
  | operativeArticle (art : Desig)
  | editorialNote (noteDomId : Nat)
deriving DecidableEq, Repr

structure DomOwnershipRec where
  domId : Nat
  art : Desig
  para : Desig
  owner : OwnerKind
deriving DecidableEq, Repr

/-- Duplicate operative paragraph record detected by the parser gate (e.g., Art. 342(1^3), Art. 168(9^2)). -/
structure DupParaRec where
  art : Desig
  para : Desig
  firstDomId : Nat
  secondDomId : Nat
  active : Bool
deriving DecidableEq, Repr

/-- Reference temporal anchor: live today vs anchored to historical text ("in vigoare pana la ..."). -/
inductive Anchor where
  | live
  | asInForceUntil (stopExcl : Day)
deriving DecidableEq, Repr

/-- A cross-reference occurrence extracted from the statute. -/
structure RefOcc where
  id : Nat
  src : NodePath
  dst : NodePath
  anchor : Anchor
  srcApp : Applicability := .always
deriving DecidableEq, Repr

/-- A statutory saving/deeming/redirection clause with knowledge-time visibility. -/
inductive ClauseAction where
  | redirect (toArt : Desig) (paraMap : List (Desig × Desig))
  | preserveHistorical (asOfDay : Day)
deriving DecidableEq, Repr

structure SavingClause where
  id : Nat
  authorityArt : Desig          -- 0 if external act (e.g. OG 3/2025 Art. IV)
  authorityRef : Nat            -- paragraph desig or DOM note id for external act provenance
  scopeSrcArt : Desig           -- 0 = any source article
  fromTargetArt : Desig
  app : Applicability
  knownFrom : Day               -- Knowledge-cut visibility (e.g. OG 3/2025 published 2025-01-31!)
  requiresPriorScope : Bool := false -- True for OG 3/2025 Art. IV ("care au intrat sub incidenta art. 18^3")
  action : ClauseAction
deriving DecidableEq, Repr

end RoFiscal.Corpus
