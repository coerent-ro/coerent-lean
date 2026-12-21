-- ABOUTME: Unified Verdict type for open-textured legal judgments, missing facts, and statutory gaps.
-- ABOUTME: Derives DecidableEq and proves collapse and independent-disqualifier short-circuiting.

import RoFiscal.Core.Time

namespace RoFiscal.Core

/-- Closed catalog of open-textured legal judgment questions (never silently computed as Booleans). -/
inductive Question where
  | businessPurpose (expenseId : Nat)         -- Art. 68 alin. (4) lit. j)
  | artificialTransaction (txnId : Nat)       -- Art. 11 alin. (1)
  | exclusiveBusinessUse (vehicleId : Nat)    -- Art. 68 alin. (7) lit. k)
  | roundingScopeArt66                        -- Does Art. 66 govern computed Titlul IV tax or fixed amounts only?
  | priorScopeOg3                             -- Did taxpayer enter Art. 18^3 scope before 2025-01-01?
  | disputedNormFraction                      -- Art. 52(5^2): Q2-Q4 cumulative k/4 vs flat 1/4 of adjusted annual norm
deriving DecidableEq, Repr

/-- Typed keys for missing non-Boolean inputs (e.g., BNR fixing, dividend payment status, catalog input paths). -/
inductive FactKey where
  | bnrFixingCloseFiscalYear
  | dividendPaidStatus
  | dividendWithholdingEvidence
  | historicalText (art : Nat) (para : Nat)
  | transitionalAct (actId : Nat)
  | inputFact (path : String) (rowIndices : List Nat)
deriving DecidableEq, Repr

/-- Explicit assumption recorded by a Lean evaluator (e.g. conditional statutory default applied). -/
structure Assumption where
  key : String
  field : Option String := none
  value : Option String := none
deriving DecidableEq, Repr

/-- Reasons an evaluation cannot yield a single unconditional value. -/
inductive Blocker where
  | missing (keys : List FactKey)
  | unresolvedRef (refId : Nat)               -- e.g., Art. 68(5) lit. n) -> repealed Art. 27(7) lit. b)
  | conflict (clauseA clauseB : Nat)          -- two applicable clauses collide without priority rule
  | disputed (interpId : Nat)
  | outOfScope (scopeId : Nat)
  /-- The date is earlier than the first day the corpus holds law text for. -/
  | beforeCoverage (coveredFrom : Day)
  /-- The act that sets this value for the period is not published. `parameter` is the schedule's name. -/
  | pendingAct (parameter : String) (firstDayWithoutValue : Day)
deriving DecidableEq, Repr

/-- Unified verdict type agreed in Round 2 (combines Astra's typed blockers and Opus's decision tree). -/
inductive Verdict (α : Type) where
  | value (x : α)
  | ask (q : Question) (yes no : Verdict α)
  | blocked (why : Blocker)
deriving DecidableEq, Repr

/-- Look up a question already fixed along the current decision-tree path. -/
private def lookupQuestion (q : Question) : List (Question × Bool) → Option Bool
  | [] => none
  | (q', b) :: rest => if q == q' then some b else lookupQuestion q rest

/-- Path-sensitive simplification: propagates answers already assigned along the path from the root
    and collapses any decision node whose `yes` and `no` branches yield identical verdicts. -/
def Verdict.collapseWith [DecidableEq α] (assigned : List (Question × Bool)) : Verdict α → Verdict α
  | .value x => .value x
  | .blocked b => .blocked b
  | .ask q y n =>
      match lookupQuestion q assigned with
      | some true => y.collapseWith assigned
      | some false => n.collapseWith assigned
      | none =>
          let y' := y.collapseWith ((q, true) :: assigned)
          let n' := n.collapseWith ((q, false) :: assigned)
          if y' == n' then y' else .ask q y' n'

/-- Collapse any redundant or path-determined decision node whose `yes` and `no` branches yield identical verdicts. -/
def Verdict.collapse [DecidableEq α] : Verdict α → Verdict α
  | .value x => .value x
  | .blocked b => .blocked b
  | .ask q (.value x) (.value y) =>
      if (Verdict.value x == Verdict.value y) then .value x else .ask q (.value x) (.value y)
  | .ask q y n =>
      let y' := y.collapseWith [(q, true)]
      let n' := n.collapseWith [(q, false)]
      if y' == n' then y' else .ask q y' n'

/-- Deduplicate a list of questions while preserving first-occurrence order (total structural recursion). -/
private def dedupQuestions (seen : List Question) : List Question → List Question
  | [] => []
  | q :: qs =>
      if seen.contains q then dedupQuestions seen qs
      else q :: dedupQuestions (q :: seen) qs

/-- Collect all open questions remaining in a verdict tree, deduplicated in first-occurrence order. -/
def Verdict.questions (v : Verdict α) : List Question :=
  let rec collect : Verdict α → List Question
    | .value _ => []
    | .blocked _ => []
    | .ask q y n => q :: (collect y ++ collect n)
  dedupQuestions [] (collect v)

/-- Check whether every leaf of a verdict is a concrete value (no blocked leaves). -/
def Verdict.isComplete : Verdict α → Bool
  | .value _ => true
  | .blocked _ => false
  | .ask _ y n => y.isComplete && n.isComplete

/-- Continue each value independently, preserving blockers and both branches of every question. -/
def Verdict.bind (v : Verdict α) (f : α → Verdict β) : Verdict β :=
  match v with
  | .value x => f x
  | .blocked b => .blocked b
  | .ask q y n => .ask q (y.bind f) (n.bind f)

/-- Transform the values of a verdict without changing its decision tree. -/
def Verdict.map (f : α → β) : Verdict α → Verdict β
  | .value x => .value (f x)
  | .blocked b => .blocked b
  | .ask q y n => .ask q (y.map f) (n.map f)

/-- Theorem: collapsing an `ask` whose two branches produce the same value removes the irrelevant question. -/
theorem verdict_collapse_same [DecidableEq α] (q : Question) (x : α) :
    (Verdict.ask q (.value x) (.value x)).collapse = .value x := by
  simp [Verdict.collapse]

/-- Theorem: path-sensitive collapse eliminates a redundant repeated question along both branches. -/
theorem verdict_collapse_path_redundant :
    let q := Question.roundingScopeArt66
    (Verdict.ask q (.ask q (.value (1 : Nat)) (.value 2)) (.ask q (.value 2) (.value 1))).collapse =
      .value 1 := by
  decide +kernel

/-- Example of independent-disqualifier short-circuiting: if an entity fails a mandatory eligibility rule
    (e.g. banking sector Art. 47(3)(f)), eligibility is `value false` even when the BNR rate is missing! -/
def microEligibilityShortCircuit (isExcludedSector : Bool) (bnrQuote : Option Nat) (revBani : Nat) :
    Verdict Bool :=
  if isExcludedSector then .value false
  else match bnrQuote with
    | none => .blocked (.missing [.bnrFixingCloseFiscalYear])
    | some ron4 => .value (decide (revBani ≤ ron4 * 1000))

theorem disqualifier_short_circuits (revBani : Nat) :
    microEligibilityShortCircuit true none revBani = .value false := by
  rfl

end RoFiscal.Core
