-- ABOUTME: Dated legal parameters: a value, the first day it applies and the act that set it.
-- ABOUTME: Looks a parameter up on a day and says why a day outside the table has no value.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict

namespace RoFiscal.Core

/-- The act and the provision that set a value. -/
structure Source where
  act : String
  provision : String
deriving DecidableEq, Repr

/-- A value and the first day it applies. It applies until the next step starts. -/
structure Step (α : Type) where
  first : Day
  value : α
  source : Source
deriving DecidableEq, Repr

/-- What a parameter holds on a day. -/
inductive Dated (α : Type) where
  | inForce (value : α) (source : Source)
  /-- The day is earlier than the first value the table holds. -/
  | beforeCoverage (coveredFrom : Day)
  /-- The value for this day comes from an act that is not published yet. -/
  | pendingAct (publishedBefore : Day)
deriving DecidableEq, Repr

/-- The values of one parameter over time, earliest first.

`publishedBefore` is set for a value that an act publishes period by period, such as a year-end
exchange rate. It is the first day without a published value. A parameter that keeps its last
value until an act changes it leaves it unset. -/
structure Schedule (α : Type) where
  name : String
  earliest : Step α
  later : List (Step α)
  publishedBefore : Option Day := none
deriving Repr

def Schedule.steps (s : Schedule α) : List (Step α) :=
  s.earliest :: s.later

/-- Each step starts after the one before it, and every step starts before `publishedBefore`. -/
def Schedule.wellFormed (s : Schedule α) : Bool :=
  let rec ascending : Day → List (Step α) → Bool
    | _, [] => true
    | previous, step :: rest => decide (previous < step.first) && ascending step.first rest
  ascending s.earliest.first s.later &&
  match s.publishedBefore with
  | none => true
  | some stop => s.steps.all (fun step => decide (step.first < stop))

/-- The last step that starts on or before the day, or the earliest step. -/
def Schedule.stepOn (s : Schedule α) (day : Day) : Step α :=
  s.later.foldl (fun found step => if step.first ≤ day then step else found) s.earliest

/-- The step a day reads is one of the schedule's steps. -/
theorem Schedule.stepOn_mem (s : Schedule α) (day : Day) : s.stepOn day ∈ s.steps := by
  unfold Schedule.stepOn Schedule.steps
  suffices h : ∀ (l : List (Step α)) (found : Step α), (∀ x ∈ l, x ∈ s.later) →
      found ∈ s.earliest :: s.later →
      l.foldl (fun found step => if step.first ≤ day then step else found) found ∈ s.earliest :: s.later from
    h s.later s.earliest (fun _ hx => hx) (by simp)
  intro l
  induction l with
  | nil => intro found _ hfound; exact hfound
  | cons x xs ih =>
      intro found hl hfound
      apply ih
      · intro y hy; exact hl y (by simp [hy])
      · dsimp only
        split
        · exact List.mem_cons_of_mem _ (hl x (by simp))
        · exact hfound

/-- What the parameter holds on a day. -/
def Schedule.on (s : Schedule α) (day : Day) : Dated α :=
  if day < s.earliest.first then .beforeCoverage s.earliest.first
  else if s.publishedBefore.any (· ≤ day) then .pendingAct (s.publishedBefore.getD day)
  else .inForce (s.stepOn day).value (s.stepOn day).source

private def sample : Schedule Nat :=
  { name := "sample"
    earliest := { first := ymd 2025 1 1, value := 10, source := ⟨"Act A", "art. 1"⟩ }
    later := [{ first := ymd 2026 7 1, value := 20, source := ⟨"Act B", "art. 2"⟩ }] }

private def samplePublished : Schedule Nat :=
  { sample with publishedBefore := some (ymd 2027 1 1) }

theorem sample_wellFormed : sample.wellFormed = true ∧ samplePublished.wellFormed = true := by
  decide +kernel

/-- A step applies from its first day, and the step before it applies up to the day before. -/
theorem on_changes_on_first_day :
    sample.on (ymd 2026 6 30) = .inForce 10 ⟨"Act A", "art. 1"⟩ ∧
    sample.on (ymd 2026 7 1) = .inForce 20 ⟨"Act B", "art. 2"⟩ := by
  decide +kernel

/-- The last value holds for every later day when no act has to publish a new one. -/
theorem on_keeps_last_value :
    sample.on (ymd 2031 3 15) = .inForce 20 ⟨"Act B", "art. 2"⟩ := by
  decide +kernel

theorem on_before_coverage :
    sample.on (ymd 2024 12 31) = .beforeCoverage (ymd 2025 1 1) := by
  decide +kernel

/-- A value published period by period has no value from the first unpublished day. -/
theorem on_pending_act :
    samplePublished.on (ymd 2026 12 31) = .inForce 20 ⟨"Act B", "art. 2"⟩ ∧
    samplePublished.on (ymd 2027 1 1) = .pendingAct (ymd 2027 1 1) := by
  decide +kernel

/-- A day on or after the earliest step, with no publication limit, always has a value. -/
theorem on_covered (s : Schedule α) (day : Day)
    (hfirst : s.earliest.first ≤ day) (hopen : s.publishedBefore = none) :
    s.on day = .inForce (s.stepOn day).value (s.stepOn day).source := by
  have hnot : ¬ day < s.earliest.first := Int.not_lt.mpr hfirst
  simp [Schedule.on, hnot, hopen]

/-- The value in force on a day, or the blocker that says why the table holds none. -/
def Schedule.eval (s : Schedule α) (day : Day) : Verdict α :=
  match s.on day with
  | .inForce value _ => .value value
  | .beforeCoverage coveredFrom => .blocked (.beforeCoverage coveredFrom)
  | .pendingAct firstDayWithoutValue => .blocked (.pendingAct s.name firstDayWithoutValue)

/-- As `eval`, except that a value the user gives stands in where the act is not published yet.
    A given value never replaces a published one and never fills a day before coverage. -/
def Schedule.evalOr (s : Schedule α) (givenValue : Option α) (day : Day) : Verdict α :=
  match s.on day, givenValue with
  | .pendingAct _, some value => .value value
  | _, _ => s.eval day

/-- A day before the earliest step is blocked, and the blocker names the first covered day. -/
theorem eval_before_coverage (s : Schedule α) (day : Day) (hbefore : day < s.earliest.first) :
    s.eval day = .blocked (.beforeCoverage s.earliest.first) := by
  simp [Schedule.eval, Schedule.on, hbefore]

/-- A covered day on or after the first unpublished day is blocked, and the blocker names the
    parameter and that day. -/
theorem eval_pending (s : Schedule α) (day stop : Day)
    (hfirst : s.earliest.first ≤ day) (hstop : s.publishedBefore = some stop) (hday : stop ≤ day) :
    s.eval day = .blocked (.pendingAct s.name stop) := by
  have hnot : ¬ day < s.earliest.first := Int.not_lt.mpr hfirst
  simp [Schedule.eval, Schedule.on, hnot, hstop, hday]

/-- A day on or after the earliest step and before any unpublished day gives the value in force. -/
theorem eval_covered (s : Schedule α) (day : Day)
    (hfirst : s.earliest.first ≤ day) (hpublished : ∀ stop, s.publishedBefore = some stop → day < stop) :
    s.eval day = .value (s.stepOn day).value := by
  have hnot : ¬ day < s.earliest.first := Int.not_lt.mpr hfirst
  cases hstop : s.publishedBefore with
  | none => simp [Schedule.eval, Schedule.on, hnot, hstop]
  | some stop =>
      have hlate : ¬ stop ≤ day := Int.not_le.mpr (hpublished stop hstop)
      simp [Schedule.eval, Schedule.on, hnot, hstop, hlate]

/-- Without a given value, `evalOr` is `eval`. -/
theorem evalOr_none (s : Schedule α) (day : Day) : s.evalOr none day = s.eval day := by
  unfold Schedule.evalOr
  split <;> simp_all

/-- A given value is used on a day whose act is not published. -/
theorem evalOr_pending (s : Schedule α) (givenValue : α) (day stop : Day)
    (hfirst : s.earliest.first ≤ day) (hstop : s.publishedBefore = some stop) (hday : stop ≤ day) :
    s.evalOr (some givenValue) day = .value givenValue := by
  have hnot : ¬ day < s.earliest.first := Int.not_lt.mpr hfirst
  simp [Schedule.evalOr, Schedule.on, hnot, hstop, hday]

/-- A given value is ignored on every day that is not pending: the published value or the
    before-coverage blocker stands. -/
theorem evalOr_not_pending (s : Schedule α) (givenValue : Option α) (day : Day)
    (hnot : ∀ stop, s.on day ≠ .pendingAct stop) :
    s.evalOr givenValue day = s.eval day := by
  unfold Schedule.evalOr
  split
  · next stop _ heq => exact absurd heq (hnot stop)
  · rfl

/-- The sample schedule through `eval` and `evalOr`: value, both blockers, and a given value
    that counts only where the act is pending. -/
theorem eval_sample :
    samplePublished.eval (ymd 2026 12 31) = .value 20 ∧
    samplePublished.eval (ymd 2024 12 31) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    samplePublished.eval (ymd 2027 1 1) = .blocked (.pendingAct "sample" (ymd 2027 1 1)) ∧
    samplePublished.evalOr (some 30) (ymd 2027 1 1) = .value 30 ∧
    samplePublished.evalOr (some 30) (ymd 2026 12 31) = .value 20 ∧
    samplePublished.evalOr (some 30) (ymd 2024 12 31) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.Core
