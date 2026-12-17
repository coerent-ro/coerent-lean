-- ABOUTME: Dated legal parameters: a value, the first day it applies and the act that set it.
-- ABOUTME: Looks a parameter up on a day and says why a day outside the table has no value.

import RoFiscal.Core.Time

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

end RoFiscal.Core
