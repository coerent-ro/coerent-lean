-- ABOUTME: Checks Gemini 4 Neon's independent translation against the corresponding fiscal rule.
-- ABOUTME: Compares the exact results including the rule's limiting cases.

import RoFiscal.L2.Compliance2026_Gold

namespace RoFiscal.L2.Compliance2026_Section_Neon

open RoFiscal.Core RoFiscal.L3.CPFBridge RoFiscal.L2.Compliance2026_Gold

/-- D406 filing schedule for the Assets and Inventories special SAF-T sections
    (Anexa nr. 4 pts. 1, 5, 7–10; Art. 75 CPF; Art. 181 CPC). -/
def neonSectionDeadline (sec : SpecialSaftSection) : Verdict SaftFilingSchedule :=
  let scheduleFrom (rawDeadline : Day) : Verdict SaftFilingSchedule :=
    Core.Verdict.map
      (fun (d : Day) =>
        SaftFilingSchedule.dates { ordinaryDeadline := d, graceDeadline := none })
      (nextWorkingDayVerdict rawDeadline)
  match sec with
  | SpecialSaftSection.assets financialStatementsDeadline =>
      scheduleFrom financialStatementsDeadline
  | SpecialSaftSection.inventoryNotRequested =>
      Verdict.value SaftFilingSchedule.noFilingDue
  | SpecialSaftSection.inventoryRequested requestDay deadline =>
      -- Art. 75 CPF + Art. 181(1) pct. 2 CPC (free days): exclude both
      -- requestDay and the expiration day, so 30 calendar days expire no
      -- earlier than requestDay + 30 + 1.
      let minLawfulDeadline : Day := requestDay + 30 + 1
      if deadline < minLawfulDeadline then
        Verdict.value SaftFilingSchedule.inventoryRequestUnderThirtyDays
      else
        scheduleFrom deadline

theorem assets_agree (d : Day) :
    evalSaftSectionDeadline (.assets d) = neonSectionDeadline (.assets d) := by
  simp only [evalSaftSectionDeadline, neonSectionDeadline, nextWorkingDayVerdict]
  split <;> rfl

theorem no_request_agrees :
    evalSaftSectionDeadline .inventoryNotRequested = neonSectionDeadline .inventoryNotRequested := rfl

theorem inventory_agrees (req due : Int) (h : due ≠ req + 30) :
    evalSaftSectionDeadline (.inventoryRequested req due) =
      neonSectionDeadline (.inventoryRequested req due) := by
  simp only [evalSaftSectionDeadline, neonSectionDeadline, saftStocuriMinNoticeDays]
  have ne : due ≠ req + ((30 : Nat) : Int) := by omega
  simp only [ne, ↓reduceIte]
  by_cases later : req + ((30 : Nat) : Int) ≤ due
  · have beyond : ¬(due < req + 30 + 1) := by omega
    simp only [later, beyond, ↓reduceIte, nextWorkingDayVerdict]
    split <;> rfl
  · have short : due < req + 30 + 1 := by omega
    simp only [later, short, ↓reduceIte]

theorem notice_boundary (req : Int) :
    evalSaftSectionDeadline (.inventoryRequested req (req + 30)) = .blocked (.disputed 40630) ∧
    neonSectionDeadline (.inventoryRequested req (req + 30)) = .value .inventoryRequestUnderThirtyDays := by
  simp [evalSaftSectionDeadline, neonSectionDeadline, saftStocuriMinNoticeDays]
  omega

end RoFiscal.L2.Compliance2026_Section_Neon
