-- ABOUTME: Statutory bridge between Legea nr. 227/2015 (Codul fiscal) and Legea nr. 207/2015 (Codul de procedura fiscala).
-- ABOUTME: Formalizes CPF Arts. 75, 110-111, 154-156, 174-176, 181 with regime-aware deadlines, OPANAF 727/2019 rounding, and exact Rat math.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict

namespace RoFiscal.Procedure.CpfBridge

open RoFiscal.Core

/-! ## 1. Provenance Citations (Pinned from `data/processed/cpf_207_2015.json`) -/

/-- Exact SHA-256 of the raw `legislatie.just.ro` snapshot (`data/raw/legea_207_2015_cpf.html`). -/
def cpfRawSha256 : Nat :=
  0x9f414d06315940faf30c1058bf45f482327b1f7108188d9b6a58c47679ab9ab0

/-- Exact SHA-256 of the pinned `legislatie.just.ro/Public/DetaliiDocument/175630` Codul civil snapshot
    (`data/raw/batch_d/legislatie_just_ro_175630_legea_287_2009_codul_civil.html`, `Legea nr. 287/2009`). -/
def civilCodeRawSha256 : Nat :=
  0xebd475dcbd05b382ce50134b960d25f9d9146af01e7a4d81cdadc21f875e04d0

/-- Exact SHA-256 of `CPF Art. 3` (`id_artA84`, `cpf_207_2015.json`), establishing that where CPF is silent
    the Civil Code and Civil Procedure Code apply (`CPF Art. 3 alin. (2)`). -/
def cpfArt3TextSha : Nat :=
  0x16066d99445312fe20da0e5cd4bec172034967c4a3598dd6958144eb8ef54b82

/-- Exact SHA-256 of verbatim `Codul civil Art. 2534` (`id_artA11789` in
    `data/raw/batch_d/legislatie_just_ro_175630_legea_287_2009_codul_civil.html`, after stripping
    portal `.TAG_COLLAPSED` / `.S_LIT_SHORT` UI spans and collapsing whitespace to single spaces,
    UTF-8 NFC): `"Articolul 2.534 Efectele suspendării prescripţiei (1) ... (2) Prescripţia nu se
    va împlini mai înainte de expirarea unui termen de 6 luni de la data când suspendarea a
    încetat, ..."` (`BUG-11`). -/
def civilCodeArt2534TextSha : Nat :=
  0x43576b990739ae69a4953fd981840fa4168f13fa3e97ec39c8101cb57b4385d7

/-- Latest amendment date recorded in `data/processed/cpf_207_2015.json` metadata (`2026-08-08`). -/
def cpfLatestAmendmentDay : Day :=
  ymd 2026 8 8

/-- Provenance record pinning a Legea nr. 207/2015 (CPF) article to its SHA-256 text digest
    from `data/processed/cpf_207_2015.json`. External comparison against the JSON snapshot is performed
    by the ingestion pipeline; the Lean kernel checks internal format invariants below. -/
structure CpfCite where
  art : Nat
  domId : String
  heading : String
  textSha : Nat
deriving DecidableEq, Repr

/-- Pinned CPF articles formalized in this bridge module (`cpf_207_2015.json`). -/
def cpfCites : List CpfCite := [
  { art := 75
    domId := "id_artA769"
    heading := "Calcularea termenelor"
    textSha := 0xefae75c3e0f3dfff614bcad839e7b4c28efd751f798795e8891363aab2ce4325 },
  { art := 110
    domId := "id_artA1115"
    heading := "Obiectul, termenul si momentul de la care incepe sa curga termenul de prescriptie a dreptului de stabilire a creantelor fiscale"
    textSha := 0xcf9951b898627eaafaf19597999bfc83b1509eceee6a36d9456fd7617464cf5a },
  { art := 111
    domId := "id_artA1122"
    heading := "Intreruperea si suspendarea termenului de prescriptie a dreptului de a stabili creante fiscale"
    textSha := 0xb0bc49c26551a301b603b12eaae646335e5c8c3cb041b48e8138494cb7649a53 },
  { art := 154
    domId := "id_artA1524"
    heading := "Scadenta creantelor fiscale"
    textSha := 0xbcbdb7dc7135bf4acdc4caedeab703a3792a00356c982842280159717d81e915 },
  { art := 155
    domId := "id_artA1535"
    heading := "Prevederi speciale privind scadenta si declararea creantelor fiscale"
    textSha := 0xb973e67a0e241e99f1d05a7c7ce65944589f7445ff3b730c54c2a09a5c2a1086 },
  { art := 156
    domId := "id_artA1541"
    heading := "Termenele de plata"
    textSha := 0x452d42c01698df15b66ea3023672abaf3b42597ec4fc882f8db76311a7f6a3f2 },
  { art := 174
    domId := "id_artA1766"
    heading := "Dobanzi"
    textSha := 0x3a43086572b32763b07765a54682c01c0a1c49b283094b5d5bcfc428fa1641af },
  { art := 175
    domId := "id_artA1776"
    heading := "Dobanzi in cazul impozitelor administrate de organul fiscal central pentru care perioada fiscala este anuala"
    textSha := 0xfd2d28f269aabcfc2d10d23ccc8e783b728c3565efb81ae52cfc7e040cdd9d7b },
  { art := 176
    domId := "id_artA1786"
    heading := "Penalitati de intarziere"
    textSha := 0x10386df57fa8141af13c9ceee4a38b9b6a717803de6e5624249b3e96e7e36e81 },
  { art := 181
    domId := "id_artA1811"
    heading := "Penalitatea de nedeclarare in cazul creantelor fiscale administrate de organul fiscal central"
    textSha := 0xe78260fc2df417402aac8af17253e817ee30279b2b4d83873cfa1854d644fc74 }
]

/-- Internal metadata count check (does not substitute for external JSON digest verification). -/
theorem cpfCites_count : cpfCites.length = 10 := by
  decide +kernel

/-- Internal non-zero digest format check (does not substitute for external JSON digest verification). -/
theorem cpfCites_all_nonzero : cpfCites.all (fun c => decide (c.textSha ≠ 0)) = true := by
  decide +kernel

/-! ## 2. Exact Rat Helpers (Core Lean 4.36.0) -/

theorem ratMin_eq_left_of_le {a b : Rat} (h : a ≤ b) : RatUtil.minRat a b = a := by
  unfold RatUtil.minRat
  simp [h]

private theorem rat_intCast_pos_of_pos {z : Int} (hz : 0 < z) : (0 : Rat) < (z : Rat) := by
  have h : ((0 : Int) : Rat) < (z : Rat) := Rat.intCast_lt_intCast.mpr hz
  exact h

private theorem rat_intCast_nonneg_of_nonneg {z : Int} (hz : 0 ≤ z) : (0 : Rat) ≤ (z : Rat) := by
  have h : ((0 : Int) : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr hz
  exact h

private theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have h : ((0 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  exact h

/-! ## 3. Calendar Arithmetic & Regime-Aware Deadlines (CPF Arts. 75, 154-156 + CF Arts. 41-42, 45, 122 + OUG 153/2020) -/

inductive DayOfWeek where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday
deriving DecidableEq, Repr

/-- Exact day of week from civil `Day` count since `1970-01-01` (Thursday).
    Uses Euclidean modulo (`Int.emod`), so it is total and exact for all `d : Int`. -/
def dayOfWeek (d : Day) : DayOfWeek :=
  match Int.emod (d + 3) 7 with
  | 0 => .monday
  | 1 => .tuesday
  | 2 => .wednesday
  | 3 => .thursday
  | 4 => .friday
  | 5 => .saturday
  | _ => .sunday

theorem dayOfWeek_add_seven (d : Day) : dayOfWeek (d + 7) = dayOfWeek d := by
  unfold dayOfWeek
  have h : Int.emod (d + 7 + 3) 7 = Int.emod (d + 3) 7 := by
    have h1 : d + 7 + 3 = (d + 3) + 7 := by grind
    rw [h1]
    exact Int.add_emod_right (d + 3) 7
  rw [h]

theorem dayOfWeek_epoch : dayOfWeek (ymd 1970 1 1) = .thursday := by decide +kernel
theorem dayOfWeek_2025_01_01 : dayOfWeek (ymd 2025 1 1) = .wednesday := by decide +kernel
theorem dayOfWeek_2025_05_25 : dayOfWeek (ymd 2025 5 25) = .sunday := by decide +kernel
theorem dayOfWeek_2025_12_19 : dayOfWeek (ymd 2025 12 19) = .friday := by decide +kernel
theorem dayOfWeek_2025_12_21 : dayOfWeek (ymd 2025 12 21) = .sunday := by decide +kernel
theorem dayOfWeek_2026_01_01 : dayOfWeek (ymd 2026 1 1) = .thursday := by decide +kernel
theorem dayOfWeek_2026_03_25 : dayOfWeek (ymd 2026 3 25) = .wednesday := by decide +kernel
theorem dayOfWeek_2026_04_25 : dayOfWeek (ymd 2026 4 25) = .saturday := by decide +kernel
theorem dayOfWeek_2026_05_25 : dayOfWeek (ymd 2026 5 25) = .monday := by decide +kernel
theorem dayOfWeek_2026_06_25 : dayOfWeek (ymd 2026 6 25) = .thursday := by decide +kernel
theorem dayOfWeek_2026_07_25 : dayOfWeek (ymd 2026 7 25) = .saturday := by decide +kernel
theorem dayOfWeek_2026_10_25 : dayOfWeek (ymd 2026 10 25) = .sunday := by decide +kernel
theorem dayOfWeek_2026_12_21 : dayOfWeek (ymd 2026 12 21) = .monday := by decide +kernel
theorem dayOfWeek_2027_06_25 : dayOfWeek (ymd 2027 6 25) = .friday := by decide +kernel

def isWeekend (d : Day) : Bool :=
  dayOfWeek d == .saturday || dayOfWeek d == .sunday

def isNonWorkingDay (d : Day) (holidays : List Day) : Bool :=
  isWeekend d || holidays.contains d

/-- Statutory Romanian public holidays for 2025 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    including 6-7 Jan (Legea 52/2023) and Orthodox Easter (2025-04-20) / Pentecost (2025-06-08). -/
def roHolidaysYear1 : List Day := [
  ymd 2025 1 1,   -- Anul Nou (ziua 1)
  ymd 2025 1 2,   -- Anul Nou (ziua 2)
  ymd 2025 1 6,   -- Boboteaza
  ymd 2025 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2025 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2025 4 18,  -- Vinerea Mare
  ymd 2025 4 20,  -- Pastele ortodox (ziua 1)
  ymd 2025 4 21,  -- Pastele ortodox (ziua 2)
  ymd 2025 5 1,   -- Ziua Muncii
  ymd 2025 6 1,   -- Ziua Copilului
  ymd 2025 6 8,   -- Rusalii (ziua 1)
  ymd 2025 6 9,   -- Rusalii (ziua 2)
  ymd 2025 8 15,  -- Adormirea Maicii Domnului
  ymd 2025 11 30, -- Sfantul Andrei
  ymd 2025 12 1,  -- Ziua Nationala a Romaniei
  ymd 2025 12 25, -- Craciunul (ziua 1)
  ymd 2025 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2026 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2026-04-12) and Pentecost (2026-05-31 / 2026-06-01; note 2026-06-01 coincides
    with Ziua Copilului, giving 16 distinct calendar dates). -/
def roHolidaysYear2 : List Day := [
  ymd 2026 1 1,   -- Anul Nou (ziua 1)
  ymd 2026 1 2,   -- Anul Nou (ziua 2)
  ymd 2026 1 6,   -- Boboteaza
  ymd 2026 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2026 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2026 4 10,  -- Vinerea Mare
  ymd 2026 4 12,  -- Pastele ortodox (ziua 1)
  ymd 2026 4 13,  -- Pastele ortodox (ziua 2)
  ymd 2026 5 1,   -- Ziua Muncii
  ymd 2026 5 31,  -- Rusalii (ziua 1)
  ymd 2026 6 1,   -- Ziua Copilului & Rusalii (ziua 2)
  ymd 2026 8 15,  -- Adormirea Maicii Domnului
  ymd 2026 11 30, -- Sfantul Andrei
  ymd 2026 12 1,  -- Ziua Nationala a Romaniei
  ymd 2026 12 25, -- Craciunul (ziua 1)
  ymd 2026 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2027 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2027-05-02) and Pentecost (2027-06-20 / 2027-06-21). -/
def roHolidaysYear3 : List Day := [
  ymd 2027 1 1,   -- Anul Nou (ziua 1)
  ymd 2027 1 2,   -- Anul Nou (ziua 2)
  ymd 2027 1 6,   -- Boboteaza
  ymd 2027 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2027 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2027 4 30,  -- Vinerea Mare
  ymd 2027 5 1,   -- Ziua Muncii
  ymd 2027 5 2,   -- Pastele ortodox (ziua 1)
  ymd 2027 5 3,   -- Pastele ortodox (ziua 2)
  ymd 2027 6 1,   -- Ziua Copilului
  ymd 2027 6 20,  -- Rusalii (ziua 1)
  ymd 2027 6 21,  -- Rusalii (ziua 2)
  ymd 2027 8 15,  -- Adormirea Maicii Domnului
  ymd 2027 11 30, -- Sfantul Andrei
  ymd 2027 12 1,  -- Ziua Nationala a Romaniei
  ymd 2027 12 25, -- Craciunul (ziua 1)
  ymd 2027 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2028 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2028-04-16) and Pentecost (2028-06-04 / 2028-06-05). -/
def roHolidaysYear4 : List Day := [
  ymd 2028 1 1,   -- Anul Nou (ziua 1)
  ymd 2028 1 2,   -- Anul Nou (ziua 2)
  ymd 2028 1 6,   -- Boboteaza
  ymd 2028 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2028 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2028 4 14,  -- Vinerea Mare
  ymd 2028 4 16,  -- Pastele ortodox (ziua 1)
  ymd 2028 4 17,  -- Pastele ortodox (ziua 2)
  ymd 2028 5 1,   -- Ziua Muncii
  ymd 2028 6 1,   -- Ziua Copilului
  ymd 2028 6 4,   -- Rusalii (ziua 1)
  ymd 2028 6 5,   -- Rusalii (ziua 2)
  ymd 2028 8 15,  -- Adormirea Maicii Domnului
  ymd 2028 11 30, -- Sfantul Andrei
  ymd 2028 12 1,  -- Ziua Nationala a Romaniei
  ymd 2028 12 25, -- Craciunul (ziua 1)
  ymd 2028 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2029 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2029-04-08) and Pentecost (2029-05-27 / 2029-05-28). -/
def roHolidaysYear5 : List Day := [
  ymd 2029 1 1,   -- Anul Nou (ziua 1)
  ymd 2029 1 2,   -- Anul Nou (ziua 2)
  ymd 2029 1 6,   -- Boboteaza
  ymd 2029 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2029 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2029 4 6,   -- Vinerea Mare
  ymd 2029 4 8,   -- Pastele ortodox (ziua 1)
  ymd 2029 4 9,   -- Pastele ortodox (ziua 2)
  ymd 2029 5 1,   -- Ziua Muncii
  ymd 2029 5 27,  -- Rusalii (ziua 1)
  ymd 2029 5 28,  -- Rusalii (ziua 2)
  ymd 2029 6 1,   -- Ziua Copilului
  ymd 2029 8 15,  -- Adormirea Maicii Domnului
  ymd 2029 11 30, -- Sfantul Andrei
  ymd 2029 12 1,  -- Ziua Nationala a Romaniei
  ymd 2029 12 25, -- Craciunul (ziua 1)
  ymd 2029 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2030 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2030-04-28) and Pentecost (2030-06-16 / 2030-06-17). -/
def roHolidaysYear6 : List Day := [
  ymd 2030 1 1,   -- Anul Nou (ziua 1)
  ymd 2030 1 2,   -- Anul Nou (ziua 2)
  ymd 2030 1 6,   -- Boboteaza
  ymd 2030 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2030 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2030 4 26,  -- Vinerea Mare
  ymd 2030 4 28,  -- Pastele ortodox (ziua 1)
  ymd 2030 4 29,  -- Pastele ortodox (ziua 2)
  ymd 2030 5 1,   -- Ziua Muncii
  ymd 2030 6 1,   -- Ziua Copilului
  ymd 2030 6 16,  -- Rusalii (ziua 1)
  ymd 2030 6 17,  -- Rusalii (ziua 2)
  ymd 2030 8 15,  -- Adormirea Maicii Domnului
  ymd 2030 11 30, -- Sfantul Andrei
  ymd 2030 12 1,  -- Ziua Nationala a Romaniei
  ymd 2030 12 25, -- Craciunul (ziua 1)
  ymd 2030 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2031 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2031-04-13) and Pentecost (2031-06-01 / 2031-06-02; note 2031-06-01 coincides
    with Ziua Copilului, giving 16 distinct calendar dates). -/
def roHolidaysYear7 : List Day := [
  ymd 2031 1 1,   -- Anul Nou (ziua 1)
  ymd 2031 1 2,   -- Anul Nou (ziua 2)
  ymd 2031 1 6,   -- Boboteaza
  ymd 2031 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2031 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2031 4 11,  -- Vinerea Mare
  ymd 2031 4 13,  -- Pastele ortodox (ziua 1)
  ymd 2031 4 14,  -- Pastele ortodox (ziua 2)
  ymd 2031 5 1,   -- Ziua Muncii
  ymd 2031 6 1,   -- Ziua Copilului & Rusalii (ziua 1)
  ymd 2031 6 2,   -- Rusalii (ziua 2)
  ymd 2031 8 15,  -- Adormirea Maicii Domnului
  ymd 2031 11 30, -- Sfantul Andrei
  ymd 2031 12 1,  -- Ziua Nationala a Romaniei
  ymd 2031 12 25, -- Craciunul (ziua 1)
  ymd 2031 12 26  -- Craciunul (ziua 2)
]

/-- Statutory Romanian public holidays for 2032 under Legea nr. 53/2003 (Codul muncii) Art. 139 alin. (1),
    with Orthodox Easter (2032-05-02) and Pentecost (2032-06-20 / 2032-06-21). -/
def roHolidaysYear8 : List Day := [
  ymd 2032 1 1,   -- Anul Nou (ziua 1)
  ymd 2032 1 2,   -- Anul Nou (ziua 2)
  ymd 2032 1 6,   -- Boboteaza
  ymd 2032 1 7,   -- Sfantul Ioan Botezatorul
  ymd 2032 1 24,  -- Ziua Unirii Principatelor Romane
  ymd 2032 4 30,  -- Vinerea Mare
  ymd 2032 5 1,   -- Ziua Muncii
  ymd 2032 5 2,   -- Pastele ortodox (ziua 1)
  ymd 2032 5 3,   -- Pastele ortodox (ziua 2)
  ymd 2032 6 1,   -- Ziua Copilului
  ymd 2032 6 20,  -- Rusalii (ziua 1)
  ymd 2032 6 21,  -- Rusalii (ziua 2)
  ymd 2032 8 15,  -- Adormirea Maicii Domnului
  ymd 2032 11 30, -- Sfantul Andrei
  ymd 2032 12 1,  -- Ziua Nationala a Romaniei
  ymd 2032 12 25, -- Craciunul (ziua 1)
  ymd 2032 12 26  -- Craciunul (ziua 2)
]

def roHolidaysTwoYearSpan : List Day :=
  roHolidaysYear1 ++ roHolidaysYear2

def roHolidaysThreeYearSpan : List Day :=
  roHolidaysYear1 ++ roHolidaysYear2 ++ roHolidaysYear3

/-- Combined statutory Romanian public holidays for 2025-2032 (Codul muncii Art. 139 alin. (1)),
    covering the full 5-year prescription horizon through FY 2026 -> 2032. -/
def roHolidaysFullSpan : List Day :=
  roHolidaysYear1 ++ roHolidaysYear2 ++ roHolidaysYear3 ++
  roHolidaysYear4 ++ roHolidaysYear5 ++ roHolidaysYear6 ++
  roHolidaysYear7 ++ roHolidaysYear8

/-- Structurally terminating forward-roll helper (CPF Art. 75 + CPC Art. 181 alin. (2)). -/
def nextWorkingDayAux : Nat → Day → List Day → Day
  | 0, d, _ => d
  | fuel + 1, d, holidays =>
      if isNonWorkingDay d holidays then
        nextWorkingDayAux fuel (d + 1) holidays
      else
        d

/-- Rolls a non-working day (weekend or statutory holiday) forward to the first working day.
    Fuel `2 * holidays.length + 7` strictly exceeds any possible contiguous block of holidays and weekends. -/
def nextWorkingDay (d : Day) (holidays : List Day) : Day :=
  nextWorkingDayAux (2 * holidays.length + 7) d holidays

/-- Structurally terminating backward-roll helper (CPF Art. 155 alin. (2) for 21 December). -/
def prevWorkingDayAux : Nat → Day → List Day → Day
  | 0, d, _ => d
  | fuel + 1, d, holidays =>
      if isNonWorkingDay d holidays then
        prevWorkingDayAux fuel (d - 1) holidays
      else
        d

/-- Rolls a non-working day backward to the last preceding working day (CPF Art. 155 alin. (2)). -/
def prevWorkingDay (d : Day) (holidays : List Day) : Day :=
  prevWorkingDayAux (2 * holidays.length + 7) d holidays

theorem nextWorkingDayAux_ge : ∀ (fuel : Nat) (d : Day) (holidays : List Day),
    d ≤ nextWorkingDayAux fuel d holidays
  | 0, d, _ => by
      simp [nextWorkingDayAux]
  | fuel + 1, d, holidays => by
      simp only [nextWorkingDayAux]
      split
      · have ih := nextWorkingDayAux_ge fuel (d + 1) holidays
        grind
      · exact Int.le_refl d

/-- A forward-rolled statutory deadline is never earlier than the nominal due date. -/
theorem nextWorkingDay_ge (d : Day) (holidays : List Day) :
    d ≤ nextWorkingDay d holidays :=
  nextWorkingDayAux_ge (2 * holidays.length + 7) d holidays

/-- A working day is unchanged by `nextWorkingDay`. -/
theorem nextWorkingDay_working_eq (d : Day) (holidays : List Day)
    (h : isNonWorkingDay d holidays = false) :
    nextWorkingDay d holidays = d := by
  unfold nextWorkingDay
  have hf : 2 * holidays.length + 7 = (2 * holidays.length + 6) + 1 := by omega
  rw [hf]
  simp [nextWorkingDayAux, h]

theorem prevWorkingDayAux_le : ∀ (fuel : Nat) (d : Day) (holidays : List Day),
    prevWorkingDayAux fuel d holidays ≤ d
  | 0, d, _ => by
      simp [prevWorkingDayAux]
  | fuel + 1, d, holidays => by
      simp only [prevWorkingDayAux]
      split
      · have ih := prevWorkingDayAux_le fuel (d - 1) holidays
        grind
      · exact Int.le_refl d

/-- A backward-rolled Art. 155(2) deadline is never later than 21 December. -/
theorem prevWorkingDay_le (d : Day) (holidays : List Day) :
    prevWorkingDay d holidays ≤ d :=
  prevWorkingDayAux_le (2 * holidays.length + 7) d holidays

/-- A working day is unchanged by `prevWorkingDay`. -/
theorem prevWorkingDay_working_eq (d : Day) (holidays : List Day)
    (h : isNonWorkingDay d holidays = false) :
    prevWorkingDay d holidays = d := by
  unfold prevWorkingDay
  have hf : 2 * holidays.length + 7 = (2 * holidays.length + 6) + 1 := by omega
  rw [hf]
  simp [prevWorkingDayAux, h]

/-- Earliest calendar day covered by `roHolidaysFullSpan` (`2025-01-01`), also the first day the corpus
    holds dated law text for. An earlier day answers `beforeCoverage` with this day. -/
def holidayTableMinDay : Day := ymd 2025 1 1

/-- Latest calendar day covered by `roHolidaysFullSpan` (`2032-12-31`).
    Dates rolling onto or beyond `2033-01-01` cannot be reliably classified as working days
    without a verified post-2032 Romanian statutory holiday table (Codul muncii Art. 139 alin. (1)). -/
def holidayTableMaxDay : Day := ymd 2032 12 31

/-- Why a day outside `[2025-01-01, 2032-12-31]` has no working-day answer: a day before the table answers
    `beforeCoverage 2025-01-01`; a day after it blocks with `.missing [.historicalText 139 1]`
    (Codul muncii Art. 139 alin. (1) public holiday calendar). -/
def holidayTableBlocker (beforeTable : Bool) : Blocker :=
  if beforeTable then .beforeCoverage holidayTableMinDay else .missing [.historicalText 139 1]

/-- Range-guarded forward-roll helper (Opus C-7r): blocks with `holidayTableBlocker` whenever the input day
    or its forward-rolled working day falls outside `[2025-01-01, 2032-12-31]`. -/
def evalNextWorkingDayVerdict (d : Day) (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  let rolled := nextWorkingDay d holidays
  if d < holidayTableMinDay || holidayTableMaxDay < d || holidayTableMaxDay < rolled then
    .blocked (holidayTableBlocker (d < holidayTableMinDay))
  else
    .value rolled

/-- Range-guarded backward-roll helper (CPF Art. 155(2) + Opus C-7r): blocks with `holidayTableBlocker`
    whenever the input day or its backward-rolled working day falls outside `[2025-01-01, 2032-12-31]`. -/
def evalPrevWorkingDayVerdict (d : Day) (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  let rolled := prevWorkingDay d holidays
  if d < holidayTableMinDay || holidayTableMaxDay < d || rolled < holidayTableMinDay then
    .blocked (holidayTableBlocker (d < holidayTableMinDay || rolled < holidayTableMinDay))
  else
    .value rolled

/-- Universal C-7r guard: any date strictly after `2032-12-31` is blocked rather than silently
    rolled against an empty post-2032 holiday table. -/
theorem nextWorkingDayVerdict_blocked_past_2032 (d : Day) (holidays : List Day := roHolidaysFullSpan)
    (h : holidayTableMaxDay < d) :
    evalNextWorkingDayVerdict d holidays = .blocked (.missing [.historicalText 139 1]) := by
  have hlt : holidayTableMinDay < holidayTableMaxDay := by decide +kernel
  have hmin : ¬ d < holidayTableMinDay := fun h' => Int.lt_irrefl d (Int.lt_trans h' (Int.lt_trans hlt h))
  unfold evalNextWorkingDayVerdict holidayTableBlocker
  simp [h, hmin]

/-- Universal lower-bound guard: any date strictly before `2025-01-01` answers `beforeCoverage 2025-01-01`
    rather than being rolled against a holiday table the corpus does not date. -/
theorem nextWorkingDayVerdict_before_coverage (d : Day) (holidays : List Day := roHolidaysFullSpan)
    (h : d < holidayTableMinDay) :
    evalNextWorkingDayVerdict d holidays = .blocked (.beforeCoverage holidayTableMinDay) := by
  unfold evalNextWorkingDayVerdict holidayTableBlocker
  simp [h]

/-- `CPF Art. 75` + `CPC Art. 181(1) pct. 2` & `(2)` free-day rule for day-counted deadlines:
    excludes both the starting day and the terminal day (`baseDay + n + 1`), then rolls forward
    to the next working day via `evalNextWorkingDayVerdict`.
    Coverage is checked on the target day only; use `cpcFreeDaysDeadlineVerdict` when a
    communication day before `2025-01-01` must also be rejected as `beforeCoverage`. -/
def freeDaysDeadline (baseDay : Day) (n : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  evalNextWorkingDayVerdict (baseDay + ((n + 1 : Nat) : Int)) holidays

/-- Holiday-table-guarded `Verdict` free-day deadline (`CPF Art. 75` + `CPC Art. 181(1) pct. 2` & `(2)`):
    the period runs from `commDay`, so a communication before `2025-01-01` answers `beforeCoverage 2025-01-01`
    even when `commDay + freeDays + 1` falls inside `[2025-01-01, 2032-12-31]`. -/
def cpcFreeDaysDeadlineVerdict (commDay : Day) (freeDays : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  if commDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else evalNextWorkingDayVerdict (commDay + (freeDays : Int) + 1) holidays

/-- When the anchor day is within coverage (`2025-01-01` or later), the two free-day deadline
    operators agree identically. -/
theorem cpcFreeDaysDeadlineVerdict_eq_freeDaysDeadline_of_covered
    (d : Day) (n : Nat) (holidays : List Day := roHolidaysFullSpan)
    (hcov : holidayTableMinDay ≤ d) :
    cpcFreeDaysDeadlineVerdict d n holidays = freeDaysDeadline d n holidays := by
  have hnot : ¬ d < holidayTableMinDay := Int.not_lt.mpr hcov
  have hadd : d + (n : Int) + 1 = d + ((n + 1 : Nat) : Int) := by grind
  unfold cpcFreeDaysDeadlineVerdict freeDaysDeadline
  simp [hnot, hadd]

/-- Concrete witness of the guard distinction: a communication on `2024-12-20` with 30 free days
    is rejected as `beforeCoverage` by `cpcFreeDaysDeadlineVerdict` while `freeDaysDeadline` rolls
    the target day (`2025-01-20`) directly. -/
theorem freeDaysDeadline_vs_cpcFreeDaysDeadlineVerdict_pre2025 :
    freeDaysDeadline (ymd 2024 12 20) 30 = .value (ymd 2025 1 20) ∧
    cpcFreeDaysDeadlineVerdict (ymd 2024 12 20) 30 = .blocked (.beforeCoverage holidayTableMinDay) := by
  decide +kernel

/-- Advances `d` by `n` Romanian working days: the trigger day `d` is excluded, and each step lands
    on the first working day strictly after the previous day. -/
def addWorkingDays (d : Day) (n : Nat) (holidays : List Day) : Day :=
  match n with
  | 0 => d
  | k + 1 => addWorkingDays (nextWorkingDay (d + 1) holidays) k holidays

/-- Universal lower bound: advancing by `n` working days moves forward by at least `n` calendar days. -/
protected theorem addWorkingDays_ge : ∀ (n : Nat) (d : Day) (holidays : List Day),
    d + (n : Int) ≤ addWorkingDays d n holidays
  | 0, _, _ => by simp [addWorkingDays]
  | k + 1, d, holidays => by
      simp only [addWorkingDays]
      have hstep : d + 1 ≤ nextWorkingDay (d + 1) holidays := nextWorkingDay_ge (d + 1) holidays
      have ih := RoFiscal.Procedure.CpfBridge.addWorkingDays_ge k (nextWorkingDay (d + 1) holidays) holidays
      grind

/-- Range-guarded working-day addition over `roHolidaysFullSpan` (`[2025-01-01, 2032-12-31]`):
    a start before `2025-01-01` answers `beforeCoverage 2025-01-01`; a start or computed deadline after
    `2032-12-31` blocks with `.missing [.historicalText 139 1]`. Qualified (`protected`) to avoid
    colliding with local article helpers when `RoFiscal.Procedure.CpfBridge` is opened unqualified. -/
protected def addWorkingDaysVerdict (d : Day) (n : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  let res := addWorkingDays d n holidays
  if d < holidayTableMinDay || holidayTableMaxDay < res then
    .blocked (holidayTableBlocker (d < holidayTableMinDay))
  else
    .value res

/-- Because `d ≤ addWorkingDays d n holidays`, an explicit upper-bound check on `d` is redundant
    and yields the exact same verdict for every `d`, `n`, and `holidays`. -/
protected theorem addWorkingDaysVerdict_eq_with_start_upper_check
    (d : Day) (n : Nat) (holidays : List Day := roHolidaysFullSpan) :
    RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d n holidays =
      let res := addWorkingDays d n holidays
      if d < holidayTableMinDay || holidayTableMaxDay < d || holidayTableMaxDay < res then
        .blocked (holidayTableBlocker (d < holidayTableMinDay))
      else
        .value res := by
  have hge := RoFiscal.Procedure.CpfBridge.addWorkingDays_ge n d holidays
  unfold RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict
  dsimp only
  have hcond : (d < holidayTableMinDay || holidayTableMaxDay < addWorkingDays d n holidays) =
      (d < holidayTableMinDay || holidayTableMaxDay < d || holidayTableMaxDay < addWorkingDays d n holidays) := by
    by_cases h1 : d < holidayTableMinDay
    · simp [h1]
    · by_cases h2 : holidayTableMaxDay < d
      · have h3 : holidayTableMaxDay < addWorkingDays d n holidays := by grind
        simp [h1, h2, h3]
      · simp [h1, h2]
  rw [hcond]

protected theorem addWorkingDaysVerdict_before_coverage (d : Day) (n : Nat)
    (holidays : List Day := roHolidaysFullSpan) (h : d < holidayTableMinDay) :
    RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d n holidays = .blocked (.beforeCoverage holidayTableMinDay) := by
  unfold RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict holidayTableBlocker
  simp [h]

protected theorem addWorkingDaysVerdict_blocked_overflow_2032 (d : Day) (n : Nat)
    (holidays : List Day := roHolidaysFullSpan)
    (hd : holidayTableMinDay ≤ d) (h : holidayTableMaxDay < d + (n : Int)) :
    RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict d n holidays = .blocked (.missing [.historicalText 139 1]) := by
  unfold RoFiscal.Procedure.CpfBridge.addWorkingDaysVerdict
  have hge := RoFiscal.Procedure.CpfBridge.addWorkingDays_ge n d holidays
  have hover : holidayTableMaxDay < addWorkingDays d n holidays := by grind
  have hmin : ¬ d < holidayTableMinDay := Int.not_lt.mpr hd
  unfold holidayTableBlocker
  simp [hover, hmin]

/-- Central-budget statutory deadline roll (`CPF Art. 155(2)` + `CPF Art. 75` + `CPC Art. 181(2)`):
    - Any central-budget liability whose nominal due date falls on 25 December is pulled back to
      21 December, or to the previous working day if 21 December is non-working (`evalPrevWorkingDayVerdict`).
    - All other due dates roll forward to the next working day (`evalNextWorkingDayVerdict`). -/
def centralBudgetEffectiveDeadline (nominalDay : Day)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  let (y, m, dom) := Core.dayToYmd nominalDay
  if m == 12 && dom == 25 then
    evalPrevWorkingDayVerdict (ymd y 12 21) holidays
  else
    evalNextWorkingDayVerdict nominalDay holidays

/-- Kernel regressions for `centralBudgetEffectiveDeadline` (`CPF Art. 155(2)`):
    - 2025-12-25 pulls back to 2025-12-21 (Sunday) -> 2025-12-19 (Friday).
    - 2026-12-25 pulls back to 2026-12-21 (Monday). -/
theorem centralBudgetEffectiveDeadline_dec25_2025_2026 :
    centralBudgetEffectiveDeadline (ymd 2025 12 25) = .value (ymd 2025 12 19) ∧
    centralBudgetEffectiveDeadline (ymd 2026 12 25) = .value (ymd 2026 12 21) := by
  decide +kernel

/-- CPF-integrated monthly 25th payment/filing deadline (`CPF Art. 155(2)`, `CPF Art. 75`,
    `CPC Art. 181(2)`):
    - For November (`month == 11`): December 21 (or previous working day if non-working) per `CPF Art. 155(2)`.
    - For December (`month == 12`): January 25 of `year + 1` rolled to next working day.
    - For all other months: 25th of `month + 1` rolled to next working day. -/
def following25WorkingDay (year month : Nat) : Verdict Day :=
  if month == 11 then evalPrevWorkingDayVerdict (ymd (year : Int) 12 21)
  else if month == 12 then evalNextWorkingDayVerdict (ymd ((year + 1 : Nat) : Int) 1 25)
  else evalNextWorkingDayVerdict (ymd (year : Int) (month + 1) 25)

/-- Statutory D100 filing & payment regime selector (CPF Arts. 154-155, CF Arts. 41(1), 41(8), 56(1), OUG 153/2020 Arts. I(13), VI).
    Selecting the tax claim & payment system BEFORE rolling the date prevents conflating Q4 micro
    (25 June of Y+1 for 2021-2025 under OUG 153/2020 Art. VI, reverting to 25 Jan of Y+1 from FY 2026+),
    Art. 41(1) quarterly profit tax (Q1-Q3 only, Q4 definitivated with D101 under Art. 42),
    Art. 41(8) Q4 profit-tax advance (21 Dec of Y, rolled backward), and regular quarterly Q4 (25 Jan of Y+1). -/
inductive D100Regime where
  | microOug153_2020         -- Microenterprise under OUG 153/2020 Art. I(13)(b) & Art. VI (2021-2025 sunset): Q4 -> 25 June of Y+1 for 2021-2025; reverts to CF Art. 56(1) 25 Jan of Y+1 from FY 2026+
  | profitTaxQuarterlyArt41_1 -- Ordinary quarterly profit-tax regime (CF Art. 41(1)): Q1-Q3 Apr/Jul/Oct 25; NO Q4 D100 (`none`, definitivated with annual D101 under Art. 42)
  | profitAdvanceArt41_8     -- Ordinary calendar-year profit-tax quarterly advance (CF Art. 41(8) + CPF Art. 155(2)): Q4 -> 21 Dec of Y (rolled backward)
  | regularQuarterly         -- Quarterly D100 declarations WITH a Q4 D100 due 25 Jan of Y+1 (e.g., FY 2026+ microenterprise under CF Art. 56(1)); NOT for Art. 41(1) quarterly profit tax (use `profitTaxQuarterlyArt41_1`)
  | monthlyWithholding       -- Monthly D100 (e.g., dividends/withholding): 25th of following month; Nov -> 21 Dec of Y (rolled backward, CPF Art. 155(2))
deriving DecidableEq, Repr

/-- Typed calendar quarter (`Q1`..`Q4`), making out-of-range quarters unrepresentable when used directly. -/
inductive Quarter where
  | q1
  | q2
  | q3
  | q4
deriving DecidableEq, Repr

def Quarter.toNat : Quarter → Nat
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3
  | .q4 => 4

/-- Regime-aware D100 due date (returns `none` for invalid periods or when no Q4 D100 exists):
    - `microOug153_2020`: `period ∈ {1,2,3,4}`; Q4 due 25 June of `taxYear + 1` ONLY for `2021 ≤ taxYear ≤ 2025`
      (OUG 153/2020 Art. I(13)(b) & Art. VI sunset), reverting to CF Art. 56(1) 25 Jan of `taxYear + 1` for `taxYear ≥ 2026`.
    - `profitTaxQuarterlyArt41_1`: `period ∈ {1,2,3}` due Apr/Jul/Oct 25; `period = 4` returns `none`
      (CF Art. 41(1): Q4 profit tax is definitivated with annual D101 under Art. 42).
    - `profitAdvanceArt41_8`: `period ∈ {1,2,3,4}`; Q4 due 21 December of `taxYear` rolled BACKWARD (CF Art. 41(8) + CPF Art. 155(2)).
    - `regularQuarterly`: `period ∈ {1,2,3,4}`; applies to quarterly declarations WITH a Q4 D100 (such as FY 2026+ micro Art. 56(1)): Q1-Q3 Apr/Jul/Oct 25, Q4 Jan 25 of `taxYear + 1`, rolled forward.
    - `monthlyWithholding`: `period ∈ {1..12}`; Nov due 21 Dec of `taxYear` rolled BACKWARD, Dec due Jan 25 of `taxYear + 1` rolled forward,
      months 1-10 due 25th of following month rolled forward. -/
def d100DueDateForRegime (regime : D100Regime) (taxYear : Int) (period : Nat) (holidays : List Day) : Option Day :=
  match regime with
  | .microOug153_2020 =>
      match period with
      | 1 => some (nextWorkingDay (ymd taxYear 4 25) holidays)
      | 2 => some (nextWorkingDay (ymd taxYear 7 25) holidays)
      | 3 => some (nextWorkingDay (ymd taxYear 10 25) holidays)
      | 4 =>
          if 2021 ≤ taxYear && taxYear ≤ 2025 then -- statutory-date: OUG nr. 153/2020 Art. I(13), Art. VI
            some (nextWorkingDay (ymd (taxYear + 1) 6 25) holidays)
          else
            some (nextWorkingDay (ymd (taxYear + 1) 1 25) holidays)
      | _ => none
  | .profitTaxQuarterlyArt41_1 =>
      match period with
      | 1 => some (nextWorkingDay (ymd taxYear 4 25) holidays)
      | 2 => some (nextWorkingDay (ymd taxYear 7 25) holidays)
      | 3 => some (nextWorkingDay (ymd taxYear 10 25) holidays)
      | _ => none
  | .profitAdvanceArt41_8 =>
      match period with
      | 1 => some (nextWorkingDay (ymd taxYear 4 25) holidays)
      | 2 => some (nextWorkingDay (ymd taxYear 7 25) holidays)
      | 3 => some (nextWorkingDay (ymd taxYear 10 25) holidays)
      | 4 => some (prevWorkingDay (ymd taxYear 12 21) holidays)
      | _ => none
  | .regularQuarterly =>
      match period with
      | 1 => some (nextWorkingDay (ymd taxYear 4 25) holidays)
      | 2 => some (nextWorkingDay (ymd taxYear 7 25) holidays)
      | 3 => some (nextWorkingDay (ymd taxYear 10 25) holidays)
      | 4 => some (nextWorkingDay (ymd (taxYear + 1) 1 25) holidays)
      | _ => none
  | .monthlyWithholding =>
      if period == 11 then
        some (prevWorkingDay (ymd taxYear 12 21) holidays)
      else if period == 12 then
        some (nextWorkingDay (ymd (taxYear + 1) 1 25) holidays)
      else if 1 ≤ period && period ≤ 10 then
        some (nextWorkingDay (ymd taxYear (period + 1) 25) holidays)
      else
        none

/-- Monthly D100 filing & payment due date (delegates to `d100DueDateForRegime .monthlyWithholding`);
    returns `none` for invalid months outside `1..12`. -/
def d100MonthlyDueDate (taxYear : Int) (taxMonth : Nat) (holidays : List Day) : Option Day :=
  d100DueDateForRegime .monthlyWithholding taxYear taxMonth holidays

/-- Regular quarterly D100 due date (delegates to `d100DueDateForRegime .regularQuarterly`);
    applies to quarterly declarations WITH a Q4 D100 (such as FY 2026+ microenterprise under CF Art. 56(1)),
    returning `none` for invalid quarters outside `1..4`. For Art. 41(1) ordinary quarterly profit tax (no Q4 D100),
    microenterprises under OUG 153/2020 (2021-2025), or Art. 41(8) profit-tax advances, use `d100DueDateForRegime`. -/
def d100QuarterlyDueDate (taxYear : Int) (quarter : Nat) (holidays : List Day) : Option Day :=
  d100DueDateForRegime .regularQuarterly taxYear quarter holidays

/-- Annual D101 corporate profit-tax due date for ordinary calendar-year filers:
    - FY 2026+ (`2026 ≤ taxYear`): **25 June of `taxYear + 1`** per Fiscal Code Art. 42(1) and Art. 45(21^4)
      (the statutory FY 2026 amendment applies regardless of the pre-2026 OUG 153/2020 flag).
    - Pre-2026 years (`taxYear < 2026`, e.g., FY 2025):
      - `underOUG153 = true` (DEFAULT — ordinary profit-tax payers under OUG 153/2020 Art. I(1),(13)(a)): 25 June of `taxYear + 1`.
      - `underOUG153 = false` (BNR/ASF-regulated taxpayers excluded by OUG 153/2020 Art. I(3)): 25 March of `taxYear + 1`.
    Scope: ordinary calendar-year filers; modified fiscal years follow Art. 42(2) (`d101ModifiedYearDueDate`)
    and special taxpayers (NGOs, agriculture, liquidation) follow Art. 41(5),(16)-(17). -/
def d101AnnualDueDate (taxYear : Int) (underOug153 : Bool := true)
    (holidays : List Day := roHolidaysFullSpan) : Day :=
  let nominal :=
    if 2026 ≤ taxYear then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 12, Art. 10(2) (Art. 42(1))
      ymd (taxYear + 1) 6 25
    else if underOug153 then
      ymd (taxYear + 1) 6 25
    else
      ymd (taxYear + 1) 3 25
  nextWorkingDay nominal holidays

/-- Annual D101 due date for a modified fiscal year closing in `(closeYear, closeMonth)` under Fiscal Code Art. 42(2)
    and CPF Art. 155(2): 25th of the sixth month following fiscal-year close rolled forward if non-working, EXCEPT when
    the 6th month is December (`closeMonth = 6`, nominal 25 December), in which case CPF Art. 155(2) pulls the central-budget
    deadline BACKWARD to 21 December (or the last preceding working day if 21 December is non-working).
    Returns `none` if `closeMonth ∉ {1..12}`. -/
def d101ModifiedYearDueDate (closeYear : Int) (closeMonth : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Option Day :=
  if 1 ≤ closeMonth && closeMonth ≤ 12 then
    let totalMonths := closeMonth + 6
    let (dueY, dueM) :=
      if totalMonths ≤ 12 then (closeYear, totalMonths)
      else (closeYear + 1, totalMonths - 12)
    if dueM == 12 then
      some (prevWorkingDay (ymd dueY 12 21) holidays)
    else
      some (nextWorkingDay (ymd dueY dueM 25) holidays)
  else
    none

/-- Annual D212 (Declaratia unica) due date (Codul fiscal Art. 122(3)): 25 May of `incomeYear + 1`. -/
def d212AnnualDueDate (incomeYear : Int) (holidays : List Day) : Day :=
  nextWorkingDay (ymd (incomeYear + 1) 5 25) holidays

/-- Payment deadline for specified tax assessment decisions (`decizii de impunere` for assessed differences
    and accessories) under CPF Art. 156 alin. (1):
    - Communication day 1..15 -> 5th of following month (inclusive, rolled forward via Art. 75).
    - Communication day 16..31 -> 20th of following month (inclusive, rolled forward via Art. 75).
    Returns `none` if `(commYear, commMonth, commDay)` is not a valid civil date.
    Scope: applies to CPF Art. 156(1) assessed differences/accessories and, correspondingly under Art. 156(2),
    to Art. 26 joint-liability decisions, Art. 100 decisions (absent another statutory term), tax-authority
    assessment decisions based on corrective returns, and Art. 107 decisions for already-matured obligations;
    excludes Art. 156(3) installment decisions (governed by the installment schedule) and Art. 156(4)
    taxpayer-self-assessed corrective returns (due on the filing date). -/
def assessmentDecisionDueDate (commYear : Int) (commMonth commDay : Nat) (holidays : List Day) : Option Day :=
  if validDate commYear commMonth commDay then
    let (nextY, nextM) := if commMonth == 12 then (commYear + 1, 1) else (commYear, commMonth + 1)
    let dueDayNum := if commDay ≤ 15 then 5 else 20
    some (nextWorkingDay (ymd nextY nextM dueDayNum) holidays)
  else
    none

/-- Range-guarded Verdict entrypoint for regime-aware D100 due dates (Opus C-7r, C-2, C-3):
    blocks with `.missing [.historicalText 139 1]` whenever the nominal or rolled due date falls
    outside `[2025-01-01, 2032-12-31]`; returns `.value none` for invalid periods or when no Q4 D100 exists
    (`.profitTaxQuarterlyArt41_1` period 4). -/
def d100DueDateForRegimeVerdict (regime : D100Regime) (taxYear : Int) (period : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict (Option Day) :=
  match regime with
  | .microOug153_2020 =>
      match period with
      | 1 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 4 25) holidays)
      | 2 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 7 25) holidays)
      | 3 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 10 25) holidays)
      | 4 =>
          if 2021 ≤ taxYear && taxYear ≤ 2025 then -- statutory-date: OUG nr. 153/2020 Art. I(13), Art. VI
            Core.Verdict.map some (evalNextWorkingDayVerdict (ymd (taxYear + 1) 6 25) holidays)
          else
            Core.Verdict.map some (evalNextWorkingDayVerdict (ymd (taxYear + 1) 1 25) holidays)
      | _ => .value none
  | .profitTaxQuarterlyArt41_1 =>
      match period with
      | 1 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 4 25) holidays)
      | 2 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 7 25) holidays)
      | 3 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 10 25) holidays)
      | _ => .value none
  | .profitAdvanceArt41_8 =>
      match period with
      | 1 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 4 25) holidays)
      | 2 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 7 25) holidays)
      | 3 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 10 25) holidays)
      | 4 => Core.Verdict.map some (evalPrevWorkingDayVerdict (ymd taxYear 12 21) holidays)
      | _ => .value none
  | .regularQuarterly =>
      match period with
      | 1 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 4 25) holidays)
      | 2 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 7 25) holidays)
      | 3 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear 10 25) holidays)
      | 4 => Core.Verdict.map some (evalNextWorkingDayVerdict (ymd (taxYear + 1) 1 25) holidays)
      | _ => .value none
  | .monthlyWithholding =>
      if period == 11 then
        Core.Verdict.map some (evalPrevWorkingDayVerdict (ymd taxYear 12 21) holidays)
      else if period == 12 then
        Core.Verdict.map some (evalNextWorkingDayVerdict (ymd (taxYear + 1) 1 25) holidays)
      else if 1 ≤ period && period ≤ 10 then
        Core.Verdict.map some (evalNextWorkingDayVerdict (ymd taxYear (period + 1) 25) holidays)
      else
        .value none

/-- Range-guarded Verdict entrypoint for D100 due dates (defaults to `.monthlyWithholding` and
    `roHolidaysFullSpan`, so `d100DueDateVerdict 2033 3` checks March 2033 D100). -/
def d100DueDateVerdict (taxYear : Int) (period : Nat)
    (regime : D100Regime := .monthlyWithholding)
    (holidays : List Day := roHolidaysFullSpan) : Verdict (Option Day) :=
  d100DueDateForRegimeVerdict regime taxYear period holidays

/-- Range-guarded Verdict entrypoint for annual D101 due dates (Opus C-7r & C-4):
    defaults to `underOUG153 := true` (ordinary profit-tax taxpayers under OUG 153/2020 Art. I(1),(13)(a),
    giving `2026-06-25` for FY 2025; BNR/ASF-regulated taxpayers pass `underOUG153 := false` -> `2026-03-25`).
    Blocks with `.missing [.historicalText 139 1]` whenever the nominal or rolled due date falls
    outside `[2025-01-01, 2032-12-31]`. -/
def d101DueDateVerdict (taxYear : Int) (underOug153 : Bool := true)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  let nominal :=
    if 2026 ≤ taxYear then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 12, Art. 10(2) (Art. 42(1))
      ymd (taxYear + 1) 6 25
    else if underOug153 then
      ymd (taxYear + 1) 6 25
    else
      ymd (taxYear + 1) 3 25
  evalNextWorkingDayVerdict nominal holidays

/-- Range-guarded Verdict entrypoint for Art. 42(2) modified fiscal year D101 due dates (with CPF Art. 155(2)
    21 December backward roll whenever the 6th month following fiscal-year close is December). -/
def d101ModifiedYearDueDateVerdict (closeYear : Int) (closeMonth : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict (Option Day) :=
  if 1 ≤ closeMonth && closeMonth ≤ 12 then
    let totalMonths := closeMonth + 6
    let (dueY, dueM) :=
      if totalMonths ≤ 12 then (closeYear, totalMonths)
      else (closeYear + 1, totalMonths - 12)
    if dueM == 12 then
      Core.Verdict.map some (evalPrevWorkingDayVerdict (ymd dueY 12 21) holidays)
    else
      Core.Verdict.map some (evalNextWorkingDayVerdict (ymd dueY dueM 25) holidays)
  else
    .value none

/-- Range-guarded Verdict entrypoint for annual D212 due dates (Opus C-7r):
    blocks with `.missing [.historicalText 139 1]` whenever the nominal or rolled due date falls
    outside `[2025-01-01, 2032-12-31]`. -/
def d212AnnualDueDateVerdict (incomeYear : Int)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  evalNextWorkingDayVerdict (ymd (incomeYear + 1) 5 25) holidays

/-- Range-guarded Verdict entrypoint for CPF Art. 156(1) assessment decision due dates (Opus C-7r):
    blocks with `.missing [.historicalText 139 1]` whenever the nominal or rolled due date falls
    outside `[2025-01-01, 2032-12-31]`; returns `.value none` for invalid civil dates. -/
def assessmentDecisionDueDateVerdict (commYear : Int) (commMonth commDay : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict (Option Day) :=
  if validDate commYear commMonth commDay then
    let (nextY, nextM) := if commMonth == 12 then (commYear + 1, 1) else (commYear, commMonth + 1)
    let dueDayNum := if commDay ≤ 15 then 5 else 20
    Core.Verdict.map some (evalNextWorkingDayVerdict (ymd nextY nextM dueDayNum) holidays)
  else
    .value none

/-! ### Verified 2025-2027 Adjusted Deadlines & Regime Regression Theorems -/

/-- Q4 2025 microenterprise covered by OUG 153/2020 Art. I(13)(b): due 2026-06-25 (Thursday, working day). -/
theorem d100_micro_oug153_2025_Q4_due :
    d100DueDateForRegime .microOug153_2020 2025 4 roHolidaysTwoYearSpan = some (ymd 2026 6 25) := by
  decide +kernel

/-- Q4 2025 ordinary calendar-year profit-tax advance (CF Art. 41(8) + CPF Art. 155(2)):
    nominal 25 Dec -> 21 Dec (Sunday) rolls BACKWARD to 2025-12-19 (Friday). -/
theorem d100_profitAdvance_2025_Q4_due :
    d100DueDateForRegime .profitAdvanceArt41_8 2025 4 roHolidaysTwoYearSpan = some (ymd 2025 12 19) := by
  decide +kernel

/-- Q4 2026 ordinary calendar-year profit-tax advance (CF Art. 41(8) + CPF Art. 155(2)):
    nominal 25 Dec -> 2026-12-21 (Monday, working day). -/
theorem d100_profitAdvance_2026_Q4_due :
    d100DueDateForRegime .profitAdvanceArt41_8 2026 4 roHolidaysTwoYearSpan = some (ymd 2026 12 21) := by
  decide +kernel

/-- Q4 2025 regular quarterly D100 (without OUG 153 or Art. 41(8)): 2026-01-25 (Sun) rolls forward to 2026-01-26 (Mon). -/
theorem d100_regular_2025_Q4_due :
    d100DueDateForRegime .regularQuarterly 2025 4 roHolidaysTwoYearSpan = some (ymd 2026 1 26) := by
  decide +kernel

/-- Invalid quarter regression: `quarter = 0` and `quarter = 5` are rejected (`none`) across ALL quarterly regimes. -/
theorem d100_invalid_quarters_rejected (taxYear : Int) (holidays : List Day) :
    d100DueDateForRegime .microOug153_2020 taxYear 0 holidays = none ∧
    d100DueDateForRegime .microOug153_2020 taxYear 5 holidays = none ∧
    d100DueDateForRegime .profitAdvanceArt41_8 taxYear 0 holidays = none ∧
    d100DueDateForRegime .profitAdvanceArt41_8 taxYear 5 holidays = none ∧
    d100DueDateForRegime .regularQuarterly taxYear 0 holidays = none ∧
    d100DueDateForRegime .regularQuarterly taxYear 5 holidays = none ∧
    d100QuarterlyDueDate taxYear 0 holidays = none ∧
    d100QuarterlyDueDate taxYear 5 holidays = none := by
  simp [d100QuarterlyDueDate, d100DueDateForRegime]

/-- Invalid month regression: month `0` and month `13` are rejected (`none`). -/
theorem d100_invalid_months_rejected (taxYear : Int) (holidays : List Day) :
    d100MonthlyDueDate taxYear 0 holidays = none ∧
    d100MonthlyDueDate taxYear 13 holidays = none := by
  simp [d100MonthlyDueDate, d100DueDateForRegime]

/-- Q1 2026 D100: 2026-04-25 (Saturday) rolls forward to 2026-04-27 (Monday). -/
theorem d100_2026_Q1_due :
    d100QuarterlyDueDate 2026 1 roHolidaysTwoYearSpan = some (ymd 2026 4 27) := by
  decide +kernel

/-- Q2 2026 D100: 2026-07-25 (Saturday) rolls forward to 2026-07-27 (Monday). -/
theorem d100_2026_Q2_due :
    d100QuarterlyDueDate 2026 2 roHolidaysTwoYearSpan = some (ymd 2026 7 27) := by
  decide +kernel

/-- Q3 2026 D100: 2026-10-25 (Sunday) rolls forward to 2026-10-26 (Monday). -/
theorem d100_2026_Q3_due :
    d100QuarterlyDueDate 2026 3 roHolidaysTwoYearSpan = some (ymd 2026 10 26) := by
  decide +kernel

/-- FY 2025 D212 due in 2026: 2026-05-25 (Monday, working day) stays 2026-05-25. -/
theorem d212_fiscal_year2025_due_2026 :
    d212AnnualDueDate 2025 roHolidaysTwoYearSpan = ymd 2026 5 25 := by
  decide +kernel

/-- Contrast: FY 2024 D212 due in 2025: 2025-05-25 (Sunday) rolls forward to 2025-05-26 (Monday). -/
theorem d212_fiscal_year2024_due_2025 :
    d212AnnualDueDate 2024 roHolidaysTwoYearSpan = ymd 2025 5 26 := by
  decide +kernel

/-- FY 2025 D101 for BNR/ASF-regulated taxpayers excluded from OUG 153/2020 (`underOUG153 = false`):
    2026-03-25 (Wednesday) stays 2026-03-25. -/
theorem d101_fiscal_year2025_standard_2026 :
    d101AnnualDueDate 2025 false roHolidaysTwoYearSpan = ymd 2026 3 25 := by
  decide +kernel

/-- FY 2025 D101 OUG 153/2020 deadline: 2026-06-25 (Thursday) stays 2026-06-25. -/
theorem d101_fiscal_year2025_oug153_2026 :
    d101AnnualDueDate 2025 true roHolidaysTwoYearSpan = ymd 2026 6 25 := by
  decide +kernel

/-- FY 2026 D101 ordinary calendar-year filer (Fiscal Code Art. 42(1) & Art. 45(21^4)):
    due 2027-06-25 (Friday) regardless of the pre-2026 OUG 153 flag! -/
theorem d101_fiscal_year2026_ordinary_2027 :
    d101AnnualDueDate 2026 false roHolidaysThreeYearSpan = ymd 2027 6 25 ∧
    d101AnnualDueDate 2026 true roHolidaysThreeYearSpan = ymd 2027 6 25 ∧
    d101AnnualDueDate 2026 false [] = ymd 2027 6 25 := by
  decide +kernel

/-- Universal FY 2026+ D101 theorem: for any `taxYear ≥ 2026`, `d101AnnualDueDate` uses 25 June of `taxYear + 1`
    independent of the pre-2026 `underOUG153` boolean. -/
theorem d101_fiscal_year2026_onward_is_june25 (taxYear : Int) (underOUG153 : Bool) (holidays : List Day)
    (h : 2026 ≤ taxYear) :
    d101AnnualDueDate taxYear underOUG153 holidays = nextWorkingDay (ymd (taxYear + 1) 6 25) holidays := by
  unfold d101AnnualDueDate
  simp [h]

/-- Art. 42(2) modified fiscal year + CPF Art. 155(2) witness: modified FY closing 2026-06-30 -> 6th month is Dec 2026 ->
    nominal 25 December is pulled BACKWARD by CPF Art. 155(2) to 2026-12-21 (Monday, working day), NOT 2026-12-28. -/
theorem d101_modified_fiscal_year_june2026_close :
    d101ModifiedYearDueDate 2026 6 roHolidaysTwoYearSpan = some (ymd 2026 12 21) := by
  decide +kernel

/-- Regression theorem for BLOCKER-L3-01 / Opus C-1 (modified-FY D101 closing in June -> CPF Art. 155(2) Dec 21 backward roll):
    - `2025-06-30` close -> Dec 21, 2025 (Sunday) pulls backward to Friday **`2025-12-19`**;
    - `2026-06-30` close -> Monday **`2026-12-21`**;
    - `2027-06-30` close -> Tuesday **`2027-12-21`**;
    verified on BOTH `d101ModifiedYearDueDate` and `d101ModifiedYearDueDateVerdict`. -/
theorem cpf_reg_c1_modified_fiscal_year_june_close_art155_2 :
    d101ModifiedYearDueDate 2025 6 roHolidaysFullSpan = some (ymd 2025 12 19) ∧
    d101ModifiedYearDueDateVerdict 2025 6 = .value (some (ymd 2025 12 19)) ∧
    d101ModifiedYearDueDate 2026 6 roHolidaysFullSpan = some (ymd 2026 12 21) ∧
    d101ModifiedYearDueDateVerdict 2026 6 = .value (some (ymd 2026 12 21)) ∧
    d101ModifiedYearDueDate 2027 6 roHolidaysFullSpan = some (ymd 2027 12 21) ∧
    d101ModifiedYearDueDateVerdict 2027 6 = .value (some (ymd 2027 12 21)) := by
  decide +kernel

/-- Regression theorem for BLOCKER-L3-02 / Opus C-2 (OUG 153/2020 Art. VI `2021-2025` sunset on `.microOug153_2020`):
    - Q4 FY 2025 stays on **`2026-06-25`** under OUG 153/2020 Art. I(13)(b);
    - Q4 FY 2026 reverts to CF Art. 56(1) **`2027-01-25`** (Monday, NOT `2027-06-25`!) on BOTH plain and Verdict entrypoints. -/
theorem cpf_reg_c2_oug153_micro_sunset_2026 :
    d100DueDateForRegime .microOug153_2020 2025 4 roHolidaysFullSpan = some (ymd 2026 6 25) ∧
    d100DueDateForRegimeVerdict .microOug153_2020 2025 4 = .value (some (ymd 2026 6 25)) ∧
    d100DueDateForRegime .microOug153_2020 2026 4 roHolidaysFullSpan = some (ymd 2027 1 25) ∧
    d100DueDateForRegimeVerdict .microOug153_2020 2026 4 = .value (some (ymd 2027 1 25)) ∧
    d100DueDateForRegime .microOug153_2020 2026 4 roHolidaysFullSpan ≠ some (ymd 2027 6 25) ∧
    d100DueDateForRegimeVerdict .microOug153_2020 2026 4 ≠ .value (some (ymd 2027 6 25)) := by
  decide +kernel

/-- Regression theorem for Opus C-3 (CF Art. 41(1) ordinary quarterly profit-tax regime — NO Q4 D100):
    Q3 2026 rolls from Sunday `2026-10-25` to Monday **`2026-10-26`**, while Q4 2026 returns **`none`**
    (definitivated with annual D101 under CF Art. 42) on BOTH plain and Verdict entrypoints. -/
theorem cpf_reg_c3_profit_tax_quarterly_no_q4_d100 :
    d100DueDateForRegime .profitTaxQuarterlyArt41_1 2026 3 roHolidaysFullSpan = some (ymd 2026 10 26) ∧
    d100DueDateForRegimeVerdict .profitTaxQuarterlyArt41_1 2026 3 = .value (some (ymd 2026 10 26)) ∧
    d100DueDateForRegime .profitTaxQuarterlyArt41_1 2026 4 roHolidaysFullSpan = none ∧
    d100DueDateForRegimeVerdict .profitTaxQuarterlyArt41_1 2026 4 = .value none := by
  decide +kernel

/-- Regression theorem for Opus C-4 (`d101AnnualDueDate` & `d101DueDateVerdict` FY 2025 default):
    ordinary profit-tax payers default to `underOUG153 := true` (`2026-06-25` under OUG 153/2020 Art. I(1),(13)(a)),
    while BNR/ASF-regulated taxpayers explicitly pass `underOUG153 := false` (`2026-03-25`). -/
theorem cpf_reg_c4_d101_fiscal_year2025_default_june25 :
    d101AnnualDueDate 2025 = ymd 2026 6 25 ∧
    d101DueDateVerdict 2025 = .value (ymd 2026 6 25) ∧
    d101AnnualDueDate 2025 false = ymd 2026 3 25 ∧
    d101DueDateVerdict 2025 false = .value (ymd 2026 3 25) := by
  decide +kernel

/-- CPF Art. 155(2) backward roll: Nov 2025 monthly D100 (nominal 25 Dec -> 21 Dec Sunday) pulls back to 2025-12-19 (Friday). -/
theorem d100_nov2025_art155_due :
    d100MonthlyDueDate 2025 11 roHolidaysTwoYearSpan = some (ymd 2025 12 19) := by
  decide +kernel

/-- CPF Art. 155(2): Nov 2026 monthly D100 pulls back to 2026-12-21 (Monday, working day). -/
theorem d100_nov2026_art155_due :
    d100MonthlyDueDate 2026 11 roHolidaysTwoYearSpan = some (ymd 2026 12 21) := by
  decide +kernel

/-- Dec 2025 monthly D100: 2026-01-25 (Sunday) rolls forward to 2026-01-26 (Monday). -/
theorem d100_dec2025_due_2026 :
    d100MonthlyDueDate 2025 12 roHolidaysTwoYearSpan = some (ymd 2026 1 26) := by
  decide +kernel

/-- Multi-day holiday + weekend chain: 2026-01-01 (Thu, holiday) + Jan 2 (Fri, holiday) + Jan 3-4 (weekend) -> 2026-01-05 (Mon). -/
theorem holiday_chain_new_year_2026 :
    nextWorkingDay (ymd 2026 1 1) roHolidaysTwoYearSpan = ymd 2026 1 5 := by
  decide +kernel

/-- CPF Art. 156(1)(a) + holiday roll: decision communicated 2026-03-10 -> nominal 2026-04-05 (Sunday) rolls to 2026-04-06 (Monday). -/
theorem art156_comm_2026_03_10_due :
    assessmentDecisionDueDate 2026 3 10 roHolidaysTwoYearSpan = some (ymd 2026 4 6) := by
  decide +kernel

/-- CPF Art. 156(1)(b): decision communicated 2026-03-20 -> 2026-04-20 (Monday, working day). -/
theorem art156_comm_2026_03_20_due :
    assessmentDecisionDueDate 2026 3 20 roHolidaysTwoYearSpan = some (ymd 2026 4 20) := by
  decide +kernel

/-- Invalid communication date (e.g., 2026-02-29 in a non-leap year) is rejected (`none`). -/
theorem art156_invalid_date_rejected :
    assessmentDecisionDueDate 2026 2 29 roHolidaysTwoYearSpan = none := by
  decide +kernel

/-- Regression theorem for Opus C-7 (Codul muncii Art. 139 holidays extended through 2032):
    Assessment decision communicated `2028-05-10` -> nominal `2028-06-05` is Monday Rusalii (ziua 2),
    so CPF Art. 75 rolls the due date forward to Tuesday **`2028-06-06`**. -/
theorem cpf_reg_c7_pentecost_2028_rolled :
    dayOfWeek (ymd 2028 6 4) = .sunday ∧
    dayOfWeek (ymd 2028 6 5) = .monday ∧
    roHolidaysFullSpan.contains (ymd 2028 6 5) = true ∧
    assessmentDecisionDueDate 2028 5 10 roHolidaysFullSpan = some (ymd 2028 6 6) := by
  decide +kernel

/-- Kernel verification that Orthodox Easter Sundays (2028-2032) fall on Sunday and Rusalii Mondays fall on Monday
    exactly 50 days after Easter Sunday. -/
theorem roHolidays_2028_2032_movable_dates_valid :
    dayOfWeek (ymd 2028 4 16) = .sunday ∧ ymd 2028 4 16 + 50 = ymd 2028 6 5 ∧ dayOfWeek (ymd 2028 6 5) = .monday ∧
    dayOfWeek (ymd 2029 4 8) = .sunday ∧ ymd 2029 4 8 + 50 = ymd 2029 5 28 ∧ dayOfWeek (ymd 2029 5 28) = .monday ∧
    dayOfWeek (ymd 2030 4 28) = .sunday ∧ ymd 2030 4 28 + 50 = ymd 2030 6 17 ∧ dayOfWeek (ymd 2030 6 17) = .monday ∧
    dayOfWeek (ymd 2031 4 13) = .sunday ∧ ymd 2031 4 13 + 50 = ymd 2031 6 2 ∧ dayOfWeek (ymd 2031 6 2) = .monday ∧
    dayOfWeek (ymd 2032 5 2) = .sunday ∧ ymd 2032 5 2 + 50 = ymd 2032 6 21 ∧ dayOfWeek (ymd 2032 6 21) = .monday := by
  decide +kernel

/-! ## 4. Delay Day Counting & Art. 174 Interest (Dobanzi — 0.02% / day) -/

/-- Exact number of late days per CPF Art. 174(1), Art. 176(1), and Art. 181(1):
    starts on the day immediately following `dueDay` and runs through `payDay` inclusive.
    Returns `0` when paid on or before `dueDay`. -/
def delayDays (dueDay payDay : Day) : Nat :=
  if payDay ≤ dueDay then 0 else (payDay - dueDay).toNat

/-- Accrual window guard. Art. 174(1), 176(1) and 181(1) count "începând cu ziua imediat următoare" the due day,
    so the first accrual day is `dueDay + 1`. When that day or the pay day falls before `2025-01-01` it answers
    `beforeCoverage 2025-01-01`: part of the accrual, or the payment, would fall under text the corpus does not date.
    A `payDay > 2032-12-31` (e.g. `9999-12-31`) blocks with `.outOfScope 2032` (`t66 m3` fix) because the verified
    holiday table (`roHolidaysFullSpan`) ends on `2032-12-31`. -/
def guardAccrualVerdict (dueDay payDay : Day) : Verdict Day :=
  if dueDay + 1 < holidayTableMinDay || payDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else if holidayTableMaxDay < payDay then .blocked (.outOfScope 2032) -- statutory-date: Legea nr. 53/2003 Art. 139(1)
  else .value payDay

/-- Range-guarded delay-day counter (`t66 m3` fix): blocks `.outOfScope 2032` whenever `payDay > 2032-12-31`,
    and answers `beforeCoverage 2025-01-01` when accrual or payment starts before `2025-01-01`. -/
def delayDaysVerdict (dueDay payDay : Day) : Verdict Nat :=
  Core.Verdict.map (fun pd => delayDays dueDay pd) (guardAccrualVerdict dueDay payDay)

theorem delayDays_eq_zero_of_le (dueDay payDay : Day) (h : payDay ≤ dueDay) :
    delayDays dueDay payDay = 0 := by
  unfold delayDays
  simp [h]

theorem delayDays_add_nat (dueDay : Day) (k : Nat) :
    delayDays dueDay (dueDay + (k : Int)) = k := by
  unfold delayDays
  grind

theorem delayDays_step (dueDay payDay : Day) (h : dueDay ≤ payDay) :
    delayDays dueDay (payDay + 1) = delayDays dueDay payDay + 1 := by
  unfold delayDays
  grind

theorem delayDays_lt_of_lt (dueDay d1 d2 : Day) (h1 : dueDay ≤ d1) (h2 : d1 < d2) :
    delayDays dueDay d1 < delayDays dueDay d2 := by
  unfold delayDays
  grind

/-- CPF Art. 174 alin. (5): statutory daily interest rate = 0.02% (`2 / 10000`) for central-budget claims. -/
def evalArt174DailyRate : Rate :=
  { num := 2, den := 10000, den_pos := by omega }

theorem art174DailyRate_toRat : evalArt174DailyRate.toRat = (2 : Rat) / 10000 := rfl

/-- Exact Art. 174 interest in bani (`Rat`) for a single unchanged positive central-budget principal,
    never silently truncated; non-positive principals (`principalBani ≤ 0`) are clamped to `0` (C-8).
    Scope: excludes fines/accessories (Art. 173), local-budget monthly charges (Art. 183),
    and Art. 174(2)-(4)/175 balance revisions or compensations; for partial payments across dates,
    sum over balance slices via `evalInterestDueForTranches`. -/
def interestDueRat (principalBani : Bani) (dueDay payDay : Day) : Rat :=
  if principalBani ≤ 0 then 0
  else (principalBani : Rat) * ((delayDays dueDay payDay : Nat) : Rat) * evalArt174DailyRate.toRat

/-- Range-guarded CPF Art. 174 interest (`t66 m3` fix): blocks `.outOfScope 2032` whenever `payDay > 2032-12-31`,
    and answers `beforeCoverage 2025-01-01` when accrual or payment starts before `2025-01-01`. -/
def evalInterestDueVerdict (principalBani : Bani) (dueDay payDay : Day) : Verdict Rat :=
  Core.Verdict.map (fun pd => interestDueRat principalBani dueDay pd) (guardAccrualVerdict dueDay payDay)

/-- A balance tranche `(extinguishedPrincipalBani, payDay)` for piecewise Art. 174 interest when a
    principal is settled in partial payments across multiple dates. -/
structure SettlementTranche where
  principalBani : Bani
  payDay : Day
deriving DecidableEq, Repr

/-- The accrual guard of a due day and every tranche's settlement day: the first blocked day answers for the list,
    and a first accrual day before `2025-01-01` answers `beforeCoverage 2025-01-01` even for an empty list. -/
def guardTranchesVerdict (dueDay : Day) (tranches : List SettlementTranche) : Verdict Unit :=
  tranches.foldr (fun t acc => Core.Verdict.bind (guardAccrualVerdict dueDay t.payDay) fun _ => acc)
    (if dueDay + 1 < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay) else .value ())

/-- Exact piecewise Art. 174 interest across partial settlement tranches (each extinguished tranche
    accrues interest only through its own settlement day), after `guardTranchesVerdict`. -/
def evalInterestDueForTranches (dueDay : Day) (tranches : List SettlementTranche) : Verdict Rat :=
  Core.Verdict.map (fun _ => tranches.foldl (fun acc t => acc + interestDueRat t.principalBani dueDay t.payDay) 0)
    (guardTranchesVerdict dueDay tranches)

/-- Partial-payment regression: on `10,000 lei` (`1_000_000` bani) with `5,000 lei` settled on day 10
    and `5,000 lei` settled on day 20, exact Art. 174 interest is `30 lei` (`3,000` bani), NOT `40 lei`! -/
theorem art174_partial_payment_10k_gives_30lei :
    let due := ymd 2026 4 15
    evalInterestDueForTranches due [
      { principalBani := 500000, payDay := due + 10 },
      { principalBani := 500000, payDay := due + 20 }
    ] = .value 3000 ∧
    evalInterestDueForTranches (ymd 2024 12 30) [{ principalBani := 500000, payDay := ymd 2025 1 10 }] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalInterestDueForTranches (ymd 2024 12 31) [{ principalBani := 500000, payDay := ymd 2025 1 10 }] =
      .value 1000 := by
  decide +kernel

/-- Art. 174(1): zero interest when paid on or before the due date. -/
theorem interestDueRat_zero_of_timely (principalBani : Bani) (dueDay payDay : Day)
    (h : payDay ≤ dueDay) :
    interestDueRat principalBani dueDay payDay = 0 := by
  unfold interestDueRat
  split
  · rfl
  · rw [delayDays_eq_zero_of_le dueDay payDay h]
    simp

/-- Art. 174(1)&(5): non-negative interest for non-negative principal (and clamped to `0` for negative principals). -/
theorem interestDueRat_nonneg (principalBani : Bani) (dueDay payDay : Day)
    (_hp : 0 ≤ principalBani) :
    0 ≤ interestDueRat principalBani dueDay payDay := by
  unfold interestDueRat
  split
  · exact Rat.le_refl
  · next h =>
      rw [art174DailyRate_toRat]
      have hp' : 0 ≤ principalBani := Int.le_of_lt (Int.not_le.mp h)
      have h1 : (0 : Rat) ≤ (principalBani : Rat) := rat_intCast_nonneg_of_nonneg hp'
      have h2 : (0 : Rat) ≤ ((delayDays dueDay payDay : Nat) : Rat) := rat_natCast_nonneg _
      have h3 : (0 : Rat) ≤ (2 : Rat) / 10000 := by decide +kernel
      exact Rat.mul_nonneg (Rat.mul_nonneg h1 h2) h3

/-- Art. 174(5) exact daily increment: for non-negative principal, each additional day of delay
    adds `principal * 2 / 10000`. -/
theorem interestDueRat_step (principalBani : Bani) (dueDay payDay : Day)
    (hp : 0 ≤ principalBani) (h : dueDay ≤ payDay) :
    interestDueRat principalBani dueDay (payDay + 1) - interestDueRat principalBani dueDay payDay =
      (principalBani : Rat) * ((2 : Rat) / 10000) := by
  unfold interestDueRat
  split
  · next hle =>
      have hz : principalBani = 0 := Int.le_antisymm hle hp
      subst hz
      grind
  · rw [art174DailyRate_toRat, delayDays_step dueDay payDay h, Rat.natCast_add]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_comm, Rat.add_sub_cancel]

/-- Art. 174(1)&(5) strict monotonicity: for positive principal and `dueDay ≤ d1 < d2`,
    paying later strictly increases exact interest owed. -/
theorem interestDueRat_strict_mono (principalBani : Bani) (dueDay d1 d2 : Day)
    (hp : 0 < principalBani) (h1 : dueDay ≤ d1) (h2 : d1 < d2) :
    interestDueRat principalBani dueDay d1 < interestDueRat principalBani dueDay d2 := by
  have hnot : ¬ (principalBani ≤ 0) := Int.not_le.mpr hp
  unfold interestDueRat
  simp only [hnot, ↓reduceIte, art174DailyRate_toRat]
  have hdl : ((delayDays dueDay d1 : Nat) : Rat) < ((delayDays dueDay d2 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (delayDays_lt_of_lt dueDay d1 d2 h1 h2)
  have hpRat : (0 : Rat) < (principalBani : Rat) := rat_intCast_pos_of_pos hp
  have hrate : (0 : Rat) < (2 : Rat) / 10000 := by decide +kernel
  have hmul1 : (principalBani : Rat) * ((delayDays dueDay d1 : Nat) : Rat) <
      (principalBani : Rat) * ((delayDays dueDay d2 : Nat) : Rat) :=
    Rat.mul_lt_mul_of_pos_left hdl hpRat
  exact Rat.mul_lt_mul_of_pos_right hmul1 hrate

/-! ## 5. Art. 176 Late-Payment Penalty (Penalitati de intarziere — 0.01% / day) -/

/-- CPF Art. 176 alin. (2): statutory daily late-payment penalty rate = 0.01% (`1 / 10000`). -/
def evalArt176DailyRate : Rate :=
  { num := 1, den := 10000, den_pos := by omega }

theorem art176DailyRate_toRat : evalArt176DailyRate.toRat = (1 : Rat) / 10000 := rfl

/-- Exact Art. 176 late-payment penalty in bani (`Rat`) for an unchanged positive central-budget principal;
    non-positive principals (`principalBani ≤ 0`) are clamped to `0` (C-8).
    Per Art. 176 alin. (4), does NOT apply when an Art. 181 non-declaration penalty is actually owed. -/
def latePenaltyDueRat (principalBani : Bani) (dueDay payDay : Day) (art181Owed : Bool) : Rat :=
  if art181Owed then 0
  else if principalBani ≤ 0 then 0
  else (principalBani : Rat) * ((delayDays dueDay payDay : Nat) : Rat) * evalArt176DailyRate.toRat

/-- Range-guarded CPF Art. 176 late-payment penalty (`t66 m3` fix): blocks `.outOfScope 2032` whenever `payDay > 2032-12-31`,
    and answers `beforeCoverage 2025-01-01` when accrual or payment starts before `2025-01-01`. -/
def evalLatePenaltyDueVerdict (principalBani : Bani) (dueDay payDay : Day) (art181Owed : Bool) : Verdict Rat :=
  Core.Verdict.map (fun pd => latePenaltyDueRat principalBani dueDay pd art181Owed) (guardAccrualVerdict dueDay payDay)

theorem latePenaltyDueRat_zero_of_timely (principalBani : Bani) (dueDay payDay : Day)
    (art181Owed : Bool) (h : payDay ≤ dueDay) :
    latePenaltyDueRat principalBani dueDay payDay art181Owed = 0 := by
  unfold latePenaltyDueRat
  split
  · rfl
  · split
    · rfl
    · rw [delayDays_eq_zero_of_le dueDay payDay h]
      simp

/-- CPF Art. 176 alin. (4): late-payment penalty is excluded whenever an Art. 181 penalty is owed. -/
theorem latePenaltyDueRat_excluded_by_art181 (principalBani : Bani) (dueDay payDay : Day) :
    latePenaltyDueRat principalBani dueDay payDay true = 0 := rfl

/-- Total standard late-payment cost (Art. 174 interest + Art. 176 late-payment penalty)
    for declared obligations paid after due date (no Art. 181 penalty owed). -/
def standardLateCostRat (principalBani : Bani) (dueDay payDay : Day) : Rat :=
  interestDueRat principalBani dueDay payDay + latePenaltyDueRat principalBani dueDay payDay false

/-- Declared principal extinguished by several payments, each with its own end date, after `guardTranchesVerdict`. -/
def evalStandardLateCostForTranches (dueDay : Day) (tranches : List SettlementTranche) : Verdict Rat :=
  Core.Verdict.map (fun _ => tranches.foldl (fun acc t => acc + standardLateCostRat t.principalBani dueDay t.payDay) 0)
    (guardTranchesVerdict dueDay tranches)

theorem standardLateCostForTranches_partial :
    let due := ymd 2026 4 15
    evalStandardLateCostForTranches due [⟨500000, due + 10⟩, ⟨500000, due + 20⟩] = .value 4500 ∧
    evalStandardLateCostForTranches due [⟨500000, due - 10⟩, ⟨500000, due⟩] = .value 0 := by
  decide +kernel

/-- Range-guarded standard late-payment cost (`t66 m3` fix): blocks `.outOfScope 2032` whenever `payDay > 2032-12-31`,
    and answers `beforeCoverage 2025-01-01` when accrual or payment starts before `2025-01-01`. -/
def evalStandardLateCostVerdict (principalBani : Bani) (dueDay payDay : Day) : Verdict Rat :=
  Core.Verdict.map (fun pd => standardLateCostRat principalBani dueDay pd) (guardAccrualVerdict dueDay payDay)

/-- Regression theorem for Opus C-8: non-positive principals (`principalBani ≤ 0`) produce `0`
    interest and `0` late-payment penalty (never negative accessories). -/
theorem cpf_reg_c8_negative_principal_clamped_zero (principalBani : Bani) (dueDay payDay : Day)
    (h : principalBani ≤ 0) :
    interestDueRat principalBani dueDay payDay = 0 ∧
    latePenaltyDueRat principalBani dueDay payDay false = 0 ∧
    standardLateCostRat principalBani dueDay payDay = 0 := by
  unfold standardLateCostRat interestDueRat latePenaltyDueRat
  simp only [h, ↓reduceIte, Bool.false_eq_true, true_and]
  decide +kernel

/-- Universal theorem: for non-negative principal, Art. 174 (0.02%/day) + Art. 176 (0.01%/day) = exact 0.03%/day (`3 / 10000`). -/
theorem standardLateCost_rate (principalBani : Bani) (dueDay payDay : Day) (hp : 0 ≤ principalBani) :
    standardLateCostRat principalBani dueDay payDay =
      (principalBani : Rat) * ((delayDays dueDay payDay : Nat) : Rat) * ((3 : Rat) / 10000) := by
  unfold standardLateCostRat interestDueRat latePenaltyDueRat
  simp only [Bool.false_eq_true, ↓reduceIte, art174DailyRate_toRat, art176DailyRate_toRat]
  split
  · next hle =>
      have hz : principalBani = 0 := Int.le_antisymm hle hp
      subst hz
      grind
  · rw [← Rat.mul_add]
    have hsum : (2 : Rat) / 10000 + (1 : Rat) / 10000 = (3 : Rat) / 10000 := by
      decide +kernel
    rw [hsum]

/-- Universal theorem: for non-negative principal, 365 days of standard late payment costs exact `10.95%` (`1095 / 10000`) of principal. -/
theorem standardLateCost_annual_365 (principalBani : Bani) (dueDay : Day) (hp : 0 ≤ principalBani) :
    standardLateCostRat principalBani dueDay (dueDay + 365) =
      (principalBani : Rat) * ((1095 : Rat) / 10000) := by
  rw [standardLateCost_rate principalBani dueDay (dueDay + 365) hp]
  have hd : delayDays dueDay (dueDay + 365) = 365 := delayDays_add_nat dueDay 365
  rw [hd, Rat.mul_assoc]
  have h365 : ((365 : Nat) : Rat) * ((3 : Rat) / 10000) = (1095 : Rat) / 10000 := by
    decide +kernel
  rw [h365]

/-! ### CPF Art. 175 alin. (1) lit. d) & alin. (4): Annual D212 Interest & Late-Payment Penalty -/

/-- Effective reference day for annual D212 income tax and social contributions under CPF Art. 175(1) lit. d),
    Art. 175(4), and Art. 176(1):
    - If D212 was filed by the statutory 25 May deadline (`filedByMay25 = true`): returns
      `d212AnnualDueDate incomeYear holidays`, so `delayDays` counts from the immediately following day
      through `payDay` inclusive (Art. 174(1) / Art. 175(1) lit. d) sentence 1-2).
    - If D212 was NOT filed by the statutory deadline (`filedByMay25 = false`): returns
      `ymd (incomeYear + 1) 1 1 - 1`, so `delayDays` counts from **1 January of `incomeYear + 1` inclusive**
      through `payDay` inclusive per Art. 175(1) lit. d) sentence 3
      ("incepand cu data de 1 ianuarie a anului urmator celui de impunere"). -/
def d212InterestStartDay (incomeYear : Int) (filedByMay25 : Bool)
    (holidays : List Day := roHolidaysFullSpan) : Day :=
  if filedByMay25 then
    d212AnnualDueDate incomeYear holidays
  else
    ymd (incomeYear + 1) 1 1 - 1

/-- Exact CPF Art. 174 + Art. 175(1) lit. d) interest in bani (`Rat`) for annual D212 income tax
    and social contributions (`Art. 175(4)`). When `filedByMay25 = false`, interest runs from
    1 January of `incomeYear + 1` inclusive rather than from the day after 25 May. -/
def d212InterestDueRat (principalBani : Bani) (incomeYear : Int) (filedByMay25 : Bool)
    (payDay : Day) (holidays : List Day := roHolidaysFullSpan) : Rat :=
  interestDueRat principalBani (d212InterestStartDay incomeYear filedByMay25 holidays) payDay

/-- Exact CPF Art. 174 + Art. 175(1) lit. d) + Art. 176(1) standard late-payment cost (0.02%/day interest
    + 0.01%/day late-payment penalty, when no Art. 181 penalty is owed) for annual D212 obligations. -/
def d212StandardLateCostRat (principalBani : Bani) (incomeYear : Int) (filedByMay25 : Bool)
    (payDay : Day) (holidays : List Day := roHolidaysFullSpan) : Rat :=
  standardLateCostRat principalBani (d212InterestStartDay incomeYear filedByMay25 holidays) payDay

/-- Range-guarded D212 Art. 174 + Art. 175(1)(d) interest (`t66 m3` fix): checks the start of accrual (the day after the
    25 May due date when `filedByMay25 = true`, else 1 January of `incomeYear + 1`) against the holiday table and coverage,
    then `payDay ≤ 2032-12-31` (`.outOfScope 2032`). -/
def evalD212InterestDueVerdict (principalBani : Bani) (incomeYear : Int) (filedByMay25 : Bool)
    (payDay : Day) (holidays : List Day := roHolidaysFullSpan) : Verdict Rat :=
  let startV : Verdict Day :=
    if filedByMay25 then d212AnnualDueDateVerdict incomeYear holidays
    else .value (ymd (incomeYear + 1) 1 1 - 1)
  Core.Verdict.bind startV fun st =>
    Core.Verdict.map (fun pd => interestDueRat principalBani st pd) (guardAccrualVerdict st payDay)

/-- Range-guarded D212 standard late-payment cost (`t66 m3` fix): checks the start of accrual against the holiday
    table and coverage, as `evalD212InterestDueVerdict` does, then `payDay ≤ 2032-12-31` (`.outOfScope 2032`). -/
def evalD212StandardLateCostVerdict (principalBani : Bani) (incomeYear : Int) (filedByMay25 : Bool)
    (payDay : Day) (holidays : List Day := roHolidaysFullSpan) : Verdict Rat :=
  let startV : Verdict Day :=
    if filedByMay25 then d212AnnualDueDateVerdict incomeYear holidays
    else .value (ymd (incomeYear + 1) 1 1 - 1)
  Core.Verdict.bind startV fun st =>
    Core.Verdict.map (fun pd => standardLateCostRat principalBani st pd) (guardAccrualVerdict st payDay)

/-- Universal Art. 175(1) lit. d) monotonicity: late D212 filing (`filedByMay25 = false`) always starts
    accrual strictly earlier than timely filing (`filedByMay25 = true`). -/
theorem d212InterestStartDay_late_lt_timely (incomeYear : Int) (holidays : List Day) :
    d212InterestStartDay incomeYear false holidays < d212InterestStartDay incomeYear true holidays := by
  simp only [d212InterestStartDay, d212AnnualDueDate, Bool.false_eq_true, ↓reduceIte]
  have hge := nextWorkingDay_ge (ymd (incomeYear + 1) 5 25) holidays
  have hjan : ymd (incomeYear + 1) 1 1 - 1 < ymd (incomeYear + 1) 5 25 := by
    unfold ymd
    grind
  exact Int.lt_of_lt_of_le hjan hge

/-- Regression theorem for Opus C-4 (CPF Art. 175(1) lit. d) + Art. 176(1) late-filed D212):
    For FY 2025 D212, `1,000 lei` (`100,000` bani) paid on `2026-06-30`:
    - `filedByMay25 = true`: `36` days (`2026-05-26..2026-06-30`) -> **`720` bani** (`7.20 lei`) interest,
      `1,080` bani total standard late cost.
    - `filedByMay25 = false`: `181` days (`2026-01-01..2026-06-30` inclusive) -> **`3,620` bani** (`36.20 lei`)
      interest + **`1,810` bani** (`18.10 lei`) late penalty = **`5,430` bani** (`54.30 lei`) total! -/
theorem cpf_reg_c4_late_d212_art175_1_d_jan1_interest :
    delayDays (d212InterestStartDay 2025 true roHolidaysFullSpan) (ymd 2026 6 30) = 36 ∧
    d212InterestDueRat 100000 2025 true (ymd 2026 6 30) roHolidaysFullSpan = 720 ∧
    d212StandardLateCostRat 100000 2025 true (ymd 2026 6 30) roHolidaysFullSpan = 1080 ∧
    delayDays (d212InterestStartDay 2025 false roHolidaysFullSpan) (ymd 2026 6 30) = 181 ∧
    d212InterestDueRat 100000 2025 false (ymd 2026 6 30) roHolidaysFullSpan = 3620 ∧
    latePenaltyDueRat 100000 (d212InterestStartDay 2025 false roHolidaysFullSpan) (ymd 2026 6 30) false = 1810 ∧
    d212StandardLateCostRat 100000 2025 false (ymd 2026 6 30) roHolidaysFullSpan = 5430 := by
  decide +kernel

/-! ## 6. Art. 181 Non-Declaration Penalty (Penalitate de nedeclarare — 0.08% / day)

Statutory staging per CPF Art. 181, OPANAF 3834/2015 points 3-10, and OPANAF 727/2019 Annex 1 Ch. II point 11:
1. **Accrual & Cap (`nonDeclarationBasicBeforeThresholdRat`)**: 0.08%/day capped at 100% of principal (Art. 181(1),(11)),
   or doubled to 0.16%/day uncapped for judicially established tax evasion (Art. 181(3),(11)); `0` under Art. 181(7)/(8).
2. **Establishment De Minimis (`nonDeclarationEstablishedRat`)**: Art. 181(6) waives establishment ONLY when the basic
   established penalty is strictly below 50 lei (`5000` bani) — applied BEFORE any Art. 181(2) 75% reduction!
   (Note: per OPANAF 3834/2015, multi-item assessment decisions test grouping at decision level; this helper
   models a single assessed principal claim.)
3. **Timely-Payment / Installment Relief (`nonDeclarationPenaltyDueRat`)**: Art. 181(2)(a)/(b) reduces the ALREADY
   ESTABLISHED penalty by 75% (leaving 25% payable), even if the post-reduction payable amount falls below 50 lei!
4. **Decision-Level Rounding (`evalNonDeclarationAssessedDecisionBani`)**: OPANAF 727/2019 Annex 1 Ch. II point 11 rounds
   assessed decision amounts to whole lei with 50 bani inclusive rounded UP (`roundHalfUpRat`).
-/

/-- CPF Art. 181 alin. (1): statutory daily non-declaration penalty rate = 0.08% (`8 / 10000`). -/
def evalArt181DailyRate : Rate :=
  { num := 8, den := 10000, den_pos := by omega }

theorem art181DailyRate_toRat : evalArt181DailyRate.toRat = (8 : Rat) / 10000 := rfl

/-- CPF Art. 181 alin. (6): establishment de minimis threshold = 50 lei (`5000` bani);
    a basic penalty strictly below 50 lei is not established. -/
def art181DeMinimisBani : Bani := 5000

/-- Statutory regimes under live CPF Art. 181 (verified against `cpf_207_2015.json`). -/
inductive Art181Regime where
  | standard            -- Art. 181(1) + Art. 181(11) 100% principal cap
  | reduced75           -- Art. 181(1),(11) established, then Art. 181(2)(a)/(b) 75% timely-payment/installment reduction
  | evasionIncreased100 -- Art. 181(3): +100% increase for judicially established tax evasion; exempt from Art. 181(11) cap
  | relianceExempt      -- Art. 181(7): taxpayer followed ANAF written norms/instructions/circulars/opinions (disapplied)
  | omittedFromReport   -- Art. 181(8): tax inspection report omitted mention -> forfeiture (decadere)
deriving DecidableEq, Repr

/-- Uncapped base Art. 181(1) formula: `principal * delayDays * 8 / 10000`. -/
def nonDeclarationRawRat (principalBani : Bani) (dueDay payDay : Day) : Rat :=
  (principalBani : Rat) * ((delayDays dueDay payDay : Nat) : Rat) * evalArt181DailyRate.toRat

/-- Art. 181(1) subject to the Art. 181(11) 100% principal cap (`min(raw, principal)`). -/
def nonDeclarationCappedBaseRat (principalBani : Bani) (dueDay payDay : Day) : Rat :=
  RatUtil.minRat (nonDeclarationRawRat principalBani dueDay payDay) (principalBani : Rat)

/-- Stage 1 — Basic accrued Art. 181 penalty BEFORE the Art. 181(6) 50-lei establishment check
    and BEFORE any Art. 181(2) 75% timely-payment reduction.
    Note: for `.reduced75`, the basic penalty subject to establishment under Art. 181(1),(6),(11)
    is the full capped base; the 75% reduction applies at Stage 3 after establishment! -/
def nonDeclarationBasicBeforeThresholdRat (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) : Rat :=
  match regime with
  | .standard => nonDeclarationCappedBaseRat principalBani dueDay payDay
  | .reduced75 => nonDeclarationCappedBaseRat principalBani dueDay payDay
  | .evasionIncreased100 => nonDeclarationRawRat principalBani dueDay payDay * 2
  | .relianceExempt => 0
  | .omittedFromReport => 0

/-- Stage 2 — Established Art. 181 penalty after applying the Art. 181(6) 50-lei de minimis threshold
    to the basic penalty BEFORE any Art. 181(2) 75% reduction. -/
def nonDeclarationEstablishedRat (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) : Rat :=
  let basic := nonDeclarationBasicBeforeThresholdRat principalBani dueDay payDay regime
  if basic < (art181DeMinimisBani : Rat) then 0 else basic

/-- Stage 3 — Payable Art. 181 non-declaration penalty in exact bani (`Rat`):
    applies the Art. 181(2)(a)/(b) 75% timely-payment reduction to the ALREADY ESTABLISHED penalty. -/
def nonDeclarationPenaltyDueRat (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) : Rat :=
  let est := nonDeclarationEstablishedRat principalBani dueDay payDay regime
  match regime with
  | .reduced75 => est * ((1 : Rat) / 4)
  | _ => est

/-- Range-guarded CPF Art. 181 non-declaration penalty (`t66 m3` fix): blocks `.outOfScope 2032`
    whenever `payDay > 2032-12-31`,
    and answers `beforeCoverage 2025-01-01` when accrual or payment starts before `2025-01-01`. -/
def evalNonDeclarationPenaltyDueVerdict (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) : Verdict Rat :=
  Core.Verdict.map (fun pd => nonDeclarationPenaltyDueRat principalBani dueDay pd regime) (guardAccrualVerdict dueDay payDay)

/-- Stage 4 — OPANAF 727/2019 Annex 1 Ch. II point 11 whole-leu assessment rounding (50 bani inclusive rounded UP)
    applied to the established Art. 181 decision amount (returned in bani, multiple of 100), after
    `guardAccrualVerdict`. -/
def evalNonDeclarationAssessedDecisionBani (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) : Verdict Bani :=
  Core.Verdict.map (fun pd => roundHalfUpRat (nonDeclarationEstablishedRat principalBani dueDay pd regime))
    (guardAccrualVerdict dueDay payDay)

/-- Stage 4b — OPANAF 727/2019 Annex 1 Ch. II point 11 whole-leu payable decision rounding (50 bani inclusive rounded UP)
    applied to the post-reduction payable Art. 181 amount (`nonDeclarationPenaltyDueRat`, returned in bani, multiple of 100).
    For `.reduced75`, this formalizes "Penalitati de nedeclarare reduse cu 75% - lei -" (e.g., `12.50 lei -> 13 lei`),
    after `guardAccrualVerdict`. -/
def evalNonDeclarationPayableDecisionBani (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) : Verdict Bani :=
  Core.Verdict.map (fun pd => roundHalfUpRat (nonDeclarationPenaltyDueRat principalBani dueDay pd regime))
    (guardAccrualVerdict dueDay payDay)

/-- Helper: `nonDeclarationEstablishedRat` is always non-negative (either `0` or `≥ 5000 > 0`). -/
theorem nonDeclarationEstablishedRat_nonneg (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) :
    0 ≤ nonDeclarationEstablishedRat principalBani dueDay payDay regime := by
  unfold nonDeclarationEstablishedRat art181DeMinimisBani
  dsimp only
  split
  · exact Rat.le_refl
  · next h =>
      have hge : ((5000 : Int) : Rat) ≤ nonDeclarationBasicBeforeThresholdRat principalBani dueDay payDay regime :=
        Rat.not_lt.mp h
      have hpos : (0 : Rat) ≤ ((5000 : Int) : Rat) := by decide +kernel
      exact Rat.le_trans hpos hge

/-- Helper: `nonDeclarationPenaltyDueRat` is always non-negative. -/
theorem nonDeclarationPenaltyDueRat_nonneg (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime) :
    0 ≤ nonDeclarationPenaltyDueRat principalBani dueDay payDay regime := by
  unfold nonDeclarationPenaltyDueRat
  have hEst := nonDeclarationEstablishedRat_nonneg principalBani dueDay payDay regime
  cases regime with
  | reduced75 =>
      have hq : (0 : Rat) ≤ (1 : Rat) / 4 := by decide +kernel
      exact Rat.mul_nonneg hEst hq
  | _ => exact hEst

/-- Art. 181(11): standard basic non-declaration penalty never exceeds 100% of principal. -/
theorem nonDeclaration_standard_le_principal (principalBani : Bani) (dueDay payDay : Day) :
    nonDeclarationBasicBeforeThresholdRat principalBani dueDay payDay .standard ≤ (principalBani : Rat) := by
  unfold nonDeclarationBasicBeforeThresholdRat nonDeclarationCappedBaseRat
  exact RatUtil.minRat_le_right _ _

/-- Exact crossover day: at 1,250 days of delay, `1250 * 0.08% = 100%` of principal. -/
theorem nonDeclaration_raw_at_1250_days (principalBani : Bani) (dueDay : Day) :
    nonDeclarationRawRat principalBani dueDay (dueDay + 1250) = (principalBani : Rat) := by
  unfold nonDeclarationRawRat
  rw [art181DailyRate_toRat]
  have hd : delayDays dueDay (dueDay + 1250) = 1250 := delayDays_add_nat dueDay 1250
  rw [hd, Rat.mul_assoc]
  have h1 : ((1250 : Nat) : Rat) * ((8 : Rat) / 10000) = 1 := by decide +kernel
  rw [h1, Rat.mul_one]

/-- Art. 181(2): timely payment / installment leaves exact 1/4 of the ESTABLISHED penalty. -/
theorem nonDeclaration_reduced75_is_quarter_of_established (principalBani : Bani) (dueDay payDay : Day) :
    nonDeclarationPenaltyDueRat principalBani dueDay payDay .reduced75 =
      nonDeclarationEstablishedRat principalBani dueDay payDay .standard * ((1 : Rat) / 4) := rfl

/-- Art. 181(2) before the 1,250-day cap (when established `≥ 50 lei`):
    effective daily rate is `0.02% / day` (`2 / 10000`). -/
theorem nonDeclaration_reduced75_rate_before_cap (principalBani : Bani) (dueDay payDay : Day)
    (hp : 0 ≤ principalBani) (hd : delayDays dueDay payDay ≤ 1250)
    (hest : (art181DeMinimisBani : Rat) ≤ nonDeclarationRawRat principalBani dueDay payDay) :
    nonDeclarationPenaltyDueRat principalBani dueDay payDay .reduced75 =
      (principalBani : Rat) * ((delayDays dueDay payDay : Nat) : Rat) * ((2 : Rat) / 10000) := by
  have hle : ((delayDays dueDay payDay : Nat) : Rat) * ((8 : Rat) / 10000) ≤ 1 := by
    have hdRat : ((delayDays dueDay payDay : Nat) : Rat) ≤ ((1250 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hd
    have hpos : (0 : Rat) ≤ (8 : Rat) / 10000 := by decide +kernel
    have hmul := Rat.mul_le_mul_of_nonneg_right hdRat hpos
    have h1250 : ((1250 : Nat) : Rat) * ((8 : Rat) / 10000) = 1 := by decide +kernel
    rw [h1250] at hmul
    exact hmul
  have hcap : nonDeclarationRawRat principalBani dueDay payDay ≤ (principalBani : Rat) := by
    unfold nonDeclarationRawRat
    rw [art181DailyRate_toRat, Rat.mul_assoc]
    have hpRat : (0 : Rat) ≤ (principalBani : Rat) := rat_intCast_nonneg_of_nonneg hp
    have hmul := Rat.mul_le_mul_of_nonneg_left hle hpRat
    rw [Rat.mul_one] at hmul
    exact hmul
  have hnotlt : ¬ (nonDeclarationRawRat principalBani dueDay payDay < (art181DeMinimisBani : Rat)) :=
    Rat.not_lt.mpr hest
  unfold nonDeclarationPenaltyDueRat nonDeclarationEstablishedRat nonDeclarationBasicBeforeThresholdRat nonDeclarationCappedBaseRat
  rw [ratMin_eq_left_of_le hcap]
  simp only [hnotlt, ↓reduceIte]
  unfold nonDeclarationRawRat
  rw [art181DailyRate_toRat, Rat.mul_assoc]
  have hq : ((8 : Rat) / 10000) * ((1 : Rat) / 4) = (2 : Rat) / 10000 := by decide +kernel
  rw [hq]

/-- Art. 181(3) + (11): tax evasion doubles the basic rate to `0.16% / day` (`16 / 10000`), uncapped. -/
theorem nonDeclaration_evasion_rate_uncapped (principalBani : Bani) (dueDay payDay : Day) :
    nonDeclarationBasicBeforeThresholdRat principalBani dueDay payDay .evasionIncreased100 =
      (principalBani : Rat) * ((delayDays dueDay payDay : Nat) : Rat) * ((16 : Rat) / 10000) := by
  simp only [nonDeclarationBasicBeforeThresholdRat, nonDeclarationRawRat, art181DailyRate_toRat]
  rw [Rat.mul_assoc]
  have h2 : ((8 : Rat) / 10000) * 2 = (16 : Rat) / 10000 := by decide +kernel
  rw [h2]

/-- Art. 181(11) carve-out witness: at 1,500 days under Art. 181(3) evasion, penalty is 240% of principal (> 100%). -/
theorem nonDeclaration_evasion_exceeds_principal_at_1500 (principalBani : Bani) (dueDay : Day)
    (hp : 0 < principalBani) :
    (principalBani : Rat) < nonDeclarationBasicBeforeThresholdRat principalBani dueDay (dueDay + 1500) .evasionIncreased100 := by
  rw [nonDeclaration_evasion_rate_uncapped]
  have hd : delayDays dueDay (dueDay + 1500) = 1500 := delayDays_add_nat dueDay 1500
  rw [hd, Rat.mul_assoc]
  have h1500 : ((1500 : Nat) : Rat) * ((16 : Rat) / 10000) = (24 : Rat) / 10 := by decide +kernel
  rw [h1500]
  have hlt : (1 : Rat) < (24 : Rat) / 10 := by decide +kernel
  have hpRat : (0 : Rat) < (principalBani : Rat) := rat_intCast_pos_of_pos hp
  have hmul := Rat.mul_lt_mul_of_pos_left hlt hpRat
  rw [Rat.mul_one] at hmul
  exact hmul

/-- Art. 181(6) universal de minimis theorem: when the basic penalty BEFORE reduction is strictly below
    50 lei (`5000` bani), neither establishment nor payable penalty occurs (`0`). -/
theorem nonDeclaration_below_50_lei_waived (principalBani : Bani) (dueDay payDay : Day)
    (regime : Art181Regime)
    (h : nonDeclarationBasicBeforeThresholdRat principalBani dueDay payDay regime < (5000 : Rat)) :
    nonDeclarationEstablishedRat principalBani dueDay payDay regime = 0 ∧
    nonDeclarationPenaltyDueRat principalBani dueDay payDay regime = 0 := by
  have hEst : nonDeclarationEstablishedRat principalBani dueDay payDay regime = 0 := by
    unfold nonDeclarationEstablishedRat art181DeMinimisBani
    simp [h]
  refine ⟨hEst, ?_⟩
  unfold nonDeclarationPenaltyDueRat
  rw [hEst]
  cases regime <;> simp

/-- BLOCKER 3 regression theorem (CPF Art. 181(6) BEFORE Art. 181(2)(a)):
    On `1,000 lei` (`100_000` bani) for `125` days:
    - Basic established penalty = `100 lei` (`10_000` bani ≥ 50 lei, so established!),
    - After the 75% timely-payment reduction (Art. 181(2)(a)), payable penalty = `25 lei` (`2_500` bani, NOT `0`!). -/
theorem art181_100lei_established_reduced75_leaves_25lei (dueDay : Day) :
    nonDeclarationEstablishedRat 100000 dueDay (dueDay + 125) .reduced75 = 10000 ∧
    nonDeclarationPenaltyDueRat 100000 dueDay (dueDay + 125) .reduced75 = 2500 := by
  have hd : delayDays dueDay (dueDay + 125) = 125 := delayDays_add_nat dueDay 125
  have hraw : nonDeclarationRawRat 100000 dueDay (dueDay + 125) = 10000 := by
    simp only [nonDeclarationRawRat, art181DailyRate_toRat, hd]
    decide +kernel
  simp only [nonDeclarationPenaltyDueRat, nonDeclarationEstablishedRat, nonDeclarationBasicBeforeThresholdRat,
    nonDeclarationCappedBaseRat, hraw, art181DeMinimisBani, RatUtil.minRat]
  decide +kernel

/-- Art. 181(6) waiver witness: on `1,000 lei` (`100_000` bani) for `60` days,
    basic penalty = `48 lei` (`4_800` bani < 50 lei) -> NOT established (`0`), payable = `0` (both standard & reduced75). -/
theorem art181_48lei_below_50lei_waived (dueDay : Day) :
    nonDeclarationBasicBeforeThresholdRat 100000 dueDay (dueDay + 60) .standard = 4800 ∧
    nonDeclarationEstablishedRat 100000 dueDay (dueDay + 60) .standard = 0 ∧
    nonDeclarationPenaltyDueRat 100000 dueDay (dueDay + 60) .standard = 0 ∧
    nonDeclarationPenaltyDueRat 100000 dueDay (dueDay + 60) .reduced75 = 0 := by
  have hd : delayDays dueDay (dueDay + 60) = 60 := delayDays_add_nat dueDay 60
  have hraw : nonDeclarationRawRat 100000 dueDay (dueDay + 60) = 4800 := by
    simp only [nonDeclarationRawRat, art181DailyRate_toRat, hd]
    decide +kernel
  simp only [nonDeclarationPenaltyDueRat, nonDeclarationEstablishedRat, nonDeclarationBasicBeforeThresholdRat,
    nonDeclarationCappedBaseRat, hraw, art181DeMinimisBani, RatUtil.minRat]
  decide +kernel

/-- Exact 50-lei boundary witness: on `1,250 lei` (`125_000` bani) for `50` days,
    basic penalty = exact `50 lei` (`5_000` bani, meets threshold -> established!). -/
theorem art181_exact_50lei_established (dueDay : Day) :
    nonDeclarationEstablishedRat 125000 dueDay (dueDay + 50) .standard = 5000 ∧
    nonDeclarationPenaltyDueRat 125000 dueDay (dueDay + 50) .reduced75 = 1250 := by
  have hd : delayDays dueDay (dueDay + 50) = 50 := delayDays_add_nat dueDay 50
  have hraw : nonDeclarationRawRat 125000 dueDay (dueDay + 50) = 5000 := by
    simp only [nonDeclarationRawRat, art181DailyRate_toRat, hd]
    decide +kernel
  simp only [nonDeclarationPenaltyDueRat, nonDeclarationEstablishedRat, nonDeclarationBasicBeforeThresholdRat,
    nonDeclarationCappedBaseRat, hraw, art181DeMinimisBani, RatUtil.minRat]
  decide +kernel

/-- OPANAF 727/2019 Annex 1 Ch. II point 11 rounding regression:
    On `6,312.50 lei` (`631_250` bani) for `10` days, exact basic Art. 181 amount is `50.50 lei` (`5_050` bani);
    OPANAF 727/2019 half-up rounding issues `51 lei` (`5_100` bani), contrasting with D212 half-down (`50 lei`). -/
theorem art181_opanaf_727_2019_half_up_50_50_to_51 (dueDay : Day) :
    nonDeclarationEstablishedRat 631250 dueDay (dueDay + 10) .standard = 5050 ∧
    roundHalfUpRat (nonDeclarationEstablishedRat 631250 dueDay (dueDay + 10) .standard) = 5100 ∧
    roundArt66HalfDownRat (nonDeclarationEstablishedRat 631250 dueDay (dueDay + 10) .standard) = 5000 := by
  have hd : delayDays dueDay (dueDay + 10) = 10 := delayDays_add_nat dueDay 10
  have hraw : nonDeclarationRawRat 631250 dueDay (dueDay + 10) = 5050 := by
    simp only [nonDeclarationRawRat, art181DailyRate_toRat, hd]
    decide +kernel
  have hest : nonDeclarationEstablishedRat 631250 dueDay (dueDay + 10) .standard = 5050 := by
    simp only [nonDeclarationEstablishedRat, nonDeclarationBasicBeforeThresholdRat, nonDeclarationCappedBaseRat,
      hraw, art181DeMinimisBani, RatUtil.minRat]
    decide +kernel
  refine ⟨hest, ?_, ?_⟩
  · rw [hest]
    decide +kernel
  · rw [hest]
    decide +kernel

/-- Regression theorem for BUG-L3-01 (OPANAF 727/2019 Anexa nr. 2 whole-leu payable decision for `.reduced75`):
    - `1,000 lei` (`100_000` bani) for `125` days, `.reduced75`: payable decision = **`25 lei`** (`2_500` bani);
    - `500 lei` (`50_000` bani) for `125` days, `.reduced75`: exact payable = `12.50 lei` (`1_250` bani),
      half-up rounded payable decision = **`13 lei`** (`1_300` bani), contrasting with established `50 lei` (`5_000` bani). -/
theorem cpf_reg_bug_l3_01_payable_decision_reduced75_rounding :
    let due := ymd 2026 1 5
    evalNonDeclarationPayableDecisionBani 100000 due (due + 125) .reduced75 = .value 2500 ∧
    nonDeclarationPenaltyDueRat 50000 due (due + 125) .reduced75 = 1250 ∧
    evalNonDeclarationPayableDecisionBani 50000 due (due + 125) .reduced75 = .value 1300 ∧
    evalNonDeclarationAssessedDecisionBani 50000 due (due + 125) .reduced75 = .value 5000 := by
  decide +kernel

/-- The decision amounts answer before coverage for a first accrual day before `2025-01-01`, and otherwise
    round as `art181_opanaf_727_2019_half_up_50_50_to_51` shows. -/
theorem nonDeclarationDecisionBani_coverage :
    evalNonDeclarationAssessedDecisionBani 631250 (ymd 2024 12 30) (ymd 2025 1 9) .standard =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalNonDeclarationPayableDecisionBani 631250 (ymd 2024 12 30) (ymd 2025 1 9) .standard =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalNonDeclarationAssessedDecisionBani 631250 (ymd 2025 1 31) (ymd 2025 2 10) .standard = .value 5100 := by
  decide +kernel

/-! ### Unified Accessory Obligation Bridge (Art. 174 + Art. 176 + Art. 181) -/

/-- Full accessory breakdown enforcing CPF Art. 176(4) and Art. 181(4). -/
structure AccessoryBreakdown where
  interest : Rat
  latePenalty : Rat
  nonDeclarationPenalty : Rat
deriving DecidableEq, Repr

def AccessoryBreakdown.total (a : AccessoryBreakdown) : Rat :=
  a.interest + a.latePenalty + a.nonDeclarationPenalty

/-- CPF Art. 176(4) statutory predicate: whether an Art. 181 non-declaration penalty is actually OWED
    (strictly positive payable Art. 181 penalty). `.relianceExempt` (Art. 181(7)), `.omittedFromReport`
    (Art. 181(8)), and sub-50-lei non-established amounts (Art. 181(6)) yield `false` and therefore do NOT
    blindly suppress Art. 176 late-payment penalties. -/
def art181PenaltyIsOwed (principalBani : Bani) (dueDay payDay : Day)
    (art181Regime : Option Art181Regime) : Bool :=
  match art181Regime with
  | none => false
  | some r => decide (0 < nonDeclarationPenaltyDueRat principalBani dueDay payDay r)

/-- Compute statutory accessories for an unchanged positive central-budget principal tax claim:
    - Art. 174 interest always accrues (Art. 181(4)).
    - Art. 176 late-payment penalty is excluded IF AND ONLY IF an Art. 181 penalty is actually owed (Art. 176(4)).
    - In particular, `.relianceExempt` (Art. 181(7)) and `.omittedFromReport` (Art. 181(8)) do NOT suppress Art. 176. -/
def computeAccessories (principalBani : Bani) (dueDay payDay : Day)
    (art181Regime : Option Art181Regime) : AccessoryBreakdown :=
  let owed181 := art181PenaltyIsOwed principalBani dueDay payDay art181Regime
  let nonDecl :=
    match art181Regime with
    | none => 0
    | some r => nonDeclarationPenaltyDueRat principalBani dueDay payDay r
  { interest := interestDueRat principalBani dueDay payDay
    latePenalty := latePenaltyDueRat principalBani dueDay payDay owed181
    nonDeclarationPenalty := nonDecl }

/-- Non-cumulation invariant (CPF Art. 176 alin. (4)):
    Art. 176 late-payment penalty and Art. 181 non-declaration penalty NEVER both apply positively to the same claim. -/
theorem art176_art181_mutually_exclusive (principalBani : Bani) (dueDay payDay : Day)
    (art181Regime : Option Art181Regime) :
    (computeAccessories principalBani dueDay payDay art181Regime).latePenalty = 0 ∨
    (computeAccessories principalBani dueDay payDay art181Regime).nonDeclarationPenalty = 0 := by
  unfold computeAccessories art181PenaltyIsOwed
  cases art181Regime with
  | none =>
      right
      rfl
  | some r =>
      by_cases hPos : 0 < nonDeclarationPenaltyDueRat principalBani dueDay payDay r
      · left
        simp [hPos, latePenaltyDueRat]
      · right
        have hGe : 0 ≤ nonDeclarationPenaltyDueRat principalBani dueDay payDay r :=
          nonDeclarationPenaltyDueRat_nonneg principalBani dueDay payDay r
        have hLe : nonDeclarationPenaltyDueRat principalBani dueDay payDay r ≤ 0 :=
          Rat.not_lt.mp hPos
        exact Rat.le_antisymm hLe hGe

/-- Regression (CPF Art. 176(4) vs Art. 181(7)): `.relianceExempt` does NOT suppress Art. 176 late penalty! -/
theorem art176_not_suppressed_by_relianceExempt (principalBani : Bani) (dueDay payDay : Day) :
    (computeAccessories principalBani dueDay payDay (some .relianceExempt)).latePenalty =
      latePenaltyDueRat principalBani dueDay payDay false := by
  unfold computeAccessories art181PenaltyIsOwed nonDeclarationPenaltyDueRat nonDeclarationEstablishedRat
    nonDeclarationBasicBeforeThresholdRat art181DeMinimisBani
  simp

/-- Regression (CPF Art. 176(4) vs Art. 181(8)): `.omittedFromReport` does NOT suppress Art. 176 late penalty! -/
theorem art176_not_suppressed_by_omittedFromReport (principalBani : Bani) (dueDay payDay : Day) :
    (computeAccessories principalBani dueDay payDay (some .omittedFromReport)).latePenalty =
      latePenaltyDueRat principalBani dueDay payDay false := by
  unfold computeAccessories art181PenaltyIsOwed nonDeclarationPenaltyDueRat nonDeclarationEstablishedRat
    nonDeclarationBasicBeforeThresholdRat art181DeMinimisBani
  simp

/-- Positive Art. 181 witness: when Art. 181 is owed (`1,000 lei` for `125` days, `.reduced75`),
    Art. 181 payable is `25 lei` (`2_500` bani), Art. 176 is excluded (`0`), and Art. 174 interest (`25 lei`) survives! -/
theorem accessories_art181_reduced75_1000lei_125d (dueDay : Day) :
    let acc := computeAccessories 100000 dueDay (dueDay + 125) (some .reduced75)
    acc.interest = 2500 ∧ acc.latePenalty = 0 ∧ acc.nonDeclarationPenalty = 2500 := by
  have hd : delayDays dueDay (dueDay + 125) = 125 := delayDays_add_nat dueDay 125
  have h181 : nonDeclarationPenaltyDueRat 100000 dueDay (dueDay + 125) .reduced75 = 2500 :=
    (art181_100lei_established_reduced75_leaves_25lei dueDay).2
  have h174 : interestDueRat 100000 dueDay (dueDay + 125) = 2500 := by
    simp only [interestDueRat, art174DailyRate_toRat, hd]
    decide +kernel
  have hpos : (0 : Rat) < 2500 := by decide +kernel
  simp only [computeAccessories, art181PenaltyIsOwed, h174, h181, hpos, decide_true, ↓reduceIte,
    latePenaltyDueRat, and_self]

/-- CPF Art. 181 alin. (4): applying Art. 181 never eliminates Art. 174 interest. -/
theorem art181_preserves_art174_interest (principalBani : Bani) (dueDay payDay : Day)
    (r : Art181Regime) :
    (computeAccessories principalBani dueDay payDay (some r)).interest =
      interestDueRat principalBani dueDay payDay := rfl

/-- Verdict-wrapped accessory computation: if tax evasion status or Art. 181 regime is disputed /
    awaiting judicial determination (Art. 181(3)), returns a typed `Verdict.blocked` instead of guessing. -/
def evalAccessoriesVerdict (principalBani : Bani) (dueDay payDay : Day)
    (art181Regime : Option Art181Regime) (evasionPendingCourt : Bool) :
    Verdict AccessoryBreakdown :=
  if evasionPendingCourt then
    .blocked (.disputed 18103)
  else
    .value (computeAccessories principalBani dueDay payDay art181Regime)

theorem accessoriesVerdict_complete_when_settled (principalBani : Bani) (dueDay payDay : Day)
    (art181Regime : Option Art181Regime) :
    (evalAccessoriesVerdict principalBani dueDay payDay art181Regime false).isComplete = true := rfl

/-! ## 7. Art. 110-111 Baseline Prescription Dates, Interruptions & Suspensions

Scope & Legal Boundaries:
- **Baseline dates only**: pure CPF Art. 110(1)-(2) (5 years from 1 July following `taxYear`) and Art. 110(3)-(4)
  (10 years from criminal offense date, conditioned on a final criminal court judgment) determine **baseline**
  prescription dates ONLY. Actual prescription in a concrete case depends on `Art. 111(1)` interruption events
  (which restart the 5-year clock from the event date) and `Art. 111(2)` suspension intervals!
- **CPC Arts. 181-182 anniversary endpoint nuance**: CPF Art. 75 refers to civil-procedure time computation
  (`CPC Arts. 181-182`), under which the exact anniversary day (e.g., 1 July `Y+6`, or the next working day if
  non-working) may be treated as the last assessable day through its end rather than the first barred day.
  To avoid overstating either reading without case-specific authority, `BaselinePrescriptionStatus` explicitly
  separates `.beforeStart` (clock not yet started — NOT a bar on assessment!), `.active` (strictly before
  anniversary), `.onAnniversaryDay` (subject to CPC 181-182 endpoint interpretation), and `.prescribed`
  (strictly after the anniversary day, absent Art. 111 events).
-/

/-- Adds `years` to civil date `(y, m, d)` following CPC Art. 181 alin. (1) pct. 3:
    if the target month has fewer days (e.g., 29 Feb in a non-leap year), clamps to the last day of that month. -/
def addYears (y : Int) (m d : Nat) (years : Int) : Day :=
  let y' := y + years
  let maxD := daysInMonth y' m
  let d' := if d ≤ maxD then d else maxD
  ymd y' m d'

/-- Exact inverse of `RoFiscal.Core.ymd`, delegating to `RoFiscal.Core.dayToYmd`. -/
def civilFromDays (d : Day) : Int × Nat × Nat :=
  RoFiscal.Core.dayToYmd d

/-- Adds `months` calendar months to `d : Day` following `CPC Art. 181(1) pct. 3` & `Codul civil Art. 2552`
    (month-end clamping when the target month has fewer days, e.g., `2026-08-31 + 6m = 2027-02-28`,
    `2027-08-31 + 6m = 2028-02-29`). Used to enforce `Codul civil Art. 2534(2)`'s 6-month post-suspension floor! -/
def addMonthsToDay (d : Day) (months : Nat) : Day :=
  let (y, m, day) := civilFromDays d
  let totalM : Int := (m : Int) - 1 + (months : Int)
  let y' : Int := y + Int.ediv totalM 12
  let m' : Nat := (Int.emod totalM 12).toNat + 1
  let maxD : Nat := daysInMonth y' m'
  let day' : Nat := if day ≤ maxD then day else maxD
  ymd y' m' day'

/-- Baseline CPF Art. 110 alin. (2): standard 5-year prescription clock starts on 1 July of `taxYear + 1`. -/
def baselineStandardPrescriptionStart (taxYear : Int) : Day :=
  ymd (taxYear + 1) 7 1

/-- Baseline CPF Art. 110 alin. (1)-(2): standard 5-year prescription anniversary is 1 July of `taxYear + 6`
    (subject to `Art. 111(1)` interruptions and `Art. 111(2)` suspension intervals). -/
def baselineStandardPrescriptionAnniversary (taxYear : Int) : Day :=
  ymd (taxYear + 6) 7 1

/-- Baseline half-open 5-year prescription window `[1 July (Y+1), 1 July (Y+6))` prior to any Art. 111 events. -/
def baselineStandardPrescriptionWindow (taxYear : Int) : Window :=
  { first := baselineStandardPrescriptionStart taxYear
    stop := some (baselineStandardPrescriptionAnniversary taxYear) }

/-- Baseline CPF Art. 110 alin. (3)-(4): 10-year criminal evasion prescription starts on the exact date
    the criminal offense was committed (`data savarsirii faptei`), contingent on a final criminal judgment. -/
def baselineCriminalPrescriptionStart (offenseYear : Int) (offenseMonth offenseDay : Nat) : Day :=
  ymd offenseYear offenseMonth offenseDay

/-- Baseline CPF Art. 110 alin. (3)-(4) 10-year criminal prescription anniversary (CPC Art. 181(1) pct. 3 leap clamp). -/
def baselineCriminalPrescriptionAnniversary (offenseYear : Int) (offenseMonth offenseDay : Nat) : Day :=
  addYears offenseYear offenseMonth offenseDay 10

/-- Typed status distinguishing pre-start (not a bar on assessment!), strictly active, exact anniversary
    endpoint (CPC Art. 181-182 nuance), and strictly prescribed. -/
inductive BaselinePrescriptionStatus where
  | beforeStart      -- assessment day < start of prescription clock (assessment is NOT barred)
  | active           -- strictly within `[start, expiry)`
  | onAnniversaryDay -- assessment day == expiry anniversary (exclusive vs CPC Art. 181-182 inclusive nuance)
  | prescribed       -- strictly past the expiry anniversary (barred absent Art. 111 events)
deriving DecidableEq, Repr

/-- Evaluates baseline prescription status given `(startDay, expiryDay)` and `assessmentDay`. -/
def baselineStatus (startDay expiryDay assessmentDay : Day) : BaselinePrescriptionStatus :=
  if assessmentDay < startDay then
    .beforeStart
  else if assessmentDay < expiryDay then
    .active
  else if assessmentDay == expiryDay then
    .onAnniversaryDay
  else
    .prescribed

/-- Baseline standard 5-year prescription final deadline day after CPF Art. 75 + CPC Art. 181(2)
    forward roll past non-working days (weekends and statutory holidays). -/
def baselineStandardPrescriptionFinalDay (taxYear : Int)
    (holidays : List Day := roHolidaysFullSpan) : Day :=
  nextWorkingDay (baselineStandardPrescriptionAnniversary taxYear) holidays

/-- Baseline standard 5-year prescription status for `taxYear` (assuming NO Art. 111 interruptions or
    suspensions), applying CPF Art. 75 + CPC Art. 181(2) non-working-day extension on the end day. -/
def checkBaselineStandardPrescription (taxYear : Int) (assessmentDay : Day)
    (holidays : List Day := roHolidaysFullSpan) : BaselinePrescriptionStatus :=
  baselineStatus
    (baselineStandardPrescriptionStart taxYear)
    (baselineStandardPrescriptionFinalDay taxYear holidays)
    assessmentDay

/-- Range-guarded Verdict entrypoint for baseline standard 5-year prescription (Opus C-7r):
    blocks with `.missing [.historicalText 139 1]` whenever the anniversary or rolled final day
    falls outside `[2025-01-01, 2032-12-31]`. -/
def evalBaselineStandardPrescriptionVerdict (taxYear : Int) (assessmentDay : Day)
    (holidays : List Day := roHolidaysFullSpan) : Verdict BaselinePrescriptionStatus :=
  Core.Verdict.map
    (fun finalDay => baselineStatus (baselineStandardPrescriptionStart taxYear) finalDay assessmentDay)
    (evalNextWorkingDayVerdict (baselineStandardPrescriptionAnniversary taxYear) holidays)

/-- Verdict-wrapped baseline 10-year criminal prescription check (CPF Art. 110(3)-(4) + CPF Art. 75 / CPC Art. 181(2)):
    1. Rejects impossible calendar dates (`!validDate offenseYear offenseMonth offenseDay`) with `.blocked (.conflict 1102 1102)`.
    2. Requires `hasFinalCriminalJudgment = true` per Art. 110(4); otherwise returns `.blocked (.disputed 11004)`.
    3. Rolls the raw 10-year expiry `addYears offenseYear offenseMonth offenseDay 10` through `evalNextWorkingDayVerdict`
       (enforcing BOTH CPC Art. 181(2) weekend/holiday extension AND the `[2025-01-01, 2032-12-31]` holiday guard). -/
def evalBaselineCriminalPrescriptionVerdict
    (offenseYear : Int) (offenseMonth offenseDay : Nat)
    (assessmentDay : Day) (hasFinalCriminalJudgment : Bool)
    (holidays : List Day := roHolidaysFullSpan) :
    Verdict BaselinePrescriptionStatus :=
  if !validDate offenseYear offenseMonth offenseDay then
    .blocked (.conflict 1102 1102)
  else if !hasFinalCriminalJudgment then
    .blocked (.disputed 11004)
  else
    let rawExp := addYears offenseYear offenseMonth offenseDay 10
    Core.Verdict.map
      (fun finalDay => baselineStatus
        (baselineCriminalPrescriptionStart offenseYear offenseMonth offenseDay)
        finalDay
        assessmentDay)
      (evalNextWorkingDayVerdict rawExp holidays)

/-- Statutory CPF Art. 111 events modifying a running baseline prescription period. -/
inductive PrescriptionEvent where
  | art111_1_interruption (eventYear : Int) (eventMonth eventDay : Nat)
      -- CPF Art. 111(1): e.g., voluntary corrective return (Art. 105) on or before final day -> restarts a fresh 5-year clock!
  | art111_2_suspension (startDay endDayExcl : Day)
      -- CPF Art. 111(2): qualifying dated suspension interval `[startDay, endDayExcl)` overlapping the running clock
deriving DecidableEq, Repr

/-- Insert a half-open interval `(start, end)` into a start-sorted list (structurally terminating). -/
def insertIntervalByStart (iv : Day × Day) : List (Day × Day) → List (Day × Day)
  | [] => [iv]
  | x :: xs =>
      if iv.1 ≤ x.1 then iv :: x :: xs
      else x :: insertIntervalByStart iv xs

/-- Insertion-sort a list of intervals by start day (structurally terminating). -/
def sortIntervalsByStart : List (Day × Day) → List (Day × Day)
  | [] => []
  | x :: xs => insertIntervalByStart x (sortIntervalsByStart xs)

/-- Single linear merge pass over start-sorted intervals, collapsing overlapping and adjacent ranges
    `[s1, e1)` and `[s2, e2)` whenever `s2 ≤ e1` (structurally terminating). -/
def mergeSortedIntervalsAux (cur : Day × Day) : List (Day × Day) → List (Day × Day)
  | [] => [cur]
  | x :: xs =>
      if x.1 ≤ cur.2 then
        mergeSortedIntervalsAux (cur.1, max cur.2 x.2) xs
      else
        cur :: mergeSortedIntervalsAux x xs

/-- Normalizes and merges overlapping/adjacent half-open suspension intervals `[s, e)` into disjoint
    sorted intervals, discarding empty or reversed intervals (`e ≤ s`). -/
def mergeIntervals (ivs : List (Day × Day)) : List (Day × Day) :=
  let valid := ivs.filter (fun iv => decide (iv.1 < iv.2))
  match sortIntervalsByStart valid with
  | [] => []
  | x :: xs => mergeSortedIntervalsAux x xs

/-- Sum of positive lengths of a list of disjoint half-open intervals. -/
def intervalsTotalLength (ivs : List (Day × Day)) : Int :=
  ivs.foldl (fun acc iv => acc + (if iv.1 < iv.2 then iv.2 - iv.1 else 0)) 0

/-- Maximum exclusive end day across normalized intervals (0 if empty). -/
def intervalsMaxEnd (ivs : List (Day × Day)) : Day :=
  ivs.foldl (fun acc iv => max acc iv.2) 0

private theorem foldl_max_end_ge_acc : ∀ (ivs : List (Day × Day)) (acc : Day),
    acc ≤ ivs.foldl (fun a iv => max a iv.2) acc
  | [], acc => Int.le_refl acc
  | x :: xs, acc => by
      simp only [List.foldl]
      exact Int.le_trans (Int.le_max_left acc x.2) (foldl_max_end_ge_acc xs (max acc x.2))

private theorem foldl_max_end_ge_mem : ∀ (ivs : List (Day × Day)) (acc : Day) {iv : Day × Day},
    iv ∈ ivs → iv.2 ≤ ivs.foldl (fun a p => max a p.2) acc
  | [], _, _, h => nomatch h
  | x :: xs, acc, iv, h => by
      simp only [List.foldl]
      cases h with
      | head _ =>
          exact Int.le_trans (Int.le_max_right acc x.2) (foldl_max_end_ge_acc xs (max acc x.2))
      | tail _ hmem =>
          exact foldl_max_end_ge_mem xs (max acc x.2) hmem

/-- Every interval in `ivs` has exclusive end day `≤ intervalsMaxEnd ivs`. -/
theorem intervalsMaxEnd_ge_of_mem {ivs : List (Day × Day)} {iv : Day × Day} (h : iv ∈ ivs) :
    iv.2 ≤ intervalsMaxEnd ivs :=
  foldl_max_end_ge_mem ivs 0 h

private theorem mem_insertIntervalByStart {iv y : Day × Day} : ∀ {xs : List (Day × Day)},
    y ∈ insertIntervalByStart iv xs ↔ y = iv ∨ y ∈ xs
  | [] => by simp [insertIntervalByStart]
  | x :: xs => by
      simp only [insertIntervalByStart]
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, mem_insertIntervalByStart]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem mem_sortIntervalsByStart {y : Day × Day} : ∀ {xs : List (Day × Day)},
    y ∈ sortIntervalsByStart xs ↔ y ∈ xs
  | [] => by simp [sortIntervalsByStart]
  | x :: xs => by
      simp only [sortIntervalsByStart, mem_insertIntervalByStart, mem_sortIntervalsByStart, List.mem_cons]

private theorem mergeSortedIntervalsAux_covers :
    ∀ (xs : List (Day × Day)) (cur : Day × Day),
      (∃ iv ∈ mergeSortedIntervalsAux cur xs, cur.2 ≤ iv.2) ∧
      (∀ y ∈ xs, ∃ iv ∈ mergeSortedIntervalsAux cur xs, y.2 ≤ iv.2)
  | [], cur => by
      refine ⟨⟨cur, by simp [mergeSortedIntervalsAux], Int.le_refl _⟩, ?_⟩
      intro y hy
      cases hy
  | x :: xs, cur => by
      simp only [mergeSortedIntervalsAux]
      split
      · have ⟨hcur, hxs⟩ := mergeSortedIntervalsAux_covers xs (cur.1, max cur.2 x.2)
        refine ⟨?_, ?_⟩
        · obtain ⟨iv, hiv, hle⟩ := hcur
          exact ⟨iv, hiv, Int.le_trans (Int.le_max_left cur.2 x.2) hle⟩
        · intro y hy
          cases hy with
          | head _ =>
              obtain ⟨iv, hiv, hle⟩ := hcur
              exact ⟨iv, hiv, Int.le_trans (Int.le_max_right cur.2 x.2) hle⟩
          | tail _ hmem =>
              exact hxs y hmem
      · have ⟨hx, hxs⟩ := mergeSortedIntervalsAux_covers xs x
        refine ⟨⟨cur, List.Mem.head _, Int.le_refl _⟩, ?_⟩
        intro y hy
        cases hy with
        | head _ =>
            obtain ⟨iv, hiv, hle⟩ := hx
            exact ⟨iv, List.Mem.tail cur hiv, hle⟩
        | tail _ hmem =>
            obtain ⟨iv, hiv, hle⟩ := hxs y hmem
            exact ⟨iv, List.Mem.tail cur hiv, hle⟩

/-- Any positive-length interval in `ivs` is covered by `intervalsMaxEnd (mergeIntervals ivs)`. -/
theorem mergeIntervals_maxEnd_ge_of_mem {ivs : List (Day × Day)} {iv : Day × Day}
    (hmem : iv ∈ ivs) (hpos : iv.1 < iv.2) :
    iv.2 ≤ intervalsMaxEnd (mergeIntervals ivs) := by
  unfold mergeIntervals
  dsimp only
  have hvalid : iv ∈ ivs.filter (fun p => decide (p.1 < p.2)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hpos⟩
  have hsorted : iv ∈ sortIntervalsByStart (ivs.filter (fun p => decide (p.1 < p.2))) :=
    mem_sortIntervalsByStart.mpr hvalid
  cases hEq : sortIntervalsByStart (ivs.filter (fun p => decide (p.1 < p.2))) with
  | nil =>
      rw [hEq] at hsorted
      cases hsorted
  | cons x xs =>
      rw [hEq] at hsorted
      have ⟨hx, hxs⟩ := mergeSortedIntervalsAux_covers xs x
      cases hsorted with
      | head _ =>
          obtain ⟨m, hm, hle⟩ := hx
          exact Int.le_trans hle (intervalsMaxEnd_ge_of_mem hm)
      | tail _ htail =>
          obtain ⟨m, hm, hle⟩ := hxs iv htail
          exact Int.le_trans hle (intervalsMaxEnd_ge_of_mem hm)

/-- Exact total calendar days covered by the set-theoretic union of half-open intervals `[s, e)`
    (ensures overlapping Art. 111(2) suspensions are never double-counted). -/
def unionLength (ivs : List (Day × Day)) : Int :=
  intervalsTotalLength (mergeIntervals ivs)

/-- Running prescription window state tracked across CPF Art. 111 events:
    - `termStart`: start day of the current 5-year clock (baseline `1 July (Y+1)`, or last interruption day).
    - `baseTermExpiry`: unextended expiry of the current clock before active Art. 111(2) suspensions.
    - `termExpiry`: raw unrolled expiry including the union of active Art. 111(2) suspensions.
    - `suspensions`: normalized disjoint half-open suspension intervals accrued on the current clock. -/
structure PrescriptionWindow where
  termStart : Day
  baseTermExpiry : Day
  termExpiry : Day
  suspensions : List (Day × Day) := []
deriving DecidableEq, Repr

/-- Applies a single chronologically ordered CPF Art. 111 event to the running prescription state
    using the CPF Art. 75 + CPC Art. 181(2) rolled final working day `legalFinalDay := nextWorkingDay state.termExpiry holidays`:
    - `art111_1_interruption` (C-20, C-23 / Astra #1 / V2 Blocker): an interruption on day `evDay` restarts the
      applicable 5- or 10-year clock iff `state.termStart ≤ evDay ∧ evDay ≤ legalFinalDay` (inclusive of BOTH the raw anniversary
      day and any CPC Art. 181(2)-rolled final working day!), preserves any still-running suspension tails
      strictly after `evDay` (`tailSusp`), and NEVER shortens the term
      (`termExpiry := max (max state.termExpiry baseWithTail) art2534Floor`), matching `ProcSanctions.evalPrescription` bit-for-bit.
    - `art111_2_suspension s e` (Astra #1, Astra #2, C-21, C-23, C-24, **Opus `BUG-11`**): if the qualifying
      suspension begins on or before `legalFinalDay` (`s ≤ legalFinalDay`) with positive post-start duration
      (`effStart := max s state.termStart < e`), it merges `(effStart, e)` into `state.suspensions` via
      `mergeIntervals` so overlapping/nested suspensions are counted ONCE (set-theoretic union), and extends
      `termExpiry` to `max (max state.termExpiry (state.baseTermExpiry + totalSuspended)) art2534Floor`.
      By default (`applyArt2534Tail := true`), `CPF Art. 3(2)` + `Codul civil Art. 2534(2)` enforce the statutory
      **6-month minimum post-suspension floor** (`art2534Floor := max maxEnd (addMonthsToDay maxEnd 6)`), because
      CPF Art. 110's 5-year prescription exceeds 6 months and CPF Art. 111 regulates only suspension grounds,
      not effects (pass `applyArt2534Tail := false` for pure day-addition comparison without the Civil Code tail). -/
def applyPrescriptionEvent (state : PrescriptionWindow) (ev : PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true)
    (criminal : Bool := false) : PrescriptionWindow :=
  let legalFinalDay := nextWorkingDay state.termExpiry holidays
  match ev with
  | .art111_1_interruption y m d =>
      let evDay := ymd y m d
      if state.termStart ≤ evDay && evDay ≤ legalFinalDay then
        let newAnchorBase := addYears y m d (if criminal then 10 else 5)
        let tailSusp := mergeIntervals (state.suspensions.filterMap fun p =>
          if evDay < p.2 then some (max p.1 evDay, p.2) else none)
        let totalSuspended := intervalsTotalLength tailSusp
        let maxEnd := intervalsMaxEnd tailSusp
        let baseWithTail := newAnchorBase + totalSuspended
        let art2534Floor :=
          if tailSusp.isEmpty then baseWithTail
          else if applyArt2534Tail then max maxEnd (addMonthsToDay maxEnd 6) else maxEnd
        { termStart := evDay
          baseTermExpiry := newAnchorBase
          termExpiry := max (max state.termExpiry baseWithTail) art2534Floor
          suspensions := tailSusp }
      else
        state
  | .art111_2_suspension s e =>
      let effStart := max s state.termStart
      if s ≤ legalFinalDay && effStart < e then
        let merged := mergeIntervals ((effStart, e) :: state.suspensions)
        let totalSuspended := intervalsTotalLength merged
        let maxEnd := intervalsMaxEnd merged
        let art2534Floor := if applyArt2534Tail then max maxEnd (addMonthsToDay maxEnd 6) else maxEnd
        { state with
          termExpiry := max (max state.termExpiry (state.baseTermExpiry + totalSuspended)) art2534Floor
          suspensions := merged }
      else
        state

/-- Universal monotonicity (C-20 / C-21 / C-23 / C-24 / Astra #1-#2 / BUG-11): no CPF Art. 111 event ever shortens an active prescription expiry. -/
theorem applyPrescriptionEvent_never_shortens (state : PrescriptionWindow) (ev : PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true) :
    state.termExpiry ≤ (applyPrescriptionEvent state ev holidays applyArt2534Tail).termExpiry := by
  unfold applyPrescriptionEvent
  cases ev with
  | art111_1_interruption y m d =>
      dsimp only
      split
      · exact Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
      · exact Int.le_refl _
  | art111_2_suspension s e =>
      dsimp only
      split
      · exact Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
      · exact Int.le_refl _

/-- Universal C-24 / Astra #2 invariant: any accepted Art. 111(2) suspension `[s, e)`
    (starting on or before the CPC Art. 181(2)-rolled final working day with `max s state.termStart < e`)
    pushes `termExpiry` to at least `e`, so the claim can NEVER prescribe while the suspension is running. -/
theorem accepted_suspension_expiry_ge_end (state : PrescriptionWindow) (s e : Day)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true)
    (hs : s ≤ nextWorkingDay state.termExpiry holidays)
    (hpos : max s state.termStart < e) :
    e ≤ (applyPrescriptionEvent state (.art111_2_suspension s e) holidays applyArt2534Tail).termExpiry := by
  unfold applyPrescriptionEvent
  dsimp only
  have hcond : (decide (s ≤ nextWorkingDay state.termExpiry holidays) &&
      decide (max s state.termStart < e)) = true := by
    simp [hs, hpos]
  simp only [hcond, ↓reduceIte]
  have hmaxEnd : e ≤ intervalsMaxEnd (mergeIntervals ((max s state.termStart, e) :: state.suspensions)) :=
    mergeIntervals_maxEnd_ge_of_mem (List.Mem.head _) hpos
  cases applyArt2534Tail with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.le_trans hmaxEnd (Int.le_max_right _ _)
  | true =>
      simp only [↓reduceIte]
      exact Int.le_trans hmaxEnd (Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _))

/-- Universal `BUG-11` (`CPF Art. 3(2)` + `Codul civil Art. 2534(2)`) invariant: under the default Civil Code
    tail (`applyArt2534Tail = true`), any accepted Art. 111(2) suspension `[s, e)` pushes `termExpiry` to at
    least `addMonthsToDay (intervalsMaxEnd merged) 6` (6 full calendar months after the latest suspension ends)! -/
theorem accepted_suspension_expiry_ge_art2534_six_months (state : PrescriptionWindow) (s e : Day)
    (holidays : List Day := roHolidaysFullSpan)
    (hs : s ≤ nextWorkingDay state.termExpiry holidays)
    (hpos : max s state.termStart < e) :
    let merged := mergeIntervals ((max s state.termStart, e) :: state.suspensions)
    addMonthsToDay (intervalsMaxEnd merged) 6 ≤
      (applyPrescriptionEvent state (.art111_2_suspension s e) holidays true).termExpiry := by
  unfold applyPrescriptionEvent
  dsimp only
  have hcond : (decide (s ≤ nextWorkingDay state.termExpiry holidays) &&
      decide (max s state.termStart < e)) = true := by
    simp [hs, hpos]
  simp only [hcond, ↓reduceIte]
  exact Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)

/-- Universal C-24 corollary: every day `d < e` during an accepted Art. 111(2) suspension `[s, e)`
    lies strictly before the resulting CPC Art. 181(2)-rolled final working day (never `.prescribed`). -/
theorem accepted_suspension_active_before_end (state : PrescriptionWindow) (s e d : Day)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true)
    (hs : s ≤ nextWorkingDay state.termExpiry holidays)
    (hpos : max s state.termStart < e)
    (hd : d < e) :
    d < nextWorkingDay (applyPrescriptionEvent state (.art111_2_suspension s e) holidays applyArt2534Tail).termExpiry holidays := by
  have he := accepted_suspension_expiry_ge_end state s e holidays applyArt2534Tail hs hpos
  have hroll := nextWorkingDay_ge (applyPrescriptionEvent state (.art111_2_suspension s e) holidays applyArt2534Tail).termExpiry holidays
  exact Int.lt_of_lt_of_le hd (Int.le_trans he hroll)

private def PrescriptionEvent.start : PrescriptionEvent → Day
  | .art111_1_interruption y m d => ymd y m d
  | .art111_2_suspension s _ => s

/-- Replay by legal event date so an earlier suspension can extend the interruption window. -/
private def insertEvent (ev : PrescriptionEvent) : List PrescriptionEvent → List PrescriptionEvent
  | [] => [ev]
  | x :: xs => if ev.start ≤ x.start then ev :: x :: xs else x :: insertEvent ev xs

private def chronologicalEvents (events : List PrescriptionEvent) : List PrescriptionEvent :=
  events.foldr insertEvent []

/-- Replays CPF Art. 111 events against an initial `PrescriptionWindow`. -/
def applyPrescriptionEvents (state : PrescriptionWindow) (events : List PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true) : PrescriptionWindow :=
  (chronologicalEvents events).foldl (fun st ev => applyPrescriptionEvent st ev holidays applyArt2534Tail) state

/-- Applies a chronological list of CPF Art. 111 events to the baseline standard 5-year prescription state. -/
def effectiveStandardPrescriptionState (taxYear : Int) (events : List PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true) : PrescriptionWindow :=
  let anniv := baselineStandardPrescriptionAnniversary taxYear
  applyPrescriptionEvents
    { termStart := baselineStandardPrescriptionStart taxYear
      baseTermExpiry := anniv
      termExpiry := anniv
      suspensions := [] }
    events
    holidays
    applyArt2534Tail

/-- Applies a chronological list of CPF Art. 111 events to the baseline standard 5-year prescription expiry
    (raw unrolled expiry prior to CPC Art. 181(2) non-working-day extension). -/
def effectiveStandardPrescriptionExpiry (taxYear : Int) (events : List PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true) : Day :=
  (effectiveStandardPrescriptionState taxYear events holidays applyArt2534Tail).termExpiry

/-- Final deadline day for standard prescription after replaying CPF Art. 111 events and applying
    CPF Art. 75 + CPC Art. 181(2) forward roll past non-working days (weekends and statutory holidays). -/
def effectiveStandardPrescriptionFinalDay (taxYear : Int) (events : List PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true) : Day :=
  nextWorkingDay (effectiveStandardPrescriptionExpiry taxYear events holidays applyArt2534Tail) holidays

/-- Evaluates standard prescription status after replaying chronological CPF Art. 111 events and
    extending a non-working final expiry day to the next working day per CPF Art. 75 + CPC Art. 181(2):
    - `assessmentDay < startDay` -> `.beforeStart`
    - `assessmentDay < finalDay` -> `.active`
    - `assessmentDay == finalDay` -> `.onAnniversaryDay` (last inclusive day)
    - `finalDay < assessmentDay` -> `.prescribed`. -/
def checkStandardPrescriptionWithEvents (taxYear : Int) (events : List PrescriptionEvent)
    (assessmentDay : Day) (holidays : List Day := roHolidaysFullSpan)
    (applyArt2534Tail : Bool := true) : BaselinePrescriptionStatus :=
  let finalDay := effectiveStandardPrescriptionFinalDay taxYear events holidays applyArt2534Tail
  baselineStatus (baselineStandardPrescriptionStart taxYear) finalDay assessmentDay

/-- Range-guarded single Art. 111 event replay (Opus C-7r, BLOCKER-L3-03, & BUG-11):
    rejects impossible calendar dates on `.art111_1_interruption y m d` with `.blocked (.conflict 1111 1111)`,
    and blocks with `.missing [.historicalText 139 1]` if computing `legalFinalDay` requires rolling
    outside `[2025-01-01, 2032-12-31]`. -/
def evalPrescriptionEventVerdict (state : PrescriptionWindow) (ev : PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true)
    (criminal : Bool := false) : Verdict PrescriptionWindow :=
  match ev with
  | .art111_1_interruption y m d =>
      if !validDate y m d then
        .blocked (.conflict 1111 1111)
      else
        Core.Verdict.bind (evalNextWorkingDayVerdict state.termExpiry holidays) (fun _ =>
          .value (applyPrescriptionEvent state ev holidays applyArt2534Tail criminal))
  | .art111_2_suspension s e =>
      if e ≤ s then .blocked (.conflict 1112 1112)
      else Core.Verdict.bind (evalNextWorkingDayVerdict state.termExpiry holidays) (fun _ =>
        .value (applyPrescriptionEvent state ev holidays applyArt2534Tail criminal))

/-- Range-guarded chronological replay of CPF Art. 111 events (Opus C-7r & BUG-11). -/
def evalPrescriptionEventsVerdict (state : PrescriptionWindow) (events : List PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true)
    (criminal : Bool := false) : Verdict PrescriptionWindow :=
  (chronologicalEvents events).foldl
    (fun acc ev => Core.Verdict.bind acc (fun st => evalPrescriptionEventVerdict st ev holidays applyArt2534Tail criminal))
    (.value state)

/-- CPF 110(3)–(4) and 111. Only a final judgment enables the offense-date clock.
    Qualifying interruptions start another ten years. Suspensions share the ordinary rules. -/
def effectiveCriminalPrescriptionFinalDayVerdict (y : Int) (m d : Nat)
    (judgment : Bool) (events : List PrescriptionEvent) : Verdict Day :=
  if !validDate y m d then .blocked (.conflict 1102 1102)
  else if !judgment then .blocked (.disputed 11004)
  else
    let anniversary := addYears y m d 10
    let init : PrescriptionWindow :=
      { termStart := baselineCriminalPrescriptionStart y m d
        baseTermExpiry := anniversary, termExpiry := anniversary }
    Core.Verdict.bind (evalPrescriptionEventsVerdict init events (criminal := true))
      (fun st => evalNextWorkingDayVerdict st.termExpiry)

def evalCriminalPrescriptionWithEventsVerdict (y : Int) (m d : Nat)
    (judgment : Bool) (events : List PrescriptionEvent) (assessment : Day) :
    Verdict BaselinePrescriptionStatus :=
  Core.Verdict.map (fun finalDay => baselineStatus (baselineCriminalPrescriptionStart y m d) finalDay assessment)
    (effectiveCriminalPrescriptionFinalDayVerdict y m d judgment events)

/-- Range-guarded final deadline day for standard prescription with Art. 111 events (Opus C-7r & BUG-11):
    blocks with `.missing [.historicalText 139 1]` whenever any intermediate or final holiday-table
    roll falls outside `[2025-01-01, 2032-12-31]`. -/
def effectiveStandardPrescriptionFinalDayVerdict (taxYear : Int) (events : List PrescriptionEvent)
    (holidays : List Day := roHolidaysFullSpan) (applyArt2534Tail : Bool := true) : Verdict Day :=
  let anniv := baselineStandardPrescriptionAnniversary taxYear
  let initState : PrescriptionWindow :=
    { termStart := baselineStandardPrescriptionStart taxYear
      baseTermExpiry := anniv
      termExpiry := anniv
      suspensions := [] }
  Core.Verdict.bind (evalPrescriptionEventsVerdict initState events holidays applyArt2534Tail) (fun st =>
    evalNextWorkingDayVerdict st.termExpiry holidays)

/-- Range-guarded Verdict entrypoint for standard prescription with CPF Art. 111 events (Opus C-7r & BUG-11):
    blocks with `.missing [.historicalText 139 1]` whenever any intermediate or final holiday-table
    roll falls outside `[2025-01-01, 2032-12-31]`. -/
def evalStandardPrescriptionWithEventsVerdict (taxYear : Int) (events : List PrescriptionEvent)
    (assessmentDay : Day) (holidays : List Day := roHolidaysFullSpan)
    (applyArt2534Tail : Bool := true) :
    Verdict BaselinePrescriptionStatus :=
  Core.Verdict.map
    (fun finalDay => baselineStatus (baselineStandardPrescriptionStart taxYear) finalDay assessmentDay)
    (effectiveStandardPrescriptionFinalDayVerdict taxYear events holidays applyArt2534Tail)

/-- Helper lemma: 1 July of `taxYear + 1` is strictly before 1 July of `taxYear + 6` for every year `taxYear`. -/
theorem july1_plus1_lt_july1_plus6 (taxYear : Int) :
    ymd (taxYear + 1) 7 1 + 1 ≤ ymd (taxYear + 6) 7 1 := by
  unfold ymd
  grind

/-- Universal baseline boundary theorem (CPF Art. 110(1)-(2) + CPF Art. 75 / CPC Art. 181(2)):
    for ANY `taxYear` and holiday table `holidays`, one day before the rolled final deadline day is
    `.active`, the rolled final deadline day itself is `.onAnniversaryDay`, and the day after is
    unambiguously `.prescribed` (absent Art. 111 events). -/
theorem baseline_standard_prescription_boundary (taxYear : Int) (holidays : List Day := roHolidaysFullSpan) :
    let finalDay := baselineStandardPrescriptionFinalDay taxYear holidays
    checkBaselineStandardPrescription taxYear (finalDay - 1) holidays = .active ∧
    checkBaselineStandardPrescription taxYear finalDay holidays = .onAnniversaryDay ∧
    checkBaselineStandardPrescription taxYear (finalDay + 1) holidays = .prescribed := by
  have hgap := july1_plus1_lt_july1_plus6 taxYear
  have hroll := nextWorkingDay_ge (baselineStandardPrescriptionAnniversary taxYear) holidays
  unfold checkBaselineStandardPrescription baselineStatus
    baselineStandardPrescriptionFinalDay baselineStandardPrescriptionStart
    baselineStandardPrescriptionAnniversary at *
  grind

/-! ### Exact Prescription Boundary & Art. 111 Interruption / Suspension Regression Theorems -/

/-- FY 2020 baseline 5-year prescription (pure CPF Art. 110(1)-(2), absent Art. 111 events):
    starts `2021-07-01`, active on `2026-06-30`, anniversary nuance on `2026-07-01` (Wednesday), prescribed on `2026-07-02`. -/
theorem fiscal_year2020_baseline_prescription_boundaries :
    baselineStandardPrescriptionStart 2020 = ymd 2021 7 1 ∧
    baselineStandardPrescriptionAnniversary 2020 = ymd 2026 7 1 ∧
    checkBaselineStandardPrescription 2020 (ymd 2021 6 30) = .beforeStart ∧
    checkBaselineStandardPrescription 2020 (ymd 2026 6 30) = .active ∧
    checkBaselineStandardPrescription 2020 (ymd 2026 7 1) = .onAnniversaryDay ∧
    checkBaselineStandardPrescription 2020 (ymd 2026 7 2) = .prescribed := by
  decide +kernel

/-- BLOCKER 4 regression (CPF Art. 111(1) interruption + CPC Art. 181(2) weekend roll):
    A voluntary corrective return filed on `2026-06-15` for FY 2020 (before the `2026-07-01` baseline expiry)
    restarts a fresh 5-year clock with raw expiry Sunday `2031-06-15`, rolled under CPC Art. 181(2) to
    Monday `2031-06-16`: active on `2026-07-02`, `2031-06-14`, and `2031-06-15`; `.onAnniversaryDay` on
    Monday `2031-06-16`; `.prescribed` on Tuesday `2031-06-17`. -/
theorem fiscal_year2020_art111_1_interruption_restarts_clock :
    let ev := [PrescriptionEvent.art111_1_interruption 2026 6 15]
    effectiveStandardPrescriptionExpiry 2020 ev = ymd 2031 6 15 ∧
    effectiveStandardPrescriptionFinalDay 2020 ev = ymd 2031 6 16 ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2026 7 2) = .active ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2031 6 14) = .active ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2031 6 15) = .active ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2031 6 16) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2031 6 17) = .prescribed := by
  decide +kernel

/-- Post-expiry filing cannot revive an already-prescribed claim: an event on `2026-07-15` leaves FY 2020
    expiry at `2026-07-01`. -/
theorem fiscal_year2020_late_event_does_not_revive :
    let ev := [PrescriptionEvent.art111_1_interruption 2026 7 15]
    effectiveStandardPrescriptionExpiry 2020 ev = ymd 2026 7 1 ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2026 7 2) = .prescribed := by
  decide +kernel

/-- Regression theorem for Opus C-20 (CPF Art. 111(1) interruption before term start):
    FY 2020 baseline term starts `2021-07-01` and expires `2026-07-01`. A corrective D212 filed on
    `2021-06-10` (before the term starts!) NEVER shortens the term: expiry stays `2026-07-01` (NOT `2026-06-10`),
    so on `2026-06-20` the claim remains `.active`. -/
theorem cpf_reg_c20_early_interruption_never_shortens :
    let ev := [PrescriptionEvent.art111_1_interruption 2021 6 10]
    effectiveStandardPrescriptionExpiry 2020 ev = ymd 2026 7 1 ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2026 6 20) = .active ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2026 7 1) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 ev (ymd 2026 7 2) = .prescribed := by
  decide +kernel

/-- Regression theorem for Opus C-21 (CPF Art. 111(2) suspension counts ONLY overlap after term start):
    - FY 2020 inspection `2021-03-01..2021-09-01` pauses from `2021-07-01` to `2021-09-01` = `62` days,
      moving expiry to `2026-09-01` (Tuesday, working day), so on `2026-10-15` it is `.prescribed`!
    - A suspension `2020-01-01..2021-01-01` entirely before `2021-07-01` adds `0` days (expiry stays `2026-07-01`). -/
theorem cpf_reg_c21_suspension_counts_overlap_only :
    let evOverlap := [PrescriptionEvent.art111_2_suspension (ymd 2021 3 1) (ymd 2021 9 1)]
    let evBeforeStart := [PrescriptionEvent.art111_2_suspension (ymd 2020 1 1) (ymd 2021 1 1)]
    effectiveStandardPrescriptionExpiry 2020 evOverlap = ymd 2026 9 1 ∧
    (ymd 2021 9 1 - ymd 2021 7 1 = 62) ∧
    checkStandardPrescriptionWithEvents 2020 evOverlap (ymd 2026 8 31) = .active ∧
    checkStandardPrescriptionWithEvents 2020 evOverlap (ymd 2026 9 1) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 evOverlap (ymd 2026 10 15) = .prescribed ∧
    effectiveStandardPrescriptionExpiry 2020 evBeforeStart = ymd 2026 7 1 ∧
    checkStandardPrescriptionWithEvents 2020 evBeforeStart (ymd 2026 7 2) = .prescribed := by
  decide +kernel

/-- Regression theorem for Astra #2 & Opus `BUG-11` (`CPF Art. 3(2)` + `CPF Art. 111(2)` + `Codul civil Art. 2534(2)`):
    FY 2020 baseline expiry is `2026-07-01`. A qualifying inspection suspension `2026-06-30..2026-07-10`
    (`10` days) starts BEFORE `2026-07-01` and ends on `2026-07-10`:
    - Under `CPF Art. 3(2)` + `Codul civil Art. 2534(2)` (default `applyArt2534Tail = true`), prescription CANNOT
      complete earlier than **6 months** after suspension ends (`2026-07-10 + 6m = Sunday 2027-01-10`, rolled
      under CPC Art. 181(2) to Monday **`2027-01-11`**): therefore on `2026-07-05`, `2026-07-14` (previously
      wrongly `.prescribed` without Art. 2534(2)!), and `2027-01-10` the claim is **`.active`**, on Monday
      `2027-01-11` it is `.onAnniversaryDay`, and on Tuesday `2027-01-12` it is `.prescribed`.
    - Contrast (`applyArt2534Tail = false`, pure day-addition without Civil Code tail): raw `2026-07-11`,
      rolled `2026-07-13`, prescribed `2026-07-14`.
    - A suspension starting AFTER expiry (`2026-07-05..2026-07-15`) is rejected and cannot revive the claim. -/
theorem cpf_suspension_crossing_expiry :
    let evCross := [PrescriptionEvent.art111_2_suspension (ymd 2026 6 30) (ymd 2026 7 10)]
    let evAfterExpiry := [PrescriptionEvent.art111_2_suspension (ymd 2026 7 5) (ymd 2026 7 15)]
    -- Live default with Codul civil Art. 2534(2) 6-month post-suspension floor:
    effectiveStandardPrescriptionExpiry 2020 evCross = ymd 2027 1 10 ∧
    effectiveStandardPrescriptionFinalDay 2020 evCross = ymd 2027 1 11 ∧
    checkStandardPrescriptionWithEvents 2020 evCross (ymd 2026 7 5) = .active ∧
    checkStandardPrescriptionWithEvents 2020 evCross (ymd 2026 7 14) = .active ∧
    checkStandardPrescriptionWithEvents 2020 evCross (ymd 2027 1 10) = .active ∧
    checkStandardPrescriptionWithEvents 2020 evCross (ymd 2027 1 11) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 evCross (ymd 2027 1 12) = .prescribed ∧
    -- Pure day-addition contrast (`applyArt2534Tail = false`):
    effectiveStandardPrescriptionExpiry 2020 evCross roHolidaysFullSpan false = ymd 2026 7 11 ∧
    effectiveStandardPrescriptionFinalDay 2020 evCross roHolidaysFullSpan false = ymd 2026 7 13 ∧
    checkStandardPrescriptionWithEvents 2020 evCross (ymd 2026 7 14) roHolidaysFullSpan false = .prescribed ∧
    -- Post-expiry suspension cannot revive a prescribed claim:
    effectiveStandardPrescriptionExpiry 2020 evAfterExpiry = ymd 2026 7 1 ∧
    checkStandardPrescriptionWithEvents 2020 evAfterExpiry (ymd 2026 7 5) = .prescribed := by
  decide +kernel

/-- Regression theorem for Opus C-2 (CPF Art. 75 + CPC Art. 181(2) non-working-day extension on prescription end day):
    FY 2022 baseline expiry is Saturday `2028-07-01`, which rolls forward under CPC Art. 181(2) to
    Monday **`2028-07-03`**. Both `checkBaselineStandardPrescription` and `checkStandardPrescriptionWithEvents`
    report `.active` on Saturday `2028-07-01`, **`.onAnniversaryDay`** on Monday **`2028-07-03`**
    (NOT `.prescribed`), and `.prescribed` on Tuesday `2028-07-04`. -/
theorem cpf_reg_c2_fiscal_year2022_saturday_rolls_to_monday :
    dayOfWeek (ymd 2028 7 1) = .saturday ∧
    baselineStandardPrescriptionAnniversary 2022 = ymd 2028 7 1 ∧
    baselineStandardPrescriptionFinalDay 2022 = ymd 2028 7 3 ∧
    effectiveStandardPrescriptionFinalDay 2022 [] = ymd 2028 7 3 ∧
    checkBaselineStandardPrescription 2022 (ymd 2028 7 1) = .active ∧
    checkBaselineStandardPrescription 2022 (ymd 2028 7 3) = .onAnniversaryDay ∧
    checkBaselineStandardPrescription 2022 (ymd 2028 7 4) = .prescribed ∧
    checkStandardPrescriptionWithEvents 2022 [] (ymd 2028 7 1) = .active ∧
    checkStandardPrescriptionWithEvents 2022 [] (ymd 2028 7 3) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2022 [] (ymd 2028 7 4) = .prescribed := by
  decide +kernel

/-- FY 2026 baseline 5-year prescription (pure CPF Art. 110(1)-(2)):
    starts `2027-07-01`, anniversary `2032-07-01`. -/
theorem fiscal_year2026_baseline_prescription_boundaries :
    baselineStandardPrescriptionStart 2026 = ymd 2027 7 1 ∧
    baselineStandardPrescriptionAnniversary 2026 = ymd 2032 7 1 ∧
    checkBaselineStandardPrescription 2026 (ymd 2032 6 30) = .active ∧
    checkBaselineStandardPrescription 2026 (ymd 2032 7 1) = .onAnniversaryDay ∧
    checkBaselineStandardPrescription 2026 (ymd 2032 7 2) = .prescribed := by
  decide +kernel

/-- Art. 110(3)-(4) 10-year criminal evasion requires a final criminal judgment (`hasFinalCriminalJudgment = true`);
    without it, the verdict is `.blocked (.disputed 11004)`. With it, offense on `2020-04-25` has anniversary `2030-04-25`
    (Thursday, working day), leap-day offense `2020-02-29` clamps to `2030-02-28` under CPC Art. 181(1) pct. 3,
    and leap-day offense `2024-02-29` clamps to `2034-02-28` while its Verdict blocks past the 2032 holiday table. -/
theorem criminal_prescription_verdict_boundaries :
    evalBaselineCriminalPrescriptionVerdict 2020 4 25 (ymd 2030 4 24) false = .blocked (.disputed 11004) ∧
    evalBaselineCriminalPrescriptionVerdict 2020 4 25 (ymd 2030 4 24) true = .value .active ∧
    evalBaselineCriminalPrescriptionVerdict 2020 4 25 (ymd 2030 4 25) true = .value .onAnniversaryDay ∧
    evalBaselineCriminalPrescriptionVerdict 2020 4 25 (ymd 2030 4 26) true = .value .prescribed ∧
    baselineCriminalPrescriptionAnniversary 2020 2 29 = ymd 2030 2 28 ∧
    evalBaselineCriminalPrescriptionVerdict 2020 2 29 (ymd 2030 2 27) true = .value .active ∧
    evalBaselineCriminalPrescriptionVerdict 2020 2 29 (ymd 2030 2 28) true = .value .onAnniversaryDay ∧
    evalBaselineCriminalPrescriptionVerdict 2020 2 29 (ymd 2030 3 1) true = .value .prescribed ∧
    baselineCriminalPrescriptionAnniversary 2024 2 29 = ymd 2034 2 28 ∧
    evalBaselineCriminalPrescriptionVerdict 2024 2 29 (ymd 2034 2 28) true =
      .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

/-- Even for an offense on the very first day of FY 2020 or FY 2026, the baseline 10-year criminal anniversary
    strictly outlasts the baseline 5-year standard anniversary. -/
theorem criminal_outlasts_standard_fiscal_year2020_fiscal_year2026 :
    baselineStandardPrescriptionAnniversary 2020 < baselineCriminalPrescriptionAnniversary 2020 1 1 ∧
    baselineStandardPrescriptionAnniversary 2026 < baselineCriminalPrescriptionAnniversary 2026 1 1 := by
  decide +kernel

/-- Regression theorem for Astra #1, Opus C-23, & `BUG-11` (Art. 111 events on a CPC Art. 181(2)-rolled final
    working day + `Codul civil Art. 2534(2)` 6-month post-suspension floor):
    FY 2022 raw expiry is Saturday `2028-07-01`, rolled to Monday `2028-07-03`.
    - A corrective return filed on Monday `2028-07-03` interrupts the term -> new raw expiry `2033-07-03`
      and status on Tuesday `2028-07-04` is `.active` (NOT `.prescribed`)!
    - A suspension starting on Monday `2028-07-03..2028-07-13` is also accepted -> under `Codul civil Art. 2534(2)`,
      raw expiry is Saturday `2029-01-13` (`2028-07-13 + 6m`), rolled to Monday **`2029-01-15`**: `.active` on
      `2028-07-04`, `2028-07-12`, `2028-07-14`, and `2029-01-13`, `.onAnniversaryDay` on `2029-01-15`, and
      `.prescribed` on `2029-01-16` across both plain and `*Verdict` entrypoints.
    - Contrast: a corrective return filed one day later on Tuesday `2028-07-04` is ignored (stays `.prescribed`). -/
theorem cpf_reg_c23_fiscal_year2022_rolled_monday_interruption :
    let evMonday := [PrescriptionEvent.art111_1_interruption 2028 7 3]
    let evTuesday := [PrescriptionEvent.art111_1_interruption 2028 7 4]
    let evSuspMonday := [PrescriptionEvent.art111_2_suspension (ymd 2028 7 3) (ymd 2028 7 13)]
    effectiveStandardPrescriptionExpiry 2022 evMonday = ymd 2033 7 3 ∧
    checkStandardPrescriptionWithEvents 2022 evMonday (ymd 2028 7 4) = .active ∧
    effectiveStandardPrescriptionExpiry 2022 evSuspMonday = ymd 2029 1 13 ∧
    effectiveStandardPrescriptionFinalDay 2022 evSuspMonday = ymd 2029 1 15 ∧
    checkStandardPrescriptionWithEvents 2022 evSuspMonday (ymd 2028 7 4) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evSuspMonday (ymd 2028 7 12) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evSuspMonday (ymd 2028 7 14) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evSuspMonday (ymd 2029 1 15) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2022 evSuspMonday (ymd 2029 1 16) = .prescribed ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSuspMonday (ymd 2028 7 4) = .value .active ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSuspMonday (ymd 2028 7 14) = .value .active ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSuspMonday (ymd 2029 1 15) = .value .onAnniversaryDay ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSuspMonday (ymd 2029 1 16) = .value .prescribed ∧
    effectiveStandardPrescriptionExpiry 2022 evTuesday = ymd 2028 7 1 ∧
    checkStandardPrescriptionWithEvents 2022 evTuesday (ymd 2028 7 4) = .prescribed := by
  decide +kernel

/-- Regression theorem for Astra #2, Opus C-24, & `BUG-11` (Art. 111(2) suspension starting on a CPC Art. 181(2)-rolled
    non-working / final working day + `Codul civil Art. 2534(2)` 6-month post-suspension floor):
    FY 2022 has `baseTermExpiry = 2028-07-01` (Sat), rolled `legalFinalDay = 2028-07-03` (Mon).
    1. Monday suspension `2028-07-03..2028-07-13` (10 days): `maxEnd = 2028-07-13`, Art. 2534(2) +6m =
       Sat `2029-01-13` -> rolled Mon **`2029-01-15`** (`.active` on `2028-07-12` and `2029-01-13`,
       `.onAnniversaryDay` on `2029-01-15`, `.prescribed` on `2029-01-16`; without Art. 2534(2): `2028-07-13`).
    2. Sunday suspension `2028-07-02..2028-08-02` (31 days): `maxEnd = 2028-08-02`, Art. 2534(2) +6m =
       Fri **`2029-02-02`** (`.active` on `2028-08-01` and `2029-02-01`, `.onAnniversaryDay` on `2029-02-02`,
       `.prescribed` on `2029-02-03`; without Art. 2534(2): `2028-08-02`).
    3. Nested overlap inside a rolled suspension (`2028-07-03..2028-07-13` + `2028-07-05..2028-07-09`):
       union remains `10` days and `maxEnd` remains `2028-07-13`, so `termExpiry = 2029-01-13`,
       `finalDay = 2029-01-15`! -/
theorem cpf_reg_c24_rolled_suspension_active_throughout :
    let evMon := [PrescriptionEvent.art111_2_suspension (ymd 2028 7 3) (ymd 2028 7 13)]
    let evSun := [PrescriptionEvent.art111_2_suspension (ymd 2028 7 2) (ymd 2028 8 2)]
    let evNested := [
      PrescriptionEvent.art111_2_suspension (ymd 2028 7 3) (ymd 2028 7 13),
      PrescriptionEvent.art111_2_suspension (ymd 2028 7 5) (ymd 2028 7 9)
    ]
    effectiveStandardPrescriptionExpiry 2022 evMon = ymd 2029 1 13 ∧
    effectiveStandardPrescriptionFinalDay 2022 evMon = ymd 2029 1 15 ∧
    checkStandardPrescriptionWithEvents 2022 evMon (ymd 2028 7 4) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evMon (ymd 2028 7 12) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evMon (ymd 2029 1 15) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2022 evMon (ymd 2029 1 16) = .prescribed ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evMon (ymd 2028 7 12) = .value .active ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evMon (ymd 2029 1 15) = .value .onAnniversaryDay ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evMon (ymd 2029 1 16) = .value .prescribed ∧
    effectiveStandardPrescriptionExpiry 2022 evSun = ymd 2029 2 2 ∧
    effectiveStandardPrescriptionFinalDay 2022 evSun = ymd 2029 2 2 ∧
    checkStandardPrescriptionWithEvents 2022 evSun (ymd 2028 8 1) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evSun (ymd 2029 2 2) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2022 evSun (ymd 2029 2 3) = .prescribed ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSun (ymd 2028 8 1) = .value .active ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSun (ymd 2029 2 2) = .value .onAnniversaryDay ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evSun (ymd 2029 2 3) = .value .prescribed ∧
    effectiveStandardPrescriptionExpiry 2022 evNested = ymd 2029 1 13 ∧
    effectiveStandardPrescriptionFinalDay 2022 evNested = ymd 2029 1 15 ∧
    checkStandardPrescriptionWithEvents 2022 evNested (ymd 2028 7 12) = .active ∧
    checkStandardPrescriptionWithEvents 2022 evNested (ymd 2029 1 15) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2022 evNested (ymd 2029 1 16) = .prescribed ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evNested (ymd 2028 7 12) = .value .active ∧
    evalStandardPrescriptionWithEventsVerdict 2022 evNested (ymd 2029 1 16) = .value .prescribed ∧
    -- Pure day-addition contrast (`applyArt2534Tail = false`):
    effectiveStandardPrescriptionExpiry 2022 evMon roHolidaysFullSpan false = ymd 2028 7 13 ∧
    effectiveStandardPrescriptionExpiry 2022 evSun roHolidaysFullSpan false = ymd 2028 8 2 := by
  decide +kernel

/-- Regression theorem for Astra #1, Opus C-23, & `BUG-11` (Art. 111 events on the exact raw anniversary day):
    FY 2020 baseline expiry is Wednesday `2026-07-01`.
    - A corrective return on `2026-07-01` interrupts the term (`2026-07-02` is `.active`, new expiry `2031-07-01`).
    - An inspection suspension `2026-07-01..2026-07-10` (9 days) triggers `Codul civil Art. 2534(2)` 6-month
      floor -> raw Sun `2027-01-10`, rolled Mon **`2027-01-11`**, so `2026-07-05` & `2026-07-11` are `.active`,
      `2027-01-11` is `.onAnniversaryDay`, and `2027-01-12` is `.prescribed`.
    - Contrast: an inspection starting on `2026-07-02..2026-07-10` is post-expiry and ignored (`2026-07-05` is `.prescribed`). -/
theorem cpf_reg_c23_fiscal_year2020_anniversary_day_events :
    let evInt := [PrescriptionEvent.art111_1_interruption 2026 7 1]
    let evSusp := [PrescriptionEvent.art111_2_suspension (ymd 2026 7 1) (ymd 2026 7 10)]
    let evSuspLate := [PrescriptionEvent.art111_2_suspension (ymd 2026 7 2) (ymd 2026 7 10)]
    effectiveStandardPrescriptionExpiry 2020 evInt = ymd 2031 7 1 ∧
    checkStandardPrescriptionWithEvents 2020 evInt (ymd 2026 7 2) = .active ∧
    effectiveStandardPrescriptionExpiry 2020 evSusp = ymd 2027 1 10 ∧
    effectiveStandardPrescriptionFinalDay 2020 evSusp = ymd 2027 1 11 ∧
    checkStandardPrescriptionWithEvents 2020 evSusp (ymd 2026 7 5) = .active ∧
    checkStandardPrescriptionWithEvents 2020 evSusp (ymd 2026 7 11) = .active ∧
    checkStandardPrescriptionWithEvents 2020 evSusp (ymd 2027 1 11) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 evSusp (ymd 2027 1 12) = .prescribed ∧
    effectiveStandardPrescriptionExpiry 2020 evSuspLate = ymd 2026 7 1 ∧
    checkStandardPrescriptionWithEvents 2020 evSuspLate (ymd 2026 7 5) = .prescribed := by
  decide +kernel

/-- Regression theorem for Astra #2 & `BUG-11` (overlapping Art. 111(2) suspensions take set-theoretic union,
    never double-counted, AND enforce `Codul civil Art. 2534(2)` 6-month post-suspension floor):
    - Nested overlap: FY 2020 with `2026-06-30..2026-07-10` (10 days) + `2026-07-01..2026-07-04` (4 days inside it)
      -> merged union is `10` days (NOT `14`), Art. 2534(2) expiry is Sun `2027-01-10` -> Mon **`2027-01-11`**
      (and pure day-addition `applyArt2534Tail = false` confirms `2026-07-11` -> `2026-07-13`, NOT `2026-07-15`).
    - Partial overlap: FY 2020 with `2026-06-30..2026-07-10` (10 days) + `2026-07-05..2026-07-15` (10 days, 5 overlapping)
      -> merged union is `[2026-06-30, 2026-07-15)` = `15` days (NOT `20`), Art. 2534(2) expiry is Fri **`2027-01-15`**
      (and pure day-addition `applyArt2534Tail = false` confirms `2026-07-16`, NOT `2026-07-21`)! -/
theorem cpf_overlap_suspensions_union :
    let evNested := [
      PrescriptionEvent.art111_2_suspension (ymd 2026 6 30) (ymd 2026 7 10),
      PrescriptionEvent.art111_2_suspension (ymd 2026 7 1) (ymd 2026 7 4)
    ]
    let evPartial := [
      PrescriptionEvent.art111_2_suspension (ymd 2026 6 30) (ymd 2026 7 10),
      PrescriptionEvent.art111_2_suspension (ymd 2026 7 5) (ymd 2026 7 15)
    ]
    unionLength [(ymd 2026 6 30, ymd 2026 7 10), (ymd 2026 7 1, ymd 2026 7 4)] = 10 ∧
    effectiveStandardPrescriptionExpiry 2020 evNested = ymd 2027 1 10 ∧
    effectiveStandardPrescriptionFinalDay 2020 evNested = ymd 2027 1 11 ∧
    checkStandardPrescriptionWithEvents 2020 evNested (ymd 2027 1 11) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 evNested (ymd 2027 1 12) = .prescribed ∧
    effectiveStandardPrescriptionExpiry 2020 evNested roHolidaysFullSpan false = ymd 2026 7 11 ∧
    effectiveStandardPrescriptionFinalDay 2020 evNested roHolidaysFullSpan false = ymd 2026 7 13 ∧
    unionLength [(ymd 2026 6 30, ymd 2026 7 10), (ymd 2026 7 5, ymd 2026 7 15)] = 15 ∧
    effectiveStandardPrescriptionExpiry 2020 evPartial = ymd 2027 1 15 ∧
    effectiveStandardPrescriptionFinalDay 2020 evPartial = ymd 2027 1 15 ∧
    checkStandardPrescriptionWithEvents 2020 evPartial (ymd 2027 1 15) = .onAnniversaryDay ∧
    checkStandardPrescriptionWithEvents 2020 evPartial (ymd 2027 1 16) = .prescribed ∧
    effectiveStandardPrescriptionExpiry 2020 evPartial roHolidaysFullSpan false = ymd 2026 7 16 := by
  decide +kernel

/-- Regression theorem for Opus C-7r (holiday table range guard past `2032-12-31`):
    All three post-2032 counterexamples return `.blocked (.missing [.historicalText 139 1])` instead of
    silently rolling without a 2033 Romanian public holiday table:
    1. FY 2022 interrupted `2028-04-22` (raw expiry Good Friday `2033-04-22`) -> `.blocked`.
    2. FY 2022 interrupted `2028-06-12` (raw expiry Rusalii `2033-06-12`/`13`) -> `.blocked`.
    3. March 2033 D100 (raw due date Orthodox Easter Monday `2033-04-25`) -> `.blocked`.
    Additional post-2032 checks (`d101DueDateVerdict`, `d212AnnualDueDateVerdict`,
    `assessmentDecisionDueDateVerdict`, `evalBaselineStandardPrescriptionVerdict`) likewise block,
    while in-range positive contrasts (`2025-01-01..2032-12-31`) return exact `.value` results! -/
theorem cpf_reg_c7r_post2032_blocked :
    let blocked := Blocker.missing [FactKey.historicalText 139 1]
    evalStandardPrescriptionWithEventsVerdict 2022 [PrescriptionEvent.art111_1_interruption 2028 4 22] (ymd 2033 4 22) = .blocked blocked ∧
    evalStandardPrescriptionWithEventsVerdict 2022 [PrescriptionEvent.art111_1_interruption 2028 6 12] (ymd 2033 6 13) = .blocked blocked ∧
    d100DueDateVerdict 2033 3 = .blocked blocked ∧
    d101DueDateVerdict 2032 = .blocked blocked ∧
    d212AnnualDueDateVerdict 2032 = .blocked blocked ∧
    assessmentDecisionDueDateVerdict 2032 12 10 = .blocked blocked ∧
    evalBaselineStandardPrescriptionVerdict 2027 (ymd 2033 7 1) = .blocked blocked ∧
    effectiveStandardPrescriptionFinalDayVerdict 2022 [] = .value (ymd 2028 7 3) ∧
    evalBaselineStandardPrescriptionVerdict 2022 (ymd 2028 7 3) = .value .onAnniversaryDay ∧
    evalStandardPrescriptionWithEventsVerdict 2022 [] (ymd 2028 7 3) = .value .onAnniversaryDay ∧
    d100DueDateVerdict 2026 3 = .value (some (ymd 2026 4 27)) ∧
    d101DueDateVerdict 2026 = .value (ymd 2027 6 25) ∧
    d212AnnualDueDateVerdict 2025 = .value (ymd 2026 5 25) ∧
    assessmentDecisionDueDateVerdict 2028 5 10 = .value (some (ymd 2028 6 6)) := by
  decide +kernel

/-- Regression theorem for BLOCKER-L3-03 (10-year criminal prescription CPC Art. 181(2) roll, post-2032 guard,
    and `validDate` validation on criminal offense dates and Art. 111(1) interruptions):
    1. Offense `2020-04-26`: 10-year anniversary `2030-04-26` is Orthodox Good Friday (followed by weekend
       `2030-04-27..28` and Easter Monday `2030-04-29`), so final day rolls to Tuesday **`2030-04-30`**:
       `.active` on `2030-04-29`, `.onAnniversaryDay` on `2030-04-30`, `.prescribed` on `2030-05-01`.
    2. Offense `2026-06-01` (`2036` > `2032`): blocked with `.missing [.historicalText 139 1]`.
    3. Invalid offense date `2026-02-31`: blocked with `.conflict 1102 1102`.
    4. Invalid Art. 111(1) interruption date `2027-02-31`: blocked with `.conflict 1111 1111`. -/
theorem cpf_reg_l3_03_criminal_roll_guard_and_valid_date :
    evalBaselineCriminalPrescriptionVerdict 2020 4 26 (ymd 2030 4 29) true = .value .active ∧
    evalBaselineCriminalPrescriptionVerdict 2020 4 26 (ymd 2030 4 30) true = .value .onAnniversaryDay ∧
    evalBaselineCriminalPrescriptionVerdict 2020 4 26 (ymd 2030 5 1) true = .value .prescribed ∧
    evalBaselineCriminalPrescriptionVerdict 2026 6 1 (ymd 2036 6 1) true =
      .blocked (.missing [.historicalText 139 1]) ∧
    evalBaselineCriminalPrescriptionVerdict 2026 2 31 (ymd 2030 1 1) true =
      .blocked (.conflict 1102 1102) ∧
    evalStandardPrescriptionWithEventsVerdict 2025
      [PrescriptionEvent.art111_1_interruption 2027 2 31] (ymd 2032 2 1) =
      .blocked (.conflict 1111 1111) := by
  decide +kernel

/-- Regression theorem for `t66 B1`, `t66 m3`, & `t65 BUG-11`:
    1. **`t66 B1` (`Core.Verdict.map` public visibility)**: `Core.Verdict.map some (d101DueDateVerdict 2026)` and
       `Core.Verdict.map some (d212AnnualDueDateVerdict 2025)` evaluate cleanly as public API calls.
    2. **`t66 m3` (`pay_date` upper bound `≤ 2032-12-31`)**: `pay_date = 9999-12-31` and `2033-01-01`
       block cleanly with `.blocked (.outOfScope 2032)` across ALL holiday-range-guarded accessory entrypoints
       (`delayDaysVerdict`, `evalInterestDueVerdict`, `evalLatePenaltyDueVerdict`, `evalStandardLateCostVerdict`,
       `evalD212InterestDueVerdict`, `evalD212StandardLateCostVerdict`, `evalNonDeclarationPenaltyDueVerdict`), while
       `2032-12-31` and `2026-06-30` succeed!
    3. **`BUG-11` (`civilFromDays` / `addMonthsToDay` & Codul civil Art. 2534(2) provenance)**:
       verifies exact calendar inverse, month-end clamping (`2026-08-31 + 6m = 2027-02-28`, leap
       `2027-08-31 + 6m = 2028-02-29`), and non-zero pinned Codul civil Art. 2534 & CPF Art. 3 digests. -/
theorem cpf_reg_b1_m3_bug11_public_map_paydate_and_art2534 :
    -- t66 B1: public Core.Verdict.map on d101 & d212
    Core.Verdict.map some (d101DueDateVerdict 2026) = .value (some (ymd 2027 6 25)) ∧
    Core.Verdict.map some (d212AnnualDueDateVerdict 2025) = .value (some (ymd 2026 5 25)) ∧
    -- t66 m3: pay_date > 2032-12-31 (9999-12-31 & 2033-01-01) blocks cleanly as .outOfScope 2032
    delayDaysVerdict (ymd 2026 5 25) (ymd 9999 12 31) = .blocked (.outOfScope 2032) ∧
    evalInterestDueVerdict 100000 (ymd 2026 5 25) (ymd 9999 12 31) = .blocked (.outOfScope 2032) ∧
    evalLatePenaltyDueVerdict 100000 (ymd 2026 5 25) (ymd 9999 12 31) false = .blocked (.outOfScope 2032) ∧
    evalStandardLateCostVerdict 100000 (ymd 2026 5 25) (ymd 9999 12 31) = .blocked (.outOfScope 2032) ∧
    evalD212InterestDueVerdict 100000 2025 true (ymd 9999 12 31) = .blocked (.outOfScope 2032) ∧
    evalD212StandardLateCostVerdict 100000 2025 true (ymd 9999 12 31) = .blocked (.outOfScope 2032) ∧
    evalNonDeclarationPenaltyDueVerdict 100000 (ymd 2026 5 25) (ymd 9999 12 31) .standard = .blocked (.outOfScope 2032) ∧
    evalInterestDueVerdict 100000 (ymd 2026 5 25) (ymd 2033 1 1) = .blocked (.outOfScope 2032) ∧
    -- In-range pay_date <= 2032-12-31 succeeds cleanly
    evalD212InterestDueVerdict 100000 2025 true (ymd 2026 6 30) = .value 720 ∧
    evalD212StandardLateCostVerdict 100000 2025 true (ymd 2026 6 30) = .value 1080 ∧
    delayDaysVerdict (ymd 2032 12 21) (ymd 2032 12 31) = .value 10 ∧
    -- BUG-11: civilFromDays / addMonthsToDay month-end & leap clamping + non-zero pinned digests
    civilFromDays (ymd 2026 7 10) = (2026, 7, 10) ∧
    addMonthsToDay (ymd 2026 7 10) 6 = ymd 2027 1 10 ∧
    addMonthsToDay (ymd 2026 8 31) 6 = ymd 2027 2 28 ∧
    addMonthsToDay (ymd 2027 8 31) 6 = ymd 2028 2 29 ∧
    civilCodeRawSha256 ≠ 0 ∧
    cpfArt3TextSha ≠ 0 ∧
    civilCodeArt2534TextSha ≠ 0 := by
  decide +kernel

/-- Accrual starts on the day after the due day (Art. 174(1), 176(1), 181(1)), and for a late D212 on 1 January
    of the next year (Art. 175(1) lit. d)). A debt due on 31 December 2024 accrues only on covered days: 10,000 lei
    paid on 10 January 2025 owes 20 lei interest; 1,000 lei of a late D212 for 2024 paid on 30 June 2025 owes
    36.20 lei for 181 days. A due day one day earlier, or a payment in 2024, is before coverage. -/
theorem accrual_starts_the_day_after_the_due_day :
    evalInterestDueVerdict 1000000 (ymd 2024 12 31) (ymd 2025 1 10) = .value 2000 ∧
    evalLatePenaltyDueVerdict 1000000 (ymd 2024 12 31) (ymd 2025 1 10) false = .value 1000 ∧
    evalStandardLateCostVerdict 1000000 (ymd 2024 12 31) (ymd 2025 1 10) = .value 3000 ∧
    evalNonDeclarationPenaltyDueVerdict 1000000 (ymd 2024 12 31) (ymd 2025 1 10) .standard = .value 8000 ∧
    evalD212InterestDueVerdict 100000 2024 false (ymd 2025 6 30) = .value 3620 ∧
    evalD212StandardLateCostVerdict 100000 2024 false (ymd 2025 6 30) = .value 5430 ∧
    evalInterestDueVerdict 1000000 (ymd 2024 12 30) (ymd 2025 1 10) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalInterestDueVerdict 1000000 (ymd 2024 12 31) (ymd 2024 12 20) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression theorem for `t6b` V2 Blocker (`CPF Art. 111(1)-(2)` + `Codul civil Art. 2534(2)`):
    an interruption during an active suspension preserves the still-running suspension tail `[evDay, e)`,
    aligning `CpfBridge` bit-for-bit with `ProcSanctions.evalPrescription` and guaranteeing
    continuous-vs-split equivalence:
    1. FY 2021 `[2027-06-10, 2027-06-18)` + interrupt `2027-06-15` -> `2032-06-18` (`.active` on `2032-06-16`,
       `.onAnniversaryDay` on `2032-06-18`, `.prescribed` on `2032-06-19`), identical to split
       `[2027-06-10, 2027-06-15)` + interrupt `2027-06-15` + `[2027-06-15, 2027-06-18)`.
    2. Control: `[2027-06-10, 2027-06-15)` + interrupt `2027-06-15` -> `2032-06-15` (`.prescribed` on `2032-06-16`).
    3. Six-month window case: June suspension `[2027-06-10, 2027-06-21)` + November inactivity
       `[2027-11-10, 2027-11-18)` + recognition `2027-11-15` -> `2032-11-18`, identical to its split form. -/
theorem cpf_reg_v2_interruption_preserves_running_suspension_tail :
    let evCont := [
      PrescriptionEvent.art111_2_suspension (ymd 2027 6 10) (ymd 2027 6 18),
      PrescriptionEvent.art111_1_interruption 2027 6 15
    ]
    let evSplit := [
      PrescriptionEvent.art111_2_suspension (ymd 2027 6 10) (ymd 2027 6 15),
      PrescriptionEvent.art111_1_interruption 2027 6 15,
      PrescriptionEvent.art111_2_suspension (ymd 2027 6 15) (ymd 2027 6 18)
    ]
    let evCtrl := [
      PrescriptionEvent.art111_2_suspension (ymd 2027 6 10) (ymd 2027 6 15),
      PrescriptionEvent.art111_1_interruption 2027 6 15
    ]
    let evSixMCont := [
      PrescriptionEvent.art111_2_suspension (ymd 2027 6 10) (ymd 2027 6 21),
      PrescriptionEvent.art111_2_suspension (ymd 2027 11 10) (ymd 2027 11 18),
      PrescriptionEvent.art111_1_interruption 2027 11 15
    ]
    let evSixMSplit := [
      PrescriptionEvent.art111_2_suspension (ymd 2027 6 10) (ymd 2027 6 21),
      PrescriptionEvent.art111_2_suspension (ymd 2027 11 10) (ymd 2027 11 15),
      PrescriptionEvent.art111_1_interruption 2027 11 15,
      PrescriptionEvent.art111_2_suspension (ymd 2027 11 15) (ymd 2027 11 18)
    ]
    effectiveStandardPrescriptionFinalDay 2021 evCont = ymd 2032 6 18 ∧
    effectiveStandardPrescriptionFinalDayVerdict 2021 evCont = .value (ymd 2032 6 18) ∧
    checkStandardPrescriptionWithEvents 2021 evCont (ymd 2032 6 16) = .active ∧
    evalStandardPrescriptionWithEventsVerdict 2021 evCont (ymd 2032 6 16) = .value .active ∧
    evalStandardPrescriptionWithEventsVerdict 2021 evCont (ymd 2032 6 18) = .value .onAnniversaryDay ∧
    evalStandardPrescriptionWithEventsVerdict 2021 evCont (ymd 2032 6 19) = .value .prescribed ∧
    effectiveStandardPrescriptionFinalDay 2021 evSplit = ymd 2032 6 18 ∧
    effectiveStandardPrescriptionFinalDayVerdict 2021 evSplit = .value (ymd 2032 6 18) ∧
    effectiveStandardPrescriptionState 2021 evCont = effectiveStandardPrescriptionState 2021 evSplit ∧
    effectiveStandardPrescriptionFinalDay 2021 evCtrl = ymd 2032 6 15 ∧
    effectiveStandardPrescriptionFinalDayVerdict 2021 evCtrl = .value (ymd 2032 6 15) ∧
    evalStandardPrescriptionWithEventsVerdict 2021 evCtrl (ymd 2032 6 16) = .value .prescribed ∧
    effectiveStandardPrescriptionFinalDay 2021 evSixMCont = ymd 2032 11 18 ∧
    effectiveStandardPrescriptionFinalDayVerdict 2021 evSixMCont = .value (ymd 2032 11 18) ∧
    effectiveStandardPrescriptionFinalDay 2021 evSixMSplit = ymd 2032 11 18 ∧
    effectiveStandardPrescriptionFinalDayVerdict 2021 evSixMSplit = .value (ymd 2032 11 18) ∧
    effectiveStandardPrescriptionState 2021 evSixMCont = effectiveStandardPrescriptionState 2021 evSixMSplit := by
  decide +kernel

/-! ## 12. Combined Certified Calculations (Deadlines + Accessories & Prescription) -/

/-- Tax declaration or assessment decision kind for CPF statutory maturity (`Arts. 75, 155(2), 156(1)`). -/
inductive DeclarationScheduleKind where
  | d100 (regime : D100Regime) (taxYear : Int) (period : Nat)
  | d101 (taxYear : Int) (underOug153 : Bool)
  | d101Modified (closeYear : Int) (closeMonth : Nat) (underOug153 : Bool)
  | d212 (incomeYear : Int)
  | assessmentDecision (communicationDate : Core.Date)
deriving DecidableEq, Repr

/-- Whether `Art. 181` non-declaration penalty applies alongside `Arts. 174, 176` accessories. -/
inductive AccessoryArt181Kind where
  | none
  | active (regime : Art181Regime)
deriving DecidableEq, Repr

/-- Accessory computation inputs for late payment (`Arts. 174, 175(1)(d), 176, 181`, `OPANAF 727/2019`). -/
structure AccessoryComputationFacts where
  principalBani : Bani
  payDay : Day
  dueDayOverride : Option Day
  d212FiledByMay25 : Option Bool
  art181Kind : AccessoryArt181Kind
deriving DecidableEq, Repr

/-- Single-record input combining CPF filing/payment deadline with optional late-payment accessories. -/
structure CpfDeadlineAndAccessoriesFacts where
  declaration : DeclarationScheduleKind
  accessories : Option AccessoryComputationFacts
deriving DecidableEq, Repr

/-- Certified late-payment accessories (`Arts. 174, 175(1)(d), 176, 181`, `OPANAF 727/2019`). -/
structure CpfAccessoriesResult where
  accrualReferenceDay : Day
  delayDays : Nat
  interestExactBani : Rat
  latePenaltyExactBani : Rat
  art181Owed : Bool
  nonDeclarationBasicExactBani : Rat
  nonDeclarationEstablishedExactBani : Rat
  nonDeclarationDueExactBani : Rat
  nonDeclarationAssessedDecisionBani : Bani
  nonDeclarationPayableDecisionBani : Bani
deriving DecidableEq, Repr

/-- Certified combined CPF statutory due date and optional late-payment accessories. -/
structure CpfDeadlineAndAccessoriesResult where
  statutoryDueDay : Option Day
  hasStatutoryDueDay : Bool
  accessories : Option CpfAccessoriesResult
deriving DecidableEq, Repr

/-- Evaluates a CPF filing/payment deadline across all 5 declaration kinds (D100, D101, modified D101,
    D212, assessment decision) and composes it with `Arts. 174, 175(1)(d), 176, 181` accessories. -/
def evalCpfDeadlineAndAccessories (facts : CpfDeadlineAndAccessoriesFacts) :
    Verdict CpfDeadlineAndAccessoriesResult :=
  let dueVerdict : Verdict (Option Day) :=
    match facts.declaration with
    | .d100 regime taxYear period =>
        d100DueDateForRegimeVerdict regime taxYear period
    | .d101 taxYear underOug153 =>
        (d101DueDateVerdict taxYear underOug153).map some
    | .d101Modified closeYear closeMonth underOug153 =>
        if closeYear ≤ 2026 && !underOug153 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 14 (Art. 45(21^4))
          .blocked (.disputed 45214)
        else
          d101ModifiedYearDueDateVerdict closeYear closeMonth
    | .d212 incomeYear =>
        (d212AnnualDueDateVerdict incomeYear).map some
    | .assessmentDecision commDate =>
        if !commDate.isValid then
          .blocked (.outOfScope 75001)
        else if commDate.serial < ymd 2024 1 1 then
          .blocked (holidayTableBlocker true)
        else if holidayTableMaxDay < commDate.serial then
          .blocked (holidayTableBlocker false)
        else
          assessmentDecisionDueDateVerdict commDate.year commDate.month commDate.day
  Core.Verdict.bind dueVerdict fun dueDayOpt =>
    match facts.accessories with
    | none =>
        .value
          { statutoryDueDay := dueDayOpt
            hasStatutoryDueDay := dueDayOpt.isSome
            accessories := none }
    | some acc =>
        if acc.principalBani ≤ 0 then
          .blocked (.conflict 174 174)
        else if acc.payDay < holidayTableMinDay then
          .blocked (holidayTableBlocker true)
        else if holidayTableMaxDay < acc.payDay then
          .blocked (holidayTableBlocker false)
        else if match acc.dueDayOverride with
                | some d => decide (holidayTableMaxDay < d)
                | none => false then
          .blocked (holidayTableBlocker false)
        else
          let isD212WithoutOverride : Bool :=
            match facts.declaration, acc.dueDayOverride with
            | .d212 _, none => true
            | _, _ => false
          if !isD212WithoutOverride && acc.d212FiledByMay25.isSome then
            .blocked (.conflict 175 175)
          else
            let accrualStartV : Verdict (Option Day) :=
              match facts.declaration with
              | .assessmentDecision commDate =>
                  match acc.dueDayOverride with
                  | none => .blocked (.missing [FactKey.inputFact "facts_accessories_due_day_override_date" []])
                  | some d =>
                      if commDate.serial < d then .blocked (.conflict 174 156)
                      else .value (some d)
              | .d212 incomeYear =>
                  match acc.dueDayOverride with
                  | some d => .value (some d)
                  | none =>
                      match acc.d212FiledByMay25 with
                      | none => .blocked (.missing [FactKey.inputFact "facts_accessories_d212_filed_by_may25" []])
                      | some filedByMay25 =>
                          .value (some (d212InterestStartDay incomeYear filedByMay25))
              | _ =>
                  match acc.dueDayOverride with
                  | some d => .value (some d)
                  | none => .value dueDayOpt
            Core.Verdict.bind accrualStartV fun startOpt =>
              match startOpt with
              | none =>
                  .value
                    { statutoryDueDay := dueDayOpt
                      hasStatutoryDueDay := dueDayOpt.isSome
                      accessories := none }
              | some startDay =>
                  Core.Verdict.bind (guardAccrualVerdict startDay acc.payDay) fun guardedPayDay =>
                    let days : Nat := delayDays startDay guardedPayDay
                    let interestExact : Rat := interestDueRat acc.principalBani startDay guardedPayDay
                    let (basicExact, estExact, dueExact) : Rat × Rat × Rat :=
                      match acc.art181Kind with
                      | .none => (0, 0, 0)
                      | .active reg =>
                          ( nonDeclarationBasicBeforeThresholdRat acc.principalBani startDay guardedPayDay reg,
                            nonDeclarationEstablishedRat acc.principalBani startDay guardedPayDay reg,
                            nonDeclarationPenaltyDueRat acc.principalBani startDay guardedPayDay reg )
                    let assessedBani : Bani := roundHalfUpRat estExact
                    let payableBani : Bani := roundHalfUpRat dueExact
                    let owed181 : Bool := decide (0 < estExact)
                    let latePenExact : Rat := latePenaltyDueRat acc.principalBani startDay guardedPayDay owed181
                    .value
                      { statutoryDueDay := dueDayOpt
                        hasStatutoryDueDay := dueDayOpt.isSome
                        accessories := some
                          { accrualReferenceDay := startDay
                            delayDays := days
                            interestExactBani := interestExact
                            latePenaltyExactBani := latePenExact
                            art181Owed := owed181
                            nonDeclarationBasicExactBani := basicExact
                            nonDeclarationEstablishedExactBani := estExact
                            nonDeclarationDueExactBani := dueExact
                            nonDeclarationAssessedDecisionBani := assessedBani
                            nonDeclarationPayableDecisionBani := payableBani } }

/-- Standard 5-year vs criminal 10-year tax-assessment prescription mode (`CPF Arts. 110-111`). -/
inductive CpfPrescriptionModeKind where
  | standardFiveYear (taxYear : Int)
  | criminalTenYear (offenceDate : Core.Date) (hasFinalCriminalJudgment : Bool)
deriving DecidableEq, Repr

/-- Single-record input for CPF tax-assessment prescription (`Arts. 110-111`). -/
structure CpfPrescriptionFacts where
  mode : CpfPrescriptionModeKind
  assessmentDay : Day
  events : List PrescriptionEvent
deriving DecidableEq, Repr

/-- Certified CPF prescription status combined with its rolled final working-day expiry. -/
structure CpfPrescriptionResult where
  status : BaselinePrescriptionStatus
  finalWorkingDayExpiry : Day
  eventsSubmitted : Nat
deriving DecidableEq, Repr

private def evalPrescriptionEventsOnOrBefore (assessmentDay : Day) : List PrescriptionEvent → Verdict Unit
  | [] => .value ()
  | ev :: rest =>
      match ev with
      | .art111_1_interruption y m d =>
          if !validDate y m d then
            .blocked (.conflict 1111 1111)
          else if assessmentDay < ymd y m d then
            .blocked (.conflict 11111 11111)
          else
            evalPrescriptionEventsOnOrBefore assessmentDay rest
      | .art111_2_suspension s e =>
          if e ≤ s then
            .blocked (.conflict 1112 1112)
          else if assessmentDay < s then
            .blocked (.conflict 11121 11121)
          else
            evalPrescriptionEventsOnOrBefore assessmentDay rest

/-- Evaluates standard 5-year or criminal 10-year CPF tax-assessment prescription (`Arts. 110-111`),
    rejecting events starting after `assessmentDay` and returning both status and effective final day. -/
def evalCpfPrescription (facts : CpfPrescriptionFacts) : Verdict CpfPrescriptionResult :=
  Core.Verdict.bind (evalPrescriptionEventsOnOrBefore facts.assessmentDay facts.events) fun _ =>
    match facts.mode with
    | .standardFiveYear taxYear =>
        Core.Verdict.bind (effectiveStandardPrescriptionFinalDayVerdict taxYear facts.events) fun finalDay =>
          Core.Verdict.bind (evalStandardPrescriptionWithEventsVerdict taxYear facts.events facts.assessmentDay) fun st =>
            .value
              { status := st
                finalWorkingDayExpiry := finalDay
                eventsSubmitted := facts.events.length }
    | .criminalTenYear offenceDate hasFinalJudgment =>
        if !offenceDate.isValid then
          .blocked (.conflict 1102 1102)
        else
          Core.Verdict.bind
            (effectiveCriminalPrescriptionFinalDayVerdict offenceDate.year offenceDate.month offenceDate.day
              hasFinalJudgment facts.events)
            fun finalDay =>
              Core.Verdict.bind
                (evalCriminalPrescriptionWithEventsVerdict offenceDate.year offenceDate.month offenceDate.day
                  hasFinalJudgment facts.events facts.assessmentDay)
                fun st =>
                  .value
                    { status := st
                      finalWorkingDayExpiry := finalDay
                      eventsSubmitted := facts.events.length }

theorem cpf_bridge_combined_calculations_sanity :
    (evalCpfDeadlineAndAccessories
      { declaration := .d101 2025 true
        accessories := some
          { principalBani := 1000000
            payDay := ymd 2026 7 5
            dueDayOverride := none
            d212FiledByMay25 := none
            art181Kind := .none } }).map (fun r => (r.statutoryDueDay, r.accessories.map (fun a => (a.delayDays, a.interestExactBani, a.latePenaltyExactBani)))) =
      .value (some (ymd 2026 6 25), some (10, 2000, 1000)) ∧
    evalCpfDeadlineAndAccessories
      { declaration := .d101Modified 2026 6 false
        accessories := none } =
      .blocked (.disputed 45214) ∧
    -- Uncovered 2024 accrual (due 2024-01-10, paid 2025-02-05) routes through guardAccrualVerdict -> beforeCoverage
    evalCpfDeadlineAndAccessories
      { declaration := .assessmentDecision ⟨2025, 1, 15⟩
        accessories := some
          { principalBani := 1000000
            payDay := ymd 2025 2 5
            dueDayOverride := some (ymd 2024 1 10)
            d212FiledByMay25 := none
            art181Kind := .none } } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- Due 2024-12-31 starts accruing 2025-01-01 (covered)
    (evalCpfDeadlineAndAccessories
      { declaration := .assessmentDecision ⟨2025, 1, 5⟩
        accessories := some
          { principalBani := 1000000
            payDay := ymd 2025 1 10
            dueDayOverride := some (ymd 2024 12 31)
            d212FiledByMay25 := none
            art181Kind := .none } }).map (fun r => r.accessories.map (fun a => (a.delayDays, a.interestExactBani, a.latePenaltyExactBani))) =
      .value (some (10, 2000, 1000)) ∧
    evalCpfPrescription
      { mode := .standardFiveYear 2020
        assessmentDay := ymd 2026 7 2
        events := [] } =
      .value { status := .prescribed, finalWorkingDayExpiry := ymd 2026 7 1, eventsSubmitted := 0 } ∧
    evalCpfPrescription
      { mode := .standardFiveYear 2020
        assessmentDay := ymd 2026 6 1
        events := [.art111_1_interruption 2026 6 15] } =
      .blocked (.conflict 11111 11111) ∧
    evalCpfPrescription
      { mode := .standardFiveYear 2020
        assessmentDay := ymd 2026 6 1
        events := [.art111_2_suspension (ymd 2026 6 15) (ymd 2026 7 1)] } =
      .blocked (.conflict 11121 11121) := by
  decide +kernel

theorem cpf_bridge_missing_facts_checks :
    (evalCpfDeadlineAndAccessories
      { declaration := .assessmentDecision ⟨2026, 2, 10⟩
        accessories := some
          { principalBani := 1000000
            payDay := ymd 2026 3 10
            dueDayOverride := none
            d212FiledByMay25 := none
            art181Kind := .none } }
      = .blocked (.missing [FactKey.inputFact "facts_accessories_due_day_override_date" []])) ∧
    (evalCpfDeadlineAndAccessories
      { declaration := .d212 2025
        accessories := some
          { principalBani := 1000000
            payDay := ymd 2026 6 10
            dueDayOverride := none
            d212FiledByMay25 := none
            art181Kind := .none } }
      = .blocked (.missing [FactKey.inputFact "facts_accessories_d212_filed_by_may25" []])) := by
  decide +kernel

end RoFiscal.Procedure.CpfBridge
