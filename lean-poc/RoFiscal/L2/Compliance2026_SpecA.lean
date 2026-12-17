-- ABOUTME: Blind SpecA formalization for Lane K: RO e-Factura (OUG 120/2021 + OUG 89/2025 + Legea 88/2026), RO e-Transport (OUG 41/2022 + OUG 129/2024 + OUG 29/2025 + Legea 102/2025 + OPANAF 1337/2024), and SAF-T D406 (OPANAF 1783/2021 + OPANAF 407/2025 + CPF Art. 337^1).
-- ABOUTME: Core Lean 4.36.0 executable statutory model with zero struct defaults, CPFBridge 2025-2032 working-day guards, exact Rat penalties, BatchC.Provenance pins, and kernel-checked theorems.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.BatchC.Provenance
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.Compliance2026_SpecA

open RoFiscal.Core
open RoFiscal.BatchC.Provenance
open RoFiscal.L3.CPFBridge

/-!
## 1. Provenance Pins (`BatchC.Provenance` + Consolidated Article SHA-256 Digests)

Every statutory rule below is grounded in the primary consolidated `legislatie.just.ro` acts
pinned in `RoFiscal.BatchC.Provenance` (`data/processed/batch_c_laws.json`):
- RO e-Factura: `OUG nr. 120/2021` (doc `247243`, consolidated through `2026-06-01`, incorporating
  `OUG nr. 138/2024`, `OUG nr. 89/2025`, `OG nr. 6/2026` Art. IX, and `Legea nr. 88/2026`)
- RO e-Transport: `OUG nr. 41/2022` (doc `253801`), `OUG nr. 129/2024` (doc `290533`),
  `OUG nr. 29/2025` (doc `296874`), `Legea nr. 102/2025` (doc `299079`),
  `OPANAF/OAVR nr. 1337/1268/2024` Ordin (doc `284597`) & Procedura (doc `284598`)
- SAF-T D406: `OPANAF nr. 1783/2021` (doc `248326`, consolidated with `OPANAF nr. 407/2025` eff. `2025-04-08`)
  and `Legea nr. 207/2015` (CPF, doc `170007`) Arts. `59^1` & `337^1`.
-/

/-- Exact per-article / per-annex SHA-256 citation record from `data/processed/batch_c_laws.json`. -/
structure ComplianceArticleCite where
  actId : String
  articleLabel : String
  domId : String
  textSha256 : Nat
deriving DecidableEq, Repr

/-- Exact fine range `[minLei, maxLei]` in whole RON (lei). -/
structure FineRangeLei where
  minLei : Nat
  maxLei : Nat
deriving DecidableEq, Repr

/-- Taxpayer size classification used by OUG 120/2021 Art. 13^2(3). -/
inductive TaxpayerSize where
  | large
  | medium
  | otherPJ
  | naturalPerson
deriving DecidableEq, Repr

/-- Primary Batch C law IDs pinned for Lane K compliance rules. -/
def complianceLawIds : List String := [
  "oug_120_2021_efactura",
  "oug_41_2022_etransport",
  "opanaf_1783_2021_saft",
  "oug_129_2024",
  "oug_29_2025",
  "legea_102_2025",
  "opanaf_1337_2024_order",
  "opanaf_1337_2024_procedura",
  "legea_207_2015_cpf"
]

/-- Pinned article and annex SHA-256 citations extracted verbatim from `data/processed/batch_c_laws.json`. -/
def complianceArticleCites : List ComplianceArticleCite := [
  -- OUG 120/2021 (RO e-Factura)
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 5", domId := "id_artA99593974",
    textSha256 := 0x6a2a52a854d118ff40f73387411bc292195aeb4966536df93657d6adf75ba74b },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 6", domId := "id_artA89",
    textSha256 := 0x20fb0e0f15207429a5364c11e789441ced709af73f30ef91988eef8802b9df57 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 9^1", domId := "id_artA99594116",
    textSha256 := 0x7a2a339dac6f3b0372397244976eb70e9022348402376a135b2dc5e39e5e7c97 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10", domId := "id_artA108",
    textSha256 := 0xf038db85a5c51ec4c390d4e42fb52529dbe5673bc2d7d6f65e1652c8efec8012 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^1", domId := "id_artA99594071",
    textSha256 := 0x3e9cba4895104cb51476b7aad3495191587869fa11e67ce9ae1eba471dac30bc },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^2", domId := "id_artA99594077",
    textSha256 := 0x28a647c0c6b9e55e8b0bddc32801c9b113d460758e96da7509fbec7579da7ad9 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^3", domId := "id_artA99594083",
    textSha256 := 0x44ec76e9178cd629fad12586ec41150f3cf11e83944304730b4339c56ffc81f2 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^4", domId := "id_artA99594086",
    textSha256 := 0xbf0fd016901317db72d9bd88fa6b350ec01a6cb9a2a251639551b5a25cbdad39 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^5", domId := "id_artA99594160",
    textSha256 := 0xadb166fb6d7b365823fcdd6c2c5da1bbf5671ec149f71bd0abfc2567e990e788 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^6", domId := "id_artA99594095",
    textSha256 := 0x11d841413fe3580399fc7afb078c4795b58644bd60ef834a80c8c49fa596dde7 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^7", domId := "id_artA99594103",
    textSha256 := 0x212790270a6d56e664e27d2f94ca66982735fa02162fabbd8492690a99e379b5 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^10", domId := "id_artA99594678",
    textSha256 := 0x20f1c7feddeba67a30ad197624dd53e4c2ab4d1a202c93194f316b2758ffde0a },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 13^1", domId := "id_artA99593984",
    textSha256 := 0x2855809925b2f1e403521bb036d3c39bbaefa6f99d5c51aa635239f889051a70 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 13^2", domId := "id_artA99594140",
    textSha256 := 0x82b8343868fc87ac06cbf06a4fa5a5f77834dd97e0c0272e3989c6d271e945d0 },
  -- OUG 41/2022 + companions (RO e-Transport)
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 1", domId := "id_artA99517134",
    textSha256 := 0x8b75bc29556d82f77d0810bb822d480e1022c6ea33ba62c3a9e58da0f67c7da4 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 2", domId := "id_artA74",
    textSha256 := 0x9c971324ce99135b2c43c1403f776f02e66f4cf854c9e991c9513314c870a6be },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 8^2", domId := "id_artA99517184",
    textSha256 := 0xa4a0d6514ce380012722f82261de83975a9d467f056d445204d813c7bab95f90 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 8^3", domId := "id_artA99517190",
    textSha256 := 0x251e5883456f5f68a1f61e6abc508eb414bac26c665af4eb625bde02d5ab07ef },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 11", domId := "id_artA129",
    textSha256 := 0x08c8e58ed936dbdefbb15fef4fb3da037de641303eed3206579c2c888ad4d0b0 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 13^1", domId := "id_artA99517238",
    textSha256 := 0xb13e9d0feb9968636e95afa07d69957a01e429e582be606d4488bc1474b33357 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 16", domId := "id_artA99517229",
    textSha256 := 0x313bc79165b9e8b8295f6981cc166b234b131df917136939f6fb8ee00a001a9f },
  { actId := "oug_129_2024", articleLabel := "Art. I", domId := "id_artA154",
    textSha256 := 0xdce894a64a75abfc3e54d70d17655c42ca8ac6d79e59dd90393236fa8168c49b },
  { actId := "oug_29_2025", articleLabel := "Art. UNIC", domId := "id_artA54",
    textSha256 := 0x2692e3296d46e615559b9d423e1748a29ff0ade8684c8d4202c36c85439b5d91 },
  { actId := "legea_102_2025", articleLabel := "Art. UNIC", domId := "id_artA29",
    textSha256 := 0x967dacb0742ac6f222d5c9bb8d5845245db26b69709016c0c4807d0b36edbfbf },
  { actId := "opanaf_1337_2024_order", articleLabel := "Art. 1", domId := "id_artA6231",
    textSha256 := 0x114a2e84a355c4f551c5b0b1829779412639223bcafce06e941683088c9a7246 },
  { actId := "opanaf_1337_2024_procedura", articleLabel := "Art. 3", domId := "id_artA6264",
    textSha256 := 0x3d376dde33357604ad92ba0af9d3ae87c6359cec682ab25849f77b4c8a39738d },
  -- OPANAF 1783/2021 + CPF (SAF-T D406)
  { actId := "opanaf_1783_2021_saft", articleLabel := "Anexa nr. 4", domId := "id_anxA278",
    textSha256 := 0xf11846da3a38129b0487f079e055d5a8d78b92b9bb200cb00f09f71a4ba4ebee },
  { actId := "opanaf_1783_2021_saft", articleLabel := "Anexa nr. 5", domId := "id_anxA96555585",
    textSha256 := 0x3ae32593cc5ae9212c7915a61e300e00dcee019b0a8ee553de6808a6ceafbd97 },
  { actId := "legea_207_2015_cpf", articleLabel := "Art. 59^1", domId := "id_artA74606585",
    textSha256 := 0xe2ce280b22b5a39fc312716ffa75c30c2b2500ee606d46d70fbe58a777af9883 },
  { actId := "legea_207_2015_cpf", articleLabel := "Art. 337^1", domId := "id_artA86549",
    textSha256 := 0x69557f7946351162ce8889762148ca8ba098ce3b25cd29901102f08ebe587f0d }
]

/-- Every primary law for Lane K (9 acts) and `OG 6/2026` supplemental act are pinned in `BatchC.Provenance` with exact SHA-256 digests. -/
theorem compliance_provenance_pins_verified :
    complianceLawIds.all (fun id => (findBatchCLawPin id).isSome) = true ∧
    (findBatchCLawPin "oug_120_2021_efactura").map (·.rawSha256) =
      some 0xc2ac75c0febe61e797bc6ee99100ade75d15a7ca848cec3b4c9ed96913d7faf1 ∧
    (findBatchCLawPin "oug_41_2022_etransport").map (·.rawSha256) =
      some 0x33cf4a9042b37a17c19e62d1c9c4356a875681e63ecb8a814428fbc829acb595 ∧
    (findBatchCLawPin "opanaf_1783_2021_saft").map (·.rawSha256) =
      some 0xe17a85e5b89c90f1f81e834db28de4dd97a8a5c078f770e86d5940c61a72c307 ∧
    (findBatchCLawPin "oug_129_2024").map (·.rawSha256) =
      some 0xb72bd73e9c2fdd871a5a370f80dc8f8498f750b83eedc49bfe768f201746a08b ∧
    (findBatchCLawPin "oug_29_2025").map (·.rawSha256) =
      some 0x91782f5d121e4c4e048cdc9d2a4921012db6249869eafb5a99d7633a6509e162 ∧
    (findBatchCLawPin "legea_102_2025").map (·.rawSha256) =
      some 0x1afb24597e5dd476755a5a7a3a2b668427a733390572099e305c67deee88ff89 ∧
    (findBatchCLawPin "opanaf_1337_2024_order").map (·.rawSha256) =
      some 0x3046896cf23123598a02a36bb99d268f4f725718e10156ff364482c2aae8869c ∧
    (findBatchCLawPin "opanaf_1337_2024_procedura").map (·.rawSha256) =
      some 0x37e1e767911ec0a81c05985bdf95ee4c6080e9f8147b3410a4caea50a51da7d7 ∧
    (findBatchCLawPin "legea_207_2015_cpf").map (·.rawSha256) =
      some 0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff ∧
    (findBatchCSuppActPin "og_6_2026").map (·.rawSha256) =
      some 0x0a56df16b976ecf2f4097da5ac2448910da9535a6def98cce690b991ef7aa885 := by
  decide +kernel

/-- All 30 article/annex citations have non-zero, pairwise-distinct SHA-256 digests and reference pinned laws. -/
theorem compliance_article_cites_wellformed :
    complianceArticleCites.length = 30 ∧
    complianceArticleCites.all (fun c => decide (0 < c.textSha256) && (findBatchCLawPin c.actId).isSome) = true ∧
    uniqueNats (complianceArticleCites.map (·.textSha256)) = true := by
  decide +kernel

/-!
## 2. Working-Day Stepping Engine (Regulation (EEC, Euratom) No 1182/71 + `CPFBridge` 2025-2032 Calendar)

Used by RO e-Factura `Art. 10(7)` / `Art. 10^1(2^1)` (5 working days from `2026-01-01`)
and CPF `Art. 59^1(3)` (5-working-day SAF-T validation cure window).
Any computation touching dates outside `[2025-01-01, 2032-12-31]` blocks with
`.blocked (.missing [.historicalText 139 1])` rather than silently using an empty holiday table.
-/

/-- Advances `d` by `n` Romanian working days (Reg. (EEC, Euratom) No 1182/71 Art. 3:
    the trigger day `d` is excluded, and each of the `n` steps moves to the first working day strictly after the previous day). -/
def addWorkingDays (d : Day) (n : Nat) (holidays : List Day) : Day :=
  match n with
  | 0 => d
  | k + 1 => addWorkingDays (nextWorkingDay (d + 1) holidays) k holidays

/-- Range-guarded working-day addition over `roHolidays2025_2032` (`[2025-01-01, 2032-12-31]`):
    blocks with `.missing [.historicalText 139 1]` whenever `d` or the resulting deadline falls outside 2025-2032. -/
def addWorkingDaysVerdict (d : Day) (n : Nat) (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  let res := addWorkingDays d n holidays
  if d < holidayTableMinDay || holidayTableMaxDay < d ||
     res < holidayTableMinDay || holidayTableMaxDay < res then
    .blocked (.missing [.historicalText 139 1])
  else
    .value res

theorem nextWorkingDayAux_fuel_mono : ∀ (fuel : Nat) (d : Day) (holidays : List Day),
    nextWorkingDayAux fuel d holidays ≤ nextWorkingDayAux (fuel + 1) d holidays
  | 0, d, holidays => by
      simp only [nextWorkingDayAux]
      split
      · have h := nextWorkingDayAux_ge 0 (d + 1) holidays
        simp only [nextWorkingDayAux] at h
        grind
      · exact Int.le_refl d
  | fuel + 1, d, holidays => by
      simp only [nextWorkingDayAux]
      split
      · exact nextWorkingDayAux_fuel_mono fuel (d + 1) holidays
      · exact Int.le_refl d

theorem nextWorkingDayAux_mono : ∀ (fuel : Nat) (d1 d2 : Day) (holidays : List Day),
    d1 ≤ d2 → nextWorkingDayAux fuel d1 holidays ≤ nextWorkingDayAux fuel d2 holidays
  | 0, d1, d2, _, h => by
      simp only [nextWorkingDayAux]
      exact h
  | fuel + 1, d1, d2, holidays, h => by
      by_cases heq : d1 = d2
      · subst heq
        exact Int.le_refl _
      · have hlt : d1 + 1 ≤ d2 := by grind
        simp only [nextWorkingDayAux]
        split
        · have h1 := nextWorkingDayAux_mono fuel (d1 + 1) d2 holidays hlt
          have h2 := nextWorkingDayAux_fuel_mono fuel d2 holidays
          have h3 : nextWorkingDayAux (fuel + 1) d2 holidays =
              if isNonWorkingDay d2 holidays then nextWorkingDayAux fuel (d2 + 1) holidays else d2 := rfl
          rw [← h3]
          grind
        · have h2 := nextWorkingDayAux_ge (fuel + 1) d2 holidays
          have h3 : nextWorkingDayAux (fuel + 1) d2 holidays =
              if isNonWorkingDay d2 holidays then nextWorkingDayAux fuel (d2 + 1) holidays else d2 := rfl
          rw [← h3]
          grind

/-- `nextWorkingDay` is monotone in its input day. -/
theorem nextWorkingDay_mono (d1 d2 : Day) (holidays : List Day) (h : d1 ≤ d2) :
    nextWorkingDay d1 holidays ≤ nextWorkingDay d2 holidays :=
  nextWorkingDayAux_mono (2 * holidays.length + 7) d1 d2 holidays h

/-- Universal lower bound: advancing by `n` working days moves forward by at least `n` calendar days. -/
theorem addWorkingDays_ge : ∀ (n : Nat) (d : Day) (holidays : List Day),
    d + (n : Int) ≤ addWorkingDays d n holidays
  | 0, d, _ => by
      simp [addWorkingDays]
  | k + 1, d, holidays => by
      simp only [addWorkingDays]
      have hstep : d + 1 ≤ nextWorkingDay (d + 1) holidays := nextWorkingDay_ge (d + 1) holidays
      have ih := addWorkingDays_ge k (nextWorkingDay (d + 1) holidays) holidays
      grind

/-- Universal monotonicity: `d1 ≤ d2 → addWorkingDays d1 n ≤ addWorkingDays d2 n`. -/
theorem addWorkingDays_mono : ∀ (n : Nat) (d1 d2 : Day) (holidays : List Day),
    d1 ≤ d2 → addWorkingDays d1 n holidays ≤ addWorkingDays d2 n holidays
  | 0, _, _, _, h => by
      simp only [addWorkingDays]
      exact h
  | k + 1, d1, d2, holidays, h => by
      simp only [addWorkingDays]
      have h1 : d1 + 1 ≤ d2 + 1 := by grind
      have h2 := nextWorkingDay_mono (d1 + 1) (d2 + 1) holidays h1
      exact addWorkingDays_mono k (nextWorkingDay (d1 + 1) holidays) (nextWorkingDay (d2 + 1) holidays) holidays h2

/-- Universal range guard: `addWorkingDaysVerdict` blocks for any start date before `2025-01-01`. -/
theorem addWorkingDaysVerdict_blocked_before_2025 (d : Day) (n : Nat)
    (holidays : List Day := roHolidays2025_2032) (h : d < holidayTableMinDay) :
    addWorkingDaysVerdict d n holidays = .blocked (.missing [.historicalText 139 1]) := by
  unfold addWorkingDaysVerdict
  simp [h]

/-- Universal range guard: `addWorkingDaysVerdict` blocks for any start date after `2032-12-31`. -/
theorem addWorkingDaysVerdict_blocked_after_2032 (d : Day) (n : Nat)
    (holidays : List Day := roHolidays2025_2032) (h : holidayTableMaxDay < d) :
    addWorkingDaysVerdict d n holidays = .blocked (.missing [.historicalText 139 1]) := by
  unfold addWorkingDaysVerdict
  simp [h]

/-- Universal range guard: even if `d ≤ 2032-12-31`, spilling past `2032-12-31` blocks. -/
theorem addWorkingDaysVerdict_blocked_overflow_2032 (d : Day) (n : Nat)
    (holidays : List Day := roHolidays2025_2032) (h : holidayTableMaxDay < d + (n : Int)) :
    addWorkingDaysVerdict d n holidays = .blocked (.missing [.historicalText 139 1]) := by
  unfold addWorkingDaysVerdict
  have hge := addWorkingDays_ge n d holidays
  have hover : holidayTableMaxDay < addWorkingDays d n holidays := by grind
  simp [hover]

/-!
## 3. RO e-Factura (`OUG 120/2021` + `OUG 138/2024` + `OUG 89/2025` + `OG 6/2026` + `Legea 88/2026`)
-/

/-- Statutory milestones for RO e-Factura. -/
def eFacturaB2GMandatoryDay : Day := ymd 2022 7 1       -- Legea 139/2022 Art. II
def eFacturaB2BMandatoryDay : Day := ymd 2024 7 1       -- Legea 296/2023 Art. LXV / OUG 69/2024
def eFacturaB2COptionalStartDay : Day := ymd 2024 7 1   -- OUG 120/2021 Art. 10^1(1)
def eFacturaB2CMandatoryDay : Day := ymd 2025 1 1       -- OUG 120/2021 Art. 10^1(2)
def eFacturaNgoTransitionalEndDay : Day := ymd 2025 7 1 -- OUG 120/2021 Art. 10^6(1),(4)-(6)
def eFacturaB2CSanctionsEffDay : Day := ymd 2025 7 1    -- OUG 120/2021 Art. 13^2(1)(d),(e)
def eFacturaWorkingDaysEffDay : Day := ymd 2026 1 1     -- OUG 89/2025 eff. 2026-01-01
def eFacturaLegea88EffDay : Day := ymd 2026 6 1         -- Legea 88/2026 eff. 2026-06-01
def eFacturaDeadlineCount : Nat := 5                    -- 5 calendar days pre-2026 / 5 working days 2026+

/-- Exact statutory 15% non-compliance fine rate (`OUG 120/2021` Art. 13^2(2)). -/
def eFacturaNonComplianceRate : Rate :=
  { num := 15, den := 100, den_pos := by omega }

/-- Transaction relationship category under `OUG 120/2021` Arts. 2, 5, 9^1, 10, 10^1, 10^4. -/
inductive EFacturaRelation where
  | b2bEstablished              -- Art. 10(1) (incl. Art. 10^4 self-invoices)
  | b2bNonEstVatRo              -- Art. 10(1^1) (added by OUG 89/2025 eff. 2026-01-01)
  | b2gContract                 -- Art. 5 & Art. 2(1)(m)
  | b2gPublicInstitution        -- Art. 9^1 (OUG 57/2019 Art. 5(w) institutions outside Art. 2(1)(m))
  | b2c                         -- Art. 10^1 & Art. 2(1)(n^1)
  | crossBorderForeignRecipient -- Recipient non-established & not VAT-registered in RO
deriving DecidableEq, Repr

/-- Statutory exemption grounds under `OUG 120/2021` Arts. 6, 10(1),(1^1), 10^1(2), 10^3, 10^5, 10^6, 10^7, 10^10 & `OG 6/2026` Art. IX. -/
inductive EFacturaExemption where
  | none
  | classifiedContract          -- Art. 6 (classified contracts / essential national security)
  | outOfVatScope               -- Art. 10^3 (outside VAT scope / excluded from VAT base, no Art. 319 CF duty)
  | exportOrOutsideRo           -- Export / supply outside Romania place-of-supply scope
  | intraEuSupplyForeignVatId   -- Art. 10(1) & 10(1^1) (intra-EU goods supply with other EU MS VAT ID)
  | simplifiedFiscalReceipt     -- Art. 10(1), 10(1^1), 10^1(2) (OUG 28/1999 receipt meeting Art. 319(12),(13),(21) CF)
  | diplomaticOrInternational   -- Art. 10^5(1),(5) (Art. 294(1) lit. j)-n) CF)
  | foreignCulturalInstitute    -- Art. 10^5(2),(6) (permanent per Legea 88/2026)
  | transitionalNgoNonVat       -- Art. 10^6 (non-VAT NGO/association/foundation/party/cult)
  | specialRegimeFarmer         -- Art. 10^7 (Art. 315^1 CF farmer; permanent exemption per Legea 88/2026 eff. 2026-06-01)
  | cnpIdentifiedSupplier       -- OG 6/2026 Art. IX (until 2026-06-01) & Art. 10^10 (Legea 88/2026 permanent eff. 2026-06-01)
deriving DecidableEq, Repr

/-- Explicit input facts for RO e-Factura scope evaluation (zero default values). -/
structure EFacturaScopeInput where
  issueDay : Day
  supplierEstablishedInRo : Bool
  placeOfSupplyInRo : Bool
  relation : EFacturaRelation
  exemption : EFacturaExemption
  exemptPartyOptedIn : Bool
  ngoHasEconomicActivity : Bool
  issuedByEnforcementOrgan : Bool
deriving DecidableEq, Repr

/-- Legal status of RO e-Factura transmission for a given invoice. -/
inductive EFacturaScopeStatus where
  | mandatoryBySupplier
  | mandatoryByEnforcementOrgan -- Art. 10^2(1)-(2): enforcement organ bears obligation, supplier relieved
  | optional
  | exempt
deriving DecidableEq, Repr

/-- Evaluates whether RO e-Factura is mandatory, optional, or exempt verbatim under `OUG 120/2021` (consolidated 2026). -/
def evaluateEFacturaScope (inp : EFacturaScopeInput) : EFacturaScopeStatus :=
  let assignMandatory : EFacturaScopeStatus :=
    if inp.issuedByEnforcementOrgan then .mandatoryByEnforcementOrgan else .mandatoryBySupplier
  let byRelation : EFacturaScopeStatus :=
    match inp.relation with
    | .b2gContract =>
        if eFacturaB2GMandatoryDay ≤ inp.issueDay then assignMandatory else .optional
    | .b2gPublicInstitution =>
        if eFacturaB2BMandatoryDay ≤ inp.issueDay then assignMandatory else .optional
    | .b2bEstablished =>
        if eFacturaB2BMandatoryDay ≤ inp.issueDay then assignMandatory else .optional
    | .b2bNonEstVatRo =>
        if eFacturaWorkingDaysEffDay ≤ inp.issueDay then assignMandatory else .optional
    | .b2c =>
        if eFacturaB2CMandatoryDay ≤ inp.issueDay then assignMandatory
        else if eFacturaB2COptionalStartDay ≤ inp.issueDay then .optional
        else .exempt
    | .crossBorderForeignRecipient => .exempt
  match inp.exemption with
  | .classifiedContract => .exempt
  | .outOfVatScope => .exempt
  | .exportOrOutsideRo => .exempt
  | .intraEuSupplyForeignVatId => .exempt
  | .simplifiedFiscalReceipt => .exempt
  | _ =>
      if !inp.supplierEstablishedInRo then
        match inp.relation with
        | .b2bEstablished | .b2bNonEstVatRo | .b2gContract => .optional
        | _ => .exempt
      else if !inp.placeOfSupplyInRo then
        .exempt
      else
        match inp.exemption with
        | .none => byRelation
        | .diplomaticOrInternational =>
            if inp.exemptPartyOptedIn then byRelation else .exempt
        | .foreignCulturalInstitute =>
            if inp.exemptPartyOptedIn then byRelation else .exempt
        | .transitionalNgoNonVat =>
            if inp.exemptPartyOptedIn then byRelation
            else if inp.issueDay < eFacturaNgoTransitionalEndDay then .exempt
            else if inp.ngoHasEconomicActivity then byRelation
            else .exempt
        | .specialRegimeFarmer =>
            if inp.exemptPartyOptedIn then byRelation
            else if eFacturaLegea88EffDay ≤ inp.issueDay then .exempt
            else if inp.issueDay < eFacturaNgoTransitionalEndDay then .exempt
            else byRelation
        | .cnpIdentifiedSupplier =>
            if inp.exemptPartyOptedIn then byRelation
            else if eFacturaWorkingDaysEffDay ≤ inp.issueDay then .exempt
            else byRelation
        | _ => .exempt

/-- RO e-Factura transmission deadline from `issueDay` (`OUG 120/2021` Art. 10(7) & Art. 10^1(2^1)):
    - Pre-2026 (`issueDay < 2026-01-01`): 5 calendar days (`issueDay + 5`).
    - 2026+ (`2026-01-01 ≤ issueDay`, `OUG 89/2025`): 5 working days via `CPFBridge` holiday calendar,
      blocking outside `[2025-01-01, 2032-12-31]`. -/
def eFacturaDeadlineVerdict (issueDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  if issueDay < eFacturaWorkingDaysEffDay then
    .value (issueDay + (eFacturaDeadlineCount : Int))
  else
    addWorkingDaysVerdict issueDay eFacturaDeadlineCount holidays

/-- RO e-Factura capped transmission deadline incorporating the `Art. 319(16)` Fiscal Code issue-limit ceiling:
    `min(deadline(issueDay), deadline(art319IssueLimitDay))` (`Art. 10(7)` & `Art. 10^1(2^1)`). -/
def eFacturaCappedDeadlineVerdict (issueDay art319IssueLimitDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  match eFacturaDeadlineVerdict issueDay holidays, eFacturaDeadlineVerdict art319IssueLimitDay holidays with
  | .value d1, .value d2 => .value (if d1 ≤ d2 then d1 else d2)
  | .blocked b, _ => .blocked b
  | _, .blocked b => .blocked b
  | .ask q y n, _ => .ask q y n
  | _, .ask q y n => .ask q y n

/-- Contravention categories under `OUG 120/2021` Art. 13^1(2) and Art. 13^2(1)-(3^1). -/
inductive EFacturaOffense where
  | b2bNonEFacturaEmit                -- Art. 13^2(1)(a) & (2): 15% of total invoice value
  | b2bNonEFacturaReceiveAndRecord    -- Art. 13^2(1)(b) & (2): 15% of total invoice value
  | b2bLateTransmissionMonthly        -- Art. 13^2(1)(c) & (3): tiered monthly fine
  | b2cNonOrLateTransmissionMonthly   -- Art. 13^2(1)(d) & (3): tiered monthly fine (eff. 2025-07-01)
  | enforcementOrganB2BNonCompliance  -- Art. 13^2(1)(e) & (3^1): 5,000-10,000 lei per invoice
  | enforcementOrganB2CNonCompliance  -- Art. 13^2(1)(e) & (3^1): 5,000-10,000 lei per invoice (eff. 2025-07-01)
  | b2gIllegalPaymentByRecipient      -- Art. 13^1(2): 500-1,000 lei
deriving DecidableEq, Repr

/-- Explicit input facts for RO e-Factura sanction computation (zero default values). -/
structure EFacturaSanctionInput where
  offense : EFacturaOffense
  taxpayerSize : TaxpayerSize
  offenseDay : Day
  invoiceTotalBani : Bani
  nonCompliantInvoiceCount : Nat
deriving DecidableEq, Repr

/-- Exact RO e-Factura sanction output combining fixed-range lei fines and exact-`Rat` 15% proportional fines. -/
structure EFacturaSanctionResult where
  fixedFineRangeLei : FineRangeLei
  proportionalFineBani : Rat
deriving DecidableEq, Repr

/-- Tiered monthly fine range for late B2B / B2C transmission (`OUG 120/2021` Art. 13^2(3)). -/
def eFacturaLateFineRange (sz : TaxpayerSize) : FineRangeLei :=
  match sz with
  | .large => { minLei := 5000, maxLei := 10000 }
  | .medium => { minLei := 2500, maxLei := 5000 }
  | .otherPJ => { minLei := 1000, maxLei := 2500 }
  | .naturalPerson => { minLei := 1000, maxLei := 2500 }

/-- Exact 15% proportional fine in bani (`OUG 120/2021` Art. 13^2(2)) using core `Rat` without truncation. -/
def eFacturaArt13_2_2FineBani (invoiceTotalBani : Bani) : Rat :=
  eFacturaNonComplianceRate.exactBani invoiceTotalBani

/-- Evaluates the exact statutory sanction under `OUG 120/2021` Art. 13^1(2) & Art. 13^2(1)-(3^1). -/
def evaluateEFacturaSanction (inp : EFacturaSanctionInput) : EFacturaSanctionResult :=
  let zeroRange : FineRangeLei := { minLei := 0, maxLei := 0 }
  match inp.offense with
  | .b2bNonEFacturaEmit | .b2bNonEFacturaReceiveAndRecord =>
      { fixedFineRangeLei := zeroRange
        proportionalFineBani := eFacturaArt13_2_2FineBani inp.invoiceTotalBani }
  | .b2bLateTransmissionMonthly =>
      if inp.nonCompliantInvoiceCount == 0 then
        { fixedFineRangeLei := zeroRange, proportionalFineBani := 0 }
      else
        { fixedFineRangeLei := eFacturaLateFineRange inp.taxpayerSize, proportionalFineBani := 0 }
  | .b2cNonOrLateTransmissionMonthly =>
      if inp.offenseDay < eFacturaB2CSanctionsEffDay || inp.nonCompliantInvoiceCount == 0 then
        { fixedFineRangeLei := zeroRange, proportionalFineBani := 0 }
      else
        { fixedFineRangeLei := eFacturaLateFineRange inp.taxpayerSize, proportionalFineBani := 0 }
  | .enforcementOrganB2BNonCompliance =>
      { fixedFineRangeLei :=
          { minLei := inp.nonCompliantInvoiceCount * 5000
            maxLei := inp.nonCompliantInvoiceCount * 10000 }
        proportionalFineBani := 0 }
  | .enforcementOrganB2CNonCompliance =>
      if inp.offenseDay < eFacturaB2CSanctionsEffDay then
        { fixedFineRangeLei := zeroRange, proportionalFineBani := 0 }
      else
        { fixedFineRangeLei :=
            { minLei := inp.nonCompliantInvoiceCount * 5000
              maxLei := inp.nonCompliantInvoiceCount * 10000 }
          proportionalFineBani := 0 }
  | .b2gIllegalPaymentByRecipient =>
      { fixedFineRangeLei := { minLei := 500, maxLei := 1000 }, proportionalFineBani := 0 }

/-!
## 4. RO e-Transport (`OUG 41/2022` + `OUG 129/2024` + `OUG 29/2025` + `Legea 102/2025` + `OPANAF 1337/2024`)
-/

/-- Exact `OPANAF/OAVR 1337/1268/2024` Art. 1(4) thresholds (note: strict `>` for weight and value, `≥` for MMTA). -/
def eTransportMinMmtaKg : Nat := 2500          -- ≥ 2.5 tonnes (2,500 kg)
def eTransportGrossWeightGtKg : Nat := 500     -- > 500 kg (strictly greater!)
def eTransportValueExclVatGtLei : Nat := 10000 -- > 10,000 lei excl. VAT (strictly greater!)
def eTransportValueExclVatGtBani : Int := 1000000

/-- Statutory RO e-Transport timing constants (`OUG 41/2022` Art. 11(1),(2),(5)). -/
def eTransportPreDeclareMaxDays : Nat := 3
def eTransportUitStandardDays : Nat := 5
def eTransportUitExtendedDays : Nat := 15
def eTransportPostExpiryEditDayOfMonth : Nat := 25

/-- Statutory RO e-Transport amendment and GPS suspension dates (`OUG 129/2024`, `OUG 29/2025`, `Legea 102/2025`). -/
def eTransportOug129PubDay : Day := ymd 2024 11 11
def eTransportOug129SanctionsEffDay : Day := ymd 2024 11 21
def eTransportOug129GpsSuspendEndDay : Day := ymd 2025 3 31
def eTransportOug29PubDay : Day := ymd 2025 4 24
def eTransportOug29GpsSuspendEndDay : Day := ymd 2025 12 31
def eTransportGpsSanctionsActiveDay : Day := ymd 2026 1 1

/-- Road transport operation categories under `OUG 41/2022` Art. 1(2) & Art. 2 pct. 9. -/
inductive ETransportOperation where
  | intraEuAcquisition             -- Art. 2 pct. 9 lit. a) (international, 15-day UIT)
  | intraEuSupply                  -- Art. 2 pct. 9 lit. b) (international, 5-day UIT)
  | importOp                       -- Art. 2 pct. 9 lit. c) (international, 5-day UIT)
  | exportOp                       -- Art. 2 pct. 9 lit. d) (international, 5-day UIT)
  | domesticHighRiskBetweenOps     -- Art. 2 pct. 9 lit. e) (domestic high-risk, 5-day UIT)
  | domesticHighRiskTransfer       -- Art. 2 pct. 9 lit. f) (domestic high-risk, 5-day UIT)
  | intraEuTransitDepositEntry     -- Art. 2 pct. 9 lit. g) (international transit entry, 15-day UIT)
  | intraEuTransitDepositExit      -- Art. 2 pct. 9 lit. h) (international transit exit, 5-day UIT)
  | domesticHighRiskReturn         -- Art. 2 pct. 9 lit. i) (domestic high-risk return, 5-day UIT)
  | nontransferOrCallOffStock      -- Art. 2 pct. 9 lit. j) (CF Art. 270(12)(f) & 270^1, 15-day UIT)
  | domesticNonHighRisk            -- Domestic transport of non-high-risk goods (out of scope)
deriving DecidableEq, Repr

/-- Whether an operation falls within `OUG 41/2022` Art. 1(2) & Art. 2 pct. 9 monitoring scope. -/
def ETransportOperation.isMonitored : ETransportOperation → Bool
  | .domesticNonHighRisk => false
  | _ => true

/-- Statutory exemptions under `OUG 41/2022` Art. 16 and `OPANAF 1337/2024` Procedura Arts. 13-14. -/
inductive ETransportExemption where
  | none
  | diplomaticNatoClassified   -- OUG 41/2022 Art. 16 lit. a)
  | exciseEmcs                 -- OUG 41/2022 Art. 16 lit. b) (EMCS e-DA / e-DAS)
  | postalParcels              -- OUG 41/2022 Art. 16 lit. c) (OUG 13/2013 postal parcels)
  | agriculturalProducerExempt -- OPANAF 1337/2024 Procedura Art. 13 (Legea 145/2014 / Legea 108/2014)
  | cashAndCarrySelfTransport  -- OPANAF 1337/2024 Procedura Art. 14(1)
deriving DecidableEq, Repr

/-- Explicit input facts for RO e-Transport monitoring scope & threshold check (zero default values). -/
structure ETransportShipment where
  operation : ETransportOperation
  exemption : ETransportExemption
  vehicleMmtaKg : Nat
  goodsGrossWeightKg : Nat
  goodsValueExclVatBani : Int
deriving DecidableEq, Repr

/-- Exact `OPANAF/OAVR 1337/1268/2024` Art. 1(4) threshold predicate:
    `MMTA ≥ 2,500 kg` AND (`grossWeight > 500 kg` OR `valueExclVat > 10,000.00 lei`). -/
def eTransportMeetsThreshold (vehicleMmtaKg goodsGrossWeightKg : Nat)
    (goodsValueExclVatBani : Int) : Bool :=
  decide (eTransportMinMmtaKg ≤ vehicleMmtaKg) &&
  (decide (eTransportGrossWeightGtKg < goodsGrossWeightKg) ||
   decide (eTransportValueExclVatGtBani < goodsValueExclVatBani))

/-- Whether a shipment requires a UIT declaration in RO e-Transport. -/
def eTransportRequiresUit (s : ETransportShipment) : Bool :=
  s.exemption == .none &&
  s.operation.isMonitored &&
  eTransportMeetsThreshold s.vehicleMmtaKg s.goodsGrossWeightKg s.goodsValueExclVatBani

/-- UIT validity duration in calendar days (`OUG 41/2022` Art. 11(2)):
    15 calendar days for intra-EU acquisitions (`Art. 2 pct. 9 lit. a)`), transit deposit entry (`lit. g)`),
    and nontransfer / call-off stock (`lit. j)`); 5 calendar days otherwise. -/
def eTransportUitValidityDays (op : ETransportOperation) : Nat :=
  match op with
  | .intraEuAcquisition | .intraEuTransitDepositEntry | .nontransferOrCallOffStock =>
      eTransportUitExtendedDays
  | _ => eTransportUitStandardDays

/-- Half-open UIT validity window `[declaredStartDay, declaredStartDay + validityDays)`
    starting on `declaredStartDay` (`OUG 41/2022` Art. 11(2)). -/
def eTransportUitValidityWindow (op : ETransportOperation) (declaredStartDay : Day) : Window :=
  { first := declaredStartDay
    stop := some (declaredStartDay + (eTransportUitValidityDays op : Int)) }

/-- Whether a UIT pre-declaration day falls within the permitted `[-3, 0]` calendar-day window
    before `declaredStartDay` (`OUG 41/2022` Art. 11(1)). -/
def eTransportPreDeclareTimely (declDay declaredStartDay : Day) : Bool :=
  decide (declaredStartDay - (eTransportPreDeclareMaxDays : Int) ≤ declDay &&
          declDay ≤ declaredStartDay)

/-- Post-expiry goods data modification deadline (`OUG 41/2022` Art. 11(5), introduced by `OUG 129/2024`):
    the 25th of the calendar month following transport completion. Returns `none` if `completionMonth ∉ 1..12`. -/
def eTransportPostExpiryEditDeadline (completionYear : Int) (completionMonth : Nat) : Option Day :=
  if 1 ≤ completionMonth && completionMonth ≤ 12 then
    if completionMonth == 12 then
      some (ymd (completionYear + 1) 1 eTransportPostExpiryEditDayOfMonth)
    else
      some (ymd completionYear (completionMonth + 1) eTransportPostExpiryEditDayOfMonth)
  else
    none

/-- Whether a post-expiry modification of goods name/characteristics/quantities/value on `editDay`
    is timely under `Art. 11(5)` (strictly after UIT validity window and `≤ 25th` of following month). -/
def eTransportPostExpiryEditAllowed (op : ETransportOperation) (declaredStartDay editDay : Day)
    (completionYear : Int) (completionMonth : Nat) : Option Bool :=
  match eTransportPostExpiryEditDeadline completionYear completionMonth with
  | none => none
  | some editDeadline =>
      let uitStopExcl := declaredStartDay + (eTransportUitValidityDays op : Int)
      some (decide (uitStopExcl ≤ editDay && editDay ≤ editDeadline))

/-- Offender legal capacity under `OUG 41/2022` Art. 13^1(2)-(4). -/
inductive ETransportOffender where
  | naturalPerson -- PF: 10,000-50,000 lei
  | legalPerson   -- PJ: 20,000-100,000 lei
  | driver        -- Conducator auto: 5,000-10,000 lei
deriving DecidableEq, Repr

/-- Contravention categories under `OUG 41/2022` Art. 13^1(1). -/
inductive ETransportOffense where
  | nonDeclarationArt9                 -- Art. 13^1(1)(a) re Art. 9(2)-(3) (eligible for Art. 13^1(9) accounting exception)
  | expiredUitOrIllegalUnload          -- Art. 13^1(1)(a) re Art. 11(2),(4)
  | wrongDeclaredQuantities            -- Art. 13^1(1)(b)
  | updateOrHandoverOrPostStartEdit    -- Art. 13^1(1)(c): Art. 8(1^1),(1^3),(2), Art. 11(3), Art. 12
  | driverGpsFailureArt8_3             -- Art. 13^1(1)(d) re Art. 8^3 (GPS: suspended through 2025-12-31 by OUG 29/2025)
  | driverNoUitPresentationArt10_1     -- Art. 13^1(1)(d) re Art. 10(1) (NOT suspended by OUG 29/2025)
  | carrierGpsOrHandoverArt8_2         -- Art. 13^1(1)(e): Art. 8^2 (suspended through 2025-03-31 OUG 129/2024 & 2025-12-31 OUG 29/2025)
deriving DecidableEq, Repr

/-- Whether GPS sanctions are legally suspended on `offenseDay` under `OUG 129/2024` Art. II & `OUG 29/2025` Art. unic. -/
def eTransportGpsSanctionSuspended (offense : ETransportOffense) (offenseDay : Day) : Bool :=
  match offense with
  | .driverGpsFailureArt8_3 =>
      decide (eTransportOug29PubDay ≤ offenseDay && offenseDay ≤ eTransportOug29GpsSuspendEndDay)
  | .carrierGpsOrHandoverArt8_2 =>
      decide (eTransportOug129PubDay ≤ offenseDay && offenseDay ≤ eTransportOug129GpsSuspendEndDay) ||
      decide (eTransportOug29PubDay ≤ offenseDay && offenseDay ≤ eTransportOug29GpsSuspendEndDay)
  | _ => false

/-- Progressive 12-month confiscation percentage (`OUG 41/2022` Art. 13^1(5)-(8), `OUG 129/2024` / `Legea 102/2025`):
    `0%` on 1st offense (`prior = 0`), `15%` on 2nd (`prior = 1`), `50%` on 3rd (`prior = 2`),
    `100%` on 4th+ (`prior ≥ 3`) within 12 months. If `> 12 months` elapsed since first sanction,
    `priorWithin12Months` resets to `0` (`Art. 13^1(8)`). -/
def eTransportConfiscationPct (priorWithin12Months : Nat) : Nat :=
  match priorWithin12Months with
  | 0 => 0
  | 1 => 15
  | 2 => 50
  | _ => 100

/-- Base administrative fine range in lei under `OUG 41/2022` Art. 13^1(2)-(4). -/
def eTransportBaseFineRange (offender : ETransportOffender) : FineRangeLei :=
  match offender with
  | .naturalPerson => { minLei := 10000, maxLei := 50000 }
  | .legalPerson => { minLei := 20000, maxLei := 100000 }
  | .driver => { minLei := 5000, maxLei := 10000 }

/-- Explicit input facts for RO e-Transport sanction evaluation (zero default values). -/
structure ETransportSanctionInput where
  offense : ETransportOffense
  offender : ETransportOffender
  offenseDay : Day
  priorSanctionedWithin12Months : Nat
  undeclaredGoodsValueBani : Bani
  postTransportVerification : Bool
  recordedInAccountingAndDocs : Bool
deriving DecidableEq, Repr

/-- Complete RO e-Transport sanction result: suspension flag, administrative fine range, confiscation `%`, and exact `Rat` confiscation in bani. -/
structure ETransportSanctionResult where
  sanctionSuspended : Bool
  fineRangeLei : FineRangeLei
  confiscationPct : Nat
  confiscationBani : Rat
deriving DecidableEq, Repr

/-- Evaluates exact RO e-Transport sanctions under `OUG 41/2022` Art. 13^1 (consolidated with `OUG 129/2024`, `OUG 29/2025`, `Legea 102/2025`). -/
def evaluateETransportSanction (inp : ETransportSanctionInput) : ETransportSanctionResult :=
  if eTransportGpsSanctionSuspended inp.offense inp.offenseDay then
    { sanctionSuspended := true
      fineRangeLei := { minLei := 0, maxLei := 0 }
      confiscationPct := 0
      confiscationBani := 0 }
  else
    let fineRange :=
      match inp.offense with
      | .driverGpsFailureArt8_3 | .driverNoUitPresentationArt10_1 =>
          eTransportBaseFineRange .driver
      | _ =>
          eTransportBaseFineRange inp.offender
    let pct : Nat :=
      match inp.offense with
      | .nonDeclarationArt9 =>
          -- Art. 13^1(9): no confiscation on post-transport check if goods recorded in docs & accounting books
          if inp.postTransportVerification && inp.recordedInAccountingAndDocs then 0
          else eTransportConfiscationPct inp.priorSanctionedWithin12Months
      | .expiredUitOrIllegalUnload | .wrongDeclaredQuantities =>
          eTransportConfiscationPct inp.priorSanctionedWithin12Months
      | _ => 0
    let confBani : Rat :=
      ((inp.undeclaredGoodsValueBani : Rat) * (pct : Rat)) / 100
    { sanctionSuspended := false
      fineRangeLei := fineRange
      confiscationPct := pct
      confiscationBani := confBani }

/-!
## 5. SAF-T D406 (`OPANAF 1783/2021` + `OPANAF 407/2025` + `CPF Art. 59^1` & `Art. 337^1`)
-/

/-- SAF-T D406 rollout categories (`OPANAF 1783/2021` Anexa nr. 5 pct. 1.1 & pct. 5). -/
inductive SaftTaxpayerCategory where
  | largeExisting2021       -- 2022-01-01 (Anexa 5 pct. 1.1 lit. a))
  | largeNew2022            -- 2022-07-01 (Anexa 5 pct. 1.1 lit. b))
  | largeFinancialRegulated -- 2023-01-01 (Anexa 5 pct. 5: banks, IFN, insurers, ASF entities)
  | medium                  -- 2023-01-01 (Anexa 5 pct. 1.1 lit. c))
  | small                   -- 2025-01-01 (Anexa 5 pct. 1.1 lit. d))
  | nonResidentVatOnly      -- 2025-01-01 (Anexa 5 pct. 1.1 lit. e))
deriving DecidableEq, Repr

/-- Entity-type scope under `OPANAF 1783/2021` Anexa nr. 5 pct. 3-4 (as amended by `OPANAF 407/2025` eff. `2025-04-08`). -/
inductive SaftEntityType where
  | obligatedDoubleEntry        -- Pct. 3: SRL, SA, RA, PE, branches, non-resident VAT, double-entry entities
  | pfaIiIfPflAsf               -- Pct. 4(a)-(e): exempt
  | liberalProfessions          -- Pct. 4(f)-(j),(q): exempt (lawyers, notaries, CMI, SPI, URL, CF Art. 7 pct. 34)
  | publicInstitutionOrAuth     -- Pct. 4(k)-(l): exempt
  | classifiedSecurityEntity    -- Pct. 4(m): exempt
  | ngoSingleEntryAccounting    -- Pct. 4(n): exempt unless opting for double-entry accounting
  | temporarilySuspended        -- Pct. 4(o)-(p): exempt during temporary suspension (CPF Art. 101(4^1)/(4^2))
deriving DecidableEq, Repr

/-- VAT fiscal period driving D406 reporting frequency (`OPANAF 1783/2021` Anexa nr. 4 pct. 2-3). -/
inductive SaftVatPeriodicity where
  | monthly
  | quarterly
  | semiannual
  | annual
  | nonVatRegistered
deriving DecidableEq, Repr

/-- D406 periodic reporting frequency (`Anexa nr. 4` pct. 2-3). -/
inductive SaftFrequency where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- Mandatory SAF-T D406 rollout reference date (`OPANAF 1783/2021` Anexa nr. 5 pct. 1.1 & pct. 5). -/
def saftRolloutDate (cat : SaftTaxpayerCategory) : Day :=
  match cat with
  | .largeExisting2021 => ymd 2022 1 1
  | .largeNew2022 => ymd 2022 7 1
  | .largeFinancialRegulated => ymd 2023 1 1
  | .medium => ymd 2023 1 1
  | .small => ymd 2025 1 1
  | .nonResidentVatOnly => ymd 2025 1 1

/-- Whether an entity is subject to mandatory SAF-T D406 filing on `periodStartDay` (`Anexa nr. 5` pct. 1.1, 3, 4, 5). -/
def saftMandatoryOn (entity : SaftEntityType) (cat : SaftTaxpayerCategory)
    (periodStartDay : Day) (ngoOptedDoubleEntry : Bool) : Bool :=
  let entityObligated : Bool :=
    match entity with
    | .obligatedDoubleEntry => true
    | .ngoSingleEntryAccounting => ngoOptedDoubleEntry
    | _ => false
  entityObligated && decide (saftRolloutDate cat ≤ periodStartDay)

/-- Maps VAT fiscal period to D406 filing frequency (`Anexa nr. 4` pct. 2-3:
    monthly VAT -> monthly; quarterly, semiannual, annual VAT, or non-VAT -> quarterly). -/
def saftFrequencyForVat (vat : SaftVatPeriodicity) : SaftFrequency :=
  match vat with
  | .monthly => .monthly
  | .quarterly | .semiannual | .annual | .nonVatRegistered => .quarterly

/-- Helper: last calendar day of the month obtained by adding `addMonths` to `(year, month)`.
    Returns `none` if `month ∉ 1..12`. -/
def endOfMonthPlusMonths (year : Int) (month addMonths : Nat) : Option Day :=
  if 1 ≤ month && month ≤ 12 then
    let zeroIdx := (month - 1) + addMonths
    let targetYear : Int := year + ((zeroIdx / 12 : Nat) : Int)
    let targetMonth : Nat := (zeroIdx % 12) + 1
    some (ymd targetYear targetMonth (daysInMonth targetYear targetMonth))
  else
    none

/-- Regular monthly D406 deadline: last calendar day of the following month (`Anexa nr. 4` pct. 1 & 4). -/
def saftMonthlyDeadline (year : Int) (month : Nat) : Option Day :=
  endOfMonthPlusMonths year month 1

/-- Regular quarterly D406 deadline: last calendar day of the month following the quarter (`Anexa nr. 4` pct. 1 & 4). -/
def saftQuarterlyDeadline (year : Int) (q : Quarter) : Day :=
  match q with
  | .q1 => ymd year 4 30
  | .q2 => ymd year 7 31
  | .q3 => ymd year 10 31
  | .q4 => ymd (year + 1) 1 31

/-- D406 `Active` (assets) section deadline: annual financial statements filing deadline (`Anexa nr. 4` pct. 1 & 7). -/
def saftActiveDeadline (annualFinancialStatementsDeadline : Day) : Day :=
  annualFinancialStatementsDeadline

/-- Minimum statutory calendar days ANAF must grant for on-request `Stocuri` (inventory) D406 (`Anexa nr. 4` pct. 1 & 10). -/
def saftStocuriMinNoticeDays : Nat := 30

/-- Earliest lawful deadline ANAF may set for a `Stocuri` D406 request issued on `requestDay`. -/
def saftStocuriMinDeadline (requestDay : Day) : Day :=
  requestDay + (saftStocuriMinNoticeDays : Int)

/-- Whether an ANAF-specified `Stocuri` deadline respects the `≥ 30` calendar-day statutory floor (`Anexa nr. 4` pct. 10). -/
def saftStocuriDeadlineLawful (requestDay specifiedDeadline : Day) : Bool :=
  decide (saftStocuriMinDeadline requestDay ≤ specifiedDeadline)

/-- CPF `Art. 59^1(3)` validation-error resubmission cure deadline:
    5 working days after the regular D406 filing deadline (range-guarded to 2025-2032). -/
def saftValidationCureDeadlineVerdict (regularDeadline : Day)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  addWorkingDaysVerdict regularDeadline 5 holidays

/-- Statutory grace period in months from the last day of the reporting period (`Anexa nr. 4` pct. 5(1)):
    - Monthly: 6 / 5 / 4 / 3 / 2 months for the 1st..5th reporting periods, 0 thereafter.
    - Quarterly: 3 months for the 1st reporting period, 0 thereafter. -/
def saftGraceMonths (freq : SaftFrequency) (reportIndex : Nat) : Nat :=
  match freq with
  | .monthly =>
      match reportIndex with
      | 1 => 6
      | 2 => 5
      | 3 => 4
      | 4 => 3
      | 5 => 2
      | _ => 0
  | .quarterly =>
      match reportIndex with
      | 1 => 3
      | _ => 0

/-- Exact grace-period deadline for the `reportIndex`-th monthly D406 starting at `(startYear, startMonth)`
    (`Anexa nr. 4` pct. 5(2): counted from the last day of the reporting period).
    For reports `1..5`, returns `endOfMonthPlusMonths` at `startMonth + (reportIndex - 1) + graceMonths`;
    for reports `≥ 6` (no grace), returns the regular following-month deadline. -/
def saftMonthlyEffectiveDeadline (startYear : Int) (startMonth reportIndex : Nat) : Option Day :=
  if 1 ≤ startMonth && startMonth ≤ 12 && 1 ≤ reportIndex then
    let periodZeroIdx := (startMonth - 1) + (reportIndex - 1)
    let periodYear : Int := startYear + ((periodZeroIdx / 12 : Nat) : Int)
    let periodMonth : Nat := (periodZeroIdx % 12) + 1
    let g := saftGraceMonths .monthly reportIndex
    if 0 < g then
      endOfMonthPlusMonths periodYear periodMonth g
    else
      saftMonthlyDeadline periodYear periodMonth
  else
    none

/-- SAF-T contravention categories under `Legea nr. 207/2015` (CPF) Art. 337^1(1). -/
inductive SaftViolation where
  | compliant
  | nonFiling             -- Art. 337^1(1)(a) & (2)(a): 1,000-5,000 lei
  | incorrectOrIncomplete -- Art. 337^1(1)(b) & (2)(b): 500-1,500 lei
deriving DecidableEq, Repr

/-- Explicit input facts for CPF Art. 337^1 SAF-T fine evaluation (zero default values). -/
structure SaftFineInput where
  violation : SaftViolation
  withinGracePeriod : Bool               -- OPANAF 1783/2021 Anexa 4 pct. 5(3)
  correctedBeforeNextDeadline : Bool     -- CPF Art. 337^1(3)(a)
  correctedNonImputableEvent : Bool      -- CPF Art. 337^1(3)(b)
deriving DecidableEq, Repr

/-- Evaluates exact CPF `Art. 337^1` fine range in lei (zero when compliant, within grace, or exempt under Art. 337^1(3)). -/
def evaluateSaftFine (inp : SaftFineInput) : FineRangeLei :=
  if inp.withinGracePeriod || inp.correctedBeforeNextDeadline || inp.correctedNonImputableEvent then
    { minLei := 0, maxLei := 0 }
  else
    match inp.violation with
    | .compliant => { minLei := 0, maxLei := 0 }
    | .nonFiling => { minLei := 1000, maxLei := 5000 }
    | .incorrectOrIncomplete => { minLei := 500, maxLei := 1500 }

/-!
## 6. Universal Statutory Invariants
-/

/-- Agreement of Lane K statutory constants with `BatchC.Provenance`. -/
theorem constants_match_batchC_provenance :
    eFacturaDeadlineCount = eFacturaWorkingDaysDeadline ∧
    eFacturaWorkingDaysEffDay = eFacturaOug89EffDay ∧
    eTransportMinMmtaKg = eTransportMmtaMinKg ∧
    eTransportGrossWeightGtKg = eTransportWeightGtKg ∧
    eTransportValueExclVatGtLei = eTransportValueGtLei := by
  decide +kernel

/-- Universal invariant (`OUG 89/2025`): whenever a 2026+ e-Factura deadline resolves within 2025-2032,
    the 5-working-day deadline is NEVER earlier than the pre-2026 5-calendar-day deadline. -/
theorem eFactura_2026_deadline_ge_5_calendar_days (issueDay res : Day)
    (holidays : List Day := roHolidays2025_2032)
    (h2026 : eFacturaWorkingDaysEffDay ≤ issueDay)
    (hval : eFacturaDeadlineVerdict issueDay holidays = .value res) :
    issueDay + 5 ≤ res := by
  unfold eFacturaDeadlineVerdict at hval
  have hnotlt : ¬(issueDay < eFacturaWorkingDaysEffDay) := by grind
  simp only [hnotlt, ↓reduceIte] at hval
  unfold addWorkingDaysVerdict at hval
  dsimp only at hval
  split at hval
  · cases hval
  · injection hval with hres
    subst hres
    exact addWorkingDays_ge eFacturaDeadlineCount issueDay holidays

/-- Universal guard: any e-Factura issued after `2032-12-31` blocks on missing post-2032 holiday calendar. -/
theorem eFacturaDeadlineVerdict_blocked_after_2032 (issueDay : Day)
    (holidays : List Day := roHolidays2025_2032) (h : holidayTableMaxDay < issueDay) :
    eFacturaDeadlineVerdict issueDay holidays = .blocked (.missing [.historicalText 139 1]) := by
  unfold eFacturaDeadlineVerdict
  have hnotlt : ¬(issueDay < eFacturaWorkingDaysEffDay) := by
    have hcmp : eFacturaWorkingDaysEffDay ≤ holidayTableMaxDay := by decide +kernel
    grind
  simp only [hnotlt, ↓reduceIte]
  exact addWorkingDaysVerdict_blocked_after_2032 issueDay eFacturaDeadlineCount holidays h

/-- Universal invariant (`OUG 120/2021` Art. 6): classified contracts are ALWAYS exempt from RO e-Factura. -/
theorem eFactura_classified_always_exempt (inp : EFacturaScopeInput)
    (h : inp.exemption = .classifiedContract) :
    evaluateEFacturaScope inp = .exempt := by
  unfold evaluateEFacturaScope
  rw [h]

/-- Universal invariant (`OUG 120/2021` Art. 10^3): operations out of VAT scope are ALWAYS exempt. -/
theorem eFactura_outOfVatScope_always_exempt (inp : EFacturaScopeInput)
    (h : inp.exemption = .outOfVatScope) :
    evaluateEFacturaScope inp = .exempt := by
  unfold evaluateEFacturaScope
  rw [h]

/-- Universal invariant (`OUG 120/2021` Arts. 10(1),(1^1), 10^1(2)): simplified fiscal receipts are ALWAYS exempt. -/
theorem eFactura_simplifiedReceipt_always_exempt (inp : EFacturaScopeInput)
    (h : inp.exemption = .simplifiedFiscalReceipt) :
    evaluateEFacturaScope inp = .exempt := by
  unfold evaluateEFacturaScope
  rw [h]

/-- Universal invariant (`Legea 88/2026` Art. 10^7): from `2026-06-01`, non-opted-in special-regime farmers
    (and RO-established supplies to them) are permanently exempt from RO e-Factura. -/
theorem eFactura_farmer_exempt_from_legea88 (inp : EFacturaScopeInput)
    (hest : inp.supplierEstablishedInRo = true)
    (hf : inp.exemption = .specialRegimeFarmer)
    (hopt : inp.exemptPartyOptedIn = false)
    (hday : eFacturaLegea88EffDay ≤ inp.issueDay) :
    evaluateEFacturaScope inp = .exempt := by
  unfold evaluateEFacturaScope
  rw [hf, hest, hopt]
  by_cases hpos : inp.placeOfSupplyInRo
  · simp [hpos, hday]
  · simp [hpos]

/-- Universal invariant (`OG 6/2026` Art. IX + `Legea 88/2026` Art. 10^10): from `2026-01-01`,
    RO-established suppliers identified fiscally by CNP are exempt unless opted in. -/
theorem eFactura_cnp_exempt_from_2026 (inp : EFacturaScopeInput)
    (hest : inp.supplierEstablishedInRo = true)
    (hcnp : inp.exemption = .cnpIdentifiedSupplier)
    (hopt : inp.exemptPartyOptedIn = false)
    (hday : eFacturaWorkingDaysEffDay ≤ inp.issueDay) :
    evaluateEFacturaScope inp = .exempt := by
  unfold evaluateEFacturaScope
  rw [hcnp, hest, hopt]
  by_cases hpos : inp.placeOfSupplyInRo
  · simp [hpos, hday]
  · simp [hpos]

/-- Universal invariant (`OPANAF 1783/2021` Anexa 5 pct. 4): exempt entity categories (PFA/II/IF/PFL/ASF,
    liberal professions, public institutions, classified entities, temporarily suspended) are never mandated for D406. -/
theorem saft_exempt_entities_never_mandatory (entity : SaftEntityType) (cat : SaftTaxpayerCategory)
    (d : Day) (opt : Bool)
    (hne1 : entity ≠ .obligatedDoubleEntry)
    (hne2 : entity ≠ .ngoSingleEntryAccounting) :
    saftMandatoryOn entity cat d opt = false := by
  unfold saftMandatoryOn
  cases entity <;> simp_all

/-- Universal invariant (`OUG 120/2021` Art. 13^2(3)): fine ranges are well-ordered and monotone by taxpayer size. -/
theorem eFactura_lateFine_tier_ordering :
    (eFacturaLateFineRange .naturalPerson).minLei = (eFacturaLateFineRange .otherPJ).minLei ∧
    (eFacturaLateFineRange .naturalPerson).maxLei = (eFacturaLateFineRange .otherPJ).maxLei ∧
    (eFacturaLateFineRange .otherPJ).maxLei ≤ (eFacturaLateFineRange .medium).minLei ∧
    (eFacturaLateFineRange .medium).maxLei ≤ (eFacturaLateFineRange .large).minLei ∧
    ∀ sz : TaxpayerSize, (eFacturaLateFineRange sz).minLei ≤ (eFacturaLateFineRange sz).maxLei := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro sz
  cases sz <;> decide +kernel

/-- Universal invariant (`OUG 120/2021` Art. 13^2(1)(d)): B2C monthly fines are zero before `2025-07-01`. -/
theorem eFactura_b2c_sanctions_zero_before_july2025 (inp : EFacturaSanctionInput)
    (hoff : inp.offense = .b2cNonOrLateTransmissionMonthly)
    (hday : inp.offenseDay < eFacturaB2CSanctionsEffDay) :
    evaluateEFacturaSanction inp =
      { fixedFineRangeLei := { minLei := 0, maxLei := 0 }, proportionalFineBani := 0 } := by
  unfold evaluateEFacturaSanction
  simp [hoff, hday]

/-- Universal invariant (`OUG 120/2021` Art. 13^2(3^1)): enforcement-organ B2B fine scales linearly per invoice. -/
theorem eFactura_enforcement_b2b_linear (sz : TaxpayerSize) (d : Day) (val : Bani) (k : Nat) :
    (evaluateEFacturaSanction
      { offense := .enforcementOrganB2BNonCompliance
        taxpayerSize := sz
        offenseDay := d
        invoiceTotalBani := val
        nonCompliantInvoiceCount := k }).fixedFineRangeLei =
    { minLei := k * 5000, maxLei := k * 10000 } := by
  rfl

/-- Universal invariant (`OPANAF 1337/2024` Art. 1(4)): vehicles with MMTA `< 2,500 kg` NEVER trigger RO e-Transport. -/
theorem eTransport_mmta_below_2500_never_triggers (mmta w : Nat) (v : Int)
    (h : mmta < eTransportMinMmtaKg) :
    eTransportMeetsThreshold mmta w v = false := by
  unfold eTransportMeetsThreshold
  have hnot : ¬(eTransportMinMmtaKg ≤ mmta) := by omega
  simp [hnot]

/-- Universal invariant (`OPANAF 1337/2024` Art. 1(4)): strict `>` semantics — at or below BOTH `500 kg` AND `10,000.00 lei` NEVER triggers! -/
theorem eTransport_at_or_below_both_never_triggers (mmta w : Nat) (v : Int)
    (hw : w ≤ eTransportGrossWeightGtKg) (hv : v ≤ eTransportValueExclVatGtBani) :
    eTransportMeetsThreshold mmta w v = false := by
  unfold eTransportMeetsThreshold
  have hnw : ¬(eTransportGrossWeightGtKg < w) := by omega
  have hnv : ¬(eTransportValueExclVatGtBani < v) := by omega
  simp [hnw, hnv]

/-- Universal invariant (`OPANAF 1337/2024` Art. 1(4)): `MMTA ≥ 2,500 kg` and `weight > 500 kg` ALWAYS triggers regardless of value. -/
theorem eTransport_above_weight_triggers (mmta w : Nat) (v : Int)
    (hm : eTransportMinMmtaKg ≤ mmta) (hw : eTransportGrossWeightGtKg < w) :
    eTransportMeetsThreshold mmta w v = true := by
  unfold eTransportMeetsThreshold
  simp [hm, hw]

/-- Universal invariant (`OPANAF 1337/2024` Art. 1(4)): `MMTA ≥ 2,500 kg` and `value > 10,000.00 lei` ALWAYS triggers regardless of weight. -/
theorem eTransport_above_value_triggers (mmta w : Nat) (v : Int)
    (hm : eTransportMinMmtaKg ≤ mmta) (hv : eTransportValueExclVatGtBani < v) :
    eTransportMeetsThreshold mmta w v = true := by
  unfold eTransportMeetsThreshold
  simp [hm, hv]

/-- Universal monotonicity of the RO e-Transport threshold predicate. -/
theorem eTransport_threshold_monotone (m1 m2 w1 w2 : Nat) (v1 v2 : Int)
    (hm : m1 ≤ m2) (hw : w1 ≤ w2) (hv : v1 ≤ v2)
    (ht : eTransportMeetsThreshold m1 w1 v1 = true) :
    eTransportMeetsThreshold m2 w2 v2 = true := by
  unfold eTransportMeetsThreshold at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  rcases ht with ⟨hm1, hw1 | hv1⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

/-- Universal invariant (`OUG 41/2022` Art. 16 & Procedura Arts. 13-14): any statutory exemption disables UIT requirement. -/
theorem eTransport_exempt_never_requires_uit (s : ETransportShipment) (h : s.exemption ≠ .none) :
    eTransportRequiresUit s = false := by
  unfold eTransportRequiresUit
  have hne : (s.exemption == .none) = false := by
    cases hx : s.exemption <;> simp_all
  simp [hne]

/-- Universal invariant (`OUG 41/2022` Art. 1(2)): domestic transport of non-high-risk goods never requires UIT. -/
theorem eTransport_domestic_non_high_risk_never_requires_uit (s : ETransportShipment)
    (h : s.operation = .domesticNonHighRisk) :
    eTransportRequiresUit s = false := by
  unfold eTransportRequiresUit
  simp [h, ETransportOperation.isMonitored]

/-- Universal invariant (`OUG 41/2022` Art. 11(2)): UIT validity is always exactly 5 or 15 calendar days. -/
theorem eTransport_uit_validity_5_or_15 (op : ETransportOperation) :
    eTransportUitValidityDays op = 5 ∨ eTransportUitValidityDays op = 15 := by
  cases op <;> simp [eTransportUitValidityDays, eTransportUitStandardDays, eTransportUitExtendedDays]

/-- Universal invariant (`OUG 41/2022` Art. 13^1(5)-(8)): progressive 12-month confiscation is monotone and bounded by 100%. -/
theorem eTransport_confiscation_monotone (p1 p2 : Nat) (h : p1 ≤ p2) :
    eTransportConfiscationPct p1 ≤ eTransportConfiscationPct p2 ∧
    eTransportConfiscationPct p2 ≤ 100 := by
  match p1, p2 with
  | 0, 0 => simp [eTransportConfiscationPct]
  | 0, 1 => simp [eTransportConfiscationPct]
  | 0, 2 => simp [eTransportConfiscationPct]
  | 0, _ + 3 => simp [eTransportConfiscationPct]
  | 1, 0 => omega
  | 1, 1 => simp [eTransportConfiscationPct]
  | 1, 2 => simp [eTransportConfiscationPct]
  | 1, _ + 3 => simp [eTransportConfiscationPct]
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => simp [eTransportConfiscationPct]
  | 2, _ + 3 => simp [eTransportConfiscationPct]
  | _ + 3, 0 => omega
  | _ + 3, 1 => omega
  | _ + 3, 2 => omega
  | _ + 3, _ + 3 => simp [eTransportConfiscationPct]

/-- Universal invariant (`OUG 41/2022` Art. 13^1(9)): post-transport accounting records eliminate confiscation
    for Art. 9 non-declaration regardless of prior offense count, while preserving the administrative fine. -/
theorem eTransport_accounting_exception_zeros_confiscation (inp : ETransportSanctionInput)
    (hoff : inp.offense = .nonDeclarationArt9)
    (hpost : inp.postTransportVerification = true)
    (hacc : inp.recordedInAccountingAndDocs = true) :
    (evaluateETransportSanction inp).confiscationPct = 0 ∧
    (evaluateETransportSanction inp).confiscationBani = 0 ∧
    (evaluateETransportSanction inp).fineRangeLei = eTransportBaseFineRange inp.offender := by
  unfold evaluateETransportSanction
  simp [hoff, hpost, hacc, eTransportGpsSanctionSuspended]
  decide +kernel

/-- Universal invariant (`OUG 29/2025`): from `2026-01-01` onward, NO RO e-Transport GPS sanction is suspended. -/
theorem eTransport_gps_sanctions_active_2026 (offense : ETransportOffense) (d : Day)
    (h : eTransportGpsSanctionsActiveDay ≤ d) :
    eTransportGpsSanctionSuspended offense d = false := by
  unfold eTransportGpsSanctionSuspended
  have h1 : eTransportOug129GpsSuspendEndDay < eTransportGpsSanctionsActiveDay := by decide +kernel
  have h2 : eTransportOug29GpsSuspendEndDay < eTransportGpsSanctionsActiveDay := by decide +kernel
  cases offense <;> simp <;> grind

/-- Universal invariant (`OUG 29/2025`): roadside UIT presentation (`Art. 10(1)`) was NEVER suspended. -/
theorem eTransport_driver_uit_presentation_never_suspended (d : Day) :
    eTransportGpsSanctionSuspended .driverNoUitPresentationArt10_1 d = false := by
  rfl

/-- Universal invariant (`OUG 41/2022` Art. 13^1(2)-(3)): PJ fine bounds are exactly double PF fine bounds. -/
theorem eTransport_pj_double_pf :
    (eTransportBaseFineRange .legalPerson).minLei = 2 * (eTransportBaseFineRange .naturalPerson).minLei ∧
    (eTransportBaseFineRange .legalPerson).maxLei = 2 * (eTransportBaseFineRange .naturalPerson).maxLei := by
  decide +kernel

/-- Universal invariant (`OPANAF 1783/2021` Anexa 5): SAF-T rollout schedule is chronologically ordered. -/
theorem saft_rollout_chronological :
    saftRolloutDate .largeExisting2021 < saftRolloutDate .largeNew2022 ∧
    saftRolloutDate .largeNew2022 < saftRolloutDate .medium ∧
    saftRolloutDate .largeFinancialRegulated = saftRolloutDate .medium ∧
    saftRolloutDate .medium < saftRolloutDate .small ∧
    saftRolloutDate .small = saftRolloutDate .nonResidentVatOnly := by
  decide +kernel

/-- Universal invariant (`OPANAF 1783/2021` Anexa 4 pct. 2-3): only monthly VAT filers file D406 monthly. -/
theorem saft_monthly_iff_monthly_vat (v : SaftVatPeriodicity) :
    saftFrequencyForVat v = .monthly ↔ v = .monthly := by
  cases v <;> simp [saftFrequencyForVat]

/-- Universal invariant (`OPANAF 1783/2021` Anexa 4 pct. 5): all 5 initial monthly SAF-T reports (`1..5`)
    share the EXACT SAME grace-period deadline (`startMonth + 6` end of month) for any valid `(startYear, startMonth)`. -/
theorem saft_monthly_grace_all_five_align (startYear : Int) (startMonth : Nat)
    (hm1 : 1 ≤ startMonth) (hm2 : startMonth ≤ 12) :
    saftMonthlyEffectiveDeadline startYear startMonth 1 = endOfMonthPlusMonths startYear startMonth 6 ∧
    saftMonthlyEffectiveDeadline startYear startMonth 2 = endOfMonthPlusMonths startYear startMonth 6 ∧
    saftMonthlyEffectiveDeadline startYear startMonth 3 = endOfMonthPlusMonths startYear startMonth 6 ∧
    saftMonthlyEffectiveDeadline startYear startMonth 4 = endOfMonthPlusMonths startYear startMonth 6 ∧
    saftMonthlyEffectiveDeadline startYear startMonth 5 = endOfMonthPlusMonths startYear startMonth 6 := by
  have helper : ∀ (off g : Nat), off + g = 6 →
      endOfMonthPlusMonths (startYear + (((startMonth - 1 + off) / 12 : Nat) : Int))
        ((startMonth - 1 + off) % 12 + 1) g =
      endOfMonthPlusMonths startYear startMonth 6 := by
    intro off g hsum
    unfold endOfMonthPlusMonths
    have hrem_lo : 1 ≤ (startMonth - 1 + off) % 12 + 1 := by omega
    have hrem_hi : (startMonth - 1 + off) % 12 + 1 ≤ 12 := by omega
    simp only [hm1, hm2, hrem_lo, hrem_hi, decide_true, Bool.and_self, ↓reduceIte]
    have hsub : (startMonth - 1 + off) % 12 + 1 - 1 = (startMonth - 1 + off) % 12 := by omega
    rw [hsub]
    have hmod : ((startMonth - 1 + off) % 12 + g) % 12 = (startMonth - 1 + 6) % 12 := by
      omega
    have hdiv : ((startMonth - 1 + off) / 12 : Nat) + (((startMonth - 1 + off) % 12 + g) / 12 : Nat) =
        ((startMonth - 1 + 6) / 12 : Nat) := by
      omega
    have hy : startYear + (((startMonth - 1 + off) / 12 : Nat) : Int) +
        ((((startMonth - 1 + off) % 12 + g) / 12 : Nat) : Int) =
        startYear + (((startMonth - 1 + 6) / 12 : Nat) : Int) := by
      omega
    rw [hy, hmod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold saftMonthlyEffectiveDeadline
    simp only [hm1, hm2, decide_true, Bool.and_self, saftGraceMonths, Nat.sub_self, Nat.add_zero]
    exact helper 0 6 rfl
  · unfold saftMonthlyEffectiveDeadline
    simp only [hm1, hm2, decide_true, Bool.and_self, saftGraceMonths]
    exact helper 1 5 rfl
  · unfold saftMonthlyEffectiveDeadline
    simp only [hm1, hm2, decide_true, Bool.and_self, saftGraceMonths]
    exact helper 2 4 rfl
  · unfold saftMonthlyEffectiveDeadline
    simp only [hm1, hm2, decide_true, Bool.and_self, saftGraceMonths]
    exact helper 3 3 rfl
  · unfold saftMonthlyEffectiveDeadline
    simp only [hm1, hm2, decide_true, Bool.and_self, saftGraceMonths]
    exact helper 4 2 rfl

/-- Universal invariant (`OPANAF 1783/2021` Anexa 4 pct. 5(3)): within grace period, CPF Art. 337^1 fine is always zero. -/
theorem saft_grace_zeros_fine (inp : SaftFineInput) (hg : inp.withinGracePeriod = true) :
    evaluateSaftFine inp = { minLei := 0, maxLei := 0 } := by
  unfold evaluateSaftFine
  simp [hg]

/-- Universal invariant (`CPF` Art. 337^1(3)): timely correction or non-imputable event zeros the SAF-T fine. -/
theorem saft_art337_1_3_exemptions_zero_fine (inp : SaftFineInput)
    (h : inp.correctedBeforeNextDeadline = true ∨ inp.correctedNonImputableEvent = true) :
    evaluateSaftFine inp = { minLei := 0, maxLei := 0 } := by
  unfold evaluateSaftFine
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Universal invariant (`OPANAF 1783/2021` Anexa 4 pct. 10): `Stocuri` deadlines strictly under 30 days are unlawful. -/
theorem saft_stocuri_under_30_unlawful (reqDay dl : Day) (h : dl < reqDay + 30) :
    saftStocuriDeadlineLawful reqDay dl = false := by
  unfold saftStocuriDeadlineLawful saftStocuriMinDeadline saftStocuriMinNoticeDays
  have hnot : ¬(reqDay + 30 ≤ dl) := by grind
  simp [hnot]

/-!
## 7. Concrete Kernel-Verified Regression Tests (`decide +kernel`)
-/

/-- RO e-Factura deadline transition (`OUG 89/2025`):
    - `2025-12-31` (pre-2026) -> 5 calendar days = `2026-01-05`
    - `2026-01-01` (2026+) -> 5 working days skipping Jan 1-2, Sat-Sun, Jan 6-7 (Boboteaza/Sf. Ioan), Sat-Sun = `2026-01-13`
    - `2026-04-06` (Orthodox Easter week: skips Vinerea Mare `04-10`, Sat-Sun, Easter Mon `04-13`) -> `2026-04-15`
    - `2026-03-02` (regular Monday, no holidays) -> `2026-03-09`
    - `2032-12-28` (spills into 2033) & `2033-01-05` -> `.blocked (.missing [.historicalText 139 1])`. -/
theorem test_efactura_deadlines_2025_2026_and_guards :
    eFacturaDeadlineVerdict (ymd 2025 12 31) = .value (ymd 2026 1 5) ∧
    eFacturaDeadlineVerdict (ymd 2026 1 1) = .value (ymd 2026 1 13) ∧
    eFacturaDeadlineVerdict (ymd 2026 4 6) = .value (ymd 2026 4 15) ∧
    eFacturaDeadlineVerdict (ymd 2026 3 2) = .value (ymd 2026 3 9) ∧
    eFacturaCappedDeadlineVerdict (ymd 2026 3 20) (ymd 2026 3 15) = .value (ymd 2026 3 20) ∧
    eFacturaDeadlineVerdict (ymd 2032 12 28) = .blocked (.missing [.historicalText 139 1]) ∧
    eFacturaDeadlineVerdict (ymd 2033 1 5) = .blocked (.missing [.historicalText 139 1]) ∧
    addWorkingDaysVerdict (ymd 2024 12 31) 5 = .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

/-- RO e-Factura scope tests: B2B domestic, Art. 10(1^1) non-established VAT RO (2025 vs 2026),
    B2C (2024 optional vs 2025 mandatory), `Legea 88/2026` special-regime farmer (before vs from `2026-06-01`),
    transitional NGO (before vs from `2025-07-01`), diplomatic, simplified receipt, and enforcement organ (`Art. 10^2`). -/
theorem test_efactura_scope_2025_2026 :
    evaluateEFacturaScope
      { issueDay := ymd 2026 2 10, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bNonEstVatRo, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .mandatoryBySupplier ∧
    evaluateEFacturaScope
      { issueDay := ymd 2025 12 31, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bNonEstVatRo, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .optional ∧
    evaluateEFacturaScope
      { issueDay := ymd 2024 12 31, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2c, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .optional ∧
    evaluateEFacturaScope
      { issueDay := ymd 2025 1 1, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2c, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .mandatoryBySupplier ∧
    evaluateEFacturaScope
      { issueDay := ymd 2026 6 1, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .specialRegimeFarmer, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .exempt ∧
    evaluateEFacturaScope
      { issueDay := ymd 2025 6 30, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .transitionalNgoNonVat, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := true, issuedByEnforcementOrgan := false } = .exempt ∧
    evaluateEFacturaScope
      { issueDay := ymd 2025 7 1, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .transitionalNgoNonVat, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := true, issuedByEnforcementOrgan := false } = .mandatoryBySupplier ∧
    evaluateEFacturaScope
      { issueDay := ymd 2026 3 15, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := true } = .mandatoryByEnforcementOrgan := by
  decide +kernel

/-- RO e-Factura sanction tests (`Art. 13^2`): exact 15% without truncation, tiered late fines, and enforcement organs. -/
theorem test_efactura_sanctions :
    eFacturaArt13_2_2FineBani 100000 = (15000 : Rat) ∧
    eFacturaArt13_2_2FineBani 1 = (3 : Rat) / 20 ∧
    (evaluateEFacturaSanction
      { offense := .b2bLateTransmissionMonthly, taxpayerSize := .large,
        offenseDay := ymd 2026 2 1, invoiceTotalBani := 0, nonCompliantInvoiceCount := 7 }).fixedFineRangeLei =
      { minLei := 5000, maxLei := 10000 } ∧
    (evaluateEFacturaSanction
      { offense := .b2cNonOrLateTransmissionMonthly, taxpayerSize := .medium,
        offenseDay := ymd 2025 6 30, invoiceTotalBani := 0, nonCompliantInvoiceCount := 3 }).fixedFineRangeLei =
      { minLei := 0, maxLei := 0 } ∧
    (evaluateEFacturaSanction
      { offense := .b2cNonOrLateTransmissionMonthly, taxpayerSize := .medium,
        offenseDay := ymd 2025 7 1, invoiceTotalBani := 0, nonCompliantInvoiceCount := 3 }).fixedFineRangeLei =
      { minLei := 2500, maxLei := 5000 } ∧
    (evaluateEFacturaSanction
      { offense := .enforcementOrganB2BNonCompliance, taxpayerSize := .otherPJ,
        offenseDay := ymd 2026 3 1, invoiceTotalBani := 0, nonCompliantInvoiceCount := 3 }).fixedFineRangeLei =
      { minLei := 15000, maxLei := 30000 } := by
  decide +kernel

/-- RO e-Transport strict boundary tests (`OPANAF 1337/2024` Art. 1(4)):
    - `2499 kg` MMTA -> false; `2500 kg` MMTA + `500 kg` + `10,000.00 lei` -> false (strict `>`!)
    - `2500 kg` MMTA + `501 kg` + `0 lei` -> true; `2500 kg` MMTA + `100 kg` + `10,000.01 lei` (`1,000,001 bani`) -> true. -/
theorem test_etransport_strict_thresholds :
    eTransportMeetsThreshold 2499 1000 5000000 = false ∧
    eTransportMeetsThreshold 2500 500 1000000 = false ∧
    eTransportMeetsThreshold 2500 501 0 = true ∧
    eTransportMeetsThreshold 2500 100 1000001 = true := by
  decide +kernel

/-- RO e-Transport UIT timing & `OUG 129/2024` Art. 11(5) post-expiry edit tests. -/
theorem test_etransport_uit_timing :
    eTransportPreDeclareTimely (ymd 2026 5 7) (ymd 2026 5 10) = true ∧
    eTransportPreDeclareTimely (ymd 2026 5 6) (ymd 2026 5 10) = false ∧
    eTransportUitValidityDays .domesticHighRiskBetweenOps = 5 ∧
    eTransportUitValidityDays .intraEuAcquisition = 15 ∧
    eTransportUitValidityDays .intraEuTransitDepositEntry = 15 ∧
    eTransportUitValidityDays .nontransferOrCallOffStock = 15 ∧
    eTransportPostExpiryEditDeadline 2026 12 = some (ymd 2027 1 25) ∧
    eTransportPostExpiryEditDeadline 2026 5 = some (ymd 2026 6 25) ∧
    eTransportPostExpiryEditAllowed .domesticHighRiskBetweenOps (ymd 2026 5 10) (ymd 2026 5 14) 2026 5 = some false ∧
    eTransportPostExpiryEditAllowed .domesticHighRiskBetweenOps (ymd 2026 5 10) (ymd 2026 5 15) 2026 5 = some true ∧
    eTransportPostExpiryEditAllowed .domesticHighRiskBetweenOps (ymd 2026 5 10) (ymd 2026 6 25) 2026 5 = some true ∧
    eTransportPostExpiryEditAllowed .domesticHighRiskBetweenOps (ymd 2026 5 10) (ymd 2026 6 26) 2026 5 = some false := by
  decide +kernel

/-- RO e-Transport sanctions, progressive 12-month confiscation (`0% / 15% / 50% / 100%`),
    accounting exemption (`Art. 13^1(9)`), and GPS suspension (`2025-12-31` suspended -> `2026-01-01` active). -/
theorem test_etransport_sanctions_and_gps :
    (evaluateETransportSanction
      { offense := .nonDeclarationArt9, offender := .legalPerson, offenseDay := ymd 2026 2 1,
        priorSanctionedWithin12Months := 0, undeclaredGoodsValueBani := 2000000,
        postTransportVerification := false, recordedInAccountingAndDocs := false }) =
      { sanctionSuspended := false, fineRangeLei := { minLei := 20000, maxLei := 100000 },
        confiscationPct := 0, confiscationBani := 0 } ∧
    (evaluateETransportSanction
      { offense := .nonDeclarationArt9, offender := .legalPerson, offenseDay := ymd 2026 2 1,
        priorSanctionedWithin12Months := 1, undeclaredGoodsValueBani := 2000000,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).confiscationBani =
      (300000 : Rat) ∧
    (evaluateETransportSanction
      { offense := .nonDeclarationArt9, offender := .naturalPerson, offenseDay := ymd 2026 2 1,
        priorSanctionedWithin12Months := 2, undeclaredGoodsValueBani := 2000000,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).confiscationBani =
      (1000000 : Rat) ∧
    (evaluateETransportSanction
      { offense := .nonDeclarationArt9, offender := .legalPerson, offenseDay := ymd 2026 2 1,
        priorSanctionedWithin12Months := 3, undeclaredGoodsValueBani := 2000000,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).confiscationBani =
      (2000000 : Rat) ∧
    (evaluateETransportSanction
      { offense := .nonDeclarationArt9, offender := .legalPerson, offenseDay := ymd 2026 2 1,
        priorSanctionedWithin12Months := 3, undeclaredGoodsValueBani := 2000000,
        postTransportVerification := true, recordedInAccountingAndDocs := true }).confiscationBani =
      (0 : Rat) ∧
    (evaluateETransportSanction
      { offense := .driverGpsFailureArt8_3, offender := .driver, offenseDay := ymd 2025 12 31,
        priorSanctionedWithin12Months := 0, undeclaredGoodsValueBani := 0,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).sanctionSuspended = true ∧
    (evaluateETransportSanction
      { offense := .driverGpsFailureArt8_3, offender := .driver, offenseDay := ymd 2026 1 1,
        priorSanctionedWithin12Months := 0, undeclaredGoodsValueBani := 0,
        postTransportVerification := false, recordedInAccountingAndDocs := false }) =
      { sanctionSuspended := false, fineRangeLei := { minLei := 5000, maxLei := 10000 },
        confiscationPct := 0, confiscationBani := 0 } ∧
    (evaluateETransportSanction
      { offense := .carrierGpsOrHandoverArt8_2, offender := .legalPerson, offenseDay := ymd 2025 12 31,
        priorSanctionedWithin12Months := 0, undeclaredGoodsValueBani := 0,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).sanctionSuspended = true ∧
    (evaluateETransportSanction
      { offense := .carrierGpsOrHandoverArt8_2, offender := .legalPerson, offenseDay := ymd 2026 1 1,
        priorSanctionedWithin12Months := 0, undeclaredGoodsValueBani := 0,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).sanctionSuspended = false := by
  decide +kernel

/-- SAF-T D406 rollout, deadlines (including leap-year Feb 2028), grace alignment (`2025-07-31` for Jan-May 2025),
    `Stocuri` 30-day minimum, `CPF Art. 59^1(3)` 5-working-day cure window, and `CPF Art. 337^1` fines. -/
theorem test_saft_d406_schedule_deadlines_and_fines :
    saftMandatoryOn .obligatedDoubleEntry .small (ymd 2024 12 31) false = false ∧
    saftMandatoryOn .obligatedDoubleEntry .small (ymd 2025 1 1) false = true ∧
    saftMandatoryOn .obligatedDoubleEntry .nonResidentVatOnly (ymd 2025 1 1) false = true ∧
    saftMandatoryOn .liberalProfessions .small (ymd 2026 1 1) false = false ∧
    saftMandatoryOn .ngoSingleEntryAccounting .small (ymd 2026 1 1) false = false ∧
    saftMandatoryOn .ngoSingleEntryAccounting .small (ymd 2026 1 1) true = true ∧
    saftMonthlyDeadline 2026 1 = some (ymd 2026 2 28) ∧
    saftMonthlyDeadline 2028 1 = some (ymd 2028 2 29) ∧
    saftMonthlyDeadline 2025 12 = some (ymd 2026 1 31) ∧
    saftQuarterlyDeadline 2026 .q1 = ymd 2026 4 30 ∧
    saftQuarterlyDeadline 2026 .q4 = ymd 2027 1 31 ∧
    saftMonthlyEffectiveDeadline 2025 1 1 = some (ymd 2025 7 31) ∧
    saftMonthlyEffectiveDeadline 2025 1 5 = some (ymd 2025 7 31) ∧
    saftMonthlyEffectiveDeadline 2025 1 6 = some (ymd 2025 7 31) ∧
    saftGraceMonths .quarterly 1 = 3 ∧
    saftGraceMonths .quarterly 2 = 0 ∧
    saftStocuriDeadlineLawful (ymd 2026 3 1) (ymd 2026 3 30) = false ∧
    saftStocuriDeadlineLawful (ymd 2026 3 1) (ymd 2026 3 31) = true ∧
    saftValidationCureDeadlineVerdict (ymd 2026 4 30) = .value (ymd 2026 5 8) ∧
    evaluateSaftFine
      { violation := .nonFiling, withinGracePeriod := false,
        correctedBeforeNextDeadline := false, correctedNonImputableEvent := false } =
      { minLei := 1000, maxLei := 5000 } ∧
    evaluateSaftFine
      { violation := .incorrectOrIncomplete, withinGracePeriod := false,
        correctedBeforeNextDeadline := false, correctedNonImputableEvent := false } =
      { minLei := 500, maxLei := 1500 } ∧
    evaluateSaftFine
      { violation := .nonFiling, withinGracePeriod := true,
        correctedBeforeNextDeadline := false, correctedNonImputableEvent := false } =
      { minLei := 0, maxLei := 0 } := by
  decide +kernel

end RoFiscal.L2.Compliance2026_SpecA
