-- ABOUTME: Authoritative Gold formalization for Lane K: RO e-Factura (OUG 120/2021 + OUG 138/2024 + OUG 89/2025 + OG 6/2026 + Legea 88/2026), RO e-Transport (OUG 41/2022 + OUG 129/2024 + OUG 29/2025 + Legea 102/2025 + OPANAF/OAVR 1337/1268/2024), and SAF-T D406 (OPANAF 1783/2021 + OPANAF 407/2025 + CPF Arts. 59^1 & 337^1).
-- ABOUTME: Core Lean 4.36.0 zero-default engine resolving all 14 adjudicated SpecA/SpecB divergences with 45 pinned article SHA-256 digests, CpfBridge 2025-2032 working-day calendar, exact Rat penalties, universal theorems, and kernel-checked regressions.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.BatchCProvenance
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.OtherActs.Compliance

open RoFiscal.Core
open RoFiscal.Corpus.BatchCProvenance
open RoFiscal.Procedure.CpfBridge

set_option autoImplicit false

/-!
## 1. Provenance Pins (`Corpus.BatchCProvenance` + 45 Verbatim Consolidated Article/Annex SHA-256 Digests)

Grounds every statutory rule in the consolidated primary acts pinned in `RoFiscal.Corpus.BatchCProvenance`
(`data/processed/batch_c_laws.json`) plus `OG nr. 6/2026` Art. IX (`data/raw/batch_c/og_6_2026_306803.html`).
Zero struct field defaults appear anywhere in this module.
-/

/-- Exact per-article or per-annex SHA-256 citation record from `data/processed/batch_c_laws.json`. -/
structure ComplianceArticleCite where
  actId : String
  articleLabel : String
  domId : String
  textSha256 : Nat
deriving DecidableEq, Repr

/-- Inclusive administrative fine range `[minLei, maxLei]` in whole RON (lei). -/
structure FineRangeLei where
  minLei : Nat
  maxLei : Nat
deriving DecidableEq, Repr

/-- Exact, unrounded percentage in minor units (`bani : Nat`) as a `Rat`. -/
def percentageExactBani (pct baseBani : Nat) : Rat :=
  ((baseBani : Rat) * (pct : Rat)) / 100

/-- Validated civil month `(year, 1..12)` with proof of range validity. -/
structure CivilMonth where
  year : Int
  number : Nat
  valid : 1 ≤ number ∧ number ≤ 12
deriving DecidableEq, Repr

/-- Advances a `CivilMonth` by `n` calendar months across year boundaries. -/
def CivilMonth.plus (m : CivilMonth) (n : Nat) : CivilMonth :=
  let index := m.number - 1 + n
  ⟨m.year + ((index / 12 : Nat) : Int), index % 12 + 1, by omega⟩

/-- Last calendar day of a `CivilMonth` (leap-year aware via `RoFiscal.Core.daysInMonth`). -/
def CivilMonth.lastDay (m : CivilMonth) : Day :=
  ymd m.year m.number (daysInMonth m.year m.number)

/-- Validated civil calendar date `(month, 1..daysInMonth)`. -/
structure CivilDate where
  month : CivilMonth
  day : Nat
  valid : 1 ≤ day ∧ day ≤ daysInMonth month.year month.number
deriving DecidableEq, Repr

private theorem CivilDate.coreDate_isValid (d : CivilDate) :
    Core.Date.isValid { year := d.month.year, month := d.month.number, day := d.day } = true := by
  rw [Core.Date.isValid_iff]
  exact ⟨d.month.valid.1, d.month.valid.2, d.valid.1, d.valid.2⟩

/-- Converts a `CivilDate` to a `RoFiscal.Core.Day`. -/
def CivilDate.toDay (d : CivilDate) : Day :=
  Core.Date.serial { year := d.month.year, month := d.month.number, day := d.day }

/-- Exact 12-calendar-month anniversary day (clamping Feb 29 to Feb 28 in non-leap years). -/
def CivilDate.anniversary (d : CivilDate) : Day :=
  ymd (d.month.year + 1) d.month.number
    (min d.day (daysInMonth (d.month.year + 1) d.month.number))

/-- All 9 primary and companion Batch C legislative act IDs governing Lane K compliance. -/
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

/-- All 45 verbatim article and annex SHA-256 digests extracted from `data/processed/batch_c_laws.json`. -/
def complianceArticleCites : List ComplianceArticleCite := [
  -- OUG 120/2021 (RO e-Factura, 18 articles)
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 2", domId := "id_artA30",
    textSha256 := 0xa8279058f4105cc222adc5d26e865a4315b638c708012c61d910d162fdbb76d7 },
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
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^8", domId := "id_artA99594674",
    textSha256 := 0x82572203a03f702d837f13d34ede9c61975b168d795c28ce8aa94a94d1d858af },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^9", domId := "id_artA99594113",
    textSha256 := 0xf76f906c24fad8552e45e843131cf20c512d79d549b77775b8f3c3e67cbc2fac },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 10^10", domId := "id_artA99594678",
    textSha256 := 0x20f1c7feddeba67a30ad197624dd53e4c2ab4d1a202c93194f316b2758ffde0a },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 13^1", domId := "id_artA99593984",
    textSha256 := 0x2855809925b2f1e403521bb036d3c39bbaefa6f99d5c51aa635239f889051a70 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 13^2", domId := "id_artA99594140",
    textSha256 := 0x82b8343868fc87ac06cbf06a4fa5a5f77834dd97e0c0272e3989c6d271e945d0 },
  { actId := "oug_120_2021_efactura", articleLabel := "Art. 13^3", domId := "id_artA99593990",
    textSha256 := 0xfce5e406392e15e55d2441a84a29f214514afe7925bd4b86482deebc1017f584 },
  -- OUG 41/2022 + companions (RO e-Transport, 23 articles)
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 1", domId := "id_artA99517134",
    textSha256 := 0x8b75bc29556d82f77d0810bb822d480e1022c6ea33ba62c3a9e58da0f67c7da4 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 2", domId := "id_artA74",
    textSha256 := 0x9c971324ce99135b2c43c1403f776f02e66f4cf854c9e991c9513314c870a6be },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 8", domId := "id_artA116",
    textSha256 := 0xddcfa009816b9e1508c9900715a67a217c2919f5b6b21c77cc988231dea5534e },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 8^1", domId := "id_artA99517177",
    textSha256 := 0xfd47a737cc76329b6d47aba72ab7d74a3fb3b5ae46ece078a277a2e06e94fc8a },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 8^2", domId := "id_artA99517184",
    textSha256 := 0xa4a0d6514ce380012722f82261de83975a9d467f056d445204d813c7bab95f90 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 8^3", domId := "id_artA99517190",
    textSha256 := 0x251e5883456f5f68a1f61e6abc508eb414bac26c665af4eb625bde02d5ab07ef },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 9", domId := "id_artA124",
    textSha256 := 0xee6c953994df6aa6124c889d7314fb5cd87bc3e738e7b6a79a038a8273934e86 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 10", domId := "id_artA69690598",
    textSha256 := 0x8ca8f8574bdfcc1e5ef52811467b76d43bd5466453b17e69c61337396e1c68b4 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 11", domId := "id_artA129",
    textSha256 := 0x08c8e58ed936dbdefbb15fef4fb3da037de641303eed3206579c2c888ad4d0b0 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 12", domId := "id_artA29395169",
    textSha256 := 0xe60b6601350dce1d3c4793381f5950a4e598da033d6f0adcbb7e1b231734d717 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 13^1", domId := "id_artA99517238",
    textSha256 := 0xb13e9d0feb9968636e95afa07d69957a01e429e582be606d4488bc1474b33357 },
  { actId := "oug_41_2022_etransport", articleLabel := "Art. 16", domId := "id_artA99517229",
    textSha256 := 0x313bc79165b9e8b8295f6981cc166b234b131df917136939f6fb8ee00a001a9f },
  { actId := "oug_129_2024", articleLabel := "Art. I", domId := "id_artA154",
    textSha256 := 0xdce894a64a75abfc3e54d70d17655c42ca8ac6d79e59dd90393236fa8168c49b },
  { actId := "oug_129_2024", articleLabel := "Art. II", domId := "id_artA185",
    textSha256 := 0x019f4d32b4665fe55b62eefac81d448ecae6d1870b92f3e38c6b648db21875ca },
  { actId := "oug_129_2024", articleLabel := "Art. III", domId := "id_artA187",
    textSha256 := 0x13acd03a76be57ef759ccfba22b68eeb21340b7efb8a5eb0671af8dd86e27c89 },
  { actId := "oug_29_2025", articleLabel := "Art. UNIC", domId := "id_artA54",
    textSha256 := 0x2692e3296d46e615559b9d423e1748a29ff0ade8684c8d4202c36c85439b5d91 },
  { actId := "legea_102_2025", articleLabel := "Art. UNIC", domId := "id_artA29",
    textSha256 := 0x967dacb0742ac6f222d5c9bb8d5845245db26b69709016c0c4807d0b36edbfbf },
  { actId := "opanaf_1337_2024_order", articleLabel := "Art. 1", domId := "id_artA6231",
    textSha256 := 0x114a2e84a355c4f551c5b0b1829779412639223bcafce06e941683088c9a7246 },
  { actId := "opanaf_1337_2024_procedura", articleLabel := "Art. 1", domId := "id_artA6246",
    textSha256 := 0x98b20359058cbaf497b39a1be9e0a217502cf7b1a77d674ea0f0755980059bbf },
  { actId := "opanaf_1337_2024_procedura", articleLabel := "Art. 2", domId := "id_artA6255",
    textSha256 := 0x9f5161e5b3dd5ab2d55726ace46520c0314364293298f19834d4caf9605c581f },
  { actId := "opanaf_1337_2024_procedura", articleLabel := "Art. 3", domId := "id_artA6264",
    textSha256 := 0x3d376dde33357604ad92ba0af9d3ae87c6359cec682ab25849f77b4c8a39738d },
  { actId := "opanaf_1337_2024_procedura", articleLabel := "Art. 13", domId := "id_artA6342",
    textSha256 := 0xdfe4b49ecc6bf8ca1bd37a753c9474d0a4ede550e65ae51ebe10c30ce9d0d69b },
  { actId := "opanaf_1337_2024_procedura", articleLabel := "Art. 14", domId := "id_artA6346",
    textSha256 := 0xee18e4c80923d9d3d50f30168b4ab1c30dc837e858a67b0a26e088415b96bdba },
  -- OPANAF 1783/2021 + CPF (SAF-T D406, 4 articles/annexes)
  { actId := "opanaf_1783_2021_saft", articleLabel := "Anexa nr. 4", domId := "id_anxA278",
    textSha256 := 0xf11846da3a38129b0487f079e055d5a8d78b92b9bb200cb00f09f71a4ba4ebee },
  { actId := "opanaf_1783_2021_saft", articleLabel := "Anexa nr. 5", domId := "id_anxA96555585",
    textSha256 := 0x3ae32593cc5ae9212c7915a61e300e00dcee019b0a8ee553de6808a6ceafbd97 },
  { actId := "legea_207_2015_cpf", articleLabel := "Art. 59^1", domId := "id_artA74606585",
    textSha256 := 0xe2ce280b22b5a39fc312716ffa75c30c2b2500ee606d46d70fbe58a777af9883 },
  { actId := "legea_207_2015_cpf", articleLabel := "Art. 337^1", domId := "id_artA86549",
    textSha256 := 0x69557f7946351162ce8889762148ca8ba098ce3b25cd29901102f08ebe587f0d }
]

/-- All 9 Batch C primary/companion laws (both `rawSha256` and `keyExtractSha256`) plus `OG 6/2026`
    supplemental act pin are kernel-verified against `RoFiscal.Corpus.BatchCProvenance`. -/
theorem compliance_provenance_verified :
    complianceLawIds.all (fun id => (findBatchCLawPin id).isSome) = true ∧
    (findBatchCLawPin "oug_120_2021_efactura").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0xc2ac75c0febe61e797bc6ee99100ade75d15a7ca848cec3b4c9ed96913d7faf1,
            0x2ae5ef6f37de0cc6dee8fa64a5b30ca02ed6fde75442b4dc632f467524ee8d48) ∧
    (findBatchCLawPin "oug_41_2022_etransport").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0x33cf4a9042b37a17c19e62d1c9c4356a875681e63ecb8a814428fbc829acb595,
            0xc670a5463069df85fcaf01eb955245326aba14356692b54b32429edad6d0ec6f) ∧
    (findBatchCLawPin "opanaf_1783_2021_saft").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0xe17a85e5b89c90f1f81e834db28de4dd97a8a5c078f770e86d5940c61a72c307,
            0x75ec6cf9196bc85158cb32076b8b898dda7e2ea2efa2b20d35780a80adcbe088) ∧
    (findBatchCLawPin "oug_129_2024").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0xb72bd73e9c2fdd871a5a370f80dc8f8498f750b83eedc49bfe768f201746a08b,
            0x63e19ac879b33142e09e80b33cd87c0777a0afb1dffddca991da5d23d3b4a5fe) ∧
    (findBatchCLawPin "oug_29_2025").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0x91782f5d121e4c4e048cdc9d2a4921012db6249869eafb5a99d7633a6509e162,
            0xbe8e706767368629f018b3e36f14ee9cd73409e16be52e7d2849eb7ba8f2db5e) ∧
    (findBatchCLawPin "legea_102_2025").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0x1afb24597e5dd476755a5a7a3a2b668427a733390572099e305c67deee88ff89,
            0x293ee6d2979fdb2c469e1af1842669d80a3f8b870914872894e78c1fa5473ab6) ∧
    (findBatchCLawPin "opanaf_1337_2024_order").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0x3046896cf23123598a02a36bb99d268f4f725718e10156ff364482c2aae8869c,
            0x9d18b1b45879b81c3859c362d315f84328ded04525452d5f450a49d1ffeaffb2) ∧
    (findBatchCLawPin "opanaf_1337_2024_procedura").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0x37e1e767911ec0a81c05985bdf95ee4c6080e9f8147b3410a4caea50a51da7d7,
            0x2279e0c36c399ff567c9d50c7bc4990950c61ecc3db3aad63bd5d75fb5fcf994) ∧
    (findBatchCLawPin "legea_207_2015_cpf").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff,
            0xa21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d) ∧
    (findBatchCSuppActPin "og_6_2026").map (·.rawSha256) =
      some 0x0a56df16b976ecf2f4097da5ac2448910da9535a6def98cce690b991ef7aa885 := by
  decide +kernel

/-- All 45 article/annex SHA-256 digests are non-zero, pairwise-distinct, and linked to pinned Batch C laws. -/
theorem compliance_article_cites_wellformed :
    complianceArticleCites.length = 45 ∧
    complianceArticleCites.all (fun c => decide (0 < c.textSha256) && (findBatchCLawPin c.actId).isSome) = true ∧
    uniqueNats (complianceArticleCites.map (·.textSha256)) = true := by
  decide +kernel

/-!
## 2. Working-Day Stepping Engine (`Reg. (EEC, Euratom) 1182/71` + `CpfBridge` 2025-2032 Calendar)
-/

/-- The first day the stored law text of this module covers: the corpus holds no text in force before 1 January 2025. -/
private def coveredFrom : Day := ymd 2025 1 1

-- The public SAF-T alignment theorem refers to this name in its statement.
private def verdictBind {α β : Type} (v : Verdict α) (f : α → Verdict β) : Verdict β := Core.Verdict.bind v f

-- Working-day stepper owned by `RoFiscal.Procedure.CpfBridge`.
export RoFiscal.Procedure.CpfBridge (addWorkingDays)

/-- Range-guarded working-day addition over `roHolidaysFullSpan` (`[2025-01-01, 2032-12-31]`):
    a start before `2025-01-01` answers `beforeCoverage 2025-01-01`; a start or computed deadline after
    `2032-12-31` blocks with `.missing [.historicalText 139 1]`. -/
def addWorkingDaysVerdict (d : Day) (n : Nat) : Verdict Day :=
  Procedure.CpfBridge.addWorkingDaysVerdict d n

/-!
## 3. Pillar 1 — RO e-Factura (`OUG 120/2021` + `OUG 138/2024` + `OUG 89/2025` + `OG 6/2026` + `Legea 88/2026`)
-/

def eFacturaB2GMandatoryDay : Day := ymd 2022 7 1       -- Legea 139/2022 Art. II
def eFacturaB2BMandatoryDay : Day := ymd 2024 7 1       -- Legea 296/2023 Art. LXV / OUG 69/2024
def eFacturaB2COptionalStartDay : Day := ymd 2024 7 1   -- OUG 120/2021 Art. 10^1(1)
def eFacturaB2CMandatoryDay : Day := ymd 2025 1 1       -- OUG 120/2021 Art. 10^1(2)
def eFacturaOug138EffDay : Day := ymd 2025 1 1          -- OUG 138/2024 Art. I pct. 2
def eFacturaNgoDeferralEndDay : Day := ymd 2025 7 1     -- OUG 120/2021 Art. 10^6(1),(4)-(6)
def eFacturaB2CSanctionsEffDay : Day := ymd 2025 7 1    -- OUG 120/2021 Art. 13^2(1)(d),(e)
def evalEFacturaOg6PubDay : Day := ymd 2026 1 30            -- OG 6/2026 publication (M.Of. 77/30.01.2026)
def eFacturaOg6EffDay : Day := ymd 2026 2 2             -- OG 6/2026 Art. IX eff. date (3 days post-pub, Legea 24/2000 Art. 12(1))
def eFacturaLaw88EffDay : Day := ymd 2026 6 1         -- Legea 88/2026 eff. 2026-06-01

/-- Transaction relationship category under `OUG 120/2021` Arts. 2, 5, 9^1, 10, 10^1, 10^4. -/
inductive EFacturaRelationship where
  | b2bEstablished              -- Art. 10(1) (incl. Art. 10^4 self-invoices)
  | b2bNonEstablishedRoVat      -- Art. 10(1^1) (OUG 89/2025 eff. 2026-01-01)
  | b2bOther                    -- Foreign non-established, non-RO-VAT business recipient
  | b2g                         -- Art. 5 & Art. 2(1)(m) public procurement B2G
  | publicInstitutionArt9_1     -- Art. 9^1 (OUG 57/2019 Art. 5(w) institutions outside B2G)
  | b2c                         -- Art. 10^1 & Art. 2(1)(n^1)
deriving DecidableEq, Repr

/-- Invoice document classification under `OUG 120/2021` Arts. 10(1),(1^1), 10^1(2), 10^3 (`OUG 138/2024`). -/
inductive EFacturaDocument where
  | invoice
  | qualifyingSimplifiedFiscalReceipt     -- OUG 28/1999 receipt meeting CF Art. 319(12),(13),(21)
  | otherSimplifiedInvoice                -- Other CF Art. 319(12) simplified invoice (mandatory eff. 2025-01-01)
  | outsideVatOrBaseWithoutArt319IssueDuty -- Art. 10^3
deriving DecidableEq, Repr

/-- Supply category under `OUG 120/2021` Art. 10(1) & Art. 10(1^1). -/
inductive EFacturaSupply where
  | ordinary
  | exportGoods
  | intraEuGoods (otherMemberStateVatIdCommunicated : Bool)
deriving DecidableEq, Repr

/-- Enrollment status in ANAF public RO e-Factura registries (`Art. 10^8`). -/
inductive EFacturaRegistry where
  | neither
  | optional   -- Registrul RO e-Factura optional
  | mandatory  -- Registrul RO e-Factura obligatoriu (operational eff. 2025-07-01)
deriving DecidableEq, Repr

/-- Nonprofit categories enumerated in `OUG 120/2021` Art. 10^6(1). -/
inductive EFacturaNonprofitKind where
  | associationOrFoundationOg26
  | otherNonprofitAssociation
  | politicalParty
  | religiousDenomination
deriving DecidableEq, Repr

/-- Role of the invoice issuer under `OUG 120/2021` Art. 10^2. -/
inductive EFacturaIssuerRole where
  | supplier
  | enforcementOrganForSupplier
deriving DecidableEq, Repr

/-- Supplier fiscal identifier classification (`OUG 89/2025` Art. XI, `OG 6/2026` Art. IX, `Legea 88/2026` Art. 10^10). -/
inductive EFacturaSupplierId where
  | other
  | cnp
deriving DecidableEq, Repr

/-- Explicit party attributes for seller or buyer (`OUG 120/2021` Arts. 10^5–10^7; zero defaults). -/
structure EFacturaParty where
  diplomaticOrInternationalArt294 : Bool  -- Art. 10^5(1),(5) (CF Art. 294(1)(j)-(n), permanent eff. 2024-07-01)
  foreignCulturalInstitute : Bool         -- Art. 10^5(2),(6) (permanent eff. 2026-06-01 per Legea 88/2026)
  nonprofit : Option EFacturaNonprofitKind
  vatRegisteredArt316 : Bool
  naturalPersonFarmerArt315_1 : Bool      -- Art. 10^7 (permanent eff. 2026-06-01 per Legea 88/2026)
  registry : EFacturaRegistry
deriving DecidableEq, Repr

/-- Whether a party falls under the `Art. 10^6(1)` non-VAT nonprofit class. -/
def EFacturaParty.isNonprofitArt10_6 (p : EFacturaParty) : Bool :=
  p.nonprofit.isSome && !p.vatRegisteredArt316

/-- Explicit input facts for RO e-Factura scope evaluation (zero defaults). -/
structure EFacturaInvoiceFacts where
  issued : Day
  relationship : EFacturaRelationship
  issuerRole : EFacturaIssuerRole
  issuerEstablishedInRo : Bool
  placeOfSupplyInRo : Bool
  classifiedOrSpecialSecurityContract : Bool
  supplierId : EFacturaSupplierId
  seller : EFacturaParty
  buyer : EFacturaParty
  document : EFacturaDocument
  supply : EFacturaSupply
deriving DecidableEq, Repr

/-- Authoritative RO e-Factura scope verdict (distinguishing supplier vs enforcement organ, elective/elected,
    outside/exempt, and pre-amendment historical-text gaps). -/
inductive EFacturaScope where
  | mandatoryBySupplier
  | mandatoryByEnforcementOrgan -- Art. 10^2(1)-(2) (arts. 5, 9^1, 10(1), 10^1(2) — excludes Art. 10(1^1))
  | elective
  | elected
  | outside
  | historicalTextNeeded
deriving DecidableEq, Repr

def EFacturaScope.isMandatory : EFacturaScope → Bool
  | .mandatoryBySupplier | .mandatoryByEnforcementOrgan => true
  | _ => false

/-- Registration duty for non-VAT nonprofits conducting economic activity (`OUG 120/2021` Art. 10^6(4)). -/
inductive EFacturaRegistrationDuty where
  | none
  | byJulyFirst2025
  | beforeEconomicStart (start : Day) (entryWithinWorkingDays : Nat)
deriving DecidableEq, Repr

/-- Evaluates `OUG 120/2021` Art. 10^6(4) mandatory registry enrollment deadline for a non-VAT nonprofit.
    An economic start before `2025-01-01` answers `beforeCoverage 2025-01-01` before the party is read. -/
def evalNonprofitRegistrationDuty (p : EFacturaParty) (economicStart : Option Day) :
    Verdict EFacturaRegistrationDuty :=
  if economicStart.any (· < coveredFrom) then .blocked (.beforeCoverage coveredFrom)
  else if !p.isNonprofitArt10_6 || p.registry == .optional then .value .none
  else match economicStart with
    | none => .value .none
    | some d => .value (if d < eFacturaNgoDeferralEndDay then .byJulyFirst2025 else .beforeEconomicStart d 3)

private def partyElection (p : EFacturaParty) : EFacturaScope :=
  if p.registry == .optional then .elected else .elective

private def assignMandatoryRole (i : EFacturaInvoiceFacts) : EFacturaScope :=
  -- Art. 10^2(1) covers arts. 5, 9^1, 10(1), 10^1(2) — NOT art. 10(1^1) (Div 7)
  if i.issuerRole == .enforcementOrganForSupplier && i.relationship != .b2bNonEstablishedRoVat then
    .mandatoryByEnforcementOrgan
  else
    .mandatoryBySupplier

private def baseRelationshipScope (i : EFacturaInvoiceFacts) : EFacturaScope :=
  match i.relationship with
  | .b2g =>
      -- Art. 5 & Legea 139/2022 Art. II: no placeOfSupplyRo filter (Div 4)
      if i.classifiedOrSpecialSecurityContract then .outside
      else if !i.issuerEstablishedInRo then partyElection i.seller
      else if eFacturaB2GMandatoryDay ≤ i.issued then assignMandatoryRole i
      else .historicalTextNeeded
  | .publicInstitutionArt9_1 =>
      if eFacturaB2BMandatoryDay ≤ i.issued && i.issuerEstablishedInRo && i.placeOfSupplyInRo &&
         !i.classifiedOrSpecialSecurityContract then
        assignMandatoryRole i
      else .outside
  | rel =>
      if i.classifiedOrSpecialSecurityContract then .outside
      else if !i.issuerEstablishedInRo then
        if rel == .b2c then .outside else partyElection i.seller
      else if !i.placeOfSupplyInRo then .outside
      else match rel with
        | .b2bEstablished =>
            if eFacturaB2BMandatoryDay ≤ i.issued then assignMandatoryRole i
            else .historicalTextNeeded
        | .b2bNonEstablishedRoVat =>
            if eFacturaOug89EffDay ≤ i.issued then assignMandatoryRole i
            else .outside
        | .b2c =>
            if eFacturaB2CMandatoryDay ≤ i.issued then assignMandatoryRole i
            else if eFacturaB2COptionalStartDay ≤ i.issued then .elective
            else .outside
        | _ => .outside

/-- Authoritative RO e-Factura scope evaluator resolving Divs 2, 3, 4, 5, and 7 strictly against
    verbatim consolidated `OUG 120/2021` + `OUG 138/2024` + `OUG 89/2025` + `OG 6/2026` Art. IX + `Legea 88/2026`. -/
def evalEFacturaScope (i : EFacturaInvoiceFacts) : EFacturaScope :=
  let base := baseRelationshipScope i
  if !base.isMandatory then base
  else if i.document == .outsideVatOrBaseWithoutArt319IssueDuty then .outside
  else
    let isB2B := i.relationship == .b2bEstablished || i.relationship == .b2bNonEstablishedRoVat
    if (isB2B || i.relationship == .b2c) && i.document == .qualifyingSimplifiedFiscalReceipt then
      .outside
    else if isB2B && i.issued < eFacturaOug138EffDay &&
        (i.document == .otherSimplifiedInvoice || i.supply == .intraEuGoods true) then
      .historicalTextNeeded
    else if isB2B && i.supply == .intraEuGoods true then
      .outside
    else if i.issued < eFacturaB2BMandatoryDay then
      base
    else
      -- K1 (`OUG 120/2021` Arts. 10^5, 10^6, 10^7, 10^10, `Legea 88/2026`):
      -- A buyer's opt-in removes ONLY the buyer's exception; it MUST NEVER short-circuit and
      -- strip an independent supplier exception (e.g. CNP supplier or farmer)!
      let step1Diplomatic : Option EFacturaScope :=
        if i.seller.diplomaticOrInternationalArt294 then some (partyElection i.seller)
        else if i.buyer.diplomaticOrInternationalArt294 && i.buyer.registry != .optional then some .outside
        else none
      match step1Diplomatic with
      | some sc => sc
      | none =>
          let step2Cultural : Option EFacturaScope :=
            if i.seller.foreignCulturalInstitute then
              if i.issued < eFacturaLaw88EffDay then some .historicalTextNeeded
              else some (partyElection i.seller)
            else if i.buyer.foreignCulturalInstitute then
              if i.issued < eFacturaLaw88EffDay then some .historicalTextNeeded
              else if i.buyer.registry != .optional then some .outside
              else none
            else none
          match step2Cultural with
          | some sc => sc
          | none =>
              let step3Nonprofit : Option EFacturaScope :=
                if i.seller.isNonprofitArt10_6 &&
                    (eFacturaB2BMandatoryDay ≤ i.issued && i.issued < eFacturaNgoDeferralEndDay) then
                  some (partyElection i.seller)
                else if i.buyer.isNonprofitArt10_6 &&
                    !(i.buyer.registry == .optional ||
                      (eFacturaNgoDeferralEndDay ≤ i.issued && i.buyer.registry == .mandatory)) then
                  some .outside
                else none
              match step3Nonprofit with
              | some sc => sc
              | none =>
                  -- CNP-identified suppliers: OG 6/2026 Art. IX (eff. 2026-02-02..2026-05-31)
                  -- & Art. 10^10 (eff. 2026-06-01), strictly excluding Art. 10(1^1) (Div 2)
                  let step4Cnp : Option EFacturaScope :=
                    match i.supplierId with
                    | .cnp =>
                        if i.relationship != .b2bNonEstablishedRoVat then
                          if eFacturaLaw88EffDay ≤ i.issued then some (partyElection i.seller)
                          else if eFacturaOg6EffDay ≤ i.issued then some .outside
                          else if eFacturaOug89EffDay ≤ i.issued then some .historicalTextNeeded
                          else none
                        else none
                    | .other => none
                  match step4Cnp with
                  | some sc => sc
                  | none =>
                      -- Special-regime farmers (Art. 10^7, rewritten permanent by Legea 88/2026 eff. 2026-06-01; Div 3)
                      if i.seller.naturalPersonFarmerArt315_1 then
                        if i.issued < eFacturaLaw88EffDay then .historicalTextNeeded
                        else partyElection i.seller
                      else if i.buyer.naturalPersonFarmerArt315_1 then
                        if i.issued < eFacturaLaw88EffDay then .historicalTextNeeded
                        else if i.buyer.registry != .optional then .outside
                        else base
                      else
                        base

/-- Separate Art. 319 Fiscal Code delivery duty in addition to RO e-Factura transmission
    (`OUG 120/2021` Art. 10(1^2) & Art. 10^1(4), including `Legea 88/2026` B2C optional-registry carve-out).
    An invoice issued before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalSeparateArt319DeliveryRequired (rel : EFacturaRelationship) (issued : Day)
    (buyerRegistry : EFacturaRegistry) : Verdict Bool :=
  if issued < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else .value <| match rel with
  | .b2bNonEstablishedRoVat => decide (eFacturaOug89EffDay ≤ issued)
  | .b2c =>
      decide (eFacturaB2COptionalStartDay ≤ issued) &&
      (decide (issued < eFacturaLaw88EffDay) || buyerRegistry != .optional)
  | _ => false

/-- Authoritative RO e-Factura transmission deadline (`OUG 120/2021` Art. 10(7) & Art. 10^1(2^1), resolving Div 1):
    - `min(issued, latestLegalIssue) < 2026-01-01`: answers `beforeCoverage 2026-01-01`. The only stored wording of
      art. 10(7) is the one `OUG 89/2025` art. X pct. 2 gives it, in force from 1 January 2026 (art. XIV alin. (1)).
    - `2026-01-01 ≤ min(issued, latestLegalIssue)` (`OUG 89/2025`): 5 Romanian working days from
      `min(issued, latestLegalIssue)` over `CpfBridge` 2025-2032 holidays (blocking whenever `issued` or
      the computed deadline falls outside 2025-2032). -/
def evalEFacturaDeadline (issued latestLegalIssue : Day) : Verdict Day :=
  let anchor := min issued latestLegalIssue
  if anchor < eFacturaOug89EffDay then
    .blocked (.beforeCoverage eFacturaOug89EffDay)
  else if holidayTableMaxDay < issued then
    .blocked (.missing [.historicalText 139 1])
  else
    addWorkingDaysVerdict anchor eFacturaWorkingDaysDeadline

/-- Transmission period for invoices whose anchor falls in `anchorYear`, without claiming a particular invoice is in
    scope: 5 working days from `2026-01-01` (`OUG 89/2025`) on; an earlier year blocks as `evalEFacturaDeadline` does. -/
def evalEFacturaTransmissionPeriod (anchorYear : Nat) : Verdict Nat :=
  if ymd anchorYear 1 1 < eFacturaOug89EffDay then .blocked (.beforeCoverage eFacturaOug89EffDay)
  else .value eFacturaWorkingDaysDeadline

/-- Mandatory RO e-Factura transmission deadline for a full invoice input (`none` for exempt/elective/B2G).
    An invoice issued before `2025-01-01` answers `beforeCoverage 2025-01-01` before its scope is read. -/
def evalEFacturaMandatoryDeadline (i : EFacturaInvoiceFacts) (latestLegalIssue : Day) :
    Verdict (Option Day) :=
  if i.issued < coveredFrom then .blocked (.beforeCoverage coveredFrom) else
  match evalEFacturaScope i with
  | .historicalTextNeeded => .blocked (.missing [.historicalText 10 1])
  | .mandatoryBySupplier | .mandatoryByEnforcementOrgan =>
      match i.relationship with
      | .b2bEstablished | .b2bNonEstablishedRoVat | .b2c =>
          Core.Verdict.bind (evalEFacturaDeadline i.issued latestLegalIssue) (fun d => .value (some d))
      | _ => .value none
  | _ => .value none

/-- Taxpayer size classification for `OUG 120/2021` Art. 13^2(3) monthly late-transmission fines. -/
inductive EFacturaTaxpayerSize where
  | largeLegalPerson
  | mediumLegalPerson
  | otherLegalPerson
  | naturalPerson
deriving DecidableEq, Repr

/-- Tiered monthly late-transmission fine band (`OUG 120/2021` Art. 13^2(3)). -/
def eFacturaLateFineRange (sz : EFacturaTaxpayerSize) : FineRangeLei :=
  match sz with
  | .largeLegalPerson => { minLei := 5000, maxLei := 10000 }
  | .mediumLegalPerson => { minLei := 2500, maxLei := 5000 }
  | .otherLegalPerson | .naturalPerson => { minLei := 1000, maxLei := 2500 }

/-- Off-system B2B conduct under `OUG 120/2021` Art. 13^2(1)(a),(b) (cumulative receipt + recording for buyer). -/
inductive EFacturaOffSystemConduct where
  | issuerFailedArt10_1
  | buyerReceivedOutsideSystem (recordedInAccounting : Bool)
deriving DecidableEq, Repr

/-- Explicit input for `OUG 120/2021` Art. 13^2(1)(a),(b) & (2) 15% proportional fine (zero defaults). -/
structure EFacturaOffSystemFineFacts where
  invoice : EFacturaInvoiceFacts
  conduct : EFacturaOffSystemConduct
  invoiceTotalBani : Nat
  constitutesCrime : Bool
deriving DecidableEq, Repr

/-- Exact-`Rat` 15% proportional fine (`OUG 120/2021` Art. 13^2(1)(a),(b) & (2), resolving Div 6):
    - Applies strictly to `Art. 10(1)` (`b2bEstablished`), NOT `Art. 10(1^1)`.
    - Buyer liability requires cumulative receipt AND recording (`recordedInAccounting = true`).
    - Supplier relieved under `Art. 10^2(2)` when issued by an enforcement organ.
    - Zero if `constitutesCrime = true`.
    An invoice issued before `2025-01-01` answers `beforeCoverage 2025-01-01` first. -/
def evalEFacturaOffSystemFineBani (inp : EFacturaOffSystemFineFacts) : Verdict Rat :=
  if inp.invoice.issued < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else if inp.constitutesCrime ||
     inp.invoice.relationship != .b2bEstablished ||
     inp.conduct == .buyerReceivedOutsideSystem false then
    .value 0
  else if inp.invoice.issuerRole == .enforcementOrganForSupplier &&
      inp.conduct == .issuerFailedArt10_1 then
    .value 0
  else
    match evalEFacturaScope inp.invoice with
    | .mandatoryBySupplier | .mandatoryByEnforcementOrgan =>
        .value (percentageExactBani 15 inp.invoiceTotalBani)
    | .historicalTextNeeded => .blocked (.missing [.historicalText 10 1])
    | _ => .value 0

/-- Monthly late-transmission contravention class (`OUG 120/2021` Art. 13^2(1)(c),(d)). -/
inductive EFacturaLateOffense where
  | b2bArt10_7
  | b2cArt10_1
deriving DecidableEq, Repr

/-- One invoice transmission record for monthly due-date grouping (`Art. 13^2(1)(c),(d)`). -/
structure EFacturaTransmissionRecord where
  invoice : EFacturaInvoiceFacts
  latestLegalIssue : Day
  sentDay : Option Day
deriving DecidableEq, Repr

/-- Monthly late-transmission fine band for a calendar month with `breachesInDueMonth` breaches
    (`Art. 13^2(1)(c),(d)` & `(3)`: single band per month regardless of breach count ≥ 1). -/
def evalEFacturaLateMonthFine (offense : EFacturaLateOffense) (sz : EFacturaTaxpayerSize)
    (dueMonth : CivilMonth) (breachesInDueMonth : Nat) (constitutesCrime : Bool) : FineRangeLei :=
  let effDay := match offense with
    | .b2bArt10_7 => eFacturaB2BMandatoryDay
    | .b2cArt10_1 => eFacturaB2CSanctionsEffDay
  if constitutesCrime || breachesInDueMonth == 0 || dueMonth.lastDay < effDay then
    { minLei := 0, maxLei := 0 }
  else
    eFacturaLateFineRange sz

/-- Checks whether a single invoice transmission record breached its deadline within `dueMonth` as of `asOfDay`. -/
def isEFacturaTransmissionLateInMonth (offense : EFacturaLateOffense) (dueMonth : CivilMonth)
    (asOfDay : Day) (rec : EFacturaTransmissionRecord) : Verdict Bool :=
  let relMatch := match offense with
    | .b2bArt10_7 =>
        rec.invoice.relationship == .b2bEstablished ||
        rec.invoice.relationship == .b2bNonEstablishedRoVat
    | .b2cArt10_1 => rec.invoice.relationship == .b2c
  if !relMatch || rec.invoice.issuerRole != .supplier then
    .value false
  else
    Core.Verdict.bind (evalEFacturaMandatoryDeadline rec.invoice rec.latestLegalIssue) (fun optDue =>
      .value (optDue.any fun d =>
        decide (ymd dueMonth.year dueMonth.number 1 ≤ d &&
                d ≤ dueMonth.lastDay &&
                d < asOfDay) &&
        !(rec.sentDay.any fun s => decide (s ≤ d))))

/-- Assesses the single monthly `Art. 13^2(1)(c)`/`(d)` fine across a list of one supplier's invoices
    falling due in `dueMonth`. A due month or assessment day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalEFacturaLateMonth (offense : EFacturaLateOffense) (sz : EFacturaTaxpayerSize)
    (dueMonth : CivilMonth) (asOfDay : Day) (records : List EFacturaTransmissionRecord)
    (constitutesCrime : Bool) : Verdict FineRangeLei :=
  let band := evalEFacturaLateMonthFine offense sz dueMonth 1 constitutesCrime
  if ymd dueMonth.year dueMonth.number 1 < coveredFrom || asOfDay < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else if band.maxLei == 0 then
    .value band
  else
    records.foldr (fun rec acc =>
      if acc == .value band then acc
      else Core.Verdict.bind (isEFacturaTransmissionLateInMonth offense dueMonth asOfDay rec)
        (fun isLate => if isLate then .value band else acc))
      (.value { minLei := 0, maxLei := 0 })

/-- Enforcement-organ per-invoice fine (`OUG 120/2021` Art. 13^2(1)(e) & (3^1), resolving Div 7):
    `5,000–10,000 lei` per invoice strictly for `b2bEstablished` (`≥ 2024-07-01`) and `b2c` (`≥ 2025-07-01`).
    An invoice issued before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalEFacturaEnforcementFine (rel : EFacturaRelationship) (issued : Day)
    (violatingInvoices : Nat) (constitutesCrime : Bool) : Verdict FineRangeLei :=
  if issued < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else .value <| if !constitutesCrime &&
     ((rel == .b2bEstablished && eFacturaB2BMandatoryDay ≤ issued) ||
      (rel == .b2c && eFacturaB2CSanctionsEffDay ≤ issued)) then
    { minLei := 5000 * violatingInvoices, maxLei := 10000 * violatingInvoices }
  else
    { minLei := 0, maxLei := 0 }

/-- B2G recipient illegal payment fine (`OUG 120/2021` Art. 13^1(1)-(2), resolving Div 6):
    `500–1,000 lei` when a B2G recipient pays from public funds without RO e-Factura compliance.
    A payment before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalEFacturaB2gIllegalPaymentFine (paymentDay : Day) (constitutesCrime : Bool) :
    Verdict FineRangeLei :=
  if paymentDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else if constitutesCrime then
    .value { minLei := 0, maxLei := 0 }
  else
    .value { minLei := 500, maxLei := 1000 }

/-- `OG 2/2001` Art. 28(1) 15-day half-minimum payment facility applicability (`OUG 120/2021` Art. 13^3). -/
inductive PaymentFacilityStatus where
  | available
  | excluded
  | undetermined
deriving DecidableEq, Repr

/-- OG 2/2001 Art. 28 and CPC Art. 181 exclude both endpoints and roll the last day forward.
    A service or payment day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalEFacturaHalfMinimumBani (facility : PaymentFacilityStatus) (minimumExactBani : Rat)
    (servedDay paidDay : Day) : Verdict (Option Rat) :=
  if servedDay < coveredFrom || paidDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else if paidDay < servedDay || facility == .excluded then
    .value none
  else
    Core.Verdict.bind (evalNextWorkingDayVerdict (servedDay + 16)) fun last =>
      if last < paidDay then .value none
      else if facility == .available then .value (some (minimumExactBani / 2))
      else .blocked (.missing [.historicalText 28 1])

/-- Evaluates the 15-day half-minimum payment in bani for a lei-denominated `FineRangeLei`. -/
def evalEFacturaHalfMinimumForBand (facility : PaymentFacilityStatus) (fine : FineRangeLei)
    (servedDay paidDay : Day) : Verdict (Option Rat) :=
  if servedDay < coveredFrom || paidDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else if fine.maxLei == 0 then .value none
  else evalEFacturaHalfMinimumBani facility ((fine.minLei * 100 : Nat) : Rat) servedDay paidDay

/-!
## 4. Pillar 2 — RO e-Transport (`OUG 41/2022` + `OUG 129/2024` + `OUG 29/2025` + `Legea 102/2025` + `OPANAF 1337/2024`)
-/

def eTransportGrossWeightGtGrams : Nat := 1000 * eTransportWeightGtKg  -- > 500,000 g (strictly > 500 kg)
def eTransportValueExclVatGtBani : Nat := 100 * eTransportValueGtLei   -- > 1,000,000 bani (strictly > 10,000 lei)
def eTransportPreDeclareMaxDays : Nat := 3
def eTransportUitStandardDays : Nat := 5
def eTransportUitExtendedDays : Nat := 15
def eTransportPostExpiryEditDayOfMonth : Nat := 25

def eTransportOug129PubDay : Day := ymd 2024 11 11          -- Art. 11(5) & Art. II GPS suspension eff. date
def eTransportOug129GpsSuspendEndDay : Day := ymd 2025 3 31 -- OUG 129/2024 Art. II end date
def eTransportOug29PubDay : Day := ymd 2025 4 24            -- OUG 29/2025 Art. unic start date
def eTransportOug29GpsSuspendEndDay : Day := ymd 2025 12 31 -- OUG 29/2025 Art. unic end date
def evalETransportGpsSanctionsActiveDay : Day := ymd 2026 1 1   -- Full GPS sanctions active from 2026-01-01

/-- Road transport operation taxonomy under `OUG 41/2022` Art. 1(2) & Art. 2 pct. 9. -/
inductive ETransportOperation where
  | ica          -- Art. 2 pct. 9 lit. a) (international, 15-day UIT)
  | intraEuSupply               -- Art. 2 pct. 9 lit. b) (international, 5-day UIT)
  | importOp                    -- Art. 2 pct. 9 lit. c) (international, 5-day UIT)
  | exportOp                    -- Art. 2 pct. 9 lit. d) (international, 5-day UIT)
  | domesticHighRiskBetweenOps  -- Art. 2 pct. 9 lit. e) (domestic high-risk, 5-day UIT)
  | domesticHighRiskTransfer    -- Art. 2 pct. 9 lit. f) (domestic high-risk, 5-day UIT)
  | intraEuTransitDepositEntry  -- Art. 2 pct. 9 lit. g) (international transit entry, 15-day UIT)
  | intraEuTransitDepositExit   -- Art. 2 pct. 9 lit. h) (international transit exit, 5-day UIT)
  | domesticHighRiskReturn      -- Art. 2 pct. 9 lit. i) (domestic high-risk return, 5-day UIT)
  | nontransferOrCallOffStock   -- Art. 2 pct. 9 lit. j) (CF Art. 270(12)(f) & 270^1, 15-day UIT)
  | domesticNonHighRisk         -- Domestic ordinary goods (outside RO e-Transport scope)
deriving DecidableEq, Repr

def ETransportOperation.isMonitored : ETransportOperation → Bool
  | .domesticNonHighRisk => false
  | _ => true

def ETransportOperation.isDomesticHighRisk : ETransportOperation → Bool
  | .domesticHighRiskBetweenOps | .domesticHighRiskTransfer | .domesticHighRiskReturn => true
  | _ => false

/-- Statutory exemptions under `OUG 41/2022` Art. 16 (all movements) & `OPANAF 1337/2024` Procedura Arts. 13-14
    (strictly domestic high-risk goods per verbatim Arts. 13-14, resolving Div 9). -/
inductive ETransportExemption where
  | none
  | diplomaticNatoClassified   -- OUG 41/2022 Art. 16 lit. a)
  | exciseEmcs                 -- OUG 41/2022 Art. 16 lit. b) (EMCS e-DA / e-DAS)
  | postalParcels              -- OUG 41/2022 Art. 16 lit. c) (OUG 13/2013 postal parcels)
  | agriculturalProducerExempt -- OPANAF 1337/2024 Procedura Art. 13 (domestic high-risk agricultural products)
  | cashAndCarrySelfTransport  -- OPANAF 1337/2024 Procedura Art. 14(1) (domestic high-risk cash & carry)
deriving DecidableEq, Repr

/-- Whether an exemption relieves `op` from RO e-Transport declaration (`Art. 16` universal; `Procedura Arts. 13-14`
    domestic high-risk only). -/
def ETransportExemption.exemptsOperation (ex : ETransportExemption) (op : ETransportOperation) : Bool :=
  match ex with
  | .none => false
  | .diplomaticNatoClassified | .exciseEmcs | .postalParcels => true
  | .agriculturalProducerExempt | .cashAndCarrySelfTransport => op.isDomesticHighRisk

/-- Explicit consignment facts for RO e-Transport threshold & UIT check (grams + bani, zero defaults, resolving Divs 8 & 9). -/
structure ETransportConsignmentFacts where
  operation : ETransportOperation
  onRomanianPublicRoads : Bool
  exemption : ETransportExemption
  grossGrams : Nat
  valueExclVatBani : Nat
deriving DecidableEq, Repr

/-- Exact `OPANAF/OAVR 1337/1268/2024` Art. 1(4) threshold predicate (gram & ban precision, strict `>`):
    `MMTA ≥ 2,500 kg` AND (`grossGrams > 500,000 g` OR `valueExclVatBani > 1,000,000 bani`). -/
def eTransportMeetsThreshold (vehicleMmtaKg grossGrams valueExclVatBani : Nat) : Bool :=
  decide (eTransportMmtaMinKg ≤ vehicleMmtaKg) &&
  (decide (eTransportGrossWeightGtGrams < grossGrams) ||
   decide (eTransportValueExclVatGtBani < valueExclVatBani))

/-- Whether a single consignment requires a UIT declaration in RO e-Transport. -/
def evalETransportRequiresUit (vehicleMmtaKg : Nat) (c : ETransportConsignmentFacts) : Bool :=
  c.onRomanianPublicRoads &&
  c.operation.isMonitored &&
  !c.exemption.exemptsOperation c.operation &&
  eTransportMeetsThreshold vehicleMmtaKg c.grossGrams c.valueExclVatBani

/-- Groupage UIT count (`OPANAF 1337/2024` Procedura Art. 3(7)): one UIT per qualifying consignment on the vehicle. -/
def evalETransportUitCount (vehicleMmtaKg : Nat) (consignments : List ETransportConsignmentFacts) : Nat :=
  (consignments.filter (evalETransportRequiresUit vehicleMmtaKg)).length

/-- UIT validity duration in calendar days (`OUG 41/2022` Art. 11(2)): 15 days for lit. a), g), j); 5 days otherwise. -/
def eTransportUitValidityDays (op : ETransportOperation) : Nat :=
  match op with
  | .ica | .intraEuTransitDepositEntry | .nontransferOrCallOffStock =>
      eTransportUitExtendedDays
  | _ => eTransportUitStandardDays

/-- Exclusive expiry day `declaredStartDay + validityDays op` (`OUG 41/2022` Art. 11(2)). -/
def eTransportUitExpiresExclusive (op : ETransportOperation) (declaredStartDay : Day) : Day :=
  declaredStartDay + (eTransportUitValidityDays op : Int)

/-- Half-open UIT validity window `[declaredStartDay, declaredStartDay + validityDays op)`. -/
def eTransportUitValidityWindow (op : ETransportOperation) (declaredStartDay : Day) : Window :=
  { first := declaredStartDay, stop := some (eTransportUitExpiresExclusive op declaredStartDay) }

/-- Whether a UIT code is usable on `onDay` (`declaredStartDay ≤ onDay < expiresExclusive`).
    A declared start or check day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalETransportUitUsableOn (op : ETransportOperation) (declaredStartDay onDay : Day) : Verdict Bool :=
  if declaredStartDay < coveredFrom || onDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else .value ((eTransportUitValidityWindow op declaredStartDay).contains onDay)

/-- Event instant with intra-day ordinal for `OUG 41/2022` Art. 11(1) border/departure cutoff (resolving Div 10). -/
structure TransportInstant where
  day : Day
  orderWithinDay : Nat
deriving DecidableEq, Repr

def TransportInstant.noLater (x y : TransportInstant) : Bool :=
  decide (x.day < y.day || (x.day = y.day && x.orderWithinDay ≤ y.orderWithinDay))

/-- Pre-declaration timeliness under `OUG 41/2022` Art. 11(1): at most 3 calendar days before `declaredStartDay`
    and no later than actual border presentation / import presentation / vehicle departure (`actualCutoff`).
    A declared start or submission before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalETransportPreDeclareTimely (declaredStartDay : Day)
    (submission actualCutoff : TransportInstant) : Verdict Bool :=
  if declaredStartDay < coveredFrom || submission.day < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else .value (decide (declaredStartDay - (eTransportPreDeclareMaxDays : Int) ≤ submission.day) &&
    submission.noLater actualCutoff)

/-- Field category for `OUG 41/2022` Art. 11(5) post-expiry modification (`OUG 129/2024`). -/
inductive ETransportEditField where
  | goodsName
  | characteristics
  | quantity
  | consideration
  | other
deriving DecidableEq, Repr

/-- Post-expiry goods data modification cutoff (`OUG 41/2022` Art. 11(5)): 25th of the calendar month
    following transport completion (`finished`). -/
def eTransportPostExpiryEditDeadline (finished : CivilDate) : Day :=
  let nextMonth := finished.month.plus 1
  ymd nextMonth.year nextMonth.number eTransportPostExpiryEditDayOfMonth

/-- Authoritative `OUG 41/2022` Art. 11(5) post-expiry edit check (resolving Div 10):
    requires `editDay ≥ 2024-11-11` (`OUG 129/2024`), editable goods field (`≠ .other`),
    `declaredStartDay ≤ finished.toDay ≤ editDay`, `expiresExclusive ≤ editDay`, and `editDay ≤ 25th` next month.
    A declared start or edit day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalETransportPostExpiryEdit (op : ETransportOperation) (declaredStartDay : Day)
    (finished : CivilDate) (field : ETransportEditField) (editDay : Day) : Verdict Bool :=
  if declaredStartDay < coveredFrom || editDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else .value <| decide (eTransportOug129PubDay ≤ editDay) &&
  field != .other &&
  decide (declaredStartDay ≤ finished.toDay) &&
  decide (finished.toDay ≤ editDay) &&
  decide (eTransportUitExpiresExclusive op declaredStartDay ≤ editDay) &&
  decide (editDay ≤ eTransportPostExpiryEditDeadline finished)

/-- Offender legal capacity under `OUG 41/2022` Art. 13^1(2)-(4). -/
inductive ETransportOffender where
  | naturalPerson -- PF: 10,000-50,000 lei
  | legalPerson   -- PJ: 20,000-100,000 lei
  | driver        -- Driver: 5,000-10,000 lei
deriving DecidableEq, Repr

/-- Contravention categories under `OUG 41/2022` Art. 13^1(1). -/
inductive ETransportOffense where
  | nonDeclarationArt9              -- Art. 13^1(1)(a) re Art. 9(2)-(3) (eligible for Art. 13^1(9))
  | expiredUitArt11_2               -- Art. 13^1(1)(a) re Art. 11(2)
  | unlawfulUnloadingArt11_4        -- Art. 13^1(1)(a) re Art. 11(4)
  | wrongDeclaredQuantities         -- Art. 13^1(1)(b)
  | updateOrHandoverOrPostStartEdit -- Art. 13^1(1)(c): Art. 8(1^1),(1^3),(2), Art. 11(3), Art. 12
  | driverGpsFailureArt8_3          -- Art. 13^1(1)(d) re Art. 8^3 (GPS suspended through 2025-12-31)
  | driverDocumentsArt10_1          -- Art. 13^1(1)(d) re Art. 10(1) (NEVER suspended)
  | carrierGpsOrHandoverArt8_2      -- Art. 13^1(1)(e): Art. 8^2 (suspended 2024-11-11..2025-03-31 & 2025-04-24..2025-12-31)
deriving DecidableEq, Repr

def ETransportOffense.qualifiesForConfiscation : ETransportOffense → Bool
  | .nonDeclarationArt9 | .expiredUitArt11_2 | .unlawfulUnloadingArt11_4 | .wrongDeclaredQuantities => true
  | _ => false

/-- K3 (`OUG 41/2022` Art. 13^1(1)(a)-(e), (2)-(4)): whether an offence belongs to the driver-only
    `(1)(d)` -> `(4)` (`5,000–10,000 lei`) track rather than the operator PF/PJ track. -/
def ETransportOffense.isDriverOffense : ETransportOffense → Bool
  | .driverGpsFailureArt8_3 | .driverDocumentsArt10_1 => true
  | _ => false

/-- K3 (`OUG 41/2022` Art. 13^1(1),(2)-(4)): driver offences require `.driver`; operator/carrier/user
    offences (`(1)(a),(b),(c),(e)`) require `.naturalPerson` or `.legalPerson` (NEVER `.driver`!). -/
def eTransportRoleCompatible (offense : ETransportOffense) (offender : ETransportOffender) : Bool :=
  if offense.isDriverOffense then offender == .driver
  else offender != .driver

/-- Whether GPS sanctions are suspended on `offenseDay` (`OUG 129/2024` Art. II & `OUG 29/2025` Art. unic). -/
def eTransportGpsSanctionSuspended (offense : ETransportOffense) (offenseDay : Day) : Bool :=
  match offense with
  | .driverGpsFailureArt8_3 =>
      decide (eTransportOug29PubDay ≤ offenseDay && offenseDay ≤ eTransportOug29GpsSuspendEndDay)
  | .carrierGpsOrHandoverArt8_2 =>
      decide (eTransportOug129PubDay ≤ offenseDay && offenseDay ≤ eTransportOug129GpsSuspendEndDay) ||
      decide (eTransportOug29PubDay ≤ offenseDay && offenseDay ≤ eTransportOug29GpsSuspendEndDay)
  | _ => false

/-- Base administrative fine range in lei (`OUG 41/2022` Art. 13^1(2)-(4)). -/
def eTransportBaseFineRange (offender : ETransportOffender) : FineRangeLei :=
  match offender with
  | .naturalPerson => { minLei := 10000, maxLei := 50000 }
  | .legalPerson => { minLei := 20000, maxLei := 100000 }
  | .driver => { minLei := 5000, maxLei := 10000 }

/-- Progressive 12-month confiscation percentage (`OUG 41/2022` Art. 13^1(5)-(8), `OUG 129/2024` / `Legea 102/2025`). -/
def eTransportConfiscationPct : Nat → Nat
  | 0 => 0
  | 1 => 15
  | 2 => 50
  | _ + 3 => 100

/-- K4 (`OUG 41/2022` Art. 13^1(5)-(8), `OUG 129/2024`, `Legea 102/2025`, zero defaults):
    Prior sanctioned `Art. 13^1(1)(a),(b)` offence record storing BOTH commission date (`committedOn`)
    AND sanction date (`sanctionedOn`), because the 12-calendar-month repeat window (`alin. (5)/(8)`)
    is measured strictly from the **prior sanction date** (`prev.sanctionedOn.anniversary`) to the
    **subsequent commission date** (`next.committedOn.toDay`). -/
structure ETransportPriorOffense where
  committedOn : CivilDate
  sanctionedOn : CivilDate
deriving DecidableEq, Repr

/-- Central sanction register history for an operator's prior `Art. 13^1(1)(a),(b)` contraventions
    (`OUG 41/2022` Art. 13^1(5)-(8), `OUG 129/2024` / `Legea 102/2025`, resolving Div 11, B1 & K4):
    ordered chronological list of prior qualifying offence records (`committedOn ≤ sanctionedOn ≤ offenseDay`). -/
abbrev ETransportPriorSanctions := List ETransportPriorOffense

private inductive ETransportStreakStatus where
  | empty
  | firstOnly (anchorSanctionedOn : CivilDate)
  | repeated (count : Nat)
deriving DecidableEq, Repr

private def eTransportAdvanceStreak (st : ETransportStreakStatus) (rec : ETransportPriorOffense) :
    ETransportStreakStatus :=
  match st with
  | .empty => .firstOnly rec.sanctionedOn
  | .firstOnly anchor =>
      if anchor.toDay ≤ rec.committedOn.toDay && rec.committedOn.toDay ≤ anchor.anniversary then
        .repeated 2
      else
        .firstOnly rec.sanctionedOn
  | .repeated count => .repeated (count + 1)

private def eTransportValidateAndFoldGo (offenseDay : Day) :
    Option Day → ETransportStreakStatus → List ETransportPriorOffense → Option ETransportStreakStatus
  | _, st, [] => some st
  | prevSanc, st, rec :: rest =>
      let comm := rec.committedOn.toDay
      let sanc := rec.sanctionedOn.toDay
      if sanc < comm || offenseDay < sanc then none
      else if prevSanc.any (fun p => decide (sanc < p)) then none
      else eTransportValidateAndFoldGo offenseDay (some sanc) (eTransportAdvanceStreak st rec) rest

/-- Computes the effective prior sanction count governing progressive confiscation on `offenseDay`
    under `OUG 41/2022` Art. 13^1(5)-(8) (B1 & K4):
    - Validates `committedOn ≤ sanctionedOn ≤ offenseDay` and non-decreasing `sanctionedOn` chronology
      (returning `none` on invalid/unsorted/future records).
    - Measures the 12-calendar-month window (`alin. (5)` vs `alin. (8)`) strictly from the prior
      **sanction date** (`anchor.anniversary`) to the subsequent **commission date** (`committedOn`).
    - Once a 2nd qualifying offence is committed within 12 months of the 1st sanction (`count ≥ 2`),
      `alin. (6)` (`50%`) and `alin. (7)` (`100%`) apply with NO time limit. -/
def eTransportEffectivePriorCount (prior : ETransportPriorSanctions) (offenseDay : Day) : Option Nat :=
  match eTransportValidateAndFoldGo offenseDay none .empty prior with
  | none => none
  | some .empty => some 0
  | some (.firstOnly anchor) =>
      if offenseDay ≤ anchor.anniversary then some 1 else some 0
  | some (.repeated count) => some count

/-- Split `OUG 41/2022` Art. 13^1(9) accounting exception evidence (zero defaults, resolving Div 11). -/
structure ETransportAccountingEvidence where
  findingAfterCompletion : Bool
  supportingDocumentsInPeriod : Bool
  accountsInPeriodWhereApplicable : Bool
deriving DecidableEq, Repr

/-- Whether the `Art. 13^1(9)` post-transport accounting exception waives complementary confiscation
    (strictly for `Art. 9(2),(3)` non-declaration; administrative fine still applies). -/
def eTransportAccountingExceptionApplies (offense : ETransportOffense)
    (ev : ETransportAccountingEvidence) : Bool :=
  offense == .nonDeclarationArt9 &&
  ev.findingAfterCompletion &&
  ev.supportingDocumentsInPeriod &&
  ev.accountsInPeriodWhereApplicable

/-- Explicit input for RO e-Transport sanction evaluation (zero defaults). -/
structure ETransportSanctionFacts where
  offense : ETransportOffense
  offender : ETransportOffender
  offenseDay : Day
  priorSanctions : ETransportPriorSanctions
  accountingEvidence : ETransportAccountingEvidence
  undeclaredGoodsValueBani : Nat
  constitutesCrime : Bool
deriving DecidableEq, Repr

/-- Complete RO e-Transport sanction output. -/
structure ETransportSanctionResult where
  sanctionSuspended : Bool
  fineRangeLei : FineRangeLei
  confiscationPct : Nat
  confiscationExactBani : Rat
deriving DecidableEq, Repr

/-- Authoritative RO e-Transport sanction evaluator (`OUG 41/2022` Art. 13^1 + `OUG 129/2024` + `OUG 29/2025` +
    `Legea 102/2025`, resolving Div 11):
    - Crime carve-out (`Art. 13^1(1)`) or active GPS suspension → zero contravention sanction.
    - `offenseDay < 2025-01-01` → answers `beforeCoverage 2025-01-01`, before any other fact is read.
    - Driver offenses (`Art. 8^3`, `Art. 10(1)`) → `5,000–10,000 lei`, `0%` confiscation.
    - Non-confiscable offenses or `Art. 13^1(9)` accounting exception → operator fine, `0%` confiscation.
    - Qualifying `(a)`/`(b)` offenses → operator fine + progressive `0/15/50/100%` exact-`Rat` confiscation
      (`alin. (5)`/`(8)` 12-month window for the 2nd offence only; `alin. (6)`/`(7)` unlimited for 3rd/4th+;
      blocking `.outOfScope 131` on unsorted or future register chronology). -/
def evalETransportSanction (inp : ETransportSanctionFacts) : Verdict ETransportSanctionResult :=
  if inp.offenseDay < ymd 2025 1 1 then
    .blocked (.beforeCoverage (ymd 2025 1 1))
  else if !eTransportRoleCompatible inp.offense inp.offender then
    -- K3 (`OUG 41/2022` Art. 13^1(1)(a),(d),(2),(4)): reject incompatible (offenderRole, offense) pairing!
    .blocked (.conflict 1311 1314)
  else if inp.constitutesCrime then
    .value { sanctionSuspended := false, fineRangeLei := { minLei := 0, maxLei := 0 },
             confiscationPct := 0, confiscationExactBani := 0 }
  else if eTransportGpsSanctionSuspended inp.offense inp.offenseDay then
    .value { sanctionSuspended := true, fineRangeLei := { minLei := 0, maxLei := 0 },
             confiscationPct := 0, confiscationExactBani := 0 }
  else if inp.offense.isDriverOffense then
    .value { sanctionSuspended := false, fineRangeLei := eTransportBaseFineRange .driver,
             confiscationPct := 0, confiscationExactBani := 0 }
  else
    let fine := eTransportBaseFineRange inp.offender
    if !inp.offense.qualifiesForConfiscation ||
       eTransportAccountingExceptionApplies inp.offense inp.accountingEvidence then
      .value { sanctionSuspended := false, fineRangeLei := fine,
               confiscationPct := 0, confiscationExactBani := 0 }
    else
      match eTransportEffectivePriorCount inp.priorSanctions inp.offenseDay with
      | none => .blocked (.outOfScope 131)
      | some count =>
          let pct := eTransportConfiscationPct count
          .value { sanctionSuspended := false, fineRangeLei := fine,
                   confiscationPct := pct,
                   confiscationExactBani := percentageExactBani pct inp.undeclaredGoodsValueBani }

/-- One declared RO e-Transport movement (`OUG 41/2022` Art. 9, 13^1): a declared start before `2025-01-01` answers
    `beforeCoverage 2025-01-01` before any other fact; a movement that needs no UIT, or has no offence, carries no
    sanction; otherwise `evalETransportSanction` decides. -/
def evalETransportDeclaration (declaredStartDay : Day) (requiresUit : Bool)
    (offence : Option ETransportSanctionFacts) : Verdict ETransportSanctionResult :=
  let noSanction : ETransportSanctionResult :=
    { sanctionSuspended := false, fineRangeLei := { minLei := 0, maxLei := 0 },
      confiscationPct := 0, confiscationExactBani := 0 }
  if declaredStartDay < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else match requiresUit, offence with
    | true, some inp => evalETransportSanction inp
    | _, _ => .value noSanction

/-!
## 5. Pillar 3 — SAF-T D406 (`OPANAF 1783/2021` + `OPANAF 407/2025` + `CPF Arts. 59^1 & 337^1`)
-/

/-- Full SAF-T D406 rollout cohort taxonomy (`OPANAF 1783/2021` Anexa nr. 5 pct. 1.1, 1.2, 5; resolving Div 13). -/
inductive SaftCohort where
  | largeExisting2021
  | largeNew2022
  | mediumAtEnd2021
  | smallContinuing
  | nonResidentVatOnly
  | formerLargeNowMedium
  | formerLargeNowSmall
  | formerMedium (validatedElection : Option Day)
  | smallPromotedToMediumJan2023
  | largeFinancialInstitution
  | largeAsfAdministratorOrBroker (effective : Day) (afterRef : ymd 2023 1 1 < effective)
deriving DecidableEq, Repr

/-- Statutory reference date for a SAF-T D406 cohort (`Anexa nr. 5` pct. 1.1, 1.2, 5). -/
def saftRolloutDate : SaftCohort → Day
  | .largeExisting2021 => ymd 2022 1 1
  | .largeNew2022 => ymd 2022 7 1
  | .mediumAtEnd2021 | .formerLargeNowMedium | .smallPromotedToMediumJan2023
  | .largeFinancialInstitution => ymd 2023 1 1
  | .largeAsfAdministratorOrBroker d _ => d
  | .smallContinuing | .formerLargeNowSmall | .nonResidentVatOnly => ymd 2025 1 1
  | .formerMedium election =>
      match election with
      | some d => if ymd 2023 1 1 ≤ d && d < ymd 2025 1 1 then d else ymd 2025 1 1
      | none => ymd 2025 1 1

/-- Permanently exempt legal forms under `OPANAF 1783/2021` Anexa nr. 5 pct. 4(a)-(l),(q) (`OPANAF 407/2025`). -/
inductive SaftExemptForm where
  | pfa
  | individualEnterprise
  | familyEnterprise
  | naturalPersonForProfit
  | familyAssociation
  | lawyerPartnershipOrSoleOffice
  | notarialPractice
  | individualMedicalOffice
  | insolvencyPractitioners
  | professionalSoleLimitedLiabilityEnterprise
  | publicInstitution
  | administrativeAuthority
  | otherRegulatedLiberalProfessionOrPractice
deriving DecidableEq, Repr

/-- Entity-type scope under `Anexa nr. 5` pct. 3-4 (conditional classified-info exemption per pct. 4(m), resolving Div 12). -/
inductive SaftFilerForm where
  | listedPt3
  | exemptForm (form : SaftExemptForm)
  | holdsClassifiedInformation (filingWouldRevealIt : Bool)
  | nonprofitOrOtherEntity (keepsDoubleEntry : Bool)
  | otherLegalPerson (mustKeepDoubleEntry : Bool)
deriving DecidableEq, Repr

def SaftFilerForm.isCovered : SaftFilerForm → Bool
  | .listedPt3 => true
  | .exemptForm _ => false
  | .holdsClassifiedInformation reveals => !reveals
  | .nonprofitOrOtherEntity doubleEntry | .otherLegalPerson doubleEntry => doubleEntry

/-- K2 (`OPANAF 1783/2021` Anexa nr. 5 pct. 4(o)-(p), `CPF Art. 101(4^1)-(4^4)`):
    Temporary activity suspension / inactivity registered with ONRC or authorizing body.
    - Effective exemption starts on the **1st of the month following** `inscribedOn` (NEVER covers the
      inscription month itself, `CPF Art. 101(4^1)-(4^2)`!).
    - Ceases on `resumedOn` OR upon reaching the statutory **3-year limit** from `inscribedOn`
      (`CPF Art. 101(4^3)`).
    - Requires `inscribedOn.toDay ≤ endDay ≤ threeYearExpiry` whenever `resumedOn = some endDay`. -/
inductive SaftSuspension where
  | tradeRegister (inscribedOn : CivilDate) (resumedOn : Option Day)
  | authorizingBody (inscribedOn : CivilDate) (resumedOn : Option Day)
deriving DecidableEq, Repr

def SaftSuspension.inscribedOn : SaftSuspension → CivilDate
  | .tradeRegister d _ | .authorizingBody d _ => d

def SaftSuspension.resumedOn : SaftSuspension → Option Day
  | .tradeRegister _ r | .authorizingBody _ r => r

/-- Statutory 3-year cessation day (`CPF Art. 101(4^3)`): 3 calendar years from inscription date. -/
def SaftSuspension.threeYearExpiry (s : SaftSuspension) : Day :=
  let d := s.inscribedOn
  ymd (d.month.year + 3) d.month.number
    (min d.day (daysInMonth (d.month.year + 3) d.month.number))

/-- First day of exemption (`CPF Art. 101(4^1)-(4^2)`): 1st of the calendar month following inscription. -/
def SaftSuspension.effectiveStart (s : SaftSuspension) : Day :=
  let nextM := s.inscribedOn.month.plus 1
  ymd nextM.year nextM.number 1

/-- Exclusive end day of exemption (`CPF Art. 101(4^3)`): `min(resumedOn, threeYearExpiry)`. -/
def SaftSuspension.effectiveEndExcl (s : SaftSuspension) : Day :=
  match s.resumedOn with
  | none => s.threeYearExpiry
  | some endDay => min endDay s.threeYearExpiry

/-- Whether the suspension interval is well-formed (`inscribedOn ≤ resumedOn ≤ threeYearExpiry`). -/
def SaftSuspension.isValid (s : SaftSuspension) : Bool :=
  match s.resumedOn with
  | none => true
  | some endDay => decide (s.inscribedOn.toDay ≤ endDay && endDay ≤ s.threeYearExpiry)

/-- Whether temporary-inactivity filing exemption applies on `d` (`CPF Art. 101(4^1)-(4^3)`). -/
def SaftSuspension.appliesOn (s : SaftSuspension) (d : Day) : Bool :=
  s.isValid && decide (s.effectiveStart ≤ d && d < s.effectiveEndExcl)

/-- Explicit SAF-T taxpayer profile (zero defaults, resolving Divs 12 & 13). -/
structure SaftTaxpayerFacts where
  form : SaftFilerForm
  cohort : SaftCohort
  registrationDay : Day
  alreadyObligedSince : Option Day
  suspension : Option SaftSuspension
deriving DecidableEq, Repr

/-- Effective SAF-T liability start date (`Anexa nr. 5` pct. 1.1(g) & pct. 2):
    new registrations enter on `registrationDay` when later than cohort reference date;
    reclassification never suspends an earlier accrued obligation (`min prior cohortStart`). -/
def saftStartDay (t : SaftTaxpayerFacts) : Day :=
  let cohortStart := saftRolloutDate t.cohort
  max t.registrationDay (match t.alreadyObligedSince with
    | some prior => min prior cohortStart
    | none => cohortStart)

/-- Whether taxpayer `t` is required to file SAF-T D406 on `onDay`. -/
def evalSaftRequiredOn (t : SaftTaxpayerFacts) (onDay : Day) : Bool :=
  t.form.isCovered &&
  decide (saftStartDay t ≤ onDay) &&
  !(t.suspension.any fun s => s.appliesOn onDay)

/-- VAT fiscal periodicity driving D406 filing cadence (`Anexa nr. 4` pct. 2-3). -/
inductive SaftVatPeriodicity where
  | monthly
  | quarterly
  | semiannual
  | annual
  | nonVatRegistered
deriving DecidableEq, Repr

/-- D406 periodic reporting cadence (`Anexa nr. 4` pct. 2-3). -/
inductive SaftCadence where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- Maps VAT fiscal periodicity to D406 filing cadence (`Anexa nr. 4` pct. 2-3). -/
def evalSaftCadenceForVat : SaftVatPeriodicity → SaftCadence
  | .monthly => .monthly
  | .quarterly | .semiannual | .annual | .nonVatRegistered => .quarterly

/-- Regular SAF-T reporting period (month or calendar quarter). -/
inductive SaftReportingPeriod where
  | month (m : CivilMonth)
  | quarter (year : Int) (q : Quarter)
deriving DecidableEq, Repr

def SaftReportingPeriod.startDay : SaftReportingPeriod → Day
  | .month m => ymd m.year m.number 1
  | .quarter y q => ymd y (3 * q.toNat - 2) 1

def SaftReportingPeriod.endMonth : SaftReportingPeriod → CivilMonth
  | .month m => m
  | .quarter y q => ⟨y, 3 * q.toNat, by cases q <;> decide⟩

def SaftReportingPeriod.cadence : SaftReportingPeriod → SaftCadence
  | .month _ => .monthly
  | .quarter _ _ => .quarterly

/-- Raw calendar ordinary D406 deadline: last calendar day of the month following the reporting period
    (`Anexa nr. 4` pct. 1 & 4), before the `CPF Art. 75` / `CPC Art. 181(2)` working-day roll. -/
def saftOrdinaryDeadlineRaw (p : SaftReportingPeriod) : Day :=
  (p.endMonth.plus 1).lastDay

/-- Effective ordinary D406 filing deadline (`Anexa nr. 4` pct. 1 & 4 + `CPF Art. 75` + `CPC Art. 181(2)`):
    rolls the raw month-end calendar deadline off weekends and Romanian public holidays via
    `CpfBridge.evalNextWorkingDayVerdict` (before `2025-01-01` it answers `beforeCoverage`, after `2032-12-31` it blocks). -/
def saftOrdinaryDeadline (p : SaftReportingPeriod) : Verdict Day :=
  evalNextWorkingDayVerdict (saftOrdinaryDeadlineRaw p)

/-- Statutory grace period duration in months (`Anexa nr. 4` pct. 5(1)):
    monthly `6 / 5 / 4 / 3 / 2 / 0`, quarterly `3 / 0`. -/
def saftGraceMonths : SaftCadence → Nat → Nat
  | .monthly, 1 => 6
  | .monthly, 2 => 5
  | .monthly, 3 => 4
  | .monthly, 4 => 3
  | .monthly, 5 => 2
  | .quarterly, 1 => 3
  | _, _ => 0

def saftPeriodIndex (c : SaftCadence) (m : CivilMonth) : Int :=
  match c with
  | .monthly => 12 * m.year + ((m.number - 1 : Nat) : Int)
  | .quarterly => 4 * m.year + (((m.number - 1) / 3 : Nat) : Int)

/-- 1-based ordinal of `p` counted from `firstLiableMonth` (`none` if `p` precedes liability). -/
def saftReportOrdinal (firstLiableMonth : CivilMonth) (p : SaftReportingPeriod) : Option Nat :=
  let delta := saftPeriodIndex p.cadence p.endMonth - saftPeriodIndex p.cadence firstLiableMonth
  if delta < 0 then none else some (delta.toNat + 1)

/-- Effective grace-period deadline for monthly OR quarterly D406 (`Anexa nr. 4` pct. 5(2) + `CPF Art. 75` +
    `CPC Art. 181(2)`, resolving Div 14 & B2): counted from the last day of the reporting period and rolled off
    weekends and Romanian public holidays via `CpfBridge.evalNextWorkingDayVerdict` (blocking outside `2025-2032`). -/
def saftGraceEnd (firstLiableMonth : CivilMonth) (p : SaftReportingPeriod) : Verdict (Option Day) :=
  match saftReportOrdinal firstLiableMonth p with
  | none => .value none
  | some ord =>
      let g := saftGraceMonths p.cadence ord
      if g == 0 then .value none
      else Core.Verdict.bind (evalNextWorkingDayVerdict (p.endMonth.plus g).lastDay) (fun d => .value (some d))

/-- Minimum statutory notice days ANAF must grant for on-request `Stocuri` D406 (`Anexa nr. 4` pct. 1 & 10). -/
def saftInventoryMinNoticeDays : Nat := 30

/-- Covered activity period `[startDay, endDay]` for non-regular D406 filings (`Active` fiscal year /
    `Stocuri` requested stock period; `OPANAF 1783/2021` Anexa 4 pct. 1, 7, 9-10, `CPF Art. 101(4^1)-(4^4)`).
    Zero struct defaults. -/
structure SaftCoveredPeriod where
  startDay : CivilDate
  endDay : CivilDate
deriving DecidableEq, Repr

/-- Whether a `SaftCoveredPeriod` is chronologically well-formed (`startDay ≤ endDay`). -/
def SaftCoveredPeriod.isValid (p : SaftCoveredPeriod) : Bool :=
  decide (p.startDay.toDay ≤ p.endDay.toDay)

/-- D406 section/filing kind (`Anexa nr. 4` pct. 1, 7, 9-10; K2):
    every branch carries its own covered activity period so suspension is ALWAYS checked against the
    covered activity period and NEVER against a later due date! -/
inductive SaftFilingKind where
  | regular (firstLiableMonth : CivilMonth) (period : SaftReportingPeriod)
  | active (coveredPeriod : SaftCoveredPeriod) (annualFinancialStatementsDeadline : Day)
  | inventory (coveredPeriod : SaftCoveredPeriod) (requestAndDeadline : Option (Day × Day))
deriving DecidableEq, Repr

/-- Inclusive covered activity interval `(startDay, endDay)` for any `SaftFilingKind`. -/
def SaftFilingKind.coveredInterval : SaftFilingKind → Day × Day
  | .regular _ period => (period.startDay, period.endMonth.lastDay)
  | .active covered _ => (covered.startDay.toDay, covered.endDay.toDay)
  | .inventory covered _ => (covered.startDay.toDay, covered.endDay.toDay)

/-- Whether the covered activity period carried by a `SaftFilingKind` is well-formed. -/
def SaftFilingKind.coveredPeriodValid : SaftFilingKind → Bool
  | .regular _ _ => true
  | .active covered _ | .inventory covered _ => covered.isValid

/-- Ordinary and optional grace effective (working-day rolled) deadline pair for a D406 filing. -/
structure SaftFilingDates where
  ordinaryDeadline : Day
  graceDeadline : Option Day
deriving DecidableEq, Repr

/-- Resolved schedule for a D406 filing kind. -/
inductive SaftFilingSchedule where
  | noFilingDue
  | dates (d : SaftFilingDates)
  | inventoryRequestUnderThirtyDays
deriving DecidableEq, Repr

inductive SpecialSaftSection where
  | assets (financialStatementsDeadline : Day)
  | inventoryNotRequested
  | inventoryRequested (requestDay deadline : Day)
deriving DecidableEq, Repr

/-- OPANAF 1783/2021, Annex 4 points 1 and 7–10. An already liable filer needs only
    the statement deadline or the notice dates to determine this section's deadline. -/
def evalSaftSectionDeadline (filing : SpecialSaftSection) : Verdict SaftFilingSchedule :=
  match filing with
  | .assets dl =>
      if dl < coveredFrom then .blocked (.beforeCoverage coveredFrom) else
      Core.Verdict.bind (evalNextWorkingDayVerdict dl) (fun effDl =>
        .value (.dates { ordinaryDeadline := effDl, graceDeadline := none }))
  | .inventoryNotRequested => .value .noFilingDue
  | .inventoryRequested requested due =>
      if requested < coveredFrom then .blocked (.beforeCoverage coveredFrom)
      -- Annex 4 names calendar days. At exactly 30 days the elapsed-day and
      -- CPC Art. 181 clear-day readings differ. Do not invent a replacement notice.
      else if due = requested + (saftInventoryMinNoticeDays : Int) then .blocked (.disputed 40630)
      else if requested + (saftInventoryMinNoticeDays : Int) ≤ due then
        Core.Verdict.bind (evalNextWorkingDayVerdict due) (fun effDue =>
          .value (.dates { ordinaryDeadline := effDue, graceDeadline := none }))
      else
        .value .inventoryRequestUnderThirtyDays

/-- Evaluates the effective (`CPF Art. 75` / `CPC Art. 181(2)` working-day rolled) ordinary and grace
    deadlines for regular, `Active`, or `Stocuri` D406 filings (blocking outside `2025-2032`). -/
def evalSaftFilingSchedule : SaftFilingKind → Verdict SaftFilingSchedule
  | .regular first p =>
      if (saftReportOrdinal first p).isSome then
        Core.Verdict.bind (saftOrdinaryDeadline p) (fun ord =>
          Core.Verdict.bind (saftGraceEnd first p) (fun grace =>
            .value (.dates { ordinaryDeadline := ord, graceDeadline := grace })))
      else
        .value .noFilingDue
  | .active _ dl => evalSaftSectionDeadline (.assets dl)
  | .inventory _ none => evalSaftSectionDeadline .inventoryNotRequested
  | .inventory _ (some (requested, due)) =>
      evalSaftSectionDeadline (.inventoryRequested requested due)

/-- `CPF Art. 59^1(3)` 5-working-day validation-error resubmission cure deadline (resolving Div 14 & B2):
    rolls `ordinaryDeadline` via `CPF Art. 75` (`evalNextWorkingDayVerdict`, idempotent if already rolled),
    then advances 5 Romanian working days from that effective deadline within `[2025-01-01, 2032-12-31]`. -/
def evalSaftValidationCureDeadline (ordinaryDeadline : Day) : Verdict Day :=
  Core.Verdict.bind (evalNextWorkingDayVerdict ordinaryDeadline) (fun effDeadline =>
    addWorkingDaysVerdict effDeadline 5)

/-- Anti-reset liability-start check (`Anexa nr. 5` pct. 2): `firstLiableMonth` must contain `saftStartDay t`. -/
def saftMatchesLiabilityStart (t : SaftTaxpayerFacts) : SaftFilingKind → Bool
  | .regular first _ =>
      decide (ymd first.year first.number 1 ≤ saftStartDay t && saftStartDay t ≤ first.lastDay)
  | _ => true

/-- SAF-T contravention category (`Legea nr. 207/2015` CPF Art. 337^1(1)). -/
inductive SaftViolation where
  | compliant
  | nonFiling             -- Art. 337^1(1)(a) & (2)(a): 1,000-5,000 lei
  | incorrectOrIncomplete -- Art. 337^1(1)(b) & (2)(b): 500-1,500 lei
deriving DecidableEq, Repr

/-- Statutory CPF `Art. 337^1(2)` fine band. -/
def saftFineBand : SaftViolation → FineRangeLei
  | .compliant => { minLei := 0, maxLei := 0 }
  | .nonFiling => { minLei := 1000, maxLei := 5000 }
  | .incorrectOrIncomplete => { minLei := 500, maxLei := 1500 }

/-- Explicit input for authoritative SAF-T D406 sanction evaluation (zero defaults, resolving Div 14). -/
structure SaftSanctionFacts where
  taxpayer : SaftTaxpayerFacts
  liabilityDay : Day
  filing : SaftFilingKind
  violation : SaftViolation
  assessedDay : Day
  initialInvalidFiledOn : Option Day -- For CPF Art. 59^1(3) timely initial filing rejected with validation errors
  validFiledOn : Option Day
  correctedBeforeNextDeadline : Bool -- CPF Art. 337^1(3)(a) (applies strictly to incorrectOrIncomplete)
  correctedNonImputableEvent : Bool  -- CPF Art. 337^1(3)(b) (applies strictly to incorrectOrIncomplete)
deriving DecidableEq, Repr

/-- K2 (`CPF Art. 101(4^1)-(4^4)`, `OPANAF 1783/2021` Anexa 4 pct. 1, 7, 9-10, Anexa 5 pct. 4(o)-(p)):
    Checks whether taxpayer `t` is required to file a given `SaftFilingKind` strictly against the
    filing's **covered activity period** `(pStart, pEnd)` across ALL filing kinds (`.regular`, `.active`,
    and `.inventory`) — NEVER against a later filing-deadline `liabilityDay`! Thus a subsequent-month
    suspension (e.g. registered May 1, effective June 1) NEVER erases accrued liability for prior
    regular periods, prior-FY `Active`, or prior-period `Stocuri` even when `liabilityDay = 2026-06-02`. -/
def evalSaftRequiredForFiling (t : SaftTaxpayerFacts) (_liabilityDay : Day) (filing : SaftFilingKind) : Bool :=
  let (pStart, pEnd) := filing.coveredInterval
  let liableStart := max pStart (saftStartDay t)
  filing.coveredPeriodValid &&
  t.form.isCovered &&
  decide (saftStartDay t ≤ pEnd) &&
  !(t.suspension.any fun s => s.appliesOn liableStart && s.appliesOn pEnd)

/-- Authoritative SAF-T D406 sanction evaluator (`OPANAF 1783/2021` Anexa 4 pct. 5, 7, 9-10 & Anexa 5 +
    `CPF Art. 59^1(3)`, `Art. 101(4^1)-(4^4)` & `Art. 337^1`, resolving Divs 12, 13, 14 & K2):
    - A covered activity period ending, or an assessment, before `2025-01-01` → `beforeCoverage 2025-01-01`, first.
    - Invalid suspension interval (`endDay < inscribedOn` or `> 3 years`) or inverted covered period
      (`startDay > endDay`) → `.blocked (.conflict 101 406)`.
    - Evaluates suspension strictly against the **covered activity period** for `.regular`, `.active`,
      AND `.inventory` filings (`CPF Art. 101(4^4)`), so a May 1 suspension (effective June 1) NEVER
      erases April D406, FY2025 `Active`, or April 2026 `Stocuri` liability regardless of `liabilityDay`!
    - Exempt / pre-rollout / fully suspended over the covered activity period → zero fine.
    - Mismatched `firstLiableMonth` (grace-reset attempt) or `Stocuri < 30 days` → `.blocked (.outOfScope 406)`.
    - Open grace/ordinary period (`assessedDay ≤ limit`) or valid filing by `limit` → zero fine.
    - `CPF Art. 59^1(3)` 5-working-day validation cure: if initially transmitted by `ordinaryDeadline` and
      resubmitted valid within 5 working days → zero fine (blocking if `ordinaryDeadline` exits 2025-2032).
    - `CPF Art. 337^1(3)(a)-(b)` correction relief → zero fine STRICTLY for `.incorrectOrIncomplete`
      (*"persoanele care corectează fișierul standard de control fiscal"*). -/
def evalSaftSanction (inp : SaftSanctionFacts) : Verdict FineRangeLei :=
  let zero : FineRangeLei := { minLei := 0, maxLei := 0 }
  if inp.filing.coveredInterval.2 < coveredFrom || inp.assessedDay < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else if inp.taxpayer.suspension.any (fun s => !s.isValid) || !inp.filing.coveredPeriodValid then
    .blocked (.conflict 101 406)
  else if !evalSaftRequiredForFiling inp.taxpayer inp.liabilityDay inp.filing || inp.violation == .compliant then
    .value zero
  else if !saftMatchesLiabilityStart inp.taxpayer inp.filing then
    .blocked (.outOfScope 406)
  else
    Core.Verdict.bind (evalSaftFilingSchedule inp.filing) (fun sched =>
      match sched with
      | .noFilingDue => .value zero
      | .inventoryRequestUnderThirtyDays => .blocked (.outOfScope 406)
      | .dates d =>
          let limit := max d.ordinaryDeadline (d.graceDeadline.getD d.ordinaryDeadline)
          if inp.assessedDay ≤ limit || inp.validFiledOn.any (fun v => decide (v ≤ limit)) then
            .value zero
          else
            let afterArt59Cure : Verdict Bool :=
              match inp.initialInvalidFiledOn, inp.validFiledOn with
              | some dInit, some dValid =>
                  if dInit ≤ d.ordinaryDeadline then
                    Core.Verdict.bind (evalSaftValidationCureDeadline d.ordinaryDeadline)
                      (fun cureLimit => .value (decide (dValid ≤ cureLimit)))
                  else
                    .value false
              | _, _ => .value false
            Core.Verdict.bind afterArt59Cure (fun cured =>
              if cured then
                .value zero
              else if inp.violation == .incorrectOrIncomplete &&
                  (inp.correctedBeforeNextDeadline || inp.correctedNonImputableEvent) then
                .value zero
              else
                .value (saftFineBand inp.violation)))

/-!
## 6. Universal Statutory Invariants
-/

private theorem nextWorkingDayAux_fuel_mono : ∀ (fuel : Nat) (d : Day) (holidays : List Day),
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

private theorem nextWorkingDayAux_mono : ∀ (fuel : Nat) (d1 d2 : Day) (holidays : List Day),
    d1 ≤ d2 → nextWorkingDayAux fuel d1 holidays ≤ nextWorkingDayAux fuel d2 holidays
  | 0, _, _, _, h => by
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

/-- Universal monotonicity of `nextWorkingDay`. -/
theorem nextWorkingDay_mono (d1 d2 : Day) (holidays : List Day) (h : d1 ≤ d2) :
    nextWorkingDay d1 holidays ≤ nextWorkingDay d2 holidays :=
  nextWorkingDayAux_mono (2 * holidays.length + 7) d1 d2 holidays h

/-- Universal lower bound: advancing by `n` working days moves forward by at least `n` calendar days. -/
theorem addWorkingDays_ge (n : Nat) (d : Day) (holidays : List Day) :
    d + (n : Int) ≤ addWorkingDays d n holidays :=
  Procedure.CpfBridge.addWorkingDays_ge n d holidays

/-- Universal monotonicity: `d1 ≤ d2 → addWorkingDays d1 n ≤ addWorkingDays d2 n`. -/
theorem addWorkingDays_mono : ∀ (n : Nat) (d1 d2 : Day) (holidays : List Day),
    d1 ≤ d2 → addWorkingDays d1 n holidays ≤ addWorkingDays d2 n holidays
  | 0, _, _, _, h => by simp only [addWorkingDays]; exact h
  | k + 1, d1, d2, holidays, h => by
      simp only [addWorkingDays]
      exact addWorkingDays_mono k (nextWorkingDay (d1 + 1) holidays)
        (nextWorkingDay (d2 + 1) holidays) holidays
        (nextWorkingDay_mono (d1 + 1) (d2 + 1) holidays (by grind))

/-- Universal lower guard: a start before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
theorem addWorkingDaysVerdict_before_coverage (d : Day) (n : Nat) (h : d < holidayTableMinDay) :
    addWorkingDaysVerdict d n = .blocked (.beforeCoverage holidayTableMinDay) :=
  Procedure.CpfBridge.addWorkingDaysVerdict_before_coverage d n roHolidaysFullSpan h

/-- Universal range guard: spilling past `2032-12-31` blocks even if `d ≤ 2032-12-31`. -/
theorem addWorkingDaysVerdict_blocked_overflow_2032 (d : Day) (n : Nat)
    (hd : holidayTableMinDay ≤ d) (h : holidayTableMaxDay < d + (n : Int)) :
    addWorkingDaysVerdict d n = .blocked (.missing [.historicalText 139 1]) :=
  Procedure.CpfBridge.addWorkingDaysVerdict_blocked_overflow_2032 d n roHolidaysFullSpan hd h

/-- Universal 5-working-day vs 5-calendar-day invariant (`OUG 89/2025` eff. `2026-01-01`):
    whenever a RO e-Factura deadline resolves to `res`, it is NEVER earlier than `min issued cap + 5` calendar days. -/
theorem eFactura_2026_working_days_ge_calendar_days (issued cap res : Day)
    (h2026 : eFacturaOug89EffDay ≤ issued)
    (hval : evalEFacturaDeadline issued cap = .value res) :
    min issued cap + 5 ≤ res := by
  have _ := h2026
  unfold evalEFacturaDeadline at hval
  dsimp only at hval
  split at hval
  · cases hval
  · split at hval
    · cases hval
    · unfold addWorkingDaysVerdict Procedure.CpfBridge.addWorkingDaysVerdict at hval
      dsimp only at hval
      split at hval
      · cases hval
      · injection hval with hres
        subst hres
        exact Procedure.CpfBridge.addWorkingDays_ge eFacturaWorkingDaysDeadline (min issued cap) roHolidaysFullSpan

/-- Universal pre-2026 RO e-Factura provenance guard (`OUG 120/2021` Art. 10(7), closing M2):
    any anchor before `2026-01-01` (`OUG 89/2025` effective date) answers `beforeCoverage 2026-01-01`,
    the first day the only stored wording governs. -/
theorem eFactura_pre2026_deadline_blocked (issued cap : Day)
    (hpre : min issued cap < eFacturaOug89EffDay) :
    evalEFacturaDeadline issued cap = .blocked (.beforeCoverage eFacturaOug89EffDay) := by
  unfold evalEFacturaDeadline
  simp [hpre]

/-- Universal RO e-Factura guard: `Art. 6` classified contracts are ALWAYS `.outside`. -/
theorem eFactura_classified_always_outside (i : EFacturaInvoiceFacts)
    (h : i.classifiedOrSpecialSecurityContract = true) :
    evalEFacturaScope i = .outside := by
  unfold evalEFacturaScope baseRelationshipScope
  cases hr : i.relationship <;> simp [h, EFacturaScope.isMandatory]

/-- Universal RO e-Factura late-fine tier ordering & monthly-unit collapse (`OUG 120/2021` Art. 13^2(1)(c),(d) & (3)). -/
theorem eFactura_lateFine_tier_ordering_and_monthly_unit
    (offense : EFacturaLateOffense) (sz : EFacturaTaxpayerSize) (m : CivilMonth) (n : Nat) :
    (eFacturaLateFineRange .naturalPerson = eFacturaLateFineRange .otherLegalPerson) ∧
    (eFacturaLateFineRange .otherLegalPerson).maxLei ≤ (eFacturaLateFineRange .mediumLegalPerson).minLei ∧
    (eFacturaLateFineRange .mediumLegalPerson).maxLei ≤ (eFacturaLateFineRange .largeLegalPerson).minLei ∧
    (eFacturaLateFineRange sz).minLei ≤ (eFacturaLateFineRange sz).maxLei ∧
    evalEFacturaLateMonthFine offense sz m (n + 1) false =
      evalEFacturaLateMonthFine offense sz m 1 false := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · cases sz <;> decide +kernel
  · unfold evalEFacturaLateMonthFine
    simp

/-- Universal RO e-Factura enforcement-organ fine linear scaling (`OUG 120/2021` Art. 13^2(3^1)). -/
theorem eFactura_enforcement_b2b_linear (d : Day) (k : Nat) (h : ymd 2025 1 1 ≤ d) :
    evalEFacturaEnforcementFine .b2bEstablished d k false =
      .value { minLei := 5000 * k, maxLei := 10000 * k } := by
  have hcov : ¬ d < coveredFrom := Int.not_lt.mpr h
  have hb2b : eFacturaB2BMandatoryDay ≤ d := Int.le_trans (by decide) h
  unfold evalEFacturaEnforcementFine
  simp [hcov, hb2b]

/-- Universal RO e-Factura 15% exact-`Rat` non-negativity and `Art. 13^2(1)(b)` unrecorded-buyer immunity. -/
theorem eFactura_offSystem_unrecorded_buyer_zero (i : EFacturaInvoiceFacts) (total : Nat) (crime : Bool)
    (h : ymd 2025 1 1 ≤ i.issued) :
    evalEFacturaOffSystemFineBani
      { invoice := i, conduct := .buyerReceivedOutsideSystem false,
        invoiceTotalBani := total, constitutesCrime := crime } = .value 0 := by
  have hcov : ¬ i.issued < coveredFrom := Int.not_lt.mpr h
  unfold evalEFacturaOffSystemFineBani
  simp [hcov]

/-- Universal RO e-Transport strict `>` boundary iff (`OPANAF/OAVR 1337/1268/2024` Art. 1(4)). -/
theorem eTransport_threshold_iff (mmta grossGrams valueBani : Nat) :
    eTransportMeetsThreshold mmta grossGrams valueBani = true ↔
      2500 ≤ mmta ∧ (500000 < grossGrams ∨ 1000000 < valueBani) := by
  unfold eTransportMeetsThreshold eTransportMmtaMinKg eTransportGrossWeightGtGrams
    eTransportValueExclVatGtBani eTransportWeightGtKg eTransportValueGtLei
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- Universal RO e-Transport strict boundary: `MMTA < 2,500 kg` OR `(≤ 500,000 g ∧ ≤ 1,000,000 bani)` NEVER triggers. -/
theorem eTransport_strict_boundary_below_never_triggers (mmta grossGrams valueBani : Nat)
    (h : mmta < 2500 ∨ (grossGrams ≤ 500000 ∧ valueBani ≤ 1000000)) :
    eTransportMeetsThreshold mmta grossGrams valueBani = false := by
  cases hval : eTransportMeetsThreshold mmta grossGrams valueBani with
  | false => rfl
  | true =>
      have ht := (eTransport_threshold_iff mmta grossGrams valueBani).mp hval
      omega

/-- Universal monotonicity of the RO e-Transport threshold predicate. -/
theorem eTransport_threshold_monotone (m1 m2 g1 g2 v1 v2 : Nat)
    (hm : m1 ≤ m2) (hg : g1 ≤ g2) (hv : v1 ≤ v2)
    (ht : eTransportMeetsThreshold m1 g1 v1 = true) :
    eTransportMeetsThreshold m2 g2 v2 = true := by
  rw [eTransport_threshold_iff] at ht ⊢
  omega

/-- Universal RO e-Transport Art. 16 exemptions ALWAYS disable UIT regardless of operation. -/
theorem eTransport_art16_exempt_never_requires_uit (mmta : Nat) (c : ETransportConsignmentFacts)
    (h : c.exemption = .diplomaticNatoClassified ∨ c.exemption = .exciseEmcs ∨ c.exemption = .postalParcels) :
    evalETransportRequiresUit mmta c = false := by
  unfold evalETransportRequiresUit ETransportExemption.exemptsOperation
  rcases h with h1 | h1 | h1 <;> simp [h1]

/-- Universal RO e-Transport UIT validity is always exactly 5 or 15 calendar days, and expiry day is never usable. -/
theorem eTransport_uit_validity_5_or_15_and_expiry_exclusive (op : ETransportOperation) (d : Day) :
    (eTransportUitValidityDays op = 5 ∨ eTransportUitValidityDays op = 15) ∧
    evalETransportUitUsableOn op d (eTransportUitExpiresExclusive op d) ≠ .value true := by
  constructor
  · cases op <;> simp [eTransportUitValidityDays, eTransportUitStandardDays, eTransportUitExtendedDays]
  · unfold evalETransportUitUsableOn eTransportUitValidityWindow Window.contains
    split <;> simp

/-- Universal progressive confiscation monotonicity (`OUG 41/2022` Art. 13^1(5)-(7)): `0 ≤ 15 ≤ 50 ≤ 100` and bounded by 100%. -/
theorem eTransport_confiscation_monotone (p1 p2 : Nat) (h : p1 ≤ p2) :
    eTransportConfiscationPct p1 ≤ eTransportConfiscationPct p2 ∧
    eTransportConfiscationPct p2 ≤ 100 := by
  match p1, p2 with
  | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3
  | 1, 1 | 1, 2 | 1, _ + 3
  | 2, 2 | 2, _ + 3
  | _ + 3, _ + 3 => simp [eTransportConfiscationPct]
  | 1, 0 | 2, 0 | 2, 1 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => omega

private theorem eTransportValidateAndFoldGo_repeated :
    ∀ (rest : List ETransportPriorOffense) (offenseDay : Day) (prev : Option Day) (k : Nat)
      (st : ETransportStreakStatus),
      eTransportValidateAndFoldGo offenseDay prev (.repeated k) rest = some st →
      st = .repeated (k + rest.length)
  | [], _, _, k, st, h => by
      simp only [eTransportValidateAndFoldGo, Option.some.injEq] at h
      subst h
      simp
  | rec :: rest, offenseDay, prev, k, st, h => by
      simp only [eTransportValidateAndFoldGo] at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [eTransportAdvanceStreak] at h
          have ih := eTransportValidateAndFoldGo_repeated rest offenseDay (some rec.sanctionedOn.toDay) (k + 1) st h
          rw [ih]
          congr 1
          simp only [List.length_cons]
          omega

/-- Universal `OUG 41/2022` Art. 13^1(6)-(7) non-reset invariant (closing B1 & K4):
    once a 2nd qualifying offence was committed within 12 months of the 1st sanction
    (`d1.sanctionedOn.toDay ≤ d2.committedOn.toDay ∧ d2.committedOn.toDay ≤ d1.sanctionedOn.anniversary`),
    any valid chronological continuation `d1 :: d2 :: rest` resolves to `some (2 + rest.length)`
    with NO time limit (yielding `50%` for 3rd offence and `100%` for 4th+ regardless of `offenseDay`). -/
theorem eTransport_repeat_no_time_limit_after_second
    (d1 d2 : ETransportPriorOffense) (rest : List ETransportPriorOffense) (offenseDay : Day)
    (h12 : d1.sanctionedOn.toDay ≤ d2.committedOn.toDay ∧ d2.committedOn.toDay ≤ d1.sanctionedOn.anniversary)
    (hvalid : (eTransportEffectivePriorCount (d1 :: d2 :: rest) offenseDay).isSome = true) :
    eTransportEffectivePriorCount (d1 :: d2 :: rest) offenseDay = some (2 + rest.length) := by
  unfold eTransportEffectivePriorCount at hvalid ⊢
  cases hfold : eTransportValidateAndFoldGo offenseDay none .empty (d1 :: d2 :: rest) with
  | none =>
      rw [hfold] at hvalid
      cases hvalid
  | some st =>
      simp only [eTransportValidateAndFoldGo, Option.any_none, Bool.false_eq_true, ↓reduceIte,
        eTransportAdvanceStreak] at hfold
      split at hfold
      · cases hfold
      · split at hfold
        · cases hfold
        · split at hfold
          · cases hfold
          · have hcond : (decide (d1.sanctionedOn.toDay ≤ d2.committedOn.toDay) &&
                decide (d2.committedOn.toDay ≤ d1.sanctionedOn.anniversary)) = true := by
              simp [h12.1, h12.2]
            simp only [hcond, ↓reduceIte] at hfold
            have hst := eTransportValidateAndFoldGo_repeated rest offenseDay (some d2.sanctionedOn.toDay) 2 st hfold
            rw [hst]

/-- Universal `OUG 41/2022` Art. 13^1(9) accounting exception: eliminates confiscation for `Art. 9` non-declaration
    by a liable operator (`offender ≠ .driver`, K3) on `offenseDay ≥ 2025-01-01` regardless of prior offenses,
    while preserving the operator fine. -/
theorem eTransport_accounting_exception_zeros_confiscation
    (offender : ETransportOffender) (hRole : offender ≠ .driver)
    (d : Day) (prior : ETransportPriorSanctions) (val : Nat)
    (hday : ymd 2025 1 1 ≤ d) :
    evalETransportSanction
      { offense := .nonDeclarationArt9, offender := offender, offenseDay := d,
        priorSanctions := prior, accountingEvidence := ⟨true, true, true⟩,
        undeclaredGoodsValueBani := val, constitutesCrime := false } =
    .value { sanctionSuspended := false, fineRangeLei := eTransportBaseFineRange offender,
             confiscationPct := 0, confiscationExactBani := 0 } := by
  have hnotlt : ¬(d < ymd 2025 1 1) := Int.not_lt.mpr hday
  have hcompat : eTransportRoleCompatible .nonDeclarationArt9 offender = true := by
    cases offender with
    | driver => exact absurd rfl hRole
    | naturalPerson | legalPerson => rfl
  unfold evalETransportSanction
  simp [hcompat, hnotlt, eTransportGpsSanctionSuspended, ETransportOffense.isDriverOffense,
    ETransportOffense.qualifiesForConfiscation, eTransportAccountingExceptionApplies]

/-- Universal `OUG 29/2025` GPS suspension expiry: from `2026-01-01`, NO RO e-Transport GPS sanction is suspended;
    driver document presentation (`Art. 10(1)`) was NEVER suspended. -/
theorem eTransport_gps_active_2026_and_documents_never_suspended
    (offense : ETransportOffense) (d : Day) (h2026 : evalETransportGpsSanctionsActiveDay ≤ d) :
    eTransportGpsSanctionSuspended offense d = false ∧
    eTransportGpsSanctionSuspended .driverDocumentsArt10_1 d = false := by
  have h1 : eTransportOug129GpsSuspendEndDay < evalETransportGpsSanctionsActiveDay := by decide +kernel
  have h2 : eTransportOug29GpsSuspendEndDay < evalETransportGpsSanctionsActiveDay := by decide +kernel
  refine ⟨?_, rfl⟩
  cases offense <;>
    unfold eTransportGpsSanctionSuspended <;>
    simp <;> grind

/-- Universal `OUG 41/2022` Art. 13^1(2)-(3): PJ fine bounds are exactly double PF fine bounds. -/
theorem eTransport_pj_double_pf :
    (eTransportBaseFineRange .legalPerson).minLei = 2 * (eTransportBaseFineRange .naturalPerson).minLei ∧
    (eTransportBaseFineRange .legalPerson).maxLei = 2 * (eTransportBaseFineRange .naturalPerson).maxLei := by
  decide +kernel

/-- Universal SAF-T exempt-form invariant (`OPANAF 1783/2021` Anexa 5 pct. 4): exempt legal forms are never required. -/
theorem saft_exempt_form_never_required (f : SaftExemptForm) (t : SaftTaxpayerFacts) (d : Day) :
    evalSaftRequiredOn { t with form := .exemptForm f } d = false := by
  simp [evalSaftRequiredOn, SaftFilerForm.isCovered]

/-- Universal SAF-T VAT cadence invariant (`Anexa nr. 4` pct. 2-3): monthly D406 iff monthly VAT. -/
theorem saft_monthly_iff_monthly_vat (v : SaftVatPeriodicity) :
    evalSaftCadenceForVat v = .monthly ↔ v = .monthly := by
  cases v <;> simp [evalSaftCadenceForVat]

/-- Universal SAF-T grace exhaustion (`Anexa nr. 4` pct. 5(1)): zero grace after 5th month and after 1st quarter. -/
theorem saft_no_grace_after_windows (n : Nat) :
    saftGraceMonths .monthly (n + 6) = 0 ∧ saftGraceMonths .quarterly (n + 2) = 0 :=
  ⟨rfl, rfl⟩

/-- Universal SAF-T ordinary deadline working-day roll lower bound (`CPF Art. 75` + `CPC Art. 181(2)`, closing B2):
    whenever `saftOrdinaryDeadline p` resolves to `d`, `d` is never earlier than the raw month-end calendar deadline. -/
theorem saft_ordinary_deadline_ge_raw (p : SaftReportingPeriod) (d : Day)
    (hval : saftOrdinaryDeadline p = .value d) :
    saftOrdinaryDeadlineRaw p ≤ d := by
  unfold saftOrdinaryDeadline evalNextWorkingDayVerdict at hval
  dsimp only at hval
  split at hval
  · cases hval
  · injection hval with hd
    subst hd
    exact nextWorkingDay_ge (saftOrdinaryDeadlineRaw p) roHolidaysFullSpan

/-- Universal SAF-T monthly grace alignment (`Anexa nr. 4` pct. 5(1)-(2) + `CPF Art. 75`): all 5 initial monthly
    reports share the EXACT same rolled grace verdict `evalNextWorkingDayVerdict (first.plus 6).lastDay`. -/
theorem saft_monthly_grace_all_five_align (first : CivilMonth) :
    let target := verdictBind (evalNextWorkingDayVerdict (first.plus 6).lastDay) (fun d => .value (some d))
    saftGraceEnd first (.month first) = target ∧
    saftGraceEnd first (.month (first.plus 1)) = target ∧
    saftGraceEnd first (.month (first.plus 2)) = target ∧
    saftGraceEnd first (.month (first.plus 3)) = target ∧
    saftGraceEnd first (.month (first.plus 4)) = target := by
  have hplus_idx : ∀ (m : CivilMonth) (k : Nat),
      saftPeriodIndex .monthly (m.plus k) = saftPeriodIndex .monthly m + (k : Int) := by
    intro m k
    unfold saftPeriodIndex CivilMonth.plus
    dsimp only
    have h1 := m.valid.1
    have h2 := m.valid.2
    omega
  have hplus_assoc : ∀ (m : CivilMonth) (a b : Nat),
      (m.plus a).plus b = m.plus (a + b) := by
    intro m a b
    cases m with
    | mk y num hv =>
        unfold CivilMonth.plus
        simp only [CivilMonth.mk.injEq]
        have h1 := hv.1
        have h2 := hv.2
        have hsub : (num - 1 + a) % 12 + 1 - 1 = (num - 1 + a) % 12 := by omega
        rw [hsub]
        constructor <;> omega
  have hstep : ∀ (off g : Nat), off + g = 6 → saftGraceMonths .monthly (off + 1) = g → 0 < g →
      saftGraceEnd first (.month (first.plus off)) =
        Core.Verdict.bind (evalNextWorkingDayVerdict (first.plus 6).lastDay) (fun d => .value (some d)) := by
    intro off g hsum hg hpos
    unfold saftGraceEnd saftReportOrdinal SaftReportingPeriod.endMonth SaftReportingPeriod.cadence
    rw [hplus_idx first off]
    have hdiff : saftPeriodIndex .monthly first + (off : Int) - saftPeriodIndex .monthly first = (off : Int) := by
      omega
    rw [hdiff]
    have hnotneg : ¬((off : Int) < 0) := by omega
    have htoNat : (off : Int).toNat = off := by omega
    have hne : (g == 0) = false := by
      cases g with
      | zero => omega
      | succ _ => rfl
    simp only [hnotneg, ↓reduceIte, htoNat, hg, hne, Bool.false_eq_true]
    rw [hplus_assoc first off g, hsum]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 : first.plus 0 = first := by
      cases first with
      | mk y num hv =>
          unfold CivilMonth.plus
          simp only [CivilMonth.mk.injEq]
          have h1 := hv.1
          have h2 := hv.2
          constructor <;> omega
    have hres := hstep 0 6 rfl rfl (by omega)
    rw [h0] at hres
    exact hres
  · exact hstep 1 5 rfl rfl (by omega)
  · exact hstep 2 4 rfl rfl (by omega)
  · exact hstep 3 3 rfl rfl (by omega)
  · exact hstep 4 2 rfl rfl (by omega)

/-- Universal SAF-T grace zero-fine invariant (`OPANAF 1783/2021` Anexa 4 pct. 5(3) + `CPF Art. 75`):
    while the rolled grace period is open (`assessedDay ≤ grace`) OR when a valid D406 is filed by `grace`,
    CPF `Art. 337^1` fine is ALWAYS zero. -/
theorem saft_grace_zero_fine_invariant (inp : SaftSanctionFacts) (ord grace : Day)
    (hsusp : inp.taxpayer.suspension.any (fun s => !s.isValid) = false)
    (hsched : evalSaftFilingSchedule inp.filing = .value (.dates ⟨ord, some grace⟩))
    (hstart : saftMatchesLiabilityStart inp.taxpayer inp.filing = true)
    (hgrace : inp.assessedDay ≤ grace ∨ inp.validFiledOn.any (fun v => decide (v ≤ grace)) = true)
    (hend : ymd 2025 1 1 ≤ inp.filing.coveredInterval.2) (hassessed : ymd 2025 1 1 ≤ inp.assessedDay) :
    evalSaftSanction inp = .value { minLei := 0, maxLei := 0 } := by
  have hn1 : ¬ inp.filing.coveredInterval.2 < coveredFrom := Int.not_lt.mpr hend
  have hn2 : ¬ inp.assessedDay < coveredFrom := Int.not_lt.mpr hassessed
  have hcov : inp.filing.coveredPeriodValid = true := by
    cases hf : inp.filing with
    | regular _ _ => rfl
    | active _ dl =>
        rw [hf] at hsched
        simp only [evalSaftFilingSchedule, evalSaftSectionDeadline] at hsched
        split at hsched
        · simp at hsched
        cases hnv : evalNextWorkingDayVerdict dl <;> simp [hnv, Core.Verdict.bind] at hsched
    | inventory _ reqOpt =>
        rw [hf] at hsched
        cases reqOpt with
        | none => simp [evalSaftFilingSchedule, evalSaftSectionDeadline] at hsched
        | some rd =>
            rcases rd with ⟨req, due⟩
            simp only [evalSaftFilingSchedule, evalSaftSectionDeadline] at hsched
            split at hsched
            · simp at hsched
            split at hsched
            · simp at hsched
            split at hsched
            · cases hnv : evalNextWorkingDayVerdict due <;> simp [hnv, Core.Verdict.bind] at hsched
            · simp at hsched
  unfold evalSaftSanction
  simp only [hn1, hn2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  simp only [hsusp, hcov, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hskip : !evalSaftRequiredForFiling inp.taxpayer inp.liabilityDay inp.filing || inp.violation == .compliant
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hstart, Bool.not_true, hsched, Core.Verdict.bind,
      Option.getD_some]
    have hmax : grace ≤ max ord grace := Int.le_max_right ord grace
    rcases hgrace with ha | hv
    · have hle : inp.assessedDay ≤ max ord grace := Int.le_trans ha hmax
      simp [hle]
    · cases hfv : inp.validFiledOn with
      | none => simp [hfv] at hv
      | some v =>
          simp only [hfv, Option.any_some, decide_eq_true_eq] at hv ⊢
          have hle : v ≤ max ord grace := Int.le_trans hv hmax
          simp [hle]

/-- Universal K2 invariant (`CPF Art. 101(4^4)`, `OPANAF 1783/2021` Anexa 4 pct. 1, 7, 9-10):
    `evalSaftSanction` is strictly independent of `liabilityDay` across ALL filing kinds
    (`.regular`, `.active`, `.inventory`) because liability & suspension are always checked against
    the filing's covered activity period! -/
theorem saft_sanction_independent_of_liabilityDay (inp : SaftSanctionFacts) (d1 d2 : Day) :
    evalSaftSanction { inp with liabilityDay := d1 } =
      evalSaftSanction { inp with liabilityDay := d2 } := by
  rfl

/-- Universal SAF-T `Stocuri` 30-day statutory floor (`Anexa nr. 4` pct. 10) with `CPF Art. 75` working-day roll. -/
theorem saft_inventory_30_day_floor_iff (covered : SaftCoveredPeriod) (req due : Day) (hreq : ymd 2025 1 1 ≤ req) :
    evalSaftFilingSchedule (.inventory covered (some (req, due))) = .value .inventoryRequestUnderThirtyDays ↔
      due < req + 30 := by
  have hn : ¬ req < coveredFrom := Int.not_lt.mpr hreq
  simp only [evalSaftFilingSchedule, evalSaftSectionDeadline, saftInventoryMinNoticeDays, hn, ↓reduceIte]
  by_cases eq : due = req + ((30 : Nat) : Int)
  · simp [eq]
  simp only [eq, ↓reduceIte]
  by_cases h : req + ((30 : Nat) : Int) ≤ due
  · have hnotlt : ¬(due < req + 30) := by grind
    simp only [h, ↓reduceIte, hnotlt, iff_false]
    unfold evalNextWorkingDayVerdict
    dsimp only
    split <;> simp [Core.Verdict.bind]
  · have hlt : due < req + 30 := by grind
    have hnotle : ¬(req + 30 ≤ due) := by grind
    simp [hnotle, hlt]

/-!
## 7. Concrete `decide +kernel` Divergence-Resolution Regressions (`Div 1` .. `Div 14`)
-/

private def ordinaryParty : EFacturaParty :=
  { diplomaticOrInternationalArt294 := false
    foreignCulturalInstitute := false
    nonprofit := none
    vatRegisteredArt316 := true
    naturalPersonFarmerArt315_1 := false
    registry := .neither }

private def baseInvoice (rel : EFacturaRelationship) (d : Day) : EFacturaInvoiceFacts :=
  { issued := d
    relationship := rel
    issuerRole := .supplier
    issuerEstablishedInRo := true
    placeOfSupplyInRo := true
    classifiedOrSpecialSecurityContract := false
    supplierId := .other
    seller := ordinaryParty
    buyer := ordinaryParty
    document := .invoice
    supply := .ordinary }

/-- Regressions for **Div 1** & **Div 2**: pinned 2026+ 5-working-day cap (`2026-01-05` / cap `2026-01-01` → `2026-01-13`),
    pre-`2026-01-01` deadline provenance block (`M2`), holiday skips (New Year & Orthodox Easter 2026), 2032 overflow block,
    and 3-stage CNP supplier timeline (`2026-01-20` historical, `2026-02-10` OG 6/2026 outside eff. `2026-02-02` without
    caller flag (`M1`), `2026-06-01` elective, `Art. 10(1^1)` always mandatory). -/
theorem checks_div01_div02 :
    -- Div 1: deadlines & guards
    evalEFacturaDeadline (ymd 2024 6 20) (ymd 2024 6 20) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalEFacturaDeadline (ymd 2025 12 31) (ymd 2026 1 15) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalEFacturaDeadline (ymd 2026 1 5) (ymd 2026 1 1) = .value (ymd 2026 1 13) ∧
    evalEFacturaDeadline (ymd 2026 4 6) (ymd 2026 4 15) = .value (ymd 2026 4 15) ∧
    evalEFacturaDeadline (ymd 2032 12 28) (ymd 2032 12 31) = .blocked (.missing [.historicalText 139 1]) ∧
    -- Div 2: CNP timeline & Art. 10(1^1) exclusion
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 1 20) with supplierId := .cnp } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 2 10) with supplierId := .cnp } =
      .outside ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 6 1) with supplierId := .cnp } =
      .elective ∧
    evalEFacturaScope { baseInvoice .b2bNonEstablishedRoVat (ymd 2026 6 15) with supplierId := .cnp } =
      .mandatoryBySupplier := by
  decide +kernel

/-- Regressions for **Div 3**, **Div 4**, & **Div 5**: farmer & cultural-institute `Legea 88/2026` cutover,
    NGO buyer registry check (`Art. 10^6(6)`), RO-to-RO export mandatory (`Art. 10(1)`), B2G without `placeOfSupplyRo`,
    and `OUG 138/2024` non-receipt simplified invoices. -/
theorem checks_div03_div04_div05 :
    let farmer := { ordinaryParty with naturalPersonFarmerArt315_1 := true }
    let cultural := { ordinaryParty with foreignCulturalInstitute := true }
    let ngo := { ordinaryParty with nonprofit := some .associationOrFoundationOg26, vatRegisteredArt316 := false }
    -- Div 3: farmers, cultural institutes, asymmetric buyer registry
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2025 10 1) with seller := farmer } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 6 1) with seller := farmer } =
      .elective ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2025 10 1) with seller := cultural } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 6 1) with seller := cultural } =
      .elective ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2025 8 1) with buyer := ngo } =
      .outside ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2025 8 1) with
      buyer := { ngo with registry := .mandatory } } = .mandatoryBySupplier ∧
    -- Div 4: domestic export mandatory & B2G independent of placeOfSupplyRo
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 6 1) with supply := .exportGoods } =
      .mandatoryBySupplier ∧
    evalEFacturaScope { baseInvoice .b2g (ymd 2026 6 1) with placeOfSupplyInRo := false } =
      .mandatoryBySupplier ∧
    -- Div 5: OUG 138/2024 non-receipt simplified invoices & pre-2024-07-01 historical guard
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2024 6 15) with document := .invoice } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2024 12 1) with document := .otherSimplifiedInvoice } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2025 1 1) with document := .otherSimplifiedInvoice } =
      .mandatoryBySupplier := by
  decide +kernel

/-- Regressions for **Div 6** & **Div 7**: `Art. 13^2(1)(a),(b)` 15% exact-`Rat` fine with cumulative recording,
    `Art. 10(1^1)` exclusion, `Art. 10^2` enforcement-organ scope & `2024-07-01` guard, `Art. 13^1(2)` B2G 500-1,000 lei,
    `Art. 10^1(4)` separate delivery carve-out, and `Art. 13^3` OG 2/2001 half-minimum facility. -/
theorem checks_div06_div07 :
    let inv := baseInvoice .b2bEstablished (ymd 2026 6 1)
    evalEFacturaOffSystemFineBani ⟨inv, .buyerReceivedOutsideSystem false, 10001, false⟩ = .value 0 ∧
    evalEFacturaOffSystemFineBani ⟨inv, .buyerReceivedOutsideSystem true, 10001, false⟩ =
      .value ((30003 : Rat) / 20) ∧
    evalEFacturaOffSystemFineBani
      ⟨{ inv with relationship := .b2bNonEstablishedRoVat }, .issuerFailedArt10_1, 10001, false⟩ = .value 0 ∧
    evalEFacturaOffSystemFineBani
      ⟨{ inv with issuerRole := .enforcementOrganForSupplier }, .issuerFailedArt10_1, 10001, false⟩ = .value 0 ∧
    evalEFacturaB2gIllegalPaymentFine (ymd 2026 6 1) false = .value { minLei := 500, maxLei := 1000 } ∧
    evalEFacturaB2gIllegalPaymentFine (ymd 2026 6 1) true = .value { minLei := 0, maxLei := 0 } ∧
    evalEFacturaEnforcementFine .b2bEstablished (ymd 2024 6 15) 1 false = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalEFacturaEnforcementFine .b2bNonEstablishedRoVat (ymd 2026 3 15) 1 false = .value { minLei := 0, maxLei := 0 } ∧
    evalEFacturaScope { baseInvoice .b2bNonEstablishedRoVat (ymd 2026 3 15) with
      issuerRole := .enforcementOrganForSupplier } = .mandatoryBySupplier ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 3 15) with
      issuerRole := .enforcementOrganForSupplier } = .mandatoryByEnforcementOrgan ∧
    evalSeparateArt319DeliveryRequired .b2c (ymd 2026 5 31) .optional = .value true ∧
    evalSeparateArt319DeliveryRequired .b2c (ymd 2026 6 1) .optional = .value false ∧
    evalEFacturaHalfMinimumForBand .available { minLei := 2500, maxLei := 5000 }
      (ymd 2026 5 14) (ymd 2026 6 2) = .value (some 125000) ∧
    evalEFacturaHalfMinimumForBand .available { minLei := 2500, maxLei := 5000 }
      (ymd 2026 5 14) (ymd 2026 6 3) = .value none := by
  decide +kernel

/-- Regressions for **Div 8**, **Div 9**, **Div 10**, & **Div 11** (RO e-Transport):
    gram precision (`500,000 g` vs `500,001 g`), groupage `uitCount`, Procedura Arts. 13-14 scoped strictly to
    domestic high-risk, `onRomanianPublicRoads`, intra-day pre-declare cutoff, `Art. 11(5)` guards, the
    `2025-01-01` coverage block, 12-month progressive confiscation `0/15/50/100%` + reset + leap-day anniversary, and
    `2025-12-31` → `2026-01-01` GPS reactivation. -/
theorem checks_div08_to_div11 :
    let cExact : ETransportConsignmentFacts :=
      { operation := .ica, onRomanianPublicRoads := true, exemption := .none,
        grossGrams := 500000, valueExclVatBani := 1000000 }
    let cGramOver := { cExact with grossGrams := 500001 }
    let cDomCash : ETransportConsignmentFacts :=
      { operation := .domesticHighRiskBetweenOps, onRomanianPublicRoads := true,
        exemption := .cashAndCarrySelfTransport, grossGrams := 600000, valueExclVatBani := 1500000 }
    let cIntlCash := { cDomCash with operation := .ica }
    let d := ymd 2026 5 10
    let finMay : CivilDate := ⟨⟨2026, 5, by decide⟩, 12, by decide⟩
    let first : CivilDate := ⟨⟨2025, 3, by decide⟩, 1, by decide⟩
    let firstRec : ETransportPriorOffense := ⟨first, first⟩
    -- Div 8: gram precision & groupage
    evalETransportRequiresUit 2500 cExact = false ∧
    evalETransportRequiresUit 2500 cGramOver = true ∧
    evalETransportUitCount 2500 [cExact, cGramOver, { cExact with valueExclVatBani := 1000001 }] = 2 ∧
    -- Div 9: Procedura Art. 14 domestic high-risk only & public-roads check
    evalETransportRequiresUit 3500 cDomCash = false ∧
    evalETransportRequiresUit 3500 cIntlCash = true ∧
    evalETransportRequiresUit 3500 { cGramOver with onRomanianPublicRoads := false } = false ∧
    -- Div 10: intra-day cutoff & Art. 11(5) edit guards
    evalETransportPreDeclareTimely d ⟨d, 600⟩ ⟨d, 600⟩ = .value true ∧
    evalETransportPreDeclareTimely d ⟨d, 601⟩ ⟨d, 600⟩ = .value false ∧
    evalETransportPostExpiryEdit .domesticHighRiskBetweenOps d finMay .quantity (ymd 2026 6 25) = .value true ∧
    evalETransportPostExpiryEdit .domesticHighRiskBetweenOps d finMay .other (ymd 2026 6 25) = .value false ∧
    evalETransportPostExpiryEdit .domesticHighRiskBetweenOps d finMay .quantity (ymd 2026 6 26) = .value false ∧
    -- Div 11: coverage from 2025-01-01, 0/15/50/100%, 12-month reset (alin. (8)), leap-day anniversary, GPS 2026-01-01
    evalETransportSanction
      ⟨.nonDeclarationArt9, .legalPerson, ymd 2024 11 20, [], ⟨false, false, false⟩, 2000000, false⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 3 1, [firstRec], ⟨false, false, false⟩, 2000000, false⟩) =
      .value ⟨false, ⟨20000, 100000⟩, 15, (300000 : Rat)⟩ ∧
    (evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 3 2, [firstRec], ⟨false, false, false⟩, 2000000, false⟩) =
      .value ⟨false, ⟨20000, 100000⟩, 0, 0⟩ ∧
    (CivilDate.mk ⟨2024, 2, by decide⟩ 29 (by decide)).anniversary = ymd 2025 2 28 ∧
    evalETransportSanction
      ⟨.driverGpsFailureArt8_3, .driver, ymd 2025 12 31, [], ⟨false, false, false⟩, 0, false⟩ =
      .value ⟨true, ⟨0, 0⟩, 0, 0⟩ ∧
    evalETransportSanction
      ⟨.driverGpsFailureArt8_3, .driver, ymd 2026 1 1, [], ⟨false, false, false⟩, 0, false⟩ =
      .value ⟨false, ⟨5000, 10000⟩, 0, 0⟩ := by
  decide +kernel

/-- Regressions for **Div 12**, **Div 13**, & **Div 14** (SAF-T D406):
    conditional classified-info exemption (`Anexa 5 pct. 4(m)`), newly registered start & suspension window &
    reclassification preservation, `CPF Art. 59^1(3)` 5-working-day validation cure (`2026-04-30 → 2026-05-08`),
    quarterly grace end (`Q1 2025 → 2025-06-30`), anti-reset `matchesLiabilityStart` block, and
    `CPF Art. 337^1(3)` correction relief restricted strictly to `.incorrectOrIncomplete` (NOT `.nonFiling`). -/
theorem checks_div12_div13_div14 :
    let jan2025 : CivilMonth := ⟨2025, 1, by decide⟩
    let mar2026 : CivilMonth := ⟨2026, 3, by decide⟩
    let tSmall : SaftTaxpayerFacts :=
      { form := .listedPt3, cohort := .smallContinuing, registrationDay := ymd 2022 1 1,
        alreadyObligedSince := none, suspension := none }
    let tSusp : SaftTaxpayerFacts :=
      { form := .listedPt3, cohort := .smallContinuing, registrationDay := ymd 2025 3 12,
        alreadyObligedSince := none,
        suspension := some (.tradeRegister ⟨⟨2025, 4, by decide⟩, 15, by decide⟩ (some (ymd 2025 6 1))) }
    -- Div 12: conditional classified exemption
    evalSaftRequiredOn { tSmall with form := .holdsClassifiedInformation false } (ymd 2026 1 1) = true ∧
    evalSaftRequiredOn { tSmall with form := .holdsClassifiedInformation true } (ymd 2026 1 1) = false ∧
    -- Div 13: registration start, suspension interval, reclassification preservation
    evalSaftRequiredOn tSusp (ymd 2025 3 11) = false ∧
    evalSaftRequiredOn tSusp (ymd 2025 5 31) = false ∧
    evalSaftRequiredOn tSusp (ymd 2025 6 1) = true ∧
    saftStartDay { tSmall with alreadyObligedSince := some (ymd 2023 1 1) } = ymd 2023 1 1 ∧
    -- Div 14: CPF Art. 59^1(3) 5-working-day cure, quarterly grace, anti-reset block, & Art. 337^1(3) scope
    evalSaftValidationCureDeadline (ymd 2026 4 30) = .value (ymd 2026 5 8) ∧
    saftGraceEnd jan2025 (.quarter 2025 .q1) = .value (some (ymd 2025 6 30)) ∧
    -- Timely initial filing on 2026-04-30 cured on 2026-05-08 -> 0 fine; on 2026-05-09 -> fined:
    evalSaftSanction
      ⟨tSmall, ymd 2026 3 31, .regular jan2025 (.month mar2026), .nonFiling, ymd 2026 5 10,
        some (ymd 2026 4 30), some (ymd 2026 5 8), false, false⟩ = .value ⟨0, 0⟩ ∧
    evalSaftSanction
      ⟨tSmall, ymd 2026 3 31, .regular jan2025 (.month mar2026), .nonFiling, ymd 2026 5 10,
        some (ymd 2026 4 30), some (ymd 2026 5 9), false, false⟩ = .value ⟨1000, 5000⟩ ∧
    -- CPF Art. 337^1(3) correction relief zeros incorrectOrIncomplete, NOT nonFiling:
    evalSaftSanction
      ⟨tSmall, ymd 2026 3 31, .regular jan2025 (.month mar2026), .incorrectOrIncomplete, ymd 2026 5 10,
        none, none, true, false⟩ = .value ⟨0, 0⟩ ∧
    evalSaftSanction
      ⟨tSmall, ymd 2026 3 31, .regular jan2025 (.month mar2026), .nonFiling, ymd 2026 5 10,
        none, none, true, false⟩ = .value ⟨1000, 5000⟩ ∧
    -- Anti-reset guard blocks mismatched firstLiableMonth:
    evalSaftSanction
      ⟨tSmall, ymd 2026 1 31, .regular ⟨2026, 1, by decide⟩ (.quarter 2026 .q1), .nonFiling,
        ymd 2026 5 1, none, none, false, false⟩ = .blocked (.outOfScope 406) := by
  decide +kernel

/-- Wave 3 Opus Audit Closure (`B1`, `B2`, `M1`, `M2`): kernel-checked proofs of all 4 Opus reproducers and controls. -/
theorem check_B1_B2_M1_M2_closed :
    let mkRec (d : CivilDate) : ETransportPriorOffense := ⟨d, d⟩
    let d2025_03_10 : ETransportPriorOffense := mkRec ⟨⟨2025, 3, by decide⟩, 10, by decide⟩
    let d2025_04_01 : ETransportPriorOffense := mkRec ⟨⟨2025, 4, by decide⟩, 1, by decide⟩
    let d2025_05_01 : ETransportPriorOffense := mkRec ⟨⟨2025, 5, by decide⟩, 1, by decide⟩
    let d2025_06_01 : ETransportPriorOffense := mkRec ⟨⟨2025, 6, by decide⟩, 1, by decide⟩
    let d2025_07_01 : ETransportPriorOffense := mkRec ⟨⟨2025, 7, by decide⟩, 1, by decide⟩
    let d2025_08_01 : ETransportPriorOffense := mkRec ⟨⟨2025, 8, by decide⟩, 1, by decide⟩
    let d2026_03_11 : ETransportPriorOffense := mkRec ⟨⟨2026, 3, by decide⟩, 11, by decide⟩
    let d2026_03_20 : ETransportPriorOffense := mkRec ⟨⟨2026, 3, by decide⟩, 20, by decide⟩
    let d2026_05_01 : ETransportPriorOffense := mkRec ⟨⟨2026, 5, by decide⟩, 1, by decide⟩
    let d2026_06_01 : ETransportPriorOffense := mkRec ⟨⟨2026, 6, by decide⟩, 1, by decide⟩
    let jan2025 : CivilMonth := ⟨2025, 1, by decide⟩
    let may2025 : CivilMonth := ⟨2025, 5, by decide⟩
    let apr2026 : CivilMonth := ⟨2026, 4, by decide⟩
    let smallT : SaftTaxpayerFacts := ⟨.listedPt3, .smallContinuing, ymd 2020 1 1, none, none⟩
    -- B1 (OUG 41/2022 Art. 13^1(5)-(8)): 3rd offence after 1st anniversary -> 50% (NOT 0%)
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 4 1,
        [d2025_03_10, d2025_06_01], ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 50, (5000000 : Rat)⟩ ∧
    -- B1 control: same 3rd offence on exact anniversary -> 50%
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 3 10,
        [d2025_03_10, d2025_06_01], ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 50, (5000000 : Rat)⟩ ∧
    -- B1 (alin. (7)): 7th offence after 1st anniversary -> 100% (NOT 0%), both inside & after anniversary
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 4 1,
        [d2025_03_10, d2025_04_01, d2025_05_01, d2025_06_01, d2025_07_01, d2025_08_01],
        ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 100, (10000000 : Rat)⟩ ∧
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 4 1,
        [d2025_03_10, d2025_06_01, d2026_03_11, d2026_03_20, d2026_03_20, d2026_03_20],
        ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 100, (10000000 : Rat)⟩ ∧
    -- B1 (alin. (5) vs alin. (8)): lone 1st sanction 2025-03-10 -> 2nd on 2026-03-10 is 15%, on 2026-03-11 is 0%
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 3 10,
        [d2025_03_10], ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 15, (1500000 : Rat)⟩ ∧
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 3 11,
        [d2025_03_10], ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 0, 0⟩ ∧
    -- B1 (alin. (8) second sentence): after reset on 2026-03-11, next within 12m is 15%, and subsequent is 50% forever
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 6 1,
        [d2025_03_10, d2026_03_11], ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 15, (1500000 : Rat)⟩ ∧
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2028 1 1,
        [d2025_03_10, d2026_03_11, d2026_06_01], ⟨false, false, false⟩, 10000000, false⟩ =
      .value ⟨false, ⟨20000, 100000⟩, 50, (5000000 : Rat)⟩ ∧
    -- B1 (invalid chronology guards): unsorted or future prior history blocks cleanly
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 4 1,
        [d2025_06_01, d2025_03_10], ⟨false, false, false⟩, 10000000, false⟩ =
      .blocked (.outOfScope 131) ∧
    evalETransportSanction
      ⟨.wrongDeclaredQuantities, .legalPerson, ymd 2026 4 1,
        [d2026_05_01], ⟨false, false, false⟩, 10000000, false⟩ =
      .blocked (.outOfScope 131) ∧
    -- B2 (CPF Art. 75 & CPC Art. 181(2)): April 2026 monthly D406 rolls 2026-05-31 (Sun, Rusalii) -> 2026-06-01 (holiday) -> 2026-06-02
    saftOrdinaryDeadline (.month apr2026) = .value (ymd 2026 6 2) ∧
    evalSaftSanction
      ⟨smallT, ymd 2026 4 15, .regular jan2025 (.month apr2026), .nonFiling,
        ymd 2026 7 1, none, some (ymd 2026 6 2), false, false⟩ = .value { minLei := 0, maxLei := 0 } ∧
    -- B2 control: filing on 2026-06-03 without timely initial invalid filing is late -> fined
    evalSaftSanction
      ⟨smallT, ymd 2026 4 15, .regular jan2025 (.month apr2026), .nonFiling,
        ymd 2026 7 1, none, some (ymd 2026 6 3), false, false⟩ = .value { minLei := 1000, maxLei := 5000 } ∧
    -- B2 (CPF Art. 59^1(3)): 5-working-day cure starts from ROLLED 2026-06-02 -> 2026-06-09
    evalSaftValidationCureDeadline (ymd 2026 6 2) = .value (ymd 2026 6 9) ∧
    evalSaftValidationCureDeadline (ymd 2026 5 31) = .value (ymd 2026 6 9) ∧
    evalSaftSanction
      ⟨smallT, ymd 2026 4 15, .regular jan2025 (.month apr2026), .nonFiling,
        ymd 2026 7 1, some (ymd 2026 6 2), some (ymd 2026 6 9), false, false⟩ = .value { minLei := 0, maxLei := 0 } ∧
    evalSaftSanction
      ⟨smallT, ymd 2026 4 15, .regular jan2025 (.month apr2026), .nonFiling,
        ymd 2026 7 1, some (ymd 2026 6 2), some (ymd 2026 6 10), false, false⟩ = .value { minLei := 1000, maxLei := 5000 } ∧
    -- B2 (grace roll & calendar bounds): 2025-11-30 (Sun, Sf. Andrei) -> 2025-12-01 (Ziua Nationala) -> 2025-12-02
    saftGraceEnd may2025 (.month may2025) = .value (some (ymd 2025 12 2)) ∧
    saftOrdinaryDeadline (.month ⟨2024, 11, by decide⟩) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    saftOrdinaryDeadline (.month ⟨2032, 12, by decide⟩) = .blocked (.missing [.historicalText 139 1]) ∧
    -- M1 (OG 6/2026 Art. IX eff. 2026-02-02, no caller Bool flag):
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 1 30) with supplierId := .cnp } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 1 31) with supplierId := .cnp } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 2 1) with supplierId := .cnp } =
      .historicalTextNeeded ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 2 2) with supplierId := .cnp } =
      .outside ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 5 31) with supplierId := .cnp } =
      .outside ∧
    evalEFacturaScope { baseInvoice .b2bNonEstablishedRoVat (ymd 2026 2 2) with supplierId := .cnp } =
      .mandatoryBySupplier ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 6 1) with supplierId := .cnp } =
      .elective ∧
    evalEFacturaScope { baseInvoice .b2bEstablished (ymd 2026 6 1) with
      supplierId := .cnp, seller := { ordinaryParty with registry := .optional } } = .elected ∧
    -- M2 (OUG 120/2021 Art. 10(7) pre-2026 unpinned deadline blocked; no Saturday 2025-03-08):
    evalEFacturaDeadline (ymd 2025 3 3) (ymd 2025 3 3) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalEFacturaDeadline (ymd 2025 12 31) (ymd 2026 1 15) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalEFacturaDeadline (ymd 2026 1 5) (ymd 2025 12 31) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalEFacturaDeadline (ymd 2026 1 1) (ymd 2026 1 1) = .value (ymd 2026 1 13) ∧
    evalEFacturaDeadline (ymd 2026 4 8) (ymd 2026 4 15) = .value (ymd 2026 4 17) := by
  decide +kernel

/-- Tier 2 F/G/I/K Adversarial Audit Closure (`K1`–`K4`) from `discussion/audit_tier2_fgik_astra63.md`
    verified via `decide +kernel` with positive and negative controls. -/
theorem fgik_K1_to_K4_closed :
    -- K1 (`OUG 120/2021` Arts. 10^5(2),(6), 10^10(1)-(3), 13^2(1)(a),(2), `Legea 88/2026`):
    -- Buyer's opt-in removes ONLY buyer's exception; CNP non-opted-in supplier stays `.elective` (0 fine)!
    let cnpBill := { baseInvoice .b2bEstablished (ymd 2026 6 2) with supplierId := .cnp }
    let optCulturalBuyer := { ordinaryParty with foreignCulturalInstitute := true, registry := .optional }
    let mixedBill := { cnpBill with buyer := optCulturalBuyer }
    let ordToOptCultural := { baseInvoice .b2bEstablished (ymd 2026 6 2) with buyer := optCulturalBuyer }
    -- K2 (`OPANAF 1783/2021` Annex 4 pt. 1, Annex 5 pt. 4(o)-(p), `CPF Arts. 101(4^1)-(4^4), 337^1`):
    let apr15 : CivilDate := ⟨⟨2026, 4, by decide⟩, 15, by decide⟩
    let may01 : CivilDate := ⟨⟨2026, 5, by decide⟩, 1, by decide⟩
    let smallT : SaftTaxpayerFacts := ⟨.listedPt3, .smallContinuing, ymd 2020 1 1, none, none⟩
    let suspApr15 : SaftTaxpayerFacts := { smallT with suspension := some (.tradeRegister apr15 none) }
    let suspMay01 : SaftTaxpayerFacts := { smallT with suspension := some (.tradeRegister may01 none) }
    let suspBadOrder : SaftTaxpayerFacts := { smallT with suspension := some (.tradeRegister may01 (some (ymd 2026 4 1))) }
    let suspOver3Yr : SaftTaxpayerFacts := { smallT with suspension := some (.tradeRegister may01 (some (ymd 2029 5 2))) }
    let jan2025 : CivilMonth := ⟨2025, 1, by decide⟩
    let apr2026 : SaftReportingPeriod := .month ⟨2026, 4, by decide⟩
    let jun2026 : SaftReportingPeriod := .month ⟨2026, 6, by decide⟩
    let aprFiling : SaftSanctionFacts :=
      ⟨suspMay01, ymd 2026 6 2, .regular jan2025 apr2026, .nonFiling, ymd 2026 7 15, none, none, false, false⟩
    let junFiling : SaftSanctionFacts :=
      ⟨suspMay01, ymd 2026 6 30, .regular jan2025 jun2026, .nonFiling, ymd 2026 9 15, none, none, false, false⟩
    -- K2 V2 recheck controls: non-regular D406 Assets (FY2025) & Stocks (April 2026), due 2026-06-02, unfiled 2026-07-15!
    let fy2025Covered : SaftCoveredPeriod :=
      ⟨⟨⟨2025, 1, by decide⟩, 1, by decide⟩, ⟨⟨2025, 12, by decide⟩, 31, by decide⟩⟩
    let apr2026Covered : SaftCoveredPeriod :=
      ⟨⟨⟨2026, 4, by decide⟩, 1, by decide⟩, ⟨⟨2026, 4, by decide⟩, 30, by decide⟩⟩
    let jun2026Covered : SaftCoveredPeriod :=
      ⟨⟨⟨2026, 6, by decide⟩, 1, by decide⟩, ⟨⟨2026, 6, by decide⟩, 30, by decide⟩⟩
    let invertedCovered : SaftCoveredPeriod :=
      ⟨⟨⟨2026, 4, by decide⟩, 30, by decide⟩, ⟨⟨2026, 4, by decide⟩, 1, by decide⟩⟩
    let suspDec24 : SaftTaxpayerFacts :=
      { smallT with suspension := some (.tradeRegister ⟨⟨2024, 12, by decide⟩, 15, by decide⟩ none) }
    let suspMay25 : SaftTaxpayerFacts :=
      { smallT with suspension := some (.tradeRegister ⟨⟨2025, 5, by decide⟩, 1, by decide⟩ none) }
    let assets25Kind : SaftFilingKind := .active fy2025Covered (ymd 2026 6 2)
    let stocksAprKind : SaftFilingKind := .inventory apr2026Covered (some (ymd 2026 5 1, ymd 2026 6 2))
    let stocksJunKind : SaftFilingKind := .inventory jun2026Covered (some (ymd 2026 7 1, ymd 2026 8 5))
    -- K3 (`OUG 41/2022` Art. 13^1(1)(a),(d),(2),(4)):
    let tr (off : ETransportOffense) (p : ETransportOffender) : ETransportSanctionFacts :=
      ⟨off, p, ymd 2026 6 1, [], ⟨false, false, false⟩, 2000000, false⟩
    -- K4 (`OUG 41/2022` Art. 13^1(5)-(8), `OUG 129/2024`, `Legea 102/2025`):
    let d25_03_10 : CivilDate := ⟨⟨2025, 3, by decide⟩, 10, by decide⟩
    let d26_03_09 : CivilDate := ⟨⟨2026, 3, by decide⟩, 9, by decide⟩
    let d26_03_11 : CivilDate := ⟨⟨2026, 3, by decide⟩, 11, by decide⟩
    let d26_03_12 : CivilDate := ⟨⟨2026, 3, by decide⟩, 12, by decide⟩
    let prior1 : ETransportPriorOffense := ⟨d25_03_10, d25_03_10⟩
    let prior2Within12m : ETransportPriorOffense := ⟨d26_03_09, d26_03_12⟩
    let prior2After12m : ETransportPriorOffense := ⟨d26_03_11, d26_03_12⟩
    -- K1 assertions:
    evalEFacturaScope cnpBill = .elective ∧
    evalEFacturaScope mixedBill = .elective ∧
    evalEFacturaOffSystemFineBani ⟨mixedBill, .issuerFailedArt10_1, 100000, false⟩ = .value 0 ∧
    evalEFacturaScope ordToOptCultural = .mandatoryBySupplier ∧
    evalEFacturaOffSystemFineBani ⟨ordToOptCultural, .issuerFailedArt10_1, 100000, false⟩ = .value 15000 ∧
    -- K2 assertions:
    evalSaftRequiredOn suspApr15 (ymd 2026 4 30) = true ∧
    evalSaftRequiredOn suspApr15 (ymd 2026 5 1) = false ∧
    evalSaftRequiredOn suspMay01 (ymd 2029 4 30) = false ∧
    evalSaftRequiredOn suspMay01 (ymd 2029 5 1) = true ∧
    evalSaftSanction aprFiling = .value ⟨1000, 5000⟩ ∧
    evalSaftSanction junFiling = .value ⟨0, 0⟩ ∧
    -- K2 non-regular Assets (FY2025) & Stocks (April 2026): May 1 suspension NEVER erases 1,000-5,000 lei fine even at liabilityDay = 2026-06-02!
    evalSaftSanction { aprFiling with filing := assets25Kind, liabilityDay := ymd 2025 12 31 } = .value ⟨1000, 5000⟩ ∧
    evalSaftSanction { aprFiling with filing := assets25Kind, liabilityDay := ymd 2026 6 2 } = .value ⟨1000, 5000⟩ ∧
    evalSaftSanction { aprFiling with filing := stocksAprKind, liabilityDay := ymd 2026 4 30 } = .value ⟨1000, 5000⟩ ∧
    evalSaftSanction { aprFiling with filing := stocksAprKind, liabilityDay := ymd 2026 6 2 } = .value ⟨1000, 5000⟩ ∧
    -- K2 non-regular controls: full-FY2025 suspension exempts Assets; mid-year FY2025 suspension fines Assets; June suspension exempts June Stocks; inverted period blocks!
    evalSaftSanction { aprFiling with taxpayer := suspDec24, filing := assets25Kind, liabilityDay := ymd 2026 6 2 } = .value ⟨0, 0⟩ ∧
    evalSaftSanction { aprFiling with taxpayer := suspMay25, filing := assets25Kind, liabilityDay := ymd 2026 6 2 } = .value ⟨1000, 5000⟩ ∧
    evalSaftSanction { aprFiling with filing := stocksJunKind, liabilityDay := ymd 2026 8 5, assessedDay := ymd 2026 9 15 } = .value ⟨0, 0⟩ ∧
    evalSaftSanction { aprFiling with filing := .active invertedCovered (ymd 2026 6 2) } = .blocked (.conflict 101 406) ∧
    evalSaftSanction { aprFiling with taxpayer := suspBadOrder } = .blocked (.conflict 101 406) ∧
    evalSaftSanction { aprFiling with taxpayer := suspOver3Yr } = .blocked (.conflict 101 406) ∧
    -- K3 assertions:
    evalETransportSanction (tr .nonDeclarationArt9 .driver) = .blocked (.conflict 1311 1314) ∧
    evalETransportSanction (tr .driverDocumentsArt10_1 .legalPerson) = .blocked (.conflict 1311 1314) ∧
    evalETransportSanction { tr .nonDeclarationArt9 .driver with offenseDay := ymd 2024 11 20 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalETransportSanction (tr .nonDeclarationArt9 .naturalPerson) = .value ⟨false, ⟨10000, 50000⟩, 0, 0⟩ ∧
    evalETransportSanction (tr .driverDocumentsArt10_1 .driver) = .value ⟨false, ⟨5000, 10000⟩, 0, 0⟩ ∧
    -- K4 assertions:
    eTransportEffectivePriorCount [prior1, prior2Within12m] (ymd 2026 6 1) = some 2 ∧
    evalETransportSanction { tr .nonDeclarationArt9 .naturalPerson with
      priorSanctions := [prior1, prior2Within12m] } = .value ⟨false, ⟨10000, 50000⟩, 50, (1000000 : Rat)⟩ ∧
    eTransportEffectivePriorCount [prior1, prior2After12m] (ymd 2026 6 1) = some 1 ∧
    evalETransportSanction { tr .nonDeclarationArt9 .naturalPerson with
      priorSanctions := [prior1, prior2After12m] } = .value ⟨false, ⟨10000, 50000⟩, 15, (300000 : Rat)⟩ ∧
    eTransportEffectivePriorCount [⟨d26_03_12, d26_03_09⟩] (ymd 2026 6 1) = none := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-- K2 V3 recheck witness (`OPANAF 1783/2021` Anexa 4 pct. 1, 7, Anexa 5 pct. 1.1(d), 4(o), `CPF Art. 101(4^1)-(4^4)`):
    a continuing small taxpayer whose rollout starts `2025-01-01` and whose suspension covers every liable day
    of an off-calendar FY `2024-07-01..2025-06-30` (`2025-01-01..2025-06-30`) has zero liable days and zero fine,
    while the unsuspended control remains liable for the `1,000-5,000 lei` fine. -/
theorem saft_off_year_pre_rollout_suspension_exempt_witness :
    let smallT : SaftTaxpayerFacts := ⟨.listedPt3, .smallContinuing, ymd 2020 1 1, none, none⟩
    let suspWinter : SaftTaxpayerFacts :=
      { smallT with suspension := some (.tradeRegister ⟨⟨2024, 12, by decide⟩, 16, by decide⟩ (some (ymd 2025 7 1))) }
    let offYearCovered : SaftCoveredPeriod :=
      ⟨⟨⟨2024, 7, by decide⟩, 1, by decide⟩, ⟨⟨2025, 6, by decide⟩, 30, by decide⟩⟩
    let offYearAssets : SaftFilingKind := .active offYearCovered (ymd 2025 11 27)
    let baseCase (t : SaftTaxpayerFacts) : SaftSanctionFacts :=
      ⟨t, ymd 2025 11 27, offYearAssets, .nonFiling, ymd 2025 12 15, none, none, false, false⟩
    evalSaftRequiredForFiling suspWinter (ymd 2025 11 27) offYearAssets = false ∧
    evalSaftSanction (baseCase suspWinter) = .value ⟨0, 0⟩ ∧
    evalSaftRequiredForFiling smallT (ymd 2025 11 27) offYearAssets = true ∧
    evalSaftSanction (baseCase smallT) = .value ⟨1000, 5000⟩ := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-!
## 7. Combined Single-Call Calculations (`compliance_efactura_saft_etransport`)
-/

/-- Explicit zero-default input facts for combined RO e-Factura scope, 5-working-day deadline, and
    optional `Art. 13^2` 15% off-system proportional fine. -/
structure EFacturaSummaryFacts where
  invoice : EFacturaInvoiceFacts
  latestLegalIssue : Day
  offSystemInvoiceTotalBani : Option Nat
  offSystemConduct : EFacturaOffSystemConduct
  constitutesCrime : Bool
deriving DecidableEq, Repr

/-- Combined certified result for RO e-Factura scope, transmission deadline, and optional 15% fine. -/
structure EFacturaSummaryResult where
  scope : EFacturaScope
  transmissionDeadline : Option Day
  offSystemFineExactBani : Option Rat
deriving DecidableEq, Repr

/-- Single-call RO e-Factura evaluator combining `evalEFacturaScope`, `evalEFacturaMandatoryDeadline`,
    and optional `evalEFacturaOffSystemFineBani` with `OUG 120/2021` Art. 10(1),(1^1) establishment guards. -/
def evalEFacturaSummary (facts : EFacturaSummaryFacts) : Verdict EFacturaSummaryResult :=
  if facts.invoice.issued < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else if facts.invoice.relationship == .b2bEstablished && !facts.invoice.issuerEstablishedInRo then
    .blocked (.conflict 120101 120101)
  else if facts.invoice.relationship == .b2bNonEstablishedRoVat &&
      (!facts.invoice.issuerEstablishedInRo || !facts.invoice.buyer.vatRegisteredArt316) then
    .blocked (.conflict 120102 120102)
  else
    let scope := evalEFacturaScope facts.invoice
    Core.Verdict.bind (evalEFacturaMandatoryDeadline facts.invoice facts.latestLegalIssue) fun deadline =>
      match facts.offSystemInvoiceTotalBani with
      | none =>
          .value {
            scope := scope
            transmissionDeadline := deadline
            offSystemFineExactBani := none
          }
      | some totalBani =>
          Core.Verdict.bind
            (evalEFacturaOffSystemFineBani {
              invoice := facts.invoice
              conduct := facts.offSystemConduct
              invoiceTotalBani := totalBani
              constitutesCrime := facts.constitutesCrime
            }) fun fineExactBani =>
            .value {
              scope := scope
              transmissionDeadline := deadline
              offSystemFineExactBani := some fineExactBani
            }

/-- Explicit zero-default input facts for combined RO e-Transport UIT requirement, validity days,
    and declaration sanction evaluation. -/
structure ETransportSummaryFacts where
  declaredStartDay : Day
  vehicleMmtaKg : Nat
  consignment : ETransportConsignmentFacts
  exemptArt16 : Bool
  offence : Option ETransportSanctionFacts
deriving DecidableEq, Repr

/-- Combined certified result for RO e-Transport UIT requirement, validity duration, and sanction. -/
structure ETransportSummaryResult where
  requiresUit : Bool
  uitValidityDays : Nat
  sanction : ETransportSanctionResult
deriving DecidableEq, Repr

/-- Single-call RO e-Transport evaluator combining UIT requirement, `Art. 11(2)` validity duration,
    and `evalETransportDeclaration` with domestic-exemption, undeclared-value, UIT-expiry, and
    prior-sanction guards. -/
def evalETransportSummary (facts : ETransportSummaryFacts) : Verdict ETransportSummaryResult :=
  if facts.declaredStartDay < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else if (facts.consignment.exemption == .agriculturalProducerExempt ||
      facts.consignment.exemption == .cashAndCarrySelfTransport) &&
      !facts.consignment.operation.isDomesticHighRisk then
    .blocked (.conflict 412022 412022)
  else
    let evalBody : Verdict ETransportSummaryResult :=
      let requiresUit := !facts.exemptArt16 &&
        evalETransportRequiresUit facts.vehicleMmtaKg facts.consignment
      let uitDays := eTransportUitValidityDays facts.consignment.operation
      (evalETransportDeclaration facts.declaredStartDay requiresUit facts.offence).map fun sanc =>
        {
          requiresUit := requiresUit
          uitValidityDays := uitDays
          sanction := sanc
        }
    match facts.offence with
    | none => evalBody
    | some o =>
        if o.offenseDay < coveredFrom then
          .blocked (.beforeCoverage coveredFrom)
        else if o.undeclaredGoodsValueBani > facts.consignment.valueExclVatBani then
          .blocked (.conflict 412023 412023)
        else if o.offense == .expiredUitArt11_2 &&
            o.offenseDay < eTransportUitExpiresExclusive facts.consignment.operation facts.declaredStartDay then
          .blocked (.conflict 411102 411102)
        else if (eTransportEffectivePriorCount o.priorSanctions o.offenseDay).isNone then
          .blocked (.outOfScope 131)
        else
          evalBody

private def civilMonthOfDay (d : Day) : CivilMonth :=
  let (y, m, _) := RoFiscal.Core.dayToYmd d
  if h : 1 ≤ m ∧ m ≤ 12 then ⟨y, m, h⟩ else ⟨y, 1, by omega⟩

/-- Explicit zero-default input facts for combined SAF-T D406 requirement and `CPF Art. 337^1` sanction. -/
structure SaftSummaryFacts where
  taxpayer : SaftTaxpayerFacts
  evalDay : Day
  period : SaftReportingPeriod
  violation : SaftViolation
  initialInvalidFiledOn : Option Day
  validFiledOn : Option Day
  correctedBeforeNextDeadline : Bool
  correctedNonImputableEvent : Bool
deriving DecidableEq, Repr

/-- Combined certified result for SAF-T D406 filing requirement, cadence, and `CPF Art. 337^1` fine band. -/
structure SaftSummaryResult where
  requiredOnEvalDay : Bool
  cadence : SaftCadence
  fineRangeLei : FineRangeLei
deriving DecidableEq, Repr

/-- Single-call SAF-T D406 evaluator deriving `firstLiableMonth` from `saftStartDay`, enforcing filing
    evidence chronology guards, and returning requirement, cadence, and sanction band together. -/
def evalSaftSummary (facts : SaftSummaryFacts) : Verdict SaftSummaryResult :=
  if facts.period.endMonth.lastDay < coveredFrom || facts.evalDay < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else if facts.violation == .incorrectOrIncomplete && facts.validFiledOn.isSome &&
      !(facts.initialInvalidFiledOn.isSome || facts.correctedBeforeNextDeadline ||
        facts.correctedNonImputableEvent) then
    .blocked (.conflict 40603 40603)
  else if (match facts.initialInvalidFiledOn, facts.validFiledOn with
      | some dInit, some dValid => decide (dValid < dInit)
      | _, _ => false) then
    .blocked (.conflict 40604 40604)
  else if facts.initialInvalidFiledOn.any (fun d => decide (facts.evalDay < d)) ||
      facts.validFiledOn.any (fun d => decide (facts.evalDay < d)) then
    .blocked (.conflict 40605 40605)
  else
    let firstLiableMonth := civilMonthOfDay (saftStartDay facts.taxpayer)
    let required := evalSaftRequiredOn facts.taxpayer facts.evalDay
    let filing : SaftFilingKind := .regular firstLiableMonth facts.period
    (evalSaftSanction {
      taxpayer := facts.taxpayer
      liabilityDay := facts.evalDay
      filing := filing
      violation := facts.violation
      assessedDay := facts.evalDay
      initialInvalidFiledOn := facts.initialInvalidFiledOn
      validFiledOn := facts.validFiledOn
      correctedBeforeNextDeadline := facts.correctedBeforeNextDeadline
      correctedNonImputableEvent := facts.correctedNonImputableEvent
    }).map fun fine =>
      {
        requiredOnEvalDay := required
        cadence := facts.period.cadence
        fineRangeLei := fine
      }

theorem compliance_combined_summaries_verified :
    let seller : EFacturaParty := ⟨false, false, none, true, false, .neither⟩
    let buyer : EFacturaParty := ⟨false, false, none, true, false, .neither⟩
    let inv : EFacturaInvoiceFacts := {
      issued := ymd 2026 3 2
      relationship := .b2bEstablished
      issuerRole := .supplier
      issuerEstablishedInRo := true
      placeOfSupplyInRo := true
      classifiedOrSpecialSecurityContract := false
      supplierId := .other
      seller := seller
      buyer := buyer
      document := .invoice
      supply := .ordinary
    }
    let consignment : ETransportConsignmentFacts := {
      operation := .ica
      onRomanianPublicRoads := true
      exemption := .none
      grossGrams := 600000
      valueExclVatBani := 2000000
    }
    let saftTaxpayer : SaftTaxpayerFacts := {
      form := .listedPt3
      cohort := .smallContinuing
      registrationDay := ymd 2020 1 1
      alreadyObligedSince := none
      suspension := none
    }
    evalEFacturaSummary {
      invoice := inv
      latestLegalIssue := ymd 2026 3 15
      offSystemInvoiceTotalBani := some 100000
      offSystemConduct := .issuerFailedArt10_1
      constitutesCrime := false
    } = .value {
      scope := .mandatoryBySupplier
      transmissionDeadline := some (ymd 2026 3 9)
      offSystemFineExactBani := some 15000
    } ∧
    evalEFacturaSummary {
      invoice := { inv with issuerEstablishedInRo := false }
      latestLegalIssue := ymd 2026 3 15
      offSystemInvoiceTotalBani := none
      offSystemConduct := .issuerFailedArt10_1
      constitutesCrime := false
    } = .blocked (.conflict 120101 120101) ∧
    evalETransportSummary {
      declaredStartDay := ymd 2026 6 1
      vehicleMmtaKg := 3500
      consignment := consignment
      exemptArt16 := false
      offence := none
    } = .value {
      requiresUit := true
      uitValidityDays := 15
      sanction := ⟨false, ⟨0, 0⟩, 0, 0⟩
    } ∧
    evalETransportSummary {
      declaredStartDay := ymd 2026 6 1
      vehicleMmtaKg := 3500
      consignment := { consignment with exemption := .agriculturalProducerExempt }
      exemptArt16 := false
      offence := none
    } = .blocked (.conflict 412022 412022) ∧
    evalSaftSummary {
      taxpayer := saftTaxpayer
      evalDay := ymd 2026 6 15
      period := .month ⟨2026, 4, by decide⟩
      violation := .nonFiling
      initialInvalidFiledOn := none
      validFiledOn := none
      correctedBeforeNextDeadline := false
      correctedNonImputableEvent := false
    } = .value {
      requiredOnEvalDay := true
      cadence := .monthly
      fineRangeLei := ⟨1000, 5000⟩
    } ∧
    evalSaftSummary {
      taxpayer := saftTaxpayer
      evalDay := ymd 2026 6 15
      period := .month ⟨2026, 4, by decide⟩
      violation := .nonFiling
      initialInvalidFiledOn := some (ymd 2026 6 20)
      validFiledOn := none
      correctedBeforeNextDeadline := false
      correctedNonImputableEvent := false
    } = .blocked (.conflict 40605 40605) := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-- `OUG 120/2021` Art. 10(1^1) regression: an established Romanian supplier invoicing a non-established
    RO-VAT buyer is mandatory under RO e-Factura (not `conflict 120102`), while a non-established issuer
    or non-VAT-registered buyer contradicts `.b2bNonEstablishedRoVat`. -/
theorem efactura_art10_1_1_established_issuer_mandatory :
    let seller : EFacturaParty := ⟨false, false, none, true, false, .neither⟩
    let buyer : EFacturaParty := ⟨false, false, none, true, false, .neither⟩
    let inv : EFacturaInvoiceFacts := {
      issued := ymd 2026 3 2
      relationship := .b2bNonEstablishedRoVat
      issuerRole := .supplier
      issuerEstablishedInRo := true
      placeOfSupplyInRo := true
      classifiedOrSpecialSecurityContract := false
      supplierId := .other
      seller := seller
      buyer := buyer
      document := .invoice
      supply := .ordinary
    }
    evalEFacturaSummary {
      invoice := inv
      latestLegalIssue := ymd 2026 3 15
      offSystemInvoiceTotalBani := none
      offSystemConduct := .issuerFailedArt10_1
      constitutesCrime := false
    } = .value {
      scope := .mandatoryBySupplier
      transmissionDeadline := some (ymd 2026 3 9)
      offSystemFineExactBani := none
    } ∧
    evalEFacturaSummary {
      invoice := { inv with issuerEstablishedInRo := false }
      latestLegalIssue := ymd 2026 3 15
      offSystemInvoiceTotalBani := none
      offSystemConduct := .issuerFailedArt10_1
      constitutesCrime := false
    } = .blocked (.conflict 120102 120102) ∧
    evalEFacturaSummary {
      invoice := { inv with buyer := { buyer with vatRegisteredArt316 := false } }
      latestLegalIssue := ymd 2026 3 15
      offSystemInvoiceTotalBani := none
      offSystemConduct := .issuerFailedArt10_1
      constitutesCrime := false
    } = .blocked (.conflict 120102 120102) := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-- `OUG 41/2022` Art. 11(2) regression: an intra-EU acquisition declared on 1 June has 15-day UIT
    validity (`[June 1, June 16)`), so an alleged expired-UIT offence on June 2 or June 15 blocks
    as a factual conflict (`conflict 411102`) instead of imposing a fine, whereas June 16 is expired. -/
theorem etransport_valid_uit_not_fined_as_expired :
    let consignment : ETransportConsignmentFacts := {
      operation := .ica
      onRomanianPublicRoads := true
      exemption := .none
      grossGrams := 600000
      valueExclVatBani := 2000000
    }
    let mkOff (d : Day) : ETransportSanctionFacts := {
      offense := .expiredUitArt11_2
      offender := .legalPerson
      offenseDay := d
      priorSanctions := []
      accountingEvidence := ⟨false, false, false⟩
      undeclaredGoodsValueBani := 2000000
      constitutesCrime := false
    }
    evalETransportSummary {
      declaredStartDay := ymd 2026 6 1
      vehicleMmtaKg := 3500
      consignment := consignment
      exemptArt16 := false
      offence := some (mkOff (ymd 2026 6 2))
    } = .blocked (.conflict 411102 411102) ∧
    evalETransportSummary {
      declaredStartDay := ymd 2026 6 1
      vehicleMmtaKg := 3500
      consignment := consignment
      exemptArt16 := false
      offence := some (mkOff (ymd 2026 6 15))
    } = .blocked (.conflict 411102 411102) ∧
    evalETransportSummary {
      declaredStartDay := ymd 2026 6 1
      vehicleMmtaKg := 3500
      consignment := consignment
      exemptArt16 := false
      offence := some (mkOff (ymd 2026 6 16))
    } = .value {
      requiresUit := true
      uitValidityDays := 15
      sanction := ⟨false, ⟨20000, 100000⟩, 0, 0⟩
    } := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

end RoFiscal.OtherActs.Compliance
