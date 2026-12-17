-- ABOUTME: Full formalization of Legea nr. 207/2015 (Codul de procedura fiscala, consolidated 2026-08-08) in Core Lean 4.36.0.
-- ABOUTME: Covers Art. 92 inactivity, Arts. 113-133/148-149 inspection & doc check, Arts. 184-209^14 rescheduling, Arts. 165/220-265 execution, and Arts. 268-281^1 appeals.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.BatchC.Provenance
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.CPF_Full_SpecA

open RoFiscal.Core
open RoFiscal.BatchC.Provenance
open RoFiscal.L3.CPFBridge

/-! ## 0. Cryptographic Provenance & Statutory Calendar Primitives -/

/-- Exact raw HTML SHA-256 of `Legea nr. 207/2015` pinned in `RoFiscal.BatchC.Provenance` (`batch_c_laws.json`). -/
def cpfBatchCRawSha256 : Nat :=
  0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff

/-- Exact key-extract SHA-256 of `Legea nr. 207/2015` pinned in `RoFiscal.BatchC.Provenance`. -/
def cpfBatchCKeyExtractSha256 : Nat :=
  0xa21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d

/-- Latest consolidated amendment date of `Legea nr. 207/2015` (`Legea nr. 170/2026`, MO 648/05.08.2026): `2026-08-08`. -/
def cpfConsolidatedDay : Day :=
  ymd 2026 8 8

/-- Effective date of `OUG nr. 20/2023` (MO 290/06.04.2023): repealed Art. 193(2) small-debt guarantee exemption,
    reduced Art. 195(2)/200(1) modification & maintenance caps to 1x/year, raised Art. 209^7(1) simplified interest to 0.02%/day. -/
def oug20_2023_effDay : Day :=
  ymd 2023 4 6

/-- Effective date of `Legea nr. 239/2025` Art. I pts. 3-6, 12-13 (MO 1160/15.12.2025): Art. 92(1^2) new inactivity grounds,
    Art. 92(4^1)-(4^4) 1-year dissolution regime, Art. 193^1 suretyship contract (`fideiusiune`), updated Art. 200. -/
def legea239_2025_effDay : Day :=
  ymd 2025 12 18

/-- Effective date of `Legea nr. 239/2025` simplified-rescheduling amendments (Art. 209^1(7) ceilings & Art. 209^10(2) 60-day payment). -/
def legea239_2025_simplifiedEffDay : Day :=
  ymd 2026 1 14

/-- Effective date of `Legea nr. 170/2026` (MO 648/05.08.2026): Art. 209^1(8)(g) insolvency-prevention bar. -/
def legea170_2026_effDay : Day :=
  ymd 2026 8 8

/-- Provenance record pinning a consolidated CPF article (`batch_c_laws.json` & `cpf_207_2015.json`, 2026-08-08). -/
structure CPFArticlePin where
  art : String
  domId : String
  textSha : Nat
deriving DecidableEq, Repr

/-- Exact SHA-256 provenance pins for all 68 CPF articles formalized in this specification. -/
def cpfFullArticlePins : List CPFArticlePin := [
  { art := "92", domId := "id_artA910", textSha := 0x7bb4a00feb3d7b0d7858e4dec9d31b6e7d704708e0a7c904b00a7cd17a77e731 },
  { art := "107", domId := "id_artA1081", textSha := 0x6a9f707ae781de6cac8b55192e16254c605bee3a720907ab88e19ae76591d79f },
  { art := "117", domId := "id_artA1182", textSha := 0x07c2b72b4cbc364d6de68b14f1734ffbd798bdf395dee1e51794d4de15f486c6 },
  { art := "118", domId := "id_artA1187", textSha := 0xb5af330dd810f45a926f7b458adcbcb7739d5501e1d66768ca5425fa689dd568 },
  { art := "121^1", domId := "id_artA4634545", textSha := 0x35ff4c704f31452b77d4f899b3d793772c253afa9a4ec7abed364e30914bd8d1 },
  { art := "122", domId := "id_artA1216", textSha := 0x754a528296200fa0d577cd3b2abaddda63065c2cc6b68ff20493ab510b2d9f5d },
  { art := "123", domId := "id_artA1237", textSha := 0x17b4ad2641efb53f946d6ed4c64f310d3f5ce94a35e88657a6abecc2e9ee93f5 },
  { art := "126", domId := "id_artA1256", textSha := 0xf034a169ed14f51e39b296eb150c7df7663ceffe69147093552fe2f1c0d58304 },
  { art := "127", domId := "id_artA1265", textSha := 0x58fb3d5b3b3844f6b4722d6ae2c2c1f0e35aaa0132e283938b19a840de008a9e },
  { art := "128", domId := "id_artA1285", textSha := 0xce96b4f685e573622477b0424775da9a32f8efd150a84c04fa4c7d73c54070ec },
  { art := "129", domId := "id_artA1292", textSha := 0x60a3acb72f22472e135730cbfd99162236681b92e4581f48a6e15aa105ae3d11 },
  { art := "130", domId := "id_artA1299", textSha := 0x84d99ac637bd28572535d06b91225249eb50c1161b64f6440ca63892d7488be0 },
  { art := "131", domId := "id_artA1307", textSha := 0x3668881696e9e2c9ee4b79d9d4d1afff5969d427064fcf464c267fa47ccbef98 },
  { art := "133", domId := "id_artA1325", textSha := 0xb09c4f6ad928cc47b5bef17a82e7fc6541df3a740054e5814e0d9cc47e05a95f },
  { art := "148", domId := "id_artA1469", textSha := 0x2e3ddaa6a104442b8a6d24bed0c039fefe48c404260d22fce804be63f1a6f8b3 },
  { art := "148^1", domId := "id_artA8941580", textSha := 0xd5973e9dfe5d6059e8bc3f6eac962aca477dd7c380086a2c8cea6c1f3d5747fe },
  { art := "149", domId := "id_artA1474", textSha := 0xa9f38db23c34613745f6010921e83a9409b928e7c76594e4d1da9f97ce584132 },
  { art := "165", domId := "id_artA1640", textSha := 0x79111e436cb6ec9158537357b6fa26631b8cea5b275f16ae5e53db782c64da75 },
  { art := "184", domId := "id_artA1846", textSha := 0x8a42119bd212aa599a9ec1691b80c946bbe61b945c39aa13d7725e2bb6176d8a },
  { art := "186", domId := "id_artA1879", textSha := 0x86fedf3f054aa5e4b80c0a891e4ec5a9b43c88f0bee73419609614f81875f727 },
  { art := "187", domId := "id_artA1891", textSha := 0x4f48e8513b67272894fb3a59aa311708dbfb65b89b1e5830c2a24091ea4755f0 },
  { art := "191", domId := "id_artA1913", textSha := 0xffc07b07958b3a8b8a44c0c813b593fe9718bd2fd60f8f332515f5b9a067fc35 },
  { art := "192", domId := "id_artA1922", textSha := 0xf1739d127a46b6aff68b9ee172dead4f5f5e192f442d0829dfd1bf4b55577fa1 },
  { art := "193", domId := "id_artA1934", textSha := 0xcfc50d5acdfb83f3f96b80aa0b524c7b57e0ad9870891937dc287618ef56b1e2 },
  { art := "193^1", domId := "id_artA99998181", textSha := 0x49dbced035c9d5d77c8770505addf3da69e00c45d2e0e467768a6ac6dae8f7d2 },
  { art := "194", domId := "id_artA1974", textSha := 0xa09a4b011849b7ce8f7dfa0141fc949351442f7dcda4a74451e884c9a7e770e5 },
  { art := "195", domId := "id_artA1996", textSha := 0x813e39394f32282d8f52a2eb9d348eb23a0e8e2b4849331267a3de0460582d83 },
  { art := "197", domId := "id_artA2026", textSha := 0x8be4bc1b1e075088a926117debc1daf2500138f8313eb6acf93c3c973ddb65ec },
  { art := "198", domId := "id_artA2034", textSha := 0x89e89a7427aa4f36e489e8458922a326613b59facbc1c8ad21eb32ff92176b0a },
  { art := "199", domId := "id_artA2042", textSha := 0x5bbbfb52589c37330de61c0fdd2f827b125ce97aed1d8974d11a8c58008b63ad },
  { art := "200", domId := "id_artA99998215", textSha := 0xa120f08dfb3047e0d0791c8e41f7b6f6b22eb9e681172208bfc6c043427b55c9 },
  { art := "201", domId := "id_artA2053", textSha := 0xf7c1aa73a2e2f945ed936bf1cb5d18c2e76ec451bf999d409aacaa1e5f16de8f },
  { art := "205", domId := "id_artA2080", textSha := 0xdddb8e5667ed9c0811e7fedadc0cc2c251571478f1f19175aa9580b465a5dcac },
  { art := "206", domId := "id_artA2085", textSha := 0x5b77ba1e072adec685cb880bc9f29367a9590433a0cc7d767f1244fbaf3d51ad },
  { art := "208", domId := "id_artA2113", textSha := 0xb5226685bc2112a8c63b85a80871bb9e71b045224b3880db3cf6bbf21247bac8 },
  { art := "209^1", domId := "id_artA77121395", textSha := 0x067e3274fe36f250960ac0ec18873d8790860b3535f1ed35fca3f0ca5b494c47 },
  { art := "209^3", domId := "id_artA41143337", textSha := 0xf143d947eaa615301e4b13832951d71b3d724533c250270c85d68cdb5c995a73 },
  { art := "209^4", domId := "id_artA36155660", textSha := 0x64d800035dbb329caf19b325d63c0d1dbd24ab82f24f6704c5e4ff2e6b46cbde },
  { art := "209^5", domId := "id_artA97952106", textSha := 0x7088e6374846e7c8067dd32f115d803befd4d1856ed74c61d047b232c3be849a },
  { art := "209^7", domId := "id_artA7574979", textSha := 0xe3307ca329d24b0e164af5e1d5a63594375db283e0a251bed59b413aa243b573 },
  { art := "209^8", domId := "id_artA21711814", textSha := 0x10cf9852336342dce97d09d7fb60396dbf0aea20d38b8648c8378fe900a5bca9 },
  { art := "209^9", domId := "id_artA56337549", textSha := 0x83972df29e143f17749a372eab8f45673615020a12c6a94de344de224239c599 },
  { art := "209^10", domId := "id_artA96457201", textSha := 0x002cce81bd09b2e76d25bba1afe3c1d31b330fe374b7f7436eb82f2b123419fe },
  { art := "209^11", domId := "id_artA50311920", textSha := 0x10fba083b96956029a4e6b96767a77ecc6f63438d425b511a4f56cdaa503c2d7 },
  { art := "220", domId := "id_artA2220", textSha := 0x446deb5a713e0e3078526cb79d8aa1456887aff713a0c4ad6d87a4f66e95685d },
  { art := "226", domId := "id_artA2295", textSha := 0x63384eea85297bd86703a36f46e2bedd72c1accd65c62a6c9a3db1addf56d16a },
  { art := "227", domId := "id_artA2311", textSha := 0xb81365f67214e83e7948cadcf93418b0e55e00b7432b31fa8c009da16cf0fae6 },
  { art := "230", domId := "id_artA2337", textSha := 0xf4f7e0adebbfab3d6d5c28555faa2e7efa1102517e5f2dfa3b8cd4f9a5410daf },
  { art := "233", domId := "id_artA2357", textSha := 0x95997fe5a2916663e3a837d5d33ca57d61a2ee82da8028bfb22ee5b022920681 },
  { art := "234", domId := "id_artA2377", textSha := 0x2387d60326e4cb943722e8488029a8dfe74847cff8da4ae24fb9f46b0a306226 },
  { art := "235", domId := "id_artA2388", textSha := 0xea530d092f9c4aa924c240f28f4c8b8321cdc809d28b1056b5948bdaaad6b655 },
  { art := "236", domId := "id_artA2409", textSha := 0xb614d37959f0e9d9c5cfc71aca9fedbe3c58fb4c84ea2a0e862b4c7cc9adb503 },
  { art := "238", domId := "id_artA2446", textSha := 0x91bc8f94b81ffbe39b9a06674f421d91dad79020d69f981b08f2f3c68ec82488 },
  { art := "242", domId := "id_artA2504", textSha := 0x15ec78c79445cc7c7744ce306de856b2e6bbcb44a10d271cfea901ab89230696 },
  { art := "258", domId := "id_artA2717", textSha := 0x74c5c855c2d4b609d6eda7ff60c0348ea710b6f18ee5ff4f9b8119bc53dbe11d },
  { art := "260", domId := "id_artA2745", textSha := 0x6ccb23f7f5cb04116501b52f4fbd8d1a9980d1573ed5ed10f0f82db5b8e189fc },
  { art := "261", domId := "id_artA2752", textSha := 0xf636820784e50e7234c0d35860c9cb1e3f5bbdf54c8ff8c07c4c992c52d91fa7 },
  { art := "268", domId := "id_artA2842", textSha := 0x1defef89e4a040e9f9fb84ee8a854852ead01204234d17de1114031f6f1db40d },
  { art := "269", domId := "id_artA2851", textSha := 0xaaa120489ce1edfa8e015ba3514bc8e1de9cec0fa6878c22e7317d659fcd58db },
  { art := "270", domId := "id_artA2863", textSha := 0xc393d844f9a4f20a7406f3e025b3cc9dba5ba9f7b8fd848aa0076e9f242c8706 },
  { art := "272", domId := "id_artA47784533", textSha := 0x90365210d5c39ff12f1f7cd4f3f5c4952ea368b1ae557437c4405bb4eba0c36a },
  { art := "276", domId := "id_artA2946", textSha := 0xb626b7e3a53dd27fc3e05ec3b52aab83cc266fcebff013fb9b1f8be6141d9332 },
  { art := "277", domId := "id_artA2958", textSha := 0xa5015669b2029885053b00a98639e6ffe05fb36aec2e42c5797d59c9d31bbb3c },
  { art := "278", domId := "id_artA2967", textSha := 0x89ea526b38ca9f261deac84cf4237789fce3923a80641c372473b519b316dcd1 },
  { art := "279", domId := "id_artA2982", textSha := 0x0f7bfac753f7839ec20d0efc0204989d43acb6048610628e2c47a63ec35a83e1 },
  { art := "280", domId := "id_artA2992", textSha := 0x340b2e29e186010278202ea7fafaa61440e9a1668c3d2cac5345a3dc6273dcd2 },
  { art := "281", domId := "id_artA2997", textSha := 0xf814d59a8f7d7c109ac8585c3d72bfedb0f34ec792429d57111c5c4e49ce1a87 },
  { art := "281^1", domId := "id_artA46252788", textSha := 0x2f3e2957d6b9c4bfaa47699d7172363b6ef2bde2078bdd94648cf5d81c8adaab }
]

/-- Provenance theorem: pins `Legea nr. 207/2015` against `RoFiscal.BatchC.Provenance`, `CPFBridge`,
    and checks all 68 article SHA-256 digests are non-zero and pairwise distinct. -/
theorem cpf_provenance_pins_verified :
    (findBatchCLawPin "legea_207_2015_cpf").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (cpfBatchCRawSha256, cpfBatchCKeyExtractSha256) ∧
    cpfLatestAmendmentDay = cpfConsolidatedDay ∧
    cpfRawSha256 = 0x9f414d06315940faf30c1058bf45f482327b1f7108188d9b6a58c47679ab9ab0 ∧
    cpfFullArticlePins.length = 68 ∧
    cpfFullArticlePins.all (fun p => decide (0 < p.textSha)) = true ∧
    uniqueStrings (cpfFullArticlePins.map (·.art)) = true ∧
    uniqueStrings (cpfFullArticlePins.map (·.domId)) = true ∧
    uniqueNats (cpfFullArticlePins.map (·.textSha)) = true := by
  decide +kernel

/-! ### Statutory Deadline Primitives (CPF Art. 75 + CPC Art. 181 + CPF Art. 205) -/

/-- CPF Art. 75 + CPC Art. 181 alin. (1) pct. 2 & alin. (2) free-day deadline (`zile libere`):
    neither the starting communication day nor the completion day is counted inside the `freeDays`,
    so the nominal last valid day is `commDay + freeDays + 1`, rolled forward past weekends and
    statutory public holidays via `CPFBridge.nextWorkingDay`. -/
def cpcFreeDaysDeadline (commDay : Day) (freeDays : Nat)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  nextWorkingDay (commDay + (freeDays : Int) + 1) holidays

/-- Range-guarded Verdict variant of `cpcFreeDaysDeadline` (blocks outside `[2025-01-01, 2032-12-31]`). -/
def cpcFreeDaysDeadlineVerdict (commDay : Day) (freeDays : Nat)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  nextWorkingDayVerdict (commDay + (freeDays : Int) + 1) holidays

/-- Adds `months` to civil date `(y, m, d)` under CPC Art. 181 alin. (1) pct. 3:
    ends on the corresponding day of the target month, clamping to `daysInMonth y' m'` when
    the target month has fewer days (e.g., `2025-11-30 + 3 months -> 2026-02-28`). -/
def addMonthsClamped (y : Int) (m d : Nat) (months : Nat) : Day :=
  let totalZeroBased := (m - 1) + months
  let y' := y + ((totalZeroBased / 12 : Nat) : Int)
  let m' := (totalZeroBased % 12) + 1
  let maxD := daysInMonth y' m'
  let d' := if d ≤ maxD then d else maxD
  ymd y' m' d'

/-- CPF Art. 75 + CPC Art. 181 alin. (1) pct. 3 & alin. (2) month-based deadline:
    rejects invalid civil dates (`none`), computes `addMonthsClamped`, and rolls forward past non-working days. -/
def cpcMonthsDeadline (commY : Int) (commM commD months : Nat)
    (holidays : List Day := roHolidays2025_2032) : Option Day :=
  if validDate commY commM commD then
    some (nextWorkingDay (addMonthsClamped commY commM commD months) holidays)
  else
    none

/-- Range-guarded Verdict variant of `cpcMonthsDeadline`. -/
def cpcMonthsDeadlineVerdict (commY : Int) (commM commD months : Nat)
    (holidays : List Day := roHolidays2025_2032) : Verdict (Option Day) :=
  if validDate commY commM commD then
    match nextWorkingDayVerdict (addMonthsClamped commY commM commD months) holidays with
    | .value d => .value (some d)
    | .ask q _ _ => .ask q (.value none) (.value none) -- unreachable for nextWorkingDayVerdict
    | .blocked b => .blocked b
  else
    .value none

/-- CPF Art. 205 alin. (1)-(2) calendar-day deadline (special rule for Title VII Ch. IV & IV^1 rescheduling):
    counts calendar days starting the day immediately following `startDay`, expiring at 24:00 of the `days`-th
    calendar day (`startDay + days`), rolled forward past non-working days. -/
def cpfArt205CalendarDeadline (startDay : Day) (days : Nat)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  nextWorkingDay (startDay + (days : Int)) holidays

/-- Structurally terminating working-day stepper: advances `n` working days strictly after `d`. -/
def addWorkingDays (d : Day) (workingDays : Nat)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  match workingDays with
  | 0 => d
  | n + 1 =>
      let nextW := nextWorkingDay (d + 1) holidays
      addWorkingDays nextW n holidays

theorem cpcFreeDaysDeadline_ge (commDay : Day) (freeDays : Nat) (holidays : List Day) :
    commDay + (freeDays : Int) + 1 ≤ cpcFreeDaysDeadline commDay freeDays holidays :=
  nextWorkingDay_ge (commDay + (freeDays : Int) + 1) holidays

theorem cpfArt205CalendarDeadline_ge (startDay : Day) (days : Nat) (holidays : List Day) :
    startDay + (days : Int) ≤ cpfArt205CalendarDeadline startDay days holidays :=
  nextWorkingDay_ge (startDay + (days : Int)) holidays

theorem addWorkingDays_ge : ∀ (workingDays : Nat) (d : Day) (holidays : List Day),
    d + (workingDays : Int) ≤ addWorkingDays d workingDays holidays
  | 0, d, _ => by simp [addWorkingDays]
  | n + 1, d, holidays => by
      simp only [addWorkingDays]
      have h1 : d + 1 ≤ nextWorkingDay (d + 1) holidays := nextWorkingDay_ge (d + 1) holidays
      have ih := addWorkingDays_ge n (nextWorkingDay (d + 1) holidays) holidays
      grind

/-! ## 1. Art. 92 — Fiscal Inactivity & Reactivation -/

/-- Entity legal form for `Art. 92` scope (`Art. 92(1)` covers PJ and entities without legal personality;
    `Art. 92(1^2)` covers PJ only; natural persons are outside Art. 92). -/
inductive Art92EntityForm where
  | legalPerson
  | unincorporatedEntity
  | naturalPerson
deriving DecidableEq, Repr

/-- Insolvency / dissolution carve-out status under `Art. 92(1^1)` and `Art. 92(8)`. -/
inductive Art92InsolvencyStatus where
  | activeOrdinary
  | simplifiedInsolvency
  | bankruptcy
  | dissolutionDecided
deriving DecidableEq, Repr

/-- Complete catalog of statutory inactivity grounds under consolidated `Art. 92(1)` lit. a)-g)
    and `Art. 92(1^2)` lit. a)-b) (added by `Legea nr. 239/2025`, effective `2025-12-18`). -/
inductive InactivityGround where
  | noFilingInSemester            -- Art. 92(1) lit. a): no statutory filing fulfilled during a calendar semester
  | evadesControlFakeDomicile     -- Art. 92(1) lit. b): evades central control via unidentifiable fiscal domicile data
  | notOperatingAtDomicile        -- Art. 92(1) lit. c): central authority finds entity does not operate at declared domicile
  | tradeRegTempInactivity        -- Art. 92(1) lit. d): temporary inactivity registered at Trade Register
  | expiredCompanyDuration        -- Art. 92(1) lit. e): company's operating duration expired
  | noStatutoryOrgans             -- Art. 92(1) lit. f): company lacks statutory organs
  | expiredRegisteredOfficeTitle  -- Art. 92(1) lit. g): registered office lease/title duration expired
  | noRoOrTreasuryPaymentAccount  -- Art. 92(1^2) lit. a) (Legea 239/2025): PJ has no RO payment account or Treasury account
  | annualFinStatementsOverdue5m  -- Art. 92(1^2) lit. b) (Legea 239/2025): PJ failed to file annual financial statements within 5 months
deriving DecidableEq, Repr

/-- Statutory prior-notice cure period in days before declaring inactivity:
    - `Art. 92(2)` -> `Art. 107(1)`: **15 days** for `lit. a)` (non-filing in a calendar semester).
    - `Art. 92(3)`: **30 days** for `lit. f)` (no statutory organs) and `lit. g)` (expired registered office title).
    - `0` days (no pre-declaration cure window in Art. 92(2)-(3)) for the other grounds. -/
def inactivityNoticeCureDays : InactivityGround → Nat
  | .noFilingInSemester => 15
  | .noStatutoryOrgans => 30
  | .expiredRegisteredOfficeTitle => 30
  | _ => 0

/-- Whether a ground belongs to `Art. 92(1^2)` (added by `Legea nr. 239/2025`, effective `2025-12-18`, PJ only). -/
def InactivityGround.isArt92_1_2 : InactivityGround → Bool
  | .noRoOrTreasuryPaymentAccount => true
  | .annualFinStatementsOverdue5m => true
  | _ => false

/-- Whether a ground belongs to `Art. 92(1)` lit. d)-g) (Trade Register / corporate status grounds). -/
def InactivityGround.isLitDToG : InactivityGround → Bool
  | .tradeRegTempInactivity => true
  | .expiredCompanyDuration => true
  | .noStatutoryOrgans => true
  | .expiredRegisteredOfficeTitle => true
  | _ => false

/-- Earliest lawful day to issue an inactivity declaration after a mandatory `Art. 92(2)` (15-day)
    or `Art. 92(3)` (30-day) notice was communicated on `noticeCommDay` (day after cure term expires). -/
def inactivityEarliestDeclarationDay (ground : InactivityGround) (noticeCommDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  let cureDays := inactivityNoticeCureDays ground
  if cureDays == 0 then
    noticeCommDay
  else
    cpcFreeDaysDeadline noticeCommDay cureDays holidays + 1

/-- Fact record for evaluating an `Art. 92` fiscal inactivity declaration (no default field values). -/
structure InactivityDeclarationFacts where
  entityForm : Art92EntityForm
  insolvencyStatus : Art92InsolvencyStatus
  ground : InactivityGround
  groundPresent : Bool
  declarationDay : Day
  noticeCommDay : Option Day
  curedWithinNoticeWindow : Bool
deriving DecidableEq, Repr

/-- Evaluates whether ANAF may lawfully declare a taxpayer fiscally inactive under consolidated `Art. 92(1)-(3)`. -/
def canDeclareInactive (f : InactivityDeclarationFacts)
    (holidays : List Day := roHolidays2025_2032) : Bool :=
  if !f.groundPresent then false
  else
    let formEligible :=
      match f.entityForm with
      | .naturalPerson => false
      | .unincorporatedEntity => !f.ground.isArt92_1_2
      | .legalPerson => true
    let effectiveDateOk :=
      if f.ground.isArt92_1_2 then decide (legea239_2025_effDay ≤ f.declarationDay) else true
    let insolvencyCarveOutOk :=
      match f.insolvencyStatus with
      | .activeOrdinary => true
      | .simplifiedInsolvency | .bankruptcy | .dissolutionDecided =>
          f.ground == .noFilingInSemester
    let noticeCureOk :=
      let cureDays := inactivityNoticeCureDays f.ground
      if cureDays == 0 then true
      else
        match f.noticeCommDay with
        | none => false
        | some commDay =>
            !f.curedWithinNoticeWindow &&
            decide (inactivityEarliestDeclarationDay f.ground commDay holidays ≤ f.declarationDay)
    formEligible && effectiveDateOk && insolvencyCarveOutOk && noticeCureOk

/-- Fact record for evaluating `Art. 92(5)-(8)` fiscal reactivation (no default field values). -/
structure ReactivationFacts where
  insolvencyStatus : Art92InsolvencyStatus
  originalGround : InactivityGround
  allFilingsFulfilled : Bool
  obligationsAssessedByAnaf : Bool
  overdueTaxBani : Bani
  anafVerifiedDomicileOperation : Bool
  triggeringGroundCured : Bool
  noOtherLitDToGGround : Bool
deriving DecidableEq, Repr

/-- Evaluates whether a fiscally inactive taxpayer qualifies for reactivation under `Art. 92(5)-(8)`:
    - `Art. 92(8)`: simplified insolvency / bankruptcy / dissolution reactivates solely on filing compliance (`Art. 92(7)` included).
    - `Art. 92(5)`: requires filing compliance (`allFilingsFulfilled || obligationsAssessedByAnaf`) AND zero overdue tax (`overdueTaxBani ≤ 0`).
    - `Art. 92(5^1)`: for `lit. b)` and `lit. c)`, additionally requires central tax authority verification of operation at declared domicile.
    - `Art. 92(6)`: for `lit. d)-g)`, additionally requires curing the triggering ground AND no other `lit. d)-g)` ground.
    - `Art. 92(7^1)`: for `Art. 92(1^2)`, additionally requires curing the `(1^2)` ground AND no other `lit. d)-g)` ground. -/
def canReactivate (f : ReactivationFacts) : Bool :=
  let filingsOk := f.allFilingsFulfilled || f.obligationsAssessedByAnaf
  match f.insolvencyStatus with
  | .simplifiedInsolvency | .bankruptcy | .dissolutionDecided =>
      filingsOk
  | .activeOrdinary =>
      let base5 := filingsOk && decide (f.overdueTaxBani ≤ 0)
      match f.originalGround with
      | .noFilingInSemester => base5
      | .evadesControlFakeDomicile | .notOperatingAtDomicile =>
          base5 && f.anafVerifiedDomicileOperation
      | .tradeRegTempInactivity | .expiredCompanyDuration
      | .noStatutoryOrgans | .expiredRegisteredOfficeTitle =>
          base5 && f.triggeringGroundCured && f.noOtherLitDToGGround
      | .noRoOrTreasuryPaymentAccount | .annualFinStatementsOverdue5m =>
          base5 && f.triggeringGroundCured && f.noOtherLitDToGGround

/-- `Art. 92(12)`: maximum registry entry delay from decision communication = `5` days. -/
def art92RegistryEntryMaxDays : Nat := 5

/-- `Art. 92(13)`: inactivity or reactivation decision produces effects vis-a-vis third parties starting
    on the day immediately following entry in the public ANAF registry (`registryEntryDay + 1`). -/
def art92ThirdPartyEffectDay (registryEntryDay : Day) : Day :=
  registryEntryDay + 1

/-- `Art. 92(4^1)-(4^3)` (`Legea nr. 239/2025`): statutory 1-year non-reactivation dissolution trigger.
    Returns `true` when `evalDay` is strictly past 1 year from inactivity declaration (or past Trade Register
    temporary inactivity expiry under `(4^3)`), entity has not reactivated, and ANAF must file dissolution
    request (unless subject to criminal referrals per `(4^2)`). -/
def art92AnafMustRequestDissolution (declY : Int) (declM declD : Nat) (evalDay : Day)
    (reactivated : Bool) (hasCriminalReferral : Bool)
    (tradeRegTempExpiry : Option Day) : Bool :=
  if reactivated || hasCriminalReferral then false
  else
    match tradeRegTempExpiry with
    | some expDay => decide (expDay < evalDay)
    | none => decide (addYears declY declM declD 1 < evalDay)

/-- Universal invariant (`Art. 92(1)/(1^2)`): a natural person can NEVER be declared fiscally inactive under Art. 92. -/
theorem art92_natural_person_never_inactive (f : InactivityDeclarationFacts) (holidays : List Day)
    (h : f.entityForm = .naturalPerson) :
    canDeclareInactive f holidays = false := by
  unfold canDeclareInactive
  rw [h]
  split <;> simp

/-- Universal invariant (`Art. 92(1^1)`): an entity in simplified insolvency, bankruptcy, or dissolution
    cannot be declared inactive on any ground other than `lit. a)` (`noFilingInSemester`). -/
theorem art92_insolvency_only_lit_a (f : InactivityDeclarationFacts) (holidays : List Day)
    (hIns : f.insolvencyStatus = .simplifiedInsolvency ∨
            f.insolvencyStatus = .bankruptcy ∨
            f.insolvencyStatus = .dissolutionDecided)
    (hNotA : f.ground ≠ .noFilingInSemester) :
    canDeclareInactive f holidays = false := by
  unfold canDeclareInactive
  have hbeq : (f.ground == .noFilingInSemester) = false := beq_false_of_ne hNotA
  split
  · rfl
  · rcases hIns with h1 | h2 | h3
    · simp [h1, hbeq]
    · simp [h2, hbeq]
    · simp [h3, hbeq]

/-- Universal invariant (`Art. 92(2)` + `Art. 107(1)`): inactivity under `lit. a)` CANNOT be declared
    before expiry of the 15-day notice cure window (and never without prior notice). -/
theorem art92_lit_a_requires_15day_cure_elapsed (f : InactivityDeclarationFacts) (holidays : List Day)
    (hg : f.ground = .noFilingInSemester)
    (commDay : Day) (hcomm : f.noticeCommDay = some commDay)
    (hearly : f.declarationDay ≤ cpcFreeDaysDeadline commDay 15 holidays) :
    canDeclareInactive f holidays = false := by
  unfold canDeclareInactive
  split
  · rfl
  · simp only [hg, inactivityNoticeCureDays, hcomm, inactivityEarliestDeclarationDay]
    have h15 : ((15 : Nat) == 0) = false := rfl
    rw [h15]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : ¬ (cpcFreeDaysDeadline commDay 15 holidays + 1 ≤ f.declarationDay) := by grind
    simp [hlt]

/-- Universal invariant (`Art. 92(5^1)`): reactivation after `lit. b)` or `lit. c)` ALWAYS fails
    unless ANAF verifies operation at the declared fiscal domicile (for ordinary entities). -/
theorem art92_lit_bc_reactivation_requires_domicile_check (f : ReactivationFacts)
    (hOrd : f.insolvencyStatus = .activeOrdinary)
    (hbc : f.originalGround = .evadesControlFakeDomicile ∨ f.originalGround = .notOperatingAtDomicile)
    (hno : f.anafVerifiedDomicileOperation = false) :
    canReactivate f = false := by
  unfold canReactivate
  rcases hbc with h1 | h2
  · simp [hOrd, h1, hno]
  · simp [hOrd, h2, hno]

/-- Universal invariant (`Art. 92(5)(b)` vs `Art. 92(8)`): overdue tax debt blocks reactivation for ordinary
    entities, whereas an insolvent/bankrupt/dissolved entity reactivates under `Art. 92(8)` once filings are complete. -/
theorem art92_debt_blocks_ordinary_but_not_insolvency_reactivation (f : ReactivationFacts)
    (hDebt : 0 < f.overdueTaxBani) :
    (f.insolvencyStatus = .activeOrdinary → canReactivate f = false) ∧
    (f.insolvencyStatus = .bankruptcy → f.allFilingsFulfilled = true → canReactivate f = true) := by
  constructor
  · intro hOrd
    have hnotle : ¬ (f.overdueTaxBani ≤ 0) := by grind
    unfold canReactivate
    cases hg : f.originalGround <;> simp [hOrd, hnotle]
  · intro hBank hFil
    unfold canReactivate
    simp [hBank, hFil]

/-! ## 2. Arts. 113–133 Tax Inspection & Arts. 148–149 Documentary Check -/

/-- Taxpayer size classification for `Art. 122(2)` notice and `Art. 126(1)` duration caps. -/
inductive TaxpayerSize where
  | large
  | medium
  | other
deriving DecidableEq, Repr

/-- Taxpayer profile capturing all `Art. 126(1)` duration criteria (no default field values). -/
structure TaxpayerInspectionProfile where
  size : TaxpayerSize
  hasSecondaryEstablishments : Bool
  isNonResident : Bool
deriving DecidableEq, Repr

/-- `Art. 122(2)`: mandatory advance notice period before inspection start (`30` days large; `15` days others). -/
def inspectionAdvanceNoticeDays : TaxpayerSize → Nat
  | .large => 30
  | .medium => 15
  | .other => 15

/-- `Art. 122(4)`: statutory exceptions permitting communication of the inspection notice AT inspection start. -/
inductive ImmediateNoticeException where
  | insolvency
  | postUnannouncedControl
  | extensionToOtherPeriodsOrClaims
  | remakeAfterAppealDecision
  | taxpayerRequestRequiringInspection
deriving DecidableEq, Repr

/-- `Art. 122(2)-(4)` notice compliance check: either waived by taxpayer (`(3)`), covered by an immediate-start
    exception (`(4)`), or communicated at least `30` / `15` free days (CPC Art. 181) before start day. -/
def inspectionNoticeCompliant (size : TaxpayerSize) (noticeCommDay startDay : Day)
    (taxpayerWaived : Bool) (immediateException : Option ImmediateNoticeException)
    (holidays : List Day := roHolidays2025_2032) : Bool :=
  if taxpayerWaived || immediateException.isSome then true
  else decide (cpcFreeDaysDeadline noticeCommDay (inspectionAdvanceNoticeDays size) holidays < startDay)

/-- `Art. 126(1)`: maximum tax inspection duration in calendar days:
    - `lit. a)`: **180 days** for large taxpayers, taxpayers with secondary establishments (regardless of size!), and non-residents;
    - `lit. b)`: **90 days** for medium taxpayers;
    - `lit. c)`: **45 days** for other taxpayers. -/
def inspectionMaxDurationDays (p : TaxpayerInspectionProfile) : Nat :=
  if p.size == .large || p.hasSecondaryEstablishments || p.isNonResident then
    180
  else if p.size == .medium then
    90
  else
    45

/-- `Art. 126(2)`: double-duration statutory termination threshold (**360 / 180 / 90 days**). -/
def inspectionDoubleDurationLimit (p : TaxpayerInspectionProfile) : Nat :=
  2 * inspectionMaxDurationDays p

/-- `Art. 127`: statutory suspension categories for tax inspection. -/
inductive InspectionSuspensionKind where
  | authorityStandardArt127_1          -- Art. 127(1)(a)-(i),(j) & (2): max 6 months
  | authorityJudicialOrSeizureArt127_1_i1 -- Art. 127(1)(i^1) & (2): exempt from 6-month cap
  | authorityApaArt127_1_i2            -- Art. 127(1)(i^2) & (2): exempt from 6-month cap
  | taxpayerRequestedArt127_3          -- Art. 127(3): max 3 months
  | pendingPriorAppealOrCourtArt127_4  -- Art. 127(4): resumes after decision / final judgment
deriving DecidableEq, Repr

/-- Maximum legal suspension duration in months under `Art. 127(2)-(4)` (`none` = no fixed month ceiling). -/
def inspectionSuspensionMaxMonths : InspectionSuspensionKind → Option Nat
  | .authorityStandardArt127_1 => some 6
  | .taxpayerRequestedArt127_3 => some 3
  | .authorityJudicialOrSeizureArt127_1_i1 => none
  | .authorityApaArt127_1_i2 => none
  | .pendingPriorAppealOrCourtArt127_4 => none

/-- Clips half-open suspension intervals `[s, e)` to `[startDay, evalDay)` and computes their exact
    set-theoretic union length via `CPFBridge.unionLength` so overlapping suspensions are never double-counted. -/
def clippedSuspensionDays (startDay evalDay : Day) (suspensions : List (Day × Day)) : Nat :=
  let clipped := suspensions.map (fun iv => (max iv.1 startDay, min iv.2 evalDay))
  (unionLength clipped).toNat

/-- Effective net duration of a tax inspection from `startDay` to `evalDay` excluding legal suspension
    periods per `Art. 126(2)` and `Art. 127(7)` (and Art. 130(2) hearing delay when supplied as an excluded interval). -/
def effectiveInspectionDays (startDay evalDay : Day) (suspensions : List (Day × Day)) : Nat :=
  if evalDay ≤ startDay then 0
  else
    let gross := (evalDay - startDay).toNat
    let susp := clippedSuspensionDays startDay evalDay suspensions
    gross - susp

/-- Legal lifecycle status of a tax inspection under `Art. 126(1)-(3)`. -/
inductive InspectionDurationStatus where
  | withinPrimaryLimit          -- effectiveDays ≤ maxDuration (180 / 90 / 45)
  | exceededPrimaryBeforeDouble -- maxDuration < effectiveDays ≤ 2 * maxDuration
  | terminatedDoubleDuration    -- effectiveDays > 2 * maxDuration: Art. 126(2) termination without decision + Art. 126(3) no Art. 111(2)(b) suspension!
deriving DecidableEq, Repr

/-- Evaluates tax inspection duration status under `Art. 126(1)-(2)`. -/
def evaluateInspectionDuration (p : TaxpayerInspectionProfile)
    (startDay evalDay : Day) (suspensions : List (Day × Day)) : InspectionDurationStatus :=
  let eff := effectiveInspectionDays startDay evalDay suspensions
  let primary := inspectionMaxDurationDays p
  let dbl := inspectionDoubleDurationLimit p
  if eff ≤ primary then .withinPrimaryLimit
  else if eff ≤ dbl then .exceededPrimaryBeforeDouble
  else .terminatedDoubleDuration

/-- `Art. 126(2)`: whether a tax inspection terminated by double duration may lawfully issue an assessment
    decision / RIF / non-modification decision (`false` when terminated!). -/
def inspectionMayIssueDecision (status : InspectionDurationStatus) : Bool :=
  status != .terminatedDoubleDuration

/-- `Art. 126(3)`: whether `Art. 111(2)` lit. b) prescription suspension remains applicable (`false` when
    terminated under `Art. 126(2)`!). -/
def inspectionPreservesArt111_2_b_Suspension (status : InspectionDurationStatus) : Bool :=
  status != .terminatedDoubleDuration

/-- `Art. 126(2)` sentence 2: a double-duration-terminated inspection may be resumed **at most once**
    for the same period and obligations, with approval of the hierarchically superior authority,
    and within the `Art. 117(1)` prescription period. -/
def canResumeTerminatedInspection (priorResumptions : Nat)
    (hasSuperiorApproval : Bool) (withinPrescriptionArt117 : Bool) : Bool :=
  decide (priorResumptions == 0) && hasSuperiorApproval && withinPrescriptionArt117

/-- `Art. 130(2)`: minimum working-day notice between draft RIF communication and final discussion (`5` large / `3` others). -/
def finalDiscussionMinWorkingDays : TaxpayerSize → Nat
  | .large => 5
  | .medium => 3
  | .other => 3

/-- `Art. 130(5)`: written taxpayer observations deadline in working days from inspection close (`7` large / `5` others). -/
def writtenObservationsMaxWorkingDays : TaxpayerSize → Nat
  | .large => 7
  | .medium => 5
  | .other => 5

/-- `Art. 131(5)` & `Art. 149(6)`: maximum working days to emit the assessment decision (`25` working days). -/
def assessmentDecisionEmissionMaxWorkingDays : Nat := 25

/-- `Art. 133(2)`: maximum working days to emit a taxpayer-requested provisional assessment decision (`10` large / `5` others). -/
def provisionalDecisionMaxWorkingDays : TaxpayerSize → Nat
  | .large => 10
  | .medium => 5
  | .other => 5

/-- `Art. 133(1^1)`: threshold day count (half of `Art. 126(1)` duration) after which taxpayer may request
    a provisional assessment decision if not notified of a completed period/tax (`90 / 45 / 22` whole days;
    note `45 / 2 = 22.5`, so exact `Rat` check is `2 * elapsedDays ≥ maxDuration`). -/
def canRequestProvisionalDecisionArt133_1_1 (p : TaxpayerInspectionProfile)
    (notifiedOfPeriodCompletion : Bool) (elapsedDays : Nat) : Bool :=
  notifiedOfPeriodCompletion || decide (inspectionMaxDurationDays p ≤ 2 * elapsedDays)

/-! ### Arts. 148–149 — Documentary Check (*Verificarea documentară*) -/

/-- `Art. 149(2)`: statutory baseline window for taxpayer to submit requested documents (`30` days). -/
def docCheckBaseDocumentDays : Nat := 30

/-- `Art. 149(2)` document submission deadline (30 free days + any approved extension, rolled via `CPFBridge`). -/
def docCheckDocumentDeadline (noticeCommDay : Day) (approvedExtensionDays : Nat)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  cpcFreeDaysDeadline noticeCommDay (docCheckBaseDocumentDays + approvedExtensionDays) holidays

/-- `Art. 149(4)`: a documentary-check assessment decision issued without taxpayer hearing is **NULL**,
    unless the taxpayer waived the hearing in writing. -/
def docCheckDecisionNotNullArt149_4 (hearingHeld : Bool) (writtenHearingWaiver : Bool) : Bool :=
  hearingHeld || writtenHearingWaiver

/-- `Art. 149(5)`: taxpayer written observations window after hearing (`5` working days, extendable by max `5` working days = `10`). -/
def docCheckObservationsWorkingDays (extensionDays : Nat) : Nat :=
  5 + min extensionDays 5

/-- `Art. 149(6)`: maximum deadline to emit documentary-check decision (`25` working days from hearing date). -/
def docCheckDecisionEmissionDeadline (hearingDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  addWorkingDays hearingDay assessmentDecisionEmissionMaxWorkingDays holidays

/-- `Art. 126(1)` exact alignment with `RoFiscal.BatchC.Provenance` constants and exact `360 / 180 / 90` double limits. -/
theorem art126_limits_match_provenance :
    inspectionMaxDurationDays { size := .large, hasSecondaryEstablishments := false, isNonResident := false } =
      cpfInspectionMaxDaysLarge ∧
    inspectionMaxDurationDays { size := .medium, hasSecondaryEstablishments := false, isNonResident := false } =
      cpfInspectionMaxDaysMedium ∧
    inspectionMaxDurationDays { size := .other, hasSecondaryEstablishments := false, isNonResident := false } =
      cpfInspectionMaxDaysOther ∧
    inspectionDoubleDurationLimit { size := .large, hasSecondaryEstablishments := false, isNonResident := false } = 360 ∧
    inspectionDoubleDurationLimit { size := .medium, hasSecondaryEstablishments := false, isNonResident := false } = 180 ∧
    inspectionDoubleDurationLimit { size := .other, hasSecondaryEstablishments := false, isNonResident := false } = 90 := by
  decide +kernel

/-- Universal invariant (`Art. 126(1)(a)`): having secondary establishments OR being non-resident promotes
    ANY taxpayer (even small/medium) to the `180`-day primary / `360`-day double limit. -/
theorem art126_secondary_or_nonresident_gives_180_360 (p : TaxpayerInspectionProfile)
    (h : p.hasSecondaryEstablishments = true ∨ p.isNonResident = true) :
    inspectionMaxDurationDays p = 180 ∧ inspectionDoubleDurationLimit p = 360 := by
  unfold inspectionDoubleDurationLimit inspectionMaxDurationDays
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Universal invariant (`Art. 126(2)` & `Art. 127(7)`): adding legal suspensions never increases
    effective inspection duration (always `≤` gross elapsed days). -/
theorem art127_suspension_le_gross (startDay evalDay : Day) (suspensions : List (Day × Day)) :
    effectiveInspectionDays startDay evalDay suspensions ≤
      effectiveInspectionDays startDay evalDay [] := by
  unfold effectiveInspectionDays
  split
  · exact Nat.le_refl 0
  · simp [clippedSuspensionDays, unionLength, mergeIntervals, sortIntervalsByStart, intervalsTotalLength]

/-- Universal invariant (`Art. 126(2)-(3)`): once effective duration strictly exceeds `2 * maxDuration`,
    inspection terminates without decision AND loses `Art. 111(2)(b)` prescription suspension. -/
theorem art126_2_double_duration_terminates (p : TaxpayerInspectionProfile)
    (startDay evalDay : Day) (suspensions : List (Day × Day))
    (h : inspectionDoubleDurationLimit p < effectiveInspectionDays startDay evalDay suspensions) :
    let st := evaluateInspectionDuration p startDay evalDay suspensions
    st = .terminatedDoubleDuration ∧
    inspectionMayIssueDecision st = false ∧
    inspectionPreservesArt111_2_b_Suspension st = false := by
  unfold evaluateInspectionDuration inspectionDoubleDurationLimit at *
  have h1 : ¬ (effectiveInspectionDays startDay evalDay suspensions ≤ inspectionMaxDurationDays p) := by omega
  have h2 : ¬ (effectiveInspectionDays startDay evalDay suspensions ≤ 2 * inspectionMaxDurationDays p) := by omega
  simp [h1, h2, inspectionMayIssueDecision, inspectionPreservesArt111_2_b_Suspension]

/-- Universal invariant (`Art. 126(2)`): a second resumption (`priorResumptions ≥ 1`) is ALWAYS barred. -/
theorem art126_2_max_one_resumption (prior : Nat) (hSup hPres : Bool) (h : 1 ≤ prior) :
    canResumeTerminatedInspection prior hSup hPres = false := by
  unfold canResumeTerminatedInspection
  have hne : (prior == 0) = false := by
    cases prior with
    | zero => omega
    | succ _ => rfl
  simp [hne]

/-- Universal invariant (`Art. 149(4)`): a documentary-check assessment decision with neither hearing
    nor written waiver is ALWAYS null (`false`). -/
theorem art149_4_no_hearing_no_waiver_is_null :
    docCheckDecisionNotNullArt149_4 false false = false := rfl

/-! ## 3. Arts. 184–209 Classic Rescheduling & Arts. 209^1–209^14 Simplified Rescheduling -/

/-- Debtor legal category for minimum/maximum rescheduling debt thresholds (`Art. 184(7)` & `Art. 209^1(7)`). -/
inductive ReschedulingDebtorKind where
  | naturalPerson             -- PF: min 500 lei (classic & simplified); simplified max 100,000 lei
  | unincorporatedAssociation -- Asocieri fara PJ: min 2,000 lei; simplified max 100,000 lei
  | legalPerson               -- PJ: min 5,000 lei; simplified max 400,000 lei
deriving DecidableEq, Repr

/-- `Art. 184(7)` & `Art. 209^1(7)`: minimum total debt threshold in bani (`500 / 2,000 / 5,000 lei`). -/
def reschedulingMinDebtBani : ReschedulingDebtorKind → Bani
  | .naturalPerson => 50000
  | .unincorporatedAssociation => 200000
  | .legalPerson => 500000

/-- Guarantee coverage regime for classic rescheduling (`Art. 184(1)`, `Art. 186(4)`, `Art. 193(3)`, `Art. 206`). -/
inductive ClassicGuaranteeCoverage where
  | fullRequired         -- Art. 193(13)-(15) full guarantee: up to 60 months + Art. 208 deferral
  | partialAbove50Pct    -- Art. 186(4)(c) >50% but <100% required: up to 60 months, NO Art. 208 deferral
  | partialBelow50Pct    -- Art. 186(4)(b) <50%: max 6 months, NO Art. 208 deferral
  | noAssets             -- Art. 186(4)(a) no property to pledge: max 6 months, NO Art. 208 deferral
  | publicEntityExempt   -- Art. 193(3) public institutions/universities: exempt, up to 60 months + Art. 208 deferral
  | lowFiscalRiskArt206  -- Art. 206(1)-(2) low fiscal risk: min 20% guarantee, max 12 months, defers penalties + 50% interest
deriving DecidableEq, Repr

/-- Guarantee instrument class under `Art. 193(6)` & `Art. 197(1)`. -/
inductive ClassicGuaranteeForm where
  | treasuryCash               -- Art. 193(6)(a): cash deposit at State Treasury
  | bankLetterOrInsurance      -- Art. 193(6)(b): bank guarantee letter or guarantee insurance policy (Art. 211)
  | debtorAssetSeizure         -- Art. 193(6)(c): conservatory seizure on debtor assets
  | thirdPartyMortgageOrPledge -- Art. 193(6)(d): mortgage/pledge on third-party unencumbered assets
  | mixedWithAssets            -- Combination including (c) or (d)
deriving DecidableEq, Repr

/-- Whether the ENTIRE classic rescheduling guarantee consists of Treasury cash and/or bank letter/insurance
    (`Art. 197(1)` sentence 2 trigger for preferential `0.015%/day` interest and `Art. 193(14)` 0% surcharge). -/
def ClassicGuaranteeForm.isAllLiquidOrBank : ClassicGuaranteeForm → Bool
  | .treasuryCash => true
  | .bankLetterOrInsurance => true
  | .debtorAssetSeizure => false
  | .thirdPartyMortgageOrPledge => false
  | .mixedWithAssets => false

/-- Maximum classic rescheduling duration in months (`Art. 184(1)`, `Art. 186(4)`, `Art. 206(1)`). -/
def classicMaxMonths : ClassicGuaranteeCoverage → Nat
  | .fullRequired => 60
  | .partialAbove50Pct => 60
  | .partialBelow50Pct => 6
  | .noAssets => 6
  | .publicEntityExempt => 60
  | .lowFiscalRiskArt206 => 12

/-- Whether classic rescheduling defers Art. 176 late-payment penalties for cancellation upon completion
    (`Art. 208(1),(3)` vs `Art. 186(4)(a)-(c)`). -/
def classicDefersLatePenalties : ClassicGuaranteeCoverage → Bool
  | .fullRequired => true
  | .publicEntityExempt => true
  | .lowFiscalRiskArt206 => true
  | .partialAbove50Pct => false
  | .partialBelow50Pct => false
  | .noAssets => false

/-- `Art. 193(13)` vs `Art. 193(14)`: additional guarantee surcharge percentage over rescheduled sum
    depending on guarantee form and duration in months (`0%` for cash/bank/insurance; `0/4/8/12/16%` for assets). -/
def classicGuaranteeSurchargePct (form : ClassicGuaranteeForm) (months : Nat) : Nat :=
  if form.isAllLiquidOrBank then 0
  else if months ≤ 12 then 0
  else if months ≤ 24 then 4
  else if months ≤ 36 then 8
  else if months ≤ 48 then 12
  else 16

/-- Exact required guarantee value in bani (`Rat`) under `Art. 193(13)-(14)` & `Art. 208(2)`:
    covers rescheduled sum + rescheduling interest + deferred penalties + surcharge% of rescheduled sum. -/
def classicRequiredGuaranteeBaniRat (rescheduledBani interestBani deferredPenaltiesBani : Bani)
    (form : ClassicGuaranteeForm) (months : Nat) : Rat :=
  let base : Rat := (rescheduledBani : Rat) + (interestBani : Rat) + (deferredPenaltiesBani : Rat)
  let pct : Nat := classicGuaranteeSurchargePct form months
  base + (rescheduledBani : Rat) * ((pct : Rat) / 100)

/-- Date-aware `Art. 193(2)-(3)` guarantee exemption check:
    - `Art. 193(3)`: public entities are ALWAYS exempt (unless holding assets under `(4)`).
    - `Art. 193(2)` small-debt exemption (PF `< 5,000 lei`, assoc `< 10,000 lei`, PJ `< 20,000 lei`):
      **REPEALED** effective `2023-04-06` by `OUG nr. 20/2023`! Returns `false` for all `asOf ≥ 2023-04-06`. -/
def classicGuaranteeExempt (asOf : Day) (isPublicEntityArt193_3 : Bool)
    (kind : ReschedulingDebtorKind) (debtBani : Bani) : Bool :=
  if isPublicEntityArt193_3 then true
  else if oug20_2023_effDay ≤ asOf then false
  else
    match kind with
    | .naturalPerson => decide (debtBani < 500000)
    | .unincorporatedAssociation => decide (debtBani < 1000000)
    | .legalPerson => decide (debtBani < 2000000)

/-- `Art. 197(1)` sentence 1: standard classic rescheduling daily interest rate = `0.02%/day` (`2 / 10000`). -/
def classicStandardDailyRate : Rate :=
  { num := 2, den := 10000, den_pos := by omega }

/-- `Art. 197(1)` sentence 2: preferential daily interest rate = **`0.015%/day`** (`15 / 100000`) when
    entire guarantee is Treasury cash and/or bank guarantee letter / guarantee insurance policy. -/
def classicPreferentialDailyRate : Rate :=
  { num := 15, den := 100000, den_pos := by omega }

/-- Selects the exact `Art. 197(1)` daily interest rate based on guarantee instrument class. -/
def classicDailyInterestRate (form : ClassicGuaranteeForm) : Rate :=
  if form.isAllLiquidOrBank then classicPreferentialDailyRate else classicStandardDailyRate

/-- Exact classic rescheduling daily interest (`Rat` bani) over `days` on a positive instalment principal. -/
def classicInterestDueRat (principalBani : Bani) (days : Nat) (form : ClassicGuaranteeForm) : Rat :=
  if principalBani ≤ 0 then 0
  else (principalBani : Rat) * (days : Rat) * (classicDailyInterestRate form).toRat

/-- `Art. 198(2)` & `Art. 199(3)` & `Art. 209^8(2)` & `Art. 209^9(3)`: statutory `5%` late-instalment / revocation penalty rate. -/
def reschedulingFivePctPenaltyRate : Rate :=
  { num := 5, den := 100, den_pos := by omega }

/-- Exact `5%` penalty (`Rat` bani) for late instalment (`Art. 198(2)` / `Art. 209^8(2)`) or revocation
    (`Art. 199(3)` / `Art. 209^9(3)`), respecting the `Art. 199(4)` / `Art. 209^9(4)` carve-out for Art. 181 claims. -/
def reschedulingPenaltyDueRat (unpaidAmountBani : Bani) (subjectToArt181OnRevocation : Bool) : Rat :=
  if subjectToArt181OnRevocation || unpaidAmountBani ≤ 0 then 0
  else (unpaidAmountBani : Rat) * reschedulingFivePctPenaltyRate.toRat

/-- Outcome of deferred late-payment penalties (`Art. 208(1),(3)-(5)` & `Art. 186(4)`). -/
inductive DeferredPenaltyOutcome where
  | includedInScheduleNotDeferred -- Art. 186(4): no assets / insufficient guarantee
  | cancelledOnCompletion         -- Art. 208(3): rescheduling completed successfully
  | dueAndEnforcedOnRevocation    -- Art. 208(4)-(5): rescheduling lost validity
  | currentlyDeferred             -- Art. 208(1): rescheduling active
deriving DecidableEq, Repr

/-- Lifecycle status of a rescheduling decision. -/
inductive ReschedulingLifecycle where
  | active
  | completed
  | revoked
deriving DecidableEq, Repr

/-- Resolves the legal fate of Art. 176 late-payment penalties under classic rescheduling (`Art. 208` + `Art. 186(4)`). -/
def classicLatePenaltyOutcome (cov : ClassicGuaranteeCoverage)
    (lifecycle : ReschedulingLifecycle) : DeferredPenaltyOutcome :=
  if !classicDefersLatePenalties cov then .includedInScheduleNotDeferred
  else
    match lifecycle with
    | .active => .currentlyDeferred
    | .completed => .cancelledOnCompletion
    | .revoked => .dueAndEnforcedOnRevocation

/-- Date-aware annual cap on classic rescheduling maintenance (`Art. 200(1)`) and modification (`Art. 195(2)`):
    - Pre-`2023-04-06` (before `OUG nr. 20/2023`): **2×** per calendar year;
    - Live consolidated law (`asOf ≥ 2023-04-06`, confirmed in `Legea nr. 239/2025`): **1×** per calendar year or fraction thereof. -/
def classicMaxMaintenancePerYear (asOf : Day) : Nat :=
  if asOf < oug20_2023_effDay then 2 else 1

/-- Fact record for classic rescheduling eligibility (`Arts. 184, 186, 192`, no default field values). -/
structure ClassicEligibilityFacts where
  debtorKind : ReschedulingDebtorKind
  debtBani : Bani
  requestedMonths : Nat
  guaranteeCoverage : ClassicGuaranteeCoverage
  inInsolvency : Bool
  inInsolvencyPrevention : Bool
  inDissolution : Bool
  allReturnsFiledOrAssessed : Bool
  hasFinancialDifficultyAndCapacity : Bool
  hasSuretyshipOrExemptArt193_1 : Bool
  hasUnpaidStateAidRecovery : Bool
  hasExcludedExciseOrPriorRevoked : Bool
deriving DecidableEq, Repr

/-- Evaluates classic rescheduling eligibility under live consolidated `Arts. 184, 186, 192, 193^1`. -/
def classicReschedulingEligible (f : ClassicEligibilityFacts) : Bool :=
  decide (reschedulingMinDebtBani f.debtorKind ≤ f.debtBani) &&
  decide (1 ≤ f.requestedMonths && f.requestedMonths ≤ classicMaxMonths f.guaranteeCoverage) &&
  !f.inInsolvency &&
  !f.inInsolvencyPrevention &&
  !f.inDissolution &&
  f.allReturnsFiledOrAssessed &&
  f.hasFinancialDifficultyAndCapacity &&
  f.hasSuretyshipOrExemptArt193_1 &&
  !f.hasUnpaidStateAidRecovery &&
  !f.hasExcludedExciseOrPriorRevoked

/-- Evaluates whether a revoked classic rescheduling can be maintained (`Art. 200(1)`). -/
def canMaintainClassicRescheduling (asOf : Day) (maintenancesThisYear : Nat)
    (lostDueToInsolvencyOrDissolution : Bool) (lostDueToStateAidOrExcise : Bool)
    (hasUnpaidStateAid : Bool) (beforeGuaranteeExecutionOrFullPayment : Bool)
    (hasSuretyshipOrExempt : Bool) : Bool :=
  decide (maintenancesThisYear < classicMaxMaintenancePerYear asOf) &&
  !lostDueToInsolvencyOrDissolution &&
  !lostDueToStateAidOrExcise &&
  !hasUnpaidStateAid &&
  beforeGuaranteeExecutionOrFullPayment &&
  hasSuretyshipOrExempt

/-! ### Arts. 209^1–209^14 — Simplified Rescheduling (*Eșalonare la plată, în formă simplificată*) -/

/-- `Art. 209^1(1)`: maximum simplified rescheduling duration = `12` months. -/
def simplifiedMaxMonths : Nat := 12

/-- `Art. 209^1(1)` & `(8)(d)`: maximum age of overdue debts = `12` months prior to application. -/
def simplifiedMaxDebtAgeMonths : Nat := 12

/-- `Art. 209^1(7)` live ceilings (amended by `Legea nr. 239/2025`, effective `2026-01-14`):
    PF `100,000 lei`, unincorporated association `100,000 lei`, PJ `400,000 lei`. -/
def simplifiedMaxDebtBani : ReschedulingDebtorKind → Bani
  | .naturalPerson => 10000000
  | .unincorporatedAssociation => 10000000
  | .legalPerson => 40000000

/-- `Art. 209^1` simplified rescheduling requires NO asset or bank guarantees. -/
def simplifiedRequiresGuarantee : Bool := false

/-- `Art. 209^3(1)` & `Art. 209^10(1)`: ANAF processing deadline for simplified rescheduling = `5` working days. -/
def simplifiedProcessingWorkingDays : Nat := 5

/-- `Art. 209^10(1)`: maximum maintenance count over the entire validity period of simplified rescheduling = `1`. -/
def simplifiedMaxMaintenanceCount : Nat := 1

/-- `Art. 209^5(2)`: maximum standard modification count over the validity period of simplified rescheduling = `1`. -/
def simplifiedMaxModificationCount : Nat := 1

/-- `Art. 209^10(2)` live payment window for current debts after maintenance decision:
    `60` days effective `2026-01-14` (`Legea nr. 239/2025`; previously `90` days). -/
def simplifiedMaintenancePaymentDays (asOf : Day) : Nat :=
  if legea239_2025_simplifiedEffDay ≤ asOf then 60 else 90

/-- Date-aware `Art. 209^7(1)` simplified rescheduling daily interest rate:
    - Live consolidated law (`asOf ≥ 2023-04-06`, `OUG nr. 20/2023`): **`0.02%/day`** (`2 / 10000`);
    - Pre-`2023-04-06` historical rate: `0.01%/day` (`1 / 10000`). -/
def simplifiedDailyInterestRate (asOf : Day) : Rate :=
  if oug20_2023_effDay ≤ asOf then
    { num := 2, den := 10000, den_pos := by omega }
  else
    { num := 1, den := 10000, den_pos := by omega }

/-- Exact simplified rescheduling daily interest (`Rat` bani) on a positive instalment principal. -/
def simplifiedInterestDueRat (asOf : Day) (principalBani : Bani) (days : Nat) : Rat :=
  if principalBani ≤ 0 then 0
  else (principalBani : Rat) * (days : Rat) * (simplifiedDailyInterestRate asOf).toRat

/-- Fact record for simplified rescheduling eligibility (`Art. 209^1`, no default field values). -/
structure SimplifiedEligibilityFacts where
  asOf : Day
  debtorKind : ReschedulingDebtorKind
  debtBani : Bani
  certifiedUndisputedPublicReceivablesBani : Bani -- Art. 209^1(7^1) ceiling carve-out
  debtAgeMonths : Nat
  requestedMonths : Nat
  inBankruptcy : Bool
  inDissolution : Bool
  inInsolvencyPrevention : Bool                   -- Art. 209^1(8)(g) (Legea 170/2026)
  hasUnpaidSolidarityOrInsolvencyLiability : Bool -- Art. 209^1(8)(e)
  pjAgeMonths : Nat                               -- Art. 209^1(8)(f) (Legea 239/2025): ≥ 12 months
  allReturnsFiledOrAssessed : Bool                -- Art. 209^1(9)-(10)
  hasExcludedDebtsArt209_1_6 : Bool               -- excises, withholding, gambling, unpaid state aid / prior revoked
deriving DecidableEq, Repr

/-- Evaluates simplified rescheduling eligibility under live consolidated `Art. 209^1`. -/
def simplifiedReschedulingEligible (f : SimplifiedEligibilityFacts) : Bool :=
  let minOk := decide (reschedulingMinDebtBani f.debtorKind ≤ f.debtBani)
  let maxOk :=
    if legea239_2025_simplifiedEffDay ≤ f.asOf then
      decide (f.debtBani ≤ simplifiedMaxDebtBani f.debtorKind) ||
      decide (f.debtBani ≤ f.certifiedUndisputedPublicReceivablesBani)
    else true
  let pjAgeOk :=
    match f.debtorKind with
    | .legalPerson =>
        if legea239_2025_simplifiedEffDay ≤ f.asOf then decide (12 ≤ f.pjAgeMonths) else true
    | _ => true
  let insPrevOk :=
    if legea170_2026_effDay ≤ f.asOf then !f.inInsolvencyPrevention else true
  minOk &&
  maxOk &&
  decide (f.debtAgeMonths ≤ simplifiedMaxDebtAgeMonths) &&
  decide (1 ≤ f.requestedMonths && f.requestedMonths ≤ simplifiedMaxMonths) &&
  !f.inBankruptcy &&
  !f.inDissolution &&
  insPrevOk &&
  !f.hasUnpaidSolidarityOrInsolvencyLiability &&
  pjAgeOk &&
  f.allReturnsFiledOrAssessed &&
  !f.hasExcludedDebtsArt209_1_6

/-- Evaluates whether a revoked simplified rescheduling can be maintained (`Art. 209^10(1)`). -/
def canMaintainSimplifiedRescheduling (priorMaintenances : Nat)
    (lostDueToInsolvencyOrDissolutionOrPrevention : Bool)
    (beforeFullExtinguishment : Bool) : Bool :=
  decide (priorMaintenances < simplifiedMaxMaintenanceCount) &&
  !lostDueToInsolvencyOrDissolutionOrPrevention &&
  beforeFullExtinguishment

/-- Universal theorem (`Art. 197(1)`): full Treasury-cash or bank/insurance guarantee yields exact
    `0.015%/day` interest (`3/4` of standard `0.02%/day`), strictly lower for every positive principal and day count. -/
theorem art197_preferential_rate_is_three_quarters_and_strictly_cheaper
    (principalBani : Bani) (days : Nat) (hp : 0 < principalBani) (hd : 0 < days) :
    classicInterestDueRat principalBani days .bankLetterOrInsurance =
      classicInterestDueRat principalBani days .debtorAssetSeizure * ((3 : Rat) / 4) ∧
    classicInterestDueRat principalBani days .bankLetterOrInsurance <
      classicInterestDueRat principalBani days .debtorAssetSeizure := by
  have hnotle : ¬ (principalBani ≤ 0) := by grind
  unfold classicInterestDueRat classicDailyInterestRate classicPreferentialDailyRate
    classicStandardDailyRate ClassicGuaranteeForm.isAllLiquidOrBank Rate.toRat
  simp only [hnotle, ↓reduceIte, Bool.false_eq_true]
  constructor
  · have hr : ((15 : Nat) : Rat) / ((100000 : Nat) : Rat) =
        (((2 : Nat) : Rat) / ((10000 : Nat) : Rat)) * ((3 : Rat) / 4) := by decide +kernel
    rw [hr, ← Rat.mul_assoc]
  · have hlt : ((15 : Nat) : Rat) / ((100000 : Nat) : Rat) <
        ((2 : Nat) : Rat) / ((10000 : Nat) : Rat) := by decide +kernel
    have hpRat : (0 : Rat) < (principalBani : Rat) := Rat.intCast_lt_intCast.mpr hp
    have hdRat : (0 : Rat) < (days : Rat) := Rat.natCast_lt_natCast.mpr hd
    have hprod : (0 : Rat) < (principalBani : Rat) * (days : Rat) := Rat.mul_pos hpRat hdRat
    exact Rat.mul_lt_mul_of_pos_left hlt hprod

/-- Universal theorem (`Art. 193(13)-(14)`): cash/bank/insurance guarantees incur `0%` surcharge for every duration,
    whereas asset guarantees require `0/4/8/12/16%` non-decreasing surcharge. -/
theorem art193_cash_bank_zero_surcharge (months : Nat) :
    classicGuaranteeSurchargePct .treasuryCash months = 0 ∧
    classicGuaranteeSurchargePct .bankLetterOrInsurance months = 0 := by
  simp [classicGuaranteeSurchargePct, ClassicGuaranteeForm.isAllLiquidOrBank]

/-- Universal theorem (`Art. 186(4)` & `Art. 208(3)`): full-guarantee completion cancels deferred penalties,
    whereas no-asset / insufficient-guarantee rescheduling never defers late penalties. -/
theorem art208_deferral_and_cancellation_invariants :
    classicLatePenaltyOutcome .fullRequired .completed = .cancelledOnCompletion ∧
    classicLatePenaltyOutcome .fullRequired .revoked = .dueAndEnforcedOnRevocation ∧
    classicLatePenaltyOutcome .noAssets .completed = .includedInScheduleNotDeferred ∧
    classicLatePenaltyOutcome .partialBelow50Pct .completed = .includedInScheduleNotDeferred ∧
    classicLatePenaltyOutcome .partialAbove50Pct .completed = .includedInScheduleNotDeferred := by
  decide +kernel

/-- Universal theorem (`Art. 209^7(1)` & `Art. 209^10(1)`): under live law (`≥ 2023-04-06`), simplified
    rescheduling carries `0.02%/day` (matching `CPFBridge.art174DailyRate`), and a second maintenance
    (`priorMaintenances ≥ 1`) is ALWAYS rejected. -/
theorem art209_live_rate_and_single_maintenance (asOf : Day) (prior : Nat) (hLive : oug20_2023_effDay ≤ asOf)
    (hPrior : 1 ≤ prior) (b1 b2 : Bool) :
    (simplifiedDailyInterestRate asOf).toRat = art174DailyRate.toRat ∧
    canMaintainSimplifiedRescheduling prior b1 b2 = false := by
  constructor
  · unfold simplifiedDailyInterestRate art174DailyRate Rate.toRat
    simp [hLive]
  · unfold canMaintainSimplifiedRescheduling simplifiedMaxMaintenanceCount
    have hnot : ¬ (prior < 1) := by omega
    simp [hnot]

/-! ## 4. Arts. 220–265 Forced Execution & Art. 165 Order of Extinguishment -/

/-- `Art. 230(1)`: statutory grace period after summons communication (`15` free days). -/
def summonsGraceDays : Nat := 15

/-- `Art. 230(1)` + `Art. 75` (CPC Art. 181): last day of the 15-day summons grace window,
    rolled forward past weekends and statutory public holidays via `CPFBridge.nextWorkingDay`. -/
def summonsGraceEndDay (summonsCommDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  cpcFreeDaysDeadline summonsCommDay summonsGraceDays holidays

/-- Range-guarded Verdict variant of `summonsGraceEndDay`. -/
def summonsGraceEndDayVerdict (summonsCommDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict summonsCommDay summonsGraceDays holidays

/-- Earliest day on which ANAF may lawfully continue forced execution measures (garnishment, seizure)
    following summons communication (`Art. 230(1)`): the day strictly AFTER `summonsGraceEndDay`. -/
def earliestExecutionContinuationDay (summonsCommDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  summonsGraceEndDay summonsCommDay holidays + 1

/-- Fact record for checking whether forced execution measures may continue (`Arts. 220, 226, 230, 233-235`). -/
structure ForcedExecutionState where
  hasCommunicatedTitlePastDue : Bool
  summonsCommDay : Day
  evalDay : Day
  debtExtinguished : Bool
  mediationNotifiedTimely : Bool
  pendingRefundGeDebtArt220_1 : Bool
  suspendedArt233Or235 : Bool
deriving DecidableEq, Repr

/-- Evaluates whether forced execution measures (garnishment / seizure) may lawfully proceed on `evalDay`. -/
def canContinueForcedExecution (s : ForcedExecutionState)
    (holidays : List Day := roHolidays2025_2032) : Bool :=
  s.hasCommunicatedTitlePastDue &&
  !s.debtExtinguished &&
  !s.mediationNotifiedTimely &&
  !s.pendingRefundGeDebtArt220_1 &&
  !s.suspendedArt233Or235 &&
  decide (earliestExecutionContinuationDay s.summonsCommDay holidays ≤ s.evalDay)

/-- `Art. 227(1)`: general upper ceiling on value of seized debtor assets = `150%` of fiscal claims + enforcement costs. -/
def seizureAssetCapRat (claimsPlusCostsBani : Bani) : Rat :=
  if claimsPlusCostsBani ≤ 0 then 0
  else (claimsPlusCostsBani : Rat) * ((150 : Rat) / 100)

/-- `Art. 235(1)`: validity check for a bank guarantee letter / guarantee insurance policy / Treasury deposit
    suspending forced execution of contested tax claims (`≥ 6` months validity, full contested unpaid amount). -/
def art235SuspensionGuaranteeValid (contestedUnpaidBani guaranteeBani : Bani)
    (validityMonths : Nat) : Bool :=
  decide (0 < contestedUnpaidBani) &&
  decide (contestedUnpaidBani ≤ guaranteeBani) &&
  decide (6 ≤ validityMonths)

/-- `Art. 236`: asset/income classification for garnishment (*poprire*). -/
inductive GarnishmentSource where
  | bankAccountFundsRonOrFx           -- Art. 236(1),(12)-(13): garnishable
  | thirdPartyCommercialReceivable    -- Art. 236(1),(5): garnishable
  | nonReimbursableGrantProjectFunds  -- Art. 236(2): EXEMPT from garnishment!
  | employeeSalaryOrPension           -- Art. 236(4): garnishable within CPC limits
deriving DecidableEq, Repr

/-- `Art. 236(1)-(4)`: whether a source of funds is legally subject to fiscal garnishment. -/
def isGarnishableArt236 : GarnishmentSource → Bool
  | .nonReimbursableGrantProjectFunds => false
  | _ => true

/-- `Art. 236(9)(a)` & `(13)`: payment deadline for garnished third party or bank = `3` working days. -/
def garnishmentTransferDeadline (freezeOrMaturityDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  addWorkingDays freezeOrMaturityDay 3 holidays

/-- `Art. 236(14)`: payment purpose from a garnished bank account. -/
inductive FrozenBankPaymentPurpose where
  | ordinaryThirdPartyPayment            -- Barred (absolute nullity per Art. 236(16))
  | salariesAndPayrollTaxesNoOtherFunds  -- Art. 236(14)(a): permitted
  | exciseByAuthorizedWarehousekeeper    -- Art. 236(14)(b): permitted
  | exciseByEnergyProductBuyer           -- Art. 236(14)(c): permitted
  | reschedulingMaintenanceObligation    -- Art. 236(14)(d): permitted
deriving DecidableEq, Repr

/-- `Art. 236(14)` & `(16)`: whether a bank may lawfully honor a payment from a garnished account. -/
def bankFreezePaymentAllowed : FrozenBankPaymentPurpose → Bool
  | .ordinaryThirdPartyPayment => false
  | _ => true

/-- `Art. 238(7)`: whether an asset is exempt from seizure due to low value relative to enforcement costs
    or `< 1%` of debt when total debt exceeds `500,000 lei` (`50,000,000 bani`). -/
def assetExemptFromSeizureArt238_7 (assetValueBani enforcementCostsBani totalDebtBani : Bani) : Bool :=
  decide (assetValueBani ≤ enforcementCostsBani) ||
  (decide (50000000 < totalDebtBani) && decide (assetValueBani * 100 < totalDebtBani))

/-- `Art. 258(1)`: statutory rank in multi-creditor distribution (`0` = highest preference, `8` = lowest). -/
inductive DistributionCreditorRank where
  | enforcementCosts       -- lit. a) -> 0
  | funeralExpenses        -- lit. b) -> 1
  | salariesPensionsInjury -- lit. c) -> 2
  | alimonyMaintenance     -- lit. d) -> 3
  | fiscalClaims           -- lit. e) -> 4
  | stateLoans             -- lit. f) -> 5
  | publicPropertyDamages  -- lit. g) -> 6
  | bankCommercialRent     -- lit. h) -> 7
  | otherClaims            -- lit. i) -> 8
deriving DecidableEq, Repr

def DistributionCreditorRank.orderNum : DistributionCreditorRank → Nat
  | .enforcementCosts => 0
  | .funeralExpenses => 1
  | .salariesPensionsInjury => 2
  | .alimonyMaintenance => 3
  | .fiscalClaims => 4
  | .stateLoans => 5
  | .publicPropertyDamages => 6
  | .bankCommercialRent => 7
  | .otherClaims => 8

/-- `Art. 261(1)`: statutory 15-day deadline (under forfeiture) to file a judicial enforcement challenge
    (*contestație la executare*), rolled via `CPFBridge`. -/
def enforcementChallengeDeadline (knowledgeDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  cpcFreeDaysDeadline knowledgeDay 15 holidays

/-! ### Art. 165 — Statutory Order of Extinguishment (*Ordinea stingerii obligațiilor fiscale*) -/

/-- Statutory legal category of a fiscal obligation under `Art. 165`. -/
inductive ObligationKind where
  | stateAidRecovery                    -- Art. 165(1^1): absolute super-priority (EC / provider / Competition Council)
  | localContraventionalFine            -- Art. 165(2): priority for local property owners (except Art. 1 pct. 36 taxes)
  | reschedulingInstalmentOrMaintenance -- Art. 165(4)(a): due instalment or maintenance-condition obligation
  | reschedulingFutureInstalment        -- Art. 165(4)(b): future instalments in schedule
  | nonDeferredObligation               -- Art. 165(5)(a): non-deferred debts of a deferral beneficiary
  | deferredObligation                  -- Art. 165(5)(b): deferred debts
  | principalDue                        -- Art. 165(1)(a) part 1: principal tax obligations (oldest first)
  | accessoryDue                        -- Art. 165(1)(a) part 2: accessory obligations (oldest first, after ALL principals)
  | futureDue                           -- Art. 165(1)(b): future-due obligations (only on debtor's request)
deriving DecidableEq, Repr

/-- Extinguishment context selecting the applicable `Art. 165` statutory rule. -/
inductive ExtinguishmentContext where
  | standardCentral         -- Art. 165(1) & (1^1)
  | localPropertyOwner      -- Art. 165(2) & (1^1)
  | reschedulingBeneficiary -- Art. 165(4) & (1^1)
  | deferralBeneficiary     -- Art. 165(5) & (1^1)
deriving DecidableEq, Repr

/-- A single fiscal obligation eligible for payment allocation under `Art. 165` (no default field values).
    `ageDay` encodes statutory age per `Art. 165(3)` (maturity for declared principals, communication date
    for assessed differences/accessories, filing date for rectifying returns, receipt date for external titles). -/
structure FiscalObligation where
  id : Nat
  kind : ObligationKind
  ageDay : Day
  amountBani : Nat
deriving DecidableEq, Repr

/-- Priority tier number (`0` = highest) for `Art. 165` ordering within `ctx`. -/
def extinguishmentTier (ctx : ExtinguishmentContext) (k : ObligationKind) : Nat :=
  match k with
  | .stateAidRecovery => 0 -- Art. 165(1^1) super-priority in ALL contexts
  | _ =>
      match ctx with
      | .standardCentral =>
          match k with
          | .principalDue => 1
          | .accessoryDue => 2
          | .futureDue => 3
          | _ => 4
      | .localPropertyOwner =>
          match k with
          | .localContraventionalFine => 1
          | .principalDue => 2
          | .accessoryDue => 3
          | .futureDue => 4
          | _ => 5
      | .reschedulingBeneficiary =>
          match k with
          | .reschedulingInstalmentOrMaintenance => 1
          | .reschedulingFutureInstalment => 2
          | .principalDue => 3
          | .accessoryDue => 4
          | .futureDue => 5
          | _ => 6
      | .deferralBeneficiary =>
          match k with
          | .nonDeferredObligation => 1
          | .deferredObligation => 2
          | .principalDue => 3
          | .accessoryDue => 4
          | .futureDue => 5
          | _ => 6

/-- Strict statutory precedence comparison `(tier, ageDay)`: lower tier wins; within same tier, older `ageDay` wins. -/
def obligationLe (ctx : ExtinguishmentContext) (a b : FiscalObligation) : Bool :=
  let ta := extinguishmentTier ctx a.kind
  let tb := extinguishmentTier ctx b.kind
  if ta != tb then decide (ta < tb)
  else decide (a.ageDay ≤ b.ageDay)

/-- Structurally terminating stable insertion into sorted obligations list. -/
def insertObligation (ctx : ExtinguishmentContext) (x : FiscalObligation) :
    List FiscalObligation → List FiscalObligation
  | [] => [x]
  | y :: ys =>
      if obligationLe ctx x y then x :: y :: ys
      else y :: insertObligation ctx x ys

/-- Sorts obligations in exact `Art. 165` statutory extinguishment order. -/
def sortObligationsArt165 (ctx : ExtinguishmentContext) :
    List FiscalObligation → List FiscalObligation
  | [] => []
  | x :: xs => insertObligation ctx x (sortObligationsArt165 ctx xs)

/-- Single allocation entry recording how many bani of a payment extinguished obligation `obligationId`. -/
structure AllocationEntry where
  obligationId : Nat
  paidBani : Nat
  remainingBani : Nat
deriving DecidableEq, Repr

/-- Result of exact `Art. 165` waterfall payment allocation (no default field values). -/
structure AllocationResult where
  entries : List AllocationEntry
  unallocatedBani : Nat
deriving DecidableEq, Repr

/-- Linear waterfall extinguisher over pre-sorted obligations (structurally terminating). -/
def allocateSortedAux (budget : Nat) : List FiscalObligation → List AllocationEntry × Nat
  | [] => ([], budget)
  | ob :: rest =>
      let paid := min budget ob.amountBani
      let entry : AllocationEntry :=
        { obligationId := ob.id, paidBani := paid, remainingBani := ob.amountBani - paid }
      let (entriesRest, remBudget) := allocateSortedAux (budget - paid) rest
      (entry :: entriesRest, remBudget)

/-- Allocates `paymentBani` across `obs` strictly following `Art. 165` statutory order.
    Excludes `.futureDue` obligations unless `allowFutureOnDebtorRequest = true` (`Art. 165(1)(b)`). -/
def allocatePaymentArt165 (ctx : ExtinguishmentContext) (allowFutureOnDebtorRequest : Bool)
    (paymentBani : Nat) (obs : List FiscalObligation) : AllocationResult :=
  let eligible :=
    if allowFutureOnDebtorRequest then obs
    else obs.filter (fun o => o.kind != .futureDue)
  let sorted := sortObligationsArt165 ctx eligible
  let (entries, rem) := allocateSortedAux paymentBani sorted
  { entries := entries, unallocatedBani := rem }

/-- Sum of `paidBani` across allocation entries. -/
def totalAllocatedBani (entries : List AllocationEntry) : Nat :=
  entries.foldl (fun acc e => acc + e.paidBani) 0

private theorem totalAllocated_cons (e : AllocationEntry) (es : List AllocationEntry) :
    totalAllocatedBani (e :: es) = e.paidBani + totalAllocatedBani es := by
  unfold totalAllocatedBani
  simp only [List.foldl]
  suffices ∀ (xs : List AllocationEntry) (acc : Nat),
      xs.foldl (fun a x => a + x.paidBani) acc = acc + xs.foldl (fun a x => a + x.paidBani) 0 by
    rw [this es (0 + e.paidBani)]
    omega
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons y ys ih =>
      intro acc
      simp only [List.foldl]
      rw [ih (acc + y.paidBani), ih (0 + y.paidBani)]
      omega

private theorem allocateSortedAux_conserves :
    ∀ (obs : List FiscalObligation) (budget : Nat),
      let r := allocateSortedAux budget obs
      totalAllocatedBani r.1 + r.2 = budget
  | [], budget => by simp [allocateSortedAux, totalAllocatedBani]
  | ob :: rest, budget => by
      simp only [allocateSortedAux]
      have ih := allocateSortedAux_conserves rest (budget - min budget ob.amountBani)
      dsimp only at ih ⊢
      rw [totalAllocated_cons]
      simp only
      omega

/-- Universal conservation theorem (`Art. 165`): total allocated payments plus unallocated remainder
    ALWAYS equals `paymentBani` exactly (no bani created or lost). -/
theorem art165_allocation_conserves_money (ctx : ExtinguishmentContext) (allowFuture : Bool)
    (paymentBani : Nat) (obs : List FiscalObligation) :
    let res := allocatePaymentArt165 ctx allowFuture paymentBani obs
    totalAllocatedBani res.entries + res.unallocatedBani = paymentBani := by
  unfold allocatePaymentArt165
  exact allocateSortedAux_conserves _ paymentBani

/-- Universal invariant (`Art. 165(1^1)` & `(1)(a)`): state aid recovery ALWAYS outranks standard
    principals and accessories; under `standardCentral`, every principal strictly outranks every accessory. -/
theorem art165_priority_hierarchy (ctx : ExtinguishmentContext) :
    extinguishmentTier ctx .stateAidRecovery < extinguishmentTier ctx .principalDue ∧
    extinguishmentTier ctx .stateAidRecovery < extinguishmentTier ctx .accessoryDue ∧
    extinguishmentTier .standardCentral .principalDue < extinguishmentTier .standardCentral .accessoryDue ∧
    extinguishmentTier .reschedulingBeneficiary .reschedulingInstalmentOrMaintenance <
      extinguishmentTier .reschedulingBeneficiary .reschedulingFutureInstalment ∧
    extinguishmentTier .deferralBeneficiary .nonDeferredObligation <
      extinguishmentTier .deferralBeneficiary .deferredObligation := by
  cases ctx <;> decide +kernel

/-- Universal invariant (`Art. 230(1)`): forced execution can NEVER continue on or before `summonsCommDay + 16`
    (nor on any rolled non-working day of the 15-day summons grace period). -/
theorem art230_summons_blocks_early_continuation (s : ForcedExecutionState) (holidays : List Day)
    (hearly : s.evalDay ≤ s.summonsCommDay + 16) :
    canContinueForcedExecution s holidays = false := by
  unfold canContinueForcedExecution earliestExecutionContinuationDay summonsGraceEndDay
  have hge := cpcFreeDaysDeadline_ge s.summonsCommDay summonsGraceDays holidays
  unfold summonsGraceDays at hge
  have hnot : ¬ (cpcFreeDaysDeadline s.summonsCommDay 15 holidays + 1 ≤ s.evalDay) := by grind
  simp [summonsGraceDays, hnot]

/-- Universal invariant (`Art. 236(2)` & `(14)`): non-reimbursable grant/project funds are NEVER garnishable,
    and ordinary third-party payments from a frozen account are ALWAYS barred. -/
theorem art236_exemptions_and_freeze_invariants :
    isGarnishableArt236 .nonReimbursableGrantProjectFunds = false ∧
    bankFreezePaymentAllowed .ordinaryThirdPartyPayment = false ∧
    bankFreezePaymentAllowed .salariesAndPayrollTaxesNoOtherFunds = true ∧
    bankFreezePaymentAllowed .reschedulingMaintenanceObligation = true := by
  decide +kernel

/-! ## 5. Arts. 268–281^1 — Administrative Appeals (*Contestația*) -/

/-- `Art. 270(1)`: standard administrative appeal filing window = `45` free days (under forfeiture). -/
def appealStandardDays : Nat := 45

/-- `Art. 270(4)`: fallback administrative appeal filing window when `Art. 46(2)(i)` appeal instructions
    were omitted from the tax administrative act = `3` months. -/
def appealFallbackMonths : Nat := 3

/-- `Art. 270(1)` + `Art. 75` (CPC Art. 181(1) pct. 2 + (2)): standard 45-day administrative appeal deadline
    using free days (`commDay + 46`) rolled forward past weekends and statutory public holidays via `CPFBridge`. -/
def appealStandardDeadlineDay (commDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  cpcFreeDaysDeadline commDay appealStandardDays holidays

/-- Range-guarded Verdict variant of `appealStandardDeadlineDay`. -/
def appealStandardDeadlineVerdict (commDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict commDay appealStandardDays holidays

/-- `Art. 270(4)` + `Art. 75` (CPC Art. 181(1) pct. 3 + (2)): 3-month fallback appeal deadline when
    `Art. 46(2)(i)` instructions were omitted; rejects invalid civil dates (`none`). -/
def appealFallback3MonthDeadline (commY : Int) (commM commD : Nat)
    (holidays : List Day := roHolidays2025_2032) : Option Day :=
  cpcMonthsDeadline commY commM commD appealFallbackMonths holidays

/-- Unified `Art. 270(1)` / `(4)` administrative appeal deadline selector. -/
def appealDeadline (commY : Int) (commM commD : Nat) (hasArt46AppealInstructions : Bool)
    (holidays : List Day := roHolidays2025_2032) : Option Day :=
  if !validDate commY commM commD then none
  else if hasArt46AppealInstructions then
    some (appealStandardDeadlineDay (ymd commY commM commD) holidays)
  else
    appealFallback3MonthDeadline commY commM commD holidays

/-- Range-guarded Verdict entrypoint for `Art. 270(1)/(4)` appeal deadlines. -/
def appealDeadlineVerdict (commY : Int) (commM commD : Nat) (hasArt46AppealInstructions : Bool)
    (holidays : List Day := roHolidays2025_2032) : Verdict (Option Day) :=
  if !validDate commY commM commD then .value none
  else if hasArt46AppealInstructions then
    match appealStandardDeadlineVerdict (ymd commY commM commD) holidays with
    | .value d => .value (some d)
    | .ask q _ _ => .ask q (.value none) (.value none)
    | .blocked b => .blocked b
  else
    cpcMonthsDeadlineVerdict commY commM commD appealFallbackMonths holidays

/-- Evaluates whether an administrative appeal filed on `filingDay` is timely (`Art. 270(1)/(4)`). -/
def isAppealTimely (commY : Int) (commM commD : Nat) (hasArt46AppealInstructions : Bool)
    (filingDay : Day) (holidays : List Day := roHolidays2025_2032) : Option Bool :=
  match appealDeadline commY commM commD hasArt46AppealInstructions holidays with
  | none => none
  | some dl =>
      let commDay := ymd commY commM commD
      some (decide (commDay ≤ filingDay && filingDay ≤ dl))

/-- Tax authority issuing the challenged act (`Art. 272`). -/
inductive IssuingTaxAuthority where
  | centralTaxAuthorityAnaf -- Art. 272(1)
  | localTaxAuthority       -- Art. 272(4)
  | otherPublicTaxAuthority -- Art. 272(5)
deriving DecidableEq, Repr

/-- Competent body to resolve the administrative appeal (`Art. 272`). -/
inductive AppealCompetentOrgan where
  | ministryOfFinanceSpecializedStructure -- Art. 272(1)-(2) (central or territorial MF structure, NOT ANAF)
  | issuingLocalTaxAuthority              -- Art. 272(4)
  | issuingOtherPublicAuthority           -- Art. 272(5)
deriving DecidableEq, Repr

/-- `Art. 272(1),(4),(5)`: exact statutory competence mapping for resolving administrative appeals. -/
def appealCompetentOrgan : IssuingTaxAuthority → AppealCompetentOrgan
  | .centralTaxAuthorityAnaf => .ministryOfFinanceSpecializedStructure
  | .localTaxAuthority => .issuingLocalTaxAuthority
  | .otherPublicTaxAuthority => .issuingOtherPublicAuthority

/-- `Art. 276(3)`: non reformatio in peius — appeal resolution cannot impose a higher tax burden
    than the challenged act (`true` means lawful, `false` means prohibited worsening). -/
def respectsNonReformatioInPeius (challengedTaxBani resolvedTaxBani : Bani) : Bool :=
  decide (resolvedTaxBani ≤ challengedTaxBani)

/-- `Art. 276(5)`: oral hearing request deadline = `30` days from appeal registration (under forfeiture). -/
def appealOralHearingDeadline (registrationDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  cpcFreeDaysDeadline registrationDay 30 holidays

/-- `Art. 277(2)`: taxpayer-requested suspension of appeal procedure (max `6` months, once). -/
def canSuspendAppealOnRequest (priorSuspensions : Nat) (requestedMonths : Nat) : Bool :=
  decide (priorSuspensions == 0) && decide (1 ≤ requestedMonths && requestedMonths ≤ 6)

/-- `Art. 278(1)`: filing an administrative appeal NEVER automatically suspends enforcement. -/
def appealAutoSuspendsEnforcement : Bool := false

/-- Subject matter of a judicial suspension request under `Art. 278(2)` (`Legea nr. 554/2004` Art. 14/15). -/
inductive Art278SuspensionSubject where
  | pecuniary (contestedValueBani : Bani) -- Art. 278(2) lit. a)-d) progressive tiers
  | nonPecuniary                          -- Art. 278(2) lit. e): flat 1,000 lei
deriving DecidableEq, Repr

/-- Exact progressive judicial security deposit (`cauțiune`) in bani (`Rat`) under `Art. 278(2)` lit. a)-e):
    - `lit. a)`: `10%` for values `≤ 10,000 lei` (`1,000,000` bani);
    - `lit. b)`: `1,000 lei + 5%` for excess over `10,000 lei` up to `100,000 lei` (`10,000,000` bani);
    - `lit. c)`: `5,500 lei + 1%` for excess over `100,000 lei` up to `1,000,000 lei` (`100,000,000` bani);
    - `lit. d)`: `14,500 lei + 0.1%` for excess over `1,000,000 lei`;
    - `lit. e)`: flat `1,000 lei` (`100,000` bani) when subject is non-pecuniary. -/
def art278GuaranteeBaniRat (subj : Art278SuspensionSubject) : Rat :=
  match subj with
  | .nonPecuniary => 100000
  | .pecuniary v =>
      if v ≤ 0 then 0
      else if v ≤ 1000000 then
        (v : Rat) * ((10 : Rat) / 100)
      else if v ≤ 10000000 then
        (100000 : Rat) + ((v - 1000000 : Int) : Rat) * ((5 : Rat) / 100)
      else if v ≤ 100000000 then
        (550000 : Rat) + ((v - 10000000 : Int) : Rat) * ((1 : Rat) / 100)
      else
        (1450000 : Rat) + ((v - 100000000 : Int) : Rat) * ((1 : Rat) / 1000)

/-- `Art. 278(4)`: during court-ordered suspension (`Legea 554/2004`), central-budget Art. 176 late-payment
    penalties and Art. 181 non-declaration penalties do NOT accrue (`false`). -/
def centralPenaltiesAccrueDuringArt278Suspension : Bool := false

/-- `Art. 278(5)`: Art. 14 (`Legea 554/2004`) suspension ceases by operation of law if annulment lawsuit
    is not filed within `60` days of appeal-decision communication. -/
def art278_5_lawsuitDeadline (appealDecisionCommDay : Day)
    (holidays : List Day := roHolidays2025_2032) : Day :=
  cpcFreeDaysDeadline appealDecisionCommDay 60 holidays

/-- `Art. 279(3)`: annulment-for-reexamination (*desființare*) may be ordered at most once per tax & period. -/
def canOrderDesfiintare (priorDesfiintari : Nat) : Bool :=
  decide (priorDesfiintari == 0)

/-- `Art. 279(4)-(4^1)`: maximum days to execute a *desființare* decision (`60` large/medium, `30` other, `240` PF personal verification). -/
def desfiintareExecutionMaxDays (size : TaxpayerSize) (isPersonalFiscalVerification : Bool) : Nat :=
  if isPersonalFiscalVerification then 240
  else
    match size with
    | .large => 60
    | .medium => 60
    | .other => 30

/-- `Art. 281(5)`: right to seize administrative court directly if appeal remains unresolved for `6` months
    from filing date (excluding `Art. 77(2)` and `Art. 277` suspension days). -/
def canBypassAppealAfter6Months (filingY : Int) (filingM filingD : Nat)
    (excludedSuspensionDays : Nat) (evalDay : Day) : Option Bool :=
  if !validDate filingY filingM filingD then none
  else
    let sixMonthDay := addMonthsClamped filingY filingM filingD 6 + (excludedSuspensionDays : Int)
    some (decide (sixMonthDay < evalDay))

/-- Universal theorem (`Art. 270(1)`): standard 45-day appeal deadline is always at least `commDay + 46`
    (never fewer than 45 full clear days between communication and last valid filing day). -/
theorem art270_1_standard_deadline_ge_comm_plus_46 (commDay : Day) (holidays : List Day) :
    commDay + 46 ≤ appealStandardDeadlineDay commDay holidays := by
  unfold appealStandardDeadlineDay appealStandardDays
  have h := cpcFreeDaysDeadline_ge commDay 45 holidays
  grind

/-- Universal theorem (`Art. 270(1)` & `Art. 272(1)` & `Art. 278(1)`):
    - central ANAF acts go exclusively to the Ministry of Finance specialized structure;
    - filing an appeal never auto-suspends enforcement;
    - court-ordered suspension stops central Art. 176 & Art. 181 penalties;
    - a second *desființare* (`Art. 279(3)`) is always barred. -/
theorem art272_278_279_structural_invariants (n : Nat) (hn : 1 ≤ n) :
    appealCompetentOrgan .centralTaxAuthorityAnaf = .ministryOfFinanceSpecializedStructure ∧
    appealAutoSuspendsEnforcement = false ∧
    centralPenaltiesAccrueDuringArt278Suspension = false ∧
    canOrderDesfiintare n = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold canOrderDesfiintare
  cases n with
  | zero => omega
  | succ _ => rfl

/-- Universal theorem (`Art. 278(2)`): exact continuity across all three tier boundaries
    (`10,000 lei -> 1,000 lei`, `100,000 lei -> 5,500 lei`, `1,000,000 lei -> 14,500 lei`, non-pecuniary `-> 1,000 lei`). -/
theorem art278_2_tier_boundary_continuity :
    art278GuaranteeBaniRat (.pecuniary 1000000) = 100000 ∧
    art278GuaranteeBaniRat (.pecuniary 10000000) = 550000 ∧
    art278GuaranteeBaniRat (.pecuniary 100000000) = 1450000 ∧
    art278GuaranteeBaniRat .nonPecuniary = 100000 := by
  decide +kernel

private theorem int_sub_rat (a b : Int) : ((a - b : Int) : Rat) = (a : Rat) - (b : Rat) :=
  Rat.intCast_sub a b

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  grind

/-- Universal theorem (`Art. 278(2)`): the progressive guarantee deposit is ALWAYS non-negative. -/
theorem art278_2_guarantee_nonneg (subj : Art278SuspensionSubject) :
    0 ≤ art278GuaranteeBaniRat subj := by
  cases subj with
  | nonPecuniary => decide +kernel
  | pecuniary v =>
      unfold art278GuaranteeBaniRat
      dsimp only
      split
      · exact Rat.le_refl
      · next h0 =>
          have hv0 : 0 ≤ v := by grind
          split
          · have h1 : (0 : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr hv0
            have h2 : (0 : Rat) ≤ (10 : Rat) / 100 := by decide +kernel
            exact Rat.mul_nonneg h1 h2
          · next h1 =>
              split
              · have hd : 0 ≤ v - 1000000 := by grind
                have h1' : (0 : Rat) ≤ ((v - 1000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr hd
                have h2' : (0 : Rat) ≤ (5 : Rat) / 100 := by decide +kernel
                have hmul := Rat.mul_nonneg h1' h2'
                have hc : (0 : Rat) ≤ (100000 : Rat) := by decide +kernel
                exact Rat.add_nonneg hc hmul
              · next h2 =>
                  split
                  · have hd : 0 ≤ v - 10000000 := by grind
                    have h1' : (0 : Rat) ≤ ((v - 10000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr hd
                    have h2' : (0 : Rat) ≤ (1 : Rat) / 100 := by decide +kernel
                    have hmul := Rat.mul_nonneg h1' h2'
                    have hc : (0 : Rat) ≤ (550000 : Rat) := by decide +kernel
                    exact Rat.add_nonneg hc hmul
                  · next h3 =>
                      have hd : 0 ≤ v - 100000000 := by grind
                      have h1' : (0 : Rat) ≤ ((v - 100000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr hd
                      have h2' : (0 : Rat) ≤ (1 : Rat) / 1000 := by decide +kernel
                      have hmul := Rat.mul_nonneg h1' h2'
                      have hc : (0 : Rat) ≤ (1450000 : Rat) := by decide +kernel
                      exact Rat.add_nonneg hc hmul

private theorem art278_tier1_le_100k {v : Bani} (_h1 : ¬ (v ≤ 0)) (h2 : v ≤ 1000000) :
    (v : Rat) * ((10 : Rat) / 100) ≤ (100000 : Rat) := by
  have hv : (v : Rat) ≤ ((1000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr h2
  have hr : (0 : Rat) ≤ (10 : Rat) / 100 := by decide +kernel
  have hm := Rat.mul_le_mul_of_nonneg_right hv hr
  have hc : ((1000000 : Int) : Rat) * ((10 : Rat) / 100) = (100000 : Rat) := by decide +kernel
  rw [hc] at hm
  exact hm

private theorem art278_tier2_bounds {v : Bani} (hlo : ¬ (v ≤ 1000000)) (hhi : v ≤ 10000000) :
    (100000 : Rat) ≤ (100000 : Rat) + ((v - 1000000 : Int) : Rat) * ((5 : Rat) / 100) ∧
    (100000 : Rat) + ((v - 1000000 : Int) : Rat) * ((5 : Rat) / 100) ≤ (550000 : Rat) := by
  have hr : (0 : Rat) ≤ (5 : Rat) / 100 := by decide +kernel
  constructor
  · have hpos : (0 : Rat) ≤ ((v - 1000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by grind)
    have hm := Rat.mul_nonneg hpos hr
    have hadd := Rat.add_le_add_left (c := (100000 : Rat)).mpr hm
    rw [Rat.add_zero] at hadd
    exact hadd
  · have hle : ((v - 1000000 : Int) : Rat) ≤ ((9000000 : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (by grind)
    have hm := Rat.mul_le_mul_of_nonneg_right hle hr
    have hadd := Rat.add_le_add_left (c := (100000 : Rat)).mpr hm
    have hc : (100000 : Rat) + ((9000000 : Int) : Rat) * ((5 : Rat) / 100) = (550000 : Rat) := by
      decide +kernel
    rw [hc] at hadd
    exact hadd

private theorem art278_tier3_bounds {v : Bani} (hlo : ¬ (v ≤ 10000000)) (hhi : v ≤ 100000000) :
    (550000 : Rat) ≤ (550000 : Rat) + ((v - 10000000 : Int) : Rat) * ((1 : Rat) / 100) ∧
    (550000 : Rat) + ((v - 10000000 : Int) : Rat) * ((1 : Rat) / 100) ≤ (1450000 : Rat) := by
  have hr : (0 : Rat) ≤ (1 : Rat) / 100 := by decide +kernel
  constructor
  · have hpos : (0 : Rat) ≤ ((v - 10000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by grind)
    have hm := Rat.mul_nonneg hpos hr
    have hadd := Rat.add_le_add_left (c := (550000 : Rat)).mpr hm
    rw [Rat.add_zero] at hadd
    exact hadd
  · have hle : ((v - 10000000 : Int) : Rat) ≤ ((90000000 : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (by grind)
    have hm := Rat.mul_le_mul_of_nonneg_right hle hr
    have hadd := Rat.add_le_add_left (c := (550000 : Rat)).mpr hm
    have hc : (550000 : Rat) + ((90000000 : Int) : Rat) * ((1 : Rat) / 100) = (1450000 : Rat) := by
      decide +kernel
    rw [hc] at hadd
    exact hadd

private theorem art278_tier4_lower {v : Bani} (hlo : ¬ (v ≤ 100000000)) :
    (1450000 : Rat) ≤ (1450000 : Rat) + ((v - 100000000 : Int) : Rat) * ((1 : Rat) / 1000) := by
  have hr : (0 : Rat) ≤ (1 : Rat) / 1000 := by decide +kernel
  have hpos : (0 : Rat) ≤ ((v - 100000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by grind)
  have hm := Rat.mul_nonneg hpos hr
  have hadd := Rat.add_le_add_left (c := (1450000 : Rat)).mpr hm
  rw [Rat.add_zero] at hadd
  exact hadd

/-- Universal monotonicity theorem (`Art. 278(2)`): for ALL contested pecuniary amounts `v1 ≤ v2`,
    the required judicial suspension guarantee is monotonically non-decreasing across all 4 tiers. -/
theorem art278_2_guarantee_monotone (v1 v2 : Bani) (hle : v1 ≤ v2) :
    art278GuaranteeBaniRat (.pecuniary v1) ≤ art278GuaranteeBaniRat (.pecuniary v2) := by
  have hnn2 := art278_2_guarantee_nonneg (.pecuniary v2)
  unfold art278GuaranteeBaniRat at *
  dsimp only at *
  split
  · exact hnn2
  · next h1_0 =>
      have h2_0 : ¬ (v2 ≤ 0) := by grind
      simp only [h2_0, ↓reduceIte]
      split
      · next h1_1 =>
          split
          · have hv : (v1 : Rat) ≤ (v2 : Rat) := Rat.intCast_le_intCast.mpr hle
            exact Rat.mul_le_mul_of_nonneg_right hv (by decide +kernel)
          · next h2_1 =>
              have hA := art278_tier1_le_100k h1_0 h1_1
              split
              · next h2_2 => exact Rat.le_trans hA (art278_tier2_bounds h2_1 h2_2).1
              · next h2_2 =>
                  have h100_550 : (100000 : Rat) ≤ 550000 := by decide +kernel
                  split
                  · next h2_3 =>
                      exact Rat.le_trans hA (Rat.le_trans h100_550 (art278_tier3_bounds h2_2 h2_3).1)
                  · next h2_3 =>
                      have h100_1450 : (100000 : Rat) ≤ 1450000 := by decide +kernel
                      exact Rat.le_trans hA (Rat.le_trans h100_1450 (art278_tier4_lower h2_3))
      · next h1_1 =>
          have h2_1 : ¬ (v2 ≤ 1000000) := by grind
          simp only [h2_1, ↓reduceIte]
          split
          · next h1_2 =>
              split
              · have hd : ((v1 - 1000000 : Int) : Rat) ≤ ((v2 - 1000000 : Int) : Rat) :=
                  Rat.intCast_le_intCast.mpr (by grind)
                exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right hd (by decide +kernel))
              · next h2_2 =>
                  have hA := (art278_tier2_bounds h1_1 h1_2).2
                  split
                  · next h2_3 => exact Rat.le_trans hA (art278_tier3_bounds h2_2 h2_3).1
                  · next h2_3 =>
                      have h550_1450 : (550000 : Rat) ≤ 1450000 := by decide +kernel
                      exact Rat.le_trans hA (Rat.le_trans h550_1450 (art278_tier4_lower h2_3))
          · next h1_2 =>
              have h2_2 : ¬ (v2 ≤ 10000000) := by grind
              simp only [h2_2, ↓reduceIte]
              split
              · next h1_3 =>
                  split
                  · have hd : ((v1 - 10000000 : Int) : Rat) ≤ ((v2 - 10000000 : Int) : Rat) :=
                      Rat.intCast_le_intCast.mpr (by grind)
                    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right hd (by decide +kernel))
                  · next h2_3 =>
                      exact Rat.le_trans (art278_tier3_bounds h1_2 h1_3).2 (art278_tier4_lower h2_3)
              · next h1_3 =>
                  have h2_3 : ¬ (v2 ≤ 100000000) := by grind
                  simp only [h2_3, ↓reduceIte]
                  have hd : ((v1 - 100000000 : Int) : Rat) ≤ ((v2 - 100000000 : Int) : Rat) :=
                    Rat.intCast_le_intCast.mpr (by grind)
                  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right hd (by decide +kernel))

/-- Universal theorem (`Art. 278(2)`): because marginal rates strictly decrease (`10% -> 5% -> 1% -> 0.1%`),
    the pecuniary guarantee NEVER exceeds `10%` of the contested value for any `0 ≤ v`. -/
theorem art278_2_guarantee_le_10pct (v : Bani) (hv : 0 ≤ v) :
    art278GuaranteeBaniRat (.pecuniary v) ≤ (v : Rat) * ((10 : Rat) / 100) := by
  unfold art278GuaranteeBaniRat
  dsimp only
  split
  · have h1 : (0 : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr hv
    exact Rat.mul_nonneg h1 (by decide +kernel)
  · next h0 =>
      split
      · exact Rat.le_refl
      · next h1 =>
          split
          · rw [int_sub_rat]
            have hlt : ((1000000 : Int) : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (by grind)
            have hr : (0 : Rat) ≤ (5 : Rat) / 100 := by decide +kernel
            have hm := Rat.mul_le_mul_of_nonneg_right hlt hr
            have hc1 : ((1000000 : Int) : Rat) * ((5 : Rat) / 100) = (50000 : Rat) := by decide +kernel
            rw [hc1] at hm
            have heq : (100000 : Rat) + ((v : Rat) - ((1000000 : Int) : Rat)) * ((5 : Rat) / 100) =
                (50000 : Rat) + (v : Rat) * ((5 : Rat) / 100) := by
              rw [rat_sub_mul]
              have h50 : ((1000000 : Int) : Rat) * ((5 : Rat) / 100) = 50000 := by decide +kernel
              rw [h50]
              grind
            have h10 : (v : Rat) * ((10 : Rat) / 100) =
                (v : Rat) * ((5 : Rat) / 100) + (v : Rat) * ((5 : Rat) / 100) := by
              rw [← Rat.mul_add]
              have hs : (5 : Rat) / 100 + (5 : Rat) / 100 = (10 : Rat) / 100 := by decide +kernel
              rw [hs]
            rw [heq, h10]
            exact Rat.add_le_add_right.mpr hm
          · next h2 =>
              split
              · rw [int_sub_rat]
                have hlt : ((10000000 : Int) : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (by grind)
                have hm := Rat.mul_le_mul_of_nonneg_right hlt (by decide +kernel : (0 : Rat) ≤ (9 : Rat) / 100)
                have hc1 : (450000 : Rat) ≤ ((10000000 : Int) : Rat) * ((9 : Rat) / 100) := by decide +kernel
                have h450 : (450000 : Rat) ≤ (v : Rat) * ((9 : Rat) / 100) := Rat.le_trans hc1 hm
                have heq : (550000 : Rat) + ((v : Rat) - ((10000000 : Int) : Rat)) * ((1 : Rat) / 100) =
                    (450000 : Rat) + (v : Rat) * ((1 : Rat) / 100) := by
                  rw [rat_sub_mul]
                  have h100 : ((10000000 : Int) : Rat) * ((1 : Rat) / 100) = 100000 := by decide +kernel
                  rw [h100]
                  grind
                have h10 : (v : Rat) * ((10 : Rat) / 100) =
                    (v : Rat) * ((9 : Rat) / 100) + (v : Rat) * ((1 : Rat) / 100) := by
                  rw [← Rat.mul_add]
                  have hs : (9 : Rat) / 100 + (1 : Rat) / 100 = (10 : Rat) / 100 := by decide +kernel
                  rw [hs]
                rw [heq, h10]
                exact Rat.add_le_add_right.mpr h450
              · next h3 =>
                  rw [int_sub_rat]
                  have hlt : ((100000000 : Int) : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (by grind)
                  have hm := Rat.mul_le_mul_of_nonneg_right hlt (by decide +kernel : (0 : Rat) ≤ (99 : Rat) / 1000)
                  have hc1 : (1350000 : Rat) ≤ ((100000000 : Int) : Rat) * ((99 : Rat) / 1000) := by decide +kernel
                  have h1350 : (1350000 : Rat) ≤ (v : Rat) * ((99 : Rat) / 1000) := Rat.le_trans hc1 hm
                  have heq : (1450000 : Rat) + ((v : Rat) - ((100000000 : Int) : Rat)) * ((1 : Rat) / 1000) =
                      (1350000 : Rat) + (v : Rat) * ((1 : Rat) / 1000) := by
                    rw [rat_sub_mul]
                    have h100 : ((100000000 : Int) : Rat) * ((1 : Rat) / 1000) = 100000 := by decide +kernel
                    rw [h100]
                    grind
                  have h10 : (v : Rat) * ((10 : Rat) / 100) =
                      (v : Rat) * ((99 : Rat) / 1000) + (v : Rat) * ((1 : Rat) / 1000) := by
                    rw [← Rat.mul_add]
                    have hs : (99 : Rat) / 1000 + (1 : Rat) / 1000 = (10 : Rat) / 100 := by decide +kernel
                    rw [hs]
                  rw [heq, h10]
                  exact Rat.add_le_add_right.mpr h1350

/-! ## 6. Concrete Kernel-Verified Regression Tests (`decide +kernel`) -/

/-- Test 1 (`Art. 92`): 15-day cure window for `lit. a)`, 30-day cure for `lit. f)/g)`, `Art. 92(1^2)` PJ-only
    effective `2025-12-18`, reactivation under `Art. 92(5)-(5^1)` and `(8)`, and third-party effect day. -/
theorem test_art92_inactivity_and_reactivation :
    -- Notice communicated 2026-03-02 (Mon) -> 15 free days -> 2026-03-18 (Wed); earliest declaration 2026-03-19
    inactivityEarliestDeclarationDay .noFilingInSemester (ymd 2026 3 2) = ymd 2026 3 19 ∧
    canDeclareInactive
      { entityForm := .legalPerson, insolvencyStatus := .activeOrdinary, ground := .noFilingInSemester,
        groundPresent := true, declarationDay := ymd 2026 3 18,
        noticeCommDay := some (ymd 2026 3 2), curedWithinNoticeWindow := false } = false ∧
    canDeclareInactive
      { entityForm := .legalPerson, insolvencyStatus := .activeOrdinary, ground := .noFilingInSemester,
        groundPresent := true, declarationDay := ymd 2026 3 19,
        noticeCommDay := some (ymd 2026 3 2), curedWithinNoticeWindow := false } = true ∧
    -- Art. 92(1^2) no RO bank account: applies to PJ on 2026-01-15, NOT to unincorporated entity, NOT before 2025-12-18
    canDeclareInactive
      { entityForm := .legalPerson, insolvencyStatus := .activeOrdinary, ground := .noRoOrTreasuryPaymentAccount,
        groundPresent := true, declarationDay := ymd 2026 1 15,
        noticeCommDay := none, curedWithinNoticeWindow := false } = true ∧
    canDeclareInactive
      { entityForm := .unincorporatedEntity, insolvencyStatus := .activeOrdinary, ground := .noRoOrTreasuryPaymentAccount,
        groundPresent := true, declarationDay := ymd 2026 1 15,
        noticeCommDay := none, curedWithinNoticeWindow := false } = false ∧
    canDeclareInactive
      { entityForm := .legalPerson, insolvencyStatus := .activeOrdinary, ground := .noRoOrTreasuryPaymentAccount,
        groundPresent := true, declarationDay := ymd 2025 12 17,
        noticeCommDay := none, curedWithinNoticeWindow := false } = false ∧
    -- Art. 92(5^1) reactivation for lit. c) requires domicile operation verification
    canReactivate
      { insolvencyStatus := .activeOrdinary, originalGround := .notOperatingAtDomicile,
        allFilingsFulfilled := true, obligationsAssessedByAnaf := false, overdueTaxBani := 0,
        anafVerifiedDomicileOperation := false, triggeringGroundCured := true, noOtherLitDToGGround := true } = false ∧
    canReactivate
      { insolvencyStatus := .activeOrdinary, originalGround := .notOperatingAtDomicile,
        allFilingsFulfilled := true, obligationsAssessedByAnaf := false, overdueTaxBani := 0,
        anafVerifiedDomicileOperation := true, triggeringGroundCured := true, noOtherLitDToGGround := true } = true ∧
    -- Art. 92(13) third-party effect day & Art. 92(4^2) 1-year dissolution check
    art92ThirdPartyEffectDay (ymd 2026 3 20) = ymd 2026 3 21 ∧
    art92AnafMustRequestDissolution 2025 12 20 (ymd 2026 12 20) false false none = false ∧
    art92AnafMustRequestDissolution 2025 12 20 (ymd 2026 12 21) false false none = true ∧
    art92AnafMustRequestDissolution 2025 12 20 (ymd 2026 12 21) false true none = false := by
  decide +kernel

/-- Test 2 (`Arts. 122, 126, 127, 149`): inspection notice `30/15` days, double-duration `360/180/90` with
    suspension exclusion, one-time superior-approved resumption, and `Art. 149` 30-day documentary check. -/
theorem test_inspection_and_documentary_check :
    inspectionAdvanceNoticeDays .large = 30 ∧
    inspectionAdvanceNoticeDays .medium = 15 ∧
    inspectionAdvanceNoticeDays .other = 15 ∧
    -- Small taxpayer (45d primary / 90d double): 91 elapsed days without suspension -> terminated!
    evaluateInspectionDuration
      { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
      (ymd 2026 1 10) (ymd 2026 1 10 + 91) [] = .terminatedDoubleDuration ∧
    -- Same 91 elapsed days WITH a 20-day legal suspension -> 71 net days -> overtime, NOT terminated!
    effectiveInspectionDays (ymd 2026 1 10) (ymd 2026 1 10 + 91)
      [(ymd 2026 2 1, ymd 2026 2 21)] = 71 ∧
    evaluateInspectionDuration
      { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
      (ymd 2026 1 10) (ymd 2026 1 10 + 91)
      [(ymd 2026 2 1, ymd 2026 2 21)] = .exceededPrimaryBeforeDouble ∧
    -- Overlapping suspensions (Feb 1..Feb 21 and Feb 10..Feb 25) count set union = 24 days, NOT 35!
    clippedSuspensionDays (ymd 2026 1 10) (ymd 2026 1 10 + 91)
      [(ymd 2026 2 1, ymd 2026 2 21), (ymd 2026 2 10, ymd 2026 2 25)] = 24 ∧
    -- Small taxpayer WITH a secondary establishment gets 180d primary / 360d double!
    inspectionMaxDurationDays
      { size := .other, hasSecondaryEstablishments := true, isNonResident := false } = 180 ∧
    inspectionDoubleDurationLimit
      { size := .other, hasSecondaryEstablishments := true, isNonResident := false } = 360 ∧
    -- One-time resumption requires superior approval & prescription
    canResumeTerminatedInspection 0 true true = true ∧
    canResumeTerminatedInspection 0 false true = false ∧
    canResumeTerminatedInspection 1 true true = false ∧
    -- Art. 149(2) 30-day documentary check window: notice 2026-03-02 -> +31 = 2026-04-02 (Thu)
    docCheckDocumentDeadline (ymd 2026 3 2) 0 = ymd 2026 4 2 ∧
    docCheckDecisionNotNullArt149_4 true false = true ∧
    docCheckDecisionNotNullArt149_4 false true = true := by
  decide +kernel

/-- Test 3 (`Arts. 184–209^14`): classic vs simplified rescheduling thresholds, `0.015%` vs `0.02%` rates,
    `Art. 193(2)` repeal vs pre-2023, `Art. 200(1)` `2x -> 1x` cap, `Legea 239/2025` ceilings, and `5%` penalty. -/
theorem test_classic_and_simplified_rescheduling :
    -- Minimum thresholds (500 PF / 2,000 assoc / 5,000 PJ)
    reschedulingMinDebtBani .naturalPerson = 50000 ∧
    reschedulingMinDebtBani .unincorporatedAssociation = 200000 ∧
    reschedulingMinDebtBani .legalPerson = 500000 ∧
    -- Classic interest: 100,000 lei (10,000,000 bani) for 100 days -> 1,500 lei (150,000 bani) with bank guarantee vs 2,000 lei (200,000 bani) with assets
    classicInterestDueRat 10000000 100 .bankLetterOrInsurance = 150000 ∧
    classicInterestDueRat 10000000 100 .debtorAssetSeizure = 200000 ∧
    -- Art. 193(13) vs (14) required guarantee for 50-month schedule (16% surcharge for assets vs 0% for bank letter)
    classicRequiredGuaranteeBaniRat 10000000 500000 200000 .bankLetterOrInsurance 50 = 10700000 ∧
    classicRequiredGuaranteeBaniRat 10000000 500000 200000 .debtorAssetSeizure 50 = 12300000 ∧
    -- Art. 193(2) repealed on 2023-04-06 (OUG 20/2023); Art. 193(3) public entities remain exempt
    classicGuaranteeExempt (ymd 2023 4 5) false .legalPerson 1500000 = true ∧
    classicGuaranteeExempt (ymd 2026 8 8) false .legalPerson 1500000 = false ∧
    classicGuaranteeExempt (ymd 2026 8 8) true .legalPerson 1500000 = true ∧
    -- Art. 200(1) maintenance cap: 2x/yr pre-OUG 20/2023 -> 1x/yr live 2026
    classicMaxMaintenancePerYear (ymd 2023 4 5) = 2 ∧
    classicMaxMaintenancePerYear (ymd 2026 8 8) = 1 ∧
    -- Simplified rescheduling live 2026: 0.02%/day, 5% late-instalment penalty, 1x maintenance, 60-day payment, PJ cap 400k lei
    simplifiedInterestDueRat (ymd 2026 8 8) 10000000 100 = 200000 ∧
    reschedulingPenaltyDueRat 1000000 false = 50000 ∧
    reschedulingPenaltyDueRat 1000000 true = 0 ∧
    simplifiedMaintenancePaymentDays (ymd 2026 8 8) = 60 ∧
    simplifiedReschedulingEligible
      { asOf := ymd 2026 8 8, debtorKind := .legalPerson, debtBani := 35000000,
        certifiedUndisputedPublicReceivablesBani := 0, debtAgeMonths := 10, requestedMonths := 12,
        inBankruptcy := false, inDissolution := false, inInsolvencyPrevention := false,
        hasUnpaidSolidarityOrInsolvencyLiability := false, pjAgeMonths := 24,
        allReturnsFiledOrAssessed := true, hasExcludedDebtsArt209_1_6 := false } = true ∧
    -- Over 400,000 lei PJ cap fails unless backed by undisputed public receivables (Art. 209^1(7^1))
    simplifiedReschedulingEligible
      { asOf := ymd 2026 8 8, debtorKind := .legalPerson, debtBani := 45000000,
        certifiedUndisputedPublicReceivablesBani := 0, debtAgeMonths := 10, requestedMonths := 12,
        inBankruptcy := false, inDissolution := false, inInsolvencyPrevention := false,
        hasUnpaidSolidarityOrInsolvencyLiability := false, pjAgeMonths := 24,
        allReturnsFiledOrAssessed := true, hasExcludedDebtsArt209_1_6 := false } = false ∧
    simplifiedReschedulingEligible
      { asOf := ymd 2026 8 8, debtorKind := .legalPerson, debtBani := 45000000,
        certifiedUndisputedPublicReceivablesBani := 50000000, debtAgeMonths := 10, requestedMonths := 12,
        inBankruptcy := false, inDissolution := false, inInsolvencyPrevention := false,
        hasUnpaidSolidarityOrInsolvencyLiability := false, pjAgeMonths := 24,
        allReturnsFiledOrAssessed := true, hasExcludedDebtsArt209_1_6 := false } = true := by
  decide +kernel

/-- Test 4 (`Arts. 165, 220, 230, 235, 236`): 15-day summons roll over weekend/holiday, garnishment
    3-working-day transfer, and exact `Art. 165` payment waterfall (state aid -> oldest principal -> newer principal -> accessory). -/
theorem test_forced_execution_and_art165_order :
    -- Summons communicated 2026-04-09 (Thu) -> +16 = 2026-04-25 (Sat) -> rolls to 2026-04-27 (Mon); execution continues 2026-04-28 (Tue)
    summonsGraceEndDay (ymd 2026 4 9) = ymd 2026 4 27 ∧
    earliestExecutionContinuationDay (ymd 2026 4 9) = ymd 2026 4 28 ∧
    canContinueForcedExecution
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 4 9, evalDay := ymd 2026 4 27,
        debtExtinguished := false, mediationNotifiedTimely := false,
        pendingRefundGeDebtArt220_1 := false, suspendedArt233Or235 := false } = false ∧
    canContinueForcedExecution
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 4 9, evalDay := ymd 2026 4 28,
        debtExtinguished := false, mediationNotifiedTimely := false,
        pendingRefundGeDebtArt220_1 := false, suspendedArt233Or235 := false } = true ∧
    -- Pending refund >= debt blocks forced execution (Art. 220(1))
    canContinueForcedExecution
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 4 9, evalDay := ymd 2026 4 28,
        debtExtinguished := false, mediationNotifiedTimely := false,
        pendingRefundGeDebtArt220_1 := true, suspendedArt233Or235 := false } = false ∧
    -- Garnishment 3 working days across Easter 2026 (Fri Apr 10 holiday, Mon Apr 13 holiday): Thu Apr 9 -> Tue Apr 14 (1), Wed Apr 15 (2), Thu Apr 16 (3)
    garnishmentTransferDeadline (ymd 2026 4 9) = ymd 2026 4 16 ∧
    -- Art. 235 guarantee validity
    art235SuspensionGuaranteeValid 500000 500000 6 = true ∧
    art235SuspensionGuaranteeValid 500000 500000 5 = false ∧
    -- Art. 165 waterfall: 1200 lei (120000 bani) pays stateAid (300 lei), oldest principal (500 lei), partial newer principal (400/600 lei), 0 to oldest accessory!
    allocatePaymentArt165 .standardCentral false 120000 [
      { id := 1, kind := .accessoryDue, ageDay := ymd 2024 1 25, amountBani := 40000 },
      { id := 2, kind := .principalDue, ageDay := ymd 2025 3 25, amountBani := 60000 },
      { id := 3, kind := .principalDue, ageDay := ymd 2025 1 25, amountBani := 50000 },
      { id := 4, kind := .stateAidRecovery, ageDay := ymd 2026 1 10, amountBani := 30000 },
      { id := 5, kind := .futureDue, ageDay := ymd 2026 12 25, amountBani := 10000 }
    ] = {
      entries := [
        { obligationId := 4, paidBani := 30000, remainingBani := 0 },
        { obligationId := 3, paidBani := 50000, remainingBani := 0 },
        { obligationId := 2, paidBani := 40000, remainingBani := 20000 },
        { obligationId := 1, paidBani := 0, remainingBani := 40000 }
      ],
      unallocatedBani := 0
    } := by
  decide +kernel

/-- Test 5 (`Arts. 270, 272, 278`): 45-day appeal deadline with CPC Art. 181 free days + holiday/weekend roll,
    3-month fallback with month-end clamping (`2025-11-30 -> 2026-02-28 Sat -> 2026-03-02 Mon`),
    and exact `Art. 278(2)` progressive guarantee calculations across all 4 tiers. -/
theorem test_administrative_appeals_and_art278_tiers :
    -- Act communicated 2026-03-10 (Tue) -> +46 = 2026-04-25 (Sat) -> rolls to 2026-04-27 (Mon)
    appealStandardDeadlineDay (ymd 2026 3 10) = ymd 2026 4 27 ∧
    appealDeadline 2026 3 10 true = some (ymd 2026 4 27) ∧
    isAppealTimely 2026 3 10 true (ymd 2026 4 27) = some true ∧
    isAppealTimely 2026 3 10 true (ymd 2026 4 28) = some false ∧
    -- Act communicated 2026-04-16 (Thu) -> +46 = 2026-06-01 (Mon, Children's Day & Pentecost 2) -> rolls to 2026-06-02 (Tue)!
    appealStandardDeadlineDay (ymd 2026 4 16) = ymd 2026 6 2 ∧
    -- Art. 270(4) 3-month fallback: 2025-11-30 + 3 months -> clamped to 2026-02-28 (Sat) -> rolls to 2026-03-02 (Mon)!
    appealDeadline 2025 11 30 false = some (ymd 2026 3 2) ∧
    -- Range-guarded Verdict blocks past 2032 holiday table
    appealStandardDeadlineVerdict (ymd 2032 12 1) = .blocked (.missing [.historicalText 139 1]) ∧
    -- Art. 278(2) exact progressive guarantee calculations:
    --   5,000 lei -> 500 lei (10%)
    art278GuaranteeBaniRat (.pecuniary 500000) = 50000 ∧
    --   50,000 lei -> 1,000 + 5% * 40,000 = 3,000 lei
    art278GuaranteeBaniRat (.pecuniary 5000000) = 300000 ∧
    --   250,000 lei -> 5,500 + 1% * 150,000 = 7,000 lei
    art278GuaranteeBaniRat (.pecuniary 25000000) = 700000 ∧
    --   2,500,000 lei -> 14,500 + 0.1% * 1,500,000 = 16,000 lei
    art278GuaranteeBaniRat (.pecuniary 250000000) = 1600000 ∧
    --   Non-pecuniary -> 1,000 lei
    art278GuaranteeBaniRat .nonPecuniary = 100000 ∧
    -- Art. 272 competence
    appealCompetentOrgan .centralTaxAuthorityAnaf = .ministryOfFinanceSpecializedStructure ∧
    appealCompetentOrgan .localTaxAuthority = .issuingLocalTaxAuthority ∧
    appealCompetentOrgan .otherPublicTaxAuthority = .issuingOtherPublicAuthority := by
  decide +kernel

end RoFiscal.L2.CPF_Full_SpecA
