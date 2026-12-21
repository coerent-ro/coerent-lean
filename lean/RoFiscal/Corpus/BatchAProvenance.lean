-- ABOUTME: Cryptographic SHA-256 provenance pins for Batch A primary legislative acts and official ECB/BNR FX feeds.
-- ABOUTME: Grounds statutory rates, minimum wages, deadlines, and Legea 161/2026 timelines in verified primary-source digests.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model

namespace RoFiscal.Corpus.BatchAProvenance

open RoFiscal.Core

/-!
## 1. Cryptographic Pin Record Types

All SHA-256 digests below are copied verbatim from:
- `data/processed/batch_a_acts.json` (14 official ANAF PDF / Portalul Legislativ HTML primary acts)
- `data/processed/fx_official_feeds.json` (3 official ECB & BNR exchange-rate archives)

Note: External SHA-256 verification against raw files on disk is enforced by the ingestion/audit
pipeline; the Lean theorems below prove internal digest well-formedness, uniqueness, and exact
arithmetic consequences inside the Lean 4 kernel.
-/

/-- Pinned provenance record for a standalone Batch A primary legislative act. -/
structure BatchAActPin where
  actId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  keyExtractSha256Hex : String
  rawSha256 : Nat
  keyExtractSha256 : Nat
deriving DecidableEq, Repr

/-- Pinned provenance record for an official ECB or BNR FX feed archive. -/
structure FxFeedPin where
  feedId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  textSha256Hex : String
  rawSha256 : Nat
  textSha256 : Nat
  rateRon4 : Nat
  rateDay : Day
deriving DecidableEq, Repr

/-!
## 2. Pinned Batch A Primary Legislative Acts (14 Acts)
-/

def batchAActPins : List BatchAActPin := [
  { actId := "oug_153_2020"
    label := "OUG nr. 153/2020 (MO nr. 817/2020-09-04)"
    relRawPath := "data/raw/batch_a/oug_153_2020.pdf"
    rawSha256Hex := "42e6a9954e5a4fb46a4af6e17729f5d0a5107f9ce2e2f1c1595dcd3a043bf0a4"
    keyExtractSha256Hex := "42129e51802c5cae5efe1cc38728d01f4e4aa207ed8ce007ef0130678a8c526e"
    rawSha256 := 0x42e6a9954e5a4fb46a4af6e17729f5d0a5107f9ce2e2f1c1595dcd3a043bf0a4
    keyExtractSha256 := 0x42129e51802c5cae5efe1cc38728d01f4e4aa207ed8ce007ef0130678a8c526e },
  { actId := "oug_156_2024"
    label := "OUG nr. 156/2024 (MO nr. 1334/2024-12-31)"
    relRawPath := "data/raw/batch_a/oug_156_2024.pdf"
    rawSha256Hex := "1e52bf2722bbb7d19ea8ba2868fad591684277957923891aa9e92cc0f3fecccf"
    keyExtractSha256Hex := "697a6f11cdf8cc3be1e72f784af8d447858a3bd9a2b6f63dd1a4bd16cbeb5bfc"
    rawSha256 := 0x1e52bf2722bbb7d19ea8ba2868fad591684277957923891aa9e92cc0f3fecccf
    keyExtractSha256 := 0x697a6f11cdf8cc3be1e72f784af8d447858a3bd9a2b6f63dd1a4bd16cbeb5bfc },
  { actId := "legea_141_2025"
    label := "Legea nr. 141/2025 (MO nr. 699/2025-07-25)"
    relRawPath := "data/raw/batch_a/legea_141_2025.pdf"
    rawSha256Hex := "ee46f1e5164bdd0262de8707269cb83d263dadf40366f5b273e79699bbc434ef"
    keyExtractSha256Hex := "2d761fe9907f3db78edc3232c957edcf884cdb9cbbd8b9fd25f52c53563a0c11"
    rawSha256 := 0xee46f1e5164bdd0262de8707269cb83d263dadf40366f5b273e79699bbc434ef
    keyExtractSha256 := 0x2d761fe9907f3db78edc3232c957edcf884cdb9cbbd8b9fd25f52c53563a0c11 },
  { actId := "oug_8_2026"
    label := "OUG nr. 8/2026 (MO nr. 147/2026-02-25)"
    relRawPath := "data/raw/batch_a/oug_8_2026.pdf"
    rawSha256Hex := "0bc0a3da81524f9edb91e645108b24ac475b46b4ac1a3b0ddedf7576a09d223e"
    keyExtractSha256Hex := "2b08f24ebcef2cd9c278c709ea42f67a6a83225961dfa9f6403e7e9773565a7a"
    rawSha256 := 0x0bc0a3da81524f9edb91e645108b24ac475b46b4ac1a3b0ddedf7576a09d223e
    keyExtractSha256 := 0x2b08f24ebcef2cd9c278c709ea42f67a6a83225961dfa9f6403e7e9773565a7a },
  { actId := "legea_161_2026"
    label := "Legea nr. 161/2026 (MO nr. 642/2026-08-04)"
    relRawPath := "data/raw/batch_a/legea_161_2026.pdf"
    rawSha256Hex := "0970a90d88487fda4777e4bf8402a9cdefa2199c8427de7eab47f38aaf47aafd"
    keyExtractSha256Hex := "3baea996ca3b662ac77e3072f26c04cfbb808609934a69cf7644a29ae7112df5"
    rawSha256 := 0x0970a90d88487fda4777e4bf8402a9cdefa2199c8427de7eab47f38aaf47aafd
    keyExtractSha256 := 0x3baea996ca3b662ac77e3072f26c04cfbb808609934a69cf7644a29ae7112df5 },
  { actId := "og_3_2025"
    label := "OG nr. 3/2025 (MO nr. 92/2025-01-31)"
    relRawPath := "data/raw/batch_a/og_3_2025.pdf"
    rawSha256Hex := "87504b9d1e5c6b0f838a9236fd2c4cb4fd26184df4b799f00f7b03acf5d88ac1"
    keyExtractSha256Hex := "e0145f3173ede215e3648d9165da48d91d246f228a3e943e0886abdd8b30d369"
    rawSha256 := 0x87504b9d1e5c6b0f838a9236fd2c4cb4fd26184df4b799f00f7b03acf5d88ac1
    keyExtractSha256 := 0xe0145f3173ede215e3648d9165da48d91d246f228a3e943e0886abdd8b30d369 },
  { actId := "hg_1506_2024"
    label := "HG nr. 1506/2024 (MO nr. 1185/2024-11-28)"
    relRawPath := "data/raw/batch_a/hg_1506_2024.pdf"
    rawSha256Hex := "c829e477306d69e8f1e1d523baf2b6375cda7961dd34219bc36a9d6ae4d5e4f5"
    keyExtractSha256Hex := "9b90fb04e760c3803d01936f5e947287f39d20e12a173a8efa7524023bdb9a37"
    rawSha256 := 0xc829e477306d69e8f1e1d523baf2b6375cda7961dd34219bc36a9d6ae4d5e4f5
    keyExtractSha256 := 0x9b90fb04e760c3803d01936f5e947287f39d20e12a173a8efa7524023bdb9a37 },
  { actId := "hg_146_2026"
    label := "HG nr. 146/2026 (MO nr. 196/2026-03-13)"
    relRawPath := "data/raw/batch_a/hg_146_2026.pdf"
    rawSha256Hex := "3dce4be85c2330ff6c79049014c538081c2e55de647125072e8b6937cc8f2488"
    keyExtractSha256Hex := "0dba491f17e13f027003d177cdbcfc273d950f9db5a446903dc4007ecd94139d"
    rawSha256 := 0x3dce4be85c2330ff6c79049014c538081c2e55de647125072e8b6937cc8f2488
    keyExtractSha256 := 0x0dba491f17e13f027003d177cdbcfc273d950f9db5a446903dc4007ecd94139d },
  { actId := "hg_1393_2024"
    label := "HG nr. 1393/2024 (MO nr. 1125/2024-11-11)"
    relRawPath := "data/raw/batch_a/hg_1393_2024.pdf"
    rawSha256Hex := "b84a54ede7806aeffe0bdfb18ce025d7aee81f88659422111e20c4d5c9db8c03"
    keyExtractSha256Hex := "eef2bc915cba43b7fcd0a78e72c2265fc28304daab44eae1a8a6977226190baa"
    rawSha256 := 0xb84a54ede7806aeffe0bdfb18ce025d7aee81f88659422111e20c4d5c9db8c03
    keyExtractSha256 := 0xeef2bc915cba43b7fcd0a78e72c2265fc28304daab44eae1a8a6977226190baa },
  { actId := "opanaf_727_2019"
    label := "OPANAF nr. 727/2019 (MO nr. 227/2019-03-25)"
    relRawPath := "data/raw/batch_a/opanaf_727_2019.pdf"
    rawSha256Hex := "9a19f12498e78f81d370dfb16ae3755d7d7eb64282ed87cb1a1cc6ce9b69e823"
    keyExtractSha256Hex := "c94f9ad687664ae75f8fc222574be6b8b40c9df2475c383c6e94a6f6f2187e5e"
    rawSha256 := 0x9a19f12498e78f81d370dfb16ae3755d7d7eb64282ed87cb1a1cc6ce9b69e823
    keyExtractSha256 := 0xc94f9ad687664ae75f8fc222574be6b8b40c9df2475c383c6e94a6f6f2187e5e },
  { actId := "cpc_legea_134_2010"
    label := "Legea nr. 134/2010 (Codul de procedura civila, republicat)"
    relRawPath := "data/raw/batch_a/cpc_legea_134_2010_140271.html"
    rawSha256Hex := "8aca3a704f7a583d2281268bd59127c2bebb6265e0c9e0a8af71d0aaaa44b44e"
    keyExtractSha256Hex := "75677980005c3748065be6230044280eeb68cf21ed4616c0240936fa3bd31bd2"
    rawSha256 := 0x8aca3a704f7a583d2281268bd59127c2bebb6265e0c9e0a8af71d0aaaa44b44e
    keyExtractSha256 := 0x75677980005c3748065be6230044280eeb68cf21ed4616c0240936fa3bd31bd2 },
  { actId := "codul_muncii_legea_53_2003"
    label := "Legea nr. 53/2003 (Codul muncii, republicat)"
    relRawPath := "data/raw/batch_a/codul_muncii_legea_53_2003_128647.html"
    rawSha256Hex := "8283b84d24170b0a77ca4fd51cf4cf8a318d627d1818297a55a0e84d47134dc3"
    keyExtractSha256Hex := "b02a5e0d0b057df1b6fe5c8db3b6b63ae55467a1c980ee6c33061270ceb9f3c8"
    rawSha256 := 0x8283b84d24170b0a77ca4fd51cf4cf8a318d627d1818297a55a0e84d47134dc3
    keyExtractSha256 := 0xb02a5e0d0b057df1b6fe5c8db3b6b63ae55467a1c980ee6c33061270ceb9f3c8 },
  { actId := "legea_239_2025"
    label := "Legea nr. 239/2025 (MO nr. 1160/2025-12-15)"
    relRawPath := "data/raw/batch_a/L_239_2025.pdf"
    rawSha256Hex := "376bcec34439ffc37f2e74a83d12f828eab1ba6471e772ec6ce12dc2981ccd08"
    keyExtractSha256Hex := "35edc19a1f9166d9e59ec17b5db3a4444d13014e41ebf94a0fd45b11949730ff"
    rawSha256 := 0x376bcec34439ffc37f2e74a83d12f828eab1ba6471e772ec6ce12dc2981ccd08
    keyExtractSha256 := 0x35edc19a1f9166d9e59ec17b5db3a4444d13014e41ebf94a0fd45b11949730ff },
  { actId := "oug_89_2025"
    label := "OUG nr. 89/2025 (MO nr. 1203/2025-12-24)"
    relRawPath := "data/raw/batch_a/OUG_89_2025.pdf"
    rawSha256Hex := "135051fde8008bcddc8982586827fbfaddc49a57c1fa50b25d8dc4521e7ba728"
    keyExtractSha256Hex := "f5009b4cf78c71b6b3c103aacdc2477a27aa1fbf53907ef89e6dc507cfbe925b"
    rawSha256 := 0x135051fde8008bcddc8982586827fbfaddc49a57c1fa50b25d8dc4521e7ba728
    keyExtractSha256 := 0xf5009b4cf78c71b6b3c103aacdc2477a27aa1fbf53907ef89e6dc507cfbe925b }
]

/-!
## 3. Pinned Official FX Feed Archives (4 Feeds)
-/

def fxOfficialFeedPins : List FxFeedPin := [
  { feedId := "ecb_2018_01_18_csv"
    label := "ECB EXR.D.RON.EUR.SP00.A 2018-01-18 CSV"
    relRawPath := "data/raw/batch_a/ecb_2018_01_18.csv"
    rawSha256Hex := "36a4a4f5bfc56a88506678061dc2ea99b2e6be41b71d398d3251ab07f59fe4d6"
    textSha256Hex := "34c616f1f3e8364b5f54a8f092bfc76941a586071d432f20bb08b7c693cd81d4"
    rawSha256 := 0x36a4a4f5bfc56a88506678061dc2ea99b2e6be41b71d398d3251ab07f59fe4d6
    textSha256 := 0x34c616f1f3e8364b5f54a8f092bfc76941a586071d432f20bb08b7c693cd81d4
    rateRon4 := 46480
    rateDay := ymd 2018 1 18 },
  { feedId := "ecb_2018_01_18_sdmx_xml"
    label := "ECB EXR.D.RON.EUR.SP00.A 2018-01-18 SDMX XML"
    relRawPath := "data/raw/batch_a/ecb_2018_01_18.xml"
    rawSha256Hex := "3fe68b85d6171a1627867d1569ca50fb864f726e540e15d61f03ef1a800b187c"
    textSha256Hex := "817e15d72a73c387c435ccde39ca5d172279f2543f2c606dfc50b920218b7bf9"
    rawSha256 := 0x3fe68b85d6171a1627867d1569ca50fb864f726e540e15d61f03ef1a800b187c
    textSha256 := 0x817e15d72a73c387c435ccde39ca5d172279f2543f2c606dfc50b920218b7bf9
    rateRon4 := 46480
    rateDay := ymd 2018 1 18 },
  { feedId := "bnr_2025_annual_eur_xml"
    label := "BNR 2025 Annual FX XML (2025-12-31 EUR close)"
    relRawPath := "data/raw/batch_a/bnr_nbrfxrates2025.xml"
    rawSha256Hex := "afbdbadbc54a0d99ee8867d0ca9afd4d3dfd1e8a626b083a1b7d483becb26c23"
    textSha256Hex := "cc517d08522b7c7515fac4f0b187929349f17253ad4bdc1576c8c072031352a3"
    rawSha256 := 0xafbdbadbc54a0d99ee8867d0ca9afd4d3dfd1e8a626b083a1b7d483becb26c23
    textSha256 := 0xcc517d08522b7c7515fac4f0b187929349f17253ad4bdc1576c8c072031352a3
    rateRon4 := 50985
    rateDay := ymd 2025 12 31 },
  { feedId := "bnr_2024_annual_eur_xml"
    label := "BNR 2024 Annual FX XML (2024-12-31 EUR close)"
    relRawPath := "data/raw/batch_a/bnr_nbrfxrates2024.xml"
    rawSha256Hex := "c4397e7f9c31390e449061844ad9f6a03c88bc35e6e88d4f7873760de5ecf2b4"
    textSha256Hex := "148935f34f6d35b2501e320774bbf7277e45d0af2109662592f67bf72ed643ad"
    rawSha256 := 0xc4397e7f9c31390e449061844ad9f6a03c88bc35e6e88d4f7873760de5ecf2b4
    textSha256 := 0x148935f34f6d35b2501e320774bbf7277e45d0af2109662592f67bf72ed643ad
    rateRon4 := 49741
    rateDay := ymd 2024 12 31 }
]

/-!
## 4. Grounded Statutory Constants Derived from Pinned Batch A Primary Sources
-/

/-- BNR closing EUR/RON exchange rate on 2025-12-31 (`5.0985` -> `100,000 EUR = 509,850 RON`).
    Source: `bnr_nbrfxrates2025.xml` (last business day of 2025). -/
def bnr2025CloseEurRon4 : Nat := 50985

/-- ECB reference EUR/RON exchange rate on 2018-01-18 (`4.6480` -> `85,000 EUR = 395,080 RON`).
    Source: `ecb_2018_01_18.csv` and `ecb_2018_01_18.xml` (Directive 2006/112/EC Art. 284(6)). -/
def ecb2018Jan18EurRon4 : Nat := 46480

/-- Statutory gross national minimum wage effective 2025-01-01 (`HG nr. 1506/2024`, Art. 1). -/
def mw2025GrossLei : Nat := 4050

/-- Statutory gross national minimum wage effective 2026-07-01 (`HG nr. 146/2026`, Art. 1). -/
def mw2026Jul1GrossLei : Nat := 4325

/-- Official Gazette publication date of `Legea nr. 161/2026` (MO nr. 642/2026-08-04). -/
def legea161PublishedDay : Day := ymd 2026 8 4

/-- Entry-into-force date of `Legea nr. 161/2026` under Art. 78 Romanian Constitution (3-day rule: 2026-08-07). -/
def legea161EntryIntoForceDay : Day := ymd 2026 8 7

/-- Final inclusive day of extended 9% residential housing VAT under `Legea nr. 161/2026` Art. I(1) (2026-09-30). -/
def legea161HousingVatEndDay : Day := ymd 2026 9 30

/-- Final day of extended 9% municipal social-housing VAT under `Legea nr. 161/2026` Art. I(4) (2026-10-01). -/
def legea161MunicipalityVatEndDay : Day := ymd 2026 10 1

/-- Start date of the `Legea nr. 161/2026` Art. II standard-rate VAT refund gap window (2026-08-01). -/
def legea161RefundWindowStart : Day := ymd 2026 8 1

/-- Start date for filing `Legea nr. 161/2026` Art. II(5) VAT refund claims (2026-10-01). -/
def legea161RefundClaimStart : Day := ymd 2026 10 1

/-- Inclusive deadline for D212 filing & full settlement to earn the 3% bonus (`OUG nr. 8/2026`, Art. 8). -/
def oug8D212BonusDeadline : Day := ymd 2026 4 15

/-- Count of national public holiday days in `Codul muncii` (`Legea nr. 53/2003`, Art. 139(1)). -/
def art139StatutoryHolidayCount : Nat := 17

/-- Scheduled entry-into-force date of Fiscal Code `Art. 45(24)` under `Legea nr. 239/2025`
    `Art. XII pct. 2` & `Art. XIII alin. (1) lit. a)` (MO nr. 1160/2025-12-15): `2026-01-01`. -/
def art45_24ScheduledStartDay : Day := ymd 2026 1 1

/-- Effective elimination date of `Legea nr. 239/2025 Art. XII pct. 2` (`Art. 45(24)`) under
    `OUG nr. 89/2025` `Art. VI pct. 1` & `Art. VIII alin. (1)`: `2026-01-01`. -/
def art45_24EffectiveEliminationDay : Day := ymd 2026 1 1

/-- Official Gazette publication date of `OUG nr. 89/2025` (MO nr. 1203/2025-12-24), repealing
    `Legea nr. 239/2025 Art. XII pct. 2` before its scheduled `2026-01-01` commencement. -/
def art45_24Oug89PublishedDay : Day := ymd 2025 12 24

/-!
## 5. Helper Predicates & Kernel-Proved Invariants
-/

/-- Executable uniqueness checker for `List String` in Core Lean. -/
def uniqueStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueStrings xs

/-- Lookup a Batch A act pin by exact `actId`. -/
def findBatchAActPin (id : String) : Option BatchAActPin :=
  batchAActPins.find? (fun p => p.actId == id)

/-- Lookup an official FX feed pin by exact `feedId`. -/
def findFxFeedPin (id : String) : Option FxFeedPin :=
  fxOfficialFeedPins.find? (fun p => p.feedId == id)

/-- All 14 standalone Batch A legislative acts are pinned. -/
theorem batchAActPins_count : batchAActPins.length = 14 := by
  decide +kernel

/-- All 4 official ECB/BNR FX feed archives are pinned. -/
theorem fxOfficialFeedPins_count : fxOfficialFeedPins.length = 4 := by
  decide +kernel

/-- Every Batch A act pin has 64-character hex digests, nonzero 256-bit `Nat` digests, and unique `actId`s. -/
theorem batchAActPins_all_hex64_and_nonzero :
    batchAActPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      p.keyExtractSha256Hex.length == 64 &&
      decide (0 < p.rawSha256) &&
      decide (0 < p.keyExtractSha256)) = true ∧
    uniqueStrings (batchAActPins.map (·.actId)) = true := by
  decide +kernel

/-- Both ECB 2018-01-18 archives (CSV and SDMX XML) agree on `4.6480` (`46480`) yielding `395,080 RON`
    (`+80 RON` headroom above Art. 310's `395,000 RON`), and the BNR 2025 annual XML gives `5.0985`
    (`50985`) on `2025-12-31` yielding `509,850 RON` for the Art. 47(1)(c) `100,000 EUR` threshold. -/
theorem fxOfficialFeedPins_ecb_bnr_verified :
    fxOfficialFeedPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      p.textSha256Hex.length == 64 &&
      decide (0 < p.rawSha256) &&
      decide (0 < p.textSha256)) = true ∧
    uniqueStrings (fxOfficialFeedPins.map (·.feedId)) = true ∧
    (findFxFeedPin "ecb_2018_01_18_csv").map (fun p => (p.rateRon4, p.rateDay)) =
      some (ecb2018Jan18EurRon4, ymd 2018 1 18) ∧
    (findFxFeedPin "ecb_2018_01_18_sdmx_xml").map (fun p => (p.rateRon4, p.rateDay)) =
      some (ecb2018Jan18EurRon4, ymd 2018 1 18) ∧
    85000 * ecb2018Jan18EurRon4 = 3950800000 ∧
    85000 * ecb2018Jan18EurRon4 - 395000 * 10000 = 800000 ∧
    (findFxFeedPin "bnr_2025_annual_eur_xml").map (fun p => (p.rateRon4, p.rateDay)) =
      some (bnr2025CloseEurRon4, ymd 2025 12 31) ∧
    100000 * bnr2025CloseEurRon4 = 5098500000 := by
  decide +kernel

/-- Strict chronological ordering of the `Legea nr. 161/2026` statutory milestones. -/
theorem legea161_timeline_ordered :
    legea161RefundWindowStart < legea161PublishedDay ∧
    legea161PublishedDay < legea161EntryIntoForceDay ∧
    legea161EntryIntoForceDay < legea161HousingVatEndDay ∧
    legea161HousingVatEndDay < legea161MunicipalityVatEndDay ∧
    legea161PublishedDay + 3 = legea161EntryIntoForceDay ∧
    legea161MunicipalityVatEndDay = legea161RefundClaimStart := by
  decide +kernel

/-- `Legea nr. 239/2025 Art. XIII(1)(a)` scheduled `Art. 45(24)` to enter into force on `2026-01-01`,
    the exact same day `OUG nr. 89/2025 Art. VI pct. 1` & `Art. VIII(1)` repealed it (never operative!). -/
theorem art45_24_commencement_coincides_with_repeal :
    art45_24ScheduledStartDay = art45_24EffectiveEliminationDay := rfl

end RoFiscal.Corpus.BatchAProvenance
