-- ABOUTME: Cryptographic SHA-256 provenance pins for Batch B primary legislative acts, Title VIII annexes, and the INS 2026 CPI series.
-- ABOUTME: Grounds payroll slices, meal voucher caps, Title VIII crisis dates/rates, and exact INS CPI indexation in verified primary-source digests.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model

namespace RoFiscal.Corpus.BatchBProvenance

open RoFiscal.Core

/-!
## 1. Cryptographic Pin Record Types

All SHA-256 digests below are copied verbatim from `data/processed/batch_b_acts.json`:
- 19 newly downloaded official Batch B acts (11 Title VIII / Ministry of Finance acts & tables +
  8 payroll, meal-voucher, personal-deduction, and Title X construction-tax acts)
- 2 Title VIII statutory annexes (`title8_anexa_1` and `title8_anexa_2`) pinned by exact byte spans
  inside `data/raw/legislatie_just_ro_171282.html`
- 1 canonical 24-month INS IPC series (`ins_cpi_2026`, backed by 24 official monthly HTML files)

Note: External SHA-256 verification against raw files on disk is enforced by `scripts/legislative_ci.py`;
the Lean theorems below prove internal digest well-formedness, uniqueness, chronological order, and
exact arithmetic consequences inside the Lean 4 kernel.
-/

/-- Pinned provenance record for a standalone Batch B primary legislative act or official MF table. -/
structure BatchBActPin where
  actId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  keyExtractSha256Hex : String
  rawSha256 : Nat
  keyExtractSha256 : Nat
deriving DecidableEq, Repr

/-- Pinned byte-span provenance record for a Fiscal Code Title VIII statutory annex inside the Portalul Legislativ HTML snapshot. -/
structure AnnexSpanPin where
  annexId : String
  domId : String
  byteStart : Nat
  byteEnd : Nat
  rawSpanSha256Hex : String
  textSha256Hex : String
  rawSpanSha256 : Nat
  textSha256 : Nat
deriving DecidableEq, Repr

/-!
## 2. Pinned Batch B Primary Legislative Acts & MF Tables (19 Acts)
-/

def batchBActPins : List BatchBActPin := [
  { actId := "oug_19_2026"
    label := "OUG nr. 19/2026 (MO nr. 237/2026-03-26)"
    relRawPath := "data/raw/batch_b/oug_19_2026.pdf"
    rawSha256Hex := "cd2506c91eb2453deebdc6147f84c9483045e0661c5ce5224bed94077200a8c4"
    keyExtractSha256Hex := "9d018a5a220fbf1fb646297f39e04c5f02ea6169899fe1a6cc7b6573b2dd7fec"
    rawSha256 := 0xcd2506c91eb2453deebdc6147f84c9483045e0661c5ce5224bed94077200a8c4
    keyExtractSha256 := 0x9d018a5a220fbf1fb646297f39e04c5f02ea6169899fe1a6cc7b6573b2dd7fec },
  { actId := "oug_24_2026"
    label := "OUG nr. 24/2026 (MO nr. 272/2026-04-03)"
    relRawPath := "data/raw/batch_b/oug_24_2026.pdf"
    rawSha256Hex := "6f2c6a733118506ad5c75627b0892230ec1c49fe6fae5ef8527e346e07740d87"
    keyExtractSha256Hex := "64ffcd69f61f48ec1b0f9fe0b374ce54d058367c87b5b7ad7e39c585f0d6374b"
    rawSha256 := 0x6f2c6a733118506ad5c75627b0892230ec1c49fe6fae5ef8527e346e07740d87
    keyExtractSha256 := 0x64ffcd69f61f48ec1b0f9fe0b374ce54d058367c87b5b7ad7e39c585f0d6374b },
  { actId := "legea_162_2026"
    label := "Legea nr. 162/2026 (MO nr. 642/2026-08-04)"
    relRawPath := "data/raw/batch_b/legea_162_2026.pdf"
    rawSha256Hex := "e03010a163dfa3b3b235709a4e5350420eece9b474a539638fcf1b71dc806ff0"
    keyExtractSha256Hex := "7c1b420561864f534dd7633038a33ad9a29b913ad3973158ea8efd2e081b8908"
    rawSha256 := 0xe03010a163dfa3b3b235709a4e5350420eece9b474a539638fcf1b71dc806ff0
    keyExtractSha256 := 0x7c1b420561864f534dd7633038a33ad9a29b913ad3973158ea8efd2e081b8908 },
  { actId := "hg_937_2026"
    label := "HG nr. 937/2026 (MO nr. 911/2026-10-30)"
    relRawPath := "data/raw/batch_b/hg_937_2026.pdf"
    rawSha256Hex := "8a7c0b675ee1ffd5e0dcab6b3afedeb2d8eb9beff1955f1e4016d2b62dca6214"
    keyExtractSha256Hex := "316993a677a566a44aa02b2fa8d9a4d25b81010ba039885b3e6e8d1425620d42"
    rawSha256 := 0x8a7c0b675ee1ffd5e0dcab6b3afedeb2d8eb9beff1955f1e4016d2b62dca6214
    keyExtractSha256 := 0x316993a677a566a44aa02b2fa8d9a4d25b81010ba039885b3e6e8d1425620d42 },
  { actId := "oug_68_2025"
    label := "OUG nr. 68/2025 (MO nr. 1132/2025-12-08)"
    relRawPath := "data/raw/batch_b/oug_68_2025.pdf"
    rawSha256Hex := "56ebd4eaef0b82622e22084ca39e8f2d0dc03d195e978d68eba32888fe69189e"
    keyExtractSha256Hex := "58e992246722b7c6006534dac9e61b90f2b67b27b6569e359adf7e7b37d4c89e"
    rawSha256 := 0x56ebd4eaef0b82622e22084ca39e8f2d0dc03d195e978d68eba32888fe69189e
    keyExtractSha256 := 0x58e992246722b7c6006534dac9e61b90f2b67b27b6569e359adf7e7b37d4c89e },
  { actId := "omf_377_2026"
    label := "OMF nr. 377/2026 (MO nr. 252/2026-03-31)"
    relRawPath := "data/raw/batch_b/omf_377_2026.pdf"
    rawSha256Hex := "61a3a1a7a95dc1d7e723b9127ce31dee3d60dbd3a8c9e38b81e11685e9eee30b"
    keyExtractSha256Hex := "614e1c38ca684d9f2f63b1e3485816a6b646059486e8d1a0380a6d9aa6f97748"
    rawSha256 := 0x61a3a1a7a95dc1d7e723b9127ce31dee3d60dbd3a8c9e38b81e11685e9eee30b
    keyExtractSha256 := 0x614e1c38ca684d9f2f63b1e3485816a6b646059486e8d1a0380a6d9aa6f97748 },
  { actId := "mf_tabel1_09012026"
    label := "MF Tabel nr. 1 Accize armonizate 2026-01-01 (tabel1_09012026.pdf)"
    relRawPath := "data/raw/batch_b/mf_tabel1_09012026.pdf"
    rawSha256Hex := "927e199639744fc597b9437f6386ada60b7b3e0c33d6c2ceeaafd2257c70f2b2"
    keyExtractSha256Hex := "fd1f4c9140177d833348f377ccea09da4679f14570078839b9df515419c8f6cc"
    rawSha256 := 0x927e199639744fc597b9437f6386ada60b7b3e0c33d6c2ceeaafd2257c70f2b2
    keyExtractSha256 := 0xfd1f4c9140177d833348f377ccea09da4679f14570078839b9df515419c8f6cc },
  { actId := "mf_tabel2_09012026"
    label := "MF Tabel nr. 2 Accize nearmonizate 2026-01-01..03-31 (tabel2_09012026.pdf)"
    relRawPath := "data/raw/batch_b/mf_tabel2_09012026.pdf"
    rawSha256Hex := "44dfe302cb995d9dea66f40f02d618bbc7616d3504c11f1cc141ca468098216a"
    keyExtractSha256Hex := "1b5f815f33eb0d925b862e292d593ee5d4202e077f32d697b6c4fe99a226a0f8"
    rawSha256 := 0x44dfe302cb995d9dea66f40f02d618bbc7616d3504c11f1cc141ca468098216a
    keyExtractSha256 := 0x1b5f815f33eb0d925b862e292d593ee5d4202e077f32d697b6c4fe99a226a0f8 },
  { actId := "mf_tabel3_09012026"
    label := "MF Tabel nr. 3 Tutun prelucrat 2026-04-01 (tabel3_09012026.pdf)"
    relRawPath := "data/raw/batch_b/mf_tabel3_09012026.pdf"
    rawSha256Hex := "5428752f5ba7a090ed8358ff561afe427da1344803a45eee08ed51b0ded524c7"
    keyExtractSha256Hex := "63d9d5e791463c38c5e88ba103b6b8d132a2311f7ff1c8995ae02619d9447e16"
    rawSha256 := 0x5428752f5ba7a090ed8358ff561afe427da1344803a45eee08ed51b0ded524c7
    keyExtractSha256 := 0x63d9d5e791463c38c5e88ba103b6b8d132a2311f7ff1c8995ae02619d9447e16 },
  { actId := "mf_tabel4_09012026"
    label := "MF Tabel nr. 4 Accize nearmonizate 2026-04-01 (tabel4_09012026.pdf)"
    relRawPath := "data/raw/batch_b/mf_tabel4_09012026.pdf"
    rawSha256Hex := "2f355d7c55c200d44bc067412c03afe8595a35dfd5cb3b9d92c68ad8a4f7f802"
    keyExtractSha256Hex := "a206e7e3ef95e921a9424fda93d0b3d76773c27203bfe324b9d3b9e3ec40835d"
    rawSha256 := 0x2f355d7c55c200d44bc067412c03afe8595a35dfd5cb3b9d92c68ad8a4f7f802
    keyExtractSha256 := 0xa206e7e3ef95e921a9424fda93d0b3d76773c27203bfe324b9d3b9e3ec40835d },
  { actId := "mf_regim_accize_2026"
    label := "MF Portal Regim Accize 2026 (Legea 162/2026 publicatii bilunare)"
    relRawPath := "data/raw/batch_b/mf_regim_accize.html"
    rawSha256Hex := "576eda84496d9d8a64beeda863822b0cc04c30f421c6c1763372d2bc7972666e"
    keyExtractSha256Hex := "f36aca23e6ee65de20eb0bc7dcaf4c474eba71fbd3f24ef18e0bd31e0e8b19ed"
    rawSha256 := 0x576eda84496d9d8a64beeda863822b0cc04c30f421c6c1763372d2bc7972666e
    keyExtractSha256 := 0xf36aca23e6ee65de20eb0bc7dcaf4c474eba71fbd3f24ef18e0bd31e0e8b19ed },
  { actId := "legea_165_2018"
    label := "Legea nr. 165/2018 (Bilete de valoare, consolidata 2026)"
    relRawPath := "data/raw/batch_b/legea_165_2018_304332.html"
    rawSha256Hex := "a656f0b351f428e4b26befa72bc64b1243788bce5e9412f61ecb05faade1fbd7"
    keyExtractSha256Hex := "8c4ffa9f3edc4d3ffa89504b7a492f394c4cc4f247097f72fe30b58f4e91c37c"
    rawSha256 := 0xa656f0b351f428e4b26befa72bc64b1243788bce5e9412f61ecb05faade1fbd7
    keyExtractSha256 := 0x8c4ffa9f3edc4d3ffa89504b7a492f394c4cc4f247097f72fe30b58f4e91c37c },
  { actId := "omf_4679_2024"
    label := "OMF nr. 4.679/2024 & OMMSS nr. 2.024/2024 (MO nr. 956/2024-09-24)"
    relRawPath := "data/raw/batch_b/omf_4679_2024.pdf"
    rawSha256Hex := "6039b5364cd82eda420422c871900c8464a1afffd51f67cdd1305dfbd54409ab"
    keyExtractSha256Hex := "a47f5c7499646c02f16c2b17f94773618bc9243b34c8a93c870f285b3a32fe15"
    rawSha256 := 0x6039b5364cd82eda420422c871900c8464a1afffd51f67cdd1305dfbd54409ab
    keyExtractSha256 := 0xa47f5c7499646c02f16c2b17f94773618bc9243b34c8a93c870f285b3a32fe15 },
  { actId := "omf_484_280_2025"
    label := "OMF nr. 484/2025 & OMMFTSS nr. 280/2025 (MO nr. 276/2025-03-28)"
    relRawPath := "data/raw/batch_b/omf_484_280_2025_295977.html"
    rawSha256Hex := "c32a8cacd55e6cf506074ab6f3d9f40e92c8759b552e4b6982573492a953af99"
    keyExtractSha256Hex := "a5647fb2e445b5eb9cd3cb46fbdd3dfff64aa60204a8bd4990999e4e47e62536"
    rawSha256 := 0xc32a8cacd55e6cf506074ab6f3d9f40e92c8759b552e4b6982573492a953af99
    keyExtractSha256 := 0xa5647fb2e445b5eb9cd3cb46fbdd3dfff64aa60204a8bd4990999e4e47e62536 },
  { actId := "legea_201_2025"
    label := "Legea nr. 201/2025 (MO nr. 1106/2025-11-28)"
    relRawPath := "data/raw/batch_b/legea_201_2025_304840.html"
    rawSha256Hex := "841939435920932298e43b64cf73af6d89dd11fecb333a1e31af3b3fdd8d407c"
    keyExtractSha256Hex := "247c50230e36346396739a5e5c40415f637f1aae203b9134b7258170973fab2b"
    rawSha256 := 0x841939435920932298e43b64cf73af6d89dd11fecb333a1e31af3b3fdd8d407c
    keyExtractSha256 := 0x247c50230e36346396739a5e5c40415f637f1aae203b9134b7258170973fab2b },
  { actId := "omf_1254_1188_2026"
    label := "OMF nr. 1.254/2026 & OMMFTSS nr. 1.188/2026 (MO nr. 830/2026-09-30)"
    relRawPath := "data/raw/batch_b/omf_1254_1188_2026.pdf"
    rawSha256Hex := "8671e3b817a2304765181c67820742fe7dfe2941c943ffe72112f9d144b0e39a"
    keyExtractSha256Hex := "e0b9634c5996b2136132d11b7aa48371c1e467a9ac93493245d875b07cf8cc5a"
    rawSha256 := 0x8671e3b817a2304765181c67820742fe7dfe2941c943ffe72112f9d144b0e39a
    keyExtractSha256 := 0xe0b9634c5996b2136132d11b7aa48371c1e467a9ac93493245d875b07cf8cc5a },
  { actId := "oug_93_2023"
    label := "OUG nr. 93/2023 (MO nr. 993/2023-11-01)"
    relRawPath := "data/raw/batch_b/oug_93_2023.pdf"
    rawSha256Hex := "95f4e48303616de840d1f3b2d9498cf876518200c0eea5db24414bb8f959516f"
    keyExtractSha256Hex := "849bd2f294e518a80a7a6110be484bfd9e2cee0b8f9973bf1261f362ab56c83f"
    rawSha256 := 0x95f4e48303616de840d1f3b2d9498cf876518200c0eea5db24414bb8f959516f
    keyExtractSha256 := 0x849bd2f294e518a80a7a6110be484bfd9e2cee0b8f9973bf1261f362ab56c83f },
  { actId := "og_16_2022"
    label := "OG nr. 16/2022 (MO nr. 716/2022-07-15)"
    relRawPath := "data/raw/batch_b/og_16_2022.pdf"
    rawSha256Hex := "c051061fe5f80bcf291a477549a631d7484dd64c4f148d4f3ec7d8e7616f3cde"
    keyExtractSha256Hex := "bb9707c1b6aa245f896f5ed1f4b37b8ba3cc537cf9c409cf02ea6cfd94850e9b"
    rawSha256 := 0xc051061fe5f80bcf291a477549a631d7484dd64c4f148d4f3ec7d8e7616f3cde
    keyExtractSha256 := 0xbb9707c1b6aa245f896f5ed1f4b37b8ba3cc537cf9c409cf02ea6cfd94850e9b },
  { actId := "oug_21_2025"
    label := "OUG nr. 21/2025 (MO nr. 300/2025-04-04)"
    relRawPath := "data/raw/batch_b/oug_21_2025.pdf"
    rawSha256Hex := "c5931d67005c92d9c25b29a6c92ccd22bff83363afe7489809cb7f79e4a05941"
    keyExtractSha256Hex := "e524fde2d51d25b5d430abd7993be1fc8826af951c3685c58b08e427cdc40be9"
    rawSha256 := 0xc5931d67005c92d9c25b29a6c92ccd22bff83363afe7489809cb7f79e4a05941
    keyExtractSha256 := 0xe524fde2d51d25b5d430abd7993be1fc8826af951c3685c58b08e427cdc40be9 }
]

/-!
## 3. Pinned Fiscal Code Title VIII Annex Byte Spans (2 Annexes)
-/

def title8AnnexPins : List AnnexSpanPin := [
  { annexId := "title8_anexa_1"
    domId := "id_anxA1000506249"
    byteStart := 6841665
    byteEnd := 6891821
    rawSpanSha256Hex := "5c4c101165658ca3fbdadabb97f57898538e210907f328feab305c866b30a334"
    textSha256Hex := "220c933dcbffc4cd71e979258bb472bf65991eb89f56646989cfa2c9c7abc148"
    rawSpanSha256 := 0x5c4c101165658ca3fbdadabb97f57898538e210907f328feab305c866b30a334
    textSha256 := 0x220c933dcbffc4cd71e979258bb472bf65991eb89f56646989cfa2c9c7abc148 },
  { annexId := "title8_anexa_2"
    domId := "id_anxA1000507161"
    byteStart := 6891821
    byteEnd := 6903856
    rawSpanSha256Hex := "263e60e36c36f710ee6eba012ea798dfbbb7e390f02d35963c94cde53a8e60da"
    textSha256Hex := "d8533a2571a86e79c21ea2e540ca86a8bb9f7346aa23b7e260125a4584121831"
    rawSpanSha256 := 0x263e60e36c36f710ee6eba012ea798dfbbb7e390f02d35963c94cde53a8e60da
    textSha256 := 0xd8533a2571a86e79c21ea2e540ca86a8bb9f7346aa23b7e260125a4584121831 }
]

/-!
## 4. Pinned INS 2026 Monthly IPC Series (24 Official Monthly Files)
-/

/-- Canonical `normalize_v1` SHA-256 hex digest of the 24-month INS IPC TOTAL series (Oct 2014–Sep 2015 vs Oct 2024–Sep 2025). -/
def insCpi2026SeriesSha256Hex : String :=
  "50698c5dc41b73d9920f34e4daa90ecc129519e4c1420e683ff3327ae43b2a93"

/-- Canonical 256-bit `Nat` digest of the 24-month INS IPC TOTAL series. -/
def insCpi2026SeriesSha256 : Nat :=
  0x50698c5dc41b73d9920f34e4daa90ecc129519e4c1420e683ff3327ae43b2a93

/-- Exact sum (scaled ×100) of the 12 reference months Oct 2014–Sep 2015 (`4,878,165.35`). -/
def insCpi2026RefSum100 : Nat := 487816535

/-- Exact sum (scaled ×100) of the 12 current months Oct 2024–Sep 2025 (`7,903,617.62`). -/
def insCpi2026CurSum100 : Nat := 790361762

/-- Exact 2026 Art. 342(1),(3),(4) CPI indexation factor in basis points (`16202` = `1.6202`, i.e. `162.02%`). -/
def insCpi2026FactorBps : Nat := 16202

/-!
## 5. Grounded Statutory Constants Derived from Pinned Batch B & Batch A Primary Sources
-/

/-- 2025 non-taxable / non-contributory minimum-wage slice (`OUG nr. 156/2024`, Art. LXVI(1)): `300.00 RON`. -/
def oug156NonTaxableSlice2025Bani : Nat := 30000

/-- H1 2026 (Jan–Jun 2026) non-taxable / non-contributory minimum-wage slice (`OUG nr. 89/2025`, Art. III(1)): `300.00 RON`. -/
def oug89NonTaxableSliceH1_2026Bani : Nat := 30000

/-- H2 2026 (Jul–Dec 2026) non-taxable / non-contributory minimum-wage slice (`OUG nr. 89/2025`, Art. III(1)): `200.00 RON`. -/
def oug89NonTaxableSliceH2_2026Bani : Nat := 20000

/-- 2025 gross monthly salary cap (excl. meal/holiday vouchers & food allowance) for the 300-lei slice (`OUG nr. 156/2024`, Art. LXVI(1)(b)): `4,300.00 RON`. -/
def oug156GrossCap2025Bani : Nat := 430000

/-- H1 2026 gross monthly salary cap for the 300-lei slice (`OUG nr. 89/2025`, Art. III(1)(b)): `4,300.00 RON`. -/
def oug89GrossCapH1_2026Bani : Nat := 430000

/-- H2 2026 gross monthly salary cap for the 200-lei slice (`OUG nr. 89/2025`, Art. III(1)(b)): `4,600.00 RON`. -/
def oug89GrossCapH2_2026Bani : Nat := 460000

/-- Construction sector statutory gross minimum wage effective 2025-01-01 (`OUG nr. 156/2024`, Art. LXIX(1)): `4,582.00 RON`. -/
def constructionMinWage2025Bani : Nat := 458200

/-- Agriculture & food industry statutory gross minimum wage effective 2025-01-01 (`OUG nr. 156/2024`, Art. LXX(1)): `4,050.00 RON`. -/
def agriFoodMinWage2025Bani : Nat := 405000

/-- Meal voucher maximum nominal value effective Oct 2024–Mar 2025 (`OMF nr. 4.679/2024` & `OMMSS nr. 2.024/2024`): `40.04 RON`. -/
def mealVoucherCapOmf4679Bani : Nat := 4004

/-- Effective start date of the `40.04 RON` meal voucher cap (`2024-10-01`). -/
def mealVoucherCapOmf4679StartDay : Day := ymd 2024 10 1

/-- Meal voucher maximum nominal value effective Apr–Oct 2025 (`OMF nr. 484/2025` & `OMMFTSS nr. 280/2025`): `40.18 RON`. -/
def mealVoucherCapOmf484Bani : Nat := 4018

/-- Effective start date of the `40.18 RON` meal voucher cap (`2025-04-01`). -/
def mealVoucherCapOmf484StartDay : Day := ymd 2025 4 1

/-- Meal voucher maximum nominal value effective Nov 2025–Sep 2026 (`Legea nr. 201/2025` amending `Legea nr. 165/2018` Art. 14): `45.00 RON`. -/
def mealVoucherCapLegea201Bani : Nat := 4500

/-- Effective entitlement month start date of the `45.00 RON` meal voucher cap under `Legea nr. 201/2025` (`2025-11-01`). -/
def mealVoucherCapLegea201StartDay : Day := ymd 2025 11 1

/-- Meal voucher maximum nominal value confirmed for Oct 2026–Mar 2027 (`OMF nr. 1.254/2026` & `OMMFTSS nr. 1.188/2026`): `45.00 RON`. -/
def mealVoucherCapOmf1254Bani : Nat := 4500

/-- Effective start date of the `OMF nr. 1.254/2026` meal voucher cap confirmation (`2026-10-01`). -/
def mealVoucherCapOmf1254StartDay : Day := ymd 2026 10 1

/-- First day of temporary diesel excise reduction (`-300 lei/1,000L`) under `OUG nr. 24/2026` Art. 1 (`2026-04-07`). -/
def oug24DieselStartDay : Day := ymd 2026 4 7

/-- Final inclusive day of the `OUG nr. 19/2026` / `OUG nr. 24/2026` fuel crisis period (`2026-06-30`). -/
def oug24DieselEndDay : Day := ymd 2026 6 30

/-- First half-month application segment start under `Legea nr. 162/2026` Art. 8(4)–(5) (`2026-08-16`). -/
def legea162FirstSegmentDay : Day := ymd 2026 8 16

/-- Extended end date of the `Legea nr. 162/2026` fuel crisis period under `HG nr. 937/2026` Articol unic (`2027-02-01`). -/
def hg937ExtendedEndDay : Day := ymd 2027 2 1

/-- Specific cigarette excise effective 2026-04-01 (`OMF nr. 377/2026`, Art. 1): `584.025 lei / 1,000 cigarettes` (milli-lei). -/
def omf377SpecificCigaretteMilliLei : Nat := 584025

/-- Annex 2 nr. crt. 7 chewing & nasal tobacco excise rate for 2025 (`OUG nr. 68/2025` Art. I pct. 20, effective 2025-12-15): `1,172.45 lei/kg`. -/
def annex2Row7Chewing2025Bani : Nat := 117245

/-- Annex 2 nr. crt. 7 chewing & nasal tobacco excise rate from 2026-04-01 (`OUG nr. 68/2025` Art. I pct. 20 & `MF Tabel nr. 4`): `1,198.28 lei/kg`. -/
def annex2Row7Chewing2026Bani : Nat := 119828

/-!
## 6. Helper Predicates & Kernel-Proved Invariants
-/

/-- Executable uniqueness checker for `List String` in Core Lean. -/
def uniqueStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueStrings xs

/-- Executable uniqueness checker for `List Nat` in Core Lean. -/
def uniqueNats : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueNats xs

/-- Lookup a Batch B act pin by exact `actId`. -/
def findBatchBActPin (id : String) : Option BatchBActPin :=
  batchBActPins.find? (fun p => p.actId == id)

/-- Lookup a Title VIII annex pin by exact `annexId`. -/
def findTitle8AnnexPin (id : String) : Option AnnexSpanPin :=
  title8AnnexPins.find? (fun p => p.annexId == id)

/-- All 43 pinned SHA-256 hex digests across Batch B acts (38), Title VIII annexes (4), and INS CPI 2026 (1). -/
def batchBAllPinHexDigests : List String :=
  (batchBActPins.flatMap (fun p => [p.rawSha256Hex, p.keyExtractSha256Hex])) ++
  (title8AnnexPins.flatMap (fun a => [a.rawSpanSha256Hex, a.textSha256Hex])) ++
  [insCpi2026SeriesSha256Hex]

/-- All 43 pinned 256-bit `Nat` digests across Batch B acts (38), Title VIII annexes (4), and INS CPI 2026 (1). -/
def batchBAllPinNatDigests : List Nat :=
  (batchBActPins.flatMap (fun p => [p.rawSha256, p.keyExtractSha256])) ++
  (title8AnnexPins.flatMap (fun a => [a.rawSpanSha256, a.textSha256])) ++
  [insCpi2026SeriesSha256]

/-- All 19 newly downloaded official Batch B acts are pinned. -/
theorem batchBActPins_count : batchBActPins.length = 19 := by
  decide +kernel

/-- Both Title VIII statutory annexes (`Anexa nr. 1` and `Anexa nr. 2`) are pinned. -/
theorem title8AnnexPins_count : title8AnnexPins.length = 2 := by
  decide +kernel

/-- Every Batch B act pin has 64-character hex digests, nonzero 256-bit `Nat` digests, and unique `actId`s and `relRawPath`s. -/
theorem batchB_pins_wellformed :
    batchBActPins.length = 19 ∧
    batchBActPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      p.keyExtractSha256Hex.length == 64 &&
      decide (0 < p.rawSha256) &&
      decide (0 < p.keyExtractSha256)) = true ∧
    uniqueStrings (batchBActPins.map (·.actId)) = true ∧
    uniqueStrings (batchBActPins.map (·.relRawPath)) = true := by
  decide +kernel

/-- Both Title VIII annex pins have non-empty contiguous byte spans, 64-char hex digests, nonzero `Nat` digests, and unique `annexId`/`domId`. -/
theorem title8_annex_pins_wellformed :
    title8AnnexPins.length = 2 ∧
    title8AnnexPins.all (fun a =>
      decide (a.byteStart < a.byteEnd) &&
      a.rawSpanSha256Hex.length == 64 &&
      a.textSha256Hex.length == 64 &&
      decide (0 < a.rawSpanSha256) &&
      decide (0 < a.textSha256)) = true ∧
    uniqueStrings (title8AnnexPins.map (·.annexId)) = true ∧
    uniqueStrings (title8AnnexPins.map (·.domId)) = true ∧
    (findTitle8AnnexPin "title8_anexa_1").map (·.byteEnd) =
      (findTitle8AnnexPin "title8_anexa_2").map (·.byteStart) := by
  decide +kernel

/-- Exact kernel proof that the 24-month INS IPC ratio `790361762 / 487816535` rounds half-up to `16202` bps (`1.6202`),
    verified by both exact half-up integer division and exact cross-multiplied half-open rounding bracket. -/
theorem ins_cpi_2026_exact_ratio_verified :
    insCpi2026SeriesSha256Hex.length = 64 ∧
    0 < insCpi2026SeriesSha256 ∧
    (insCpi2026CurSum100 * 10000 * 2 + insCpi2026RefSum100) / (2 * insCpi2026RefSum100) = insCpi2026FactorBps ∧
    (2 * insCpi2026FactorBps - 1) * insCpi2026RefSum100 ≤ 2 * (insCpi2026CurSum100 * 10000) ∧
    2 * (insCpi2026CurSum100 * 10000) < (2 * insCpi2026FactorBps + 1) * insCpi2026RefSum100 := by
  decide +kernel

/-- All 43 SHA-256 digests pinned across Batch B (19 acts × 2 + 2 annexes × 2 + 1 INS CPI series) are pairwise distinct. -/
theorem batchB_all_pin_digests_distinct :
    batchBAllPinHexDigests.length = 43 ∧
    batchBAllPinNatDigests.length = 43 ∧
    uniqueStrings batchBAllPinHexDigests = true ∧
    uniqueNats batchBAllPinNatDigests = true := by
  decide +kernel

/-- Chronological and monotonic ordering of statutory meal voucher caps (`40.04 -> 40.18 -> 45.00 -> 45.00 RON`). -/
theorem meal_voucher_caps_ordered :
    mealVoucherCapOmf4679StartDay < mealVoucherCapOmf484StartDay ∧
    mealVoucherCapOmf484StartDay < mealVoucherCapLegea201StartDay ∧
    mealVoucherCapLegea201StartDay < mealVoucherCapOmf1254StartDay ∧
    mealVoucherCapOmf4679Bani < mealVoucherCapOmf484Bani ∧
    mealVoucherCapOmf484Bani < mealVoucherCapLegea201Bani ∧
    mealVoucherCapLegea201Bani = mealVoucherCapOmf1254Bani := by
  decide +kernel

/-- Strict chronological ordering of Title VIII 2026–2027 fuel-crisis windows and Annex 2 row 7 progression. -/
theorem title8_crisis_timeline_ordered :
    oug24DieselStartDay < oug24DieselEndDay ∧
    oug24DieselEndDay < legea162FirstSegmentDay ∧
    legea162FirstSegmentDay < hg937ExtendedEndDay ∧
    annex2Row7Chewing2025Bani < annex2Row7Chewing2026Bani := by
  decide +kernel

end RoFiscal.Corpus.BatchBProvenance
