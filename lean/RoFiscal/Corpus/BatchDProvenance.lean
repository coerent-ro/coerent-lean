-- ABOUTME: Cryptographic SHA-256 provenance pins for Batch D primary compliance laws and key computational articles.
-- ABOUTME: Grounds RO e-TVA, cash ceilings, fiscal cash registers, accounting deadlines, entity sizes, disability quota, and OG 2/2001.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model

namespace RoFiscal.Corpus.BatchDProvenance

open RoFiscal.Core

/-!
## 1. Cryptographic Pin Record Types

All SHA-256 digests below are generated directly from `data/processed/batch_d_acts.json`
and `data/processed/batch_d_laws.json` using canonical `normalize_v1` normalization:
- 8 live consolidated `legislatie.just.ro` documents covering all 7 Batch D statutory acts
  (OUG 70/2024 RO e-TVA, Legea 70/2015 cash ceilings, OUG 28/1999 AMEF, Legea 82/1991 accounting,
  OMFP 1802/2014 Ordin + Reglementari contabile Annex, Legea 448/2006 disability protection,
  and OG 2/2001 contraventions)
- 1 supporting historical snapshot (`OUG 70/2024` as consolidated on `2025-09-01`, doc `301685`),
  pinning the verbatim pre-repeal texts of Arts. 5, 7, 8, and 16 prior to `OUG 89/2025` (2026-01-01)
  and `OUG 13/2026` (2026-03-09)
- 39 individual key computational article/point SHA-256 digests
-/

/-- Pinned provenance record for a Batch D `legislatie.just.ro` document (`batch_d_laws.json`). -/
structure BatchDLawPin where
  actId : String
  docId : String
  label : String
  consolidatedAsOf : String
  relRawPath : String
  rawSha256Hex : String
  keyExtractSha256Hex : String
  rawSha256 : Nat
  keyExtractSha256 : Nat
deriving DecidableEq, Repr

/-- Pinned `normalize_v1` SHA-256 digest for an individual Batch D computational article or accounting point. -/
structure BatchDArticlePin where
  pinId : String
  actId : String
  docId : String
  desig : String
  domId : String
  repealed : Bool
  textSha256Hex : String
  textSha256 : Nat
deriving DecidableEq, Repr

/-!
## 2. Pinned Batch D Primary & Historical Snapshot Documents (9 Documents / 7 Statutory Acts)
-/

def batchDLawPins : List BatchDLawPin := [
  { actId := "oug_70_2024_etva"
    docId := "284214"
    label := "OUG nr. 70/2024 (RO e-TVA, live 2026-03-09, doc 284214)"
    consolidatedAsOf := "2026-03-09"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_284214_oug_70_2024_etva.html"
    rawSha256Hex := "5a47d2e534d3ae2f1531600f2b80c926f2d88e40d84c6366e9c68f20fc72177b"
    keyExtractSha256Hex := "0f06b034ebec96dfadd12904a580dd656b7f3b34d6dfd7672d1cb92fc9c25034"
    rawSha256 := 0x5a47d2e534d3ae2f1531600f2b80c926f2d88e40d84c6366e9c68f20fc72177b
    keyExtractSha256 := 0x0f06b034ebec96dfadd12904a580dd656b7f3b34d6dfd7672d1cb92fc9c25034 },
  { actId := "oug_70_2024_etva_hist_2025_09_01"
    docId := "301685"
    label := "OUG nr. 70/2024 (RO e-TVA historical 2025-09-01, doc 301685)"
    consolidatedAsOf := "2025-09-01"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_301685_oug_70_2024_etva_2025_09_01.html"
    rawSha256Hex := "20c076790ae67cd1e3567ae4ee425e53081af88f8d9f67c0913e85fe804e1d26"
    keyExtractSha256Hex := "92d14bfd22a47f7759c4a765b4bcc66029c8183fa272ec027b881dd116898d2f"
    rawSha256 := 0x20c076790ae67cd1e3567ae4ee425e53081af88f8d9f67c0913e85fe804e1d26
    keyExtractSha256 := 0x92d14bfd22a47f7759c4a765b4bcc66029c8183fa272ec027b881dd116898d2f },
  { actId := "legea_70_2015_numerar"
    docId := "167088"
    label := "Legea nr. 70/2015 (Cash operations, doc 167088)"
    consolidatedAsOf := "2026-01-01"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_167088_legea_70_2015_numerar.html"
    rawSha256Hex := "e7f1095a795a151d2abc7e9745b3792c5a2bf0424b8074e88b5b8ab5c95d141a"
    keyExtractSha256Hex := "622d49fcc5e8923d3f4e826e8130dac1d87e5954959b5dea4acd43d91a7735e2"
    rawSha256 := 0xe7f1095a795a151d2abc7e9745b3792c5a2bf0424b8074e88b5b8ab5c95d141a
    keyExtractSha256 := 0x622d49fcc5e8923d3f4e826e8130dac1d87e5954959b5dea4acd43d91a7735e2 },
  { actId := "oug_28_1999_amef"
    docId := "58763"
    label := "OUG nr. 28/1999 (R) (AMEF cash registers, doc 58763)"
    consolidatedAsOf := "2026-10-30"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_58763_oug_28_1999_amef.html"
    rawSha256Hex := "985ae336a444e5281d8049925e8fd60ac1e32db199d1af427e3066bfd48a476c"
    keyExtractSha256Hex := "e2dedf446f31a2edd15e76ce72d238f63c7cb6118f4e02e8e84f432f4cf9dc3a"
    rawSha256 := 0x985ae336a444e5281d8049925e8fd60ac1e32db199d1af427e3066bfd48a476c
    keyExtractSha256 := 0xe2dedf446f31a2edd15e76ce72d238f63c7cb6118f4e02e8e84f432f4cf9dc3a },
  { actId := "legea_82_1991_contabilitate"
    docId := "94309"
    label := "Legea nr. 82/1991 (R) (Accounting Law, doc 94309)"
    consolidatedAsOf := "2025-02-04"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_94309_legea_82_1991_contabilitate.html"
    rawSha256Hex := "837456fe4bf34a8de8a9a54bad5a78e9295dfa2833b37d0d68e2ac0e39dc2fe6"
    keyExtractSha256Hex := "fdf809969c1c58fefb5a93b9087d709e9a7f6576d47b8843fa8b8d7d53da1c68"
    rawSha256 := 0x837456fe4bf34a8de8a9a54bad5a78e9295dfa2833b37d0d68e2ac0e39dc2fe6
    keyExtractSha256 := 0xfdf809969c1c58fefb5a93b9087d709e9a7f6576d47b8843fa8b8d7d53da1c68 },
  { actId := "omfp_1802_2014_ordin"
    docId := "164320"
    label := "OMFP nr. 1802/2014 (Ordin, doc 164320)"
    consolidatedAsOf := "2026-10-13"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_164320_omfp_1802_2014_ordin.html"
    rawSha256Hex := "0282df233455f4ac1ea005f9cb94f7610bef3ce9719347634cacba5b52da87bd"
    keyExtractSha256Hex := "c097b56d06660db9c3d1a8df9f1356f90782900e3be1e0899f71c349eb354c43"
    rawSha256 := 0x0282df233455f4ac1ea005f9cb94f7610bef3ce9719347634cacba5b52da87bd
    keyExtractSha256 := 0xc097b56d06660db9c3d1a8df9f1356f90782900e3be1e0899f71c349eb354c43 },
  { actId := "omfp_1802_2014_reglementari"
    docId := "164321"
    label := "OMFP nr. 1802/2014 (Reglementări contabile, doc 164321)"
    consolidatedAsOf := "2026-10-13"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_164321_omfp_1802_2014_reglementari.html"
    rawSha256Hex := "02f2f3219cbd24a19500e2fdec092e080af2e6f2eda4c26e16f12bde320a22d8"
    keyExtractSha256Hex := "7995dbde2f12f198e35e93917ab31bc2d0a248925c0c5d2f5f027ef3add691e3"
    rawSha256 := 0x02f2f3219cbd24a19500e2fdec092e080af2e6f2eda4c26e16f12bde320a22d8
    keyExtractSha256 := 0x7995dbde2f12f198e35e93917ab31bc2d0a248925c0c5d2f5f027ef3add691e3 },
  { actId := "legea_448_2006_handicap"
    docId := "88315"
    label := "Legea nr. 448/2006 (R) (Disability protection / Art. 78, doc 88315)"
    consolidatedAsOf := "2026-08-31"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_88315_legea_448_2006_handicap.html"
    rawSha256Hex := "0ba7bee85a158165a90b96064defd598832ffe79e0b3cebca3ea0da3db12fbce"
    keyExtractSha256Hex := "836e3bd4ca9f05eaa88414f37cb43f40f884e67347acf4dfd02f16ac4aade2e5"
    rawSha256 := 0x0ba7bee85a158165a90b96064defd598832ffe79e0b3cebca3ea0da3db12fbce
    keyExtractSha256 := 0x836e3bd4ca9f05eaa88414f37cb43f40f884e67347acf4dfd02f16ac4aade2e5 },
  { actId := "og_2_2001_contraventii"
    docId := "29779"
    label := "OG nr. 2/2001 (Legal regime of contraventions, doc 29779)"
    consolidatedAsOf := "2026-03-27"
    relRawPath := "data/raw/batch_d/legislatie_just_ro_29779_og_2_2001_contraventii.html"
    rawSha256Hex := "cd6c6fe43e23ba3202cc9bf1494b9452db9df9f9d938a5e4b00786b24539dcca"
    keyExtractSha256Hex := "17bf48c38e394974eced8fbee72366744a1c3170964fdfae86cf3643fc107ba6"
    rawSha256 := 0xcd6c6fe43e23ba3202cc9bf1494b9452db9df9f9d938a5e4b00786b24539dcca
    keyExtractSha256 := 0x17bf48c38e394974eced8fbee72366744a1c3170964fdfae86cf3643fc107ba6 }
]

/-!
## 3. Pinned Key Computational Articles & Accounting Points (39 Pins)
-/

/-- Canonical `normalize_v1` SHA-256 hex digest of verbatim `"Abrogat."` repealed article text. -/
def repealedSha256Hex : String := "335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65"

/-- Canonical 256-bit `Nat` SHA-256 digest of verbatim `"Abrogat."` repealed article text. -/
def repealedSha256 : Nat := 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65

def batchDArticlePins : List BatchDArticlePin := [
  { pinId := "oug_70_2024_etva__art_3"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "3"
    domId := "id_artA362"
    repealed := false
    textSha256Hex := "a925fcad57e77470cc1e014a0fc3f79e407481d73337176b0784780bd70b8e09"
    textSha256 := 0xa925fcad57e77470cc1e014a0fc3f79e407481d73337176b0784780bd70b8e09 },
  { pinId := "oug_70_2024_etva__art_4"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "4"
    domId := "id_artA369"
    repealed := false
    textSha256Hex := "bc6e06960e68e7881095a88e8e624a70841f5ed30703635c6a8bf4d1725ab90b"
    textSha256 := 0xbc6e06960e68e7881095a88e8e624a70841f5ed30703635c6a8bf4d1725ab90b },
  { pinId := "oug_70_2024_etva__art_5"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "5"
    domId := "id_artA772"
    repealed := true
    textSha256Hex := "335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65"
    textSha256 := 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65 },
  { pinId := "oug_70_2024_etva__art_7"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "7"
    domId := "id_artA756"
    repealed := true
    textSha256Hex := "335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65"
    textSha256 := 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65 },
  { pinId := "oug_70_2024_etva__art_8"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "8"
    domId := "id_artA775"
    repealed := true
    textSha256Hex := "335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65"
    textSha256 := 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65 },
  { pinId := "oug_70_2024_etva__art_12"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "12"
    domId := "id_artA429"
    repealed := false
    textSha256Hex := "760256978380170117eb7868c54e61269b5021c28818552ca89a42c6d6f64c3c"
    textSha256 := 0x760256978380170117eb7868c54e61269b5021c28818552ca89a42c6d6f64c3c },
  { pinId := "oug_70_2024_etva__art_16"
    actId := "oug_70_2024_etva"
    docId := "284214"
    desig := "16"
    domId := "id_artA778"
    repealed := true
    textSha256Hex := "335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65"
    textSha256 := 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65 },
  { pinId := "oug_70_2024_etva_hist_2025_09_01__art_5"
    actId := "oug_70_2024_etva_hist_2025_09_01"
    docId := "301685"
    desig := "5"
    domId := "id_artA372"
    repealed := false
    textSha256Hex := "9a8378e8742b448a5b64bf47624360e45c857bb19a58400aeca1d5154a5d2eaf"
    textSha256 := 0x9a8378e8742b448a5b64bf47624360e45c857bb19a58400aeca1d5154a5d2eaf },
  { pinId := "oug_70_2024_etva_hist_2025_09_01__art_7"
    actId := "oug_70_2024_etva_hist_2025_09_01"
    docId := "301685"
    desig := "7"
    domId := "id_artA391"
    repealed := false
    textSha256Hex := "0fe388df61b7adda817bb947c1180544dd7bf25ec034306b7c75780f373bf875"
    textSha256 := 0x0fe388df61b7adda817bb947c1180544dd7bf25ec034306b7c75780f373bf875 },
  { pinId := "oug_70_2024_etva_hist_2025_09_01__art_8"
    actId := "oug_70_2024_etva_hist_2025_09_01"
    docId := "301685"
    desig := "8"
    domId := "id_artA395"
    repealed := false
    textSha256Hex := "d570bf50755a067ed15ea39646692ef9530450d53a331bfd9d1dd6df711a4fa8"
    textSha256 := 0xd570bf50755a067ed15ea39646692ef9530450d53a331bfd9d1dd6df711a4fa8 },
  { pinId := "oug_70_2024_etva_hist_2025_09_01__art_16"
    actId := "oug_70_2024_etva_hist_2025_09_01"
    docId := "301685"
    desig := "16"
    domId := "id_artA540"
    repealed := false
    textSha256Hex := "ef7a273c6b09c81c6c921735bf85fa7d5d6eda48f07b077b5ae94b068b33f54f"
    textSha256 := 0xef7a273c6b09c81c6c921735bf85fa7d5d6eda48f07b077b5ae94b068b33f54f },
  { pinId := "legea_70_2015_numerar__art_1"
    actId := "legea_70_2015_numerar"
    docId := "167088"
    desig := "1"
    domId := "id_artA23"
    repealed := false
    textSha256Hex := "46bcc674e3c5b22e57fa38147adeb7a13a099e51a30689d879e396dea12a0005"
    textSha256 := 0x46bcc674e3c5b22e57fa38147adeb7a13a099e51a30689d879e396dea12a0005 },
  { pinId := "legea_70_2015_numerar__art_3"
    actId := "legea_70_2015_numerar"
    docId := "167088"
    desig := "3"
    domId := "id_artA32"
    repealed := false
    textSha256Hex := "55a1bdac41b738e9fd028f87a07b3df8a6100e69fc75d5541c1cf791e55c64cf"
    textSha256 := 0x55a1bdac41b738e9fd028f87a07b3df8a6100e69fc75d5541c1cf791e55c64cf },
  { pinId := "legea_70_2015_numerar__art_4"
    actId := "legea_70_2015_numerar"
    docId := "167088"
    desig := "4"
    domId := "id_artA67227724"
    repealed := false
    textSha256Hex := "86f37b017e5f1a866ec2eb835a3a8248470449ca483da0c3622a63af0497b08d"
    textSha256 := 0x86f37b017e5f1a866ec2eb835a3a8248470449ca483da0c3622a63af0497b08d },
  { pinId := "legea_70_2015_numerar__art_4_2"
    actId := "legea_70_2015_numerar"
    docId := "167088"
    desig := "4^2"
    domId := "id_artA67227240"
    repealed := false
    textSha256Hex := "6094f250288cd10e6ff003db634ca4332ee577108801a261c50e63c9d3cb16f1"
    textSha256 := 0x6094f250288cd10e6ff003db634ca4332ee577108801a261c50e63c9d3cb16f1 },
  { pinId := "legea_70_2015_numerar__art_5"
    actId := "legea_70_2015_numerar"
    docId := "167088"
    desig := "5"
    domId := "id_artA69"
    repealed := false
    textSha256Hex := "449e93161b02dc417bab1f59491d5556b53a8d7e45e17c6d37f49b988d278082"
    textSha256 := 0x449e93161b02dc417bab1f59491d5556b53a8d7e45e17c6d37f49b988d278082 },
  { pinId := "legea_70_2015_numerar__art_12"
    actId := "legea_70_2015_numerar"
    docId := "167088"
    desig := "12"
    domId := "id_artA67227252"
    repealed := false
    textSha256Hex := "fa833b3a88c82551d5807ed7757c932ac094198efb5aaead16112c95675b0a37"
    textSha256 := 0xfa833b3a88c82551d5807ed7757c932ac094198efb5aaead16112c95675b0a37 },
  { pinId := "oug_28_1999_amef__art_1"
    actId := "oug_28_1999_amef"
    docId := "58763"
    desig := "1"
    domId := "id_artA72"
    repealed := false
    textSha256Hex := "6ce4726e79f5ef12627e1b2e8a034d727b220a080e6ab6db25cd9ed427c0ce3b"
    textSha256 := 0x6ce4726e79f5ef12627e1b2e8a034d727b220a080e6ab6db25cd9ed427c0ce3b },
  { pinId := "oug_28_1999_amef__art_3_1"
    actId := "oug_28_1999_amef"
    docId := "58763"
    desig := "3^1"
    domId := "id_artA250"
    repealed := false
    textSha256Hex := "f61a8e1c17d09771d89057272b8cda0b8281815d5900ad67e1373c85b0a9b8a8"
    textSha256 := 0xf61a8e1c17d09771d89057272b8cda0b8281815d5900ad67e1373c85b0a9b8a8 },
  { pinId := "oug_28_1999_amef__art_10"
    actId := "oug_28_1999_amef"
    docId := "58763"
    desig := "10"
    domId := "id_artA491"
    repealed := false
    textSha256Hex := "f2c09c99129aa54c7dc0850f94fe698961714f8f5374052ecd37f127a48f272e"
    textSha256 := 0xf2c09c99129aa54c7dc0850f94fe698961714f8f5374052ecd37f127a48f272e },
  { pinId := "oug_28_1999_amef__art_11"
    actId := "oug_28_1999_amef"
    docId := "58763"
    desig := "11"
    domId := "id_artA98839661"
    repealed := false
    textSha256Hex := "ea81ddb1cdf5354e83bb3357e05493234596548dcc2c730fc0d461d218c89024"
    textSha256 := 0xea81ddb1cdf5354e83bb3357e05493234596548dcc2c730fc0d461d218c89024 },
  { pinId := "legea_82_1991_contabilitate__art_28"
    actId := "legea_82_1991_contabilitate"
    docId := "94309"
    desig := "28"
    domId := "id_artA374"
    repealed := false
    textSha256Hex := "a24941e785b50c64ff61016c2d18be3ae511021e84b9cf50bd00c94c5447fff8"
    textSha256 := 0xa24941e785b50c64ff61016c2d18be3ae511021e84b9cf50bd00c94c5447fff8 },
  { pinId := "legea_82_1991_contabilitate__art_36"
    actId := "legea_82_1991_contabilitate"
    docId := "94309"
    desig := "36"
    domId := "id_artA528"
    repealed := false
    textSha256Hex := "7034fdfa0b69e30cf15bceb2cf6f9bd483728343269485ca3a5f4ab3758c32de"
    textSha256 := 0x7034fdfa0b69e30cf15bceb2cf6f9bd483728343269485ca3a5f4ab3758c32de },
  { pinId := "legea_82_1991_contabilitate__art_37"
    actId := "legea_82_1991_contabilitate"
    docId := "94309"
    desig := "37"
    domId := "id_artA97778799"
    repealed := false
    textSha256Hex := "6dfa9243926d10fbe90607864be99c7aae0537618266aafd8f1e888f8a077094"
    textSha256 := 0x6dfa9243926d10fbe90607864be99c7aae0537618266aafd8f1e888f8a077094 },
  { pinId := "legea_82_1991_contabilitate__art_41"
    actId := "legea_82_1991_contabilitate"
    docId := "94309"
    desig := "41"
    domId := "id_artA633"
    repealed := false
    textSha256Hex := "b82fee2101eaffdfbd457e0e858bfe9d21d659bbff945879c97a42d65f858c57"
    textSha256 := 0xb82fee2101eaffdfbd457e0e858bfe9d21d659bbff945879c97a42d65f858c57 },
  { pinId := "legea_82_1991_contabilitate__art_42"
    actId := "legea_82_1991_contabilitate"
    docId := "94309"
    desig := "42"
    domId := "id_artA661"
    repealed := false
    textSha256Hex := "1ef397a50fb7285f5d97f3b2e1aad4d5b95587fe5391836f8fc46c11abf735c7"
    textSha256 := 0x1ef397a50fb7285f5d97f3b2e1aad4d5b95587fe5391836f8fc46c11abf735c7 },
  { pinId := "omfp_1802_2014_ordin__art_1"
    actId := "omfp_1802_2014_ordin"
    docId := "164320"
    desig := "1"
    domId := "id_artA19"
    repealed := false
    textSha256Hex := "a3929678bfbe2f64be1d92fb19a01c95ff5cb17dee8932953e41833ee031e359"
    textSha256 := 0xa3929678bfbe2f64be1d92fb19a01c95ff5cb17dee8932953e41833ee031e359 },
  { pinId := "omfp_1802_2014_ordin__art_2"
    actId := "omfp_1802_2014_ordin"
    docId := "164320"
    desig := "2"
    domId := "id_artA22"
    repealed := false
    textSha256Hex := "7b0f5282d967b214291662540c84272adb15650b41abc728a05426d685ddfc53"
    textSha256 := 0x7b0f5282d967b214291662540c84272adb15650b41abc728a05426d685ddfc53 },
  { pinId := "omfp_1802_2014_reglementari__pct_9"
    actId := "omfp_1802_2014_reglementari"
    docId := "164321"
    desig := "9"
    domId := "id_pctA95"
    repealed := false
    textSha256Hex := "1e28e4c5b9ae25bf0ad09b05d390e975ec85ad8d83bc3b2f02c5493d066a8b42"
    textSha256 := 0x1e28e4c5b9ae25bf0ad09b05d390e975ec85ad8d83bc3b2f02c5493d066a8b42 },
  { pinId := "omfp_1802_2014_reglementari__pct_10"
    actId := "omfp_1802_2014_reglementari"
    docId := "164321"
    desig := "10"
    domId := "id_pctA133"
    repealed := false
    textSha256Hex := "8b8f3f918e28fb93ed8c9a644fea60654ec860f1fcf41437975d333971db8391"
    textSha256 := 0x8b8f3f918e28fb93ed8c9a644fea60654ec860f1fcf41437975d333971db8391 },
  { pinId := "omfp_1802_2014_reglementari__pct_12"
    actId := "omfp_1802_2014_reglementari"
    docId := "164321"
    desig := "12"
    domId := "id_pctA161"
    repealed := false
    textSha256Hex := "afd0e409002a30dcdb2c9fe8db92ceb40ee3e7d6ec46cb9fbf25303d7748c434"
    textSha256 := 0xafd0e409002a30dcdb2c9fe8db92ceb40ee3e7d6ec46cb9fbf25303d7748c434 },
  { pinId := "omfp_1802_2014_reglementari__pct_13"
    actId := "omfp_1802_2014_reglementari"
    docId := "164321"
    desig := "13"
    domId := "id_pctA167"
    repealed := false
    textSha256Hex := "a7675db84e49eba58b057153ac146718ff76fdd7a2cac25ce70680f7b2f5f926"
    textSha256 := 0xa7675db84e49eba58b057153ac146718ff76fdd7a2cac25ce70680f7b2f5f926 },
  { pinId := "omfp_1802_2014_reglementari__pct_563"
    actId := "omfp_1802_2014_reglementari"
    docId := "164321"
    desig := "563"
    domId := "id_pctA2504"
    repealed := false
    textSha256Hex := "7aab19879c506b6ae1b9e19ef79ea9b9ff277a9d5c07065d4ed7d4d12d6a8e65"
    textSha256 := 0x7aab19879c506b6ae1b9e19ef79ea9b9ff277a9d5c07065d4ed7d4d12d6a8e65 },
  { pinId := "legea_448_2006_handicap__art_78"
    actId := "legea_448_2006_handicap"
    docId := "88315"
    desig := "78"
    domId := "id_artA955"
    repealed := false
    textSha256Hex := "691e6ced6d88614ebc711fe1baf92b41175a3231ee4c64635814d57f020f3964"
    textSha256 := 0x691e6ced6d88614ebc711fe1baf92b41175a3231ee4c64635814d57f020f3964 },
  { pinId := "og_2_2001_contraventii__art_8"
    actId := "og_2_2001_contraventii"
    docId := "29779"
    desig := "8"
    domId := "id_artA124"
    repealed := false
    textSha256Hex := "7d52f6b7aed3a74dea9c1cd759b530f34602a5c16d70ee5340c45f8e6a522b74"
    textSha256 := 0x7d52f6b7aed3a74dea9c1cd759b530f34602a5c16d70ee5340c45f8e6a522b74 },
  { pinId := "og_2_2001_contraventii__art_13"
    actId := "og_2_2001_contraventii"
    docId := "29779"
    desig := "13"
    domId := "id_artA218"
    repealed := false
    textSha256Hex := "2933c2d4b9c5d6734ab70248696129e6dd509e82dabc379f8a894bbc7f0e919d"
    textSha256 := 0x2933c2d4b9c5d6734ab70248696129e6dd509e82dabc379f8a894bbc7f0e919d },
  { pinId := "og_2_2001_contraventii__art_14"
    actId := "og_2_2001_contraventii"
    docId := "29779"
    desig := "14"
    domId := "id_artA237"
    repealed := false
    textSha256Hex := "7af7544a990802e0d8fcc11c0112bb651a51d2b4adf57f60dde8b8f026f87002"
    textSha256 := 0x7af7544a990802e0d8fcc11c0112bb651a51d2b4adf57f60dde8b8f026f87002 },
  { pinId := "og_2_2001_contraventii__art_28"
    actId := "og_2_2001_contraventii"
    docId := "29779"
    desig := "28"
    domId := "id_artA356"
    repealed := false
    textSha256Hex := "5bfb106c6c96301e0cdf398b61c6a80996cbf03188f23386a050a3e2f8d048dc"
    textSha256 := 0x5bfb106c6c96301e0cdf398b61c6a80996cbf03188f23386a050a3e2f8d048dc },
  { pinId := "og_2_2001_contraventii__art_31"
    actId := "og_2_2001_contraventii"
    docId := "29779"
    desig := "31"
    domId := "id_artA385"
    repealed := false
    textSha256Hex := "5950d5e30a187a0131847cbf06319a34be2651de6615204b07e7fa89c9f25f69"
    textSha256 := 0x5950d5e30a187a0131847cbf06319a34be2651de6615204b07e7fa89c9f25f69 }
]

/-!
## 4. Grounded Batch D Statutory Threshold, Deadline & Fine Constants
-/

-- OUG nr. 70/2024 (RO e-TVA)
/-- RO e-TVA implementation date for operations starting 2024-07-01 (`OUG 70/2024`, Art. 3(1)): `2024-08-01`. -/
def eTvaImplementationDay : Day := ymd 2024 8 1
/-- RO e-TVA pre-populated return transmission day of month following VAT deadline (`OUG 70/2024`, Art. 3(2)): `5th inclusive`. -/
def eTvaTransmitDayOfMonth : Nat := 5
/-- Historical pre-repeal RO e-TVA significant difference minimum percentage (`OUG 70/2024` as amended by `OUG 87/2024`, Art. 5(1)): `20%`. -/
def eTvaHistThresholdPct : Nat := 20
/-- Historical pre-repeal RO e-TVA significant difference minimum absolute value (`OUG 70/2024`, Art. 5(1)): `5,000 RON`. -/
def eTvaHistThresholdLei : Nat := 5000
/-- Historical pre-repeal RO e-TVA conformity notice response deadline (`OUG 70/2024`, Art. 5(8)): `20 days`. -/
def eTvaHistResponseDays : Nat := 20
/-- Historical RO e-TVA Art. 5(8)-(10), 7, 8 deferred entry into force (`OUG 138/2024`, Art. 16(1)): `2025-07-01` (suspended through `2025-12-31` by `OG 22/2025`). -/
def eTvaHistSanctionStartDay : Day := ymd 2025 7 1
/-- Historical RO e-TVA cash-accounting VAT start date (`OUG 87/2024`, Art. 16(2)): `2025-08-01` (suspended through `2025-12-31` by `OG 22/2025`). -/
def eTvaHistCashVatStartDay : Day := ymd 2025 8 1
/-- Repeal date of RO e-TVA contravention fines Art. 7 (`OUG 89/2025`, Art. XII pct. 2): `2026-01-01`. -/
def eTvaArt7RepealDay : Day := ymd 2026 1 1
/-- Repeal date of RO e-TVA conformity notice & risk articles Arts. 5, 8, 16 (`OUG 13/2026`, Art. IV pct. 1): `2026-03-09`. -/
def eTvaArts5_8_16RepealDay : Day := ymd 2026 3 9

-- Legea nr. 70/2015 (Cash operations)
/-- Daily B2B cash receipt/payment ceiling per counterparty (`Legea 70/2015`, Art. 3(1)(a),(c)): `5,000 RON`. -/
def cashB2BPerPersonLei : Nat := 5000
/-- Daily B2B total cash payment ceiling / cash-and-carry ceiling (`Legea 70/2015`, Art. 3(1)(b)-(d)): `10,000 RON`. -/
def cashB2BTotalOrCashCarryLei : Nat := 10000
/-- Daily B2C cash receipt/payment ceiling per natural person (`Legea 70/2015`, Art. 4(1)): `10,000 RON`. -/
def cashB2CPerPersonLei : Nat := 10000
/-- End-of-day cash-in-till ceiling for standard entities (`Legea 70/2015`, Art. 4^2(1)): `50,000 RON`. -/
def cashTillCeilingGeneralLei : Nat := 50000
/-- End-of-day cash-in-till ceiling for cash-and-carry/supermarkets/hypermarkets (`Legea 70/2015`, Art. 4^2(1)): `500,000 RON`. -/
def cashTillCeilingRetailLei : Nat := 500000
/-- Contravention fine percentage on excess cash / prohibited cash loans (`Legea 70/2015`, Art. 12(1),(3)): `25%`. -/
def cashExcessFinePct : Nat := 25
/-- Minimum contravention fine on excess cash / prohibited cash loans (`Legea 70/2015`, Art. 12(1),(3)): `500 RON`. -/
def cashExcessFineMinLei : Nat := 500
/-- New legal entity payment-account opening deadline (`Legea 70/2015`, Art. 1(1^2) via `Legea 239/2025`): `60 working days`. -/
def cashNewEntityAccountWorkingDays : Nat := 60

-- OUG nr. 28/1999 (Fiscal cash registers - AMEF)
/-- AMEF unjustified cash lower amount cutoff (`OUG 28/1999`, Art. 11(1)(e)): `300 RON`. -/
def amefUnjustifiedTier1MaxLei : Nat := 300
/-- AMEF unjustified cash upper amount cutoff (`OUG 28/1999`, Art. 11(1)(e)): `1,000 RON`. -/
def amefUnjustifiedTier2MaxLei : Nat := 1000
/-- AMEF unjustified cash percentage cutoff relative to daily registered turnover (`OUG 28/1999`, Art. 11(1)(e)): `3%`. -/
def amefUnjustifiedPctThreshold : Nat := 3
/-- AMEF top unjustified-cash fine (>1,000 RON and >3%) (`OUG 28/1999`, Art. 11(1)(e)(vi)): `30,000 RON`. -/
def amefUnjustifiedTopFineLei : Nat := 30000

-- Legea nr. 82/1991 (Accounting Law)
/-- Prior-year net turnover threshold above which MF may require interim/half-yearly reporting (`Legea 82/1991`, Art. 28(2)): `1,000,000 EUR`. -/
def accountingInterimThresholdEur : Nat := 1000000
/-- Annual financial statements deadline for non-calendar FY companies (`Legea 82/1991`, Art. 36(1^2)): `150 calendar days`. -/
def accountingNonCalCompaniesDays : Nat := 150
/-- Annual financial statements deadline for non-calendar FY other legal persons (`Legea 82/1991`, Art. 36(1^3)): `120 calendar days`. -/
def accountingNonCalOtherDays : Nat := 120
/-- Inactivity declaration deadline from FY end (`Legea 82/1991`, Art. 36(2)): `60 days`. -/
def accountingInactivityDeclarationDays : Nat := 60
/-- Mandatory statutory audit failure fine range (`Legea 82/1991`, Art. 42(1)(n)): `30,000` to `40,000 RON`. -/
def accountingAuditFailureFineMinLei : Nat := 30000
def accountingAuditFailureFineMaxLei : Nat := 40000

-- OMFP nr. 1802/2014 Reglementari contabile (updated by OMF nr. 4.164/2024)
/-- Micro-entity size limits (`OMFP 1802/2014`, pct. 9(2)): total assets `2,250,000 RON`, net turnover `4,500,000 RON`, avg employees `10`. -/
def omfp1802MicroAssetsLei : Nat := 2250000
def omfp1802MicroTurnoverLei : Nat := 4500000
def omfp1802MicroEmployees : Nat := 10
/-- Small-entity upper size limits (`OMFP 1802/2014`, pct. 9(3)): total assets `25,000,000 RON`, net turnover `50,000,000 RON`, avg employees `50`. -/
def omfp1802SmallAssetsLei : Nat := 25000000
def omfp1802SmallTurnoverLei : Nat := 50000000
def omfp1802SmallEmployees : Nat := 50
/-- Large-group consolidated size limits (`OMFP 1802/2014`, pct. 10(2)-(3)): total assets `125,000,000 RON`, net turnover `250,000,000 RON`, avg employees `250`. -/
def omfp1802GroupAssetsLei : Nat := 125000000
def omfp1802GroupTurnoverLei : Nat := 250000000
def omfp1802GroupEmployees : Nat := 250
/-- Mandatory statutory audit thresholds (`OMFP 1802/2014`, pct. 563(2)): total assets `16,000,000 RON`, net turnover `32,000,000 RON`, avg employees `50`. -/
def omfp1802AuditAssetsLei : Nat := 16000000
def omfp1802AuditTurnoverLei : Nat := 32000000
def omfp1802AuditEmployees : Nat := 50

-- Legea nr. 448/2006 (Disability protection quota - Art. 78)
/-- Minimum employer headcount triggering the disability employment quota (`Legea 448/2006`, Art. 78(2)): `50 employees`. -/
def disabilityMinEmployees : Nat := 50
/-- Mandatory disability employment quota (`Legea 448/2006`, Art. 78(2)): `4%`. -/
def disabilityQuotaPct : Nat := 4
/-- Option (a) monthly state budget contribution per unfilled slot (`Legea 448/2006`, Art. 78(3)(a)): `100%` of gross minimum wage. -/
def disabilityOptionAMinimumWagePct : Nat := 100
/-- Option (b) minimum monthly state budget contribution per unfilled slot with protected-unit purchases (`Legea 448/2006`, Art. 78(3)(b)): `50%` of gross minimum wage. -/
def disabilityOptionBLowerMinimumWagePct : Nat := 50

-- OG nr. 2/2001 (Legal regime of contraventions)
/-- General contravention fine floor (`OG 2/2001`, Art. 8(2)): `25 RON`. -/
def og2FineMinLei : Nat := 25
/-- General contravention fine cap for laws/ordinances (`OG 2/2001`, Art. 8(2)(a)): `100,000 RON`. -/
def og2FineMaxLawLei : Nat := 100000
/-- Limitation period for applying a contravention fine (`OG 2/2001`, Art. 13(1)): `6 months`. -/
def og2LimitationMonths : Nat := 6
/-- Execution limitation if minutes not communicated (`OG 2/2001`, Art. 14(1)): `2 months`. -/
def og2CommLimitationMonths : Nat := 2
/-- Half-minimum early payment window (`OG 2/2001`, Art. 28(1)): `15 days`. -/
def og2HalfMinPayDays : Nat := 15
/-- Contravention complaint (`plangere contraventionala`) appeal window (`OG 2/2001`, Art. 31(1)): `15 days`. -/
def og2AppealDays : Nat := 15

/-!
## 5. Helper Predicates & Kernel-Proved Invariants
-/

/-- Executable uniqueness checker for `List String` in Core Lean. -/
def uniqueStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueStrings xs

/-- Executable uniqueness checker for `List Nat` in Core Lean. -/
def uniqueNats : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueNats xs

/-- Lookup a Batch D document pin by exact `actId`. -/
def findBatchDLawPin (id : String) : Option BatchDLawPin :=
  batchDLawPins.find? (fun p => p.actId == id)

/-- Lookup a Batch D key article/point pin by exact `pinId`. -/
def findBatchDArticlePin (id : String) : Option BatchDArticlePin :=
  batchDArticlePins.find? (fun p => p.pinId == id)

/-- All 18 pinned raw & key-extract SHA-256 hex digests across Batch D documents. -/
def batchDLawPinHexDigests : List String :=
  batchDLawPins.flatMap (fun p => [p.rawSha256Hex, p.keyExtractSha256Hex])

/-- All 18 pinned raw & key-extract 256-bit `Nat` digests across Batch D documents. -/
def batchDLawPinNatDigests : List Nat :=
  batchDLawPins.flatMap (fun p => [p.rawSha256, p.keyExtractSha256])

/-- All 35 active (non-repealed) pinned Batch D article/point SHA-256 hex digests. -/
def batchDActiveArticleHexDigests : List String :=
  (batchDArticlePins.filter (fun p => !p.repealed)).map (·.textSha256Hex)

/-- All 35 active (non-repealed) pinned Batch D article/point 256-bit `Nat` digests. -/
def batchDActiveArticleNatDigests : List Nat :=
  (batchDArticlePins.filter (fun p => !p.repealed)).map (·.textSha256)

/-- All 9 Batch D legislative documents (8 live consolidated + 1 historical 2025-09-01 e-TVA snapshot) are pinned. -/
theorem batchDLawPins_count : batchDLawPins.length = 9 := by
  decide +kernel

/-- All 39 key computational articles/points (35 active + 4 repealed in live OUG 70/2024) are pinned. -/
theorem batchDArticlePins_count :
    batchDArticlePins.length = 39 ∧
    batchDActiveArticleHexDigests.length = 35 ∧
    (batchDArticlePins.filter (·.repealed)).length = 4 := by
  decide +kernel

/-- Every Batch D document and article pin has 64-character hex digests, nonzero 256-bit `Nat` digests, and unique identifiers/paths. -/
theorem batchD_pins_wellformed :
    batchDLawPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      p.keyExtractSha256Hex.length == 64 &&
      decide (0 < p.rawSha256) &&
      decide (0 < p.keyExtractSha256)) = true ∧
    batchDArticlePins.all (fun p =>
      p.textSha256Hex.length == 64 &&
      decide (0 < p.textSha256)) = true ∧
    repealedSha256Hex.length = 64 ∧
    0 < repealedSha256 ∧
    uniqueStrings (batchDLawPins.map (·.actId)) = true ∧
    uniqueStrings (batchDLawPins.map (·.docId)) = true ∧
    uniqueStrings (batchDLawPins.map (·.relRawPath)) = true ∧
    uniqueStrings (batchDArticlePins.map (·.pinId)) = true := by
  decide +kernel

/-- All 18 document digests and all 35 active article digests are pairwise distinct in both hex and 256-bit `Nat` form, and all 4 repealed OUG 70/2024 articles match the canonical `Abrogat.` digest. -/
theorem batchD_digests_unique_and_repealed_verified :
    batchDLawPinHexDigests.length = 18 ∧
    batchDLawPinNatDigests.length = 18 ∧
    uniqueStrings batchDLawPinHexDigests = true ∧
    uniqueNats batchDLawPinNatDigests = true ∧
    uniqueStrings batchDActiveArticleHexDigests = true ∧
    uniqueNats batchDActiveArticleNatDigests = true ∧
    (batchDArticlePins.filter (·.repealed)).all (fun p =>
      p.textSha256Hex == repealedSha256Hex &&
      p.textSha256 == repealedSha256) = true := by
  decide +kernel

/-- Statutory ordering and exact values of all Batch D thresholds, deadlines, and fine ceilings. -/
theorem batchD_statutory_constants_verified :
    eTvaImplementationDay < eTvaHistSanctionStartDay ∧
    eTvaHistSanctionStartDay < eTvaHistCashVatStartDay ∧
    eTvaHistCashVatStartDay < eTvaArt7RepealDay ∧
    eTvaArt7RepealDay < eTvaArts5_8_16RepealDay ∧
    eTvaTransmitDayOfMonth = 5 ∧
    eTvaHistThresholdPct = 20 ∧
    eTvaHistThresholdLei = 5000 ∧
    eTvaHistResponseDays = 20 ∧
    cashB2BPerPersonLei < cashB2BTotalOrCashCarryLei ∧
    cashB2BTotalOrCashCarryLei = cashB2CPerPersonLei ∧
    cashB2CPerPersonLei < cashTillCeilingGeneralLei ∧
    cashTillCeilingGeneralLei < cashTillCeilingRetailLei ∧
    cashExcessFinePct = 25 ∧
    cashExcessFineMinLei = 500 ∧
    amefUnjustifiedTier1MaxLei < amefUnjustifiedTier2MaxLei ∧
    amefUnjustifiedPctThreshold = 3 ∧
    amefUnjustifiedTopFineLei = 30000 ∧
    accountingInactivityDeclarationDays < accountingNonCalOtherDays ∧
    accountingNonCalOtherDays < accountingNonCalCompaniesDays ∧
    accountingAuditFailureFineMinLei < accountingAuditFailureFineMaxLei ∧
    omfp1802MicroAssetsLei < omfp1802AuditAssetsLei ∧
    omfp1802AuditAssetsLei < omfp1802SmallAssetsLei ∧
    omfp1802SmallAssetsLei < omfp1802GroupAssetsLei ∧
    omfp1802MicroTurnoverLei < omfp1802AuditTurnoverLei ∧
    omfp1802AuditTurnoverLei < omfp1802SmallTurnoverLei ∧
    omfp1802SmallTurnoverLei < omfp1802GroupTurnoverLei ∧
    omfp1802MicroEmployees < omfp1802SmallEmployees ∧
    omfp1802SmallEmployees < omfp1802GroupEmployees ∧
    disabilityMinEmployees = 50 ∧
    disabilityQuotaPct = 4 ∧
    disabilityOptionBLowerMinimumWagePct * 2 = disabilityOptionAMinimumWagePct ∧
    og2FineMinLei < og2FineMaxLawLei ∧
    og2CommLimitationMonths < og2LimitationMonths ∧
    og2HalfMinPayDays = 15 ∧
    og2AppealDays = 15 := by
  decide +kernel

end RoFiscal.Corpus.BatchDProvenance
