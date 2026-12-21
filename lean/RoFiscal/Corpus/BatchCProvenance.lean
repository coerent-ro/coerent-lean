-- ABOUTME: Cryptographic SHA-256 provenance pins for Batch C primary laws, 2025-2026 supplemental acts, live 2026-12-11 FX feeds, and DTT/EU-883 sources.
-- ABOUTME: Grounds CPF, Pillar 2, e-Factura, e-Transport, SAF-T, bilateral DTTs, and EU social security coordination in verified primary-source digests.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model

namespace RoFiscal.Corpus.BatchCProvenance

open RoFiscal.Core

/-!
## 1. Cryptographic Pin Record Types

All SHA-256 digests below are copied verbatim from `data/processed/batch_c_acts.json`:
- 12 primary & companion `legislatie.just.ro` acts (full CPF `Legea 207/2015`, Pillar 2 `Legea 431/2023`,
  e-Factura `OUG 120/2021`, e-Transport `OUG 41/2022`, SAF-T `OPANAF 1783/2021`, plus 7 companion acts)
- 24 newly fetched 2025-2026 supplemental fiscal acts & binding 2026 ICCJ decisions
- 5 live/historical BNR & ECB FX feeds verified on 2026-12-11
- 3 EU/DTT raw files (ANAF bilateral DTT index + EUR-Lex Reg. 883/2004 & Impl. Reg. 987/2009)
  plus the canonical `data/processed/batch_c_dtt.json` digest covering 90 treaties (88 active + 2 suspended BY/RU) and 100 pinned treaty/protocol/OMAE files.

Note: External SHA-256 verification against all 144 raw files on disk is enforced by `scripts/legislative_ci.py`;
the Lean theorems below prove internal digest well-formedness, pairwise uniqueness, and exact statutory
rate/date/threshold invariants inside the Lean 4 kernel.
-/

/-- Pinned provenance record for a Batch C primary or companion legislative act (`batch_c_laws.json`). -/
structure BatchCLawPin where
  actId : String
  docId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  keyExtractSha256Hex : String
  rawSha256 : Nat
  keyExtractSha256 : Nat
deriving DecidableEq, Repr

/-- Pinned provenance record for a Batch C 2025-2026 supplemental fiscal act or binding ICCJ decision. -/
structure BatchCSuppActPin where
  actId : String
  docId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  rawSha256 : Nat
deriving DecidableEq, Repr

/-- Pinned provenance record for a live/historical BNR or ECB FX feed verified on 2026-12-11. -/
structure BatchCFxPin where
  feedId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  rawSha256 : Nat
  rateRon4 : Nat
  rateDay : Day
deriving DecidableEq, Repr

/-- Pinned provenance record for an ANAF DTT index or EUR-Lex social-security coordination raw file. -/
structure BatchCEuTreatyPin where
  pinId : String
  label : String
  relRawPath : String
  rawSha256Hex : String
  rawSha256 : Nat
deriving DecidableEq, Repr

/-!
## 2. Pinned Batch C Primary & Companion Legislative Acts (12 Acts)
-/

def batchCLawPins : List BatchCLawPin := [
  { actId := "legea_207_2015_cpf"
    docId := "170007"
    label := "Legea nr. 207/2015 (doc 170007)"
    relRawPath := "data/raw/batch_c/legea_207_2015_cpf.html"
    rawSha256Hex := "48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff"
    keyExtractSha256Hex := "a21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d"
    rawSha256 := 0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff
    keyExtractSha256 := 0xa21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d },
  { actId := "legea_431_2023_pillar2"
    docId := "277951"
    label := "Legea nr. 431/2023 (doc 277951)"
    relRawPath := "data/raw/batch_c/legea_431_2023_pillar2.html"
    rawSha256Hex := "8785f7ed40a2fa3408febbcec7b5b865fe9551abf16711b257ea1a1ed061dac6"
    keyExtractSha256Hex := "6832f471649d420026331639eeac81682ec03458b08776a313bd12aae7512793"
    rawSha256 := 0x8785f7ed40a2fa3408febbcec7b5b865fe9551abf16711b257ea1a1ed061dac6
    keyExtractSha256 := 0x6832f471649d420026331639eeac81682ec03458b08776a313bd12aae7512793 },
  { actId := "oug_120_2021_efactura"
    docId := "247243"
    label := "OUG nr. 120/2021 (doc 247243)"
    relRawPath := "data/raw/batch_c/oug_120_2021_efactura.html"
    rawSha256Hex := "c2ac75c0febe61e797bc6ee99100ade75d15a7ca848cec3b4c9ed96913d7faf1"
    keyExtractSha256Hex := "2ae5ef6f37de0cc6dee8fa64a5b30ca02ed6fde75442b4dc632f467524ee8d48"
    rawSha256 := 0xc2ac75c0febe61e797bc6ee99100ade75d15a7ca848cec3b4c9ed96913d7faf1
    keyExtractSha256 := 0x2ae5ef6f37de0cc6dee8fa64a5b30ca02ed6fde75442b4dc632f467524ee8d48 },
  { actId := "oug_41_2022_etransport"
    docId := "253801"
    label := "OUG nr. 41/2022 (doc 253801)"
    relRawPath := "data/raw/batch_c/oug_41_2022_etransport.html"
    rawSha256Hex := "33cf4a9042b37a17c19e62d1c9c4356a875681e63ecb8a814428fbc829acb595"
    keyExtractSha256Hex := "c670a5463069df85fcaf01eb955245326aba14356692b54b32429edad6d0ec6f"
    rawSha256 := 0x33cf4a9042b37a17c19e62d1c9c4356a875681e63ecb8a814428fbc829acb595
    keyExtractSha256 := 0xc670a5463069df85fcaf01eb955245326aba14356692b54b32429edad6d0ec6f },
  { actId := "opanaf_1783_2021_saft"
    docId := "248326"
    label := "OPANAF nr. 1783/2021 (doc 248326)"
    relRawPath := "data/raw/batch_c/opanaf_1783_2021_saft.html"
    rawSha256Hex := "e17a85e5b89c90f1f81e834db28de4dd97a8a5c078f770e86d5940c61a72c307"
    keyExtractSha256Hex := "75ec6cf9196bc85158cb32076b8b898dda7e2ea2efa2b20d35780a80adcbe088"
    rawSha256 := 0xe17a85e5b89c90f1f81e834db28de4dd97a8a5c078f770e86d5940c61a72c307
    keyExtractSha256 := 0x75ec6cf9196bc85158cb32076b8b898dda7e2ea2efa2b20d35780a80adcbe088 },
  { actId := "oug_129_2024"
    docId := "290533"
    label := "OUG nr. 129/2024 (doc 290533)"
    relRawPath := "data/raw/batch_c/oug_129_2024_etransport_amend.html"
    rawSha256Hex := "b72bd73e9c2fdd871a5a370f80dc8f8498f750b83eedc49bfe768f201746a08b"
    keyExtractSha256Hex := "63e19ac879b33142e09e80b33cd87c0777a0afb1dffddca991da5d23d3b4a5fe"
    rawSha256 := 0xb72bd73e9c2fdd871a5a370f80dc8f8498f750b83eedc49bfe768f201746a08b
    keyExtractSha256 := 0x63e19ac879b33142e09e80b33cd87c0777a0afb1dffddca991da5d23d3b4a5fe },
  { actId := "oug_29_2025"
    docId := "296874"
    label := "OUG nr. 29/2025 (doc 296874)"
    relRawPath := "data/raw/batch_c/oug_29_2025_etransport_suspend.html"
    rawSha256Hex := "91782f5d121e4c4e048cdc9d2a4921012db6249869eafb5a99d7633a6509e162"
    keyExtractSha256Hex := "be8e706767368629f018b3e36f14ee9cd73409e16be52e7d2849eb7ba8f2db5e"
    rawSha256 := 0x91782f5d121e4c4e048cdc9d2a4921012db6249869eafb5a99d7633a6509e162
    keyExtractSha256 := 0xbe8e706767368629f018b3e36f14ee9cd73409e16be52e7d2849eb7ba8f2db5e },
  { actId := "legea_102_2025"
    docId := "299079"
    label := "Legea nr. 102/2025 (doc 299079)"
    relRawPath := "data/raw/batch_c/legea_102_2025_approves_oug_129_2024.html"
    rawSha256Hex := "1afb24597e5dd476755a5a7a3a2b668427a733390572099e305c67deee88ff89"
    keyExtractSha256Hex := "293ee6d2979fdb2c469e1af1842669d80a3f8b870914872894e78c1fa5473ab6"
    rawSha256 := 0x1afb24597e5dd476755a5a7a3a2b668427a733390572099e305c67deee88ff89
    keyExtractSha256 := 0x293ee6d2979fdb2c469e1af1842669d80a3f8b870914872894e78c1fa5473ab6 },
  { actId := "opanaf_1337_2024_order"
    docId := "284597"
    label := "OPANAF/OAVR nr. 1337/1268/2024 (Ordin) (doc 284597)"
    relRawPath := "data/raw/batch_c/opanaf_1337_2024_etransport_proc_order.html"
    rawSha256Hex := "3046896cf23123598a02a36bb99d268f4f725718e10156ff364482c2aae8869c"
    keyExtractSha256Hex := "9d18b1b45879b81c3859c362d315f84328ded04525452d5f450a49d1ffeaffb2"
    rawSha256 := 0x3046896cf23123598a02a36bb99d268f4f725718e10156ff364482c2aae8869c
    keyExtractSha256 := 0x9d18b1b45879b81c3859c362d315f84328ded04525452d5f450a49d1ffeaffb2 },
  { actId := "opanaf_1337_2024_procedura"
    docId := "284598"
    label := "OPANAF/OAVR nr. 1337/1268/2024 (Procedura) (doc 284598)"
    relRawPath := "data/raw/batch_c/opanaf_1337_2024_etransport_proc_annex.html"
    rawSha256Hex := "37e1e767911ec0a81c05985bdf95ee4c6080e9f8147b3410a4caea50a51da7d7"
    keyExtractSha256Hex := "2279e0c36c399ff567c9d50c7bc4990950c61ecc3db3aad63bd5d75fb5fcf994"
    rawSha256 := 0x37e1e767911ec0a81c05985bdf95ee4c6080e9f8147b3410a4caea50a51da7d7
    keyExtractSha256 := 0x2279e0c36c399ff567c9d50c7bc4990950c61ecc3db3aad63bd5d75fb5fcf994 },
  { actId := "opanaf_2545_2022_order"
    docId := "263255"
    label := "OPANAF/OAVR nr. 2545/6316/2022 (Ordin - superseded) (doc 263255)"
    relRawPath := "data/raw/batch_c/opanaf_2545_2022_etransport_proc_order.html"
    rawSha256Hex := "25aa1a6178b311a36c4e63eed62fba9298224220cefcd435cd7cfc2c454eb94b"
    keyExtractSha256Hex := "e6b8ad35f8c0cc3ffeeffb594b58e61106c176a51238e9a841557b3116c4a726"
    rawSha256 := 0x25aa1a6178b311a36c4e63eed62fba9298224220cefcd435cd7cfc2c454eb94b
    keyExtractSha256 := 0xe6b8ad35f8c0cc3ffeeffb594b58e61106c176a51238e9a841557b3116c4a726 },
  { actId := "opanaf_2545_2022_procedura"
    docId := "263256"
    label := "OPANAF/OAVR nr. 2545/6316/2022 (Procedura - superseded) (doc 263256)"
    relRawPath := "data/raw/batch_c/opanaf_2545_2022_etransport_proc_annex.html"
    rawSha256Hex := "a4514dc27cf142bc3834530ccd99f809bfd827c80086709de7986577dd410fe3"
    keyExtractSha256Hex := "7806315f16dda0795e3abbf37e56aaa7a8c55b14892fb80a65583c61299ae79f"
    rawSha256 := 0xa4514dc27cf142bc3834530ccd99f809bfd827c80086709de7986577dd410fe3
    keyExtractSha256 := 0x7806315f16dda0795e3abbf37e56aaa7a8c55b14892fb80a65583c61299ae79f }
]

/-!
## 3. Pinned Batch C Supplemental 2025-2026 Fiscal Acts & Binding ICCJ Decisions (24 Acts)
-/

def batchCSuppActPins : List BatchCSuppActPin := [
  { actId := "og_22_2025"
    docId := "301801"
    label := "OG 22/2025 (MONITORUL OFICIAL nr. 806 din 29 august 2025)"
    relRawPath := "data/raw/batch_c/og_22_2025_301801.html"
    rawSha256Hex := "804abb8e70179613c1ce268c4224993f6485686b67aa3f34e6b5df9814e02431"
    rawSha256 := 0x804abb8e70179613c1ce268c4224993f6485686b67aa3f34e6b5df9814e02431 },
  { actId := "oug_78_2025"
    docId := "305617"
    label := "OUG 78/2025 (MONITORUL OFICIAL nr. 1172 din 17 decembrie 2025)"
    relRawPath := "data/raw/batch_c/oug_78_2025_305617.html"
    rawSha256Hex := "3523ec01fed0f52b116648a0b503cfb2ab8c80051838b1b7edaa0df0dc2dfaef"
    rawSha256 := 0x3523ec01fed0f52b116648a0b503cfb2ab8c80051838b1b7edaa0df0dc2dfaef },
  { actId := "og_6_2026"
    docId := "306803"
    label := "OG 6/2026 (MONITORUL OFICIAL nr. 77 din 30 ianuarie 2026)"
    relRawPath := "data/raw/batch_c/og_6_2026_306803.html"
    rawSha256Hex := "0a56df16b976ecf2f4097da5ac2448910da9535a6def98cce690b991ef7aa885"
    rawSha256 := 0x0a56df16b976ecf2f4097da5ac2448910da9535a6def98cce690b991ef7aa885 },
  { actId := "oug_9_2026"
    docId := "307948"
    label := "OUG 9/2026 (MONITORUL OFICIAL nr. 157 din 27 februarie 2026)"
    relRawPath := "data/raw/batch_c/oug_9_2026_307948.html"
    rawSha256Hex := "2c7bb638a138061f9f47433d67012d79321fa8655b5dbee2c86177cfb96c0f96"
    rawSha256 := 0x2c7bb638a138061f9f47433d67012d79321fa8655b5dbee2c86177cfb96c0f96 },
  { actId := "oug_26_2026"
    docId := "309612"
    label := "OUG 26/2026 (MONITORUL OFICIAL nr. 305 din 16 aprilie 2026)"
    relRawPath := "data/raw/batch_c/oug_26_2026_309612.html"
    rawSha256Hex := "e7f030b0c2c253dff432c8f44740914c2cc9f870938efffa7a30d876c04f4739"
    rawSha256 := 0xe7f030b0c2c253dff432c8f44740914c2cc9f870938efffa7a30d876c04f4739 },
  { actId := "legea_202_2026"
    docId := "315218"
    label := "Legea 202/2026 (MONITORUL OFICIAL nr. 865 din 15 octombrie 2026)"
    relRawPath := "data/raw/batch_c/legea_202_2026_315218.html"
    rawSha256Hex := "05ac5e90e5d9259a1cf27c6d9da1ec0591c411eba601c3b1409f6d07f19ff2e9"
    rawSha256 := 0x05ac5e90e5d9259a1cf27c6d9da1ec0591c411eba601c3b1409f6d07f19ff2e9 },
  { actId := "legea_213_2026"
    docId := "316193"
    label := "Legea 213/2026 (MONITORUL OFICIAL nr. 945 din 12 noiembrie 2026)"
    relRawPath := "data/raw/batch_c/legea_213_2026_316193.html"
    rawSha256Hex := "5b88a37c04613afb8726f021fd2c893443e3a75c9b278f7922b4a91cd870239f"
    rawSha256 := 0x5b88a37c04613afb8726f021fd2c893443e3a75c9b278f7922b4a91cd870239f },
  { actId := "omf_987_2026"
    docId := "313434"
    label := "OMF 987/2026 (MONITORUL OFICIAL nr. 678 din 17 august 2026)"
    relRawPath := "data/raw/batch_c/omf_987_2026_313434.html"
    rawSha256Hex := "93fe9a76847740b57dd7b02cde682d6a777daf6211006a7d95c6f0fd3f9fdf93"
    rawSha256 := 0x93fe9a76847740b57dd7b02cde682d6a777daf6211006a7d95c6f0fd3f9fdf93 },
  { actId := "omf_540_2025"
    docId := "296616"
    label := "OMF 540/2025 (MONITORUL OFICIAL nr. 331 din 14 aprilie 2025)"
    relRawPath := "data/raw/batch_c/omf_540_2025_296616.html"
    rawSha256Hex := "bef67e7e418114d7e8ca30e0f50736487fbe79456d924a9efda4318b99dc82f2"
    rawSha256 := 0xbef67e7e418114d7e8ca30e0f50736487fbe79456d924a9efda4318b99dc82f2 },
  { actId := "omf_5_2026"
    docId := "306492"
    label := "OMF 5/2026 (MONITORUL OFICIAL nr. 37 din 19 ianuarie 2026)"
    relRawPath := "data/raw/batch_c/omf_5_2026_306492.html"
    rawSha256Hex := "ccbe521e259b6c3a809a640e77f58a00dd8525f9d00d63ed509c082328d3ec82"
    rawSha256 := 0xccbe521e259b6c3a809a640e77f58a00dd8525f9d00d63ed509c082328d3ec82 },
  { actId := "oug_6_2026"
    docId := "307523"
    label := "OUG 6/2026 (MONITORUL OFICIAL nr. 137 din 20 februarie 2026)"
    relRawPath := "data/raw/batch_c/oug_6_2026_307523.html"
    rawSha256Hex := "c08f167be93c56e1dfc0bc31499d171182b93bafba91d166cc898fee4b9d4e86"
    rawSha256 := 0xc08f167be93c56e1dfc0bc31499d171182b93bafba91d166cc898fee4b9d4e86 },
  { actId := "oug_7_2026"
    docId := "307573"
    label := "OUG 7/2026 (MONITORUL OFICIAL nr. 146 din 25 februarie 2026)"
    relRawPath := "data/raw/batch_c/oug_7_2026_307573.html"
    rawSha256Hex := "9a53d970252d11ad696ff010ab541aafa59b11aa51c969dccdcf8b099eb75803"
    rawSha256 := 0x9a53d970252d11ad696ff010ab541aafa59b11aa51c969dccdcf8b099eb75803 },
  { actId := "oug_13_2026"
    docId := "308122"
    label := "OUG 13/2026 (MONITORUL OFICIAL nr. 181 din 9 martie 2026)"
    relRawPath := "data/raw/batch_c/oug_13_2026_308122.html"
    rawSha256Hex := "e17b2498ecd2c58e0352fe2f2269a4507e7124e3950dc2fb1866d026825ee7c7"
    rawSha256 := 0xe17b2498ecd2c58e0352fe2f2269a4507e7124e3950dc2fb1866d026825ee7c7 },
  { actId := "oug_17_2026"
    docId := "308251"
    label := "OUG 17/2026 (MONITORUL OFICIAL nr. 199 din 13 martie 2026)"
    relRawPath := "data/raw/batch_c/oug_17_2026_308251.html"
    rawSha256Hex := "8c2ee1ff9a01c7d31b15fedd747129c184e54a005d77f513fc953be706b010ab"
    rawSha256 := 0x8c2ee1ff9a01c7d31b15fedd747129c184e54a005d77f513fc953be706b010ab },
  { actId := "oug_38_2026"
    docId := "310375"
    label := "OUG 38/2026 (MONITORUL OFICIAL nr. 393 din 8 mai 2026)"
    relRawPath := "data/raw/batch_c/oug_38_2026_310375.html"
    rawSha256Hex := "2004cb9caadc8cc144714e8cdf680bc3fcf9a3b065d621ddb36adb9c288f3c48"
    rawSha256 := 0x2004cb9caadc8cc144714e8cdf680bc3fcf9a3b065d621ddb36adb9c288f3c48 },
  { actId := "legea_137_2026"
    docId := "312234"
    label := "Legea 137/2026 (MONITORUL OFICIAL nr. 574 din 13 iulie 2026)"
    relRawPath := "data/raw/batch_c/legea_137_2026_312234.html"
    rawSha256Hex := "55d0a7f688e65dd4303da814618dc45aa7d17d058c91f070e2866f1a9611f8f6"
    rawSha256 := 0x55d0a7f688e65dd4303da814618dc45aa7d17d058c91f070e2866f1a9611f8f6 },
  { actId := "legea_170_2026"
    docId := "313247"
    label := "Legea 170/2026 (MONITORUL OFICIAL nr. 648 din 5 august 2026)"
    relRawPath := "data/raw/batch_c/legea_170_2026_313247.html"
    rawSha256Hex := "6e4e24912d588ddc8d778b9480cad6d67a38b8ca37978792cea61ac119b68449"
    rawSha256 := 0x6e4e24912d588ddc8d778b9480cad6d67a38b8ca37978792cea61ac119b68449 },
  { actId := "legea_199_2026"
    docId := "315212"
    label := "Legea 199/2026 (MONITORUL OFICIAL nr. 865 din 15 octombrie 2026)"
    relRawPath := "data/raw/batch_c/legea_199_2026_315212.html"
    rawSha256Hex := "afa3e1a2cdbb18337e36608b769660cba6d2d85e12c41e86e394fc7ef58bbdb7"
    rawSha256 := 0xafa3e1a2cdbb18337e36608b769660cba6d2d85e12c41e86e394fc7ef58bbdb7 },
  { actId := "legea_204_2026"
    docId := "315641"
    label := "Legea 204/2026 (MONITORUL OFICIAL nr. 886 din 22 octombrie 2026)"
    relRawPath := "data/raw/batch_c/legea_204_2026_315641.html"
    rawSha256Hex := "89f3e5e17c8f8dca61392f13ced71e6084277bce4979331f6d87ae2a7d9cda44"
    rawSha256 := 0x89f3e5e17c8f8dca61392f13ced71e6084277bce4979331f6d87ae2a7d9cda44 },
  { actId := "oug_43_2026"
    docId := "315973"
    label := "OUG 43/2026 (MONITORUL OFICIAL nr. 915 din 30 octombrie 2026)"
    relRawPath := "data/raw/batch_c/oug_43_2026_315973.html"
    rawSha256Hex := "128ef5055ec7fd315e0299b836bc92735d1347b41bbcfd062873ae517cdce1d5"
    rawSha256 := 0x128ef5055ec7fd315e0299b836bc92735d1347b41bbcfd062873ae517cdce1d5 },
  { actId := "oug_47_2026"
    docId := "316685"
    label := "OUG 47/2026 (MONITORUL OFICIAL nr. 987 din 26 noiembrie 2026)"
    relRawPath := "data/raw/batch_c/oug_47_2026_316685.html"
    rawSha256Hex := "f743aef0579844a26b50663da43f148c603e7ed672d53bf3e0ae6333ca99f7ef"
    rawSha256 := 0xf743aef0579844a26b50663da43f148c603e7ed672d53bf3e0ae6333ca99f7ef },
  { actId := "iccj_ril_6_2026"
    docId := "310999"
    label := "ICCJ RIL 6/2026 (MONITORUL OFICIAL nr. 443 din 26 mai 2026)"
    relRawPath := "data/raw/batch_c/iccj_ril_6_2026_310999.html"
    rawSha256Hex := "0b6fc1109a72e27131eb7850e702fa60818dbaedf25ac7596def22736c28824a"
    rawSha256 := 0x0b6fc1109a72e27131eb7850e702fa60818dbaedf25ac7596def22736c28824a },
  { actId := "iccj_hp_67_2026"
    docId := "312274"
    label := "ICCJ HP 67/2026 (MONITORUL OFICIAL nr. 580 din 15 iulie 2026)"
    relRawPath := "data/raw/batch_c/iccj_hp_67_2026_312274.html"
    rawSha256Hex := "9e536b5e666ab9a5232a3f132868a68d711121cd0c26315dbaf209544c2ef981"
    rawSha256 := 0x9e536b5e666ab9a5232a3f132868a68d711121cd0c26315dbaf209544c2ef981 },
  { actId := "iccj_hp_94_2026"
    docId := "316446"
    label := "ICCJ HP 94/2026 (MONITORUL OFICIAL nr. 967 din 20 noiembrie 2026)"
    relRawPath := "data/raw/batch_c/iccj_hp_94_2026_316446.html"
    rawSha256Hex := "46dd7c600f9f1413681bc7ec56e9e9c0c6518e2835cb0c308d2e73b47c649a59"
    rawSha256 := 0x46dd7c600f9f1413681bc7ec56e9e9c0c6518e2835cb0c308d2e73b47c649a59 }
]

/-!
## 4. Pinned Live & Historical BNR / ECB FX Feeds Verified 2026-12-11 (5 Feeds)
-/

def batchCFxPins : List BatchCFxPin := [
  { feedId := "bnr_daily_2026_12_11"
    label := "BNR Daily FX XML (2026-12-11 EUR/RON = 5.3496)"
    relRawPath := "data/raw/batch_c/bnr_nbrfxrates.xml"
    rawSha256Hex := "9deefa8376c6b0c39ad2a2e3ce91f1590198db00ab7274f01aec4066367a5418"
    rawSha256 := 0x9deefa8376c6b0c39ad2a2e3ce91f1590198db00ab7274f01aec4066367a5418
    rateRon4 := 53496
    rateDay := ymd 2026 12 11 },
  { feedId := "bnr_2026_annual_ytd"
    label := "BNR 2026 Annual FX XML (237 business days YTD, latest 2026-12-11 = 5.3496)"
    relRawPath := "data/raw/batch_c/bnr_nbrfxrates2026.xml"
    rawSha256Hex := "b70571606df0c7f3f7693ab8a9dd9ce93e21ae5452250139335131efcb2a6eb7"
    rawSha256 := 0xb70571606df0c7f3f7693ab8a9dd9ce93e21ae5452250139335131efcb2a6eb7
    rateRon4 := 53496
    rateDay := ymd 2026 12 11 },
  { feedId := "bnr_2025_closing_verification"
    label := "BNR 2025 Annual FX XML Verification (2025-12-31 close = 5.0985, unchanged)"
    relRawPath := "data/raw/batch_c/bnr_nbrfxrates2025.xml"
    rawSha256Hex := "afbdbadbc54a0d99ee8867d0ca9afd4d3dfd1e8a626b083a1b7d483becb26c23"
    rawSha256 := 0xafbdbadbc54a0d99ee8867d0ca9afd4d3dfd1e8a626b083a1b7d483becb26c23
    rateRon4 := 50985
    rateDay := ymd 2025 12 31 },
  { feedId := "ecb_daily_2026_12_11"
    label := "ECB Daily Eurofxref XML (2026-12-11 EUR/RON = 5.3491)"
    relRawPath := "data/raw/batch_c/ecb_eurofxref_daily.xml"
    rawSha256Hex := "4ef29add9d31dfdd2f962b4b9fdf8409aef93cfc80c941f2f85d50f7d8b4529f"
    rawSha256 := 0x4ef29add9d31dfdd2f962b4b9fdf8409aef93cfc80c941f2f85d50f7d8b4529f
    rateRon4 := 53491
    rateDay := ymd 2026 12 11 },
  { feedId := "ecb_2018_01_18_verification"
    label := "ECB EXR 2018-01-18 CSV Verification (EUR/RON = 4.6480, unchanged)"
    relRawPath := "data/raw/batch_c/ecb_2018_01_18.csv"
    rawSha256Hex := "76b54e9b5cfebb19320c497bb3e4394326eb67871341aa37cfa6a491e920105b"
    rawSha256 := 0x76b54e9b5cfebb19320c497bb3e4394326eb67871341aa37cfa6a491e920105b
    rateRon4 := 46480
    rateDay := ymd 2018 1 18 }
]

/-!
## 5. Pinned ANAF Bilateral DTT Index & EUR-Lex Social Security Coordination Sources (3 Raw Files + DTT JSON)
-/

def batchCEuTreatyPins : List BatchCEuTreatyPin := [
  { pinId := "anaf_dtt_index"
    label := "ANAF Bilateral DTT Index (Conventii.htm, 90 treaties: 88 active + 2 suspended BY/RU)"
    relRawPath := "data/raw/batch_c/anaf_conventii_index.htm"
    rawSha256Hex := "0bab5834e5077a14417a1afb395f1523371f2bee321db45d905bb0f48c7b61df"
    rawSha256 := 0x0bab5834e5077a14417a1afb395f1523371f2bee321db45d905bb0f48c7b61df },
  { pinId := "eurlex_reg_883_2004"
    label := "Regulation (EC) No 883/2004 consolidated 2026-11-01 (CELEX:02004R0883-20261101)"
    relRawPath := "data/raw/batch_c/eurlex_02004R0883_20261101.xhtml"
    rawSha256Hex := "bf0310e795ff29771155a8f888de1f3c7d197844305e76cb9cd6851f5de25eaa"
    rawSha256 := 0xbf0310e795ff29771155a8f888de1f3c7d197844305e76cb9cd6851f5de25eaa },
  { pinId := "eurlex_reg_987_2009"
    label := "Implementing Regulation (EC) No 987/2009 consolidated 2026-11-01 (CELEX:02009R0987-20261101)"
    relRawPath := "data/raw/batch_c/eurlex_02009R0987_20261101.xhtml"
    rawSha256Hex := "865b106458df1b8567f98f07b55a73ccf2da15005b40fa3ff8acacebd42cc574"
    rawSha256 := 0x865b106458df1b8567f98f07b55a73ccf2da15005b40fa3ff8acacebd42cc574 }
]

/-- Canonical SHA-256 hex digest of `data/processed/batch_c_dtt.json` (90 treaties + 100 pinned files + EU 883/987). -/
def batchCTreatyJsonSha256Hex : String :=
  "a4d01ba0613aa01c1aa17d96710e9d8b21b98a92d0f9baa4f437be4d90c5813d"

/-- Canonical 256-bit `Nat` SHA-256 digest of `data/processed/batch_c_dtt.json`. -/
def batchCTreatyJsonSha256 : Nat :=
  0xa4d01ba0613aa01c1aa17d96710e9d8b21b98a92d0f9baa4f437be4d90c5813d

/-!
## 6. Grounded Statutory Date, Rate, Threshold & Count Constants
-/

/-- Live BNR daily EUR/RON exchange rate on 2026-12-11 (`5.3496` RON/EUR, scaled x10000). -/
def bnrSnapshotEurRon4 : Nat := 53496

/-- Live ECB daily EUR/RON reference rate on 2026-12-11 (`5.3491` RON/EUR, scaled x10000). -/
def ecbSnapshotEurRon4 : Nat := 53491

/-- Business days YTD recorded in BNR 2026 annual FX archive through 2026-12-11. -/
def bnrAnnualBusinessDaysYtd : Nat := 237

/-- Unchanged historical BNR closing EUR/RON rate on 2025-12-31 (`5.0985`, scaled x10000). -/
def bnrYearEndEurRon4 : Nat := 50985

/-- Unchanged historical ECB reference EUR/RON rate on 2018-01-18 (`4.6480`, scaled x10000). -/
def ecbEurRon2018Jan18Ron4 : Nat := 46480

/-- Total bilateral double-taxation treaties listed in ANAF `Conventii.htm` (`88 active + 2 suspended`). -/
def treatyTotalCount : Nat := 90

/-- Active in-force bilateral double-taxation treaties in ANAF `Conventii.htm`. -/
def treatyActiveCount : Nat := 88

/-- Suspended bilateral double-taxation treaties in ANAF `Conventii.htm` (`BY`, `RU`). -/
def treatySuspendedCount : Nat := 2

/-- Total individual treaty, amending-protocol, and OMAE suspension files pinned in `data/raw/batch_c/anaf_conventii/`. -/
def treatyPinnedTreatyFilesCount : Nat := 100

/-- Pillar 2 consolidated MNE/large domestic group revenue threshold (`Legea nr. 431/2023`, Art. 2(1)): `750,000,000 EUR`. -/
def pillar2ThresholdEur : Nat := 750000000

/-- Pillar 2 global minimum effective tax rate (`Legea nr. 431/2023`, Art. 31(1)): `15%`. -/
def pillar2MinEtrPct : Nat := 15

/-- Pillar 2 jurisdictional de minimis exclusion average revenue ceiling (`Legea nr. 431/2023`, Art. 34(1)(a)): `10,000,000 EUR`. -/
def pillar2DeMinimisRevEur : Nat := 10000000

/-- Pillar 2 jurisdictional de minimis exclusion average qualifying profit ceiling (`Legea nr. 431/2023`, Art. 34(1)(b)): `1,000,000 EUR`. -/
def pillar2DeMinimisProfitEur : Nat := 1000000

/-- RO e-Factura B2B/B2C transmission deadline (`OUG nr. 120/2021`, Art. 10(7) as amended by `OUG nr. 89/2025`): `5 working days`. -/
def eFacturaWorkingDaysDeadline : Nat := 5

/-- Effective date of `OUG nr. 89/2025` e-Factura amendments (5 working days + Art. 10(1^1)): `2026-01-01`. -/
def eFacturaOug89EffDay : Day := ymd 2026 1 1

/-- RO e-Transport strictly-greater goods gross weight threshold (`OPANAF/OAVR nr. 1337/1268/2024`, Art. 1(4)): `> 500 kg`. -/
def eTransportWeightGtKg : Nat := 500

/-- RO e-Transport strictly-greater goods value threshold excl. VAT (`OPANAF/OAVR nr. 1337/1268/2024`, Art. 1(4)): `> 10,000 RON`. -/
def eTransportValueGtLei : Nat := 10000

/-- RO e-Transport minimum vehicle maximum authorized mass (`OPANAF/OAVR nr. 1337/1268/2024`, Art. 1(4)): `2,500 kg` (`2.5 tonnes`). -/
def eTransportMmtaMinKg : Nat := 2500

/-- CPF maximum tax inspection duration for large taxpayers / secondary seats / non-residents (`Legea nr. 207/2015`, Art. 126(1)(a)): `180 days`. -/
def cpfInspectionMaxDaysLarge : Nat := 180

/-- CPF maximum tax inspection duration for medium taxpayers (`Legea nr. 207/2015`, Art. 126(1)(b)): `90 days`. -/
def cpfInspectionMaxDaysMedium : Nat := 90

/-- CPF maximum tax inspection duration for other taxpayers (`Legea nr. 207/2015`, Art. 126(1)(c)): `45 days`. -/
def cpfInspectionMaxDaysOther : Nat := 45

/-- CPF administrative tax appeal (`contestatie`) filing deadline (`Legea nr. 207/2015`, Art. 270(1)): `45 days`. -/
def cpfAppealDays : Nat := 45

/-- Regulation (EC) No 883/2004 Art. 12(1)-(2) maximum A1 posting duration: `24 months`. -/
def eu883PostingMaxMonths : Nat := 24

/-- Implementing Regulation (EC) No 987/2009 Art. 14(8) substantial multi-state activity threshold: `25%`. -/
def eu987SubstantialActivityPct : Nat := 25

/-!
## 7. Helper Predicates & Kernel-Proved Invariants
-/

/-- Executable uniqueness checker for `List String` in Core Lean. -/
def uniqueStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueStrings xs

/-- Executable uniqueness checker for `List Nat` in Core Lean. -/
def uniqueNats : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueNats xs

/-- Lookup a Batch C primary/companion law pin by exact `actId`. -/
def findBatchCLawPin (id : String) : Option BatchCLawPin :=
  batchCLawPins.find? (fun p => p.actId == id)

/-- Lookup a Batch C 2025-2026 supplemental act pin by exact `actId`. -/
def findBatchCSuppActPin (id : String) : Option BatchCSuppActPin :=
  batchCSuppActPins.find? (fun p => p.actId == id)

/-- Lookup a Batch C FX feed pin by exact `feedId`. -/
def findBatchCFxPin (id : String) : Option BatchCFxPin :=
  batchCFxPins.find? (fun p => p.feedId == id)

/-- Lookup a Batch C EU/DTT raw file pin by exact `pinId`. -/
def findBatchCEuTreatyPin (id : String) : Option BatchCEuTreatyPin :=
  batchCEuTreatyPins.find? (fun p => p.pinId == id)

/-- All 57 pinned SHA-256 hex digests across Batch C primary laws (24), supplemental acts (24), FX feeds (5), EU/DTT raw files (3), and `batch_c_dtt.json` (1). -/
def batchCAllPinHexDigests : List String :=
  (batchCLawPins.flatMap (fun p => [p.rawSha256Hex, p.keyExtractSha256Hex])) ++
  (batchCSuppActPins.map (·.rawSha256Hex)) ++
  (batchCFxPins.map (·.rawSha256Hex)) ++
  (batchCEuTreatyPins.map (·.rawSha256Hex)) ++
  [batchCTreatyJsonSha256Hex]

/-- All 57 pinned 256-bit `Nat` digests across Batch C primary laws (24), supplemental acts (24), FX feeds (5), EU/DTT raw files (3), and `batch_c_dtt.json` (1). -/
def batchCAllPinNatDigests : List Nat :=
  (batchCLawPins.flatMap (fun p => [p.rawSha256, p.keyExtractSha256])) ++
  (batchCSuppActPins.map (·.rawSha256)) ++
  (batchCFxPins.map (·.rawSha256)) ++
  (batchCEuTreatyPins.map (·.rawSha256)) ++
  [batchCTreatyJsonSha256]

/-- All 12 primary and companion Batch C legislative acts are pinned. -/
theorem batchCLawPins_count : batchCLawPins.length = 12 := by
  decide +kernel

/-- All 24 newly fetched 2025-2026 supplemental fiscal acts and binding ICCJ decisions are pinned. -/
theorem batchCSuppActPins_count : batchCSuppActPins.length = 24 := by
  decide +kernel

/-- All 5 live and historical BNR/ECB FX feeds verified on 2026-12-11 are pinned. -/
theorem batchCFxPins_count : batchCFxPins.length = 5 := by
  decide +kernel

/-- All 3 EU/DTT raw files (ANAF DTT index + EUR-Lex Reg. 883/2004 + Impl. Reg. 987/2009) are pinned. -/
theorem batchCEuTreatyPins_count : batchCEuTreatyPins.length = 3 := by
  decide +kernel

/-- Every Batch C pin has 64-character hex digests, nonzero 256-bit `Nat` digests, and unique identifiers and raw paths. -/
theorem batchC_pins_wellformed :
    batchCLawPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      p.keyExtractSha256Hex.length == 64 &&
      decide (0 < p.rawSha256) &&
      decide (0 < p.keyExtractSha256)) = true ∧
    batchCSuppActPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      decide (0 < p.rawSha256)) = true ∧
    batchCFxPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      decide (0 < p.rawSha256)) = true ∧
    batchCEuTreatyPins.all (fun p =>
      p.rawSha256Hex.length == 64 &&
      decide (0 < p.rawSha256)) = true ∧
    batchCTreatyJsonSha256Hex.length = 64 ∧
    0 < batchCTreatyJsonSha256 ∧
    uniqueStrings (batchCLawPins.map (·.actId)) = true ∧
    uniqueStrings (batchCSuppActPins.map (·.actId)) = true ∧
    uniqueStrings (batchCFxPins.map (·.feedId)) = true ∧
    uniqueStrings (batchCEuTreatyPins.map (·.pinId)) = true ∧
    uniqueStrings (
      (batchCLawPins.map (·.relRawPath)) ++
      (batchCSuppActPins.map (·.relRawPath)) ++
      (batchCFxPins.map (·.relRawPath)) ++
      (batchCEuTreatyPins.map (·.relRawPath))) = true := by
  decide +kernel

/-- All 57 SHA-256 digests pinned across Batch C are pairwise distinct in both hex and 256-bit `Nat` form. -/
theorem batchCAllPinHexDigests_unique :
    batchCAllPinHexDigests.length = 57 ∧
    batchCAllPinNatDigests.length = 57 ∧
    uniqueStrings batchCAllPinHexDigests = true ∧
    uniqueNats batchCAllPinNatDigests = true := by
  decide +kernel

/-- Live 2026-12-11 BNR/ECB FX rates and unchanged historical anchors match their pinned FX records exactly. -/
theorem batchC_fx_feeds_verified :
    (findBatchCFxPin "bnr_daily_2026_12_11").map (fun p => (p.rateRon4, p.rateDay)) =
      some (bnrSnapshotEurRon4, ymd 2026 12 11) ∧
    (findBatchCFxPin "bnr_2026_annual_ytd").map (fun p => (p.rateRon4, p.rateDay)) =
      some (bnrSnapshotEurRon4, ymd 2026 12 11) ∧
    (findBatchCFxPin "ecb_daily_2026_12_11").map (fun p => (p.rateRon4, p.rateDay)) =
      some (ecbSnapshotEurRon4, ymd 2026 12 11) ∧
    (findBatchCFxPin "bnr_2025_closing_verification").map (fun p => (p.rateRon4, p.rateDay)) =
      some (bnrYearEndEurRon4, ymd 2025 12 31) ∧
    (findBatchCFxPin "ecb_2018_01_18_verification").map (fun p => (p.rateRon4, p.rateDay)) =
      some (ecbEurRon2018Jan18Ron4, ymd 2018 1 18) ∧
    ecbSnapshotEurRon4 < bnrSnapshotEurRon4 ∧
    bnrSnapshotEurRon4 - ecbSnapshotEurRon4 = 5 ∧
    bnrAnnualBusinessDaysYtd = 237 := by
  decide +kernel

/-- ANAF bilateral DTT treaty inventory partition (`88 active + 2 suspended = 90 total`, `100` raw files pinned). -/
theorem batchC_treaty_counts_verified :
    treatyActiveCount + treatySuspendedCount = treatyTotalCount ∧
    treatyTotalCount = 90 ∧
    treatyActiveCount = 88 ∧
    treatySuspendedCount = 2 ∧
    treatyTotalCount ≤ treatyPinnedTreatyFilesCount ∧
    eu883PostingMaxMonths = 24 ∧
    eu987SubstantialActivityPct = 25 := by
  decide +kernel

/-- Statutory ordering and exact values of Pillar 2, e-Factura, e-Transport, and CPF inspection/appeal constants. -/
theorem batchC_statutory_constants_verified :
    pillar2DeMinimisProfitEur < pillar2DeMinimisRevEur ∧
    pillar2DeMinimisRevEur < pillar2ThresholdEur ∧
    pillar2MinEtrPct = 15 ∧
    eFacturaWorkingDaysDeadline = 5 ∧
    eFacturaOug89EffDay = ymd 2026 1 1 ∧
    eTransportWeightGtKg = 500 ∧
    eTransportValueGtLei = 10000 ∧
    eTransportMmtaMinKg = 2500 ∧
    cpfInspectionMaxDaysOther < cpfInspectionMaxDaysMedium ∧
    cpfInspectionMaxDaysMedium < cpfInspectionMaxDaysLarge ∧
    cpfInspectionMaxDaysMedium = 2 * cpfInspectionMaxDaysOther ∧
    cpfInspectionMaxDaysLarge = 2 * cpfInspectionMaxDaysMedium ∧
    cpfAppealDays = 45 := by
  decide +kernel

end RoFiscal.Corpus.BatchCProvenance
