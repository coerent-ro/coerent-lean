-- ABOUTME: Unified audit-remediated Gold engine for Legea 227/2015 Title VIII (Excises & Special Taxes, Arts. 335-452).
-- ABOUTME: Unifies SpecA (Neon) & SpecB (Astra), fixes all 16 statutory divergences against verbatim 2026 law, and pins 221 active Title VIII SHA-256 cites.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Corpus.BatchBProvenance
import RoFiscal.Parameters.Excise
import RoFiscal.Articles.Art342
import RoFiscal.Articles.Art335s1_344
import RoFiscal.Articles.Art345_348
import RoFiscal.Articles.Art349_353
import RoFiscal.Articles.Art439_450

namespace RoFiscal.Articles.TitleVIII

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict evalPrevWorkingDayVerdict)
open RoFiscal.Corpus.BatchBProvenance
open RoFiscal.Parameters.Excise

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests pinned against `T09.tree` & `Corpus.BatchBProvenance`)

Every operational Title VIII Fiscal Code statutory node (`Arts. 335–448^3`, `RoFiscal.Generated.CF.T09.tree`)
formalized in this Gold engine is pinned below and kernel-verified fresh against the official
`legislatie.just.ro` 2026 consolidated Fiscal Code snapshot (incorporating direct textual amendments
such as `Legea 141/2025`, `OUG 68/2025`, `OUG 89/2025`, `OUG 13/2026`, and `Legea 204/2026`; note that
`Art. 345(3^5)` hashes its codified paragraph stem in `T09.tree`).

**Cryptographically pinned Batch B & Batch A primary sources (`RoFiscal.Corpus.BatchBProvenance`):**
- **Annex 1 & Annex 2 numeric tariff tables** (`title8AnnexPins`: `title8_anexa_1` and `title8_anexa_2`,
  exact byte spans extracted from `legislatie_just_ro_171282.html`), including **Annex 2 Row 7**
  (`Art. 439(2)(g)` chewing/nasal tobacco, `OUG 68/2025` Art. I pct. 20: `1,172.45 lei/kg` for
  `2025-12-15..2026-03-31` and `1,198.28 lei/kg` from `2026-04-01`, pinned via `annex2Row7ChewingPriorBani`
  and `annex2Row7ChewingCurrentBani` and cross-checked against `mf_tabel2_09012026` & `mf_tabel4_09012026`).
- **`OUG 19/2026` + `OUG 24/2026` temporary diesel reduction** (`oug24DieselStartDay` = `2026-04-07` through
  `oug24DieselEndDay` = `2026-06-30` inclusive: `2,504.29 lei/1,000L` & `2,963.70 lei/t`), the exact
  **`2026-07-01 .. 2026-08-15` statutory gap**, and **`Legea 162/2026` + `HG 937/2026` dynamic half-month
  Platts mechanism** (`law162FirstSegmentDay` = `2026-08-16` through `hg937ExtendedEndDay` = `2027-02-01`,
  `0%..25%` 5-point steps, cross-checked against `mf_regim_accize_2026`).
- **`OMF 377/2026`** specific cigarette excise (`omf377SpecificCigaretteMilliLei` = `584.025 lei/1,000`
  from `2026-04-01`) and **`Legea 141/2025 Art. V(2)`** (`576.360 lei/1,000` for `2025-08-01..2026-03-31`,
  pinned in Batch A `ee46f1e5...` and cross-referenced in `data/processed/batch_b_title8.json`).
- **24-month INS IPC Total series (`insCpiEvidence`)**: computed directly from `insCpiCurSum100` (`790361762`)
  and `insCpiRefSum100` (`487816535`) -> `insCpiFactorBps` (`16202` = `1.6202`), verified by
  `ins_cpi_2026_exact_ratio_verified` and cross-checked on all 16 rows 13–18 against `mf_tabel1_09012026`.
-/

/-- All 221 operational Titlul VIII statutory nodes pinned fresh against `T09.tree`. -/
def titleVIII_cites : List Cite := [
  -- General scope, definitions, chargeable event, exigibilitate, release for consumption, taxpayers (Arts. 335-341)
  { art := 33500, para :=  100, textSha := 0x8ae572cebefac6f4a48d3b60af0aeb44d6c0b7c5aa0783e7cef5ad342f5dc1da }, -- Art. 335(1)
  { art := 33500, para :=  200, textSha := 0x68375d929df560afad41731009315ae53707a561473e6a7b554606fe5eb0e8ea }, -- Art. 335(2)
  { art := 33600, para :=    0, textSha := 0xd8fd2cb8271a2625a97b9429892b6be6781cc8deb386d689d293930cca4b310c }, -- Art. 336
  { art := 33800, para :=    0, textSha := 0xb592663087faf5704f8b11b6fb59531dd0b859fb8045507a52333a7a6b9c906c }, -- Art. 338
  { art := 33900, para :=  100, textSha := 0xb64a679d740ca6a8a6b90addece0538a693546b3f28fc4aaf62ccf7016aaa80d }, -- Art. 339(1)
  { art := 33900, para :=  200, textSha := 0x796f7afdce7629f12643a09fc371110e1d7ce5412314ef18b6a60f8c2de6aef0 }, -- Art. 339(2)
  { art := 34000, para :=  100, textSha := 0x86936ec0354df3997b1dc2ce970ea4c3830711acbdb32962febfcbfce3acf221 }, -- Art. 340(1)
  { art := 34000, para :=  200, textSha := 0xd855d456ad297256974d5286c28ce001ab869c4e0a7f73f22f2726b7a110660f }, -- Art. 340(2)
  { art := 34000, para :=  300, textSha := 0xc6ed531710c4ca6952bb4a7aff60fd94952b0da267f2117519c756ed92cd1ede }, -- Art. 340(3)
  { art := 34000, para :=  400, textSha := 0x45eddc0db2b941437436364717ceed5709c4d4ff008915db640d6c03584ea94a }, -- Art. 340(4)
  { art := 34000, para :=  500, textSha := 0xef12aaa96c938a4eb170aed213a9d056e1636431be5ba141117404e302f66ab8 }, -- Art. 340(5)
  { art := 34000, para :=  600, textSha := 0xaf19dac19d48f795fb9febcfeef719901938a3ab73e89c24bea1bcf792aa807b }, -- Art. 340(6)
  { art := 34000, para :=  700, textSha := 0xb47f85ee46fa17462881022a80f6f8b88fab59d3933cd78ff3101c34e11cb861 }, -- Art. 340(7)
  { art := 34000, para :=  900, textSha := 0x3991a92f3afae30575ac7925df82b0c15882f5851034a6df3ddbbff002e0845e }, -- Art. 340(9)
  { art := 34000, para := 1000, textSha := 0x1053a65c133e45fac430728feffe861d4893e24e2928c0dfc5cdbf819efce548 }, -- Art. 340(10)
  { art := 34000, para := 1100, textSha := 0xdd94d306e8b09cf3b0969eb75024be5de6a08ecda01622c9e4b4c776f82ebf82 }, -- Art. 340(11)
  { art := 34000, para := 1101, textSha := 0x2fec424b2b9ada9184262c02a88d674c009c1d7f8b9f82941905d687a03f60b4 }, -- Art. 340(11^1)
  { art := 34000, para := 1102, textSha := 0xa25eec34d2c325edf48b5cd90fc5092f1a2bb01d0dd7022898933d975452e17c }, -- Art. 340(11^2)
  { art := 34000, para := 1200, textSha := 0x94a7e0799ac3432c696469fc7e159dbeaf0cd7e1179fe8793a4f3413bc23e7df }, -- Art. 340(12)
  { art := 34000, para := 1300, textSha := 0xa218b4c2de0f728fe4365646acbe8133ae125eddfeb07655c86e3e025a87c958 }, -- Art. 340(13)
  { art := 34000, para := 1400, textSha := 0xa3d25937126fce13ae35c55f2fe2e89ddab3fbad1574aa7700e141b054d0875b }, -- Art. 340(14)
  { art := 34100, para :=  100, textSha := 0xb2937baf5370fdcc3a5c6c0b08f1ee54c32e2481dafce0b97f7b2725b6110ce0 }, -- Art. 341(1)
  { art := 34100, para :=  200, textSha := 0xf98d312b778000561f7b095cbb27e4c70e6a1972587876dcc4a2044132934fb9 }, -- Art. 341(2)
  -- Excise levels, CPI indexation, calculation, payment deadlines, declarations, guarantees (Arts. 342-348)
  { art := 34200, para :=  100, textSha := 0x60f84c665e1c7776e7c5af9ac61a5bf4138e0f54f27350b8322d06e26d6dc9a3 }, -- Art. 342(1)
  { art := 34200, para :=  101, textSha := 0x8020400e654f7b001a6eabc19ecd253a49873072bf54862bfa5484b519952694 }, -- Art. 342(1^1)
  { art := 34200, para :=  102, textSha := 0xfac985ea53e583f129930ebd575cab8cc72864ce141d09f44e0a966b436bcd1a }, -- Art. 342(1^2)
  { art := 34200, para :=  103, textSha := 0xe03eb1d5ced814d43b075f4e96a4eccb96fa3334ac31f2b2864b9ffcf9339ddc }, -- Art. 342(1^3)
  { art := 34200, para :=  104, textSha := 0xe3cb048a961d31be65b333bf05ddd58531810885bcf7739803d7140b6d51b032 }, -- Art. 342(1^4)
  { art := 34200, para :=  105, textSha := 0x0c262a3d69a8fb5249cd7365700dc6738ac8565eadc9657e343d31b74af10013 }, -- Art. 342(1^5)
  { art := 34200, para :=  106, textSha := 0x9191af505487d0001ef42de8a0991d464fb8433dc89b829c8a513e9ebb079e60 }, -- Art. 342(1^6)
  { art := 34200, para :=  108, textSha := 0x08b6e3641cea43777d301fecc7ec3851e20aa4a248271317ebc87e88bf6286cd }, -- Art. 342(1^8)
  { art := 34200, para :=  109, textSha := 0x6d36664c2ad484575da8ab61a97d501dc4934c9ad4d66a0bae807b5b665e4083 }, -- Art. 342(1^9)
  { art := 34200, para :=  110, textSha := 0xf87b432fdb9b8b4a8a3c0c7f937f15a449e8ca942384ff7435b9182a4f6fc067 }, -- Art. 342(1^10)
  { art := 34200, para :=  111, textSha := 0x43f4b76c1c67bebc3fbb60934b261669e63e69414922551789cbedf1f3edcdc1 }, -- Art. 342(1^11)
  { art := 34200, para :=  200, textSha := 0xc3270f7e1891e26fa5cc4c0b55a7a0eb90fc855f32c7ebb7ca09c2e2e6f974dc }, -- Art. 342(2)
  { art := 34200, para :=  300, textSha := 0x0b17cd659f044b8d73521c251eef247a7bed0a88252ee59ffd39169f7bafff13 }, -- Art. 342(3)
  { art := 34200, para :=  400, textSha := 0x012c00c8d279e5ccd5de3f255def1e958eccf0bd9bb01741abb3367f2a9a6a46 }, -- Art. 342(4)
  { art := 34200, para :=  700, textSha := 0xccc7ca27737af5f5599a1246b54dc1ea14338a8bf3e4371816ff0b5de93ef39d }, -- Art. 342(7)
  { art := 34200, para :=  800, textSha := 0xfac38fc0a41009c53190b10b4a8786469c48edc889dce8c9e1537a6210349ff7 }, -- Art. 342(8)
  { art := 34200, para :=  900, textSha := 0x454b9b826292d551131f2a607724713f4a2a7d2dd0b2d4ba3d3e7c6e8a2199fd }, -- Art. 342(9)
  { art := 34200, para := 1000, textSha := 0x761c7f1c663b25a1291086a641627ee47669fa7ebf316d73ed2c45bbc49f9d14 }, -- Art. 342(10)
  { art := 34200, para := 1400, textSha := 0xc5a5e59511411b54fe81ac83b60bd73c225c9250b82bc317564ef3a9d10e82f1 }, -- Art. 342(14)
  { art := 34200, para := 1500, textSha := 0x88838d9492dba57f425b533ead8c8fac06bf853ef8a5f32c15ada6e3b9262eef }, -- Art. 342(15)
  { art := 34200, para := 1700, textSha := 0x0139e31594deddf5300c28afba0569ce42724ff12cd7bfa7c40beb95ff3135c4 }, -- Art. 342(17)
  { art := 34200, para := 1800, textSha := 0xbaa53172ae792a5d18c9d8eb74fe2fdf6455ac4e9a9424d1ebda1ec596f96b2c }, -- Art. 342(18)
  { art := 34200, para := 2000, textSha := 0x4ba4d2acfdc25537e73ef70cd11436f3f437738f2e582a09c2b0981a60844b57 }, -- Art. 342(20)
  { art := 34200, para := 2100, textSha := 0x12d622b2d230167c2f65100cf2a8690b92d0b0e294db90835a1c1affa196b39f }, -- Art. 342(21)
  { art := 34300, para :=  100, textSha := 0xf36d2aa247a52eb1d80889dce0f25aa95943bbf7b7163242a7d0ecdc87fe4be9 }, -- Art. 343(1)
  { art := 34300, para :=  200, textSha := 0xe2e5fa188883a8ba6cd0e84e560e7a0cb95f9254348c5cfbdc4f680c196b5762 }, -- Art. 343(2)
  { art := 34300, para :=  400, textSha := 0xaf98436147d5849e49787c4feda6969b7cfd91f10446d4e3b19557560b4bb25c }, -- Art. 343(4)
  { art := 34300, para :=  500, textSha := 0xacf56b06d72becfcefe7a06f45e79ef526fb198bbbc6d75a7afacb3695170562 }, -- Art. 343(5)
  { art := 34300, para :=  600, textSha := 0xbe52a3cb5ce236c4451cb3e4af635f87fb79afda02b70f3ae84ed103367c24aa }, -- Art. 343(6)
  { art := 34300, para :=  700, textSha := 0x27172301004fcaada03ddbb26fe8508af2758362597ccc8f388cc255b6e5bdc7 }, -- Art. 343(7)
  { art := 34300, para :=  800, textSha := 0x4c0c24d072d0d55e70c4292b6df6782fdcf5d030c4a41158d7cf937c2c880968 }, -- Art. 343(8)
  { art := 34300, para :=  900, textSha := 0xcd6d215f82acd5276088abde88e3ef2c2acc5574ac2822cef7a253004632c81a }, -- Art. 343(9)
  { art := 34300, para := 1000, textSha := 0xcd152bae62280d62cbd0a937bed9e6822654a42c62bc9d118084a7ab7577efa2 }, -- Art. 343(10)
  { art := 34300, para := 1100, textSha := 0x6fb1e31657196208e629b9ea158fadafba5f2ec0c04433f14e4f5f7aabb785ac }, -- Art. 343(11)
  { art := 34500, para :=  100, textSha := 0x1f8e5f370d9bae8adf64a5ebfd488c5f2962a56310234b622d76a0eb49df9510 }, -- Art. 345(1)
  { art := 34500, para :=  200, textSha := 0x41f06fda05a88c024540a5b6d04315c135766049e086b8c539b7b9f57e04f6e6 }, -- Art. 345(2)
  { art := 34500, para :=  300, textSha := 0x84fdcad72586887090655109b57f1ecc87adf4a72aef6ab7ad26316936444bad }, -- Art. 345(3)
  { art := 34500, para :=  301, textSha := 0x873dd534a9c53e0c8170c161b7bef13315f68130dd14039b16ffd689e7b46767 }, -- Art. 345(3^1)
  { art := 34500, para :=  302, textSha := 0xf8b2f9677e70d575bfbaa2aa9e35c66e3ad2a2a901f45e0d4c4d12e29adafa85 }, -- Art. 345(3^2)
  { art := 34500, para :=  303, textSha := 0xb12bd2d95ffadeb8d1eb09ef8451c517fb92d594354379de6486f2cbb73a1f8f }, -- Art. 345(3^3)
  { art := 34500, para :=  305, textSha := 0xae6784a2f75519d304671c5991a8a784353837bcaa477485abb7544d19597eb0 }, -- Art. 345(3^5)
  { art := 34500, para :=  400, textSha := 0x7f16a2c0549df88e0d332a1d5f54f59d81c5d955fc2ac42ca6d7e1de63d3b826 }, -- Art. 345(4)
  { art := 34500, para :=  800, textSha := 0xf0020ef61313b84a59be1ab35dda1e1dd4448012db263f133687f81fe725d03c }, -- Art. 345(8)
  { art := 34500, para := 1000, textSha := 0xb9bfb409022c1422c3054b6b80bfc1d9ceeb0a8786b09e0b3662e05816b4e6ef }, -- Art. 345(10)
  { art := 34600, para :=  100, textSha := 0x497539874451ac7811a8f881b4fb0f43234649ed10b1532877a336611a7a3c2d }, -- Art. 346(1)
  { art := 34600, para :=  200, textSha := 0x7d4a4d70bf30ff30e7db76370b5a27664ae5d3ef9ff7314429b565229da4ed6f }, -- Art. 346(2)
  { art := 34600, para :=  300, textSha := 0x506d77f919df9f3e8d1f0705233fa05bd93fd5f4ef1d47bcacaa4211e2b39cf1 }, -- Art. 346(3)
  { art := 34600, para :=  400, textSha := 0xc827d0965b2a3e24f0e2ec1792dc0d44858b2504e515526497c3e7c8591637ff }, -- Art. 346(4)
  { art := 34800, para :=  100, textSha := 0x54d26faf9ae12c62005f2210682f58169adad839ee6ba94ea1ad65039069470c }, -- Art. 348(1)
  { art := 34800, para :=  101, textSha := 0x80e4095e77378244dea7c7089ee4fecc1ec2b754ebb2325a637e2ce8e0b9e449 }, -- Art. 348(1^1)
  { art := 34800, para :=  103, textSha := 0xa7b17bae5f8e46a3463f62f6ff793f9ca826e6a94ec7b8d4d7e3ca3878228d12 }, -- Art. 348(1^3)
  { art := 34800, para :=  104, textSha := 0x104aa9d1e7efeb5a7bccf74c54a95c9c2e11943ddceb9645c96befe81c0715ad }, -- Art. 348(1^4)
  { art := 34800, para :=  106, textSha := 0x56eacc8d957ca7630683d1dd5e5ddeb4bdc37b9550061f5c409a61f3f26b4e8a }, -- Art. 348(1^6)
  { art := 34800, para :=  200, textSha := 0x711204bdc365cec3b658b1d2cfe85b7c3c223ae0c50b001875aa754252942af4 }, -- Art. 348(2)
  { art := 34800, para :=  400, textSha := 0x935001986115ebdb379e2093dcfa213a82fa2b8f8853f78aabb1f4a8c29c84dc }, -- Art. 348(4)
  { art := 34800, para :=  500, textSha := 0xa91de406fc0fb2d7504ca82f9919b34a2c6c9d3c6983cf0afbde48942f531ef0 }, -- Art. 348(5)
  { art := 34800, para :=  800, textSha := 0x0f3f82fef2aff968e9638b3f67f6bd490e42c102d0e78100df237710a0f11f31 }, -- Art. 348(8)
  -- Alcohol & Alcoholic Beverages (Arts. 349-353)
  { art := 34900, para :=  100, textSha := 0x177da52d658d3740661667ffbdf4132934d57da4d7f8ad15d501e129dc6954ef }, -- Art. 349(1)
  { art := 34900, para :=  200, textSha := 0xd47902dd68ea744b3b51cfa003b498e7877a8f8a20629e8435274af023dbad76 }, -- Art. 349(2)
  { art := 34900, para :=  300, textSha := 0x742051df1e036f42d8649eeda2c5aeaa9f948fa7cdb1512577b5393f278c4d94 }, -- Art. 349(3)
  { art := 34900, para :=  400, textSha := 0x8b5c2fdcfc53b65dc39ae28f141a096c304f80e530a282dedbc92fc6ddc8c912 }, -- Art. 349(4)
  { art := 34900, para :=  500, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 349(5)
  { art := 34900, para :=  600, textSha := 0x828336eaaa776e27dabf497688f63ce1b213f9d2a6759af58167a704472ea822 }, -- Art. 349(6)
  { art := 34900, para :=  700, textSha := 0xa9107a487829f42315162f593f3e0240f9f645d6d65c54b587988118f41b43f0 }, -- Art. 349(7)
  { art := 35000, para :=  100, textSha := 0xf59c5529b69f009b3b69c02c04758c568fa4da0984ee0e79488af875c6f0fe2f }, -- Art. 350(1)
  { art := 35000, para :=  200, textSha := 0x3e270742ee72dcc89c943136e02256dcdfb5de07443c1402aab403a332cde564 }, -- Art. 350(2)
  { art := 35000, para :=  300, textSha := 0x4ce2cf461b65cdffb69088d1ca354495378c9019ee6267d441762afa91f53c75 }, -- Art. 350(3)
  { art := 35000, para :=  400, textSha := 0x55190d88427cf877cccf0c9cc50912480c1c5eada97da6db6c964eab1052121f }, -- Art. 350(4)
  { art := 35000, para :=  500, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 350(5)
  { art := 35000, para :=  600, textSha := 0x4854e396488ee65f445d4a0b89ccfff8558db08cbd2b93f1937e3d929da1671f }, -- Art. 350(6)
  { art := 35000, para :=  700, textSha := 0xa9107a487829f42315162f593f3e0240f9f645d6d65c54b587988118f41b43f0 }, -- Art. 350(7)
  { art := 35100, para :=  100, textSha := 0x167c2186e8a3f9e7a6e642e7955e552597de392df36fce185b5b28153e4df96f }, -- Art. 351(1)
  { art := 35100, para :=  101, textSha := 0x3c52d5ee0c73eac548ef354d3e25a8435b22b8fada6262f57256fc89a50814a1 }, -- Art. 351(1^1)
  { art := 35100, para :=  102, textSha := 0x94df94104e4e0d2c2bec216a6ce623fe57a9a15cc824f27bf7161a8a0f1c5056 }, -- Art. 351(1^2)
  { art := 35100, para :=  300, textSha := 0x6e2c54556849a03af57fbef145ae3f51d0220270e8c208204cd7430044ceca31 }, -- Art. 351(3)
  { art := 35100, para :=  400, textSha := 0x32a1c9f5d65a076d068b0ded8379332573458d8b978b0032fee9893c6992a979 }, -- Art. 351(4)
  { art := 35100, para :=  500, textSha := 0x9e23cbba896cce3a6927ed6cdea68bb8668ec52fbc5a9d9fce117aae5f4d9b6c }, -- Art. 351(5)
  { art := 35100, para :=  700, textSha := 0x0ace751957f7976bcc21dcc567f25b9aeab296ab9a535b11175aec920c44a85c }, -- Art. 351(7)
  { art := 35100, para :=  900, textSha := 0xbb17266a0f92eedfc3767433c4d0f95f4ce9d9eb7183e638c6ba4c36deeef7e9 }, -- Art. 351(9)
  { art := 35100, para := 1000, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 351(10)
  { art := 35100, para := 1100, textSha := 0xfc56fc6d8c3073fe90d33745a2576c711be9bc9a2933a787ba752988fb8aaf60 }, -- Art. 351(11)
  { art := 35100, para := 1200, textSha := 0xa9107a487829f42315162f593f3e0240f9f645d6d65c54b587988118f41b43f0 }, -- Art. 351(12)
  { art := 35200, para :=  100, textSha := 0x607bbac8e52b2cbd5d1a41904119a8872da154a10ca67674f8616865f21c7b5e }, -- Art. 352(1)
  { art := 35200, para :=  200, textSha := 0x7d145a7ab2536b5434ed0def7e861b0dc81e2882dd5fcddf7e94088554085059 }, -- Art. 352(2)
  { art := 35300, para :=  100, textSha := 0xad0ba2fdc4a82a3a72025143b23d63b4ae9c93dff7789eb00a76ac5cf8aa6e4c }, -- Art. 353(1)
  { art := 35300, para :=  200, textSha := 0xc1ce55ae1040c7b937afbf08a54709a59b3aba03c7873f4dcf22cc8f99e64941 }, -- Art. 353(2)
  { art := 35300, para :=  300, textSha := 0xd0ab48e6f096bcab53e2df903dc53dc0cd596df01397283b2b4ff3b2e0ba8a36 }, -- Art. 353(3)
  { art := 35300, para :=  400, textSha := 0xfc60b9bd8f6616013c91e3b94e3c570112bde2199146a567199824e3ebf41ada }, -- Art. 353(4)
  { art := 35300, para :=  500, textSha := 0xf960ca5249aa9becccb9c8ce7113524c39038b7a836a99466598da90bdb4f4fb }, -- Art. 353(5)
  { art := 35300, para :=  600, textSha := 0x32c273d1af9ede53f32ee7eb23842c36c579b67c87ef0e28859fc9a25604896f }, -- Art. 353(6)
  { art := 35300, para :=  700, textSha := 0x68154198759f96700da70fb7768fe5b0720bdbe03fd5d0b13d8063e09c768869 }, -- Art. 353(7)
  { art := 35300, para :=  800, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 353(8)
  { art := 35300, para :=  900, textSha := 0xee928f5caf4620a56d67677b148f835f209d9435c5c08ebbf07e9392b3c4e4e7 }, -- Art. 353(9)
  -- Manufactured Tobacco (Art. 354)
  { art := 35400, para :=  100, textSha := 0x718753641c9b0347ed9d45f5c62df5e6bc7cc17a23ce6f25252796b95f82619d }, -- Art. 354(1)
  { art := 35400, para :=  200, textSha := 0xcaa7ad9e2a616d9915350fca1e679d29cd51eea6cf250e63ffae490e8194661e }, -- Art. 354(2)
  { art := 35400, para :=  300, textSha := 0xe548ac988f7c02c73e9cedbc97b804b1bd25b674cb60352647de19e2efaf2e10 }, -- Art. 354(3)
  { art := 35400, para :=  400, textSha := 0x496f40c859e4dc3ab0a49814882ba8c5b50e92e6495ef324a0060810070af637 }, -- Art. 354(4)
  { art := 35400, para :=  500, textSha := 0xc8f365b12af16099113de352643a7f33ecea183d1b4ed3042cc0961da1886dc9 }, -- Art. 354(5)
  { art := 35400, para :=  600, textSha := 0x2b3d2457ec7431de1050db37ad277ca48be9bfe0cb61b6bd34bd63c42dc36d2a }, -- Art. 354(6)
  { art := 35400, para :=  700, textSha := 0x17016773a708472991dbdb5f55fef436a6042f9d624d61b83a14623bb3774989 }, -- Art. 354(7)
  -- Energy Products & Electricity (Arts. 355-358)
  { art := 35500, para :=  100, textSha := 0xf6986060577c75daddd4d32c15aab78abe183e3316080046676f1b00f581bd94 }, -- Art. 355(1)
  { art := 35500, para :=  200, textSha := 0x9fea19de2af057426189fac74013344e9ffd4d620f5fba7163672c94ad066e0b }, -- Art. 355(2)
  { art := 35500, para :=  300, textSha := 0x1f31a4c06080f54344b03f5d4338908b6dfe492b9a6769d0f2cc55a80b2b9b4e }, -- Art. 355(3)
  { art := 35500, para :=  400, textSha := 0x6d8c60ca583eb414cec77000e520521ae060be624ce5d3715704d209ad911cf9 }, -- Art. 355(4)
  { art := 35500, para :=  500, textSha := 0xb500bdb90e3f3eddbb5920532a6501bfbbbbf56f83aeacc073132b8db5d6183b }, -- Art. 355(5)
  { art := 35500, para :=  600, textSha := 0x5b35232d4f2070535a610d9a322d8ab85f18a68674871e714b3f8d67ff2e21d5 }, -- Art. 355(6)
  { art := 35500, para :=  700, textSha := 0x52fb4c11fc742b14be62813cab8bff85fae6dcba0a3ece75304b4b1d2ea35d55 }, -- Art. 355(7)
  { art := 35500, para :=  800, textSha := 0x1b9ee63b013bfbb2c6f98d339c0785a309238375811888f0e8f3bc1018236a88 }, -- Art. 355(8)
  { art := 35600, para :=  100, textSha := 0x62977cd84a1c0de4d0f0727330fedc2b4419816875f66e202a9f918c8240c189 }, -- Art. 356(1)
  { art := 35600, para :=  101, textSha := 0xf5db3a752f4683bdcd300a626415cde64c4ee39e1af4a6fbccad4c0088851668 }, -- Art. 356(1^1)
  { art := 35600, para :=  300, textSha := 0xfc74a914780694dba2a1e33afcb7bcaa9f4499fd1b531c89b933a9242cb987b7 }, -- Art. 356(3)
  { art := 35600, para :=  400, textSha := 0x4d419f4a84ad11d1b93c910949f1d0f96b001b6d8c0f50a97477dd6a5bcef59c }, -- Art. 356(4)
  { art := 35700, para :=    0, textSha := 0x95455f6043e5adb7f1cfc1b8aa168967874c6550b737c08a649b2626fe521644 }, -- Art. 357
  { art := 35800, para :=  100, textSha := 0xe2c970ee1bda2f96b5b39b1bcc43665e2d189a817134781c6714e92a42088238 }, -- Art. 358(1)
  { art := 35800, para :=  200, textSha := 0x8dbef65ae0c0bb72db5b977534becca529b020b7213aa27f05c6ec9de7503e33 }, -- Art. 358(2)
  { art := 35800, para :=  300, textSha := 0x4555ea34a39c396d6508126af0ce033ed49e87d830da45b08331ff6c0fc372e5 }, -- Art. 358(3)
  { art := 35800, para :=  400, textSha := 0xf95cbb4931d45cdb49bb0e8622248344eb957c5524685155b15909f140f52ede }, -- Art. 358(4)
  { art := 35800, para :=  600, textSha := 0x2d3d83e2b560532a5b8008b4ec9d87ba8e2b9003d21cb67ce8f183253e092553 }, -- Art. 358(6)
  -- Fiscal Warehouse Authorization & Obligations (Arts. 362-367)
  { art := 36200, para :=  100, textSha := 0x40efb5b0ed8b5ad022b55346c84e44d29e56b530b4da2131664f2346ee16b200 }, -- Art. 362(1)
  { art := 36200, para :=  200, textSha := 0xd607e6e5e041cc643bbfc71c031972bd98e5a8d3d10717545eaafa4e156b1bff }, -- Art. 362(2)
  { art := 36200, para :=  300, textSha := 0x507539fdbc5ea2f7b2884d9885c465d916c726ffef76e7566976ea29f58e4283 }, -- Art. 362(3)
  { art := 36200, para :=  600, textSha := 0x6373203e2c4c941abdf8024d72462c4b1a447c880d8511868c30c19d03b04dda }, -- Art. 362(6)
  { art := 36200, para :=  700, textSha := 0xe0a5ed74dfd58bdf8063fb6f59fd1b6e8b5508caff3dd67901c54fb11e51c0f5 }, -- Art. 362(7)
  { art := 36200, para :=  800, textSha := 0x7f365ca617c60776a9348d6a54c1214cee01e7ee19ae9d6089565e1159fdd3b7 }, -- Art. 362(8)
  { art := 36200, para :=  900, textSha := 0x8520726fc2cb132bc2c557371134c9ea46f1de7d901be3755edbe79d802e8287 }, -- Art. 362(9)
  { art := 36300, para :=  100, textSha := 0xa2f047211414ff6d170885894525711ff9c7d41c32307581d755e0d49b368f70 }, -- Art. 363(1)
  { art := 36400, para :=  100, textSha := 0x60ae9d5feef0c1befa9e978d1ebcf640a3c99c5f311fb23bc400af24f170b47c }, -- Art. 364(1)
  { art := 36500, para :=  100, textSha := 0x555f9ab008fe2fceb5d07b34b99f4d08ba6125ea9bad83077e74a358a41f1dbc }, -- Art. 365(1)
  { art := 36500, para :=  200, textSha := 0xc8344fec09cbd0910dee8d16746ba83820a774932ad899abca275dd7869e40f8 }, -- Art. 365(2)
  { art := 36500, para :=  600, textSha := 0x12a7a2be3c93cbe9712f32481417b8a98bc5f93fff2f8b9cb89fdabaf2c48eb3 }, -- Art. 365(6)
  { art := 36500, para :=  700, textSha := 0x5cd96f38ece424889e7055f9650a2a23c22fd4e96dcda948f6774e3e44dabf01 }, -- Art. 365(7)
  { art := 36500, para :=  800, textSha := 0x89a84abfcf5fee2933e413efaa4d1d459b83cfa0b5d27710490d81628a67e0de }, -- Art. 365(8)
  { art := 36600, para :=  100, textSha := 0x3301f7a477e4e99ad16ed8693536d7ccc96c863d99ba82e3a76e8a86661a5143 }, -- Art. 366(1)
  { art := 36700, para :=  100, textSha := 0xe4579c1aa3255a929ff087999de75879c6c0c7d898dbd849ac04eb925610b759 }, -- Art. 367(1)
  { art := 36700, para :=  101, textSha := 0x2802f3ed5b58e624f1d4c3db71589abf51e142c2ee67181ebeee87ba5a387dcf }, -- Art. 367(1^1)
  { art := 36700, para :=  102, textSha := 0x8d64e4bb2c6286d1d3aa3e7e12db51c365650411c2d3fa41675814f3883961bd }, -- Art. 367(1^2)
  { art := 36700, para :=  103, textSha := 0x3b029cb6fb4c7a5657d6aaf9eec729f0afeda33494cc6f897adcbd0d9229d1dc }, -- Art. 367(1^3)
  { art := 36700, para :=  105, textSha := 0xfaa89b71b8b962ae75346251b3af11e6e66f3c6e6b40daabe47ebf4b047798e0 }, -- Art. 367(1^5)
  { art := 36700, para :=  200, textSha := 0xc5b324285ce455efaee8eecd9104208c7fb9a63626e5a67d49bb2fde7ac716ba }, -- Art. 367(2)
  { art := 36700, para :=  700, textSha := 0x1ec6ab1e510b2d8795cd9a8702ea708c9913a5294f60f20070ada557701bea46 }, -- Art. 367(7)
  { art := 36700, para :=  800, textSha := 0x1d31e14b5ab3122672cb603461daf7f6fb79816c6a4d0bc82ce4b2e665be11a4 }, -- Art. 367(8)
  -- Exemptions, Restitutions/Remissions, Movement, Distance Sales & Payment Delay (Arts. 394-401, 417, 433)
  { art := 39400, para :=  100, textSha := 0x08df06f699ea7e5790f5f775bbc4b6cdcb8618d4587e411bdc0520fda61f3f45 }, -- Art. 394(1)
  { art := 39500, para :=  100, textSha := 0x545bef53e50992492d1d7336378490630a1f2d82d9275984ba446c5abe202648 }, -- Art. 395(1)
  { art := 39500, para :=  700, textSha := 0xab074fad21a362da0f215fcbea9d6f76b256073311edd4b3116e3584e0a5c9df }, -- Art. 395(7)
  { art := 39600, para :=  100, textSha := 0xb171b33636c1a593d6ef8e96b685a1d8d1e9f280981c74a8dadd56bc8d264be4 }, -- Art. 396(1)
  { art := 39600, para :=  200, textSha := 0x0924b74bee1192f904505997bd6d73b51a305a2d30ffb3af6af5138b1b4cd2a7 }, -- Art. 396(2)
  { art := 39700, para :=  100, textSha := 0x456e91e33543eb29eef5ffaa63e723ed7a6f1c4cfd7ab59f88eb51fe4140439e }, -- Art. 397(1)
  { art := 39800, para :=  100, textSha := 0xe9fe883805c1abc885a5f150e9fb8cef930f3ac4222a647cce6d4a3c0ba2888a }, -- Art. 398(1)
  { art := 39900, para :=  100, textSha := 0xbd822ab055fee4dc65a5ae6689d5da0d0c889621236af4bfd75e10f84c10447d }, -- Art. 399(1)
  { art := 39900, para :=  200, textSha := 0x670b9be1dcc6cee3e69afe270c1964fc5824d781051d46b4c8b61aecab145a13 }, -- Art. 399(2)
  { art := 40000, para :=  100, textSha := 0xfb8e374c84aaa97192b7a54ad1f152155a3b45c988459c77ae330c90d0341ffa }, -- Art. 400(1)
  { art := 40000, para :=  200, textSha := 0xf780a0efcf89cf56723b6bd4ca47750a0046ebe5e02cbdf9db6a2d2cfa0a393a }, -- Art. 400(2)
  { art := 40000, para :=  300, textSha := 0x34a5fb4bfbde42a7acc2307a7d84d5c85f4d14275f5e7ec447a0b69a5e24c577 }, -- Art. 400(3)
  { art := 40000, para :=  400, textSha := 0xbf8e04577f98b6a28e2fd9b74dda0f3e2ee3385c862414943190308230328605 }, -- Art. 400(4)
  { art := 40000, para :=  500, textSha := 0x389fe68152d8ba2971c1863ecae0c87522bb08fa72e2863ec2179f008442b788 }, -- Art. 400(5)
  { art := 40000, para :=  600, textSha := 0x304e2a9a9c4da23cae5eec95d990273823ee2ac16a0629c1ca4eecffcd7fe180 }, -- Art. 400(6)
  { art := 40000, para :=  700, textSha := 0x83fa89053526969f1905a568a85a3111a4c0b620fc6474abcffbab25cf2849a6 }, -- Art. 400(7)
  { art := 40100, para :=  100, textSha := 0xfe6286886ff5747bf1ac994041e61c465415058c467a66803888965ba7fa9ce6 }, -- Art. 401(1)
  { art := 40100, para :=  200, textSha := 0xebc26ffed3a4e8e912a1d278a4a1144f86a51cee2a58ae5bc187d94c93aa3fa8 }, -- Art. 401(2)
  { art := 40100, para :=  300, textSha := 0x371c5ba1d73380338736c879d5c76b275cd56969c9db69a4c9bec15b86cb5ff6 }, -- Art. 401(3)
  { art := 40100, para :=  600, textSha := 0x24ce1363bb7395e73649bc884542f77299acdfb1815cdce77e08a7895a99765b }, -- Art. 401(6)
  { art := 40100, para :=  700, textSha := 0x2742f5c480877ad55e93086e8c21890cdba66dd54126a7b4b89c29f143dacede }, -- Art. 401(7)
  { art := 40100, para :=  800, textSha := 0x5677fe97424a853ed8c79cab32b920850cf92e282395db1421e5468c664bf964 }, -- Art. 401(8)
  { art := 41700, para :=  200, textSha := 0x261296367a9802601235e208b7840da99c139c0328f671db7c737bd77c352b8a }, -- Art. 417(2)
  { art := 43300, para :=    0, textSha := 0xdc23035645d3ad5cf28f68d370f657a8ae39bce7e8ec030dd7a5b62853cc66c7 }, -- Art. 433
  -- Cap. II: Non-Harmonized Excises (Arts. 439-448^3)
  { art := 43900, para :=  100, textSha := 0x78dd4ac65d65acb2153bb635657846fb8a2db1668b9d3abfc3159fac601b6aeb }, -- Art. 439(1)
  { art := 43900, para :=  200, textSha := 0x7d96ec183ae504d2fba470c27238e8e455f53749d149e04582e76d8293f6cca8 }, -- Art. 439(2)
  { art := 43900, para :=  300, textSha := 0x0c383e2d8272b3b734b7eb74e54aa138147bf84abd2e6baea51a1b5a64f250d3 }, -- Art. 439(3)
  { art := 43900, para :=  400, textSha := 0xf240cb1c6f40e598065685525ecf0fc50311649528fabc00910872de15e52641 }, -- Art. 439(4)
  { art := 44000, para :=    0, textSha := 0x2ddfa43b1cc3185c1c5b1415f501d85693152be96c62ab4dad77e99b7985dc0e }, -- Art. 440
  { art := 44100, para :=    0, textSha := 0x215a8383a06a367fb48175a66e5794cb2da5a786ae8234034155e932b28349a1 }, -- Art. 441
  { art := 44200, para :=  100, textSha := 0x2da433c43764c912703583b2e68ed181841d338bc2be7809bef50650f076c3fa }, -- Art. 442(1)
  { art := 44200, para :=  400, textSha := 0x4cbfa886354c9a95bbe87ec07f4e47e5441ae61ea3a16774d5427c0859db16b0 }, -- Art. 442(4)
  { art := 44200, para :=  500, textSha := 0xb6f892018d19a542309153f394ccdab33b0a235212ff2f0c5f2bde0006537e34 }, -- Art. 442(5)
  { art := 44200, para :=  600, textSha := 0xd851eb69fe76147de5f845678f2acdf6f39becfaec0f7d5ef40c0336515ee9c9 }, -- Art. 442(6)
  { art := 44300, para :=  100, textSha := 0x05a010c8f7643ecef044b762b102ad36c96ab5f0d062182ffe739b7f9f631abc }, -- Art. 443(1)
  { art := 44300, para :=  200, textSha := 0x0115a5ff4d4ee2371aba784115cbe924eae5efa9c6b63651eca1514b43e776bf }, -- Art. 443(2)
  { art := 44300, para :=  300, textSha := 0x381d95bb268c65e8ff5337582f42d3c7e658a0c5c443cfbf1c1bfb86d5affd78 }, -- Art. 443(3)
  { art := 44400, para :=  100, textSha := 0x4a6154f906f6ae010faefd2f999b73a815e9403e59631c6465c2e67936586b77 }, -- Art. 444(1)
  { art := 44400, para :=  200, textSha := 0xa5b2b2f0f4e2a39d07173d4b9b0ed1e14d738cd7bb6015cb4d29040386aa0aa7 }, -- Art. 444(2)
  { art := 44400, para :=  300, textSha := 0x3056bef104bcfbcee8d2976a94aca291808369640cfa1d151bf8aeb6972fead3 }, -- Art. 444(3)
  { art := 44400, para :=  301, textSha := 0xcfd84411f723faa10846c5616792f8700445fcf0b3dcdb21bd40545b7afe7797 }, -- Art. 444(3^1)
  { art := 44400, para :=  400, textSha := 0xc78e082ef30dc7ce11d0f49cdf0b9ce3881ba4e5e51260ce7326705e470a8c5e }, -- Art. 444(4)
  { art := 44500, para :=    0, textSha := 0xd7f498bd5694420406b396f041fc34cbc5a0ac22ede33009eed3b8da87311cf7 }, -- Art. 445
  { art := 44600, para :=    0, textSha := 0x43dcdf4f5ac254d121e48acbe54de2c7f8166b4058f4dd77de38c919434b32d6 }, -- Art. 446
  { art := 44700, para :=  100, textSha := 0xa79ee01b6f73ff9d76fe32362d206f318f8d2b66f0dcff7dd6e1ee3045ba9267 }, -- Art. 447(1)
  { art := 44700, para :=  200, textSha := 0x859357055ee992cc9ae8f3090ee574ce24a299238dd69a796bc0db4fbaf64ad3 }, -- Art. 447(2)
  { art := 44801, para :=  100, textSha := 0xec910d092ddc46465bc3445bb56335835e8055556303eedef43c78a83a2cf16e }, -- Art. 448^1(1)
  { art := 44801, para :=  200, textSha := 0x152d82b5ece904e8477ed4fdd53924ec8d055d1582ee79e3a96df7cef49a33ef }, -- Art. 448^1(2)
  { art := 44801, para :=  300, textSha := 0x42cfef9a859ee7014f829529e11f2dc468ae89e0ed787ee02c0d14a6eb81059c }, -- Art. 448^1(3)
  { art := 44801, para :=  400, textSha := 0x6926c26d217111cf661ed854bef7ebe99cfe28db7a7bd6cff5029f75072484ce }, -- Art. 448^1(4)
  { art := 44802, para :=  100, textSha := 0x7add6b90cbe019425288c3cd7fe6634dd5422b53989614ba4bd82e51ff1172a0 }, -- Art. 448^2(1)
  { art := 44802, para :=  200, textSha := 0xe9615b116b37e26dcfff091b1b34df2339e35dda3e8f6e55085ee39798a2b05a }, -- Art. 448^2(2)
  { art := 44802, para :=  300, textSha := 0x236b7da7326c8612ed22a7c1a3113b51dbc27205502ebcb1bb26763391531d12 }, -- Art. 448^2(3)
  { art := 44803, para :=  100, textSha := 0x25cbf7a2db97d4adc23b433dadbbdc0e8def7222f353883b683605f5bb31eeda }, -- Art. 448^3(1)
  { art := 44803, para :=  200, textSha := 0xa0f62f221dcc565d04006a231c7f2ec29a70224c4a1aeca6a9ee8a40bc94db79 }, -- Art. 448^3(2)
  { art := 44803, para :=  500, textSha := 0x9eb06e4e17b4a983e22432ab0d7fb0e1f081fcd08a725095cf3115f11c32f79a }, -- Art. 448^3(5)
  { art := 44803, para :=  600, textSha := 0x5bee9c2cb2d3d69d845f15b3f56f98d3b076bf4548aacee7fb278057a0a53932 }  -- Art. 448^3(6)
]

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Exact count of pinned active Title VIII Gold statutory nodes (221 unique nodes across 49 articles). -/
theorem titleVIII_cites_count : titleVIII_cites.length = 221 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 221 pinned Title VIII Gold citations is live,
    unrepealed, and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T09.tree`,
    with zero duplicate `(art, para)` keys! -/
theorem titleVIII_cites_fresh :
    titleVIII_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true ∧
    uniqueCiteKeys (titleVIII_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned Title VIII SHA-256 digest immediately fails `citeFresh`. -/
theorem titleVIII_cites_catches_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 34200, para := 100, textSha := 99999 } = false := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers, `Art. 342(4)` Rounding, CPI Indexation (`insCpiEvidence`), & Validated Calendar
-/

/-- Validated calendar month (`1 ≤ month ≤ 12`). -/
structure TaxMonth where
  year : Nat
  month : Nat
  valid : validDate (year : Int) month 1 = true
deriving DecidableEq, Repr

/-- First day of the stored Title VIII text: the corpus holds no law text before 1 January 2025. The release
    rules (`Art. 340(1)–(12)`) and the exemptions (`Art. 342(1^5)–(1^6)`, `354(6)`, `394`, `397`, `398`, `399`)
    were last amended before that day, so an answer that needs no annex level holds from it. -/
def exciseTextCoveredFrom : Day := ymd 2025 1 1

/-- Typed statutory blockers. -/
def blockerMissingRetailPriceDeclared   : Blocker := .missing [.transitionalAct 34308]
def blockerMissing15CDensityConversion  : Blocker := .missing [.transitionalAct 34207]
def blockerMissingDieselMarket          : Blocker := .missing [.transitionalAct 242026]
def blockerMissingAnnex2Row7Rate        : Blocker := .missing [.historicalText 439 2]
def blockerMissingPlattsPublication     : Blocker := .disputed 1622026
def blockerProductNotInEffectBeforeDate : Blocker := .outOfScope 4390207
/-- The law sets the factor of a covered year (`Art. 342(1)`), but the INS series it is computed from is not stored
    (for 2025: October 2023 to September 2024). The data is missing, not the law. -/
def blockerMissingCpiSeries : Blocker := .missing [.transitionalAct 342125]

/-- `Art. 342(1), (3), (4)` CPI indexation of a positive Annex 1 unit rate in force on `d`:
    - Zero base stays `0`
    - A year whose factor is stored (`exciseCpiFactor`, the INS series for 2026) uses it; CPI evidence
      that contradicts it blocks with `.conflict 3421 3423`. The 2027 levels keep the comparison of September 2025
      (`OUG 54/2026 Art. 10(2)`), so evidence for September 2026 contradicts the law
    - A day before the stored Title VIII text is before coverage
    - A covered year before the stored factors (2025) needs the INS series that is not stored
      (`blockerMissingCpiSeries`), and a year whose factor is not published yet is a pending act; in both,
      `cpiOpt` gives the factor:
      - A comparison September other than that of the year before, or `factor ≤ 0`, blocks with
        `.conflict 3421 3423`
      - Deflation (`factor < 1`) keeps `base` unchanged (`Art. 342(3)`)
      - Inflation (`factor ≥ 1`) rounds `base * factor` half-up to 2 decimals (`Art. 342(4)`). -/
def evalCpiIndexation (base : Rat) (cpiOpt : Option CpiEvidence) (d : Core.Date) : Verdict Rat :=
  let comparisonSeptember : Int :=
    if d.year == 2027 then 2025 -- statutory-date: OUG nr. 54/2026 Art. 10(2)
    else d.year - 1
  let wrongYear (c : CpiEvidence) : Bool := (c.comparisonSeptemberYear : Int) != comparisonSeptember
  let indexWith (c : CpiEvidence) : Verdict Rat :=
    if wrongYear c || c.factor ≤ 0 then .blocked (.conflict 3421 3423)
    else if c.factor < 1 then .value base
    else .value (roundHalfUpCents (base * c.factor))
  if base < 0 then .blocked (.conflict 3424 3424)
  else if base == 0 then .value 0
  else match exciseCpiFactor.on d.serial with
  | .beforeCoverage _ =>
      if d.serial < exciseTextCoveredFrom then .blocked (.beforeCoverage exciseTextCoveredFrom)
      else match cpiOpt with
      | none => .blocked blockerMissingCpiSeries
      | some c => indexWith c
  | .inForce factor _ =>
      match cpiOpt with
      | none => .value (roundHalfUpCents (base * factor.toRat))
      | some c =>
          if wrongYear c || c.factor != factor.toRat then .blocked (.conflict 3421 3423)
          else .value (roundHalfUpCents (base * factor.toRat))
  | .pendingAct firstDayWithoutValue =>
      match cpiOpt with
      | none => .blocked (.pendingAct exciseCpiFactor.name firstDayWithoutValue)
      | some c => indexWith c

/-!
## 3. Chargeable Event, Release for Consumption (`D16`), & CPF-Integrated Deadlines (`D7–D10`)
-/

/-- 3-state fraud/irregularity finding for `Art. 340(11^1)–(11^2)` partial natural loss (remediates **D16**). -/
inductive PartialLossFraudStatus where
  | noSuspicion                     -- Loss ≤ threshold is 0; only excess is released
  | suspectedPendingFinding         -- Authority suspects fraud/irregularity -> blocked pending finding
  | establishedFraudOrIrregularity  -- Established fraud/irregularity -> full lossQty released
deriving DecidableEq, Repr

/-- Harmonized excise operation / release event (`Arts. 338–340`, `342(20)–(21)`, `356–358`, `417(2)`). -/
inductive HarmonizedOperation where
  | exitFromSuspension
  | holdingOutsideSuspensionUnpaid
  | productionOutsideSuspension
  | importOutsideSuspension
  | importImmediateSuspension
  | warehouseUseNonRawMaterial
  | warehouseUseAsRawMaterial
  | commercialHoldingEUReleased
  | misuseOfExemptProduct                         -- Art. 340(4): CANNOT be erased by an exemption!
  | energyOfferedOrUsedAsFuel
  | warehouseRevokedOrAnnulled (marketable : Bool) -- Art. 340(6)
  | rejectedTrialProduction (marketable : Bool)    -- Art. 340(6)
  | warehouseExpired (renewalExtended : Option Bool) -- Art. 340(7) read with Art. 365(8)
  | suspendedMoveToWarehouse
  | suspendedMoveToEURegisteredConsignee
  | suspendedExportOutsideEU
  | totalDestructionForceMajeure (acceptedProof : Option Bool) -- Art. 340(10)-(11)
  | partialNaturalLoss (lossQty threshold : Rat) (fraud : PartialLossFraudStatus) -- Art. 340(11^1)-(11^2)
  | vesselAircraftFuelNonEU                       -- Art. 340(12)
  | smallWineProducerCommercialSale               -- Art. 342(20)
  | smallWineProducerSaleToWarehouse
      (movedFromProductionPremises : Option Bool) -- Art. 342(21)
  | naturalGasSupplyToFinalConsumer               -- Art. 356(1)
  | naturalGasSelfConsumption                     -- Art. 356(1^1)
  | naturalGasGridCapacityMaintenance             -- Art. 356(4)
  | coalCokeDeliveryInRO                          -- Art. 357
  | electricitySupplyToFinalConsumer              -- Art. 358(2)
  | electricitySelfConsumption                    -- Art. 358(3)
  | electricityGridOrGenMaintenance               -- Art. 358(4)
  | distanceSaleReceipt                           -- Art. 417(2)
deriving DecidableEq, Repr

/-- Whether `op` is a diversion/misuse under `Art. 340(4)` (remediates **D12**: exemptions NEVER apply!). -/
def isMisuseOfRelief : HarmonizedOperation → Bool
  | .misuseOfExemptProduct => true
  | _ => false

/-- Evaluate chargeable released quantity (`Verdict Rat`) for any harmonized operation,
    enforcing non-release exclusions, `Art. 340(6)-(7)` marketable/renewal gates, `Art. 340(10)-(11)`
    proof of force majeure, and 3-state `Art. 340(11^1)-(11^2)` partial-loss handling (**D16**). -/
def evalTaxableReleasedQty (op : HarmonizedOperation) (grossQty : Rat) : Verdict Rat :=
  if grossQty < 0 then .blocked (.conflict 3431 3431)
  else match op with
  | .importImmediateSuspension
  | .warehouseUseAsRawMaterial
  | .suspendedMoveToWarehouse
  | .suspendedMoveToEURegisteredConsignee
  | .suspendedExportOutsideEU
  | .vesselAircraftFuelNonEU
  | .naturalGasGridCapacityMaintenance
  | .electricityGridOrGenMaintenance => .value 0
  | .warehouseRevokedOrAnnulled marketable | .rejectedTrialProduction marketable =>
      .value (if marketable then grossQty else 0)
  -- Art. 342(21): only the sale of wine "deplasate din spațiul lor de producție către antrepozite fiscale" is no
  -- release; any other sale of the small producer is one (Art. 342(20))
  | .smallWineProducerSaleToWarehouse none => .blocked (.disputed 34221)
  | .smallWineProducerSaleToWarehouse (some moved) => .value (if moved then 0 else grossQty)
  | .warehouseExpired none => .blocked (.disputed 3407)
  | .warehouseExpired (some true) => .value 0
  | .warehouseExpired (some false) => .value grossQty
  | .totalDestructionForceMajeure none => .blocked (.disputed 34011)
  | .totalDestructionForceMajeure (some true) => .value 0
  | .totalDestructionForceMajeure (some false) => .value grossQty
  | .partialNaturalLoss lossQty threshold fraud =>
      if lossQty < 0 || threshold < 0 || grossQty < lossQty then .blocked (.conflict 34011 34011)
      else match fraud with
      | .noSuspicion => .value (RatUtil.clampNonneg (lossQty - threshold))
      | .suspectedPendingFinding => .blocked (.disputed 34011)
      | .establishedFraudOrIrregularity => .value lossQty
  | _ => .value grossQty

/-- `Art. 340(13)–(14)` cigarette anti-forestalling cap: `110%` of prior 12-month monthly average. -/
def cigaretteForestallingCap (prior12MonthAvgQty : Rat) : Rat :=
  prior12MonthAvgQty * ((110 : Rat) / 100)

def isCigaretteForestallingCapExceeded (announcedAtLeast3MonthsAhead : Bool)
    (inControlled3MonthPeriod : Bool) (prior12MonthAvgQty monthlyReleaseQty : Rat) : Bool :=
  if announcedAtLeast3MonthsAhead && inControlled3MonthPeriod then
    decide (cigaretteForestallingCap prior12MonthAvgQty < monthlyReleaseQty)
  else false

export RoFiscal.Procedure.CpfBridge (following25WorkingDay)

/-- Detect whether a civil `Day` falls on 25 December (for `CPF Art. 155(2)` pullback to 21 December). -/
private def isDecember25 (d : Day) : Bool :=
  let (_, month, dom) := Core.dayToYmd d
  month == 12 && dom == 25

/-- `Art. 345(2)(c)` 5-day payment deadline under `CPF Art. 75` + `CPC Art. 181(1)(2)` & `(2)`
    and `CPF Art. 155(2)` (5 clear calendar days excluding both start and terminal day; if the
    nominal deadline falls on 25 December, pulled back to 21 December or previous working day;
    otherwise rolled forward if non-working — remediates **D8** & **F8**). -/
def fiveClearDaysDeadline (triggerDay : Day) : Verdict Day :=
  let rawDue := triggerDay + 6
  if isDecember25 rawDue then
    evalPrevWorkingDayVerdict (rawDue - 4)
  else
    evalNextWorkingDayVerdict rawDue

/-- Harmonized dispatch site for `Art. 345(3)–(3^5)` advance-payment rules (remediates **D10**). -/
inductive DispatchSite where
  | registeredConsignee
  | fiscalWarehouse (firstAuthorized currentAuthorization : Day)
  | other
deriving DecidableEq, Repr

/-- Product class for `Art. 345(3)–(3^5)` advance-payment before delivery. -/
inductive AdvancePayProductClass where
  | beer
  | stillWine
  | sparklingWine
  | ciderHidromelForestFruit         -- Annex 1 pct. 3.1.1-3.1.3, 3.2.1 (excluded from Art. 345(3))
  | otherFermentedBeverages
  | intermediateProducts
  | ethylAlcohol
  | manufacturedTobacco              -- Art. 354(1)
  | motorFuelsArt355_3_a_e           -- Petrol, diesel, kerosene, taxable LPG
  | householdLpgCylinderZeroRated    -- Annex 1 pct. 14.3 (0 lei duty -> no payment proof needed!)
  | otherEnergyOrElectricity
deriving DecidableEq, Repr

/-- Whether `Art. 345(3)–(3^5)` mandates advance excise payment before delivery/movement (remediates **D10**):
    - Models `OUG 13/2026` (`2026-03-31` switch from current-authorization to first-authorization date
      for the 36-month young-warehouse tobacco rule!)
    - Applies ONLY to `registeredConsignee` and `fiscalWarehouse` (NOT `other`)
    - Exempts zero-rated `householdLpgCylinderZeroRated` (`0 lei` duty) from blocking dispatch! -/
def requiresAdvancePaymentBeforeDelivery (d : Core.Date) (prod : AdvancePayProductClass)
    (site : DispatchSite) : Verdict Bool :=
  let listed345_3 : Bool := match prod with
    | .sparklingWine | .otherFermentedBeverages | .intermediateProducts
    | .ethylAlcohol | .motorFuelsArt355_3_a_e => true
    | _ => false
  let isTobacco : Bool := prod == .manufacturedTobacco
  match site with
  | .other => .value false
  | .registeredConsignee => .value (listed345_3 || isTobacco)
  | .fiscalWarehouse firstAuth currAuth =>
      if currAuth < firstAuth || d.serial < currAuth then
        .blocked (.conflict 34535 365)
      else
        let cohortOrigin := if d.serial < ymd 2026 3 31 then currAuth else firstAuth
        let within36MonthsCohort := decide (ymd 2024 1 1 ≤ cohortOrigin) &&
          decide (d.serial < ymd 2024 1 1 + 1096 || d.serial < cohortOrigin + 1096)
        .value (listed345_3 || (isTobacco && within36MonthsCohort))

/-- Treasury advance-payment proof for `Art. 345(3)–(3^5)` dispatch gating. -/
structure AdvancePaymentProof where
  transferredLei : Rat
  creditedToTreasury : Bool
  availableBeforeDispatch : Bool
deriving DecidableEq, Repr

/-- `Art. 345(3)–(3^5)` dispatch permission gate:
    - If `dutyOnPlannedQty == 0` (e.g., zero-rated household LPG or exempt lot), dispatch is ALWAYS allowed!
    - If advance payment is required and `dutyOnPlannedQty > 0`, requires proof covering full planned duty. -/
def evalArt345MayDispatch (d : Core.Date) (prod : AdvancePayProductClass) (site : DispatchSite)
    (dutyOnPlannedQty : Rat) (proofOpt : Option AdvancePaymentProof) : Verdict Bool :=
  if dutyOnPlannedQty < 0 then .blocked (.conflict 3453 3453)
  else if dutyOnPlannedQty == 0 then .value true
  else match requiresAdvancePaymentBeforeDelivery d prod site with
  | .blocked b => .blocked b
  | .ask q y n => .ask q y n
  | .value false => .value true
  | .value true =>
      match proofOpt with
      | none =>
          .blocked (.missing [
            FactKey.inputFact "proof_opt_transferred_lei" [],
            FactKey.inputFact "proof_opt_credited_to_treasury" [],
            FactKey.inputFact "proof_opt_available_before_dispatch" []])
      | some p =>
          .value (p.creditedToTreasury && p.availableBeforeDispatch &&
                  decide (dutyOnPlannedQty ≤ p.transferredLei))

/-- Signed monthly advance-payment regularization (`Art. 345(3),(3^2),(10)`). -/
def evalReconcileAdvancePayment (actualDuty prepaidDuty : Rat) : Verdict Rat :=
  if actualDuty < 0 || prepaidDuty < 0 then .blocked (.conflict 34510 34510)
  else .value (actualDuty - prepaidDuty)

/-- Resolved harmonized payment deadline (`Art. 345(1)–(3^5)`, `CPF Arts. 75, 155(2)`, `CPC Art. 181`). -/
inductive PaymentDeadlineResult where
  | byDay (dueDay : Day)
  | advancePaymentBeforeDelivery
  | notPayable
deriving DecidableEq, Repr

/-- Complete CPF-integrated harmonized payment deadline evaluator (remediates **D7**, **D8**, **D9**, **D10**). -/
def evalHarmonizedPaymentDeadline (d : Core.Date) (op : HarmonizedOperation)
    (prod : AdvancePayProductClass) (site : DispatchSite)
    (utilityInvoiceMonth : Option TaxMonth := none)
    (filingDayOpt : Option Day := none) : Verdict PaymentDeadlineResult :=
  let probeQty : Rat := match op with
    | .partialNaturalLoss lossQty _ _ => RatUtil.maxRat 1 lossQty
    | _ => 1
  Core.Verdict.bind (evalTaxableReleasedQty op probeQty) fun q =>
    if q == 0 then .value .notPayable
    else match op with
    | .importOutsideSuspension => .value (.byDay d.serial)
    | .misuseOfExemptProduct | .energyOfferedOrUsedAsFuel
    | .warehouseRevokedOrAnnulled _ | .rejectedTrialProduction _ | .warehouseExpired _ =>
        Core.Verdict.bind (fiveClearDaysDeadline d.serial) (fun due => .value (.byDay due))
    | .holdingOutsideSuspensionUnpaid | .productionOutsideSuspension =>
        match filingDayOpt with
        | none => .blocked (.disputed 3452)
        | some fDay =>
            if fDay < d.serial then .blocked (.conflict 3452 346)
            else Core.Verdict.bind (evalNextWorkingDayVerdict (fDay + 1)) (fun due => .value (.byDay due))
    | .distanceSaleReceipt | .commercialHoldingEUReleased =>
        -- Art. 417(2) distance sales & Art. 414^8(1)(c) certified consignee: next working day!
        Core.Verdict.bind (evalNextWorkingDayVerdict (d.serial + 1)) (fun due => .value (.byDay due))
    | .naturalGasSupplyToFinalConsumer | .electricitySupplyToFinalConsumer =>
        match utilityInvoiceMonth with
        | none => .blocked (.disputed 3452)
        | some inv =>
            Core.Verdict.bind (following25WorkingDay inv.year inv.month) (fun due => .value (.byDay due))
    | .naturalGasSelfConsumption | .electricitySelfConsumption =>
        Core.Verdict.bind (following25WorkingDay d.year.toNat d.month) (fun due => .value (.byDay due))
    | _ =>
        Core.Verdict.bind (requiresAdvancePaymentBeforeDelivery d prod site) fun needAdv =>
          if needAdv then .value .advancePaymentBeforeDelivery
          else Core.Verdict.bind (following25WorkingDay d.year.toNat d.month) (fun due => .value (.byDay due))

/-- `Art. 346(4)` & `Art. 445(c)`: Annual excise settlement return deadline (April 30 of `reportingYear + 1`). -/
def evalAnnualExciseReturnDeadline (reportingYear : Int) : Day :=
  ymd (reportingYear + 1) 4 30

/-- `Arts. 349(5), 350(5), 351(10), 353(8)`: Small producer excess settlement deadline (January 15 of `excessYear + 1`). -/
def evalSmallProducerExcessPaymentDeadline (excessYear : Int) : Day :=
  ymd (excessYear + 1) 1 15

/-- `Art. 433`: Payment delay strictly exceeding 15 days triggers suspension of authorization. -/
def isArt433AuthSuspensionTriggered (daysLate : Nat) : Bool :=
  decide (15 < daysLate)

/-!
## 4. Harmonized Excises — Alcohol & Alcoholic Beverages (`Arts. 342`, `349–353`, `397` — Fixes **D5, D6, D12, D13**)
-/

def smallBreweryMaxHl : Rat := 200000
def smallWineProducerMaxHl : Rat := 1000
def smallFermentedProducerMaxHl : Rat := 15000
def evalSmallIntermediateProducerMaxHl : Rat := 250
def smallDistilleryMaxHlPureAlcohol : Rat := 10

def householdFruitAlcoholExemptLiters : Rat := 50
def householdTraditionalBevExemptLiters : Rat := 200

/-- Small producer production history (`Art. 342(1^2)–(1^4),(1^11)`, `Arts. 349–353`, `Legea 204/2026 Art. II` — remediates **D5** & **G12**). -/
inductive SmallProductionHistory where
  | measured (ownQty cooperatingQty : Rat) (contractHouseholdPureHl : Rat := 0)
      (documentedTraditionalNonSaleHl : Rat := 0)
  | newDeclaration (expectedAnnualQty : Rat)     -- Art. 349(2), 350(2), 351(7), 353(3): STRICTLY < cap!
  | firstExcessInMonth (excessYear excessMonth : Nat) -- Art. 342(1^4), 353(5): loses relief starting NEXT month!
deriving DecidableEq, Repr

/-- Complete small independent producer / small distillery facts (`Art. 336(16^1)`, `Art. 342(1^1)–(1^4),(17)–(18)`,
    `Arts. 349–353` — remediates **D5**, **F10**, & recheck **BUG 1**):
    both `fromAnotherEUMemberState` and `euCertOrDocsSatisfied` default safely to `none`
    (blocking `.disputed 34217` whenever origin or foreign-MS documentation changes the verdict). -/
structure SmallProducerProfile where
  independent : Bool
  separatePremises : Bool                        -- Art. 336(16^1): required for non-distillery small producers
  noProductLicence : Bool                        -- Art. 336(16^1) & Art. 353(2)
  soleAlcoholCategory : Bool                     -- Arts. 349(7), 350(7), 351(12), 353(9)
  priorYearOverLimit : Bool                      -- Arts. 349(6), 350(6), 351(11), 353(7)
  fromAnotherEUMemberState : Option Bool := none -- Art. 342(14) vs (17)-(18): never silently assumed domestic
  euCertOrDocsSatisfied : Option Bool := none    -- Art. 342(17)-(18): never silently assumed true (F10)
  history : SmallProductionHistory
deriving DecidableEq, Repr

/-- Strict constructor for `SmallProducerProfile` leaving `fromAnotherEUMemberState` and
    `euCertOrDocsSatisfied` explicit (`none` blocks when origin/documentation changes the verdict). -/
def SmallProducerProfile.mkStrict (independent separatePremises noProductLicence
    soleAlcoholCategory priorYearOverLimit : Bool)
    (history : SmallProductionHistory)
    (fromAnotherEUMemberState : Option Bool := none)
    (euCertOrDocsSatisfied : Option Bool := none) : SmallProducerProfile :=
  ⟨independent, separatePremises, noProductLicence, soleAlcoholCategory,
   priorYearOverLimit, fromAnotherEUMemberState, euCertOrDocsSatisfied, history⟩

/-- `Art. 397(1)` statutory alcohol exemptions. -/
inductive AlcoholExemptionArt397 where
  | none
  | completelyDenatured
  | industrialDenaturedNonHuman
  | vinegarCn2209
  | medicines
  | foodAromasMax1_2Vol (aromaAbvPct : Rat)
  | hospitalPharmacyMedical
  | chocolateFoodstuff (litersPurePer100kg : Rat)
  | otherFoodstuff (litersPurePer100kg : Rat)
  | manufacturingZeroFinalAlcohol
  | scientificAnalysisSample
deriving DecidableEq, Repr

def evalAlcoholExemptArt397 (ex : AlcoholExemptionArt397) : Verdict Bool :=
  match ex with
  | .none => .value false
  | .foodAromasMax1_2Vol abv =>
      if abv < 0 then .blocked (.conflict 3971 3971)
      else .value (decide (abv ≤ (12 : Rat) / 10))
  | .chocolateFoodstuff lp =>
      if lp < 0 then .blocked (.conflict 3971 3971)
      else .value (decide (lp ≤ (85 : Rat) / 10))
  | .otherFoodstuff lp =>
      if lp < 0 then .blocked (.conflict 3971 3971)
      else .value (decide (lp ≤ 5))
  | _ => .value true

/-- Reduced Annex 1 small-producer rate on `day` (`Art. 342(1^1)` & `Art. 353(2)`). -/
def smallProducerReducedUnitRate (day : Day) (prod : AlcoholProduct) : Verdict Rat :=
  match prod with
  | .beer plato =>
      if plato < 0 then .blocked (.conflict 349 349)
      else exciseLevelOn smallBreweryBeerExcise day
  | .ethylAlcohol abv =>
      if abv ≤ 0 || abv > 100 then .blocked (.conflict 353 353)
      else exciseLevelOn smallDistilleryAlcoholExcise day
  | .sparklingWine | .fermented _ _ _ | .sparklingApplePearCider _ | .sparklingMead _ =>
      Verdict.map (· / 2) (standardAlcoholUnitRate day prod)
  | .stillWine | .intermediateProduct => standardAlcoholUnitRate day prod

/-- Small producer qualification gate (remediates **D5** & **G12**: `<` startup boundary, `Art. 342(1^3)` cooperation,
    `Art. 342(1^4)` next-month cutoff, `Art. 342(1^11)` `Legea 204/2026` documented traditional non-sale exclusion
    for fermented drinks, `Art. 353(2)` contract household exclusion, `Art. 349(6)` prior-year bar,
    `Art. 336(16^1)` distinct premises & no-licence, `Art. 342(17)-(18)` EU certificate). -/
def qualifiesSmallProducer (d : Core.Date) (prod : AlcoholProduct) (sp : SmallProducerProfile) : Verdict Bool :=
  let capOpt : Option (Rat × Bool × Bool) := match prod with
    | .beer _ => some (smallBreweryMaxHl, false, false)
    | .sparklingWine => some (smallWineProducerMaxHl, false, false)
    | .fermented _ _ _ | .sparklingApplePearCider _ | .sparklingMead _ =>
        some (smallFermentedProducerMaxHl, false, true)
    | .ethylAlcohol _ => some (smallDistilleryMaxHlPureAlcohol, true, false)
    | .stillWine | .intermediateProduct => none
  match capOpt with
  | none => .value false
  | some (cap, isDistillery, isFermented) =>
      if !sp.independent || !sp.noProductLicence || !sp.soleAlcoholCategory || sp.priorYearOverLimit ||
         (!isDistillery && !sp.separatePremises) then
        .value false
      else
        let qualVol : Verdict Bool := match sp.history with
          | .measured own coop contractHh tradNonSale =>
              if own < 0 || coop < 0 || contractHh < 0 || tradNonSale < 0 then
                .blocked (.conflict 342103 342103)
              else if tradNonSale > own then
                .blocked (.conflict 342111 342111)
              else if isDistillery && coop != 0 then
                .blocked (.conflict 3532 342103)
              else if !isFermented && tradNonSale != 0 then
                -- Art. 342(1^11) applies strictly to small independent producers of fermented drinks!
                .blocked (.conflict 342111 342102)
              else
                let counted :=
                  if isDistillery then RatUtil.clampNonneg (own - contractHh)
                  else if isFermented && decide (ymd 2026 10 25 ≤ d.serial) then
                    -- G12 (`Art. 342(1^11)`, `Legea 204/2026 Art. II`, effective 2026-10-25):
                    -- documented traditional non-sale production is excluded from the 15,000 hl cap!
                    RatUtil.clampNonneg (own - tradNonSale) + coop
                  else
                    own + coop
                .value (decide (counted ≤ cap))
          | .newDeclaration expected =>
              if expected < 0 then .blocked (.conflict 3492 3492)
              else .value (decide (expected < cap))
          | .firstExcessInMonth ey em =>
              if !validDate (ey : Int) em 1 || ymd (ey : Int) em 1 > d.serial then
                .blocked (.conflict 342104 3535)
              else .value ((ey : Int) == d.year && em == d.month)
        match qualVol with
        | .value false => .value false
        | .value true =>
            match sp.fromAnotherEUMemberState, sp.euCertOrDocsSatisfied with
            | some false, _ =>
                -- Art. 342(14): domestic Romanian small independent producer qualifies on domestic
                -- production/independence criteria for ordinary domestic release (optional RO
                -- certificate is for intra-EU movements, not a gate on domestic release).
                .value true
            | some true, some b =>
                -- Art. 342(17)-(18): small independent producer from another EU Member State
                -- qualifies iff foreign-MS certificate / movement documentation is satisfied.
                .value b
            | some true, none =>
                .blocked (.disputed 34217)
            | none, some true =>
                -- Origin does not change the verdict: both domestic (Art. 342(14)) and other-EU
                -- with satisfied Art. 342(17)-(18) certificate/docs qualify.
                .value true
            | none, none | none, some false =>
                -- Origin changes the verdict (domestic qualifies while other-EU lacks docs):
                -- require explicit origin under Art. 342(14)/(17).
                .blocked (.disputed 34217)
        | other => other

/-- Household personal-consumption claim with cumulative prior-litre tracking (remediates **D13**). -/
inductive HouseholdAllowanceClaim where
  | commercial
  | homeBrewBeerWineFermented (noSale : Bool)
  | ownFruitAlcohol50L (allConditionsNoSale : Option Bool) (previouslyUsedLitres : Rat)
  | registeredTraditional200L (allConditionsNoSale : Option Bool) (previouslyUsedLitres : Rat)
deriving DecidableEq, Repr

/-- Compute taxable litres after applying `Art. 342(1^5), (1^6), (1^10)` household allowance (remediates **D13** & **M2**):
    validates product-to-relief compatibility — `.ownFruitAlcohol50L` (`Art. 342(1^6)`) applies ONLY to
    fruit-distilled `.ethylAlcohol`, NEVER to `.beer`, wine, fermented, or intermediate products! -/
def householdTaxableLitres (d : Core.Date) (prod : AlcoholProduct) (lotLitres : Rat)
    (hh : HouseholdAllowanceClaim) : Verdict Rat :=
  if lotLitres < 0 then .blocked (.conflict 342106 342106)
  else match hh with
  | .commercial => .value lotLitres
  | .homeBrewBeerWineFermented noSale =>
      match prod with
      | .beer _ | .stillWine | .sparklingWine | .fermented _ _ _ | .sparklingApplePearCider _ | .sparklingMead _ =>
          .value (if noSale then 0 else lotLitres)
      | .intermediateProduct | .ethylAlcohol _ =>
          .blocked (.conflict 342105 342105)
  | .ownFruitAlcohol50L condOpt prevUsed =>
      -- M2 (`Art. 342(1^6)`): 50 L fruit-alcohol relief applies strictly to fruit-distilled ethyl alcohol!
      match prod with
      | .ethylAlcohol _ =>
          if prevUsed < 0 then .blocked (.conflict 342106 342106)
          else match condOpt with
          | none => .blocked (.disputed 342106)
          | some false => .value lotLitres
          | some true =>
              let remaining := RatUtil.clampNonneg (householdFruitAlcoholExemptLiters - prevUsed)
              .value (RatUtil.clampNonneg (lotLitres - remaining))
      | _ => .blocked (.conflict 342106 342105)
  | .registeredTraditional200L condOpt prevUsed =>
      if prevUsed < 0 then .blocked (.conflict 342106 342106)
      else if d.serial < ymd 2026 10 25 then .value lotLitres
      else match condOpt with
      | none => .blocked (.disputed 342106)
      | some false => .value lotLitres
      | some true =>
          let remaining := RatUtil.clampNonneg (householdTraditionalBevExemptLiters - prevUsed)
          .value (RatUtil.clampNonneg (lotLitres - remaining))

/-- Whether `op` is the sale of a small producer to a tax warehouse (`Art. 342(21)`). -/
private def isSmallWineProducerWarehouseSale : HarmonizedOperation → Bool
  | .smallWineProducerSaleToWarehouse _ => true
  | _ => false

/-- Complete Gold alcohol excise computation in RON (remediates **D5, D6, D12, D13, D16**):
    - A day before the stored Title VIII text is before coverage
    - Short-circuits to `0` for non-release/export (`Art. 340(9)`) and for an exemption, from the stored text,
      before any annex level is read; a taxable release before the stored annex is before coverage
    - `Art. 342(21)` (sale of a small producer's still wine to a warehouse) holds from 15 December 2025
      (`OUG 68/2025`), so before the stored annex that release is before coverage too. It concerns still wine only
    - Enforces `Art. 340(4)`: `.misuseOfExemptProduct` NEVER receives `Art. 397` or household relief! -/
def evalAlcoholExciseLei (d : Core.Date) (op : HarmonizedOperation) (prod : AlcoholProduct)
    (qtyHl : Rat) (spOpt : Option SmallProducerProfile := none)
    (ex397 : AlcoholExemptionArt397 := .none)
    (hh : HouseholdAllowanceClaim := .commercial) : Verdict Rat :=
  if d.serial < exciseTextCoveredFrom then .blocked (.beforeCoverage exciseTextCoveredFrom) else
  if d.serial < annexCoveredFrom && isSmallWineProducerWarehouseSale op then
    .blocked (.beforeCoverage annexCoveredFrom) else
  if isSmallWineProducerWarehouseSale op && prod != .stillWine then .blocked (.conflict 34221 350) else
  Core.Verdict.bind (evalTaxableReleasedQty op qtyHl) fun releasedHl =>
    if releasedHl == 0 then .value 0
    else
      let reliefCheck : Verdict Bool :=
        if isMisuseOfRelief op then .value false
        else evalAlcoholExemptArt397 ex397
      Core.Verdict.bind reliefCheck fun isExempt =>
        if isExempt then .value 0
        else
          let effHlV : Verdict Rat :=
            if isMisuseOfRelief op then .value releasedHl
            else Core.Verdict.bind (householdTaxableLitres d prod (releasedHl * 100) hh) (fun taxL => .value (taxL / 100))
          Core.Verdict.bind effHlV fun effHl =>
            if effHl == 0 then .value 0
            else if d.serial < annexCoveredFrom then .blocked (.beforeCoverage annexCoveredFrom)
            else
              let rateV : Verdict Rat := match spOpt with
                | none => standardAlcoholUnitRate d.serial prod
                | some sp =>
                    Core.Verdict.bind (qualifiesSmallProducer d prod sp) fun qual =>
                      if qual then smallProducerReducedUnitRate d.serial prod
                      else standardAlcoholUnitRate d.serial prod
              Core.Verdict.bind rateV fun rate =>
                match prod with
                | .beer plato => .value (plato * rate * effHl)
                | .ethylAlcohol abv => .value ((abv / 100) * rate * effHl)
                | _ => .value (rate * effHl)

/-- Year-end small-producer excess clawback (`Arts. 349(4), 350(4), 351(9), 353(6)`):
    the standard rate on the volume above the statutory cap. "Sumele astfel calculate se stabilesc la data de
    31 decembrie a anului în care s-a înregistrat depășirea" (`Arts. 349(5), 350(5), 351(10), 353(8)`), so the rate is
    the one of 31 December of the year of `d`, whatever day of that year is given, also a day before the stored annex. -/
def evalSmallProducerExcessClawbackLei (d : Core.Date) (prod : AlcoholProduct)
    (actualAnnualQty : Rat) : Verdict Rat :=
  let settlementDay := ymd d.year 12 31
  if settlementDay < annexCoveredFrom then .blocked (.beforeCoverage annexCoveredFrom)
  else if actualAnnualQty < 0 then .blocked (.conflict 3494 3494)
  else
    let taxedExcess : Rat := match prod with
      | .beer plato => plato * RatUtil.clampNonneg (actualAnnualQty - smallBreweryMaxHl)
      | .sparklingWine => RatUtil.clampNonneg (actualAnnualQty - smallWineProducerMaxHl)
      | .fermented _ _ _ | .sparklingApplePearCider _ | .sparklingMead _ =>
          RatUtil.clampNonneg (actualAnnualQty - smallFermentedProducerMaxHl)
      | .ethylAlcohol _ => RatUtil.clampNonneg (actualAnnualQty - smallDistilleryMaxHlPureAlcohol)
      | .stillWine | .intermediateProduct => 0
    match standardAlcoholUnitRate settlementDay prod with
    | .blocked (.disputed row) =>
        -- Which annex row prices the drink does not matter without an excess.
        if taxedExcess == 0 then .value 0 else .blocked (.disputed row)
    | rate => rate.map (· * taxedExcess)

/-!
## 5. Harmonized Excises — Tobacco & Cigarettes (`Arts. 342(2), 343, 354, 398` — Fixes **D2, D3**)
-/

/-- `Art. 354(7)`: tobacco roll length multiplier (excluding filter/mouthpiece, in mm):
    `≤ 80 mm → 1`, `(80, 110] → 2`, `(110, 140] → 3`, etc. -/
def cigaretteLengthMultiplier (lengthMmExclFilter : Nat) : Nat :=
  if lengthMmExclFilter ≤ 80 then 1
  else 1 + (lengthMmExclFilter - 80 + 29) / 30

/-- Specific excise per 1,000 cigarettes on `exigDay`: the published order, which a contradictory `givenValue`
    cannot replace (`.conflict 3435 3435`); where no order is published yet, the value the user gives, or the
    pending act. -/
def specificExcisePer1000 (exigDay : Day) (givenValue : Option Rat) : Verdict Rat :=
  match cigaretteSpecificExcise.on exigDay, givenValue with
  | .inForce milliLei _, none => .value ((milliLei : Rat) / 1000)
  | .inForce milliLei _, some k =>
      if k != (milliLei : Rat) / 1000 then .blocked (.conflict 3435 3435) else .value k
  | .pendingAct firstDay, none => .blocked (.pendingAct cigaretteSpecificExcise.name firstDay)
  | .pendingAct _, some k => if k < 0 then .blocked (.conflict 3435 3435) else .value k
  | .beforeCoverage coveredFrom, _ => .blocked (.beforeCoverage coveredFrom)

/-- WAP calibration formula (`Art. 343(5)`): `K1 = floor - adValoremRate * WAP`. -/
def evalCalibratedSpecificExcisePer1000 (exigDay : Day) (wapPer1000 : Rat) : Verdict Rat :=
  Verdict.map (fun floor => floor - cigaretteAdValoremRate exigDay * wapPer1000)
    (cigaretteTotalExciseFloorPer1000 exigDay)

def cigaretteExciseCore (exigDay : Day) (floorPer1000 : Rat) (physicalPacks : Nat) (rollsPerPack : Nat)
    (rollLengthMm : Nat) (specificPer1000 retailPricePerPack : Rat) : CigaretteBreakdown :=
  let mult := cigaretteLengthMultiplier rollLengthMm
  let equivThousands : Rat := ((physicalPacks * rollsPerPack * mult : Nat) : Rat) / 1000
  let specific := equivThousands * specificPer1000
  let adValorem := (physicalPacks : Rat) * retailPricePerPack * cigaretteAdValoremRate exigDay
  let minimum := equivThousands * floorPer1000
  ⟨specific, adValorem, minimum, RatUtil.maxRat (specific + adValorem) minimum⟩

/-- Exact `Art. 343(2),(4),(6)` & `Art. 340(11^1)-(11^2)` cigarette calculation priced strictly on
    the **chargeable quantity** `chargeablePacks : Rat` (supports partial natural loss excess). -/
def cigaretteExciseCoreRat (exigDay : Day) (floorPer1000 : Rat) (chargeablePacks : Rat) (rollsPerPack : Nat)
    (rollLengthMm : Nat) (specificPer1000 retailPricePerPack : Rat) : CigaretteBreakdown :=
  let mult := cigaretteLengthMultiplier rollLengthMm
  let equivThousands : Rat := chargeablePacks * ((rollsPerPack * mult : Nat) : Rat) / 1000
  let specific := equivThousands * specificPer1000
  let adValorem := chargeablePacks * retailPricePerPack * cigaretteAdValoremRate exigDay
  let minimum := equivThousands * floorPer1000
  ⟨specific, adValorem, minimum, RatUtil.maxRat (specific + adValorem) minimum⟩

/-- Full cigarette assessment input (`Art. 343`, `Art. 354(6)–(7)`, `Art. 398(1)` — remediates **F10**):
    `rollLengthMmExclFilter` defaults safely to `none` (blocking `.disputed 3547` unless supplied).
    `weightedAverageRetailPricePer1000` is the price of `Art. 343(7)`, needed from 1 April 2027 only. -/
structure CigaretteLot where
  physicalPacks : Nat
  rollsPerPack : Nat
  rollLengthMmExclFilter : Option Nat := none    -- Art. 354(7): never silently assumed 80 mm (F10)
  declaredRetailPricePerPack : Option Rat
  specificPer1000Override : Option Rat := none   -- None -> the published order; where none is published, a pending act
  isConfiscatedUnknownRsp : Bool                 -- HG 1/2016 pct. 5(9): required explicit attestation
  isNonTobaccoMedical : Bool                     -- Art. 354(6): required explicit attestation
  isScientificQualityTest : Bool                 -- Art. 398(1): required explicit attestation
  weightedAverageRetailPricePer1000 : Option Rat := none -- Art. 343(6)-(7): for the minimum total tax
deriving DecidableEq, Repr

/-- Strict constructor for `CigaretteLot` requiring explicit statutory status attestations
    (`isConfiscatedUnknownRsp`, `isNonTobaccoMedical`, `isScientificQualityTest`) and leaving
    `rollLengthMmExclFilter`, `declaredRetailPricePerPack`, `specificPer1000Override`, and
    `weightedAverageRetailPricePer1000` explicit. -/
def CigaretteLot.mkStrict (physicalPacks rollsPerPack : Nat)
    (isConfiscatedUnknownRsp isNonTobaccoMedical isScientificQualityTest : Bool)
    (rollLengthMmExclFilter : Option Nat := none)
    (declaredRetailPricePerPack : Option Rat := none)
    (specificPer1000Override : Option Rat := none)
    (weightedAverageRetailPricePer1000 : Option Rat := none) : CigaretteLot :=
  ⟨physicalPacks, rollsPerPack, rollLengthMmExclFilter, declaredRetailPricePerPack,
   specificPer1000Override, isConfiscatedUnknownRsp, isNonTobaccoMedical, isScientificQualityTest,
   weightedAverageRetailPricePer1000⟩

/-- Complete Gold cigarette excise assessment (remediates **D2, D3, D12, F10, BLOCKER 1, BLOCKER 2, BUG 2**):
    - A day before the stored Title VIII text is before coverage. An unreleased or exempt lot (`Art. 354(6)`,
      `Art. 398(1)`) owes `0` from it; a taxable lot before the stored annex is before coverage.
    - Prices specific, ad-valorem, and minimum floor strictly on chargeable packs `relQty` (`Art. 340(11^1)-(11^2)`).
    - Rejects contradictory `specificPer1000Override` during pinned enacted windows (`Legea 141/2025`, `OMF 377/2026`).
    - Reads the Annex 1 total excise in force (`cigaretteTotalExciseFloorPer1000`) on BOTH the confiscated
      unknown-RSP path (`HG 1/2016 pct. 5(9)`: the total excise itself is due) AND the ordinary path, where it is
      the floor until 31 March 2027 and a term of the minimum total tax from 1 April 2027
      (`cigaretteMinimumExcise`), which needs the weighted average retail price.
    - From `2027-04-01` no MF order sets the specific excise, so the ordinary path is a pending act unless the
      user gives it as `specificPer1000Override`. -/
def evalCigaretteExcise (d : Core.Date) (op : HarmonizedOperation) (lot : CigaretteLot) :
    Verdict CigaretteBreakdown :=
  if d.serial < exciseTextCoveredFrom then .blocked (.beforeCoverage exciseTextCoveredFrom) else
  Core.Verdict.bind (evalTaxableReleasedQty op (lot.physicalPacks : Rat)) fun relQty =>
    if relQty == 0 then .value ⟨0, 0, 0, 0⟩
    else if !isMisuseOfRelief op && (lot.isNonTobaccoMedical || lot.isScientificQualityTest) then
      .value ⟨0, 0, 0, 0⟩
    else if d.serial < annexCoveredFrom then .blocked (.beforeCoverage annexCoveredFrom)
    else if lot.rollsPerPack == 0 then
      .blocked (.conflict 343 354)
    else match lot.rollLengthMmExclFilter with
    | none => .blocked (.missing [FactKey.inputFact "lot_roll_length_mm_excl_filter" []])
    | some 0 => .blocked (.conflict 343 354)
    | some rollLen =>
      Core.Verdict.bind (cigaretteTotalExciseFloorPer1000 d.serial) fun floorPer1000 =>
        let mult := cigaretteLengthMultiplier rollLen
        let equivThousands : Rat := relQty * ((lot.rollsPerPack * mult : Nat) : Rat) / 1000
        let totalExcise := equivThousands * floorPer1000
        if lot.isConfiscatedUnknownRsp then
          .value ⟨0, 0, totalExcise, totalExcise⟩
        else
          Core.Verdict.bind (specificExcisePer1000 d.serial lot.specificPer1000Override) fun k1 =>
            let averagePriceMissing : List FactKey :=
              if cigaretteMinimumTotalTaxFirstDay ≤ d.serial && lot.weightedAverageRetailPricePer1000.isNone then
                [FactKey.inputFact "lot_weighted_average_retail_price_per1000_lei" []]
              else []
            match lot.declaredRetailPricePerPack with
            | none => .blocked (.missing
                (FactKey.inputFact "lot_declared_retail_price_per_pack_lei" [] :: averagePriceMissing))
            | some pa =>
                if pa ≤ 0 then .blocked (.conflict 3438 3439)
                else if lot.weightedAverageRetailPricePer1000.any (· ≤ 0) then .blocked (.conflict 3437 3437)
                else match cigaretteMinimumExcise d.serial equivThousands floorPer1000 (relQty * pa)
                    lot.weightedAverageRetailPricePer1000 with
                | none => .blocked (.missing averagePriceMissing)
                | some minimum =>
                  let specific := equivThousands * k1
                  let adValorem := relQty * pa * cigaretteAdValoremRate d.serial
                  .value ⟨specific, adValorem, minimum, RatUtil.maxRat (specific + adValorem) minimum⟩

/-- Other manufactured tobacco (`Art. 354(1)(b)-(c)`, Annex 1 pct. 7–9). -/
inductive OtherTobaccoKind where
  | cigarsAndCigarillos
  | fineCutRollingTobacco
  | otherSmokingTobacco
deriving DecidableEq, Repr

/-- Annex 1 pct. 7–9 level in force on `exigDay` (`Art. 342(2)`: from 1 April, until an act changes it). -/
def otherTobaccoRate (exigDay : Day) : OtherTobaccoKind → Verdict Rat
  | .cigarsAndCigarillos => exciseLevelOn cigarExcise exigDay
  | .fineCutRollingTobacco => exciseLevelOn fineCutTobaccoExcise exigDay
  | .otherSmokingTobacco => exciseLevelOn otherSmokingTobaccoExcise exigDay

def evalOtherTobaccoExciseLei (d : Core.Date) (op : HarmonizedOperation)
    (kind : OtherTobaccoKind) (qty : Rat)
    (isNonTobaccoMedical : Bool := false) (isScientificTest : Bool := false) : Verdict Rat :=
  if d.serial < exciseTextCoveredFrom then .blocked (.beforeCoverage exciseTextCoveredFrom) else
  match evalTaxableReleasedQty op qty with
  | .blocked b => .blocked b
  | .ask q y n => .ask q y n
  | .value relQty =>
      if relQty == 0 then .value 0
      else if !isMisuseOfRelief op && (isNonTobaccoMedical || isScientificTest) then .value 0
      else Verdict.map (relQty * ·) (otherTobaccoRate d.serial kind)

/-!
## 6. Harmonized Excises — Energy Products & Electricity (`Arts. 355–358, 394, 399` — Fixes **D1, D4, D12**)
-/

/-- Energy & electricity product categories (Annex 1 pct. 10–18 + footnotes `*` & `**`). -/
inductive EnergyProduct where
  | leadedPetrolPer1000L
  | leadedPetrolPerTonne
  | unleadedPetrolPer1000L
  | unleadedPetrolPerTonne
  | dieselPer1000L
  | dieselPerTonne
  | heavyFuelOilCommercialPerTonne
  | heavyFuelOilNonCommercialPerTonne
  | heavyFuelOilUsedAsMotorFuelPerTonne          -- Art. 355(5): ordinary diesel tonne rate (NOT OUG 24/2026!)
  | lpgMotorFuelPerTonne
  | lpgHeatingPerTonne
  | lpgHouseholdCylinder (cylinderKg : Rat)      -- Annex 1 fn `*`: ≤ 12.5 kg -> 0; > 12.5 kg -> heating LPG
  | naturalGasMotorFuelPerGJ
  | naturalGasHeatingCommercialPerGJ
  | naturalGasHeatingNonCommercialPerGJ
  | keroseneMotorPer1000L
  | keroseneMotorPerTonne
  | keroseneHeatingPer1000L
  | keroseneHeatingPerTonne
  | keroseneNaturalPersonFuel                    -- Annex 1 fn `**`: 0 (non-excised)
  | coalCokeCommercialPerGJ
  | coalCokeNonCommercialPerGJ
  | electricityCommercialPerMWh
  | electricityNonCommercialPerMWh
deriving DecidableEq, Repr

/-- `Legea 162/2026 Arts. 5–6` official half-month diesel reduction publication (remediates **D4**). -/
inductive DieselUnit where | tonne | thousandLitres15C deriving DecidableEq, Repr

structure DieselPlattsPublication where
  window : Window
  unit : DieselUnit
  reductionPct : Nat
  publishedReductionLei : Rat
deriving DecidableEq, Repr

inductive DieselMarket where
  | otherDiesel
  | domesticStandard (plattsPub : Option DieselPlattsPublication)
  | unknown
deriving DecidableEq, Repr

/-- Whether an energy product belongs to Annex 1 rows **10–12** (leaded petrol, unleaded petrol,
    diesel, and `Art. 355(5)` diesel-assimilated heavy fuel oil). -/
def isEnergyRow10To12 : EnergyProduct → Bool
  | .leadedPetrolPer1000L | .leadedPetrolPerTonne
  | .unleadedPetrolPer1000L | .unleadedPetrolPerTonne
  | .dieselPer1000L | .dieselPerTonne
  | .heavyFuelOilUsedAsMotorFuelPerTonne => true
  | _ => false

/-- Whether an energy product takes the Annex 1 level itself, without CPI indexation (remediates **F1**): ONLY rows
    **10–12** (petrol, diesel, and `Art. 355(5)` diesel-assimilated heavy oil), in `2026` under the freeze of
    `Legea 141/2025 Art. V(1)` and from 1 January 2027 under `Art. 342(1^12)` (`OUG 54/2026 Art. 10(1) pct. 7`).
    NEVER applies in `2025`; rows **13–18** are ALWAYS CPI-indexed under `Art. 342(1)`! -/
def isExemptFromCpiIndexation (d : Core.Date) (prod : EnergyProduct) : Bool :=
  decide (d.year ≥ 2026) && isEnergyRow10To12 prod -- statutory-date: Legea nr. 141/2025 Art. V(1)

/-- Whether `d` falls in the `Legea 141/2025 Art. II pct. 49` & `Art. VII(1)` mid-year enacted
    window (`2025-08-01 .. 2025-12-31`) for rows **10–12**, whose `2025` annex column was
    enacted directly at its effective rate from `2025-08-01` (pre-`2025-08-01` rows 10–12 require
    CPI indexation / block when CPI is absent). -/
def isLaw141_2025EnactedFuelRate (d : Core.Date) (prod : EnergyProduct) : Bool :=
  isEnergyRow10To12 prod && decide (ymd 2025 8 1 ≤ d.serial && d.serial < ymd 2026 1 1)

/-- Raw Annex 1 base energy/electricity rate on `day` (before `Art. 342(1)` CPI indexation). Rows 10–12 read their
    dated schedules; rows 13–18 hold the same level in every column of the stored annex. -/
def annex1BaseEnergyRate (day : Day) (prod : EnergyProduct) : Verdict Rat :=
  match prod with
  | .leadedPetrolPerTonne => exciseLevelOn leadedPetrolExcisePerTonne day
  | .leadedPetrolPer1000L => exciseLevelOn leadedPetrolExcisePer1000Litres day
  | .unleadedPetrolPerTonne => exciseLevelOn unleadedPetrolExcisePerTonne day
  | .unleadedPetrolPer1000L => exciseLevelOn unleadedPetrolExcisePer1000Litres day
  | .dieselPerTonne | .heavyFuelOilUsedAsMotorFuelPerTonne => exciseLevelOn dieselExcisePerTonne day
  | .dieselPer1000L => exciseLevelOn dieselExcisePer1000Litres day
  | .heavyFuelOilCommercialPerTonne => .value ((7107 : Rat) / 100)
  | .heavyFuelOilNonCommercialPerTonne => .value ((7107 : Rat) / 100)
  | .lpgMotorFuelPerTonne => .value ((60770 : Rat) / 100)
  | .lpgHeatingPerTonne => .value ((53776 : Rat) / 100)
  | .lpgHouseholdCylinder kg => .value (if kg ≤ (125 : Rat) / 10 then 0 else (53776 : Rat) / 100)
  | .naturalGasMotorFuelPerGJ => .value ((1232 : Rat) / 100)
  | .naturalGasHeatingCommercialPerGJ => .value ((81 : Rat) / 100)
  | .naturalGasHeatingNonCommercialPerGJ => .value ((152 : Rat) / 100)
  | .keroseneMotorPerTonne => .value ((264092 : Rat) / 100)
  | .keroseneMotorPer1000L => .value ((211273 : Rat) / 100)
  | .keroseneHeatingPerTonne => .value ((222635 : Rat) / 100)
  | .keroseneHeatingPer1000L => .value ((178107 : Rat) / 100)
  | .keroseneNaturalPersonFuel => .value 0
  | .coalCokeCommercialPerGJ => .value ((71 : Rat) / 100)
  | .coalCokeNonCommercialPerGJ => .value ((142 : Rat) / 100)
  | .electricityCommercialPerMWh => .value ((237 : Rat) / 100)
  | .electricityNonCommercialPerMWh => .value ((474 : Rat) / 100)

/-- Verified MF `Legea 162/2026` half-month diesel reduction publication record
    (pinned via `mf_regim_accize_2026` in `RoFiscal.Corpus.BatchBProvenance` and `data/processed/batch_b_title8.json`). -/
structure PublishedDieselSegment where
  firstDay : Day
  stopDay : Day
  reductionPct : Nat
deriving DecidableEq, Repr

/-- Exact 8 verified official MF half-month diesel publications (`2026-08-16` through `2026-12-15` inclusive)
    from `mfinante.gov.ro/domenii/fiscalitate/impozite-si-taxe/regim-accize` (`mf_regim_accize_2026`):
    - `16–31 Aug 2026`: `20%` (`-560.86` -> `2,243.43 lei/1,000L`; `-663.75` -> `2,654.99 lei/t`)
    - `1 Sep – 15 Dec 2026` (7 segments): `25%` (`-701.07` -> `2,103.22 lei/1,000L`; `-829.69` -> `2,489.05 lei/t`). -/
def mfPublishedLaw162DieselSegments : List PublishedDieselSegment := [
  ⟨ymd 2026  8 16, ymd 2026  9  1, 20⟩,
  ⟨ymd 2026  9  1, ymd 2026  9 16, 25⟩,
  ⟨ymd 2026  9 16, ymd 2026 10  1, 25⟩,
  ⟨ymd 2026 10  1, ymd 2026 10 16, 25⟩,
  ⟨ymd 2026 10 16, ymd 2026 11  1, 25⟩,
  ⟨ymd 2026 11  1, ymd 2026 11 16, 25⟩,
  ⟨ymd 2026 11 16, ymd 2026 12  1, 25⟩,
  ⟨ymd 2026 12  1, ymd 2026 12 16, 25⟩
]

/-- Look up the official MF published `Legea 162/2026` segment for `exigDay`
    (`some seg` for `2026-08-16 .. 2026-12-15`; `none` for later unarchived segments). -/
def publishedMfDieselSegmentOpt (exigDay : Day) : Option PublishedDieselSegment :=
  mfPublishedLaw162DieselSegments.find? (fun s => decide (s.firstDay ≤ exigDay && exigDay < s.stopDay))

/-- 2026–2027 diesel temporary crisis (`OUG 19/2026` + `OUG 24/2026`: `oug24DieselStartDay` = `2026-04-07`
    through `oug24DieselEndDay` = `2026-06-30` inclusive) & `Legea 162/2026` + `HG 937/2026` dynamic
    half-month Platts reduction (`law162FirstSegmentDay` = `2026-08-16` through `hg937ExtendedEndDay` =
    `2027-02-01`, `0%..25%` 5-point steps, with exact statutory gap `2026-07-01 .. 2026-08-15` per
    `OUG 19/2026` Art. 1 and `Legea 162/2026` Art. 8(4)–(5)) strictly for `.domesticStandard` diesel
    (remediates **D4**, **F2**, **F3**, & **BLOCKER 1** — NEVER leaks to `.otherDiesel` or
    `heavyFuelOilUsedAsMotorFuel`, defaults to / validates against the 8 official MF published segments
    for `2026-08-16..2026-12-15` rejecting contradictory publications with `.conflict 16206 16207`,
    blocks `.missing` when market is omitted/unknown in active windows, and ceases de drept after
    `hg937ExtendedEndDay` per `Legea 162/2026` Art. 8(2)). -/
def dieselEffectiveRate (d : Core.Date) (u : DieselUnit) (base : Rat) (market : DieselMarket) : Verdict Rat :=
  if d.serial < oug24DieselStartDay ||
     (oug24DieselEndDay < d.serial && d.serial < law162FirstSegmentDay) ||
     hg937ExtendedEndDay < d.serial then
    .value base
  else match market with
  | .otherDiesel => .value base
  | .unknown => .blocked blockerMissingDieselMarket
  | .domesticStandard pubOpt =>
      if d.serial ≤ oug24DieselEndDay then
        .value (match u with | .tonne => (296370 : Rat) / 100 | .thousandLitres15C => (250429 : Rat) / 100)
      else match publishedMfDieselSegmentOpt d.serial with
      | some seg =>
          let officialRed := roundHalfUpCents (base * (seg.reductionPct : Rat) / 100)
          match pubOpt with
          | none => .value (base - officialRed)
          | some p =>
              if p.unit != u || p.window.first != seg.firstDay ||
                 p.window.stop != some seg.stopDay ||
                 p.reductionPct != seg.reductionPct ||
                 p.publishedReductionLei != officialRed then
                .blocked (.conflict 16206 16207)
              else
                .value (base - officialRed)
      | none =>
          match pubOpt with
          | none => .blocked blockerMissingPlattsPublication
          | some p =>
              let first := ymd d.year d.month (if d.day ≤ 15 then 1 else 16)
              let stop := if d.day ≤ 15 then ymd d.year d.month 16
                          else ymd d.year d.month 1 + (daysInMonth d.year d.month : Int)
              if p.unit != u || p.window.first != first || p.window.stop != some stop ||
                 ![0, 5, 10, 15, 20, 25].contains p.reductionPct ||
                 roundHalfUpCents (base * (p.reductionPct : Rat) / 100) != p.publishedReductionLei then
                .blocked (.conflict 16206 16207)
              else
                .value (base - p.publishedReductionLei)

/-- Effective energy/electricity unit rate (remediates **D1**, **D4**, **F1**, **F3**):
    - A day before the stored annex is before coverage
    - `cpiOpt` stands in only for a CPI factor that is not stored or not published (`evalCpiIndexation`)
    - Rows **10–12** take the Annex 1 level from `2026` on (`isExemptFromCpiIndexation`); `2025-08-01..2025-12-31`
      rows 10–12 use the directly enacted `Legea 141/2025` `2025` column; all other rows are CPI-indexed
    - `market` defaults to `.unknown` so omitted diesel market blocks `.missing` during `OUG 24/2026` / `Legea 162/2026`! -/
def energyEffectiveUnitRate (d : Core.Date) (prod : EnergyProduct)
    (cpiOpt : Option CpiEvidence := none)
    (market : DieselMarket := .unknown) : Verdict Rat :=
  if d.serial < annexCoveredFrom then .blocked (.beforeCoverage annexCoveredFrom) else
  Core.Verdict.bind (annex1BaseEnergyRate d.serial prod) fun base =>
  match prod with
  | .keroseneNaturalPersonFuel => .value 0
  | .lpgHouseholdCylinder kg =>
      if kg ≤ 0 then .blocked (.conflict 342 355)
      else if kg ≤ (125 : Rat) / 10 then .value 0
      else evalCpiIndexation base cpiOpt d
  | .dieselPerTonne =>
      if isExemptFromCpiIndexation d prod then
        dieselEffectiveRate d .tonne base market
      else if isLaw141_2025EnactedFuelRate d prod then
        .value base
      else
        Core.Verdict.bind (evalCpiIndexation base cpiOpt d) fun idxRate =>
          dieselEffectiveRate d .tonne idxRate market
  | .dieselPer1000L =>
      if isExemptFromCpiIndexation d prod then
        dieselEffectiveRate d .thousandLitres15C base market
      else if isLaw141_2025EnactedFuelRate d prod then
        .value base
      else
        Core.Verdict.bind (evalCpiIndexation base cpiOpt d) fun idxRate =>
          dieselEffectiveRate d .thousandLitres15C idxRate market
  | _ =>
      if isExemptFromCpiIndexation d prod || isLaw141_2025EnactedFuelRate d prod then
        .value base
      else
        evalCpiIndexation base cpiOpt d

/-- Whether a volumetric fuel requires `+15°C` measurement (`Art. 342(7)`, `Art. 345(8)`). -/
def requires15CVolumeMeasurement : EnergyProduct → Bool
  | .leadedPetrolPer1000L | .unleadedPetrolPer1000L | .dieselPer1000L
  | .keroseneMotorPer1000L | .keroseneHeatingPer1000L => true
  | _ => false

def isElectricityProduct : EnergyProduct → Bool
  | .electricityCommercialPerMWh | .electricityNonCommercialPerMWh => true
  | _ => false

def isGasOrCoalProduct : EnergyProduct → Bool
  | .naturalGasMotorFuelPerGJ | .naturalGasHeatingCommercialPerGJ | .naturalGasHeatingNonCommercialPerGJ
  | .coalCokeCommercialPerGJ | .coalCokeNonCommercialPerGJ => true
  | _ => false

/-- `Art. 394(1)` out-of-scope exceptions (product-scoped — remediates **D12**). -/
inductive EnergyExceptionArt394 where
  | none
  | woodCharcoalCn4401_4402
  | nonMotorNonHeatingUse
  | dualUseOrChemicalMetallurgical
  | electricityChemicalElectrolyticMetallurgical
  | electricityOver50PctProductCost (elecCost totalProductCost : Rat)
  | mineralogicalProcesses
deriving DecidableEq, Repr

def evalEnergyOutOfScopeArt394 (prod : EnergyProduct) (ex : EnergyExceptionArt394) : Verdict Bool :=
  match ex with
  | .none => .value false
  | .woodCharcoalCn4401_4402 => .value (!isElectricityProduct prod)
  | .nonMotorNonHeatingUse | .dualUseOrChemicalMetallurgical => .value (!isElectricityProduct prod)
  | .electricityChemicalElectrolyticMetallurgical => .value (isElectricityProduct prod)
  | .electricityOver50PctProductCost power total =>
      if power < 0 || total ≤ 0 || power > total then .blocked (.conflict 3941 3941)
      else .value (isElectricityProduct prod && decide (total < 2 * power))
  | .mineralogicalProcesses => .value true

/-- `Art. 399(1)(a)–(n)` statutory energy/electricity exemptions (product-scoped — remediates **D12**). -/
inductive EnergyExemptionArt399 where
  | none
  | aviationFuel (isPrivatePleasureFlying : Bool)          -- Art. 399(1)(a): fuel only, commercial only
  | maritimeInlandNavFuel (isPrivatePleasureCraft : Bool)  -- Art. 399(1)(b): fuel only, commercial only
  | onboardVesselElectricity                               -- Art. 399(1)(b): electricity only
  | electricityGenerationOrCHP                             -- Art. 399(1)(c)-(d): fuel or electricity
  | householdOrCharityGasCoalSolid                         -- Art. 399(1)(e): gas/coal ONLY (NOT petrol/diesel!)
  | aircraftVesselMfgTestMaintOrDredging                   -- Art. 399(1)(f)-(g): fuel only
  | furnaceChemicalReductionAdditive                       -- Art. 399(1)(h): fuel only
  | standardVehicleFuelTank                                -- Art. 399(1)(i): fuel only
  | humanitarianAidFromStateReserve                        -- Art. 399(1)(j): fuel only
  | hospitalSchoolWorshipHeating                           -- Art. 399(1)(k): fuel only
  | biomassBiofuel                                    -- Art. 399(1)(l): fuel only
  | renewableElectricity                                   -- Art. 399(1)(m): electricity only
  | smallOrOffGridElectricity (installedPowerKW : Rat)     -- Art. 399(1)(n): electricity < 250 kW only
deriving DecidableEq, Repr

def evalEnergyExemptArt399 (prod : EnergyProduct) (ex : EnergyExemptionArt399) : Verdict Bool :=
  match ex with
  | .none => .value false
  | .aviationFuel isPrivate => .value (!isElectricityProduct prod && !isPrivate)
  | .maritimeInlandNavFuel isPrivate => .value (!isElectricityProduct prod && !isPrivate)
  | .onboardVesselElectricity | .renewableElectricity => .value (isElectricityProduct prod)
  | .electricityGenerationOrCHP => .value true
  | .householdOrCharityGasCoalSolid => .value (isGasOrCoalProduct prod)
  | .aircraftVesselMfgTestMaintOrDredging | .furnaceChemicalReductionAdditive
  | .standardVehicleFuelTank | .humanitarianAidFromStateReserve
  | .hospitalSchoolWorshipHeating | .biomassBiofuel => .value (!isElectricityProduct prod)
  | .smallOrOffGridElectricity kw =>
      if kw < 0 then .blocked (.conflict 3991 3991)
      else .value (isElectricityProduct prod && decide (kw < 250))

/-- Complete Gold energy & electricity excise computation (remediates **D1, D4, D12, D16**):
    - A day before the stored Title VIII text is before coverage
    - Short-circuits to `0` for non-release/export (`Art. 340(9)`) and for `Art. 394` / `Art. 399` relief before
      any annex level is read; a taxable supply before the stored annex is before coverage
    - Enforces `Art. 340(4)`: `.misuseOfExemptProduct` NEVER receives `Art. 394` or `Art. 399` relief!
    - Product-scopes every `Art. 394` / `Art. 399` exemption
    - Enforces `+15°C` volume measurement (`Art. 342(7)`), CPI indexation on rows 13–18 (`D1`),
      and `OUG 24/2026` / `Legea 162/2026` strictly on `.domesticStandard` diesel (`D4`). -/
def evalEnergyExciseLei (d : Core.Date) (op : HarmonizedOperation)
    (prod : EnergyProduct) (qty : Rat) (measuredAt15C : Bool)
    (ex394 : EnergyExceptionArt394 := .none) (ex399 : EnergyExemptionArt399 := .none)
    (cpiOpt : Option CpiEvidence := none)
    (market : DieselMarket := .unknown) : Verdict Rat :=
  if d.serial < exciseTextCoveredFrom then .blocked (.beforeCoverage exciseTextCoveredFrom) else
  Core.Verdict.bind (evalTaxableReleasedQty op qty) fun relQty =>
    if relQty == 0 then .value 0
    else
      let rel394V : Verdict Bool :=
        if isMisuseOfRelief op then .value false else evalEnergyOutOfScopeArt394 prod ex394
      Core.Verdict.bind rel394V fun out394 =>
        if out394 then .value 0
        else
          let rel399V : Verdict Bool :=
            if isMisuseOfRelief op then .value false else evalEnergyExemptArt399 prod ex399
          Core.Verdict.bind rel399V fun exm399 =>
            if exm399 then .value 0
            else if d.serial < annexCoveredFrom then .blocked (.beforeCoverage annexCoveredFrom)
            else if requires15CVolumeMeasurement prod && !measuredAt15C then
              .blocked blockerMissing15CDensityConversion
            else
              let rateV := match energyEffectiveUnitRate d prod cpiOpt market with
                | .blocked b =>
                    if b == blockerMissingCpiSeries then
                      .blocked (.missing [
                        FactKey.inputFact "cpi_opt_comparison_september_year" [],
                        FactKey.inputFact "cpi_opt_factor" []])
                    else if b == blockerMissingDieselMarket then .blocked (.missing [FactKey.inputFact "market" []])
                    else if b == blockerMissingPlattsPublication then
                      .blocked (.missing [
                        FactKey.inputFact "market_domestic_standard_platts_pub_window_first_date" [],
                        FactKey.inputFact "market_domestic_standard_platts_pub_unit" [],
                        FactKey.inputFact "market_domestic_standard_platts_pub_reduction_pct" [],
                        FactKey.inputFact "market_domestic_standard_platts_pub_published_reduction_lei" []])
                    else .blocked b
                | v => v
              Core.Verdict.bind rateV fun rate =>
                .value (relQty * rate)

/-- `Art. 342(9)–(10)` commercial road-transport diesel refund eligibility (`≥ 7.5 t` / non-local M2-M3). -/
inductive CommercialDieselVehicleKind where
  | roadFreight (maxAuthorizedWeightTonnes : Rat)
  | passengerM2M3 (isLocalPublicTransport : Bool)
  | otherVehicle
deriving DecidableEq, Repr

def isArt342Para9CommercialDieselRefundEligible : CommercialDieselVehicleKind → Bool
  | .roadFreight tonnes => decide ((75 : Rat) / 10 ≤ tonnes)
  | .passengerM2M3 isLocal => !isLocal
  | .otherVehicle => false

/-!
## 7. Non-Harmonized Excises (`Cap. II, Arts. 439–448^3`, Annex 2, `HG 39/2026` — Fixes **D14**)
-/

/-- All 7 statutory non-harmonized product categories (`Art. 439(2)(a)–(g)`). -/
inductive NonHarmonizedProduct where
  | heatedTobaccoCn2404_11_00                      -- Art. 439(2)(a): lei / kg
  | nicotineOrNonNicotineLiquid                    -- Art. 439(2)(b): lei / ml
  | tobaccoSubstituteInhalation                    -- Art. 439(2)(c): lei / kg
  | sugarBeverage (hasAddedSugar : Option Bool)
      (totalSugarGramsPer100ml : Rat)
      (isRestaurantOrConsumerAdded : Bool := false) -- Art. 439(2)(d)-(e), (4) & HG 1/2016 pct. 165: lei / hl
  | oralNicotinePouchesCn2404_91_90                -- Art. 439(2)(f) & Art. 442(6): lei / kg solid substrate
  | chewingOrNasalTobaccoCn2403_99_10_00           -- Art. 439(2)(g): lei / kg (eff. 2025-12-15, OUG 68/2025)
deriving DecidableEq, Repr

/-- Sugar-sweetened beverage bracket (`Art. 439(2)(d)–(e)` & `(4)`). -/
inductive SugarDrinkBracket where
  | exempt
  | bracket5to8g
  | bracketOver8g
deriving DecidableEq, Repr

def evalSugarDrinkBracket (hasAddedOpt : Option Bool) (totalSugarGPer100ml : Rat)
    (isRestaurantOrConsumerAdded : Bool := false) : Verdict SugarDrinkBracket :=
  if totalSugarGPer100ml < 0 then .blocked (.conflict 439 439)
  else if isRestaurantOrConsumerAdded || decide (totalSugarGPer100ml < 5) || hasAddedOpt == some false then
    .value .exempt
  else match hasAddedOpt with
  | none => .blocked (.missing [FactKey.inputFact "prod_sugar_beverage_has_added_sugar" []])
  | some false => .value .exempt
  | some true =>
      if totalSugarGPer100ml ≤ 8 then .value .bracket5to8g
      else .value .bracketOver8g

/-- Annex 2 non-harmonized unit rate (`Art. 442(1)`, `Legea 141/2025 Art. VII(1)` eff. `2025-08-01`,
    `OUG 68/2025` Art. I pct. 20 & Art. V(1) eff. `2025-12-15` — remediates **F4**, **F5**, & **F6**):
    - Grounded in `RoFiscal.Corpus.BatchBProvenance.title8AnnexPins` (`title8_anexa_2`) and `oug_68_2025`
    - A day before the stored annex (`annexCoveredFrom`) is before coverage; the level of the last column
      stays in force until an act changes it
    - Chewing/nasal tobacco (`Art. 439(2)(g)`, Annex 2 Row 7) blocks before the first day of
      `chewingAndNasalTobaccoExcise` (`2025-12-15`, `OUG 68/2025`) with `blockerProductNotInEffectBeforeDate`,
      and from that day reads its own Row 7 schedule (`1,172.45 lei/kg` for `2025-12-15..2026-03-31`,
      `1,198.28 lei/kg` from `2026-04-01`, NOT reusing Row 2 heated tobacco!), rejecting any contradictory
      `annex2Row7RateOpt` with `.conflict 439 442`. -/
def nonHarmonizedUnitRate (exigDay : Day) (prod : NonHarmonizedProduct)
    (annex2Row7RateOpt : Option Rat := none) : Verdict Rat :=
  if exigDay < annexCoveredFrom then .blocked (.beforeCoverage annexCoveredFrom) else
  match prod with
  | .sugarBeverage hasAddedOpt sugar isRest =>
      Core.Verdict.bind (evalSugarDrinkBracket hasAddedOpt sugar isRest) fun br =>
        match br with
        | .exempt => .value 0
        | .bracket5to8g => exciseLevelOn sugarDrinkExcise5To8Grams exigDay
        | .bracketOver8g => exciseLevelOn sugarDrinkExciseOver8Grams exigDay
  | .chewingOrNasalTobaccoCn2403_99_10_00 =>
      if exigDay < chewingAndNasalTobaccoExcise.earliest.first then .blocked blockerProductNotInEffectBeforeDate
      else
        Core.Verdict.bind (exciseLevelOn chewingAndNasalTobaccoExcise exigDay) fun rate =>
          match annex2Row7RateOpt with
          | none => .value rate
          | some r =>
              if r != rate then .blocked (.conflict 439 442)
              else .value rate
  | .nicotineOrNonNicotineLiquid => exciseLevelOn vapingLiquidExcise exigDay
  | .heatedTobaccoCn2404_11_00 => exciseLevelOn heatedTobaccoExcise exigDay
  | .tobaccoSubstituteInhalation => exciseLevelOn tobaccoSubstituteExcise exigDay
  | .oralNicotinePouchesCn2404_91_90 => exciseLevelOn nicotinePouchExcise exigDay

/-- Non-harmonized operations including `Art. 448^1` Romanian fiscal warehouse regime for `(a)` & `(g)` (**D14**). -/
inductive NonHarmonizedOperation where
  | icaInRO
  | importReleaseFreeCirculation
  | domesticProductionSaleInRO
  | producedButUnsold
  | directExportOutsideEU
  | intraEUDeliveryToOtherMS
  | returnToSupplierOrMarketWithdraw
  | romanianWarehouseArt448_1 (relOp : HarmonizedOperation)
deriving DecidableEq, Repr

/-- Whether the harmonized rules write `op` for wine, energy products or electricity only (`Arts. 340(12), 342(20)-(21),
    356-358`), so that it cannot concern the tobacco of a production warehouse (`Art. 448^1`). -/
def isWineOrEnergyOperation : HarmonizedOperation → Bool
  | .energyOfferedOrUsedAsFuel | .vesselAircraftFuelNonEU
  | .smallWineProducerCommercialSale | .smallWineProducerSaleToWarehouse _
  | .naturalGasSupplyToFinalConsumer | .naturalGasSelfConsumption | .naturalGasGridCapacityMaintenance
  | .coalCokeDeliveryInRO
  | .electricitySupplyToFinalConsumer | .electricitySelfConsumption | .electricityGridOrGenMaintenance => true
  | _ => false

/-- The quantity released from a Romanian production warehouse of heated, chewing or nasal tobacco, or of a refill with
    heated tobacco (`Art. 448^1`; `HG 1/2016 pct. 165(8)`). -/
private def evalWarehouseReleasedQty (op : HarmonizedOperation) (grossQty : Rat) : Verdict Rat :=
  if isWineOrEnergyOperation op then .blocked (.conflict 44801 439) else evalTaxableReleasedQty op grossQty

/-- Complete Gold non-harmonized excise evaluation (remediates **D14**, **F4**, **F6**):
    - Short-circuits to `0` on `Art. 443(1)` export, intra-EU delivery, return/withdrawal, & unsold stock!
    - Strictly validates `Art. 442(5)` stamp deduction: ONLY `(a)` heated tobacco and `(g)` chewing/nasal tobacco;
      blocks `.conflict 4425 439` on ineligible products and `.disputed 4425` if `usedStampLei > gross`!
    - Applies `Art. 448^1` harmonized release rules for Romanian fiscal warehouse events on `(a)` and `(g)`!
    - For `(g)` chewing/nasal tobacco (`≥ 2025-12-15`), omitting `annex2Row7RateOpt` automatically
      selects the pinned `OUG 68/2025` Annex 2 Row 7 rate (`1,172.45 lei/kg` for `2025-12-15..2026-03-31`,
      `1,198.28 lei/kg` from `2026-04-01`, never reusing Row 2); supplying a contradictory rate blocks
      with `.conflict 439 442`! -/
def evalNonHarmonizedExciseLei (d : Core.Date) (op : NonHarmonizedOperation)
    (prod : NonHarmonizedProduct) (qty : Rat) (usedStampLei : Rat := 0)
    (annex2Row7RateOpt : Option Rat := none) : Verdict Rat :=
  if qty < 0 || usedStampLei < 0 then .blocked (.conflict 4425 439)
  else match op with
  | .directExportOutsideEU | .intraEUDeliveryToOtherMS
  | .returnToSupplierOrMarketWithdraw | .producedButUnsold => .value 0
  | .romanianWarehouseArt448_1 relOp =>
      match prod with
      | .heatedTobaccoCn2404_11_00 | .chewingOrNasalTobaccoCn2403_99_10_00 =>
          match evalWarehouseReleasedQty relOp qty with
          | .blocked b => .blocked b
          | .ask q y n => .ask q y n
          | .value relQty =>
              if relQty == 0 then .value 0
              else match nonHarmonizedUnitRate d.serial prod annex2Row7RateOpt with
              | .blocked b => .blocked b
              | .ask q y n => .ask q y n
              | .value rate =>
                  let gross := relQty * rate
                  if usedStampLei > gross then .blocked (.disputed 4425)
                  else .value (gross - usedStampLei)
      | _ => .blocked (.conflict 44801 439)
  | .icaInRO | .importReleaseFreeCirculation | .domesticProductionSaleInRO =>
      match nonHarmonizedUnitRate d.serial prod annex2Row7RateOpt with
      | .blocked b => .blocked b
      | .ask q y n => .ask q y n
      | .value rate =>
          let gross := qty * rate
          match prod with
          | .heatedTobaccoCn2404_11_00 | .chewingOrNasalTobaccoCn2403_99_10_00 =>
              if usedStampLei > gross then .blocked (.disputed 4425)
              else .value (gross - usedStampLei)
          | _ =>
              if usedStampLei != 0 then .blocked (.conflict 4425 439)
              else .value gross

/-- The duty of one component of a mixed refill. A refill made in a Romanian production warehouse follows the release
    rules of `Arts. 339-341` with all its components (`HG 1/2016 pct. 165(8)`), although `Art. 448^1` names only
    `Art. 439(2)(a)` and `(g)` for products on their own. -/
private def evalMixedRefillComponentLei (d : Core.Date) (op : NonHarmonizedOperation)
    (prod : NonHarmonizedProduct) (qty usedStampLei : Rat) : Verdict Rat :=
  match op with
  | .romanianWarehouseArt448_1 relOp =>
      Core.Verdict.bind (evalWarehouseReleasedQty relOp qty) fun released =>
        if released == 0 then .value 0
        else evalNonHarmonizedExciseLei d .domesticProductionSaleInRO prod released usedStampLei
  | _ => evalNonHarmonizedExciseLei d op prod qty usedStampLei

/-- `HG 1/2016 pct. 165(6)` as amended by `HG 39/2026` (eff. `2026-02-02`): mixed vaping refill duty
    equals the exact sum of component duties (`e-liquid + heated tobacco + tobacco substitute`) (**D14**).
    The warehouse regime needs heated tobacco in the mixture (`pct. 165(8)`: "produsele prevăzute la art. 439
    alin. (2) lit. a) și b) ... sau ... lit. a) și c)"). One lost quantity cannot be split between millilitres and
    kilograms, so a partial loss of a refill in the warehouse is `.outOfScope 439168`. -/
def evalMixedVapingRefillLei (d : Core.Date) (op : NonHarmonizedOperation)
    (liquidMl heatedTobaccoKg substituteKg stampsOnTobaccoLei : Rat) : Verdict Rat :=
  let warehouseBlocker : Option Blocker := match op with
    | .romanianWarehouseArt448_1 (.partialNaturalLoss _ _ _) => some (.outOfScope 439168)
    | .romanianWarehouseArt448_1 _ => if heatedTobaccoKg ≤ 0 then some (.conflict 44801 439) else none
    | _ => none
  if let some b := warehouseBlocker then .blocked b else
  match evalMixedRefillComponentLei d op .nicotineOrNonNicotineLiquid liquidMl 0 with
  | .blocked b => .blocked b
  | .ask q y n => .ask q y n
  | .value liqDuty =>
      match evalMixedRefillComponentLei d op .heatedTobaccoCn2404_11_00 heatedTobaccoKg stampsOnTobaccoLei with
      | .blocked b => .blocked b
      | .ask q y n => .ask q y n
      | .value tobDuty =>
          match evalMixedRefillComponentLei d op .tobaccoSubstituteInhalation substituteKg 0 with
          | .blocked b => .blocked b
          | .ask q y n => .ask q y n
          | .value subDuty => .value (liqDuty + tobDuty + subDuty)

/-- CPF-integrated `Art. 447(1)–(2)` non-harmonized payment deadline (remediates **D7** & **D14**). -/
def evalNonHarmonizedPaymentDeadline (d : Core.Date) (op : NonHarmonizedOperation) :
    Verdict PaymentDeadlineResult :=
  match op with
  | .icaInRO | .domesticProductionSaleInRO =>
      Core.Verdict.bind (following25WorkingDay d.year.toNat d.month) (fun due => .value (.byDay due))
  | .importReleaseFreeCirculation => .value (.byDay d.serial)
  | .directExportOutsideEU | .intraEUDeliveryToOtherMS
  | .returnToSupplierOrMarketWithdraw | .producedButUnsold => .value .notPayable
  | .romanianWarehouseArt448_1 relOp =>
      if isWineOrEnergyOperation relOp then .blocked (.conflict 44801 439)
      else evalHarmonizedPaymentDeadline d relOp .manufacturedTobacco .other

/-- `Art. 448^3(5)` personal-use traveler limits from another EU Member State (`≤ 250 g` AND `≤ 800 sticks`
    — remediates **F7** so exceeding either quantitative ceiling triggers commercial treatment under alin. (6)!). -/
inductive TravelerNonHarmonizedItem where
  | heatedTobacco (grams : Rat) (sticks : Nat)
  | chewingTobacco (grams : Rat)
  | nasalTobacco (grams : Rat)
deriving DecidableEq, Repr

def isTravelerPersonalUseExemptArt448_3 (isOccasionalPersonalTransport : Bool)
    (item : TravelerNonHarmonizedItem) : Bool :=
  if !isOccasionalPersonalTransport then false
  else match item with
  | .heatedTobacco grams sticks =>
      decide (0 ≤ grams) && decide (grams ≤ 250) && decide (sticks ≤ 800)
  | .chewingTobacco grams => decide (0 ≤ grams) && decide (grams ≤ 250)
  | .nasalTobacco grams => decide (0 ≤ grams) && decide (grams ≤ 250)

/-!
## 8. Restitution vs Remission (`D15`), Fiscal Warehouses, Guarantees (`D11`), & Movement (`Arts. 348, 362–367, 400–401`)
-/

/-- Refund / remission grounds under `Art. 400(1)–(4), (7)`, `Art. 443`, `Art. 448^2` (remediates **D15**). -/
inductive ReliefGround where
  | recycledEnergyArt400_1
  | withdrawnAlcoholOrTobaccoArt400_2
  | exportedOrDeliveredEUArt400_3
  | returnedToWarehouseArt400_4
  | chapterIIReexportOrReturnArt443_1
  | chapterIIWithdrawnArt443_2
  | chapterIIWarehouseExportArt448_2
deriving DecidableEq, Repr

inductive ReliefMode where | refund | remission deriving DecidableEq, Repr

structure ReliefClaim where
  ground : ReliefGround
  eligible : Option Bool
  withinPrescription : Option Bool               -- Art. 400(6)
  requestedLei : Rat
  previouslyRefundedLei : Rat                    -- Art. 400(5) cumulative cap!
  paidInRomaniaLei : Rat
  outstandingUnpaidLei : Rat
deriving DecidableEq, Repr

/-- Exact `Art. 400(5)–(7)`, `Art. 443`, `Art. 448^2` relief ceiling (remediates **D15**):
    - Remission is permitted ONLY for `Art. 400(2)` (withdrawn alcohol/tobacco) and `Art. 400(4)` (returned to warehouse)!
    - Cumulative refunds can NEVER exceed `paidInRomaniaLei - previouslyRefundedLei`! -/
def evalReliefCeilingLei (c : ReliefClaim) (reliefMode : ReliefMode) : Verdict Rat :=
  if c.requestedLei < 0 || c.previouslyRefundedLei < 0 ||
     c.paidInRomaniaLei < c.previouslyRefundedLei || c.outstandingUnpaidLei < 0 then
    .blocked (.conflict 4005 4005)
  else if reliefMode == .remission &&
          c.ground != .withdrawnAlcoholOrTobaccoArt400_2 &&
          c.ground != .returnedToWarehouseArt400_4 then
    .value 0
  else if c.eligible == some false || c.withinPrescription == some false then
    .value 0
  else match c.eligible, c.withinPrescription with
  | none, none => .blocked (.missing [FactKey.inputFact "c_eligible" [], FactKey.inputFact "c_within_prescription" []])
  | none, some _ => .blocked (.missing [FactKey.inputFact "c_eligible" []])
  | some _, none => .blocked (.missing [FactKey.inputFact "c_within_prescription" []])
  | some true, some true =>
      .value (RatUtil.minRat c.requestedLei
        (match reliefMode with
         | .refund => c.paidInRomaniaLei - c.previouslyRefundedLei
         | .remission => c.outstandingUnpaidLei))
  | _, _ => .value 0

/-- `Art. 365(1), (2)(f), (6)–(8)` warehouse permit & `OUG 89/2025 Art. V(1)-(4)` / `OUG 9/2026 Art. XI pct. 2`
    transitional reauthorization window (`2026-03-31 .. 2026-05-31`, statutory lapse `2026-06-01` — B2!). -/
def oug89ArtVReauthStartDay : Day := ymd 2026 3 31
def evalOug89ArtVReauthEndDay : Day := ymd 2026 5 31
def oug89ArtVStatutoryLapseDay : Day := ymd 2026 6 1
def blockerMissingOug89ArtVReauth : Blocker := .missing [.transitionalAct 892025]

/-- Transitional reauthorization facts under `OUG 89/2025 Art. V(1)-(4)` as amended by `OUG 9/2026 Art. XI pct. 2` (`B2`). -/
structure Oug89ArtVReauthFacts where
  /-- Whether the authorization/attestation falls within `OUG 89/2025 Art. V(1)` scope (fiscal warehouses,
      registered consignees/consignors, authorized importers, wholesale alcohol/tobacco/fuel). -/
  isEnergyFuelOrAlcoholSubjectToOug89ArtV : Option Bool := none
  /-- Whether reauthorization/reregistration was filed between `2026-03-31` and `2026-05-31` inclusive. -/
  reapplicationFiledMar31ToMay31_2026 : Option Bool := none
  /-- When a timely reapplication was filed (`Art. V(2)`), whether the authorization/refusal decision is still pending. -/
  reapplicationStillPending : Option Bool := none
  /-- Whether the permit is covered by `OUG 89/2025 Art. V(4)` exceptions (exclusive wine production by
      non-large/medium taxpayers, `Art. 353` small distilleries, `Art. 349` small independent breweries). -/
  coveredByArtVPara4Exception : Option Bool := none
deriving DecidableEq, Repr

inductive WarehousePermit where
  | initialPending (completeFileDay : Day)
  | refused
  | revoked
  | issued (firstValidDay lastValidDay : Day) (renewalFiledDay : Option Day) (renewalStillPending : Option Bool)
deriving DecidableEq, Repr

private def evalOrdinaryArt365Usable (today first last : Day)
    (renewalOpt : Option Day) (pendingOpt : Option Bool) : Verdict Bool :=
  if today ≤ last then .value true
  else match renewalOpt with
  | none => .value false
  | some filed =>
      if filed < first || filed + 60 > last then .value false
      else match pendingOpt with
      | none => .blocked (.disputed 3658)
      | some b => .value b

private def agreeOug89Branch (b1 b2 : Verdict Bool) : Verdict Bool :=
  if b1 == b2 then b1 else .blocked blockerMissingOug89ArtVReauth

private def evalOug89ArtVGivenScopeAndPara4 (today first last : Day)
    (renewalOpt : Option Day) (pendingOpt : Option Bool)
    (reauth : Oug89ArtVReauthFacts) (inScope para4Exempt : Bool) : Verdict Bool :=
  if !inScope || para4Exempt then
    evalOrdinaryArt365Usable today first last renewalOpt pendingOpt
  else
    -- OUG 89/2025 Art. V(1)-(3) + OUG 9/2026 Art. XI pct. 2 (B2):
    -- Timely reapplication preserves the old permit strictly until decision (`Art. V(2)`)
    -- throughout the amended window and onward; June 1 statutory lapse governs non-filers (`Art. V(3)`).
    match reauth.reapplicationFiledMar31ToMay31_2026 with
    | none => .blocked blockerMissingOug89ArtVReauth
    | some false =>
        if today < oug89ArtVStatutoryLapseDay then
          evalOrdinaryArt365Usable today first last renewalOpt pendingOpt
        else
          .value false
    | some true =>
        match reauth.reapplicationStillPending with
        | some true => .value true
        | some false => .value false
        | none => .blocked blockerMissingOug89ArtVReauth

private def evalOug89ArtVGivenScope (today first last : Day)
    (renewalOpt : Option Day) (pendingOpt : Option Bool)
    (reauth : Oug89ArtVReauthFacts) (inScope : Bool) : Verdict Bool :=
  if !inScope then
    evalOrdinaryArt365Usable today first last renewalOpt pendingOpt
  else match reauth.coveredByArtVPara4Exception with
  | some p4 => evalOug89ArtVGivenScopeAndPara4 today first last renewalOpt pendingOpt reauth true p4
  | none =>
      agreeOug89Branch
        (evalOug89ArtVGivenScopeAndPara4 today first last renewalOpt pendingOpt reauth true false)
        (evalOug89ArtVGivenScopeAndPara4 today first last renewalOpt pendingOpt reauth true true)

/-- `Art. 365(1), (2)(f), (6)–(8)` + `OUG 89/2025 Art. V(1)-(4)` + `OUG 9/2026 Art. XI pct. 2` warehouse permit
    usability evaluator (`B2`):
    - Existing pre-`2026-03-31` permits valid through `2026-03-31` are evaluated via exact branch agreement
      over `isEnergyFuelOrAlcoholSubjectToOug89ArtV` and `coveredByArtVPara4Exception` from `2026-03-31` onward;
    - Whenever an omitted scope or `Art. V(4)` exception flag allows branches that disagree (including rejected
      reapplications before June 1 or paper expiry before June 1), returns `.blocked blockerMissingOug89ArtVReauth`;
    - On/after `2026-06-01`, permits subject to `OUG 89/2025 Art. V(1)` outside `Art. V(4)` exceptions LAPSE BY LAW
      (`.value false`) if no Mar 31–May 31 reapplication was filed, and continue strictly until decision if timely filed (`Art. V(2)`);
    - Permits covered by `Art. V(4)` (non-large/medium exclusive wine, `Art. 353` small distilleries, `Art. 349` small breweries)
      retain validity through their printed expiry date under ordinary `Art. 365` rules. -/
def isWarehousePermitUsable (today : Day) (p : WarehousePermit) (matchesSiteAndProduct : Bool)
    (reauth : Oug89ArtVReauthFacts := {}) : Verdict Bool :=
  if !matchesSiteAndProduct then .value false
  else match p with
  | .initialPending _ | .refused | .revoked => .value false
  | .issued first last renewalOpt pendingOpt =>
      if last < first then .blocked (.conflict 3652 3657)
      else if today < first then .value false
      else if reauth.reapplicationFiledMar31ToMay31_2026 == some false &&
              reauth.reapplicationStillPending == some true then
        .blocked (.conflict 8905 8905)
      else if oug89ArtVReauthStartDay ≤ today && first < oug89ArtVReauthStartDay then
        match evalOrdinaryArt365Usable oug89ArtVReauthStartDay first last renewalOpt pendingOpt with
        | .value false =>
            evalOrdinaryArt365Usable today first last renewalOpt pendingOpt
        | .blocked b => .blocked b
        | .ask q y n => .ask q y n
        | .value true =>
            match reauth.isEnergyFuelOrAlcoholSubjectToOug89ArtV with
            | some inScope =>
                evalOug89ArtVGivenScope today first last renewalOpt pendingOpt reauth inScope
            | none =>
                agreeOug89Branch
                  (evalOug89ArtVGivenScope today first last renewalOpt pendingOpt reauth false)
                  (evalOug89ArtVGivenScope today first last renewalOpt pendingOpt reauth true)
      else
        evalOrdinaryArt365Usable today first last renewalOpt pendingOpt

/-- Explicit named-argument evaluator for `Art. 365` + `OUG 89/2025 Art. V(1)-(4)` / `OUG 9/2026 Art. XI pct. 2` (`B2`). -/
def evalWarehousePermitUsableVerdict (today : Day) (p : WarehousePermit) (matchesSiteAndProduct : Bool)
    (isEnergyFuelOrAlcoholSubjectToOug89ArtV : Option Bool)
    (reapplicationFiledMar31ToMay31_2026 : Option Bool)
    (coveredByArtVPara4Exception : Option Bool)
    (reapplicationStillPending : Option Bool := none) : Verdict Bool :=
  isWarehousePermitUsable today p matchesSiteAndProduct {
    isEnergyFuelOrAlcoholSubjectToOug89ArtV := isEnergyFuelOrAlcoholSubjectToOug89ArtV
    reapplicationFiledMar31ToMay31_2026 := reapplicationFiledMar31ToMay31_2026
    reapplicationStillPending := reapplicationStillPending
    coveredByArtVPara4Exception := coveredByArtVPara4Exception
  }

/-- Standard production-warehouse guarantee (`HG 1/2016 pct. 8(5),(9),(14),(39)–(39^1)`):
    `6%` of annual excise, capped at macro-group max, reduced 50%/75% for 24/36 clean months,
    and ALWAYS floored at `minProductionGuaranteeLei`! -/
def evalStandardProductionGuaranteeLei (cat : ProductionGuaranteeCategory)
    (annualExciseLei : Rat) (cleanConsecutiveMonths : Nat) : Rat :=
  let raw6Pct := RatUtil.clampNonneg annualExciseLei * ((6 : Rat) / 100)
  let capped := RatUtil.minRat raw6Pct (maxWarehouseGuaranteeLei cat)
  let reduced := capped * guaranteeComplianceMultiplier cleanConsecutiveMonths
  RatUtil.maxRat reduced (minProductionGuaranteeLei cat)

/-- Operator roles subject to `Art. 348` guarantees (remediates **D11**). -/
inductive ExciseOperatorRole where
  | fiscalWarehouse
  | registeredConsignee
  | registeredConsignor
  | authorizedImporter
deriving DecidableEq, Repr

/-- Whether the high-fiscal-risk regime (`Art. 348(1^1)-(1^6)`) is legally active for `(role, d)`:
    - `registeredConsignee`: active from `2025-02-01` (`OUG 138/2024`)
    - `fiscalWarehouse`: active from **`2026-03-31`** (`OUG 89/2025`, `Art. 348(1^4)` — remediates **D11**!). -/
def highRiskRegimeActiveForRole (d : Core.Date) (role : ExciseOperatorRole) : Bool :=
  match role with
  | .registeredConsignee => decide (ymd 2025 2 1 ≤ d.serial)
  | .fiscalWarehouse => decide (ymd 2026 3 31 ≤ d.serial)
  | .registeredConsignor | .authorizedImporter => false

/-- Complete Gold operator guarantee evaluator (remediates **D11** & **F10**):
    - Enforces `Art. 367(2)` emergency-stock / state-reserve warehouse exemption (`0` for non-high-risk!)
    - Enforces `2026-03-31` (`OUG 89/2025`) effective date for high-risk warehouses (`120%` or prejudice)
    - Defaults `evaluatedPrejudiceOpt` safely to `none` (blocking `.disputed 34814` for high-risk operators
      unless an ANAF prejudice figure is explicitly provided — never silently asserting `0`!). -/
def evalOperatorGuaranteeLei (d : Core.Date) (role : ExciseOperatorRole)
    (isHighRiskOpt : Option Bool) (isReserveOnlyWarehouse : Bool := false)
    (standardNormAmountOpt : Option Rat := none)
    (intendedShipmentExciseOpt : Option Rat := none)
    (evaluatedPrejudiceOpt : Option Rat := none) : Verdict Rat :=
  let riskActive := highRiskRegimeActiveForRole d role
  if role == .fiscalWarehouse && isReserveOnlyWarehouse then
    if !riskActive then .value 0
    else match isHighRiskOpt with
    | none => .blocked (.missing [FactKey.inputFact "is_high_risk_opt" []])
    | some false => .value 0
    | some true =>
        match intendedShipmentExciseOpt, evaluatedPrejudiceOpt with
        | none, _ | _, none =>
            let missing : List FactKey :=
              (if intendedShipmentExciseOpt.isNone then [FactKey.inputFact "intended_shipment_excise_opt_lei" []] else []) ++
              (if evaluatedPrejudiceOpt.isNone then [FactKey.inputFact "evaluated_prejudice_opt_lei" []] else [])
            .blocked (.missing missing)
        | some plan, some dmg =>
            if plan < 0 || dmg < 0 then .blocked (.conflict 34814 34814)
            else .value (RatUtil.maxRat (plan * ((120 : Rat) / 100)) dmg)
  else if riskActive then
    match isHighRiskOpt with
    | none => .blocked (.missing [FactKey.inputFact "is_high_risk_opt" []])
    | some true =>
        match intendedShipmentExciseOpt, evaluatedPrejudiceOpt with
        | none, _ | _, none =>
            let missing : List FactKey :=
              (if intendedShipmentExciseOpt.isNone then [FactKey.inputFact "intended_shipment_excise_opt_lei" []] else []) ++
              (if evaluatedPrejudiceOpt.isNone then [FactKey.inputFact "evaluated_prejudice_opt_lei" []] else [])
            .blocked (.missing missing)
        | some plan, some dmg =>
            if plan < 0 || dmg < 0 then .blocked (.conflict 34814 34814)
            else .value (RatUtil.maxRat (plan * ((120 : Rat) / 100)) dmg)
    | some false =>
        match standardNormAmountOpt with
        | none => .blocked (.missing [FactKey.inputFact "standard_norm_amount_opt_lei" []])
        | some norm => if norm < 0 then .blocked (.conflict 3481 3481) else .value norm
  else
    match standardNormAmountOpt with
    | none => .blocked (.missing [FactKey.inputFact "standard_norm_amount_opt_lei" []])
    | some norm => if norm < 0 then .blocked (.conflict 3481 3481) else .value norm

/-- Automatic extension (`de drept`) of guarantee over overdue ANAF obligations (`Art. 348(1^3),(1^6),(2)` —
    remediates **D11**: `> 5 days` for high-risk warehouses ONLY from `2026-03-31`, `> 30 days` otherwise!). -/
def isGuaranteeAutoExtendsOverArrears (d : Core.Date) (role : ExciseOperatorRole)
    (isHighRisk : Bool) (daysOverdue : Nat) : Bool :=
  let special := isHighRisk && highRiskRegimeActiveForRole d role
  decide ((if special then 5 else 30) < daysOverdue)

/-- Non-harmonized operator authorization guarantee (`Art. 444(3)` & `HG 1/2016 pct. 170(4)`): `3%`. -/
def evalNonHarmonizedAuthGuaranteeLei (annualExciseLei : Rat) : Rat :=
  RatUtil.clampNonneg annualExciseLei * ((3 : Rat) / 100)

/-- `Art. 401(2)–(3), (6)` permissible duty-suspension movement destinations. -/
inductive SuspensiveOrigin where
  | fiscalWarehouse
  | importPlaceByRegisteredConsignor
deriving DecidableEq, Repr

inductive SuspensiveDestination where
  | anotherFiscalWarehouse
  | registeredConsignee
  | euExitPlaceExport
  | art395ExemptRecipientOtherMS
  | exitCustomsOfficeExternalTransit
  | directDeliveryPlaceInRO
  | unregisteredRetailShop
deriving DecidableEq, Repr

set_option linter.unusedVariables false in
def isPermittedSuspensiveMovement (orig : SuspensiveOrigin) (dest : SuspensiveDestination)
    (hasValidExciseCodes : Bool) : Bool :=
  if !hasValidExciseCodes then false
  else match dest with
  | .unregisteredRetailShop => false
  | _ => true

/-!
## 9. Universal Algebraic & Structural Invariants (Gold Kernel Theorems)
-/

/-- **U1 (`Art. 343(6)`)**: for every date, floor per 1,000, physical packs, rolls, length, specific rate and retail
    price, the core formula `cigaretteExciseCore` never gives `dueLei` below `minimumLei`, the equivalent thousands
    times the floor it is given. The theorem takes the floor as an argument: it does not prove that the floor is the
    one in force, nor that the floor is positive. `evalCigaretteExcise` reads it from `cigaretteMinimumExcise` and
    writes the same `max` itself. -/
theorem cigarette_floor_lower_bound (d : Day) (floor : Rat) (packs rolls len : Nat) (k1 pa : Rat) :
    (cigaretteExciseCore d floor packs rolls len k1 pa).minimumLei ≤
      (cigaretteExciseCore d floor packs rolls len k1 pa).dueLei := by
  unfold cigaretteExciseCore RatUtil.maxRat
  dsimp only
  split
  · exact Rat.le_refl
  · grind

/-- **U2 (`Art. 343(2),(4),(6)`)**: for every date, floor, lot and specific rate, raising the declared retail price
    `pa1 ≤ pa2` never lowers `dueLei` of the core formula `cigaretteExciseCore`. Like U1, it is a property of the
    formula for a floor it is given, not of the floor in force: the minimum total tax of `Art. 343(6)`, from
    1 April 2027, falls when the declared price rises. -/
theorem cigarette_monotone_in_rsp (d : Day) (floor : Rat) (packs rolls len : Nat) (k1 pa1 pa2 : Rat)
    (h : pa1 ≤ pa2) :
    (cigaretteExciseCore d floor packs rolls len k1 pa1).dueLei ≤
      (cigaretteExciseCore d floor packs rolls len k1 pa2).dueLei := by
  have hAdValPos : (0 : Rat) ≤ cigaretteAdValoremRate d := by
    unfold cigaretteAdValoremRate
    split
    · decide +kernel
    · split
      · decide +kernel
      · split <;> decide +kernel
  have hPacksPos : (0 : Rat) ≤ (packs : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hDiff : 0 ≤ pa2 - pa1 := by grind
  have hProd1 : 0 ≤ (packs : Rat) * (pa2 - pa1) := Rat.mul_nonneg hPacksPos hDiff
  have hProd2 : 0 ≤ (packs : Rat) * (pa2 - pa1) * cigaretteAdValoremRate d := Rat.mul_nonneg hProd1 hAdValPos
  have hAdLe : (packs : Rat) * pa1 * cigaretteAdValoremRate d ≤
               (packs : Rat) * pa2 * cigaretteAdValoremRate d := by grind
  unfold cigaretteExciseCore RatUtil.maxRat
  dsimp only
  split <;> split <;> grind

/-- **U3 (`Art. 439(2)(d)–(e)` & Annex 2)**: in every column of the stored Annex 2 the level above 8 g/100 ml
    is exactly `1.5×` the positive level of 5–8 g/100 ml, from the same first day, and on four sample days
    (1 August 2025, 31 March and 1 April 2026, 1 June 2027) a drink under 5 g/100 ml owes nothing while the two
    brackets read their own levels. -/
theorem sugar_drink_1_5x_ratio_and_monotonicity :
    sugarDrinkExcise5To8Grams.steps.length = sugarDrinkExciseOver8Grams.steps.length ∧
    (sugarDrinkExcise5To8Grams.steps.zip sugarDrinkExciseOver8Grams.steps).all
      (fun (lo, hi) => lo.first == hi.first && decide (0 < lo.value) && 2 * hi.value == 3 * lo.value) = true ∧
    [ymd 2025 8 1, ymd 2026 3 31, ymd 2026 4 1, ymd 2027 6 1].all (fun d =>
      nonHarmonizedUnitRate d (.sugarBeverage (some true) 4 false) == .value 0 &&
      nonHarmonizedUnitRate d (.sugarBeverage (some true) 6 false) == exciseLevelOn sugarDrinkExcise5To8Grams d &&
      nonHarmonizedUnitRate d (.sugarBeverage (some true) 9 false) == exciseLevelOn sugarDrinkExciseOver8Grams d) = true := by
  decide +kernel

/-- **U4 (`Art. 439(4)`)**: Universal sugar-drink zero-excise guarantees:
    ANY beverage with no added sugar (`some false`) OR `< 5 g/100 ml` OR restaurant/catering service
    ALWAYS yields `0` non-harmonized excise on every covered day (for nonnegative `qty` and `sugar`, `stamp = 0`)! -/
theorem sugar_drink_exempt_cases_zero (d : Core.Date) (hd : annexCoveredFrom ≤ d.serial)
    (op : NonHarmonizedOperation)
    (hasAdded : Option Bool) (sugar qty : Rat) (isRest : Bool)
    (hs : 0 ≤ sugar) (hq : 0 ≤ qty)
    (hex : isRest = true ∨ sugar < 5 ∨ hasAdded = some false)
    (hnotWh : ∀ r, op ≠ .romanianWarehouseArt448_1 r) :
    evalNonHarmonizedExciseLei d op (.sugarBeverage hasAdded sugar isRest) qty 0 = .value 0 := by
  have hbr : evalSugarDrinkBracket hasAdded sugar isRest = .value .exempt := by
    unfold evalSugarDrinkBracket
    have hsn : ¬ (sugar < 0) := Rat.not_lt.mpr hs
    simp only [hsn, ↓reduceIte]
    rcases hex with rfl | hlt | rfl
    · simp
    · simp [hlt]
    · simp
  have hqn : ¬ (qty < 0) := Rat.not_lt.mpr hq
  have hdn : ¬ (d.serial < annexCoveredFrom) := Int.not_lt.mpr hd
  have h0n : ¬ ((0 : Rat) < 0) := by decide +kernel
  have hcond : (decide (qty < 0) || decide ((0 : Rat) < 0)) = false := by
    simp [hqn, h0n]
  unfold evalNonHarmonizedExciseLei
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  cases op with
  | romanianWarehouseArt448_1 r => exact absurd rfl (hnotWh r)
  | directExportOutsideEU | intraEUDeliveryToOtherMS
  | returnToSupplierOrMarketWithdraw | producedButUnsold => rfl
  | icaInRO | importReleaseFreeCirculation | domesticProductionSaleInRO =>
      simp only [nonHarmonizedUnitRate, hdn, hbr, Core.Verdict.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Rat.mul_zero]

/-- **U5 (`Arts. 355–358`, Annex 1)**: commercial `<` non-commercial for heating gas and half of it for coal and
    electricity, on the Annex 1 base rates of three days (1 August 2025, 1 January 2026, 1 June 2027) and on the
    effective rates of five days of 2026 and 2027 indexed by `exciseCpiFactor` (equal to `insCpiEvidence = 1.6202`;
    remediates **F1**). -/
theorem energy_commercial_le_noncommercial :
    [annexCoveredFrom, ymd 2026 1 1, ymd 2027 6 1].all (fun day =>
      match annex1BaseEnergyRate day .naturalGasHeatingCommercialPerGJ,
            annex1BaseEnergyRate day .naturalGasHeatingNonCommercialPerGJ,
            annex1BaseEnergyRate day .coalCokeCommercialPerGJ, annex1BaseEnergyRate day .coalCokeNonCommercialPerGJ,
            annex1BaseEnergyRate day .electricityCommercialPerMWh,
            annex1BaseEnergyRate day .electricityNonCommercialPerMWh with
      | .value gc, .value gn, .value cc, .value cn, .value ec, .value en =>
          decide (gc < gn) && 2 * cc == cn && 2 * ec == en
      | _, _, _, _, _, _ => false) = true ∧
    [(⟨2026, 1, 1⟩ : Core.Date), ⟨2026, 7, 1⟩, ⟨2026, 12, 31⟩, ⟨2027, 1, 1⟩, ⟨2027, 12, 31⟩].all (fun d =>
      energyEffectiveUnitRate d .naturalGasHeatingCommercialPerGJ (some insCpiEvidence) == .value ((131 : Rat) / 100) &&
      energyEffectiveUnitRate d .naturalGasHeatingNonCommercialPerGJ (some insCpiEvidence) == .value ((246 : Rat) / 100) &&
      energyEffectiveUnitRate d .coalCokeCommercialPerGJ (some insCpiEvidence) == .value ((115 : Rat) / 100) &&
      energyEffectiveUnitRate d .coalCokeNonCommercialPerGJ (some insCpiEvidence) == .value ((230 : Rat) / 100) &&
      energyEffectiveUnitRate d .electricityCommercialPerMWh (some insCpiEvidence) == .value ((384 : Rat) / 100) &&
      energyEffectiveUnitRate d .electricityNonCommercialPerMWh (some insCpiEvidence) == .value ((768 : Rat) / 100)) = true := by
  decide +kernel

/-- **U6 (`Art. 342(1^1)`, `Art. 353(2)`)**: in every column of the stored Annex 1 the small brewery and small
    distillery levels start on the same day as the standard level and are strictly lower, and the reduced level
    of sparkling wine is half the standard one on every day. -/
theorem alcohol_small_producer_strict_benefit :
    smallBreweryBeerExcise.steps.length = beerExcise.steps.length ∧
    (smallBreweryBeerExcise.steps.zip beerExcise.steps).all
      (fun (r, s) => r.first == s.first && decide (r.value < s.value)) = true ∧
    smallDistilleryAlcoholExcise.steps.length = ethylAlcoholExcise.steps.length ∧
    (smallDistilleryAlcoholExcise.steps.zip ethylAlcoholExcise.steps).all
      (fun (r, s) => r.first == s.first && decide (r.value < s.value)) = true ∧
    ∀ day, smallProducerReducedUnitRate day .sparklingWine =
      Verdict.map (· / 2) (standardAlcoholUnitRate day .sparklingWine) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ => rfl⟩

/-- The stored CPI factor for 2026 is the pinned INS series ratio `insCpiEvidence`, 2027 keeps it
    (`OUG 54/2026 Art. 10(2)`), and the factor of 2028 is not published. -/
theorem exciseCpiFactor_is_ins2026 :
    exciseCpiFactor.on (ymd 2026 1 1) = .inForce exciseCpiFactor.earliest.value exciseCpiFactor.earliest.source ∧
    exciseCpiFactor.earliest.value.toRat = insCpiEvidence.factor ∧
    [ymd 2027 1 1, ymd 2027 12 31].all (fun day =>
      (exciseCpiFactor.eval day).map Rate.toRat == .value insCpiEvidence.factor) = true ∧
    exciseCpiFactor.on (ymd 2028 1 1) = .pendingAct (ymd 2028 1 1) ∧
    exciseCpiFactor.on (ymd 2025 12 31) = .beforeCoverage (ymd 2026 1 1) := by
  decide +kernel

/-- **U7 (`Art. 340(9)` & `Art. 443(1)`)**: Universal export & intra-EU short-circuiting for ALL harmonized
    and non-harmonized products on every day the stored Title VIII text covers, including the days before the
    stored annexes. -/
theorem export_and_eu_exemptions_universal
    (d : Core.Date) (hd : exciseTextCoveredFrom ≤ d.serial) (alc : AlcoholProduct) (en : EnergyProduct) (nh : NonHarmonizedProduct)
    (qty : Rat) (hq : 0 ≤ qty) (sp : Option SmallProducerProfile) (ex397 : AlcoholExemptionArt397)
    (hh : HouseholdAllowanceClaim) (m15 : Bool) (ex394 : EnergyExceptionArt394) (ex399 : EnergyExemptionArt399)
    (cpi : Option CpiEvidence) (mkt : DieselMarket) (lot : CigaretteLot) :
    evalAlcoholExciseLei d .suspendedExportOutsideEU alc qty sp ex397 hh = .value 0 ∧
    evalAlcoholExciseLei d .suspendedMoveToEURegisteredConsignee alc qty sp ex397 hh = .value 0 ∧
    evalCigaretteExcise d .suspendedExportOutsideEU lot = .value ⟨0, 0, 0, 0⟩ ∧
    evalEnergyExciseLei d .suspendedExportOutsideEU en qty m15 ex394 ex399 cpi mkt = .value 0 ∧
    evalEnergyExciseLei d .vesselAircraftFuelNonEU en qty m15 ex394 ex399 cpi mkt = .value 0 ∧
    evalNonHarmonizedExciseLei d .directExportOutsideEU nh qty 0 = .value 0 ∧
    evalNonHarmonizedExciseLei d .intraEUDeliveryToOtherMS nh qty 0 = .value 0 ∧
    evalNonHarmonizedExciseLei d .returnToSupplierOrMarketWithdraw nh qty 0 = .value 0 := by
  have hqn : ¬ (qty < 0) := Rat.not_lt.mpr hq
  have hdn : ¬ (d.serial < exciseTextCoveredFrom) := Int.not_lt.mpr hd
  have hpnn : ¬ (((lot.physicalPacks : Rat)) < 0) :=
    Rat.not_lt.mpr (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalAlcoholExciseLei, isSmallWineProducerWarehouseSale, evalTaxableReleasedQty, Core.Verdict.bind, hqn, hdn]
  · simp [evalAlcoholExciseLei, isSmallWineProducerWarehouseSale, evalTaxableReleasedQty, Core.Verdict.bind, hqn, hdn]
  · simp [evalCigaretteExcise, evalTaxableReleasedQty, Core.Verdict.bind, hpnn, hdn]
  · simp [evalEnergyExciseLei, evalTaxableReleasedQty, Core.Verdict.bind, hqn, hdn]
  · simp [evalEnergyExciseLei, evalTaxableReleasedQty, Core.Verdict.bind, hqn, hdn]
  · simp [evalNonHarmonizedExciseLei, hqn]
  · simp [evalNonHarmonizedExciseLei, hqn]
  · simp [evalNonHarmonizedExciseLei, hqn]

/-- **U8 (`Art. 400(5)`)**: Universal cumulative refund safety invariant: approved refund plus prior refunds
    can NEVER exceed total excise actually paid in Romania! -/
theorem art400_5_cumulative_refund_never_exceeds_paid
    (g : ReliefGround) (req prev paid out : Rat)
    (hr : 0 ≤ req) (hp : 0 ≤ prev) (hprev : prev ≤ paid) (ho : 0 ≤ out) :
    evalReliefCeilingLei ⟨g, some true, some true, req, prev, paid, out⟩ .refund =
      .value (RatUtil.minRat req (paid - prev)) ∧
    RatUtil.minRat req (paid - prev) + prev ≤ paid := by
  have hcond : (decide (req < 0) || decide (prev < 0) || decide (paid < prev) || decide (out < 0)) = false := by
    simp [Rat.not_lt.mpr hr, Rat.not_lt.mpr hp, Rat.not_lt.mpr hprev, Rat.not_lt.mpr ho]
  constructor
  · unfold evalReliefCeilingLei
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold RatUtil.minRat
    split <;> grind

/-- **U9 (`HG 1/2016 pct. 8(39^1)`)**: Universal guarantee floor preservation & `Art. 401` movement gate. -/
theorem guarantee_floor_and_art401_movement_gate
    (cat : ProductionGuaranteeCategory) (annualExcise : Rat) (cleanMonths : Nat)
    (orig : SuspensiveOrigin) (codes : Bool) :
    minProductionGuaranteeLei cat ≤ evalStandardProductionGuaranteeLei cat annualExcise cleanMonths ∧
    isPermittedSuspensiveMovement orig .unregisteredRetailShop codes = false := by
  constructor
  · unfold evalStandardProductionGuaranteeLei RatUtil.maxRat
    dsimp only
    split
    · exact Rat.le_refl
    · grind
  · cases codes <;> rfl

/-!
## 10. Regression Proofs for ALL 16 Separating Divergences (`D1`–`D16`)
-/

private def gMar04 : Core.Date := ⟨2026, 3, 4⟩
private def gMar30 : Core.Date := ⟨2026, 3, 30⟩
private def gMar31 : Core.Date := ⟨2026, 3, 31⟩
private def gApr01 : Core.Date := ⟨2026, 4, 1⟩
private def gApr07 : Core.Date := ⟨2026, 4, 7⟩
private def gMay01 : Core.Date := ⟨2026, 5, 1⟩
private def gJul01 : Core.Date := ⟨2026, 7, 1⟩
private def gSep01 : Core.Date := ⟨2026, 9, 1⟩
private def gOct24 : Core.Date := ⟨2026, 10, 24⟩
private def gOct25 : Core.Date := ⟨2026, 10, 25⟩
private def gNov10 : Core.Date := ⟨2026, 11, 10⟩
private def gDec31 : Core.Date := ⟨2026, 12, 31⟩

/-- **REG-D1**: Annex 1 energy rows 13–18 are CPI-indexed (`× 1.6202`, `Art. 342(1),(4)`), while
    rows 10–12 (petrol & diesel) remain frozen per `Legea 141/2025 Art. V(1)`! -/
theorem check_D1_energy_cpi_indexation_rows_13_18_and_frozen_10_12 :
    insCpiEvidence.factor = (16202 : Rat) / 10000 ∧
    evalEnergyExciseLei gApr01 .electricitySupplyToFinalConsumer .electricityCommercialPerMWh 1 true = .value ((384 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .electricitySupplyToFinalConsumer .electricityNonCommercialPerMWh 1 true = .value ((768 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .naturalGasSupplyToFinalConsumer .naturalGasHeatingCommercialPerGJ 1 true = .value ((131 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .naturalGasSupplyToFinalConsumer .naturalGasHeatingNonCommercialPerGJ 1 true = .value ((246 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .exitFromSuspension .lpgMotorFuelPerTonne 1 true = .value ((98460 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .exitFromSuspension .heavyFuelOilCommercialPerTonne 1 true = .value ((11515 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .exitFromSuspension .unleadedPetrolPer1000L 1 true .none .none none = .value ((305980 : Rat) / 100) := by
  decide +kernel

/-- **REG-D2 & REG-D3**: Long cigarettes (`81 mm`, `eqv = 2`) do NOT double-count ad valorem (`HG 1/2016 pct. 5(1)(d)`),
    and the published specific excise (`576.360` / `584.025`) applies automatically, while from 1 April 2027 the
    unpublished order is a pending act. -/
theorem check_D2_D3_long_cigarette_no_adval_double_count_and_omf377_defaults :
    let d2027 : Core.Date := ⟨2027, 5, 1⟩
    evalCigaretteExcise gApr01 .exitFromSuspension ⟨50, 20, some 81, some 30, none, false, false, false, none⟩ =
      .value ⟨(116805 : Rat) / 100, 150, (143794 : Rat) / 100, (143794 : Rat) / 100⟩ ∧
    evalCigaretteExcise gMar31 .exitFromSuspension ⟨50, 20, some 80, some 10, none, false, false, false, none⟩ =
      .value ⟨(57636 : Rat) / 100, 50, (70347 : Rat) / 100, (70347 : Rat) / 100⟩ ∧
    evalCigaretteExcise gApr01 .exitFromSuspension ⟨50, 20, some 80, some 30, none, false, false, false, none⟩ =
      .value ⟨(584025 : Rat) / 1000, 150, (71897 : Rat) / 100, (734025 : Rat) / 1000⟩ ∧
    evalCigaretteExcise d2027 .exitFromSuspension ⟨50, 20, some 80, some 30, none, false, false, false, none⟩ =
      .blocked (.pendingAct "cigaretteSpecificExcise" (ymd 2027 4 1)) := by
  decide +kernel

/-- **REG-D4**: `OUG 24/2026` diesel reduction applies strictly `2026-04-07 .. 2026-06-30` on `.domesticStandard`
    (never leaking to `heavyFuelOilUsedAsMotorFuelPerTonne`), reverts on `2026-07-01`, defaults to the
    official MF published `Legea 162/2026` segments (`2026-08-16 .. 2026-12-15`), and blocks for
    later unarchived segments (`2026-12-16 .. 2027-02-01`) when no MF publication is supplied! -/
theorem check_D4_diesel_crisis_window_no_heavy_oil_leak_and_law162 :
    let gDec16 : Core.Date := ⟨2026, 12, 16⟩
    let quote : DieselPlattsPublication :=
      ⟨⟨gSep01.serial, some (ymd 2026 9 16)⟩, .tonne, 25, (82969 : Rat) / 100⟩
    evalEnergyExciseLei gApr07 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard none) =
      .value ((250429 : Rat) / 100) ∧
    evalEnergyExciseLei gApr07 .exitFromSuspension .heavyFuelOilUsedAsMotorFuelPerTonne 1 true .none .none none (.domesticStandard none) =
      .value ((331874 : Rat) / 100) ∧
    evalEnergyExciseLei gJul01 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard none) =
      .value ((280429 : Rat) / 100) ∧
    evalEnergyExciseLei gSep01 .exitFromSuspension .dieselPerTonne 1 true .none .none none (.domesticStandard none) =
      .value ((248905 : Rat) / 100) ∧
    evalEnergyExciseLei gSep01 .exitFromSuspension .dieselPerTonne 1 true .none .none none (.domesticStandard (some quote)) =
      .value ((248905 : Rat) / 100) ∧
    evalEnergyExciseLei gDec16 .exitFromSuspension .dieselPerTonne 1 true .none .none none (.domesticStandard none) =
      .blocked (.missing [
        FactKey.inputFact "market_domestic_standard_platts_pub_window_first_date" [],
        FactKey.inputFact "market_domestic_standard_platts_pub_unit" [],
        FactKey.inputFact "market_domestic_standard_platts_pub_reduction_pct" [],
        FactKey.inputFact "market_domestic_standard_platts_pub_published_reduction_lei" []]) := by
  decide +kernel

/-- **REG-D5 & REG-D6**: Small producer startup `<` boundary (`200,000` denied vs `199,999` allowed),
    cooperating aggregation (`150k + 50k` allowed vs `150k + 50,001` denied), next-month excess cutoff,
    distillery `Art. 353(2)` contract-household exclusion (`12 - 2 = 10 hl` allowed), AND `Art. 351(1^2)` `< 8.5%` ABV! -/
theorem check_D5_D6_small_producer_boundaries_and_fermented_8_5_abv :
    let mkSP (h : SmallProductionHistory) : SmallProducerProfile :=
      ⟨true, true, true, true, false, some false, some true, h⟩
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some (mkSP (.newDeclaration 200000))) =
      .value ((5830 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some (mkSP (.newDeclaration 199999))) =
      .value ((3210 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some (mkSP (.measured 150000 50000 0))) =
      .value ((3210 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some (mkSP (.measured 150000 50001 0))) =
      .value ((5830 : Rat) / 100) ∧
    evalAlcoholExciseLei gMar31 .exitFromSuspension (.beer 10) 1 (some (mkSP (.firstExcessInMonth 2026 3))) =
      .value ((3210 : Rat) / 100) ∧
    evalAlcoholExciseLei gApr01 .exitFromSuspension (.beer 10) 1 (some (mkSP (.firstExcessInMonth 2026 3))) =
      .value ((5830 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.ethylAlcohol 50) 2 (some (mkSP (.measured 12 0 2))) =
      .value ((292423 : Rat) / 100) ∧
    evalAlcoholExciseLei gApr01 .exitFromSuspension (.fermented ((849 : Rat) / 100) false true) 1 = .value 11 ∧
    evalAlcoholExciseLei gApr01 .exitFromSuspension (.fermented ((85 : Rat) / 10) false true) 1 = .value ((70183 : Rat) / 100) := by
  decide +kernel

/-- **REG-D7, REG-D8, REG-D9, REG-D10**: CPF-integrated Nov 21 deadline (`CPF Art. 155(2)`), holiday rollover
    (`2026-04-27`), 5 clear days (`2026-03-04 → 2026-03-10`, `CPC Art. 181(1)(2)`), utility invoice-month anchor
    (`Art. 345(2)(a)`), `OUG 13/2026` renewal cohort switch (`2026-03-31`), & zero-duty household LPG allowed! -/
theorem check_D7_D8_D9_D10_cpf_deadlines_and_advance_payment :
    let renewedSite := DispatchSite.fiscalWarehouse (ymd 2021 3 15) (ymd 2026 3 15)
    evalHarmonizedPaymentDeadline gNov10 .exitFromSuspension .beer .other = .value (.byDay (ymd 2026 12 21)) ∧
    evalHarmonizedPaymentDeadline gMar31 .exitFromSuspension .beer .other = .value (.byDay (ymd 2026 4 27)) ∧
    evalHarmonizedPaymentDeadline gMar04 .misuseOfExemptProduct .beer .other = .value (.byDay (ymd 2026 3 10)) ∧
    evalHarmonizedPaymentDeadline gDec31 .naturalGasSupplyToFinalConsumer .otherEnergyOrElectricity .other
      (some ⟨2027, 1, by decide⟩) = .value (.byDay (ymd 2027 2 25)) ∧
    evalHarmonizedPaymentDeadline gDec31 .naturalGasSupplyToFinalConsumer .otherEnergyOrElectricity .other none =
      .blocked (.disputed 3452) ∧
    requiresAdvancePaymentBeforeDelivery gMar30 .manufacturedTobacco renewedSite = .value true ∧
    requiresAdvancePaymentBeforeDelivery gMar31 .manufacturedTobacco renewedSite = .value false ∧
    evalArt345MayDispatch gApr01 .householdLpgCylinderZeroRated .registeredConsignee 0 none = .value true := by
  decide +kernel

/-- **REG-D11**: High-risk warehouse `2026-03-31` effective date (`Art. 348(1^4)`, `OUG 89/2025`),
    `Art. 367(2)` reserve-warehouse exemption, AND computed `HG 1/2016 pct. 8` standard schedule! -/
theorem check_D11_high_risk_warehouse_mar31_reserve_and_standard_schedule :
    evalOperatorGuaranteeLei gMar30 .fiscalWarehouse (some true) false (some 80) (some 100) (some 0) = .value 80 ∧
    evalOperatorGuaranteeLei gMar31 .fiscalWarehouse (some true) false (some 80) (some 100) (some 0) = .value 120 ∧
    evalOperatorGuaranteeLei gApr01 .fiscalWarehouse (some false) true none none none = .value 0 ∧
    isGuaranteeAutoExtendsOverArrears gMar30 .fiscalWarehouse true 6 = false ∧
    isGuaranteeAutoExtendsOverArrears gMar31 .fiscalWarehouse true 6 = true ∧
    evalStandardProductionGuaranteeLei .beerStandard 1000000 36 = 473801 := by
  decide +kernel

/-- **REG-D12 & REG-D13**: Misuse of exempt product (`Art. 340(4)`) NEVER gets relief; `Art. 399(1)(e)` applies
    only to gas/coal (NOT petrol); `Art. 399(1)(n)` (`< 250 kW`) & Annex 1 fn `**` kerosene are `0`;
    and `Art. 342(1^10)` 200 L traditional allowance properly taxes 0 on 100 L (fixing SpecA line-707 typo)! -/
theorem check_D12_D13_misuse_override_product_scoping_and_household_200L :
    evalAlcoholExciseLei gApr01 .misuseOfExemptProduct .stillWine 10 none .completelyDenatured .commercial = .value 110 ∧
    evalEnergyExciseLei gApr01 .exitFromSuspension .unleadedPetrolPer1000L 1 true .none .householdOrCharityGasCoalSolid =
      .value ((305980 : Rat) / 100) ∧
    evalEnergyExciseLei gApr01 .exitFromSuspension .naturalGasHeatingNonCommercialPerGJ 10 true .none .householdOrCharityGasCoalSolid =
      .value 0 ∧
    evalEnergyExciseLei gApr01 .exitFromSuspension .keroseneNaturalPersonFuel 5 true = .value 0 ∧
    evalEnergyExciseLei gApr01 .electricitySupplyToFinalConsumer .electricityNonCommercialPerMWh 10 true .none (.smallOrOffGridElectricity 249) =
      .value 0 ∧
    evalAlcoholExciseLei gOct24 .productionOutsideSuspension .stillWine 2 none .none (.registeredTraditional200L (some true) 0) = .value 22 ∧
    evalAlcoholExciseLei gOct25 .productionOutsideSuspension .stillWine 2 none .none (.registeredTraditional200L (some true) 0) = .value 0 ∧
    evalAlcoholExciseLei gOct25 .productionOutsideSuspension (.beer 12) 1 none .none (.registeredTraditional200L (some true) 0) = .value 0 := by
  decide +kernel

/-- **REG-D14, REG-D15, REG-D16**: Strict `Art. 442(5)` stamp validation + `HG 39/2026` mixed refills +
    `Art. 448^3` traveler limits; `Art. 400(5)-(7)` cumulative refund & remission-only-for-(2)&(4);
    and 3-state `Art. 340(11^1)` partial natural loss! -/
theorem check_D14_D15_D16_stamps_refills_remission_and_partial_loss :
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .tobaccoSubstituteInhalation 1 10 =
      .blocked (.conflict 4425 439) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .heatedTobaccoCn2404_11_00 1 2000 =
      .blocked (.disputed 4425) ∧
    evalMixedVapingRefillLei gApr01 .domesticProductionSaleInRO 10 1 1 3 = .value ((240666 : Rat) / 100) ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 250 800) = true ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 250 900) = false ∧
    evalReliefCeilingLei ⟨.exportedOrDeliveredEUArt400_3, some true, some true, 100, 30, 100, 50⟩ .refund = .value 70 ∧
    evalReliefCeilingLei ⟨.exportedOrDeliveredEUArt400_3, some true, some true, 100, 30, 100, 50⟩ .remission = .value 0 ∧
    evalReliefCeilingLei ⟨.returnedToWarehouseArt400_4, some true, some true, 100, 0, 0, 50⟩ .remission = .value 50 ∧
    evalTaxableReleasedQty (.partialNaturalLoss 3 5 .noSuspicion) 3 = .value 0 ∧
    evalTaxableReleasedQty (.partialNaturalLoss 3 5 .suspectedPendingFinding) 3 = .blocked (.disputed 34011) ∧
    evalTaxableReleasedQty (.partialNaturalLoss 3 5 .establishedFraudOrIrregularity) 3 = .value 3 := by
  decide +kernel

/-!
## 11. Audit Remediation Kernel Regression Proofs (`F1, F3, F4, F6, F7, F8, F9, F11`)
-/

private def testDateBeforeCoverage : Core.Date := ⟨2024, 6, 1⟩
private def testDateFirstYearMar01 : Core.Date := ⟨2025, 3, 1⟩
private def testDateFirstYearMay01 : Core.Date := ⟨2025, 5, 1⟩
private def testDatePreLaw141End : Core.Date := ⟨2025, 7, 31⟩
private def testDateLaw141Start : Core.Date := ⟨2025, 8, 1⟩
private def testDateFirstYearSep01 : Core.Date := ⟨2025, 9, 1⟩
private def testDateFirstYearDec14 : Core.Date := ⟨2025, 12, 14⟩
private def testDateFirstYearDec19 : Core.Date := ⟨2025, 12, 19⟩
private def testDateSecondYearFeb01 : Core.Date := ⟨2026, 2, 1⟩
private def testDateSecondYearApr06 : Core.Date := ⟨2026, 4, 6⟩
private def testDateSecondYearMay04 : Core.Date := ⟨2026, 5, 4⟩
private def testDateSecondYearMay08 : Core.Date := ⟨2026, 5, 8⟩
private def testDateSecondYearDec19 : Core.Date := ⟨2026, 12, 19⟩
private def testDateProjectedFeb01 : Core.Date := ⟨2027, 2, 1⟩

/-- **REG-F1**: Date-gated CPI indexation & Annex 1 level of rows 10–12 (`Art. 342(1), (1^12)`,
    `Legea 141/2025 Art. V(1)`, `OUG 54/2026 Art. 10(2)`):
    - `2025-03-01` diesel (before the stored annex) is before coverage
    - `2025-09-01` diesel uses the directly enacted `Legea 141/2025` Aug 1 rate (`2,549.35`)
    - `2026-02-01` diesel uses the frozen 2026 rate (`2,804.29`)
    - diesel keeps the Annex 1 level in 2027 and 2028 without any factor (`Art. 342(1^12)`); on `2027-02-01`, the
      last day of the reduction of `HG 937/2026`, the market is needed
    - Rows 13–18 (electricity) are before coverage in `2024`, need the INS series that is not stored in `2025`
      (computing `4.74` from a given factor of `2`), compute `3.84` in `2026` and, by the same September 2025
      factor, in `2027` (blocking `.conflict` on a factor of September 2026), and wait for the 2028 factor! -/
theorem check_F1_date_gated_cpi_and_fuel_at_annex_level :
    isExemptFromCpiIndexation testDateFirstYearSep01 .dieselPer1000L = false ∧
    isExemptFromCpiIndexation testDateSecondYearFeb01 .dieselPer1000L = true ∧
    isExemptFromCpiIndexation testDateProjectedFeb01 .dieselPer1000L = true ∧
    isExemptFromCpiIndexation testDateProjectedFeb01 .electricityCommercialPerMWh = false ∧
    isExemptFromCpiIndexation testDateSecondYearFeb01 .electricityCommercialPerMWh = false ∧
    energyEffectiveUnitRate testDateFirstYearMar01 .dieselPer1000L = .blocked (.beforeCoverage annexCoveredFrom) ∧
    energyEffectiveUnitRate testDateFirstYearSep01 .dieselPer1000L = .value ((254935 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .dieselPer1000L = .value ((280429 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateProjectedFeb01 .dieselPer1000L = .blocked blockerMissingDieselMarket ∧
    energyEffectiveUnitRate testDateProjectedFeb01 .dieselPer1000L (market := .otherDiesel) = .value ((280429 : Rat) / 100) ∧
    [(⟨2026, 12, 31⟩ : Core.Date), ⟨2027, 1, 1⟩, ⟨2028, 1, 1⟩].all (fun d =>
      energyEffectiveUnitRate d .unleadedPetrolPer1000L == .value ((305980 : Rat) / 100) &&
      energyEffectiveUnitRate d .leadedPetrolPer1000L == .value ((359898 : Rat) / 100) &&
      energyEffectiveUnitRate d .dieselPerTonne (market := .otherDiesel) == .value ((331874 : Rat) / 100)) = true ∧
    energyEffectiveUnitRate testDateBeforeCoverage .electricityCommercialPerMWh = .blocked (.beforeCoverage annexCoveredFrom) ∧
    energyEffectiveUnitRate testDateFirstYearSep01 .electricityCommercialPerMWh = .blocked blockerMissingCpiSeries ∧
    energyEffectiveUnitRate testDateFirstYearSep01 .electricityCommercialPerMWh (some insCpiEvidence) = .blocked (.conflict 3421 3423) ∧
    energyEffectiveUnitRate testDateFirstYearSep01 .electricityCommercialPerMWh (some ⟨2024, 2⟩) = .value ((474 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .electricityCommercialPerMWh = .value ((384 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateProjectedFeb01 .electricityCommercialPerMWh = .value ((384 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateProjectedFeb01 .electricityCommercialPerMWh (some insCpiEvidence) =
      .value ((384 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateProjectedFeb01 .electricityCommercialPerMWh (some ⟨2026, (17 : Rat) / 10⟩) =
      .blocked (.conflict 3421 3423) ∧
    energyEffectiveUnitRate ⟨2028, 2, 1⟩ .electricityCommercialPerMWh =
      .blocked (.pendingAct "exciseCpiFactor" (ymd 2028 1 1)) ∧
    energyEffectiveUnitRate ⟨2028, 2, 1⟩ .electricityCommercialPerMWh (some ⟨2027, (17 : Rat) / 10⟩) =
      .value ((403 : Rat) / 100) := by
  decide +kernel

/-- **REG-F3**: Omitted diesel `market` during the `OUG 24/2026` crisis window (`2026-04-07 .. 2026-06-30`)
    blocks with `.missing` instead of silently returning `2,804.29`, while explicit `.domesticStandard`
    gets `2,504.29`, explicit `.otherDiesel` gets `2,804.29`, and dates outside the crisis window still
    resolve cleanly! -/
theorem check_F3_diesel_crisis_market_omitted_blocks :
    evalEnergyExciseLei testDateSecondYearMay04 .exitFromSuspension .dieselPer1000L 1 true =
      .blocked (.missing [FactKey.inputFact "market" []]) ∧
    energyEffectiveUnitRate testDateSecondYearMay04 .dieselPer1000L =
      .blocked blockerMissingDieselMarket ∧
    evalEnergyExciseLei testDateSecondYearMay04 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard none) =
      .value ((250429 : Rat) / 100) ∧
    evalEnergyExciseLei testDateSecondYearMay04 .exitFromSuspension .dieselPer1000L 1 true .none .none none .otherDiesel =
      .value ((280429 : Rat) / 100) ∧
    evalEnergyExciseLei testDateSecondYearApr06 .exitFromSuspension .dieselPer1000L 1 true =
      .value ((280429 : Rat) / 100) ∧
    evalEnergyExciseLei gJul01 .exitFromSuspension .dieselPer1000L 1 true =
      .value ((280429 : Rat) / 100) := by
  decide +kernel

/-- **REG-F4**: `Legea 141/2025 Art. VII(1)` puts the `2025` annex column in force strictly on `2025-08-01`;
    earlier dates are before coverage across alcohol, tobacco, and non-harmonized products, and the column of
    1 April 2026 stays in force until the levels of `OUG 54/2026` start on 1 April 2027. Household beer (`Art. 342(1^5)`) and tobacco for scientific tests
    (`Art. 398(1)`) owe `0` on 1 May 2025, from the stored text that needs no annex level, and 31 December 2024
    is before the stored Title VIII text. -/
theorem check_F4_law141_2025_08_01_effective_date :
    evalAlcoholExciseLei testDateFirstYearMay01 .exitFromSuspension (.beer 10) 1 none .none (.homeBrewBeerWineFermented true) =
      .value 0 ∧
    evalOtherTobaccoExciseLei testDateFirstYearMay01 .exitFromSuspension .cigarsAndCigarillos 1 false true = .value 0 ∧
    evalAlcoholExciseLei ⟨2024, 12, 31⟩ .exitFromSuspension (.beer 10) 1 none .none
      (.homeBrewBeerWineFermented true) = .blocked (.beforeCoverage exciseTextCoveredFrom) ∧
    nonHarmonizedUnitRate testDateFirstYearMay01.serial .heatedTobaccoCn2404_11_00 = .blocked (.beforeCoverage annexCoveredFrom) ∧
    nonHarmonizedUnitRate testDatePreLaw141End.serial .heatedTobaccoCn2404_11_00 = .blocked (.beforeCoverage annexCoveredFrom) ∧
    nonHarmonizedUnitRate testDateLaw141Start.serial .heatedTobaccoCn2404_11_00 = .value ((117245 : Rat) / 100) ∧
    nonHarmonizedUnitRate testDateFirstYearMay01.serial (.sugarBeverage (some true) 6 false) = .blocked (.beforeCoverage annexCoveredFrom) ∧
    nonHarmonizedUnitRate testDateLaw141Start.serial (.sugarBeverage (some true) 6 false) = .value 44 ∧
    evalOtherTobaccoExciseLei testDateFirstYearMay01 .exitFromSuspension .cigarsAndCigarillos 1 = .blocked (.beforeCoverage annexCoveredFrom) ∧
    evalOtherTobaccoExciseLei testDateLaw141Start .exitFromSuspension .cigarsAndCigarillos 1 = .value 620 ∧
    evalCigaretteExcise testDateFirstYearMay01 .exitFromSuspension ⟨50, 20, some 80, some 30, some 560, false, false, false, none⟩ =
      .blocked (.beforeCoverage annexCoveredFrom) ∧
    evalAlcoholExciseLei testDateFirstYearMay01 .exitFromSuspension (.beer 10) 1 = .blocked (.beforeCoverage annexCoveredFrom) ∧
    evalAlcoholExciseLei testDateLaw141Start .exitFromSuspension (.beer 10) 1 = .value 53 ∧
    evalAlcoholExciseLei testDateProjectedFeb01 .exitFromSuspension (.beer 10) 1 = .value ((583 : Rat) / 10) ∧
    evalOtherTobaccoExciseLei ⟨2027, 3, 31⟩ .exitFromSuspension .cigarsAndCigarillos 1 = .value 634 ∧
    evalOtherTobaccoExciseLei ⟨2027, 4, 1⟩ .exitFromSuspension .cigarsAndCigarillos 1 = .value 665 ∧
    evalAlcoholExciseLei ⟨2027, 3, 31⟩ .exitFromSuspension .stillWine 1 = .value 11 ∧
    evalAlcoholExciseLei ⟨2027, 4, 1⟩ .exitFromSuspension .stillWine 1 = .value ((1155 : Rat) / 100) ∧
    evalAlcoholExciseLei ⟨2027, 4, 1⟩ .exitFromSuspension (.beer 10) 1 = .value ((583 : Rat) / 10) ∧
    evalAlcoholExciseLei ⟨2027, 3, 31⟩ .exitFromSuspension (.sparklingMead 6) 1 = .value 11 ∧
    evalAlcoholExciseLei ⟨2027, 4, 1⟩ .exitFromSuspension (.sparklingMead 6) 1 = .value ((1155 : Rat) / 100) ∧
    nonHarmonizedUnitRate (ymd 2027 3 31) .heatedTobaccoCn2404_11_00 = .value ((119828 : Rat) / 100) ∧
    nonHarmonizedUnitRate (ymd 2027 4 1) .heatedTobaccoCn2404_11_00 = .value ((148794 : Rat) / 100) := by
  decide +kernel

/-- **REG-F6**: Chewing/nasal tobacco (`Art. 439(2)(g)`, Annex 2 Row 7, `OUG 68/2025` Art. I pct. 20 & Art. V(1)):
    - Blocks pre-`2025-12-15` dates (`2025-12-14`) with `blockerProductNotInEffectBeforeDate`
    - Reads its own Row 7 schedule `chewingAndNasalTobaccoExcise`, equal to the pinned `annex2Row7ChewingPriorBani`
      (`1,172.45 lei/kg`) for `2025-12-15..2026-03-31` and `annex2Row7ChewingCurrentBani` (`1,198.28 lei/kg`) from
      `2026-04-01`, NOT reusing Row 2 heated tobacco!
    - Rejects contradictory caller overrides (`some 0`, `some 500`) with `.conflict 439 442` while
      accepting an explicit matching rate (`some 1198.28`)! -/
theorem check_F6_chewing_nasal_tobacco_pinned_row7 :
    let g2025Dec15 : Core.Date := ⟨2025, 12, 15⟩
    evalNonHarmonizedExciseLei testDateFirstYearDec14 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .blocked blockerProductNotInEffectBeforeDate ∧
    evalNonHarmonizedExciseLei g2025Dec15 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .value ((annex2Row7ChewingPriorBani : Rat) / 100) ∧
    evalNonHarmonizedExciseLei g2025Dec15 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .value ((117245 : Rat) / 100) ∧
    evalNonHarmonizedExciseLei gMar31 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .value ((117245 : Rat) / 100) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .value ((annex2Row7ChewingCurrentBani : Rat) / 100) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .value ((119828 : Rat) / 100) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 0 (some 0) =
      .blocked (.conflict 439 442) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 2 100 (some 500) =
      .blocked (.conflict 439 442) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 2 100 (some ((119828 : Rat) / 100)) =
      .value ((229656 : Rat) / 100) := by
  decide +kernel

/-- **REG-F7**: `Art. 448^3(5)(a)` traveler limit enforces BOTH `grams ≤ 250` AND `sticks ≤ 800`
    (conjunction `&&`, NOT disjunction `||`), so `5,000 g` loose tobacco with `0` sticks returns `false`! -/
theorem check_F7_traveler_heated_tobacco_conjunction :
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 5000 0) = false ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 251 0) = false ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 250 801) = false ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 250 800) = true ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 0 800) = true ∧
    isTravelerPersonalUseExemptArt448_3 false (.heatedTobacco 100 100) = false := by
  decide +kernel

/-- **REG-F8 & REG-F9**:
    - `CPF Art. 155(2)`: `Art. 345(2)(c)` 5-day deadline falling on Dec 25 pulls back to Dec 21
      (or previous working day: `2026-12-19 → 2026-12-21`, `2025-12-19 → 2025-12-19`, NOT Dec 28!)
    - `Art. 414^8(1)(c)`: `.commercialHoldingEUReleased` (certified consignee) is due on the next
      working day (`2026-05-04 → 2026-05-05`, Friday `2026-05-08 → 2026-05-11`, NOT 25th of next month!). -/
theorem check_F8_F9_dec25_pullback_and_certified_consignee :
    isDecember25 (ymd 2025 12 25) = true ∧
    isDecember25 (ymd 2026 12 25) = true ∧
    isDecember25 (ymd 2026 12 24) = false ∧
    isDecember25 (ymd 2026 12 26) = false ∧
    evalHarmonizedPaymentDeadline testDateSecondYearDec19 .misuseOfExemptProduct .beer .other =
      .value (.byDay (ymd 2026 12 21)) ∧
    evalHarmonizedPaymentDeadline testDateFirstYearDec19 .misuseOfExemptProduct .beer .other =
      .value (.byDay (ymd 2025 12 19)) ∧
    evalHarmonizedPaymentDeadline testDateSecondYearMay04 .commercialHoldingEUReleased .beer .other =
      .value (.byDay (ymd 2026 5 5)) ∧
    evalHarmonizedPaymentDeadline testDateSecondYearMay08 .commercialHoldingEUReleased .beer .other =
      .value (.byDay (ymd 2026 5 11)) := by
  decide +kernel

/-- **REG-F11**: Sparkling forest-fruit / other sparkling fermented beverages `< 8.5% vol`
    (`.fermented abv true false`) belong to Annex 1 row `3.2` (`83.81 lei/hl`), NOT still cider / row `3.2.1`
    (`11 lei/hl`), while still cider/berry `< 8.5%`, `Art. 351(5)` sparkling apple/pear cider `< 8.5%` and
    `Art. 351(4)` sparkling mead `< 8.5%` receive `11 lei/hl`! "Cider, mead or berry recipe" does not tell these rows
    apart for a sparkling drink under `8.5%`, so the rule asks which one it is. -/
theorem check_F11_sparkling_fermented_row_3_2 :
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.fermented 7 true false) 1 =
      .value ((8381 : Rat) / 100) ∧
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.fermented 7 true true) 1 =
      .blocked (.disputed 3514) ∧
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.sparklingMead 7) 1 = .value 11 ∧
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.sparklingMead ((85 : Rat) / 10)) 1 =
      .value ((8381 : Rat) / 100) ∧
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.fermented 7 false true) 1 =
      .value 11 ∧
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.sparklingApplePearCider 7) 1 =
      .value 11 ∧
    evalAlcoholExciseLei testDateSecondYearMay04 .exitFromSuspension (.sparklingApplePearCider ((85 : Rat) / 10)) 1 =
      .value ((8381 : Rat) / 100) := by
  decide +kernel

/-- **REG-F2 & REG-F5**: Cryptographic Batch B provenance pin theorem grounding `TitleVIII` directly in
    `RoFiscal.Corpus.BatchBProvenance.title8AnnexPins`, `RoFiscal.Corpus.BatchBProvenance.batchBActPins`,
    `ins_cpi_2026_exact_ratio_verified`, all 16 `mf_tabel1_09012026` CPI-indexed energy/electricity rows,
    `omf377SpecificCigaretteMilliLei`, and exact `OUG 19/2026` / `OUG 24/2026` / `2026-07-01..2026-08-15` gap /
    `Legea 162/2026` / `HG 937/2026` diesel boundaries (including the real `16-31 Aug 2026` MF 20% publication)! -/
theorem titleVIII_batchB_provenance_pinned :
    let g2026Jun30 : Core.Date := ⟨2026, 6, 30⟩
    let g2026Aug15 : Core.Date := ⟨2026, 8, 15⟩
    let g2026Aug16 : Core.Date := ⟨2026, 8, 16⟩
    let g2027Feb02 : Core.Date := ⟨2027, 2, 2⟩
    let aug16Pub1000L : DieselPlattsPublication :=
      ⟨⟨g2026Aug16.serial, some (ymd 2026 9 1)⟩, .thousandLitres15C, 20, (56086 : Rat) / 100⟩
    let aug16PubTonne : DieselPlattsPublication :=
      ⟨⟨g2026Aug16.serial, some (ymd 2026 9 1)⟩, .tonne, 20, (66375 : Rat) / 100⟩
    let cpi2027Dummy : CpiEvidence := ⟨2026, 1⟩
    -- 1. Pinned Batch B Title VIII annexes & all 11 primary acts/MF tables present
    title8AnnexPins.length = 2 ∧
    (findTitle8AnnexPin "title8_anexa_1").isSome = true ∧
    (findTitle8AnnexPin "title8_anexa_2").isSome = true ∧
    (["oug_19_2026", "oug_24_2026", "legea_162_2026", "hg_937_2026", "oug_68_2025",
      "omf_377_2026", "mf_tabel1_09012026", "mf_tabel2_09012026", "mf_tabel3_09012026",
      "mf_tabel4_09012026", "mf_regim_accize_2026"].all
      (fun id => (findBatchBActPin id).isSome)) = true ∧
    -- 2. INS 2026 CPI sums & factor pinned identically to Corpus.BatchBProvenance
    insCpiEvidence.factor = (insCpiFactorBps : Rat) / 10000 ∧
    (63602635 + 63863807 + 64046918 + 64633705 + 65203319 + 65381348 +
     65424542 + 65725565 + 66018102 + 67789249 + 69212271 + 69460301 = insCpiCurSum100) ∧
    (40779942 + 40701456 + 40661898 + 40836050 + 40970823 + 41137397 +
     41190566 + 41385065 + 40166039 + 40098150 + 39891806 + 39997343 = insCpiRefSum100) ∧
    -- 3. OMF 377/2026 specific cigarette excise pinned
    enactedSpecificExcisePer1000 gApr01.serial = some ((omf377SpecificCigaretteMilliLei : Rat) / 1000) ∧
    -- 4. All remaining MF Tabel nr. 1 2026 CPI-indexed energy rates (rows 13-18) verified
    energyEffectiveUnitRate testDateSecondYearFeb01 .lpgHeatingPerTonne = .value ((87128 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .naturalGasMotorFuelPerGJ = .value ((1996 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .keroseneMotorPerTonne = .value ((427882 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .keroseneMotorPer1000L = .value ((342305 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .keroseneHeatingPerTonne = .value ((360713 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateSecondYearFeb01 .keroseneHeatingPer1000L = .value ((288569 : Rat) / 100) ∧
    -- 5. Exact OUG 19/24 (..2026-06-30), gap (2026-07-01..2026-08-15), Legea 162/2026 (2026-08-16..),
    --    and HG 937/2026 end (2027-02-01, reverting 2027-02-02) diesel crisis boundaries!
    energyEffectiveUnitRate g2026Jun30 .dieselPer1000L (market := .domesticStandard none) =
      .value ((250429 : Rat) / 100) ∧
    energyEffectiveUnitRate g2026Jun30 .dieselPerTonne (market := .domesticStandard none) =
      .value ((296370 : Rat) / 100) ∧
    energyEffectiveUnitRate gJul01 .dieselPer1000L = .value ((280429 : Rat) / 100) ∧
    energyEffectiveUnitRate g2026Aug15 .dieselPer1000L = .value ((280429 : Rat) / 100) ∧
    energyEffectiveUnitRate g2026Aug16 .dieselPer1000L = .blocked blockerMissingDieselMarket ∧
    energyEffectiveUnitRate g2026Aug16 .dieselPer1000L (market := .domesticStandard (some aug16Pub1000L)) =
      .value ((224343 : Rat) / 100) ∧
    energyEffectiveUnitRate g2026Aug16 .dieselPerTonne (market := .domesticStandard (some aug16PubTonne)) =
      .value ((265499 : Rat) / 100) ∧
    energyEffectiveUnitRate testDateProjectedFeb01 .dieselPer1000L (some cpi2027Dummy) .unknown =
      .blocked blockerMissingDieselMarket ∧
    energyEffectiveUnitRate g2027Feb02 .dieselPer1000L (some cpi2027Dummy) .unknown =
      .value ((280429 : Rat) / 100) := by
  decide +kernel

/-- Direct kernel linkage to `RoFiscal.Corpus.BatchBProvenance.ins_cpi_2026_exact_ratio_verified`,
    `title8_annex_pins_wellformed`, and `title8_crisis_timeline_ordered`. -/
theorem titleVIII_links_provenance_kernel_invariants :
    insCpiEvidence.factor = (insCpiFactorBps : Rat) / 10000 ∧
    (insCpiCurSum100 * 10000 * 2 + insCpiRefSum100) / (2 * insCpiRefSum100) = insCpiFactorBps ∧
    title8AnnexPins.length = 2 ∧
    oug24DieselStartDay < oug24DieselEndDay ∧
    oug24DieselEndDay < law162FirstSegmentDay ∧
    law162FirstSegmentDay < hg937ExtendedEndDay := by
  exact ⟨by decide +kernel,
         ins_cpi_2026_exact_ratio_verified.2.2.1,
         title8_annex_pins_wellformed.1,
         title8_crisis_timeline_ordered.1,
         title8_crisis_timeline_ordered.2.1,
         title8_crisis_timeline_ordered.2.2.1⟩

/-- **REG-F10**: No fact-asserting defaults in `TitleVIII` + `Art. 342(14)` vs `(17)-(18)` domestic vs other-MS separation:
    - Omitting `CigaretteLot.rollLengthMmExclFilter` (default `none` / `mkStrict`) blocks `.disputed 3547`
    - For a small producer from **another EU Member State** (`Art. 342(17)-(18)`), omitting `euCertOrDocsSatisfied`
      blocks `.disputed 34217` (never silently assumed `true`!)
    - For a **domestic Romanian** small brewery (`Art. 342(14)`), ordinary domestic release qualifies cleanly
      without failing on the foreign-MS certificate field!
    - Omitting `evalOperatorGuaranteeLei`'s `evaluatedPrejudiceOpt` (default `none`) for a high-risk operator
      blocks `.disputed 34814` (while non-high-risk still computes cleanly)! -/
theorem check_F10_no_fact_asserting_defaults :
    let lotDefault : CigaretteLot :=
      { physicalPacks := 50, rollsPerPack := 20, declaredRetailPricePerPack := some 30,
        isConfiscatedUnknownRsp := false, isNonTobaccoMedical := false, isScientificQualityTest := false }
    let lotStrict : CigaretteLot := CigaretteLot.mkStrict 50 20 false false false none (some 30)
    let lotOrdinaryApr : CigaretteLot := CigaretteLot.mkStrict 50 20 false false false (some 80) (some 50)
    let lotSciTestApr : CigaretteLot := CigaretteLot.mkStrict 50 20 false false true (some 80) (some 50)
    let spEuDefault : SmallProducerProfile :=
      { independent := true, separatePremises := true, noProductLicence := true,
        soleAlcoholCategory := true, priorYearOverLimit := false,
        fromAnotherEUMemberState := some true,
        history := .measured 10000 0 0 }
    let spEuStrict : SmallProducerProfile :=
      SmallProducerProfile.mkStrict true true true true false (.measured 10000 0 0) (some true) none
    let spUnknownOrigin : SmallProducerProfile :=
      SmallProducerProfile.mkStrict true true true true false (.measured 10000 0 0)
    let spRoDomestic : SmallProducerProfile :=
      { independent := true, separatePremises := true, noProductLicence := true,
        soleAlcoholCategory := true, priorYearOverLimit := false,
        fromAnotherEUMemberState := some false,
        history := .measured 10000 0 0 }
    evalCigaretteExcise gApr01 .exitFromSuspension lotDefault =
      .blocked (.missing [FactKey.inputFact "lot_roll_length_mm_excl_filter" []]) ∧
    evalCigaretteExcise gApr01 .exitFromSuspension lotStrict =
      .blocked (.missing [FactKey.inputFact "lot_roll_length_mm_excl_filter" []]) ∧
    (match evalCigaretteExcise gApr01 .exitFromSuspension lotOrdinaryApr with
     | .value b => b.dueLei == (834025 : Rat) / 1000
     | _ => false) = true ∧
    evalCigaretteExcise gApr01 .exitFromSuspension lotSciTestApr = .value ⟨0, 0, 0, 0⟩ ∧
    qualifiesSmallProducer gMay01 (.beer 10) spEuDefault = .blocked (.disputed 34217) ∧
    qualifiesSmallProducer gMay01 (.beer 10) spEuStrict = .blocked (.disputed 34217) ∧
    qualifiesSmallProducer gMay01 (.beer 10) spUnknownOrigin = .blocked (.disputed 34217) ∧
    qualifiesSmallProducer gMay01 (.beer 10) spRoDomestic = .value true ∧
    evalOperatorGuaranteeLei gApr01 .fiscalWarehouse (some true) false (some 80) (some 100) =
      .blocked (.missing [FactKey.inputFact "evaluated_prejudice_opt_lei" []]) ∧
    evalOperatorGuaranteeLei gApr01 .fiscalWarehouse (some false) false (some 80) =
      .value 80 := by
  decide +kernel

/-!
## 12. Wave 3 Independent Audit Remediation Proofs (`BLOCKER 1`, `BLOCKER 2`, `BUG 1`, `BUG 2`)
-/

/-- **AUDIT-LANE-E-BLOCKER-1**: Pinned statutory rates, INS 2026 CPI, `OMF 377/2026` specific cigarette rate,
    and all 8 official MF `Legea 162/2026` half-month diesel segments (`2026-08-16 .. 2026-12-15`) reject
    contradictory caller overrides/evidence with `.blocked (.conflict ...)` and compute exact pinned statutory answers! -/
theorem pinned_periods_and_mf_diesel :
    let g2026Aug16 : Core.Date := ⟨2026, 8, 16⟩
    let g2026Dec15 : Core.Date := ⟨2026, 12, 15⟩
    let g2026Dec16 : Core.Date := ⟨2026, 12, 16⟩
    let badDieselAug16 : DieselPlattsPublication :=
      ⟨⟨g2026Aug16.serial, some (ymd 2026 9 1)⟩, .thousandLitres15C, 0, 0⟩
    let goodDieselAug16 : DieselPlattsPublication :=
      ⟨⟨g2026Aug16.serial, some (ymd 2026 9 1)⟩, .thousandLitres15C, 20, (56086 : Rat) / 100⟩
    let goodDieselDec15 : DieselPlattsPublication :=
      ⟨⟨ymd 2026 12 1, some (ymd 2026 12 16)⟩, .thousandLitres15C, 25, (70107 : Rat) / 100⟩
    -- 1. Annex 2 Row 7 chewing tobacco: 0 override rejected; pinned rate returns 1,198.28 (Apr 1 2026) & 1,172.45 (Mar 31 2026)
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 0 (some 0) =
      .blocked (.conflict 439 442) ∧
    evalNonHarmonizedExciseLei gApr01 .domesticProductionSaleInRO .chewingOrNasalTobaccoCn2403_99_10_00 1 =
      .value ((119828 : Rat) / 100) ∧
    -- 2. 2026 commercial electricity 100 MWh: contradictory CPI ⟨2025, 1⟩ rejected; default/insCpiEvidence returns 384 lei
    evalEnergyExciseLei gApr01 .electricitySupplyToFinalConsumer .electricityCommercialPerMWh 100 true .none .none (some ⟨2025, 1⟩) =
      .blocked (.conflict 3421 3423) ∧
    evalEnergyExciseLei gApr01 .electricitySupplyToFinalConsumer .electricityCommercialPerMWh 100 true =
      .value 384 ∧
    evalEnergyExciseLei gApr01 .electricitySupplyToFinalConsumer .electricityCommercialPerMWh 100 true .none .none none =
      .value 384 ∧
    -- 3. Specific cigarette excise: 0 override during OMF 377/2026 & Legea 141/2025 rejected; default returns 834.025
    evalCigaretteExcise gApr01 .exitFromSuspension ⟨50, 20, some 80, some 50, some 0, false, false, false, none⟩ =
      .blocked (.conflict 3435 3435) ∧
    evalCigaretteExcise gMar31 .exitFromSuspension ⟨50, 20, some 80, some 50, some 0, false, false, false, none⟩ =
      .blocked (.conflict 3435 3435) ∧
    evalCigaretteExcise gApr01 .exitFromSuspension ⟨50, 20, some 80, some 50, none, false, false, false, none⟩ =
      .value ⟨(584025 : Rat) / 1000, 250, (71897 : Rat) / 100, (834025 : Rat) / 1000⟩ ∧
    -- 4. Legea 162/2026 official 8 MF half-month diesel segments (2026-08-16..2026-12-15):
    mfPublishedLaw162DieselSegments.length = 8 ∧
    evalEnergyExciseLei g2026Aug16 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard (some badDieselAug16)) =
      .blocked (.conflict 16206 16207) ∧
    evalEnergyExciseLei g2026Aug16 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard none) =
      .value ((224343 : Rat) / 100) ∧
    evalEnergyExciseLei g2026Aug16 .exitFromSuspension .dieselPerTonne 1 true .none .none none (.domesticStandard none) =
      .value ((265499 : Rat) / 100) ∧
    evalEnergyExciseLei g2026Aug16 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard (some goodDieselAug16)) =
      .value ((224343 : Rat) / 100) ∧
    evalEnergyExciseLei g2026Dec15 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard none) =
      .value ((210322 : Rat) / 100) ∧
    evalEnergyExciseLei g2026Dec15 .exitFromSuspension .dieselPerTonne 1 true .none .none none (.domesticStandard none) =
      .value ((248905 : Rat) / 100) ∧
    evalEnergyExciseLei g2026Dec15 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard (some goodDieselDec15)) =
      .value ((210322 : Rat) / 100) ∧
    evalEnergyExciseLei g2026Dec16 .exitFromSuspension .dieselPer1000L 1 true .none .none none (.domesticStandard none) =
      .blocked (.missing [
        FactKey.inputFact "market_domestic_standard_platts_pub_window_first_date" [],
        FactKey.inputFact "market_domestic_standard_platts_pub_unit" [],
        FactKey.inputFact "market_domestic_standard_platts_pub_reduction_pct" [],
        FactKey.inputFact "market_domestic_standard_platts_pub_published_reduction_lei" []]) := by
  decide +kernel

/-- **AUDIT-LANE-E-BLOCKER-2**: `Art. 340(11^1)-(11^2)` cigarette partial natural loss prices specific,
    ad-valorem, and minimum excise strictly on chargeable packs (`1 pack` out of `50 packs` = `16.6805 lei`,
    NOT `834.025 lei`), and rejects impossible loss (`lossQty > lotTotalQty`, e.g. `100 > 50`) with `.conflict`! -/
theorem cigarette_loss_chargeable_qty :
    let lot50 : CigaretteLot := ⟨50, 20, some 80, some 50, none, false, false, false, none⟩
    evalCigaretteExcise gApr01 (.partialNaturalLoss 2 1 .noSuspicion) lot50 =
      .value ⟨(23361 : Rat) / 2000, 5, (71897 : Rat) / 5000, (33361 : Rat) / 2000⟩ ∧
    (33361 : Rat) / 2000 = ((834025 : Rat) / 1000) / 50 ∧
    evalCigaretteExcise gApr01 (.partialNaturalLoss 100 1 .noSuspicion) lot50 =
      .blocked (.conflict 34011 34011) ∧
    evalTaxableReleasedQty (.partialNaturalLoss 100 1 .noSuspicion) 50 =
      .blocked (.conflict 34011 34011) ∧
    evalCigaretteExcise gApr01 (.partialNaturalLoss 2 1 .establishedFraudOrIrregularity) lot50 =
      .value ⟨(23361 : Rat) / 1000, 10, (71897 : Rat) / 2500, (33361 : Rat) / 1000⟩ := by
  decide +kernel

/-- **AUDIT-LANE-E-BUG-1 & BUG-2**:
    - **BUG 1 (`Art. 342(14)` vs `(17)-(18)`)**: Qualifying domestic Romanian small brewery (`10,000 hl`)
      gets the reduced beer rate (`3.21 lei/hl/°P`) regardless of `euCertOrDocsSatisfied = none` or `some false`;
      an other-EU-Member-State brewery requires `euCertOrDocsSatisfied = some true`; omitting origin when
      documents are missing/false blocks `.disputed 34217` (while satisfied EU docs make origin immaterial)!
    - **BUG 2 (`OMF 377/2026` + `Art. 342(2)` April cycle)**: `584.025` & `718.97` floor carry through
      `2027-03-31`; from `2027-04-01` a confiscated lot of unknown price owes the total excise `749.97`, while the
      ordinary path blocks awaiting the April 2027 MF order unless the user gives the specific excise, and then
      needs the weighted average retail price for the minimum total tax (`Art. 343(6)`). -/
theorem bug1_bug2_domestic_brewery_and_omf377_april_cycle :
    let roBrewNone : SmallProducerProfile :=
      ⟨true, true, true, true, false, some false, none, .measured 10000 0 0⟩
    let roBrewFalse : SmallProducerProfile :=
      ⟨true, true, true, true, false, some false, some false, .measured 10000 0 0⟩
    let euBrewNone : SmallProducerProfile :=
      ⟨true, true, true, true, false, some true, none, .measured 10000 0 0⟩
    let euBrewFalse : SmallProducerProfile :=
      ⟨true, true, true, true, false, some true, some false, .measured 10000 0 0⟩
    let euBrewTrue : SmallProducerProfile :=
      ⟨true, true, true, true, false, some true, some true, .measured 10000 0 0⟩
    let unknownBrewNone : SmallProducerProfile :=
      SmallProducerProfile.mkStrict true true true true false (.measured 10000 0 0)
    let unknownBrewEuDocsTrue : SmallProducerProfile :=
      SmallProducerProfile.mkStrict true true true true false (.measured 10000 0 0) none (some true)
    let d2027Jan02 : Core.Date := ⟨2027, 1, 2⟩
    let d2027Mar31 : Core.Date := ⟨2027, 3, 31⟩
    let d2027Apr01 : Core.Date := ⟨2027, 4, 1⟩
    let lot50 : CigaretteLot := ⟨50, 20, some 80, some 50, none, false, false, false, none⟩
    let lot50ZeroOverride : CigaretteLot := ⟨50, 20, some 80, some 50, some 0, false, false, false, none⟩
    let lot50Confiscated : CigaretteLot := ⟨50, 20, some 80, none, none, true, false, false, none⟩
    -- BUG 1: Domestic RO small brewery gets reduced rate (32.10 lei for 1 hl @ 10°P);
    -- foreign MS gated on cert; omitted origin without EU docs blocks `.disputed 34217`!
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some roBrewNone) = .value ((3210 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some roBrewFalse) = .value ((3210 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some euBrewNone) = .blocked (.disputed 34217) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some euBrewFalse) = .value ((5830 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some euBrewTrue) = .value ((3210 : Rat) / 100) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some unknownBrewNone) = .blocked (.disputed 34217) ∧
    evalAlcoholExciseLei gMay01 .exitFromSuspension (.beer 10) 1 (some unknownBrewEuDocsTrue) = .value ((3210 : Rat) / 100) ∧
    -- BUG 2: OMF 377/2026 & 2026 Annex 1 floor carry through 2027-03-31 inclusive;
    -- on 2027-04-01 the total excise is 749.97 and the ordinary path without a given specific excise waits for the order.
    evalCigaretteExcise d2027Jan02 .exitFromSuspension lot50 =
      .value ⟨(584025 : Rat) / 1000, 250, (71897 : Rat) / 100, (834025 : Rat) / 1000⟩ ∧
    evalCigaretteExcise d2027Mar31 .exitFromSuspension lot50 =
      .value ⟨(584025 : Rat) / 1000, 250, (71897 : Rat) / 100, (834025 : Rat) / 1000⟩ ∧
    evalCigaretteExcise d2027Mar31 .exitFromSuspension lot50Confiscated =
      .value ⟨0, 0, (71897 : Rat) / 100, (71897 : Rat) / 100⟩ ∧
    evalCigaretteExcise d2027Apr01 .exitFromSuspension lot50 =
      .blocked (.pendingAct "cigaretteSpecificExcise" (ymd 2027 4 1)) ∧
    evalCigaretteExcise d2027Apr01 .exitFromSuspension lot50ZeroOverride =
      .blocked (.missing [FactKey.inputFact "lot_weighted_average_retail_price_per1000_lei" []]) ∧
    evalCigaretteExcise d2027Apr01 .exitFromSuspension lot50Confiscated =
      .value ⟨0, 0, (74997 : Rat) / 100, (74997 : Rat) / 100⟩ := by
  decide +kernel

/-- `Art. 343(6)` on both sides of 1 April 2027 (`OUG 54/2026 Art. 10(1) pct. 8`), for 1,000 cigarettes in packs of
    20 and a weighted average retail price of 1,452 lei per 1,000, whose VAT is 252 lei:
    - until 31 March 2027 the floor is the total excise `718.97`, whatever the declared price;
    - from 1 April 2027, a pack declared at 24.20 lei (1,210 lei per 1,000, VAT 210) owes at least
      `749.97 + 252 − 210 = 791.97`, one declared at the average price owes at least `749.97`, and one declared
      above it (36.30 lei, VAT 315) has the minimum `686.97`, below the specific and ad valorem excise. -/
theorem cigarette_minimum_total_tax_adds_the_vat_difference :
    let lot (price : Rat) (specific averagePrice : Option Rat) : CigaretteLot :=
      ⟨50, 20, some 80, some price, specific, false, false, false, averagePrice⟩
    let excise (d : Core.Date) (price : Rat) (averagePrice : Option Rat := some 1452) :=
      evalCigaretteExcise d .exitFromSuspension
        (lot price (if d.serial < ymd 2027 4 1 then none else some 600) averagePrice)
    let firstDay : Core.Date := ⟨2027, 4, 1⟩
    let dayBefore : Core.Date := ⟨2027, 3, 31⟩
    excise dayBefore ((242 : Rat) / 10) = .value ⟨(584025 : Rat) / 1000, 121, (71897 : Rat) / 100, (71897 : Rat) / 100⟩ ∧
    excise dayBefore ((242 : Rat) / 10) none = excise dayBefore ((242 : Rat) / 10) ∧
    excise firstDay ((242 : Rat) / 10) = .value ⟨600, 121, (79197 : Rat) / 100, (79197 : Rat) / 100⟩ ∧
    excise firstDay ((2904 : Rat) / 100) = .value ⟨600, (1452 : Rat) / 10, (74997 : Rat) / 100, (74997 : Rat) / 100⟩ ∧
    excise firstDay ((363 : Rat) / 10) = .value ⟨600, (1815 : Rat) / 10, (68697 : Rat) / 100, (7815 : Rat) / 10⟩ ∧
    excise firstDay ((242 : Rat) / 10) none =
      .blocked (.missing [FactKey.inputFact "lot_weighted_average_retail_price_per1000_lei" []]) ∧
    excise firstDay ((242 : Rat) / 10) (some 0) = .blocked (.conflict 3437 3437) := by
  decide +kernel

/-!
## 13. Tier 0/1 Audit Closure Regression Proofs (`B2`, `G12`, `M2`)
-/

/-- **Tier 0/1 BLOCKER B2 (`OUG 89/2025 Art. V(1)-(4)` + `OUG 9/2026 Art. XI pct. 2`)**:
    - Existing fuel warehouse permit (`2025-01-01 .. 2026-12-31`) with NO Mar 31–May 31, 2026 reapplication
      is usable on `2026-05-31` (`.value true`) and **NOT usable on `2026-06-01` (`.value false`)**;
    - Timely reapplication (`some true`) still pending (`some true`) maintains validity past `2026-06-01`
      until decision (`Art. V(2)`), turning `.value false` once refused/decided (`some false`);
    - `Art. V(4)` exceptions (non-large/medium exclusive wine, `Art. 353` small distillery, `Art. 349` small brewery)
      retain validity through printed expiry `2026-12-31` even without Mar 31–May 31 reapplication;
    - Omitting transitional reauthorization facts on a pre-`2026-03-31` permit on `2026-06-01` blocks
      `blockerMissingOug89ArtVReauth` instead of falsely returning `.value true`! -/
theorem check_B2_oug89_artV_reauthorization_window :
    let oldPermit := WarehousePermit.issued (ymd 2025 1 1) (ymd 2026 12 31) none none
    let newPermit := WarehousePermit.issued (ymd 2026 4 15) (ymd 2031 4 15) none none
    let fuelNoReapp : Oug89ArtVReauthFacts := {
      isEnergyFuelOrAlcoholSubjectToOug89ArtV := some true
      reapplicationFiledMar31ToMay31_2026 := some false
      coveredByArtVPara4Exception := some false
    }
    let fuelPendingReapp : Oug89ArtVReauthFacts := {
      isEnergyFuelOrAlcoholSubjectToOug89ArtV := some true
      reapplicationFiledMar31ToMay31_2026 := some true
      reapplicationStillPending := some true
      coveredByArtVPara4Exception := some false
    }
    let para4Exempt : Oug89ArtVReauthFacts := {
      isEnergyFuelOrAlcoholSubjectToOug89ArtV := some true
      reapplicationFiledMar31ToMay31_2026 := some false
      coveredByArtVPara4Exception := some true
    }
    -- Fuel warehouse without reapplication: usable May 31, lapses de drept Jun 1!
    isWarehousePermitUsable (ymd 2026 5 31) oldPermit true fuelNoReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 6 1) oldPermit true fuelNoReapp = .value false ∧
    evalWarehousePermitUsableVerdict (ymd 2026 6 1) oldPermit true (some true) (some false) (some false) = .value false ∧
    -- Timely reapplication continues until decision (`Art. V(2)`)
    isWarehousePermitUsable (ymd 2026 6 1) oldPermit true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2027 1 15) oldPermit true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 6 1) oldPermit true { fuelPendingReapp with reapplicationStillPending := some false } = .value false ∧
    -- Art. V(4) exception preserved until printed expiry
    isWarehousePermitUsable (ymd 2026 6 1) oldPermit true para4Exempt = .value true ∧
    isWarehousePermitUsable (ymd 2027 1 1) oldPermit true para4Exempt = .value false ∧
    -- Omitted transitional facts on pre-Mar 31 permit block cleanly throughout the window (never silent `true`!)
    isWarehousePermitUsable (ymd 2026 5 31) oldPermit true = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 6 1) oldPermit true = .blocked blockerMissingOug89ArtVReauth ∧
    -- Confirmed out-of-scope permit retains ordinary Art. 365 validity
    isWarehousePermitUsable (ymd 2026 5 31) oldPermit true { isEnergyFuelOrAlcoholSubjectToOug89ArtV := some false } = .value true ∧
    -- Newly issued permit on/after 2026-03-31 unaffected
    isWarehousePermitUsable (ymd 2026 6 1) newPermit true = .value true ∧
    -- B2 V2 closure: pre-Mar 31 permit expiring Apr 30 on paper stays continuously valid Apr 30 / May 1 / May 31 / Jun 1 while timely reapplication is pending!
    let apr30Permit := WarehousePermit.issued (ymd 2021 5 1) (ymd 2026 4 30) none none
    isWarehousePermitUsable (ymd 2026 4 30) apr30Permit true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 5 31) apr30Permit true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 6 1) apr30Permit true fuelPendingReapp = .value true ∧
    -- Controls on Apr 30 paper expiry: no reapplication lapses May 1; unknown pending/filing status blocks; resolved/para4 lapses May 1
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true fuelNoReapp = .value false ∧
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true { fuelPendingReapp with reapplicationStillPending := none } = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true { fuelPendingReapp with reapplicationStillPending := some false } = .value false ∧
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true { fuelPendingReapp with reapplicationFiledMar31ToMay31_2026 := none } = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true { fuelPendingReapp with coveredByArtVPara4Exception := some true } = .value false ∧
    -- B2 V3 closure: decision check applies throughout Mar 31..May 31 even before printed Dec 31 expiry (May 15)!
    isWarehousePermitUsable (ymd 2026 5 15) oldPermit true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 5 15) oldPermit true { fuelPendingReapp with reapplicationStillPending := some false } = .value false ∧
    isWarehousePermitUsable (ymd 2026 5 15) oldPermit true { fuelPendingReapp with reapplicationStillPending := none } = .blocked blockerMissingOug89ArtVReauth ∧
    -- B2 V4 closure: exact branch agreement over unknown scope and unknown Art. V(4) exception!
    isWarehousePermitUsable (ymd 2026 5 15) oldPermit true { fuelPendingReapp with isEnergyFuelOrAlcoholSubjectToOug89ArtV := none, reapplicationStillPending := some false } = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 5 1) apr30Permit true { fuelPendingReapp with isEnergyFuelOrAlcoholSubjectToOug89ArtV := none } = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 5 31) apr30Permit true { fuelPendingReapp with coveredByArtVPara4Exception := none } = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 6 1) apr30Permit true { fuelPendingReapp with coveredByArtVPara4Exception := none } = .blocked blockerMissingOug89ArtVReauth ∧
    evalWarehousePermitUsableVerdict (ymd 2026 5 15) oldPermit true none (some true) (some false) (some false) = .blocked blockerMissingOug89ArtVReauth ∧
    -- B2 V5 closure: permit with printed expiry Mar 30 extended through Mar 31 via timely Art. 365(7)-(8) renewal
    -- IS in force on Mar 31 and therefore lapses on Jun 1 without a Mar 31-May 31 OUG 89/2025 Art. V reapplication!
    let extMar30 : WarehousePermit :=
      .issued (ymd 2021 3 31) (ymd 2026 3 30) (some (ymd 2026 1 15)) (some true)
    isWarehousePermitUsable (ymd 2026 3 31) extMar30 true fuelNoReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 5 31) extMar30 true fuelNoReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 6 1) extMar30 true fuelNoReapp = .value false ∧
    evalWarehousePermitUsableVerdict (ymd 2026 6 1) extMar30 true (some true) (some false) (some false) = .value false ∧
    isWarehousePermitUsable (ymd 2026 6 1) extMar30 true fuelPendingReapp = .value true ∧
    isWarehousePermitUsable (ymd 2026 6 1) extMar30 true {} = .blocked blockerMissingOug89ArtVReauth ∧
    isWarehousePermitUsable (ymd 2026 6 1) extMar30 true { fuelNoReapp with isEnergyFuelOrAlcoholSubjectToOug89ArtV := some false } = .value true ∧
    -- Pre-window control (Mar 30, 2026): ordinary Art. 365 rules govern before Mar 31 window opens
    isWarehousePermitUsable (ymd 2026 3 30) oldPermit true { fuelPendingReapp with reapplicationStillPending := some false } = .value true := by
  decide +kernel

/-- **Tier 0/1 BUG G12 (`Art. 342(1^2)(c),(1^11)`, `Legea 204/2026 Art. II`)**:
    Fermented-drink producer with `15,001 hl` measured including `1 hl` documented traditional non-sale production:
    - On `2026-11-01` (after `Legea 204/2026` enters force `2026-10-25`): `15,001 - 1 = 15,000 hl ≤ 15,000 hl` -> **qualifies (`.value true`)**!
    - Without documented traditional non-sale exclusion (`0 hl`): `15,001 > 15,000` -> `.value false`;
    - On `2026-10-24` (before `Legea 204/2026` effective date): `.value false`;
    - Applying the fermented-drink exclusion to `.beer` rejects with `.blocked (.conflict 342111 342102)`! -/
theorem check_G12_art342_1s11_traditional_non_sale_exclusion :
    let dNov01 : Core.Date := ⟨2026, 11, 1⟩
    let dOct24 : Core.Date := ⟨2026, 10, 24⟩
    let mkFerm (own trad : Rat) : SmallProducerProfile :=
      ⟨true, true, true, true, false, some false, none, .measured own 0 0 trad⟩
    qualifiesSmallProducer dNov01 (.fermented 8 false false) (mkFerm 15001 1) = .value true ∧
    qualifiesSmallProducer dNov01 (.fermented 8 false false) (mkFerm 15001 0) = .value false ∧
    qualifiesSmallProducer dNov01 (.fermented 8 false false) (mkFerm 15002 1) = .value false ∧
    qualifiesSmallProducer dOct24 (.fermented 8 false false) (mkFerm 15001 1) = .value false ∧
    qualifiesSmallProducer dNov01 (.beer 12) (mkFerm 200001 1) = .blocked (.conflict 342111 342102) := by
  decide +kernel

/-- **Tier 0/1 MINOR M2 (`Art. 342(1^6)`)**:
    `.ownFruitAlcohol50L` applies STRICTLY to fruit-distilled `.ethylAlcohol`, NEVER to `.beer` or wine:
    - Rejects `(.beer 12, .ownFruitAlcohol50L (some true) 0)` with `.blocked (.conflict 342106 342105)` even when evidence flag is `true`!
    - Rejects `(.stillWine, .ownFruitAlcohol50L (some true) 0)` with `.blocked (.conflict 342106 342105)`;
    - Grants `0` taxable litres for `50 L` (and `20` for `70 L`) on `.ethylAlcohol 40`;
    - Preserves `.homeBrewBeerWineFermented true` for `.beer 12` (`0` taxable) while rejecting it on `.ethylAlcohol 40`! -/
theorem check_M2_art342_1s6_product_claim_compatibility :
    let dNov01 : Core.Date := ⟨2026, 11, 1⟩
    householdTaxableLitres dNov01 (.beer 12) 50 (.ownFruitAlcohol50L (some true) 0) =
      .blocked (.conflict 342106 342105) ∧
    householdTaxableLitres dNov01 .stillWine 50 (.ownFruitAlcohol50L (some true) 0) =
      .blocked (.conflict 342106 342105) ∧
    householdTaxableLitres dNov01 (.ethylAlcohol 40) 50 (.ownFruitAlcohol50L (some true) 0) = .value 0 ∧
    householdTaxableLitres dNov01 (.ethylAlcohol 40) 70 (.ownFruitAlcohol50L (some true) 0) = .value 20 ∧
    householdTaxableLitres dNov01 (.beer 12) 50 (.homeBrewBeerWineFermented true) = .value 0 ∧
    householdTaxableLitres dNov01 (.ethylAlcohol 40) 50 (.homeBrewBeerWineFermented true) =
      .blocked (.conflict 342105 342105) := by
  decide +kernel

/-!
## 11. Combined Single-Call Calculations (`title8_excises`)
-/

/-- Explicit zero-default input facts for combined Annex 1 energy excise rate and CPI indexation. -/
structure EnergyExciseUnitRateFacts where
  evalDate : Core.Date
  product : EnergyProduct
  cpiEvidence : Option CpiEvidence
  dieselMarket : DieselMarket
deriving DecidableEq, Repr

/-- Combined certified result returning Annex 1 base rate, effective unit rate, and CPI indexation flags. -/
structure EnergyExciseUnitRateResult where
  annexBaseRateLei : Rat
  effectiveUnitRateLei : Rat
  isCpiFrozen : Bool
  isCpiIndexed : Bool
deriving DecidableEq, Repr

/-- Single-call energy excise rate evaluator combining `annex1BaseEnergyRate`, CPI indexation status
    (`Art. 342(1),(3)`), and `energyEffectiveUnitRate` with calendar-date validation. -/
def evalEnergyExciseUnitRate (facts : EnergyExciseUnitRateFacts) :
    Verdict EnergyExciseUnitRateResult :=
  if !facts.evalDate.isValid then
    .blocked (.outOfScope 1)
  else if facts.evalDate.serial < annexCoveredFrom then
    .blocked (.beforeCoverage annexCoveredFrom)
  else
    Core.Verdict.bind (annex1BaseEnergyRate facts.evalDate.serial facts.product) fun baseRate =>
      let effRateV := match energyEffectiveUnitRate facts.evalDate facts.product facts.cpiEvidence facts.dieselMarket with
        | .blocked b =>
            if b == blockerMissingCpiSeries then
              .blocked (.missing [
                FactKey.inputFact "facts_cpi_evidence_comparison_september_year" [],
                FactKey.inputFact "facts_cpi_evidence_factor" []])
            else if b == blockerMissingDieselMarket then .blocked (.missing [FactKey.inputFact "facts_diesel_market" []])
            else if b == blockerMissingPlattsPublication then
              .blocked (.missing [
                FactKey.inputFact "facts_diesel_market_domestic_standard_platts_pub_window_first_date" [],
                FactKey.inputFact "facts_diesel_market_domestic_standard_platts_pub_unit" [],
                FactKey.inputFact "facts_diesel_market_domestic_standard_platts_pub_reduction_pct" [],
                FactKey.inputFact "facts_diesel_market_domestic_standard_platts_pub_published_reduction_lei" []])
            else .blocked b
        | v => v
      Core.Verdict.bind effRateV fun effRate =>
          let frozen := isExemptFromCpiIndexation facts.evalDate facts.product
          let zeroExempt := match facts.product with
            | .keroseneNaturalPersonFuel => true
            | .lpgHouseholdCylinder kg => decide (kg ≤ (125 : Rat) / 10)
            | _ => false
          let cpiDeflated : Bool :=
            match exciseCpiFactor.on facts.evalDate.serial with
            | .inForce factor _ => decide (factor.toRat < 1)
            | .beforeCoverage _ | .pendingAct _ =>
                facts.cpiEvidence.any (fun c => decide (c.factor < 1))
          let indexed := decide (baseRate > 0) && !frozen &&
            !isLaw141_2025EnactedFuelRate facts.evalDate facts.product &&
            !zeroExempt && !cpiDeflated
          .value {
            annexBaseRateLei := baseRate
            effectiveUnitRateLei := effRate
            isCpiFrozen := frozen
            isCpiIndexed := indexed
          }

/-- Explicit zero-default input facts for `Art. 448^3(5)` traveler personal-use non-harmonized tobacco limit. -/
structure TravelerPersonalLimitFacts where
  fromEuMemberState : Bool
  isOccasionalPersonalTransport : Bool
  item : TravelerNonHarmonizedItem
deriving DecidableEq, Repr

/-- Single-call `Art. 448^3(5)` traveler personal-use limit evaluator enforcing EU origin,
    non-negative weight, and gram-vs-stick limit agreement for heated tobacco. -/
def evalTravelerPersonalLimit (facts : TravelerPersonalLimitFacts) : Verdict Bool :=
  if !facts.fromEuMemberState then
    .blocked (.outOfScope 448301)
  else
    match facts.item with
    | .heatedTobacco grams sticks =>
        if grams < 0 then
          .blocked (.conflict 44831 44831)
        else if decide (grams > 250) != decide (sticks > 800) then
          .blocked (.disputed 448302)
        else
          .value (isTravelerPersonalUseExemptArt448_3 facts.isOccasionalPersonalTransport facts.item)
    | .chewingTobacco grams | .nasalTobacco grams =>
        if grams < 0 then
          .blocked (.conflict 44831 44831)
        else
          .value (isTravelerPersonalUseExemptArt448_3 facts.isOccasionalPersonalTransport facts.item)

/-- Explicit zero-default input facts for `Art. 365` + `OUG 89/2025 Art. V` warehouse permit usability. -/
structure WarehousePermitStatusFacts where
  evalDay : Day
  permit : WarehousePermit
  matchesSiteAndProduct : Bool
  isEnergyFuelOrAlcoholSubjectToOug89 : Option Bool
  reapplicationFiledInWindow : Option Bool
  coveredByArtVPara4Exception : Option Bool
  reapplicationStillPending : Option Bool
deriving DecidableEq, Repr

/-- Single-call `Art. 365` warehouse permit evaluator enforcing application and renewal filing chronology. -/
def evalWarehousePermitStatus (facts : WarehousePermitStatusFacts) : Verdict Bool :=
  let mapPermitMissing (v : Verdict Bool) : Verdict Bool :=
    match v with
    | .blocked (.disputed 3658) => .blocked (.missing [FactKey.inputFact "facts_permit_issued_renewal_still_pending" []])
    | .blocked b =>
        if b == blockerMissingOug89ArtVReauth then
          let missing : List FactKey :=
            (if facts.isEnergyFuelOrAlcoholSubjectToOug89.isNone then [FactKey.inputFact "facts_is_energy_fuel_or_alcohol_subject_to_oug89" []] else []) ++
            (if facts.reapplicationFiledInWindow.isNone then [FactKey.inputFact "facts_reapplication_filed_in_window" []] else []) ++
            (if facts.coveredByArtVPara4Exception.isNone then [FactKey.inputFact "facts_covered_by_art_v_para4_exception" []] else []) ++
            (if facts.reapplicationStillPending.isNone then [FactKey.inputFact "facts_reapplication_still_pending" []] else [])
          .blocked (.missing (if missing.isEmpty then [FactKey.inputFact "facts_is_energy_fuel_or_alcohol_subject_to_oug89" []] else missing))
        else .blocked b
    | other => other
  mapPermitMissing <|
    match facts.permit with
    | .initialPending appDay =>
        if facts.evalDay < appDay then
          .blocked (.conflict 36501 36501)
        else
          evalWarehousePermitUsableVerdict facts.evalDay facts.permit facts.matchesSiteAndProduct
            facts.isEnergyFuelOrAlcoholSubjectToOug89 facts.reapplicationFiledInWindow
            facts.coveredByArtVPara4Exception facts.reapplicationStillPending
    | .issued _ _ (some renDay) _ =>
        if facts.evalDay < renDay then
          .blocked (.conflict 36502 36502)
        else
          evalWarehousePermitUsableVerdict facts.evalDay facts.permit facts.matchesSiteAndProduct
            facts.isEnergyFuelOrAlcoholSubjectToOug89 facts.reapplicationFiledInWindow
            facts.coveredByArtVPara4Exception facts.reapplicationStillPending
    | _ =>
        evalWarehousePermitUsableVerdict facts.evalDay facts.permit facts.matchesSiteAndProduct
          facts.isEnergyFuelOrAlcoholSubjectToOug89 facts.reapplicationFiledInWindow
          facts.coveredByArtVPara4Exception facts.reapplicationStillPending

/-- Effective date of `HG nr. 39/2026` amending `HG 1/2016` Title VIII pct. 165(6) for mixed vaping refills. -/
def hg39_2026MixedRefillStartDay : Day := ymd 2026 2 2

/-- Explicit zero-default input facts for `HG 1/2016 pct. 165(6)` (`HG 39/2026`) mixed vaping refill excise. -/
structure MixedVapingRefillExciseFacts where
  evalDate : Core.Date
  operation : NonHarmonizedOperation
  liquidMl : Rat
  heatedTobaccoKg : Rat
  substituteKg : Rat
  stampsOnTobaccoLei : Rat
deriving DecidableEq, Repr

/-- Single-call `HG 39/2026` mixed vaping refill excise evaluator enforcing calendar-date validation,
    the `2026-02-02` effective date, and requiring at least two positive product components. -/
def evalMixedVapingRefillExcise (facts : MixedVapingRefillExciseFacts) : Verdict Rat :=
  if !facts.evalDate.isValid then
    .blocked (.outOfScope 1)
  else if facts.evalDate.serial < hg39_2026MixedRefillStartDay then
    .blocked (.outOfScope 439165)
  else if facts.liquidMl < 0 || facts.heatedTobaccoKg < 0 ||
      facts.substituteKg < 0 || facts.stampsOnTobaccoLei < 0 then
    .blocked (.conflict 4425 439)
  else
    let positiveCount : Nat :=
      (if facts.liquidMl > 0 then 1 else 0) +
      (if facts.heatedTobaccoKg > 0 then 1 else 0) +
      (if facts.substituteKg > 0 then 1 else 0)
    if positiveCount < 2 then
      .blocked (.conflict 439165 439165)
    else
      evalMixedVapingRefillLei facts.evalDate facts.operation
        facts.liquidMl facts.heatedTobaccoKg facts.substituteKg facts.stampsOnTobaccoLei

/-- `Arts. 349(5), 350(5)`: the excess of a year is settled on 31 December at the level of that day, also when the given
    day comes before the change of level on 1 April (sparkling wine 1,001 hl: `83.81` for 2026, `88` for 2027) or before
    the stored annex (`76.19` for 2025). Without an excess nothing is due, whichever annex row the drink has. -/
theorem small_producer_excess_settled_at_year_end :
    [(⟨2026, 1, 10⟩ : Core.Date), ⟨2026, 12, 31⟩].all (fun d =>
      evalSmallProducerExcessClawbackLei d .sparklingWine 1001 == .value ((8381 : Rat) / 100)) = true ∧
    [(⟨2027, 1, 1⟩ : Core.Date), ⟨2027, 3, 31⟩, ⟨2027, 4, 1⟩, ⟨2027, 12, 31⟩].all (fun d =>
      evalSmallProducerExcessClawbackLei d .sparklingWine 1001 == .value 88) = true ∧
    [(⟨2025, 1, 1⟩ : Core.Date), ⟨2025, 7, 31⟩, ⟨2025, 8, 1⟩, ⟨2025, 12, 31⟩].all (fun d =>
      evalSmallProducerExcessClawbackLei d .sparklingWine 1001 == .value ((7619 : Rat) / 100)) = true ∧
    evalSmallProducerExcessClawbackLei ⟨2024, 12, 31⟩ .sparklingWine 1001 =
      .blocked (.beforeCoverage annexCoveredFrom) ∧
    evalSmallProducerExcessClawbackLei ⟨2027, 3, 31⟩ .sparklingWine 1000 = .value 0 ∧
    evalSmallProducerExcessClawbackLei ⟨2027, 3, 31⟩ (.fermented 7 true true) 15000 = .value 0 ∧
    evalSmallProducerExcessClawbackLei ⟨2027, 3, 31⟩ (.fermented 7 true true) 15001 = .blocked (.disputed 3514) ∧
    evalSmallProducerExcessClawbackLei ⟨2027, 3, 31⟩ (.fermented 1 true true) 15000 = .blocked (.conflict 351 352) := by
  decide +kernel

/-- `Art. 342(20)-(21)`: the still wine a small producer sells to a tax warehouse owes nothing when it moved there from
    the production premises, and `11.55` per hl otherwise. The exception does not reach other products. -/
theorem small_wine_producer_warehouse_sale_needs_the_movement :
    let duty (moved : Option Bool) (prod : AlcoholProduct) :=
      evalAlcoholExciseLei ⟨2027, 4, 1⟩ (.smallWineProducerSaleToWarehouse moved) prod 1
    duty (some true) .stillWine = .value 0 ∧
    duty (some false) .stillWine = .value ((1155 : Rat) / 100) ∧
    duty none .stillWine = .blocked (.disputed 34221) ∧
    duty (some true) .sparklingWine = .blocked (.conflict 34221 350) := by
  decide +kernel

/-- `HG 1/2016 pct. 165(8)`: a refill of 10 ml of liquid and 0.1 kg of heated tobacco released from a Romanian
    production warehouse owes the duty of both components, before and after 1 April 2027, and nothing while it stays
    under suspension. Without heated tobacco the warehouse regime does not apply. An operation of the harmonized rules
    for wine or energy fits neither the refill nor heated tobacco on its own, also for the payment day. -/
theorem mixed_refill_from_romanian_warehouse :
    let refill (d : Core.Date) (relOp : HarmonizedOperation) (tobaccoKg substituteKg : Rat) :=
      evalMixedVapingRefillExcise ⟨d, .romanianWarehouseArt448_1 relOp, 10, tobaccoKg, substituteKg, 0⟩
    refill ⟨2027, 3, 31⟩ .exitFromSuspension (1 / 10) 0 = .value ((132928 : Rat) / 1000) ∧
    refill ⟨2027, 4, 1⟩ .exitFromSuspension (1 / 10) 0 = .value ((178794 : Rat) / 1000) ∧
    refill ⟨2027, 4, 1⟩ .suspendedMoveToWarehouse (1 / 10) 0 = .value 0 ∧
    refill ⟨2027, 4, 1⟩ .exitFromSuspension 0 (1 / 10) = .blocked (.conflict 44801 439) ∧
    refill ⟨2027, 4, 1⟩ (.partialNaturalLoss 1 0 .noSuspicion) (1 / 10) 0 = .blocked (.outOfScope 439168) ∧
    [HarmonizedOperation.smallWineProducerSaleToWarehouse (some true), .smallWineProducerCommercialSale,
     .vesselAircraftFuelNonEU, .energyOfferedOrUsedAsFuel, .naturalGasGridCapacityMaintenance,
     .electricitySelfConsumption, .coalCokeDeliveryInRO].all (fun relOp =>
      let warehouse := NonHarmonizedOperation.romanianWarehouseArt448_1 relOp
      refill ⟨2027, 4, 1⟩ relOp (1 / 10) 0 == .blocked (.conflict 44801 439) &&
      evalNonHarmonizedExciseLei ⟨2027, 4, 1⟩ warehouse .heatedTobaccoCn2404_11_00 1 ==
        .blocked (.conflict 44801 439) &&
      evalNonHarmonizedPaymentDeadline ⟨2027, 4, 1⟩ warehouse == .blocked (.conflict 44801 439)) = true := by
  decide +kernel

theorem title8_combined_operations_verified :
    evalEnergyExciseUnitRate {
      evalDate := ⟨2026, 5, 1⟩
      product := .dieselPer1000L
      cpiEvidence := none
      dieselMarket := .domesticStandard none
    } = .value {
      annexBaseRateLei := (280429 : Rat) / 100
      effectiveUnitRateLei := (250429 : Rat) / 100
      isCpiFrozen := true
      isCpiIndexed := false
    } ∧
    evalTravelerPersonalLimit {
      fromEuMemberState := false
      isOccasionalPersonalTransport := true
      item := .chewingTobacco 100
    } = .blocked (.outOfScope 448301) ∧
    evalTravelerPersonalLimit {
      fromEuMemberState := true
      isOccasionalPersonalTransport := true
      item := .heatedTobacco 300 500
    } = .blocked (.disputed 448302) ∧
    evalTravelerPersonalLimit {
      fromEuMemberState := true
      isOccasionalPersonalTransport := true
      item := .heatedTobacco 250 800
    } = .value true ∧
    evalWarehousePermitStatus {
      evalDay := ymd 2026 5 1
      permit := .initialPending (ymd 2026 5 10)
      matchesSiteAndProduct := true
      isEnergyFuelOrAlcoholSubjectToOug89 := none
      reapplicationFiledInWindow := none
      coveredByArtVPara4Exception := none
      reapplicationStillPending := none
    } = .blocked (.conflict 36501 36501) ∧
    evalMixedVapingRefillExcise {
      evalDate := ⟨2026, 2, 1⟩
      operation := .icaInRO
      liquidMl := 10
      heatedTobaccoKg := (1 : Rat) / 100
      substituteKg := 0
      stampsOnTobaccoLei := 0
    } = .blocked (.outOfScope 439165) ∧
    evalMixedVapingRefillExcise {
      evalDate := ⟨2026, 3, 1⟩
      operation := .icaInRO
      liquidMl := 10
      heatedTobaccoKg := 0
      substituteKg := 0
      stampsOnTobaccoLei := 0
    } = .blocked (.conflict 439165 439165) ∧
    -- Invalid calendar dates (e.g. February 30) are rejected in both wrappers
    evalEnergyExciseUnitRate {
      evalDate := ⟨2026, 2, 30⟩
      product := .dieselPer1000L
      cpiEvidence := none
      dieselMarket := .domesticStandard none
    } = .blocked (.outOfScope 1) ∧
    evalMixedVapingRefillExcise {
      evalDate := ⟨2026, 2, 30⟩
      operation := .icaInRO
      liquidMl := 10
      heatedTobaccoKg := (1 : Rat) / 100
      substituteKg := 0
      stampsOnTobaccoLei := 0
    } = .blocked (.outOfScope 1) ∧
    -- Art. 342(3) deflation (CPI factor < 1): base rate preserved and isCpiIndexed = false
    evalEnergyExciseUnitRate {
      evalDate := ⟨2028, 5, 1⟩
      product := .electricityCommercialPerMWh
      cpiEvidence := some ⟨2027, (99 : Rat) / 100⟩
      dieselMarket := .otherDiesel
    } = .value {
      annexBaseRateLei := (237 : Rat) / 100
      effectiveUnitRateLei := (237 : Rat) / 100
      isCpiFrozen := false
      isCpiIndexed := false
    } ∧
    -- Control: positive CPI factor (>= 1) applies indexation and reports isCpiIndexed = true
    evalEnergyExciseUnitRate {
      evalDate := ⟨2028, 5, 1⟩
      product := .electricityCommercialPerMWh
      cpiEvidence := some ⟨2027, (105 : Rat) / 100⟩
      dieselMarket := .otherDiesel
    } = .value {
      annexBaseRateLei := (237 : Rat) / 100
      effectiveUnitRateLei := (249 : Rat) / 100
      isCpiFrozen := false
      isCpiIndexed := true
    } ∧
    -- 2027: electricity by the September 2025 factor (OUG 54/2026 Art. 10(2)), diesel at the Annex 1 level (Art. 342(1^12))
    evalEnergyExciseUnitRate {
      evalDate := ⟨2027, 5, 1⟩
      product := .electricityCommercialPerMWh
      cpiEvidence := none
      dieselMarket := .otherDiesel
    } = .value {
      annexBaseRateLei := (237 : Rat) / 100
      effectiveUnitRateLei := (384 : Rat) / 100
      isCpiFrozen := false
      isCpiIndexed := true
    } ∧
    evalEnergyExciseUnitRate {
      evalDate := ⟨2027, 5, 1⟩
      product := .dieselPer1000L
      cpiEvidence := none
      dieselMarket := .otherDiesel
    } = .value {
      annexBaseRateLei := (280429 : Rat) / 100
      effectiveUnitRateLei := (280429 : Rat) / 100
      isCpiFrozen := true
      isCpiIndexed := false
    } := by
  decide +kernel

theorem titleVIII_missing_facts_checks :
    (evalArt345MayDispatch ⟨2026, 4, 1⟩ .ethylAlcohol .registeredConsignee 1000 none
      = .blocked (.missing [
          FactKey.inputFact "proof_opt_transferred_lei" [],
          FactKey.inputFact "proof_opt_credited_to_treasury" [],
          FactKey.inputFact "proof_opt_available_before_dispatch" []])) ∧
    (evalEnergyExciseUnitRate {
      evalDate := ⟨2026, 5, 1⟩, product := .dieselPer1000L, cpiEvidence := none, dieselMarket := .unknown
    } = .blocked (.missing [FactKey.inputFact "facts_diesel_market" []])) ∧
    (evalReliefCeilingLei ⟨.returnedToWarehouseArt400_4, none, some true, 100, 0, 100, 0⟩ .refund
      = .blocked (.missing [FactKey.inputFact "c_eligible" []])) ∧
    (evalOperatorGuaranteeLei ⟨2026, 4, 1⟩ .fiscalWarehouse none false none none none
      = .blocked (.missing [FactKey.inputFact "is_high_risk_opt" []])) ∧
    (evalNonHarmonizedExciseLei ⟨2026, 4, 1⟩ .icaInRO (.sugarBeverage none 10 false) 10
      = .blocked (.missing [FactKey.inputFact "prod_sugar_beverage_has_added_sugar" []])) := by
  decide +kernel

end RoFiscal.Articles.TitleVIII
