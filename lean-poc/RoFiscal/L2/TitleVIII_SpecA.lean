-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title VIII (Excises & Special Taxes, Arts. 335-452).
-- ABOUTME: Formalizes harmonized excises (alcohol, tobacco, energy, electricity), non-harmonized excises (incl. sugar drinks), exemptions, warehouses, and guarantees with exact Rat arithmetic and kernel-verified SHA-256 citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T09
import RoFiscal.L1.Resolve

namespace RoFiscal.L2.TitleVIII_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `fiscal_code_official.json`)

Every operational Title VIII statutory node (`Arts. 335–448^3`, `T09.tree`) formalized in this
module is pinned below and kernel-verified fresh against `RoFiscal.Generated.CF.T09.tree`
(`legislatie.just.ro` 2026 consolidated text reflecting `Legea 141/2025`, `OUG 68/2025`,
`OUG 89/2025`, `OUG 13/2026`, `OUG 24/2026`, and `Legea 204/2026`).
-/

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
  { art := 34000, para := 1101, textSha := 0x2fec424b2b9ada9184262c02a88d674c009c1d7f8b9f82941905d687a03f60b4 }, -- Art. 340(11^1)
  { art := 34000, para := 1102, textSha := 0xa25eec34d2c325edf48b5cd90fc5092f1a2bb01d0dd7022898933d975452e17c }, -- Art. 340(11^2)
  { art := 34000, para := 1200, textSha := 0x94a7e0799ac3432c696469fc7e159dbeaf0cd7e1179fe8793a4f3413bc23e7df }, -- Art. 340(12)
  { art := 34000, para := 1300, textSha := 0xa218b4c2de0f728fe4365646acbe8133ae125eddfeb07655c86e3e025a87c958 }, -- Art. 340(13)
  { art := 34000, para := 1400, textSha := 0xa3d25937126fce13ae35c55f2fe2e89ddab3fbad1574aa7700e141b054d0875b }, -- Art. 340(14)
  { art := 34100, para :=  100, textSha := 0xb2937baf5370fdcc3a5c6c0b08f1ee54c32e2481dafce0b97f7b2725b6110ce0 }, -- Art. 341(1)
  { art := 34100, para :=  200, textSha := 0xf98d312b778000561f7b095cbb27e4c70e6a1972587876dcc4a2044132934fb9 }, -- Art. 341(2)
  -- Excise levels, calculation, payment deadlines, declarations, guarantees (Arts. 342-348)
  { art := 34200, para :=  100, textSha := 0x60f84c665e1c7776e7c5af9ac61a5bf4138e0f54f27350b8322d06e26d6dc9a3 }, -- Art. 342(1)
  { art := 34200, para :=  101, textSha := 0x8020400e654f7b001a6eabc19ecd253a49873072bf54862bfa5484b519952694 }, -- Art. 342(1^1)
  { art := 34200, para :=  102, textSha := 0xfac985ea53e583f129930ebd575cab8cc72864ce141d09f44e0a966b436bcd1a }, -- Art. 342(1^2)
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
  { art := 36200, para :=  600, textSha := 0x6373203e2c4c941abdf8024d72462c4b1a447c880d8511868c30c19d03b04dda }, -- Art. 362(6)
  { art := 36200, para :=  700, textSha := 0xe0a5ed74dfd58bdf8063fb6f59fd1b6e8b5508caff3dd67901c54fb11e51c0f5 }, -- Art. 362(7)
  { art := 36200, para :=  800, textSha := 0x7f365ca617c60776a9348d6a54c1214cee01e7ee19ae9d6089565e1159fdd3b7 }, -- Art. 362(8)
  { art := 36200, para :=  900, textSha := 0x8520726fc2cb132bc2c557371134c9ea46f1de7d901be3755edbe79d802e8287 }, -- Art. 362(9)
  { art := 36400, para :=  100, textSha := 0x60ae9d5feef0c1befa9e978d1ebcf640a3c99c5f311fb23bc400af24f170b47c }, -- Art. 364(1)
  { art := 36500, para :=  100, textSha := 0x555f9ab008fe2fceb5d07b34b99f4d08ba6125ea9bad83077e74a358a41f1dbc }, -- Art. 365(1)
  { art := 36500, para :=  200, textSha := 0xc8344fec09cbd0910dee8d16746ba83820a774932ad899abca275dd7869e40f8 }, -- Art. 365(2)
  { art := 36500, para :=  600, textSha := 0x12a7a2be3c93cbe9712f32481417b8a98bc5f93fff2f8b9cb89fdabaf2c48eb3 }, -- Art. 365(6)
  { art := 36500, para :=  700, textSha := 0x5cd96f38ece424889e7055f9650a2a23c22fd4e96dcda948f6774e3e44dabf01 }, -- Art. 365(7)
  { art := 36500, para :=  800, textSha := 0x89a84abfcf5fee2933e413efaa4d1d459b83cfa0b5d27710490d81628a67e0de }, -- Art. 365(8)
  { art := 36700, para :=  100, textSha := 0xe4579c1aa3255a929ff087999de75879c6c0c7d898dbd849ac04eb925610b759 }, -- Art. 367(1)
  { art := 36700, para :=  101, textSha := 0x2802f3ed5b58e624f1d4c3db71589abf51e142c2ee67181ebeee87ba5a387dcf }, -- Art. 367(1^1)
  { art := 36700, para :=  102, textSha := 0x8d64e4bb2c6286d1d3aa3e7e12db51c365650411c2d3fa41675814f3883961bd }, -- Art. 367(1^2)
  { art := 36700, para :=  103, textSha := 0x3b029cb6fb4c7a5657d6aaf9eec729f0afeda33494cc6f897adcbd0d9229d1dc }, -- Art. 367(1^3)
  { art := 36700, para :=  105, textSha := 0xfaa89b71b8b962ae75346251b3af11e6e66f3c6e6b40daabe47ebf4b047798e0 }, -- Art. 367(1^5)
  { art := 36700, para :=  700, textSha := 0x1ec6ab1e510b2d8795cd9a8702ea708c9913a5294f60f20070ada557701bea46 }, -- Art. 367(7)
  { art := 36700, para :=  800, textSha := 0x1d31e14b5ab3122672cb603461daf7f6fb79816c6a4d0bc82ce4b2e665be11a4 }, -- Art. 367(8)
  -- Exemptions, Restitutions, Movement & Payment Delay (Arts. 394-401, 433)
  { art := 39400, para :=  100, textSha := 0x08df06f699ea7e5790f5f775bbc4b6cdcb8618d4587e411bdc0520fda61f3f45 }, -- Art. 394(1)
  { art := 39500, para :=  100, textSha := 0x545bef53e50992492d1d7336378490630a1f2d82d9275984ba446c5abe202648 }, -- Art. 395(1)
  { art := 39500, para :=  700, textSha := 0xab074fad21a362da0f215fcbea9d6f76b256073311edd4b3116e3584e0a5c9df }, -- Art. 395(7)
  { art := 39600, para :=  100, textSha := 0xb171b33636c1a593d6ef8e96b685a1d8d1e9f280981c74a8dadd56bc8d264be4 }, -- Art. 396(1)
  { art := 39600, para :=  200, textSha := 0x0924b74bee1192f904505997bd6d73b51a305a2d30ffb3af6af5138b1b4cd2a7 }, -- Art. 396(2)
  { art := 39700, para :=  100, textSha := 0x456e91e33543eb29eef5ffaa63e723ed7a6f1c4cfd7ab59f88eb51fe4140439e }, -- Art. 397(1)
  { art := 39800, para :=  100, textSha := 0xe9fe883805c1abc885a5f150e9fb8cef930f3ac4222a647cce6d4a3c0ba2888a }, -- Art. 398(1)
  { art := 39900, para :=  100, textSha := 0xbd822ab055fee4dc65a5ae6689d5da0d0c889621236af4bfd75e10f84c10447d }, -- Art. 399(1)
  { art := 40000, para :=  100, textSha := 0xfb8e374c84aaa97192b7a54ad1f152155a3b45c988459c77ae330c90d0341ffa }, -- Art. 400(1)
  { art := 40000, para :=  200, textSha := 0xf780a0efcf89cf56723b6bd4ca47750a0046ebe5e02cbdf9db6a2d2cfa0a393a }, -- Art. 400(2)
  { art := 40000, para :=  300, textSha := 0x34a5fb4bfbde42a7acc2307a7d84d5c85f4d14275f5e7ec447a0b69a5e24c577 }, -- Art. 400(3)
  { art := 40000, para :=  400, textSha := 0xbf8e04577f98b6a28e2fd9b74dda0f3e2ee3385c862414943190308230328605 }, -- Art. 400(4)
  { art := 40000, para :=  500, textSha := 0x389fe68152d8ba2971c1863ecae0c87522bb08fa72e2863ec2179f008442b788 }, -- Art. 400(5)
  { art := 40100, para :=  100, textSha := 0xfe6286886ff5747bf1ac994041e61c465415058c467a66803888965ba7fa9ce6 }, -- Art. 401(1)
  { art := 40100, para :=  200, textSha := 0xebc26ffed3a4e8e912a1d278a4a1144f86a51cee2a58ae5bc187d94c93aa3fa8 }, -- Art. 401(2)
  { art := 40100, para :=  300, textSha := 0x371c5ba1d73380338736c879d5c76b275cd56969c9db69a4c9bec15b86cb5ff6 }, -- Art. 401(3)
  { art := 40100, para :=  600, textSha := 0x24ce1363bb7395e73649bc884542f77299acdfb1815cdce77e08a7895a99765b }, -- Art. 401(6)
  { art := 40100, para :=  700, textSha := 0x2742f5c480877ad55e93086e8c21890cdba66dd54126a7b4b89c29f143dacede }, -- Art. 401(7)
  { art := 40100, para :=  800, textSha := 0x5677fe97424a853ed8c79cab32b920850cf92e282395db1421e5468c664bf964 }, -- Art. 401(8)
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
  { art := 44801, para :=  400, textSha := 0x6926c26d217111cf661ed854bef7ebe99cfe28db7a7bd6cff5029f75072484ce }, -- Art. 448^1(4)
  { art := 44802, para :=  100, textSha := 0x7add6b90cbe019425288c3cd7fe6634dd5422b53989614ba4bd82e51ff1172a0 }, -- Art. 448^2(1)
  { art := 44802, para :=  200, textSha := 0xe9615b116b37e26dcfff091b1b34df2339e35dda3e8f6e55085ee39798a2b05a }, -- Art. 448^2(2)
  { art := 44803, para :=  100, textSha := 0x25cbf7a2db97d4adc23b433dadbbdc0e8def7222f353883b683605f5bb31eeda }, -- Art. 448^3(1)
  { art := 44803, para :=  200, textSha := 0xa0f62f221dcc565d04006a231c7f2ec29a70224c4a1aeca6a9ee8a40bc94db79 }, -- Art. 448^3(2)
  { art := 44803, para :=  500, textSha := 0x9eb06e4e17b4a983e22432ab0d7fb0e1f081fcd08a725095cf3115f11c32f79a }, -- Art. 448^3(5)
  { art := 44803, para :=  600, textSha := 0x5bee9c2cb2d3d69d845f15b3f56f98d3b076bf4548aacee7fb278057a0a53932 }  -- Art. 448^3(6)
]

/-- Executable uniqueness checker for `(Desig × Desig)` citation keys. -/
private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Exact count of pinned active Title VIII statutory nodes (208 nodes across 46 articles). -/
theorem titleVIII_cites_count : titleVIII_cites.length = 208 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 208 pinned Title VIII citations is live,
    unrepealed, and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T09.tree`,
    with zero duplicate `(art, para)` keys! -/
theorem titleVIII_cites_fresh :
    titleVIII_cites.all (RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T09.tree) = true ∧
    uniqueCiteKeys (titleVIII_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned Title VIII SHA-256 digest immediately fails `citeFresh`. -/
theorem titleVIII_cites_fresh_catches_mutation :
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 43900, para := 200, textSha := 99999 } = false := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers, `Art. 342(4)` Rounding, & Typed Excise Blockers
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Clamped nonnegative rational. -/
def ratNonneg (x : Rat) : Rat :=
  ratMax 0 x

/-- Nonnegative helper for `Art. 342(4)` 2-decimal half-up rounding (`q ≥ 0`). -/
private def roundArt342_4PosTwoDecimals (q : Rat) : Rat :=
  let scaled := q * 100
  let d : Int := (scaled.den : Int)
  let intPart : Int := scaled.num / d
  let rem : Int := scaled.num % d
  let roundedCents : Int := if 2 * rem < d then intPart else intPart + 1
  (roundedCents : Rat) / 100

/-- `Art. 342(4)`: CPI-indexed excise levels in lei are rounded to 2 decimals half-up
    (third decimal `< 5` rounds down, `≥ 5` rounds up). Returns exact lei as `Rat` (multiple of `1/100`). -/
def roundArt342_4TwoDecimals (q : Rat) : Rat :=
  if 0 ≤ q then roundArt342_4PosTwoDecimals q
  else -(roundArt342_4PosTwoDecimals (-q))

/-- Typed statutory blocker identifiers for Title VIII evaluations returning `Verdict`. -/
def blockerMissingSpecificExciseMFOrder : Blocker :=
  .missing [.transitionalAct 34305]

def blockerMissingRetailPriceDeclared : Blocker :=
  .missing [.transitionalAct 34308]

def blockerMissing15CDensityConversion : Blocker :=
  .missing [.transitionalAct 34207]

def blockerMissingSmallProducerEUCert : Blocker :=
  .missing [.transitionalAct 34217]

def blockerMissingPlattsCrisisReduction : Blocker :=
  .missing [.transitionalAct 1622026]

def blockerProductNotInEffectBeforeDate : Blocker :=
  .outOfScope 4390207

/-- Excise tariff column in Annex 1 / Annex 2 (`2024`, `2025`, `2026`). -/
inductive ExciseScheduleYear where
  | y2024
  | y2025
  | y2026
deriving DecidableEq, Repr

/-- Applicable Annex 1 schedule year for **alcohol and energy products** (`Art. 342(1), (1^8), (1^9)`
    & `Legea 141/2025 Art. II pct. 49` effective `2025-08-01` and `2026-01-01`). -/
def alcoholEnergyScheduleYear (exigDay : Day) : ExciseScheduleYear :=
  if exigDay < ymd 2025 8 1 then .y2024
  else if exigDay < ymd 2026 1 1 then .y2025
  else .y2026

/-- Applicable Annex 1 (tobacco) and Annex 2 (non-harmonized) schedule year (`Art. 342(2)` and `Art. 442(1)`:
    rates apply starting **April 1** of each year!). -/
def april1ScheduleYear (exigDay : Day) : ExciseScheduleYear :=
  if exigDay < ymd 2025 4 1 then .y2024
  else if exigDay < ymd 2026 4 1 then .y2025
  else .y2026

/-!
## 3. Chargeable Event, Release for Consumption & Payment Deadlines (`Arts. 338–341`, `345–346`, `433`)
-/

/-- Harmonized excise movement / operation event classification (`Arts. 338–340`, `342(20)–(21)`, `356–358`). -/
inductive HarmonizedOperation where
  | exitFromSuspension                         -- Art. 340(1)(a)
  | holdingOutsideSuspensionUnpaid             -- Art. 340(1)(b)
  | productionOutsideSuspension                -- Art. 340(1)(c)
  | importOutsideSuspension                    -- Art. 340(1)(d)
  | importImmediateSuspension                  -- Art. 340(1)(d) exception -> NOT released
  | warehouseUseNonRawMaterial                 -- Art. 340(1)(e)
  | commercialHoldingEUReleased                -- Art. 340(2)
  | misuseOfExemptProduct                      -- Art. 340(4)
  | energyOfferedOrUsedAsFuel                  -- Art. 340(5)
  | warehouseRevokedOrAnnulled                 -- Art. 340(6)
  | warehouseExpiredNoRenewal                  -- Art. 340(7)
  | suspendedMoveToWarehouse                   -- Art. 340(9)(a) -> NOT released
  | suspendedMoveToEURegisteredConsignee       -- Art. 340(9)(b) -> NOT released
  | suspendedExportOutsideEU                   -- Art. 340(9)(c) -> NOT released
  | totalDestructionForceMajeure               -- Art. 340(10) -> NOT released
  | partialNaturalLoss (lossQty threshold : Rat) (suspectedFraud : Bool) -- Art. 340(11^1)-(11^2)
  | vesselAircraftFuelNonEU                    -- Art. 340(12) assimilated to export -> NOT released
  | smallWineProducerCommercialSale            -- Art. 342(20)
  | smallWineProducerSaleToWarehouse           -- Art. 342(21) -> NOT released
  | naturalGasSupplyToFinalConsumer            -- Art. 356(1)
  | naturalGasSelfConsumption                  -- Art. 356(1^1)
  | naturalGasGridCapacityMaintenance          -- Art. 356(4) -> NOT chargeable event
  | coalCokeDeliveryInRO                       -- Art. 357
  | electricitySupplyToFinalConsumer           -- Art. 358(2)
  | electricitySelfConsumption                 -- Art. 358(3)
  | electricityGridOrGenMaintenance            -- Art. 358(4) -> NOT chargeable event
  | distanceSaleReceipt                        -- Art. 417(2)
deriving DecidableEq, Repr

/-- Whether a harmonized operation constitutes chargeable release for consumption (`Arts. 338–340`,
    `342(20)–(21)`, `356–358`), and the taxable quantity (for partial losses under `Art. 340(11^1)–(11^2)`,
    only the excess over the common partial-loss threshold is released unless fraud is suspected!). -/
def isReleaseForConsumption (op : HarmonizedOperation) : Bool :=
  match op with
  | .importImmediateSuspension
  | .suspendedMoveToWarehouse
  | .suspendedMoveToEURegisteredConsignee
  | .suspendedExportOutsideEU
  | .totalDestructionForceMajeure
  | .vesselAircraftFuelNonEU
  | .smallWineProducerSaleToWarehouse
  | .naturalGasGridCapacityMaintenance
  | .electricityGridOrGenMaintenance => false
  | .partialNaturalLoss lossQty threshold suspectedFraud =>
      if suspectedFraud then decide (0 < lossQty)
      else decide (threshold < lossQty)
  | _ => true

/-- Taxable quantity released for consumption under `Art. 340(11^1)–(11^2)` partial-loss rules
    and `Art. 340(9)–(12)` non-release exclusions. -/
def taxableReleasedQty (op : HarmonizedOperation) (grossQty : Rat) : Rat :=
  match op with
  | .importImmediateSuspension
  | .suspendedMoveToWarehouse
  | .suspendedMoveToEURegisteredConsignee
  | .suspendedExportOutsideEU
  | .totalDestructionForceMajeure
  | .vesselAircraftFuelNonEU
  | .smallWineProducerSaleToWarehouse
  | .naturalGasGridCapacityMaintenance
  | .electricityGridOrGenMaintenance => 0
  | .partialNaturalLoss lossQty threshold suspectedFraud =>
      if suspectedFraud then ratNonneg lossQty
      else ratNonneg (lossQty - threshold)
  | _ => ratNonneg grossQty

/-- `Art. 340(13)–(14)` cigarette anti-forestalling cap: during the 3-month controlled period
    prior to an excise increase announced ≥ 3 months in advance, monthly releases may not exceed
    `110%` of the prior 12-month monthly average. -/
def cigaretteForestallingCap (prior12MonthAvgQty : Rat) : Rat :=
  prior12MonthAvgQty * ((110 : Rat) / 100)

def exceedsCigaretteForestallingCap (announcedAtLeast3MonthsAhead : Bool)
    (inControlled3MonthPeriod : Bool) (prior12MonthAvgQty monthlyReleaseQty : Rat) : Bool :=
  if announcedAtLeast3MonthsAhead && inControlled3MonthPeriod then
    decide (cigaretteForestallingCap prior12MonthAvgQty < monthlyReleaseQty)
  else
    false

/-- Compute the 25th day of the calendar month immediately following `(year, month)`
    (handles December → January 25 of `year + 1`). -/
def nextMonthDay25 (year : Int) (month : Nat) : Day :=
  if month == 12 then ymd (year + 1) 1 25
  else ymd year (month + 1) 25

/-- Harmonized excise payment timing regime (`Art. 345(1)–(3^5)`). -/
inductive PaymentDeadlineKind where
  | day25NextMonth (dueDay : Day)                  -- Art. 345(1), Art. 345(2)(a)
  | atCustomsImportDeclaration (importDay : Day)   -- Art. 345(2)(b)
  | within5DaysOfExigibilitate (dueDay : Day)      -- Art. 345(2)(c) -> Art. 340(4)-(7)
  | nextBusinessDayAfterDeclaration                -- Art. 345(2)(d) -> Art. 340(1)(b)-(c)
  | nextBusinessDayAfterReceipt                    -- Art. 345(2)(e) -> Art. 417(2)
  | advancePaymentBeforeDelivery                   -- Art. 345(3), (3^1), (3^2), (3^3), (3^5)
  | smallProducerExcessJan15 (dueDay : Day)        -- Arts. 349(5), 350(5), 351(10), 353(8)
  | notPayable                                     -- Non-release / suspended / export
deriving DecidableEq, Repr

/-- Product families subject to `Art. 345(3)` / `(3^2)` / `(3^5)` mandatory advance payment before delivery. -/
inductive AdvancePayProductClass where
  | beer
  | stillWine
  | sparklingWine
  | ciderHidromelForestFruit         -- Annex 1 pct. 3.1.1, 3.1.2, 3.1.3, 3.2.1 (excluded from Art. 345(3)!)
  | otherFermentedBeverages
  | intermediateProducts
  | ethylAlcohol
  | manufacturedTobacco              -- Art. 354(1)
  | motorFuelsArt355_3_a_e           -- Petrol, diesel, kerosene, LPG
  | otherEnergyOrElectricity         -- Heavy fuel oil, natural gas, coal, electricity
deriving DecidableEq, Repr

/-- Whether `Art. 345(3)`, `(3^2)`, or `(3^5)` requires advance payment of excise BEFORE delivery/movement. -/
def requiresAdvancePaymentBeforeDelivery (prod : AdvancePayProductClass)
    (fromRegisteredConsignee : Bool) (newWarehouseWithinFirst36Months : Bool) : Bool :=
  match prod with
  | .sparklingWine | .otherFermentedBeverages | .intermediateProducts
  | .ethylAlcohol | .motorFuelsArt355_3_a_e => true
  | .manufacturedTobacco => fromRegisteredConsignee || newWarehouseWithinFirst36Months
  | .beer | .stillWine | .ciderHidromelForestFruit | .otherEnergyOrElectricity => false

/-- Complete harmonized payment deadline selector (`Art. 345(1)–(3^5)`). -/
def evalHarmonizedPaymentDeadline (op : HarmonizedOperation) (prod : AdvancePayProductClass)
    (exigYear : Int) (exigMonth : Nat) (exigDay : Day)
    (fromRegisteredConsignee : Bool) (newWarehouseWithinFirst36Months : Bool) : PaymentDeadlineKind :=
  if !isReleaseForConsumption op then .notPayable
  else match op with
  | .importOutsideSuspension => .atCustomsImportDeclaration exigDay
  | .misuseOfExemptProduct | .energyOfferedOrUsedAsFuel
  | .warehouseRevokedOrAnnulled | .warehouseExpiredNoRenewal =>
      .within5DaysOfExigibilitate (exigDay + 5)
  | .holdingOutsideSuspensionUnpaid | .productionOutsideSuspension =>
      .nextBusinessDayAfterDeclaration
  | .distanceSaleReceipt => .nextBusinessDayAfterReceipt
  | .naturalGasSupplyToFinalConsumer | .naturalGasSelfConsumption
  | .electricitySupplyToFinalConsumer | .electricitySelfConsumption =>
      .day25NextMonth (nextMonthDay25 exigYear exigMonth)
  | _ =>
      if requiresAdvancePaymentBeforeDelivery prod fromRegisteredConsignee newWarehouseWithinFirst36Months then
        .advancePaymentBeforeDelivery
      else
        .day25NextMonth (nextMonthDay25 exigYear exigMonth)

/-- `Art. 346(4)` & `Art. 445(c)`: Annual excise settlement return (`decont privind accizele`) deadline:
    April 30 of the year following the reporting year. -/
def annualExciseReturnDeadline (reportingYear : Int) : Day :=
  ymd (reportingYear + 1) 4 30

/-- `Arts. 349(5), 350(5), 351(10), 353(8)`: Small independent producer excess-volume settlement
    is established on December 31 of the excess year and paid by **January 15** of the following year. -/
def smallProducerExcessPaymentDeadline (excessYear : Int) : Day :=
  ymd (excessYear + 1) 1 15

/-- `Art. 433`: Payment delay exceeding **15 days** past the legal deadline triggers suspension of authorization. -/
def triggersAuthSuspensionArt433 (daysLate : Nat) : Bool :=
  decide (15 < daysLate)

/-!
## 4. Harmonized Excises — Alcohol & Alcoholic Beverages (`Arts. 342(1^1)–(1^11)`, `349–353`, `397`, Annex 1)
-/

/-- Statutory small independent producer annual quantitative caps (`Art. 342(1^2)` & `Art. 353(2)`). -/
def smallBreweryMaxHl : Rat := 200000
def smallWineProducerMaxHl : Rat := 1000
def smallFermentedProducerMaxHl : Rat := 15000
def smallIntermediateProducerMaxHl : Rat := 250
def smallDistilleryMaxHlPureAlcohol : Rat := 10

/-- Statutory household personal-consumption exemption caps (`Art. 342(1^6)` and `Art. 342(1^10)`). -/
def householdFruitAlcoholExemptLiters : Rat := 50
def householdTraditionalBevExemptLiters : Rat := 200

/-- Alcohol product classification per `Arts. 349–353` and Annex 1 pct. 1–5. -/
inductive AlcoholProductKind where
  | beer (platoDegrees : Rat)                      -- Art. 349: NC 2203 or mix NC 2206, > 0.5% vol; unit hl/Plato
  | stillWine                                      -- Art. 350(1)(a): Annex 1 pct. 2.1; unit hl
  | sparklingWine                                  -- Art. 350(1)(b): Annex 1 pct. 2.2; unit hl
  | fermentedStillGeneral                          -- Art. 351(1)(a): Annex 1 pct. 3.1; unit hl
  | fermentedStillCiderHidromelBerries             -- Art. 351(1^2),(3),(4): Annex 1 pct. 3.1.1-3.1.3 (< 8.5% vol); unit hl
  | fermentedSparklingGeneral                      -- Art. 351(1)(b): Annex 1 pct. 3.2; unit hl
  | fermentedSparklingCider                        -- Art. 351(1^2),(5): Annex 1 pct. 3.2.1 (≥ 3 bar, < 8.5% vol); unit hl
  | intermediateProduct                            -- Art. 352: > 1.2% and ≤ 22% vol; Annex 1 pct. 4; unit hl
  | ethylAlcohol (abvPercent : Rat)                -- Art. 353: > 1.2% (NC 2207/2208) or > 22%; unit hl pure alcohol
deriving DecidableEq, Repr

/-- `Art. 397(1)` statutory exemptions for ethyl alcohol and alcoholic products. -/
inductive AlcoholExemptionArt397 where
  | none
  | completelyDenatured                            -- Art. 397(1)(a)
  | industrialDenaturedNonHuman                    -- Art. 397(1)(b)
  | vinegarNC2209                                  -- Art. 397(1)(c)
  | medicines                                      -- Art. 397(1)(d)
  | foodAromasMax1_2Vol (aromaAbvPct : Rat)        -- Art. 397(1)(e): ≤ 1.2% vol
  | hospitalPharmacyMedical                        -- Art. 397(1)(f)
  | chocolateFoodstuff (litersPurePer100kg : Rat)  -- Art. 397(1)(g): ≤ 8.5 L pure / 100 kg
  | otherFoodstuff (litersPurePer100kg : Rat)      -- Art. 397(1)(g): ≤ 5 L pure / 100 kg
  | manufacturingZeroFinalAlcohol                  -- Art. 397(1)(h)
  | scientificAnalysisSample                       -- Art. 397(1)(i)
deriving DecidableEq, Repr

def isAlcoholExemptArt397 : AlcoholExemptionArt397 → Bool
  | .none => false
  | .foodAromasMax1_2Vol abv => decide (abv ≤ (12 : Rat) / 10)
  | .chocolateFoodstuff lp => decide (lp ≤ (85 : Rat) / 10)
  | .otherFoodstuff lp => decide (lp ≤ 5)
  | _ => true

/-- Small independent producer / small distillery facts (`Art. 342(1^1)–(1^4), (17)–(18)`, `Arts. 349–353`). -/
structure SmallProducerFacts where
  isLegallyEconomicallyIndependent : Bool          -- Art. 336 pct. 16^1 / Art. 353(2)
  producesSingleAlcoholCategory : Bool             -- Art. 342(1^1)(b), 349(7), 350(7), 351(12), 353(9)
  annualProductionQty : Rat                        -- hl of product (or hl pure alcohol for distilleries)
  contractDistilledHouseholdPureHl : Rat := 0      -- Art. 353(2): excluded from distillery's 10 hl cap!
  fromAnotherEUMemberState : Bool := false
  hasValidEUCertificateInDoc : Bool := true        -- Art. 342(17)-(18)
deriving DecidableEq, Repr

/-- Exact statutory Annex 1 standard alcohol rate (lei per statutory U.M.: hl/Plato, hl, or hl pure alcohol),
    updated per `Legea 141/2025` (effective `2025-08-01` and `2026-01-01`). -/
def standardAlcoholRate (yr : ExciseScheduleYear) (kind : AlcoholProductKind) : Rat :=
  match yr, kind with
  -- 1. Beer (lei / hl / 1 degree Plato)
  | .y2024, .beer _ => (462 : Rat) / 100
  | .y2025, .beer _ => (530 : Rat) / 100
  | .y2026, .beer _ => (583 : Rat) / 100
  -- 2.1 Still wine (lei / hl) — jumped from 0 in 2024 to 10 (2025-08-01) and 11 (2026-01-01) via Legea 141/2025!
  | .y2024, .stillWine => 0
  | .y2025, .stillWine => 10
  | .y2026, .stillWine => 11
  -- 2.2 Sparkling wine (lei / hl)
  | .y2024, .sparklingWine => (6634 : Rat) / 100
  | .y2025, .sparklingWine => (7619 : Rat) / 100
  | .y2026, .sparklingWine => (8381 : Rat) / 100
  -- 3.1 Fermented still general (lei / hl)
  | .y2024, .fermentedStillGeneral => (55558 : Rat) / 100
  | .y2025, .fermentedStillGeneral => (63803 : Rat) / 100
  | .y2026, .fermentedStillGeneral => (70183 : Rat) / 100
  -- 3.1.1 / 3.1.2 / 3.1.3 Cider, hidromel, forest-fruit fermented (< 8.5% vol)
  | .y2024, .fermentedStillCiderHidromelBerries => 0
  | .y2025, .fermentedStillCiderHidromelBerries => 10
  | .y2026, .fermentedStillCiderHidromelBerries => 11
  -- 3.2 Fermented sparkling general (lei / hl)
  | .y2024, .fermentedSparklingGeneral => (6634 : Rat) / 100
  | .y2025, .fermentedSparklingGeneral => (7619 : Rat) / 100
  | .y2026, .fermentedSparklingGeneral => (8381 : Rat) / 100
  -- 3.2.1 Sparkling apple/pear cider (< 8.5% vol)
  | .y2024, .fermentedSparklingCider => 0
  | .y2025, .fermentedSparklingCider => 10
  | .y2026, .fermentedSparklingCider => 11
  -- 4. Intermediate products (lei / hl)
  | .y2024, .intermediateProduct => (55558 : Rat) / 100
  | .y2025, .intermediateProduct => (63803 : Rat) / 100
  | .y2026, .intermediateProduct => (70183 : Rat) / 100
  -- 5. Ethyl alcohol (lei / hl pure alcohol)
  | .y2024, .ethylAlcohol _ => (462975 : Rat) / 100
  | .y2025, .ethylAlcohol _ => (531681 : Rat) / 100
  | .y2026, .ethylAlcohol _ => (584849 : Rat) / 100

/-- Exact statutory Annex 1 reduced rate for small independent breweries (`pct. 1.1`) and small distilleries
    (`pct. 5.1`), plus the `50%` reduction under `Art. 342(1^1)` for small independent producers of sparkling
    wine (`≤ 1,000 hl`) and other fermented beverages (`≤ 15,000 hl`). -/
def smallProducerReducedRate (yr : ExciseScheduleYear) (kind : AlcoholProductKind) : Rat :=
  match yr, kind with
  | .y2024, .beer _ => (254 : Rat) / 100
  | .y2025, .beer _ => (292 : Rat) / 100
  | .y2026, .beer _ => (321 : Rat) / 100
  | .y2024, .ethylAlcohol _ => (231487 : Rat) / 100
  | .y2025, .ethylAlcohol _ => (265839 : Rat) / 100
  | .y2026, .ethylAlcohol _ => (292423 : Rat) / 100
  | _, .sparklingWine => standardAlcoholRate yr .sparklingWine / 2
  | _, .fermentedStillGeneral => standardAlcoholRate yr .fermentedStillGeneral / 2
  | _, .fermentedStillCiderHidromelBerries => standardAlcoholRate yr .fermentedStillCiderHidromelBerries / 2
  | _, .fermentedSparklingGeneral => standardAlcoholRate yr .fermentedSparklingGeneral / 2
  | _, .fermentedSparklingCider => standardAlcoholRate yr .fermentedSparklingCider / 2
  | _, other => standardAlcoholRate yr other

/-- Whether a producer qualifies for the reduced small-producer rate under `Art. 342(1^1)–(1^2)` / `Art. 353(2)`.
    Note: for small distilleries (`Art. 353(2)`), contract-distilled fruit alcohol within individuals'
    50 L `Art. 342(1^6)` exemption is EXCLUDED from the 10 hl pure-alcohol cap! -/
def qualifiesForSmallProducerRate (kind : AlcoholProductKind) (sp : SmallProducerFacts) : Bool :=
  if !sp.isLegallyEconomicallyIndependent || !sp.producesSingleAlcoholCategory then false
  else if sp.fromAnotherEUMemberState && !sp.hasValidEUCertificateInDoc then false
  else match kind with
  | .beer _ => decide (sp.annualProductionQty ≤ smallBreweryMaxHl)
  | .sparklingWine => decide (sp.annualProductionQty ≤ smallWineProducerMaxHl)
  | .fermentedStillGeneral | .fermentedStillCiderHidromelBerries
  | .fermentedSparklingGeneral | .fermentedSparklingCider =>
      decide (sp.annualProductionQty ≤ smallFermentedProducerMaxHl)
  | .ethylAlcohol _ =>
      let countedPureHl := ratNonneg (sp.annualProductionQty - sp.contractDistilledHouseholdPureHl)
      decide (countedPureHl ≤ smallDistilleryMaxHlPureAlcohol)
  | .stillWine | .intermediateProduct => false

/-- Effective alcohol unit rate (lei / U.M.) combining Annex 1 standard vs small-producer reduced rate. -/
def effectiveAlcoholUnitRate (exigDay : Day) (kind : AlcoholProductKind)
    (spOpt : Option SmallProducerFacts) : Rat :=
  let yr := alcoholEnergyScheduleYear exigDay
  match spOpt with
  | none => standardAlcoholRate yr kind
  | some sp =>
      if qualifiesForSmallProducerRate kind sp then smallProducerReducedRate yr kind
      else standardAlcoholRate yr kind

/-- Household personal consumption regime (`Art. 342(1^5), (1^6), (1^10)`).
    Verbatim 2026 law:
    - `Art. 342(1^5)`: Home-made beer, wine, and other fermented drinks for own/family/guests (NO sale) -> 100% exempt.
    - `Art. 342(1^6)`: Fruit alcohol up to **50 liters/year** (own fruit from owned land, simple registered still
      or authorized distillery, NO sale) -> **100% exempt** regardless of ABV (note: replaces pre-2022 50% rule!).
    - `Art. 342(1^10)` (eff. `2026-10-25`, `Legea 204/2026`): Traditional alcoholic beverages up to **200 liters/year**
      per household registered in Registrul agricol (NO sale) -> **100% exempt**. -/
inductive HouseholdConsumptionClaim where
  | commercial
  | homeBrewBeerWineFermented (noSale : Bool)
  | ownFruitAlcohol (noSale : Bool) (ownFruitAndRegisteredStillOrDistillery : Bool) (annualLitersProduced : Rat)
  | traditionalAgricolHousehold (noSale : Bool) (inRegistrulAgricol : Bool) (annualLitersProduced : Rat)
deriving DecidableEq, Repr

/-- Exact alcohol excise computation in lei (`Art. 342`, `Art. 343(1)`, `Arts. 349–353`, `Art. 397`,
    `HG 1/2016 pct. 5(1)(a)–(c)`):
    - Beer: `A = Plato * rate * hl`
    - Wine / fermented / intermediate: `A = rate * hl`
    - Ethyl alcohol: `A = (ABV / 100) * rate * hl`
    Short-circuits to `0` for non-release/export (`Art. 340(9)`), `Art. 397` exemptions, and `Art. 342(1^5)/(1^6)/(1^10)`
    household allowances (taxing only the excess above 50 L / 200 L where applicable!). -/
def evalAlcoholExciseLei (exigDay : Day) (op : HarmonizedOperation) (kind : AlcoholProductKind)
    (qtyHl : Rat) (spOpt : Option SmallProducerFacts)
    (ex397 : AlcoholExemptionArt397) (hh : HouseholdConsumptionClaim) : Verdict Rat :=
  if !isReleaseForConsumption op then .value 0
  else if isAlcoholExemptArt397 ex397 then .value 0
  else
    let releasedHl := taxableReleasedQty op qtyHl
    match hh with
    | .homeBrewBeerWineFermented true =>
        match kind with
        | .beer _ | .stillWine | .sparklingWine
        | .fermentedStillGeneral | .fermentedStillCiderHidromelBerries
        | .fermentedSparklingGeneral | .fermentedSparklingCider => .value 0
        | _ =>
            let r := effectiveAlcoholUnitRate exigDay kind spOpt
            match kind with
            | .ethylAlcohol abv => .value ((abv / 100) * r * releasedHl)
            | _ => .value (r * releasedHl)
    | .ownFruitAlcohol true true annualLiters =>
        -- Art. 342(1^6): 50 liters/year exempt regardless of ABV; only excess liters are taxed!
        let excessLiters := ratNonneg (annualLiters - householdFruitAlcoholExemptLiters)
        let taxableHl := ratMin releasedHl (excessLiters / 100)
        let r := effectiveAlcoholUnitRate exigDay kind spOpt
        match kind with
        | .ethylAlcohol abv => .value ((abv / 100) * r * taxableHl)
        | .beer plato => .value (plato * r * taxableHl)
        | _ => .value (r * taxableHl)
    | .traditionalAgricolHousehold true true annualLiters =>
        if exigDay < ymd 2026 10 25 then
          let r := effectiveAlcoholUnitRate exigDay kind spOpt
          match kind with
          | .ethylAlcohol abv => .value ((abv / 100) * r * releasedHl)
          | .beer plato => .value (plato * r * releasedHl)
          | _ => .value (r * releasedHl)
        else
          let excessLiters := ratNonneg (annualLiters - householdTraditionalBevExemptLiters)
          let taxableHl := ratMin releasedHl (excessLiters / 100)
          let r := effectiveAlcoholUnitRate exigDay kind spOpt
          match kind with
          | .ethylAlcohol abv => .value ((abv / 100) * r * taxableHl)
          | .beer plato => .value (plato * r * releasedHl)
          | _ => .value (r * taxableHl)
    | _ =>
        let r := effectiveAlcoholUnitRate exigDay kind spOpt
        match kind with
        | .beer plato => .value (plato * r * releasedHl)
        | .ethylAlcohol abv => .value ((abv / 100) * r * releasedHl)
        | _ => .value (r * releasedHl)

/-- `Arts. 349(4), 350(4), 351(9), 353(6)`: Year-end clawback when a small producer exceeds its
    declared annual threshold — standard rate applied to the excess above the cap! -/
def evalSmallProducerExcessClawbackLei (exigDay : Day) (kind : AlcoholProductKind)
    (actualAnnualQty : Rat) (platoOrAbvOpt : Rat := 1) : Rat :=
  let yr := alcoholEnergyScheduleYear exigDay
  let stdRate := standardAlcoholRate yr kind
  match kind with
  | .beer _ =>
      let excessHl := ratNonneg (actualAnnualQty - smallBreweryMaxHl)
      platoOrAbvOpt * stdRate * excessHl
  | .sparklingWine =>
      let excessHl := ratNonneg (actualAnnualQty - smallWineProducerMaxHl)
      stdRate * excessHl
  | .fermentedStillGeneral | .fermentedStillCiderHidromelBerries
  | .fermentedSparklingGeneral | .fermentedSparklingCider =>
      let excessHl := ratNonneg (actualAnnualQty - smallFermentedProducerMaxHl)
      stdRate * excessHl
  | .ethylAlcohol _ =>
      -- actualAnnualQty is in hl pure alcohol (Art. 353(6))
      let excessPureHl := ratNonneg (actualAnnualQty - smallDistilleryMaxHlPureAlcohol)
      stdRate * excessPureHl
  | _ => 0

/-!
## 5. Harmonized Excises — Tobacco & Cigarettes (`Arts. 342(2)`, `343(2)–(11)`, `354`, `398`, Annex 1)
-/

/-- `Art. 354(7)`: Tobacco roll length multiplier (length in millimeters, excluding filter/mouthpiece):
    `≤ 80 mm` → 1 cigarette; `(80, 110]` → 2 cigarettes; `(110, 140]` → 3 cigarettes; each +30 mm adds 1. -/
def cigaretteLengthMultiplier (lengthMmExclFilter : Nat) : Nat :=
  if lengthMmExclFilter ≤ 80 then 1
  else 1 + (lengthMmExclFilter - 80 + 29) / 30

/-- `Art. 343(4)`: Statutory ad valorem percentage on retail selling price of cigarettes:
    - `2022-08-01 .. 2023-03-31`: `13%`
    - `2023-04-01 .. 2024-03-31`: `12%`
    - `2024-04-01 .. 2025-03-31`: `11%`
    - `≥ 2025-04-01`: `10%` -/
def cigaretteAdValoremRate (exigDay : Day) : Rat :=
  if exigDay < ymd 2023 4 1 then (13 : Rat) / 100
  else if exigDay < ymd 2024 4 1 then (12 : Rat) / 100
  else if exigDay < ymd 2025 4 1 then (11 : Rat) / 100
  else (10 : Rat) / 100

/-- Annex 1 pct. 6 (`Art. 342(2)` effective April 1): statutory total excise floor (`acciza totala`)
    in lei per 1,000 cigarettes.
    IMPORTANT VERBATIM FINDING: `Art. 343(3)` (old 97% rule) and `Art. 342(11)–(13)` were REPEALED
    on `2019-01-01`. Under LIVE `Art. 343(6)`, the minimum excise floor is **100%** of Annex 1 total excise! -/
def cigaretteTotalExciseFloorPer1000 (exigDay : Day) : Rat :=
  match april1ScheduleYear exigDay with
  | .y2024 => (67292 : Rat) / 100
  | .y2025 => (70347 : Rat) / 100
  | .y2026 => (71897 : Rat) / 100

/-- Statutory WAP-based specific excise calibration (`Art. 343(5)`):
    `K1 = totalExciseFloor - adValoremRate * WAP_per_1000`. -/
def calibratedSpecificExcisePer1000 (exigDay : Day) (wapPer1000 : Rat) : Rat :=
  cigaretteTotalExciseFloorPer1000 exigDay - cigaretteAdValoremRate exigDay * wapPer1000

/-- Exact `Art. 343(2) & (6)` cigarette excise per 1,000 cigarettes:
    `max(specificPer1000 + adValoremRate * rspPer1000, totalExciseFloorPer1000)`. -/
def cigaretteExcisePer1000Core (exigDay : Day) (specificPer1000 rspPer1000 : Rat) : Rat :=
  let raw := specificPer1000 + cigaretteAdValoremRate exigDay * rspPer1000
  ratMax raw (cigaretteTotalExciseFloorPer1000 exigDay)

/-- Full cigarette excise evaluation (`Art. 343(2)–(9)`, `Art. 354(6)–(7)`, `Art. 398(1)`).
    - Short-circuits to `0` for non-release/export (`Art. 340(9)`), scientific/quality testing (`Art. 398(1)`),
      and non-tobacco medical products (`Art. 354(6)`).
    - For confiscated cigarettes with unidentifiable retail price (`HG 1/2016 pct. 5(9)`), applies
      the Annex 1 total excise floor directly.
    - Blocks cleanly via `Verdict.blocked` when the annual MF specific-excise order (`Art. 343(5)`) or
      declared retail price (`Art. 343(8)–(9)`) is missing! -/
structure CigaretteFacts where
  thousandsReleased : Rat                          -- Q1: quantity in thousands of sticks (before length multiplier)
  rollLengthMmExclFilter : Nat := 80               -- Art. 354(7) length multiplier
  specificPer1000Opt : Option Rat                  -- K1 from MF order (Art. 343(5))
  declaredRspPer1000Opt : Option Rat               -- Retail selling price per 1,000 sticks (Art. 343(8))
  isConfiscatedUnknownRsp : Bool := false          -- HG 1/2016 pct. 5(9)
  isNonTobaccoMedical : Bool := false              -- Art. 354(6)
  isScientificQualityTest : Bool := false          -- Art. 398(1)
deriving DecidableEq, Repr

def evalCigaretteExciseLei (exigDay : Day) (op : HarmonizedOperation) (f : CigaretteFacts) : Verdict Rat :=
  if !isReleaseForConsumption op || f.isNonTobaccoMedical || f.isScientificQualityTest then
    .value 0
  else
    let mult : Rat := (cigaretteLengthMultiplier f.rollLengthMmExclFilter : Rat)
    let effThousands := taxableReleasedQty op f.thousandsReleased * mult
    if f.isConfiscatedUnknownRsp then
      .value (effThousands * cigaretteTotalExciseFloorPer1000 exigDay)
    else match f.specificPer1000Opt, f.declaredRspPer1000Opt with
    | none, _ => .blocked blockerMissingSpecificExciseMFOrder
    | some _, none => .blocked blockerMissingRetailPriceDeclared
    | some k1, some rsp =>
        .value (effThousands * cigaretteExcisePer1000Core exigDay k1 rsp)

/-- Other manufactured tobacco (`Art. 354(1)(b)–(c)` & Annex 1 pct. 7–9, effective April 1). -/
inductive OtherTobaccoKind where
  | cigarsAndCigarillos   -- Annex 1 pct. 7: lei / 1,000 pcs
  | fineCutRollingTobacco -- Annex 1 pct. 8: lei / kg
  | otherSmokingTobacco   -- Annex 1 pct. 9: lei / kg
deriving DecidableEq, Repr

def otherTobaccoRate (exigDay : Day) (_kind : OtherTobaccoKind) : Rat :=
  match april1ScheduleYear exigDay with
  | .y2024 => (59125 : Rat) / 100
  | .y2025 => 620
  | .y2026 => 634

def evalOtherTobaccoExciseLei (exigDay : Day) (op : HarmonizedOperation)
    (kind : OtherTobaccoKind) (qty : Rat)
    (isNonTobaccoMedical : Bool := false) (isScientificTest : Bool := false) : Verdict Rat :=
  if !isReleaseForConsumption op || isNonTobaccoMedical || isScientificTest then
    .value 0
  else
    .value (taxableReleasedQty op qty * otherTobaccoRate exigDay kind)

/-!
## 6. Harmonized Excises — Energy Products & Electricity (`Arts. 355–358`, `394`, `399`, Annex 1, `OUG 24/2026`)
-/

/-- Energy & electricity product categories and statutory measurement units (Annex 1 pct. 10–18). -/
inductive EnergyProductKind where
  | leadedPetrolPer1000L                           -- Annex 1 pct. 10 (1,000 l at 15°C)
  | leadedPetrolPerTonne                           -- Annex 1 pct. 10 (tonne)
  | unleadedPetrolPer1000L                         -- Annex 1 pct. 11 (1,000 l at 15°C)
  | unleadedPetrolPerTonne                         -- Annex 1 pct. 11 (tonne)
  | dieselPer1000L                                 -- Annex 1 pct. 12 (1,000 l at 15°C)
  | dieselPerTonne                                 -- Annex 1 pct. 12 (tonne)
  | heavyFuelOilCommercialPerTonne                 -- Annex 1 pct. 13.1 (tonne)
  | heavyFuelOilNonCommercialPerTonne              -- Annex 1 pct. 13.2 (tonne)
  | heavyFuelOilUsedAsMotorFuelPerTonne            -- Art. 355(5): assimilated to diesel!
  | lpgMotorFuelPerTonne                           -- Annex 1 pct. 14.1 (tonne)
  | lpgHeatingPerTonne                             -- Annex 1 pct. 14.2 (tonne)
  | lpgHouseholdCylinder (cylinderKg : Rat)        -- Annex 1 pct. 14.3 & footnote `*`: ≤ 12.5 kg -> 0!
  | naturalGasMotorFuelPerGJ                       -- Annex 1 pct. 15.1 (GJ)
  | naturalGasHeatingCommercialPerGJ               -- Annex 1 pct. 15.2.1 (GJ)
  | naturalGasHeatingNonCommercialPerGJ            -- Annex 1 pct. 15.2.2 (GJ)
  | keroseneMotorPer1000L                          -- Annex 1 pct. 16.1 (1,000 l)
  | keroseneMotorPerTonne                          -- Annex 1 pct. 16.1 (tonne)
  | keroseneHeatingPer1000L                        -- Annex 1 pct. 16.2 (1,000 l)
  | keroseneHeatingPerTonne                        -- Annex 1 pct. 16.2 (tonne)
  | keroseneNaturalPersonFuel                      -- Annex 1 footnote `**`: NOT excised!
  | coalCokeCommercialPerGJ                        -- Annex 1 pct. 17.1 (GJ)
  | coalCokeNonCommercialPerGJ                     -- Annex 1 pct. 17.2 (GJ)
  | electricityCommercialPerMWh                    -- Annex 1 pct. 18.1 (MWh)
  | electricityNonCommercialPerMWh                 -- Annex 1 pct. 18.2 (MWh)
deriving DecidableEq, Repr

/-- `Art. 394(1)` out-of-scope exceptions for energy products and electricity. -/
inductive EnergyExceptionArt394 where
  | none
  | woodCharcoalNC4401_4402                        -- Art. 394(1)(1)
  | nonMotorNonHeatingUse                          -- Art. 394(1)(2)(a)
  | dualUseOrChemicalMetallurgical                 -- Art. 394(1)(2)(b)
  | electricityChemicalElectrolyticMetallurgical   -- Art. 394(1)(2)(c)
  | electricityOver50PctProductCost (elecCost totalProductCost : Rat) -- Art. 394(1)(2)(d): > 50%!
  | mineralogicalProcesses                         -- Art. 394(1)(2)(e)
deriving DecidableEq, Repr

def isEnergyOutOfScopeArt394 : EnergyExceptionArt394 → Bool
  | .none => false
  | .electricityOver50PctProductCost elecCost totalCost =>
      decide (0 < totalCost) && decide (totalCost < 2 * elecCost)
  | _ => true

/-- `Art. 399(1)` statutory exemptions for energy products and electricity. -/
inductive EnergyExemptionArt399 where
  | none
  | aviationFuel (isPrivatePleasureFlying : Bool)          -- Art. 399(1)(a): commercial exempt, private taxed!
  | maritimeInlandNavFuel (isPrivatePleasureCraft : Bool)  -- Art. 399(1)(b): commercial/fishing exempt, private taxed!
  | onboardVesselElectricity                               -- Art. 399(1)(b)
  | electricityGenerationOrCHP                             -- Art. 399(1)(c)-(d)
  | householdOrCharityGasCoalSolid                         -- Art. 399(1)(e)
  | aircraftVesselMfgTestMaintOrDredging                   -- Art. 399(1)(f)-(g)
  | furnaceChemicalReductionAdditive                       -- Art. 399(1)(h)
  | standardVehicleFuelTank                                -- Art. 399(1)(i)
  | humanitarianAidFromStateReserve                        -- Art. 399(1)(j)
  | hospitalSchoolWorshipHeating                           -- Art. 399(1)(k)
  | biomassBiocarburant                                    -- Art. 399(1)(l)
  | renewableElectricity                                   -- Art. 399(1)(m)
  | smallOrOffGridElectricity (installedPowerKW : Rat)     -- Art. 399(1)(n): < 250 kW exempt!
deriving DecidableEq, Repr

def isEnergyExemptArt399 : EnergyExemptionArt399 → Bool
  | .none => false
  | .aviationFuel isPrivate => !isPrivate
  | .maritimeInlandNavFuel isPrivate => !isPrivate
  | .smallOrOffGridElectricity kw => decide (kw < 250)
  | _ => true

/-- Helper: diesel rate per tonne (used by both Annex 1 pct. 12 and `Art. 355(5)` motor-use heavy fuel oil). -/
def dieselTonneRate (exigDay : Day) (inOug24CrisisPeriod : Bool := false) : Rat :=
  match alcoholEnergyScheduleYear exigDay with
  | .y2024 => (179653 : Rat) / 100
  | .y2025 => (301704 : Rat) / 100
  | .y2026 =>
      if inOug24CrisisPeriod && ymd 2026 4 7 ≤ exigDay then (296370 : Rat) / 100
      else (331874 : Rat) / 100

/-- Exact Annex 1 statutory energy/electricity rate (lei / U.M.), including `Legea 141/2025` (2025/2026)
    and `OUG 24/2026 Art. 1` temporary petroleum-crisis diesel reduction (`2026-04-07`:
    `2,804.29 → 2,504.29 lei/1,000 l`, `3,318.74 → 2,963.70 lei/tonne`). -/
def energyUnitRate (exigDay : Day) (kind : EnergyProductKind) (inOug24CrisisPeriod : Bool := false) : Rat :=
  let yr := alcoholEnergyScheduleYear exigDay
  match yr, kind with
  -- 10. Leaded petrol
  | .y2024, .leadedPetrolPerTonne => (253017 : Rat) / 100
  | .y2025, .leadedPetrolPerTonne => (424909 : Rat) / 100
  | .y2026, .leadedPetrolPerTonne => 4674
  | .y2024, .leadedPetrolPer1000L => (194823 : Rat) / 100
  | .y2025, .leadedPetrolPer1000L => (327180 : Rat) / 100
  | .y2026, .leadedPetrolPer1000L => (359898 : Rat) / 100
  -- 11. Unleaded petrol
  | .y2024, .unleadedPetrolPerTonne => (215113 : Rat) / 100
  | .y2025, .unleadedPetrolPerTonne => (361254 : Rat) / 100
  | .y2026, .unleadedPetrolPerTonne => (397379 : Rat) / 100
  | .y2024, .unleadedPetrolPer1000L => (165636 : Rat) / 100
  | .y2025, .unleadedPetrolPer1000L => (278164 : Rat) / 100
  | .y2026, .unleadedPetrolPer1000L => (305980 : Rat) / 100
  -- 12. Diesel (with OUG 24/2026 crisis override from 2026-04-07)
  | _, .dieselPerTonne => dieselTonneRate exigDay inOug24CrisisPeriod
  | .y2024, .dieselPer1000L => (151804 : Rat) / 100
  | .y2025, .dieselPer1000L => (254935 : Rat) / 100
  | .y2026, .dieselPer1000L =>
      if inOug24CrisisPeriod && ymd 2026 4 7 ≤ exigDay then (250429 : Rat) / 100
      else (280429 : Rat) / 100
  -- 13. Heavy fuel oil (Art. 355(5): motor use assimilated to diesel)
  | _, .heavyFuelOilCommercialPerTonne => (7107 : Rat) / 100
  | _, .heavyFuelOilNonCommercialPerTonne => (7107 : Rat) / 100
  | _, .heavyFuelOilUsedAsMotorFuelPerTonne => dieselTonneRate exigDay inOug24CrisisPeriod
  -- 14. LPG (footnote `*`: household cylinders ≤ 12.5 kg -> 0.00; larger cylinders taxed as heating LPG!)
  | _, .lpgMotorFuelPerTonne => (60770 : Rat) / 100
  | _, .lpgHeatingPerTonne => (53776 : Rat) / 100
  | _, .lpgHouseholdCylinder kg =>
      if kg ≤ (125 : Rat) / 10 then 0 else (53776 : Rat) / 100
  -- 15. Natural gas (GJ)
  | _, .naturalGasMotorFuelPerGJ => (1232 : Rat) / 100
  | _, .naturalGasHeatingCommercialPerGJ => (81 : Rat) / 100
  | _, .naturalGasHeatingNonCommercialPerGJ => (152 : Rat) / 100
  -- 16. Kerosene (footnote `**`: natural persons' fuel -> 0)
  | _, .keroseneMotorPerTonne => (264092 : Rat) / 100
  | _, .keroseneMotorPer1000L => (211273 : Rat) / 100
  | _, .keroseneHeatingPerTonne => (222635 : Rat) / 100
  | _, .keroseneHeatingPer1000L => (178107 : Rat) / 100
  | _, .keroseneNaturalPersonFuel => 0
  -- 17. Coal and coke (GJ)
  | _, .coalCokeCommercialPerGJ => (71 : Rat) / 100
  | _, .coalCokeNonCommercialPerGJ => (142 : Rat) / 100
  -- 18. Electricity (MWh)
  | _, .electricityCommercialPerMWh => (237 : Rat) / 100
  | _, .electricityNonCommercialPerMWh => (474 : Rat) / 100

/-- Whether a volumetric energy product requires temperature correction to `+15°C` (`Art. 342(7)`, `Art. 345(8)`). -/
def requires15CVolumeMeasurement : EnergyProductKind → Bool
  | .leadedPetrolPer1000L | .unleadedPetrolPer1000L | .dieselPer1000L
  | .keroseneMotorPer1000L | .keroseneHeatingPer1000L => true
  | _ => false

/-- Complete harmonized energy & electricity excise evaluation (`Arts. 355–358`, `394`, `399`).
    Short-circuits to `0` for non-release/export, `Art. 394` out-of-scope uses, and `Art. 399` exemptions!
    Blocks if volumetric fuel measurement was NOT converted to `+15°C` (`Art. 342(7)`). -/
def evalEnergyExciseLei (exigDay : Day) (op : HarmonizedOperation)
    (kind : EnergyProductKind) (qty : Rat) (measuredAt15C : Bool)
    (ex394 : EnergyExceptionArt394) (ex399 : EnergyExemptionArt399)
    (inOug24CrisisPeriod : Bool := false) : Verdict Rat :=
  if !isReleaseForConsumption op || isEnergyOutOfScopeArt394 ex394 || isEnergyExemptArt399 ex399 then
    .value 0
  else if requires15CVolumeMeasurement kind && !measuredAt15C then
    .blocked blockerMissing15CDensityConversion
  else
    .value (taxableReleasedQty op qty * energyUnitRate exigDay kind inOug24CrisisPeriod)

/-- `Art. 342(9)–(10)` commercial road-transport diesel refund eligibility:
    freight vehicles with GVW `≥ 7.5 tonnes`, or `M2/M3` regular/occasional passenger transport
    (excluding local public transport). -/
inductive CommercialDieselVehicleKind where
  | roadFreight (maxAuthorizedWeightTonnes : Rat)
  | passengerM2M3 (isLocalPublicTransport : Bool)
  | otherVehicle
deriving DecidableEq, Repr

def eligibleForCommercialDieselRefundArt342_9 : CommercialDieselVehicleKind → Bool
  | .roadFreight tonnes => decide ((75 : Rat) / 10 ≤ tonnes)
  | .passengerM2M3 isLocal => !isLocal
  | .otherVehicle => false

/-- `Art. 400(3) & (5)` / `Art. 448^2(2)` restitution cap: restitution for exported, intra-EU delivered,
    returned, or withdrawn products can NEVER exceed the excise actually paid to the state budget! -/
def cappedExciseRestitution (exciseComputedForExportedQty actualExcisePaidToBudget : Rat) : Rat :=
  ratMin (ratNonneg exciseComputedForExportedQty) (ratNonneg actualExcisePaidToBudget)

/-!
## 7. Non-Harmonized Excises (`Cap. II, Arts. 439–448^3`, Annex 2)
-/

/-- All 7 statutory non-harmonized product categories of `Art. 439(2)(a)–(g)`. -/
inductive NonHarmonizedProductKind where
  | heatedTobaccoNC2404_11_00                      -- Art. 439(2)(a): lei / kg tobacco
  | nicotineOrNonNicotineLiquid                    -- Art. 439(2)(b): lei / ml
  | tobaccoSubstituteInhalation                    -- Art. 439(2)(c): lei / kg
  | sugarBeverage (hasAddedSugar : Bool)
      (totalSugarGramsPer100ml : Rat)
      (isRestaurantOrConsumerAdded : Bool := false) -- Art. 439(2)(d)-(e), (4) & HG 1/2016 pct. 165(2)-(3): lei / hl
  | oralNicotinePouchesNC2404_91_90                -- Art. 439(2)(f) & Art. 442(6): lei / kg solid substrate
  | chewingOrNasalTobaccoNC2403_99_10_00           -- Art. 439(2)(g): lei / kg (added 2025-12-15, OUG 68/2025)
deriving DecidableEq, Repr

/-- Sugar-sweetened beverage bracket classification per verbatim `Art. 439(2)(d)–(e)` & `(4)`:
    - No added sugar OR `totalSugar < 5 g/100 ml` OR restaurant/catering/consumer-added -> **exempt (`0`)**
    - `5 g/100 ml ≤ totalSugar ≤ 8 g/100 ml` -> **lower bracket (`lit. d`)**: `40` (2024), `44` (2025), `48.4` (2026) `lei/hl`
    - `totalSugar > 8 g/100 ml` -> **upper bracket (`lit. e`)**: `60` (2024), `66` (2025), `72.6` (2026) `lei/hl` -/
inductive SugarDrinkBracket where
  | exempt
  | bracket5to8g   -- Art. 439(2)(d): 5 g - 8 g / 100 ml inclusive
  | bracketOver8g  -- Art. 439(2)(e): > 8 g / 100 ml
deriving DecidableEq, Repr

def classifySugarDrinkBracket (hasAddedSugar : Bool) (totalSugarGramsPer100ml : Rat)
    (isRestaurantOrConsumerAdded : Bool := false) : SugarDrinkBracket :=
  if !hasAddedSugar || isRestaurantOrConsumerAdded then .exempt
  else if totalSugarGramsPer100ml < 5 then .exempt
  else if totalSugarGramsPer100ml ≤ 8 then .bracket5to8g
  else .bracketOver8g

/-- Exact Annex 2 non-harmonized excise unit rate (lei / U.M.), effective **April 1** each year (`Art. 442(1)`),
    reflecting `Legea 141/2025` and `OUG 68/2025` (eff. `2025-12-15` for chewing/nasal tobacco). -/
def nonHarmonizedUnitRate (exigDay : Day) (kind : NonHarmonizedProductKind) : Verdict Rat :=
  let yr := april1ScheduleYear exigDay
  match kind with
  | .nicotineOrNonNicotineLiquid =>
      match yr with
      | .y2024 => .value ((81 : Rat) / 100)
      | .y2025 => .value ((109 : Rat) / 100)
      | .y2026 => .value ((131 : Rat) / 100)
  | .heatedTobaccoNC2404_11_00 | .tobaccoSubstituteInhalation =>
      match yr with
      | .y2024 => .value ((109493 : Rat) / 100)
      | .y2025 => .value ((117245 : Rat) / 100)
      | .y2026 => .value ((119828 : Rat) / 100)
  | .sugarBeverage hasAdded sugar isRest =>
      match classifySugarDrinkBracket hasAdded sugar isRest, yr with
      | .exempt, _ => .value 0
      | .bracket5to8g, .y2024 => .value 40
      | .bracket5to8g, .y2025 => .value 44
      | .bracket5to8g, .y2026 => .value ((484 : Rat) / 10)
      | .bracketOver8g, .y2024 => .value 60
      | .bracketOver8g, .y2025 => .value 66
      | .bracketOver8g, .y2026 => .value ((726 : Rat) / 10)
  | .oralNicotinePouchesNC2404_91_90 =>
      match yr with
      | .y2024 => .value 115
      | .y2025 => .value ((1205 : Rat) / 10)
      | .y2026 => .value 126
  | .chewingOrNasalTobaccoNC2403_99_10_00 =>
      if exigDay < ymd 2025 12 15 then .blocked blockerProductNotInEffectBeforeDate
      else match yr with
      | .y2024 => .blocked blockerProductNotInEffectBeforeDate
      | .y2025 => .value ((117245 : Rat) / 100)
      | .y2026 => .value ((119828 : Rat) / 100)

/-- Non-harmonized event / destination (`Arts. 440–441`, `443`, `447`, `448^2`). -/
inductive NonHarmonizedOperation where
  | intraEUAcquisitionInRO           -- Art. 441(a) -> pay by 25th of following month (Art. 447(1))
  | importReleaseFreeCirculation     -- Art. 441(b) -> pay on exigibilitate date (Art. 447(2))
  | domesticProductionSaleInRO       -- Art. 441(c) -> pay by 25th of following month (Art. 447(1))
  | directExportOutsideEU            -- Exempt / full restitution (Art. 443(1) / Art. 448^2)
  | intraEUDeliveryToOtherMS         -- Exempt / full restitution (Art. 443(1) / Art. 448^2)
  | returnToSupplierOrMarketWithdraw -- Full restitution (Art. 443(1)-(2))
deriving DecidableEq, Repr

/-- Complete non-harmonized excise evaluation (`Arts. 439–443`, `448^2`), including `Art. 442(5)` stamp-cost
    deduction for heated tobacco (`lit. a`) and chewing/nasal tobacco (`lit. g`). -/
def evalNonHarmonizedExciseLei (exigDay : Day) (op : NonHarmonizedOperation)
    (kind : NonHarmonizedProductKind) (qty : Rat) (stampCostLei : Rat := 0) : Verdict Rat :=
  match op with
  | .directExportOutsideEU | .intraEUDeliveryToOtherMS | .returnToSupplierOrMarketWithdraw =>
      .value 0
  | .intraEUAcquisitionInRO | .importReleaseFreeCirculation | .domesticProductionSaleInRO =>
      match nonHarmonizedUnitRate exigDay kind with
      | .blocked b => .blocked b
      | .ask q y n => .ask q y n
      | .value rate =>
          let gross := ratNonneg qty * rate
          let deductibleStamp :=
            match kind with
            | .heatedTobaccoNC2404_11_00 | .chewingOrNasalTobaccoNC2403_99_10_00 => ratNonneg stampCostLei
            | _ => 0
          .value (ratNonneg (gross - deductibleStamp))

/-- Verbatim `Art. 447(1)–(2)` payment deadline for non-harmonized excises:
    - `Art. 447(1)` (intra-EU acquisition `Art. 441(a)` and domestic sale `Art. 441(c)`):
      by **25th inclusive** of the month following exigibilitate!
    - `Art. 447(2)` (import `Art. 441(b)`): on the date of exigibilitate (customs release).
    - Exports / intra-EU deliveries: not payable. -/
def evalNonHarmonizedPaymentDeadline (op : NonHarmonizedOperation)
    (exigYear : Int) (exigMonth : Nat) (exigDay : Day) : PaymentDeadlineKind :=
  match op with
  | .intraEUAcquisitionInRO | .domesticProductionSaleInRO =>
      .day25NextMonth (nextMonthDay25 exigYear exigMonth)
  | .importReleaseFreeCirculation =>
      .atCustomsImportDeclaration exigDay
  | .directExportOutsideEU | .intraEUDeliveryToOtherMS | .returnToSupplierOrMarketWithdraw =>
      .notPayable

/-- `Art. 448^3` personal-use traveler limits from another EU Member State for `Art. 439(2)(a)` and `(g)`:
    occasional (non-systematic) personal transport within `≤ 250 g` (or `≤ 800 sticks` for heated tobacco)
    is exempt in Romania; exceeding either limit is deemed commercial and excised in Romania! -/
inductive TravelerNonHarmonizedItem where
  | heatedTobacco (grams : Rat) (sticks : Nat)   -- Art. 448^3(5)(a): ≤ 250 g or ≤ 800 sticks
  | chewingTobacco (grams : Rat)                 -- Art. 448^3(5)(b): ≤ 250 g
  | nasalTobacco (grams : Rat)                   -- Art. 448^3(5)(c): ≤ 250 g
deriving DecidableEq, Repr

def isTravelerPersonalUseExemptArt448_3 (isOccasionalPersonalTransport : Bool)
    (item : TravelerNonHarmonizedItem) : Bool :=
  if !isOccasionalPersonalTransport then false
  else match item with
  | .heatedTobacco grams sticks => decide (grams ≤ 250) || decide (sticks ≤ 800)
  | .chewingTobacco grams => decide (grams ≤ 250)
  | .nasalTobacco grams => decide (grams ≤ 250)

/-!
## 8. Fiscal Warehouse Authorization, Guarantees & Suspensive Movement (`Arts. 348`, `362–367`, `401`, `HG 1/2016 pct. 8`)
-/

/-- `Art. 362(2)` exemptions from mandatory fiscal warehouse regime. -/
inductive WarehouseExemptActivity where
  | none
  | personalHouseholdNonCommercial     -- Art. 362(2)(a)
  | smallIndependentStillWineProducer  -- Art. 362(2)(b) (must still register per Art. 362(3))
  | electricityNaturalGasCoalCoke      -- Art. 362(2)(c)
  | customsSuspensiveProcedure         -- Art. 362(9)
deriving DecidableEq, Repr

def requiresFiscalWarehouseArt362 (unpaidExciseActivity : Bool) (ex : WarehouseExemptActivity) : Bool :=
  if !unpaidExciseActivity then false
  else match ex with
  | .none => true
  | _ => false

/-- `Art. 362(6)` exceptions permitting retail sale inside an authorized fiscal warehouse. -/
inductive WarehouseRetailException where
  | none
  | aircraftOrVesselEnergySupply       -- Art. 362(6)(a)
  | tankerOrIntegralContainerDelivery  -- Art. 362(6)(b)
  | art394_1_2ExemptEnergySupply       -- Art. 362(6)(c)
  | wineryCellarBottleSale             -- Art. 362(6)(d)
  | breweryOnsiteBeerSale              -- Art. 362(6)(e)
deriving DecidableEq, Repr

/-- `Art. 364(1)` cumulative conditions for issuing a fiscal warehouse authorization. -/
structure WarehouseAuthApplication where
  isSuspensiveExciseActivity : Bool
  meetsStorageQuarterlyFloor : Bool                -- Art. 364(1)(a) (for storage-only warehouses)
  physicallySecuredAgainstUnpaidExit : Bool        -- Art. 364(1)(b)
  noProhibitedRetailSale : Bool                    -- Art. 364(1)(c) (true if no retail or Art. 362(6) exception)
  cleanCriminalAndCapacityRecord : Bool            -- Art. 364(1)(d)-(e)
  noOverdueAnafObligations : Bool                  -- Art. 364(1)(f)
deriving DecidableEq, Repr

def qualifiesForWarehouseAuthArt364 (app : WarehouseAuthApplication) : Bool :=
  app.isSuspensiveExciseActivity &&
  app.meetsStorageQuarterlyFloor &&
  app.physicallySecuredAgainstUnpaidExit &&
  app.noProhibitedRetailSale &&
  app.cleanCriminalAndCapacityRecord &&
  app.noOverdueAnafObligations

/-- `Art. 365(1), (2)(f), (6), (7)–(8)` statutory authorization timeline constants. -/
def warehouseIssuanceDeadlineDays : Nat := 60
def warehouseValidityYears : Nat := 5
def warehouseReauthNoticeMinDays : Nat := 60

/-- `Art. 365(7)–(8)`: Timely reauthorization request (≥ 60 days before expiry) extends validity
    pending resolution; no tacit approval (`Art. 365(6)`). -/
def warehouseValidityExtendedPendingRenewal (daysBeforeExpiryRequested : Nat) : Bool :=
  decide (warehouseReauthNoticeMinDays ≤ daysBeforeExpiryRequested)

/-- Production-warehouse minimum guarantee categories (`Art. 348(4)` & `HG 1/2016 pct. 8(9)`). -/
inductive ProductionGuaranteeCategory where
  | beerStandard                                   -- 473,801 lei
  | beerSmallBrewery                               -- 236,901 lei
  | beerMicroBreweryMax5kHl                        -- 9,476 lei
  | wineMax5kHl                                    -- 11,845 lei
  | wine5kTo10kHl                                  -- 23,690 lei
  | wineOver10kHl                                  -- 47,380 lei
  | fermentedMax1kHl                               -- 18,952 lei
  | fermented1kTo5kHl                              -- 94,760 lei
  | fermentedOver5kHl                              -- 236,901 lei
  | intermediateMax5kHl                            -- 118,450 lei
  | intermediateOver5kHl                           -- 355,351 lei
  | spiritsMax100HlPure                            -- 23,690 lei
  | spirits101To1kHlPure                           -- 118,450 lei
  | spirits1kTo5kHlPure                            -- 473,801 lei
  | spiritsOver5kHlPure                            -- 1,184,503 lei
  | smallDistillery                                -- 1,185 lei
  | manufacturedTobacco                            -- 4,738,014 lei
  | energyNonLpgMax10kTonnes                       -- 1,184,503 lei
  | energyNonLpg10kTo40kTonnes                     -- 4,738,014 lei
  | energyNonLpgOver40kTonnes                      -- 9,476,027 lei
  | lpgProduction                                  -- 47,380 lei
  | biofuelsExclusive                              -- 23,690 lei
deriving DecidableEq, Repr

/-- Exact statutory minimum production-warehouse guarantee in lei (`HG 1/2016 pct. 8(9)`). -/
def minProductionGuaranteeLei : ProductionGuaranteeCategory → Rat
  | .beerStandard => 473801
  | .beerSmallBrewery => 236901
  | .beerMicroBreweryMax5kHl => 9476
  | .wineMax5kHl => 11845
  | .wine5kTo10kHl => 23690
  | .wineOver10kHl => 47380
  | .fermentedMax1kHl => 18952
  | .fermented1kTo5kHl => 94760
  | .fermentedOver5kHl => 236901
  | .intermediateMax5kHl => 118450
  | .intermediateOver5kHl => 355351
  | .spiritsMax100HlPure => 23690
  | .spirits101To1kHlPure => 118450
  | .spirits1kTo5kHlPure => 473801
  | .spiritsOver5kHlPure => 1184503
  | .smallDistillery => 1185
  | .manufacturedTobacco => 4738014
  | .energyNonLpgMax10kTonnes => 1184503
  | .energyNonLpg10kTo40kTonnes => 4738014
  | .energyNonLpgOver40kTonnes => 9476027
  | .lpgProduction => 47380
  | .biofuelsExclusive => 23690

/-- Exact statutory maximum warehouse guarantee by product macro-group (`HG 1/2016 pct. 8(14)`). -/
def maxWarehouseGuaranteeLei : ProductionGuaranteeCategory → Rat
  | .manufacturedTobacco => 47380137
  | .energyNonLpgMax10kTonnes | .energyNonLpg10kTo40kTonnes
  | .energyNonLpgOver40kTonnes | .lpgProduction | .biofuelsExclusive => 71070206
  | _ => 9476027

/-- Clean-compliance reduction factor on standard 6% guarantee (`HG 1/2016 pct. 8(39), (43)`):
    - `< 24` clean consecutive months: `100%` (no reduction)
    - `24..35` clean consecutive months: `50%` reduction (`× 1/2`)
    - `≥ 36` clean consecutive months: `75%` reduction (`× 1/4`) -/
def guaranteeComplianceMultiplier (cleanConsecutiveMonths : Nat) : Rat :=
  if 36 ≤ cleanConsecutiveMonths then (1 : Rat) / 4
  else if 24 ≤ cleanConsecutiveMonths then (1 : Rat) / 2
  else 1

/-- Standard production-warehouse guarantee (`Art. 348(1),(4)` & `HG 1/2016 pct. 8(5),(9),(14),(39)–(39^1)`):
    base `6%` of annual excise, capped at `maxWarehouseGuaranteeLei`, reduced by 50%/75% for 24/36 clean
    months, and ALWAYS floored at `minProductionGuaranteeLei` (`pct. 8(39^1)`)! -/
def evalStandardProductionGuaranteeLei (cat : ProductionGuaranteeCategory)
    (annualExciseLei : Rat) (cleanConsecutiveMonths : Nat) : Rat :=
  let raw6Pct := ratNonneg annualExciseLei * ((6 : Rat) / 100)
  let capped := ratMin raw6Pct (maxWarehouseGuaranteeLei cat)
  let reduced := capped * guaranteeComplianceMultiplier cleanConsecutiveMonths
  ratMax reduced (minProductionGuaranteeLei cat)

/-- High-fiscal-risk guarantee (`Art. 348(1^1), (1^4)` & `Art. 367(1^3), (1^5)`):
    **120%** of excise on intended shipment/receipt (or `evaluatedPrejudice` if higher).
    Exits high-risk status after **36 consecutive clean months** (`Art. 367(1^5)`). -/
def evalHighRiskGuaranteeLei (shipmentExciseLei : Rat) (evaluatedCriminalPrejudiceLei : Rat := 0) : Rat :=
  ratMax (ratNonneg shipmentExciseLei * ((120 : Rat) / 100)) (ratNonneg evaluatedCriminalPrejudiceLei)

/-- Automatic extension (`de drept`) of excise guarantee over overdue ANAF obligations:
    - High-fiscal-risk operator (`Art. 348(1^3), (1^6)`): **`> 5 days`** overdue!
    - Standard operator (`Art. 348(2)`): **`> 30 days`** overdue! -/
def guaranteeAutoExtendsOverOverdueDebt (isHighFiscalRisk : Bool) (daysOverdue : Nat) : Bool :=
  if isHighFiscalRisk then decide (5 < daysOverdue)
  else decide (30 < daysOverdue)

/-- Non-harmonized operator authorization guarantee (`Art. 444(3)` & `HG 1/2016 pct. 170(4)`): **3%** of annual excise. -/
def evalNonHarmonizedAuthGuaranteeLei (annualExciseLei : Rat) : Rat :=
  ratNonneg annualExciseLei * ((3 : Rat) / 100)

/-- `Art. 401(2)` permissible duty-suspension movement endpoints. -/
inductive SuspensiveOrigin where
  | fiscalWarehouse
  | importPlaceByRegisteredConsignor
deriving DecidableEq, Repr

inductive SuspensiveDestination where
  | anotherFiscalWarehouse             -- Art. 401(2)(a)(1)
  | registeredConsignee                -- Art. 401(2)(a)(2)
  | euExitPlaceExport                  -- Art. 401(2)(a)(3)
  | art395ExemptRecipientOtherMS       -- Art. 401(2)(a)(4)
  | exitCustomsOfficeExternalTransit   -- Art. 401(2)(a)(5)
  | directDeliveryPlaceInRO            -- Art. 401(3)
  | unregisteredRetailShop             -- PROHIBITED under suspension!
deriving DecidableEq, Repr

/-- Whether a movement is permitted under duty suspension (`Art. 401(2)–(3), (6)`), including
    zero-rated excisable products (`Art. 401(6)`). -/
def isPermittedSuspensiveMovement (_orig : SuspensiveOrigin) (dest : SuspensiveDestination)
    (hasValidConsignorAndConsigneeExciseCodes : Bool) : Bool :=
  if !hasValidConsignorAndConsigneeExciseCodes then false
  else match dest with
  | .unregisteredRetailShop => false
  | _ => true

/-!
## 9. Universal Algebraic & Boundary Kernel Theorems
-/

/-! ### 9A. Alcohol & Small Producer Boundary Theorems -/

/-- Exact `Art. 342(1^2)(a)` & `Art. 349` small independent brewery boundary at `200,000 hl`:
    - `200,000 hl` gets reduced 2026 rate `3.21 lei/hl/Plato`
    - `200,001 hl` loses reduced status → standard 2026 rate `5.83 lei/hl/Plato`
    - Multi-category producer (`producesSingleAlcoholCategory = false`, `Art. 349(7)`) loses reduced rate even at `10,000 hl`! -/
theorem art349_small_brewery_200k_boundary :
    effectiveAlcoholUnitRate (ymd 2026 5 1) (.beer 12) (some ⟨true, true, 200000, 0, false, true⟩) = (321 : Rat) / 100 ∧
    effectiveAlcoholUnitRate (ymd 2026 5 1) (.beer 12) (some ⟨true, true, 200001, 0, false, true⟩) = (583 : Rat) / 100 ∧
    effectiveAlcoholUnitRate (ymd 2026 5 1) (.beer 12) (some ⟨true, false, 10000, 0, false, true⟩) = (583 : Rat) / 100 ∧
    evalAlcoholExciseLei (ymd 2026 5 1) .exitFromSuspension (.beer 12) 100
      (some ⟨true, true, 200000, 0, false, true⟩) .none .commercial = .value 3852 := by
  decide +kernel

/-- Exact `Legea 141/2025` Annex 1 still-wine & apple/pear cider rate transition:
    `0 lei/hl` before `2025-08-01` → `10 lei/hl` on `2025-08-01` → `11 lei/hl` on `2026-01-01`! -/
theorem annex1_still_wine_and_cider_legea141_2025_transition :
    standardAlcoholRate (alcoholEnergyScheduleYear (ymd 2025 7 31)) .stillWine = 0 ∧
    standardAlcoholRate (alcoholEnergyScheduleYear (ymd 2025 8 1)) .stillWine = 10 ∧
    standardAlcoholRate (alcoholEnergyScheduleYear (ymd 2026 1 1)) .stillWine = 11 ∧
    standardAlcoholRate (alcoholEnergyScheduleYear (ymd 2025 7 31)) .fermentedStillCiderHidromelBerries = 0 ∧
    standardAlcoholRate (alcoholEnergyScheduleYear (ymd 2025 8 1)) .fermentedStillCiderHidromelBerries = 10 ∧
    standardAlcoholRate (alcoholEnergyScheduleYear (ymd 2026 1 1)) .fermentedStillCiderHidromelBerries = 11 := by
  decide +kernel

/-- Exact `Art. 342(1^1)–(1^2)` `50%` reduction boundaries for small independent sparkling wine (`1,000 hl`)
    and other fermented beverages (`15,000 hl`). -/
theorem art342_small_sparkling_wine_and_fermented_50pct_boundaries :
    effectiveAlcoholUnitRate (ymd 2026 6 1) .sparklingWine (some ⟨true, true, 1000, 0, false, true⟩) = (8381 : Rat) / 200 ∧
    effectiveAlcoholUnitRate (ymd 2026 6 1) .sparklingWine (some ⟨true, true, 1001, 0, false, true⟩) = (8381 : Rat) / 100 ∧
    effectiveAlcoholUnitRate (ymd 2026 6 1) .fermentedStillGeneral (some ⟨true, true, 15000, 0, false, true⟩) = (70183 : Rat) / 200 ∧
    effectiveAlcoholUnitRate (ymd 2026 6 1) .fermentedStillGeneral (some ⟨true, true, 15001, 0, false, true⟩) = (70183 : Rat) / 100 := by
  decide +kernel

/-- Exact `Art. 353(2)` small distillery `10 hl` pure alcohol boundary AND contract-distillation exclusion:
    a distillery producing `12 hl` total pure alcohol of which `2 hl` is contract-distilled for individuals
    within `Art. 342(1^6)` counts only `10 hl` and KEEPS the `2,924.23 lei/hl` reduced rate! -/
theorem art353_2_small_distillery_10hl_and_contract_exclusion :
    effectiveAlcoholUnitRate (ymd 2026 5 1) (.ethylAlcohol 40) (some ⟨true, true, 10, 0, false, true⟩) = (292423 : Rat) / 100 ∧
    effectiveAlcoholUnitRate (ymd 2026 5 1) (.ethylAlcohol 40) (some ⟨true, true, (1001 : Rat) / 100, 0, false, true⟩) = (584849 : Rat) / 100 ∧
    effectiveAlcoholUnitRate (ymd 2026 5 1) (.ethylAlcohol 40) (some ⟨true, true, 12, 2, false, true⟩) = (292423 : Rat) / 100 := by
  decide +kernel

/-- Exact `Art. 342(1^5), (1^6), (1^10)` household personal consumption boundaries:
    - Home-brewed beer/wine (no sale): `0 lei`
    - Fruit alcohol (`Art. 342(1^6)`): `50 L` is 100% exempt (`0 lei`), while `60 L` taxes only the `10 L` (`0.10 hl`) excess!
    - Traditional beverages (`Art. 342(1^10)`, eff. `2026-10-25`): `200 L` exempt on `2026-10-25`, taxed on `2026-10-24`! -/
theorem art342_household_exemptions_50L_and_200L :
    evalAlcoholExciseLei (ymd 2026 9 1) .productionOutsideSuspension (.beer 11) 2 none .none (.homeBrewBeerWineFermented true) = .value 0 ∧
    evalAlcoholExciseLei (ymd 2026 9 1) .productionOutsideSuspension (.ethylAlcohol 50) ((50 : Rat) / 100) none .none (.ownFruitAlcohol true true 50) = .value 0 ∧
    evalAlcoholExciseLei (ymd 2026 9 1) .productionOutsideSuspension (.ethylAlcohol 50) ((60 : Rat) / 100) none .none (.ownFruitAlcohol true true 60) =
      .value ((50 : Rat) / 100 * ((584849 : Rat) / 100) * ((10 : Rat) / 100)) ∧
    evalAlcoholExciseLei (ymd 2026 10 25) .productionOutsideSuspension .stillWine 2 none .none (.traditionalAgricolHousehold true true 200) = .value 0 ∧
    evalAlcoholExciseLei (ymd 2026 10 24) .productionOutsideSuspension .stillWine 2 none .none (.traditionalAgricolHousehold true true 200) = .value 22 := by
  decide +kernel

/-- Exact `Art. 397(1)(g)` foodstuff alcohol concentration thresholds (`8.5 L/100 kg` chocolate vs `5 L/100 kg` other). -/
theorem art397_1_g_foodstuff_alcohol_thresholds :
    isAlcoholExemptArt397 (.chocolateFoodstuff ((85 : Rat) / 10)) = true ∧
    isAlcoholExemptArt397 (.chocolateFoodstuff ((86 : Rat) / 10)) = false ∧
    isAlcoholExemptArt397 (.otherFoodstuff 5) = true ∧
    isAlcoholExemptArt397 (.otherFoodstuff ((51 : Rat) / 10)) = false := by
  decide +kernel

/-- Universal `Art. 342(1^1)` strict benefit theorem: for ANY schedule year, small-producer reduced
    rates are strictly lower than standard rates for beer, sparkling wine, general fermented beverages,
    and ethyl alcohol! -/
theorem small_producer_rate_strictly_below_standard (yr : ExciseScheduleYear) (plato abv : Rat) :
    smallProducerReducedRate yr (.beer plato) < standardAlcoholRate yr (.beer plato) ∧
    smallProducerReducedRate yr .sparklingWine < standardAlcoholRate yr .sparklingWine ∧
    smallProducerReducedRate yr .fermentedStillGeneral < standardAlcoholRate yr .fermentedStillGeneral ∧
    smallProducerReducedRate yr (.ethylAlcohol abv) < standardAlcoholRate yr (.ethylAlcohol abv) := by
  cases yr <;> simp only [smallProducerReducedRate, standardAlcoholRate] <;> decide +kernel

/-- Universal `Art. 342(18)` EU certificate enforcement: a cross-border EU small producer without a
    valid certificate referenced in the administrative document NEVER qualifies for reduced rates. -/
theorem art342_18_eu_missing_cert_denies_reduced_rate (kind : AlcoholProductKind)
    (indep single : Bool) (prod contractHl : Rat) :
    qualifiesForSmallProducerRate kind ⟨indep, single, prod, contractHl, true, false⟩ = false := by
  simp [qualifiesForSmallProducerRate]

/-! ### 9B. Tobacco & Cigarette Algebraic Theorems (`Art. 343`, `Art. 354`) -/

/-- Universal `Art. 343(6)` minimum excise floor invariant: for EVERY date, specific excise `k1`,
    and retail selling price `rsp`, the computed cigarette excise per 1,000 sticks is ALWAYS `≥`
    the statutory Annex 1 total excise floor! -/
theorem art343_6_cigarette_floor_lower_bound (d : Day) (k1 rsp : Rat) :
    cigaretteTotalExciseFloorPer1000 d ≤ cigaretteExcisePer1000Core d k1 rsp := by
  unfold cigaretteExcisePer1000Core ratMax
  dsimp only
  split
  · exact Rat.le_refl
  · grind

/-- Universal monotonicity of `Art. 343(2),(6)` cigarette excise in retail selling price:
    raising the declared retail selling price `rsp1 ≤ rsp2` NEVER decreases excise due! -/
theorem art343_cigarette_excise_monotone_in_rsp (d : Day) (k1 rsp1 rsp2 : Rat) (h : rsp1 ≤ rsp2) :
    cigaretteExcisePer1000Core d k1 rsp1 ≤ cigaretteExcisePer1000Core d k1 rsp2 := by
  have hAdValPos : (0 : Rat) ≤ cigaretteAdValoremRate d := by
    unfold cigaretteAdValoremRate
    split
    · decide +kernel
    · split
      · decide +kernel
      · split <;> decide +kernel
  have hMul : cigaretteAdValoremRate d * rsp1 ≤ cigaretteAdValoremRate d * rsp2 := by
    have hDiff : 0 ≤ rsp2 - rsp1 := by grind
    have hProd : 0 ≤ cigaretteAdValoremRate d * (rsp2 - rsp1) := Rat.mul_nonneg hAdValPos hDiff
    grind
  unfold cigaretteExcisePer1000Core ratMax
  dsimp only
  split <;> split <;> grind

/-- Universal WAP calibration identity (`Art. 343(5)–(6)`): when specific excise `K1` is calibrated to
    `totalFloor - adValoremRate * WAP`, at `RSP = WAP` the raw specific + ad valorem sum equals
    the statutory total excise floor IDENTICALLY, and for any `RSP ≤ WAP` the minimum floor binds! -/
theorem art343_5_wap_calibration_floor_binds_below_wap (d : Day) (wap rsp : Rat) (h : rsp ≤ wap) :
    cigaretteExcisePer1000Core d (calibratedSpecificExcisePer1000 d wap) rsp =
      cigaretteTotalExciseFloorPer1000 d := by
  have hAdValPos : (0 : Rat) ≤ cigaretteAdValoremRate d := by
    unfold cigaretteAdValoremRate
    split
    · decide +kernel
    · split
      · decide +kernel
      · split <;> decide +kernel
  have hMul : cigaretteAdValoremRate d * rsp ≤ cigaretteAdValoremRate d * wap := by
    have hDiff : 0 ≤ wap - rsp := by grind
    have hProd : 0 ≤ cigaretteAdValoremRate d * (wap - rsp) := Rat.mul_nonneg hAdValPos hDiff
    grind
  unfold cigaretteExcisePer1000Core calibratedSpecificExcisePer1000 ratMax
  dsimp only
  split
  · rfl
  · exfalso; grind

/-- Universal WAP calibration above-WAP identity (`Art. 343(5)–(6)`): for any premium brand with
    `WAP ≤ RSP`, the specific + ad valorem sum exceeds the floor by exactly `adValoremRate * (RSP - WAP)`. -/
theorem art343_5_wap_calibration_above_wap (d : Day) (wap rsp : Rat) (h : wap ≤ rsp) :
    cigaretteExcisePer1000Core d (calibratedSpecificExcisePer1000 d wap) rsp =
      cigaretteTotalExciseFloorPer1000 d + cigaretteAdValoremRate d * (rsp - wap) := by
  have hAdValPos : (0 : Rat) ≤ cigaretteAdValoremRate d := by
    unfold cigaretteAdValoremRate
    split
    · decide +kernel
    · split
      · decide +kernel
      · split <;> decide +kernel
  have hMul : cigaretteAdValoremRate d * wap ≤ cigaretteAdValoremRate d * rsp := by
    have hDiff : 0 ≤ rsp - wap := by grind
    have hProd : 0 ≤ cigaretteAdValoremRate d * (rsp - wap) := Rat.mul_nonneg hAdValPos hDiff
    grind
  unfold cigaretteExcisePer1000Core calibratedSpecificExcisePer1000 ratMax
  dsimp only
  split <;> grind

/-- Exact `Art. 343(4)` ad valorem step-down (`13% → 12% → 11% → 10%`), `Art. 342(2)` April-1 floor
    (`672.92 → 703.47 → 718.97`), `Art. 354(7)` length multiplier (`80/81/110/111/140/141 mm`),
    and missing-MF-order blocking! -/
theorem art343_354_tobacco_boundaries_and_blocking :
    cigaretteAdValoremRate (ymd 2023 3 31) = (13 : Rat) / 100 ∧
    cigaretteAdValoremRate (ymd 2023 4 1) = (12 : Rat) / 100 ∧
    cigaretteAdValoremRate (ymd 2024 4 1) = (11 : Rat) / 100 ∧
    cigaretteAdValoremRate (ymd 2025 4 1) = (10 : Rat) / 100 ∧
    cigaretteTotalExciseFloorPer1000 (ymd 2026 3 31) = (70347 : Rat) / 100 ∧
    cigaretteTotalExciseFloorPer1000 (ymd 2026 4 1) = (71897 : Rat) / 100 ∧
    cigaretteLengthMultiplier 80 = 1 ∧
    cigaretteLengthMultiplier 81 = 2 ∧
    cigaretteLengthMultiplier 110 = 2 ∧
    cigaretteLengthMultiplier 111 = 3 ∧
    cigaretteLengthMultiplier 140 = 3 ∧
    cigaretteLengthMultiplier 141 = 4 ∧
    evalCigaretteExciseLei (ymd 2026 5 1) .exitFromSuspension
      ⟨10, 80, none, some 1400, false, false, false⟩ = .blocked blockerMissingSpecificExciseMFOrder ∧
    evalCigaretteExciseLei (ymd 2026 5 1) .exitFromSuspension
      ⟨10, 80, some 570, none, true, false, false⟩ = .value ((718970 : Rat) / 100) := by
  decide +kernel

/-- Exact `Art. 340(13)–(14)` cigarette forestalling cap boundary: `110%` of 12-month average is allowed,
    `110.01%` exceeds the cap! -/
theorem art340_13_cigarette_forestalling_110pct_boundary :
    exceedsCigaretteForestallingCap true true 1000 1100 = false ∧
    exceedsCigaretteForestallingCap true true 1000 ((11001 : Rat) / 10) = true ∧
    exceedsCigaretteForestallingCap false true 1000 5000 = false := by
  decide +kernel

/-! ### 9C. Energy & Electricity Commercial vs Non-Commercial & Exemption Theorems (`Arts. 355–358`, `394`, `399`) -/

/-- Universal commercial vs non-commercial energy rate ordering: across ALL dates, commercial heating
    natural gas (`0.81 < 1.52`), commercial coal (`0.71 < 1.42`, exact `1/2`), and commercial electricity
    (`2.37 < 4.74`, exact `1/2`) are strictly cheaper than non-commercial rates! -/
theorem energy_commercial_strictly_below_noncommercial (d : Day) (crisis : Bool) :
    energyUnitRate d .naturalGasHeatingCommercialPerGJ crisis <
      energyUnitRate d .naturalGasHeatingNonCommercialPerGJ crisis ∧
    2 * energyUnitRate d .coalCokeCommercialPerGJ crisis =
      energyUnitRate d .coalCokeNonCommercialPerGJ crisis ∧
    2 * energyUnitRate d .electricityCommercialPerMWh crisis =
      energyUnitRate d .electricityNonCommercialPerMWh crisis := by
  cases h : alcoholEnergyScheduleYear d <;>
    simp only [energyUnitRate, h] <;> decide +kernel

/-- Exact `Art. 394(1)` & `Art. 399(1)` energy/electricity boundaries:
    - Electricity `> 50%` of product cost (`50%` taxed vs `50.01%` out-of-scope!)
    - Commercial aviation/maritime exempt vs private pleasure flying/boating taxed!
    - Renewable electricity & `< 250 kW` small generators exempt vs `250 kW` taxed!
    - LPG household cylinder `≤ 12.5 kg` exempt (`0`) vs `12.6 kg` taxed (`537.76 lei/tonne`)!
    - `OUG 24/2026` crisis diesel reduction (`2,804.29 → 2,504.29`, exact `-300 lei/1,000 l`)! -/
theorem energy_exemptions_and_oug24_crisis_boundaries :
    isEnergyOutOfScopeArt394 (.electricityOver50PctProductCost 50 100) = false ∧
    isEnergyOutOfScopeArt394 (.electricityOver50PctProductCost ((5001 : Rat) / 100) 100) = true ∧
    evalEnergyExciseLei (ymd 2026 5 1) .exitFromSuspension .keroseneMotorPer1000L 10 true .none (.aviationFuel false) = .value 0 ∧
    evalEnergyExciseLei (ymd 2026 5 1) .exitFromSuspension .keroseneMotorPer1000L 10 true .none (.aviationFuel true) = .value ((211273 : Rat) / 10) ∧
    evalEnergyExciseLei (ymd 2026 5 1) .electricitySupplyToFinalConsumer .electricityNonCommercialPerMWh 100 true .none .renewableElectricity = .value 0 ∧
    evalEnergyExciseLei (ymd 2026 5 1) .electricitySupplyToFinalConsumer .electricityNonCommercialPerMWh 100 true .none (.smallOrOffGridElectricity 249) = .value 0 ∧
    evalEnergyExciseLei (ymd 2026 5 1) .electricitySupplyToFinalConsumer .electricityNonCommercialPerMWh 100 true .none (.smallOrOffGridElectricity 250) = .value 474 ∧
    energyUnitRate (ymd 2026 5 1) (.lpgHouseholdCylinder ((125 : Rat) / 10)) = 0 ∧
    energyUnitRate (ymd 2026 5 1) (.lpgHouseholdCylinder ((126 : Rat) / 10)) = (53776 : Rat) / 100 ∧
    energyUnitRate (ymd 2026 4 7) .dieselPer1000L false - energyUnitRate (ymd 2026 4 7) .dieselPer1000L true = 300 ∧
    evalEnergyExciseLei (ymd 2026 5 1) .exitFromSuspension .dieselPer1000L 10 false .none .none = .blocked blockerMissing15CDensityConversion := by
  decide +kernel

/-- Exact `Art. 342(9)` commercial diesel refund eligibility (`7.4 t` ineligible vs `7.5 t` eligible;
    non-local `M2/M3` eligible vs local public transit ineligible). -/
theorem art342_9_commercial_diesel_refund_boundaries :
    eligibleForCommercialDieselRefundArt342_9 (.roadFreight ((74 : Rat) / 10)) = false ∧
    eligibleForCommercialDieselRefundArt342_9 (.roadFreight ((75 : Rat) / 10)) = true ∧
    eligibleForCommercialDieselRefundArt342_9 (.passengerM2M3 false) = true ∧
    eligibleForCommercialDieselRefundArt342_9 (.passengerM2M3 true) = false := by
  decide +kernel

/-! ### 9D. Non-Harmonized & Sugar-Sweetened Beverage Theorems (`Arts. 439–448^3`, Annex 2) -/

/-- Exact `Art. 439(2)(d)–(e)` & Annex 2 sugar-drink threshold boundaries (`5 g` and `8 g` per `100 ml`):
    - `< 5 g/100 ml` (`4.99 g`) → **EXEMPT (`0`)**
    - `5.00 g/100 ml` and `8.00 g/100 ml` → **lower bracket (`40 / 44 / 48.4 lei/hl`)**
    - `8.01 g/100 ml` → **upper bracket (`60 / 66 / 72.6 lei/hl`)**
    - No added sugar (e.g. 100% natural juice at `12 g/100 ml`) or restaurant service → **EXEMPT (`0`)**! -/
theorem art439_sugar_drinks_exact_5g_8g_boundaries :
    nonHarmonizedUnitRate (ymd 2026 5 1) (.sugarBeverage true ((499 : Rat) / 100) false) = .value 0 ∧
    nonHarmonizedUnitRate (ymd 2026 5 1) (.sugarBeverage true 5 false) = .value ((484 : Rat) / 10) ∧
    nonHarmonizedUnitRate (ymd 2026 5 1) (.sugarBeverage true 8 false) = .value ((484 : Rat) / 10) ∧
    nonHarmonizedUnitRate (ymd 2026 5 1) (.sugarBeverage true ((801 : Rat) / 100) false) = .value ((726 : Rat) / 10) ∧
    nonHarmonizedUnitRate (ymd 2026 5 1) (.sugarBeverage false 12 false) = .value 0 ∧
    nonHarmonizedUnitRate (ymd 2026 5 1) (.sugarBeverage true 12 true) = .value 0 ∧
    nonHarmonizedUnitRate (ymd 2025 3 31) (.sugarBeverage true 6 false) = .value 40 ∧
    nonHarmonizedUnitRate (ymd 2025 4 1) (.sugarBeverage true 6 false) = .value 44 ∧
    nonHarmonizedUnitRate (ymd 2026 3 31) (.sugarBeverage true 9 false) = .value 66 ∧
    nonHarmonizedUnitRate (ymd 2026 4 1) (.sugarBeverage true 9 false) = .value ((726 : Rat) / 10) := by
  decide +kernel

/-- Universal sugar-drink exemption for no added sugar: for ANY date, sugar level `s`, and quantity `q`,
    a beverage with `hasAddedSugar = false` ALWAYS pays `0` non-harmonized excise! -/
theorem art439_no_added_sugar_always_zero (d : Day) (op : NonHarmonizedOperation) (s q : Rat) (isRest : Bool) :
    evalNonHarmonizedExciseLei d op (.sugarBeverage false s isRest) q 0 = .value 0 := by
  cases op <;>
    simp [evalNonHarmonizedExciseLei, nonHarmonizedUnitRate, classifySugarDrinkBracket, ratNonneg, ratMax] <;>
    grind

/-- Universal sugar-drink `< 5 g/100 ml` exemption: for ANY date, quantity `q`, and sugar content `s < 5`,
    the non-harmonized excise is identically `0`! -/
theorem art439_below_5g_sugar_always_zero (d : Day) (op : NonHarmonizedOperation)
    (hasAdded isRest : Bool) (s q : Rat) (hs : s < 5) :
    evalNonHarmonizedExciseLei d op (.sugarBeverage hasAdded s isRest) q 0 = .value 0 := by
  have hbr : classifySugarDrinkBracket hasAdded s isRest = .exempt := by
    unfold classifySugarDrinkBracket
    by_cases h1 : (!hasAdded || isRest) = true
    · simp [h1]
    · simp [h1, hs]
  cases op <;>
    simp [evalNonHarmonizedExciseLei, nonHarmonizedUnitRate, hbr, ratNonneg, ratMax] <;>
    grind

/-- Universal sugar-drink rate monotonicity: across EVERY date `d`, the `> 8 g/100 ml` bracket rate
    is strictly higher than the `5–8 g/100 ml` bracket rate (exact `1.5×` ratio in 2024, 2025, and 2026!). -/
theorem art439_sugar_bracket_upper_eq_1_5x_lower (d : Day) :
    match nonHarmonizedUnitRate d (.sugarBeverage true 6 false),
          nonHarmonizedUnitRate d (.sugarBeverage true 9 false) with
    | .value lo, .value hi => hi = lo * ((3 : Rat) / 2) ∧ lo < hi
    | _, _ => False := by
  have h6 : classifySugarDrinkBracket true 6 false = .bracket5to8g := by decide +kernel
  have h9 : classifySugarDrinkBracket true 9 false = .bracketOver8g := by decide +kernel
  cases h : april1ScheduleYear d <;>
    simp only [nonHarmonizedUnitRate, h6, h9, h] <;> decide +kernel

/-- Exact Annex 2 non-harmonized rates for heated tobacco, liquids, oral pouches, chewing/nasal tobacco
    (`OUG 68/2025` eff. `2025-12-15`), `Art. 442(5)` stamp deduction, and `Art. 448^3` traveler limits! -/
theorem capII_non_harmonized_products_and_traveler_limits :
    nonHarmonizedUnitRate (ymd 2026 4 1) .nicotineOrNonNicotineLiquid = .value ((131 : Rat) / 100) ∧
    nonHarmonizedUnitRate (ymd 2026 4 1) .heatedTobaccoNC2404_11_00 = .value ((119828 : Rat) / 100) ∧
    nonHarmonizedUnitRate (ymd 2026 4 1) .oralNicotinePouchesNC2404_91_90 = .value 126 ∧
    nonHarmonizedUnitRate (ymd 2025 12 14) .chewingOrNasalTobaccoNC2403_99_10_00 = .blocked blockerProductNotInEffectBeforeDate ∧
    nonHarmonizedUnitRate (ymd 2025 12 15) .chewingOrNasalTobaccoNC2403_99_10_00 = .value ((117245 : Rat) / 100) ∧
    evalNonHarmonizedExciseLei (ymd 2026 5 1) .domesticProductionSaleInRO .heatedTobaccoNC2404_11_00 10 500 = .value ((1148280 : Rat) / 100) ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 250 900) = true ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 300 800) = true ∧
    isTravelerPersonalUseExemptArt448_3 true (.heatedTobacco 251 801) = false ∧
    isTravelerPersonalUseExemptArt448_3 false (.heatedTobacco 100 200) = false ∧
    isTravelerPersonalUseExemptArt448_3 true (.chewingTobacco 250) = true ∧
    isTravelerPersonalUseExemptArt448_3 true (.chewingTobacco 251) = false := by
  decide +kernel

/-! ### 9E. Export / Intra-EU Suspension & Restitution Short-Circuiting Theorems -/

/-- Universal export & intra-EU suspension short-circuiting for ALL harmonized products:
    alcohol, cigarettes, other tobacco, and energy products moved under duty suspension to another
    warehouse, an EU registered consignee, or exported outside the EU ALWAYS yield `0` payable excise! -/
theorem harmonized_export_and_suspension_short_circuit
    (d : Day) (alcKind : AlcoholProductKind) (qty : Rat) (spOpt : Option SmallProducerFacts)
    (ex397 : AlcoholExemptionArt397) (hh : HouseholdConsumptionClaim)
    (cigF : CigaretteFacts) (enKind : EnergyProductKind) (m15 : Bool)
    (ex394 : EnergyExceptionArt394) (ex399 : EnergyExemptionArt399) (crisis : Bool) :
    evalAlcoholExciseLei d .suspendedExportOutsideEU alcKind qty spOpt ex397 hh = .value 0 ∧
    evalAlcoholExciseLei d .suspendedMoveToEURegisteredConsignee alcKind qty spOpt ex397 hh = .value 0 ∧
    evalCigaretteExciseLei d .suspendedExportOutsideEU cigF = .value 0 ∧
    evalEnergyExciseLei d .suspendedExportOutsideEU enKind qty m15 ex394 ex399 crisis = .value 0 ∧
    evalEnergyExciseLei d .vesselAircraftFuelNonEU enKind qty m15 ex394 ex399 crisis = .value 0 := by
  simp [evalAlcoholExciseLei, evalCigaretteExciseLei, evalEnergyExciseLei, isReleaseForConsumption]

/-- Universal export & intra-EU delivery short-circuiting for ALL non-harmonized products (`Art. 443(1)`):
    even for products with missing/future rates or arbitrary quantities/stamp costs, direct export
    and intra-EU delivery immediately short-circuit to `0`! -/
theorem non_harmonized_export_and_intraEU_short_circuit
    (d : Day) (kind : NonHarmonizedProductKind) (qty stamp : Rat) :
    evalNonHarmonizedExciseLei d .directExportOutsideEU kind qty stamp = .value 0 ∧
    evalNonHarmonizedExciseLei d .intraEUDeliveryToOtherMS kind qty stamp = .value 0 ∧
    evalNonHarmonizedExciseLei d .returnToSupplierOrMarketWithdraw kind qty stamp = .value 0 := by
  simp [evalNonHarmonizedExciseLei]

/-- Universal restitution cap theorem (`Art. 400(5)` & `Art. 448^2(2)`): for ANY nonnegative paid amount,
    restituted excise is nonnegative and NEVER exceeds the amount actually paid to the state budget! -/
theorem art400_5_restitution_never_exceeds_paid (computed paid : Rat) (hpaid : 0 ≤ paid) :
    0 ≤ cappedExciseRestitution computed paid ∧
    cappedExciseRestitution computed paid ≤ paid := by
  simp only [cappedExciseRestitution, ratMin, ratNonneg, ratMax]
  by_cases h1 : 0 ≤ computed <;> by_cases h2 : 0 ≤ paid <;> simp [h1, h2] <;>
    (try split) <;> grind

/-! ### 9F. Warehouse, Guarantee & Payment Deadline Theorems (`Arts. 345`, `348`, `362–367`, `401`, `433`, `447`) -/

/-- Universal `HG 1/2016 pct. 8(39^1)` guarantee floor preservation: for EVERY production category,
    annual excise, and clean-compliance history (even 75% reduction after 36 clean months!),
    the required standard guarantee NEVER drops below the statutory `pct. 8(9)` minimum! -/
theorem art348_guarantee_never_below_statutory_minimum
    (cat : ProductionGuaranteeCategory) (annualExcise : Rat) (cleanMonths : Nat) :
    minProductionGuaranteeLei cat ≤ evalStandardProductionGuaranteeLei cat annualExcise cleanMonths := by
  unfold evalStandardProductionGuaranteeLei ratMax
  dsimp only
  split
  · exact Rat.le_refl
  · grind

/-- Universal high-fiscal-risk vs standard guarantee dominance (`Art. 348(1^1)/(1^4)`):
    for any positive excise amount `e > 0`, a high-fiscal-risk operator's `120%` guarantee is
    strictly larger than the `6%` base rate (`20×` higher)! -/
theorem art348_high_risk_120pct_exceeds_6pct (e : Rat) (he : 0 < e) :
    e * ((6 : Rat) / 100) < evalHighRiskGuaranteeLei e 0 := by
  simp only [evalHighRiskGuaranteeLei, ratMax, ratNonneg]
  have h0 : 0 ≤ e := by grind
  simp only [h0, ↓reduceIte, Rat.le_refl]
  split <;> grind

/-- Exact payment deadlines (`Art. 345(1)–(3^5)`, `Art. 447(1)–(2)`), December → January 25 rollover,
    `Art. 433` 15-day suspension boundary, and `Art. 348` 5-day vs 30-day guarantee auto-extension! -/
theorem deadlines_guarantees_and_warehouse_boundaries :
    nextMonthDay25 2026 12 = ymd 2027 1 25 ∧
    nextMonthDay25 2026 3 = ymd 2026 4 25 ∧
    evalHarmonizedPaymentDeadline .exitFromSuspension .beer 2026 5 (ymd 2026 5 10) false false =
      .day25NextMonth (ymd 2026 6 25) ∧
    evalHarmonizedPaymentDeadline .exitFromSuspension .motorFuelsArt355_3_a_e 2026 5 (ymd 2026 5 10) false false =
      .advancePaymentBeforeDelivery ∧
    evalHarmonizedPaymentDeadline .exitFromSuspension .manufacturedTobacco 2026 5 (ymd 2026 5 10) false false =
      .day25NextMonth (ymd 2026 6 25) ∧
    evalHarmonizedPaymentDeadline .exitFromSuspension .manufacturedTobacco 2026 5 (ymd 2026 5 10) false true =
      .advancePaymentBeforeDelivery ∧
    evalHarmonizedPaymentDeadline .exitFromSuspension .ciderHidromelForestFruit 2026 5 (ymd 2026 5 10) false false =
      .day25NextMonth (ymd 2026 6 25) ∧
    evalHarmonizedPaymentDeadline .misuseOfExemptProduct .beer 2026 5 (ymd 2026 5 10) false false =
      .within5DaysOfExigibilitate (ymd 2026 5 15) ∧
    evalNonHarmonizedPaymentDeadline .domesticProductionSaleInRO 2026 12 (ymd 2026 12 10) =
      .day25NextMonth (ymd 2027 1 25) ∧
    evalNonHarmonizedPaymentDeadline .importReleaseFreeCirculation 2026 12 (ymd 2026 12 10) =
      .atCustomsImportDeclaration (ymd 2026 12 10) ∧
    annualExciseReturnDeadline 2026 = ymd 2027 4 30 ∧
    smallProducerExcessPaymentDeadline 2026 = ymd 2027 1 15 ∧
    triggersAuthSuspensionArt433 15 = false ∧
    triggersAuthSuspensionArt433 16 = true ∧
    guaranteeAutoExtendsOverOverdueDebt true 5 = false ∧
    guaranteeAutoExtendsOverOverdueDebt true 6 = true ∧
    guaranteeAutoExtendsOverOverdueDebt false 30 = false ∧
    guaranteeAutoExtendsOverOverdueDebt false 31 = true ∧
    warehouseValidityExtendedPendingRenewal 59 = false ∧
    warehouseValidityExtendedPendingRenewal 60 = true ∧
    evalStandardProductionGuaranteeLei .beerStandard 1000000 36 = 473801 ∧
    evalNonHarmonizedAuthGuaranteeLei 100000 = 3000 := by
  decide +kernel

/-- Exact `Art. 342(4)` 2-decimal CPI indexation half-up rounding boundary (`0.004 → down`, `0.005 → up`). -/
theorem art342_4_rounding_two_decimals_boundary :
    roundArt342_4TwoDecimals ((5834 : Rat) / 1000) = (583 : Rat) / 100 ∧
    roundArt342_4TwoDecimals ((5835 : Rat) / 1000) = (584 : Rat) / 100 := by
  decide +kernel

/-- Universal `Art. 340(11^1)–(11^2)` partial-loss rule: without suspected fraud, natural loss within
    the common loss threshold produces ZERO released quantity; excess above threshold is released. -/
theorem art340_11_partial_loss_within_threshold_zero (loss thresh : Rat) (hle : loss ≤ thresh) :
    taxableReleasedQty (.partialNaturalLoss loss thresh false) loss = 0 := by
  unfold taxableReleasedQty ratNonneg ratMax
  split <;> grind

/-- Universal `Art. 401` movement gate: unregistered retail shops can NEVER be destinations under duty suspension. -/
theorem art401_unregistered_retail_never_suspensive (orig : SuspensiveOrigin) (codes : Bool) :
    isPermittedSuspensiveMovement orig .unregisteredRetailShop codes = false := by
  cases codes <;> rfl

end RoFiscal.L2.TitleVIII_SpecA
