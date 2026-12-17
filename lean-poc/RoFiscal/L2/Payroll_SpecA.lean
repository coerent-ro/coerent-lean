-- ABOUTME: Blind Formalizer A specification of Romanian 2025-2026 Salaries & Employer Payroll (Title IV Arts. 60, 66, 76-82 & Title V Arts. 135^1, 138-147^1, 156-169^2, 220^1-220^7).
-- ABOUTME: Core Lean 4.36.0 formalization with exact Rat math, Art. 66 rounding, Verdict missing-fact blocking, 41-row Art. 77 table proofs, and 177 SHA-256 corpus citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T05
import RoFiscal.Generated.CF.T06
import RoFiscal.BatchA.Provenance
import RoFiscal.BatchB.Provenance

namespace RoFiscal.L2.Payroll_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchA.Provenance
open RoFiscal.BatchB.Provenance

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `tier1_article_manifest.json`)

Every active Title IV (T05) and Title V (T06) payroll statutory node in `lane_a_payroll`
(plus `Art. 60` active exemptions and `Art. 66` Titlul IV rounding) is pinned below and
kernel-verified fresh against `RoFiscal.Generated.CF.T05.tree` and `RoFiscal.Generated.CF.T06.tree`.
-/

/-- All 54 active Title IV (T05) statutory nodes formalized/pinned for Lane A Payroll. -/
def payroll_specA_t05_cites : List Cite := [
  { art :=  6000, para :=    0, textSha := 0x93cb3740439d6d23488b68766e9ff548704909ba1d89a5aceb2f86c946770531 }, -- Art. 60
  { art :=  6600, para :=    0, textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66
  { art :=  7600, para :=  100, textSha := 0x51800aa689d501e50bb60b4c3934ee45e3bc6b330c0b6768e5ba67f6aa93bb4c }, -- Art. 76(1)
  { art :=  7600, para :=  200, textSha := 0xbc38880234d42250a58e7c5d6fed1fa2f829ae03c729394560c5eafabb32e60b }, -- Art. 76(2)
  { art :=  7600, para :=  300, textSha := 0x57f22b123fc1fde955893a11b7c7ff6ac35e0525ee00d463624b6bf1fe0da3e6 }, -- Art. 76(3)
  { art :=  7600, para :=  400, textSha := 0x7210811efbc8ba1280d7392ace99971dcf2dade1f2fda25e2a02f1afe59c3ff0 }, -- Art. 76(4)
  { art :=  7600, para :=  401, textSha := 0x6e54ac1fdffd284d4bb123e232bfea6477639f9df39f9a179cf70a2cdc3b65fa }, -- Art. 76(4^1)
  { art :=  7600, para :=  402, textSha := 0x7837b2502c285ebff6b37169b3e7d131c6547d065398fb314d883872eb31ec7d }, -- Art. 76(4^2)
  { art :=  7600, para :=  500, textSha := 0x7fad6570e1c0172f6f56036b3fd644a76dfea213fcc69cb1227fca3d34d63b21 }, -- Art. 76(5)
  { art :=  7600, para :=  600, textSha := 0x78da306a9760dd2bdb9865aa558056782b41a96759bfb7ebdc19ac0d7fdaf37b }, -- Art. 76(6)
  { art :=  7600, para :=  700, textSha := 0x78ea42705b20d97795bb70832db9a81c13273353496d81e8f0d1fb91ff1560fd }, -- Art. 76(7)
  { art :=  7600, para :=  800, textSha := 0xdd217909f7b05a528baca5486e30242749d2caa465017685d610afe28dda97a1 }, -- Art. 76(8)
  { art :=  7600, para :=  900, textSha := 0xeabdb751b7bbf2163e89689dd4a0d88da66d1a72c98265317098c21d0f7aedeb }, -- Art. 76(9)
  { art :=  7600, para := 1000, textSha := 0x986de11001bba496addcf7429e3ee737302d273b24778b88e2d18b37d1e6ed7f }, -- Art. 76(10)
  { art :=  7600, para := 1100, textSha := 0x9274e81f658cf4ccbfb5c62dc53fe1f5c2277cdf643e904dd6ece59279a8a2b1 }, -- Art. 76(11)
  { art :=  7600, para := 1200, textSha := 0x91fc134dad08864ba90818194e288926ccb7893a86fbe0447481f9eb0dbb9aff }, -- Art. 76(12)
  { art :=  7600, para := 1300, textSha := 0xe2f641522ffe5354bf259742b53e6ecdc9745e0ae675b75896b9b281ca454e2e }, -- Art. 76(13)
  { art :=  7600, para := 1400, textSha := 0x11a80d3f5d2f10c41594dee7e83634069945170b2caab1443838efe216933fe5 }, -- Art. 76(14)
  { art :=  7700, para :=  100, textSha := 0x84ea173265f3ff2bda544e62c64aff7902dc3ee9529e2474ceed5711feba28ce }, -- Art. 77(1)
  { art :=  7700, para :=  200, textSha := 0xd792b6392c1db362dd521a1f3f62fea4983d2e81b846ab76c0dc46895f1a380f }, -- Art. 77(2)
  { art :=  7700, para :=  300, textSha := 0x0b967db6cd438118b92e4ce8d1edef0d05294a6d6de6062d915dcda828eb0c70 }, -- Art. 77(3)
  { art :=  7700, para :=  400, textSha := 0x31961563a6f1ef7065daff40cf8501ce7961fd38edad7b785dadf3224509f091 }, -- Art. 77(4)
  { art :=  7700, para :=  500, textSha := 0xb3ee951b28cdda097a7aafe1a63cf71618995c2fec5406401982925ac595d763 }, -- Art. 77(5)
  { art :=  7700, para :=  600, textSha := 0x8b76c1fea8de19eb1da47224221f3d262c3f3193ce3343112ef14ac807206c09 }, -- Art. 77(6)
  { art :=  7700, para :=  700, textSha := 0xbc3a1c88e43051eb8b3f078ba5cc86fc56c81c481862f063eba9f628e439720d }, -- Art. 77(7)
  { art :=  7700, para :=  800, textSha := 0xaabf17f3a240a03d465af663d791611828f9507d175e85371b62358a35cb4347 }, -- Art. 77(8)
  { art :=  7700, para :=  900, textSha := 0x2149cb2259f9767a734a86feaf8f872229c0f0fcc5516beb0d14c038be36d8a1 }, -- Art. 77(9)
  { art :=  7700, para := 1000, textSha := 0x41ae55ce7493bcca888ae2f9947bee821ca8a9639448e699893f7ad1280d1dcb }, -- Art. 77(10)
  { art :=  7700, para := 1100, textSha := 0x624139cff372cca12d9c4b96de7e2b17c67a286174a2ed9c7d9739c550b1758a }, -- Art. 77(11)
  { art :=  7700, para := 1200, textSha := 0xd51537611c93ebe068ddce7c0e20a9ed0f0ba5c1717f2455f0237b98b82c5f7e }, -- Art. 77(12)
  { art :=  7700, para := 1300, textSha := 0xc4a7464db454392b9570d8b1f957fb4460a64b403211b24d06379f57eb71702c }, -- Art. 77(13)
  { art :=  7700, para := 1400, textSha := 0x7ebb7ea538620b9dbd6afc8dfe3ace1632a905333f8047c8e7ba68c19328cea1 }, -- Art. 77(14)
  { art :=  7800, para :=  100, textSha := 0x7ee43f06b2d4779044c1fee61c9d237b6f0f89fc787bd24c45685812ba3942d3 }, -- Art. 78(1)
  { art :=  7800, para :=  200, textSha := 0xdc42a7c5726782fd0566ebd6b9511c54e9e855064fe428603a9c5d4e2029141d }, -- Art. 78(2)
  { art :=  7800, para :=  201, textSha := 0xf8e3a58b12abf6b09ffad2e410403874a09e7f710e6645846788682284d4346d }, -- Art. 78(2^1)
  { art :=  7800, para :=  300, textSha := 0x423ca07063dc2d0c3a5e0b4a22393490fac90427f2a59163d56f73db2e794bfa }, -- Art. 78(3)
  { art :=  7800, para :=  400, textSha := 0x23f6b86cc59b814b64699a69b8a828885dbca1072abfaeaa42cf4aefc81426a3 }, -- Art. 78(4)
  { art :=  7800, para :=  500, textSha := 0x84282978de5256f7d985580812b579cb61114ebfc97ce80e00ae16a7a7d41846 }, -- Art. 78(5)
  { art :=  7800, para :=  600, textSha := 0xf7aaf2d7dd758cd30b56f5f65536bfe85c778c14d9623ae871ef648799319a12 }, -- Art. 78(6)
  { art :=  8000, para :=  100, textSha := 0xc9b6b728840e4b2de5f5fb67986a4db51973341550c0f92931d3d21c6423b092 }, -- Art. 80(1)
  { art :=  8000, para :=  200, textSha := 0x1085166b9220f8f77f0cbbaaad2cb68d76ea5194ad949ca34508c612bd86dd4a }, -- Art. 80(2)
  { art :=  8000, para :=  300, textSha := 0x0514c0341e1581cc95ef8319ed52a3e7aa606a19a98c3486570d9b3473988134 }, -- Art. 80(3)
  { art :=  8000, para :=  400, textSha := 0xbbc3e14d2f6d6ac583924500b208a2a23d287b2b12e7ef6ea50d2eb2db88ac7d }, -- Art. 80(4)
  { art :=  8100, para :=  100, textSha := 0x661805c6d2ab4cbde2b4de64569fd77530674fab75bd31fe973e0b141a6ddda2 }, -- Art. 81(1)
  { art :=  8100, para :=  101, textSha := 0x35e6e771d144d1f0179553e04aa4e42828ece052e467cd722aa72a3746f8ab68 }, -- Art. 81(1^1)
  { art :=  8100, para :=  200, textSha := 0xe9f9be0ad920c269624cbe9e75817130cbf5f9b261f8af06a946d42f196a8da9 }, -- Art. 81(2)
  { art :=  8200, para :=  100, textSha := 0x3b3f7b57955a2d7e90a489bf18eedff5b4dfadad348516bda2f29101dd1576df }, -- Art. 82(1)
  { art :=  8200, para :=  200, textSha := 0x0c972988d89feec5833e5d5af18c974bda950cc683d66495b0e199d9045a982d }, -- Art. 82(2)
  { art :=  8200, para :=  201, textSha := 0xdd63188cde47476283403e0ba0e1e1449b6771d1c33f55ad7a2bb9c29e9cf4ef }, -- Art. 82(2^1)
  { art :=  8200, para :=  202, textSha := 0x8f9bc9b1cfa242d92916f0034378d85bbebada99a735f23894b3fa29bccfe852 }, -- Art. 82(2^2)
  { art :=  8200, para :=  300, textSha := 0x21de176eaa6b914cfffdb825b9bf4efcaeeaddae82f7e705a46ba59be34e5ee4 }, -- Art. 82(3)
  { art :=  8200, para :=  400, textSha := 0xf5251a7f48265dc1d1706fcd0ab674314be7e67a4854fe36d1a32daa47fb15e2 }, -- Art. 82(4)
  { art :=  8200, para :=  500, textSha := 0x3ed4750eeee21db9421de10a944df40e74d3117f0f319d4117d3e99b3d5c698f }, -- Art. 82(5)
  { art :=  8200, para :=  600, textSha := 0x574766591c6e9713e7e98f453a86477e09357cc45889de3677d019548cf0d56c }  -- Art. 82(6)
]

/-- All 123 active Title V (T06) statutory nodes formalized/pinned for Lane A Payroll. -/
def payroll_specA_t06_cites : List Cite := [
  { art := 13501, para :=  100, textSha := 0x96751257627e02378f72bca770c1d8fe4a5c5e522cff289da9e5d56f03e12a67 }, -- Art. 135^1(1)
  { art := 13501, para :=  200, textSha := 0xe9daea07b63fd0a30c776e86af3877b3c66820dc31a974dd59ea30701d890ca7 }, -- Art. 135^1(2)
  { art := 13501, para :=  300, textSha := 0xebd4f9fb0b2ad0f7537f293e9fbf33300490463bc651f8ca399110f5593f7ee2 }, -- Art. 135^1(3)
  { art := 13800, para :=    0, textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138
  { art := 13900, para :=  100, textSha := 0xfa3e60e6c370ce31cc01f3cd71be4b55ee494df6342d6303e707d7e697c43df0 }, -- Art. 139(1)
  { art := 13900, para :=  400, textSha := 0x27e0c048969224d149875e30b7e86e2a6ad7218b0832d8677e14672b4e820085 }, -- Art. 139(4)
  { art := 13901, para :=    0, textSha := 0x324ed8af2695a6381d189d7faf0e3c99908d12889abe334461f814ccedc9c933 }, -- Art. 139^1
  { art := 14000, para :=  100, textSha := 0x1606d7f3aeab539931070303f198fcdf7278b1ed58c3d2ae7be5a06c1a748eb0 }, -- Art. 140(1)
  { art := 14100, para :=    0, textSha := 0x309aa3bb4a57bc37c08e72a2728032d05b2d7d41c321de92df1100de8cbd72ae }, -- Art. 141
  { art := 14200, para :=    0, textSha := 0xfa77d34e0363ac868439329063e90608998e1df87a709de67725cc2ff7874a69 }, -- Art. 142
  { art := 14300, para :=  100, textSha := 0xb08ce221488bd50b7f947a41316b914bf03b3e775a32e88af30a2370c2b4b362 }, -- Art. 143(1)
  { art := 14300, para :=  200, textSha := 0x7110ac7accf0099fbf01e41a12c5cf8d8fd8f15d9855a3621bd31b58b8b75dfc }, -- Art. 143(2)
  { art := 14300, para :=  300, textSha := 0xebba086323d8c6312000d0afee63842d2c9716efe726edd53b4d637a9c300f85 }, -- Art. 143(3)
  { art := 14300, para :=  400, textSha := 0xf93894d2df4a87d2867428cdfb22186c9e26788961c54ba0ed010c76de050547 }, -- Art. 143(4)
  { art := 14300, para :=  500, textSha := 0x1e60d968a1b47e51c659be3f84f1e88f85f3b0d6a21633a77502a03f11cc0892 }, -- Art. 143(5)
  { art := 14400, para :=    0, textSha := 0xf70e16478a1ae0c72768285a1dd91a4b2295876bdbac1caf99f58bcda9837bd2 }, -- Art. 144
  { art := 14500, para :=  100, textSha := 0x64dd9dc29793bbf27aeea6146198dc458256f6f982e320c9fc76997907e584a2 }, -- Art. 145(1)
  { art := 14500, para :=  200, textSha := 0x909aa6272c1b0a34fd1256d8d848a2fa208fc4e020521a1e5dd2630b646a5668 }, -- Art. 145(2)
  { art := 14600, para :=  100, textSha := 0x16dc261a09b065b661f4fd435ded7c44350f895e796037ccb56c4d21c1b38d5a }, -- Art. 146(1)
  { art := 14600, para :=  200, textSha := 0x6776b9bb7f9e9c561d32e417a6de6cd2318205c7466760fa6646da21cca356de }, -- Art. 146(2)
  { art := 14600, para :=  201, textSha := 0x511a75259ea4c122de548755dd93673f6da711af6e235eee5e4c919350fe850f }, -- Art. 146(2^1)
  { art := 14600, para :=  202, textSha := 0xa5fedfff789870349ac8a2e46cab0eaf3498ecfbca7a766cafe599d1f189a569 }, -- Art. 146(2^2)
  { art := 14600, para :=  203, textSha := 0x49883eb02115a21c4b947b2a59da6da284019a7ccbf884395082eedfbcec93ec }, -- Art. 146(2^3)
  { art := 14600, para :=  300, textSha := 0x4fde2a81d402b0c898be5e70b8ee382c00376ec250233807b482ae209e1487d6 }, -- Art. 146(3)
  { art := 14600, para :=  400, textSha := 0x5532df7dfca393d40718968d06f6f4cb6f1b3d7d463467274755e8ccf3ebc658 }, -- Art. 146(4)
  { art := 14600, para :=  500, textSha := 0xd48e330d625e5211128b9f4a033dfce5a81dece2c29ce7a3d156dd88a8b16294 }, -- Art. 146(5)
  { art := 14600, para :=  506, textSha := 0x9bca6ce13be99c1164570adf46f2aa7e70754604b71a09123529505a8872a5be }, -- Art. 146(5^6)
  { art := 14600, para :=  507, textSha := 0xa53601e4a37f622666d71959cb7519bc13f42c3b8bd56fe36601b588fa8e25d6 }, -- Art. 146(5^7)
  { art := 14600, para :=  508, textSha := 0xbbd14d8e1dcfebe6b76bcc370734200ccdb90b24b7c678651e733a53454b0bec }, -- Art. 146(5^8)
  { art := 14600, para :=  509, textSha := 0x601f0d555ef27111bdb2ccec4cfe713ae98571b019cff2e6cedce1bf4e8d3d96 }, -- Art. 146(5^9)
  { art := 14600, para :=  600, textSha := 0x676537c3f3999c1e1244cb0b309f472b068e5ce300b427eef63a955865b3a77b }, -- Art. 146(6)
  { art := 14600, para :=  700, textSha := 0xbd254faca2bb029b686e0f30a850e1c4f8d2ce63b825d2d23a0dfa7000c6a5ab }, -- Art. 146(7)
  { art := 14600, para :=  800, textSha := 0xd267b77e1648ae0859584fd76ed492373d2d130f447ee174bedbd8b0e9ec4ab3 }, -- Art. 146(8)
  { art := 14600, para :=  900, textSha := 0x858b14c93e858442e1d257d92627cfbb845fb974a17de85f26a310d4c4a908b9 }, -- Art. 146(9)
  { art := 14600, para :=  901, textSha := 0x36c57edbefb8efac5cd0645c8ee43200aaba7f6117bf6a115b74aa8b1bcd178f }, -- Art. 146(9^1)
  { art := 14600, para :=  902, textSha := 0xfefffbf8f8c2432368fb428e326f8a1a8f069703aefe59d6635207228db47362 }, -- Art. 146(9^2)
  { art := 14600, para := 1000, textSha := 0xdd39bdd7746feae53ef3165d7c392b69b676dbb9d1f8ba4cfed88761d25b9875 }, -- Art. 146(10)
  { art := 14600, para := 1100, textSha := 0x259a2d906ac31236409003e1ce75cf242a5f5e1b0703cc6f5f0544c8442a85b8 }, -- Art. 146(11)
  { art := 14600, para := 1200, textSha := 0x96d5efb4c07d3c04809cda5949a2ff86183b1b01c677f991574e8dfc27d5b727 }, -- Art. 146(12)
  { art := 14700, para :=  100, textSha := 0xcc45c33bf46a4a02df450ea98b79cc7d960bdb7d76c6a5a00d764210dfe8bf22 }, -- Art. 147(1)
  { art := 14700, para :=  101, textSha := 0x61904736989ed015fcd3af4b341b8186e7c8005f1194f9647df6638eceb2c84b }, -- Art. 147(1^1)
  { art := 14700, para :=  300, textSha := 0x6299ae1503443e8f5abf89af68327c5925b1baef90a7dd9418490a8429a4e266 }, -- Art. 147(3)
  { art := 14700, para :=  301, textSha := 0x85690006bd9a93bfa0873a07309fe02744ccbb6961f39657627612b24e779824 }, -- Art. 147(3^1)
  { art := 14700, para :=  302, textSha := 0xaece9689a362ad3844c670cdd3afabf6fb36fcbdb42caee6e3b0f7c7daab7731 }, -- Art. 147(3^2)
  { art := 14700, para :=  400, textSha := 0x571436de15cf33967ec9fdc1861cb1ac9d3ea9d208e56164fdc1e9c18e8b4944 }, -- Art. 147(4)
  { art := 14700, para :=  500, textSha := 0xf26c5f2719e547d2bbd1e78db654fd77c3cfe07ff102f4bfa354c850dad25b8a }, -- Art. 147(5)
  { art := 14700, para :=  600, textSha := 0x2758437b74f1dbaec01fd19d90553201d40e54dfd23422c3360f8845759cca11 }, -- Art. 147(6)
  { art := 14700, para :=  700, textSha := 0x525d66d2acdcc11842ae0ad743b10e7e8c5337c8c9a965ddd928de6f7d396252 }, -- Art. 147(7)
  { art := 14700, para :=  800, textSha := 0x9ba8c56358b9884cded6818ccbef7f4a4e87bd72cc6a2cca10c75c6080ae3565 }, -- Art. 147(8)
  { art := 14700, para :=  900, textSha := 0x00218206002533e866253fda49d0ae1a6323aa5d391f55ba81d5a75e38a090c0 }, -- Art. 147(9)
  { art := 14700, para := 1000, textSha := 0x8088a0fabd09395248f82344e2ae955312b37d4121c3767e32308f397b1681e5 }, -- Art. 147(10)
  { art := 14700, para := 1100, textSha := 0x1edaf0f451055e0eee865906359a3afe7d0a29d29de9a444bb2f29dd9b818981 }, -- Art. 147(11)
  { art := 14700, para := 1200, textSha := 0x588d0f0cf1aa8fc0510290e5553958226dbe7a783ddb7d4bb6db640db2a49335 }, -- Art. 147(12)
  { art := 14700, para := 1300, textSha := 0x587440033965f3dd41cc74a1967ce8cb1eec3dfefedf0e987605d2a8fc9f2a31 }, -- Art. 147(13)
  { art := 14700, para := 1400, textSha := 0xb07f802c5ae62b9e8eb63915931797438b36cf562a0327c09cde95d1b659049b }, -- Art. 147(14)
  { art := 14700, para := 1500, textSha := 0x888c949d46789c2f516165a6e2b82ee14371e5e64810384efd5bce6790fd8d5d }, -- Art. 147(15)
  { art := 14700, para := 1600, textSha := 0x783d2da228fde3eeb0f46ab551b78a4fde29e22c1d1aefa5ae8c15206f4cfe11 }, -- Art. 147(16)
  { art := 14700, para := 1700, textSha := 0x4c6733ea1aa65a7533aaceedd970f545fec4bab228a60d4b0c5e85006533513f }, -- Art. 147(17)
  { art := 14700, para := 1800, textSha := 0xe01425ffbf5a6b6c808f83c59b63a2a92f546bacff4fa0923a2f1e56934d1d8d }, -- Art. 147(18)
  { art := 14700, para := 1900, textSha := 0x6b76fbc72b092feeaa467aa070ac1728351f3e6e90ba5dde8feffd24d2b97fc3 }, -- Art. 147(19)
  { art := 14700, para := 2000, textSha := 0x21f4d11f62f92314b6fc729feb712c0016cc9dcefb8320d6a18af7bc1d968044 }, -- Art. 147(20)
  { art := 14700, para := 2100, textSha := 0x8b0c5136fed3cdb488caae2e4cfa45969e0ae21ff9037347441c02f1346e085c }, -- Art. 147(21)
  { art := 14700, para := 2200, textSha := 0xfccd0f1214d6b5645c10cfc2518315d985985e5651edc35d1542f5f64d884e32 }, -- Art. 147(22)
  { art := 14701, para :=    0, textSha := 0x198ff3166c17e4222c36fdef0c50283dfb78253e5db71dc2f1b8e2b564f51150 }, -- Art. 147^1
  { art := 15600, para :=    0, textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156
  { art := 15700, para :=  100, textSha := 0xbd8aed4321eeb73f6a12c0c5ec421357c8438eabcab9e70124c6e77ae33b8ae4 }, -- Art. 157(1)
  { art := 15700, para :=  200, textSha := 0x93ed1a0460998f3dc83e6a1a2b5549b2bc792c439f7d43fcd9928c528f076dee }, -- Art. 157(2)
  { art := 15701, para :=    0, textSha := 0xf432d2a0b6965436a5f628207840d0e5b715e19241a004563443589c2f4f9de7 }, -- Art. 157^1
  { art := 15702, para :=    0, textSha := 0xc47f02fb79b2a953c29137a512d68f87c063d04bd4272415d11ad13cfb3bc876 }, -- Art. 157^2
  { art := 15704, para :=    0, textSha := 0xf1a3a0f723e6d3cfc5aba54a402d9b9b56de0692c32e1ce6667e2b723f207c3e }, -- Art. 157^4
  { art := 15705, para :=    0, textSha := 0xe769206004f07a4922905e067378d2f3fb0b4783e19c15a1b6fe10dcdb2d77be }, -- Art. 157^5
  { art := 15706, para :=    0, textSha := 0x1024a6a098e59f7d093f4fbb5e09e74253a2401eaae1f8025c4f7523bc6b833f }, -- Art. 157^6
  { art := 15707, para :=    0, textSha := 0x3a9b693ff36eb2e89411ee6ba27520259421b891f57ff3a92d30a88ce4f56d98 }, -- Art. 157^7
  { art := 15708, para :=    0, textSha := 0x41b8786bc36326e7e0d352aa60db0d73e17a80eed2c4f60af21f6f62e5c300db }, -- Art. 157^8
  { art := 15709, para :=    0, textSha := 0x92648d3dbe91a096e9f2d8e27481090d4c872cc291fc0e9e38cc4de961bbb66d }, -- Art. 157^9
  { art := 16800, para :=  100, textSha := 0xd6fa0d88f9d8c6d8a87215a4991ccf7d9a2abd7c466f1c79d18695aa8ff6728e }, -- Art. 168(1)
  { art := 16800, para :=  101, textSha := 0x5db6826c5fbc607e20c42b3631bc0b8c145f537f9c0e0ef69256b8015559d901 }, -- Art. 168(1^1)
  { art := 16800, para :=  102, textSha := 0x5b2715c5f2c094796a78b67c186a371745c3156a96bfdda7f408ed33df3f93c0 }, -- Art. 168(1^2)
  { art := 16800, para :=  103, textSha := 0xb73d86f9a9e59cea0fbf26824db9a2eb31a17aba9ccec4484d822b7c4cb3aa63 }, -- Art. 168(1^3)
  { art := 16800, para :=  104, textSha := 0x4e13d7e8ede35da9a5b32036d44d284171bf921d6ac5fb3c07bad721a14422a0 }, -- Art. 168(1^4)
  { art := 16800, para :=  105, textSha := 0x022fd8ab78ea1f115055c12ad5624281812b5f95a1f9cdaa894ff4c5257e416d }, -- Art. 168(1^5)
  { art := 16800, para :=  106, textSha := 0x99036e9db0c3edceaaa2ca7e19187087968f632aecfa511845e3c5a59a585697 }, -- Art. 168(1^6)
  { art := 16800, para :=  200, textSha := 0xb3dd6df1b66789f9097c518f3ae3b0a9e6ac368ddb42d98e4d555e98a63447b6 }, -- Art. 168(2)
  { art := 16800, para :=  201, textSha := 0x6c9e4710a1e24391c1b81cf053cc884f4a81c736e81820d30c083a82fd26b37a }, -- Art. 168(2^1)
  { art := 16800, para :=  202, textSha := 0x1cc4da5709f4e9c924676b077abfa7582e22ae7b5dcc3072434315a60b08e6ba }, -- Art. 168(2^2)
  { art := 16800, para :=  203, textSha := 0x49883eb02115a21c4b947b2a59da6da284019a7ccbf884395082eedfbcec93ec }, -- Art. 168(2^3)
  { art := 16800, para :=  300, textSha := 0x0f2182cd72a874ba386c9671072e0895aa516d766f055b6b4a93e0482edf1c0f }, -- Art. 168(3)
  { art := 16800, para :=  400, textSha := 0xc055df98b2a562b6afcbc56ee6e86682cb29e9d23d7c0bd69abe0a81e589be29 }, -- Art. 168(4)
  { art := 16800, para :=  500, textSha := 0x9c01f68f350b57b616d657d7d20ad7e644ece4067dfc1b95013be0e108719356 }, -- Art. 168(5)
  { art := 16800, para :=  601, textSha := 0x6e08f2b1c0098f5e50e1a701a0db9d48bf1cca6ac594c6c99751e123cbad78b5 }, -- Art. 168(6^1)
  { art := 16800, para :=  700, textSha := 0xec9f8fcdb7aab4495356fd325d7ead6834cee62783b6159c77eae507bbc43d8b }, -- Art. 168(7)
  { art := 16800, para :=  702, textSha := 0x72baef0d2d1cd045115171940b1c106ad687bb8980aea2d904b48ba53ceda277 }, -- Art. 168(7^2)
  { art := 16800, para :=  800, textSha := 0xf070357f7d30925dec91b41be65fe163cd959c96d0cbc8d52d8593cd8b22ef0e }, -- Art. 168(8)
  { art := 16800, para := 1000, textSha := 0x96ab47df4d60bd95dd0020d2e5e2c77f6b05322784f7e9bc4b408ec722c31ab8 }, -- Art. 168(10)
  { art := 16800, para := 1100, textSha := 0x5ab7075aea11b0e110136e1d521f023e63fd6ac279a54ceccd50955ad3957a66 }, -- Art. 168(11)
  { art := 16900, para :=  100, textSha := 0x1f1ca74ee48bacaf7f531bd708c9bc1bccf39758de95843135115b5a14c47574 }, -- Art. 169(1)
  { art := 16900, para :=  101, textSha := 0xe28595f8ce52c2524fefafb3dcdf1e0de71c9ed059595cdcd99d572b1b5ba90d }, -- Art. 169(1^1)
  { art := 16900, para :=  300, textSha := 0x21e455d3c504fea04f0ee8ea320576dd657c9911015722cf6e3fc02c59d2e221 }, -- Art. 169(3)
  { art := 16900, para :=  302, textSha := 0x12ae8fc9f49460e118bc464b4cd24a5d291af8e4d2e13715c7c2f8ad1f5fa891 }, -- Art. 169(3^2)
  { art := 16900, para :=  400, textSha := 0x2b0ce7f0438d53a21b4a4697a7d52d652005a35bdfebb108b4da2bcfe4fb17c1 }, -- Art. 169(4)
  { art := 16901, para :=    0, textSha := 0x365c9ae6c43402880ec9f279b34884cd4eac35870ec1f2a38878b8e3c3ad715e }, -- Art. 169^1
  { art := 16902, para :=    0, textSha := 0x6f369cc50a8fd7d44060125dcc2e1dec2993a0d490f7c17f8188a0fef71b0425 }, -- Art. 169^2
  { art := 22001, para :=    0, textSha := 0x95acf7add76ef837537f7ebc794ac040e29efdcc447472937e23a4f30ff2b3c0 }, -- Art. 220^1
  { art := 22002, para :=  100, textSha := 0x6390ea59d5a7363f45fdf4e54fa0811ce7481375fec905795fa7444a974bfab9 }, -- Art. 220^2(1)
  { art := 22002, para :=  200, textSha := 0xc955826abd6529eb1bc94d34a3ceb04f9ff9fecbc0ec91cd7fc1bc6d7290a7a9 }, -- Art. 220^2(2)
  { art := 22003, para :=  100, textSha := 0x89d52f61133aba05877fa20a0947f2f9190847e7c9ee8ed8cd70e2118e704ade }, -- Art. 220^3(1)
  { art := 22004, para :=  100, textSha := 0xfdb3c101f0afb49f7453e1675a13b74044284a3323069dbb148cc0411af30ddd }, -- Art. 220^4(1)
  { art := 22004, para :=  200, textSha := 0xbf00d37bc7df4cca9e386bc8e18c314cca58d6f5f420d083eaa0a464e113b29c }, -- Art. 220^4(2)
  { art := 22005, para :=    0, textSha := 0x3453946858a564a26ce7f0285b3bb18e1c2444aeea1be226a9ee4ac55d15dfba }, -- Art. 220^5
  { art := 22006, para :=  100, textSha := 0xd4ffaf3ea39c8e8a38339abe30a45c55072c67d80c880730c96d421296d0c361 }, -- Art. 220^6(1)
  { art := 22006, para :=  200, textSha := 0x08eea5dc9b2c9ec4f3c20a06d32f35fd913bf8e228323d6fbd1022f17603a9b2 }, -- Art. 220^6(2)
  { art := 22006, para :=  201, textSha := 0x24610803c5badea8d4f31d7e77e7deff46568be59adfdd482f424436ff15b179 }, -- Art. 220^6(2^1)
  { art := 22006, para :=  202, textSha := 0xdf117f26b7452af6fb610552fa1fc74a033192053fc70557d90d06a4f6f67898 }, -- Art. 220^6(2^2)
  { art := 22006, para :=  203, textSha := 0x49883eb02115a21c4b947b2a59da6da284019a7ccbf884395082eedfbcec93ec }, -- Art. 220^6(2^3)
  { art := 22006, para :=  300, textSha := 0x5e9468e75f221884f3b75aa4ece11caaeca5b4af74c2e51983d69482488c77ec }, -- Art. 220^6(3)
  { art := 22006, para :=  400, textSha := 0x7a24582456808ec78a85a9c550567fe697f088fb48e1be6814bdd6b43bc14f04 }, -- Art. 220^6(4)
  { art := 22006, para :=  500, textSha := 0xe37fab04076b1e48d41c1c5d115fa69e52a475ebf2dcc85c562b2f4c1cbbae26 }, -- Art. 220^6(5)
  { art := 22006, para :=  600, textSha := 0x821407098e2d9f279f17ac5e5a82d5e3f24c39c0ec754c4687e14b69354212e1 }, -- Art. 220^6(6)
  { art := 22006, para :=  700, textSha := 0x2b8a9d445955fd94f258dcb238c4f123e5c8be3545a3de72fad74ec0bb88a735 }, -- Art. 220^6(7)
  { art := 22007, para :=  100, textSha := 0x4c448ac5811811b28a3dc98c1ab6820bc0aa52412fe58e510c2933552414e923 }, -- Art. 220^7(1)
  { art := 22007, para :=  101, textSha := 0xb400afef0e09b912e271f438d8089e2d0472acd99d3b1de6496aefc5916ad9a9 }, -- Art. 220^7(1^1)
  { art := 22007, para :=  200, textSha := 0x322c02479bc4666e9d69ed420814d5a4ba2949a4999eb7d09a713719357e77c7 }, -- Art. 220^7(2)
  { art := 22007, para :=  300, textSha := 0x2b0ce7f0438d53a21b4a4697a7d52d652005a35bdfebb108b4da2bcfe4fb17c1 }  -- Art. 220^7(3)
]

/-- Combined 177 active statutory citations for Lane A Payroll (`T05` 54 + `T06` 123). -/
def payroll_specA_cites : List Cite :=
  payroll_specA_t05_cites ++ payroll_specA_t06_cites

/-- Check that a pinned `Cite` exists, is active (not repealed/eliminated), and matches the SHA-256 digest in `t`. -/
def citeMatchesTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Dispatch a payroll citation to `T05.tree` (`art < 13500`) or `T06.tree` (`art ≥ 13500`). -/
def citeMatchesPayrollTrees (c : Cite) : Bool :=
  if c.art < 13500 then citeMatchesTree RoFiscal.Generated.CF.T05.tree c
  else citeMatchesTree RoFiscal.Generated.CF.T06.tree c

/-- Check whether an article is confirmed repealed in `t`. -/
def artRepealedInTree (t : ATree) (art : Desig) : Bool :=
  match t.find art with
  | some a => a.repealed
  | none => false

/-- Check whether a specific paragraph is confirmed repealed in `t`. -/
def paraRepealedInTree (t : ATree) (art para : Desig) : Bool :=
  match t.find art with
  | some a => match a.paras.find para with
      | some p => p.repealed
      | none => false
  | none => false

theorem payroll_specA_cites_count :
    payroll_specA_t05_cites.length = 54 ∧
    payroll_specA_t06_cites.length = 123 ∧
    payroll_specA_cites.length = 177 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 177 Title IV & Title V payroll statutory nodes is live
    and byte-identical (after `normalize_v1`) to `T05.tree` and `T06.tree` from official `legislatie.just.ro`! -/
theorem payroll_specA_cites_fresh :
    payroll_specA_t05_cites.all (citeMatchesTree RoFiscal.Generated.CF.T05.tree) = true ∧
    payroll_specA_t06_cites.all (citeMatchesTree RoFiscal.Generated.CF.T06.tree) = true ∧
    payroll_specA_cites.all citeMatchesPayrollTrees = true := by
  decide +kernel

/-- Negative control: mutating any single digit of a cited SHA-256 hash immediately fails `citeMatchesPayrollTrees`. -/
theorem payroll_specA_cites_catches_mutation :
    citeMatchesPayrollTrees { art := 7700, para := 400, textSha := 12345 } = false ∧
    citeMatchesPayrollTrees { art := 14600, para := 506, textSha := 99999 } = false := by
  decide +kernel

/-- Corpus sentinels: repealed sector-exemption & historical payroll articles/paragraphs are confirmed
    repealed in `T05.tree` and `T06.tree` (`OUG 156/2024`, `Legea 141/2025`, `OUG 115/2023`, etc.). -/
theorem payroll_repealed_sentinels :
    artRepealedInTree RoFiscal.Generated.CF.T05.tree 6001 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T05.tree 7900 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T06.tree 13801 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T06.tree 13802 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T06.tree 13803 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T06.tree 13804 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T06.tree 13805 = true ∧
    artRepealedInTree RoFiscal.Generated.CF.T06.tree 15703 = true ∧
    paraRepealedInTree RoFiscal.Generated.CF.T06.tree 14600 501 = true ∧
    paraRepealedInTree RoFiscal.Generated.CF.T06.tree 14600 505 = true ∧
    paraRepealedInTree RoFiscal.Generated.CF.T06.tree 16800 501 = true ∧
    paraRepealedInTree RoFiscal.Generated.CF.T06.tree 16800 600 = true ∧
    paraRepealedInTree RoFiscal.Generated.CF.T06.tree 22003 200 = true ∧
    paraRepealedInTree RoFiscal.Generated.CF.T06.tree 22003 300 = true := by
  decide +kernel

/-- All external primary legislative acts driving 2025-2026 payroll (HG 1506/2024, HG 146/2026,
    OUG 156/2024, OUG 89/2025, OUG 8/2026, Legea 165/2018, OMF 4679/2024, OMF 484/280/2025,
    Legea 201/2025, OMF 1254/1188/2026, OUG 93/2023, OG 16/2022) are SHA-256 pinned in Batch A/B. -/
theorem payroll_external_acts_pinned :
    (findBatchAActPin "hg_1506_2024").isSome = true ∧
    (findBatchAActPin "hg_146_2026").isSome = true ∧
    (findBatchAActPin "oug_156_2024").isSome = true ∧
    (findBatchAActPin "oug_89_2025").isSome = true ∧
    (findBatchAActPin "oug_8_2026").isSome = true ∧
    (findBatchBActPin "legea_165_2018").isSome = true ∧
    (findBatchBActPin "omf_4679_2024").isSome = true ∧
    (findBatchBActPin "omf_484_280_2025").isSome = true ∧
    (findBatchBActPin "legea_201_2025").isSome = true ∧
    (findBatchBActPin "omf_1254_1188_2026").isSome = true ∧
    (findBatchBActPin "oug_93_2023").isSome = true ∧
    (findBatchBActPin "og_16_2022").isSome = true := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers, Statutory Dates, Rates, and Typed Blockers
-/

/-- Exact `max(0, q)` on core Lean `Rat`. -/
def ratMaxZero (q : Rat) : Rat :=
  if q ≤ 0 then 0 else q

/-- Exact `min(a, b)` on core Lean `Rat`. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact conversion of a EUR amount (in euro-cents, i.e. `eur * 100`) to RON bani at a 4-decimal BNR rate (`ron4`).
    Exact rational identity: `(eurCents / 100) * (ron4 / 10000) * 100 = (eurCents * ron4) / 10000` bani. -/
def eurCentsToRonBaniRat (eurCents : Nat) (bnrEurRon4 : Nat) : Rat :=
  ((eurCents * bnrEurRon4 : Nat) : Rat) / 10000

/-- Exact conversion of whole EUR to RON bani at a 4-decimal BNR rate (`ron4`).
    `(eurWhole * ron4) / 100` bani exact! -/
def eurWholeToRonBaniRat (eurWhole : Nat) (bnrEurRon4 : Nat) : Rat :=
  ((eurWhole * bnrEurRon4 : Nat) : Rat) / 100

/-- Scope identifier for pre-2025 dates outside the 2025-2026 payroll formalization window. -/
def scopeIdPre2025Payroll : Nat := 76002025

/-- Scope identifier for invalid calendar/working-day denominator (`totalWorkingDaysInMonth = 0`). -/
def scopeIdInvalidWorkingDays : Nat := 14605600

/-- Transitional/fact key identifier for unknown `OUG 156/2024 Art. LXVI(2)` / `OUG 89/2025 Art. III(2)` base-salary reduction check. -/
def factKeyBaseSalaryNotReduced : FactKey := .transitionalAct 15606602

/-- Fact key identifier for unknown `Art. 76(4^1) lit. c)` housing-exemption eligibility conditions. -/
def factKeyHousingConditions : FactKey := .transitionalAct 76040103

/-- Fact key identifier for unknown `Art. 146(5^7)` part-time / low-wage CAS & CASS floor exception status. -/
def factKeyPartTimeFloorException : FactKey := .transitionalAct 14605700

/-- Statutory date anchors for 2025-2026 Romanian payroll. -/
def day2025Jan1 : Day := ymd 2025 1 1
def day2026Jan1 : Day := ymd 2026 1 1
def day2026Mar1 : Day := ymd 2026 3 1
def day2026Jul1 : Day := ymd 2026 7 1
def day2027Jan1 : Day := ymd 2027 1 1
def day2027Apr1 : Day := ymd 2027 4 1

/-- Statutory payroll contribution and tax rates (`Art. 64(1)`, `Art. 78(2)`, `Art. 138`, `Art. 156`, `Art. 220^3(1)`). -/
def pitSalaryRate : Rate := { num := 10, den := 100, den_pos := by omega }
def casEmployeeRate : Rate := { num := 25, den := 100, den_pos := by omega }
def casEmployerNormalRate : Rate := { num := 0, den := 100, den_pos := by omega }
def casEmployerDeosebiteRate : Rate := { num := 4, den := 100, den_pos := by omega }
def casEmployerSpecialeRate : Rate := { num := 8, den := 100, den_pos := by omega }
def cassEmployeeRate : Rate := { num := 10, den := 100, den_pos := by omega }
def camEmployerRate : Rate := { num := 225, den := 10000, den_pos := by omega }
def benefits33CapRate : Rate := { num := 33, den := 100, den_pos := by omega }
def unionDuesCapRate : Rate := { num := 1, den := 100, den_pos := by omega }

/-!
## 3. National & Sector Minimum Wages (2025-2026) & Complete Repeal of Sector Exemptions

- General national minimum wage:
  - `2025-01-01..2026-06-30`: `4,050 lei` (`HG nr. 1506/2024`, Art. 1)
  - `2026-07-01+`: `4,325 lei` (`HG nr. 146/2026`, Art. 1)
- Sector minimum wages (`OUG nr. 156/2024`, repealing `OUG nr. 93/2023` via Art. LXVIII):
  - Construction: `4,582 lei` (`Art. LXIX(1)`)
  - Agriculture & food industry: `4,050 lei` (`Art. LXX(1)`), rising to general floor `4,325 lei` from `2026-07-01` under `HG 146/2026`
- Complete repeal of sector tax/CAS facilities effective `2025-01-01` (`OUG nr. 156/2024 Art. LXIV pct. 7, 8, 10-13` & `Art. LXV(3)`):
  - IT (`Art. 60 pct. 2`, `Art. 138^4`), Construction (`Art. 60 pct. 5`, `Art. 138^1`), Agri-food (`Art. 60 pct. 7`, `Art. 138^2`),
    plus `Art. 60^1` and `Art. 138^5` are ALL repealed starting January 2025 income!
-/

/-- Employer/employee economic sector for minimum-wage floor and repealed-facility verification. -/
inductive PayrollSector where
  | general
  | it
  | construction
  | agriFood
deriving DecidableEq, Repr

/-- Active individual `Art. 60` PIT exemptions in 2025-2026 (only severe/accentuated disability and R&D projects survive!). -/
inductive ActivePitExemption where
  | none
  | severeOrAccentuatedDisability  -- Art. 60 pct. 1 lit. b)
  | rdInnovationProject            -- Art. 60 pct. 3
deriving DecidableEq, Repr

/-- Statutory working conditions for employer CAS (`Art. 138 lit. b), c)`). -/
inductive WorkingConditions where
  | normal     -- 0% employer CAS
  | deosebite  -- +4% employer CAS (Art. 138 lit. b))
  | speciale   -- +8% employer CAS (Art. 138 lit. c))
deriving DecidableEq, Repr

/-- Employer CAS rate for working conditions (`Art. 138 lit. b), c)`). -/
def employerCasRate : WorkingConditions → Rate
  | .normal => casEmployerNormalRate
  | .deosebite => casEmployerDeosebiteRate
  | .speciale => casEmployerSpecialeRate

/-- General national gross minimum wage in bani approved by Government Decision (`HG 1506/2024`, `HG 146/2026`).
    Returns `none` for dates before `2025-01-01`. -/
def generalMinWageBani (d : Day) : Option Nat :=
  if d < day2025Jan1 then none
  else if d < day2026Jul1 then some (mw2025GrossLei * 100)       -- 4,050.00 RON (405,000 bani)
  else some (mw2026Jul1GrossLei * 100)                           -- 4,325.00 RON (432,500 bani)

/-- Sector statutory gross minimum wage in bani (`OUG 156/2024 Art. LXIX-LXX` & `HG 1506/2024` / `HG 146/2026`).
    No sector may fall below the general national minimum wage once `HG 146/2026` raises it to `4,325 lei` on `2026-07-01`. -/
def sectorMinWageBani (s : PayrollSector) (d : Day) : Option Nat :=
  match generalMinWageBani d with
  | none => none
  | some genMW =>
      match s with
      | .general | .it => some genMW
      | .construction => some (max constructionMinWage2025Bani genMW)
      | .agriFood => some (max agriFoodMinWage2025Bani genMW)

/-- Lowest active national minimum wage in force during the month (`Art. 77(3)`, `Art. 76(4^1) lit. c)`, `Art. 135^1(2)`).
    Used for personal deductions, the 20% housing sub-cap, and the Art. 146(5^6)/168(6^1) part-time floor. -/
def lowestActiveMinWageBani (d : Day) : Option Nat :=
  generalMinWageBani d

/-- Annual Jan-1 national minimum wage selector (`Art. 135^1(3)`): `4,050 lei` for both full 2025 and full 2026! -/
def jan1MinWageBani (year : Nat) : Option Nat :=
  if year == 2025 || year == 2026 then some (mw2025GrossLei * 100)
  else none

/-- Under `OUG nr. 156/2024 Art. LXIV pct. 7, 8, 10-13` & `Art. LXV(3)`, ALL sector PIT exemptions
    (IT, construction, agri-food) and reduced CAS Pillar II exemptions (`Arts. 138^1-138^5`) are repealed from `2025-01-01`. -/
def sectorPitExemptionActive (_s : PayrollSector) (d : Day) : Bool :=
  decide (d < day2025Jan1)

def sectorCasReductionActive (_s : PayrollSector) (d : Day) : Bool :=
  decide (d < day2025Jan1)

/-!
## 4. Non-Taxable Minimum-Wage Slice (`300 -> 200 lei`, `OUG 156/2024 Art. LXVI` & `OUG 89/2025 Art. III`)

- `2025-01-01..2025-12-31` (`OUG 156/2024 Art. LXVI`):
  - `300 lei/month` exempt from PIT, CAS, CASS, CAM.
  - Base gross == HG MW (`4,050 lei`), gross `Art. 76(1)-(3)` excl. meal/holiday vouchers & `indemnizația de hrană` `≤ 4,300 lei`.
  - Part-time CAS/CASS floor reduced by `300 lei` (`4,050 - 300 = 3,750 lei`).
- `2026-01-01..2026-06-30` (`OUG 89/2025 Art. III`):
  - `300 lei/month` exempt; base == statutory MW (`4,050 lei`); gross cap `≤ 4,300 lei`; floor reduced by `300 lei` (`3,750 lei`).
- `2026-07-01..2026-12-31` (`OUG 89/2025 Art. III`):
  - `200 lei/month` exempt; base == statutory MW (`4,325 lei`, or construction `4,582 lei` by `act normativ` `≤ 4,600`); gross cap `≤ 4,600 lei`;
    floor reduced by `200 lei` (`4,325 - 200 = 4,125 lei`).
- `2027-01-01+`: statutory sunset (`OUG 89/2025 Art. III(6)` -> `0 lei` slice, `0 lei` floor reduction).
-/

/-- Active statutory parameters for the non-taxable minimum-wage slice on day `d`. -/
structure SliceWindowParams where
  maxSliceBani : Nat
  grossCapBani : Nat
  floorReductionBani : Nat
  allowsNormativeActSectorMW : Bool  -- `false` in 2025 (`HG` only, OUG 156/2024); `true` in 2026 (`act normativ`, OUG 89/2025)
deriving DecidableEq, Repr

/-- Resolve the statutory non-taxable slice parameters for income-month day `d`. -/
def sliceWindowParams (d : Day) : Option SliceWindowParams :=
  if d < day2025Jan1 then none
  else if d < day2026Jan1 then
    some { maxSliceBani := oug156NonTaxableSlice2025Bani
           grossCapBani := oug156GrossCap2025Bani
           floorReductionBani := oug156NonTaxableSlice2025Bani
           allowsNormativeActSectorMW := false }
  else if d < day2026Jul1 then
    some { maxSliceBani := oug89NonTaxableSliceH1_2026Bani
           grossCapBani := oug89GrossCapH1_2026Bani
           floorReductionBani := oug89NonTaxableSliceH1_2026Bani
           allowsNormativeActSectorMW := true }
  else if d < day2027Jan1 then
    some { maxSliceBani := oug89NonTaxableSliceH2_2026Bani
           grossCapBani := oug89GrossCapH2_2026Bani
           floorReductionBani := oug89NonTaxableSliceH2_2026Bani
           allowsNormativeActSectorMW := true }
  else
    some { maxSliceBani := 0
           grossCapBani := 0
           floorReductionBani := 0
           allowsNormativeActSectorMW := true }

/-- Required contractual gross base salary for the non-taxable slice on day `d`. -/
def sliceRequiredBaseBani (s : PayrollSector) (d : Day) : Option Nat :=
  match sliceWindowParams d with
  | none => none
  | some p =>
      if p.allowsNormativeActSectorMW then sectorMinWageBani s d
      else generalMinWageBani d

/-- Input facts for evaluating the `300 -> 200 lei` non-taxable minimum-wage slice. -/
structure SliceCheckInput where
  incomeMonthDay : Day
  sector : PayrollSector
  isFullTimeCimOrService : Bool
  isBaseFunction : Bool
  contractBaseSalaryBani : Nat
  /-- `some true` = confirmed no base salary reduction in anti-abuse window;
      `some false` = base salary was reduced (disqualified);
      `none` = unknown (blocks via `Verdict` unless already disqualified by a known fact!). -/
  baseSalaryNotReduced : Option Bool
  /-- Monthly gross income under `Art. 76(1)-(3)` EXCLUDING meal vouchers, holiday vouchers, and `indemnizația de hrană`. -/
  grossArt76_1_3ExclVouchersAndFoodAllowBani : Nat
  /-- Working days in month for which contract was active at statutory MW (`alin. (4)` proration). -/
  daysAtMinWage : Nat
  /-- Total working days in the month (must be `> 0`). -/
  totalWorkingDaysInMonth : Nat
deriving DecidableEq, Repr

/-- Evaluate the exact rational non-taxable minimum-wage slice (in bani) under `OUG 156/2024 Art. LXVI`
    & `OUG 89/2025 Art. III`. Short-circuits to `.value 0` on any known disqualifier before inspecting
    optional anti-abuse evidence `baseSalaryNotReduced`! -/
def evalNonTaxableSliceBaniRat (inp : SliceCheckInput) : Verdict Rat :=
  if inp.totalWorkingDaysInMonth == 0 then
    .blocked (.outOfScope scopeIdInvalidWorkingDays)
  else
    match sliceWindowParams inp.incomeMonthDay, sliceRequiredBaseBani inp.sector inp.incomeMonthDay with
    | none, _ | _, none => .blocked (.outOfScope scopeIdPre2025Payroll)
    | some params, some reqBase =>
        if params.maxSliceBani == 0 then .value 0
        else if !inp.isFullTimeCimOrService || !inp.isBaseFunction then .value 0
        else if inp.contractBaseSalaryBani != reqBase then .value 0
        else if inp.grossArt76_1_3ExclVouchersAndFoodAllowBani > params.grossCapBani then .value 0
        else
          match inp.baseSalaryNotReduced with
          | some false => .value 0
          | none => .blocked (.missing [factKeyBaseSalaryNotReduced])
          | some true =>
              let effDays := min inp.daysAtMinWage inp.totalWorkingDaysInMonth
              .value (((params.maxSliceBani * effDays : Nat) : Rat) / (inp.totalWorkingDaysInMonth : Rat))

/-!
## 5. Meal Vouchers, Value Vouchers, Occasional Gifts (`Art. 76(4) lit. a)`), and `33%` Benefits Cap (`Art. 76(4^1)`)

- Meal voucher statutory maximum nominal value timeline (`Legea 165/2018 Art. 14` & joint orders):
  - `2024-10-01..2025-03-31`: `40.04 RON` (`OMF 4679/2024`)
  - `2025-04-01..2025-10-31`: `40.18 RON` (`OMF 484/280/2025`, remains in force Oct 2025)
  - `2025-11-01..2026-09-30`: `45.00 RON` (`Legea 201/2025`)
  - `2026-10-01..2027-03-31`: `45.00 RON` (`OMF 1254/1188/2026`)
- Tax treatment of meal vouchers:
  - Within statutory cap: `10% PIT` (`Art. 76(3) lit. h)`) + `10% CASS` (`Art. 157(1) lit. ț)`, `Art. 157(2)`),
    EXEMPT from `25% CAS` (`Art. 142 lit. r)`) and `2.25% CAM` (`Art. 220^4(2)`).
  - Excess above statutory cap: FULLY TAXED (`25% CAS` + `10% CASS` + `10% PIT` + `2.25% CAM`).
- Occasional gifts (`Art. 76(4) lit. a)` & `Art. 142 lit. b)`): `≤ 300 lei / person / occasion` exempt from ALL 4
  (HG 1/2016 Titlul IV pct. 12 & Titlul V pct. 5 still cite stale `150 lei` — DO NOT USE!).
- `33%` monthly cumulated benefits ceiling (`Art. 76(4^1)`, `Art. 76(4^2)`, `Art. 142 lit. aa^1)`):
  - NOTE: `lit. g)` / `pct. 7` (telework 400 lei) is **REPEALED** (`abrogat`) in live 2025–2026 Fiscal Code!
  - `lit. e^1)` / `pct. 5^1` (employer occupational pension `400 EUR/yr`) enters into force `2026-03-01` (`OUG 8/2026`).
-/

/-- Statutory maximum nominal value of one meal voucher (in bani) on day `d`. -/
def mealVoucherMaxNominalBani (d : Day) : Option Nat :=
  if d < mealVoucherCapOmf4679StartDay then none
  else if d < mealVoucherCapOmf484StartDay then some mealVoucherCapOmf4679Bani      -- 40.04 RON
  else if d < mealVoucherCapLegea201StartDay then some mealVoucherCapOmf484Bani     -- 40.18 RON
  else if d < mealVoucherCapOmf1254StartDay then some mealVoucherCapLegea201Bani    -- 45.00 RON
  else if d < day2027Apr1 then some mealVoucherCapOmf1254Bani                       -- 45.00 RON
  else none

/-- Meal voucher tax split (within-cap vs excess-over-cap, in bani). -/
structure MealVoucherSplit where
  totalNominalBani : Nat
  withinCapBani : Nat       -- subject to 10% PIT + 10% CASS; exempt from CAS & CAM
  excessOverCapBani : Nat   -- fully taxed: 25% CAS + 10% CASS + 10% PIT + 2.25% CAM
deriving DecidableEq, Repr

/-- Split granted meal vouchers (`numVouchers` × `nominalPerVoucherBani`) into statutory-cap and excess parts. -/
def evalMealVouchers (d : Day) (numVouchers nominalPerVoucherBani : Nat) : Verdict MealVoucherSplit :=
  if numVouchers == 0 || nominalPerVoucherBani == 0 then
    .value { totalNominalBani := 0, withinCapBani := 0, excessOverCapBani := 0 }
  else
    match mealVoucherMaxNominalBani d with
    | none => .blocked (.outOfScope scopeIdPre2025Payroll)
    | some cap =>
        let cappedPerVoucher := min nominalPerVoucherBani cap
        let total := numVouchers * nominalPerVoucherBani
        let within := numVouchers * cappedPerVoucher
        .value { totalNominalBani := total, withinCapBani := within, excessOverCapBani := total - within }

/-- Statutory per-person per-occasion non-taxable gift cap (`Art. 76(4) lit. a)` & `Art. 142 lit. b)`): `300.00 RON`.
    Supersedes stale `150.00 RON` in `HG 1/2016` Titlul IV pct. 12 & Titlul V pct. 5. -/
def occasionalGiftCapPerPersonBani : Nat := 30000

/-- Split a single occasional gift granted to one eligible person (employee or minor child) on a qualifying
    occasion (Easter, Christmas, March 8 for female employees, June 1 for minor children) into exempt vs taxable bani. -/
def splitOccasionalGift (giftBani : Nat) : Nat × Nat :=
  let exempt := min giftBani occasionalGiftCapPerPersonBani
  (exempt, giftBani - exempt)

/-- Aggregate exempt vs taxable amounts across a list of qualifying per-person occasional gifts. -/
def splitOccasionalGifts (giftsBani : List Nat) : Nat × Nat :=
  giftsBani.foldl (fun (accEx, accTax) g =>
    let (e, t) := splitOccasionalGift g
    (accEx + e, accTax + t)) (0, 0)

/-- Input record for all employer benefits governed by the `33%` monthly cumulated cap (`Art. 76(4^1)` & `Art. 142 lit. aa^1)`).
    All RON amounts are in bani; prior-YTD EUR amounts are in euro-cents (`EUR * 100`). -/
structure FringeBenefits33Input where
  /-- `lit. a)` Mobility clause indemnity paid this month (bani), plus qualifying days and public per-diem (default `23.00 RON` = `2300` bani). -/
  mobilityPaidBani : Nat := 0
  mobilityDays : Nat := 0
  publicPerDiemBani : Nat := 2300
  /-- `lit. b)` Employer-prepared/catered food paid this month (bani) and on-site worked days (excl. telework/home/leave/delegation). -/
  employerFoodPaidBani : Nat := 0
  onSiteWorkedDays : Nat := 0
  /-- `lit. c)` Employer-provided housing/rent paid this month (bani), plus confirmation of statutory conditions `(i)-(iv)`. -/
  housingPaidBani : Nat := 0
  housingConditionsMet : Option Bool := some true
  /-- `lit. d)` Tourist/treatment services paid this month (bani), prior-YTD used (bani), and annual average gross salary cap (bani). -/
  tourismPaidBani : Nat := 0
  tourismPriorYtdBani : Nat := 0
  annualAvgGrossSalaryBani : Nat := 862000   -- 8,620 lei (2025 social security budget reference)
  /-- `lit. e)` Employer-paid voluntary pension (Pillar III) this month (bani) & prior-YTD already exempt (euro-cents). -/
  employerVoluntaryPensionBani : Nat := 0
  employerVoluntaryPensionPriorYtdEurCents : Nat := 0
  /-- `lit. e^1)` Employer-paid occupational pension (`Legea 1/2020`, active ONLY from `2026-03-01` per `OUG 8/2026`) & prior-YTD (euro-cents). -/
  employerOccupationalPensionBani : Nat := 0
  employerOccupationalPensionPriorYtdEurCents : Nat := 0
  /-- `lit. f)` Employer-paid private health insurance / medical subscription this month (bani) & prior-YTD (euro-cents). -/
  employerPrivateHealthBani : Nat := 0
  employerPrivateHealthPriorYtdEurCents : Nat := 0
  /-- `lit. g)` Telework indemnity paid this month (bani). REPEALED in 2025-2026 (`abrogată`) -> 0 exempt cap! -/
  teleworkIndemnityBani : Nat := 0
  /-- `lit. h)` Employer-paid sports subscription (CAEN 9311/9312/9313) this month (bani) & prior-YTD (euro-cents). -/
  employerSportsBani : Nat := 0
  employerSportsPriorYtdEurCents : Nat := 0
  /-- `lit. i)` Employer-paid early education / nursery (`≤ 1,500 lei/month/child`) & eligible child count. -/
  earlyEducationPaidBani : Nat := 0
  earlyEducationChildrenCount : Nat := 0
  /-- `lit. j)` Favorable interest differential on employer loans/deposits (bani). -/
  favorableInterestDiffBani : Nat := 0
deriving DecidableEq, Repr

/-- Exact breakdown of `Art. 76(4^1)` / `Art. 142 lit. aa^1)` 33% monthly fringe benefits (exact `Rat` in bani). -/
structure FringeBenefits33Result where
  totalPaidBani : Rat
  globalCap33Bani : Rat
  totalSubCapEligibleBani : Rat
  totalSubCapExcessBani : Rat
  exemptWithin33CapBani : Rat
  globalCapOverflowBani : Rat
  totalTaxableBani : Rat
deriving DecidableEq, Repr

/-- Annual EUR sub-cap helper: given an annual EUR cap (`capEurWhole`), prior-YTD usage (`priorYtdEurCents`),
    BNR EUR/RON rate (`bnrEurRon4`), and current-month payment (`paidBani`), returns `(eligibleRat, excessRat)` in bani. -/
def splitAnnualEurSubCap (capEurWhole priorYtdEurCents bnrEurRon4 paidBani : Nat) : Rat × Rat :=
  let capEurCents := capEurWhole * 100
  let remEurCents := capEurCents - min priorYtdEurCents capEurCents
  let remRonBani := eurCentsToRonBaniRat remEurCents bnrEurRon4
  let paidRat : Rat := (paidBani : Rat)
  let elig := ratMin paidRat remRonBani
  (elig, paidRat - elig)

/-- Does a `FringeBenefits33Input` require a BNR EUR/RON rate on day `d`? -/
def fringe33NeedsEurRate (d : Day) (f : FringeBenefits33Input) : Bool :=
  f.employerVoluntaryPensionBani > 0 ||
  (decide (day2026Mar1 ≤ d) && f.employerOccupationalPensionBani > 0) ||
  f.employerPrivateHealthBani > 0 ||
  f.employerSportsBani > 0

/-- Evaluate all `Art. 76(4^1)` / `Art. 142 lit. aa^1)` benefits against individual sub-caps AND the global
    `33% * baseSalaryBani` monthly ceiling. Returns `Verdict.blocked` if required EUR rate or housing eligibility
    evidence is missing (`none` never guesses `true`!). -/
def evalFringeBenefits33
    (d : Day)
    (baseSalaryBani : Nat)
    (receivesMealVouchers : Bool)
    (receivesHolidayVouchers : Bool)
    (bnrEurRon4 : Option Nat)
    (f : FringeBenefits33Input) : Verdict FringeBenefits33Result :=
  match lowestActiveMinWageBani d with
  | none => .blocked (.outOfScope scopeIdPre2025Payroll)
  | some lowestMW =>
      if f.housingPaidBani > 0 && f.housingConditionsMet.isNone then
        .blocked (.missing [factKeyHousingConditions])
      else if fringe33NeedsEurRate d f && bnrEurRon4.isNone then
        .blocked (.missing [.bnrFixingCloseFY])
      else
        let eurRate := bnrEurRon4.getD 0
        -- lit. a) Mobility clause: <= 2.5 * publicPerDiem * mobilityDays
        let mobCap : Rat := ((5 * f.publicPerDiemBani * f.mobilityDays : Nat) : Rat) / 2
        let mobElig := ratMin (f.mobilityPaidBani : Rat) mobCap
        let mobExc := (f.mobilityPaidBani : Rat) - mobElig
        -- lit. b) Employer food: <= mealVoucherMaxCap(d) * onSiteWorkedDays, ONLY if no meal vouchers!
        let foodCapOpt : Option Nat :=
          if receivesMealVouchers then some 0
          else (mealVoucherMaxNominalBani d).map (fun c => c * f.onSiteWorkedDays)
        match foodCapOpt with
        | none =>
            if f.employerFoodPaidBani == 0 then
              -- Allow dates outside meal-voucher order range if employerFoodPaidBani == 0
              let foodElig : Rat := 0
              let foodExc : Rat := 0
              -- lit. c) Housing: <= 20% * lowestMW if conditions met
              let houseCap : Rat :=
                if f.housingConditionsMet == some true then ((lowestMW * 20 : Nat) : Rat) / 100 else 0
              let houseElig := ratMin (f.housingPaidBani : Rat) houseCap
              let houseExc := (f.housingPaidBani : Rat) - houseElig
              -- lit. d) Tourism: <= remaining annual average gross salary, ONLY if no holiday vouchers!
              let tourRem : Nat :=
                if receivesHolidayVouchers then 0
                else f.annualAvgGrossSalaryBani - min f.tourismPriorYtdBani f.annualAvgGrossSalaryBani
              let tourElig := ratMin (f.tourismPaidBani : Rat) (tourRem : Rat)
              let tourExc := (f.tourismPaidBani : Rat) - tourElig
              -- lit. e) Voluntary pension: <= 400 EUR/yr
              let (volPenElig, volPenExc) :=
                splitAnnualEurSubCap 400 f.employerVoluntaryPensionPriorYtdEurCents eurRate f.employerVoluntaryPensionBani
              -- lit. e^1) Occupational pension: <= 400 EUR/yr ONLY from 2026-03-01 (OUG 8/2026)!
              let (occPenElig, occPenExc) :=
                if day2026Mar1 ≤ d then
                  splitAnnualEurSubCap 400 f.employerOccupationalPensionPriorYtdEurCents eurRate f.employerOccupationalPensionBani
                else (0, (f.employerOccupationalPensionBani : Rat))
              -- lit. f) Private health: <= 400 EUR/yr
              let (healthElig, healthExc) :=
                splitAnnualEurSubCap 400 f.employerPrivateHealthPriorYtdEurCents eurRate f.employerPrivateHealthBani
              -- lit. g) Telework: REPEALED in 2025-2026 -> 0 exempt, 100% excess!
              let teleElig : Rat := 0
              let teleExc : Rat := (f.teleworkIndemnityBani : Rat)
              -- lit. h) Sports (CAEN 9311/9312/9313): <= 100 EUR/yr
              let (sportElig, sportExc) :=
                splitAnnualEurSubCap 100 f.employerSportsPriorYtdEurCents eurRate f.employerSportsBani
              -- lit. i) Early education / nursery: <= 1,500 lei/month/child
              let eduCap : Rat := ((150000 * f.earlyEducationChildrenCount : Nat) : Rat)
              let eduElig := ratMin (f.earlyEducationPaidBani : Rat) eduCap
              let eduExc := (f.earlyEducationPaidBani : Rat) - eduElig
              -- lit. j) Favorable interest differential: full amount eligible for 33% pool
              let intElig : Rat := (f.favorableInterestDiffBani : Rat)
              let intExc : Rat := 0
              let totalSubElig := mobElig + foodElig + houseElig + tourElig + volPenElig +
                occPenElig + healthElig + teleElig + sportElig + eduElig + intElig
              let totalSubExc := mobExc + foodExc + houseExc + tourExc + volPenExc +
                occPenExc + healthExc + teleExc + sportExc + eduExc + intExc
              let globalCap := benefits33CapRate.exactBani (baseSalaryBani : Int)
              let exempt33 := ratMin totalSubElig globalCap
              let overflow := totalSubElig - exempt33
              .value {
                totalPaidBani := totalSubElig + totalSubExc
                globalCap33Bani := globalCap
                totalSubCapEligibleBani := totalSubElig
                totalSubCapExcessBani := totalSubExc
                exemptWithin33CapBani := exempt33
                globalCapOverflowBani := overflow
                totalTaxableBani := totalSubExc + overflow
              }
            else .blocked (.outOfScope scopeIdPre2025Payroll)
        | some foodCapNat =>
            let foodElig := ratMin (f.employerFoodPaidBani : Rat) (foodCapNat : Rat)
            let foodExc := (f.employerFoodPaidBani : Rat) - foodElig
            let houseCap : Rat :=
              if f.housingConditionsMet == some true then ((lowestMW * 20 : Nat) : Rat) / 100 else 0
            let houseElig := ratMin (f.housingPaidBani : Rat) houseCap
            let houseExc := (f.housingPaidBani : Rat) - houseElig
            let tourRem : Nat :=
              if receivesHolidayVouchers then 0
              else f.annualAvgGrossSalaryBani - min f.tourismPriorYtdBani f.annualAvgGrossSalaryBani
            let tourElig := ratMin (f.tourismPaidBani : Rat) (tourRem : Rat)
            let tourExc := (f.tourismPaidBani : Rat) - tourElig
            let (volPenElig, volPenExc) :=
              splitAnnualEurSubCap 400 f.employerVoluntaryPensionPriorYtdEurCents eurRate f.employerVoluntaryPensionBani
            let (occPenElig, occPenExc) :=
              if day2026Mar1 ≤ d then
                splitAnnualEurSubCap 400 f.employerOccupationalPensionPriorYtdEurCents eurRate f.employerOccupationalPensionBani
              else (0, (f.employerOccupationalPensionBani : Rat))
            let (healthElig, healthExc) :=
              splitAnnualEurSubCap 400 f.employerPrivateHealthPriorYtdEurCents eurRate f.employerPrivateHealthBani
            let teleElig : Rat := 0
            let teleExc : Rat := (f.teleworkIndemnityBani : Rat)
            let (sportElig, sportExc) :=
              splitAnnualEurSubCap 100 f.employerSportsPriorYtdEurCents eurRate f.employerSportsBani
            let eduCap : Rat := ((150000 * f.earlyEducationChildrenCount : Nat) : Rat)
            let eduElig := ratMin (f.earlyEducationPaidBani : Rat) eduCap
            let eduExc := (f.earlyEducationPaidBani : Rat) - eduElig
            let intElig : Rat := (f.favorableInterestDiffBani : Rat)
            let intExc : Rat := 0
            let totalSubElig := mobElig + foodElig + houseElig + tourElig + volPenElig +
              occPenElig + healthElig + teleElig + sportElig + eduElig + intElig
            let totalSubExc := mobExc + foodExc + houseExc + tourExc + volPenExc +
              occPenExc + healthExc + teleExc + sportExc + eduExc + intExc
            let globalCap := benefits33CapRate.exactBani (baseSalaryBani : Int)
            let exempt33 := ratMin totalSubElig globalCap
            let overflow := totalSubElig - exempt33
            .value {
              totalPaidBani := totalSubElig + totalSubExc
              globalCap33Bani := globalCap
              totalSubCapEligibleBani := totalSubElig
              totalSubCapExcessBani := totalSubExc
              exemptWithin33CapBani := exempt33
              globalCapOverflowBani := overflow
              totalTaxableBani := totalSubExc + overflow
            }

/-!
## 6. Part-Time / Low-Wage CAS & CASS Floor (`Art. 146(5^6)-(5^9)`, `Art. 168(6^1)`)

- Prorated floor reference base: `(lowestActiveMinWage - sliceFloorReduction) * activeWorkingDays / totalWorkingDaysInMonth`:
  - `2025-01-01..2026-06-30`: `(4,050 - 300) = 3,750 lei` full month (`OUG 156/2024 Art. LXVI(5)`, `OUG 89/2025 Art. III(5)(a)`)
  - `2026-07-01..2026-12-31`: `(4,325 - 200) = 4,125 lei` full month (`OUG 89/2025 Art. III(5)(b)`)
  - `2027-01-01+`: `4,325 lei` full month (no slice reduction without statutory renewal)
- Statutory exceptions (`Art. 146(5^7)`):
  - `a)` pupils/students up to age 26 (`age ≤ 26`) enrolled in education
  - `b)` apprentices up to age 18 (`age ≤ 18`)
  - `c)` persons with disabilities or others legally entitled to work `< 8h/day`
  - `d)` old-age pensioners in the public pension system (excluding special service pensions / non-integrated pension cumulation)
  - `e)` persons with `2+` CIMs in the same month whose cumulated monthly base `≥ lowestActiveMinWage(d)` (full MW!)
- Employer top-up (`Art. 146(5^9)` & `Art. 168(6^1)`):
  - The difference `max(0, floorContrib - employeeContrib)` is paid by the **employer** on behalf of the employee;
    it is NOT withheld from employee net salary and NOT deducted from the employee's PIT base!
-/

/-- Statutory exceptions to the `Art. 146(5^6)` / `Art. 168(6^1)` part-time CAS & CASS floor (`Art. 146(5^7)`). -/
inductive PartTimeFloorException where
  | none
  | studentUpTo26 (ageYears : Nat) (enrolled : Bool)             -- lit. a)
  | apprenticeUpTo18 (ageYears : Nat)                            -- lit. b)
  | disabilityOrReducedHoursRight                                -- lit. c)
  | publicOldAgePensioner (hasSpecialOrNonIntegratedPension : Bool) -- lit. d)
  | multipleCims (numCims : Nat) (cumulatedMonthlyBaseBani : Nat)   -- lit. e)
deriving DecidableEq, Repr

/-- Evaluate whether a `PartTimeFloorException` exempts the CIM from the `Art. 146(5^6)` / `Art. 168(6^1)` floor on day `d`. -/
def isExemptFromPartTimeFloor (d : Day) (ex : PartTimeFloorException) : Option Bool :=
  match lowestActiveMinWageBani d with
  | none => none
  | some mw =>
      match ex with
      | .none => some false
      | .studentUpTo26 age enrolled => some (enrolled && decide (age ≤ 26))
      | .apprenticeUpTo18 age => some (decide (age ≤ 18))
      | .disabilityOrReducedHoursRight => some true
      | .publicOldAgePensioner hasSpecial => some (!hasSpecial)
      | .multipleCims n cumBase => some (decide (2 ≤ n) && decide (mw ≤ cumBase))

/-- Monthly full-month reduced floor reference base in bani (`MW - 300` in 2025/H1 2026; `MW - 200` in H2 2026; `MW` from 2027). -/
def partTimeFloorRefBaseBani (d : Day) : Option Nat :=
  match lowestActiveMinWageBani d, sliceWindowParams d with
  | some mw, some p => some (mw - p.floorReductionBani)
  | _, _ => none

/-- Prorated monthly floor reference base (exact `Rat` in bani) for `activeWorkingDays / totalWorkingDaysInMonth`. -/
def partTimeProratedFloorBaseRat (d : Day) (activeWorkingDays totalWorkingDaysInMonth : Nat) : Verdict Rat :=
  if totalWorkingDaysInMonth == 0 then
    .blocked (.outOfScope scopeIdInvalidWorkingDays)
  else
    match partTimeFloorRefBaseBani d with
    | none => .blocked (.outOfScope scopeIdPre2025Payroll)
    | some refBase =>
        let effDays := min activeWorkingDays totalWorkingDaysInMonth
        .value (((refBase * effDays : Nat) : Rat) / (totalWorkingDaysInMonth : Rat))

/-!
## 7. Personal Deductions (`Art. 77(1)-(14)`) & Employee Tax Deductions (`Art. 78(2) lit. a)`)

- Exact 41-row statutory percentage table (`Art. 77(4)`, enacted by `OG 16/2022 Art. I pct. 40`):
  - Row `0`: gross `≤ MW` -> `20.00% / 25.00% / 30.00% / 35.00% / 45.00%` (for `0 / 1 / 2 / 3 / 4+` dependents)
  - Rows `1..40`: `MW + 1..50` up to `MW + 1,951..2,000` in 50-lei brackets -> tapering `-0.50%` per bracket
  - Above `MW + 2,000`: `0%`
  - Basic personal deduction amount = `roundArt66HalfDownRat (lowestActiveMW * pctBps / 10000)`.
- Dependent eligibility (`Art. 77(5)-(9)`):
  - Minor children `< 18`: automatically eligible unless exceeding agricultural/forest land caps (`10,000 m²` hill/plain, `20,000 m²` mountain).
  - Other relatives (up to 2nd degree): monthly income `≤ 20% * lowestActiveMW` (NOT stale `510 lei` in HG 1/2016 pct. 13!) and within land caps.
- Supplementary personal deductions (`Art. 77(10)`):
  - `lit. a)`: `15% * lowestActiveMW` (rounded per `Art. 66`!) if `age < 26` and `gross ≤ lowestActiveMW + 2,000 lei`.
  - `lit. b)`: `100 lei/month` per enrolled minor child `< 18`, **regardless of gross salary level**.
- Employee-paid `Art. 78(2) lit. a)` deductions (at `funcția de bază` ONLY):
  - `(ii)` Union dues `≤ 1% * gross` (`Legea 367/2022`)
  - `(iii)` Voluntary pension (Pillar III) `≤ 400 EUR/yr`
  - `(iii^1)` Occupational pension (`Legea 1/2020`) `≤ 400 EUR/yr` (from `2026-03-01`, `OUG 8/2026`)
  - `(iii^2)` PEPP (`Reg. EU 2019/1238`) `≤ 400 EUR/yr` (from `2026-03-01`, `OUG 8/2026`)
  - `(iv)` Private health insurance / medical subscription `≤ 400 EUR/yr`
  - `(v)` Sports subscription (CAEN 9311/9312/9313) `≤ 100 EUR/yr`
  - `(vi)` Stocks/bonds/ETFs via `Art. 96^1(1)` intermediaries (excl. transaction costs) `≤ 400 EUR/yr` (from `2026-03-01`, `OUG 8/2026`)
-/

/-- Explicit 41-row statutory percentage table from `Art. 77(4)` in basis points (`1% = 100 bps`, `0.50% = 50 bps`).
    Each row stores `(0 deps, 1 dep, 2 deps, 3 deps, 4+ deps)`. -/
def art77TableRowsBps : List (Nat × Nat × Nat × Nat × Nat) := [
  (2000, 2500, 3000, 3500, 4500), -- Row  0: <= MW
  (1950, 2450, 2950, 3450, 4450), -- Row  1: MW +    1 .. MW +   50
  (1900, 2400, 2900, 3400, 4400), -- Row  2: MW +   51 .. MW +  100
  (1850, 2350, 2850, 3350, 4350), -- Row  3: MW +  101 .. MW +  150
  (1800, 2300, 2800, 3300, 4300), -- Row  4: MW +  151 .. MW +  200
  (1750, 2250, 2750, 3250, 4250), -- Row  5: MW +  201 .. MW +  250
  (1700, 2200, 2700, 3200, 4200), -- Row  6: MW +  251 .. MW +  300
  (1650, 2150, 2650, 3150, 4150), -- Row  7: MW +  301 .. MW +  350
  (1600, 2100, 2600, 3100, 4100), -- Row  8: MW +  351 .. MW +  400
  (1550, 2050, 2550, 3050, 4050), -- Row  9: MW +  401 .. MW +  450
  (1500, 2000, 2500, 3000, 4000), -- Row 10: MW +  451 .. MW +  500
  (1450, 1950, 2450, 2950, 3950), -- Row 11: MW +  501 .. MW +  550
  (1400, 1900, 2400, 2900, 3900), -- Row 12: MW +  551 .. MW +  600
  (1350, 1850, 2350, 2850, 3850), -- Row 13: MW +  601 .. MW +  650
  (1300, 1800, 2300, 2800, 3800), -- Row 14: MW +  651 .. MW +  700
  (1250, 1750, 2250, 2750, 3750), -- Row 15: MW +  701 .. MW +  750
  (1200, 1700, 2200, 2700, 3700), -- Row 16: MW +  751 .. MW +  800
  (1150, 1650, 2150, 2650, 3650), -- Row 17: MW +  801 .. MW +  850
  (1100, 1600, 2100, 2600, 3600), -- Row 18: MW +  851 .. MW +  900
  (1050, 1550, 2050, 2550, 3550), -- Row 19: MW +  901 .. MW +  950
  (1000, 1500, 2000, 2500, 3500), -- Row 20: MW +  951 .. MW + 1000
  ( 950, 1450, 1950, 2450, 3450), -- Row 21: MW + 1001 .. MW + 1050
  ( 900, 1400, 1900, 2400, 3400), -- Row 22: MW + 1051 .. MW + 1100
  ( 850, 1350, 1850, 2350, 3350), -- Row 23: MW + 1101 .. MW + 1150
  ( 800, 1300, 1800, 2300, 3300), -- Row 24: MW + 1151 .. MW + 1200
  ( 750, 1250, 1750, 2250, 3250), -- Row 25: MW + 1201 .. MW + 1250
  ( 700, 1200, 1700, 2200, 3200), -- Row 26: MW + 1251 .. MW + 1300
  ( 650, 1150, 1650, 2150, 3150), -- Row 27: MW + 1301 .. MW + 1350
  ( 600, 1100, 1600, 2100, 3100), -- Row 28: MW + 1351 .. MW + 1400
  ( 550, 1050, 1550, 2050, 3050), -- Row 29: MW + 1401 .. MW + 1450
  ( 500, 1000, 1500, 2000, 3000), -- Row 30: MW + 1451 .. MW + 1500
  ( 450,  950, 1450, 1950, 2950), -- Row 31: MW + 1501 .. MW + 1550
  ( 400,  900, 1400, 1900, 2900), -- Row 32: MW + 1551 .. MW + 1600
  ( 350,  850, 1350, 1850, 2850), -- Row 33: MW + 1601 .. MW + 1650
  ( 300,  800, 1300, 1800, 2800), -- Row 34: MW + 1651 .. MW + 1700
  ( 250,  750, 1250, 1750, 2750), -- Row 35: MW + 1701 .. MW + 1750
  ( 200,  700, 1200, 1700, 2700), -- Row 36: MW + 1751 .. MW + 1800
  ( 150,  650, 1150, 1650, 2650), -- Row 37: MW + 1801 .. MW + 1850
  ( 100,  600, 1100, 1600, 2600), -- Row 38: MW + 1851 .. MW + 1900
  (  50,  550, 1050, 1550, 2550), -- Row 39: MW + 1901 .. MW + 1950
  (   0,  500, 1000, 1500, 2500)  -- Row 40: MW + 1951 .. MW + 2000
]

/-- Look up the `Art. 77(4)` percentage in basis points from the explicit 41-row statutory table. -/
def art77TableLookupBps (bracket : Nat) (dependents : Nat) : Nat :=
  match art77TableRowsBps[bracket]? with
  | none => 0
  | some (c0, c1, c2, c3, c4) =>
      match dependents with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3
      | _ => c4

/-- Base percentage at `≤ MW` (row `0`) in basis points for `dependents` (`0..4+`). -/
def art77BasePctBps (dependents : Nat) : Nat :=
  match dependents with
  | 0 => 2000
  | 1 => 2500
  | 2 => 3000
  | 3 => 3500
  | _ => 4500

/-- Closed-form algebraic formula for `Art. 77(4)` percentage in basis points. -/
def art77FormulaBps (bracket : Nat) (dependents : Nat) : Nat :=
  if bracket ≤ 40 then art77BasePctBps dependents - 50 * bracket else 0

/-- Determine the `Art. 77(4)` bracket index `0..40` for `grossMonthlyBani` relative to `mwBani`.
    Returns `none` if `grossMonthlyBani > mwBani + 200000` (`MW + 2,000 lei`). -/
def art77Bracket (mwBani grossMonthlyBani : Nat) : Option Nat :=
  if grossMonthlyBani ≤ mwBani then some 0
  else if grossMonthlyBani ≤ mwBani + 200000 then
    some (((grossMonthlyBani - mwBani - 1) / 5000) + 1)
  else none

/-- Basic personal deduction in bani (`Art. 77(3)-(4)` & `Art. 66` half-down rounding). -/
def basicPersonalDeductionBani (mwBani grossMonthlyBani dependents : Nat)
    (isBaseFunction : Bool) (permanentMissionAbroad : Bool) : Bani :=
  if !isBaseFunction || permanentMissionAbroad then 0
  else
    match art77Bracket mwBani grossMonthlyBani with
    | none => 0
    | some k =>
        let bps := art77TableLookupBps k dependents
        roundArt66HalfDownRat (((mwBani * bps : Nat) : Rat) / 10000)

/-- Dependent eligibility facts under `Art. 77(5)-(9)`. -/
structure DependentInfo where
  isMinorChildUnder18 : Bool
  /-- Monthly taxable + non-taxable income excluding `Art. 62 lit. o), w), x)`, survivor pensions,
      and `Legea 448/2006 Art. 58` disability social benefits (bani). -/
  monthlyCountableIncomeBani : Nat
  hillPlainAgriForestSqm : Nat := 0
  mountainAgriForestSqm : Nat := 0
deriving DecidableEq, Repr

/-- `Art. 77(5)-(9)` dependent eligibility check (`≤ 20% * MW` income cap, land area exclusions `10,000 / 20,000 m²`). -/
def isEligibleDependent (mwBani : Nat) (dep : DependentInfo) : Bool :=
  let landOk := dep.hillPlainAgriForestSqm ≤ 10000 && dep.mountainAgriForestSqm ≤ 20000
  if !landOk then false
  else if dep.isMinorChildUnder18 then true
  else decide ((dep.monthlyCountableIncomeBani : Rat) ≤ ((mwBani * 20 : Nat) : Rat) / 100)

/-- Supplementary personal deduction in bani (`Art. 77(10) lit. a), b)` & `Art. 66`).
    - `lit. a)`: `15% * MW` (rounded per `Art. 66`!) if `age < 26` and `gross ≤ MW + 2,000 lei`.
    - `lit. b)`: `100 lei/month` per enrolled child `< 18`, regardless of salary level. -/
def supplementaryPersonalDeductionBani
    (mwBani grossMonthlyBani employeeAgeYears enrolledMinorChildrenCount : Nat)
    (isBaseFunction : Bool) (permanentMissionAbroad : Bool) : Bani :=
  if !isBaseFunction || permanentMissionAbroad then 0
  else
    let youthDed : Bani :=
      if employeeAgeYears < 26 && grossMonthlyBani ≤ mwBani + 200000 then
        roundArt66HalfDownRat (((mwBani * 15 : Nat) : Rat) / 100)
      else 0
    let childDed : Bani := (10000 * enrolledMinorChildrenCount : Nat)
    youthDed + childDed

/-- Employee-paid tax deductions at `funcția de bază` (`Art. 78(2) lit. a) pct. (ii)-(vi)`). -/
structure EmployeeArt78DeductionsInput where
  unionDuesPaidBani : Nat := 0                                 -- pct. (ii) <= 1% of gross (Legea 367/2022)
  voluntaryPensionPaidBani : Nat := 0                          -- pct. (iii) <= 400 EUR/yr
  voluntaryPensionPriorYtdEurCents : Nat := 0
  occupationalPensionPaidBani : Nat := 0                       -- pct. (iii^1) <= 400 EUR/yr from 2026-03-01 (OUG 8/2026)
  occupationalPensionPriorYtdEurCents : Nat := 0
  peppPaidBani : Nat := 0                                      -- pct. (iii^2) <= 400 EUR/yr from 2026-03-01 (OUG 8/2026)
  peppPriorYtdEurCents : Nat := 0
  privateHealthPaidBani : Nat := 0                             -- pct. (iv) <= 400 EUR/yr
  privateHealthPriorYtdEurCents : Nat := 0
  sportsPaidBani : Nat := 0                                    -- pct. (v) <= 100 EUR/yr
  sportsPriorYtdEurCents : Nat := 0
  art96_1InvestmentsPaidExclFeesBani : Nat := 0                -- pct. (vi) <= 400 EUR/yr from 2026-03-01 (OUG 8/2026)
  art96_1InvestmentsPriorYtdEurCents : Nat := 0
deriving DecidableEq, Repr

/-- Does an `EmployeeArt78DeductionsInput` require a BNR EUR/RON rate on day `d` (at `funcția de bază`)? -/
def empArt78NeedsEurRate (d : Day) (isBaseFunction : Bool) (e : EmployeeArt78DeductionsInput) : Bool :=
  isBaseFunction && (
    e.voluntaryPensionPaidBani > 0 ||
    (decide (day2026Mar1 ≤ d) && (
      e.occupationalPensionPaidBani > 0 ||
      e.peppPaidBani > 0 ||
      e.art96_1InvestmentsPaidExclFeesBani > 0)) ||
    e.privateHealthPaidBani > 0 ||
    e.sportsPaidBani > 0)

/-- Evaluate total deductible employee-paid `Art. 78(2) lit. a) pct. (ii)-(vi)` deductions (exact `Rat` in bani).
    Returns `0` outside `funcția de bază` (`Art. 78(2) lit. b)`). Blocks on missing BNR rate only if needed! -/
def evalEmployeeArt78DeductionsRat
    (d : Day)
    (isBaseFunction : Bool)
    (grossForUnionCapBani : Nat)
    (bnrEurRon4 : Option Nat)
    (e : EmployeeArt78DeductionsInput) : Verdict Rat :=
  if !isBaseFunction then .value 0
  else if empArt78NeedsEurRate d true e && bnrEurRon4.isNone then
    .blocked (.missing [.bnrFixingCloseFY])
  else
    let eurRate := bnrEurRon4.getD 0
    let unionCap : Rat := unionDuesCapRate.exactBani (grossForUnionCapBani : Int)
    let unionDed := ratMin (e.unionDuesPaidBani : Rat) unionCap
    let (volPenDed, _) := splitAnnualEurSubCap 400 e.voluntaryPensionPriorYtdEurCents eurRate e.voluntaryPensionPaidBani
    let (occPenDed, _) :=
      if day2026Mar1 ≤ d then
        splitAnnualEurSubCap 400 e.occupationalPensionPriorYtdEurCents eurRate e.occupationalPensionPaidBani
      else (0, 0)
    let (peppDed, _) :=
      if day2026Mar1 ≤ d then
        splitAnnualEurSubCap 400 e.peppPriorYtdEurCents eurRate e.peppPaidBani
      else (0, 0)
    let (healthDed, _) := splitAnnualEurSubCap 400 e.privateHealthPriorYtdEurCents eurRate e.privateHealthPaidBani
    let (sportsDed, _) := splitAnnualEurSubCap 100 e.sportsPriorYtdEurCents eurRate e.sportsPaidBani
    let (invDed, _) :=
      if day2026Mar1 ≤ d then
        splitAnnualEurSubCap 400 e.art96_1InvestmentsPriorYtdEurCents eurRate e.art96_1InvestmentsPaidExclFeesBani
      else (0, 0)
    .value (unionDed + volPenDed + occPenDed + peppDed + healthDed + sportsDed + invDed)

/-!
## 8. Unified Monthly Payroll Engine (`evalPayroll`) & Filing Regime (`Art. 80(2)`, `Art. 147(4)`)

Rounding policy grounded in statute:
- **Title IV** (`Art. 66`): Personal deductions (`Art. 77`) and monthly salary PIT (`Art. 78`) use
  `roundArt66HalfDownRat` (`≤ 50 bani` down, `> 50 bani` up).
- **Title V** (D112 social contributions: `CAS`, `CASS`, `CAM`): Title V is outside Title IV's `Art. 66`
  and uses standard D112 mathematical half-up rounding (`roundHalfUpRat`: `< 50 bani` down, `≥ 50 bani` up),
  reproducing Romania's official 2025 MW net (`4,050 -> 2,574 lei`) and H2 2026 MW net (`4,325 -> 2,699 lei`)!
-/

/-- Complete monthly payroll input record for one employee under one CIM / service relationship. -/
structure PayrollInput where
  incomeMonthDay : Day
  sector : PayrollSector := .general
  workingConditions : WorkingConditions := .normal
  isFullTimeCimOrService : Bool := true
  isBaseFunction : Bool := true
  permanentMissionAbroad : Bool := false
  /-- Contractual monthly gross base salary (excl. bonuses/sporuri/adaosuri, bani). -/
  contractBaseSalaryBani : Nat
  /-- Cash bonuses / overtime / sporuri (excl. base salary, vouchers, `indemnizația de hrană`, bani). -/
  cashBonusesAndSporuriBani : Nat := 0
  /-- Public-sector `indemnizația de hrană` (`Legea 153/2017`) — taxable/contributory, excluded from 300/200 slice gross cap. -/
  publicFoodAllowanceBani : Nat := 0
  /-- Anti-abuse base-salary non-reduction evidence for the 300/200 slice (`none` blocks if slice otherwise qualifies!). -/
  baseSalaryNotReduced : Option Bool := some true
  /-- Active working days in the month & total working days in the month. -/
  activeWorkingDays : Nat := 20
  totalWorkingDaysInMonth : Nat := 20
  /-- Meal vouchers granted this month (`numVouchers` × `nominalPerVoucherBani`). -/
  mealVouchersCount : Nat := 0
  mealVoucherNominalBani : Nat := 0
  /-- Holiday vouchers granted within statutory cap (bani): subject to 10% PIT + 10% CASS, exempt from CAS & CAM. -/
  holidayVouchersWithinCapBani : Nat := 0
  /-- Cultural & nursery vouchers granted within statutory cap (bani): subject to 10% PIT only, exempt from CAS, CASS, CAM. -/
  culturalAndNurseryVouchersBani : Nat := 0
  /-- Qualifying occasional gifts (Easter, Christmas, March 8, June 1), one entry per recipient person (bani). -/
  occasionalGiftsBani : List Nat := []
  /-- Benefits under the `33%` monthly cumulated ceiling (`Art. 76(4^1)` & `Art. 142 lit. aa^1)`). -/
  fringe33 : FringeBenefits33Input := {}
  /-- BNR EUR/RON closing exchange rate on the last day of the month (4 decimals, e.g. `50985` = `5.0985`). -/
  bnrEurRon4 : Option Nat := none
  /-- Part-time / low-wage CAS & CASS floor exception (`Art. 146(5^7)`): `none` blocks if actual base < prorated floor! -/
  partTimeFloorException : Option PartTimeFloorException := some .none
  /-- Personal deduction parameters (`Art. 77`). -/
  dependentsCount : Nat := 0
  employeeAgeYears : Nat := 30
  enrolledMinorChildrenCount : Nat := 0
  /-- Employee-paid `Art. 78(2) lit. a)` deductions. -/
  empArt78Deductions : EmployeeArt78DeductionsInput := {}
  /-- Active `Art. 60` individual PIT exemption (disability / R&D only — sector exemptions repealed!). -/
  pitExemption : ActivePitExemption := .none
  /-- `Art. 141` own-pension-system CAS exemption (e.g. lawyers/notaries/military special systems). -/
  exemptFromCasArt141 : Bool := false
deriving DecidableEq, Repr

/-- Complete monthly payroll output breakdown (all monetary amounts in integer `Bani`, whole lei = multiples of `100`). -/
structure PayrollBreakdown where
  nonTaxableSliceBani : Rat
  mealVouchersWithinCapBani : Nat
  mealVouchersExcessBani : Nat
  giftsExemptBani : Nat
  giftsTaxableBani : Nat
  fringe33ExemptBani : Rat
  fringe33TaxableBani : Rat
  casBaseBani : Rat
  cassBaseBani : Rat
  camBaseBani : Rat
  casEmployeeBani : Bani
  cassEmployeeBani : Bani
  employerCasWorkCondBani : Bani
  employerCasFloorTopUpBani : Bani
  employerCassFloorTopUpBani : Bani
  camEmployerBani : Bani
  basicPersonalDeductionBani : Bani
  supplementaryPersonalDeductionBani : Bani
  employeeArt78DeductionsBani : Rat
  pitTaxableBaseBani : Rat
  pitDueBani : Bani
  employeeNetCashBani : Bani
  totalVouchersFaceValueBani : Nat
  employeeTotalNetValueBani : Bani
  totalEmployerCostBani : Bani
deriving DecidableEq, Repr

/-- Unified 2025-2026 Romanian monthly payroll evaluator (`Title IV` + `Title V` + `OUG 156/2024` + `OUG 89/2025` + `OUG 8/2026`).
    Preserves exact `Rat` intermediates until statutory rounding; returns `Verdict.blocked` on missing required facts. -/
def evalPayroll (inp : PayrollInput) : Verdict PayrollBreakdown :=
  if inp.totalWorkingDaysInMonth == 0 then
    .blocked (.outOfScope scopeIdInvalidWorkingDays)
  else
    match lowestActiveMinWageBani inp.incomeMonthDay with
    | none => .blocked (.outOfScope scopeIdPre2025Payroll)
    | some lowestMW =>
        -- 1. Meal vouchers split
        match evalMealVouchers inp.incomeMonthDay inp.mealVouchersCount inp.mealVoucherNominalBani with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 1)) (.blocked (.disputed 1)) -- unreachable for evalMealVouchers
        | .value mvSplit =>
            -- 2. Occasional gifts split (Art. 76(4) lit. a), 300 lei/person/occasion)
            let (giftsEx, giftsTax) := splitOccasionalGifts inp.occasionalGiftsBani
            -- 3. 33% monthly cumulated fringe benefits (Art. 76(4^1) & Art. 142 lit. aa^1))
            let hasMealVouchers := inp.mealVouchersCount > 0 && inp.mealVoucherNominalBani > 0
            let hasHolidayVouchers := inp.holidayVouchersWithinCapBani > 0
            match evalFringeBenefits33 inp.incomeMonthDay inp.contractBaseSalaryBani
                    hasMealVouchers hasHolidayVouchers inp.bnrEurRon4 inp.fringe33 with
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 2)) (.blocked (.disputed 2))
            | .value fr33 =>
                -- 4. Gross cash + taxable benefits (used for 300/200 slice gross cap and bases)
                let grossCashBani : Nat :=
                  inp.contractBaseSalaryBani + inp.cashBonusesAndSporuriBani + inp.publicFoodAllowanceBani
                let grossCashExclFoodAllow : Nat :=
                  inp.contractBaseSalaryBani + inp.cashBonusesAndSporuriBani
                -- Taxable non-voucher benefits (meal voucher excess + gift excess + 33% excess/overflow)
                -- Note: for the 300/200 slice gross cap (`Art. 76(1)-(3)` excl. meal/holiday vouchers & public food allowance),
                -- we include base + cash bonuses + taxable gifts + cultural/nursery vouchers + taxable 33% fringe!
                let fringeTaxCeilNat : Nat :=
                  if fr33.totalTaxableBani ≤ 0 then 0
                  else ((fr33.totalTaxableBani.num + (fr33.totalTaxableBani.den : Int) - 1) /
                        (fr33.totalTaxableBani.den : Int)).toNat
                let grossForSliceCapBani : Nat :=
                  grossCashExclFoodAllow + mvSplit.excessOverCapBani + giftsTax +
                  inp.culturalAndNurseryVouchersBani + fringeTaxCeilNat
                let sliceInp : SliceCheckInput := {
                  incomeMonthDay := inp.incomeMonthDay
                  sector := inp.sector
                  isFullTimeCimOrService := inp.isFullTimeCimOrService
                  isBaseFunction := inp.isBaseFunction
                  contractBaseSalaryBani := inp.contractBaseSalaryBani
                  baseSalaryNotReduced := inp.baseSalaryNotReduced
                  grossArt76_1_3ExclVouchersAndFoodAllowBani := grossForSliceCapBani
                  daysAtMinWage := inp.activeWorkingDays
                  totalWorkingDaysInMonth := inp.totalWorkingDaysInMonth
                }
                match evalNonTaxableSliceBaniRat sliceInp with
                | .blocked b => .blocked b
                | .ask q _ _ => .ask q (.blocked (.disputed 3)) (.blocked (.disputed 3))
                | .value sliceRat =>
                    -- 5. Contribution bases (exact Rat in bani)
                    let cashAndTaxableBenefitsRat : Rat :=
                      ((grossCashBani + mvSplit.excessOverCapBani + giftsTax : Nat) : Rat) + fr33.totalTaxableBani
                    let casBaseRat : Rat :=
                      if inp.exemptFromCasArt141 then 0
                      else ratMaxZero (cashAndTaxableBenefitsRat - sliceRat)
                    let cassBaseRat : Rat :=
                      ratMaxZero (cashAndTaxableBenefitsRat - sliceRat) +
                      ((mvSplit.withinCapBani + inp.holidayVouchersWithinCapBani : Nat) : Rat)
                    let camBaseRat : Rat :=
                      ratMaxZero (cashAndTaxableBenefitsRat - sliceRat)
                    -- 6. Employee withheld CAS & CASS (Title V: D112 half-up rounding)
                    let casEmpBani : Bani := roundHalfUpRat (casBaseRat * casEmployeeRate.toRat)
                    let cassEmpBani : Bani := roundHalfUpRat (cassBaseRat * cassEmployeeRate.toRat)
                    -- 7. Part-time / low-wage CAS & CASS floor (Art. 146(5^6)-(5^9), Art. 168(6^1))
                    match partTimeProratedFloorBaseRat inp.incomeMonthDay inp.activeWorkingDays inp.totalWorkingDaysInMonth with
                    | .blocked b => .blocked b
                    | .ask q _ _ => .ask q (.blocked (.disputed 4)) (.blocked (.disputed 4))
                    | .value floorBaseRat =>
                        let casFloorBani : Bani :=
                          if inp.exemptFromCasArt141 then 0
                          else roundHalfUpRat (floorBaseRat * casEmployeeRate.toRat)
                        let cassFloorBani : Bani :=
                          roundHalfUpRat (floorBaseRat * cassEmployeeRate.toRat)
                        let rawCasDiff : Bani := max 0 (casFloorBani - casEmpBani)
                        let rawCassDiff : Bani := max 0 (cassFloorBani - cassEmpBani)
                        let belowFloor : Bool := rawCasDiff > 0 || rawCassDiff > 0
                        let floorTopUpRes : Verdict (Bani × Bani) :=
                          if !belowFloor then .value (0, 0)
                          else
                            match inp.partTimeFloorException with
                            | none => .blocked (.missing [factKeyPartTimeFloorException])
                            | some ex =>
                                match isExemptFromPartTimeFloor inp.incomeMonthDay ex with
                                | none => .blocked (.outOfScope scopeIdPre2025Payroll)
                                | some true => .value (0, 0)
                                | some false => .value (rawCasDiff, rawCassDiff)
                        match floorTopUpRes with
                        | .blocked b => .blocked b
                        | .ask q _ _ => .ask q (.blocked (.disputed 5)) (.blocked (.disputed 5))
                        | .value (empCasTopUp, empCassTopUp) =>
                            -- 8. Employer working-conditions CAS & Employer CAM (Title V: D112 half-up rounding)
                            let empCasWorkCond : Bani :=
                              roundHalfUpRat (casBaseRat * (employerCasRate inp.workingConditions).toRat)
                            let camEmp : Bani :=
                              roundHalfUpRat (camBaseRat * camEmployerRate.toRat)
                            -- 9. Personal deductions (Art. 77 & Art. 66 half-down rounding)
                            let totalVouchersFace : Nat :=
                              mvSplit.totalNominalBani + inp.holidayVouchersWithinCapBani +
                              inp.culturalAndNurseryVouchersBani
                            let grossForArt77Bani : Nat :=
                              grossCashBani + totalVouchersFace + giftsTax + fringeTaxCeilNat
                            let basicPersDed : Bani :=
                              basicPersonalDeductionBani lowestMW grossForArt77Bani inp.dependentsCount
                                inp.isBaseFunction inp.permanentMissionAbroad
                            let suppPersDed : Bani :=
                              supplementaryPersonalDeductionBani lowestMW grossForArt77Bani
                                inp.employeeAgeYears inp.enrolledMinorChildrenCount
                                inp.isBaseFunction inp.permanentMissionAbroad
                            -- 10. Employee-paid Art. 78(2) lit. a) deductions
                            match evalEmployeeArt78DeductionsRat inp.incomeMonthDay inp.isBaseFunction
                                    grossForArt77Bani inp.bnrEurRon4 inp.empArt78Deductions with
                            | .blocked b => .blocked b
                            | .ask q _ _ => .ask q (.blocked (.disputed 6)) (.blocked (.disputed 6))
                            | .value empArt78DedRat =>
                                -- 11. Monthly PIT (Art. 78(2) & Art. 66 half-down rounding!)
                                let pitGrossRat : Rat :=
                                  ratMaxZero (cashAndTaxableBenefitsRat - sliceRat) +
                                  ((mvSplit.withinCapBani + inp.holidayVouchersWithinCapBani +
                                    inp.culturalAndNurseryVouchersBani : Nat) : Rat)
                                let netForPitRat : Rat :=
                                  ratMaxZero (pitGrossRat - (casEmpBani : Rat) - (cassEmpBani : Rat))
                                let pitBaseRat : Rat :=
                                  if inp.isBaseFunction then
                                    ratMaxZero (netForPitRat - (basicPersDed : Rat) - (suppPersDed : Rat) - empArt78DedRat)
                                  else netForPitRat
                                let pitDue : Bani :=
                                  match inp.pitExemption with
                                  | .severeOrAccentuatedDisability | .rdInnovationProject => 0
                                  | .none => roundArt66HalfDownRat (pitBaseRat * pitSalaryRate.toRat)
                                -- 12. Net cash, total employee net value, and total employer cost
                                let empNetCash : Bani := (grossCashBani : Int) - casEmpBani - cassEmpBani - pitDue
                                let empTotalNetVal : Bani := empNetCash + (totalVouchersFace : Int)
                                let totalGiftsAndFringeCost : Bani :=
                                  ((giftsEx + giftsTax : Nat) : Int) +
                                  roundHalfUpRat fr33.totalPaidBani
                                let totalEmpCost : Bani :=
                                  (grossCashBani : Int) + (totalVouchersFace : Int) + totalGiftsAndFringeCost +
                                  empCasWorkCond + empCasTopUp + empCassTopUp + camEmp
                                .value {
                                  nonTaxableSliceBani := sliceRat
                                  mealVouchersWithinCapBani := mvSplit.withinCapBani
                                  mealVouchersExcessBani := mvSplit.excessOverCapBani
                                  giftsExemptBani := giftsEx
                                  giftsTaxableBani := giftsTax
                                  fringe33ExemptBani := fr33.exemptWithin33CapBani
                                  fringe33TaxableBani := fr33.totalTaxableBani
                                  casBaseBani := casBaseRat
                                  cassBaseBani := cassBaseRat
                                  camBaseBani := camBaseRat
                                  casEmployeeBani := casEmpBani
                                  cassEmployeeBani := cassEmpBani
                                  employerCasWorkCondBani := empCasWorkCond
                                  employerCasFloorTopUpBani := empCasTopUp
                                  employerCassFloorTopUpBani := empCassTopUp
                                  camEmployerBani := camEmp
                                  basicPersonalDeductionBani := basicPersDed
                                  supplementaryPersonalDeductionBani := suppPersDed
                                  employeeArt78DeductionsBani := empArt78DedRat
                                  pitTaxableBaseBani := pitBaseRat
                                  pitDueBani := pitDue
                                  employeeNetCashBani := empNetCash
                                  totalVouchersFaceValueBani := totalVouchersFace
                                  employeeTotalNetValueBani := empTotalNetVal
                                  totalEmployerCostBani := totalEmpCost
                                }

/-- D112 filing and payroll-tax payment cadence (`Art. 80(1)-(4)`, `Art. 147(1),(4)`). -/
inductive PayrollFilingCadence where
  | monthly    -- 25th inclusive of following month
  | quarterly  -- 25th inclusive of month following quarter (Art. 80(2) exceptions)
deriving DecidableEq, Repr

/-- Employer entity category for `Art. 80(2)` / `Art. 147(4)` quarterly D112 eligibility. -/
inductive EmployerEntityKind where
  | publicInstitution
  | ngoNonProfit
  | profitTaxCompany (priorYearTotalRevEur : Nat) (priorYearAvgEmployees : Nat)
  | microenterprise (priorYearAvgEmployees : Nat)
  | pfaOrNaturalPersonEmployer
deriving DecidableEq, Repr

/-- Statutory D112 filing and payment cadence (`Art. 80(1)-(4)`, `Art. 147(4)`):
    quarterly requires `< 3` average employees (`până la 3 salariați exclusiv`) for profit-tax & micro companies
    (plus `≤ 100,000 EUR` prior-year total revenue for profit-tax companies); public institutions are always monthly. -/
def payrollFilingCadence : EmployerEntityKind → PayrollFilingCadence
  | .publicInstitution => .monthly
  | .ngoNonProfit => .quarterly
  | .profitTaxCompany revEur avgEmp =>
      if revEur ≤ 100000 && avgEmp < 3 then .quarterly else .monthly
  | .microenterprise avgEmp =>
      if avgEmp < 3 then .quarterly else .monthly
  | .pfaOrNaturalPersonEmployer => .quarterly

/-!
## 9. Universal Algebraic, Structural, and Monotonicity Theorems
-/

/-- Universal repeal theorem: for EVERY economic sector (IT, construction, agri-food, general) and EVERY day
    on or after `2025-01-01`, both sector PIT exemptions and sector CAS Pillar II reductions are inactive
    (`OUG 156/2024 Art. LXIV pct. 7, 8, 10-13` & `Art. LXV(3)`). -/
theorem sector_exemptions_repealed_from_2025 (s : PayrollSector) (d : Day) (hd : day2025Jan1 ≤ d) :
    sectorPitExemptionActive s d = false ∧ sectorCasReductionActive s d = false := by
  unfold sectorPitExemptionActive sectorCasReductionActive
  have hnot : ¬(d < day2025Jan1) := Int.not_lt.mpr hd
  simp [hnot]

/-- Universal minimum-wage monotonicity: on every day `d ≥ 2025-01-01`, every sector minimum wage is
    at least the general national minimum wage, and the H2 2026 general MW strictly exceeds the 2025/H1 2026 MW. -/
theorem sector_min_wage_ge_general (s : PayrollSector) (d : Day) (hd : day2025Jan1 ≤ d) :
    ∃ genMW secMW,
      generalMinWageBani d = some genMW ∧
      sectorMinWageBani s d = some secMW ∧
      genMW ≤ secMW := by
  unfold sectorMinWageBani generalMinWageBani
  have hnot : ¬(d < day2025Jan1) := Int.not_lt.mpr hd
  simp only [hnot, ↓reduceIte]
  split
  · cases s <;> exact ⟨405000, _, rfl, rfl, by decide⟩
  · cases s <;> exact ⟨432500, _, rfl, rfl, by decide⟩

/-- Universal equivalence of the explicit 41-row statutory table (`art77TableLookupBps`) and the
    closed-form formula (`art77FormulaBps`) across ALL 41 brackets (`0..40`) and ALL dependent counts `0..4+`! -/
theorem art77_table_eq_formula_all_205_cells :
    (List.range 41).all (fun k =>
      (List.range 6).all (fun deps =>
        art77TableLookupBps k deps == art77FormulaBps k deps)) = true := by
  decide +kernel

/-- Exact count of rows in the `Art. 77(4)` statutory table (`41` brackets: `≤ MW` plus `40` steps of `50 lei`). -/
theorem art77_table_row_count : art77TableRowsBps.length = 41 := by
  decide +kernel

/-- Universal monotonicity of `Art. 77(4)` percentages in number of dependents:
    more dependents NEVER reduce the basic personal deduction percentage! -/
theorem art77_formula_monotone_in_dependents (k d1 d2 : Nat) (h : d1 ≤ d2) :
    art77FormulaBps k d1 ≤ art77FormulaBps k d2 := by
  have hbase : art77BasePctBps d1 ≤ art77BasePctBps d2 := by
    match d1, d2 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [art77BasePctBps]
    | 0, 1 | 0, 2 | 0, 3 | 0, _ + 4 => simp [art77BasePctBps]
    | 1, 2 | 1, 3 | 1, _ + 4 => simp [art77BasePctBps]
    | 2, 3 | 2, _ + 4 => simp [art77BasePctBps]
    | 3, _ + 4 => simp [art77BasePctBps]
    | _ + 4, _ + 4 => simp [art77BasePctBps]
    | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 | _ + 4, 3 => omega
  unfold art77FormulaBps
  by_cases hk : k ≤ 40
  · simp only [hk, ↓reduceIte]
    omega
  · simp [hk]

/-- Universal anti-monotonicity of `Art. 77(4)` percentages in gross-salary bracket:
    higher income bracket NEVER increases the basic personal deduction percentage! -/
theorem art77_formula_antitone_in_bracket (k1 k2 deps : Nat) (h : k1 ≤ k2) :
    art77FormulaBps k2 deps ≤ art77FormulaBps k1 deps := by
  unfold art77FormulaBps
  by_cases h2 : k2 ≤ 40
  · have h1 : k1 ≤ 40 := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  · simp [h2]

/-- Universal zero-deduction theorem above `MW + 2,000 lei` (`Art. 77(3)-(4)`):
    for ANY `mwBani`, ANY `gross > mwBani + 200000`, and ANY dependent count, basic personal deduction is `0`. -/
theorem basic_personal_deduction_zero_above_ceiling
    (mwBani gross deps : Nat) (isBase permAbroad : Bool) (hgt : mwBani + 200000 < gross) :
    basicPersonalDeductionBani mwBani gross deps isBase permAbroad = 0 := by
  unfold basicPersonalDeductionBani art77Bracket
  have h1 : ¬(gross ≤ mwBani) := by omega
  have h2 : ¬(gross ≤ mwBani + 200000) := by omega
  simp [h1, h2]

/-- Universal permanent-mission-abroad & non-base-function zero-deduction theorem (`Art. 77(1), (14)`). -/
theorem personal_deduction_zero_outside_base_or_abroad
    (mwBani gross deps age children : Nat) :
    basicPersonalDeductionBani mwBani gross deps false false = 0 ∧
    basicPersonalDeductionBani mwBani gross deps true true = 0 ∧
    supplementaryPersonalDeductionBani mwBani gross age children false false = 0 ∧
    supplementaryPersonalDeductionBani mwBani gross age children true true = 0 := by
  unfold basicPersonalDeductionBani supplementaryPersonalDeductionBani
  simp

/-- Universal conservation of occasional gift split (`Art. 76(4) lit. a)`):
    `exempt + taxable = gift` and `exempt ≤ 300.00 RON`. -/
theorem splitOccasionalGift_conservation (g : Nat) :
    let (e, t) := splitOccasionalGift g
    e + t = g ∧ e ≤ occasionalGiftCapPerPersonBani := by
  unfold splitOccasionalGift occasionalGiftCapPerPersonBani
  dsimp only
  omega

/-- Universal conservation of meal voucher split (`Legea 165/2018 Art. 14` & `Art. 142 lit. r)`):
    whenever `evalMealVouchers` returns `.value s`, `withinCap + excessOverCap = totalNominal`. -/
theorem evalMealVouchers_conservation (d n v : Nat) (s : MealVoucherSplit)
    (h : evalMealVouchers (d : Day) n v = .value s) :
    s.withinCapBani + s.excessOverCapBani = s.totalNominalBani := by
  unfold evalMealVouchers at h
  split at h
  · cases h; rfl
  · cases hcap : mealVoucherMaxNominalBani (d : Day) with
    | none => simp [hcap] at h
    | some cap =>
        simp [hcap] at h
        cases h
        dsimp only
        have hle : min v cap ≤ v := Nat.min_le_left v cap
        have hmul : n * min v cap ≤ n * v := Nat.mul_le_mul_left n hle
        omega

/-- Universal disqualifier short-circuiting for the `300/200` non-taxable slice:
    even when anti-abuse evidence `baseSalaryNotReduced = none`, a part-time employee OR an employee
    outside `funcția de bază` is unconditionally `.value 0`! -/
theorem slice_disqualifier_short_circuits
    (d : Day) (s : PayrollSector) (baseBani grossBani days tot : Nat)
    (hd1 : day2025Jan1 ≤ d) (hd2 : d < day2027Jan1) (htot : 0 < tot) :
    evalNonTaxableSliceBaniRat
      { incomeMonthDay := d, sector := s, isFullTimeCimOrService := false, isBaseFunction := true
        contractBaseSalaryBani := baseBani, baseSalaryNotReduced := none
        grossArt76_1_3ExclVouchersAndFoodAllowBani := grossBani
        daysAtMinWage := days, totalWorkingDaysInMonth := tot } = .value 0 ∧
    evalNonTaxableSliceBaniRat
      { incomeMonthDay := d, sector := s, isFullTimeCimOrService := true, isBaseFunction := false
        contractBaseSalaryBani := baseBani, baseSalaryNotReduced := none
        grossArt76_1_3ExclVouchersAndFoodAllowBani := grossBani
        daysAtMinWage := days, totalWorkingDaysInMonth := tot } = .value 0 := by
  have htot0 : (tot == 0) = false := by
    cases tot with
    | zero => omega
    | succ _ => rfl
  have hnot1 : ¬(d < day2025Jan1) := Int.not_lt.mpr hd1
  have hparams : ∃ p, sliceWindowParams d = some p ∧ 0 < p.maxSliceBani := by
    unfold sliceWindowParams
    simp only [hnot1, ↓reduceIte]
    by_cases h26 : d < day2026Jan1
    · simp only [h26, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
    · by_cases h26j : d < day2026Jul1
      · simp only [h26, h26j, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
      · simp only [h26, h26j, hd2, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
  have hreq : ∃ r, sliceRequiredBaseBani s d = some r := by
    rcases hparams with ⟨p, hp, _⟩
    unfold sliceRequiredBaseBani
    rw [hp]
    dsimp only
    have hgen : ∃ g, generalMinWageBani d = some g := by
      unfold generalMinWageBani
      simp only [hnot1, ↓reduceIte]
      split <;> exact ⟨_, rfl⟩
    rcases hgen with ⟨g, hg⟩
    split
    · unfold sectorMinWageBani
      rw [hg]
      cases s <;> exact ⟨_, rfl⟩
    · exact ⟨g, hg⟩
  rcases hparams with ⟨p, hp, hpos⟩
  rcases hreq with ⟨r, hr⟩
  have hne0 : (p.maxSliceBani == 0) = false := by
    cases hpm : p.maxSliceBani with
    | zero => omega
    | succ _ => rfl
  unfold evalNonTaxableSliceBaniRat
  simp [htot0, hp, hr, hne0]

/-- Universal `33%` monthly cap order-invariance & conservation (`Art. 76(4^1)` & `Art. 76(4^2)`):
    for ANY sub-cap-eligible pool `e`, sub-cap excess `x`, and cap `c`,
    `exempt = min(e, c)` satisfies `exempt ≤ c`, `exempt ≤ e`, `exempt + (x + (e - exempt)) = e + x`,
    and depends ONLY on the sum `e` (invariant to employer ordering under `Art. 76(4^2)`)! -/
theorem cap33_order_invariant_and_conservation (e x c : Rat) :
    let ex := ratMin e c
    let ov := e - ex
    ex ≤ c ∧ ex ≤ e ∧ ex + (x + ov) = e + x := by
  dsimp only
  unfold ratMin
  split
  · rename_i h
    refine ⟨h, Rat.le_refl, ?_⟩
    rw [Rat.sub_self, Rat.add_zero]
  · rename_i h
    have hce : c ≤ e := by
      cases Rat.le_total (a := c) (b := e) with
      | inl h1 => exact h1
      | inr h2 => exact absurd h2 h
    refine ⟨Rat.le_refl, hce, ?_⟩
    rw [Rat.add_comm x (e - c), ← Rat.add_assoc, Rat.sub_eq_add_neg, Rat.add_comm e (-c),
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-- Universal Art. 66 vs half-up tie divergence:
    - Youth `< 26` supplementary deduction in 2025 (`15% * 4,050 = 607.50 lei`) rounds DOWN to `607 lei`
      under `Art. 66` (vs `608 lei` under half-up!), whereas in H2 2026 (`15% * 4,325 = 648.75 lei`)
      it rounds UP to `649 lei`!
    - Salary PIT on `1,625.00 lei` taxable base (`10% = 162.50 lei`) rounds DOWN to `162 lei` under `Art. 66`
      (vs `163 lei` under half-up), while `1,625.01 lei` (`10% = 162.501 lei`) rounds UP to `163 lei`! -/
theorem art66_payroll_rounding_exactness :
    supplementaryPersonalDeductionBani 405000 405000 24 0 true false = 60700 ∧
    roundHalfUpRat (((405000 * 15 : Nat) : Rat) / 100) = 60800 ∧
    supplementaryPersonalDeductionBani 432500 432500 24 0 true false = 64900 ∧
    roundArt66HalfDownRat (pitSalaryRate.exactBani 162500) = 16200 ∧
    roundHalfUpRat (pitSalaryRate.exactBani 162500) = 16300 ∧
    roundArt66HalfDownRat (pitSalaryRate.exactBani 162501) = 16300 := by
  decide +kernel

/-!
## 10. Concrete 2025-2026 Worked-Example Verification Theorems
-/

/-- Helper predicate checking that a `Verdict` resolved to `.value r` satisfying Boolean predicate `p`. -/
def holdsOnValue {α : Type} (v : Verdict α) (p : α → Bool) : Bool :=
  match v with
  | .value r => p r
  | _ => false

/-- Worked Example 1 — Official 2025 / H1 2026 National Minimum Wage (`4,050 lei`, `300-lei` slice, 0 dependents):
    - Contributory/taxable gross = `4,050 - 300 = 3,750 lei`
    - CAS (25% of 3,750 = 937.50 -> D112 half-up) = `938 lei`
    - CASS (10% of 3,750 = 375.00) = `375 lei`
    - Basic personal deduction (20% of 4,050) = `810 lei`
    - PIT base = `3,750 - 938 - 375 - 810 = 1,627 lei` -> PIT (10% = 162.70) = `163 lei`
    - **Employee net cash = `2,574 lei`**
    - Employer CAM (2.25% of 3,750 = 84.375) = `84 lei` -> **Total employer cost = `4,134 lei`**! -/
theorem worked_ex1_mw_2025_4050_with_300_slice :
    let inp : PayrollInput := {
      incomeMonthDay := ymd 2025 3 15
      contractBaseSalaryBani := 405000
      dependentsCount := 0
    }
    holdsOnValue (evalPayroll inp) (fun r =>
      r.nonTaxableSliceBani == 30000 &&
      r.casEmployeeBani == 93800 &&
      r.cassEmployeeBani == 37500 &&
      r.basicPersonalDeductionBani == 81000 &&
      r.pitTaxableBaseBani == 162700 &&
      r.pitDueBani == 16300 &&
      r.employeeNetCashBani == 257400 &&
      r.camEmployerBani == 8400 &&
      r.employerCasFloorTopUpBani == 0 &&
      r.employerCassFloorTopUpBani == 0 &&
      r.totalEmployerCostBani == 413400) = true := by
  decide +kernel

/-- Worked Example 2 — H2 2026 National Minimum Wage (`4,325 lei`, `200-lei` slice, 0 dependents, `HG 146/2026` + `OUG 89/2025`):
    - Contributory/taxable gross = `4,325 - 200 = 4,125 lei`
    - CAS (25% of 4,125 = 1,031.25) = `1,031 lei`
    - CASS (10% of 4,125 = 412.50 -> D112 half-up) = `413 lei`
    - Basic personal deduction (20% of 4,325) = `865 lei`
    - PIT base = `4,125 - 1,031 - 413 - 865 = 1,816 lei` -> PIT (10% = 181.60) = `182 lei`
    - **Employee net cash = `2,699 lei`**
    - Employer CAM (2.25% of 4,125 = 92.8125) = `93 lei` -> **Total employer cost = `4,418 lei`**! -/
theorem worked_ex2_mw_h2_2026_4325_with_200_slice :
    let inp : PayrollInput := {
      incomeMonthDay := ymd 2026 7 15
      contractBaseSalaryBani := 432500
      dependentsCount := 0
    }
    holdsOnValue (evalPayroll inp) (fun r =>
      r.nonTaxableSliceBani == 20000 &&
      r.casEmployeeBani == 103100 &&
      r.cassEmployeeBani == 41300 &&
      r.basicPersonalDeductionBani == 86500 &&
      r.pitTaxableBaseBani == 181600 &&
      r.pitDueBani == 18200 &&
      r.employeeNetCashBani == 269900 &&
      r.camEmployerBani == 9300 &&
      r.totalEmployerCostBani == 441800) = true := by
  decide +kernel

/-- Worked Example 3 — Non-taxable slice gross-cap cliff (`4,300` keeps `300 lei` vs `4,301` loses all `300 lei`)
    and exclusion of meal vouchers from the `4,300` gross cap (`OUG 156/2024 Art. LXVI(1) lit. b)`):
    - `4,050` base + `250` bonus = `4,300` -> STILL keeps `300 lei` slice, even with `20 × 45 = 900 lei` meal vouchers!
    - `4,050` base + `251` bonus = `4,301` -> LOSES the entire `300 lei` slice (`0 lei`)! -/
theorem worked_ex3_slice_gross_cap_cliff_and_voucher_exclusion :
    let keepWithVouchers : PayrollInput := {
      incomeMonthDay := ymd 2025 12 15
      contractBaseSalaryBani := 405000
      cashBonusesAndSporuriBani := 25000
      mealVouchersCount := 20
      mealVoucherNominalBani := 4500
    }
    let loseAt4301 : PayrollInput := {
      incomeMonthDay := ymd 2025 12 15
      contractBaseSalaryBani := 405000
      cashBonusesAndSporuriBani := 25100
    }
    holdsOnValue (evalPayroll keepWithVouchers) (fun r => r.nonTaxableSliceBani == 30000) = true ∧
    holdsOnValue (evalPayroll loseAt4301) (fun r => r.nonTaxableSliceBani == 0) = true := by
  decide +kernel

/-- Worked Example 4 — Part-time CIM CAS & CASS floor (`Art. 146(5^6)-(5^9)`, `Art. 168(6^1)`):
    - `2,000 lei` part-time gross in 2025 (full month `20/20` active working days), floor ref = `4,050 - 300 = 3,750 lei`:
      - Employee CAS = `500 lei`, floor CAS = `938 lei` -> **Employer top-up = `438 lei`**!
      - Employee CASS = `200 lei`, floor CASS = `375 lei` -> **Employer top-up = `175 lei`**!
      - Employer top-up does NOT lower employee net cash!
    - Same `2,000 lei` part-time CIM for an enrolled student age `22` (`Art. 146(5^7) lit. a)`) OR an employee
      with 2 CIMs cumulating `4,200 lei ≥ 4,050 lei` (`lit. e)`): **Employer top-up = `0 lei`**!
    - Same `2,000 lei` part-time CIM with `partTimeFloorException := none` (unknown): returns `Verdict.blocked`! -/
theorem worked_ex4_part_time_floor_and_exceptions :
    let basePartTime : PayrollInput := {
      incomeMonthDay := ymd 2025 5 15
      isFullTimeCimOrService := false
      contractBaseSalaryBani := 200000
      partTimeFloorException := some .none
    }
    let studentPartTime : PayrollInput :=
      { basePartTime with partTimeFloorException := some (.studentUpTo26 22 true) }
    let multiCimPartTime : PayrollInput :=
      { basePartTime with partTimeFloorException := some (.multipleCims 2 420000) }
    let unknownPartTime : PayrollInput :=
      { basePartTime with partTimeFloorException := none }
    holdsOnValue (evalPayroll basePartTime) (fun r =>
      r.nonTaxableSliceBani == 0 &&
      r.casEmployeeBani == 50000 &&
      r.cassEmployeeBani == 20000 &&
      r.employerCasFloorTopUpBani == 43800 &&
      r.employerCassFloorTopUpBani == 17500 &&
      r.camEmployerBani == 4500 &&
      r.totalEmployerCostBani == 265800) = true ∧
    holdsOnValue (evalPayroll studentPartTime) (fun r =>
      r.employerCasFloorTopUpBani == 0 &&
      r.employerCassFloorTopUpBani == 0 &&
      r.totalEmployerCostBani == 204500) = true ∧
    holdsOnValue (evalPayroll multiCimPartTime) (fun r =>
      r.employerCasFloorTopUpBani == 0 &&
      r.employerCassFloorTopUpBani == 0) = true ∧
    evalPayroll unknownPartTime = .blocked (.missing [factKeyPartTimeFloorException]) := by
  decide +kernel

/-- Worked Example 5 — Meal vouchers at `45.00 lei` (`Legea 201/2025`, Dec 2025 / 2026) vs excess at `50.00 lei`:
    - `10,000 lei` base + `20 × 45.00 = 900 lei` meal vouchers:
      - CAS base = `10,000 lei` (`0` CAS on vouchers!), CAS = `2,500 lei`
      - CAM base = `10,000 lei` (`0` CAM on vouchers!), CAM = `225 lei`
      - CASS base = `10,900 lei` (`90 lei` CASS on vouchers!), CASS = `1,090 lei`
      - PIT base = `10,900 - 2,500 - 1,090 = 7,310 lei` -> PIT = `731 lei`
    - `10,000 lei` base + `20 × 50.00 = 1,000 lei` meal vouchers:
      - `900 lei` within cap (CAS/CAM exempt) + `100 lei` excess (fully subject to CAS, CASS, PIT, CAM)!
      - CAS base = `10,100 lei` -> CAS = `2,525 lei`; CAM base = `10,100 lei` -> CAM = `227 lei`! -/
theorem worked_ex5_meal_vouchers_45_lei_and_excess :
    let at45 : PayrollInput := {
      incomeMonthDay := ymd 2026 2 15
      contractBaseSalaryBani := 1000000
      mealVouchersCount := 20
      mealVoucherNominalBani := 4500
    }
    let at50 : PayrollInput := {
      at45 with mealVoucherNominalBani := 5000
    }
    holdsOnValue (evalPayroll at45) (fun r =>
      r.mealVouchersWithinCapBani == 90000 &&
      r.mealVouchersExcessBani == 0 &&
      r.casBaseBani == 1000000 &&
      r.cassBaseBani == 1090000 &&
      r.camBaseBani == 1000000 &&
      r.casEmployeeBani == 250000 &&
      r.cassEmployeeBani == 109000 &&
      r.pitDueBani == 73100 &&
      r.camEmployerBani == 22500) = true ∧
    holdsOnValue (evalPayroll at50) (fun r =>
      r.mealVouchersWithinCapBani == 90000 &&
      r.mealVouchersExcessBani == 10000 &&
      r.casBaseBani == 1010000 &&
      r.cassBaseBani == 1100000 &&
      r.camBaseBani == 1010000 &&
      r.casEmployeeBani == 252500 &&
      r.camEmployerBani == 22700) = true := by
  decide +kernel

/-- Worked Example 6 — `33%` monthly benefits cap overflow, repealed telework trap (`lit. g)`),
    and `OUG 8/2026` March 2026 activation of occupational pensions (`Art. 76(4^1) lit. e^1)`) & ETF deductions (`Art. 78(2)(a)(vi)`):
    - `6,000 lei` base -> global `33%` cap = `1,980 lei`.
    - Early education (`1,500 lei`, 1 child) + housing (`700 lei ≤ 20% * 4,050 = 810 lei`) = `2,200 lei` sub-cap eligible
      -> `1,980 lei` exempt + `220 lei` global-cap overflow!
    - Telework indemnity (`400 lei`) -> `0` exempt (`lit. g)` repealed in 2025-2026!), adding `400 lei` sub-cap excess -> `620 lei` total taxable fringe!
    - Occupational pension (`1,000 lei`) & ETF purchase (`1,000 lei`) at `bnrEurRon4 = 50000` (`5.0000 RON/EUR`):
      - In `Feb 2026` (`2026-02-15`): BOTH yield `0` exemption/deduction (pre-commencement)!
      - In `Mar 2026` (`2026-03-15`): BOTH are active up to `400 EUR = 2,000 lei`! -/
theorem worked_ex6_cap33_overflow_telework_repealed_and_oug8_mar2026 :
    let overflowInp : PayrollInput := {
      incomeMonthDay := ymd 2026 3 15
      contractBaseSalaryBani := 600000
      fringe33 := {
        earlyEducationPaidBani := 150000
        earlyEducationChildrenCount := 1
        housingPaidBani := 70000
        housingConditionsMet := some true
        teleworkIndemnityBani := 40000
      }
    }
    let feb2026Oug8 : PayrollInput := {
      incomeMonthDay := ymd 2026 2 15
      contractBaseSalaryBani := 1000000
      bnrEurRon4 := some 50000
      fringe33 := { employerOccupationalPensionBani := 100000 }
      empArt78Deductions := { art96_1InvestmentsPaidExclFeesBani := 100000 }
    }
    let mar2026Oug8 : PayrollInput := { feb2026Oug8 with incomeMonthDay := ymd 2026 3 15 }
    holdsOnValue (evalPayroll overflowInp) (fun r =>
      r.fringe33ExemptBani == 198000 &&
      r.fringe33TaxableBani == 62000) = true ∧
    holdsOnValue (evalPayroll feb2026Oug8) (fun r =>
      r.fringe33ExemptBani == 0 &&
      r.fringe33TaxableBani == 100000 &&
      r.employeeArt78DeductionsBani == 0) = true ∧
    holdsOnValue (evalPayroll mar2026Oug8) (fun r =>
      r.fringe33ExemptBani == 100000 &&
      r.fringe33TaxableBani == 0 &&
      r.employeeArt78DeductionsBani == 100000) = true := by
  decide +kernel

/-- Worked Example 7 — `Art. 77(4)` 41-row boundary verification & `Art. 77(10)` supplementary deductions:
    - At `MW = 4,050 lei`, `0` dependents: `4,050 -> 810 lei` (row 0: 20%), `4,051 -> 790 lei` (row 1: 19.5% = 789.75 -> 790),
      `6,000 -> 20 lei` (row 39: 0.5% = 20.25 -> 20), `6,001 -> 0 lei` (row 40: 0%), `6,050 -> 0 lei` (row 40: 0%).
    - At `MW = 4,050 lei`, `4` dependents: `6,050 -> 1,012 lei` (row 40: 25% = 1,012.50 -> **1,012 lei** under Art. 66!),
      `6,050.01 -> 0 lei` (above `MW + 2,000` ceiling!).
    - Supplementary enrolled minor child deduction (`100 lei/child`) applies even at `15,000 lei` gross! -/
theorem worked_ex7_art77_41row_boundaries_and_supplementary :
    basicPersonalDeductionBani 405000 405000 0 true false = 81000 ∧
    basicPersonalDeductionBani 405000 405100 0 true false = 79000 ∧
    basicPersonalDeductionBani 405000 600000 0 true false = 2000 ∧
    basicPersonalDeductionBani 405000 600100 0 true false = 0 ∧
    basicPersonalDeductionBani 405000 605000 4 true false = 101200 ∧
    basicPersonalDeductionBani 405000 605001 4 true false = 0 ∧
    supplementaryPersonalDeductionBani 405000 1500000 35 2 true false = 20000 := by
  decide +kernel

/-- Worked Example 8 — Active `Art. 60 pct. 1` disability PIT exemption vs repealed IT/construction exemptions,
    plus employer working-conditions CAS (`+4%` deosebite / `+8%` speciale) and missing-fact `Verdict` blocking! -/
theorem worked_ex8_active_disability_vs_repealed_it_and_missing_fact_blocks :
    let itEmp : PayrollInput := {
      incomeMonthDay := ymd 2025 6 15
      sector := .it
      contractBaseSalaryBani := 1500000
    }
    let disabledEmp : PayrollInput := {
      incomeMonthDay := ymd 2025 6 15
      workingConditions := .speciale
      contractBaseSalaryBani := 1000000
      pitExemption := .severeOrAccentuatedDisability
    }
    let missingEurRateEmp : PayrollInput := {
      incomeMonthDay := ymd 2026 4 15
      contractBaseSalaryBani := 1000000
      bnrEurRon4 := none
      fringe33 := { employerPrivateHealthBani := 50000 }
    }
    let missingBaseRedEmp : PayrollInput := {
      incomeMonthDay := ymd 2025 6 15
      contractBaseSalaryBani := 405000
      baseSalaryNotReduced := none
    }
    holdsOnValue (evalPayroll itEmp) (fun r =>
      r.casEmployeeBani == 375000 &&
      r.cassEmployeeBani == 150000 &&
      r.pitDueBani == 97500 &&
      r.employeeNetCashBani == 877500) = true ∧
    holdsOnValue (evalPayroll disabledEmp) (fun r =>
      r.pitDueBani == 0 &&
      r.casEmployeeBani == 250000 &&
      r.cassEmployeeBani == 100000 &&
      r.employerCasWorkCondBani == 80000 &&
      r.camEmployerBani == 22500 &&
      r.employeeNetCashBani == 650000 &&
      r.totalEmployerCostBani == 1102500) = true ∧
    evalPayroll missingEurRateEmp = .blocked (.missing [.bnrFixingCloseFY]) ∧
    evalPayroll missingBaseRedEmp = .blocked (.missing [factKeyBaseSalaryNotReduced]) := by
  decide +kernel

/-- Worked Example 9 — `Art. 80(2)` / `Art. 147(4)` quarterly vs monthly D112 filing cadence & `Art. 77(5)` dependent
    income cap (`20% * 4,050 = 810 lei`, superseding HG 1/2016 stale `510 lei`!). -/
theorem worked_ex9_d112_cadence_and_dependent_cap_20pct :
    payrollFilingCadence (.profitTaxCompany 90000 2) = .quarterly ∧
    payrollFilingCadence (.profitTaxCompany 90000 3) = .monthly ∧
    payrollFilingCadence (.profitTaxCompany 100001 2) = .monthly ∧
    payrollFilingCadence (.microenterprise 2) = .quarterly ∧
    payrollFilingCadence (.microenterprise 3) = .monthly ∧
    payrollFilingCadence .publicInstitution = .monthly ∧
    isEligibleDependent 405000 { isMinorChildUnder18 := false, monthlyCountableIncomeBani := 81000 } = true ∧
    isEligibleDependent 405000 { isMinorChildUnder18 := false, monthlyCountableIncomeBani := 81001 } = false ∧
    isEligibleDependent 405000 { isMinorChildUnder18 := true, monthlyCountableIncomeBani := 500000 } = true ∧
    isEligibleDependent 405000 { isMinorChildUnder18 := true, monthlyCountableIncomeBani := 0, hillPlainAgriForestSqm := 10001 } = false := by
  decide +kernel

/-- Universal part-time floor reference trajectory (`OUG 156/2024 Art. LXVI(5)` + `OUG 89/2025 Art. III(5)`):
    - `2025-01-01..2026-06-30`: `3,750 lei` (`4,050 - 300`)
    - `2026-07-01..2026-12-31`: `4,125 lei` (`4,325 - 200`)
    - `2027-01-01+`: `4,325 lei` (`4,325 - 0`) -/
theorem part_time_floor_ref_trajectory (d : Day) :
    (day2025Jan1 ≤ d ∧ d < day2026Jul1 → partTimeFloorRefBaseBani d = some 375000) ∧
    (day2026Jul1 ≤ d ∧ d < day2027Jan1 → partTimeFloorRefBaseBani d = some 412500) ∧
    (day2027Jan1 ≤ d → partTimeFloorRefBaseBani d = some 432500) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    have hn1 : ¬(d < day2025Jan1) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinWageBani generalMinWageBani sliceWindowParams
    simp only [hn1, h2, ↓reduceIte]
    by_cases h26 : d < day2026Jan1
    · simp only [h26, ↓reduceIte]; decide
    · simp only [h26, ↓reduceIte]; decide
  · intro ⟨h1, h2⟩
    have hn1 : ¬(d < day2025Jan1) := by
      have hord : day2025Jan1 < day2026Jul1 := by decide
      exact Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hord) h1)
    have hn26 : ¬(d < day2026Jan1) := by
      have hord : day2026Jan1 < day2026Jul1 := by decide
      exact Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hord) h1)
    have hn26j : ¬(d < day2026Jul1) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinWageBani generalMinWageBani sliceWindowParams
    simp only [hn1, hn26, hn26j, h2, ↓reduceIte]
    decide
  · intro h1
    have hn1 : ¬(d < day2025Jan1) := by
      have hord : day2025Jan1 < day2027Jan1 := by decide
      exact Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hord) h1)
    have hn26 : ¬(d < day2026Jan1) := by
      have hord : day2026Jan1 < day2027Jan1 := by decide
      exact Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hord) h1)
    have hn26j : ¬(d < day2026Jul1) := by
      have hord : day2026Jul1 < day2027Jan1 := by decide
      exact Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hord) h1)
    have hn27 : ¬(d < day2027Jan1) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinWageBani generalMinWageBani sliceWindowParams
    simp only [hn1, hn26, hn26j, hn27, ↓reduceIte]
    decide

/-- Worked Example 10 — Prorated mid-month part-time floor (`10/20` active days in 2025), H2 2026 part-time floor
    (`4,125 lei`), outside `funcția de bază` (`Art. 78(2) lit. b)`), and `Art. 76(4) lit. a)` occasional gifts (`300 lei` cap). -/
theorem worked_ex10_prorated_floor_secondary_job_and_gifts :
    let proratedPartTime : PayrollInput := {
      incomeMonthDay := ymd 2025 8 15
      isFullTimeCimOrService := false
      contractBaseSalaryBani := 150000
      activeWorkingDays := 10
      totalWorkingDaysInMonth := 20
      partTimeFloorException := some .none
    }
    let secondaryJobAtMW : PayrollInput := {
      incomeMonthDay := ymd 2025 8 15
      isBaseFunction := false
      contractBaseSalaryBani := 405000
      dependentsCount := 2
      employeeAgeYears := 23
      enrolledMinorChildrenCount := 1
      empArt78Deductions := { unionDuesPaidBani := 4000 }
    }
    let giftsEmp : PayrollInput := {
      incomeMonthDay := ymd 2026 4 15
      contractBaseSalaryBani := 1000000
      occasionalGiftsBani := [30000, 30000, 50000] -- 2x 300 lei exempt + 500 lei (300 exempt + 200 taxable)
    }
    holdsOnValue (evalPayroll proratedPartTime) (fun r =>
      -- Prorated floor = 3,750 * 10/20 = 1,875 lei -> CAS floor 469 (468.75), CASS floor 188 (187.50)
      -- Actual employee: CAS 375, CASS 150 -> employer top-ups: 94 lei CAS + 38 lei CASS
      r.casEmployeeBani == 37500 &&
      r.cassEmployeeBani == 15000 &&
      r.employerCasFloorTopUpBani == 9400 &&
      r.employerCassFloorTopUpBani == 3800) = true ∧
    holdsOnValue (evalPayroll secondaryJobAtMW) (fun r =>
      -- Outside funcția de bază: 0 slice, 0 basic/supp personal deduction, 0 Art. 78(2)(a) deductions!
      r.nonTaxableSliceBani == 0 &&
      r.basicPersonalDeductionBani == 0 &&
      r.supplementaryPersonalDeductionBani == 0 &&
      r.employeeArt78DeductionsBani == 0) = true ∧
    holdsOnValue (evalPayroll giftsEmp) (fun r =>
      r.giftsExemptBani == 90000 &&
      r.giftsTaxableBani == 20000 &&
      r.casBaseBani == 1020000) = true := by
  decide +kernel

/-- Worked Example 11 — Full `Art. 78(2) lit. a)` employee-paid deduction basket in March 2026 (`OUG 8/2026`):
    union dues (`≤ 1%`), voluntary pension (`400 EUR/yr`), occupational pension (`400 EUR/yr`), PEPP (`400 EUR/yr`),
    private health (`400 EUR/yr`), sports (`100 EUR/yr`), and `Art. 96^1` ETFs (`400 EUR/yr`) at `5.0000 RON/EUR`. -/
theorem worked_ex11_full_art78_mar2026_deduction_basket :
    let inp : PayrollInput := {
      incomeMonthDay := ymd 2026 3 20
      contractBaseSalaryBani := 1000000
      bnrEurRon4 := some 50000
      empArt78Deductions := {
        unionDuesPaidBani := 15000                  -- 150 lei paid, capped at 1% * 10,000 = 100 lei!
        voluntaryPensionPaidBani := 50000           -- 500 lei <= 2,000 lei (400 EUR)
        occupationalPensionPaidBani := 50000        -- 500 lei <= 2,000 lei (400 EUR)
        peppPaidBani := 50000                       -- 500 lei <= 2,000 lei (400 EUR)
        privateHealthPaidBani := 50000              -- 500 lei <= 2,000 lei (400 EUR)
        sportsPaidBani := 60000                     -- 600 lei paid, capped at 100 EUR = 500 lei!
        art96_1InvestmentsPaidExclFeesBani := 50000 -- 500 lei <= 2,000 lei (400 EUR)
      }
    }
    holdsOnValue (evalPayroll inp) (fun r =>
      -- Total employee Art. 78(2)(a) deductions = 100 + 500 + 500 + 500 + 500 + 500 + 500 = 3,100 lei
      r.employeeArt78DeductionsBani == 310000 &&
      -- Net for PIT = 10,000 - 2,500 - 1,000 = 6,500; PIT base = 6,500 - 3,100 = 3,400 -> PIT = 340 lei
      r.pitTaxableBaseBani == 340000 &&
      r.pitDueBani == 34000 &&
      r.employeeNetCashBani == 616000) = true := by
  decide +kernel

end RoFiscal.L2.Payroll_SpecA
