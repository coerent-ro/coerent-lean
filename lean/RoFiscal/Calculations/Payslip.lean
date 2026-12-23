-- ABOUTME: Canonical audited Gold engine for Romanian 2025-2026 Salaries & Employer Payroll (Title IV Arts. 60, 66, 76-82 & Title V Arts. 135^1, 138-147^1, 156-169^2, 220^1-220^7).
-- ABOUTME: Unifies SpecA (Neon) & SpecB (Astra), resolves all 17 adjudicated statutory divergences, pins 177 live SHA-256 corpus nodes, and blocks all unknown facts via Verdict.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.List
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Corpus.BatchBProvenance
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Payroll
import RoFiscal.Articles.Art60
import RoFiscal.Articles.Art76
import RoFiscal.Articles.Art135_150_Cas
import RoFiscal.Articles.Art146
import RoFiscal.Articles.Art77
import RoFiscal.Articles.Art78_82

namespace RoFiscal.Calculations.Payslip

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchAProvenance
open RoFiscal.Corpus.BatchBProvenance
open RoFiscal.Articles.Art146 (SummedBaseComparison compareSummedBase)

/-!
## 1. Provenance Citations (177 Active Statutory Nodes: 54 in `T05` + 123 in `T06`)

Every active Title IV (`T05`: `Art. 60`, `Art. 66`, `Arts. 76–82`) and Title V (`T06`: `Arts. 135^1`,
`138`, `139–147^1`, `156`, `157–169^2`, `220^1–220^7`) statutory node in `lane_a_payroll` is pinned
below using its `normalize_v1` 256-bit `Nat` SHA-256 digest and kernel-verified fresh against
`RoFiscal.Generated.CF.T05.tree` and `RoFiscal.Generated.CF.T06.tree`.
-/

/-- All 54 active Title IV (`T05`) statutory nodes pinned for Lane A Payroll Gold. -/
def payroll_t05_cites : List Cite := [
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

/-- All 123 active Title V (`T06`) statutory nodes pinned for Lane A Payroll Gold. -/
def payroll_t06_cites : List Cite := [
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

/-- Combined 177 active statutory citations for Lane A Payroll Gold (`T05` 54 + `T06` 123). -/
def payroll_cites : List Cite :=
  payroll_t05_cites ++ payroll_t06_cites

/-- Dispatch a payroll citation to `T05.tree` (`art < 13500`) or `T06.tree` (`art ≥ 13500`). -/
def citeMatchesPayrollTrees (c : Cite) : Bool :=
  if c.art < 13500 then Corpus.citeFresh RoFiscal.Generated.CF.T05.tree c
  else Corpus.citeFresh RoFiscal.Generated.CF.T06.tree c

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

/-- Exact active citation counts: `54` in `T05` + `123` in `T06` = `177` live statutory nodes. -/
theorem payroll_cites_count :
    payroll_t05_cites.length = 54 ∧
    payroll_t06_cites.length = 123 ∧
    payroll_cites.length = 177 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 177 pinned Title IV & Title V payroll statutory nodes is live
    and byte-identical (after `normalize_v1`) to `T05.tree` and `T06.tree`. -/
theorem payroll_cites_fresh :
    payroll_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true ∧
    payroll_t06_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T06.tree) = true ∧
    payroll_cites.all citeMatchesPayrollTrees = true := by
  decide +kernel

/-- Negative control: flipping a SINGLE BIT (LSB `xor 1`) of a real pinned `T05` or `T06` SHA-256 digest
    immediately fails `citeMatchesPayrollTrees`! -/
theorem payroll_cites_catches_single_bit_mutation :
    citeMatchesPayrollTrees
      { art := 7700, para := 400
        textSha := 0x31961563a6f1ef7065daff40cf8501ce7961fd38edad7b785dadf3224509f091 ^^^ 1 } = false ∧
    citeMatchesPayrollTrees
      { art := 14600, para := 506
        textSha := 0x9bca6ce13be99c1164570adf46f2aa7e70754604b71a09123529505a8872a5be ^^^ 1 } = false := by
  decide +kernel

/-- Repealed-corpus sentinels: all 14 repealed sector-exemption & historical payroll articles/paragraphs
    are confirmed repealed in `T05.tree` and `T06.tree`. -/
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

/-- All 12 external primary legislative acts driving 2025–2026 payroll are SHA-256 pinned in Batch A/B. -/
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
## 2. Core Helpers, Typed Blockers, Statutory Dates & Rates
-/

/-- Standard half-up rounding to integer bani (`1/100` RON). Exact on integer-bani `Rat` values. -/
def roundHalfUpToBan (q : Rat) : Bani :=
  Core.roundHalfUpBan q

/-- Statutory date anchors for Romanian payroll from 2025. -/
def dayOug89Start : Day := ymd 2026 1 1
def dayMinimumWageH2Start : Day := ymd 2026 7 1

/-- `OUG 54/2026 Art. 60(1) lit. a), (6)`: the exempt amount of the minimum wage for income from January 2027. -/
def dayOug54ExemptAmountStart : Day := ymd 2027 1 1

/-- `OUG 54/2026 Art. 60(1) lit. b)`: the lower exempt amount from 1 July 2027. -/
def dayOug54ExemptAmountReduced : Day := ymd 2027 7 1

/-- First day with no exempt amount: `OUG 54/2026 Art. 60(6)` covers income up to December 2027. -/
def dayMinimumWageExemptAmountEnd : Day := ymd 2028 1 1

/-- Statutory payroll contribution and tax rates (`Art. 64(1)`, `Art. 78(2)`, `Art. 138`, `Art. 156`, `Art. 220^3(1)`),
    read from `Parameters.Payroll`. -/
def pitSalaryRate : Rate := RoFiscal.Parameters.Payroll.salaryIncomeTaxRate.earliest.value
def casEmployeeRate : Rate := RoFiscal.Parameters.Payroll.casEmployeeRate.earliest.value
def casEmployerNormalRate : Rate := { num := 0, den := 100, den_pos := by omega }
def casEmployerParticularRate : Rate := RoFiscal.Parameters.Payroll.casEmployerArduousConditionsRate.earliest.value
def casEmployerSpecialRate : Rate := RoFiscal.Parameters.Payroll.casEmployerSpecialConditionsRate.earliest.value
def cassEmployeeRate : Rate := RoFiscal.Parameters.Payroll.cassEmployeeRate.earliest.value
def camEmployerRate : Rate := RoFiscal.Parameters.Payroll.camRate.earliest.value

/-! ### Typed `Blocker` Scope & Missing-Fact Keys (Zero Fact-Asserting Defaults!) -/

def scopeIdInvalidWorkingTime : Nat := 14605600
def scopeIdContractBelowMinimumWage : Nat := 16400100
def scopeIdUnlawfulMealVoucherNominal : Nat := 16501400
def scopeIdDuplicateGiftKey : Nat := 76040100
def scopeIdInvalidGiftPriorUsage : Nat := 76040101
def scopeIdInvalidPostedSocial : Nat := 14600500
def clauseMealVoucherExceedsDaysWorked : Nat := 165012

def factKeyBaseSalaryNotReduced : FactKey := .transitionalAct 15606602
def factKeyGiftEmployerTerms : FactKey := .transitionalAct 76040001
def factKeyPartTimeFloorStatus : FactKey := .transitionalAct 14605700
def factKeyPartTimeFloorEvidence : FactKey := .transitionalAct 14605800
def factKeyResidentArt59 : FactKey := .transitionalAct 77010059
def factKeyFemaleEmployee : FactKey := .transitionalAct 76040002

/-!
## 3. National & Sector Minimum Wages, Employment Kinds, and Repeal of Sector Exemptions
-/

/-- Employer/employee economic sector (`HG 1506/2024`, `HG 146/2026`, `OUG 156/2024 Art. LXIX-LXX`). -/
inductive PayrollSector where
  | general
  | it
  | construction
  | agriFood
deriving DecidableEq, Repr

/-- Employment relationship kind (`DIV-03`: `Art. 146(5^6)` floor applies to CIM only; `300/200` slice
    applies to BOTH full-time CIM and full-time `raport de serviciu` per `OUG 156/2024 Art. LXVI(3)` /
    `OUG 89/2025 Art. III(3)` / `OUG 54/2026 Art. 60(3)`). -/
inductive EmploymentKind where
  | fullTimeEmploymentContract
  | partTimeEmploymentContract
  | fullTimePublicService
  | partTimePublicService
deriving DecidableEq, Repr

def EmploymentKind.isFullTime : EmploymentKind → Bool
  | .fullTimeEmploymentContract | .fullTimePublicService => true
  | .partTimeEmploymentContract | .partTimePublicService => false

def EmploymentKind.isEmploymentContract : EmploymentKind → Bool
  | .fullTimeEmploymentContract | .partTimeEmploymentContract => true
  | .fullTimePublicService | .partTimePublicService => false

/-- Statutory working conditions for employer CAS (`Art. 138 lit. b), c)`). -/
inductive WorkingConditions where
  | normal     -- 0% employer CAS
  | particularConditions  -- +4% employer CAS
  | specialConditions   -- +8% employer CAS
deriving DecidableEq, Repr

def employerCasRate : WorkingConditions → Rate
  | .normal => casEmployerNormalRate
  | .particularConditions => casEmployerParticularRate
  | .specialConditions => casEmployerSpecialRate

private theorem day_before {d a b : Int} (h : d < a) (hab : a ≤ b) : ¬ b ≤ d := by omega

private theorem day_from {d a b : Int} (h : ¬ d < b) (hab : a ≤ b) : a ≤ d := by omega

/-- The schedule gives the wages pinned from `HG 1506/2024` and `HG 146/2026`, and nothing before 2025. -/
theorem generalMinimumWageBani_eq (d : Day) :
    generalMinimumWageBani d =
      if d < dayCoverageStart then none
      else if d < dayMinimumWageH2Start then some (minimumWageHg1506_2024GrossLei * 100)
      else some (minimumWageH2GrossLei * 100) := by
  unfold generalMinimumWageBani scheduledBani Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Payroll.minimumGrossWage, List.foldl, dayCoverageStart, dayMinimumWageH2Start,
    Option.any_none, Bool.false_eq_true, ite_false, minimumWageHg1506_2024GrossLei, minimumWageH2GrossLei]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1]
  · by_cases h2 : d < ymd 2026 7 1
    · have h3 : ¬ ymd 2026 7 1 ≤ d := Int.not_le.mpr h2
      simp [h1, h2, h3]
    · have h3 : ymd 2026 7 1 ≤ d := Int.not_lt.mp h2
      simp [h1, h2, h3]

/-- Sector statutory gross minimum wage in bani (`OUG 156/2024 Art. LXIX-LXX` & `HG 1506/2024` / `HG 146/2026`):
    the higher of the sector wage and the general wage, each read from its dated schedule. -/
def sectorMinimumWageBani (s : PayrollSector) (d : Day) : Option Nat :=
  match generalMinimumWageBani d with
  | none => none
  | some genMW =>
      match s with
      | .general | .it => some genMW
      | .construction =>
          (scheduledBani RoFiscal.Parameters.Payroll.constructionMinimumGrossWage d).map (max · genMW)
      | .agriFood =>
          (scheduledBani RoFiscal.Parameters.Payroll.agriFoodMinimumGrossWage d).map (max · genMW)

/-- A wage table with one value, in force from `2025-01-01`. -/
private theorem scheduledBani_single (schedule : Schedule Nat) (d : Day)
    (hfirst : schedule.earliest.first = dayCoverageStart) (hlater : schedule.later = [])
    (hopen : schedule.publishedBefore = none) (hd : ¬ d < dayCoverageStart) :
    scheduledBani schedule d = some schedule.earliest.value := by
  unfold scheduledBani Schedule.on Schedule.stepOn
  simp [hfirst, hlater, hopen, hd]

/-- The sector schedules give the wages pinned from `OUG 156/2024 Art. LXIX-LXX`. -/
theorem sectorMinimumWageBani_eq (s : PayrollSector) (d : Day) :
    sectorMinimumWageBani s d =
      match generalMinimumWageBani d with
      | none => none
      | some genMW =>
          match s with
          | .general | .it => some genMW
          | .construction => some (max constructionMinimumWageBani genMW)
          | .agriFood => some (max agriFoodMinimumWageBani genMW) := by
  unfold sectorMinimumWageBani
  by_cases hd : d < dayCoverageStart
  · have hgen : generalMinimumWageBani d = none := by rw [generalMinimumWageBani_eq]; simp [hd]
    simp [hgen]
  · have hcon := scheduledBani_single RoFiscal.Parameters.Payroll.constructionMinimumGrossWage d rfl rfl rfl hd
    have hagr := scheduledBani_single RoFiscal.Parameters.Payroll.agriFoodMinimumGrossWage d rfl rfl rfl hd
    cases generalMinimumWageBani d with
    | none => rfl
    | some genMW => cases s <;> simp [hcon, hagr] <;> rfl

/-- Public `Ask RoFiscal` entrypoint: resolve sector minimum wage in bani on day `d`. -/
def evalMinimumWage (s : PayrollSector) (d : Day) : Verdict Nat :=
  match sectorMinimumWageBani s d with
  | none => .blocked beforeWageCoverage
  | some mw => .value mw

/-- Annual Jan-1 national minimum wage selector (`Art. 135^1(3)`): delegates to
    `Art135_150_Cas.evalJan1MinimumWageBani`. -/
def evalJan1MinimumWageBani (year : Nat) : Option Nat :=
  RoFiscal.Articles.Art135_150_Cas.evalJan1MinimumWageBani year

/-- On 1 January of both 2025 and 2026 the wage in force is the `4,050 lei` of `HG 1506/2024`. -/
theorem jan1MinimumWageBani_eq (year : Nat) (hyear : year = 2025 ∨ year = 2026) :
    evalJan1MinimumWageBani year = some (minimumWageHg1506_2024GrossLei * 100) :=
  RoFiscal.Articles.Art135_150_Cas.jan1MinimumWageBani_eq year hyear

/-!
## 4. Non-Taxable Minimum-Wage Slice (`300 -> 200 -> 100 lei`, `OUG 156/2024 Art. LXVI`, `OUG 89/2025 Art. III` & `OUG 54/2026 Art. 60`)

Adjudicated resolution (`DIV-05`):
- Unknown `baseSalaryNotReduced = none` blocks via `Verdict` UNLESS already disqualified by a known fact!
- Exact `Rat` cap check `sliceTestGrossRat ≤ grossCapBani` (includes cultural & nursery vouchers; excludes ONLY
  meal vouchers, holiday vouchers, and `indemnizația de hrană` per `alin. (1) lit. b)`).
- Supports explicit `alin. (4)` proration fraction `fractionAtMinimumWage` (at most the part of the month worked), clamped to
  `min sliceTestGrossRat (maxSlice * frac)` so exempt slice never exceeds earned income!
-/

structure SliceWindowParams where
  maxSliceBani : Nat
  grossCapBani : Nat
  floorReductionBani : Nat
  allowsNormativeActSectorMinimumWage : Bool
deriving DecidableEq, Repr

/-- The exempt amount and its gross limit on a day, read from their dated schedules, or `none` on a day
    the law holds no exempt amount: before the first stored act, and from `2028-01-01`, because
    `OUG 54/2026 Art. 60(6)` applies the article to income up to December 2027 only. The floor of
    `Art. 146(5^6)` and `Art. 168(6^1)` drops by the same amount (`OUG 156/2024 Art. LXVI(5)`,
    `OUG 89/2025 Art. III(5)`, `OUG 54/2026 Art. 60(5)`). `OUG 156/2024 Art. LXVI(1) lit. a)` requires a
    wage set by Government decision; from `2026-01-01` `OUG 89/2025 Art. III(1) lit. a)`, and for 2027
    `OUG 54/2026 Art. 60(1)`, accept a wage set by any normative act. -/
def sliceWindowParams (d : Day) : Option SliceWindowParams :=
  match RoFiscal.Parameters.Payroll.minimumWageExemptAmount.on d,
        RoFiscal.Parameters.Payroll.minimumWageExemptAmountGrossLimit.on d with
  | .inForce (some exemptAmount) _, .inForce (some grossLimit) _ =>
      some { maxSliceBani := exemptAmount
             grossCapBani := grossLimit
             floorReductionBani := exemptAmount
             allowsNormativeActSectorMinimumWage := decide (dayOug89Start ≤ d) }
  | _, _ => none

/-- The schedules give the amounts pinned from `OUG 156/2024 Art. LXVI` and `OUG 89/2025 Art. III`, then
    those of `OUG 54/2026 Art. 60(1)`: `200 lei` up to a gross of `4,600 lei` from `2027-01-01` and `100 lei`
    up to `4,800 lei` from `2027-07-01`. They hold no exempt amount from `2028-01-01`. -/
theorem sliceWindowParams_eq (d : Day) :
    sliceWindowParams d =
      if d < dayCoverageStart then none
      else if d < dayOug89Start then
        some { maxSliceBani := oug156_2024NonTaxableSliceBani
               grossCapBani := oug156_2024GrossCapBani
               floorReductionBani := oug156_2024NonTaxableSliceBani
               allowsNormativeActSectorMinimumWage := false }
      else if d < dayMinimumWageH2Start then
        some { maxSliceBani := oug89_2025NonTaxableSliceH1Bani
               grossCapBani := oug89_2025GrossCapH1Bani
               floorReductionBani := oug89_2025NonTaxableSliceH1Bani
               allowsNormativeActSectorMinimumWage := true }
      else if d < dayOug54ExemptAmountStart then
        some { maxSliceBani := oug89_2025NonTaxableSliceH2Bani
               grossCapBani := oug89_2025GrossCapH2Bani
               floorReductionBani := oug89_2025NonTaxableSliceH2Bani
               allowsNormativeActSectorMinimumWage := true }
      else if d < dayOug54ExemptAmountReduced then
        some { maxSliceBani := 20000
               grossCapBani := 460000
               floorReductionBani := 20000
               allowsNormativeActSectorMinimumWage := true }
      else if d < dayMinimumWageExemptAmountEnd then
        some { maxSliceBani := 10000
               grossCapBani := 480000
               floorReductionBani := 10000
               allowsNormativeActSectorMinimumWage := true }
      else none := by
  unfold sliceWindowParams Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Payroll.minimumWageExemptAmount,
    RoFiscal.Parameters.Payroll.minimumWageExemptAmountGrossLimit, List.foldl, dayCoverageStart, dayOug89Start,
    dayMinimumWageH2Start, dayOug54ExemptAmountStart, dayOug54ExemptAmountReduced,
    dayMinimumWageExemptAmountEnd, Option.any_none, Bool.false_eq_true, ite_false,
    oug156_2024NonTaxableSliceBani, oug156_2024GrossCapBani, oug89_2025NonTaxableSliceH1Bani,
    oug89_2025GrossCapH1Bani, oug89_2025NonTaxableSliceH2Bani, oug89_2025GrossCapH2Bani]
  by_cases h0 : d < ymd 2025 1 1
  · simp [h0]
  · by_cases h1 : d < ymd 2026 1 1
    · simp [h0, h1, day_before h1 (Int.le_refl _),
        day_before h1 (by decide : ymd 2026 1 1 ≤ ymd 2026 7 1),
        day_before h1 (by decide : ymd 2026 1 1 ≤ ymd 2027 1 1),
        day_before h1 (by decide : ymd 2026 1 1 ≤ ymd 2027 7 1),
        day_before h1 (by decide : ymd 2026 1 1 ≤ ymd 2028 1 1)]
    · by_cases h2 : d < ymd 2026 7 1
      · simp [h0, h1, h2, day_from h1 (Int.le_refl _), day_before h2 (Int.le_refl _),
          day_before h2 (by decide : ymd 2026 7 1 ≤ ymd 2027 1 1),
          day_before h2 (by decide : ymd 2026 7 1 ≤ ymd 2027 7 1),
          day_before h2 (by decide : ymd 2026 7 1 ≤ ymd 2028 1 1)]
      · by_cases h3 : d < ymd 2027 1 1
        · simp [h0, h1, h2, h3, day_from h1 (Int.le_refl _), day_from h2 (Int.le_refl _),
            day_before h3 (Int.le_refl _),
            day_before h3 (by decide : ymd 2027 1 1 ≤ ymd 2027 7 1),
            day_before h3 (by decide : ymd 2027 1 1 ≤ ymd 2028 1 1)]
        · by_cases h4 : d < ymd 2027 7 1
          · simp [h0, h1, h2, h3, h4, day_from h1 (Int.le_refl _), day_from h3 (Int.le_refl _),
              day_before h4 (Int.le_refl _),
              day_before h4 (by decide : ymd 2027 7 1 ≤ ymd 2028 1 1)]
          · by_cases h5 : d < ymd 2028 1 1
            · simp [h0, h1, h2, h3, h4, h5, day_from h1 (Int.le_refl _), day_from h4 (Int.le_refl _),
                day_before h5 (Int.le_refl _)]
            · simp [h0, h1, h2, h3, h4, h5, day_from h5 (Int.le_refl _)]

def sliceRequiredBaseBani (s : PayrollSector) (d : Day) : Option Nat :=
  match sliceWindowParams d with
  | none => none
  | some p =>
      if p.allowsNormativeActSectorMinimumWage then sectorMinimumWageBani s d
      else generalMinimumWageBani d

/-- Working-time record for the income month (validates `totalWorkingDays > 0`, `active ≤ total` and the stated
    fraction, see `WorkingTime.resolvedFraction`). -/
structure WorkingTime where
  totalWorkingDays : Nat
  activeWorkingDays : Nat
  /-- The part of the whole month in which the base salary was the minimum wage (`OUG 156/2024 Art. LXVI(4)`,
      `OUG 89/2025 Art. III(4)`, `OUG 54/2026 Art. 60(4)`), needed when it is shorter than the part worked.
      When `none`, it is `activeWorkingDays / totalWorkingDays`. The exempt amount shrinks by the day of hiring, the day
      of leaving and "fracția din lună pentru care se determină veniturile din salarii", so the fraction cannot be
      larger than the part worked. -/
  fractionAtMinimumWage : Option Rat := none
deriving DecidableEq, Repr

/-- The part of the income month that carries the exempt amount. The law does not say whether that part is counted in
    working days or in calendar days (`OUG 54/2026 Art. 60(4)`), so a stated fraction may follow either count. When `k`
    working days lie outside the contract, at most `n - k` of the `n` calendar days of the month belong to it. -/
def WorkingTime.resolvedFraction (w : WorkingTime) (incomeMonthDay : Day) : Verdict Rat :=
  if w.totalWorkingDays == 0 || w.activeWorkingDays > w.totalWorkingDays then
    .blocked (.outOfScope scopeIdInvalidWorkingTime)
  else
    match w.fractionAtMinimumWage with
    | none => .value ((w.activeWorkingDays : Rat) / (w.totalWorkingDays : Rat))
    | some f =>
        let calendarDays := daysInMonth (yearOfDay incomeMonthDay) (monthOfDay incomeMonthDay)
        if f < 0 || (w.activeWorkingDays == 0 && f != 0) ||
            (calendarDays : Rat) < f * (calendarDays : Rat) + ((w.totalWorkingDays - w.activeWorkingDays : Nat) : Rat) then
          .blocked (.outOfScope scopeIdInvalidWorkingTime)
        else .value f

structure SliceFacts where
  incomeMonthDay : Day
  sector : PayrollSector
  employment : EmploymentKind
  isBaseFunction : Bool
  contractBaseSalaryBani : Nat
  /-- Anti-abuse check (`OUG 156/2024 Art. LXVI(2)` / `OUG 89/2025 Art. III(2)` / `OUG 54/2026 Art. 60(2)`):
      `none` blocks unless disqualified! The act in force in the income month sets the period in which the
      base salary may not have been reduced. For income of 2027 it runs from the entry into force of
      `OUG 54/2026` (`2026-12-19`) to `2027-12-31`, so a reduction made earlier in 2026 no longer counts. -/
  baseSalaryNotReduced : Option Bool
  /-- Exact `Rat` monthly gross `Art. 76(1)-(3)` excl. meal/holiday vouchers & `indemnizația de hrană` (incl. cultural/nursery!). -/
  sliceTestGrossRat : Rat
  workingTime : WorkingTime
deriving DecidableEq, Repr

def evalNonTaxableSliceWith (baseNotReducedKey : FactKey) (inp : SliceFacts) : Verdict Rat :=
  Core.Verdict.bind (inp.workingTime.resolvedFraction inp.incomeMonthDay) fun frac =>
    match generalMinimumWageBani inp.incomeMonthDay with
    | none => .blocked beforeWageCoverage
    | some _ =>
        match sliceWindowParams inp.incomeMonthDay, sliceRequiredBaseBani inp.sector inp.incomeMonthDay with
        -- The law holds no exempt amount in the month (`OUG 54/2026 Art. 60(6)`: none after December 2027).
        | none, _ => .value 0
        | some _, none => .blocked beforeWageCoverage
        | some params, some reqBase =>
            if !inp.employment.isFullTime || !inp.isBaseFunction then .value 0
            else if inp.contractBaseSalaryBani != reqBase then .value 0
            else if inp.sliceTestGrossRat > (params.grossCapBani : Rat) then .value 0
            else
              match inp.baseSalaryNotReduced with
              | some false => .value 0
              | none => .blocked (.missing [baseNotReducedKey])
              | some true =>
                  let rawSlice : Rat := (params.maxSliceBani : Rat) * frac
                  .value (RatUtil.clampNonneg (RatUtil.minRat inp.sliceTestGrossRat rawSlice))

/-- Public `Ask RoFiscal` entrypoint: evaluate exact `300 -> 200 -> 100 lei` non-taxable minimum-wage slice (in bani). -/
def evalNonTaxableSlice (inp : SliceFacts) : Verdict Rat :=
  evalNonTaxableSliceWith factKeyBaseSalaryNotReduced inp

/-!
## 5. Meal Vouchers (`Legea 165/2018 Art. 14`), Occasional Gifts (`Art. 76(4) lit. a)`), and `33%` Fringe Benefits (`Art. 76(4^1)-(4^2)`)
-/

/-- The schedule gives the values pinned from the indexation orders and `Legea 201/2025`. -/
theorem mealVoucherMaxNominalBani_eq (d : Day) :
    mealVoucherMaxNominalBani d =
      if d < mealVoucherCapOmf4679StartDay then none
      else if d < mealVoucherCapOmf484StartDay then some mealVoucherCapOmf4679Bani
      else if d < mealVoucherCapLaw201StartDay then some mealVoucherCapOmf484Bani
      else if d < mealVoucherCapOmf1254StartDay then some mealVoucherCapLaw201Bani
      else some mealVoucherCapOmf1254Bani := by
  unfold mealVoucherMaxNominalBani scheduledBani Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Payroll.mealVoucherMaximumValue, List.foldl, mealVoucherCapOmf4679StartDay,
    mealVoucherCapOmf484StartDay, mealVoucherCapLaw201StartDay, mealVoucherCapOmf1254StartDay,
    mealVoucherCapOmf4679Bani, mealVoucherCapOmf484Bani, mealVoucherCapLaw201Bani,
    mealVoucherCapOmf1254Bani, Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h0 : d < ymd 2024 10 1
  · simp [h0]
  · by_cases h1 : d < ymd 2025 4 1
    · simp [h0, h1, day_before h1 (Int.le_refl _),
        day_before h1 (by decide : ymd 2025 4 1 ≤ ymd 2025 11 1),
        day_before h1 (by decide : ymd 2025 4 1 ≤ ymd 2026 10 1)]
    · by_cases h2 : d < ymd 2025 11 1
      · simp [h0, h1, h2, day_from h1 (Int.le_refl _), day_before h2 (Int.le_refl _),
          day_before h2 (by decide : ymd 2025 11 1 ≤ ymd 2026 10 1)]
      · by_cases h3 : d < ymd 2026 10 1
        · simp [h0, h1, h2, h3, day_from h2 (Int.le_refl _), day_before h3 (Int.le_refl _)]
        · simp [h0, h1, h2, h3, day_from h3 (Int.le_refl _)]

/-- Canonical statutory validation of granted meal vouchers (`DIV-06`: `Legea 165/2018 Art. 14` prohibits
    nominal value `> cap`; lawful vouchers enter `CASS + PIT` and are exempt from `CAS + CAM`). -/
def evalLawfulMealVouchers (d : Day) (vouchersBani : List Nat) : Verdict Nat :=
  if vouchersBani.isEmpty then .value 0
  else
    match mealVoucherMaxNominalBani d with
    | none => .blocked beforeMealVoucherCoverage
    | some cap =>
        if vouchersBani.all (fun v => v ≤ cap) then .value vouchersBani.sum
        else .blocked (.outOfScope scopeIdUnlawfulMealVoucherNominal)

/-- Statutory day-count reconciliation of granted meal vouchers (`Legea 165/2018 Arts. 12(1)-(3), 14`, `G13`):
    validates each voucher nominal against the `Art. 14` cap AND rejects granting more vouchers than
    `daysWorked` (`Art. 12(2)-(3)` requires return of undue excess vouchers). -/
def evalLawfulMealVouchersForDays (d : Day) (daysWorked : Nat) (vouchersBani : List Nat) : Verdict Nat :=
  Core.Verdict.bind (evalLawfulMealVouchers d vouchersBani) fun total =>
    if vouchersBani.length > daysWorked then
      .blocked (.conflict clauseMealVoucherExceedsDaysWorked clauseMealVoucherExceedsDaysWorked)
    else
      .value total

/-- Separate tax-audit helper (`DIV-06`): splits non-compliant over-cap voucher payments into
    within-cap vs excess-over-cap bani for retrospective audit assessment. -/
structure MealVoucherAuditSplit where
  totalNominalBani : Nat
  withinCapBani : Nat
  excessOverCapBani : Nat
  exceedsStatutoryCap : Bool
deriving DecidableEq, Repr

def evalMealVoucherExcessAudit (d : Day) (numVouchers nominalPerVoucherBani : Nat) :
    Verdict MealVoucherAuditSplit :=
  if numVouchers == 0 || nominalPerVoucherBani == 0 then
    .value { totalNominalBani := 0, withinCapBani := 0, excessOverCapBani := 0, exceedsStatutoryCap := false }
  else
    match mealVoucherMaxNominalBani d with
    | none => .blocked beforeMealVoucherCoverage
    | some cap =>
        let capped := min nominalPerVoucherBani cap
        let total := numVouchers * nominalPerVoucherBani
        let within := numVouchers * capped
        .value {
          totalNominalBani := total
          withinCapBani := within
          excessOverCapBani := total - within
          exceedsStatutoryCap := decide (cap < nominalPerVoucherBani)
        }

/-- Statutory per-person per-occasion non-taxable gift cap (`Art. 76(4) lit. a)` & `Art. 142 lit. b)`): `300.00 RON`. -/
def occasionalGiftCapBani : Nat := 30000

inductive GiftOccasion where
  | easter
  | christmas
  | equivalentReligiousHoliday (id : Nat)
  | march8
  | june1
  | other
deriving DecidableEq, Repr

inductive GiftRecipient where
  | employee
  | child (id : Nat) (ageYears : Nat)
deriving DecidableEq, Repr

/-- Structured occasional gift (`DIV-15`: enforces gender for March 8 with `Option Bool` blocking, `< 18` for
    children, CIM/internal regulation terms with `Option Bool` blocking, mandatory prior usage `≤ 300 lei`,
    and `(occasion, recipient)` uniqueness). -/
structure OccasionalGift where
  occasion : GiftOccasion
  recipient : GiftRecipient
  amountBani : Nat
  /-- Provided in CIM or internal regulation (`Art. 76(4) lit. a)`): `none` blocks if gift otherwise qualifies! -/
  eligibleEmployerTerms : Option Bool
  previouslyExemptBani : Nat
deriving DecidableEq, Repr

def OccasionalGift.key (g : OccasionalGift) : GiftOccasion × Option Nat :=
  (g.occasion, match g.recipient with | .employee => none | .child id _ => some id)

def OccasionalGift.qualifiesForPersonWith (femaleKey : FactKey) (g : OccasionalGift)
    (femaleEmployee : Option Bool) : Verdict Bool :=
  match g.occasion, g.recipient with
  | .march8, .employee =>
      match femaleEmployee with
      | none => .blocked (.missing [femaleKey])
      | some b => .value b
  | .june1, .child _ age => .value (decide (age < 18))
  | .easter, .employee | .christmas, .employee | .equivalentReligiousHoliday _, .employee => .value true
  | .easter, .child _ age | .christmas, .child _ age | .equivalentReligiousHoliday _, .child _ age =>
      .value (decide (age < 18))
  | _, _ => .value false

def OccasionalGift.qualifiesForPerson (g : OccasionalGift) (femaleEmployee : Option Bool) : Verdict Bool :=
  g.qualifiesForPersonWith factKeyFemaleEmployee femaleEmployee

def evalSingleGiftWith (femaleKey termsKey : FactKey) (femaleEmployee : Option Bool)
    (g : OccasionalGift) : Verdict (Nat × Nat) :=
  if g.previouslyExemptBani > occasionalGiftCapBani then
    .blocked (.outOfScope scopeIdInvalidGiftPriorUsage)
  else if g.amountBani == 0 then
    .value (0, 0)
  else
    Core.Verdict.bind (g.qualifiesForPersonWith femaleKey femaleEmployee) fun qual =>
      if !qual then
        .value (0, g.amountBani)
      else
        match g.eligibleEmployerTerms with
        | none => .blocked (.missing [termsKey])
        | some false => .value (0, g.amountBani)
        | some true =>
            let rem := occasionalGiftCapBani - g.previouslyExemptBani
            let ex := min g.amountBani rem
            .value (ex, g.amountBani - ex)

/-- Evaluate `(exemptBani, taxableExactBani)` for one occasional gift; blocks if `femaleEmployee = none` on an 8 March
    employee gift, or if `eligibleEmployerTerms = none` on a positive qualifying gift! -/
def evalSingleGift (femaleEmployee : Option Bool) (g : OccasionalGift) : Verdict (Nat × Nat) :=
  evalSingleGiftWith (.inputFact "female_employee" []) (.inputFact "g_eligible_employer_terms" [])
    femaleEmployee g

def evalOccasionalGiftsWith (femaleKey : FactKey) (termsKeyAt : Nat → FactKey)
    (femaleEmployee : Option Bool) (gifts : List OccasionalGift) : Verdict (Nat × Nat) :=
  if !listUnique (gifts.map OccasionalGift.key) then
    .blocked (.outOfScope scopeIdDuplicateGiftKey)
  else
    let rec go (idx : Nat) : List OccasionalGift → Nat → Nat → Verdict (Nat × Nat)
      | [], accEx, accTax => .value (accEx, accTax)
      | g :: gs, accEx, accTax =>
          Core.Verdict.bind (evalSingleGiftWith femaleKey (termsKeyAt idx) femaleEmployee g) fun (ex, tax) =>
            go (idx + 1) gs (accEx + ex) (accTax + tax)
    go 0 gifts 0 0

/-- Aggregate `(totalExemptExactBani, totalTaxableExactBani)` across a list of occasional gifts (rejecting duplicate keys). -/
def evalOccasionalGifts (femaleEmployee : Option Bool) (gifts : List OccasionalGift) : Verdict (Nat × Nat) :=
  evalOccasionalGiftsWith factKeyFemaleEmployee (fun _ => factKeyGiftEmployerTerms) femaleEmployee gifts

/-!
## 6. Part-Time / Low-Wage CAS & CASS Floor (`Art. 146(5^6)-(5^9)`, `Art. 168(6^1)`)

Adjudicated resolutions (`DIV-01`, `DIV-02`, `DIV-03`, `DIV-04`):
- Applies ONLY to `EmploymentKind.isEmploymentContract` (`fullTimeEmploymentContract | partTimeEmploymentContract`), NOT `raport de serviciu` (`DIV-03`).
- `Art. 146(5^7)` age boundaries: student `< 26`, apprentice `< 18` (`DIV-01`).
- `Art. 146(5^7) lit. e)` multiple-CIM cumulative base threshold: `partTimeFloorRefBaseBani d` (`3,750 lei` in
  2025–H1 2026, `4,125 lei` in H2 2026 and H1 2027, `4,225 lei` in H2 2027, the full minimum wage from
  `2028-01-01`) per `OUG 156/2024 Art. LXVI(5)`, `OUG 89/2025 Art. III(5)` & `OUG 54/2026 Art. 60(5)` (`DIV-02`).
- Unknown `partTimeFloorStatus = none` blocks when `isEmploymentContract && belowFloor`; claiming `lit. a), c), d), e)` without
  `Art. 146(5^8)` documentary proof blocks with `factKeyPartTimeFloorEvidence`; `lit. b)` apprentice `< 18`
  needs no external document (`DIV-04`).
-/

structure PartTimeFloorFacts where
  employeeAgeYears : Nat
  /-- `Art. 146(5^7)` status facts (`none` blocks unless another statutory ground already establishes exemption!). -/
  enrolledStudent : Option Bool := none
  apprentice : Option Bool := none
  disabilityOrReducedHoursRight : Option Bool := none
  publicOldAgePension : Option Bool := none
  specialOrNonIntegratedPension : Option Bool := none
  employmentContractCount : Option Nat := none
  cumulativeEmploymentContractBaseBani : Option Nat := none
  /-- Documentary evidence per `Art. 146(5^8)` (`none` or `some false` blocks if corresponding status holds!). -/
  evidencedStudent : Option Bool := none
  evidencedShortDay : Option Bool := none
  evidencedPension : Option Bool := none
  /-- The declaration of `OMF 1855/2022 Art. 2(1)` on several contracts: `some false` states that the employee did not
      file it, and each employer then applies the floor (`Art. 2(5)`). -/
  evidencedMultipleCims : Option Bool := none
  /-- Working days of the month on which at least one of the employment contracts was active
      (`Art146.compareSummedBase`), asked only when the summed base does not decide without it. -/
  employmentContractsActiveWorkingDays : Option Nat := none
deriving DecidableEq, Repr

/-- Monthly full-month floor reference base: the minimum wage less the exempt amount while the law holds one
    (`3,750` in 2025–H1 2026, `4,125` in H2 2026 and H1 2027, `4,225` in H2 2027), and the full minimum
    wage from 2028. -/
def partTimeFloorRefBaseBani (d : Day) : Option Nat :=
  match lowestActiveMinimumWageBani d, sliceWindowParams d with
  | some mw, some p => some (mw - p.floorReductionBani)
  | some mw, none => some mw
  | none, _ => none

/-- Prorated monthly floor reference base (exact `Rat` in bani). -/
def partTimeProratedFloorBase (d : Day) (w : WorkingTime) : Verdict Rat :=
  if w.totalWorkingDays == 0 || w.activeWorkingDays > w.totalWorkingDays then
    .blocked (.outOfScope scopeIdInvalidWorkingTime)
  else
    match partTimeFloorRefBaseBani d with
    | none => .blocked beforeWageCoverage
    | some refBase =>
        .value (((refBase * w.activeWorkingDays : Nat) : Rat) / (w.totalWorkingDays : Rat))

private inductive FloorGroundStatus where
  | exempt
  | ruledOut
  | missingStatus
  | missingEvidence
  | contradictoryWorkingTime
deriving DecidableEq, Repr

/-- Evaluate whether a CIM employee is exempt from the `Art. 146(5^6)`/`168(6^1)` floor under `Art. 146(5^7)-(5^8)`.
    Never silently defaults unknown status flags to `false`:
    - returns `.value true` if ANY statutory ground (`lit. a)-e)`) is established (with `Art. 146(5^8)` proof where required);
    - blocks on `factKeyPartTimeFloorEvidence` if a claimed substantive ground lacks documentary evidence. A
      declaration on several contracts that the employee did not file rules that ground out (`OMF 1855/2022 Art. 2(5)`);
    - blocks on `factKeyPartTimeFloorStatus` if any still-possible ground has unknown (`none`) status;
    - returns `.value false` ONLY when every statutory ground is explicitly ruled out! -/
private def partTimeFloorEvidenceKeys (gStudent gShortDay gPension gMultiple : FloorGroundStatus) :
    List FactKey :=
  (if gStudent == .missingEvidence then [.inputFact "facts_part_time_floor_status_evidenced_student" []] else []) ++
  (if gShortDay == .missingEvidence then [.inputFact "facts_part_time_floor_status_evidenced_short_day" []] else []) ++
  (if gPension == .missingEvidence then [.inputFact "facts_part_time_floor_status_evidenced_pension" []] else []) ++
  (if gMultiple == .missingEvidence then [.inputFact "facts_part_time_floor_status_evidenced_multiple_cims" []] else [])

private def partTimeFloorStatusKeys (f : PartTimeFloorFacts) (summedBase : Option SummedBaseComparison) :
    List FactKey :=
  (if f.employeeAgeYears < 26 && f.enrolledStudent.isNone then
     [.inputFact "facts_part_time_floor_status_enrolled_student" []] else []) ++
  (if f.employeeAgeYears < 18 && f.apprentice.isNone then
     [.inputFact "facts_part_time_floor_status_apprentice" []] else []) ++
  (if f.disabilityOrReducedHoursRight.isNone then
     [.inputFact "facts_part_time_floor_status_disability_or_reduced_hours_right" []] else []) ++
  (if f.publicOldAgePension.isNone then
     [.inputFact "facts_part_time_floor_status_public_old_age_pension" []] else []) ++
  (if f.publicOldAgePension == some true && f.specialOrNonIntegratedPension.isNone then
     [.inputFact "facts_part_time_floor_status_special_or_non_integrated_pension" []] else []) ++
  -- Without the declaration on several contracts no fact about them can lift the floor.
  (if f.evidencedMultipleCims == some false then [] else
    (if f.employmentContractCount.isNone then
       [.inputFact "facts_part_time_floor_status_employment_contract_count" []] else []) ++
    (if f.employmentContractCount.any (2 ≤ ·) && f.cumulativeEmploymentContractBaseBani.isNone then
       [.inputFact "facts_part_time_floor_status_cumulative_employment_contract_base_lei" []] else []) ++
    (if f.employmentContractCount.any (2 ≤ ·) && summedBase == some .needsActiveDays then
       [.inputFact "facts_part_time_floor_status_employment_contracts_active_working_days" []] else []))

def evalPartTimeFloorExemptWith (useCatalogKeys : Bool) (d : Day) (w : WorkingTime) (f : PartTimeFloorFacts) :
    Verdict Bool :=
  match partTimeFloorRefBaseBani d with
  | none => .blocked beforeWageCoverage
  | some refBase =>
      let summedBase : Option SummedBaseComparison := f.cumulativeEmploymentContractBaseBani.map
        (compareSummedBase refBase w.totalWorkingDays w.activeWorkingDays f.employmentContractsActiveWorkingDays)
      let gStudent : FloorGroundStatus :=
        if !(f.employeeAgeYears < 26) then .ruledOut
        else match f.enrolledStudent with
          | none => .missingStatus
          | some false => .ruledOut
          | some true =>
              if f.evidencedStudent == some true then .exempt else .missingEvidence
      let gApprentice : FloorGroundStatus :=
        if !(f.employeeAgeYears < 18) then .ruledOut
        else match f.apprentice with
          | none => .missingStatus
          | some false => .ruledOut
          | some true => .exempt
      let gShortDay : FloorGroundStatus :=
        match f.disabilityOrReducedHoursRight with
        | none => .missingStatus
        | some false => .ruledOut
        | some true =>
            if f.evidencedShortDay == some true then .exempt else .missingEvidence
      let gPension : FloorGroundStatus :=
        match f.publicOldAgePension with
        | none => .missingStatus
        | some false => .ruledOut
        | some true =>
            match f.specialOrNonIntegratedPension with
            | none => .missingStatus
            | some true => .ruledOut
            | some false =>
                if f.evidencedPension == some true then .exempt else .missingEvidence
      let gMultiple : FloorGroundStatus :=
        if f.evidencedMultipleCims == some false then .ruledOut
        else match f.employmentContractCount with
        | none => .missingStatus
        | some cnt =>
            if cnt < 2 then .ruledOut
            else match summedBase with
              | none | some .needsActiveDays => .missingStatus
              | some .activeDaysOutOfRange => .contradictoryWorkingTime
              | some .belowMinimum => .ruledOut
              | some .reachesMinimum => if f.evidencedMultipleCims == some true then .exempt else .missingEvidence
      let outcomes : List FloorGroundStatus :=
        [gStudent, gApprentice, gShortDay, gPension, gMultiple]
      if outcomes.any (· == .exempt) then
        .value true
      else if gMultiple == .contradictoryWorkingTime then
        .blocked (.outOfScope scopeIdInvalidWorkingTime)
      else if outcomes.any (· == .missingEvidence) then
        .blocked (.missing (if useCatalogKeys then partTimeFloorEvidenceKeys gStudent gShortDay gPension gMultiple
          else [factKeyPartTimeFloorEvidence]))
      else if outcomes.any (· == .missingStatus) then
        .blocked (.missing (if useCatalogKeys then partTimeFloorStatusKeys f summedBase
          else [factKeyPartTimeFloorStatus]))
      else
        .value false

/-- `evalPartTimeFloorExemptWith` for a contract active in the whole month, unless `w` says otherwise. -/
def evalPartTimeFloorExempt (d : Day) (f : PartTimeFloorFacts)
    (w : WorkingTime := { totalWorkingDays := 20, activeWorkingDays := 20 }) : Verdict Bool :=
  evalPartTimeFloorExemptWith false d w f

/-!
## 7. Personal Deductions (`Art. 77(1)-(14)`), Dependants, & Employee Deductions (`Art. 78(2) lit. a)`)

Adjudicated resolutions (`DIV-07`, `DIV-08`, `DIV-09`, `DIV-10`, `DIV-11`, `DIV-17`):
- Explicit 41-row statutory table (`Art. 77(4)`) proven identical to closed-form formula on all 205 cells.
- Fractional-leu gross in `(MW + 50k, MW + 50k + 1)` blocks via `.disputed scopeIdArt77FractionalGrossGap` (`DIV-08`).
- `residentEligibleArt59 : Option Bool` blocks if `none` at `funcția de bază` (`DIV-17`).
- Outputs BOTH exact `Rat` personal deductions AND `Art. 66` whole-leu deductions (`DIV-07`).
- Union dues capped at `1%` of gross (`Legea 367/2022 Art. 25`, `DIV-09`).
- `OUG 8/2026` securities (`Art. 78(2)(a)(vi)`): enforces payment `≥ 2026-03-01`, settlement in income month,
  fee subtraction, `Art. 96^1` intermediary & complete statement (`DIV-10`), and mandatory prior-YTD ledger (`DIV-11`)!
-/

/-- Public catalog adapter for the closed-form `Art. 77(4)` percentage in basis points;
    delegates to `Art77.art77FormulaBps`. -/
def evalArt77FormulaBps (bracket dependants : Nat) : Nat :=
  RoFiscal.Articles.Art77.art77FormulaBps bracket dependants

/-- Dependant specification under `Art. 77(5)-(9)` (`DIV-17`: includes `allocatedHere` for non-minor relatives). -/
structure DependantSpec where
  id : Nat
  ownMinorChild : Bool
  spouseOrKinThroughSecondDegree : Bool
  supportedDuringMonth : Bool
  allocatedHere : Bool
  countableMonthlyIncomeBani : Nat
  hillOrPlainAgriculturalForestM2 : Nat
  mountainAgriculturalForestM2 : Nat
deriving DecidableEq, Repr

/-- `Art. 77(5)-(9)` basic dependant eligibility (`≤ 20% * MW` income cap, `10,000 / 20,000 m²` land caps). -/
def isEligibleDependant (minimumWageBani : Nat) (d : DependantSpec) : Bool :=
  d.supportedDuringMonth &&
  d.hillOrPlainAgriculturalForestM2 ≤ 10000 &&
  d.mountainAgriculturalForestM2 ≤ 20000 &&
  (d.ownMinorChild ||
    (d.spouseOrKinThroughSecondDegree && d.allocatedHere && 5 * d.countableMonthlyIncomeBani ≤ minimumWageBani))

def countEligibleDependants (minimumWageBani : Nat) (ds : List DependantSpec) : Verdict Nat :=
  if !listUnique (ds.map (·.id)) then
    .blocked (.outOfScope RoFiscal.Articles.Art77.scopeIdDuplicateDependantId)
  else
    .value (ds.filter (isEligibleDependant minimumWageBani)).length

/-- Enrolled minor child for `Art. 77(10) lit. b)` (`100 lei/month/child`, single-parent designation `Art. 77(12)-(13)`). -/
structure SchoolChildSpec where
  id : Nat
  ageYears : Nat
  enrolled : Bool
  designatedToThisParentAndEmployer : Bool
deriving DecidableEq, Repr

structure PersonalDeductionFacts where
  /-- `Art. 77(1)` residency under `Art. 59(1)(a), (2), (2^1)`: `none` blocks at `funcția de bază`! -/
  residentEligibleArt59 : Option Bool
  permanentMissionAbroad : Bool
  employeeAgeYears : Nat
  /-- Either provide explicit verified `DependantSpec` records OR a pre-verified count. -/
  dependants : List DependantSpec := []
  verifiedExtraDependantsCount : Nat := 0
  schoolChildren : List SchoolChildSpec := []
deriving DecidableEq, Repr

structure PersonalDeductionResult where
  eligibleDependantsCount : Nat
  eligibleSchoolChildrenCount : Nat
  basicExactRat : Rat
  youthExactRat : Rat
  basicArt66Bani : Bani
  supplementaryArt66Bani : Bani
  totalAppliedBani : Bani
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: compute `Art. 77` basic & supplementary personal deductions
    (both exact `Rat` and `Art. 66` rounded whole-leu, capped to `Art. 77(2)` monthly taxable net!). -/
def evalPersonalDeductionWith
    (residentKey : FactKey)
    (minimumWageBani : Nat)
    (isBaseFunction : Bool)
    (grossExactBani : Rat)
    (netBeforePersonalExactBani : Rat)
    (inp : PersonalDeductionFacts) : Verdict PersonalDeductionResult :=
  if !isBaseFunction || inp.permanentMissionAbroad || netBeforePersonalExactBani ≤ 0 then
    .value {
      eligibleDependantsCount := 0
      eligibleSchoolChildrenCount := 0
      basicExactRat := 0
      youthExactRat := 0
      basicArt66Bani := 0
      supplementaryArt66Bani := 0
      totalAppliedBani := 0
    }
  else
    match inp.residentEligibleArt59 with
    | none => .blocked (.missing [residentKey])
    | some false =>
        .value {
          eligibleDependantsCount := 0
          eligibleSchoolChildrenCount := 0
          basicExactRat := 0
          youthExactRat := 0
          basicArt66Bani := 0
          supplementaryArt66Bani := 0
          totalAppliedBani := 0
        }
    | some true =>
        if !listUnique (inp.schoolChildren.map (·.id)) then
          .blocked (.outOfScope RoFiscal.Articles.Art77.scopeIdDuplicateChildId)
        else
          Core.Verdict.bind (countEligibleDependants minimumWageBani inp.dependants) fun depFromList =>
            let totalDeps := depFromList + inp.verifiedExtraDependantsCount
            Core.Verdict.bind (RoFiscal.Articles.Art77.art77DeductionBracket minimumWageBani grossExactBani) fun rowOpt =>
              let basicExact : Rat :=
                match rowOpt with
                | none => 0
                | some k => ((minimumWageBani * RoFiscal.Articles.Art77.art77TableLookupBps k totalDeps : Nat) : Rat) / 10000
              let basicRounded : Bani := roundArt66HalfDownRat basicExact
              let youthExact : Rat :=
                if inp.employeeAgeYears < 26 && grossExactBani ≤ ((minimumWageBani + 200000 : Nat) : Rat) then
                  ((minimumWageBani * 15 : Nat) : Rat) / 100
                else 0
              let youthRounded : Bani := roundArt66HalfDownRat youthExact
              let eligChildren :=
                (inp.schoolChildren.filter fun c =>
                  c.ageYears < 18 && c.enrolled && c.designatedToThisParentAndEmployer).length
              let childDedBani : Bani := (10000 * eligChildren : Nat)
              let suppRounded : Bani := youthRounded + childDedBani
              let rawTotal : Bani := basicRounded + suppRounded
              let capNetFloor : Bani := netBeforePersonalExactBani.floor
              let applied : Bani := min (max 0 capNetFloor) rawTotal
              .value {
                eligibleDependantsCount := totalDeps
                eligibleSchoolChildrenCount := eligChildren
                basicExactRat := basicExact
                youthExactRat := youthExact
                basicArt66Bani := basicRounded
                supplementaryArt66Bani := suppRounded
                totalAppliedBani := applied
              }

def evalPersonalDeduction
    (minimumWageBani : Nat)
    (isBaseFunction : Bool)
    (grossExactBani : Rat)
    (netBeforePersonalExactBani : Rat)
    (inp : PersonalDeductionFacts) : Verdict PersonalDeductionResult :=
  evalPersonalDeductionWith factKeyResidentArt59 minimumWageBani isBaseFunction grossExactBani
    netBeforePersonalExactBani inp

/-!
## 8. Unified Gold Monthly Payroll Engine (`evalMonthlyPayroll`) & Filing Regime (`Arts. 80–82, 147(4)`)
-/

/-- Verify that a caller-supplied whole-leu posted D112 social amount lies in `[floor, ceil]` of exact bani. -/
def compatiblePostedSocialLei (wholeLei : Nat) (exactBani : Rat) : Bool :=
  let q : Rat := exactBani / 100
  (wholeLei : Int) == q.floor || (wholeLei : Int) == q.ceil

/-- Complete canonical monthly payroll input record (zero silent fact-asserting defaults on unknown facts!). -/
structure PayrollFacts where
  incomeMonthDay : Day
  sector : PayrollSector
  employment : EmploymentKind
  workingConditions : WorkingConditions
  isBaseFunction : Bool
  contractBaseSalaryBani : Nat
  /-- Optional actual earned base salary for the income month (in bani), separated from monthly
      contractual `contractBaseSalaryBani` (`Arts. 76(1), 139(1), 157(1)`, `OUG 89/2025 Art. III(1),(4)-(5)`).
      When `none`, prorates `contractBaseSalaryBani * activeWorkingDays / totalWorkingDays`. -/
  earnedBaseSalaryExactBani : Option Rat := none
  cashBonusesAndWageSupplementsBani : Nat := 0
  publicFoodAllowanceBani : Nat := 0
  /-- `OUG 156/2024 Art. LXVI(2)` / `OUG 89/2025 Art. III(2)` / `OUG 54/2026 Art. 60(2)` anti-abuse confirmation
      for the period of the act in force in the income month (`none` blocks if slice otherwise qualifies!). -/
  baseSalaryNotReduced : Option Bool
  workingTime : WorkingTime
  /-- Individual nominal amounts of granted meal vouchers (validated `≤ statutory cap` per `Legea 165/2018 Art. 14`). -/
  mealVouchersBani : List Nat := []
  holidayVouchersWithinCapBani : Nat := 0
  culturalAndNurseryVouchersBani : Nat := 0
  /-- Explicit incompatibility flags (`Art. 76(4^1) lit. b), d)` can apply even if 0 vouchers were issued in this specific month). -/
  receivesMealVouchers : Bool
  receivesHolidayVouchers : Bool
  /-- Required ONLY when an 8 March employee gift (`Art. 76(4) lit. a)`) is claimed (`none` blocks on 8 March gift,
      never blocks when no 8 March employee gift is present). -/
  femaleEmployee : Option Bool := none
  occasionalGifts : List OccasionalGift := []
  /-- Employer-ordered `Art. 76(4^1)` benefits (`Art. 76(4^2)`). -/
  fringeBenefits33 : List FringeBenefitItem := []
  /-- BNR EUR/RON rate (4 decimals, e.g. `50985` = `5.0985`), required ONLY when a positive EUR claim is active. -/
  bnrEurRon4 : Option Nat := none
  /-- `Art. 146(5^7)-(5^8)` part-time floor status: `none` blocks whenever `isEmploymentContract && actualBase < proratedFloor`! -/
  partTimeFloorStatus : Option PartTimeFloorFacts := none
  personal : PersonalDeductionFacts
  empArt78Deductions : EmployeeArt78Facts := {}
  pitExemption : RoFiscal.Articles.Art60.ActivePitExemption
  exemptFromCasArt141 : Bool
  /-- Optional verified D112 whole-leu `(casLei, cassLei)` override (`DIV-16`); defaults to D112 half-up rounding! -/
  postedEmployeeSocialLei : Option (Nat × Nat) := none
deriving DecidableEq, Repr

/-- Complete canonical monthly payroll assessment (BOTH exact `Rat` Title V liabilities AND D112 whole-leu amounts!). -/
structure PayrollResult where
  nonTaxableSliceExactBani : Rat
  mealVouchersTotalBani : Nat
  giftsExemptBani : Nat
  giftsTaxableBani : Nat
  fringe33ExemptExactBani : Rat
  fringe33TaxableExactBani : Rat
  casBaseExactBani : Rat
  cassBaseExactBani : Rat
  camBaseExactBani : Rat
  /-- Exact `Rat` Title V liabilities (unrounded statutory formula). -/
  casEmployeeExactRat : Rat
  cassEmployeeExactRat : Rat
  employerCasWorkCondExactRat : Rat
  employerCasFloorTopUpExactRat : Rat
  employerCassFloorTopUpExactRat : Rat
  camEmployerExactRat : Rat
  /-- D112 whole-leu social liabilities (half-up, or verified caller-posted employee CAS/CASS). -/
  casEmployeeBani : Bani
  cassEmployeeBani : Bani
  employerCasWorkCondBani : Bani
  employerCasFloorTopUpBani : Bani
  employerCassFloorTopUpBani : Bani
  camEmployerBani : Bani
  /-- Title IV personal & employee deductions + `Art. 66` half-down PIT. -/
  basicPersonalDeductionExactRat : Rat
  youthDeductionExactRat : Rat
  basicPersonalDeductionBani : Bani
  supplementaryPersonalDeductionBani : Bani
  employeeArt78DeductionsExactBani : Rat
  pitTaxableBaseExactBani : Rat
  pitDueBani : Bani
  /-- Cash & total cost conservation outputs. -/
  employeeNetCashBani : Bani
  totalVouchersFaceValueBani : Nat
  employeeTotalNetValueBani : Bani
  totalEmployerCostBani : Bani
  assumptions : List Core.Assumption := []
deriving DecidableEq, Repr

private def fmtBaniAsLei (bani : Nat) : String :=
  let lei := bani / 100
  let rem := bani % 100
  if rem == 0 then toString lei
  else if rem < 10 then toString lei ++ ".0" ++ toString rem
  else toString lei ++ "." ++ toString rem

private def payslipAssumptions (fr33 : Fringe33Result) (empCeiDeductedBani empCeiPaidBani : Nat) :
    List Core.Assumption :=
  let employerCeiDExempt : Bool :=
    fr33.allocated.any fun item =>
      item.kind == .ceiDeductibleAccount && 0 < item.exemptWithin33CapExactBani
  [ { key := "payslip_art77_enrolled_minors_and_designation_evidence" },
    { key := "payslip_gifts_single_beneficiary_includes_prior_exemptions" },
    { key := "payslip_floor_exception_ground_is_only_claimed_exception" },
    if empCeiDeductedBani > 0 then
      { key := "payslip_art78_deductions_union_health_and_cei_d"
        field := some "facts_emp_art78_deductions_cei_deductible_account_paid_lei"
        value := some (fmtBaniAsLei empCeiPaidBani) }
    else
      { key := "payslip_art78_deductions_union_and_health" }
  ] ++
  (if employerCeiDExempt then
     [{ key := "payslip_employer_cei_d_allocated_in_caller_order_33_pct_cap" }]
   else [])

private def fringeKeysForPayslip : FringeFactKeys := {
  bnrKey := .inputFact "facts_bnr_eur_ron4" []
  mobilityPerDiem := .inputFact "facts_fringe_benefits33_mobility_public_per_diem_lei"
  lodgingConditions := .inputFact "facts_fringe_benefits33_lodging_conditions_met"
  tourismAvgSalary := .inputFact "facts_fringe_benefits33_tourism_annual_avg_gross_salary_lei"
  voluntaryPensionDocs := .inputFact "facts_fringe_benefits33_voluntary_pension_claim_qualifying_documentation"
  voluntaryPensionPrior := .inputFact "facts_fringe_benefits33_voluntary_pension_claim_prior_used_eur"
  occupationalPensionPayDay := .inputFact "facts_fringe_benefits33_occupational_pension_claim_payment_date"
  occupationalPensionDocs := .inputFact "facts_fringe_benefits33_occupational_pension_claim_qualifying_documentation"
  occupationalPensionPrior := .inputFact "facts_fringe_benefits33_occupational_pension_claim_prior_used_eur"
  medicalDocs := .inputFact "facts_fringe_benefits33_medical_claim_qualifying_documentation"
  medicalPrior := .inputFact "facts_fringe_benefits33_medical_claim_prior_used_eur"
  sportDocs := .inputFact "facts_fringe_benefits33_sport_claim_qualifying_documentation"
  sportPrior := .inputFact "facts_fringe_benefits33_sport_claim_prior_used_eur"
  earlyEduDeclaration := .inputFact "facts_fringe_benefits33_early_education_children_documented_single_parent_and_employer"
  ceiPayDay := .inputFact "facts_fringe_benefits33_cei_deductible_account_payment_date"
  ceiHolderMay := .inputFact "facts_fringe_benefits33_cei_deductible_account_holder_may_contribute"
  ceiTerms := .inputFact "facts_fringe_benefits33_cei_deductible_account_conditions_met"
}

private def employeeArt78PayslipKeys : EmployeeArt78FactKeys := {
  unionDuesDoc := .inputFact "facts_emp_art78_deductions_union_dues_paid_lei" []
  priorEmployerCert := .inputFact "facts_emp_art78_deductions_cei_deductible_account_deducted_by_former_employer_lei" []
  bnrEurRon4 := .inputFact "facts_bnr_eur_ron4" []
  voluntaryPensionDocs := .inputFact "facts_emp_art78_deductions_voluntary_pension_qualifying_documentation" []
  voluntaryPensionPrior := .inputFact "facts_emp_art78_deductions_voluntary_pension_prior_used_eur" []
  privateHealthDocs := .inputFact "facts_emp_art78_deductions_private_health_qualifying_documentation" []
  privateHealthPrior := .inputFact "facts_emp_art78_deductions_private_health_prior_used_eur" []
  sportsDocs := .inputFact "facts_emp_art78_deductions_sports_qualifying_documentation" []
  sportsPrior := .inputFact "facts_emp_art78_deductions_sports_prior_used_eur" []
  occupationalPensionPayDay := .inputFact "facts_emp_art78_deductions_occupational_pension_payment_date" []
  occupationalPensionDocs := .inputFact "facts_emp_art78_deductions_occupational_pension_qualifying_documentation" []
  occupationalPensionPrior := .inputFact "facts_emp_art78_deductions_occupational_pension_prior_used_eur" []
  peppPayDay := .inputFact "facts_emp_art78_deductions_pepp_payment_date" []
  peppDocs := .inputFact "facts_emp_art78_deductions_pepp_qualifying_documentation" []
  peppPrior := .inputFact "facts_emp_art78_deductions_pepp_prior_used_eur" []
  securitiesIntermediary := .inputFact "facts_emp_art78_deductions_securities_intermediary_art96_1" []
  securitiesStatement := .inputFact "facts_emp_art78_deductions_securities_statement_complete" []
  securitiesDocs := .inputFact "facts_emp_art78_deductions_securities_debit_claim_qualifying_documentation" []
  securitiesPrior := .inputFact "facts_emp_art78_deductions_securities_debit_claim_prior_used_eur" []
  ceiPayDay := .inputFact "facts_emp_art78_deductions_cei_deductible_account_payment_date" []
  ceiHolderMay := .inputFact "facts_emp_art78_deductions_cei_deductible_account_holder_may_contribute" []
  ceiDocs := .inputFact "facts_emp_art78_deductions_cei_deductible_account_qualifying_documentation" []
  ceiFormerEmployer := .inputFact "facts_emp_art78_deductions_cei_deductible_account_deducted_by_former_employer_lei" []
}

private def evalMonthlyPayrollWith (useCatalogKeys : Bool) (inp : PayrollFacts) : Verdict PayrollResult :=
  match lowestActiveMinimumWageBani inp.incomeMonthDay, sectorMinimumWageBani inp.sector inp.incomeMonthDay with
  | none, _ | _, none => .blocked beforeWageCoverage
  | some lowestMW, some secMW =>
      -- 1. Codul muncii Art. 164 / OUG 156/2024 full-time minimum-wage floor guard (DIV-17)
      if inp.employment.isFullTime && inp.contractBaseSalaryBani < secMW then
        .blocked (.outOfScope scopeIdContractBelowMinimumWage)
      else
        -- 1b. Validate working-time & resolve earned base salary separate from contractual monthly base (B4)
        Core.Verdict.bind (inp.workingTime.resolvedFraction inp.incomeMonthDay) fun _ =>
        let earnedBaseVerdict : Verdict Rat :=
          match inp.earnedBaseSalaryExactBani with
          | some e =>
              if e < 0 then .blocked (.outOfScope scopeIdInvalidWorkingTime)
              else .value e
          | none =>
              .value ((inp.contractBaseSalaryBani : Rat) *
                ((inp.workingTime.activeWorkingDays : Rat) / (inp.workingTime.totalWorkingDays : Rat)))
        Core.Verdict.bind earnedBaseVerdict fun earnedBaseRat =>
        -- 2. Lawful meal vouchers validation + day-count reconciliation (Legea 165/2018 Arts. 12, 14, DIV-06, G13)
        Core.Verdict.bind (evalLawfulMealVouchersForDays inp.incomeMonthDay inp.workingTime.activeWorkingDays
          inp.mealVouchersBani) fun mvTotal =>
        -- 3. Occasional gifts (Art. 76(4) lit. a) & Art. 142 lit. b), DIV-15)
        let giftsVerdict :=
          if useCatalogKeys then
            evalOccasionalGiftsWith (.inputFact "facts_female_employee" [])
              (fun idx => .inputFact "facts_occasional_gifts_eligible_employer_terms" [idx])
              inp.femaleEmployee inp.occasionalGifts
          else
            evalOccasionalGifts inp.femaleEmployee inp.occasionalGifts
        Core.Verdict.bind giftsVerdict fun (giftsEx, giftsTax) =>
        -- 4. 33% monthly cumulated fringe benefits (Art. 76(4^1)-(4^2), DIV-12/13/14)
        let hasMealVouchers := inp.receivesMealVouchers || mvTotal > 0
        let hasHolidayVouchers := inp.receivesHolidayVouchers || inp.holidayVouchersWithinCapBani > 0
        let fringeVerdict :=
          if useCatalogKeys then
            evalFringeBenefits33CapWith fringeKeysForPayslip
              inp.incomeMonthDay inp.contractBaseSalaryBani
              hasMealVouchers hasHolidayVouchers inp.bnrEurRon4
              (inp.fringeBenefits33.map (FringeBenefitItem.atPlaceOfWork inp.isBaseFunction))
          else
            evalFringeBenefits33Cap inp.incomeMonthDay inp.contractBaseSalaryBani
              hasMealVouchers hasHolidayVouchers inp.bnrEurRon4
              (inp.fringeBenefits33.map (FringeBenefitItem.atPlaceOfWork inp.isBaseFunction))
        Core.Verdict.bind fringeVerdict fun fr33 =>
        -- 5. Non-taxable 300/200/100 slice (OUG 156/2024 Art. LXVI, OUG 89/2025 Art. III & OUG 54/2026 Art. 60, DIV-05, B4)
        let grossCashRat : Rat :=
          earnedBaseRat + ((inp.cashBonusesAndWageSupplementsBani + inp.publicFoodAllowanceBani : Nat) : Rat)
        let grossCashExclFoodAllowRat : Rat :=
          earnedBaseRat + (inp.cashBonusesAndWageSupplementsBani : Rat)
        let sliceTestGrossRat : Rat :=
          grossCashExclFoodAllowRat +
          ((giftsTax + inp.culturalAndNurseryVouchersBani : Nat) : Rat) +
          fr33.totalTaxableExactBani
        let sliceInp : SliceFacts := {
          incomeMonthDay := inp.incomeMonthDay
          sector := inp.sector
          employment := inp.employment
          isBaseFunction := inp.isBaseFunction
          contractBaseSalaryBani := inp.contractBaseSalaryBani
          baseSalaryNotReduced := inp.baseSalaryNotReduced
          sliceTestGrossRat := sliceTestGrossRat
          workingTime := inp.workingTime
        }
        Core.Verdict.bind
          (evalNonTaxableSliceWith
            (if useCatalogKeys then .inputFact "facts_base_salary_not_reduced" [] else factKeyBaseSalaryNotReduced)
            sliceInp) fun sliceRat =>
        -- 6. Contribution bases & exact Rat Title V liabilities
        let cashAndTaxableBenefitsRat : Rat :=
          grossCashRat + (giftsTax : Rat) + fr33.totalTaxableExactBani
        let commonAfterSliceRat : Rat := RatUtil.clampNonneg (cashAndTaxableBenefitsRat - sliceRat)
        let casBaseRat : Rat := if inp.exemptFromCasArt141 then 0 else commonAfterSliceRat
        let cassBaseRat : Rat :=
          commonAfterSliceRat + ((mvTotal + inp.holidayVouchersWithinCapBani : Nat) : Rat)
        let camBaseRat : Rat := commonAfterSliceRat
        let casEmpExact : Rat := casBaseRat * casEmployeeRate.toRat
        let cassEmpExact : Rat := cassBaseRat * cassEmployeeRate.toRat
        let empCasWorkCondExact : Rat := casBaseRat * (employerCasRate inp.workingConditions).toRat
        let camEmpExact : Rat := camBaseRat * camEmployerRate.toRat
        -- 7. D112 whole-leu employee CAS & CASS (with optional verified override, DIV-16)
        let empSocialVerdict : Verdict (Bani × Bani) :=
          match inp.postedEmployeeSocialLei with
          | none => .value (roundHalfUpRat casEmpExact, roundHalfUpRat cassEmpExact)
          | some (casLei, cassLei) =>
              if compatiblePostedSocialLei casLei casEmpExact &&
                 compatiblePostedSocialLei cassLei cassEmpExact then
                .value ((casLei * 100 : Nat), (cassLei * 100 : Nat))
              else .blocked (.outOfScope scopeIdInvalidPostedSocial)
        Core.Verdict.bind empSocialVerdict fun (casEmpBani, cassEmpBani) =>
        -- 8. Part-time / low-wage CIM CAS & CASS floor (Art. 146(5^6)-(5^9), Art. 168(6^1), DIV-01..04)
        Core.Verdict.bind (partTimeProratedFloorBase inp.incomeMonthDay inp.workingTime) fun floorBaseRat =>
        let casFloorExact : Rat :=
          if inp.exemptFromCasArt141 then 0 else floorBaseRat * casEmployeeRate.toRat
        let cassFloorExact : Rat := floorBaseRat * cassEmployeeRate.toRat
        let casFloorDiffExactRaw : Rat := RatUtil.clampNonneg (casFloorExact - casEmpExact)
        let cassFloorDiffExactRaw : Rat := RatUtil.clampNonneg (cassFloorExact - cassEmpExact)
        let casFloorBani : Bani := roundHalfUpRat casFloorExact
        let cassFloorBani : Bani := roundHalfUpRat cassFloorExact
        let casFloorDiffBaniRaw : Bani := max 0 (casFloorBani - casEmpBani)
        let cassFloorDiffBaniRaw : Bani := max 0 (cassFloorBani - cassEmpBani)
        let belowFloor : Bool :=
          inp.employment.isEmploymentContract && (commonAfterSliceRat < floorBaseRat || casFloorDiffBaniRaw > 0 || cassFloorDiffBaniRaw > 0)
        let floorVerdict : Verdict (Rat × Rat × Bani × Bani) :=
          if !belowFloor then .value (0, 0, 0, 0)
          else
            match inp.partTimeFloorStatus with
            | none =>
                if useCatalogKeys then
                  .blocked (.missing [
                    .inputFact "facts_part_time_floor_status_employee_age_years" [],
                    .inputFact "facts_part_time_floor_status_enrolled_student" [],
                    .inputFact "facts_part_time_floor_status_apprentice" [],
                    .inputFact "facts_part_time_floor_status_disability_or_reduced_hours_right" [],
                    .inputFact "facts_part_time_floor_status_public_old_age_pension" [],
                    .inputFact "facts_part_time_floor_status_special_or_non_integrated_pension" [],
                    .inputFact "facts_part_time_floor_status_employment_contract_count" [],
                    .inputFact "facts_part_time_floor_status_cumulative_employment_contract_base_lei" []
                  ])
                else
                  .blocked (.missing [factKeyPartTimeFloorStatus])
            | some facts =>
                Core.Verdict.bind (evalPartTimeFloorExemptWith useCatalogKeys inp.incomeMonthDay inp.workingTime
                  facts) fun isEx =>
                  if isEx then .value (0, 0, 0, 0)
                  else .value (casFloorDiffExactRaw, cassFloorDiffExactRaw, casFloorDiffBaniRaw, cassFloorDiffBaniRaw)
        Core.Verdict.bind floorVerdict fun (casTopExact, cassTopExact, casTopBani, cassTopBani) =>
        -- 9. Employer working-conditions CAS & Employer CAM (D112 half-up)
        let empCasWorkCondBani : Bani := roundHalfUpRat empCasWorkCondExact
        let camEmpBani : Bani := roundHalfUpRat camEmpExact
        -- 10. Title IV PIT & deductions (Art. 77 & Art. 78(2), DIV-07..11, DIV-17)
        let totalVouchersFace : Nat :=
          mvTotal + inp.holidayVouchersWithinCapBani + inp.culturalAndNurseryVouchersBani
        let grossForArt77Rat : Rat :=
          grossCashRat + ((totalVouchersFace + giftsTax : Nat) : Rat) + fr33.totalTaxableExactBani
        let pitGrossRat : Rat :=
          commonAfterSliceRat + ((totalVouchersFace : Nat) : Rat)
        let netForPitRat : Rat :=
          RatUtil.clampNonneg (pitGrossRat - (casEmpBani : Rat) - (cassEmpBani : Rat))
        let grossCashRoundedBani : Bani := roundHalfUpToBan grossCashRat
        match inp.pitExemption with
        | .severeOrAccentuatedDisability | .rdInnovationProject =>
            let empNetCash : Bani := grossCashRoundedBani - casEmpBani - cassEmpBani
            let totalGiftsAndFringe : Bani := ((giftsEx + giftsTax + fr33.totalPaidBani : Nat) : Int)
            let empTotalNetVal : Bani := empNetCash + (totalVouchersFace : Int) + totalGiftsAndFringe
            let totalEmpCost : Bani :=
              grossCashRoundedBani + (totalVouchersFace : Int) + totalGiftsAndFringe +
              empCasWorkCondBani + casTopBani + cassTopBani + camEmpBani
            .value {
              nonTaxableSliceExactBani := sliceRat
              mealVouchersTotalBani := mvTotal
              giftsExemptBani := giftsEx
              giftsTaxableBani := giftsTax
              fringe33ExemptExactBani := fr33.totalExemptExactBani
              fringe33TaxableExactBani := fr33.totalTaxableExactBani
              casBaseExactBani := casBaseRat
              cassBaseExactBani := cassBaseRat
              camBaseExactBani := camBaseRat
              casEmployeeExactRat := casEmpExact
              cassEmployeeExactRat := cassEmpExact
              employerCasWorkCondExactRat := empCasWorkCondExact
              employerCasFloorTopUpExactRat := casTopExact
              employerCassFloorTopUpExactRat := cassTopExact
              camEmployerExactRat := camEmpExact
              casEmployeeBani := casEmpBani
              cassEmployeeBani := cassEmpBani
              employerCasWorkCondBani := empCasWorkCondBani
              employerCasFloorTopUpBani := casTopBani
              employerCassFloorTopUpBani := cassTopBani
              camEmployerBani := camEmpBani
              basicPersonalDeductionExactRat := 0
              youthDeductionExactRat := 0
              basicPersonalDeductionBani := 0
              supplementaryPersonalDeductionBani := 0
              employeeArt78DeductionsExactBani := 0
              pitTaxableBaseExactBani := 0
              pitDueBani := 0
              employeeNetCashBani := empNetCash
              totalVouchersFaceValueBani := totalVouchersFace
              employeeTotalNetValueBani := empTotalNetVal
              totalEmployerCostBani := totalEmpCost
              assumptions := payslipAssumptions fr33 0 0
            }
        | .none =>
            Core.Verdict.bind
              (evalPersonalDeductionWith
                (if useCatalogKeys then .inputFact "facts_personal_resident_eligible_art59" [] else factKeyResidentArt59)
                lowestMW inp.isBaseFunction grossForArt77Rat netForPitRat inp.personal)
              fun pers =>
            let emp78Keys := if useCatalogKeys then employeeArt78PayslipKeys else employeeArt78LegacyKeys
            let emp78Verdict :=
              if useCatalogKeys then
                evalEmployeeArt78With employeeArt78PayslipKeys
                  inp.incomeMonthDay inp.isBaseFunction grossForArt77Rat inp.bnrEurRon4 inp.empArt78Deductions
              else
                evalEmployeeArt78 inp.incomeMonthDay inp.isBaseFunction grossForArt77Rat
                  inp.bnrEurRon4 inp.empArt78Deductions
            Core.Verdict.bind emp78Verdict fun empArt78 =>
              let empCeiDeductedBani : Nat :=
                if !inp.isBaseFunction then 0
                else
                  match evalArt78CeiDeductionWith emp78Keys inp.incomeMonthDay
                      inp.empArt78Deductions.ceiDeductibleAccount with
                  | .value r => if 0 < r then r.num.toNat / r.den else 0
                  | _ => 0
              let pitBaseRat : Rat :=
                if inp.isBaseFunction then
                  RatUtil.clampNonneg (netForPitRat - (pers.totalAppliedBani : Rat) - empArt78)
                else netForPitRat
              let pitDue : Bani := roundArt66HalfDownRat (pitBaseRat * pitSalaryRate.toRat)
              let empNetCash : Bani := grossCashRoundedBani - casEmpBani - cassEmpBani - pitDue
              let totalGiftsAndFringe : Bani := ((giftsEx + giftsTax + fr33.totalPaidBani : Nat) : Int)
              let empTotalNetVal : Bani := empNetCash + (totalVouchersFace : Int) + totalGiftsAndFringe
              let totalEmpCost : Bani :=
                grossCashRoundedBani + (totalVouchersFace : Int) + totalGiftsAndFringe +
                empCasWorkCondBani + casTopBani + cassTopBani + camEmpBani
              .value {
                nonTaxableSliceExactBani := sliceRat
                mealVouchersTotalBani := mvTotal
                giftsExemptBani := giftsEx
                giftsTaxableBani := giftsTax
                fringe33ExemptExactBani := fr33.totalExemptExactBani
                fringe33TaxableExactBani := fr33.totalTaxableExactBani
                casBaseExactBani := casBaseRat
                cassBaseExactBani := cassBaseRat
                camBaseExactBani := camBaseRat
                casEmployeeExactRat := casEmpExact
                cassEmployeeExactRat := cassEmpExact
                employerCasWorkCondExactRat := empCasWorkCondExact
                employerCasFloorTopUpExactRat := casTopExact
                employerCassFloorTopUpExactRat := cassTopExact
                camEmployerExactRat := camEmpExact
                casEmployeeBani := casEmpBani
                cassEmployeeBani := cassEmpBani
                employerCasWorkCondBani := empCasWorkCondBani
                employerCasFloorTopUpBani := casTopBani
                employerCassFloorTopUpBani := cassTopBani
                camEmployerBani := camEmpBani
                basicPersonalDeductionExactRat := pers.basicExactRat
                youthDeductionExactRat := pers.youthExactRat
                basicPersonalDeductionBani := pers.basicArt66Bani
                supplementaryPersonalDeductionBani := pers.supplementaryArt66Bani
                employeeArt78DeductionsExactBani := empArt78
                pitTaxableBaseExactBani := pitBaseRat
                pitDueBani := pitDue
                employeeNetCashBani := empNetCash
                totalVouchersFaceValueBani := totalVouchersFace
                employeeTotalNetValueBani := empTotalNetVal
                totalEmployerCostBani := totalEmpCost
                assumptions := payslipAssumptions fr33 empCeiDeductedBani inp.empArt78Deductions.ceiDeductibleAccount.paidBani
              }

/-- Public `Ask RoFiscal` entrypoint: unified Romanian monthly payroll evaluator for months from January 2025. -/
def evalMonthlyPayroll (inp : PayrollFacts) : Verdict PayrollResult :=
  evalMonthlyPayrollWith false inp

/-! ### Filing Cadence (`Art. 80(2)`, `Art. 147(4)`) & Cross-Border / Third-Party Filing (`Arts. 80–82`) -/

inductive EmployerEntityKind where
  | publicInstitution
  | ngoNonProfit
  | profitTaxCompany (priorYearTotalRevEur : Nat) (priorYearAvgEmployees : Nat)
  | microEnterprise (priorYearAvgEmployees : Nat)
  | pfaOrNaturalPersonEmployer
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: D112 filing cadence under `Art. 80(1)-(4)` & `Art. 147(4)`. -/
def evalFilingCadence : EmployerEntityKind → PayrollFilingCadence
  | .publicInstitution => .monthly
  | .ngoNonProfit => .quarterly
  | .profitTaxCompany revEur avgEmp =>
      if revEur ≤ 100000 && avgEmp < 3 then .quarterly else .monthly
  | .microEnterprise avgEmp =>
      if avgEmp < 3 then .quarterly else .monthly
  | .pfaOrNaturalPersonEmployer => .quarterly

theorem salaryFilingCalendarBoundaries :
    salaryFilingWithDeadline (evalSalaryFiling 2025 11 (.domestic .monthly)) =
      .value (⟨.payer, 2025, 12, 25, false⟩, ymd 2025 12 19) ∧
    salaryFilingWithDeadline (evalSalaryFiling 2026 1 .quarterlyInsuranceEvent) =
      .value (⟨.payer, 2026, 2, 25, false⟩, ymd 2026 2 25) ∧
    salaryFilingWithDeadline (evalSalaryFiling 2026 6 .quarterlyInsuranceEvent) =
      .value (⟨.payer, 2026, 7, 25, false⟩, ymd 2026 7 27) ∧
    evalSalaryFiling 2026 6 .quarterlyInsuranceEvent =
      evalSalaryFiling 2026 6 (.domestic .quarterly) := by
  decide +kernel

/-!
## 9. Universal Algebraic, Monotonicity & Conservation Theorems
-/

/-- Universal minimum-wage monotonicity: on every day of 2025 and 2026, every sector minimum wage is
    at least the general national minimum wage. -/
theorem sector_minimum_wage_ge_general (s : PayrollSector) (d : Day) (hd : dayCoverageStart ≤ d) :
    ∃ genMW secMW,
      generalMinimumWageBani d = some genMW ∧
      sectorMinimumWageBani s d = some secMW ∧
      genMW ≤ secMW := by
  rw [sectorMinimumWageBani_eq, generalMinimumWageBani_eq]
  have hnot : ¬(d < dayCoverageStart) := Int.not_lt.mpr hd
  simp only [hnot, ↓reduceIte]
  split
  · cases s <;> exact ⟨405000, _, rfl, rfl, by decide⟩
  · cases s <;> exact ⟨432500, _, rfl, rfl, by decide⟩

/-- Universal equivalence of explicit 41-row `Art. 77(4)` table and closed-form formula across all 205 cells! -/
theorem art77_table_eq_formula_all_205_cells :
    RoFiscal.Articles.Art77.art77TableRowsBps.length = 41 ∧
    (List.range 41).all (fun k =>
      (List.range 6).all (fun deps =>
        RoFiscal.Articles.Art77.art77TableLookupBps k deps == evalArt77FormulaBps k deps)) = true := by
  decide +kernel

/-- Universal monotonicity of `Art. 77(4)` percentages in number of dependants. -/
theorem art77_monotone_in_dependants (k d1 d2 : Nat) (h : d1 ≤ d2) :
    evalArt77FormulaBps k d1 ≤ evalArt77FormulaBps k d2 := by
  have hbase : RoFiscal.Articles.Art77.art77BasePctBps d1 ≤ RoFiscal.Articles.Art77.art77BasePctBps d2 := by
    match d1, d2 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [RoFiscal.Articles.Art77.art77BasePctBps]
    | 0, 1 | 0, 2 | 0, 3 | 0, _ + 4 => simp [RoFiscal.Articles.Art77.art77BasePctBps]
    | 1, 2 | 1, 3 | 1, _ + 4 => simp [RoFiscal.Articles.Art77.art77BasePctBps]
    | 2, 3 | 2, _ + 4 => simp [RoFiscal.Articles.Art77.art77BasePctBps]
    | 3, _ + 4 => simp [RoFiscal.Articles.Art77.art77BasePctBps]
    | _ + 4, _ + 4 => simp [RoFiscal.Articles.Art77.art77BasePctBps]
    | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 | _ + 4, 3 => omega
  unfold evalArt77FormulaBps RoFiscal.Articles.Art77.art77FormulaBps
  by_cases hk : k ≤ 40
  · simp only [hk, ↓reduceIte]; omega
  · simp [hk]

/-- Universal anti-monotonicity of `Art. 77(4)` percentages in gross-salary bracket. -/
theorem art77_antitone_in_bracket (k1 k2 deps : Nat) (h : k1 ≤ k2) :
    evalArt77FormulaBps k2 deps ≤ evalArt77FormulaBps k1 deps := by
  unfold evalArt77FormulaBps RoFiscal.Articles.Art77.art77FormulaBps
  by_cases h2 : k2 ≤ 40
  · have h1 : k1 ≤ 40 := by omega
    simp only [h1, h2, ↓reduceIte]; omega
  · simp [h2]

/-- Universal conservation of occasional gift split (`Art. 76(4) lit. a)`): whenever `evalSingleGift`
    resolves to `.value (ex, tax)`, `ex + tax = g.amountBani` and `ex ≤ 300.00 RON`. -/
theorem single_gift_conservation (female : Option Bool) (g : OccasionalGift) (ex tax : Nat)
    (h : evalSingleGift female g = .value (ex, tax)) :
    ex + tax = g.amountBani ∧ ex ≤ occasionalGiftCapBani := by
  unfold evalSingleGift evalSingleGiftWith at h
  split at h
  · cases h
  · split at h
    · rename_i hzero
      have h0 : g.amountBani = 0 := by simpa using hzero
      cases h; omega
    · cases hq : g.qualifiesForPersonWith (.inputFact "female_employee" []) female with
      | blocked b => simp [hq, Core.Verdict.bind] at h
      | ask _ _ _ => simp [hq, Core.Verdict.bind] at h
      | value qual =>
          simp only [hq, Core.Verdict.bind] at h
          cases qual
          · simp at h; cases h; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hterms : g.eligibleEmployerTerms with
            | none => simp [hterms] at h
            | some b =>
                cases b
                · simp [hterms] at h; cases h; omega
                · simp [hterms] at h; cases h
                  have hle1 : min g.amountBani (occasionalGiftCapBani - g.previouslyExemptBani) ≤ g.amountBani :=
                    Nat.min_le_left _ _
                  have hle2 : min g.amountBani (occasionalGiftCapBani - g.previouslyExemptBani) ≤
                      occasionalGiftCapBani - g.previouslyExemptBani :=
                    Nat.min_le_right _ _
                  omega

/-- Universal `33%` monthly cap conservation (`Art. 76(4^1)-(4^2)`): for ANY remaining cap `remCap`,
    admissible `adm`, and gross `gross`, `exempt = RatUtil.minRat remCap adm` satisfies `exempt ≤ remCap`,
    `exempt ≤ adm`, and `exempt + (gross - exempt) = gross`! -/
theorem cap33_step_conservation (remCap adm gross : Rat) :
    let ex := RatUtil.minRat remCap adm
    let tax := gross - ex
    ex ≤ remCap ∧ ex ≤ adm ∧ ex + tax = gross := by
  dsimp only
  unfold RatUtil.minRat
  split
  · rename_i h
    exact ⟨Rat.le_refl, h, by grind⟩
  · rename_i h
    have hle : adm ≤ remCap := by
      cases Rat.le_total (a := adm) (b := remCap) with
      | inl h1 => exact h1
      | inr h2 => exact absurd h2 h
    exact ⟨hle, Rat.le_refl, by grind⟩

/-- Disqualifier short-circuiting for the `300/200/100` slice (`DIV-05`): even with
    `baseSalaryNotReduced = none` (unknown anti-abuse history), a part-time employee OR an employee
    outside `funcția de bază` resolves to `.value 0`. The statement assumes a day from `2025-01-01`
    to `2027-12-31`, a positive number of working days, active days within them, and no stated
    fraction at the minimum wage. Working time is validated first, so malformed working-time facts
    still block. -/
theorem slice_disqualifier_short_circuits
    (d : Day) (s : PayrollSector) (baseBani : Nat) (grossRat : Rat) (w : WorkingTime)
    (hd1 : dayCoverageStart ≤ d) (hd2 : d < dayMinimumWageExemptAmountEnd)
    (hw : w.totalWorkingDays > 0 ∧ w.activeWorkingDays ≤ w.totalWorkingDays ∧ w.fractionAtMinimumWage = none) :
    evalNonTaxableSlice
      { incomeMonthDay := d, sector := s, employment := .partTimeEmploymentContract, isBaseFunction := true
        contractBaseSalaryBani := baseBani, baseSalaryNotReduced := none
        sliceTestGrossRat := grossRat, workingTime := w } = .value 0 ∧
    evalNonTaxableSlice
      { incomeMonthDay := d, sector := s, employment := .fullTimeEmploymentContract, isBaseFunction := false
        contractBaseSalaryBani := baseBani, baseSalaryNotReduced := none
        sliceTestGrossRat := grossRat, workingTime := w } = .value 0 := by
  rcases hw with ⟨htot, hact, hfrac⟩
  have hwf : w.resolvedFraction d = .value ((w.activeWorkingDays : Rat) / (w.totalWorkingDays : Rat)) := by
    unfold WorkingTime.resolvedFraction
    have h0 : (w.totalWorkingDays == 0) = false := by
      cases h : w.totalWorkingDays with | zero => omega | succ _ => rfl
    have hgt : ¬(w.activeWorkingDays > w.totalWorkingDays) := by omega
    simp [h0, hgt, hfrac]
  have hnot1 : ¬(d < dayCoverageStart) := Int.not_lt.mpr hd1
  have hparams : ∃ p, sliceWindowParams d = some p ∧ 0 < p.maxSliceBani := by
    rw [sliceWindowParams_eq]
    simp only [hnot1, ↓reduceIte]
    by_cases h26 : d < dayOug89Start
    · simp only [h26, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
    · by_cases h26j : d < dayMinimumWageH2Start
      · simp only [h26, h26j, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
      · by_cases h27 : d < dayOug54ExemptAmountStart
        · simp only [h26, h26j, h27, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
        · by_cases h27j : d < dayOug54ExemptAmountReduced
          · simp only [h26, h26j, h27, h27j, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
          · simp only [h26, h26j, h27, h27j, hd2, ↓reduceIte]; exact ⟨_, rfl, by decide⟩
  have hreq : ∃ r, sliceRequiredBaseBani s d = some r := by
    rcases hparams with ⟨p, hp, _⟩
    unfold sliceRequiredBaseBani
    rw [hp]
    dsimp only
    have hgen : ∃ g, generalMinimumWageBani d = some g := by
      rw [generalMinimumWageBani_eq]
      simp only [hnot1, ↓reduceIte]
      split <;> exact ⟨_, rfl⟩
    rcases hgen with ⟨g, hg⟩
    split
    · rw [sectorMinimumWageBani_eq, hg]
      cases s <;> exact ⟨_, rfl⟩
    · exact ⟨g, hg⟩
  have hgen : ∃ g, generalMinimumWageBani d = some g := by
    rw [generalMinimumWageBani_eq]
    simp only [hnot1, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  rcases hparams with ⟨p, hp, _⟩
  rcases hreq with ⟨r, hr⟩
  rcases hgen with ⟨g, hg⟩
  unfold evalNonTaxableSlice evalNonTaxableSliceWith Core.Verdict.bind
  simp [hwf, hg, hp, hr, EmploymentKind.isFullTime]

/-- Universal part-time floor reference trajectory (`OUG 156/2024 Art. LXVI(5)`, `OUG 89/2025 Art. III(5)` &
    `OUG 54/2026 Art. 60(5)`): `3,750 lei` (2025–H1 2026) -> `4,125 lei` (H2 2026 and H1 2027) -> `4,225 lei`
    (H2 2027) -> `4,325 lei` from 2028, when no exempt amount is left. -/
theorem part_time_floor_ref_trajectory (d : Day) :
    (dayCoverageStart ≤ d ∧ d < dayMinimumWageH2Start → partTimeFloorRefBaseBani d = some 375000) ∧
    (dayMinimumWageH2Start ≤ d ∧ d < dayOug54ExemptAmountReduced → partTimeFloorRefBaseBani d = some 412500) ∧
    (dayOug54ExemptAmountReduced ≤ d ∧ d < dayMinimumWageExemptAmountEnd →
      partTimeFloorRefBaseBani d = some 422500) ∧
    (dayMinimumWageExemptAmountEnd ≤ d → partTimeFloorRefBaseBani d = some 432500) := by
  have notBefore {a b : Day} (hab : a ≤ b) (h : b ≤ d) : ¬(d < a) := Int.not_lt.mpr (Int.le_trans hab h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    have hn1 : ¬(d < dayCoverageStart) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinimumWageBani
    rw [sliceWindowParams_eq, generalMinimumWageBani_eq]
    simp only [hn1, h2, ↓reduceIte]
    by_cases h26 : d < dayOug89Start
    · simp only [h26, ↓reduceIte]; decide
    · simp only [h26, ↓reduceIte]; decide
  · intro ⟨h1, h2⟩
    have hn1 := notBefore (by decide : dayCoverageStart ≤ dayMinimumWageH2Start) h1
    have hn26 := notBefore (by decide : dayOug89Start ≤ dayMinimumWageH2Start) h1
    have hn26j : ¬(d < dayMinimumWageH2Start) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinimumWageBani
    rw [sliceWindowParams_eq, generalMinimumWageBani_eq]
    simp only [hn1, hn26, hn26j, h2, ↓reduceIte]
    by_cases h27 : d < dayOug54ExemptAmountStart
    · simp only [h27, ↓reduceIte]; decide
    · simp only [h27, ↓reduceIte]; decide
  · intro ⟨h1, h2⟩
    have hn1 := notBefore (by decide : dayCoverageStart ≤ dayOug54ExemptAmountReduced) h1
    have hn26 := notBefore (by decide : dayOug89Start ≤ dayOug54ExemptAmountReduced) h1
    have hn26j := notBefore (by decide : dayMinimumWageH2Start ≤ dayOug54ExemptAmountReduced) h1
    have hn27 := notBefore (by decide : dayOug54ExemptAmountStart ≤ dayOug54ExemptAmountReduced) h1
    have hn27j : ¬(d < dayOug54ExemptAmountReduced) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinimumWageBani
    rw [sliceWindowParams_eq, generalMinimumWageBani_eq]
    simp only [hn1, hn26, hn26j, hn27, hn27j, h2, ↓reduceIte]
    decide
  · intro h1
    have hn1 := notBefore (by decide : dayCoverageStart ≤ dayMinimumWageExemptAmountEnd) h1
    have hn26 := notBefore (by decide : dayOug89Start ≤ dayMinimumWageExemptAmountEnd) h1
    have hn26j := notBefore (by decide : dayMinimumWageH2Start ≤ dayMinimumWageExemptAmountEnd) h1
    have hn27 := notBefore (by decide : dayOug54ExemptAmountStart ≤ dayMinimumWageExemptAmountEnd) h1
    have hn27j := notBefore (by decide : dayOug54ExemptAmountReduced ≤ dayMinimumWageExemptAmountEnd) h1
    have hn28 : ¬(d < dayMinimumWageExemptAmountEnd) := Int.not_lt.mpr h1
    unfold partTimeFloorRefBaseBani lowestActiveMinimumWageBani
    rw [sliceWindowParams_eq, generalMinimumWageBani_eq]
    simp only [hn1, hn26, hn26j, hn27, hn27j, hn28, ↓reduceIte]
    decide

/-- Universal personal-deduction zeroing outside `funcția de bază`, for permanent mission abroad
    (`Art. 77(14)`), and for non-residents outside `Art. 59(1)(a)/(2)/(2^1)` (`Art. 77(1)`). -/
theorem personal_deduction_zero_invariants
    (mwBani : Nat) (gross net : Rat) (age : Nat) :
    (evalPersonalDeduction mwBani false gross net
      { residentEligibleArt59 := none, permanentMissionAbroad := false, employeeAgeYears := age }) =
      .value ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧
    (evalPersonalDeduction mwBani true gross net
      { residentEligibleArt59 := none, permanentMissionAbroad := true, employeeAgeYears := age }) =
      .value ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧
    (evalPersonalDeduction mwBani true gross net
      { residentEligibleArt59 := some false, permanentMissionAbroad := false, employeeAgeYears := age }) =
      .value ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold evalPersonalDeduction evalPersonalDeductionWith; simp
  · unfold evalPersonalDeduction evalPersonalDeductionWith; split <;> rfl

/-- Universal secondary-job (`Art. 78(2) lit. b)`) zero employee deduction theorem. -/
theorem art78_zero_outside_base_function
    (d : Day) (grossRat : Rat) (e : EmployeeArt78Facts) :
    evalEmployeeArt78 d false grossRat none e = .value 0 := rfl

/-- Universal `Art. 77(3)-(4)` zero basic deduction above `MW + 2,000 lei`:
    for ANY `minimumWageBani` and ANY `grossExactBani > minimumWageBani + 200,000`, `Art77.art77DeductionBracket` returns `.value none`. -/
theorem art77_bracket_none_above_ceiling (mwBani : Nat) (grossExactBani : Rat)
    (hgt : (mwBani : Rat) + 200000 < grossExactBani) :
    RoFiscal.Articles.Art77.art77DeductionBracket mwBani grossExactBani = .value none := by
  unfold RoFiscal.Articles.Art77.art77DeductionBracket
  have h1 : ¬(grossExactBani - (mwBani : Rat) ≤ 0) := by grind
  have h2 : grossExactBani - (mwBani : Rat) > 200000 := by grind
  simp [h1, h2]

/-- A payroll month before the first stored minimum wage is before coverage: for every sector and every
    payslip `evalMinimumWage` and `evalMonthlyPayroll` block with the first covered day, `2025-01-01`
    (`HG 1506/2024 Art. 1`). No year decides the scope. -/
theorem payroll_month_before_coverage (s : PayrollSector) (inp : PayrollFacts)
    (hd : inp.incomeMonthDay < dayCoverageStart) :
    evalMinimumWage s inp.incomeMonthDay = .blocked (.beforeCoverage dayCoverageStart) ∧
    evalMonthlyPayroll inp = .blocked (.beforeCoverage dayCoverageStart) := by
  have hgen : generalMinimumWageBani inp.incomeMonthDay = none := by
    rw [generalMinimumWageBani_eq]; simp [hd]
  have hsec : sectorMinimumWageBani s inp.incomeMonthDay = none := by
    unfold sectorMinimumWageBani; simp [hgen]
  have hlow : lowestActiveMinimumWageBani inp.incomeMonthDay = none := by
    unfold lowestActiveMinimumWageBani; exact hgen
  refine ⟨?_, ?_⟩
  · unfold evalMinimumWage; simp [hsec]; rfl
  · unfold evalMonthlyPayroll evalMonthlyPayrollWith; simp [hlow]; rfl

/-- For the general sector `evalMinimumWage` is the lookup of the wage schedule itself: the wage in force, or
    the before-coverage blocker with the first covered day. -/
theorem evalMinimumWage_general_eq_eval (d : Day) :
    evalMinimumWage .general d = RoFiscal.Parameters.Payroll.minimumGrossWage.eval d := by
  by_cases hd : d < RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first
  · have hgen : generalMinimumWageBani d = none := by
      unfold generalMinimumWageBani scheduledBani Schedule.on; simp [hd]
    rw [Core.eval_before_coverage _ _ hd]
    simp [evalMinimumWage, sectorMinimumWageBani, hgen, beforeWageCoverage, RoFiscal.Articles.Art135_150_Cas.beforeWageCoverage]
  · have hfirst := Int.not_lt.mp hd
    have hgen : generalMinimumWageBani d =
        some (RoFiscal.Parameters.Payroll.minimumGrossWage.stepOn d).value := by
      unfold generalMinimumWageBani scheduledBani
      rw [Core.on_covered _ _ hfirst rfl]
    rw [Core.eval_covered _ _ hfirst (fun stop hstop => nomatch hstop)]
    simp [evalMinimumWage, sectorMinimumWageBani, hgen]

/-- Universal `Art. 66` half-down vs half-up tie exactness on payroll PIT & youth deduction (`607.50 -> 607`,
    `648.75 -> 649`, `162.50 -> 162` vs `162.501 -> 163`). -/
theorem art66_payroll_rounding_exactness :
    roundArt66HalfDownRat (((405000 * 15 : Nat) : Rat) / 100) = 60700 ∧
    roundHalfUpRat (((405000 * 15 : Nat) : Rat) / 100) = 60800 ∧
    roundArt66HalfDownRat (((432500 * 15 : Nat) : Rat) / 100) = 64900 ∧
    roundArt66HalfDownRat (pitSalaryRate.exactBani 162500) = 16200 ∧
    roundHalfUpRat (pitSalaryRate.exactBani 162500) = 16300 ∧
    roundArt66HalfDownRat (pitSalaryRate.exactBani 162501) = 16300 := by
  decide +kernel

/-!
## 10. Official 2025–2026 Worked Examples & Regression Proofs for ALL 17 Adjudicated Divergences
-/

private def holdsOnValue {α : Type} (v : Verdict α) (p : α → Bool) : Bool :=
  match v with
  | .value r => p r
  | _ => false

private def stdPersonal (age : Nat := 35) : PersonalDeductionFacts :=
  { residentEligibleArt59 := some true
    permanentMissionAbroad := false
    employeeAgeYears := age }

private def noPartTimeExemptions (age : Nat) : PartTimeFloorFacts :=
  { employeeAgeYears := age
    enrolledStudent := some false
    apprentice := some false
    disabilityOrReducedHoursRight := some false
    publicOldAgePension := some false
    specialOrNonIntegratedPension := some false
    employmentContractCount := some 1
    cumulativeEmploymentContractBaseBani := some 0 }

private def minimumWageBaselineFacts : PayrollFacts := {
  incomeMonthDay := ymd 2025 3 15
  sector := .general
  employment := .fullTimeEmploymentContract
  workingConditions := .normal
  isBaseFunction := true
  contractBaseSalaryBani := 405000
  baseSalaryNotReduced := some true
  workingTime := { totalWorkingDays := 20, activeWorkingDays := 20 }
  receivesMealVouchers := false
  receivesHolidayVouchers := false
  personal := stdPersonal 35
  pitExemption := .none
  exemptFromCasArt141 := false
}

private def minimumWageH2Facts : PayrollFacts := {
  incomeMonthDay := ymd 2026 7 15
  sector := .general
  employment := .fullTimeEmploymentContract
  workingConditions := .normal
  isBaseFunction := true
  contractBaseSalaryBani := 432500
  baseSalaryNotReduced := some true
  workingTime := { totalWorkingDays := 20, activeWorkingDays := 20 }
  receivesMealVouchers := false
  receivesHolidayVouchers := false
  personal := stdPersonal 35
  pitExemption := .none
  exemptFromCasArt141 := false
}

/-- **Official Worked Examples (2025 & H2 2026 National Minimum Wage)**:
    - `4,050 lei` (`300-lei` slice) -> CAS `938` (exact `937.50`), CASS `375`, basic ded `810`, PIT `163`,
      **Net `2,574 lei`**, Employer CAM `84` (exact `84.375`), **Total Employer Cost `4,134 lei`**!
    - `4,325 lei` (`200-lei` slice) -> CAS `1,031` (exact `1,031.25`), CASS `413` (exact `412.50`), basic ded `865`,
      PIT `182`, **Net `2,699 lei`**, Employer CAM `93` (exact `92.8125`), **Total Employer Cost `4,418 lei`**! -/
theorem official_minimum_wage_payslips_2025_and_h2_2026 :
    holdsOnValue (evalMonthlyPayroll minimumWageBaselineFacts) (fun r =>
      r.nonTaxableSliceExactBani == 30000 &&
      r.casEmployeeExactRat == 93750 &&
      r.casEmployeeBani == 93800 &&
      r.cassEmployeeBani == 37500 &&
      r.basicPersonalDeductionBani == 81000 &&
      r.pitTaxableBaseExactBani == 162700 &&
      r.pitDueBani == 16300 &&
      r.employeeNetCashBani == 257400 &&
      r.camEmployerExactRat == 16875 / 2 &&
      r.camEmployerBani == 8400 &&
      r.totalEmployerCostBani == 413400) = true ∧
    holdsOnValue (evalMonthlyPayroll minimumWageH2Facts) (fun r =>
      r.nonTaxableSliceExactBani == 20000 &&
      r.casEmployeeExactRat == 103125 &&
      r.casEmployeeBani == 103100 &&
      r.cassEmployeeExactRat == 41250 &&
      r.cassEmployeeBani == 41300 &&
      r.basicPersonalDeductionBani == 86500 &&
      r.pitTaxableBaseExactBani == 181600 &&
      r.pitDueBani == 18200 &&
      r.employeeNetCashBani == 269900 &&
      r.camEmployerExactRat == 37125 / 4 &&
      r.camEmployerBani == 9300 &&
      r.totalEmployerCostBani == 441800) = true := by
  decide +kernel

/-- **Regression DIV-01, DIV-02, DIV-03, DIV-04 (`Art. 146(5^6)-(5^9)` & `Art. 168(6^1)` Part-Time Floor)**:
    - `DIV-01`: Student age `25` exempt (`< 26`), age `26` NOT exempt; apprentice age `17` exempt (`< 18`), age `18` NOT exempt.
    - `DIV-02`: 2 CIMs cumulating `3,750 lei` in Jun 2026 (and `4,125 lei` in Jul 2026) ARE exempt (`reducedFloor`!);
      `3,749.99 lei` is NOT exempt. In Jun 2027 the reference is still `4,125 lei`, in Jul 2027 it is `4,225 lei`,
      so `4,125 lei` is NOT exempt, and in Jan 2028 it is the full minimum wage of `4,325 lei`, so `4,225 lei` is
      NOT exempt and `4,325 lei` is.
    - `DIV-03`: Low-pay `partTimePublicService` (`1,500 lei`) incurs `0` employer floor top-up (CIM-only rule!),
      while `partTimeEmploymentContract` (`1,500 lei`) incurs employer top-up (`563` CAS + `225` CASS).
    - `DIV-04`: Missing `partTimeFloorStatus = none` blocks with `factKeyPartTimeFloorStatus`; unevidenced student
      blocks with `factKeyPartTimeFloorEvidence`; apprentice `< 18` needs NO external document! -/
theorem div01_to_div04_part_time_floor :
    -- DIV-01: strict < 26 and < 18
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { employeeAgeYears := 25, enrolledStudent := some true, evidencedStudent := some true } = .value true ∧
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { (noPartTimeExemptions 26) with enrolledStudent := some true, evidencedStudent := some true } = .value false ∧
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { employeeAgeYears := 17, apprentice := some true } = .value true ∧
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { (noPartTimeExemptions 18) with apprentice := some true } = .value false ∧
    -- DIV-02: multiple CIMs threshold = the floor of the month (3,750 / 4,125 / 4,225 / 4,325)
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { employeeAgeYears := 35, employmentContractCount := some 2, cumulativeEmploymentContractBaseBani := some 375000,
        evidencedMultipleCims := some true } = .value true ∧
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { (noPartTimeExemptions 35) with
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 374999
        evidencedMultipleCims := some true } = .value false ∧
    evalPartTimeFloorExempt (ymd 2026 7 15)
      { employeeAgeYears := 35
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 412500
        evidencedMultipleCims := some true } = .value true ∧
    evalPartTimeFloorExempt (ymd 2027 6 15)
      { (noPartTimeExemptions 35) with
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 412500
        evidencedMultipleCims := some true } = .value true ∧
    evalPartTimeFloorExempt (ymd 2027 7 15)
      { (noPartTimeExemptions 35) with
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 412500
        evidencedMultipleCims := some true } = .value false ∧
    evalPartTimeFloorExempt (ymd 2027 7 15)
      { (noPartTimeExemptions 35) with
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 422500
        evidencedMultipleCims := some true } = .value true ∧
    evalPartTimeFloorExempt (ymd 2028 1 15)
      { (noPartTimeExemptions 35) with
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 422500
        evidencedMultipleCims := some true } = .value false ∧
    evalPartTimeFloorExempt (ymd 2028 1 15)
      { (noPartTimeExemptions 35) with
        employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 432500
        evidencedMultipleCims := some true } = .value true ∧
    -- DIV-03: public service vs CIM floor
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with
      incomeMonthDay := ymd 2026 6 15
      employment := .partTimePublicService
      contractBaseSalaryBani := 150000
      baseSalaryNotReduced := none
    }) (fun r => r.employerCasFloorTopUpBani == 0 && r.employerCassFloorTopUpBani == 0) = true ∧
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with
      incomeMonthDay := ymd 2026 6 15
      employment := .partTimeEmploymentContract
      contractBaseSalaryBani := 150000
      baseSalaryNotReduced := none
      partTimeFloorStatus := some (noPartTimeExemptions 35)
    }) (fun r => r.employerCasFloorTopUpBani == 56300 && r.employerCassFloorTopUpBani == 22500) = true ∧
    -- DIV-04: unknown status blocks & unevidenced student blocks
    evalMonthlyPayroll { minimumWageBaselineFacts with
      incomeMonthDay := ymd 2026 6 15
      employment := .partTimeEmploymentContract
      contractBaseSalaryBani := 150000
      baseSalaryNotReduced := none
      partTimeFloorStatus := none
    } = .blocked (.missing [factKeyPartTimeFloorStatus]) ∧
    evalPartTimeFloorExempt (ymd 2026 6 15)
      { employeeAgeYears := 25, enrolledStudent := some true, evidencedStudent := none } =
      .blocked (.missing [factKeyPartTimeFloorEvidence]) := by
  decide +kernel

/-- **Regression DIV-05 & DIV-06 (`300/200/100` Slice & `Legea 165/2018 Art. 14` Meal Vouchers)**:
    - `DIV-05`: Unknown `baseSalaryNotReduced = none` blocks when slice qualifies; partial-month slice is clamped
      to actual earned gross (`100 lei < 150 lei -> 100 lei`); cultural vouchers ARE counted in `4,300` slice cap
      (while meal vouchers, holiday vouchers, and `indemnizația de hrană` are excluded); full-time public service
      receives the `200 lei` slice in H2 2026!
    - `DIV-06`: Unlawful `50.00 RON` meal voucher in Feb 2026 (`> 45.00 RON` cap) is blocked in `evalMonthlyPayroll`,
      while `evalMealVoucherExcessAudit` cleanly splits `45.00 withinCap + 5.00 excess` with `exceedsStatutoryCap = true`! -/
theorem div05_and_div06_slice_and_meal_vouchers :
    -- DIV-05a: unknown anti-abuse blocks when otherwise eligible
    evalMonthlyPayroll { minimumWageBaselineFacts with baseSalaryNotReduced := none } =
      .blocked (.missing [factKeyBaseSalaryNotReduced]) ∧
    -- DIV-05b: partial-month slice clamped to earned gross (100 lei)
    evalNonTaxableSlice {
      incomeMonthDay := ymd 2026 6 15
      sector := .general
      employment := .fullTimeEmploymentContract
      isBaseFunction := true
      contractBaseSalaryBani := 405000
      baseSalaryNotReduced := some true
      sliceTestGrossRat := 10000
      workingTime := { totalWorkingDays := 20, activeWorkingDays := 10, fractionAtMinimumWage := some (1 / 2) }
    } = .value 10000 ∧
    -- DIV-05c: cultural vouchers push 4,050 + 251 = 4,301 > 4,300 (loses slice!), whereas meal/holiday/food do NOT
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with
      cashBonusesAndWageSupplementsBani := 25000
      publicFoodAllowanceBani := 20000
      mealVouchersBani := [4004, 4004]
      holidayVouchersWithinCapBani := 10000
    }) (fun r => r.nonTaxableSliceExactBani == 30000) = true ∧
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with
      cashBonusesAndWageSupplementsBani := 25000
      culturalAndNurseryVouchersBani := 100
    }) (fun r => r.nonTaxableSliceExactBani == 0) = true ∧
    -- DIV-05d: full-time public service gets 200 lei slice in H2 2026 (OUG 89/2025 Art. III(3))
    holdsOnValue (evalMonthlyPayroll { minimumWageH2Facts with employment := .fullTimePublicService })
      (fun r => r.nonTaxableSliceExactBani == 20000) = true ∧
    -- DIV-06: unlawful meal voucher > 45.00 blocked in canonical payroll; audit helper splits with flag
    evalMonthlyPayroll { minimumWageBaselineFacts with incomeMonthDay := ymd 2026 2 15, mealVouchersBani := [5000] } =
      .blocked (.outOfScope scopeIdUnlawfulMealVoucherNominal) ∧
    evalMealVoucherExcessAudit (ymd 2026 2 15) 1 5000 =
      .value { totalNominalBani := 5000, withinCapBani := 4500, excessOverCapBani := 500,
               exceedsStatutoryCap := true } := by
  decide +kernel

/-- **Regression DIV-07 & DIV-08 (`Art. 66` Personal Deduction Rounding & `Art. 77(4)` Fractional-Leu Gap)**:
    - `DIV-07`: At `MW = 4,050`, Row 40 with 4 dependants has exact `1,012.50 lei` AND `Art. 66` rounded `1,012 lei`;
      youth `< 26` has exact `607.50 lei` AND `Art. 66` rounded `607 lei`.
    - `DIV-08`: `4,050.01 RON` (`405,001` bani) blocks with `.disputed scopeIdArt77FractionalGrossGap`,
      while `4,050.00` -> `some 0` and `4,051.00` -> `some 1`! -/
theorem div07_and_div08_art77_rounding_and_gap :
    holdsOnValue (evalPersonalDeduction 405000 true 605000 400000
      { residentEligibleArt59 := some true, permanentMissionAbroad := false,
        employeeAgeYears := 24, verifiedExtraDependantsCount := 4 })
      (fun r =>
        r.basicExactRat == 101250 &&
        r.basicArt66Bani == 101200 &&
        r.youthExactRat == 60750 &&
        r.supplementaryArt66Bani == 60700 &&
        r.totalAppliedBani == 161900) = true ∧
    RoFiscal.Articles.Art77.art77DeductionBracket 405000 405001 = .blocked (.disputed RoFiscal.Articles.Art77.scopeIdArt77FractionalGrossGap) ∧
    RoFiscal.Articles.Art77.art77DeductionBracket 405000 405000 = .value (some 0) ∧
    RoFiscal.Articles.Art77.art77DeductionBracket 405000 405100 = .value (some 1) := by
  decide +kernel

/-- **Regression DIV-09, DIV-10, DIV-11 (`Art. 78(2) lit. a)` Union 1% Cap, `OUG 8/2026` Securities & Annual EUR Ledgers)**:
    - `DIV-09`: `150 lei` union dues on `10,000 lei` gross capped at `1% = 100 lei` (`Legea 367/2022 Art. 25`).
    - `DIV-10`: Securities paid in Feb 2026 and settled in Mar 2026 yield `0` (`OUG 8/2026 Art. 10(11)`);
      paid & settled in Mar 2026 with `2,100 lei` debit & `200 lei` fees yield `1,900 lei`; missing `Art. 96^1`
      intermediary blocks!
    - `DIV-11`: Missing `priorUsedEurCents = none` blocks with `factKeyAnnualEurPriorLedger`; missing
      `qualifyingDocumentation = none` blocks with `factKeyAnnualEurDocumentation`; missing `bnrEurRon4` blocks
      with `.bnrFixingCloseFiscalYear`! -/
theorem div09_to_div11_art78_and_oug8 :
    let docClaim (paid : Nat) (priorCents : Nat := 0) : AnnualEurClaim :=
      { paidBani := paid, priorUsedEurCents := some priorCents, qualifyingDocumentation := some true }
    let secPaidFeb : SecuritiesAcquisition := {
      debitClaim := docClaim 210000
      transactionFeesBani := 20000
      paymentDay := ymd 2026 2 27
      settledInIncomeMonth := true
      intermediaryArt96_1 := some true
      statementComplete := some true
    }
    let secPaidMar : SecuritiesAcquisition := { secPaidFeb with paymentDay := ymd 2026 3 5 }
    -- DIV-09: 1% union dues cap
    evalEmployeeArt78 (ymd 2026 6 15) true 1000000 none { unionDuesPaidBani := 15000 } = .value 10000 ∧
    -- DIV-10: OUG 8/2026 payment-date transition, fee subtraction, and missing intermediary blocker
    evalSecuritiesDeduction (ymd 2026 3 15) (some 50000) secPaidFeb = .value 0 ∧
    evalSecuritiesDeduction (ymd 2026 3 15) (some 50000) secPaidMar = .value 190000 ∧
    evalSecuritiesDeduction (ymd 2026 3 15) (some 50000) { secPaidMar with intermediaryArt96_1 := none } =
      .blocked (.missing [factKeySecuritiesIntermediary]) ∧
    -- DIV-11: zero silent defaults on annual EUR ledger / documentation / FX
    evalAnnualEurAllowance 400 (some 50000)
      { paidBani := 50000, priorUsedEurCents := none, qualifyingDocumentation := some true } =
      .blocked (.missing [factKeyAnnualEurPriorLedger]) ∧
    evalAnnualEurAllowance 400 (some 50000)
      { paidBani := 50000, priorUsedEurCents := some 0, qualifyingDocumentation := none } =
      .blocked (.missing [factKeyAnnualEurDocumentation]) ∧
    evalAnnualEurAllowance 400 none (docClaim 50000) =
      .blocked (.missing [.bnrFixingCloseFiscalYear]) := by
  decide +kernel

/-- **Regression DIV-12, DIV-13, DIV-14, DIV-15 (`Art. 76(4^1)-(4^2)` 33% Benefits & `Art. 76(4)(a)` Gifts)**:
    - `DIV-12`: Employer food `[90 lei, 0 lei]` on 2 days in Jul 2026 (`cap = 45 lei/day`) yields `45 lei` exempt + `45 lei` taxable.
    - `DIV-13`: Early education for 2 children (`2,000 lei` + `1,000 lei`) caps per child (`1,500 + 1,000 = 2,500 lei` exempt,
      `500 lei` taxable); missing single-parent declaration blocks!
    - `DIV-14`: Explicit `receivesHolidayVouchers = true` zeroes tourism (`lit. d)`) even with `0` holiday vouchers this month;
      employer order (`Art. 76(4^2)`) governs per-category allocation; `housingConditionsMet = none` blocks;
      repealed telework (`lit. g)`) yields `0` exempt!
    - `DIV-15`: March 8 gift to male employee = `0` exempt; June 1 to 18yo child = `0` exempt; missing employer terms blocks! -/
theorem div12_to_div15_fringe33_and_gifts :
    -- DIV-12: per-day employer food cap
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 7 15) 500000 false false none
      [.meals [9000, 0] 0]) (fun r => r.totalExemptExactBani == 4500 && r.totalTaxableExactBani == 4500) = true ∧
    -- DIV-13: per-child early education cap & missing declaration blocker
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 7 15) 1500000 false false none
      [.earlyEducation [⟨1, 200000, 150000, some true⟩, ⟨2, 100000, 150000, some true⟩]])
      (fun r => r.totalExemptExactBani == 250000 && r.totalTaxableExactBani == 50000) = true ∧
    evalFringeBenefits33Cap (ymd 2026 7 15) 1500000 false false none
      [.earlyEducation [⟨1, 100000, 150000, none⟩]] =
      .blocked (.missing [factKeyEarlyEducationDeclaration]) ∧
    -- DIV-14: voucher incompatibility, employer ordering, housing blocker, repealed telework
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 7 15) 1000000 false true none
      [.tourism 30000 0 (some 862000)]) (fun r => r.totalExemptExactBani == 0 && r.totalTaxableExactBani == 30000) = true ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 7 15) 100000 false false none
      [.preferentialInterest 30000, .mobility 10000 1 (some 2000)])
      (fun r => r.allocated.map (·.exemptWithin33CapExactBani) == [30000, 3000]) = true ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 7 15) 100000 false false none
      [.mobility 10000 1 (some 2000), .preferentialInterest 30000])
      (fun r => r.allocated.map (·.exemptWithin33CapExactBani) == [5000, 28000]) = true ∧
    evalFringeBenefits33Cap (ymd 2026 7 15) 1000000 false false none [.lodging 50000 none] =
      .blocked (.missing [factKeyHousingConditions]) ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 7 15) 1000000 false false none [.telework 40000])
      (fun r => r.totalExemptExactBani == 0 && r.totalTaxableExactBani == 40000) = true ∧
    -- DIV-15: occasional gift gender, minor age, and missing terms blocker
    evalSingleGift (some false) ⟨.march8, .employee, 30000, some true, 0⟩ = .value (0, 30000) ∧
    evalSingleGift (some true) ⟨.march8, .employee, 30000, some true, 0⟩ = .value (30000, 0) ∧
    evalSingleGift (some true) ⟨.june1, .child 1 18, 30000, some true, 0⟩ = .value (0, 30000) ∧
    evalSingleGift (some true) ⟨.christmas, .employee, 30000, none, 0⟩ =
      .blocked (.missing [.inputFact "g_eligible_employer_terms" []]) := by
  decide +kernel

/-- **Regression DIV-16 & DIV-17 (`Title V` Dual Exact+D112 Output, `7,008 lei` Boundary, `Art. 59` Residency,
    Dependant `allocatedHere`, Below-MW Guard, & `Arts. 80–82` Filing)**:
    - `DIV-16`: On `7,008 lei`, Gold outputs exact CASS `700.80` alongside D112 half-up `701` (yielding `455` PIT),
      accepts valid floor override `(1752, 700)` (yielding `456` PIT), and rejects incompatible posted social `(1750, 701)`!
    - `DIV-17`: Missing `residentEligibleArt59 = none` blocks at `funcția de bază`; non-minor relative with
      `allocatedHere = false` is excluded; full-time CIM below `sectorMinimumWageBani` blocks with
      `scopeIdContractBelowMinimumWage`! -/
theorem div16_and_div17_rounding_residency_and_filing :
    let inp7008 : PayrollFacts := { minimumWageBaselineFacts with
      incomeMonthDay := ymd 2026 6 15
      contractBaseSalaryBani := 700800
      baseSalaryNotReduced := none -- short-circuits because 7,008 != 4,050!
    }
    -- DIV-16: both exact Rat & D112 half-up exposed; valid floor override accepted; bogus override rejected
    holdsOnValue (evalMonthlyPayroll inp7008) (fun r =>
      r.cassEmployeeExactRat == 70080 &&
      r.cassEmployeeBani == 70100 &&
      r.pitDueBani == 45500) = true ∧
    holdsOnValue (evalMonthlyPayroll { inp7008 with postedEmployeeSocialLei := some (1752, 700) })
      (fun r => r.cassEmployeeBani == 70000 && r.pitDueBani == 45600) = true ∧
    evalMonthlyPayroll { inp7008 with postedEmployeeSocialLei := some (1750, 701) } =
      .blocked (.outOfScope scopeIdInvalidPostedSocial) ∧
    -- DIV-17: missing Art. 59 residency blocks; non-minor allocatedHere=false excluded; full-time below MW blocked
    evalPersonalDeduction 405000 true 405000 300000
      { residentEligibleArt59 := none, permanentMissionAbroad := false, employeeAgeYears := 35 } =
      .blocked (.missing [factKeyResidentArt59]) ∧
    isEligibleDependant 405000 ⟨1, false, true, true, false, 0, 0, 0⟩ = false ∧
    isEligibleDependant 405000 ⟨1, true, true, true, false, 500000, 0, 0⟩ = true ∧
    evalMonthlyPayroll { minimumWageBaselineFacts with contractBaseSalaryBani := 350000 } =
      .blocked (.outOfScope scopeIdContractBelowMinimumWage) ∧
    -- Arts. 80-82 unified filing cadence & cross-border liability
    evalFilingCadence (.profitTaxCompany 100000 2) = .quarterly ∧
    evalFilingCadence (.profitTaxCompany 100000 3) = .monthly ∧
    evalSalaryFiling 2025 12 (.domestic .monthly) = .value ⟨.payer, 2026, 1, 25, false⟩ ∧
    evalSalaryFiling 2026 6 (.foreignThirdPartyBenefit false) = .value ⟨.individual, 2026, 7, 25, false⟩ ∧
    evalSalaryFiling 2026 6 (.treatyStayExtended 2026 7) = .value ⟨.individual, 2026, 8, 25, true⟩ := by
  decide +kernel

/-- **Wave 3 Audit Closure Regression (`B1`, `BUG-1`, `BUG-2` from `audit_lane_a_opus.md`)**:
    - `B1` (`femaleEmployee : Option Bool := none` & `PartTimeFloorFacts` unknown status):
      - 8 March 200 lei gift with `femaleEmployee = none` blocks with `factKeyFemaleEmployee`;
      - with `femaleEmployee = some true` -> exempt gift, net `2,574 lei`;
      - with `femaleEmployee = some false` -> taxable gift, CAS `988`, CASS `395`, PIT `184`, net `2,483 lei`;
      - omitting `femaleEmployee` (`none`) when NO 8 March gift is present does NOT block;
      - `PartTimeFloorFacts` with only `employeeAgeYears := 20` on a 2,000 lei part-time CIM blocks with
        `factKeyPartTimeFloorStatus` (never silently assumes non-student!), whereas explicitly ruling out all
        `Art. 146(5^7)` grounds computes the `438` CAS + `175` CASS employer floor top-up!
    - `BUG-1` (zero unsourced hardcoded caps on `.tourism` & `.mobility`):
      - `.tourism` with `annualAvgGrossSalaryBani = none` blocks with `factKeyAnnualAvgGrossSalary`;
      - `.mobility` with `publicPerDiemBani = none` blocks with `factKeyPublicPerDiem`;
      - `.tourism` with `receivesHolidayVouchers = true` still short-circuits to `0` exempt even when `none`!
    - `BUG-2` (`OUG 8/2026 Art. 10(8),(10)` payment-date gate `≥ 2026-03-01` for occupational pensions & PEPP):
      - March 2026 employer `.occupationalPension` (`500 lei`), employee `occupationalPension` (`500 lei`), and
        employee `pepp` (`500 lei`) ALL:
        (a) block with `factKeyOug8PaymentDay` when `paymentDay = none`;
        (b) yield `0` when paid `2026-02-20` (or `2026-02-28`, `< 2026-03-01`);
        (c) are admitted (`500 lei`) when paid `2026-03-01` or `2026-03-05` (`≥ 2026-03-01`)! -/
theorem check_B1_BUG1_BUG2_closed :
    let march8Gift : OccasionalGift :=
      { occasion := .march8, recipient := .employee, amountBani := 20000,
        eligibleEmployerTerms := some true, previouslyExemptBani := 0 }
    let xmasGift : OccasionalGift :=
      { occasion := .christmas, recipient := .employee, amountBani := 20000,
        eligibleEmployerTerms := some true, previouslyExemptBani := 0 }
    let occClaim (payDay : Option Day) : Oug8PensionClaim :=
      { paidBani := 50000, priorUsedEurCents := some 0,
        qualifyingDocumentation := some true, paymentDay := payDay }
    -- B1a: 8 March gift with femaleEmployee = none blocks; some true -> 2,574 net; some false -> 2,483 net
    evalMonthlyPayroll { minimumWageBaselineFacts with femaleEmployee := none, occasionalGifts := [march8Gift] } =
      .blocked (.missing [factKeyFemaleEmployee]) ∧
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with femaleEmployee := some true, occasionalGifts := [march8Gift] })
      (fun r => r.giftsExemptBani == 20000 && r.giftsTaxableBani == 0 && r.employeeNetCashBani == 257400) = true ∧
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with femaleEmployee := some false, occasionalGifts := [march8Gift] })
      (fun r =>
        r.giftsExemptBani == 0 && r.giftsTaxableBani == 20000 &&
        r.casEmployeeBani == 98800 && r.cassEmployeeBani == 39500 &&
        r.pitDueBani == 18400 && r.employeeNetCashBani == 248300) = true ∧
    -- B1b: femaleEmployee = none does NOT block when no 8 March employee gift is present (including Christmas gift)
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with femaleEmployee := none, occasionalGifts := [xmasGift] })
      (fun r => r.giftsExemptBani == 20000 && r.employeeNetCashBani == 257400) = true ∧
    -- B1c: PartTimeFloorFacts with only employeeAgeYears := 20 blocks on Art. 146(5^7) status; explicit ruling-out computes top-up
    evalMonthlyPayroll { minimumWageBaselineFacts with
      employment := .partTimeEmploymentContract
      contractBaseSalaryBani := 200000
      baseSalaryNotReduced := none
      partTimeFloorStatus := some { employeeAgeYears := 20 }
      personal := stdPersonal 20
    } = .blocked (.missing [factKeyPartTimeFloorStatus]) ∧
    holdsOnValue (evalMonthlyPayroll { minimumWageBaselineFacts with
      employment := .partTimeEmploymentContract
      contractBaseSalaryBani := 200000
      baseSalaryNotReduced := none
      partTimeFloorStatus := some (noPartTimeExemptions 20)
      personal := stdPersonal 20
    }) (fun r => r.employerCasFloorTopUpBani == 43800 && r.employerCassFloorTopUpBani == 17500) = true ∧
    -- BUG-1: .tourism and .mobility with none statutory caps block cleanly (never silently apply 862000 or 2300)
    evalFringeBenefits33Cap (ymd 2026 8 15) 1000000 false false none [.tourism 900000 0 none] =
      .blocked (.missing [factKeyAnnualAvgGrossSalary]) ∧
    evalFringeBenefits33Cap (ymd 2026 8 15) 1000000 false false none [.mobility 100000 10 none] =
      .blocked (.missing [factKeyPublicPerDiem]) ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 8 15) 1000000 false true none [.tourism 900000 0 none])
      (fun r => r.totalExemptExactBani == 0 && r.totalTaxableExactBani == 900000) = true ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 8 15) 1000000 false false none [.mobility 100000 10 (some 2300)])
      (fun r => r.totalExemptExactBani == 57500 && r.totalTaxableExactBani == 42500) = true ∧
    -- BUG-2a: Employer .occupationalPension (Art. 76(4^1) lit. e^1)) payment-date gate (OUG 8/2026 Art. 10(10))
    evalFringeBenefits33Cap (ymd 2026 3 15) 1000000 false false (some 50000) [.occupationalPension (occClaim none)] =
      .blocked (.missing [factKeyOug8PaymentDay]) ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 3 15) 1000000 false false (some 50000)
      [.occupationalPension (occClaim (some (ymd 2026 2 20)))])
      (fun r => r.totalExemptExactBani == 0 && r.totalTaxableExactBani == 50000) = true ∧
    holdsOnValue (evalFringeBenefits33Cap (ymd 2026 3 15) 1000000 false false (some 50000)
      [.occupationalPension (occClaim (some (ymd 2026 3 5)))])
      (fun r => r.totalExemptExactBani == 50000 && r.totalTaxableExactBani == 0) = true ∧
    -- BUG-2b: Employee occupational pension (Art. 78(2)(a)(iii^1)) payment-date gate
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000) { occupationalPension := occClaim none } =
      .blocked (.missing [factKeyOug8PaymentDay]) ∧
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000)
      { occupationalPension := occClaim (some (ymd 2026 2 20)) } = .value 0 ∧
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000)
      { occupationalPension := occClaim (some (ymd 2026 2 28)) } = .value 0 ∧
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000)
      { occupationalPension := occClaim (some (ymd 2026 3 1)) } = .value 50000 ∧
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000)
      { occupationalPension := occClaim (some (ymd 2026 3 5)) } = .value 50000 ∧
    -- BUG-2c: Employee PEPP (Art. 78(2)(a)(iii^2)) payment-date gate
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000) { pepp := occClaim none } =
      .blocked (.missing [factKeyOug8PaymentDay]) ∧
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000)
      { pepp := occClaim (some (ymd 2026 2 20)) } = .value 0 ∧
    evalEmployeeArt78 (ymd 2026 3 15) true 1000000 (some 50000)
      { pepp := occClaim (some (ymd 2026 3 5)) } = .value 50000 := by
  decide +kernel

/-- **Tier 0/1 Astra 6.3 Audit Closure Regressions (`B4`, `G13`, `G14`, `M3`)**:
    - `B4` (`Arts. 76(1), 139(1), 146(5^6), 157(1)`, `OUG 89/2025 Art. III(1),(4)-(5)`):
      - `10/20` active days on `4,325 lei` contract -> `2,162.50` earned, `100` prorated slice,
        **`2,062.50` CAS base** (`206,250` bani), exact CAS `515.625 lei`, zero floor top-up!
      - `0/20` active days on `4,325 lei` contract -> `0` earned, `0` slice, **`0` CAS base**, `0` employer cost!
    - `G13` (`Legea 165/2018 Arts. 12(1)-(3), 14`):
      - `20` meal vouchers (`45 lei`) on `20` working days -> `900 lei` (`90,000` bani);
      - `21` meal vouchers (`45 lei`) on `20` working days -> `.blocked (.conflict clauseMealVoucherExceedsDaysWorked ...)`.
    - `G14` (`Art. 76(4)(a)`):
      - `300 lei` exempt Christmas gift in Dec 2026 raises `employeeTotalNetValueBani` from `2,699` to **`2,999 lei`**
        (`299,900` bani), matching `totalEmployerCostBani = 4,718 lei` (`471,800` bani)!
    - `M3` (`Art. 78(2)(a)(vi)`, `OUG 8/2026 Art. 10(11)`):
      - Payment dated `2026-12-01` with `settledInIncomeMonth = true` in March 2026 (`2026-03-01`)
        rejects with `.blocked (.conflict clauseSecuritiesPaymentAfterIncomeMonth ...)`. -/
theorem check_B4_G13_G14_M3_closed :
    let pay : PayrollFacts := {
      incomeMonthDay := ymd 2026 11 1, sector := .general, employment := .fullTimeEmploymentContract
      workingConditions := .normal, isBaseFunction := true, contractBaseSalaryBani := 432500
      baseSalaryNotReduced := some true, workingTime := ⟨20, 20, none⟩
      receivesMealVouchers := false, receivesHolidayVouchers := false
      personal := { residentEligibleArt59 := some true, permanentMissionAbroad := false, employeeAgeYears := 35 }
      pitExemption := .none, exemptFromCasArt141 := false
    }
    -- B4: 10/20 days -> 100 slice & 2,062.50 CAS base; 0/20 days -> 0 slice & 0 CAS base
    holdsOnValue (evalMonthlyPayroll { pay with workingTime := ⟨20, 10, none⟩ }) (fun r =>
      r.nonTaxableSliceExactBani == 10000 &&
      r.casBaseExactBani == 206250 &&
      r.casEmployeeExactRat == 103125 / 2 &&
      r.employerCasFloorTopUpBani == 0 &&
      r.employerCassFloorTopUpBani == 0) = true ∧
    holdsOnValue (evalMonthlyPayroll { pay with workingTime := ⟨20, 0, none⟩ }) (fun r =>
      r.nonTaxableSliceExactBani == 0 &&
      r.casBaseExactBani == 0 &&
      r.casEmployeeExactRat == 0 &&
      r.totalEmployerCostBani == 0) = true ∧
    -- G13: 20 vouchers on 20 days ok (900 lei); 21 vouchers on 20 days conflicts
    holdsOnValue (evalMonthlyPayroll { pay with receivesMealVouchers := true, mealVouchersBani := List.replicate 20 4500 })
      (fun r => r.mealVouchersTotalBani == 90000) = true ∧
    evalMonthlyPayroll { pay with receivesMealVouchers := true, mealVouchersBani := List.replicate 21 4500 } =
      .blocked (.conflict clauseMealVoucherExceedsDaysWorked clauseMealVoucherExceedsDaysWorked) ∧
    -- G14: 300 lei exempt Christmas gift raises employeeTotalNetValueBani to 2,999 lei (matching 4,718 employer cost)
    holdsOnValue (evalMonthlyPayroll { pay with
      incomeMonthDay := ymd 2026 12 1, workingTime := ⟨21, 21, none⟩
      occasionalGifts := [⟨.christmas, .employee, 30000, some true, 0⟩] })
      (fun r =>
        r.giftsExemptBani == 30000 &&
        r.employeeNetCashBani == 269900 &&
        r.employeeTotalNetValueBani == 299900 &&
        r.totalEmployerCostBani == 471800) = true ∧
    -- M3: Dec 1 payment with March settlement flag conflicts chronologically
    evalSecuritiesDeduction (ymd 2026 3 1) (some 50000)
      ⟨⟨100000, some 0, some true⟩, 0, ymd 2026 12 1, true, some true, some true⟩ =
      .blocked (.conflict clauseSecuritiesPaymentAfterIncomeMonth clauseSecuritiesPaymentAfterIncomeMonth) := by
  decide +kernel

/-!
## 11. Payslips from January 2027 (`OUG 54/2026 Art. 60` exempt amount, `Legea 202/2026` accounts)
-/

private theorem fringe_day_covered {d : Day} (hd : dayCoverageStart ≤ d) :
    ¬ d < RoFiscal.Parameters.Payroll.minimumGrossWage.earliest.first :=
  Int.not_lt.mpr hd

private theorem day2025Jan1_le_of_2027 {d : Day} (hd : dayCeiStart ≤ d) : dayCoverageStart ≤ d :=
  Int.le_trans (by decide +kernel) hd

/-- `Legea 202/2026 Art. 18, 19 pct. 4, 7` and `Art. 20`: CEI-D accounts start on `2027-01-01`. An employer
    contribution (`Art. 76(4^1) lit. k)`) or an employee contribution (`Art. 78(2) lit. a) pct. (vii)`) stated
    for an earlier month is not computed (an employer contribution of a day before the first stored minimum
    wage is before coverage). From that day the whole employer contribution is admissible within the `33%`
    ceiling and the whole employee contribution is deducted, in the month of its payment. -/
theorem cei_contributions_apply_from_start (d : Day) (lowestMW paid : Nat) (mv hv : Bool)
    (bnr : Option Nat) (hpaid : paid ≠ 0) :
    (d < dayCeiStart →
      (dayCoverageStart ≤ d →
        evalFringeItem d lowestMW mv hv bnr (.ceiDeductibleAccount paid (some d) (some true) (some true)) =
          .blocked (.outOfScope scopeIdCeiBeforeStart)) ∧
      evalArt78CeiDeduction d ⟨paid, some d, some true, some true, some 0⟩ =
        .blocked (.outOfScope scopeIdCeiBeforeStart)) ∧
    (dayCeiStart ≤ d →
      evalFringeItem d lowestMW mv hv bnr (.ceiDeductibleAccount paid (some d) (some true) (some true)) =
        .value (paid, (paid : Rat)) ∧
      evalArt78CeiDeduction d ⟨paid, some d, some true, some true, some 0⟩ = .value (paid : Rat)) := by
  have hne : (paid == 0) = false := by simpa using hpaid
  refine ⟨fun hbefore => ⟨fun hcov => ?_, ?_⟩, fun hfrom => ?_⟩
  · simp [evalFringeItem, evalFringeItemWith, hne, hbefore, fringe_day_covered hcov]
  · simp [evalArt78CeiDeduction, evalArt78CeiDeductionWith, hne, hbefore]
  · have hnot : ¬ d < dayCeiStart := Int.not_lt.mpr hfrom
    simp [evalFringeItem, evalFringeItemWith, evalArt78CeiDeduction, evalArt78CeiDeductionWith,
      CeiContributionClaim.isRefused, evalCeiPaidInIncomeMonth,
      evalCeiContributionMonth, Core.Verdict.bind, hne, hnot, fringe_day_covered (day2025Jan1_le_of_2027 hfrom)]

/-- A CEI-D claim that the law refuses is answered from the fact that refuses it, whatever the payment
    day, stated or not. An employee contribution with no supporting document, or of a holder who may no
    longer contribute, deducts nothing (`Art. 78(2) lit. a) pct. (vii)`, `Legea 202/2026 Art. 5(2)`).
    An employer contribution that fails `Art. 76(4^1) lit. k)` is taxed in full: `Art. 76(13^1)` sets the
    month of payment only for contributions "în condițiile alin. (4^1) lit. k)". Away from the base
    function the employer contribution fails those conditions whatever the item states. -/
theorem cei_refused_claim_needs_no_further_fact (d : Day) (lowestMW paid : Nat) (mv hv : Bool)
    (bnr : Option Nat) (payDay : Option Day) (hpaid : paid ≠ 0) (hfrom : dayCeiStart ≤ d) :
    (∀ c : CeiContributionClaim, c.paidBani = paid → c.isRefused = true →
      evalArt78CeiDeduction d c = .value 0) ∧
    (∀ conditionsMet mayContribute : Option Bool, conditionsMet = some false ∨ mayContribute = some false →
      evalFringeItem d lowestMW mv hv bnr (.ceiDeductibleAccount paid payDay conditionsMet mayContribute) =
        .value (paid, 0)) ∧
    (∀ conditionsMet mayContribute : Option Bool,
      evalFringeItem d lowestMW mv hv bnr
        ((FringeBenefitItem.ceiDeductibleAccount paid payDay conditionsMet mayContribute).atPlaceOfWork false) =
        .value (paid, 0)) := by
  have hne : (paid == 0) = false := by simpa using hpaid
  have hnot : ¬ d < dayCeiStart := Int.not_lt.mpr hfrom
  have hcov := fringe_day_covered (day2025Jan1_le_of_2027 hfrom)
  refine ⟨fun c hc hrefused => ?_, fun conditionsMet mayContribute hfails => ?_, fun _ _ => ?_⟩
  · simp [evalArt78CeiDeduction, evalArt78CeiDeductionWith, hc, hne, hnot, hrefused]
  · rcases hfails with rfl | rfl <;> simp [evalFringeItem, evalFringeItemWith, hne, hnot, hcov]
  · simp [evalFringeItem, evalFringeItemWith, FringeBenefitItem.atPlaceOfWork, hne, hnot, hcov]

private def fullTimePayslip (incomeMonthDay : Day) (contractBaseSalaryBani : Nat) : PayrollFacts := {
  incomeMonthDay := incomeMonthDay
  sector := .general
  employment := .fullTimeEmploymentContract
  workingConditions := .normal
  isBaseFunction := true
  contractBaseSalaryBani := contractBaseSalaryBani
  baseSalaryNotReduced := some true
  workingTime := { totalWorkingDays := 21, activeWorkingDays := 21 }
  receivesMealVouchers := false
  receivesHolidayVouchers := false
  personal := stdPersonal 30
  pitExemption := .none
  exemptFromCasArt141 := false
}

/-- **The payslip of the `4,325 lei` minimum wage around each start date of `OUG 54/2026 Art. 60`**, always with
    the basic deduction of `865 lei` (`20%` of `4,325`):
    - December 2026 (`OUG 89/2025 Art. III`) and January to June 2027 (`Art. 60(1) lit. a)`): `200 lei` exempt,
      CAS `1,031` (exact `1,031.25`), CASS `413` (exact `412.50`), PIT `182`, **Net `2,699 lei`**.
    - July to December 2027 (`Art. 60(1) lit. b)`): `100 lei` exempt, CAS `1,056` (exact `1,056.25`), CASS `423`
      (exact `422.50`), PIT `188`, **Net `2,658 lei`**.
    - January 2028 (`Art. 60(6)`): no exempt amount, CAS `1,081` (exact `1,081.25`), CASS `433` (exact `432.50`),
      PIT `195`, **Net `2,616 lei`**. -/
theorem minimum_wage_payslip_by_exempt_amount :
    [ymd 2026 12 1, ymd 2027 1 1, ymd 2027 6 1].all (fun month =>
      holdsOnValue (evalMonthlyPayroll (fullTimePayslip month 432500)) (fun r =>
        r.nonTaxableSliceExactBani == 20000 &&
        r.casEmployeeExactRat == 103125 &&
        r.casEmployeeBani == 103100 &&
        r.cassEmployeeExactRat == 41250 &&
        r.cassEmployeeBani == 41300 &&
        r.basicPersonalDeductionBani == 86500 &&
        r.pitTaxableBaseExactBani == 181600 &&
        r.pitDueBani == 18200 &&
        r.employeeNetCashBani == 269900)) = true ∧
    [ymd 2027 7 1, ymd 2027 12 1].all (fun month =>
      holdsOnValue (evalMonthlyPayroll (fullTimePayslip month 432500)) (fun r =>
        r.nonTaxableSliceExactBani == 10000 &&
        r.casEmployeeExactRat == 105625 &&
        r.casEmployeeBani == 105600 &&
        r.cassEmployeeExactRat == 42250 &&
        r.cassEmployeeBani == 42300 &&
        r.basicPersonalDeductionBani == 86500 &&
        r.pitTaxableBaseExactBani == 188100 &&
        r.pitDueBani == 18800 &&
        r.employeeNetCashBani == 265800)) = true ∧
    holdsOnValue (evalMonthlyPayroll (fullTimePayslip (ymd 2028 1 1) 432500)) (fun r =>
      r.nonTaxableSliceExactBani == 0 &&
      r.casEmployeeExactRat == 108125 &&
      r.casEmployeeBani == 108100 &&
      r.cassEmployeeExactRat == 43250 &&
      r.cassEmployeeBani == 43300 &&
      r.basicPersonalDeductionBani == 86500 &&
      r.pitTaxableBaseExactBani == 194600 &&
      r.pitDueBani == 19500 &&
      r.employeeNetCashBani == 261600) = true := by
  decide +kernel

/-- Two part-time contracts of the same employee in February 2027 (`Art. 146(5^7) lit. e)`, `OMF 1855/2022`), seen by one
    employer:
    - both active on 10 of 20 working days with a base of `1,200 lei` each: their `2,400 lei` reach the
      `2,062.50 lei` of those days, so there is no top-up. The days are asked when they are not given, and days
      outside the month are refused;
    - `2,200 lei` each for the whole month, together `4,400 lei`: exempt with the declaration of `Art. 2(1)`. Without
      it (`Art. 2(5), (7)`) the employee still pays CAS `550 lei` and CASS `220 lei`, and the employer adds
      `481.25 lei` and `192.50 lei` to reach the floor of `4,125 lei`. An unknown declaration is asked;
    - without the declaration the days and the sum of the contracts decide nothing, so an open question about a
      disability or a right to reduced hours is the only one asked. -/
theorem multiple_contracts_floor_by_days_and_declaration :
    let contract (grossBani activeDays summedBani : Nat) (contractsDays : Option Nat) (declared : Option Bool) :=
      evalMonthlyPayrollWith true { fullTimePayslip (ymd 2027 2 1) grossBani with
        employment := .partTimeEmploymentContract
        baseSalaryNotReduced := none
        earnedBaseSalaryExactBani := some grossBani
        workingTime := { totalWorkingDays := 20, activeWorkingDays := activeDays }
        partTimeFloorStatus := some { noPartTimeExemptions 30 with
          employmentContractCount := some 2
          cumulativeEmploymentContractBaseBani := some summedBani
          evidencedMultipleCims := declared
          employmentContractsActiveWorkingDays := contractsDays } }
    let topUps (result : Verdict PayrollResult) :=
      result.map fun r => (r.employerCasFloorTopUpExactRat, r.employerCassFloorTopUpExactRat)
    topUps (contract 120000 10 240000 (some 10) (some true)) = .value (0, 0) ∧
    topUps (contract 120000 10 206249 (some 10) (some true)) = .value (21562 + 1 / 2, 8625) ∧
    topUps (contract 120000 10 240000 none (some true)) = .blocked (.missing
      [.inputFact "facts_part_time_floor_status_employment_contracts_active_working_days" []]) ∧
    topUps (contract 120000 10 240000 (some 21) (some true)) = .blocked (.outOfScope scopeIdInvalidWorkingTime) ∧
    topUps (contract 220000 20 440000 none (some true)) = .value (0, 0) ∧
    topUps (contract 220000 20 440000 none (some false)) = .value (48125, 19250) ∧
    (contract 220000 20 440000 none (some false)).map (fun r => (r.casEmployeeBani, r.cassEmployeeBani)) =
      .value (55000, 22000) ∧
    topUps (contract 220000 20 440000 none none) = .blocked (.missing
      [.inputFact "facts_part_time_floor_status_evidenced_multiple_cims" []]) ∧
    evalPartTimeFloorExemptWith true (ymd 2027 2 1) { totalWorkingDays := 20, activeWorkingDays := 10 }
      { noPartTimeExemptions 35 with
        disabilityOrReducedHoursRight := none, employmentContractCount := some 2
        cumulativeEmploymentContractBaseBani := some 240000, evidencedMultipleCims := some false } =
      .blocked (.missing [.inputFact "facts_part_time_floor_status_disability_or_reduced_hours_right" []]) ∧
    evalPartTimeFloorExemptWith true (ymd 2027 2 1) { totalWorkingDays := 20, activeWorkingDays := 10 }
      { noPartTimeExemptions 35 with
        employmentContractCount := none, cumulativeEmploymentContractBaseBani := none
        evidencedMultipleCims := some false } = .value false := by
  decide +kernel

/-- The conditions of `OUG 54/2026 Art. 60` on both sides of each amount:
    - `(1)`: a gross income of `4,600 lei` in June 2027 and of `4,800 lei` in July 2027 keeps the exempt amount,
      and one ban more loses it. Meal vouchers, holiday vouchers and the food allowance stay outside that gross
      income, as `Art. 60(1)` states for each half-year; cultural and nursery vouchers count.
    - `(1)`: the base salary must equal the minimum wage "stabilit prin act normativ", so the construction wage
      of `4,582 lei` keeps the exempt amount and `4,400 lei` does not.
    - `(2)`: a base salary reduced in the period of the act loses it, and an unknown answer is asked for.
    - `(3)`: the same holds for a full-time service relation.
    - `(4)`: half of the working time of the month carries half of the amount, and a wage at the minimum for a
      quarter of the month a quarter of it. A stated fraction above the part worked is refused, so a hire from
      15 February 2027 cannot claim the whole amount. After a hire on 11 March 2027 with 15 of 23 working days
      left, 21 of 31 calendar days are accepted and 24 are refused. -/
theorem minimum_wage_exempt_amount_conditions :
    let slice (month : Day) (grossBani : Rat) : SliceFacts := {
      incomeMonthDay := month, sector := .general, employment := .fullTimeEmploymentContract, isBaseFunction := true
      contractBaseSalaryBani := 432500, baseSalaryNotReduced := some true, sliceTestGrossRat := grossBani
      workingTime := { totalWorkingDays := 20, activeWorkingDays := 20 } }
    evalNonTaxableSlice (slice (ymd 2027 6 30) 460000) = .value 20000 ∧
    evalNonTaxableSlice (slice (ymd 2027 6 30) 460001) = .value 0 ∧
    evalNonTaxableSlice (slice (ymd 2027 7 1) 480000) = .value 10000 ∧
    evalNonTaxableSlice (slice (ymd 2027 7 1) 480001) = .value 0 ∧
    evalNonTaxableSlice (slice (ymd 2027 12 31) 432500) = .value 10000 ∧
    evalNonTaxableSlice (slice (ymd 2028 1 1) 432500) = .value 0 ∧
    [ymd 2027 1 1, ymd 2027 7 1].all (fun month =>
      let amount : Rat := if month < ymd 2027 7 1 then 20000 else 10000
      evalNonTaxableSlice { slice month 458200 with sector := .construction, contractBaseSalaryBani := 458200 } ==
        .value amount &&
      evalNonTaxableSlice { slice month 440000 with contractBaseSalaryBani := 440000 } == .value 0 &&
      evalNonTaxableSlice { slice month 432500 with baseSalaryNotReduced := some false } == .value 0 &&
      evalNonTaxableSlice { slice month 432500 with baseSalaryNotReduced := none } ==
        .blocked (.missing [factKeyBaseSalaryNotReduced]) &&
      evalNonTaxableSlice { slice month 432500 with employment := .fullTimePublicService } == .value amount &&
      evalNonTaxableSlice { slice month 216250 with
        workingTime := { totalWorkingDays := 20, activeWorkingDays := 10 } } == .value (amount / 2) &&
      evalNonTaxableSlice { slice month 216250 with
        workingTime := ⟨20, 10, some (1 / 4)⟩ } == .value (amount / 4) &&
      evalNonTaxableSlice { slice month 216250 with
        workingTime := ⟨20, 10, some (1 / 2)⟩ } == .value (amount / 2) &&
      evalNonTaxableSlice { slice month 216250 with
        workingTime := ⟨20, 10, some 1⟩ } == .blocked (.outOfScope scopeIdInvalidWorkingTime)) = true ∧
    evalNonTaxableSlice { slice (ymd 2027 3 1) 300000 with workingTime := ⟨23, 15, some (21 / 31)⟩ } =
      .value (20000 * 21 / 31) ∧
    evalNonTaxableSlice { slice (ymd 2027 3 1) 300000 with workingTime := ⟨23, 15, some (24 / 31)⟩ } =
      .blocked (.outOfScope scopeIdInvalidWorkingTime) ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 432500 with
      cashBonusesAndWageSupplementsBani := 27500
      publicFoodAllowanceBani := 20000
      receivesMealVouchers := true
      mealVouchersBani := [4500, 4500]
      receivesHolidayVouchers := true
      holidayVouchersWithinCapBani := 10000 }) (fun r => r.nonTaxableSliceExactBani == 20000) = true ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 432500 with
      cashBonusesAndWageSupplementsBani := 27500
      culturalAndNurseryVouchersBani := 100 }) (fun r => r.nonTaxableSliceExactBani == 0) = true := by
  decide +kernel

/-- **January 2027 payslips under the law in force**:
    - `8,000 lei`: CAS `2,000`, CASS `800`, no deduction above `6,325 lei`, PIT `520`, **Net `4,680 lei`**.
    - `8,000 lei` with a `1,000 lei` employer CEI-D contribution and `500 lei` paid by the employee: the employer
      contribution stays outside every base within the `33%` ceiling of `2,640 lei`, and the employee
      contribution lowers the tax base to `4,700 lei`, PIT `470`. The same amounts stated for December 2026
      are not computed, because CEI accounts start on `2027-01-01`.
    - Of a `500 lei` employee contribution a former employer already deducted `300 lei` for the same month:
      `200 lei` is deducted, PIT `500`. A former employer that deducted `500.01 lei` contradicts the `500 lei`
      paid, and an unstated amount is not computed (`Art. 78(2) lit. a) pct. (vii)`, last sentence).
    - A contribution counts in the month it was paid (`Art. 76(13^1)`, `Art. 78(2) lit. a) pct. (vii)`): the
      February 2027 payslip refuses an employer contribution paid on 31 January and an employee contribution
      paid on 1 March, the January 2027 payslip refuses one paid in December 2026, and a contribution
      with no payment day is not computed.
    - On a payslip that is not the base function the `1,000 lei` employer contribution is fully taxable
      and enters every base, whatever its stated conditions, and the employee contribution is not deducted
      (`Art. 76(4^1) lit. k)`, `Art. 142 lit. aa^1) pct. 11`, `Art. 78(2) lit. b)`).
    - A `3,000 lei` employer CEI-D contribution is exempt up to `2,640 lei` and taxable for `360 lei`.
    - For an employee who may no longer contribute (`Legea 202/2026 Art. 5(2)`) the employer amount is
      fully taxable and the employee amount is not deducted.
    - An employer contribution with no confirmation of the employment terms is not computed.
    - A contribution that the law refuses needs no payment day: the employer contribution on a payslip
      that is not the base function is taxed, PIT `585`, and the employee contribution with no supporting
      document is not deducted, PIT `520`. -/
theorem payslips_with_cei_contributions :
    holdsOnValue (evalMonthlyPayroll (fullTimePayslip (ymd 2027 1 1) 800000)) (fun r =>
      r.casEmployeeBani == 200000 &&
      r.cassEmployeeBani == 80000 &&
      r.basicPersonalDeductionBani == 0 &&
      r.pitDueBani == 52000 &&
      r.employeeNetCashBani == 468000) = true ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) (some true) (some true)]
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 0⟩ } }) (fun r =>
      r.fringe33ExemptExactBani == 100000 &&
      r.fringe33TaxableExactBani == 0 &&
      r.casBaseExactBani == 800000 &&
      r.cassBaseExactBani == 800000 &&
      r.camBaseExactBani == 800000 &&
      r.employeeArt78DeductionsExactBani == 50000 &&
      r.pitTaxableBaseExactBani == 470000 &&
      r.pitDueBani == 47000) = true ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2026 12 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2026 12 15)) (some true) (some true)] } =
      .blocked (.outOfScope scopeIdCeiBeforeStart) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2026 12 1) 800000 with
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2026 12 15), some true, some true, some 0⟩ } } =
      .blocked (.outOfScope scopeIdCeiBeforeStart) ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 300000 (some (ymd 2027 1 15)) (some true) (some true)] }) (fun r =>
      r.fringe33ExemptExactBani == 264000 &&
      r.fringe33TaxableExactBani == 36000 &&
      r.casBaseExactBani == 836000) = true ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) (some true) (some false)]
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some false, some 0⟩ } }) (fun r =>
      r.fringe33ExemptExactBani == 0 &&
      r.fringe33TaxableExactBani == 100000 &&
      r.casBaseExactBani == 900000 &&
      r.employeeArt78DeductionsExactBani == 0 &&
      r.pitDueBani == 58500) = true ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) none (some true)] } =
      .blocked (.missing [factKeyCeiEmployerTerms]) ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 30000⟩ } }) (fun r =>
      r.employeeArt78DeductionsExactBani == 20000 &&
      r.pitTaxableBaseExactBani == 500000 &&
      r.pitDueBani == 50000) = true ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 50001⟩ } } =
      .blocked (.conflict clauseCeiFormerEmployerDeductionAbovePaid
        clauseCeiFormerEmployerDeductionAbovePaid) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, none⟩ } } =
      .blocked (.missing [factKeyCeiFormerEmployerDeduction]) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 2 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 31)) (some true) (some true)] } =
      .blocked (.outOfScope scopeIdCeiPaidInAnotherMonth) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 2 1) 800000 with
      empArt78Deductions :=
        { ceiDeductibleAccount := ⟨50000, some (ymd 2027 3 1), some true, some true, some 0⟩ } } =
      .blocked (.outOfScope scopeIdCeiPaidInAnotherMonth) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      empArt78Deductions :=
        { ceiDeductibleAccount := ⟨50000, some (ymd 2026 12 31), some true, some true, some 0⟩ } } =
      .blocked (.outOfScope scopeIdCeiBeforeStart) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      fringeBenefits33 := [.ceiDeductibleAccount 100000 none (some true) (some true)] } =
      .blocked (.missing [factKeyCeiEmployerPaymentDay]) ∧
    evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, none, some true, some true, some 0⟩ } } =
      .blocked (.missing [factKeyCeiEmployeePaymentDay]) ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      isBaseFunction := false
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) (some true) (some true)]
      empArt78Deductions :=
        { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 0⟩ } }) (fun r =>
      r.fringe33ExemptExactBani == 0 &&
      r.fringe33TaxableExactBani == 100000 &&
      r.casBaseExactBani == 900000 &&
      r.cassBaseExactBani == 900000 &&
      r.camBaseExactBani == 900000 &&
      r.employeeArt78DeductionsExactBani == 0 &&
      r.pitDueBani == 58500) = true ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      isBaseFunction := false
      fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) none none] }) (fun r =>
      r.fringe33ExemptExactBani == 0 &&
      r.fringe33TaxableExactBani == 100000) = true ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      isBaseFunction := false
      fringeBenefits33 := [.ceiDeductibleAccount 100000 none (some true) (some true)] }) (fun r =>
      r.fringe33TaxableExactBani == 100000 &&
      r.pitDueBani == 58500) = true ∧
    holdsOnValue (evalMonthlyPayroll { fullTimePayslip (ymd 2027 1 1) 800000 with
      empArt78Deductions := { ceiDeductibleAccount := ⟨50000, none, some false, none, none⟩ } }) (fun r =>
      r.employeeArt78DeductionsExactBani == 0 &&
      r.pitDueBani == 52000) = true := by
  decide +kernel

/-!
## 10. Catalog Payslip & Combined Salary Filing Entrypoints
-/

/-- Single-record catalog monthly payslip entrypoint: enforces minimum employment age (`Legea 53/2003 Art. 13(3)`),
    cross-field consistency between `personal.employeeAgeYears` and `partTimeFloorStatus.employeeAgeYears`,
    and `Art. 77(6),(7),(10)(b)` consistency requiring enrolled minor children to be included in declared
    dependants, preserving explicit dependent children ages, `permanentMissionAbroad`, and dependants
    without invented defaults, then delegates to `evalMonthlyPayroll`. -/
def evalPayslip (facts : PayrollFacts) : Verdict PayrollResult :=
  match lowestActiveMinimumWageBani facts.incomeMonthDay, sectorMinimumWageBani facts.sector facts.incomeMonthDay with
  | none, _ | _, none => .blocked beforeWageCoverage
  | some lowestMW, some _ =>
      if facts.personal.employeeAgeYears < 15 then
        .blocked (.conflict 531303 531303)
      else
        let ageMismatch : Bool :=
          match facts.partTimeFloorStatus with
          | some floorFacts => floorFacts.employeeAgeYears != facts.personal.employeeAgeYears
          | none => false
        if ageMismatch then
          .blocked (.conflict 14657 7710)
        else
          let enrolledMinorChildrenCount : Nat :=
            (facts.personal.schoolChildren.filter fun c => c.ageYears < 18 && c.enrolled).length
          let eligibleDependantsCount : Nat :=
            (facts.personal.dependants.filter (isEligibleDependant lowestMW)).length +
            facts.personal.verifiedExtraDependantsCount
          if eligibleDependantsCount < enrolledMinorChildrenCount then
            .blocked (.conflict 770701 771002)
          else
            evalMonthlyPayrollWith true facts

/-- Employer classification for D112 filing cadence (`Art. 80(2)`, `Art. 147(4)-(7)`) supporting
    exact fractional EUR revenue, fractional average employee counts, and optional omitted inputs
    whose materiality is decided by `evalSalaryFilingEmployerCadence`. -/
inductive SalaryFilingEmployerKind where
  | publicInstitution
  | ngoNonProfit
  | profitTaxCompany (priorYearTotalRevEur : Option Rat) (priorYearAvgEmployees : Option Rat)
  | microEnterprise (priorYearAvgEmployees : Option Rat)
  | pfaOrNaturalPersonEmployer
deriving DecidableEq, Repr

private def evalSalaryFilingEmployerCadenceWith (microAvgKey profitRevKey profitAvgKey : FactKey) :
    SalaryFilingEmployerKind → Verdict PayrollFilingCadence
  | .publicInstitution => .value .monthly
  | .ngoNonProfit => .value .quarterly
  | .pfaOrNaturalPersonEmployer => .value .quarterly
  | .microEnterprise none => .blocked (.missing [microAvgKey])
  | .microEnterprise (some avgEmp) =>
      if avgEmp < 0 then .blocked (.conflict 800201 147061)
      else if avgEmp < 3 then .value .quarterly
      else .value .monthly
  | .profitTaxCompany revEurOpt avgEmpOpt =>
      if revEurOpt.any (· < 0) || avgEmpOpt.any (· < 0) then
        .blocked (.conflict 800201 147061)
      else if revEurOpt.any (100000 < ·) || avgEmpOpt.any (3 ≤ ·) then
        .value .monthly
      else match revEurOpt, avgEmpOpt with
        | some _, some _ => .value .quarterly
        | none, none => .blocked (.missing [profitRevKey, profitAvgKey])
        | none, some _ => .blocked (.missing [profitRevKey])
        | some _, none => .blocked (.missing [profitAvgKey])

/-- Resolve D112 filing cadence under `Art. 80(2)` and `Art. 147(4)-(7)` with exact rational comparisons
    (`revenue ≤ 100,000 EUR` and `average employees < 3`), allowing an omitted input only when the
    supplied input already determines `.monthly` for every non-negative value of the omitted input. -/
def evalSalaryFilingEmployerCadence (a : SalaryFilingEmployerKind) : Verdict PayrollFilingCadence :=
  evalSalaryFilingEmployerCadenceWith
    (.inputFact "a_micro_enterprise_prior_year_avg_employees" [])
    (.inputFact "a_profit_tax_company_prior_year_total_rev_eur" [])
    (.inputFact "a_profit_tax_company_prior_year_avg_employees" []) a

/-- Unified salary filing scenario covering domestic cadence or employer classification,
    quarterly insurance events, foreign salaries, third-party benefits, missions, and treaty stays. -/
inductive SalaryFilingCaseKind where
  | domesticCadence (cadence : PayrollFilingCadence)
  | domesticEmployer (employer : SalaryFilingEmployerKind)
  | quarterlyInsuranceEvent
  | foreignSalaryForWorkInRomania
  | foreignThirdPartyBenefit (residentEmployerElects : Bool)
  | missionOrRepresentation (withholdingElectionCommunicated : Bool)
  | treatyStayExtended (thresholdYear thresholdMonth : Nat)
deriving DecidableEq, Repr

/-- Single-record catalog facts for combined salary filing cadence, liability, and calendar deadline
    (`Arts. 80-82, 147`, `CPF Arts. 75, 155(2)`). -/
structure SalaryFilingDeadlineFacts where
  incomeYear : Nat
  incomeMonth : Nat
  filingCase : SalaryFilingCaseKind
deriving DecidableEq, Repr

/-- Certified combined salary filing result carrying optional resolved domestic cadence,
    liable filer, nominal due date, whole-period coverage flag, and working-day adjusted `dueDay`. -/
structure SalaryFilingDeadlineResult where
  cadence : Option PayrollFilingCadence
  liable : SalaryFiler
  nominalDueYear : Nat
  nominalDueMonth : Nat
  nominalDueDay : Nat
  coversWholeActivityPeriod : Bool
  dueDay : Day
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint combining `evalSalaryFilingEmployerCadence`, `evalSalaryFiling`, and
    `salaryFilingWithDeadline` into one certified verdict. Validates `1 ≤ incomeMonth ≤ 12` in all modes
    including treaty-threshold extensions. -/
def evalSalaryFilingDeadline (facts : SalaryFilingDeadlineFacts) : Verdict SalaryFilingDeadlineResult :=
  if facts.incomeMonth < 1 || 12 < facts.incomeMonth then
    .blocked (.outOfScope scopeIdInvalidMonth)
  else
    let resolvedVerdict : Verdict (Option PayrollFilingCadence × SalaryFilingFacts) :=
      match facts.filingCase with
      | .domesticCadence c => .value (some c, .domestic c)
      | .domesticEmployer e =>
          (evalSalaryFilingEmployerCadenceWith
            (.inputFact "facts_filing_case_domestic_employer_employer_micro_enterprise_prior_year_avg_employees" [])
            (.inputFact "facts_filing_case_domestic_employer_employer_profit_tax_company_prior_year_total_rev_eur" [])
            (.inputFact "facts_filing_case_domestic_employer_employer_profit_tax_company_prior_year_avg_employees" []) e).map
            fun c => (some c, .domestic c)
      | .quarterlyInsuranceEvent => .value (none, .quarterlyInsuranceEvent)
      | .foreignSalaryForWorkInRomania => .value (none, .foreignSalaryForWorkInRomania)
      | .foreignThirdPartyBenefit elects => .value (none, .foreignThirdPartyBenefit elects)
      | .missionOrRepresentation elects => .value (none, .missionOrRepresentation elects)
      | .treatyStayExtended ty tm => .value (none, .treatyStayExtended ty tm)
    resolvedVerdict.bind fun (resolvedCadence, filingFacts) =>
      (salaryFilingWithDeadline (evalSalaryFiling facts.incomeYear facts.incomeMonth filingFacts)).map fun (res, due) =>
        { cadence := resolvedCadence
          liable := res.liable
          nominalDueYear := res.nominalDueYear
          nominalDueMonth := res.nominalDueMonth
          nominalDueDay := res.nominalDueDay
          coversWholeActivityPeriod := res.coversWholeActivityPeriod
          dueDay := due }

/-- Sanity and regression properties for `evalPayslip` and `evalSalaryFilingDeadline`:
    minimum employment age (`< 15`, rejecting age 2), enrolled minor child vs dependant consistency
    (`Art. 77(6),(7),(10)(b)`), employee age conflict with part-time floor, fractional employee averages
    and fractional EUR revenue, immaterial omitted inputs, and outer month `13` rejection in treaty mode. -/
theorem payslip_and_salary_filing_deadline_sanity :
    let child8 : SchoolChildSpec :=
      { id := 1, ageYears := 8, enrolled := true, designatedToThisParentAndEmployer := true }
    let ineligibleDep : DependantSpec :=
      { id := 99, ownMinorChild := false, spouseOrKinThroughSecondDegree := false,
        supportedDuringMonth := false, allocatedHere := false,
        countableMonthlyIncomeBani := 0, hillOrPlainAgriculturalForestM2 := 0,
        mountainAgriculturalForestM2 := 0 }
    let eligibleMinorDep : DependantSpec :=
      { id := 1, ownMinorChild := true, spouseOrKinThroughSecondDegree := false,
        supportedDuringMonth := true, allocatedHere := true,
        countableMonthlyIncomeBani := 0, hillOrPlainAgriculturalForestM2 := 0,
        mountainAgriculturalForestM2 := 0 }
    let base4050 := fullTimePayslip (ymd 2026 3 1) 405000
    evalPayslip { base4050 with personal := { base4050.personal with employeeAgeYears := 2 } } =
      .blocked (.conflict 531303 531303) ∧
    evalPayslip { base4050 with personal := { base4050.personal with schoolChildren := [child8] } } =
      .blocked (.conflict 770701 771002) ∧
    evalPayslip { base4050 with
      personal := { base4050.personal with dependants := [ineligibleDep], schoolChildren := [child8] } } =
      .blocked (.conflict 770701 771002) ∧
    (match evalPayslip { base4050 with
        personal := { base4050.personal with
          dependants := [eligibleMinorDep]
          schoolChildren := [child8] } } with
     | .value r => r.pitDueBani == 13200
     | _ => false) = true ∧
    (match evalPayslip { base4050 with
        personal := { base4050.personal with
          verifiedExtraDependantsCount := 1
          schoolChildren := [child8] } } with
     | .value r => r.pitDueBani == 13200
     | _ => false) = true ∧
    evalPayslip { fullTimePayslip (ymd 2026 3 1) 500000 with
      partTimeFloorStatus := some { employeeAgeYears := 22 } } =
      .blocked (.conflict 14657 7710) ∧
    evalPayslip (fullTimePayslip (ymd 2026 3 1) 500000) =
      evalMonthlyPayroll (fullTimePayslip (ymd 2026 3 1) 500000) ∧
    evalSalaryFilingDeadline {
      incomeYear := 2025
      incomeMonth := 11
      filingCase := .domesticEmployer .publicInstitution
    } = .value {
      cadence := some .monthly
      liable := .payer
      nominalDueYear := 2025
      nominalDueMonth := 12
      nominalDueDay := 25
      coversWholeActivityPeriod := false
      dueDay := ymd 2025 12 19
    } ∧
    evalSalaryFilingDeadline {
      incomeYear := 2026
      incomeMonth := 1
      filingCase := .domesticEmployer (.microEnterprise (some ((5 : Rat) / 2)))
    } = .value {
      cadence := some .quarterly
      liable := .payer
      nominalDueYear := 2026
      nominalDueMonth := 4
      nominalDueDay := 25
      coversWholeActivityPeriod := false
      dueDay := ymd 2026 4 27
    } ∧
    (match evalSalaryFilingDeadline {
        incomeYear := 2026
        incomeMonth := 1
        filingCase := .domesticEmployer (.profitTaxCompany (some ((10000001 : Rat) / 100)) none)
      } with
     | .value r => r.cadence == some .monthly && r.dueDay == ymd 2026 2 25
     | _ => false) = true ∧
    evalSalaryFilingDeadline {
      incomeYear := 2026
      incomeMonth := 1
      filingCase := .domesticEmployer (.profitTaxCompany none (some ((5 : Rat) / 2)))
    } = .blocked (.missing [.inputFact "facts_filing_case_domestic_employer_employer_profit_tax_company_prior_year_total_rev_eur" []]) ∧
    evalSalaryFilingDeadline {
      incomeYear := 2026
      incomeMonth := 13
      filingCase := .treatyStayExtended 2026 6
    } = .blocked (.outOfScope scopeIdInvalidMonth) ∧
    -- Phase 5.1 & 5.4: Payslip assumptions and nested row-indexed missing facts
    (match evalPayslip (fullTimePayslip (ymd 2026 3 1) 500000) with
     | .value r =>
         r.assumptions.length == 4 &&
         r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_and_health")
     | _ => false) = true ∧
    (match evalPayslip { fullTimePayslip (ymd 2027 1 1) 800000 with
        fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) (some true) (some true)]
        empArt78Deductions := { ceiDeductibleAccount := ⟨50075, some (ymd 2027 1 15), some true, some true, some 0⟩ } } with
     | .value r =>
         r.assumptions.length == 5 &&
         r.assumptions.any (fun a =>
           a.key == "payslip_art78_deductions_union_health_and_cei_d" && a.value == some "500.75") &&
         r.assumptions.any (fun a => a.key == "payslip_employer_cei_d_allocated_in_caller_order_33_pct_cap")
     | _ => false) = true ∧
    (match evalPayslip { fullTimePayslip (ymd 2027 1 1) 800000 with
        empArt78Deductions := { ceiDeductibleAccount := ⟨50005, some (ymd 2027 1 15), some true, some true, some 0⟩ } } with
     | .value r =>
         r.assumptions.length == 4 &&
         r.assumptions.any (fun a =>
           a.key == "payslip_art78_deductions_union_health_and_cei_d" && a.value == some "500.05")
     | _ => false) = true ∧
    (match evalPayslip { fullTimePayslip (ymd 2027 1 1) 800000 with
        fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) (some true) (some false)]
        empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some false, some 0⟩ } } with
     | .value r =>
         r.assumptions.length == 4 &&
         r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_and_health") &&
         !(r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_health_and_cei_d")) &&
         !(r.assumptions.any (fun a => a.key == "payslip_employer_cei_d_allocated_in_caller_order_33_pct_cap"))
     | _ => false) = true ∧
    (match evalPayslip { fullTimePayslip (ymd 2027 1 1) 800000 with
        empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 50000⟩ } } with
     | .value r =>
         r.assumptions.length == 4 &&
         r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_and_health") &&
         !(r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_health_and_cei_d"))
     | _ => false) = true ∧
    (match evalPayslip { fullTimePayslip (ymd 2027 1 1) 800000 with
        isBaseFunction := false
        fringeBenefits33 := [.ceiDeductibleAccount 100000 (some (ymd 2027 1 15)) (some true) (some true)]
        empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 0⟩ } } with
     | .value r =>
         r.assumptions.length == 4 &&
         r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_and_health") &&
         !(r.assumptions.any (fun a => a.key == "payslip_employer_cei_d_allocated_in_caller_order_33_pct_cap"))
     | _ => false) = true ∧
    (match evalPayslip { fullTimePayslip (ymd 2027 1 1) 800000 with
        pitExemption := .severeOrAccentuatedDisability
        empArt78Deductions := { ceiDeductibleAccount := ⟨50000, some (ymd 2027 1 15), some true, some true, some 0⟩ } } with
     | .value r =>
         r.assumptions.length == 4 &&
         r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_and_health") &&
         !(r.assumptions.any (fun a => a.key == "payslip_art78_deductions_union_health_and_cei_d"))
     | _ => false) = true ∧
    evalPayslip { fullTimePayslip (ymd 2026 3 1) 500000 with
      fringeBenefits33 := [.earlyEducation [
        ⟨1, 50000, 150000, some true⟩,
        ⟨2, 50000, 150000, none⟩
      ]] } =
      .blocked (.missing [.inputFact "facts_fringe_benefits33_early_education_children_documented_single_parent_and_employer" [0, 1]]) := by
  decide +kernel

end RoFiscal.Calculations.Payslip
