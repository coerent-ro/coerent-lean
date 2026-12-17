-- ABOUTME: Blind SpecA formalization of Legea 227/2015 Title VII VAT Residual (Tier 3 Lane V).
-- ABOUTME: Covers 26 uncovered VAT articles, 126 remaining active nodes across 17 articles, and HG 1/2016 worked examples.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T08

namespace RoFiscal.L2.VatResidual_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` SHA-256 digests pinned against `T08.tree`)

Pins ALL 151 active statutory nodes of the 26 uncovered computational Title VII articles
(`Arts. 270^1, 271, 273, 274^1, 276, 277, 279, 283, 284, 285, 288, 289, 290, 292, 294^1,
295, 296, 301, 302, 304, 308, 309, 310^1, 315^5, 317, 319`) plus ALL 126 remaining active
nodes of the 17 other Title VII articles (`Arts. 268, 270, 275, 281, 282, 291, 294, 297,
300, 303, 307, 310, 310^2, 316, 322, 325, 326`), totalling 277 live unrepealed nodes
verified fresh against `RoFiscal.Generated.CF.T08.tree`.
-/

/-- Local freshness verifier against `ATree` (checks article/paragraph active status and exact SHA-256). -/
def citeFresh (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Executable uniqueness checker for `(Desig × Desig)` citation keys. -/
private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

def vatResidual_specA_cites : List Cite := [
  -- Part A: All 151 active nodes of the 26 uncovered Title VII articles
  -- Art. 270^1 (10 active nodes)
  { art := 27001, para :=  100, textSha := 0x091511ef219a584e40c833b3ed5a63ce12a85bfbcd0a24f4a8afb85b4ffa1881 }, -- Art. 270^1(1)
  { art := 27001, para :=  200, textSha := 0xa244c1c9803c1df9b773bd16511b09cc81258d3f617a70853d4c8a43928cbc5b }, -- Art. 270^1(2)
  { art := 27001, para :=  300, textSha := 0x6f2ea583d5faefad120dc7f8c5153c2d5ec2e1e863374695a4fe4208c5737d20 }, -- Art. 270^1(3)
  { art := 27001, para :=  400, textSha := 0x3317842b6c51767526539f8215fe5a5cd9e50937a81cb1fa965bf53900121b2b }, -- Art. 270^1(4)
  { art := 27001, para :=  500, textSha := 0xea41d7bca08ea49a06f82d6e9bda436a3bb041f9df9ecd843ae2a00589638c50 }, -- Art. 270^1(5)
  { art := 27001, para :=  600, textSha := 0x5ccb33f3ce26cfe5785d13231538a7ac9eaa03a8d8108df78c92b90922aa0261 }, -- Art. 270^1(6)
  { art := 27001, para :=  700, textSha := 0x063dedbe58826a8ec1f8a433deedb22af19b36eeb0e280427967a049f9559624 }, -- Art. 270^1(7)
  { art := 27001, para :=  800, textSha := 0x049557f5f050596ade6838097d1bb51cec2ce9bd1a203cc8bd8a7f878d09b9da }, -- Art. 270^1(8)
  { art := 27001, para :=  900, textSha := 0x66c1e22a272388d850f38f09e5d49fead2cd534a3ab9101e52b049b4eed951e0 }, -- Art. 270^1(9)
  { art := 27001, para := 1000, textSha := 0x52ed518dc0dedc748a15dbe8aff15163d3fae8c2527cd99c8f75df084ed2cf2e }, -- Art. 270^1(10)
  -- Art. 271 (6 active nodes)
  { art := 27100, para :=  100, textSha := 0x65b8d952d8703c0d00696ad048366c30a379c3ad64ef7009bae1ce7ba82a0095 }, -- Art. 271(1)
  { art := 27100, para :=  200, textSha := 0xe2791ccf87936d1c02c14bd2b06a91ae8b12890d386dc36daa75ebc614af38ef }, -- Art. 271(2)
  { art := 27100, para :=  300, textSha := 0xc6487153d4cfdeab272c84d42aed3153d785282e7f8666c7bbe6642ccc42c6e5 }, -- Art. 271(3)
  { art := 27100, para :=  400, textSha := 0xce1e33e0472517de2262bbe06ada470a7cc1c05491a6effd3f068e1016aef1f0 }, -- Art. 271(4)
  { art := 27100, para :=  500, textSha := 0xe6d0bbeb3b4db6e2bbf4d56604ff6ab696ff29fc828efb020f7a8bb4018c9729 }, -- Art. 271(5)
  { art := 27100, para :=  600, textSha := 0x67e7e5a3c719798610e20952db51e35675e6adfecd967077acc90df3ba5376e2 }, -- Art. 271(6)
  -- Art. 273 (5 active nodes)
  { art := 27300, para :=  100, textSha := 0x889b3d2f164b1fbd7ee261e7cb1cd79a821e8d456b845feb1a6626ce8ff63fe0 }, -- Art. 273(1)
  { art := 27300, para :=  200, textSha := 0xf677695bc6301ef074ac73c2faeea05aaa420409f88a764a95e61ae7537f19a1 }, -- Art. 273(2)
  { art := 27300, para :=  300, textSha := 0x21fb94cbd138195cdde688b8aa1e174848f425aa512588d01513eeb20ea1fc93 }, -- Art. 273(3)
  { art := 27300, para :=  400, textSha := 0x77198e72afa02d1a7bde42bdfb4df2ff4ac9dbf6fa80e22160daf68b2551d3e2 }, -- Art. 273(4)
  { art := 27300, para :=  500, textSha := 0x8012e2848a1fb07d7299873fe25ea83ba9dd54fa83fd66f2e27bef7799a98ace }, -- Art. 273(5)
  -- Art. 274^1 (6 active nodes)
  { art := 27401, para :=  100, textSha := 0xa8bb663896a30fb18e9774c52c26b7c7197a7d6297f4ac464f806278fd8fce6d }, -- Art. 274^1(1)
  { art := 27401, para :=  200, textSha := 0xa72038bcf3942c7d5743d38f79601fae1da78513bcba40c796969cef2f16a8fb }, -- Art. 274^1(2)
  { art := 27401, para :=  300, textSha := 0x24e8d9495856d0b187baec3e83aeffcaac7715d3258f24a2492a85fa6e118b08 }, -- Art. 274^1(3)
  { art := 27401, para :=  400, textSha := 0xc3e2989b9e34680ec76c01eaa70ec31f7b8a1ccc7e6b845b91f864532838f134 }, -- Art. 274^1(4)
  { art := 27401, para :=  500, textSha := 0xe0791b14d4e5b44e14081024d4eade0a2007284e4fbc0f9084f96724511fbe74 }, -- Art. 274^1(5)
  { art := 27401, para :=  600, textSha := 0xfe5cc968dd4159ee3ae7a4ebec9eb4d80f06eeb3b7b964212120d0fa818f3ab4 }, -- Art. 274^1(6)
  -- Art. 276 (5 active nodes)
  { art := 27600, para :=  100, textSha := 0xc27901c506f9a42ce193ffd782a02cdea191cb0af6fbf969e89010413f87cbff }, -- Art. 276(1)
  { art := 27600, para :=  200, textSha := 0x42dfe2c4f7b2573ada29c591625a5c0ce7395bcd82227cbab5f2c4a4f8ae5499 }, -- Art. 276(2)
  { art := 27600, para :=  300, textSha := 0x5bef9de0f67b718e9a993a3f90fdb9c5bdce3a724fcef01d79c787458e0b7a29 }, -- Art. 276(3)
  { art := 27600, para :=  400, textSha := 0x8f4257f6d3d7a2dc8927dd23b0330ec22be72c56563873cc048a4bb4876419f0 }, -- Art. 276(4)
  { art := 27600, para :=  500, textSha := 0x04862baee703b0aea0f4e71e364e9fe7fef2d5c40c8a6432a9868de7fc03428e }, -- Art. 276(5)
  -- Art. 277 (3 active nodes)
  { art := 27700, para :=  100, textSha := 0xd0d6730b32534cb86758cbdfdc141b9bb55ec11ed948787b1424b354e1596ce1 }, -- Art. 277(1)
  { art := 27700, para :=  200, textSha := 0xbac4892f31aa0361fd463ea703fcb4cf963f63d6929a44d2f1d9cab7be6d08a1 }, -- Art. 277(2)
  { art := 27700, para :=  300, textSha := 0x9531b0a59ded7985d84d40ea1113b47cc4147595fea57f6eaec53aaeae0585b9 }, -- Art. 277(3)
  -- Art. 279 (3 active nodes)
  { art := 27900, para :=  100, textSha := 0x278b41082f178ce4dae502144efa441538abd6e8759b47e35f0031b4eafc3a3a }, -- Art. 279(1)
  { art := 27900, para :=  200, textSha := 0xabc95319b7b8ec8f7929d441a28ccd172394ab6f14821c2700e330e8ba9e870f }, -- Art. 279(2)
  { art := 27900, para :=  300, textSha := 0xd8711a733cbe66dd202a3ae77571593dd43cc3686758c9a9f5e90ff6b4dee690 }, -- Art. 279(3)
  -- Art. 283 (2 active nodes)
  { art := 28300, para :=  100, textSha := 0x83ee810737e4989b9945186b1e33bdb885808dbff7ad26f481f118520166f1f1 }, -- Art. 283(1)
  { art := 28300, para :=  200, textSha := 0xdecb5bde2c2f4b06de1b532f369c90db53062c6daa4ddd7210cd39496bf0eab1 }, -- Art. 283(2)
  -- Art. 284 (2 active nodes)
  { art := 28400, para :=  100, textSha := 0x87e967362f670783f6ac7f4673aad9aff395ad81c312d06ce5672280602415a2 }, -- Art. 284(1)
  { art := 28400, para :=  200, textSha := 0x984fe612b80e65896296c241515b2b67c90120ae7d9c816df5e9d7eeaa5415de }, -- Art. 284(2)
  -- Art. 285 (5 active nodes)
  { art := 28500, para :=  100, textSha := 0x1529490a7981542c1a889b6ca6a5dd13b3fc14790c4eb77d17cbef0fb7f422c7 }, -- Art. 285(1)
  { art := 28500, para :=  200, textSha := 0xe2c011c2ab4cb3ee62288a6abf1968074dcf2f1463fccfa42338b70cb9853715 }, -- Art. 285(2)
  { art := 28500, para :=  300, textSha := 0x4c1fe615f6fa49d057305f80dadb014bd3eb8945108bc29131ec05ea8bc3edd0 }, -- Art. 285(3)
  { art := 28500, para :=  400, textSha := 0x42eaf59f64e27df7182f7c12d1ce3788a7d54f64a348800c2430d6cdeb55f08d }, -- Art. 285(4)
  { art := 28500, para :=  500, textSha := 0x4b939e034412edd365a489135ac55f74eafde79e392ded5398c7187b410857da }, -- Art. 285(5)
  -- Art. 288 (2 active nodes)
  { art := 28800, para :=  100, textSha := 0xa287a4c88edfebddae07b8a25c942beb10fff0ddb72ddfbd8b92a6ed69e35462 }, -- Art. 288(1)
  { art := 28800, para :=  200, textSha := 0xd94891be32aac5cb5519fe5d07e22f922d54513e02eefe77831fb706caf5c599 }, -- Art. 288(2)
  -- Art. 289 (3 active nodes)
  { art := 28900, para :=  100, textSha := 0xb5d6784771f9f9321f0314ec7ae7ebf48d1174686e22ea664489e232c0d92b7f }, -- Art. 289(1)
  { art := 28900, para :=  200, textSha := 0x3ee174a3aa2109ad3abac0fb980136510ce5dcbc5115ce57e6a0989cdd9a005c }, -- Art. 289(2)
  { art := 28900, para :=  300, textSha := 0x87f0f98c95d1da5e5667a14f71b82077115c05979e4b35cd00c0db449366c008 }, -- Art. 289(3)
  -- Art. 290 (2 active nodes)
  { art := 29000, para :=  100, textSha := 0xf5ff34e78380feb3e63ca37fb1df029d7c532da091b8a75bc9613094634629cb }, -- Art. 290(1)
  { art := 29000, para :=  200, textSha := 0x23c4aca900ade5095beba92b1b0ef4ee6c1d2bfe0e221917d7a50722208a269b }, -- Art. 290(2)
  -- Art. 292 (3 active nodes)
  { art := 29200, para :=  100, textSha := 0x11059d4528b85aaacff5a19e9806693db526dbadb65d784a6526ef0f90bc61b7 }, -- Art. 292(1)
  { art := 29200, para :=  200, textSha := 0x9a618a6d3babd6d0896f6ec0135709accc784fe34b3b586c4cf8892d90fd49df }, -- Art. 292(2)
  { art := 29200, para :=  300, textSha := 0x269d13929e40074d5e3e8234947ff7d513d7caf7413cf3e950080fb91b6ccb91 }, -- Art. 292(3)
  -- Art. 294^1 (2 active nodes)
  { art := 29401, para :=  100, textSha := 0x6339175891440381e109f87a5ada3a9310fdc1fd32180b8b7201e8616093d1b0 }, -- Art. 294^1(1)
  { art := 29401, para :=  200, textSha := 0xd929ed3c389784e95637186e978eec3ca21f65be8a962887d8a7e52c87a9cdaf }, -- Art. 294^1(2)
  -- Art. 295 (2 active nodes)
  { art := 29500, para :=  100, textSha := 0xf58a51d8cc1f925dc91727e39ffff0d240ebc023680b8d573f3b8c02c09fdf8e }, -- Art. 295(1)
  { art := 29500, para :=  200, textSha := 0x698904588d286280f104c5566df94805cb1b7a574fa6c7d4b57ba5ec80e50c28 }, -- Art. 295(2)
  -- Art. 296 (1 active nodes)
  { art := 29600, para :=    0, textSha := 0xed246e9d83a273edfee559f16e1eede046ff9961bced9eb2867f9b0b9ee4bb10 }, -- Art. 296
  -- Art. 301 (4 active nodes)
  { art := 30100, para :=  100, textSha := 0xf315a57e25aaff78ad3688fec5e9c44f451b777d07f23ddbd532f4b6c56a1df1 }, -- Art. 301(1)
  { art := 30100, para :=  200, textSha := 0x74c59cc5a2f3d93adb9b552f98c187fbb12f4892b8dc85625b85ac4ed33c0295 }, -- Art. 301(2)
  { art := 30100, para :=  300, textSha := 0x8b4e07ad768a27c12d358cad78b6b4372123e5b8b771da6fe2e76a34d0d27daf }, -- Art. 301(3)
  { art := 30100, para :=  400, textSha := 0xf4e5d69324a2a317eca225649bb1f4d6c3827760772f9e2369622a75b7e574a8 }, -- Art. 301(4)
  -- Art. 302 (4 active nodes)
  { art := 30200, para :=  100, textSha := 0xf4ab6f320b6c699b87ac1c94cc511cc6f5e349c0b106357284a5f1e21d6a2704 }, -- Art. 302(1)
  { art := 30200, para :=  200, textSha := 0xd1faa3eaf67b217d2ee47d5a4caccdb917c97bf171c458c6ddc212165a9451d3 }, -- Art. 302(2)
  { art := 30200, para :=  300, textSha := 0x485164abc789d7a45a7e5dd1df6bc3b817699159dbc5e152bc5ff7808c337312 }, -- Art. 302(3)
  { art := 30200, para :=  400, textSha := 0x83140b6263814df5e542d7d4485c483fedea81702f2da602655d3803954cb54f }, -- Art. 302(4)
  -- Art. 304 (2 active nodes)
  { art := 30400, para :=  100, textSha := 0x28a034b5bb5931000b10ff26b29f7eb633f350a5bdfde4137d790eb2c70ec4af }, -- Art. 304(1)
  { art := 30400, para :=  200, textSha := 0x12624ea2e259c52935e99bfe37a9147cc5c7c74efebc4983d42982b783df9728 }, -- Art. 304(2)
  -- Art. 308 (2 active nodes)
  { art := 30800, para :=  100, textSha := 0x21c21f77f6df3d23cb962329c0fe1bbb943aa0f8f37ec62428ed215282ffcd35 }, -- Art. 308(1)
  { art := 30800, para :=  200, textSha := 0x157fbd5eda1f07291c2c275519d1d36dd47c40d2da4b0babed149b84d40d59e8 }, -- Art. 308(2)
  -- Art. 309 (1 active nodes)
  { art := 30900, para :=    0, textSha := 0x708b89166f901b5b73215ee32b1472f2a841216817b15e6931c2bc2fc794a92c }, -- Art. 309
  -- Art. 310^1 (19 active nodes)
  { art := 31001, para :=  100, textSha := 0xa53849828e4720c4bcd322f46119482def5bc7ef7e8ab29793a76de19431bdc7 }, -- Art. 310^1(1)
  { art := 31001, para :=  200, textSha := 0xe18f3df47c1c818d3770f683eb4fc659cefea4b13f990af36e8ecf8308f8d586 }, -- Art. 310^1(2)
  { art := 31001, para :=  300, textSha := 0x7c94f31b665ece872d2e26440f1e7edf3a5bfb60ca5d2a906bd5ccae0cc5c255 }, -- Art. 310^1(3)
  { art := 31001, para :=  400, textSha := 0x72bfd1e8cc1aaafb182dfb0620e40efde0f95aad1b4d35455591354d87bee96c }, -- Art. 310^1(4)
  { art := 31001, para :=  500, textSha := 0x6eb5c75bb9aff37402a5e101886a5a37572e2209bad5efadbe932263768cd2f8 }, -- Art. 310^1(5)
  { art := 31001, para :=  600, textSha := 0x33a1562364cb93dbd3728e0858f448a7490b73f866d9cced9c4ca9f77606db28 }, -- Art. 310^1(6)
  { art := 31001, para :=  700, textSha := 0xf2b28bac2c1d362a17fe252e6ddc9365783e9142a1d4c9dc817ada4196d0e552 }, -- Art. 310^1(7)
  { art := 31001, para :=  800, textSha := 0x344381fcade1838320d2fd05344561a59026c2863434538d26e9543ee2f7044f }, -- Art. 310^1(8)
  { art := 31001, para :=  900, textSha := 0x5160a4e20156e196a5296f951e65a3b33d6527f1975ce023535984024a7e4f92 }, -- Art. 310^1(9)
  { art := 31001, para := 1000, textSha := 0x8078669cb67ff7cb75c3b9340b95216f5fe47444ac18459ed9f7b5f6090720e9 }, -- Art. 310^1(10)
  { art := 31001, para := 1100, textSha := 0x9b4ab7e098728d2648866525ff07f0c4e9f42f83d35e4fb16502eb43f7693115 }, -- Art. 310^1(11)
  { art := 31001, para := 1200, textSha := 0xb490b7f2ff8e1a197e2f03408706d62fa1de2ec894c9d71e68a755238b0f6f2f }, -- Art. 310^1(12)
  { art := 31001, para := 1300, textSha := 0x2339b8a0abb437024d9d56c1613877efef2ddb113ac4f792f66692bd3312baad }, -- Art. 310^1(13)
  { art := 31001, para := 1400, textSha := 0x0b40ae6423bc23f862a67180dac4e0f3360c3310421e998e9f0213408a7a2621 }, -- Art. 310^1(14)
  { art := 31001, para := 1500, textSha := 0x04bff06cb06e69ecf7a11219106f988b243ec49f5b5b533463e0a9933163f497 }, -- Art. 310^1(15)
  { art := 31001, para := 1600, textSha := 0xda4a007a9047d6695db6a76a19e49ac192338e9d259a4644b9ea3d83663904cf }, -- Art. 310^1(16)
  { art := 31001, para := 1700, textSha := 0xee91cd0b41274186f9265f9c208bfb238db9f29e08d49b10e2cb36c191cc15f7 }, -- Art. 310^1(17)
  { art := 31001, para := 1800, textSha := 0xb1132df2bbd234505a0f93d122d53925c7d482ca97347420f5b0166ddaabfad0 }, -- Art. 310^1(18)
  { art := 31001, para := 1900, textSha := 0xccf09ab5688caaaea0506f3cf1ba42205794b07c44b79c566a066dd55838c042 }, -- Art. 310^1(19)
  -- Art. 315^5 (7 active nodes)
  { art := 31505, para :=  100, textSha := 0x224eed15a827a3daf60414d82dbabf41c3080e7fdf1185032c57e83adfbe46e2 }, -- Art. 315^5(1)
  { art := 31505, para :=  200, textSha := 0xf8dcc841a750e587fe4d6c48aa3bd6c0f5883bf8498a9401f33fc85fd846c24e }, -- Art. 315^5(2)
  { art := 31505, para :=  300, textSha := 0x760b9fff02f4e12f13a1b6c69616f14191e30bcb2d275c1a03bd913a4a94e9dc }, -- Art. 315^5(3)
  { art := 31505, para :=  400, textSha := 0xbb4072c865bfdb26a8b6b737be0f76a7d3530f3bdbbda4c2e7a6a2d51fc0acf0 }, -- Art. 315^5(4)
  { art := 31505, para :=  500, textSha := 0x9576d3d5567406e7eb7f30c1fb7f02c84885140ff7abc60f416648dcccc94612 }, -- Art. 315^5(5)
  { art := 31505, para :=  600, textSha := 0x0535c70a31f727a7fed4fd093314cf5d4739cf718c96dc78a1dfefce711d3e44 }, -- Art. 315^5(6)
  { art := 31505, para :=  700, textSha := 0x2d700581ad8c1c7af14e75c654e783f671c40bcc0abfe232c53edc9d57075224 }, -- Art. 315^5(7)
  -- Art. 317 (12 active nodes)
  { art := 31700, para :=  100, textSha := 0x24a116fdb0a435ee61e932f500d842dec07373545b95bb8e2bb5116f36b46808 }, -- Art. 317(1)
  { art := 31700, para :=  200, textSha := 0xd618dfbcff66a7ed50d5948932e3218282d0f0f8c725dbdc42d4b8664ad41790 }, -- Art. 317(2)
  { art := 31700, para :=  201, textSha := 0x1ef47ab3a11a4386d055959876badcefde47d9d652028b2aba1a58643494aba4 }, -- Art. 317(2^1)
  { art := 31700, para :=  300, textSha := 0x0b0368bbbb4c2d6d26fef919206716fad15b8f9d3146a925de2dae48020e3863 }, -- Art. 317(3)
  { art := 31700, para :=  400, textSha := 0x3a2a07ae2c64f4e73ba19e0f9811d6a224c1e27774817b44432520f0c61e9624 }, -- Art. 317(4)
  { art := 31700, para :=  500, textSha := 0xc4716c486cd531b9043bb813a19504a3545745e7c350d7b6705065cea0feba89 }, -- Art. 317(5)
  { art := 31700, para :=  600, textSha := 0x8ab0fc5f68d0f7fc7834b623007677d889149459c3a63be56c7d52fe410465a1 }, -- Art. 317(6)
  { art := 31700, para :=  700, textSha := 0xbe8e0919d8f26919b90690a2d0ab9710b6b8034c194ec72b54da9588d5d1f46a }, -- Art. 317(7)
  { art := 31700, para :=  800, textSha := 0xa2dcc1bb8e97df6182418e32dfa0b9b46ea84861beefcaca81de2150f5294f5b }, -- Art. 317(8)
  { art := 31700, para :=  900, textSha := 0xb1083650a19ac47c8ca9b58ff92662e71fa9e65fc6bad2d701cd491f9aa1f4a5 }, -- Art. 317(9)
  { art := 31700, para := 1000, textSha := 0x1b56fde4bd5d9f87c1ce9b05ae33a1026a6794486730b89205ce94b05992f5dd }, -- Art. 317(10)
  { art := 31700, para := 1100, textSha := 0x717efc2a987179b36d8e220ee02253fd608dd580c7f740d7a5faf4fc37d7443d }, -- Art. 317(11)
  -- Art. 319 (38 active nodes)
  { art := 31900, para :=  100, textSha := 0x1113560f2b3cc0080ad4eaaf1380253208f6b923a7dc037e30b07b112d7e9929 }, -- Art. 319(1)
  { art := 31900, para :=  101, textSha := 0xccfbed919d187e4f24203466d09a6fb0583e91b9afbf116acd5fb7e725d01811 }, -- Art. 319(1^1)
  { art := 31900, para :=  200, textSha := 0x7d63e59c1719952eef100121a1b1f2c59acc3967ced5b2ec5e6a66f4a103a270 }, -- Art. 319(2)
  { art := 31900, para :=  300, textSha := 0xa5936a8a59898fc5675eced6d6c976128f151ff9e245d9ca72d8dde4b6de6eba }, -- Art. 319(3)
  { art := 31900, para :=  400, textSha := 0x9f0b1e99f8eca24298ddb51bf3a9d7c4239692cd753777d73c124b379eeb3ac1 }, -- Art. 319(4)
  { art := 31900, para :=  500, textSha := 0x09a4647fef329288d17aa68eb06526b6e0645f68cd56f549bdb2bd2a56c9ee6b }, -- Art. 319(5)
  { art := 31900, para :=  600, textSha := 0xea58efedc260ac72438f4da270907c0b527251138ce81ffe9d66bda699c07b94 }, -- Art. 319(6)
  { art := 31900, para :=  700, textSha := 0xa7bc97ef84b61f5dcf4293fdc1f17a741bc189e9eafff8fedf5ba52c34498248 }, -- Art. 319(7)
  { art := 31900, para :=  800, textSha := 0xcdae699ae9c96046ac3f82cd0d50d218188c3da3b51aaaec9410883e8bba566b }, -- Art. 319(8)
  { art := 31900, para :=  900, textSha := 0xefaab57b93ed070880207a979d654e30c1719c116ee435683bbbe4c74f4a0f59 }, -- Art. 319(9)
  { art := 31900, para := 1000, textSha := 0x5d7a48a8a8fa01af412bfcd3fccc8322c69b2c248a0341014487d6a3235d7036 }, -- Art. 319(10)
  { art := 31900, para := 1100, textSha := 0x704f5d574b297aee3e420f5ea1d1d3c51fb1aba25ea1aa85d54eff8e12c7b4ff }, -- Art. 319(11)
  { art := 31900, para := 1200, textSha := 0xa496a0ec8aff9659ee1dae3a557ab7eaca1dbe0bcdd71b11d0bd6aaec4d32b49 }, -- Art. 319(12)
  { art := 31900, para := 1300, textSha := 0xafcba4917e816cf6ff3e0e001715f20eadc8c827d9d0e2d301556e2a6ed34259 }, -- Art. 319(13)
  { art := 31900, para := 1400, textSha := 0xd7e3ac8fd95adba5126144f73e6e6bed8e0e4241798bb5f04bbeac617d558778 }, -- Art. 319(14)
  { art := 31900, para := 1500, textSha := 0xe62213147dd1710f6a8dbba97e7c73588667bbc82c115dec13ec8516df72d63c }, -- Art. 319(15)
  { art := 31900, para := 1600, textSha := 0xd026a31e92f28db7be02ce5a988e2c6e0cb080087ceebbee3eddf27aefbbf672 }, -- Art. 319(16)
  { art := 31900, para := 1700, textSha := 0xe5c64d91457017649ccdc5f03931a62466e86fc27a366c3e56f18afce04758de }, -- Art. 319(17)
  { art := 31900, para := 1800, textSha := 0x0cfda10f7df21cdf07bea052738fdf0685da9ebacd96d6362167818e4b2039ec }, -- Art. 319(18)
  { art := 31900, para := 1900, textSha := 0xcb08a412cd621c3fc3b476fa9bdb0140c83ce4d6aaee8c311963f5f00c260283 }, -- Art. 319(19)
  { art := 31900, para := 2000, textSha := 0x77fc18fde2e34ca6a1a646fa81cf0fd933f9d1bf4c7fbdf19ae6ea73162b5b08 }, -- Art. 319(20)
  { art := 31900, para := 2100, textSha := 0x6b3adc300ab559f212b60f8c15867a26580acdda71ab0ed27bc4761b02faee4c }, -- Art. 319(21)
  { art := 31900, para := 2200, textSha := 0xc9ee3d2bc278aa1f4c7dbc643913d7dbb81f98b354cc9e2ff4b761336d48d88f }, -- Art. 319(22)
  { art := 31900, para := 2300, textSha := 0xb50aa25895ebc589e48692659f94f0d42601474ae0c036fb4d5f4b2f9d7d717a }, -- Art. 319(23)
  { art := 31900, para := 2400, textSha := 0xd8e13adb7cb0da4ce06f386390333b5d08baedb13a9442d295c4c88ec31c560e }, -- Art. 319(24)
  { art := 31900, para := 2500, textSha := 0xa4e9ecc97f0b3bfc37a1024418557ce68c084e316f526130f9dfc6d6932f38a6 }, -- Art. 319(25)
  { art := 31900, para := 2600, textSha := 0xf5b9b2c57e93d9ef28c2fe5d2180336ad15827c2b821a039fc68cfdf9780a3f3 }, -- Art. 319(26)
  { art := 31900, para := 2700, textSha := 0xabce79720a02b06680379d1733ecbfa3f143f56dc8775280fa8fb867cdd58205 }, -- Art. 319(27)
  { art := 31900, para := 2800, textSha := 0x11dc5f24c4cd6063b41451aed778a6d73b460d796a2c69b3d9d09596d6fc8350 }, -- Art. 319(28)
  { art := 31900, para := 2900, textSha := 0x0adce2c3e49205e36eea635cdd4d156b6634bbb1b10a1b5642c842e9a38eb3b6 }, -- Art. 319(29)
  { art := 31900, para := 3000, textSha := 0xe913029c477235ec563c70db54e1801838f4ccaf33e71a8023a7a2534ef9c600 }, -- Art. 319(30)
  { art := 31900, para := 3100, textSha := 0x96795370f16ae255891f80f6e8faa7b43fd68de59997ab3ffcaea5c9ef0a5a44 }, -- Art. 319(31)
  { art := 31900, para := 3200, textSha := 0x8d3c6ee22fab4a5313d62e2267f4d6ea0c5a3f7d8e7f330b355def24d169a152 }, -- Art. 319(32)
  { art := 31900, para := 3300, textSha := 0xd742321204b249e1d7405a35089f4b9968f5d778c28f07497752ac9c63694899 }, -- Art. 319(33)
  { art := 31900, para := 3400, textSha := 0xbe84050c350fe67649f12910f8a3658bbe22e7c82235c03603df48515e379240 }, -- Art. 319(34)
  { art := 31900, para := 3500, textSha := 0xc39d2bfbba2fd829084e32c3041a9fe638dda46619f71f377c97eba7f6fbae57 }, -- Art. 319(35)
  { art := 31900, para := 3600, textSha := 0x6a448d23073bdad685ebca11753db28844f94845c9e7e1af28261fb7ce6db261 }, -- Art. 319(36)
  { art := 31900, para := 3700, textSha := 0x2c468b1db5af5179756ec35615fbe61ba36f207b1e425bb2fcf17decc6a0834b }, -- Art. 319(37)
  -- Part B: All 126 missing active nodes of the 17 other Title VII articles
  -- Art. 268 (5 missing active nodes)
  { art := 26800, para :=  500, textSha := 0x26d181a0be750ef75de15012085ecdc5b27832a0fef4dc226bb81ac428c1adb9 }, -- Art. 268(5)
  { art := 26800, para :=  600, textSha := 0xef1d00b30f01f97d3dff10ada2e58bed1400fba481354918f1eef80134c03c7d }, -- Art. 268(6)
  { art := 26800, para :=  700, textSha := 0x4dcab0cac9abec312c7f28ddc4d92c5cb8e1123428e34573c65749567508575e }, -- Art. 268(7)
  { art := 26800, para :=  800, textSha := 0x67717956105629727d9732c241f17299d4820ee34b864843733f7f50e506ca0c }, -- Art. 268(8)
  { art := 26800, para := 1000, textSha := 0x2ececcab683ce4351d3d4397ec2a45f027cd344d5ee3b020ba8fbb6f995b5c61 }, -- Art. 268(10)
  -- Art. 270 (15 missing active nodes)
  { art := 27000, para :=  100, textSha := 0xfdd7ffa47aff4bf2d613a83c2bafafdef7b1a5a880c80c1573fc40f78e0d369c }, -- Art. 270(1)
  { art := 27000, para :=  101, textSha := 0x715a886bb17fe7ea2fec312b835797f132bb57523f8f45e0f8afff831bd565c2 }, -- Art. 270(1^1)
  { art := 27000, para :=  200, textSha := 0xcaa0b3d87ffbbfab0f25cc7d0e5b2b5b1b38f82379f5fc15b0134eb1de182828 }, -- Art. 270(2)
  { art := 27000, para :=  300, textSha := 0xdee2e3458b39c8237ec5b2df0f74a4d770ec61ef1b8bd6485f6661ce223b2dc2 }, -- Art. 270(3)
  { art := 27000, para :=  400, textSha := 0xf90724ebd0b94556b776468628728db0bc95cbad1dea8d9776f586944e196cb9 }, -- Art. 270(4)
  { art := 27000, para :=  500, textSha := 0xb57dfb9c463b057575883d4e5d0b2f7f8f2a15a4f0985adc2198ac69db202541 }, -- Art. 270(5)
  { art := 27000, para :=  600, textSha := 0xcbe626a59bfa8d57c9ae2c16d2ebf62002465a1acb2df119486db777ec3e79d2 }, -- Art. 270(6)
  { art := 27000, para :=  700, textSha := 0x874888f3f0a142d2cddc5022df716be86f8dafb6147f94135ab34fdd309e3053 }, -- Art. 270(7)
  { art := 27000, para :=  800, textSha := 0xf8a76e291eb7cddadc9e7b1fb4513c533dc37aeb140bc21ae70403377ed4d5ef }, -- Art. 270(8)
  { art := 27000, para :=  900, textSha := 0xfae28b77902035f044631a01cc792c310359ecfa5cc2c69a6ec3a2842ed22aa0 }, -- Art. 270(9)
  { art := 27000, para := 1000, textSha := 0xb88413710522160e683ad46074fd2c715d77ae2ae5857939132b9cd0d73075d0 }, -- Art. 270(10)
  { art := 27000, para := 1100, textSha := 0xc0f9df71b786de43dcdf82f47c7b3cb4b1994337475e08dcd96ffe3323c4d654 }, -- Art. 270(11)
  { art := 27000, para := 1200, textSha := 0xcd09d55c63fa99eeb2d4d1e612f1aa2ca351a57df8aac0232572bb091b0ba863 }, -- Art. 270(12)
  { art := 27000, para := 1300, textSha := 0xd079beb7bcc89732be86e1f8496165ff4cf24f98a34a2553b4c2bfd7c7337c85 }, -- Art. 270(13)
  { art := 27000, para := 1400, textSha := 0x25f5b57a2bfcf49647014e8b455ed978d46e30464ef19a1109d9edc447d38b7b }, -- Art. 270(14)
  -- Art. 275 (5 missing active nodes)
  { art := 27500, para :=  100, textSha := 0x8ffc8110a8ad56490d39da131ceb0f932071573f2f007accd0b52eab6b31a43f }, -- Art. 275(1)
  { art := 27500, para :=  900, textSha := 0x7ea4fa7ceaba62c4b02efd21011b711caeedc4f0b238a5502ef0d804144fba53 }, -- Art. 275(9)
  { art := 27500, para := 1000, textSha := 0xc9ab1e34e18598353b7dc78a734da9b58b9a29447c12c32e8273eab463f7c64a }, -- Art. 275(10)
  { art := 27500, para := 1100, textSha := 0x73f8a21780f5d80e083fd9286ba09b7cc7912f1a2c2186d79245653c152afad2 }, -- Art. 275(11)
  { art := 27500, para := 1200, textSha := 0xba3d3e619bce33182b44555e2dbe6bd8b2f418275038569031693e26a1e241e6 }, -- Art. 275(12)
  -- Art. 281 (10 missing active nodes)
  { art := 28100, para :=  200, textSha := 0xf9724ed5156bea16ffc054f274ab510f81856d455673a5496c8be8cea0df9728 }, -- Art. 281(2)
  { art := 28100, para :=  300, textSha := 0x93d44707db83c05ea174bbf10dafe21c4b90c7ebe2646d82960aa2c775627718 }, -- Art. 281(3)
  { art := 28100, para :=  400, textSha := 0x8449210dc8f3a3f676e542e21e683be9da9b92bdb31bc6d6e97e96cdb1ff46b2 }, -- Art. 281(4)
  { art := 28100, para :=  500, textSha := 0xc1464d0c446c3acc7af0e60b82b2ec93d5797a64a09b94ff68c16973f1272df4 }, -- Art. 281(5)
  { art := 28100, para :=  600, textSha := 0x1b7fbd118fd56a425f703e16862f51f89c11c0cfd56779c201f86214729318c4 }, -- Art. 281(6)
  { art := 28100, para :=  700, textSha := 0xdac09a2b41e2efa63f83de92b645cc2ca07e6e22c725b06cd6de5b25906c34d0 }, -- Art. 281(7)
  { art := 28100, para :=  800, textSha := 0x7afbf3680471b4b329c03d3bef5449367c938c927a9bece32dce3a9bc53058e2 }, -- Art. 281(8)
  { art := 28100, para := 1000, textSha := 0xdf2e34f145a5c5c31447788674838510327aba6e7be7d8fe4ff2a995f88e2bb8 }, -- Art. 281(10)
  { art := 28100, para := 1100, textSha := 0x81191dd77a63b2c4d938c3f4b9bfe02996f5ffe5005fa5e54ada7048e3ee8fee }, -- Art. 281(11)
  { art := 28100, para := 1200, textSha := 0x8e5813955e2e5176557daafaca1af832fbfd09cf189c543d878500a9198eef90 }, -- Art. 281(12)
  -- Art. 282 (3 missing active nodes)
  { art := 28200, para :=  700, textSha := 0x6ba960309eb64de59e652aa0a9491069a9b69daa2f46751a94ca5288e5682250 }, -- Art. 282(7)
  { art := 28200, para := 1000, textSha := 0x69f5d9e29f0a61ea9d274fe58942897cfeb1b230627344bc2478152908f58cc5 }, -- Art. 282(10)
  { art := 28200, para := 1100, textSha := 0x641b6e413de3f57e69e59c741a7e33da8a412cee583e80110202cb94327d54a8 }, -- Art. 282(11)
  -- Art. 291 (7 missing active nodes)
  { art := 29100, para :=  302, textSha := 0xcaeecaaefcc4ee746a05d2d8dad3a894479882f3106ae1ad65f6a0fd75095c42 }, -- Art. 291(3^2)
  { art := 29100, para :=  303, textSha := 0x1f75e079c85a9509d8d303b9e63a03e144bbeb89a2da09b77e4c136a24501f6d }, -- Art. 291(3^3)
  { art := 29100, para :=  304, textSha := 0xd10e217ed27b5da10a251554631667fbecca1e52614e84413a85ce791c02e501 }, -- Art. 291(3^4)
  { art := 29100, para :=  305, textSha := 0xa7aee51e84f2a92fec51d35a950fb6031a6c5b111711bbb85cc1214a4f56d04a }, -- Art. 291(3^5)
  { art := 29100, para :=  308, textSha := 0xb5e2dee06a3b3ec142b7ff0674fdd072aaf2b8049987c7d93355281b876bae90 }, -- Art. 291(3^8)
  { art := 29100, para :=  700, textSha := 0x29f68de7abd2f2dea7cec546ee7069b01ffd3d14e2f2b01a18a6f79fce6a9a23 }, -- Art. 291(7)
  { art := 29100, para :=  800, textSha := 0xdb5cdc754242b01109e6ae394d4fe1fe88b66a5fcdd54210a2f89e5633b45591 }, -- Art. 291(8)
  -- Art. 294 (3 missing active nodes)
  { art := 29400, para :=  101, textSha := 0x5328e1cdda1e45fd66abda93ae9f65a561e34f9b02abb3baf3a3ff9a9a357415 }, -- Art. 294(1^1)
  { art := 29400, para :=  400, textSha := 0x07806daf1507b1faca06430bb45f5feca9cd9fc3c7952ed0cd5c3d49743bd728 }, -- Art. 294(4)
  { art := 29400, para :=  500, textSha := 0x392a1499d5f58031d16a578d7503127b8f3abb32a429aae7714be692517c31f1 }, -- Art. 294(5)
  -- Art. 297 (3 missing active nodes)
  { art := 29700, para :=  500, textSha := 0xf5873ca987efd4d1615c4014cd9cdf34cbd3504f6f723dfd90d59ac658d2bbff }, -- Art. 297(5)
  { art := 29700, para :=  600, textSha := 0x404268b13cd0e568750f9a04f54663f4b93b6c4ab1a6427886f1818aa72ca375 }, -- Art. 297(6)
  { art := 29700, para :=  800, textSha := 0xc76faa55b7109d8d0c24a6571f281e0d140b67f81111dfe4b5104a0a664a5c28 }, -- Art. 297(8)
  -- Art. 300 (11 missing active nodes)
  { art := 30000, para :=  100, textSha := 0xd2c46eb58e1e0f0d1237f43e04427ff364ec8d3d23233fb16ba570c069cb5f4d }, -- Art. 300(1)
  { art := 30000, para :=  200, textSha := 0x96af716433e472703d2806f78a4e6d32b6a5736ce92c81c2e35a5d0d106834f8 }, -- Art. 300(2)
  { art := 30000, para :=  900, textSha := 0xb535d9340ccd12b2200d350225050d4e3218d471806fddb127f58caf52f5e521 }, -- Art. 300(9)
  { art := 30000, para := 1100, textSha := 0x6b36023fed7dabdc95ed70e7941c49b26b9101cff1a09f31dde8863044bfd1d3 }, -- Art. 300(11)
  { art := 30000, para := 1200, textSha := 0xe4e191133080df80411401c1e000ebf9785bf6c44142963ac5b714073d46a1db }, -- Art. 300(12)
  { art := 30000, para := 1300, textSha := 0x7bd6ea37ac25c950e5db9f7184b726e1a80939e3ddff201297d675e5b023390a }, -- Art. 300(13)
  { art := 30000, para := 1600, textSha := 0x69d9d4b82dbafd1306d11c081084d945a228aebd41c40c6b3f708c0de932bd37 }, -- Art. 300(16)
  { art := 30000, para := 1700, textSha := 0xaa8f2c8b3cdf936eef2f0ee812d94e4fadfa78c6a07b570b197d93410f43fb08 }, -- Art. 300(17)
  { art := 30000, para := 1800, textSha := 0x0f969d82c918666ee567a43cf244a5a6dc60d99c7464652eb45fcf72aea19ea7 }, -- Art. 300(18)
  { art := 30000, para := 1900, textSha := 0xd247cfcf6397eb56d7d63a9b914fbfd9e2e4999055db6e8c3d3ecd5a9ba0d738 }, -- Art. 300(19)
  { art := 30000, para := 2000, textSha := 0xf33a0112dc8050d7e5cacff2462034de64c6c2d746dd46592c3b9460823ccfc2 }, -- Art. 300(20)
  -- Art. 303 (10 missing active nodes)
  { art := 30300, para :=  100, textSha := 0x22f93d81e17664ce4eb9a5baa76037645eb86e4d1e381a850e5dab6df4fb312b }, -- Art. 303(1)
  { art := 30300, para :=  200, textSha := 0x23daf52cad6e0758a1d75a781e1c5fe8c64e043fea2086d43614f1e2aa1ca44c }, -- Art. 303(2)
  { art := 30300, para :=  300, textSha := 0xafa8fcc0c6121d04ab6a388b6c0832ed348469a53e9ee545f0bcd945b8a51cc5 }, -- Art. 303(3)
  { art := 30300, para :=  400, textSha := 0xba2f8227f8d109b6afaac09306438cdb9f201b30bad6167cad4e1b4d028a5936 }, -- Art. 303(4)
  { art := 30300, para :=  500, textSha := 0x420eec772b955d6c2f144dd7bba41d31c0596d8697af5b6c3c4ea76033ffb59c }, -- Art. 303(5)
  { art := 30300, para :=  800, textSha := 0x722b30f08d6e4547c160166302ccd29843ba7ba119515bf3b2dea429c43b0aaa }, -- Art. 303(8)
  { art := 30300, para :=  900, textSha := 0x0fcb66d6525f6006719d672f39b432a9fa13ef8bb10e341367b6e236ab445cbc }, -- Art. 303(9)
  { art := 30300, para := 1000, textSha := 0x2f9b6d466d3bf74cfc9bff7bb602801185a960649796166b4cdf4110f62bf7a5 }, -- Art. 303(10)
  { art := 30300, para := 1100, textSha := 0x4d52355901229a4b0d91b75e3249696174085854e00cf711f638bdeceb204054 }, -- Art. 303(11)
  { art := 30300, para := 1200, textSha := 0x42e5052cda3acf8e3e6f223d14e37e91153aecc3a57ba88bd92a65dbf9b85696 }, -- Art. 303(12)
  -- Art. 307 (4 missing active nodes)
  { art := 30700, para :=  300, textSha := 0x48bfd64c93900ac562d28bfb1fbab237bdcb4c22f4c2c0dd1f0a1ec539676a55 }, -- Art. 307(3)
  { art := 30700, para :=  400, textSha := 0xcf3234cf7b8105a28946b4d0525505d59287a33b5b7cf79f8058fda2c846c85a }, -- Art. 307(4)
  { art := 30700, para :=  500, textSha := 0x25198227722bc49c5bec84091ce213fc187fefbc04ea71d0d5a5d285ce7d01cf }, -- Art. 307(5)
  { art := 30700, para :=  700, textSha := 0xd3dd061769ce2ea11c9896339466a436144c210bc699e9bcd1694ed2874e64ee }, -- Art. 307(7)
  -- Art. 310 (10 missing active nodes)
  { art := 31000, para :=  400, textSha := 0x8fc07a63778f622b483d94f5f399bb7a230ea6bad9fec537cf4c622d6d583271 }, -- Art. 310(4)
  { art := 31000, para :=  500, textSha := 0x2eeb5b29ae1b6a5846739a88f9867ea8aea71f2ea7a07535124a05dc02522d3f }, -- Art. 310(5)
  { art := 31000, para :=  601, textSha := 0x197972377d4bf3c8de5fa36b22776e0b384cbe0b5ae577a778232747a55dceee }, -- Art. 310(6^1)
  { art := 31000, para :=  602, textSha := 0xe75d3cd7c49c0a8b59b21a8cdd438dab971de47ce7bdd555e02afa5440d2ea6f }, -- Art. 310(6^2)
  { art := 31000, para :=  603, textSha := 0x253b1cd0e203bac32c1f6f3d086ca610c70f8e931267067886b3cfe41134d45b }, -- Art. 310(6^3)
  { art := 31000, para :=  700, textSha := 0x79954e10e707e3efaeefebe425c330794f516961d5aca027a887e2510ddb123c }, -- Art. 310(7)
  { art := 31000, para :=  800, textSha := 0x225816f1b91679050cd576ef10960c2669342687187f02e7e400183664a93a41 }, -- Art. 310(8)
  { art := 31000, para :=  900, textSha := 0x0f096e4ae01be0357468edbe743852f66757c79705d8e04f5af51dffda2501ad }, -- Art. 310(9)
  { art := 31000, para := 1000, textSha := 0xb0b463131955cf0887bfe46faa837a20f55c2d5324382e6ab545f6872ec52d34 }, -- Art. 310(10)
  { art := 31000, para := 1100, textSha := 0x9d2c16072bc1416c33d358dd2251bdf96c9b474fcf4434900d0b9c53176aaac7 }, -- Art. 310(11)
  -- Art. 310^2 (6 missing active nodes)
  { art := 31002, para :=  300, textSha := 0xedbc16de16f79f51177ace3ff48a1b5813974e8a1f52e2b48946ca5e450a4bcb }, -- Art. 310^2(3)
  { art := 31002, para :=  400, textSha := 0x90c6568aa06149d465521fb7e6d85b969d3172b4bf02c357fd4faa6171691a77 }, -- Art. 310^2(4)
  { art := 31002, para :=  500, textSha := 0xe059237e24abf98f2bb572788d2e459d86d6c2cd03f448bd6d6a1944c1e018eb }, -- Art. 310^2(5)
  { art := 31002, para :=  600, textSha := 0x85401d3d3dd22e86e84bfa58c49d320b8dd47aa3dcd3b1c7e088cadfb22712df }, -- Art. 310^2(6)
  { art := 31002, para :=  700, textSha := 0x28902311220e73924d2361fedc2cf6c326f000667f256b27bbe40e58346755a1 }, -- Art. 310^2(7)
  { art := 31002, para :=  800, textSha := 0xccf09ab5688caaaea0506f3cf1ba42205794b07c44b79c566a066dd55838c042 }, -- Art. 310^2(8)
  -- Art. 316 (18 missing active nodes)
  { art := 31600, para :=  201, textSha := 0x23af76651e396bd31ae817af22a7a34f02b5c23b0c909f4cc92d4ad6cc3422c6 }, -- Art. 316(2^1)
  { art := 31600, para :=  202, textSha := 0xd60c3d7de1e9556f208ccaafc5ee7c655d9a36cef5d054b3adc7ed7ddccab078 }, -- Art. 316(2^2)
  { art := 31600, para :=  300, textSha := 0x461f28e08549c0c5cd0ec699f25c175ad76fee555bf1237db2e2eaccb8a45d99 }, -- Art. 316(3)
  { art := 31600, para :=  500, textSha := 0x9bc7d7aa34a153f85f7f1ae97e9f780b361c02689615b18904561c50b07b6779 }, -- Art. 316(5)
  { art := 31600, para :=  600, textSha := 0x3069c90cfd21c1cfea1826f1ccd6ce9629fd3409150d33da1a4233794f1e8deb }, -- Art. 316(6)
  { art := 31600, para :=  700, textSha := 0xa6cea49ba8aebe3a2797198c91e7cf8dffeba78237f7d37bb5c0f53986a0d9cb }, -- Art. 316(7)
  { art := 31600, para :=  800, textSha := 0xd3712728a9c4bdef53dd0db6cde6958742703182333f1808338297afa3c1ef07 }, -- Art. 316(8)
  { art := 31600, para :=  900, textSha := 0x85c7739c5a8b47708f3173b22010a41054880a680345039fe445e732ebbdc63b }, -- Art. 316(9)
  { art := 31600, para := 1000, textSha := 0xae6f245e21149c062c6b7be219073888f1ef8b4450ffb876ae0cceffb4933c5b }, -- Art. 316(10)
  { art := 31600, para := 1100, textSha := 0xbeedae0c9f21ac33f487a63b96edaaf780a9eab19628c5428255f64005336ed2 }, -- Art. 316(11)
  { art := 31600, para := 1200, textSha := 0x5ad9ebc86063daf54a12d4980e486427d4cf33baeb7614a9c70489e6d0bd3fc7 }, -- Art. 316(12)
  { art := 31600, para := 1300, textSha := 0xf1c5a8fd4b128799b0dca6e39972564d8f52a6441d3700d0106ec7956e7265e9 }, -- Art. 316(13)
  { art := 31600, para := 1400, textSha := 0x4ace72489261487ca1e5f10dafad6ab3dbfd26feeb0bf12fed86f736655c0878 }, -- Art. 316(14)
  { art := 31600, para := 1500, textSha := 0xc7ef43f200e8c27ef4255ba3bc2226c4c488ee6d7f20c1124ff4c2e755196465 }, -- Art. 316(15)
  { art := 31600, para := 1600, textSha := 0x9e57b7ce67757bd90cb3172596fc0f0c910ed8266c2050508d79f81ce1b27291 }, -- Art. 316(16)
  { art := 31600, para := 1700, textSha := 0x6aca126731c09e39afc7fc02381be5e4b2c9cc5d653becf5282786592a10e86d }, -- Art. 316(17)
  { art := 31600, para := 1800, textSha := 0xf79a4e5f87af327f354a0367d8f4ee0414415f4aedc1f8e2c41a0b349108e3a7 }, -- Art. 316(18)
  { art := 31600, para := 2000, textSha := 0x66779443e10dd2a22a70633b06489d30d04f9d98b43ef403f3d932d80fca43fe }, -- Art. 316(20)
  -- Art. 322 (4 missing active nodes)
  { art := 32200, para :=  400, textSha := 0xc5c7bb3d5646bf3935e042c5f00cfc82b46933073ba57de642eb56d6797d1aef }, -- Art. 322(4)
  { art := 32200, para :=  500, textSha := 0x09d9969e004af4bebb52b5fa5bbb6bf36af80374ecc66a9d7e2b82939b25f5d3 }, -- Art. 322(5)
  { art := 32200, para :=  600, textSha := 0x21822ccb8b725e9af7f1246dd6484ca5f240e94085b0dcad507f70e93a148b9f }, -- Art. 322(6)
  { art := 32200, para :=  900, textSha := 0xd668ff1bcce89c06f3a46654b564e4ba95d6b5d6a99e47bbb50b9ec2382ce299 }, -- Art. 322(9)
  -- Art. 325 (6 missing active nodes)
  { art := 32500, para :=  101, textSha := 0x845562a81639b5c9b289f9ceef2a0e686a0a73267dddf0cc484fa487613c6eb7 }, -- Art. 325(1^1)
  { art := 32500, para :=  102, textSha := 0x9613154c6c47add9ff7f93a897398cb9e0537979dbe1f6c0682aec5a5c95247a }, -- Art. 325(1^2)
  { art := 32500, para :=  200, textSha := 0x5087dbf75cd83931237841873808615e761f2aebd542212af28757abdbc0ed43 }, -- Art. 325(2)
  { art := 32500, para :=  201, textSha := 0x347d83c9641a91523d42ea9b965f85034c9ef1e30083a3b2b782ad21dc4c33a0 }, -- Art. 325(2^1)
  { art := 32500, para :=  300, textSha := 0x5d91fba28dbc90a882b3e958f93525a2e6577e11afbcfbbe178b9dfc064b1fae }, -- Art. 325(3)
  { art := 32500, para :=  400, textSha := 0xab2b181f408675ac57328aa337d020bc211053f48d46de87f5ea7b78abafbd1f }, -- Art. 325(4)
  -- Art. 326 (6 missing active nodes)
  { art := 32600, para :=  300, textSha := 0x77070a0be7d97a2901fc37b339ca5c4f55c7e5e59ad5effc39af12349af5fa01 }, -- Art. 326(3)
  { art := 32600, para :=  400, textSha := 0x782f2fcbeb9cc9a5f1d6f22f659edbb1d8a2901e759efdd8499046ffcd9a3882 }, -- Art. 326(4)
  { art := 32600, para :=  401, textSha := 0x521e64c10eee53b2c09edf9677f28befd7aec21455fa0b98e52bac01f2c20281 }, -- Art. 326(4^1)
  { art := 32600, para :=  500, textSha := 0xe2059e6a06b272113089229ff4af6b575b41f95eb0fef0c22ddb42d19473d6ad }, -- Art. 326(5)
  { art := 32600, para :=  600, textSha := 0x541f25a5fc02234cd04d987562ea5cd9cd8c199f9f52b7d147b2a927aea07bb6 }, -- Art. 326(6)
  { art := 32600, para :=  700, textSha := 0x652a00803b58da0187f4f66d7c911aaa9fe1e8b490325e815af1b04015757257 }  -- Art. 326(7)
]

/-- Exact count of pinned active Title VII residual statutory nodes (151 + 126 = 277). -/
theorem vatResidual_specA_cites_count : vatResidual_specA_cites.length = 277 := by
  decide +kernel

/-- Legislative CI freshness proof: every one of the 277 pinned citations is live, unrepealed,
    non-eliminated, and byte-identical (after `normalize_v1`) to `T08.tree`, with zero duplicate keys. -/
theorem vatResidual_specA_cites_fresh :
    vatResidual_specA_cites.all (citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    uniqueCiteKeys (vatResidual_specA_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned Title VII SHA-256 digest immediately fails `citeFresh`. -/
theorem vatResidual_specA_cites_catches_mutation :
    citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 31001, para := 100, textSha := 123456789 } = false := by
  decide +kernel

/-- Negative control 2: mutating a whole-article citation (`Art. 296`) immediately fails `citeFresh`. -/
theorem vatResidual_specA_cites_catches_whole_art_mutation :
    citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 29600, para := 0, textSha := 987654321 } = false := by
  decide +kernel

/-!
## 2. Calendar Helpers, Exact `Rat` Arithmetic, FX Conversion & Temporal VAT Rates (`Art. 291`)
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Non-negative clamp for exact rational values. -/
def ratNonNeg (a : Rat) : Rat :=
  ratMax 0 a

/-- Structured calendar date `(year, month, day)` for deadline & month-boundary calculations. -/
structure CalDate where
  year : Int
  month : Nat
  day : Nat
deriving DecidableEq, Repr

/-- Convert a `CalDate` to a civil `Day` count using `RoFiscal.Core.ymd`. -/
def CalDate.toDay (d : CalDate) : Day :=
  ymd d.year d.month d.day

/-- Advance a `(year, month)` pair by `delta` calendar months (`month` in `1..12`). -/
def addYearMonths (y : Int) (m : Nat) (delta : Nat) : Int × Nat :=
  let m0 : Nat := if m ≥ 1 then m - 1 else 0
  let total : Nat := m0 + delta
  (y + (total / 12 : Nat), (total % 12) + 1)

/-- Add `months` calendar months to a `CalDate`, clamping day to `daysInMonth` of the target month. -/
def addCalendarMonths (d : CalDate) (months : Nat) : CalDate :=
  let (y', m') := addYearMonths d.year d.month months
  let maxD := daysInMonth y' m'
  { year := y', month := m', day := if d.day ≤ maxD then d.day else maxD }

/-- 15th day of the calendar month following `(year, month)` (`Arts. 283(1), 284(2), 319(3),(15),(16)`). -/
def fifteenthOfNextMonth (y : Int) (m : Nat) : CalDate :=
  let (y', m') := addYearMonths y m 1
  { year := y', month := m', day := 15 }

/-- 25th day of the calendar month following `(year, month)` (`Arts. 310(7), 316(13), 325(2)`). -/
def twentyFifthOfNextMonth (y : Int) (m : Nat) : CalDate :=
  let (y', m') := addYearMonths y m 1
  { year := y', month := m', day := 25 }

/-- Last calendar day of `(year, month)` (`Art. 281(11)` continuous IC supplies; `Art. 310^1(13)`). -/
def endOfMonth (y : Int) (m : Nat) : CalDate :=
  { year := y, month := m, day := daysInMonth y m }

/-- End of the calendar year (`31 December`, `Art. 281(10)`, `Art. 315^5(4)`). -/
def endOfYear (y : Int) : CalDate :=
  { year := y, month := 12, day := 31 }

/-- Last calendar day of the month following calendar quarter `q ∈ {1,2,3,4}` (`Art. 310^1(13)`). -/
def endOfMonthAfterQuarter (y : Int) (q : Nat) : CalDate :=
  match q with
  | 1 => endOfMonth y 4
  | 2 => endOfMonth y 7
  | 3 => endOfMonth y 10
  | _ => endOfMonth (y + 1) 1

/-- Convert minor-unit foreign currency amount (`cents`) at 4-decimal FX rate (`ron4` = RON * 10,000)
    to exact RON bani (`Rat`): `cents * (ron4 / 10000)`. -/
def fxConvertBani (foreignMinor : Int) (rateRon4 : Nat) : Rat :=
  (foreignMinor : Rat) * ((rateRon4 : Rat) / 10000)

/-- Convert whole EUR units (`eur`) at 4-decimal FX rate (`ron4`) to exact RON bani (`Rat`). -/
def eurWholeToRonBani (eur : Int) (rateRon4 : Nat) : Rat :=
  fxConvertBani (eur * 100) rateRon4

/-- Cross-conversion between two non-EUR currencies via ECB EUR rates (`Art. 290(2)`):
    `amountMinor * (ronPerEur4 / foreignPerEur4)`. -/
def ecbCrossConvertBani (foreignMinor : Int) (ronPerEur4 : Nat) (foreignPerEur4 : Nat) :
    Option Rat :=
  if foreignPerEur4 == 0 then none
  else some ((foreignMinor : Rat) * ((ronPerEur4 : Rat) / (foreignPerEur4 : Rat)))

/-- Standard Romanian statutory VAT rate by civil date (`Art. 291(1)`, incl. Legea 141/2025 from 2025-08-01).
    24% (≤ 2015-12-31), 20% (2016), 19% (2017-01-01 .. 2025-07-31), 21% (≥ 2025-08-01). -/
def standardVatRateOn (d : Day) : Rate :=
  if d < ymd 2016 1 1 then { num := 24, den := 100, den_pos := by omega }
  else if d < ymd 2017 1 1 then { num := 20, den := 100, den_pos := by omega }
  else if d < ymd 2025 8 1 then { num := 19, den := 100, den_pos := by omega }
  else { num := 21, den := 100, den_pos := by omega }

/-- Primary reduced VAT rate by civil date (`Art. 291(2)`): 9% before 2025-08-01, 11% from 2025-08-01. -/
def reducedVatRateOn (d : Day) : Rate :=
  if d < ymd 2025 8 1 then { num := 9, den := 100, den_pos := by omega }
  else { num := 11, den := 100, den_pos := by omega }

/-- Cold season check (`Art. 291(3^2)`): 5-month period from November 1 to March 31 inclusive. -/
def isColdSeason (d : CalDate) : Bool :=
  d.month == 11 || d.month == 12 || d.month == 1 || d.month == 2 || d.month == 3

/-- Reduced-rate sunset eligibility (`Art. 291(3^3)` chemical fertilizers/pesticides until 2031-12-31;
    `Art. 291(3^4)` firewood/pellets until 2029-12-31). -/
inductive ReducedSunsetCategory where
  | chemicalAgriInputs   -- Art. 291(2)(f) -> sunset 2031-12-31 (Art. 291(3^3))
  | firewoodAndPellets   -- Art. 291(2)(i)-(j) -> sunset 2029-12-31 (Art. 291(3^4))
  | thermalEnergyHeat    -- Art. 291(2)(k) -> cold season only (Art. 291(3^2))
deriving DecidableEq, Repr

def reducedSunsetEligible (cat : ReducedSunsetCategory) (d : CalDate) : Bool :=
  match cat with
  | .chemicalAgriInputs => decide (d.toDay ≤ ymd 2031 12 31)
  | .firewoodAndPellets => decide (d.toDay ≤ ymd 2029 12 31)
  | .thermalEnergyHeat  => isColdSeason d

/-- Applicable VAT rate for imports (`Art. 291(7)`) and ICAs (`Art. 291(8)`):
    equals the domestic rate for the same goods in force on the chargeability date. -/
def importOrIcaVatRate (chargeabilityDay : Day) (isReducedGood : Bool) : Rate :=
  if isReducedGood then reducedVatRateOn chargeabilityDay
  else standardVatRateOn chargeabilityDay

/-!
## 3. Supply of Goods, Deemed Supplies, Call-Off Stock, Services & Vouchers
(`Arts. 270, 270^1, 271, 274^1`)
-/

/-- Classification of goods operations under `Art. 270(1^1)-(13)`. -/
inductive GoodsOperationKind where
  | standardSale
  | realEstateTaxDebtExtinguishment      -- Art. 270(1^1): transfer to public institution for tax arrears -> NOT a supply
  | undisclosedAgentSale                 -- Art. 270(2): commissionaire deemed buy & sell
  | installmentRetentionOfTitle          -- Art. 270(3)(a): supply at handover (non-leasing)
  | forcedExecutionNonPublicDebt         -- Art. 270(3)(b): supply
  | expropriationWithCompensation        -- Art. 270(3)(c): supply
  | privateOrFreeUseGoods (inputVatDeducted : Bool)     -- Art. 270(4)(a)-(b)
  | shareholderDistribution (inputVatDeducted : Bool)   -- Art. 270(5)
  | transferOfGoingConcern (recipientEstInRo : Bool)    -- Art. 270(7)
  | stateReserveHumanitarianAid          -- Art. 270(8)(a)
  | advertisingOrSalesPromo              -- Art. 270(8)(b)
  | protocolGift (giftValueBani : Nat)   -- Art. 270(8)(c) + HG 1/2016 pct. 7(12): <= 100 lei (10,000 bani) non-supply
  | foodWasteDonationNearExpiry          -- Art. 270(8)(d)
  | icOwnBusinessTransfer (isNontransferValid : Bool)   -- Art. 270(10)-(13)
deriving DecidableEq, Repr

inductive GoodsSupplyVerdict where
  | taxableSupply
  | deemedSupply (taxableExcessBani : Option Nat)
  | commissionaireDualSupply
  | deemedIcTransfer
  | outsideSupplyScope
deriving DecidableEq, Repr

/-- Protocol gift non-supply cap per gift (`Art. 270(8)(c)` & HG 1/2016 pct. 7(12)): 100 lei = 10,000 bani excl. VAT. -/
def protocolGiftCapBani : Nat := 10000

/-- Classify a goods operation under `Art. 270(1^1)-(13)`. -/
def classifyGoodsOperation (op : GoodsOperationKind) : GoodsSupplyVerdict :=
  match op with
  | .standardSale | .installmentRetentionOfTitle | .forcedExecutionNonPublicDebt
  | .expropriationWithCompensation => .taxableSupply
  | .realEstateTaxDebtExtinguishment => .outsideSupplyScope
  | .undisclosedAgentSale => .commissionaireDualSupply
  | .privateOrFreeUseGoods ded => if ded then .deemedSupply none else .outsideSupplyScope
  | .shareholderDistribution ded => if ded then .deemedSupply none else .outsideSupplyScope
  | .transferOfGoingConcern estInRo => if estInRo then .outsideSupplyScope else .taxableSupply
  | .stateReserveHumanitarianAid | .advertisingOrSalesPromo | .foodWasteDonationNearExpiry =>
      .outsideSupplyScope
  | .protocolGift val =>
      if val ≤ protocolGiftCapBani then .outsideSupplyScope
      else .deemedSupply (some (val - protocolGiftCapBani))
  | .icOwnBusinessTransfer nontransfer =>
      if nontransfer then .outsideSupplyScope else .deemedIcTransfer

/-- Temporary-use nontransfer 24-month ceiling (`Art. 270(12)(h)`). -/
def nontransferTempUseValid (monthsAbroad : Nat) (eligibleTempAdmission : Bool) : Bool :=
  eligibleTempAdmission && decide (monthsAbroad ≤ 24)

/-- Call-off stock regime input (`Art. 270^1(1)-(10)`). -/
structure CallOffStockCase where
  romaniaIsDispatchMS : Bool
  supplierNotEstInDestMS : Bool
  customerVatIdKnownAtDispatch : Bool
  recordedInRegisterAndD390 : Bool
  arrivalDate : CalDate
  withdrawalDate : Option CalDate
  returnedToOriginDate : Option CalDate
  returnRecordedInRegister : Bool
  substitutedCustomerValid : Bool
  substitutionRecordedInRegister : Bool
  breachOrThirdPartySaleOrOtherCountryDate : Option CalDate
  lossTheftDestructionDate : Option CalDate
  lossDiscoveryDate : Option CalDate
deriving DecidableEq, Repr

inductive CallOffStockOutcome where
  | exemptIcSupplyAndIca (transferDay : Day)           -- Art. 270^1(3)
  | returnedNoTransfer                                 -- Art. 270^1(5)
  | deemedTransferOnExpiry (eventDay : Day)            -- Art. 270^1(4): day AFTER 12 months
  | deemedTransferOnBreach (eventDay : Day)            -- Art. 270^1(7)-(10)
  | invalidRegimeImmediateTransfer                     -- Art. 270^1(2) failed at dispatch
deriving DecidableEq, Repr

/-- Exact 12-month expiry deadline (`arrivalDate + 12 calendar months`) and day-after deemed transfer
    date under `Art. 270^1(4)`. -/
def callOff12MonthDeadline (arrival : CalDate) : Day :=
  (addCalendarMonths arrival 12).toDay

/-- Evaluate the call-off stock regime (`Art. 270^1(1)-(10)`). -/
def evaluateCallOffStock (c : CallOffStockCase) : CallOffStockOutcome :=
  let baseConds := c.supplierNotEstInDestMS && c.customerVatIdKnownAtDispatch && c.recordedInRegisterAndD390
  if !baseConds then
    .invalidRegimeImmediateTransfer
  else
    let deadline := callOff12MonthDeadline c.arrivalDate
    -- Check destruction/loss/theft first (Art. 270^1(10))
    match c.lossTheftDestructionDate, c.lossDiscoveryDate with
    | some d, _ =>
        if d.toDay ≤ deadline then .deemedTransferOnBreach d.toDay
        else .deemedTransferOnExpiry (deadline + 1)
    | none, some disc =>
        if disc.toDay ≤ deadline then .deemedTransferOnBreach disc.toDay
        else .deemedTransferOnExpiry (deadline + 1)
    | none, none =>
      -- Check condition breach / sale to 3rd party / dispatch to other country (Art. 270^1(7)-(9))
      match c.breachOrThirdPartySaleOrOtherCountryDate with
      | some bd =>
          if bd.toDay ≤ deadline then .deemedTransferOnBreach bd.toDay
          else .deemedTransferOnExpiry (deadline + 1)
      | none =>
        -- Check return to origin MS within 12 months (Art. 270^1(5))
        match c.returnedToOriginDate with
        | some rd =>
            if rd.toDay ≤ deadline && c.returnRecordedInRegister then .returnedNoTransfer
            else .deemedTransferOnExpiry (deadline + 1)
        | none =>
          -- Check withdrawal / transfer of title within 12 months (Art. 270^1(3), (6))
          match c.withdrawalDate with
          | some wd =>
              if wd.toDay ≤ deadline then
                if c.substitutedCustomerValid && !c.substitutionRecordedInRegister then
                  .deemedTransferOnBreach wd.toDay
                else
                  .exemptIcSupplyAndIca wd.toDay
              else
                .deemedTransferOnExpiry (deadline + 1)
          | none =>
              -- No withdrawal & no return within 12 months -> deemed transfer day AFTER expiry (Art. 270^1(4))
              .deemedTransferOnExpiry (deadline + 1)

/-- Service operation classification (`Art. 271(1)-(6)`). -/
inductive ServiceOperationKind where
  | standardService
  | undisclosedAgentService                          -- Art. 271(2): deemed receive & supply
  | nonBusinessUseOfNonCapitalGood (inputDeducted : Bool) (art298FiftyPctCapped : Bool) -- Art. 271(4)(a)
  | freeNonBusinessService                           -- Art. 271(4)(b)
  | sponsorshipProtocolAdvertisingOrWarrantyFree     -- Art. 271(5)(a)-(c)
deriving DecidableEq, Repr

inductive ServiceSupplyVerdict where
  | taxableService
  | commissionaireDualService
  | deemedService
  | outsideServiceScope
deriving DecidableEq, Repr

/-- Classify a service operation under `Art. 271(1)-(6)`.
    Note `Art. 271(4)(a)`: goods subject to the 50% deduction cap (`Art. 298`) are excluded from deemed services! -/
def classifyServiceOperation (op : ServiceOperationKind) : ServiceSupplyVerdict :=
  match op with
  | .standardService => .taxableService
  | .undisclosedAgentService => .commissionaireDualService
  | .nonBusinessUseOfNonCapitalGood ded capped50 =>
      if ded && !capped50 then .deemedService else .outsideServiceScope
  | .freeNonBusinessService => .deemedService
  | .sponsorshipProtocolAdvertisingOrWarrantyFree => .outsideServiceScope

/-- Voucher classification & taxation (`Art. 274^1(1)-(6)`). -/
inductive VoucherKind where
  | singlePurpose   -- SPV: place of supply & VAT due known at issue (Art. 274^1(1)(b))
  | multiPurpose    -- MPV: all other vouchers (Art. 274^1(1)(c))
deriving DecidableEq, Repr

def classifyVoucher (placeKnownAtIssue : Bool) (vatDueKnownAtIssue : Bool) : VoucherKind :=
  if placeKnownAtIssue && vatDueKnownAtIssue then .singlePurpose else .multiPurpose

structure VoucherEventInput where
  placeKnownAtIssue : Bool
  vatDueKnownAtIssue : Bool
  actingInOwnName : Bool
  isRedemptionNotTransfer : Bool
  issuerDiffersFromSupplier : Bool
  voucherFaceValueBani : Int
  totalSupplyConsiderationBani : Int
  identifiableDistributionServiceBani : Int
deriving DecidableEq, Repr

structure VoucherTaxOutcome where
  kind : VoucherKind
  transferInVatScope : Bool
  redemptionIndependentSupplyBaseBani : Int
  deemedSupplierToIssuerBaseBani : Int
  distributionServiceInScopeBani : Int
deriving DecidableEq, Repr

/-- Evaluate VAT scope & taxable base for voucher transfers and redemptions (`Art. 274^1(1)-(6)`). -/
def evaluateVoucher (v : VoucherEventInput) : VoucherTaxOutcome :=
  let kind := classifyVoucher v.placeKnownAtIssue v.vatDueKnownAtIssue
  match kind with
  | .singlePurpose =>
      if !v.isRedemptionNotTransfer then
        -- Art. 274^1(2) & (4): transfer is supply of underlying goods/services (by transferor if own name, or principal if agent)
        { kind := .singlePurpose
          transferInVatScope := true
          redemptionIndependentSupplyBaseBani := 0
          deemedSupplierToIssuerBaseBani := 0
          distributionServiceInScopeBani := 0 }
      else
        -- Art. 274^1(2): handover NOT independent for voucher-covered amount; excess IS independent!
        -- Art. 274^1(3): if supplier ≠ own-name issuer, supplier deemed to supply issuer at redemption!
        let excess := if v.totalSupplyConsiderationBani > v.voucherFaceValueBani
                      then v.totalSupplyConsiderationBani - v.voucherFaceValueBani else 0
        let deemedToIssuer := if v.issuerDiffersFromSupplier then v.voucherFaceValueBani else 0
        { kind := .singlePurpose
          transferInVatScope := false
          redemptionIndependentSupplyBaseBani := excess
          deemedSupplierToIssuerBaseBani := deemedToIssuer
          distributionServiceInScopeBani := 0 }
  | .multiPurpose =>
      if !v.isRedemptionNotTransfer then
        -- Art. 274^1(5)-(6): transfer NOT in VAT scope, EXCEPT identifiable distribution/promotion services!
        { kind := .multiPurpose
          transferInVatScope := false
          redemptionIndependentSupplyBaseBani := 0
          deemedSupplierToIssuerBaseBani := 0
          distributionServiceInScopeBani := if v.identifiableDistributionServiceBani > 0
                                            then v.identifiableDistributionServiceBani else 0 }
      else
        -- Art. 274^1(5): actual handover IS in VAT scope for full consideration
        { kind := .multiPurpose
          transferInVatScope := false
          redemptionIndependentSupplyBaseBani := v.totalSupplyConsiderationBani
          deemedSupplierToIssuerBaseBani := 0
          distributionServiceInScopeBani := 0 }

/-!
## 4. Intra-Community Acquisitions, Place of Supply, Triangulation, Imports & Calafat–Vidin Bridge
(`Arts. 268(4)-(10), 273, 275(1),(9)-(12), 276, 277, 279`)
-/

/-- Statutory RON equivalent of the EUR 10,000 ICA ceiling (`Art. 268(4)(b)` + HG 1/2016 pct. 3(5)):
    34,000 lei = 3,400,000 bani. -/
def icaCeilingRonBani : Nat := 3400000

/-- ICA acquirer status for `Art. 268(3)-(6)` and `Art. 273`. -/
inductive IcaAcquirerKind where
  | normalTaxablePerson
  | fullyExemptOrNonTaxableLegalPerson   -- Eligible for Art. 268(4) EUR 10,000 / 34,000 lei ceiling
  | privateIndividual
deriving DecidableEq, Repr

inductive IcaGoodsKind where
  | standardGoods
  | newMeansOfTransport                  -- Always taxable ICA for ANY buyer (Art. 268(3)(b))
  | excisableGoods                       -- Taxable for taxable / non-taxable legal persons (Art. 268(3)(c))
  | secondHandMarginTaxedInOrigin        -- Non-taxable ICA (Art. 268(8)(c))
  | exemptUnderArt294_1_h_to_n           -- Non-taxable ICA (Art. 268(8)(a))
deriving DecidableEq, Repr

structure IcaTaxabilityInput where
  acquirer : IcaAcquirerKind
  goods : IcaGoodsKind
  priorYearQualifyingIcaBani : Nat
  currentYearCumulIcaInclThisBani : Nat
  optedIntoIcaTaxation : Bool
  isTriangulationInRo : Bool
  isExitFromSuspensiveRegimeInRo : Bool
deriving DecidableEq, Repr

/-- Determine whether an intra-Community acquisition is taxable in Romania (`Arts. 268(3)-(8), 273`). -/
def isIcaTaxableInRomania (x : IcaTaxabilityInput) : Bool :=
  if x.isTriangulationInRo || x.isExitFromSuspensiveRegimeInRo then
    false -- Art. 268(8)(b), (d)
  else
    match x.goods with
    | .secondHandMarginTaxedInOrigin | .exemptUnderArt294_1_h_to_n => false
    | .newMeansOfTransport => true -- Art. 268(3)(b): any person
    | .excisableGoods =>
        match x.acquirer with
        | .privateIndividual => false
        | .normalTaxablePerson | .fullyExemptOrNonTaxableLegalPerson => true -- Art. 268(3)(c)
    | .standardGoods =>
        match x.acquirer with
        | .privateIndividual => false
        | .normalTaxablePerson => true
        | .fullyExemptOrNonTaxableLegalPerson =>
            x.optedIntoIcaTaxation ||
            decide (x.priorYearQualifyingIcaBani > icaCeilingRonBani) ||
            decide (x.currentYearCumulIcaInclThisBani > icaCeilingRonBani)

/-- Deemed ICA categories under `Art. 273(2)` and `Art. 273(4)` (non-taxable legal person import-then-dispatch). -/
inductive DeemedIcaKind where
  | ownBusinessTransferFromOtherMS                 -- Art. 273(2)(a)
  | romanianArmedForcesNatoNoImportExemption       -- Art. 273(2)(b)
  | romanianArmedForcesEuCsdpNoImportExemption     -- Art. 273(2)(c)
  | nonTaxableLegalPersonImportThenDispatchToOtherMS (provedTaxedInDestMS : Bool) -- Art. 273(4)
deriving DecidableEq, Repr

def deemedIcaImportRefundEligible (k : DeemedIcaKind) : Bool :=
  match k with
  | .nonTaxableLegalPersonImportThenDispatchToOtherMS proved => proved
  | _ => false

/-- R&D&I project out-of-scope rule (`Art. 268(10)`): outside VAT scope iff results are NOT transferred. -/
def rdiProjectOutsideVatScope (resultsTransferredToAnotherPerson : Bool) : Bool :=
  !resultsTransferredToAnotherPerson

/-- EU Quick Fixes chain-transaction transport attribution (`Art. 275(9)-(12)`). -/
inductive ChainTransportAttribution where
  | supplyToIntermediary       -- Default: Art. 275(9)
  | supplyByIntermediary       -- Exception: Art. 275(10) when intermediary gives dispatch-MS VAT ID
  | platformDeemedSupplier     -- Art. 275(6) & (12): Art. 270(15)-(16) overrides chain rule
deriving DecidableEq, Repr

def attributeChainTransport (isPlatformArt270_15_16 : Bool)
    (intermediaryGaveDispatchMsVatId : Bool) : ChainTransportAttribution :=
  if isPlatformArt270_15_16 then .platformDeemedSupplier
  else if intermediaryGaveDispatchMsVatId then .supplyByIntermediary
  else .supplyToIntermediary

/-- Place of ICA & safety-net VAT-ID / triangulation relief (`Art. 276(1)-(5)` & `Art. 268(8)(b)`). -/
structure PlaceOfIcaInput where
  arrivalMS : Nat                 -- Member State code where transport ends (e.g. 1 = RO, 2 = HU, 3 = FR)
  buyerVatIdMS : Nat              -- Member State code of VAT ID communicated by buyer
  buyerProvedTaxedInArrivalMS : Bool
  isValidTriangulation : Bool     -- All 5 conditions of Art. 268(8)(b) & Art. 276(5) met
deriving DecidableEq, Repr

structure PlaceOfIcaOutcome where
  primaryPlaceMS : Nat
  safetyNetApplies : Bool
  safetyNetMS : Option Nat
  roBaseReductionAllowed : Bool   -- Art. 276(3): if taxed in both arrival MS and RO under safety net
deriving DecidableEq, Repr

/-- Determine place of ICA under `Art. 276(1)-(5)`. -/
def determinePlaceOfIca (x : PlaceOfIcaInput) : PlaceOfIcaOutcome :=
  if x.buyerVatIdMS == x.arrivalMS then
    { primaryPlaceMS := x.arrivalMS
      safetyNetApplies := false
      safetyNetMS := none
      roBaseReductionAllowed := false }
  else if x.isValidTriangulation then
    -- Art. 276(5): safety net does NOT apply for qualifying triangulation
    { primaryPlaceMS := x.arrivalMS
      safetyNetApplies := false
      safetyNetMS := none
      roBaseReductionAllowed := false }
  else if x.buyerProvedTaxedInArrivalMS then
    -- Art. 276(3)-(4): safety net disapplied / base reduced in Romania upon proof
    { primaryPlaceMS := x.arrivalMS
      safetyNetApplies := false
      safetyNetMS := none
      roBaseReductionAllowed := true }
  else
    -- Art. 276(2): safety-net ICA also deemed in MS issuing buyer's VAT ID
    { primaryPlaceMS := x.arrivalMS
      safetyNetApplies := true
      safetyNetMS := some x.buyerVatIdMS
      roBaseReductionAllowed := false }

/-- Five cumulative conditions for non-taxable triangulation ICA in Romania (`Art. 268(8)(b)`). -/
structure TriangulationRoCheck where
  resellerNotEstInRoButVatRegOtherMS : Bool
  acquiredForSubsequentRoSupply : Bool
  shippedDirectFromThirdMSDifferentFromResellerVatMS : Bool
  finalRecipientVatRegInRo : Bool
  finalRecipientDesignatedLiableArt307_4 : Bool
deriving DecidableEq, Repr

def isTriangulationNonTaxableInRo (t : TriangulationRoCheck) : Bool :=
  t.resellerNotEstInRoButVatRegOtherMS &&
  t.acquiredForSubsequentRoSupply &&
  t.shippedDirectFromThirdMSDifferentFromResellerVatMS &&
  t.finalRecipientVatRegInRo &&
  t.finalRecipientDesignatedLiableArt307_4

/-- Place of import of goods (`Art. 277(1)-(3)`): EU entry MS vs customs suspensive regime exit MS. -/
def placeOfImportMS (euEntryMS : Nat) (placedInSuspensiveRegimeAtEntry : Bool)
    (regimeExitMS : Option Nat) : Nat :=
  if placedInSuspensiveRegimeAtEntry then
    match regimeExitMS with
    | some exitMS => exitMS
    | none => euEntryMS
  else euEntryMS

/-- Calafat–Vidin Danube border bridge special territoriality rule (`Art. 279(1)-(3)`). -/
inductive BridgeTerritory where
  | romania
  | bulgaria
deriving DecidableEq, Repr

inductive CalafatVidinOp where
  | maintenanceOrRepair (onRomanianHalfOfBridge : Bool)  -- Art. 279(2): frontier at midpoint
  | tollRoToBg                                           -- Art. 279(3)(a): entire bridge = Romania
  | tollBgToRo                                           -- Art. 279(3)(b): entire bridge = Bulgaria
deriving DecidableEq, Repr

def calafatVidinPlaceOfSupply (op : CalafatVidinOp) : BridgeTerritory :=
  match op with
  | .maintenanceOrRepair onRoHalf => if onRoHalf then .romania else .bulgaria
  | .tollRoToBg => .romania
  | .tollBgToRo => .bulgaria

/-!
## 5. Taxable Event & Chargeability (`Arts. 281(2)-(12), 282(7),(10),(11), 283, 284, 285`)
-/

/-- Taxable event date rules across special contracts & continuous supplies (`Art. 281(2)-(12)`). -/
inductive TaxableEventCase where
  | consignment (consigneeResaleDay : Day)                             -- Art. 281(2)
  | testingOrApproval (buyerAcceptanceDay : Day)                       -- Art. 281(3)
  | domesticCallOffStock (clientWithdrawalDay : Day)                   -- Art. 281(4)
  | installmentSaleNonLeasing (handoverDay : Day)                      -- Art. 281(6)
  | successiveSettlementServices (reportOrAcceptanceDay : Day)         -- Art. 281(7)
  | continuousSupply (contractualPayDay : Option Day) (invoiceDay : Day) (periodMonths : Nat) -- Art. 281(8)
  | continuousB2bReverseChargeOver1Yr (calendarYear : Int)             -- Art. 281(10): Dec 31 each year
  | continuousExemptIcGoodsOver1Month (year : Int) (month : Nat)       -- Art. 281(11): end of each month
  | generalServiceCompletion (completionDay : Day)                     -- Art. 281(12)
deriving DecidableEq, Repr

/-- Determine the taxable event day under `Art. 281(2)-(12)`.
    For `continuousSupply` (`Art. 281(8)`), returns `none` if `periodMonths > 12` (violates 1-year cap). -/
def taxableEventDay (tc : TaxableEventCase) : Option Day :=
  match tc with
  | .consignment d => some d
  | .testingOrApproval d => some d
  | .domesticCallOffStock d => some d
  | .installmentSaleNonLeasing d => some d
  | .successiveSettlementServices d => some d
  | .continuousSupply payDayOpt invDay periodMonths =>
      if periodMonths > 12 then none
      else match payDayOpt with
        | some pd => some pd
        | none => some invDay
  | .continuousB2bReverseChargeOver1Yr y => some (endOfYear y).toDay
  | .continuousExemptIcGoodsOver1Month y m => some (endOfMonth y m).toDay
  | .generalServiceCompletion d => some d

/-- Cash-accounting entry/exit transition rule for pre-invoiced supplies (`Art. 282(7)`). -/
inductive CashAccountingTransition where
  | enteringCashAccounting (fullInvoiceBeforeEntry : Bool)
  | exitingCashAccounting (fullInvoiceBeforeExit : Bool)
deriving DecidableEq, Repr

structure CashTransitionOutcome where
  preInvoicedPartUsesCashAccounting : Bool
  remainingDifferenceUsesCashAccounting : Bool
deriving DecidableEq, Repr

def cashAccountingTransitionRule (tr : CashAccountingTransition) : CashTransitionOutcome :=
  match tr with
  | .enteringCashAccounting fullInv =>
      if fullInv then
        -- Art. 282(7)(a) 1st sentence: full invoice before entry -> normal regime
        { preInvoicedPartUsesCashAccounting := false, remainingDifferenceUsesCashAccounting := false }
      else
        -- Art. 282(7)(a) 2nd sentence: split invoice before entry -> cash accounting only for post-entry balance
        { preInvoicedPartUsesCashAccounting := false, remainingDifferenceUsesCashAccounting := true }
  | .exitingCashAccounting fullInv =>
      if fullInv then
        -- Art. 282(7)(b) 1st sentence: full invoice before exit -> continues cash accounting
        { preInvoicedPartUsesCashAccounting := true, remainingDifferenceUsesCashAccounting := true }
      else
        -- Art. 282(7)(b) 2nd sentence: split invoice before exit -> cash accounting only for pre-exit invoiced portion
        { preInvoicedPartUsesCashAccounting := true, remainingDifferenceUsesCashAccounting := false }

/-- `Art. 282(10)` adjustment of VAT under cash accounting upon `Art. 287` cancellation or price discount:
    First reduces non-chargeable VAT (`4428`); only the excess above non-chargeable VAT becomes
    immediately chargeable negative VAT (`4427`) on the event date! -/
structure CashAdjustmentResult where
  newNonChargeableVatBani : Rat
  immediateChargeableReductionBani : Rat
deriving DecidableEq, Repr

def cashAccountingArt287Reduction (currentNonChargeableBani : Rat) (adjustmentVatBani : Rat) :
    CashAdjustmentResult :=
  if adjustmentVatBani ≤ currentNonChargeableBani then
    { newNonChargeableVatBani := currentNonChargeableBani - adjustmentVatBani
      immediateChargeableReductionBani := 0 }
  else
    { newNonChargeableVatBani := 0
      immediateChargeableReductionBani := adjustmentVatBani - currentNonChargeableBani }

/-- Electronic-interface deemed supplier (`Art. 270(15)-(16)`) taxable event & chargeability (`Art. 282(11)`):
    occurs at the exact day payment is accepted. -/
def platformDeemedSupplyChargeabilityDay (paymentAcceptedDay : Day) : Day :=
  paymentAcceptedDay

/-- Chargeability for exempt intra-Community supplies (`Art. 283(1)-(2)`) and ICAs (`Art. 284(1)-(2)`):
    - Invoice/self-invoice date if issued on or before the 15th of the following month;
    - Otherwise the 15th of the following month (`Art. 283(1)`, `Art. 284(2)`).
    - Note `Art. 283(2)`: advance payments (`Art. 282(2)(b)`) do NOT trigger chargeability for exempt IC supplies! -/
def icSupplyOrIcaChargeabilityDay (taxableEventDate : CalDate)
    (invoiceOrSelfInvoiceDate : Option CalDate) : Day :=
  let cap15 := (fifteenthOfNextMonth taxableEventDate.year taxableEventDate.month).toDay
  match invoiceOrSelfInvoiceDate with
  | none => cap15
  | some inv =>
      let invDay := inv.toDay
      if invDay ≤ cap15 then invDay else cap15

/-- Import taxable event & chargeability (`Art. 285(1)-(5)`):
    - Standard / non-duty goods: customs debt date `(1)-(2)`;
    - Suspensive customs regime (`Art. 295(1)(a),(d)`): exit date `(3)`;
    - National defense imports: **+30 calendar days** after customs debt date `(4)-(5)`! -/
inductive ImportChargeabilityKind where
  | standardImport (customsDebtDay : Day)
  | suspensiveRegimeExit (regimeExitDay : Day)
  | nationalDefenseImport (customsDebtDay : Day)
deriving DecidableEq, Repr

def importChargeabilityDay (k : ImportChargeabilityKind) : Day :=
  match k with
  | .standardImport d => d
  | .suspensiveRegimeExit d => d
  | .nationalDefenseImport d => d + 30

/-!
## 6. Taxable Base for ICAs & Imports, FX Conversion & SGR Deposit-Return
(`Arts. 288, 289, 290, 315^5`)
-/

/-- Taxable base for intra-Community acquisitions (`Art. 288(1)-(2)`):
    Art. 286 base + Romanian excises due/paid - foreign excise refunds obtained after ICA. -/
structure IcaBaseInput where
  art286BaseBani : Int
  roExcisesDueOrPaidBani : Int
  foreignExciseRefundBani : Int
deriving DecidableEq, Repr

def icaTaxableBaseBani (x : IcaBaseInput) : Rat :=
  ratNonNeg ((x.art286BaseBani + x.roExcisesDueOrPaidBani - x.foreignExciseRefundBani : Int) : Rat)

/-- Taxable base for imports (`Art. 289(1)-(3)`):
    customs value + foreign/import duties & taxes (excl. VAT) + ancillary costs (packaging,
    transport, insurance, commissions) up to first destination in Romania (or known other EU
    destination) - `Art. 286(4)(a)-(d)` exclusions (rebates, discounts, penalties, interest). -/
structure ImportBaseInput where
  customsValueBani : Int
  dutiesAndOtherTaxesExclVatBani : Int
  ancillaryCostsToFirstDestBani : Int
  ancillaryToKnownOtherEuDestBani : Int
  art286_4_a_to_d_ExclusionsBani : Int
deriving DecidableEq, Repr

def importTaxableBaseBani (x : ImportBaseInput) : Rat :=
  ratNonNeg ((x.customsValueBani + x.dutiesAndOtherTaxesExclVatBani +
              x.ancillaryCostsToFirstDestBani + x.ancillaryToKnownOtherEuDestBani -
              x.art286_4_a_to_d_ExclusionsBani : Int) : Rat)

/-- Exchange-rate source selection (`Art. 290(1)-(2)`). -/
inductive FxSourceChoice where
  | customsValuationRate                  -- Mandatory for imports (Art. 290(1))
  | bnrOfficialRate                       -- Last communicated BNR rate (Art. 290(2))
  | ecbOfficialRate                       -- Last published ECB rate (Art. 290(2))
  | commercialSettlementBankRate          -- Valid ONLY if stipulated in contract (Art. 290(2))
deriving DecidableEq, Repr

structure FxPolicyInput where
  isImport : Bool
  chosenSource : FxSourceChoice
  bankRateStipulatedInContract : Bool
  usesCashAccounting : Bool
  hypotheticalNormalChargeabilityDay : Day
  cashReceiptDay : Day
deriving DecidableEq, Repr

structure FxPolicyOutcome where
  effectiveSource : FxSourceChoice
  referenceRateDay : Day
deriving DecidableEq, Repr

/-- Determine the legally valid FX source and valuation date under `Art. 290(1)-(2)`:
    - Imports: EU customs valuation rate (`(1)`).
    - Non-imports: commercial bank rate is permitted ONLY if stipulated in the contract; otherwise
      falls back to BNR/ECB (`(2)`).
    - Under cash accounting (`Art. 282(3)-(8)`), the FX valuation date is the date chargeability
      WOULD have occurred without cash accounting — NEVER the later payment receipt date! -/
def determineFxPolicy (x : FxPolicyInput) : FxPolicyOutcome :=
  if x.isImport then
    { effectiveSource := .customsValuationRate
      referenceRateDay := x.hypotheticalNormalChargeabilityDay }
  else
    let src :=
      match x.chosenSource with
      | .commercialSettlementBankRate =>
          if x.bankRateStipulatedInContract then .commercialSettlementBankRate else .bnrOfficialRate
      | .customsValuationRate => .bnrOfficialRate
      | other => other
    -- Art. 290(2): even under cash accounting, use hypothetical normal chargeability date!
    { effectiveSource := src
      referenceRateDay := x.hypotheticalNormalChargeabilityDay }

/-- Multi-tranche foreign-currency advance + delivery balance regularization (`Art. 290(2)` & `Art. 291(6)`
    & HG 1/2016 pct. 35 Examples #1 & #2):
    Advance keeps its historical advance-date FX rate; remaining unpaid foreign-currency balance uses
    delivery-date FX rate; total RON base is taxed at the VAT rate in force on delivery date! -/
def fxAdvanceRegularizedBaseBani (advanceForeignMinor : Int) (advanceRateRon4 : Nat)
    (totalForeignMinor : Int) (deliveryRateRon4 : Nat) : Rat :=
  let remainingMinor := totalForeignMinor - advanceForeignMinor
  fxConvertBani advanceForeignMinor advanceRateRon4 + fxConvertBani remainingMinor deliveryRateRon4

/-- Deposit-Return System SGR VAT treatment (`Art. 315^5(1)-(7)`). -/
inductive SgrActorRole where
  | producerDistributorOrRetailer         -- Art. 315^5(2): SGR guarantee EXCLUDED from VAT base!
  | sgrAdministratorYearEnd               -- Art. 315^5(3)-(6): year-end deemed supply / adjustment
deriving DecidableEq, Repr

structure SgrEvalInput where
  actor : SgrActorRole
  productNetPriceBani : Int
  sgrGuaranteeCollectedBani : Int
  sgrGuaranteesReturnedBani : Int
  calendarYear : Int
  annualFinStatementsDeadlineDay : Day
  vatRate : Rate

structure SgrEvalOutcome where
  taxableBaseBani : Rat
  vatCollectedOrAdjustedBani : Rat       -- Positive = output VAT; negative = output VAT reduction (Art. 315^5(6))
  taxableEventDay : Option Day
  chargeabilityDay : Option Day
deriving DecidableEq, Repr

/-- Evaluate VAT under the Deposit-Return System SGR (`Art. 315^5(2)-(6)`):
    - For producers, distributors, and retailers: SGR guarantee is NOT in VAT scope (`(2)`),
      so taxable base is purely `productNetPriceBani`!
    - For the SGR administrator at year-end: deemed supply on Dec 31 (`(4)`), chargeable at
      annual financial statements filing deadline (`(4)`), base = `received - returned` excl. VAT (`(5)`),
      negative base reduces output VAT in last period of the year (`(6)`). -/
def evaluateSgrVat (s : SgrEvalInput) : SgrEvalOutcome :=
  match s.actor with
  | .producerDistributorOrRetailer =>
      let base : Rat := (s.productNetPriceBani : Rat)
      { taxableBaseBani := base
        vatCollectedOrAdjustedBani := base * s.vatRate.toRat
        taxableEventDay := none
        chargeabilityDay := none }
  | .sgrAdministratorYearEnd =>
      -- Art. 315^5(5)-(6): net difference received - returned (excl. VAT)
      let netDiff : Rat := ((s.sgrGuaranteeCollectedBani - s.sgrGuaranteesReturnedBani : Int) : Rat)
      { taxableBaseBani := netDiff
        vatCollectedOrAdjustedBani := netDiff * s.vatRate.toRat
        taxableEventDay := some (endOfYear s.calendarYear).toDay
        chargeabilityDay := some s.annualFinStatementsDeadlineDay }

/-!
## 7. Exemptions, 50% Real-Estate Transformation Test, Option to Tax & Diplomatic Vehicles
(`Arts. 292, 294(1)(b),(1^1),(5), 294^1, 295, 296`)
-/

/-- Real-estate leasing & supply categories under `Art. 292(2)(e)-(f)` and `Art. 292(3)`. -/
inductive RealEstateLeasingKind where
  | standardLeaseOrUsufruct              -- Exempt by default (Art. 292(2)(e)), taxable by option (Art. 292(3))
  | hotelOrCampingAccommodation          -- Mandatory taxable (Art. 292(2)(e) pct. 1)
  | vehicleParkingSpace                  -- Mandatory taxable (Art. 292(2)(e) pct. 2)
  | permanentlyAffixedMachinery          -- Mandatory taxable (Art. 292(2)(e) pct. 3)
  | safeDepositBoxRental                 -- Mandatory taxable (Art. 292(2)(e) pct. 4)
deriving DecidableEq, Repr

/-- Determine whether a real-estate lease is taxable (`Art. 292(2)(e)` & `Art. 292(3)`). -/
def isRealEstateLeaseTaxable (k : RealEstateLeasingKind) (optedToTax : Bool) : Bool :=
  match k with
  | .standardLeaseOrUsufruct => optedToTax
  | .hotelOrCampingAccommodation | .vehicleParkingSpace
  | .permanentlyAffixedMachinery | .safeDepositBoxRental => true

/-- Exact 50% modernization/transformation test (`Art. 292(2)(f) pct. 4`):
    a transformed building (or part) is treated as a NEW building if the transformation cost
    (excl. VAT) is at least 50% of the building's post-transformation value (excl. land value):
    `2 * transformCostExclVatBani ≥ postTransformBuildingValueExclLandBani`. -/
def meetsFiftyPercentTransformationTest (transformCostExclVatBani : Nat)
    (postTransformBuildingValueExclLandBani : Nat) : Bool :=
  decide (0 < postTransformBuildingValueExclLandBani) &&
  decide (transformCostExclVatBani * 2 ≥ postTransformBuildingValueExclLandBani)

/-- New-building delivery window (`Art. 292(2)(f) pct. 3`):
    delivered no later than 31 December of the calendar year following the year of first occupation/use
    (or following the year of qualifying ≥ 50% transformation). -/
def isWithinNewBuildingWindow (deliveryYear : Int) (firstUseOrTransformYear : Int) : Bool :=
  decide (deliveryYear ≤ firstUseOrTransformYear + 1)

/-- Real-estate supply input (`Art. 292(2)(f)` & `Art. 292(3)`). -/
structure RealEstateSupplyInput where
  isBuildableLand : Bool
  isBuildingOrPart : Bool
  deliveryYear : Int
  firstOccupationYear : Int
  wasTransformed : Bool
  transformationYear : Int
  transformCostExclVatBani : Nat
  postTransformBuildingValueExclLandBani : Nat
  optedToTaxArt292_3 : Bool
deriving DecidableEq, Repr

/-- Determine whether a real-estate supply is taxable by law (`Art. 292(2)(f)`) or by option (`Art. 292(3)`). -/
def isRealEstateSupplyTaxable (r : RealEstateSupplyInput) : Bool :=
  if r.optedToTaxArt292_3 then true
  else if r.isBuildableLand then true
  else if r.isBuildingOrPart then
    let newOriginal := isWithinNewBuildingWindow r.deliveryYear r.firstOccupationYear
    let newTransformed :=
      r.wasTransformed &&
      meetsFiftyPercentTransformationTest r.transformCostExclVatBani r.postTransformBuildingValueExclLandBani &&
      isWithinNewBuildingWindow r.deliveryYear r.transformationYear
    newOriginal || newTransformed
  else false

/-- General-interest (`Art. 292(1)`) and financial/other (`Art. 292(2)(a)-(d),(g)`) VAT exemptions
    (exempt WITHOUT right of deduction, except Art. 297(4)(d) non-EU financial/insurance carve-out). -/
inductive Art292ExemptCategory where
  | medicalHospitalOrDental              -- Art. 292(1)(a)-(e)
  | authorizedEducationOrTutoring        -- Art. 292(1)(f)-(h)
  | socialProtectionOrYouthCare          -- Art. 292(1)(i)-(j)
  | nonprofitMemberCultureOrSport        -- Art. 292(1)(k)-(n)
  | publicBroadcastingOrPostal           -- Art. 292(1)(o)-(p)
  | costSharingGroupNoDistortion         -- Art. 292(1)(q)
  | creditDepositPaymentOrSecurities     -- Art. 292(2)(a) pct. 1-6 (excl. debt collection & safekeeping!)
  | debtCollectionOrSafekeeping          -- Explicitly EXCLUDED from Art. 292(2)(a) -> TAXABLE!
  | insuranceOrReinsurance               -- Art. 292(2)(b)
  | authorizedGamblingOrLottery          -- Art. 292(2)(c)
  | postageStampsAtFaceValue             -- Art. 292(2)(d)
  | goodsUsedExclusivelyInExemptActivity -- Art. 292(2)(g) (no prior deduction)
deriving DecidableEq, Repr

def isArt292ExemptWithoutDeduction (c : Art292ExemptCategory) : Bool :=
  match c with
  | .debtCollectionOrSafekeeping => false
  | _ => true

/-- Traveler personal-luggage export exemption (`Art. 294(1)(b)(i)-(iv)`):
    non-EU resident, goods exit EU before end of 3rd month following supply month,
    invoice total incl. VAT > EUR 175 equivalent, customs exit stamp obtained. -/
structure TravelerExportInput where
  buyerNonEuResident : Bool
  supplyDate : CalDate
  euExitDate : CalDate
  totalInclVatBani : Rat
  eur175Oct1RateRon4 : Nat
  hasCustomsExitEndorsement : Bool
deriving DecidableEq, Repr

def isTravelerExportExempt (x : TravelerExportInput) : Bool :=
  let (y3, m3) := addYearMonths x.supplyDate.year x.supplyDate.month 3
  let deadlineDay := (endOfMonth y3 m3).toDay
  let minThresholdBani := eurWholeToRonBani 175 x.eur175Oct1RateRon4
  x.buyerNonEuResident &&
  x.hasCustomsExitEndorsement &&
  decide (x.euExitDate.toDay ≤ deadlineDay) &&
  decide (x.totalInclVatBani > minThresholdBani)

/-- Direct exemption certificate timing (`Art. 294(1^1)(a)-(d)`) and medical prostheses/orthopedics (`Art. 294(5)(c)-(d)`). -/
def directExemptionCertAppliesRetroactively (obtainedWithinPrescription : Bool) : Bool :=
  obtainedWithinPrescription

def isArt294_5_ProsthesisOrOrthopedicExempt (isDentalProsthesisArt292 : Bool)
    (isProsthesisOrOrthopedic : Bool) : Bool :=
  isProsthesisOrOrthopedic && !isDentalProsthesisArt292

/-- Diplomatic/consular exempt vehicles sold within 2 years (`Art. 294^1(1)-(2)`). -/
structure DiplomaticVehicleSaleInput where
  firstExemptImportOrAcqDate : CalDate
  saleDate : CalDate
  isExportedByOriginalBuyer : Bool       -- Art. 294^1(2)(a): no recapture
  buyerAlsoExemptDiplomat : Bool         -- Art. 294^1(2)(b): no immediate recapture; inherits 2-year clock
  isDestroyedOrStolenWithProof : Bool    -- Art. 294^1(2)(c): judicial proof for theft -> no recapture
deriving DecidableEq, Repr

/-- Exact 2-year clock (`firstExemptImportOrAcqDate + 24 calendar months`): recapture applies if
    sold strictly before expiry (`saleDate < firstDate + 24 months`) and no `(2)(a)-(c)` exception applies! -/
def diplomaticVehicleVatRecaptureDue (x : DiplomaticVehicleSaleInput) : Bool :=
  let twoYearEnd := (addCalendarMonths x.firstExemptImportOrAcqDate 24).toDay
  let withinTwoYears := decide (x.saleDate.toDay < twoYearEnd)
  if !withinTwoYears then false
  else if x.isExportedByOriginalBuyer || x.buyerAlsoExemptDiplomat || x.isDestroyedOrStolenWithProof then
    false
  else true

/-- Customs-procedure, free-zone & VAT-warehouse exemptions (`Art. 295(1)(a)-(e)`). -/
inductive Art295CustomsRegime where
  | tempAdmissionFullExemption           -- Art. 295(1)(a) pct. 1
  | customsTempStorage                   -- Art. 295(1)(a) pct. 2
  | freeZone                             -- Art. 295(1)(a) pct. 3
  | customsWarehouse                     -- Art. 295(1)(a) pct. 4
  | inwardProcessing                     -- Art. 295(1)(a) pct. 5
  | externalCustomsTransit               -- Art. 295(1)(a) pct. 6
  | offshoreDrillingPlatformSupply       -- Art. 295(1)(a) pct. 7
  | vatWarehouse                         -- Art. 295(1)(a) pct. 8 & (e)
  | internalCustomsTransit               -- Art. 295(1)(d)
deriving DecidableEq, Repr

def isArt295CustomsExempt (_r : Art295CustomsRegime) (hasOmfpJustificationDocs : Bool) : Bool :=
  hasOmfpJustificationDocs

/-- Intermediary exemption (`Art. 296`):
    Acting in the name and on behalf of another person for Art. 294 / Art. 295 exempt operations
    (EXCEPT `Art. 294(1)(f)` Azores/Madeira & `Art. 294(2)` IC supplies!) or operations outside the EU. -/
structure IntermediaryExemptionInput where
  actingInNameAndAccountOfAnother : Bool
  linkedToArt294Or295 : Bool
  isExcludedArt294_1_f_Or_294_2 : Bool
  linkedToNonEuOperation : Bool
deriving DecidableEq, Repr

def isIntermediaryServiceExemptArt296 (x : IntermediaryExemptionInput) : Bool :=
  x.actingInNameAndAccountOfAnother &&
  ((x.linkedToArt294Or295 && !x.isExcludedArt294_1_f_Or_294_2) || x.linkedToNonEuOperation)

/-!
## 8. Deduction Extensions, Pro-Rata, VAT Return Deduction, 9th/13th Directive Refunds,
D300 Netting & 5,000 Lei Threshold, and Non-Capital Adjustments
(`Arts. 297(5),(6),(8), 300, 301, 302, 303, 304`)
-/

/-- Kittel / carousel VAT fraud refusal check (`Art. 297(8)`):
    if tax authority proves beyond doubt that taxpayer knew or should have known of VAT fraud
    upstream/downstream in the supply chain, deduction is refused! -/
def deductionRefusedForVatFraud (taxAuthorityProvedKnowledgeBeyondDoubt : Bool) : Bool :=
  taxAuthorityProvedKnowledgeBeyondDoubt

/-- Pro-rata annual deadline & opt-out rules (`Art. 300(9), (16), (19), (20)`):
    - Provisional pro-rata notification & special pro-rata renunciation deadline: 25 January inclusive!
    - Opt-out (`Art. 300(20)`): 0% deduction on mixed inputs. -/
def proRataNoticeOnTime (year : Int) (submittedDay : Day) : Bool :=
  decide (submittedDay ≤ ymd year 1 25)

def mixedInputDeductibleArt300 (inputVatBani : Rat) (proRataPct : Nat) (optedOutArt300_20 : Bool) : Rat :=
  if optedOutArt300_20 then 0
  else
    let pct := if proRataPct ≤ 100 then proRataPct else 100
    inputVatBani * ((pct : Rat) / 100)

/-- Deduction exercised via VAT return (`Art. 301(1)-(4)`):
    - Within CPF prescription period -> deductible in current or subsequent return (`(2)`).
    - Supplier correction invoice (own initiative or tax audit) after prescription expired ->
      deductible strictly within **1 year** of receiving the correction invoice (`sub sanctiunea decaderii`)! -/
structure ReturnDeductionTimingInput where
  registeredArt316 : Bool
  withinCpfPrescription : Bool
  isSupplierCorrectionInvoice : Bool
  correctionInvoiceReceivedDate : Option CalDate
  returnFilingDate : CalDate
  vatCollectedBani : Rat
  vatDeductibleBani : Rat
deriving DecidableEq, Repr

def canExerciseDeductionViaReturn (x : ReturnDeductionTimingInput) : Bool :=
  if !x.registeredArt316 then false
  else if x.withinCpfPrescription then true
  else if x.isSupplierCorrectionInvoice then
    match x.correctionInvoiceReceivedDate with
    | none => false
    | some recv =>
        let oneYearCap := (addCalendarMonths recv 12).toDay
        decide (x.returnFilingDate.toDay ≤ oneYearCap)
  else false

/-- `Art. 301(4)`: deduction is exercisable even when output VAT is 0 or less than input VAT. -/
def netReturnPositionArt301 (vatCollectedBani : Rat) (vatDeductibleBani : Rat) : Rat :=
  vatCollectedBani - vatDeductibleBani

/-- Non-established taxpayer VAT refund (`Art. 302(1)-(4)` + HG 1/2016 pct. 72 & 74):
    - EU 9th Directive (`(1)(a)`): no reciprocity needed; deadline 30 Sept of following year;
      minimum EUR 400 for sub-annual periods (`3..11 months`), EUR 50 for full year / remainder!
    - Non-EU 13th Directive (`(1)(b)`): requires statutory reciprocity; same EUR 400 / EUR 50 floors!
    - Occasional new vehicle IC supply (`(1)(c)`): refund capped at `min(inputVatPaid, hypotheticalOutputVat)`!
    - Unpaid admin penalties/interest (`(4)`): refund suspended up to unpaid penalty amount! -/
inductive Art302ClaimantKind where
  | euNonEstablished9thDirective                 -- Art. 302(1)(a)
  | nonEuNonEstablished13thDirective (hasReciprocity : Bool) -- Art. 302(1)(b)
  | occasionalNewVehicleIcSeller (hypotheticalRoOutputVatBani : Rat) -- Art. 302(1)(c)
deriving DecidableEq, Repr

structure Art302RefundInput where
  claimant : Art302ClaimantKind
  registeredOrObligedInRo : Bool
  claimPeriodMonths : Nat               -- 3..12 (or <3 only for year-end remainder)
  isFullYearOrYearEndRemainder : Bool
  refundYear : Int
  claimFiledDay : Day
  requestedVatBani : Rat
  eurToRonJan2010RateRon4 : Nat         -- HG 1/2016 pct. 72/74 reference FX (BNR 1 Jan 2010)
  unpaidAdminPenaltyOrInterestBani : Rat
deriving DecidableEq, Repr

structure Art302RefundOutcome where
  eligible : Bool
  approvedBeforeOffsetBani : Rat
  suspendedForUnpaidPenaltiesBani : Rat
  netPayableRefundBani : Rat
deriving DecidableEq, Repr

def evaluateArt302Refund (x : Art302RefundInput) : Art302RefundOutcome :=
  if x.registeredOrObligedInRo then
    { eligible := false, approvedBeforeOffsetBani := 0
      suspendedForUnpaidPenaltiesBani := 0, netPayableRefundBani := 0 }
  else
    let suspendAndPay (approved : Rat) : Art302RefundOutcome :=
      let susp := ratMin approved (ratNonNeg x.unpaidAdminPenaltyOrInterestBani)
      { eligible := true
        approvedBeforeOffsetBani := approved
        suspendedForUnpaidPenaltiesBani := susp
        netPayableRefundBani := approved - susp }
    match x.claimant with
    | .occasionalNewVehicleIcSeller hypOut =>
        -- Art. 302(1)(c): capped at hypothetical taxable supply VAT
        let cap := ratMin (ratNonNeg x.requestedVatBani) (ratNonNeg hypOut)
        suspendAndPay cap
    | .euNonEstablished9thDirective =>
        let deadline := ymd (x.refundYear + 1) 9 30
        let periodOk := x.isFullYearOrYearEndRemainder || decide (3 ≤ x.claimPeriodMonths && x.claimPeriodMonths ≤ 12)
        let minEur : Int := if x.isFullYearOrYearEndRemainder then 50 else 400
        let minBani := eurWholeToRonBani minEur x.eurToRonJan2010RateRon4
        if decide (x.claimFiledDay ≤ deadline) && periodOk && decide (x.requestedVatBani ≥ minBani) then
          suspendAndPay (ratNonNeg x.requestedVatBani)
        else
          { eligible := false, approvedBeforeOffsetBani := 0
            suspendedForUnpaidPenaltiesBani := 0, netPayableRefundBani := 0 }
    | .nonEuNonEstablished13thDirective hasRecip =>
        let deadline := ymd (x.refundYear + 1) 9 30
        let periodOk := x.isFullYearOrYearEndRemainder || decide (3 ≤ x.claimPeriodMonths && x.claimPeriodMonths ≤ 12)
        let minEur : Int := if x.isFullYearOrYearEndRemainder then 50 else 400
        let minBani := eurWholeToRonBani minEur x.eurToRonJan2010RateRon4
        if hasRecip && decide (x.claimFiledDay ≤ deadline) && periodOk && decide (x.requestedVatBani ≥ minBani) then
          suspendAndPay (ratNonNeg x.requestedVatBani)
        else
          { eligible := false, approvedBeforeOffsetBani := 0
            suspendedForUnpaidPenaltiesBani := 0, netPayableRefundBani := 0 }

/-- Statutory VAT refund threshold (`Art. 303(7)`): 5,000 lei = 500,000 bani.
    Negative VAT balance `≤ 5,000 lei` CANNOT be refunded (mandatory carry-forward),
    EXCEPT the pre-insolvency period balance which MUST be claimed via corrected prior return! -/
def vatRefundThresholdBani : Rat := 500000

structure D300NettingInput where
  currentPeriodOutputVatBani : Rat
  currentPeriodInputVatBani : Rat
  priorCarryForwardNegBani : Rat
  priorCarryForwardClaimedRefund : Bool
  auditNegDiffsCommunicatedBani : Rat
  auditNegDiffsSuspendedByCourt : Bool        -- Art. 303(3): excluded while suspended!
  priorUnpaidPayableBani : Rat
  auditPayableDiffsUnpaidBani : Rat
  nonOverdueOrCreditorTablePayableBani : Rat  -- Art. 303(5): excluded from D300!
  isPreInsolvencyOpeningBalance : Bool        -- Art. 303(7): mandatory refund exception!
  requestsRefundOption : Bool
deriving DecidableEq, Repr

inductive D300BalanceDecision where
  | vatPayable (amountBani : Rat)
  | refundEligible (amountBani : Rat)
  | mandatoryCarryForwardUnderThreshold (amountBani : Rat)
  | voluntaryCarryForward (amountBani : Rat)
  | zeroBalanced
deriving DecidableEq, Repr

/-- Full D300 cumulative VAT regularization & `5,000 lei` refund threshold (`Art. 303(1)-(7)`). -/
def evaluateD300NettingArt303 (x : D300NettingInput) : D300BalanceDecision :=
  let currNeg := ratNonNeg (x.currentPeriodInputVatBani - x.currentPeriodOutputVatBani)
  let currPay := ratNonNeg (x.currentPeriodOutputVatBani - x.currentPeriodInputVatBani)
  let carriedNeg := if x.priorCarryForwardClaimedRefund || x.isPreInsolvencyOpeningBalance
                    then 0 else ratNonNeg x.priorCarryForwardNegBani
  let auditNeg := if x.auditNegDiffsSuspendedByCourt then 0 else ratNonNeg x.auditNegDiffsCommunicatedBani
  let cumNeg := currNeg + carriedNeg + auditNeg
  let priorPayNet := ratNonNeg (x.priorUnpaidPayableBani + x.auditPayableDiffsUnpaidBani -
                                ratNonNeg x.nonOverdueOrCreditorTablePayableBani)
  let cumPay := currPay + priorPayNet
  if cumPay > cumNeg then
    .vatPayable (cumPay - cumNeg)
  else if cumNeg > cumPay then
    let netNeg := cumNeg - cumPay
    if x.isPreInsolvencyOpeningBalance then
      -- Art. 303(7) last sentence: mandatory refund via corrected prior return even if <= 5,000 lei
      .refundEligible netNeg
    else if !x.requestsRefundOption then
      .voluntaryCarryForward netNeg
    else if netNeg ≤ vatRefundThresholdBani then
      -- Art. 303(7): "mai mic de 5.000 lei inclusiv" -> mandatory carry-forward!
      .mandatoryCarryForwardUnderThreshold netNeg
    else
      .refundEligible netNeg
  else
    .zeroBalanced

/-- Proportional VAT balance allocation upon corporate demerger (`Art. 303(10)`):
    recipient inherits `balance * shareNum / shareDen`. -/
def demergerVatBalanceShare (balanceBani : Rat) (shareNum : Nat) (shareDen : Nat) : Option Rat :=
  if shareDen == 0 then none
  else some (balanceBani * ((shareNum : Rat) / (shareDen : Rat)))

/-- Adjustment of deductible VAT for non-capital goods and services (`Art. 304(1)-(2)`). -/
inductive NonCapitalAdjustmentEvent where
  | overOrUnderDeductionError (allowedVatBani : Rat) (deductedVatBani : Rat)  -- Art. 304(1)(a)
  | postReturnChangeArt287 (deltaVatBani : Rat)                               -- Art. 304(1)(b)
  | lossOfDeductionRightUndeliveredOrUnused (deductedVatBani : Rat)           -- Art. 304(1)(c)
  | gainOfDeductionRightUndeliveredOrUnused (eligibleVatBani : Rat)           -- Art. 304(1)(c)
  | destroyedOrLost (properlyDemonstrated : Bool) (deductedVatBani : Rat)     -- Art. 304(2)(a)
  | stolen (hasJudicialOrganProof : Bool) (deductedVatBani : Rat)             -- Art. 304(2)(a) 2nd sentence
  | excludedArt270_8_Or_271_5 (deductedVatBani : Rat)                         -- Art. 304(2)(b)
deriving DecidableEq, Repr

/-- Compute the VAT deduction adjustment under `Art. 304(1)-(2)`.
    Negative = adjustment in favor of state (repay/reduce deduction);
    Positive = adjustment in favor of taxpayer (additional deduction);
    Zero = protected safe harbor (force majeure / proved destruction / judicially proved theft / Art. 270(8)). -/
def computeArt304AdjustmentBani (ev : NonCapitalAdjustmentEvent) : Rat :=
  match ev with
  | .overOrUnderDeductionError allowed deducted => allowed - deducted
  | .postReturnChangeArt287 delta => delta
  | .lossOfDeductionRightUndeliveredOrUnused deducted => -ratNonNeg deducted
  | .gainOfDeductionRightUndeliveredOrUnused eligible => ratNonNeg eligible
  | .destroyedOrLost proved deducted => if proved then 0 else -ratNonNeg deducted
  | .stolen hasJudicialProof deducted => if hasJudicialProof then 0 else -ratNonNeg deducted
  | .excludedArt270_8_Or_271_5 _ => 0

/-!
## 9. Persons Liable, EU Cross-Border SME (`310^1`), SME Transitions (`310`, `310^2`),
VAT Registration (`316`, `317`), Fiscal Period (`322`), D390 (`325`), Import Deferral (`326`) & Invoicing (`319`)
-/

/-- Fiscal representative obligation for non-RO established persons (`Arts. 307(7), 308(2), 316(7)`). -/
inductive EstablishmentStatus where
  | establishedInRomania
  | establishedInOtherEuMS
  | establishedOutsideEu
deriving DecidableEq, Repr

inductive FiscalRepRequirement where
  | notNeeded
  | optionalEu
  | mandatoryNonEu
deriving DecidableEq, Repr

def fiscalRepRequirement (est : EstablishmentStatus) : FiscalRepRequirement :=
  match est with
  | .establishedInRomania => .notNeeded
  | .establishedInOtherEuMS => .optionalEu
  | .establishedOutsideEu => .mandatoryNonEu

/-- Person liable to pay VAT across ICAs (`Art. 308`), imports (`Art. 309`), and special domestic cases
    (`Art. 307(3)-(5)`). -/
inductive VatLiabilityOp where
  | intraCommunityAcquisition (est : EstablishmentStatus)     -- Art. 308(1)-(2)
  | importOfGoods                                             -- Art. 309
  | gasOrElectricityNonRoSupplierToRoVatBuyer                 -- Art. 307(3)
  | triangulationSubsequentSupplyRoVatBuyer                   -- Art. 307(4)
  | exitFromArt295CustomsOrVatWarehouse                       -- Art. 307(5)
deriving DecidableEq, Repr

inductive LiablePersonKind where
  | acquirer (rep : FiscalRepRequirement)
  | importer
  | recipientReverseCharge
  | personCausingRegimeExit
deriving DecidableEq, Repr

def personLiableForVat (op : VatLiabilityOp) : LiablePersonKind :=
  match op with
  | .intraCommunityAcquisition est => .acquirer (fiscalRepRequirement est)
  | .importOfGoods => .importer
  | .gasOrElectricityNonRoSupplierToRoVatBuyer => .recipientReverseCharge
  | .triangulationSubsequentSupplyRoVatBuyer => .recipientReverseCharge
  | .exitFromArt295CustomsOrVatWarehouse => .personCausingRegimeExit

/-- Cross-border EU SME VAT exemption scheme for Romanian businesses (`Art. 310^1(1)-(19)`, effective 2025/2026):
    - EU annual turnover ceiling: **EUR 100,000** (`10_000_000` euro-cents) in BOTH current and prior calendar year;
    - Target MS domestic SME ceiling respected in each opted Member State;
    - ANAF assigns `EX` suffix within **35 working days** (`(6)`, `(11)`);
    - Quarterly report due last calendar day of month following quarter (`(13)`);
    - Breach notification due within **15 working days** (`(16)`);
    - Voluntary cessation effective 1st day of next quarter, OR if notified in last month of quarter,
      1st day of the **2nd month** of the next quarter (`(8)`). -/
def euSmeTurnoverCeilingEurCents : Nat := 10000000   -- EUR 100,000.00
def euSmeExIdAssignWorkingDays : Nat := 35           -- Art. 310^1(11)
def euSmeBreachNoticeWorkingDays : Nat := 15         -- Art. 310^1(16)

structure EuCrossBorderSmeInput where
  establishedInRomania : Bool
  priorYearEuTurnoverEurCents : Nat
  currentYearEuTurnoverEurCents : Nat
  targetMsTurnoverEurCents : Nat
  targetMsDomesticCeilingEurCents : Nat
  priorNotificationFiledAndExConfirmed : Bool
deriving DecidableEq, Repr

def isEligibleEuCrossBorderSmeArt310_1 (x : EuCrossBorderSmeInput) : Bool :=
  x.establishedInRomania &&
  x.priorNotificationFiledAndExConfirmed &&
  decide (x.priorYearEuTurnoverEurCents ≤ euSmeTurnoverCeilingEurCents) &&
  decide (x.currentYearEuTurnoverEurCents ≤ euSmeTurnoverCeilingEurCents) &&
  decide (x.targetMsTurnoverEurCents ≤ x.targetMsDomesticCeilingEurCents)

/-- Voluntary cessation effective date under `Art. 310^1(8)` & `Art. 310^2(3)(c)`:
    If notice is received in month 3, 6, 9, or 12 (last month of a quarter), cessation takes effect on the
    1st day of the 2nd month of the following quarter; otherwise on the 1st day of the following quarter! -/
def smeCrossBorderVoluntaryCessationDate (noticeDate : CalDate) : CalDate :=
  let m := noticeDate.month
  let y := noticeDate.year
  if m == 1 || m == 2 then { year := y, month := 4, day := 1 }
  else if m == 3 then { year := y, month := 5, day := 1 }
  else if m == 4 || m == 5 then { year := y, month := 7, day := 1 }
  else if m == 6 then { year := y, month := 8, day := 1 }
  else if m == 7 || m == 8 then { year := y, month := 10, day := 1 }
  else if m == 9 then { year := y, month := 11, day := 1 }
  else if m == 10 || m == 11 then { year := y + 1, month := 1, day := 1 }
  else { year := y + 1, month := 2, day := 1 }

/-- Domestic SME VAT exemption ceiling (`Art. 310(1)`): **395,000 lei** = `39,500,000` bani. -/
def domesticSmeCeilingBani : Nat := 39500000

/-- Domestic SME transition & late-registration regularization (`Art. 310(4)-(10)`). -/
structure DomesticSmeTransitionInput where
  cumulTurnoverBeforeTxnBani : Nat
  currentTxnBani : Nat
  onlyArt292ExemptOps : Bool            -- Art. 310(3): exclusively Art. 292 exempt ops never breach ceiling!
  isNewMeansOfTransportIcSupply : Bool  -- Art. 310(1): excluded from SME exemption
deriving DecidableEq, Repr

inductive DomesticSmeTxnVerdict where
  | exemptUnderSmeRegime
  | exemptIcNewVehicleNotSme            -- Art. 310(1) carve-out -> Art. 294(2)(b)
  | normalVatFromThisTransaction        -- Art. 310(6): normal regime starts with the exceeding transaction!
deriving DecidableEq, Repr

def evaluateDomesticSmeTransaction (x : DomesticSmeTransitionInput) : DomesticSmeTxnVerdict :=
  if x.isNewMeansOfTransportIcSupply then .exemptIcNewVehicleNotSme
  else if x.onlyArt292ExemptOps then .exemptUnderSmeRegime
  else if x.cumulTurnoverBeforeTxnBani + x.currentTxnBani > domesticSmeCeilingBani then
    .normalVatFromThisTransaction
  else
    .exemptUnderSmeRegime

/-- Late/missed SME registration net VAT regularization (`Art. 310(6^1)-(6^2)`):
    positive = VAT payable (`collected - deductible`); negative = negative VAT balance (`deductible - collected`). -/
def smeLateRegistrationNetVatBani (shouldHaveCollectedBani : Rat) (wouldHaveDeductedBani : Rat) : Rat :=
  shouldHaveCollectedBani - wouldHaveDeductedBani

/-- Deregistration window to enter SME exemption (`Art. 310(7)`):
    between 1st and 10th of the month following the fiscal period, provided prior-year & YTD turnover ≤ 395,000 lei. -/
def canRequestSmeDeregistrationArt310_7 (priorYearTurnoverBani : Nat) (ytdTurnoverBani : Nat)
    (requestDayOfMonth : Nat) : Bool :=
  decide (priorYearTurnoverBani ≤ domesticSmeCeilingBani) &&
  decide (ytdTurnoverBani ≤ domesticSmeCeilingBani) &&
  decide (1 ≤ requestDayOfMonth && requestDayOfMonth ≤ 10)

/-- Inbound EU SME applying exemption in Romania (`Art. 310^2(1)-(8)`):
    - EU turnover `≤ EUR 100,000` in current & prior year;
    - RO turnover `≤ 395,000 lei` in current & prior year (1-calendar-year lock-out after breach per `(4)`!). -/
structure InboundEuSmeRoInput where
  estInOtherEuMS : Bool
  priorYearEuEurCents : Nat
  currentYearEuEurCents : Nat
  priorYearRoBani : Nat
  currentYearRoBani : Nat
  exIdValidInRo : Bool
deriving DecidableEq, Repr

def isEligibleInboundEuSmeRoArt310_2 (x : InboundEuSmeRoInput) : Bool :=
  x.estInOtherEuMS &&
  x.exIdValidInRo &&
  decide (x.priorYearEuEurCents ≤ euSmeTurnoverCeilingEurCents) &&
  decide (x.currentYearEuEurCents ≤ euSmeTurnoverCeilingEurCents) &&
  decide (x.priorYearRoBani ≤ domesticSmeCeilingBani) &&
  decide (x.currentYearRoBani ≤ domesticSmeCeilingBani)

/-- Normal VAT registration effective date (`Art. 316(1^1)`) and ex-officio cancellation (`Art. 316(11)`). -/
inductive Art316RegTrigger where
  | atStartupFiscalOrOnrc (regDay : Day)                -- Art. 316(1^1)(a)
  | onSmeCeilingBreach (breachDay : Day)                -- Art. 316(1^1)(b), (f)
  | byVoluntaryOptionRo (requestDay : Day)              -- Art. 316(1^1)(c)
  | nonRoEntityRequest (requestDay : Day)               -- Art. 316(1^1)(d): 5th day after request!
  | onArt310_2Cessation (cessationDay : Day)            -- Art. 316(1^1)(e)
  | exOfficioNonRoDecision (communicationDay : Day)     -- Art. 316(1^1)(g)
deriving DecidableEq, Repr

def art316EffectiveRegDay (tr : Art316RegTrigger) : Day :=
  match tr with
  | .atStartupFiscalOrOnrc d => d
  | .onSmeCeilingBreach d => d
  | .byVoluntaryOptionRo d => d
  | .nonRoEntityRequest d => d + 5
  | .onArt310_2Cessation d => d
  | .exOfficioNonRoDecision d => d

/-- Ex-officio VAT registration cancellation triggers (`Art. 316(11)(a)-(i)`):
    - Declared fiscally inactive `(a)`, fiscal record offense `(c)`, high fiscal risk `(h)`;
    - **6 consecutive monthly** OR **2 consecutive quarterly** unfiled D300 returns `(d)`
      OR zero-activity D300 returns `(e)`! -/
structure Art316CancellationInput where
  declaredInactive : Bool
  fiscalRecordOffenseTriggered : Bool
  usesMonthlyPeriod : Bool
  consecutiveUnfiledReturns : Nat
  consecutiveZeroActivityReturns : Nat
  highFiscalRisk : Bool
  art310_2ExIdActivatedInRo : Bool
deriving DecidableEq, Repr

def triggersArt316Cancellation (x : Art316CancellationInput) : Bool :=
  let periodLimit : Nat := if x.usesMonthlyPeriod then 6 else 2
  x.declaredInactive ||
  x.fiscalRecordOffenseTriggered ||
  decide (x.consecutiveUnfiledReturns ≥ periodLimit) ||
  decide (x.consecutiveZeroActivityReturns ≥ periodLimit) ||
  x.highFiscalRisk ||
  x.art310_2ExIdActivatedInRo

/-- Special VAT registration for ICAs & intra-EU B2B services (`Art. 317(1)-(10)`). -/
structure Art317SpecialRegInput where
  alreadyRegisteredArt316 : Bool
  icaValueCurrentYearBani : Nat
  suppliesIntraEuB2bServices : Bool       -- Art. 317(1)(b)
  receivesIntraEuB2bServices : Bool       -- Art. 317(1)(c)
  flatRateFarmerIcSupply : Bool           -- Art. 317(1)(d)
deriving DecidableEq, Repr

def mustRegisterSpecialVatArt317 (x : Art317SpecialRegInput) : Bool :=
  if x.alreadyRegisteredArt316 then false
  else
    decide (x.icaValueCurrentYearBani > icaCeilingRonBani) ||
    x.suppliesIntraEuB2bServices ||
    x.receivesIntraEuB2bServices ||
    x.flatRateFarmerIcSupply

/-- `Art. 317(5), (6), (8)` deregistration lock-in periods:
    - Mandatory ICA `(1)(a)`: after expiry of 1 following calendar year (`requestYear ≥ regYear + 2`);
    - Optional ICA `(2)`: after expiry of 2 following calendar years (`requestYear ≥ regYear + 3`);
    - Intra-EU services / farmer `(1)(b)-(d)`: after expiry of registration calendar year (`requestYear ≥ regYear + 1`). -/
inductive Art317RegBasis where
  | mandatoryIcaOverCeiling               -- Art. 317(5): 1 following calendar year
  | voluntaryIcaOption                    -- Art. 317(6): 2 following calendar years
  | intraEuServicesOrFarmer               -- Art. 317(8): current calendar year
deriving DecidableEq, Repr

def canDeregisterArt317 (basis : Art317RegBasis) (regYear : Int) (requestYear : Int)
    (priorYrIcaBani : Nat) (currYrIcaBani : Nat) : Bool :=
  let belowCeiling := decide (priorYrIcaBani ≤ icaCeilingRonBani) &&
                      decide (currYrIcaBani ≤ icaCeilingRonBani)
  match basis with
  | .mandatoryIcaOverCeiling => decide (requestYear ≥ regYear + 2) && belowCeiling
  | .voluntaryIcaOption => decide (requestYear ≥ regYear + 3) && belowCeiling
  | .intraEuServicesOrFarmer => decide (requestYear ≥ regYear + 1)

/-- VAT fiscal period (`Art. 322(1)-(8)` + HG 1/2016 pct. 103):
    - Default = monthly `(1)`.
    - Quarterly if prior-year turnover `≤ EUR 100,000` (at Dec 31 prior-year BNR rate: `eur100kInBani`)
      AND zero ICAs in prior year `(2)`.
    - Mid-year SME registration `(4)`: annualized turnover `turnover * 12 ≤ ceiling * activeMonths`.
    - Mid-year ICA switch `(7)(a)-(c)`:
      * Month 1 of quarter -> monthly from Month 1 of quarter;
      * Month 2 of quarter -> Months 1–2 form distinct 2-month period, monthly from Month 3;
      * Month 3 of quarter -> monthly from Month 1 of next quarter!
    - Notice due within **5 working days** of month-end `(8)`; locked monthly for current + next year! -/
inductive VatFiscalPeriod where
  | monthly
  | quarterly
deriving DecidableEq, Repr

def determineAnnualFiscalPeriodArt322 (priorYearTurnoverBani : Nat) (hadIcaInPriorYear : Bool)
    (bnrDec31PriorYear : BnrRate) : VatFiscalPeriod :=
  if hadIcaInPriorYear then .monthly
  else if priorYearTurnoverBani ≤ eur100kInBani bnrDec31PriorYear then .quarterly
  else .monthly

/-- Mid-year SME registration annualized fiscal period check (`Art. 322(4)`):
    exact cross-multiplication `turnoverBani * 12 ≤ eur100kInBani * activeMonths` (zero truncation!). -/
def determineMidYearSmeFiscalPeriodArt322_4 (obtainedTurnoverBani : Nat) (activeMonths : Nat)
    (hadIcaBeforeReg : Bool) (bnrDec31PriorYear : BnrRate) : VatFiscalPeriod :=
  if hadIcaBeforeReg || activeMonths == 0 then .monthly
  else if obtainedTurnoverBani * 12 ≤ eur100kInBani bnrDec31PriorYear * activeMonths then .quarterly
  else .monthly

inductive QuarterlyToMonthlySwitch where
  | monthlyFromMonth1OfQuarter            -- Art. 322(7)(a)
  | twoMonthPeriodThenMonth3Monthly       -- Art. 322(7)(b)
  | monthlyFromNextQuarter                -- Art. 322(7)(c)
deriving DecidableEq, Repr

/-- Determine the exact transition when a quarterly VAT payer performs a taxable ICA in `icaMonth` (`1..12`)
    (`Art. 322(7)(a)-(c)`). -/
def quarterlyIcaSwitchArt322_7 (icaMonth : Nat) : QuarterlyToMonthlySwitch :=
  let posInQuarter := (icaMonth - 1) % 3  -- 0 = month 1, 1 = month 2, 2 = month 3
  if posInQuarter == 0 then .monthlyFromMonth1OfQuarter
  else if posInQuarter == 1 then .twoMonthPeriodThenMonth3Monthly
  else .monthlyFromNextQuarter

/-- D390 VIES recapitulative statement (`Art. 325(1)-(4)`):
    - Mandatory monthly filing by 25th of following month ONLY for months with chargeable intra-EU ops `(4)`;
    - Brexit rule `(1^2), (2^1)`: UK operations excluded EXCEPT goods movements to/from Northern Ireland! -/
inductive D390OperationCode where
  | codeL_exemptIcSupply                  -- Art. 325(1)(a), (f)
  | codeT_triangulation                   -- Art. 325(1)(b)
  | codeP_intraEuB2bServiceSupplied       -- Art. 325(1)(c)
  | codeA_taxableIca                      -- Art. 325(1)(d)
  | codeS_intraEuB2bServiceReceived       -- Art. 325(1)(e)
  | callOffStockMovement                  -- Art. 325(1^1)
deriving DecidableEq, Repr

inductive CounterpartyJurisdiction where
  | euMemberState
  | ukGreatBritain
  | ukNorthernIreland
  | nonEuThirdCountry
deriving DecidableEq, Repr

/-- Whether an operation must be reported in D390 under `Art. 325(1)-(2^1)`. -/
def isReportableInD390 (op : D390OperationCode) (counterparty : CounterpartyJurisdiction) : Bool :=
  match counterparty with
  | .euMemberState => true
  | .nonEuThirdCountry | .ukGreatBritain => false
  | .ukNorthernIreland =>
      -- Art. 325(1^2) & (2^1): ONLY operations involving goods movements in/from Northern Ireland!
      match op with
      | .codeL_exemptIcSupply | .codeT_triangulation | .codeA_taxableIca | .callOffStockMovement => true
      | .codeP_intraEuB2bServiceSupplied | .codeS_intraEuB2bServiceReceived => false

/-- D390 filing obligation & 25th-of-next-month statutory deadline (`Art. 325(2), (4)`). -/
def d390DeadlineIfRequired (year : Int) (month : Nat) (hasReportableOpsInMonth : Bool) :
    Option CalDate :=
  if hasReportableOpsInMonth then some (twentyFifthOfNextMonth year month) else none

/-- Import VAT payment vs customs deferral / reverse charge in D300 (`Art. 326(3)-(5)`). -/
def importDeferralMin6MonthVolumeBani : Nat := 5000000000  -- 50,000,000 lei = 5,000,000,000 bani

structure ImportDeferralCertCriteria where
  registeredArt316 : Bool
  noAnafTaxArrears : Bool                       -- Art. 326(4^1)(a)
  noOtherBudgetaryArrearsDeclared : Bool        -- Art. 326(4^1)(a^1)
  last6MonthsNonExciseImportsBani : Nat         -- Art. 326(4^1)(b): >= 50,000,000 lei
  noCustomsDebts : Bool                         -- Art. 326(4^1)(c)
  monthsRegisteredForVat : Nat                  -- Art. 326(4^1)(d): >= 6 months
  notInsolventOrReorgOrLiquidation : Bool       -- Art. 326(4^1)(e)
deriving DecidableEq, Repr

def qualifiesForImportDeferralCertArt326_4_1 (c : ImportDeferralCertCriteria) : Bool :=
  c.registeredArt316 &&
  c.noAnafTaxArrears &&
  c.noOtherBudgetaryArrearsDeclared &&
  decide (c.last6MonthsNonExciseImportsBani ≥ importDeferralMin6MonthVolumeBani) &&
  c.noCustomsDebts &&
  decide (c.monthsRegisteredForVat ≥ 6) &&
  c.notInsolventOrReorgOrLiquidation

inductive ImportVatPaymentMode where
  | payAtCustoms                                -- Art. 326(3)
  | deferViaD300ReverseCharge                   -- Art. 326(4)-(5)
deriving DecidableEq, Repr

def importVatPaymentModeArt326 (registeredArt316 : Bool) (hasDeferralCert : Bool)
    (usesUccCentralizedClearance : Bool) (usesUccDeclarantRecords : Bool)
    (isArt331ReverseChargeImportGood : Bool) : ImportVatPaymentMode :=
  if registeredArt316 &&
     (hasDeferralCert || usesUccCentralizedClearance || usesUccDeclarantRecords ||
      isArt331ReverseChargeImportGood)
  then .deferViaD300ReverseCharge
  else .payAtCustoms

/-- Invoicing rules (`Art. 319(1)-(23)`):
    - Mandatory RO e-Factura for domestic B2B between RO-established taxable persons (`(1^1)`);
    - Prosumer exemption for individuals `≤ 27 kW` (`(10)(d)`);
    - Deadline: 15th of following month for exempt IC supplies `(15)`, general ops & advances `(16)`,
      and buyer self-invoice for missing credit note `(3)`;
    - Simplified invoice (`(12)-(14)`):
      * Prohibited for distance sales `(6)(b)`, exempt IC supplies `(6)(c)`, and cross-border B2B reverse charge `(14)`;
      * Direct eligibility: total incl. VAT `≤ EUR 100` (`(12)(a)`), modifying doc (`(12)(b)`), or SME `Art. 310/310^2` (`(12)(c)`);
      * OMFP-approved eligibility: `EUR 100 < total incl. VAT < EUR 400` (`(13)(a)`, strict `< 400 EUR`!);
    - Summary invoice (`(17)`): same client, max 1 calendar month, delivery docs attached;
    - Third-party billing (`(19)`): prohibited if third party established in country without mutual assistance;
    - Foreign currency (`(23)`): permitted provided VAT amount is shown in RON at Art. 290 rate! -/
def prosumerInvoicingExemptionMaxKw : Nat := 27

def isProsumerExemptFromInvoicingArt319_10_d (isIndividualNotOug44 : Bool)
    (installedPowerKw : Nat) : Bool :=
  isIndividualNotOug44 && decide (installedPowerKw ≤ prosumerInvoicingExemptionMaxKw)

def mandatoryRoEFacturaArt319_1_1 (supplierEstInRo : Bool) (buyerEstInRo : Bool)
    (bothTaxablePersons : Bool) : Bool :=
  supplierEstInRo && buyerEstInRo && bothTaxablePersons

inductive SimplifiedInvoiceEligibility where
  | prohibitedByArt319_14
  | allowedDirectArt319_12
  | allowedWithOmfpApprovalArt319_13
  | fullInvoiceRequired
deriving DecidableEq, Repr

structure SimplifiedInvoiceInput where
  isDistanceSaleOrExemptIcOrCrossBorderRc : Bool  -- Art. 319(14) prohibition
  isModifyingDocArt319_2 : Bool                   -- Art. 319(12)(b)
  isSmeExemptArt310Or310_2 : Bool                 -- Art. 319(12)(c)
  totalInclVatBani : Rat
  art290RateRon4 : Nat
  hasOmfpSectorApproval : Bool                    -- Art. 319(13)
deriving DecidableEq, Repr

def evaluateSimplifiedInvoiceArt319 (x : SimplifiedInvoiceInput) : SimplifiedInvoiceEligibility :=
  if x.isDistanceSaleOrExemptIcOrCrossBorderRc then
    .prohibitedByArt319_14
  else
    let eur100Bani := eurWholeToRonBani 100 x.art290RateRon4
    let eur400Bani := eurWholeToRonBani 400 x.art290RateRon4
    if x.isModifyingDocArt319_2 || x.isSmeExemptArt310Or310_2 || decide (x.totalInclVatBani ≤ eur100Bani) then
      .allowedDirectArt319_12
    else if x.hasOmfpSectorApproval && decide (x.totalInclVatBani < eur400Bani) then
      .allowedWithOmfpApprovalArt319_13
    else
      .fullInvoiceRequired

/-- Summary invoice validity (`Art. 319(17)`): same client, operations within 1 calendar month, docs attached. -/
def isSummaryInvoiceValidArt319_17 (sameClient : Bool) (withinOneCalendarMonth : Bool)
    (allDeliveryDocsAttached : Bool) : Bool :=
  sameClient && withinOneCalendarMonth && allDeliveryDocsAttached

/-- Third-party & self-billing validity (`Art. 319(18)-(19)`). -/
def isThirdPartyBillingAllowedArt319_19 (thirdPartyHasMutualAssistanceInstrument : Bool) : Bool :=
  thirdPartyHasMutualAssistanceInstrument

/-- Invoice deadline (`Art. 319(3), (15), (16)`): 15th of the calendar month following the event. -/
def invoiceDeadlineArt319 (eventDate : CalDate) : CalDate :=
  fifteenthOfNextMonth eventDate.year eventDate.month

/-- Foreign-currency invoice compliance (`Art. 319(23)`): VAT amount must be expressed in RON. -/
def foreignCurrencyInvoiceCompliantArt319_23 (vatExpressedInRon : Bool) : Bool :=
  vatExpressedInRon

/-!
## 10. Universal Soundness Theorems & HG 1/2016 Title VII Worked-Example Kernel Oracles
-/

-- === 10.1 Universal Algebraic & Boundary Invariants ===

/-- `Art. 315^5(2)` SGR neutrality theorem: for any producer, distributor, or retailer, changing the SGR
    guarantee amount NEVER alters the VAT taxable base or output VAT! -/
theorem sgr_retailer_guarantee_neutral (netPrice g1 g2 ret : Int) (y : Int) (dl : Day) (r : Rate) :
    (evaluateSgrVat { actor := .producerDistributorOrRetailer, productNetPriceBani := netPrice
                      sgrGuaranteeCollectedBani := g1, sgrGuaranteesReturnedBani := ret
                      calendarYear := y, annualFinStatementsDeadlineDay := dl, vatRate := r }).taxableBaseBani =
    (evaluateSgrVat { actor := .producerDistributorOrRetailer, productNetPriceBani := netPrice
                      sgrGuaranteeCollectedBani := g2, sgrGuaranteesReturnedBani := ret
                      calendarYear := y, annualFinStatementsDeadlineDay := dl, vatRate := r }).taxableBaseBani := by
  rfl

/-- `Art. 292(3)` option-to-tax override: whenever a taxable person opts to tax a real-estate supply,
    the supply is ALWAYS taxable regardless of building age or transformation cost. -/
theorem art292_option_to_tax_always_taxable (r : RealEstateSupplyInput)
    (hopt : r.optedToTaxArt292_3 = true) :
    isRealEstateSupplyTaxable r = true := by
  simp [isRealEstateSupplyTaxable, hopt]

/-- `Art. 292(2)(f) pct. 4` exact 50% transformation boundary:
    at `cost = 500,000 lei` on `postVal = 1,000,000 lei` -> NEW building (`true`);
    at `cost = 499,999.99 lei` (`49,999,999 bani`) -> OLD building (`false`)! -/
theorem art292_50pct_exact_boundary :
    meetsFiftyPercentTransformationTest 50000000 100000000 = true ∧
    meetsFiftyPercentTransformationTest 49999999 100000000 = false := by
  decide +kernel

/-- `Art. 292(2)(f) pct. 3` new-building Dec 31 next-year window:
    first occupied in 2025 -> taxable through 2026-12-31, exempt starting 2027! -/
theorem art292_new_building_window_boundary :
    isWithinNewBuildingWindow 2026 2025 = true ∧
    isWithinNewBuildingWindow 2027 2025 = false := by
  decide +kernel

/-- `Art. 270^1(4)` call-off stock 12-month boundary:
    arriving 2026-03-10 -> withdrawal on 2027-03-10 is exempt IC supply; withdrawal on 2027-03-11
    triggers deemed IC transfer on 2027-03-11 (day after 12-month expiry)! -/
theorem call_off_stock_12_month_boundary :
    let base : CallOffStockCase :=
      { romaniaIsDispatchMS := true
        supplierNotEstInDestMS := true
        customerVatIdKnownAtDispatch := true
        recordedInRegisterAndD390 := true
        arrivalDate := { year := 2026, month := 3, day := 10 }
        withdrawalDate := some { year := 2027, month := 3, day := 10 }
        returnedToOriginDate := none
        returnRecordedInRegister := false
        substitutedCustomerValid := false
        substitutionRecordedInRegister := false
        breachOrThirdPartySaleOrOtherCountryDate := none
        lossTheftDestructionDate := none
        lossDiscoveryDate := none }
    evaluateCallOffStock base = .exemptIcSupplyAndIca (ymd 2027 3 10) ∧
    evaluateCallOffStock { base with withdrawalDate := some { year := 2027, month := 3, day := 11 } } =
      .deemedTransferOnExpiry (ymd 2027 3 11) ∧
    evaluateCallOffStock { base with withdrawalDate := none } =
      .deemedTransferOnExpiry (ymd 2027 3 11) := by
  decide +kernel

/-- `Art. 271(4)(a)` 50%-capped vehicle exclusion: private use of a car capped at 50% under Art. 298
    is NOT a deemed service! -/
theorem art271_50pct_capped_vehicle_not_deemed_service :
    classifyServiceOperation (.nonBusinessUseOfNonCapitalGood true true) = .outsideServiceScope ∧
    classifyServiceOperation (.nonBusinessUseOfNonCapitalGood true false) = .deemedService := by
  decide +kernel

/-- `Art. 274^1` SPV vs MPV voucher contrast:
    SPV taxed on transfer (redemption excess only); MPV not taxed on transfer (full value on redemption). -/
theorem voucher_spv_vs_mpv_contrast :
    let spvRedeem := evaluateVoucher
      { placeKnownAtIssue := true, vatDueKnownAtIssue := true, actingInOwnName := true
        isRedemptionNotTransfer := true, issuerDiffersFromSupplier := true
        voucherFaceValueBani := 10000, totalSupplyConsiderationBani := 15000
        identifiableDistributionServiceBani := 0 }
    let mpvTransfer := evaluateVoucher
      { placeKnownAtIssue := true, vatDueKnownAtIssue := false, actingInOwnName := true
        isRedemptionNotTransfer := false, issuerDiffersFromSupplier := true
        voucherFaceValueBani := 10000, totalSupplyConsiderationBani := 15000
        identifiableDistributionServiceBani := 1200 }
    spvRedeem.kind = .singlePurpose ∧
    spvRedeem.redemptionIndependentSupplyBaseBani = 5000 ∧
    spvRedeem.deemedSupplierToIssuerBaseBani = 10000 ∧
    mpvTransfer.kind = .multiPurpose ∧
    mpvTransfer.transferInVatScope = false ∧
    mpvTransfer.distributionServiceInScopeBani = 1200 := by
  decide +kernel

/-- `Art. 276(5)` triangulation safety-net relief: valid triangulation ALWAYS eliminates safety-net VAT! -/
theorem art276_triangulation_eliminates_safety_net (x : PlaceOfIcaInput)
    (htri : x.isValidTriangulation = true) :
    (determinePlaceOfIca x).safetyNetApplies = false := by
  unfold determinePlaceOfIca
  split <;> rfl

/-- `Art. 279(2)-(3)` Calafat–Vidin bridge: toll direction completely determines RO vs BG territory. -/
theorem calafat_vidin_toll_asymmetry :
    calafatVidinPlaceOfSupply .tollRoToBg = .romania ∧
    calafatVidinPlaceOfSupply .tollBgToRo = .bulgaria ∧
    calafatVidinPlaceOfSupply (.maintenanceOrRepair true) = .romania ∧
    calafatVidinPlaceOfSupply (.maintenanceOrRepair false) = .bulgaria := by
  decide +kernel

/-- `Art. 285(4)-(5)` national defense import 30-day deferral theorem. -/
theorem art285_defense_import_adds_30_days (d : Day) :
    importChargeabilityDay (.nationalDefenseImport d) = importChargeabilityDay (.standardImport d) + 30 := by
  rfl

/-- `Art. 294^1` diplomatic vehicle 2-year recapture boundary & exceptions. -/
theorem art294_1_diplomatic_vehicle_boundary :
    let base : DiplomaticVehicleSaleInput :=
      { firstExemptImportOrAcqDate := { year := 2025, month := 6, day := 1 }
        saleDate := { year := 2027, month := 5, day := 31 }
        isExportedByOriginalBuyer := false
        buyerAlsoExemptDiplomat := false
        isDestroyedOrStolenWithProof := false }
    diplomaticVehicleVatRecaptureDue base = true ∧
    diplomaticVehicleVatRecaptureDue { base with saleDate := { year := 2027, month := 6, day := 1 } } = false ∧
    diplomaticVehicleVatRecaptureDue { base with buyerAlsoExemptDiplomat := true } = false := by
  decide +kernel

/-- `Art. 303(7)` exact `5,000 lei` refund threshold & insolvency exception:
    - `5,000.00 lei` (`500,000 bani`) -> mandatory carry-forward!
    - `5,000.01 lei` (`500,001 bani`) -> refund eligible!
    - Pre-insolvency balance `3,000 lei` -> mandatory refund despite `≤ 5,000 lei`! -/
theorem art303_5000_lei_exact_boundary :
    let mk (inVat : Rat) (insolv : Bool) : D300NettingInput :=
      { currentPeriodOutputVatBani := 0, currentPeriodInputVatBani := inVat
        priorCarryForwardNegBani := 0, priorCarryForwardClaimedRefund := false
        auditNegDiffsCommunicatedBani := 0, auditNegDiffsSuspendedByCourt := false
        priorUnpaidPayableBani := 0, auditPayableDiffsUnpaidBani := 0
        nonOverdueOrCreditorTablePayableBani := 0
        isPreInsolvencyOpeningBalance := insolv, requestsRefundOption := true }
    evaluateD300NettingArt303 (mk 500000 false) = .mandatoryCarryForwardUnderThreshold 500000 ∧
    evaluateD300NettingArt303 (mk 500001 false) = .refundEligible 500001 ∧
    evaluateD300NettingArt303 (mk 300000 true) = .refundEligible 300000 := by
  decide +kernel

/-- `Art. 304(2)(a)` theft vs unjustified missing stock: judicial organ proof protects deduction;
    missing judicial proof triggers full negative VAT adjustment! -/
theorem art304_theft_judicial_proof_guard (v : Rat) (hv : 0 ≤ v) :
    computeArt304AdjustmentBani (.stolen true v) = 0 ∧
    computeArt304AdjustmentBani (.stolen false v) = -v := by
  simp [computeArt304AdjustmentBani, ratNonNeg, ratMax, hv]

/-- `Art. 310^1` EUR 100,000 EU SME ceiling exact boundary & voluntary cessation last-month shift (`Art. 310^1(8)`). -/
theorem art310_1_eu_sme_ceiling_and_cessation :
    let base : EuCrossBorderSmeInput :=
      { establishedInRomania := true
        priorYearEuTurnoverEurCents := 9500000
        currentYearEuTurnoverEurCents := 10000000
        targetMsTurnoverEurCents := 3000000
        targetMsDomesticCeilingEurCents := 5000000
        priorNotificationFiledAndExConfirmed := true }
    isEligibleEuCrossBorderSmeArt310_1 base = true ∧
    isEligibleEuCrossBorderSmeArt310_1 { base with currentYearEuTurnoverEurCents := 10000001 } = false ∧
    smeCrossBorderVoluntaryCessationDate { year := 2026, month := 2, day := 15 } = { year := 2026, month := 4, day := 1 } ∧
    smeCrossBorderVoluntaryCessationDate { year := 2026, month := 3, day := 15 } = { year := 2026, month := 5, day := 1 } := by
  decide +kernel

/-- `Art. 310(6)` 395,000 lei SME threshold immediate switch on the exceeding transaction! -/
theorem art310_395k_lei_exceeding_txn_boundary :
    evaluateDomesticSmeTransaction
      { cumulTurnoverBeforeTxnBani := 39000000, currentTxnBani := 500000
        onlyArt292ExemptOps := false, isNewMeansOfTransportIcSupply := false } = .exemptUnderSmeRegime ∧
    evaluateDomesticSmeTransaction
      { cumulTurnoverBeforeTxnBani := 39000000, currentTxnBani := 500001
        onlyArt292ExemptOps := false, isNewMeansOfTransportIcSupply := false } = .normalVatFromThisTransaction := by
  decide +kernel

/-- `Art. 317(1)(a)` & `Art. 268(4)(b)` 34,000 lei (EUR 10,000) ICA ceiling exact boundary. -/
theorem art317_34000_lei_ica_ceiling_boundary :
    mustRegisterSpecialVatArt317
      { alreadyRegisteredArt316 := false, icaValueCurrentYearBani := 3400000
        suppliesIntraEuB2bServices := false, receivesIntraEuB2bServices := false
        flatRateFarmerIcSupply := false } = false ∧
    mustRegisterSpecialVatArt317
      { alreadyRegisteredArt316 := false, icaValueCurrentYearBani := 3400001
        suppliesIntraEuB2bServices := false, receivesIntraEuB2bServices := false
        flatRateFarmerIcSupply := false } = true := by
  decide +kernel

/-- `Art. 319(12)-(14)` simplified invoice EUR 100 & strict `< EUR 400` boundaries (at 5.0000 RON/EUR). -/
theorem art319_simplified_invoice_boundaries :
    let mk (tot : Rat) (omfp : Bool) (prohib : Bool) : SimplifiedInvoiceInput :=
      { isDistanceSaleOrExemptIcOrCrossBorderRc := prohib
        isModifyingDocArt319_2 := false, isSmeExemptArt310Or310_2 := false
        totalInclVatBani := tot, art290RateRon4 := 50000, hasOmfpSectorApproval := omfp }
    evaluateSimplifiedInvoiceArt319 (mk 50000 false false) = .allowedDirectArt319_12 ∧
    evaluateSimplifiedInvoiceArt319 (mk 50001 true false) = .allowedWithOmfpApprovalArt319_13 ∧
    evaluateSimplifiedInvoiceArt319 (mk 199999 true false) = .allowedWithOmfpApprovalArt319_13 ∧
    evaluateSimplifiedInvoiceArt319 (mk 200000 true false) = .fullInvoiceRequired ∧
    evaluateSimplifiedInvoiceArt319 (mk 10000 true true) = .prohibitedByArt319_14 := by
  decide +kernel

/-- `Art. 322(2),(7)` fiscal period EUR 100,000 ceiling & month 1/2/3 ICA switch exhaustiveness. -/
theorem art322_fiscal_period_and_ica_switch :
    let rate5 : BnrRate := { ron4 := 50000, pos := by omega }
    determineAnnualFiscalPeriodArt322 50000000 false rate5 = .quarterly ∧
    determineAnnualFiscalPeriodArt322 50000001 false rate5 = .monthly ∧
    determineAnnualFiscalPeriodArt322 10000000 true rate5 = .monthly ∧
    quarterlyIcaSwitchArt322_7 4 = .monthlyFromMonth1OfQuarter ∧
    quarterlyIcaSwitchArt322_7 5 = .twoMonthPeriodThenMonth3Monthly ∧
    quarterlyIcaSwitchArt322_7 6 = .monthlyFromNextQuarter := by
  decide +kernel

/-- `Art. 325(1^2),(2^1)` Brexit D390 rule: Great Britain excluded; Northern Ireland goods ONLY! -/
theorem art325_brexit_northern_ireland_carveout :
    isReportableInD390 .codeL_exemptIcSupply .ukGreatBritain = false ∧
    isReportableInD390 .codeL_exemptIcSupply .ukNorthernIreland = true ∧
    isReportableInD390 .codeP_intraEuB2bServiceSupplied .ukNorthernIreland = false ∧
    d390DeadlineIfRequired 2026 3 true = some { year := 2026, month := 4, day := 25 } ∧
    d390DeadlineIfRequired 2026 3 false = none := by
  decide +kernel

/-- `Art. 326(4^1)` import VAT deferral certificate 50,000,000 lei & 6-month VAT registration boundaries. -/
theorem art326_import_deferral_50m_boundary :
    let base : ImportDeferralCertCriteria :=
      { registeredArt316 := true, noAnafTaxArrears := true, noOtherBudgetaryArrearsDeclared := true
        last6MonthsNonExciseImportsBani := 5000000000, noCustomsDebts := true
        monthsRegisteredForVat := 6, notInsolventOrReorgOrLiquidation := true }
    qualifiesForImportDeferralCertArt326_4_1 base = true ∧
    qualifiesForImportDeferralCertArt326_4_1 { base with last6MonthsNonExciseImportsBani := 4999999999 } = false ∧
    qualifiesForImportDeferralCertArt326_4_1 { base with monthsRegisteredForVat := 5 } = false := by
  decide +kernel

-- === 10.2 HG 1/2016 Title VII Worked-Example Kernel Oracles (Historical vs 2026 Rate Drift) ===

/-- **HG 1/2016 Worked Example #44 (`Art. 284` + `Art. 290` + `Art. 291(8)`)**:
    ICA advance 1,000 EUR on 2015-12-12 (FX 4.41, 24% -> `1,058.40 lei` = `105,840 bani`);
    balance 5,000 EUR on 2016-01-16 (FX 4.45, 20% -> `4,450.00 lei` = `445,000 bani`);
    10% credit note on 2016-08-05 adjusts each tranche at its original rate & FX:
    `-105.84 lei` (`10,584 bani`) and `-445.00 lei` (`44,500 bani`).
    Also verifies 2026 drift: under 2026 21% standard rate, 5,000 EUR @ 4.45 yields `4,672.50 lei` (`467,250 bani`)! -/
theorem hg_1_2016_ex44_ica_advance_fx_and_credit_note :
    let r2015 := importOrIcaVatRate (ymd 2015 12 12) false
    let r2016 := importOrIcaVatRate (ymd 2016 1 16) false
    let r2026 := importOrIcaVatRate (ymd 2026 1 16) false
    let advBase := eurWholeToRonBani 1000 44100
    let balBase := eurWholeToRonBani 5000 44500
    let advVat := advBase * r2015.toRat
    let balVat2016 := balBase * r2016.toRat
    let balVat2026 := balBase * r2026.toRat
    let adjAdv10Pct := advVat * ((10 : Rat) / 100)
    let adjBal10Pct := balVat2016 * ((10 : Rat) / 100)
    advVat = 105840 ∧
    balVat2016 = 445000 ∧
    adjAdv10Pct = 10584 ∧
    adjBal10Pct = 44500 ∧
    balVat2026 = 467250 := by
  decide +kernel

/-- **HG 1/2016 Worked Examples #47 & #48 (`Arts. 283(1), 284(2), 325`)**:
    IC supply / ICA delivery on 2016-01-25:
    - Ex #47: invoice on 2016-02-12 (≤ 15th of Feb) -> chargeability 2016-02-12 (Feb D390 due 2016-03-25);
    - Ex #48: invoice on 2016-01-29 (same month) -> chargeability 2016-01-29 (Jan D390 due 2016-02-25);
    - Uninvoiced by Feb 15 -> chargeability capped at 2016-02-15! -/
theorem hg_1_2016_ex47_ex48_ic_chargeability :
    let deliv : CalDate := { year := 2016, month := 1, day := 25 }
    icSupplyOrIcaChargeabilityDay deliv (some { year := 2016, month := 2, day := 12 }) = ymd 2016 2 12 ∧
    icSupplyOrIcaChargeabilityDay deliv (some { year := 2016, month := 1, day := 29 }) = ymd 2016 1 29 ∧
    icSupplyOrIcaChargeabilityDay deliv none = ymd 2016 2 15 ∧
    icSupplyOrIcaChargeabilityDay deliv (some { year := 2016, month := 2, day := 20 }) = ymd 2016 2 15 := by
  decide +kernel

/-- **HG 1/2016 Worked Example #60 (`Art. 282(10)` cash accounting price discount)**:
    Invoice 2016-01-10: 5,000 lei + 20% VAT = 1,000 lei (non-chargeable `100,000 bani`).
    Receipt 2016-03-20: 2,000 lei -> collected VAT `2,000 * 20/120 = 333.33... lei` (rounded 333 lei in HG text,
    leaving `667 lei = 66,700 bani` non-chargeable).
    Discount 10% on 2016-04-25 -> VAT reduction `100 lei = 10,000 bani` reduces non-chargeable VAT to
    `567 lei = 56,700 bani` with `0` immediate chargeable VAT adjustment (`Art. 282(10)(c)`)!
    (Under 2026 21% rate: initial VAT = `1,050 lei`, 10% discount VAT = `105 lei`.) -/
theorem hg_1_2016_ex60_cash_accounting_discount :
    let res := cashAccountingArt287Reduction 66700 10000
    let vat2016 := (500000 : Rat) * (standardVatRateOn (ymd 2016 1 10)).toRat
    let vat2026 := (500000 : Rat) * (standardVatRateOn (ymd 2026 1 10)).toRat
    vat2016 = 100000 ∧
    vat2026 = 105000 ∧
    res.newNonChargeableVatBani = 56700 ∧
    res.immediateChargeableReductionBani = 0 := by
  decide +kernel

/-- **HG 1/2016 Worked Examples #61 & #62 (`Art. 290(2)` + `Art. 291(6)` FX advance & rate regularization)**:
    - Ex #61: 1,000 EUR advance @ 4.50 + 4,000 EUR delivery balance @ 4.40 -> base `22,100 lei` (`2,210,000 bani`),
      VAT @ 2016 20% = `4,420 lei` (`442,000 bani`); under 2026 21% = `4,641 lei` (`464,100 bani`)!
    - Ex #62: 2,000 EUR Dec 2015 advance @ 4.45 (24% = `2,136 lei`) + 4,000 EUR Jan 2016 balance @ 4.50 ->
      base `26,900 lei` (`2,690,000 bani`), regularized VAT @ 2016 20% = `5,380 lei` (`538,000 bani`);
      under 2026 21% = `5,649 lei` (`564,900 bani`)! -/
theorem hg_1_2016_ex61_ex62_fx_advance_regularization :
    let base61 := fxAdvanceRegularizedBaseBani 100000 45000 500000 44000
    let vat61_2016 := base61 * (standardVatRateOn (ymd 2016 4 1)).toRat
    let vat61_2026 := base61 * (standardVatRateOn (ymd 2026 4 1)).toRat
    let base62 := fxAdvanceRegularizedBaseBani 200000 44500 600000 45000
    let adv62_2015 := eurWholeToRonBani 2000 44500 * (standardVatRateOn (ymd 2015 12 15)).toRat
    let vat62_2016 := base62 * (standardVatRateOn (ymd 2016 1 15)).toRat
    let vat62_2026 := base62 * (standardVatRateOn (ymd 2026 1 15)).toRat
    base61 = 2210000 ∧ vat61_2016 = 442000 ∧ vat61_2026 = 464100 ∧
    adv62_2015 = 213600 ∧ base62 = 2690000 ∧ vat62_2016 = 538000 ∧ vat62_2026 = 564900 := by
  decide +kernel

/-- **HG 1/2016 Worked Example #63 (`Art. 290(2)` cash-accounting FX valuation date)**:
    Supply 7,000 EUR on 2016-02-20 (FX 4.50), invoiced 2016-03-10, paid 2016-05-15 (FX 4.40).
    `Art. 290(2)` freezes the FX date at the hypothetical normal chargeability date `2016-02-20` (FX 4.50)
    — NOT the payment date `2016-05-15`!
    Base = `31,500 lei` (`3,150,000 bani`), VAT @ 2016 20% = `6,300 lei` (`630,000 bani`);
    under 2026 21% = `6,615 lei` (`661,500 bani`)! -/
theorem hg_1_2016_ex63_cash_accounting_fx_date :
    let fxPol := determineFxPolicy
      { isImport := false, chosenSource := .bnrOfficialRate, bankRateStipulatedInContract := false
        usesCashAccounting := true
        hypotheticalNormalChargeabilityDay := ymd 2016 2 20
        cashReceiptDay := ymd 2016 5 15 }
    let base := eurWholeToRonBani 7000 45000
    let vat2016 := base * (standardVatRateOn (ymd 2016 2 20)).toRat
    let vat2026 := base * (standardVatRateOn (ymd 2026 2 20)).toRat
    fxPol.referenceRateDay = ymd 2016 2 20 ∧
    fxPol.effectiveSource = .bnrOfficialRate ∧
    base = 3150000 ∧
    vat2016 = 630000 ∧
    vat2026 = 661500 := by
  decide +kernel

/-- **HG 1/2016 Worked Example #75 (`Art. 284(2)` + `Art. 291(8)` + `Art. 325`)**:
    Goods received from Hungary in Dec 2015; no invoice by 2016-01-15 -> self-invoice on 2016-01-15
    (20% rate, Jan 2016 D390). In Feb 2016 supplier invoice arrives dated 2015-12-10 -> chargeability
    moves retroactively to 2015-12-10, statutory rate reverts to 24%, D390 rectified to Dec 2015! -/
theorem hg_1_2016_ex75_late_ica_invoice_overrides_self_invoice :
    let deliv : CalDate := { year := 2015, month := 12, day := 20 }
    let selfInvDay := icSupplyOrIcaChargeabilityDay deliv none
    let lateSuppInvDay := icSupplyOrIcaChargeabilityDay deliv (some { year := 2015, month := 12, day := 10 })
    selfInvDay = ymd 2016 1 15 ∧
    (importOrIcaVatRate selfInvDay false).num = 20 ∧
    lateSuppInvDay = ymd 2015 12 10 ∧
    (importOrIcaVatRate lateSuppInvDay false).num = 24 := by
  decide +kernel

/-- **HG 1/2016 Worked Example #103 (`Art. 319(17)` summary invoice + `Art. 331(2)(i)-(k)` 22,500 lei threshold)**:
    Monthly summary invoice for Feb 2016 combining mobile phones (`7,900 lei`), game consoles (`9,000 lei`),
    integrated circuits (`5,800 lei`) -> subtotal `22,700 lei ≥ 22,500 lei` (reverse charge applies),
    while printers (`5,000 lei`) + video cameras (`8,200 lei`) = `13,200 lei` remain under normal VAT
    (`2,640 lei` @ 2016 20%, vs `2,772 lei` @ 2026 21%)! -/
theorem hg_1_2016_ex103_summary_invoice_feb_2016 :
    let rcSubtotalBani : Nat := 790000 + 900000 + 580000
    let normSubtotalBani : Rat := 500000 + 820000
    isSummaryInvoiceValidArt319_17 true true true = true ∧
    rcSubtotalBani = 2270000 ∧
    decide (rcSubtotalBani ≥ 2250000) = true ∧
    normSubtotalBani * (standardVatRateOn (ymd 2016 2 29)).toRat = 264000 ∧
    normSubtotalBani * (standardVatRateOn (ymd 2026 2 28)).toRat = 277200 := by
  decide +kernel

/-- **Import Base (`Art. 289`) & SGR Year-End Negative Base (`Art. 315^5(5)-(6)`) Concrete Oracles**:
    - Import: customs value `100,000 lei` + duty `8,000 lei` + transport to first RO destination `4,000 lei`
      - trade discount `2,000 lei` = `110,000 lei` base -> 2026 21% VAT = `23,100 lei` (`2,310,000 bani`).
    - SGR administrator year-end: `900,000 lei` guarantees received, `950,000 lei` returned ->
      base = `-50,000 lei`, output VAT reduction @ 2026 21% = `-10,500 lei` (`-1,050,000 bani`)! -/
theorem art289_import_and_art315_5_sgr_oracles :
    let impBase := importTaxableBaseBani
      { customsValueBani := 10000000, dutiesAndOtherTaxesExclVatBani := 800000
        ancillaryCostsToFirstDestBani := 400000, ancillaryToKnownOtherEuDestBani := 0
        art286_4_a_to_d_ExclusionsBani := 200000 }
    let r2026 := standardVatRateOn (ymd 2026 6 1)
    let sgrNeg := evaluateSgrVat
      { actor := .sgrAdministratorYearEnd, productNetPriceBani := 0
        sgrGuaranteeCollectedBani := 90000000, sgrGuaranteesReturnedBani := 95000000
        calendarYear := 2026, annualFinStatementsDeadlineDay := ymd 2027 5 30, vatRate := r2026 }
    impBase = 11000000 ∧
    impBase * r2026.toRat = 2310000 ∧
    sgrNeg.taxableBaseBani = -5000000 ∧
    sgrNeg.vatCollectedOrAdjustedBani = -1050000 ∧
    sgrNeg.taxableEventDay = some (ymd 2026 12 31) := by
  decide +kernel

end RoFiscal.L2.VatResidual_SpecA
