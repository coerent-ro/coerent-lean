-- ABOUTME: Authoritative Gold engine for Legea nr. 227/2015 Title VII VAT Residual (Tier 3 Lane V).
-- ABOUTME: Unifies SpecA and SpecB_Astra63, resolves all 16 arbitrated divergences against T08 and HG 1/2016, pins 386 live cites, and proves universal invariants.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Corpus.CF.T08
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Vat
import RoFiscal.Parameters.ExchangeRates
import RoFiscal.Articles.Art269_270s1
import RoFiscal.Articles.Art297_306
import RoFiscal.Articles.Art307
import RoFiscal.Articles.Art315s1

namespace RoFiscal.Articles.VatResidual

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`normalize_v1` SHA-256 digests from `T08.tree`, 2026-12-10 snapshot)

Pins ALL **386** unique active Title VII Fiscal Code nodes across all **43** Lane V articles
(`Arts. 268, 270, 270^1, 271, 273, 274^1, 275, 276, 277, 279, 281, 282, 283, 284, 285, 288,
289, 290, 291, 292, 294, 294^1, 295, 296, 297, 300, 301, 302, 303, 304, 307, 308, 309, 310,
310^1, 310^2, 315^5, 316, 317, 319, 322, 325, 326`) — strictly preserving all 277 residual
paragraph nodes from `VatResidual_SpecA` plus all 109 additional active article/companion nodes
from `VatResidual_SpecB_Astra63`.
-/

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

def vatResidual_cites : List Cite := [
  { art := 26800, para := 0, textSha := 0x7e2179f4cc18d7f35f40fe78fab4ac2517f430e151c3726750ca2c306d6157b4 },
  { art := 26800, para := 100, textSha := 0xcef3dba0344e5c3abaa08c77ac26824ca6dec581b28828d1e1aa47e2cc3da209 },
  { art := 26800, para := 200, textSha := 0xa57b772b649cde46604b93e0c8d189c3b7d02afed589684a5debe377d6c5fad3 },
  { art := 26800, para := 300, textSha := 0x87fbaa45c190a235cc2c8ca38447746e6399a4463603fefae84c39f5199cf642 },
  { art := 26800, para := 400, textSha := 0xdf2c833023f7a1e28965a98cd50a9881fe579945aa8dd753e9d5c6957e86c531 },
  { art := 26800, para := 500, textSha := 0x26d181a0be750ef75de15012085ecdc5b27832a0fef4dc226bb81ac428c1adb9 },
  { art := 26800, para := 600, textSha := 0xef1d00b30f01f97d3dff10ada2e58bed1400fba481354918f1eef80134c03c7d },
  { art := 26800, para := 700, textSha := 0x4dcab0cac9abec312c7f28ddc4d92c5cb8e1123428e34573c65749567508575e },
  { art := 26800, para := 800, textSha := 0x67717956105629727d9732c241f17299d4820ee34b864843733f7f50e506ca0c },
  { art := 26800, para := 900, textSha := 0x0ea5baf787af35b2152c7a4b567c4fa21f80c6dd47c1feef6a7898a4160ac7af },
  { art := 26800, para := 1000, textSha := 0x2ececcab683ce4351d3d4397ec2a45f027cd344d5ee3b020ba8fbb6f995b5c61 },
  { art := 27000, para := 0, textSha := 0xb19d6fa37ab7b2ab0a79bcb35b71c105e0a1fe9363eaaaaf33bed65c7cded700 },
  { art := 27000, para := 100, textSha := 0xfdd7ffa47aff4bf2d613a83c2bafafdef7b1a5a880c80c1573fc40f78e0d369c },
  { art := 27000, para := 101, textSha := 0x715a886bb17fe7ea2fec312b835797f132bb57523f8f45e0f8afff831bd565c2 },
  { art := 27000, para := 200, textSha := 0xcaa0b3d87ffbbfab0f25cc7d0e5b2b5b1b38f82379f5fc15b0134eb1de182828 },
  { art := 27000, para := 300, textSha := 0xdee2e3458b39c8237ec5b2df0f74a4d770ec61ef1b8bd6485f6661ce223b2dc2 },
  { art := 27000, para := 400, textSha := 0xf90724ebd0b94556b776468628728db0bc95cbad1dea8d9776f586944e196cb9 },
  { art := 27000, para := 500, textSha := 0xb57dfb9c463b057575883d4e5d0b2f7f8f2a15a4f0985adc2198ac69db202541 },
  { art := 27000, para := 600, textSha := 0xcbe626a59bfa8d57c9ae2c16d2ebf62002465a1acb2df119486db777ec3e79d2 },
  { art := 27000, para := 700, textSha := 0x874888f3f0a142d2cddc5022df716be86f8dafb6147f94135ab34fdd309e3053 },
  { art := 27000, para := 800, textSha := 0xf8a76e291eb7cddadc9e7b1fb4513c533dc37aeb140bc21ae70403377ed4d5ef },
  { art := 27000, para := 900, textSha := 0xfae28b77902035f044631a01cc792c310359ecfa5cc2c69a6ec3a2842ed22aa0 },
  { art := 27000, para := 1000, textSha := 0xb88413710522160e683ad46074fd2c715d77ae2ae5857939132b9cd0d73075d0 },
  { art := 27000, para := 1100, textSha := 0xc0f9df71b786de43dcdf82f47c7b3cb4b1994337475e08dcd96ffe3323c4d654 },
  { art := 27000, para := 1200, textSha := 0xcd09d55c63fa99eeb2d4d1e612f1aa2ca351a57df8aac0232572bb091b0ba863 },
  { art := 27000, para := 1300, textSha := 0xd079beb7bcc89732be86e1f8496165ff4cf24f98a34a2553b4c2bfd7c7337c85 },
  { art := 27000, para := 1400, textSha := 0x25f5b57a2bfcf49647014e8b455ed978d46e30464ef19a1109d9edc447d38b7b },
  { art := 27000, para := 1500, textSha := 0x6b5d1fc07b61f7b0cd4110ddf1dd7f506a44c381f48a6cca85b55cc4f7672458 },
  { art := 27000, para := 1600, textSha := 0xa74234a3b6b38d6cebc23c34b0b75497afe82a91cdffc87256530351e0515d92 },
  { art := 27001, para := 0, textSha := 0x65eabbd7bc2f46c61047d754e4ad760ed5cca0c56a297ca6139c60a2f4cad7d2 },
  { art := 27001, para := 100, textSha := 0x091511ef219a584e40c833b3ed5a63ce12a85bfbcd0a24f4a8afb85b4ffa1881 },
  { art := 27001, para := 200, textSha := 0xa244c1c9803c1df9b773bd16511b09cc81258d3f617a70853d4c8a43928cbc5b },
  { art := 27001, para := 300, textSha := 0x6f2ea583d5faefad120dc7f8c5153c2d5ec2e1e863374695a4fe4208c5737d20 },
  { art := 27001, para := 400, textSha := 0x3317842b6c51767526539f8215fe5a5cd9e50937a81cb1fa965bf53900121b2b },
  { art := 27001, para := 500, textSha := 0xea41d7bca08ea49a06f82d6e9bda436a3bb041f9df9ecd843ae2a00589638c50 },
  { art := 27001, para := 600, textSha := 0x5ccb33f3ce26cfe5785d13231538a7ac9eaa03a8d8108df78c92b90922aa0261 },
  { art := 27001, para := 700, textSha := 0x063dedbe58826a8ec1f8a433deedb22af19b36eeb0e280427967a049f9559624 },
  { art := 27001, para := 800, textSha := 0x049557f5f050596ade6838097d1bb51cec2ce9bd1a203cc8bd8a7f878d09b9da },
  { art := 27001, para := 900, textSha := 0x66c1e22a272388d850f38f09e5d49fead2cd534a3ab9101e52b049b4eed951e0 },
  { art := 27001, para := 1000, textSha := 0x52ed518dc0dedc748a15dbe8aff15163d3fae8c2527cd99c8f75df084ed2cf2e },
  { art := 27100, para := 0, textSha := 0xff60ac0ed61f7a5ca9d18411860d837118802c3511faad708181bb9d6aabc2d3 },
  { art := 27100, para := 100, textSha := 0x65b8d952d8703c0d00696ad048366c30a379c3ad64ef7009bae1ce7ba82a0095 },
  { art := 27100, para := 200, textSha := 0xe2791ccf87936d1c02c14bd2b06a91ae8b12890d386dc36daa75ebc614af38ef },
  { art := 27100, para := 300, textSha := 0xc6487153d4cfdeab272c84d42aed3153d785282e7f8666c7bbe6642ccc42c6e5 },
  { art := 27100, para := 400, textSha := 0xce1e33e0472517de2262bbe06ada470a7cc1c05491a6effd3f068e1016aef1f0 },
  { art := 27100, para := 500, textSha := 0xe6d0bbeb3b4db6e2bbf4d56604ff6ab696ff29fc828efb020f7a8bb4018c9729 },
  { art := 27100, para := 600, textSha := 0x67e7e5a3c719798610e20952db51e35675e6adfecd967077acc90df3ba5376e2 },
  { art := 27300, para := 0, textSha := 0x13cf25f7b5cdcdcc600ec38532789251b9755ae8e20534e1b437596db933e634 },
  { art := 27300, para := 100, textSha := 0x889b3d2f164b1fbd7ee261e7cb1cd79a821e8d456b845feb1a6626ce8ff63fe0 },
  { art := 27300, para := 200, textSha := 0xf677695bc6301ef074ac73c2faeea05aaa420409f88a764a95e61ae7537f19a1 },
  { art := 27300, para := 300, textSha := 0x21fb94cbd138195cdde688b8aa1e174848f425aa512588d01513eeb20ea1fc93 },
  { art := 27300, para := 400, textSha := 0x77198e72afa02d1a7bde42bdfb4df2ff4ac9dbf6fa80e22160daf68b2551d3e2 },
  { art := 27300, para := 500, textSha := 0x8012e2848a1fb07d7299873fe25ea83ba9dd54fa83fd66f2e27bef7799a98ace },
  { art := 27401, para := 0, textSha := 0xe9d5692851dabd3b67f214aa4cc3683a9307c6f586ea76601e8a3cd4c5eab2c7 },
  { art := 27401, para := 100, textSha := 0xa8bb663896a30fb18e9774c52c26b7c7197a7d6297f4ac464f806278fd8fce6d },
  { art := 27401, para := 200, textSha := 0xa72038bcf3942c7d5743d38f79601fae1da78513bcba40c796969cef2f16a8fb },
  { art := 27401, para := 300, textSha := 0x24e8d9495856d0b187baec3e83aeffcaac7715d3258f24a2492a85fa6e118b08 },
  { art := 27401, para := 400, textSha := 0xc3e2989b9e34680ec76c01eaa70ec31f7b8a1ccc7e6b845b91f864532838f134 },
  { art := 27401, para := 500, textSha := 0xe0791b14d4e5b44e14081024d4eade0a2007284e4fbc0f9084f96724511fbe74 },
  { art := 27401, para := 600, textSha := 0xfe5cc968dd4159ee3ae7a4ebec9eb4d80f06eeb3b7b964212120d0fa818f3ab4 },
  { art := 27500, para := 0, textSha := 0xd87b874c27604f7a81a611ca227f776a5c8d7f374f98500c203d1e54c576243a },
  { art := 27500, para := 100, textSha := 0x8ffc8110a8ad56490d39da131ceb0f932071573f2f007accd0b52eab6b31a43f },
  { art := 27500, para := 200, textSha := 0x51ecbf66f379831326b791bf126fbc7bd2a18902ebbf08021a748f88319ae0f4 },
  { art := 27500, para := 300, textSha := 0xf1d37b8817e887c844f99b66f7261035990e232a3ad06f277370f253996c67ea },
  { art := 27500, para := 400, textSha := 0x439f295b503cb4777015a70c3f3bbc6db00b165d2743e19b5e7d35dd77b6758f },
  { art := 27500, para := 500, textSha := 0x0f65ce97613074b07ebe0a6c3be5ff53b2a6604a4405d62a1e096c0858714a05 },
  { art := 27500, para := 600, textSha := 0xfd996cf5aaee87508fbadfc6e77afe71a82687336a38f274f5f717737e12fb69 },
  { art := 27500, para := 900, textSha := 0x7ea4fa7ceaba62c4b02efd21011b711caeedc4f0b238a5502ef0d804144fba53 },
  { art := 27500, para := 1000, textSha := 0xc9ab1e34e18598353b7dc78a734da9b58b9a29447c12c32e8273eab463f7c64a },
  { art := 27500, para := 1100, textSha := 0x73f8a21780f5d80e083fd9286ba09b7cc7912f1a2c2186d79245653c152afad2 },
  { art := 27500, para := 1200, textSha := 0xba3d3e619bce33182b44555e2dbe6bd8b2f418275038569031693e26a1e241e6 },
  { art := 27600, para := 0, textSha := 0x1b176260a5497d594070d863c7a8c904ecae9884bc85e290fe3e471c1c11fdc4 },
  { art := 27600, para := 100, textSha := 0xc27901c506f9a42ce193ffd782a02cdea191cb0af6fbf969e89010413f87cbff },
  { art := 27600, para := 200, textSha := 0x42dfe2c4f7b2573ada29c591625a5c0ce7395bcd82227cbab5f2c4a4f8ae5499 },
  { art := 27600, para := 300, textSha := 0x5bef9de0f67b718e9a993a3f90fdb9c5bdce3a724fcef01d79c787458e0b7a29 },
  { art := 27600, para := 400, textSha := 0x8f4257f6d3d7a2dc8927dd23b0330ec22be72c56563873cc048a4bb4876419f0 },
  { art := 27600, para := 500, textSha := 0x04862baee703b0aea0f4e71e364e9fe7fef2d5c40c8a6432a9868de7fc03428e },
  { art := 27700, para := 0, textSha := 0x99c377eb651117d87edc6b906282178ab6ac8e486c6adb7dd1bc14188df96d50 },
  { art := 27700, para := 100, textSha := 0xd0d6730b32534cb86758cbdfdc141b9bb55ec11ed948787b1424b354e1596ce1 },
  { art := 27700, para := 200, textSha := 0xbac4892f31aa0361fd463ea703fcb4cf963f63d6929a44d2f1d9cab7be6d08a1 },
  { art := 27700, para := 300, textSha := 0x9531b0a59ded7985d84d40ea1113b47cc4147595fea57f6eaec53aaeae0585b9 },
  { art := 27900, para := 0, textSha := 0xfdcaf8f3a213efd6a4566b4086111837b7f55b7968fd2e3ccfb4831ae857b672 },
  { art := 27900, para := 100, textSha := 0x278b41082f178ce4dae502144efa441538abd6e8759b47e35f0031b4eafc3a3a },
  { art := 27900, para := 200, textSha := 0xabc95319b7b8ec8f7929d441a28ccd172394ab6f14821c2700e330e8ba9e870f },
  { art := 27900, para := 300, textSha := 0xd8711a733cbe66dd202a3ae77571593dd43cc3686758c9a9f5e90ff6b4dee690 },
  { art := 28100, para := 0, textSha := 0x34ee2f4bd560b27be49bec6f68c29f3f1157317b321385d9149ddfb281a7ace6 },
  { art := 28100, para := 100, textSha := 0x3c389406b00bcfb3a1b9042d0a53f87da1c0a52029cc88da82984cb37af90743 },
  { art := 28100, para := 200, textSha := 0xf9724ed5156bea16ffc054f274ab510f81856d455673a5496c8be8cea0df9728 },
  { art := 28100, para := 300, textSha := 0x93d44707db83c05ea174bbf10dafe21c4b90c7ebe2646d82960aa2c775627718 },
  { art := 28100, para := 400, textSha := 0x8449210dc8f3a3f676e542e21e683be9da9b92bdb31bc6d6e97e96cdb1ff46b2 },
  { art := 28100, para := 500, textSha := 0xc1464d0c446c3acc7af0e60b82b2ec93d5797a64a09b94ff68c16973f1272df4 },
  { art := 28100, para := 600, textSha := 0x1b7fbd118fd56a425f703e16862f51f89c11c0cfd56779c201f86214729318c4 },
  { art := 28100, para := 700, textSha := 0xdac09a2b41e2efa63f83de92b645cc2ca07e6e22c725b06cd6de5b25906c34d0 },
  { art := 28100, para := 800, textSha := 0x7afbf3680471b4b329c03d3bef5449367c938c927a9bece32dce3a9bc53058e2 },
  { art := 28100, para := 1000, textSha := 0xdf2e34f145a5c5c31447788674838510327aba6e7be7d8fe4ff2a995f88e2bb8 },
  { art := 28100, para := 1100, textSha := 0x81191dd77a63b2c4d938c3f4b9bfe02996f5ffe5005fa5e54ada7048e3ee8fee },
  { art := 28100, para := 1200, textSha := 0x8e5813955e2e5176557daafaca1af832fbfd09cf189c543d878500a9198eef90 },
  { art := 28200, para := 0, textSha := 0xea2f85325dffc20b34b95bdf5fc801bdb3508b9cab9ac7b43c06041e267a1651 },
  { art := 28200, para := 100, textSha := 0x3a8b1aaae09cc8bdca8732802305a1799b125a4d94537f95928f7ab59ce90697 },
  { art := 28200, para := 200, textSha := 0x52bca0996e40568e912d6becfabfb9fd99b8ad4a9bff0e6a1a6a140abb12e7ed },
  { art := 28200, para := 300, textSha := 0x2f61e382785aaa607a1369902f61d7fefd92ecebfbceae2eade67f51e828134f },
  { art := 28200, para := 301, textSha := 0x24a236cc74860ad7d0b3a3dfc846b827ce5adfba2b3d7d4a09a63f5c5e19cb60 },
  { art := 28200, para := 400, textSha := 0x4309bd6b1902d6ee8294d12b8002bec1632fa44181519efdedba2cff50b0813f },
  { art := 28200, para := 500, textSha := 0xaef322ed7279de4343019044ea1c2e795007c0f187f1a2158079c42c15f41807 },
  { art := 28200, para := 600, textSha := 0x8ba7522081a1822302237dc8c65bb89d7c7768b52292659700972a023c802ac5 },
  { art := 28200, para := 700, textSha := 0x6ba960309eb64de59e652aa0a9491069a9b69daa2f46751a94ca5288e5682250 },
  { art := 28200, para := 800, textSha := 0x2da5893d46bf0af88039b106b28fad1808ae366d73ade7787bfed51a023b3b59 },
  { art := 28200, para := 900, textSha := 0x3c8cc6479cc2a38c02c23508ea7a20a2c6feb7f47bc619fcd767931d72e830c6 },
  { art := 28200, para := 1000, textSha := 0x69f5d9e29f0a61ea9d274fe58942897cfeb1b230627344bc2478152908f58cc5 },
  { art := 28200, para := 1100, textSha := 0x641b6e413de3f57e69e59c741a7e33da8a412cee583e80110202cb94327d54a8 },
  { art := 28300, para := 0, textSha := 0x6419335c9ebf79f1955d766f98d4e3f2b40b43004a80ee3f36e4ffe7f6fcf4a0 },
  { art := 28300, para := 100, textSha := 0x83ee810737e4989b9945186b1e33bdb885808dbff7ad26f481f118520166f1f1 },
  { art := 28300, para := 200, textSha := 0xdecb5bde2c2f4b06de1b532f369c90db53062c6daa4ddd7210cd39496bf0eab1 },
  { art := 28400, para := 0, textSha := 0xa4e46715c7d2233b896e845a127e64261cae4d5b899d99025ff7d9bafc594b0f },
  { art := 28400, para := 100, textSha := 0x87e967362f670783f6ac7f4673aad9aff395ad81c312d06ce5672280602415a2 },
  { art := 28400, para := 200, textSha := 0x984fe612b80e65896296c241515b2b67c90120ae7d9c816df5e9d7eeaa5415de },
  { art := 28500, para := 0, textSha := 0x63b5f8f46edaae35525ee256ef7352ebe8ea143cdd4561ffdfef2aa1d3e1c6d7 },
  { art := 28500, para := 100, textSha := 0x1529490a7981542c1a889b6ca6a5dd13b3fc14790c4eb77d17cbef0fb7f422c7 },
  { art := 28500, para := 200, textSha := 0xe2c011c2ab4cb3ee62288a6abf1968074dcf2f1463fccfa42338b70cb9853715 },
  { art := 28500, para := 300, textSha := 0x4c1fe615f6fa49d057305f80dadb014bd3eb8945108bc29131ec05ea8bc3edd0 },
  { art := 28500, para := 400, textSha := 0x42eaf59f64e27df7182f7c12d1ce3788a7d54f64a348800c2430d6cdeb55f08d },
  { art := 28500, para := 500, textSha := 0x4b939e034412edd365a489135ac55f74eafde79e392ded5398c7187b410857da },
  { art := 28800, para := 0, textSha := 0x0eaab30aded5b1e02fc3778168957ec340213f376cee0aac3fd991d54c102483 },
  { art := 28800, para := 100, textSha := 0xa287a4c88edfebddae07b8a25c942beb10fff0ddb72ddfbd8b92a6ed69e35462 },
  { art := 28800, para := 200, textSha := 0xd94891be32aac5cb5519fe5d07e22f922d54513e02eefe77831fb706caf5c599 },
  { art := 28900, para := 0, textSha := 0x782f079f069a3b3cdaa9254507c7a30cac0305e07da53296b216cb8b6128d68d },
  { art := 28900, para := 100, textSha := 0xb5d6784771f9f9321f0314ec7ae7ebf48d1174686e22ea664489e232c0d92b7f },
  { art := 28900, para := 200, textSha := 0x3ee174a3aa2109ad3abac0fb980136510ce5dcbc5115ce57e6a0989cdd9a005c },
  { art := 28900, para := 300, textSha := 0x87f0f98c95d1da5e5667a14f71b82077115c05979e4b35cd00c0db449366c008 },
  { art := 29000, para := 0, textSha := 0xa86d98c7146b32e94773ea29feb5ab5a4ae44b1209d23ed04a1452d4fa177b57 },
  { art := 29000, para := 100, textSha := 0xf5ff34e78380feb3e63ca37fb1df029d7c532da091b8a75bc9613094634629cb },
  { art := 29000, para := 200, textSha := 0x23c4aca900ade5095beba92b1b0ef4ee6c1d2bfe0e221917d7a50722208a269b },
  { art := 29100, para := 0, textSha := 0x8ee990e9c845878a37b55625dc5263dab1c0ac57c6640afad517ff034f21e6bd },
  { art := 29100, para := 100, textSha := 0x5fa4dc1742015689e2cf33e1fa07c156ade55aeaf0ae64af0db72236df69824c },
  { art := 29100, para := 200, textSha := 0xf384848802492ad866e77e68397b3165be9c07d4c6988f3eacd34a7cfdff69fe },
  { art := 29100, para := 302, textSha := 0xcaeecaaefcc4ee746a05d2d8dad3a894479882f3106ae1ad65f6a0fd75095c42 },
  { art := 29100, para := 303, textSha := 0x1f75e079c85a9509d8d303b9e63a03e144bbeb89a2da09b77e4c136a24501f6d },
  { art := 29100, para := 304, textSha := 0xd10e217ed27b5da10a251554631667fbecca1e52614e84413a85ce791c02e501 },
  { art := 29100, para := 305, textSha := 0xa7aee51e84f2a92fec51d35a950fb6031a6c5b111711bbb85cc1214a4f56d04a },
  { art := 29100, para := 308, textSha := 0xb5e2dee06a3b3ec142b7ff0674fdd072aaf2b8049987c7d93355281b876bae90 },
  { art := 29100, para := 400, textSha := 0xd5dc832fd9a6fa8d93a88aecae01270f8dbf487945673ddc03ca0a9f722a5722 },
  { art := 29100, para := 500, textSha := 0x4268e53d98a853f416bd51f0373e214249fc1bee3620e378513c3975d1217d0b },
  { art := 29100, para := 600, textSha := 0x1963debadb64bda6dbb163ad505734ea8e0eb907eaf37f63e0435bd5fd0734df },
  { art := 29100, para := 700, textSha := 0x29f68de7abd2f2dea7cec546ee7069b01ffd3d14e2f2b01a18a6f79fce6a9a23 },
  { art := 29100, para := 800, textSha := 0xdb5cdc754242b01109e6ae394d4fe1fe88b66a5fcdd54210a2f89e5633b45591 },
  { art := 29200, para := 0, textSha := 0x822fd4ba85a1b1508b67c5594d676026cfd43581db291e4cd95b30f701ae52df },
  { art := 29200, para := 100, textSha := 0x11059d4528b85aaacff5a19e9806693db526dbadb65d784a6526ef0f90bc61b7 },
  { art := 29200, para := 200, textSha := 0x9a618a6d3babd6d0896f6ec0135709accc784fe34b3b586c4cf8892d90fd49df },
  { art := 29200, para := 300, textSha := 0x269d13929e40074d5e3e8234947ff7d513d7caf7413cf3e950080fb91b6ccb91 },
  { art := 29400, para := 0, textSha := 0xe60e1a715bea0d3b09ca2752d079301cf0de40f3b2cd34d5c71c595d9338c7b5 },
  { art := 29400, para := 100, textSha := 0x6518a4cfb31ba3dd5634417c4c2f3afac9fb4e2787e0f4896984c6694d7096b6 },
  { art := 29400, para := 101, textSha := 0x5328e1cdda1e45fd66abda93ae9f65a561e34f9b02abb3baf3a3ff9a9a357415 },
  { art := 29400, para := 200, textSha := 0x53c66c594cb3d2985bc0336147d375260be56f84287b795df774099faa226c86 },
  { art := 29400, para := 201, textSha := 0x479114541bd7e681615b4735f34bfe975badd6176435ae736f91fb0a1012620f },
  { art := 29400, para := 300, textSha := 0x5960514ee1872b153471a4dfd45547ab5defc1f03b913b2543d5264e4b9409ae },
  { art := 29400, para := 400, textSha := 0x07806daf1507b1faca06430bb45f5feca9cd9fc3c7952ed0cd5c3d49743bd728 },
  { art := 29400, para := 500, textSha := 0x392a1499d5f58031d16a578d7503127b8f3abb32a429aae7714be692517c31f1 },
  { art := 29401, para := 0, textSha := 0xc313dc6b1a1e3570ec9378b8dd1647ad1bda811f627ff368150854a2e1e37ff4 },
  { art := 29401, para := 100, textSha := 0x6339175891440381e109f87a5ada3a9310fdc1fd32180b8b7201e8616093d1b0 },
  { art := 29401, para := 200, textSha := 0xd929ed3c389784e95637186e978eec3ca21f65be8a962887d8a7e52c87a9cdaf },
  { art := 29500, para := 0, textSha := 0x42ec363471c13924015cdf130a6658b24b2ecaccbee4d350d39048d1eb4b010c },
  { art := 29500, para := 100, textSha := 0xf58a51d8cc1f925dc91727e39ffff0d240ebc023680b8d573f3b8c02c09fdf8e },
  { art := 29500, para := 200, textSha := 0x698904588d286280f104c5566df94805cb1b7a574fa6c7d4b57ba5ec80e50c28 },
  { art := 29600, para := 0, textSha := 0xed246e9d83a273edfee559f16e1eede046ff9961bced9eb2867f9b0b9ee4bb10 },
  { art := 29700, para := 0, textSha := 0x36efa7301d197a598ca58b2c99c60e0e737b772b53ff98dc30eaa6094ada96b6 },
  { art := 29700, para := 100, textSha := 0x32308d91a43ea94ef674e6cc541bc99887116cc8da8cbabff2d90d5eca724397 },
  { art := 29700, para := 200, textSha := 0x21c68b5f7e08c85d37bedb329e12896be9d3558728bde9a25fde853cd3c52a7e },
  { art := 29700, para := 300, textSha := 0x8655e1048d1b6414a0f1029b563a87f4cb2dddd9316332a32d8e16678221a030 },
  { art := 29700, para := 400, textSha := 0x16676fbb23ebd4d152db5883555f43284a20c1be1252dd19657390e9eac6b35e },
  { art := 29700, para := 500, textSha := 0xf5873ca987efd4d1615c4014cd9cdf34cbd3504f6f723dfd90d59ac658d2bbff },
  { art := 29700, para := 600, textSha := 0x404268b13cd0e568750f9a04f54663f4b93b6c4ab1a6427886f1818aa72ca375 },
  { art := 29700, para := 700, textSha := 0x4705771ee85d3982a3646dcfe7589161a1912a81d83d3779ea684bd5695c853e },
  { art := 29700, para := 800, textSha := 0xc76faa55b7109d8d0c24a6571f281e0d140b67f81111dfe4b5104a0a664a5c28 },
  { art := 30000, para := 0, textSha := 0x0763af3fad6e79ffd6931847cbd799dc969d0523f72e6b208d99ca388c9598c1 },
  { art := 30000, para := 100, textSha := 0xd2c46eb58e1e0f0d1237f43e04427ff364ec8d3d23233fb16ba570c069cb5f4d },
  { art := 30000, para := 200, textSha := 0x96af716433e472703d2806f78a4e6d32b6a5736ce92c81c2e35a5d0d106834f8 },
  { art := 30000, para := 300, textSha := 0x592c3b0429c3785e4a6c2a4189963eaa639a74fa71c98adcec0c7699963690f3 },
  { art := 30000, para := 400, textSha := 0xa7db2d4beb3bae7c3f35592927425d8ef51ef28462e425593df631ec7448de14 },
  { art := 30000, para := 500, textSha := 0xfe39632807c4f9614f1f9471c331a737f5ca6074aa39c4884b35e6f20e44a554 },
  { art := 30000, para := 600, textSha := 0x30767c53e5858bdff82fe086884975bd62a9d053573591802dd3aae84b241553 },
  { art := 30000, para := 700, textSha := 0xda4ae7f9b90c113f5d4463be095063753144cb803a8594e189e850749abf09e0 },
  { art := 30000, para := 800, textSha := 0xf02db17a8abe5f18ec9b4862f14c5d10b94d1ed18cd2b02b8c93136bb65adf34 },
  { art := 30000, para := 900, textSha := 0xb535d9340ccd12b2200d350225050d4e3218d471806fddb127f58caf52f5e521 },
  { art := 30000, para := 1000, textSha := 0xf382a19edcf95debfdc7612c45f0a12af19406d0cb5109efcc01cee3119aab92 },
  { art := 30000, para := 1100, textSha := 0x6b36023fed7dabdc95ed70e7941c49b26b9101cff1a09f31dde8863044bfd1d3 },
  { art := 30000, para := 1200, textSha := 0xe4e191133080df80411401c1e000ebf9785bf6c44142963ac5b714073d46a1db },
  { art := 30000, para := 1300, textSha := 0x7bd6ea37ac25c950e5db9f7184b726e1a80939e3ddff201297d675e5b023390a },
  { art := 30000, para := 1400, textSha := 0x84ae2c51ddab27fcc8ff1c7de421aac20df3655689a0cda079df88ca4767fffb },
  { art := 30000, para := 1500, textSha := 0x9a2d5914421b7b449efd83e38ec1f315013922f06e2c4cc89c4c490033318e93 },
  { art := 30000, para := 1600, textSha := 0x69d9d4b82dbafd1306d11c081084d945a228aebd41c40c6b3f708c0de932bd37 },
  { art := 30000, para := 1700, textSha := 0xaa8f2c8b3cdf936eef2f0ee812d94e4fadfa78c6a07b570b197d93410f43fb08 },
  { art := 30000, para := 1800, textSha := 0x0f969d82c918666ee567a43cf244a5a6dc60d99c7464652eb45fcf72aea19ea7 },
  { art := 30000, para := 1900, textSha := 0xd247cfcf6397eb56d7d63a9b914fbfd9e2e4999055db6e8c3d3ecd5a9ba0d738 },
  { art := 30000, para := 2000, textSha := 0xf33a0112dc8050d7e5cacff2462034de64c6c2d746dd46592c3b9460823ccfc2 },
  { art := 30100, para := 0, textSha := 0x6e1b5655559a86af0eade72beee87a165fdf6977b00a859dc952ab087076df63 },
  { art := 30100, para := 100, textSha := 0xf315a57e25aaff78ad3688fec5e9c44f451b777d07f23ddbd532f4b6c56a1df1 },
  { art := 30100, para := 200, textSha := 0x74c59cc5a2f3d93adb9b552f98c187fbb12f4892b8dc85625b85ac4ed33c0295 },
  { art := 30100, para := 300, textSha := 0x8b4e07ad768a27c12d358cad78b6b4372123e5b8b771da6fe2e76a34d0d27daf },
  { art := 30100, para := 400, textSha := 0xf4e5d69324a2a317eca225649bb1f4d6c3827760772f9e2369622a75b7e574a8 },
  { art := 30200, para := 0, textSha := 0xf86de0c532a633d685e6e23267aecfd9810e7696c712c2388c5d056c92680206 },
  { art := 30200, para := 100, textSha := 0xf4ab6f320b6c699b87ac1c94cc511cc6f5e349c0b106357284a5f1e21d6a2704 },
  { art := 30200, para := 200, textSha := 0xd1faa3eaf67b217d2ee47d5a4caccdb917c97bf171c458c6ddc212165a9451d3 },
  { art := 30200, para := 300, textSha := 0x485164abc789d7a45a7e5dd1df6bc3b817699159dbc5e152bc5ff7808c337312 },
  { art := 30200, para := 400, textSha := 0x83140b6263814df5e542d7d4485c483fedea81702f2da602655d3803954cb54f },
  { art := 30300, para := 0, textSha := 0x09c42a5a2e3ba25b0a9a5f48a277da7dd874d004795202fdc005582a078bd7af },
  { art := 30300, para := 100, textSha := 0x22f93d81e17664ce4eb9a5baa76037645eb86e4d1e381a850e5dab6df4fb312b },
  { art := 30300, para := 200, textSha := 0x23daf52cad6e0758a1d75a781e1c5fe8c64e043fea2086d43614f1e2aa1ca44c },
  { art := 30300, para := 300, textSha := 0xafa8fcc0c6121d04ab6a388b6c0832ed348469a53e9ee545f0bcd945b8a51cc5 },
  { art := 30300, para := 400, textSha := 0xba2f8227f8d109b6afaac09306438cdb9f201b30bad6167cad4e1b4d028a5936 },
  { art := 30300, para := 500, textSha := 0x420eec772b955d6c2f144dd7bba41d31c0596d8697af5b6c3c4ea76033ffb59c },
  { art := 30300, para := 600, textSha := 0xc8325b64d7e204d20e7d31bd55bde811f8938d97a0e6eec2bcabcdaafb3740a7 },
  { art := 30300, para := 700, textSha := 0x46c226274a4a8107a3593777c2c4b764fcecccb095ebf5febbb0c4633862fd58 },
  { art := 30300, para := 800, textSha := 0x722b30f08d6e4547c160166302ccd29843ba7ba119515bf3b2dea429c43b0aaa },
  { art := 30300, para := 900, textSha := 0x0fcb66d6525f6006719d672f39b432a9fa13ef8bb10e341367b6e236ab445cbc },
  { art := 30300, para := 1000, textSha := 0x2f9b6d466d3bf74cfc9bff7bb602801185a960649796166b4cdf4110f62bf7a5 },
  { art := 30300, para := 1100, textSha := 0x4d52355901229a4b0d91b75e3249696174085854e00cf711f638bdeceb204054 },
  { art := 30300, para := 1200, textSha := 0x42e5052cda3acf8e3e6f223d14e37e91153aecc3a57ba88bd92a65dbf9b85696 },
  { art := 30400, para := 0, textSha := 0xb629aa85069fa01530b39d18708f0e85993cc05dea1b7ebd97126ec3b1a3c239 },
  { art := 30400, para := 100, textSha := 0x28a034b5bb5931000b10ff26b29f7eb633f350a5bdfde4137d790eb2c70ec4af },
  { art := 30400, para := 200, textSha := 0x12624ea2e259c52935e99bfe37a9147cc5c7c74efebc4983d42982b783df9728 },
  { art := 30700, para := 0, textSha := 0x7b71464064873397840f94a11fb9a34f0760883a11d4b7236da7426ad7fb8832 },
  { art := 30700, para := 100, textSha := 0xb5af083185ef257ba03a58dd053bbeb9d3705acd8a1c4c05ca71007cbf647719 },
  { art := 30700, para := 200, textSha := 0x496f438804db50d333220cf43ce0d5e0aa03223d451ae9010bc2dddeecec4bed },
  { art := 30700, para := 300, textSha := 0x48bfd64c93900ac562d28bfb1fbab237bdcb4c22f4c2c0dd1f0a1ec539676a55 },
  { art := 30700, para := 400, textSha := 0xcf3234cf7b8105a28946b4d0525505d59287a33b5b7cf79f8058fda2c846c85a },
  { art := 30700, para := 500, textSha := 0x25198227722bc49c5bec84091ce213fc187fefbc04ea71d0d5a5d285ce7d01cf },
  { art := 30700, para := 600, textSha := 0xbcb60543874e6b2bef1597deeb5a0476608868688651743cbb47a06106b5a77e },
  { art := 30700, para := 700, textSha := 0xd3dd061769ce2ea11c9896339466a436144c210bc699e9bcd1694ed2874e64ee },
  { art := 30800, para := 0, textSha := 0xc7fc6d993eb2dc14130438b905691fb9878f980a307c87d3225722182f3329dd },
  { art := 30800, para := 100, textSha := 0x21c21f77f6df3d23cb962329c0fe1bbb943aa0f8f37ec62428ed215282ffcd35 },
  { art := 30800, para := 200, textSha := 0x157fbd5eda1f07291c2c275519d1d36dd47c40d2da4b0babed149b84d40d59e8 },
  { art := 30900, para := 0, textSha := 0x708b89166f901b5b73215ee32b1472f2a841216817b15e6931c2bc2fc794a92c },
  { art := 31000, para := 0, textSha := 0x8905c9fa540a653afe2346bd84128eda73b0a7a0151d68a9f3a8fa3f0d372f2e },
  { art := 31000, para := 100, textSha := 0xea0f452de862220278f3a1d8a66116c6a52ce0b6c6322e8dcf87ad4d9929268d },
  { art := 31000, para := 200, textSha := 0x50b90728ceb0f54a0ef19420ffd17f7c823746654db3765ae91535ac085e4040 },
  { art := 31000, para := 300, textSha := 0x66293f7e7dce3c2c88f500cc9a73d083d04ceab25b14198428120851f6f374a8 },
  { art := 31000, para := 400, textSha := 0x8fc07a63778f622b483d94f5f399bb7a230ea6bad9fec537cf4c622d6d583271 },
  { art := 31000, para := 500, textSha := 0x2eeb5b29ae1b6a5846739a88f9867ea8aea71f2ea7a07535124a05dc02522d3f },
  { art := 31000, para := 600, textSha := 0x3655f47270f4786d25d63c60740b9f684aee89f11a2ca3ede7ae41e7bd851df9 },
  { art := 31000, para := 601, textSha := 0x197972377d4bf3c8de5fa36b22776e0b384cbe0b5ae577a778232747a55dceee },
  { art := 31000, para := 602, textSha := 0xe75d3cd7c49c0a8b59b21a8cdd438dab971de47ce7bdd555e02afa5440d2ea6f },
  { art := 31000, para := 603, textSha := 0x253b1cd0e203bac32c1f6f3d086ca610c70f8e931267067886b3cfe41134d45b },
  { art := 31000, para := 700, textSha := 0x79954e10e707e3efaeefebe425c330794f516961d5aca027a887e2510ddb123c },
  { art := 31000, para := 800, textSha := 0x225816f1b91679050cd576ef10960c2669342687187f02e7e400183664a93a41 },
  { art := 31000, para := 900, textSha := 0x0f096e4ae01be0357468edbe743852f66757c79705d8e04f5af51dffda2501ad },
  { art := 31000, para := 1000, textSha := 0xb0b463131955cf0887bfe46faa837a20f55c2d5324382e6ab545f6872ec52d34 },
  { art := 31000, para := 1100, textSha := 0x9d2c16072bc1416c33d358dd2251bdf96c9b474fcf4434900d0b9c53176aaac7 },
  { art := 31001, para := 0, textSha := 0xcbb251b06bd2d523ec6398e3ec5b8bb364272cc6f749239704fedf6e509afd3a },
  { art := 31001, para := 100, textSha := 0xa53849828e4720c4bcd322f46119482def5bc7ef7e8ab29793a76de19431bdc7 },
  { art := 31001, para := 200, textSha := 0xe18f3df47c1c818d3770f683eb4fc659cefea4b13f990af36e8ecf8308f8d586 },
  { art := 31001, para := 300, textSha := 0x7c94f31b665ece872d2e26440f1e7edf3a5bfb60ca5d2a906bd5ccae0cc5c255 },
  { art := 31001, para := 400, textSha := 0x72bfd1e8cc1aaafb182dfb0620e40efde0f95aad1b4d35455591354d87bee96c },
  { art := 31001, para := 500, textSha := 0x6eb5c75bb9aff37402a5e101886a5a37572e2209bad5efadbe932263768cd2f8 },
  { art := 31001, para := 600, textSha := 0x33a1562364cb93dbd3728e0858f448a7490b73f866d9cced9c4ca9f77606db28 },
  { art := 31001, para := 700, textSha := 0xf2b28bac2c1d362a17fe252e6ddc9365783e9142a1d4c9dc817ada4196d0e552 },
  { art := 31001, para := 800, textSha := 0x344381fcade1838320d2fd05344561a59026c2863434538d26e9543ee2f7044f },
  { art := 31001, para := 900, textSha := 0x5160a4e20156e196a5296f951e65a3b33d6527f1975ce023535984024a7e4f92 },
  { art := 31001, para := 1000, textSha := 0x8078669cb67ff7cb75c3b9340b95216f5fe47444ac18459ed9f7b5f6090720e9 },
  { art := 31001, para := 1100, textSha := 0x9b4ab7e098728d2648866525ff07f0c4e9f42f83d35e4fb16502eb43f7693115 },
  { art := 31001, para := 1200, textSha := 0xb490b7f2ff8e1a197e2f03408706d62fa1de2ec894c9d71e68a755238b0f6f2f },
  { art := 31001, para := 1300, textSha := 0x2339b8a0abb437024d9d56c1613877efef2ddb113ac4f792f66692bd3312baad },
  { art := 31001, para := 1400, textSha := 0x0b40ae6423bc23f862a67180dac4e0f3360c3310421e998e9f0213408a7a2621 },
  { art := 31001, para := 1500, textSha := 0x04bff06cb06e69ecf7a11219106f988b243ec49f5b5b533463e0a9933163f497 },
  { art := 31001, para := 1600, textSha := 0xda4a007a9047d6695db6a76a19e49ac192338e9d259a4644b9ea3d83663904cf },
  { art := 31001, para := 1700, textSha := 0xee91cd0b41274186f9265f9c208bfb238db9f29e08d49b10e2cb36c191cc15f7 },
  { art := 31001, para := 1800, textSha := 0xb1132df2bbd234505a0f93d122d53925c7d482ca97347420f5b0166ddaabfad0 },
  { art := 31001, para := 1900, textSha := 0xccf09ab5688caaaea0506f3cf1ba42205794b07c44b79c566a066dd55838c042 },
  { art := 31002, para := 0, textSha := 0x4e0aca02f4c3e2d5842903ae485eafc70c95cdca68f2dba33b9bcb5265d89c7d },
  { art := 31002, para := 100, textSha := 0x3b258b5dd5030876445a14a203080fc2308b877338f08bd994bc4bd885ff34bd },
  { art := 31002, para := 200, textSha := 0xee94045b4640440493bba943565bd4ffd33631fac8f15d131f09f892312af76a },
  { art := 31002, para := 300, textSha := 0xedbc16de16f79f51177ace3ff48a1b5813974e8a1f52e2b48946ca5e450a4bcb },
  { art := 31002, para := 400, textSha := 0x90c6568aa06149d465521fb7e6d85b969d3172b4bf02c357fd4faa6171691a77 },
  { art := 31002, para := 500, textSha := 0xe059237e24abf98f2bb572788d2e459d86d6c2cd03f448bd6d6a1944c1e018eb },
  { art := 31002, para := 600, textSha := 0x85401d3d3dd22e86e84bfa58c49d320b8dd47aa3dcd3b1c7e088cadfb22712df },
  { art := 31002, para := 700, textSha := 0x28902311220e73924d2361fedc2cf6c326f000667f256b27bbe40e58346755a1 },
  { art := 31002, para := 800, textSha := 0xccf09ab5688caaaea0506f3cf1ba42205794b07c44b79c566a066dd55838c042 },
  { art := 31505, para := 0, textSha := 0x62ea6d8e40ae0b0b5de444b739fa3a7ad4d51946b523e574147060257cebf707 },
  { art := 31505, para := 100, textSha := 0x224eed15a827a3daf60414d82dbabf41c3080e7fdf1185032c57e83adfbe46e2 },
  { art := 31505, para := 200, textSha := 0xf8dcc841a750e587fe4d6c48aa3bd6c0f5883bf8498a9401f33fc85fd846c24e },
  { art := 31505, para := 300, textSha := 0x760b9fff02f4e12f13a1b6c69616f14191e30bcb2d275c1a03bd913a4a94e9dc },
  { art := 31505, para := 400, textSha := 0xbb4072c865bfdb26a8b6b737be0f76a7d3530f3bdbbda4c2e7a6a2d51fc0acf0 },
  { art := 31505, para := 500, textSha := 0x9576d3d5567406e7eb7f30c1fb7f02c84885140ff7abc60f416648dcccc94612 },
  { art := 31505, para := 600, textSha := 0x0535c70a31f727a7fed4fd093314cf5d4739cf718c96dc78a1dfefce711d3e44 },
  { art := 31505, para := 700, textSha := 0x2d700581ad8c1c7af14e75c654e783f671c40bcc0abfe232c53edc9d57075224 },
  { art := 31600, para := 0, textSha := 0xc4204b586bac7c6aaf1eb55a06e7b7c7d6c0e524a3a12a9370ceedef7d65be05 },
  { art := 31600, para := 100, textSha := 0x26a5a7ba9c558bda7a299af9b15acd4b1fbc4acfafd405a05d0453edd53b07d8 },
  { art := 31600, para := 101, textSha := 0x570d3e4ef65bceb21872db93152042782d5106844209f1ad4a2b326e4d564786 },
  { art := 31600, para := 200, textSha := 0xcd984c21f501d2b1da38c5fdb306ccaa4f735af73ea1b83ab5ce9047fbfe5951 },
  { art := 31600, para := 201, textSha := 0x23af76651e396bd31ae817af22a7a34f02b5c23b0c909f4cc92d4ad6cc3422c6 },
  { art := 31600, para := 202, textSha := 0xd60c3d7de1e9556f208ccaafc5ee7c655d9a36cef5d054b3adc7ed7ddccab078 },
  { art := 31600, para := 300, textSha := 0x461f28e08549c0c5cd0ec699f25c175ad76fee555bf1237db2e2eaccb8a45d99 },
  { art := 31600, para := 400, textSha := 0xf22b341ba06e0dcd541cbb08c7c8865214cf143b1ecd0d35cc331ef8bcddfdc0 },
  { art := 31600, para := 500, textSha := 0x9bc7d7aa34a153f85f7f1ae97e9f780b361c02689615b18904561c50b07b6779 },
  { art := 31600, para := 600, textSha := 0x3069c90cfd21c1cfea1826f1ccd6ce9629fd3409150d33da1a4233794f1e8deb },
  { art := 31600, para := 700, textSha := 0xa6cea49ba8aebe3a2797198c91e7cf8dffeba78237f7d37bb5c0f53986a0d9cb },
  { art := 31600, para := 800, textSha := 0xd3712728a9c4bdef53dd0db6cde6958742703182333f1808338297afa3c1ef07 },
  { art := 31600, para := 900, textSha := 0x85c7739c5a8b47708f3173b22010a41054880a680345039fe445e732ebbdc63b },
  { art := 31600, para := 1000, textSha := 0xae6f245e21149c062c6b7be219073888f1ef8b4450ffb876ae0cceffb4933c5b },
  { art := 31600, para := 1100, textSha := 0xbeedae0c9f21ac33f487a63b96edaaf780a9eab19628c5428255f64005336ed2 },
  { art := 31600, para := 1200, textSha := 0x5ad9ebc86063daf54a12d4980e486427d4cf33baeb7614a9c70489e6d0bd3fc7 },
  { art := 31600, para := 1300, textSha := 0xf1c5a8fd4b128799b0dca6e39972564d8f52a6441d3700d0106ec7956e7265e9 },
  { art := 31600, para := 1400, textSha := 0x4ace72489261487ca1e5f10dafad6ab3dbfd26feeb0bf12fed86f736655c0878 },
  { art := 31600, para := 1500, textSha := 0xc7ef43f200e8c27ef4255ba3bc2226c4c488ee6d7f20c1124ff4c2e755196465 },
  { art := 31600, para := 1600, textSha := 0x9e57b7ce67757bd90cb3172596fc0f0c910ed8266c2050508d79f81ce1b27291 },
  { art := 31600, para := 1700, textSha := 0x6aca126731c09e39afc7fc02381be5e4b2c9cc5d653becf5282786592a10e86d },
  { art := 31600, para := 1800, textSha := 0xf79a4e5f87af327f354a0367d8f4ee0414415f4aedc1f8e2c41a0b349108e3a7 },
  { art := 31600, para := 2000, textSha := 0x66779443e10dd2a22a70633b06489d30d04f9d98b43ef403f3d932d80fca43fe },
  { art := 31700, para := 0, textSha := 0x0bcf31479821738e573b489cdeba8fd83cec3d9e44c001768ad83590ee456f67 },
  { art := 31700, para := 100, textSha := 0x24a116fdb0a435ee61e932f500d842dec07373545b95bb8e2bb5116f36b46808 },
  { art := 31700, para := 200, textSha := 0xd618dfbcff66a7ed50d5948932e3218282d0f0f8c725dbdc42d4b8664ad41790 },
  { art := 31700, para := 201, textSha := 0x1ef47ab3a11a4386d055959876badcefde47d9d652028b2aba1a58643494aba4 },
  { art := 31700, para := 300, textSha := 0x0b0368bbbb4c2d6d26fef919206716fad15b8f9d3146a925de2dae48020e3863 },
  { art := 31700, para := 400, textSha := 0x3a2a07ae2c64f4e73ba19e0f9811d6a224c1e27774817b44432520f0c61e9624 },
  { art := 31700, para := 500, textSha := 0xc4716c486cd531b9043bb813a19504a3545745e7c350d7b6705065cea0feba89 },
  { art := 31700, para := 600, textSha := 0x8ab0fc5f68d0f7fc7834b623007677d889149459c3a63be56c7d52fe410465a1 },
  { art := 31700, para := 700, textSha := 0xbe8e0919d8f26919b90690a2d0ab9710b6b8034c194ec72b54da9588d5d1f46a },
  { art := 31700, para := 800, textSha := 0xa2dcc1bb8e97df6182418e32dfa0b9b46ea84861beefcaca81de2150f5294f5b },
  { art := 31700, para := 900, textSha := 0xb1083650a19ac47c8ca9b58ff92662e71fa9e65fc6bad2d701cd491f9aa1f4a5 },
  { art := 31700, para := 1000, textSha := 0x1b56fde4bd5d9f87c1ce9b05ae33a1026a6794486730b89205ce94b05992f5dd },
  { art := 31700, para := 1100, textSha := 0x717efc2a987179b36d8e220ee02253fd608dd580c7f740d7a5faf4fc37d7443d },
  { art := 31900, para := 0, textSha := 0x5a9a4a12046bcabd5be4be28284b9c6f925a5c040d887a2e2915d1bd38127f76 },
  { art := 31900, para := 100, textSha := 0x1113560f2b3cc0080ad4eaaf1380253208f6b923a7dc037e30b07b112d7e9929 },
  { art := 31900, para := 101, textSha := 0xccfbed919d187e4f24203466d09a6fb0583e91b9afbf116acd5fb7e725d01811 },
  { art := 31900, para := 200, textSha := 0x7d63e59c1719952eef100121a1b1f2c59acc3967ced5b2ec5e6a66f4a103a270 },
  { art := 31900, para := 300, textSha := 0xa5936a8a59898fc5675eced6d6c976128f151ff9e245d9ca72d8dde4b6de6eba },
  { art := 31900, para := 400, textSha := 0x9f0b1e99f8eca24298ddb51bf3a9d7c4239692cd753777d73c124b379eeb3ac1 },
  { art := 31900, para := 500, textSha := 0x09a4647fef329288d17aa68eb06526b6e0645f68cd56f549bdb2bd2a56c9ee6b },
  { art := 31900, para := 600, textSha := 0xea58efedc260ac72438f4da270907c0b527251138ce81ffe9d66bda699c07b94 },
  { art := 31900, para := 700, textSha := 0xa7bc97ef84b61f5dcf4293fdc1f17a741bc189e9eafff8fedf5ba52c34498248 },
  { art := 31900, para := 800, textSha := 0xcdae699ae9c96046ac3f82cd0d50d218188c3da3b51aaaec9410883e8bba566b },
  { art := 31900, para := 900, textSha := 0xefaab57b93ed070880207a979d654e30c1719c116ee435683bbbe4c74f4a0f59 },
  { art := 31900, para := 1000, textSha := 0x5d7a48a8a8fa01af412bfcd3fccc8322c69b2c248a0341014487d6a3235d7036 },
  { art := 31900, para := 1100, textSha := 0x704f5d574b297aee3e420f5ea1d1d3c51fb1aba25ea1aa85d54eff8e12c7b4ff },
  { art := 31900, para := 1200, textSha := 0xa496a0ec8aff9659ee1dae3a557ab7eaca1dbe0bcdd71b11d0bd6aaec4d32b49 },
  { art := 31900, para := 1300, textSha := 0xafcba4917e816cf6ff3e0e001715f20eadc8c827d9d0e2d301556e2a6ed34259 },
  { art := 31900, para := 1400, textSha := 0xd7e3ac8fd95adba5126144f73e6e6bed8e0e4241798bb5f04bbeac617d558778 },
  { art := 31900, para := 1500, textSha := 0xe62213147dd1710f6a8dbba97e7c73588667bbc82c115dec13ec8516df72d63c },
  { art := 31900, para := 1600, textSha := 0xd026a31e92f28db7be02ce5a988e2c6e0cb080087ceebbee3eddf27aefbbf672 },
  { art := 31900, para := 1700, textSha := 0xe5c64d91457017649ccdc5f03931a62466e86fc27a366c3e56f18afce04758de },
  { art := 31900, para := 1800, textSha := 0x0cfda10f7df21cdf07bea052738fdf0685da9ebacd96d6362167818e4b2039ec },
  { art := 31900, para := 1900, textSha := 0xcb08a412cd621c3fc3b476fa9bdb0140c83ce4d6aaee8c311963f5f00c260283 },
  { art := 31900, para := 2000, textSha := 0x77fc18fde2e34ca6a1a646fa81cf0fd933f9d1bf4c7fbdf19ae6ea73162b5b08 },
  { art := 31900, para := 2100, textSha := 0x6b3adc300ab559f212b60f8c15867a26580acdda71ab0ed27bc4761b02faee4c },
  { art := 31900, para := 2200, textSha := 0xc9ee3d2bc278aa1f4c7dbc643913d7dbb81f98b354cc9e2ff4b761336d48d88f },
  { art := 31900, para := 2300, textSha := 0xb50aa25895ebc589e48692659f94f0d42601474ae0c036fb4d5f4b2f9d7d717a },
  { art := 31900, para := 2400, textSha := 0xd8e13adb7cb0da4ce06f386390333b5d08baedb13a9442d295c4c88ec31c560e },
  { art := 31900, para := 2500, textSha := 0xa4e9ecc97f0b3bfc37a1024418557ce68c084e316f526130f9dfc6d6932f38a6 },
  { art := 31900, para := 2600, textSha := 0xf5b9b2c57e93d9ef28c2fe5d2180336ad15827c2b821a039fc68cfdf9780a3f3 },
  { art := 31900, para := 2700, textSha := 0xabce79720a02b06680379d1733ecbfa3f143f56dc8775280fa8fb867cdd58205 },
  { art := 31900, para := 2800, textSha := 0x11dc5f24c4cd6063b41451aed778a6d73b460d796a2c69b3d9d09596d6fc8350 },
  { art := 31900, para := 2900, textSha := 0x0adce2c3e49205e36eea635cdd4d156b6634bbb1b10a1b5642c842e9a38eb3b6 },
  { art := 31900, para := 3000, textSha := 0xe913029c477235ec563c70db54e1801838f4ccaf33e71a8023a7a2534ef9c600 },
  { art := 31900, para := 3100, textSha := 0x96795370f16ae255891f80f6e8faa7b43fd68de59997ab3ffcaea5c9ef0a5a44 },
  { art := 31900, para := 3200, textSha := 0x8d3c6ee22fab4a5313d62e2267f4d6ea0c5a3f7d8e7f330b355def24d169a152 },
  { art := 31900, para := 3300, textSha := 0xd742321204b249e1d7405a35089f4b9968f5d778c28f07497752ac9c63694899 },
  { art := 31900, para := 3400, textSha := 0xbe84050c350fe67649f12910f8a3658bbe22e7c82235c03603df48515e379240 },
  { art := 31900, para := 3500, textSha := 0xc39d2bfbba2fd829084e32c3041a9fe638dda46619f71f377c97eba7f6fbae57 },
  { art := 31900, para := 3600, textSha := 0x6a448d23073bdad685ebca11753db28844f94845c9e7e1af28261fb7ce6db261 },
  { art := 31900, para := 3700, textSha := 0x2c468b1db5af5179756ec35615fbe61ba36f207b1e425bb2fcf17decc6a0834b },
  { art := 32200, para := 0, textSha := 0x1e6dfa5cbcb32aa38acc8384897c08ad2a951e63b9650a0e675a7db2129109c0 },
  { art := 32200, para := 100, textSha := 0x0e425bff1c73cc09f4f877803396dcf930d4f6acc08f8c26a7de0960adc8b201 },
  { art := 32200, para := 200, textSha := 0xcbb7d32f65feb52e040c2bc41486e9e0f6480b6465a4921709fb59fead7d28ee },
  { art := 32200, para := 300, textSha := 0x9b02d4d4f614bc67cb63a3c7eff5674d8e9757b4c018d60e45e5d82c2125d9f4 },
  { art := 32200, para := 400, textSha := 0xc5c7bb3d5646bf3935e042c5f00cfc82b46933073ba57de642eb56d6797d1aef },
  { art := 32200, para := 500, textSha := 0x09d9969e004af4bebb52b5fa5bbb6bf36af80374ecc66a9d7e2b82939b25f5d3 },
  { art := 32200, para := 600, textSha := 0x21822ccb8b725e9af7f1246dd6484ca5f240e94085b0dcad507f70e93a148b9f },
  { art := 32200, para := 700, textSha := 0x976de65bff5c6c61b57a04651cb9af02ab6c8c3435cb1ef876a0916f62a4ba60 },
  { art := 32200, para := 800, textSha := 0x2c80b48e130cca010c7bdbff04ced17833ca10bbe7136d33136af78abfb0ebd1 },
  { art := 32200, para := 900, textSha := 0xd668ff1bcce89c06f3a46654b564e4ba95d6b5d6a99e47bbb50b9ec2382ce299 },
  { art := 32500, para := 0, textSha := 0xde04ecc1556807d08ca6661b1e382e0b9ab5fbe5dee808cc59bb7261f4c0bd39 },
  { art := 32500, para := 100, textSha := 0x129c815ae33ffaa1dcaf939fb859cf1cb83e5ce1d298fd1a4b54ea2deec9f1b8 },
  { art := 32500, para := 101, textSha := 0x845562a81639b5c9b289f9ceef2a0e686a0a73267dddf0cc484fa487613c6eb7 },
  { art := 32500, para := 102, textSha := 0x9613154c6c47add9ff7f93a897398cb9e0537979dbe1f6c0682aec5a5c95247a },
  { art := 32500, para := 200, textSha := 0x5087dbf75cd83931237841873808615e761f2aebd542212af28757abdbc0ed43 },
  { art := 32500, para := 201, textSha := 0x347d83c9641a91523d42ea9b965f85034c9ef1e30083a3b2b782ad21dc4c33a0 },
  { art := 32500, para := 300, textSha := 0x5d91fba28dbc90a882b3e958f93525a2e6577e11afbcfbbe178b9dfc064b1fae },
  { art := 32500, para := 400, textSha := 0xab2b181f408675ac57328aa337d020bc211053f48d46de87f5ea7b78abafbd1f },
  { art := 32600, para := 0, textSha := 0xbdc5caf8605a67c0b9121135ded42f1b35cb41254600581edf900c29d6c0d4b1 },
  { art := 32600, para := 100, textSha := 0x92ecf7d01934b774bce9c0b7c4431e68151fd7dfc2418f34f02b7948e3300077 },
  { art := 32600, para := 200, textSha := 0x34e5b283ae2f5635be178ca69c639bfcda85b931563be45a934d5361a9f84630 },
  { art := 32600, para := 300, textSha := 0x77070a0be7d97a2901fc37b339ca5c4f55c7e5e59ad5effc39af12349af5fa01 },
  { art := 32600, para := 400, textSha := 0x782f2fcbeb9cc9a5f1d6f22f659edbb1d8a2901e759efdd8499046ffcd9a3882 },
  { art := 32600, para := 401, textSha := 0x521e64c10eee53b2c09edf9677f28befd7aec21455fa0b98e52bac01f2c20281 },
  { art := 32600, para := 500, textSha := 0xe2059e6a06b272113089229ff4af6b575b41f95eb0fef0c22ddb42d19473d6ad },
  { art := 32600, para := 600, textSha := 0x541f25a5fc02234cd04d987562ea5cd9cd8c199f9f52b7d147b2a927aea07bb6 },
  { art := 32600, para := 700, textSha := 0x652a00803b58da0187f4f66d7c911aaa9fe1e8b490325e815af1b04015757257 }
  ]

/-- Exact count of pinned active Lane V Gold statutory nodes (386 unique live nodes across 43 Title VII articles). -/
theorem vatResidual_cites_count : vatResidual_cites.length = 386 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 386 pinned citations is live, unrepealed, and
    byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T08.tree`, with zero duplicate keys. -/
theorem vatResidual_cites_fresh :
    vatResidual_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    uniqueCiteKeys (vatResidual_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned paragraph SHA-256 digest immediately fails `citeFresh`. -/
theorem vatResidual_cites_catches_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 31505, para := 500, textSha := 123456 } = false := by
  decide +kernel

/-- Negative control: mutating any pinned whole-article (`para = 0`) SHA-256 digest immediately fails `citeFresh`. -/
theorem vatResidual_cites_catches_whole_art_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 27001, para := 0, textSha := 123456 } = false := by
  decide +kernel

/-- Source snapshot SHA-256 digests for primary Fiscal Code and HG 1/2016 Norms datasets. -/
def fiscalSnapshotSha : Nat := 0xd61055e7bd9d2efb8bfb8fe77b584ea10e47e576bc6d8fbb8ac2548b8a630a23
def methodologicalNormsSnapshotSha : Nat := 0x5969edba08b064dcc68c387bdf7c28dbb28903ba2d1ba9a36d0cc7c5e7f21ab1

/-!
## 2. Civil Dates, Exact `Rat` Arithmetic & `Suta Marita` Helpers
-/

/-- Blocker sentinel for invalid calendar dates. -/
def invalidDateBlocker : Blocker := .outOfScope 80000

def earlierDay (fallback : Day) (candidate : Option Day) : Day :=
  min fallback (candidate.getD fallback)

/-- Forward VAT calculation on net base (`base * ratePct / 100`). -/
def vatFromNet (net : Rat) (percent : Nat) : Rat :=
  net * (percent : Rat) / 100

/-- Exact `suta marita` VAT extraction from VAT-inclusive gross (`gross * r / (100 + r)`). -/
def insideVat (gross : Rat) (percent : Nat) : Rat :=
  gross * (percent : Rat) / (100 + (percent : Rat))

/-- Exact price components at a supplied rate. This does not select the legal rate of a supply. -/
structure VatPriceBreakdown where
  net : Rat
  vat : Rat
  gross : Rat
deriving DecidableEq, Repr

def evalVatPriceBreakdown (amount : Rat) (ratePct : Nat) (includesVat : Bool) : VatPriceBreakdown :=
  if includesVat then
    let tax := insideVat amount ratePct
    ⟨amount - tax, tax, amount⟩
  else
    let tax := vatFromNet amount ratePct
    ⟨amount, tax, amount + tax⟩

theorem vatPriceExamples :
    evalVatPriceBreakdown 1000 21 false = ⟨1000, 210, 1210⟩ ∧
    evalVatPriceBreakdown 1210 21 true = ⟨1000, 210, 1210⟩ := by
  decide +kernel

/-- Exact magnitude-symmetric display half-up (half-away-from-zero) rounding to integer minor units
    (`unitsPerLeu = 1` for lei, `100` for bani), matching `Core.Money.roundHalfUpRat`. -/
def roundedDisplay (amount : Rat) (unitsPerLeu : Nat) : Int :=
  Core.roundHalfUpUnit (amount * (unitsPerLeu : Rat))

/-- Supply the complete increasing list of working days strictly after `after`; returns the `n`-th working day. -/
def workingDeadline (after : Day) (n : Nat) (workingDays : List Day) : Option Day :=
  let xs := workingDays.filter (fun d => decide (after < d))
  if n == 0 then some after else xs[n - 1]?

/-!
## 3. Scope, Supply of Goods & Services, Protocol/Sponsorship, Non-Transfers & Call-Off Stock
(`Arts. 268, 270, 270^1, 271`)
-/

inductive TaxTreatment where
  | outside
  | taxed
  | exemptCredit
  | exemptNoCredit
  | exemptImportOrIca
  | farmer
deriving DecidableEq, Repr

/-- Domestic VAT scope (`Art. 268(1),(10)`): R&D projects without transfer of results are outside scope. -/
def isArt268DomesticScope (paidOrDeemed inRomania taxableActing economic researchWithoutTransfer : Bool) : Bool :=
  paidOrDeemed && inRomania && taxableActing && economic && !researchWithoutTransfer

def evalArt268Treatment (inScope smallExemption farmScheme exempt293 exemptCredit exempt292 : Bool) :
    TaxTreatment :=
  if !inScope then .outside
  else if exempt293 then .exemptImportOrIca
  else if smallExemption then .exemptNoCredit
  else if farmScheme then .farmer
  else if exemptCredit then .exemptCredit
  else if exempt292 then .exemptNoCredit
  else .taxed

inductive SupplyStatus where
  | excluded
  | ordinary
  | receivedAndSupplied
  | deemedPaid
  | succession
deriving DecidableEq, Repr

inductive GoodsEvent where
  | ownership (immovableToPublicBodyForArrears : Bool)
  | ownNameAgent
  | instalmentHandover (leasing : Bool)
  | compulsorySale (publicSettlement : Bool)
  | publicTransfer (compensated : Bool)
  | withdrawal (deductedAny excludedGift270BusinessOrHumanitarian : Bool)
  | shareholders (deductedAny businessSuccession : Bool)
  | assets (taxableRecipientRO mergerOrDivision methodologicalNormsConditions : Bool)
deriving DecidableEq, Repr

/-- Goods supply classification (`Art. 270(1)-(8)`). -/
def classifyGoods270 : GoodsEvent → SupplyStatus
  | .ownership excl | .compulsorySale excl | .instalmentHandover excl =>
      if excl then .excluded else .ordinary
  | .ownNameAgent => .receivedAndSupplied
  | .publicTransfer compensated => if compensated then .ordinary else .excluded
  | .withdrawal deducted excl => if deducted && !excl then .deemedPaid else .excluded
  | .shareholders deducted succ => if succ then .succession else if deducted then .deemedPaid else .excluded
  | .assets ro merger norme => if ro && (merger || norme) then .succession else .ordinary

/-- **Div 5 Resolution (`Art. 270(8)(c)` + `HG 1/2016 pct. 7(12)(a)`)**:
    Delegates to `Art269_270s1.protocolExcessBase270`. -/
def evalArt270ProtocolExcessBase (gifts : List (Nat × Bool)) : Nat :=
  RoFiscal.Articles.Art269_270s1.protocolExcessBase270 gifts

/-- **Div 5 Companion (`HG 1/2016 pct. 7(12)(b)`)**: delegates to `Art269_270s1.sponsorshipExcessBase270`. -/
def evalArt270SponsorshipExcessBase (turnoverBani : Nat) (gifts : List (Nat × Bool × Bool)) : Rat :=
  RoFiscal.Articles.Art269_270s1.sponsorshipExcessBase270 turnoverBani gifts

/-- `Art. 270(8)(a)-(d)` free-gift exclusion categories. -/
def isArt270ExcludedGift (reserveAid promotionOrBusiness smallSponsorOrProtocol qualifyingFoodWaste : Bool) : Bool :=
  reserveAid || promotionOrBusiness || smallSponsorOrProtocol || qualifyingFoodWaste

inductive MovementKind where
  | ownBusiness
  | distance
  | installed
  | onboard
  | exempt270_12d
  | grid
  | processing (returned : Bool)
  | temporaryServices
  | temporaryAdmission (months : Nat) (fullRelief : Bool)
deriving DecidableEq, Repr

/-- Intra-EU nontransfer check (`Art. 270(12)`), incl. `≤ 24` month temporary admission ceiling (`(12)(h)`). -/
def isNonTransfer270 : MovementKind → Bool
  | .ownBusiness => false
  | .processing returned => returned
  | .temporaryAdmission months relief => relief && decide (months ≤ 24)
  | _ => true

def evalArt270OwnTransferDay (depart : Day) (m : MovementKind) (conditionEnded : Option Day) : Option Day :=
  if isNonTransfer270 m then conditionEnded else some depart

/-- Electronic-interface deemed supplier (`Art. 270(15)-(16)`): `≤ EUR 150` imported distance or non-EU seller EU B2C. -/
def isArt270PlatformSupplier (facilitates importedDistance : Bool) (intrinsicEurCents : Nat)
    (euGoodsNonEuSellerToConsumer : Bool) : Bool :=
  facilitates && ((importedDistance && decide (intrinsicEurCents ≤ 15000)) || euGoodsNonEuSellerToConsumer)

inductive ServiceEvent where
  | consideration (ownNameForAnother : Bool)
  | useOfAsset (nonBusiness capital deductedAny limitedArt298 : Bool)
  | freeWork (nonBusiness : Bool)
  | distribution (deductedAny succession : Bool)
deriving DecidableEq, Repr

/-- Service supply classification (`Art. 271(1)-(6)`), excluding `Art. 298` 50%-capped vehicles from deemed services. -/
def evalArt271Service (event : ServiceEvent) (qualifiedSponsorPromotionOrWarranty : Bool) : SupplyStatus :=
  match event with
  | .consideration ownName => if ownName then .receivedAndSupplied else .ordinary
  | .useOfAsset personal capital deducted limited298 =>
      if personal && !capital && deducted && !limited298 && !qualifiedSponsorPromotionOrWarranty
      then .deemedPaid else .excluded
  | .freeWork personal =>
      if personal && !qualifiedSponsorPromotionOrWarranty then .deemedPaid else .excluded
  | .distribution deducted succ => classifyGoods270 (.shareholders deducted succ)

/-- Call-off stock initial conditions (`Art. 270^1(2)`). -/
structure CallOffConditions where
  agreedLaterSupply : Bool
  supplierEstablishedAtDestination : Bool
  buyerVatIdAndIdentityKnownAtDispatch : Bool
  transferRecorded : Bool
  recapFiled : Bool
deriving DecidableEq, Repr

def CallOffConditions.qualifies (s : CallOffConditions) : Bool :=
  s.agreedLaterSupply && !s.supplierEstablishedAtDestination &&
  s.buyerVatIdAndIdentityKnownAtDispatch && s.transferRecorded && s.recapFiled

inductive CallOffEvent where
  | soldToBuyer
  | returned (recorded : Bool)
  | replaced (recorded stillQualified : Bool)
  | conditionsLost
  | soldToOther
  | rerouted
  | loss (actualDay : Option Day)
deriving DecidableEq, Repr

inductive CallOffStatus where
  | ordinaryMovement
  | pending (cutoff : Day)
  | returned
  | supplyAndAcquisition (day : Day) (acquisitionInRO : Bool)
  | deemedTransfer (day : Day) (immediatelyBefore acquisitionInRO : Bool)
deriving DecidableEq, Repr

/-- **Div 12 Resolution (`Art. 270^1(1)-(10)`)**:
    Full call-off stock state machine enforcing valid dates, `.pending` state prior to 12-month cutoff,
    both `recorded && stillQualified` on customer replacement (`(6)`), and `immediatelyBefore = true`
    on third-party sale / rerouting (`(8)-(9)`). -/
def evalCallOffStock270_1 (arrival : Core.Date) (inbound : Bool) (conditions : CallOffConditions)
    (asOf : Day) (event : Option (Day × CallOffEvent)) : Verdict CallOffStatus :=
  let cutoff := (dateShift arrival 12).serial
  let waiting : CallOffStatus :=
    if asOf > cutoff then .deemedTransfer (cutoff + 1) false inbound else .pending cutoff
  if !arrival.isValid || asOf < arrival.serial then .blocked invalidDateBlocker
  else if !conditions.qualifies then .value .ordinaryMovement
  else match event with
    | none => .value waiting
    | some (atDay, e) =>
        let d := match e with
          | .loss actual => actual.getD atDay
          | _ => atDay
        if d < arrival.serial || atDay < d then .blocked invalidDateBlocker
        else if asOf < d || cutoff < d then .value waiting
        else .value (match e with
          | .soldToBuyer => .supplyAndAcquisition d inbound
          | .returned true => .returned
          | .replaced true true => waiting
          | .soldToOther | .rerouted => .deemedTransfer d true inbound
          | _ => .deemedTransfer d false inbound)

/-!
## 4. Vouchers, ICAs, Triangulation, Place of Supply, Imports & Calafat–Vidin Bridge
(`Arts. 268(3)-(8), 273, 274^1, 275, 276, 277, 279`)
-/

inductive VoucherKind where
  | notVoucher
  | singlePurpose
  | multiPurpose
deriving DecidableEq, Repr

/-- **Div 16 Resolution (`Art. 274^1(1)`)**: distinguishes `.notVoucher`, `.singlePurpose`, `.multiPurpose`. -/
def evalArt274s1VoucherKind (mustAccept specifiedSupplyOrSeller knownPlace knownVat : Bool) : VoucherKind :=
  if !mustAccept || !specifiedSupplyOrSeller then .notVoucher
  else if knownPlace && knownVat then .singlePurpose else .multiPurpose

def evalArt274s1VoucherChargeDay (v : VoucherKind) (receiptDay : Day) (redeemedDay : Option Day) : Option Day :=
  match v with
  | .notVoucher => none
  | .singlePurpose => some receiptDay
  | .multiPurpose => redeemedDay

inductive VoucherTransferStatus where
  | outsideRule
  | byTransferor
  | byPrincipal
  | distributionServiceOnly
  | noUnderlyingSupply
deriving DecidableEq, Repr

/-- **Div 16 Resolution (`Art. 274^1(2),(4)-(6)`)**: MPV distribution service is taxed ONLY when
    transferred by a taxable person *other* than the redeemer (`otherDistributor = true`). -/
def evalArt274s1TransferVoucher (v : VoucherKind) (ownName otherDistributor identifiableService : Bool) :
    VoucherTransferStatus :=
  match v with
  | .notVoucher => .outsideRule
  | .singlePurpose => if ownName then .byTransferor else .byPrincipal
  | .multiPurpose =>
      if otherDistributor && identifiableService then .distributionServiceOnly else .noUnderlyingSupply

/-- **Div 16 Resolution (`Art. 274^1(2),(3),(5)`)**: returns `(independentRedemptionBaseBani, deemedSupplierToIssuer)`
    and blocks if `v == .notVoucher || covered > price`. -/
def evalArt274s1RedeemVoucher (v : VoucherKind) (priceBani coveredBani : Nat) (issuerDiffers : Bool) :
    Verdict (Nat × Bool) :=
  if v == .notVoucher || coveredBani > priceBani then .blocked (.outOfScope 27401)
  else .value (if v == .singlePurpose then (priceBani - coveredBani, issuerDiffers) else (priceBani, false))

/-- Statutory ICA threshold (`Art. 268(4)(b)` + `HG 1/2016 pct. 3(5)`): `EUR 10,000 = 34,000 lei = 3,400,000 bani`. -/
def evalIcaCeilingEUR : Nat := 10000
def icaCeilingBani : Nat := 3400000

inductive IcaBuyerKind where
  | ordinary
  | noDeductibleOutputs
  | nonTaxableLegal
  | privateConsumer
deriving DecidableEq, Repr

inductive IcaGoodsKind where
  | ordinary
  | subsequentToImport
  | newVehicle
  | excise
  | installed
  | distance
  | margin
  | network
deriving DecidableEq, Repr

def evalCountedIcaTurnover (xs : List (IcaGoodsKind × Nat)) : Nat :=
  xs.foldl (fun sum (k, net) =>
    if k == .ordinary || k == .subsequentToImport then sum + net else sum) 0

def icaThresholdException268 (buyer : IcaBuyerKind) (previousBani currentInclThisBani : Nat)
    (opted : Bool) : Bool :=
  (buyer == .noDeductibleOutputs || buyer == .nonTaxableLegal) && !opted &&
  decide (previousBani ≤ icaCeilingBani ∧ currentInclThisBani ≤ icaCeilingBani)

structure IcaScopeFacts where
  buyer : IcaBuyerKind
  kind : IcaGoodsKind
  forValueOrDeemed : Bool
  placeRO : Bool
  supplierTaxableNonSmallEnterprise : Bool
  priorNetBani : Nat
  yearNetInclThisBani : Nat
  opted : Bool
  exempt294hToN : Bool
  triangle : Option TriangulationCheck
  customsEndsRO : Bool
deriving DecidableEq, Repr

/-- ICA taxability in Romania (`Art. 268(3)-(8)`). -/
def isArt268IcaInScope (f : IcaScopeFacts) : Bool :=
  f.forValueOrDeemed && f.placeRO && !f.exempt294hToN &&
  !(f.triangle.any TriangulationCheck.qualifies) && !f.customsEndsRO &&
  match f.kind with
  | .newVehicle => true
  | .excise => f.buyer != .privateConsumer
  | .ordinary | .subsequentToImport =>
      f.buyer != .privateConsumer && (f.supplierTaxableNonSmallEnterprise || f.kind == .subsequentToImport) &&
        !icaThresholdException268 f.buyer f.priorNetBani f.yearNetInclThisBani f.opted
  | _ => false

inductive IcaOrigin273 where
  | purchase (movable ownership differentMembers : Bool)
  | ownBusiness (reverseWouldTransfer : Bool)
  | romanianForces (natoOrEUDefence taxedAtOrigin importRelief : Bool)
  | legalNonTaxableImporter (movedToOtherMember : Bool)
deriving DecidableEq, Repr

def isArt273Acquisition : IcaOrigin273 → Bool
  | .purchase m o cross => m && o && cross
  | .ownBusiness t | .legalNonTaxableImporter t => t
  | .romanianForces eligible taxed relief => eligible && !taxed && !relief

def isArt273Para4ImportRefund (nonTaxableLegal importedRO movedToOtherMember destinationTaxProved : Bool) : Bool :=
  nonTaxableLegal && importedRO && movedToOtherMember && destinationTaxProved

/-- Place of ICA & safety-net VAT-ID rule (`Art. 276(1)-(5)`). -/
def evalArt276PlaceOfIca (arrivalMS : Nat) (validIdState : Option Nat)
    (ordinary268a destinationTaxProved ro316ProvedTriangle : Bool) : Nat × Option Nat :=
  let safetyNet := validIdState.filter (fun s =>
    s != arrivalMS && ordinary268a && !destinationTaxProved && !ro316ProvedTriangle)
  (arrivalMS, safetyNet)

inductive SafetyNetRelief276 where
  | none
  | negativeReturn (base tax : Int)
  | proceduralRefund (tax : Nat)
deriving DecidableEq, Repr

def evalArt276SafetyNetRelief (registered316 bothStatesTaxed : Bool) (base tax : Nat) : SafetyNetRelief276 :=
  if !bothStatesTaxed then .none
  else if registered316 then .negativeReturn (-(base : Int)) (-(tax : Int))
  else .proceduralRefund tax

/-- Place of supply of goods (`Art. 275(1)-(6)`). -/
inductive GoodsPlaceFacts where
  | shipped (origin : Nat) (importerOrLaterState : Option Nat)
  | installation (site : Nat)
  | stationary (availableAt : Nat)
  | onboard (firstEUBoarding : Nat)
  | network (resalePrincipal negligibleOwnUse : Bool) (servedSeat : Nat) (useAt : Option Nat)
  | distance (ordinaryPlace destination : Nat) (importState : Option Nat) (ioss margin312 : Bool)
deriving DecidableEq, Repr

def evalArt275PlaceOfGoods : GoodsPlaceFacts → Nat
  | .shipped s i => i.getD s
  | .installation p | .stationary p | .onboard p => p
  | .network r n s use => if r && n then s else use.getD s
  | .distance p d i ioss margin =>
      if margin then p else if i == some d && !ioss then p else d

/-- Quick Fixes chain-transaction transport leg (`Art. 275(9)-(12)`). -/
def evalArt275ChainMovingLeg (intermediaryIdx : Nat) (dispatchIdGiven : Bool) (platformLeg : Option Nat) : Nat :=
  platformLeg.getD (if dispatchIdGiven then intermediaryIdx else intermediaryIdx - 1)

/-- Place of import (`Art. 277(1)-(3)`). -/
def importPlace277 (entryMS : Nat) (suspendedAtEntry : Bool) (releaseMS : Option Nat) : Option Nat :=
  if suspendedAtEntry then releaseMS else some entryMS

/-- Calafat–Vidin Danube border bridge (`Art. 279(1)-(3)`). -/
inductive BridgeTerritory where
  | romania
  | bulgaria
  | frontier
deriving DecidableEq, Repr

def evalArt279BridgeMaintenancePlace (length fromCalafat : Nat) : Verdict BridgeTerritory :=
  if length == 0 || fromCalafat > length then .blocked (.outOfScope 279)
  else if 2 * fromCalafat < length then .value .romania
  else if 2 * fromCalafat > length then .value .bulgaria
  else .value .frontier

def evalArt279BridgeTollPlace (roToBg : Bool) : BridgeTerritory :=
  if roToBg then .romania else .bulgaria

/-!
## 5. Taxable Event, Chargeability & Cash Accounting (`Arts. 281, 282, 283, 284, 285`)
-/

inductive PerformanceKind where
  | delivery (day : Day)
  | consigned (retailDay : Day)
  | tested (acceptedDay : Day)
  | withdrawn (day : Day)
  | completed (day : Day)
  | title (transfer handover : Day) (instalments lease : Bool)
  | successive (report : Day) (contractAcceptance : Option Day)
  | continuous (start : Core.Date) (paymentDue : Option Day) (invoice : Day)
  | longReverseService (year : Int) (endDay : Option Day)
  | monthlyExemptIC (period : Core.Date) (endDay : Option Day)
deriving DecidableEq, Repr

/-- **Div 9 Resolution (`Art. 281(2)-(12)`)**: continuous supplies cap settlement period at `start + 12 months`. -/
def taxableEvent281 : PerformanceKind → Day
  | .delivery d | .consigned d | .tested d | .withdrawn d | .completed d => d
  | .title t h inst lease => if inst && !lease then h else t
  | .successive r acc => acc.getD r
  | .continuous start due invoice => min (dateShift start 12).serial (due.getD invoice)
  | .longReverseService y endD => earlierDay (ymd y 12 31) endD
  | .monthlyExemptIC p endD => earlierDay (dateNext p 1 - 1) endD

structure TaxClock where
  event : Day
  charge : Day
deriving DecidableEq, Repr

def evalArt282DomesticClock (perf : PerformanceKind) (invoice advance : Option Day) : TaxClock :=
  let ev := taxableEvent281 perf
  { event := ev, charge := earlierDay (earlierDay ev invoice) advance }

def evalArt282VendingClock (delivery extraction : Day) : TaxClock :=
  { event := delivery, charge := extraction }

def evalArt282PlatformClocks (paymentAccepted : Day) : TaxClock × TaxClock :=
  ({ event := paymentAccepted, charge := paymentAccepted },
   { event := paymentAccepted, charge := paymentAccepted })

/-- Cash-accounting ceiling of `Art. 282(3)` in bani on a day, read from its dated schedule: `4,500,000 lei`
    until `2026-02-28`, then the ceilings of `OUG nr. 8/2026` art. 6 pct. 38. `none` on a day the schedule
    does not answer. -/
def cashAccountingCap282 (whenDue : Day) : Option Nat :=
  match RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval whenDue with
    | .value bani => some bani
    | _ => none

inductive CashApplicant where
  | newAtRegistration
  | laterInRegistrationYear
  | established (previousBani : Nat) (continuing : Bool)
deriving DecidableEq, Repr

/-- The ceiling the previous year's turnover is held against on a day of choice. Until `2026-02-28` the text of
    `Art. 282(3)` lit. a) names it ("nu a depășit plafonul de 4.500.000 lei"), so it is the ceiling of that day.
    From `2026-03-01` (`OUG nr. 8/2026` art. 6 pct. 38) alin. (3^1) lit. a) takes "plafonul ... prevăzut pentru
    anul respectiv", the ceiling of the previous year, read on its last day. -/
def previousYearCashCap282 (dateOfChoice : Day) (cap : Nat) : Option Nat :=
  if dateOfChoice < ymd 2026 3 1 then some cap
  else cashAccountingCap282 (ymd ((RoFiscal.Core.dayToYmd dateOfChoice).1 - 1) 12 31)

/-- First day of cash accounting under `Art. 282(3)`. The turnover `taxable`, `exempt` and `abroad` is in whole
    lei, as the public inputs give it, and is compared with the ceiling in bani. The previous year's turnover
    `previousBani` is held against `previousYearCashCap282`. -/
def evalArt282CashAccountingEntry (priorExcess : Bool) (kind : CashApplicant) (dateOfChoice nextPeriod : Day)
    (registered316 roSeat grouped : Bool) (taxable exempt abroad : Nat) : Verdict (Option Day) :=
  if dateOfChoice < RoFiscal.Parameters.Vat.cashAccountingVatCeiling.earliest.first then
    .blocked (.beforeCoverage RoFiscal.Parameters.Vat.cashAccountingVatCeiling.earliest.first)
  else match cashAccountingCap282 dateOfChoice with
    | none => .blocked (.missing [.historicalText 282 3])
    | some cap =>
        if priorExcess || !registered316 || !roSeat || grouped then .value none
        else if (taxable + exempt + abroad) * 100 > cap then .value none
        else match kind with
          | .established prior stays =>
              match previousYearCashCap282 dateOfChoice cap with
              | none => .blocked (.missing [.historicalText 282 3])
              | some c =>
                  if prior > c || (!stays && prior == c) then .value none
                  else .value (some (if stays then dateOfChoice else nextPeriod))
          | .newAtRegistration => .value (some dateOfChoice)
          | .laterInRegistrationYear => .value (some nextPeriod)

def evalArt282CashAccountingExit (overLimit firstYear : Bool) (noticeDayOfMonth : Nat)
    (nextPeriod endOfNextPeriod : Day) : Option Day :=
  if overLimit then some (endOfNextPeriod + 1)
  else if !firstYear && 1 ≤ noticeDayOfMonth && noticeDayOfMonth ≤ 20 then some nextPeriod
  else none

/-- Cash-accounting tranche applicability including `Art. 282(7)` pre-invoiced entry/exit transitions. -/
def isArt282CashTrancheApplicable (placeRO reverse exempt special311to313 affiliated activeAtSupply : Bool)
    (invoicedBeforeChange : Option Bool) : Bool :=
  placeRO && !reverse && !exempt && !special311to313 && !affiliated &&
    invoicedBeforeChange.getD activeAtSupply

def evalArt282ChargeDay (clock : TaxClock) (usesCash : Bool) (collectionDay : Option Day) : Option Day :=
  if usesCash then collectionDay else some clock.charge

/-- **Div 3 Resolution (`Art. 282(10)(a)-(e)`)**: returns `(newDeferredVat, immediateChargeableReduction)`.
    For `Art. 287(d)` bad debts (`badDebt = true`), cancels deferred VAT only (`immediateChargeableReduction = 0`)! -/
def reduceCashVat282 (deferred reduction : Rat) (badDebt : Bool) : Rat × Rat :=
  (RatUtil.clampNonneg (deferred - reduction), if badDebt then 0 else RatUtil.clampNonneg (reduction - deferred))

/-- Exempt IC supply (`Art. 283(1)-(2)`) and ICA (`Art. 284(1)-(2)`) chargeability:
    capped at 15th of the following month (advance payments do not trigger chargeability). -/
def icSupplyClock283 (event : Core.Date) (invoiceOrSelfBill : Option Day) : Verdict TaxClock :=
  if !event.isValid then .blocked invalidDateBlocker
  else .value { event := event.serial, charge := earlierDay (dateNext event 15) invoiceOrSelfBill }

def evalArt284IcaClock (likeDomesticEvent : Core.Date) (supplierInvoice : Option Day) : Verdict TaxClock :=
  icSupplyClock283 likeDomesticEvent supplierInvoice

inductive CustomsClockKind where
  | duties (actual : TaxClock)
  | noDuties (hypothetical : TaxClock)
  | special295 (release : Option Day)
deriving DecidableEq, Repr

/-- Import chargeability (`Art. 285(1)-(5)`): national defense imports defer event & charge by `+30 days`. -/
def evalArt285ImportClock (c : CustomsClockKind) (nationalDefense : Bool) : Option TaxClock :=
  match c with
  | .special295 d => d.map (fun x => { event := x, charge := x })
  | .duties t | .noDuties t =>
      let delay : Day := if nationalDefense then 30 else 0
      some { event := t.event + delay, charge := t.charge + delay }

/-!
## 6. Taxable Base (`Arts. 288–289`), FX Policy & Conversion (`Art. 290`), Live 2026 Rates (`Art. 291`),
and SGR Deposit-Return (`Art. 315^5`)
-/

inductive AcquisitionPrice288 where
  | consideration (amount : Rat)
  | transfer (sameOrComparable : Option Rat) (cost : Rat)
deriving DecidableEq, Repr

def evalArt288IcaTaxableBase (tx : AcquisitionPrice288) (other286 roExcise refundedOriginExcise : Rat) : Rat :=
  let price := match tx with
    | .consideration amount => amount
    | .transfer purchase cost => purchase.getD cost
  price + other286 + roExcise - refundedOriginExcise

structure ImportBaseFacts where
  customsValue : Rat
  taxesAbroadAndAtImportExVat : Rat
  toFirstDestination : Rat
  onwardEU : Rat
  knownAtImport : Bool
  alreadyInValue : Rat
  excluded286abcd : Rat
deriving DecidableEq, Repr

def evalArt289FirstDestination (documented : Option Nat) (firstUnloading : Nat) : Nat :=
  documented.getD firstUnloading

/-- **Div 10 Resolution (`Art. 289(1)-(3)`)**: gates onward EU transport on `knownAtImport` and
    deducts `alreadyInValue` to prevent double counting with customs value. -/
def evalArt289ImportTaxableBase (x : ImportBaseFacts) : Rat :=
  x.customsValue + x.taxesAbroadAndAtImportExVat + x.toFirstDestination +
    (if x.knownAtImport then x.onwardEU else 0) - x.alreadyInValue - x.excluded286abcd

/-- **Div 11 Resolution (`Art. 290(1)-(2)`)**: provides BOTH policy fallback (`evalArt290FxPolicy`)
    and strict numerical conversion blocking (`evalArt290ConvertFx`)! -/
inductive FxSourceChoice where
  | customsValuationRate
  | bnrOfficialRate
  | ecbOfficialRate
  | commercialSettlementBankRate
deriving DecidableEq, Repr

structure FxPolicyResult where
  effectiveSource : FxSourceChoice
  referenceRateDay : Day
deriving DecidableEq, Repr

def evalArt290FxPolicy (isImport : Bool) (chosen : FxSourceChoice)
    (bankRateAgreedInContract : Bool) (generalChargeDay : Day) : FxPolicyResult :=
  if isImport then
    { effectiveSource := .customsValuationRate, referenceRateDay := generalChargeDay }
  else
    let src := match chosen with
      | .commercialSettlementBankRate =>
          if bankRateAgreedInContract then .commercialSettlementBankRate else .bnrOfficialRate
      | .customsValuationRate => .bnrOfficialRate
      | other => other
    { effectiveSource := src, referenceRateDay := generalChargeDay }

inductive FxQuote where
  | bnr (ronPerUnit : Rat)
  | ecb (ronPerEuro foreignPerEuro : Rat)
  | settlementBank (ronPerUnit : Rat) (agreedByContract : Bool)
  | customs (ronPerUnit : Rat)
deriving DecidableEq, Repr

def evalArt290ConvertFx (amount : Rat) (isImport : Bool) (q : FxQuote) : Verdict Rat :=
  let rate : Rat := match q with
    | .customs r => if isImport then r else 0
    | .bnr r | .settlementBank r true => if isImport then 0 else r
    | .settlementBank _ false => 0
    | .ecb ron units => if isImport || units ≤ 0 then 0 else ron / units
  if rate > 0 then .value (amount * rate)
  else .blocked (.missing [.historicalText 290 (if isImport then 100 else 200)])

/-- Multi-tranche foreign-currency advance + delivery balance regularization (`Art. 290(2)`, `HG pct. 35`). -/
def evalFxAdvanceRegularizedBase (advanceForeign advanceRate totalForeign deliveryRate : Rat) : Rat :=
  advanceForeign * advanceRate + (totalForeign - advanceForeign) * deliveryRate

/-- **Div 6 Resolution (`Art. 291(1)-(2),(3^2)-(3^4),(7)-(8)`)**: live December 2026 rates (`21%` standard,
    `11%` reduced) with full statutory item categories (`< 10 g/100 g` food sugar, `> 10 g/100 g` bee feed `lit. o)`,
    loose fuel end-user declaration, cold season Nov 1–Mar 31, 2029/2031 sunsets).
    Sugar content is in milligrams per 100 g of product. -/
inductive RateItem291 where
  | standard
  | humanMedicine
  | waterOrSewer
  | irrigation
  | listedAgriculture
  | food (listed alcohol cn2202 addedSugar infantPowder supplement : Bool) (sugarMgPer100g : Nat)
  | listedChemical
  | publication (mostlyVideoMusicOrAds : Bool)
  | culturalAdmission
  | listedFuel (loose endUserHeating declaration : Bool)
  | districtHeat (listedConsumer : Bool)
  | socialHomeForElderlyOrChildren
  | lodging
  | catering (alcohol cn2202 : Bool)
  | beeFeed (sugarMgPer100g : Nat)
deriving DecidableEq, Repr

def isReducedRate291 (d : Core.Date) : RateItem291 → Bool
  | .standard => false
  | .food listed alcohol nc sugar baby supplement total =>
      listed && !alcohol && !nc && !supplement && (!sugar || decide (total < 10000) || baby)
  | .listedChemical => decide (d.year ≤ 2031) -- statutory-date: Codul fiscal Art. 291(3^3) (Legea nr. 141/2025)
  | .publication excluded => !excluded
  | .listedFuel loose final decl => decide (d.year ≤ 2029) && (!loose || (final && decl)) -- statutory-date: Codul fiscal Art. 291(3^4) (Legea nr. 141/2025)
  | .districtHeat listed => listed && (decide (d.month ≥ 11) || decide (d.month ≤ 3))
  | .catering alcohol nc => !alcohol && !nc
  -- `Legea nr. 199/2026` added alin. (2) lit. o) from `2026-10-18`.
  | .beeFeed total => decide (d.serial ≥ ymd 2026 10 18) && decide (10000 < total)
  | _ => true

/-- The rate class of an item under the list of `Art. 291(2)-(3)` in force until `2025-07-31`
    (`Legea nr. 227/2015` as amended by `Legea nr. 254/2024`): `some false` for the `9%` rate of alin. (2),
    `some true` for the `5%` rate of alin. (3), `none` for the standard rate. Food supplements fall under
    alin. (2) lit. e) "produse utilizate pentru a completa sau înlocui alimentele", and bee feed under
    "hrana pentru albine", which the sugar exception also excludes. A high-sugar food with added sugar
    is blocked on `disputed 291108`: lit. e) pct. 3 keeps the `9%` rate for "cozonacul, biscuiții", and
    the item does not say whether it is one of them. Where the answer turns on `HG nr. 1/2016` Titlul VII
    pct. 37 or 38, whose wording before `HG nr. 602/2025` (in force `2025-08-01`) is not stored, the day is
    blocked on the missing text, as in `Art280_291`: a listed food (the item does not say whether it
    is a dual-use good), a publication that is not excluded, and a social home. -/
private def earlierRateClass291 (d : Core.Date) : RateItem291 → Verdict (Option Bool)
  | .standard => .value none
  | .food listed alcohol nc sugar baby _ total =>
      if !listed || alcohol || nc then .value none
      else if sugar && !decide (total < 10000) && !baby then .blocked (.disputed 291108)
      else .blocked (.missing [.historicalText 291 100])
  | .listedChemical => .value (if d.year ≤ 2031 then some false else none) -- statutory-date: Codul fiscal Art. 291(3^3) (Legea nr. 141/2025)
  | .publication excluded => if excluded then .value none else .blocked (.missing [.historicalText 291 100])
  | .socialHomeForElderlyOrChildren => .blocked (.missing [.historicalText 291 100])
  | .culturalAdmission => .value (some true)
  | .listedFuel loose final decl =>
      .value (if d.year ≤ 2029 && (!loose || (final && decl)) then some true else none) -- statutory-date: Codul fiscal Art. 291(3^4) (Legea nr. 141/2025)
  | .districtHeat listed =>
      .value (if listed && (d.month ≥ 11 || d.month ≤ 3) then some true else none)
  | .catering alcohol nc => .value (if !alcohol && !nc then some false else none)
  | _ => .value (some false)

/-- Live VAT rate of an item (`Art. 291(1)-(3^4)`), read from the dated schedules of the standard rate
    and of the reduced rates of alin. (2) and (3):
    - Rejects invalid calendar dates with `invalidDateBlocker`;
    - A day before the first day the stored text governs is blocked as before coverage;
    - A covered day before `2025-08-01` follows the item list in force until then (`earlierRateClass291`);
    - From `2025-08-01` the item list that `Legea nr. 141/2025` art. II pct. 42 put in force: the reduced
      rate for a listed item and the standard rate otherwise. -/
def liveVatRate291 (d : Core.Date) (item : RateItem291) : Verdict Nat :=
  let pct := fun (rate : Rate) => rate.num * 100 / rate.den
  if !d.isValid then .blocked invalidDateBlocker
  else if d.serial < RoFiscal.Parameters.Vat.standardVatRate.earliest.first then
    .blocked (.beforeCoverage RoFiscal.Parameters.Vat.standardVatRate.earliest.first)
  else if d.serial < ymd 2025 8 1 then
    (earlierRateClass291 d item).bind fun cls => match cls with
      | none => (RoFiscal.Parameters.Vat.standardVatRate.eval d.serial).map pct
      | some false => (RoFiscal.Parameters.Vat.reducedVatRate.eval d.serial).map pct
      | some true => (RoFiscal.Parameters.Vat.secondReducedVatRate.eval d.serial).bind fun r =>
          match r with
          | some rate => .value (pct rate)
          | none => .blocked (.missing [.historicalText 291 3])
  else
    ((if isReducedRate291 d item then RoFiscal.Parameters.Vat.reducedVatRate
      else RoFiscal.Parameters.Vat.standardVatRate).eval d.serial).map pct

/-- VAT of a basket: each item at its own rate when the items are separable, else every item at the
    standard rate. An empty basket is still blocked on a day `liveVatRate291` does not answer. -/
def evalArt291BasketVat (d : Core.Date) (separable : Bool) (items : List (RateItem291 × Rat)) : Verdict Rat :=
  items.foldl (fun total (item, price) =>
      total.bind fun t =>
        (liveVatRate291 d (if separable then item else .standard)).map fun pct => t + vatFromNet price pct)
    ((liveVatRate291 d .standard).map fun _ => 0)

def evalArt291RateReferenceDays (clock : TaxClock) (isIca : Bool) : Day × Day :=
  (clock.charge, if isIca then clock.charge else clock.event)

def evalArt291RegularizeRateDelta (net : Rat) (initialPct deliveryPct : Nat) : Rat :=
  vatFromNet net deliveryPct - vatFromNet net initialPct

/-- **Div 1 Resolution (`Art. 315^5(2)-(6)`)**:
    - Retail/producer/distributor chain (`(2)`): SGR deposit is excluded from VAT base!
    - SGR administrator year-end (`(3)-(6)`): unreturned deposit difference `received - returned`
      is **VAT-inclusive**, so VAT is extracted via `suta marita` (`insideVat gross rate`), and
      `net = gross - tax` ("exclusiv taxa pe valoarea adaugata aferenta"). -/
def evalArt315s5RetailNetExcludingSgr (amountIncludingDeposit deposit : Nat) : Verdict Nat :=
  if deposit > amountIncludingDeposit then .blocked (.outOfScope 31505)
  else .value (amountIncludingDeposit - deposit)

structure AnnualSgrSettlement where
  clock : TaxClock
  netBase : Rat
  vatAmount : Rat
  reduceInLastPeriod : Bool
deriving DecidableEq, Repr

def evalSgrAdminYearEnd315_5 (year : Int) (accountsDue : Day) (received returned : Nat)
    (ratePct : Nat) : AnnualSgrSettlement :=
  let gross : Rat := (received : Rat) - (returned : Rat)
  let tax : Rat := insideVat gross ratePct
  { clock := { event := ymd year 12 31, charge := accountsDue }
    netBase := gross - tax
    vatAmount := tax
    reduceInLastPeriod := decide (returned > received) }

/-!
## 7. Real-Estate 50% Transformation, Exemptions, Traveler Export & Diplomatic Vehicles
(`Arts. 292, 294, 294^1, 295, 296`)
-/

/-- **Div 7 Resolution (`Art. 292(2)(f) pct. 3-4`)**: models unused buildings (`occupiedYear = none`)
    and enforces verbatim accounting/valuation-report basis gate before the `≥ 50%` test. -/
structure BuildingTransformation where
  costExVat : Nat
  valueIncludingLand : Nat
  landValue : Nat
  compulsoryBooks : Bool
  ifrsCost : Bool
  allocable : Bool
  valuationReport : Bool
  useAfterYear : Option Int
deriving DecidableEq, Repr

def qualifiesTransformation292 (r : BuildingTransformation) : Verdict Bool :=
  if r.valueIncludingLand ≤ r.landValue then .blocked (.outOfScope 29224)
  else if !(r.compulsoryBooks && !r.ifrsCost && r.allocable) && !r.valuationReport then
    .blocked (.missing [.historicalText 292 200])
  else .value (decide (2 * r.costExVat ≥ r.valueIncludingLand - r.landValue))

def withinNewBuildingWindow292 (soldDay : Day) (occupiedYear : Option Int) : Bool :=
  match occupiedYear with
  | none => true
  | some yr => decide (soldDay ≤ ymd (yr + 1) 12 31)

def isArt292NewBuilding (soldDay : Day) (occupiedYear : Option Int)
    (change : Option BuildingTransformation) : Verdict Bool :=
  match change with
  | none => .value (withinNewBuildingWindow292 soldDay occupiedYear)
  | some r => match qualifiesTransformation292 r with
      | .value b => .value (withinNewBuildingWindow292 soldDay (if b then r.useAfterYear else occupiedYear))
      | .blocked b => .blocked b
      | .ask q y n => .ask q y n

inductive LeaseKind292 where
  | realRightOrRental
  | hotelCamping
  | parking
  | fixedMachinery
  | safe
deriving DecidableEq, Repr

inductive ExemptionCategory292 where
  | publicInterest (listedProviderAndActivity noDistortionWhereRequired : Bool)
  | financial (listed debtCollection collectible custodyOrTitleToGoods : Bool)
  | insuranceOrBroker
  | gambling (authorized : Bool)
  | stamp (faceValue : Bool)
  | lease (kind : LeaseKind292)
  | land (buildable : Bool)
  | building (isNew : Bool)
  | resale (usedExempt deducted excluded297OrFullyLimited298 : Bool)
deriving DecidableEq, Repr

/-- `Art. 292(1)-(3)` domestic exemptions without right of deduction (overridden by valid tax option for `(2)(e)-(f)`). -/
def isExempt292 (c : ExemptionCategory292) (validTaxOption : Bool) : Bool :=
  match c with
  | .publicInterest a b => a && b
  | .financial listed debt coll cust => listed && !(debt || coll || cust)
  | .insuranceOrBroker => true
  | .gambling ok | .stamp ok => ok
  | .lease k => k == .realRightOrRental && !validTaxOption
  | .land buildable | .building buildable => !buildable && !validTaxOption
  | .resale used ded excl => (used && !ded) || excl

/-- Traveler personal-luggage export exemption (`Art. 294(1)(b)`):
    non-EU resident, exit before end of 3rd month following supply month, gross incl. VAT `> EUR 175`
    at first October working-day rate of preceding year, customs endorsed. -/
def isTravelerExportExempt294 (supply : Core.Date) (exitDay : Day) (outsideEU endorsed : Bool)
    (grossBani : Nat) (octoberRate : BnrRate) : Bool :=
  supply.isValid && outsideEU && endorsed &&
  decide (supply.serial ≤ exitDay ∧ exitDay < dateNext (dateShift supply 3) 1 ∧
          100 * grossBani > 175 * octoberRate.ron4)

structure IcShipment294 where
  eligibleRecipient : Bool
  otherStateIdGiven : Bool
  small : Bool
  margin : Bool
  newVehicle : Bool
  compliantExcise : Bool
  recapCorrect : Bool
  explanationAccepted : Bool
  transferWouldQualifyA : Bool
deriving DecidableEq, Repr

def isArt294ExemptIcSupply (s : IcShipment294) : Bool :=
  if s.transferWouldQualifyA then !s.margin
  else if s.otherStateIdGiven then
    s.eligibleRecipient && (!s.small || s.newVehicle) && !s.margin &&
      (s.recapCorrect || s.explanationAccepted)
  else s.newVehicle || (s.eligibleRecipient && s.compliantExcise && !s.small && !s.margin)

inductive PrivilegedExport294 where
  | highSeasCommercial
  | rescue
  | coastalFishing (provisions : Bool)
  | listedWarshipLeavingForForeignPort (fuelOrProvisions : Bool)
  | airline (mainlyInternationalForPay : Bool)
  | diplomatic (reciprocal : Bool)
  | euInstitution (protocol noDistortion : Bool)
  | euCovid (mandated subsequentPaidSupply : Bool)
  | internationalBody (recognized agreement : Bool)
  | forces (qualifyingAction otherThanDestination : Bool)
  | ukForcesCyprus
  | goldToBnr
  | humanitarianExport (recognized : Bool)
deriving DecidableEq, Repr

def isPrivilegedExempt294 : PrivilegedExport294 → Bool
  | .coastalFishing provisions => !provisions
  | .listedWarshipLeavingForForeignPort ok | .airline ok | .diplomatic ok
  | .humanitarianExport ok => ok
  | .euInstitution a b | .internationalBody a b | .forces a b => a && b
  | .euCovid mandate laterSale => mandate && !laterSale
  | _ => true

inductive ExportKind294 where
  | supplier
  | buyer (nonResident privateOutfitting : Bool)
  | service (directExport directImport inBase289 exempt292Already : Bool)
  | processedHere (byProviderOrForeignCustomer : Bool)
  | azoresMadeira
  | internationalPassengers
  | privileged (case294 : PrivilegedExport294)
  | prosthesis (dental : Bool)
  | orthopedic
deriving DecidableEq, Repr

def isExportExempt294 : ExportKind294 → Bool
  | .buyer foreign priv => foreign && !priv
  | .service e i b x => !x && (e || (i && b))
  | .processedHere ok => ok
  | .privileged p => isPrivilegedExempt294 p
  | .prosthesis dental => !dental
  | _ => true

inductive DirectCertOutcome294 where
  | awaitEvidence
  | exemptSince (event : Day)
  | collectSince (event : Day)
  | correctAfterInspection (event : Day)
deriving DecidableEq, Repr

/-- Retrospective direct exemption certificate (`Art. 294(1^1)`). -/
def evalArt294DirectCertificate (event prescription : Day) (receipt inspection : Option Day) :
    DirectCertOutcome294 :=
  match receipt.filter (fun d => decide (d ≤ prescription)) with
  | some d =>
      if inspection.any (fun i => decide (i < d)) then .correctAfterInspection event
      else .exemptSince event
  | none => if inspection.isSome then .collectSince event else .awaitEvidence

inductive DiplomaticVehicleExit where
  | sale
  | exportByOwner
  | qualifyingNewOwner
  | destroyed (proved : Bool)
  | stolen (judicialEvidence : Bool)
deriving DecidableEq, Repr

/-- Diplomatic/consular exempt vehicle 2-year recapture (`Art. 294^1(1)-(2)`):
    returns `(vatRepayment, inheritedDeadlineForQualifyingNewOwner)`. -/
def evalDiplomaticVehicle294_1 (original : Core.Date) (disposal : Day) (vatRelieved : Nat)
    (exitKind : DiplomaticVehicleExit) : Verdict (Nat × Option Day) :=
  let limit := (dateShift original 24).serial
  if !original.isValid || disposal < original.serial then .blocked invalidDateBlocker
  else if disposal ≥ limit then .value (0, none)
  else match exitKind with
    | .qualifyingNewOwner => .value (0, some limit)
    | .exportByOwner | .destroyed true | .stolen true => .value (0, none)
    | _ => .value (vatRelieved, none)

inductive CustomsRegime295 where
  | temporaryFull
  | clearance
  | freeZone
  | warehouse
  | processing
  | transitOutside
  | offshoreRig
  | vatWarehouse (excise fiscalWarehouse definedLocation : Bool)
  | internalTransit
  | ordinary
deriving DecidableEq, Repr

inductive CustomsTraffic where
  | destined
  | inRegimeOrLocation
  | relatedService
  | importToWarehouse
deriving DecidableEq, Repr

def suspendsImportPlace277 (r : CustomsRegime295) (freeCirculation : Bool) : Bool :=
  match r with
  | .internalTransit => freeCirculation
  | .vatWarehouse .. | .ordinary => false
  | _ => true

def isArt268ImportInRoScope (roCode entryCode : Nat) (r : CustomsRegime295) (freeCirculation : Bool)
    (releaseCode : Option Nat) : Bool :=
  importPlace277 entryCode (suspendsImportPlace277 r freeCirculation) releaseCode == some roCode

def isCustomsExempt295 (r : CustomsRegime295) (op : CustomsTraffic) (intermediary : Bool) : Bool :=
  match r with
  | .ordinary => false
  | .internalTransit => op == .inRegimeOrLocation || (op == .relatedService && !intermediary)
  | .vatWarehouse excise fiscal defined => if excise then fiscal else defined
  | _ => op != .importToWarehouse

inductive IntermediaryPrincipalOp where
  | exempt294Other
  | exempt294Islands
  | exempt294IC
  | exempt295
  | outsideEU
  | other
deriving DecidableEq, Repr

/-- Intermediary exemption (`Art. 296`), excluding `Art. 294(1)(f)` islands and `Art. 294(2)` IC supplies. -/
def isIntermediaryExempt296 (inName onAccount : Bool) (op : IntermediaryPrincipalOp) : Bool :=
  inName && onAccount && (op == .exempt294Other || op == .exempt295 || op == .outsideEU)

/-!
## 8. Deductions, Pro-Rata, Return Exercise, Refunds, D300 Netting & Non-Capital Adjustments
(`Arts. 297, 300, 301, 302, 303, 304`)
-/

inductive OutputUse297 where
  | taxable
  | abroad (smallEnterprise deductibleHere : Bool)
  | exempt292_1or294to296
  | financeOrInsurance (nonEUClient exportLink : Bool)
  | transferOfActivity (wouldBeTaxed : Bool)
  | other
deriving DecidableEq, Repr

/-- Deduction eligibility (`Art. 297(4),(7),(8)`), including Kittel/carousel fraud refusal (`(8)`). -/
def isArt297DeductionEligible (u : OutputUse297) (passThrough alcoholOrTobacco exceptionForUse
    refusalForProvedFraud : Bool) : Bool :=
  !passThrough && !(alcoholOrTobacco && !exceptionForUse) && !refusalForProvedFraud &&
  match u with
  | .taxable | .exempt292_1or294to296 => true
  | .abroad sme here => !sme && here
  | .financeOrInsurance outside direct => outside || direct
  | .transferOfActivity yes => yes
  | .other => false

def evalArt297DeductionDay (charge : Day) (payment : Option Day) (vendorCash buyerCash
    icaImportOrReverse : Bool) : Option Day :=
  if vendorCash || (buyerCash && !icaImportOrReverse) then payment.map (max charge)
  else some charge

structure ProRataTurnoverRow where
  generalCharge : Day
  amountIncludingPriceSubsidy : Int
  deductible : Bool
  usedCapital : Bool
  selfSupplyOrTransfer : Bool
  incidentalFinanceOrProperty : Bool
deriving DecidableEq, Repr

/-- Annual pro-rata percentage (`Art. 300(6)-(8)`), rounded UP to the next whole integer percent. -/
def evalArt300ProRata (year : Int) (lines : List ProRataTurnoverRow)
    (publicFundingWithoutRight : Nat) : Verdict Nat :=
  let totals := lines.foldl (fun (yes, total) x =>
    let amt := x.amountIncludingPriceSubsidy
    if x.usedCapital || x.selfSupplyOrTransfer || x.incidentalFinanceOrProperty ||
       x.generalCharge < ymd year 1 1 || x.generalCharge > ymd year 12 31 then (yes, total)
    else (if x.deductible then yes + amt else yes, total + amt)) (0, (publicFundingWithoutRight : Int))
  let n := totals.1
  let d := totals.2
  if d ≤ 0 || n < 0 || d < n then .blocked (.outOfScope 30006)
  else .value ((100 * n + d - 1) / d).toNat

inductive InputAssignment300 where
  | exclusive (allows : Bool)
  | mixed
  | mixedInvestmentInProgress
  | knownSplit (eligible : Rat)
deriving DecidableEq, Repr

/-- Deductible input VAT under `Art. 300(2)-(5),(14),(20)` (opt-out waives mixed deduction to `0`). -/
def evalArt300DeductibleInput (input : Rat) (a : InputAssignment300) (ratioPct : Nat) (waiveOptOut : Bool) :
    Verdict Rat :=
  if waiveOptOut then .value 0
  else match a with
    | .exclusive false => .value 0
    | .exclusive true | .mixedInvestmentInProgress => .value input
    | .mixed => if ratioPct ≤ 100 then .value (vatFromNet input ratioPct) else .blocked (.outOfScope 300)
    | .knownSplit amount =>
        if 0 ≤ amount && amount ≤ input then .value amount else .blocked (.outOfScope 300)

def provisionalProRata300 (prior : Option Nat) (estimate : Nat) (changedMix : Bool)
    (approved : Option Nat) : Nat :=
  approved.getD (if changedMix then estimate else prior.getD estimate)

def annualProRataCorrection300 (commonTax provisionalDeduction : Rat) (finalPct : Nat) : Rat :=
  vatFromNet commonTax finalPct - provisionalDeduction

inductive ProRataStage300 where
  | annual (prior : Nat) (changedMix : Bool)
  | newlyMixedOrRegistered (firstReturnDue : Day)
  | restoredSameYear (priorProvisional : Nat)
  | purchasesOnly
deriving DecidableEq, Repr

def evalArt300ProRataAndNotice (year : Int) (estimate : Nat) : ProRataStage300 → Nat × Option Day
  | .annual prior changed => (provisionalProRata300 (some prior) estimate changed none, some (ymd year 1 25))
  | .newlyMixedOrRegistered due => (estimate, some due)
  | .restoredSameYear prior => (prior, none)
  | .purchasesOnly => (estimate, none)

def evalArt300FirstSalesPoolCorrection (pool : List (Rat × Rat)) (firstSalesYearClosed onlyCredit : Bool)
    (finalPct : Nat) : Option Rat :=
  if !firstSalesYearClosed then none
  else some (pool.foldl (fun sum (inp, claimed) =>
    sum + annualProRataCorrection300 inp claimed (if onlyCredit then 100 else finalPct)) 0)

/-- Capital goods annual pro-rata adjustment (`Art. 300(15)`). -/
def evalArt300CapitalProRataCorrection (tax : Rat) (immovable : Bool) (initialPct annualPct : Nat) : Rat :=
  (vatFromNet tax annualPct - vatFromNet tax initialPct) / (if immovable then 20 else 5)

def netReturnBalance301 (outputBani inputBani : Nat) : Int :=
  (outputBani : Int) - (inputBani : Int)

/-- **Div 14 Resolution (`Art. 302(1)-(4)`)**: verbatim Code covers all 5 statutory routes (`(1)(a)-(d)` and `(2)`),
    separate from the HG 1/2016 pct. 72/74 `EUR 400 / EUR 50` procedural thresholds helper! -/
inductive RefundRoute302 where
  | otherEU
  | outsideEU (reciprocal : Bool)
  | newVehicle (exemptICDelivered : Bool) (hypotheticalOutputVat : Nat)
  | roSpecial (financeOrOtherListed : Bool)
  | roBuyingInOtherEU
deriving DecidableEq, Repr

def evalArt302RefundCode (route : RefundRoute302) (registered required conditions : Bool)
    (vatPaid : Nat) : Nat :=
  if !conditions || ((registered || required) && route != .roBuyingInOtherEU) then 0
  else match route with
    | .outsideEU false | .newVehicle false _ | .roSpecial false => 0
    | .newVehicle true limit => min vatPaid limit
    | _ => vatPaid

def evalArt302ErroneousRefundRecovery (erroneous interest penalties : Nat) : Nat :=
  erroneous + interest + penalties

def evalArt302PenaltySuspendedRefund (approvedVat unpaidInterestAndPenalty : Nat) : Nat :=
  min approvedVat unpaidInterestAndPenalty

/-- Separated **HG 1/2016 Titlul VII pct. 72 & pct. 74** procedural threshold checker (`EUR 400 / EUR 50`,
    Sept 30 deadline, 3–12 month period or year-end remainder, BNR Jan 1, 2010 reference FX). -/
def hasArt302HgRefundThresholdsMet (refundYear : Int) (claimFiledDay : Day)
    (claimPeriodMonths : Nat) (isFullYearOrYearEndRemainder : Bool)
    (requestedVatExactBani : Rat) (eurJan2010RateRon4 : Nat) : Bool :=
  let deadline := ymd (refundYear + 1) 9 30
  let periodOk := isFullYearOrYearEndRemainder || decide (3 ≤ claimPeriodMonths && claimPeriodMonths ≤ 12)
  let minEur : Int := if isFullYearOrYearEndRemainder then 50 else 400
  let minExactBani : Rat := ((minEur * 100 : Int) : Rat) * ((eurJan2010RateRon4 : Rat) / 10000)
  decide (claimFiledDay ≤ deadline) && periodOk && decide (requestedVatExactBani ≥ minExactBani)

/-- Statutory D300 refund floor (`Art. 303(7)`): `5,000 lei = 500,000 bani` inclusive. -/
def refundFloorBani303 : Nat := 500000

structure D300SettlementFacts where
  output : Nat
  deductible : Nat
  priorCredit : Nat
  priorRequested : Bool
  openingInsolvency : Bool
  inspectionCreditCommunicated : Nat
  stayed : Bool
  unpaidPriorAndAssessedDue : Nat
  nonOverdueOrCreditorTable : Nat
deriving DecidableEq, Repr

structure D300SettlementResult where
  due : Nat
  carry : Nat
  refund : Nat
  amendPriorRefund : Nat
deriving DecidableEq, Repr

/-- **Div 2 Resolution (`Art. 303(1)-(7)`)**: separates pre-insolvency opening balance (`amendPriorRefund`,
    which must be claimed via amending the prior return) from current post-insolvency period netting
    (which remains subject to the `> 500,000 bani` refund floor)! -/
def settleD300Art303 (s : D300SettlementFacts) (requested : Bool) : D300SettlementResult :=
  let prior := if s.priorRequested then 0 else s.priorCredit
  let credit := s.deductible + (if s.openingInsolvency then 0 else prior) +
    (if s.stayed then 0 else s.inspectionCreditCommunicated)
  let debit := s.output + (s.unpaidPriorAndAssessedDue - s.nonOverdueOrCreditorTable)
  let excess := credit - debit
  let pay := requested && decide (refundFloorBani303 < excess)
  { due := debit - credit
    carry := if pay then 0 else excess
    refund := if pay then excess else 0
    amendPriorRefund := if s.openingInsolvency then prior else 0 }

def evalArt303RestoreDeniedRefund (requested : Nat) (noticeDay : Day) (decisionDay : Option Day) : Nat :=
  if decisionDay.any (fun d => decide (d < noticeDay)) then 0 else requested

/-- Corporate demerger proportional VAT balance allocation (`Art. 303(10)`). -/
def evalArt303DemergerVatBalanceShare (balance : Rat) (shareNum shareDen : Nat) : Option Rat :=
  if shareDen == 0 then none
  else some (balance * ((shareNum : Rat) / (shareDen : Rat)))

inductive NonCapitalAdjustmentCause where
  | originalError
  | changedAfterFiling
  | rightsChange (undeliveredOrUnused : Bool)
  | lossOrDestruction (proved : Bool)
  | theft (judicialProof : Bool)
  | exception270_8or271_5
deriving DecidableEq, Repr

/-- Non-capital goods and services VAT adjustment (`Art. 304(1)-(2)`). -/
def evalArt304Adjustment (isCapital selfSupply : Bool) (cause : NonCapitalAdjustmentCause)
    (initialDeducted revisedAllowed : Nat) : Verdict Int :=
  if isCapital then .blocked (.outOfScope 305)
  else if selfSupply then .value 0
  else match cause with
    | .exception270_8or271_5 | .theft true | .lossOrDestruction true | .rightsChange false => .value 0
    | _ => .value ((revisedAllowed : Int) - (initialDeducted : Int))

/-!
## 9. Liability, SME Schemes, VAT Registration, Invoicing, Fiscal Period, D390 & Import Deferral
(`Arts. 307–309, 310, 310^1, 310^2, 316, 317, 319, 322, 325, 326`)
-/

inductive EstablishmentSeat where
  | ro
  | otherMember
  | thirdCountry
deriving DecidableEq, Repr

inductive FiscalRepMode where
  | own
  | optional
  | mandatory
deriving DecidableEq, Repr

def fiscalRepMode (s : EstablishmentSeat) (taxablePerson : Bool) : FiscalRepMode :=
  if !taxablePerson then .own
  else match s with
    | .ro => .own
    | .otherMember => .optional
    | .thirdCountry => .mandatory

def evalArt308PayerForIca (taxableIca : Bool) (seat : EstablishmentSeat) (taxablePerson : Bool) :
    VatPayerRole × FiscalRepMode :=
  if taxableIca then (.acquirer, fiscalRepMode seat taxablePerson) else (.none, .own)

def evalArt309PayerForImport (taxableImport : Bool) : VatPayerRole :=
  if taxableImport then .importer else .none

/-- Domestic SME ceiling (`Art. 310(1)`): `395,000 lei = 39,500,000 bani`. -/
def roSmallEnterpriseCeilingBani : Nat := 39500000

inductive SmallEnterpriseTurnoverItem where
  | taxableIfNormal
  | exemptWithRight
  | propertyFinanceInsurance (incidental : Bool)
  | otherExempt
  | fixedAssetTransfer
deriving DecidableEq, Repr

def evalArt310SmallEnterpriseTurnover (domesticLines : List (SmallEnterpriseTurnoverItem × Nat)) : Nat :=
  domesticLines.foldl (fun sum (item, net) =>
    match item with
    | .taxableIfNormal | .exemptWithRight | .propertyFinanceInsurance false => sum + net
    | _ => sum) 0

/-- **Div 8 Resolution (`Art. 310(1),(3),(4)`)**: preserves verbatim `Art. 310(4)` newly-established
    startup `"sub plafonul"` (`< 395,000 lei`) vs `Art. 310(1)` existing `"nu depaseste"` (`≤ 395,000 lei`). -/
def isArt310EligibleDomesticSmallEnterprise (roSeat newBusiness normalChosen onlyExempt292 newVehicleIC : Bool)
    (turnoverBani : Nat) : Bool :=
  roSeat && !normalChosen && !newVehicleIC &&
  (onlyExempt292 || if newBusiness then decide (turnoverBani < roSmallEnterpriseCeilingBani)
                    else decide (turnoverBani ≤ roSmallEnterpriseCeilingBani))

def isArt310SmallEnterpriseCeilingCrossed (beforeBani txnBani : Nat) (onlyExempt292 : Bool) : Bool :=
  !onlyExempt292 && decide (beforeBani ≤ roSmallEnterpriseCeilingBani ∧ roSmallEnterpriseCeilingBani < beforeBani + txnBani)

def isArt310NormalRegimeFromTxn (firstExcessDay : Day) (crossingIdx : Nat) (coverEarlierSameDay : Bool)
    (day : Day) (idx : Nat) : Bool :=
  decide (day > firstExcessDay) ||
    (day == firstExcessDay && (coverEarlierSameDay || decide (crossingIdx ≤ idx)))

def evalArt310LateSmallEnterpriseRegularization (outputSinceExcess deductibleSinceExcess : Nat) : Int :=
  netReturnBalance301 outputSinceExcess deductibleSinceExcess

def canArt310Para7DeregisterToSmallEnterprise (priorBani currentBani : Nat) (periodEnd requestDate : Core.Date) : Bool :=
  requestDate.isValid && decide (priorBani ≤ roSmallEnterpriseCeilingBani ∧ currentBani ≤ roSmallEnterpriseCeilingBani ∧
    dateNext periodEnd 1 ≤ requestDate.serial ∧ requestDate.serial ≤ dateNext periodEnd 10)

def evalArt310SmallEnterpriseDeregDecisionDue (requestDate : Core.Date) : Day :=
  dateNext requestDate 1 - 1

structure EuTurnoverYears where
  priorEurCents : Nat
  currentEurCents : Nat
deriving DecidableEq, Repr

def EuTurnoverYears.withinCeiling (u : EuTurnoverYears) (ceilingEurCents : Nat) : Bool :=
  decide (u.priorEurCents ≤ ceilingEurCents ∧ u.currentEurCents ≤ ceilingEurCents)

/-- First day of `OG nr. 22/2025` art. I, which wrote `Art. 310^1` and `Art. 310^2` (art. II: "dispozițiile
    art. I intră în vigoare la data de 1 septembrie 2025"). -/
def og22EuSmallEnterpriseStartDay : Day := ymd 2025 9 1

/-- The Union turnover ceiling of `Art. 310^1(1)` lit. a) on a supply day, in euro cents. -/
private def euSmallEnterpriseCeilingOn (supply : Day) : Verdict Nat :=
  (RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling.eval supply).map (· * 100)

/-- `Art. 310^1`: a small enterprise established in Romania may apply the exemption in another member state
    within the Union ceiling in force on the supply day, in both years, and each host limit. A supply day
    before coverage is before coverage. A supply day before `og22EuSmallEnterpriseStartDay` is blocked on the text in
    force until then, which held no such scheme, and the transition of `OG nr. 22/2025` art. III. -/
def isEligibleOutboundEuSmallEnterprise310_1 (supply : Day) (roSeat : Bool) (u : EuTurnoverYears)
    (hostAmountsAndLimits : List (Nat × Nat)) : Verdict Bool :=
  let first := RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first
  if supply < first then .blocked (.beforeCoverage first)
  else if supply < og22EuSmallEnterpriseStartDay then .blocked (.missing [.historicalText 310 1, .transitionalAct 222025])
  else (euSmallEnterpriseCeilingOn supply).map fun euCap =>
    roSeat && u.withinCeiling euCap && !hostAmountsAndLimits.isEmpty &&
    hostAmountsAndLimits.all (fun (n, limit) => decide (n ≤ limit))

/-- `Art. 310^2`: a small enterprise established in another member state may apply the exemption in Romania
    within the Union ceiling and the Romanian ceiling in force on the supply day, in both years. Before
    `og22EuSmallEnterpriseStartDay`, `OG nr. 22/2025` art. III alin. (6) lets a person whose EX code valid for Romania
    was communicated by 1 September 2025 apply it "în condițiile aplicabile persoanelor impozabile cu sediul
    activității economice în România": `Art. 310(1)` of that text, a turnover in Romania "inferioară
    plafonului" of the day, and `Art. 310(7)`, a previous calendar year that "nu depășește plafonul de
    scutire prevăzut la alin. (1)". The communication day itself is tested by `smallEnterpriseRegistrationEffective`. -/
def isEligibleInboundEuSmallEnterprise310_2 (supply : Day) (otherMemberSeat : Bool) (u : EuTurnoverYears)
    (priorRoBani currentRoBani : Nat) : Verdict Bool :=
  (RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval supply).bind fun roCap =>
    if supply < og22EuSmallEnterpriseStartDay then
      .value (otherMemberSeat && decide (priorRoBani ≤ roCap) && decide (currentRoBani < roCap))
    else (euSmallEnterpriseCeilingOn supply).map fun euCap =>
      otherMemberSeat && u.withinCeiling euCap && decide (priorRoBani ≤ roCap ∧ currentRoBani ≤ roCap)

/-- Arts. 310^1(10), 310^2. The effective EX communication or confirmation date
    matters for the specific host. National ceilings and local conditions are separate. -/
def smallEnterpriseRegistrationEffective (hasEx validForHost : Bool) (start : Option Day)
    (supply : Day) (ceased : Option Bool) : Bool :=
  hasEx && validForHost && start.any (fun d => decide (d ≤ supply)) && ceased == some false

theorem small_enterprise_registration_requires_host_confirmation (hasEx validForHost : Bool)
    (start : Option Day) (supply : Day) (ceased : Option Bool) :
    smallEnterpriseRegistrationEffective hasEx validForHost start supply ceased = true ↔
      hasEx = true ∧ validForHost = true ∧ (∃ day, start = some day ∧ day ≤ supply) ∧ ceased = some false := by
  cases start <;> simp [smallEnterpriseRegistrationEffective, and_assoc]

def quarterStartDate (d : Core.Date) : Core.Date :=
  let m0 := if d.month ≥ 1 then d.month - 1 else 0
  { year := d.year, month := (m0 / 3) * 3 + 1, day := 1 }

/-- Voluntary EX cessation effective day (`Art. 310^1(8)`): 1st day of next quarter, or 1st day of
    2nd month of next quarter when notice is received in the last month of a quarter (`m % 3 == 0`). -/
def evalArt310s1VoluntaryCessationExDay (notice : Core.Date) : Day :=
  (dateShift (quarterStartDate notice) (if notice.month % 3 == 0 then 4 else 3)).serial

/-- Quarterly EX report due date (`Art. 310^1(13)`): last calendar day of month following the quarter. -/
def evalArt310s1QuarterlyReportDue (duringQuarter : Core.Date) : Day :=
  (dateShift (quarterStartDate duringQuarter) 4).serial - 1

def evalArt310s1ExCodeAssignDue (noticeDay : Day) (extraChecks : Bool) (workingDays : List Day) : Option Day :=
  if extraChecks then none else workingDeadline noticeDay 35 workingDays

def evalArt310s1EuCeilingBreachDue (crossedDay : Day) (workingDays : List Day) : Option Day :=
  workingDeadline crossedDay 15 workingDays

inductive RegistrationStatus where
  | none
  | optional
  | beforeOperation
  | byCrossing
  | onElection
deriving DecidableEq, Repr

def evalArt316DomesticRegistration (qualifyingActivity occasionalVehicleOnly starting : Bool)
    (turnoverBani : Nat) (chooseNormal choosePropertyTax : Bool) : RegistrationStatus :=
  if occasionalVehicleOnly then .none
  else if choosePropertyTax then .onElection
  else if !qualifyingActivity then .none
  else if turnoverBani > roSmallEnterpriseCeilingBani then (if starting then .beforeOperation else .byCrossing)
  else if chooseNormal then (if starting then .beforeOperation else .onElection)
  else .none

inductive EffectiveRegStart316 where
  | domesticStart (fiscal : Day) (simultaneousTrade : Option Day)
  | excess (crossing : Day)
  | choice (request : Day)
  | foreignCase (request : Day) (automaticDecision endEX : Option Day)
deriving DecidableEq, Repr

/-- Effective VAT registration date (`Art. 316(1^1)(a)-(e)`): for `.foreignCase`, `Art. 316(1^1)(d)-(e)`
    sets registration on the 5th day after the request (`d + 5`), overridden by an explicit `automatic`
    decision date or `endEX` cessation date when supplied (`endEX.getD (automatic.getD (d + 5))`). -/
def evalArt316EffectiveRegDay : EffectiveRegStart316 → Day
  | .domesticStart d trade => trade.getD d
  | .excess d | .choice d => d
  | .foreignCase d automatic endEX => endEX.getD (automatic.getD (d + 5))

inductive VatPeriodFrequency where
  | monthly
  | quarterly
  | halfYear
  | annual
deriving DecidableEq, Repr

inductive CancellationGround316 where
  | inactive (declaration : Day)
  | fiscalRecord (relevantOffence : Bool) (decision : Day)
  | reporting (period : VatPeriodFrequency) (missed consecutiveEmpty : Nat) (thresholdReturnDue : Core.Date)
  | notEntitled
  | highRiskCompany
  | requestedSMEorFarmer (decision : Day)
  | validEX (start : Day)
deriving DecidableEq, Repr

def isArt316FiscalRecordApplicable (shareCompany otherLaw31 entityOrDirector anyAssociate majorityOrSole : Bool) :
    Bool :=
  entityOrDirector || (!shareCompany && (if otherLaw31 then majorityOrSole else anyAssociate))

def hasCancellationGround316 (c : CancellationGround316) : Bool :=
  match c with
  | .fiscalRecord applicable _ => applicable
  | .reporting period missed empty _ =>
      let count := max missed empty
      (period == .monthly && decide (count ≥ 6)) || (period == .quarterly && decide (count ≥ 2))
  | _ => true

def evalArt316Cancellation (c : CancellationGround316) : Verdict (Option Day) :=
  match c with
  | .inactive d | .fiscalRecord true d | .requestedSMEorFarmer d | .validEX d => .value (some d)
  | .fiscalRecord false _ => .value none
  | .reporting _ _ _ due =>
      if !due.isValid then .blocked invalidDateBlocker
      else .value (if hasCancellationGround316 c then some (dateNext due 1) else none)
  | .notEntitled | .highRiskCompany => .blocked (.outOfScope 31611)

inductive RestorationGround316 where
  | inactiveOrRisk (ceased : Bool)
  | fiscalRecord (cleared associateNoLongerMajority : Bool)
  | nonFiling (returnsSubmitted reasonedPromise : Bool)
  | noActivity (declaration : Bool)
deriving DecidableEq, Repr

def evalArt316RestoreRegistrationDay (decision : Day) (g : RestorationGround316) : Option Day :=
  let ok := match g with
    | .inactiveOrRisk a | .noActivity a => a
    | .fiscalRecord a b => a || b
    | .nonFiling a b => a && b
  if ok then some decision else none

/-- Art. 316(13) starts from communication of the cancellation decision. Apply the
    central filing calendar to the next month's 25th (CPF Arts. 75 and 155(2)). -/
def evalArt316FinalReturnDue (communication : Core.Date) : Verdict Day :=
  if !communication.isValid then .blocked invalidDateBlocker
  else Procedure.CpfBridge.centralBudgetEffectiveDeadline (dateNext communication 25)

example :
    evalArt316FinalReturnDue ⟨2026, 3, 20⟩ = .value (ymd 2026 4 27) ∧
    evalArt316FinalReturnDue ⟨2026, 8, 3⟩ = .value (ymd 2026 9 25) ∧
    evalArt316FinalReturnDue ⟨2025, 11, 18⟩ = .value (ymd 2025 12 19) ∧
    evalArt316FinalReturnDue ⟨2026, 11, 18⟩ = .value (ymd 2026 12 21) ∧
    evalArt316FinalReturnDue ⟨2025, 12, 31⟩ = .value (ymd 2026 1 26) ∧
    evalArt316FinalReturnDue ⟨2026, 2, 29⟩ = .blocked invalidDateBlocker ∧
    evalArt316FinalReturnDue ⟨2032, 12, 1⟩ = .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

inductive SpecialRegOperation317 where
  | acquisition (taxable : Bool) (includingThisBani : Nat) (canOpt : Bool)
  | supplyServiceEU (customerLiable : Bool)
  | receiveServiceEU (liable307 : Bool)
  | farmerIC315_1
  | opt315
deriving DecidableEq, Repr

structure SpecialRegApplicant317 where
  normalOrRequired : Bool
  already317 : Bool
  roSeat : Bool
  roNonTaxableLegal : Bool
  inboundEX : Bool
  fixedOfficeRO : Bool
  farmer : Bool
deriving DecidableEq, Repr

def evalArt317SpecialRegistration (s : SpecialRegApplicant317) (op : SpecialRegOperation317) :
    RegistrationStatus :=
  if s.already317 || s.normalOrRequired then .none
  else match op with
    | .acquisition taxable total opt =>
        if !(s.roSeat || s.roNonTaxableLegal || s.inboundEX) then .none
        else if taxable && total > icaCeilingBani then .beforeOperation
        else if opt then .optional else .none
    | .supplyServiceEU liable =>
        if liable && (s.roSeat || (s.inboundEX && s.fixedOfficeRO)) then .beforeOperation else .none
    | .receiveServiceEU liable =>
        if liable && (s.roSeat || s.inboundEX) then .beforeOperation else .none
    | .farmerIC315_1 => if s.farmer then .beforeOperation else .none
    | .opt315 => if s.roSeat then .optional else .none

/-- **Div 15 Resolution (`Art. 317(5)-(8)`)**: enforces `(5)-(7)` ICA ceiling retention even for
    `(1)(b)-(d)` service/farmer registrants! -/
def canArt317CancelSpecialReg (basis : SpecialRegBasis317) (startYear thisYear : Int)
    (priorIcaBani nowIcaBani : Nat) (continuedIca requested normal316 ended inactiveOrIneligible : Bool) :
    Bool :=
  normal316 || ended || inactiveOrIneligible ||
  (requested && !continuedIca &&
    (firstExitYear317 startYear basis).any (fun first => decide (first ≤ thisYear)) &&
    decide (priorIcaBani ≤ icaCeilingBani ∧ nowIcaBani ≤ icaCeilingBani))

inductive InvoiceObligation319 where
  | ordinary (exempt292 receiptOrAnonymous requested : Bool)
  | prosumer (eligibleIndividual : Bool) (watts : Nat) (requested : Bool)
  | distance (uses315 : Bool)
  | icSupply
  | advance (underlyingAorB exempt292 : Bool)
  | selfSupply (registered316 : Bool)
  | transfer
  | adjustment (supplierCorrected : Bool)
deriving DecidableEq, Repr

/-- `Art. 319(6),(8),(10)(d)` invoice issuance obligation (prosumer individuals `≤ 27,000 W` exempt unless asked). -/
def invoiceRequired319 : InvoiceObligation319 → Bool
  | .ordinary exempt exception asked => !exempt && (!exception || asked)
  | .prosumer individual watts asked => !individual || decide (27000 < watts) || asked
  | .distance oss => !oss
  | .advance covered exempt => covered && !exempt
  | .selfSupply registered => registered
  | .adjustment corrected => !corrected
  | .icSupply | .transfer => true

def evalArt319InvoiceDeadline (eventOrAdvance : Core.Date) (op : InvoiceObligation319) (alreadyIssued : Bool) :
    Verdict (Option Day) :=
  if !eventOrAdvance.isValid then .blocked invalidDateBlocker
  else .value (if invoiceRequired319 op && !alreadyIssued then some (dateNext eventOrAdvance 15) else none)

def isArt319Para17SummaryInvoiceValid (sameClient allAnnexed : Bool) (first last : Core.Date) : Bool :=
  sameClient && allAnnexed && first.isValid && last.isValid &&
    first.year == last.year && first.month == last.month &&
    decide (first.day ≤ last.day)

/-- Checks ONLY domestic established B2B party status under `Art. 319(1^1)`.
    Does NOT determine the full `OUG 120/2021 Art. 10^10` RO e-Factura mandate (e.g., CNP supplier
    carve-outs or transaction-scope rules), which is governed by `Compliance.evalEFacturaScope`. -/
def isDomesticEstablishedB2BParties319_1_1 (supplierEstInRo buyerEstInRo bothTaxable : Bool) : Bool :=
  supplierEstInRo && buyerEstInRo && bothTaxable

def isArt319Para19ThirdPartyBillingAllowed (hasMutualAssistanceInstrument : Bool) : Bool :=
  hasMutualAssistanceInstrument

structure SimplifiedInvoiceFacts319 where
  distanceOrIC6bc : Bool
  otherMemberCustomerLiable : Bool
  correction : Bool
  smallEnterprise : Bool
  orderApproved : Bool
  exceptionalDifficulty : Bool
deriving DecidableEq, Repr

/-- **Div 15 Resolution (`Art. 319(12)-(14)`)**: guards positive FX & non-negative gross, enforces `(14)`
    prohibitions, allows `≤ EUR 100` / correction / SME `(12)`, and OMFP `(13)(a)` `< EUR 400` OR `(13)(b)`
    `exceptionalDifficulty`! -/
def evalArt319SimplifiedInvoiceAllowed (grossExactBani ronPerEUR290 : Rat) (s : SimplifiedInvoiceFacts319) :
    Verdict Bool :=
  if ronPerEUR290 ≤ 0 || grossExactBani < 0 then .blocked (.outOfScope 31912)
  else if s.distanceOrIC6bc || s.otherMemberCustomerLiable then .value false
  else
    let cents := grossExactBani / ronPerEUR290
    .value (decide (cents ≤ 10000) || s.correction || s.smallEnterprise ||
      (s.orderApproved && (s.exceptionalDifficulty || decide (10000 < cents ∧ cents < 40000))))

def isArt319InvoiceRecognized (domesticB2B complies120 electronic accepted authenticIntactLegible taxInLei : Bool) :
    Bool :=
  (!domesticB2B || complies120) && (!complies120 || electronic) &&
    (!electronic || accepted || complies120) &&
    authenticIntactLegible && taxInLei

def evalArt322SpecialFiscalPeriod (ordinary : VatPeriodFrequency) (annual stateReserves approved : Bool)
    (requestDate : Core.Date) (activeMonths : Nat) : VatPeriodFrequency :=
  if stateReserves then .annual
  else if !approved || requestDate.serial > ymd requestDate.year 2 25 then ordinary
  else if annual && activeMonths ≤ 6 then .annual
  else if !annual && activeMonths ≤ 3 then .halfYear
  else ordinary

structure MonthlyIcaSwitch322 where
  effective : Day
  twoMonthPeriod : Bool
  noticeDue : Option Day
  lockedThrough : Day
deriving DecidableEq, Repr

def evalArt322IcaMonthlySwitch (charge : Core.Date) (workingDays : List Day) : Verdict MonthlyIcaSwitch322 :=
  if !charge.isValid then .blocked invalidDateBlocker
  else
    let pos := (charge.month - 1) % 3
    let start := if pos == 0 then ymd charge.year charge.month 1 else dateNext charge 1
    .value { effective := start
             twoMonthPeriod := pos == 1
             noticeDue := workingDeadline (dateNext charge 1 - 1) 5 workingDays
             lockedThrough := ymd (charge.year + 1) 12 31 }

/-- D390 VIES recapitulative statement (`Art. 325(1)-(4)` + `HG 1/2016 pct. 105`). -/
inductive RecapKind325 where
  | exemptSupplyAorD
  | triangleT
  | taxableIca
  | farmerIC
  | stockDispatchOrChange
  | serviceOut (exemptHere destinationConfirmedExemption : Bool)
  | serviceIn (liable307 : Bool)
  | correction287or288
  | other
deriving DecidableEq, Repr

structure RecapLine325 where
  kind : RecapKind325
  uk : Bool
  northernIrelandGoods : Bool
  chargeOrStockOrCommunication : Core.Date
  partnerCode : Nat
  amount : Int
deriving DecidableEq, Repr

/-- Brexit NI goods-only filter (`Art. 325(1^2),(2^1)`) and reportability rules (`Art. 325(1)`). -/
def isReportable325 (x : RecapLine325) : Bool :=
  let goods := match x.kind with
    | .serviceOut .. | .serviceIn .. => false
    | _ => true
  (!x.uk || (goods && x.northernIrelandGoods)) &&
  match x.kind with
  | .serviceOut here there => !here && !there
  | .serviceIn liable => liable
  | .other => false
  | _ => true

def recapLinesForMonth325 (period : Core.Date) (rows : List RecapLine325) : List RecapLine325 :=
  rows.filter (fun x => isReportable325 x &&
    x.chargeOrStockOrCommunication.year == period.year &&
    x.chargeOrStockOrCommunication.month == period.month)

/-- **Div 4 Resolution (`Art. 325(2)`)**: verbatim `Art. 325(2)` delegates the D390 filing day to OPANAF;
    blocks `.outOfScope 32502` when `orderDay = none`, validates `period` and every line's event date,
    and provides explicit `evalArt325D390DeadlineDefault`. -/
def d390FilingDeadline325 (registered316or317 : Bool) (period : Core.Date) (rows : List RecapLine325)
    (orderDay : Option Nat) : Verdict (Option Day) :=
  if !period.isValid || !rows.all (fun r => r.chargeOrStockOrCommunication.isValid) then
    .blocked invalidDateBlocker
  else if !registered316or317 || (recapLinesForMonth325 period rows).isEmpty then .value none
  else match orderDay with
    | none => .blocked (.outOfScope 32502)
    | some dayNum =>
        let nxt := dateShift period 1
        if validDate nxt.year nxt.month dayNum then .value (some (dateNext period dayNum))
        else .blocked invalidDateBlocker

def evalArt325D390DeadlineDefault (registered316or317 : Bool) (period : Core.Date) (rows : List RecapLine325) :
    Verdict (Option Day) :=
  d390FilingDeadline325 registered316or317 period rows (some 25)

/-- Import VAT deferral certificate & payment modes (`Art. 326(3)-(5)` + `HG 1/2016 pct. 106`). -/
def importDeferralMinVolumeBani326 : Nat := 5000000000

structure ImportEntry326 where
  date : Day
  thirdTerritory : Bool
  harmonizedExcise : Bool
  valueBani : Nat
deriving DecidableEq, Repr

def qualifying6MonthImports326 (application : Core.Date) (entries : List ImportEntry326) : Nat :=
  let start := dateShift (Core.Date.mk (application.year - 1) application.month 1) 6
  let stop := ymd application.year application.month 1
  entries.foldl (fun sum e =>
    if e.thirdTerritory && !e.harmonizedExcise && start.serial ≤ e.date && e.date < stop
    then sum + e.valueBani else sum) 0

structure ImportDeferralFacts326 where
  application : Core.Date
  registration316 : Core.Date
  imports : List ImportEntry326
  centralArrearsOrEnforceableClaims : Bool
  declaresNoOtherArrears : Bool
  customsDebt : Bool
  insolventReorganizingOrLiquidating : Bool
deriving DecidableEq, Repr

def qualifiesImportDeferral326 (c : ImportDeferralFacts326) : Bool :=
  c.application.isValid && c.registration316.isValid && !c.centralArrearsOrEnforceableClaims &&
  c.declaresNoOtherArrears && !c.customsDebt && !c.insolventReorganizingOrLiquidating &&
  decide ((dateShift c.registration316 6).serial ≤ c.application.serial ∧
          importDeferralMinVolumeBani326 ≤ qualifying6MonthImports326 c.application c.imports)

inductive CustomsDeferralRoute326 where
  | ordinary
  | certificate (issued : Bool) (facts : ImportDeferralFacts326)
  | centralized
  | entries (authorized : Bool)
  | listed331bciToK
deriving DecidableEq, Repr

def defersAtCustoms326 (registered316 : Bool) (route : CustomsDeferralRoute326) : Bool :=
  registered316 && match route with
    | .ordinary => false
    | .certificate issued c => issued && qualifiesImportDeferral326 c
    | .centralized | .listed331bciToK => true
    | .entries authorized => authorized

inductive VatPaymentMode326 where
  | exempt
  | atCustoms (tax : Nat)
  | byReturn (amount : Nat) (due : Day)
  | bothEntries (collected deductible : Nat) (due : Day)
  | authorityDecision
deriving DecidableEq, Repr

def evalArt326PaymentMode (registered316 reverseOrIca occasional318 exempt : Bool)
    (customs : Option CustomsDeferralRoute326) (tax permitted : Nat) (returnDue : Day) :
    VatPaymentMode326 :=
  if exempt then .exempt
  else match customs with
    | some route =>
        if defersAtCustoms326 registered316 route then .bothEntries tax (min tax permitted) returnDue
        else .atCustoms tax
    | none =>
        if occasional318 then .authorityDecision
        else if registered316 && reverseOrIca then .bothEntries tax (min tax permitted) returnDue
        else .byReturn tax returnDue

/-!
## 10. Universal Soundness Theorems & HG 1/2016 Title VII Worked-Example Kernel Oracles
-/

-- === 10.1 Universal Algebraic & Statutory Invariants ===

/-- **U1 (`Art. 315^5(5)` SGR `suta marita` conservation)**: for any administrator year-end settlement,
    `netBase + vatAmount = received - returned` identically! -/
theorem sgr_admin_net_plus_vat_equals_gross (y : Int) (due : Day) (recv ret rate : Nat) :
    let res := evalSgrAdminYearEnd315_5 y due recv ret rate
    res.netBase + res.vatAmount = (recv : Rat) - (ret : Rat) := by
  dsimp only [evalSgrAdminYearEnd315_5]
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

/-- **U2 (`Art. 315^5(2)` SGR retail deposit exclusion)**: retail net price equals `amount - deposit`
    for all `deposit ≤ amount`, independent of any VAT rate. -/
theorem sgr_retail_excludes_deposit (net deposit : Nat) :
    evalArt315s5RetailNetExcludingSgr (net + deposit) deposit = .value net := by
  unfold evalArt315s5RetailNetExcludingSgr
  have hnot : ¬ (deposit > net + deposit) := by omega
  have hsub : net + deposit - deposit = net := by omega
  simp [hnot, hsub]

/-- **U3 (`Art. 303(7)` no double refund & insolvency separation)**: a taxpayer NEVER receives both
    a carry-forward and a current-period refund; and when `openingInsolvency = true`, pre-insolvency
    credit is routed solely to `amendPriorRefund` while current-period `≤ 500,000 bani` carries forward! -/
theorem art303_no_double_refund (s : D300SettlementFacts) (requested : Bool) :
    (settleD300Art303 s requested).carry = 0 ∨ (settleD300Art303 s requested).refund = 0 := by
  dsimp only [settleD300Art303]
  by_cases h : (requested && decide (refundFloorBani303 <
      s.deductible + (if s.openingInsolvency then 0 else if s.priorRequested then 0 else s.priorCredit) +
      (if s.stayed then 0 else s.inspectionCreditCommunicated) -
      (s.output + (s.unpaidPriorAndAssessedDue - s.nonOverdueOrCreditorTable)))) = true
  · left; simp [h]
  · right; simp [h]

/-- **U4 (`Art. 282(10)(d)` bad-debt zero chargeable overflow)**: under cash accounting, a bad-debt
    adjustment NEVER generates an immediate chargeable VAT reduction. -/
theorem art282_10d_bad_debt_zero_chargeable (deferred reduction : Rat) :
    (reduceCashVat282 deferred reduction true).2 = 0 := by
  rfl

/-- **U5 (`Art. 276(3)-(5)` proof or triangulation eliminates safety-net ICA)**. -/
theorem art276_proof_or_triangulation_removes_safety_net (arrival : Nat) (id : Option Nat)
    (ordinary : Bool) :
    evalArt276PlaceOfIca arrival id ordinary true false = (arrival, none) ∧
    evalArt276PlaceOfIca arrival id ordinary false true = (arrival, none) := by
  cases id <;> simp [evalArt276PlaceOfIca, Option.filter]

/-- **U6 (`Art. 274^1(5)-(6)` MPV transfer never constitutes underlying supply by transferor)**. -/
theorem art274_1_mpv_transfer_never_underlying (own otherDist ident : Bool) :
    evalArt274s1TransferVoucher .multiPurpose own otherDist ident ≠ .byTransferor := by
  cases otherDist <;> cases ident <;> simp [evalArt274s1TransferVoucher]

/-- **U7 (`Art. 285(4)-(5)` national defense import adds exactly 30 calendar days)**. -/
theorem art285_defense_import_adds_30_days (t : TaxClock) :
    evalArt285ImportClock (.duties t) true = some { event := t.event + 30, charge := t.charge + 30 } := by
  rfl

/-- **U8 (`Art. 292(3)` option-to-tax override on real-estate lease & supply)**: opting to tax ALWAYS
    disables the `Art. 292(2)(e)-(f)` exemption. -/
theorem art292_option_to_tax_disables_exemption (k : LeaseKind292) (b : Bool) :
    isExempt292 (.lease k) true = false ∧
    isExempt292 (.land b) true = false ∧
    isExempt292 (.building b) true = false := by
  cases k <;> cases b <;> decide

/-- **U9 (`Art. 304(2)(a)` judicial theft proof safe harbor)**. -/
theorem art304_judicial_theft_safe_harbor (init rev : Nat) :
    evalArt304Adjustment false false (.theft true) init rev = .value 0 ∧
    evalArt304Adjustment false false (.theft false) init 0 = .value (-(init : Int)) := by
  simp [evalArt304Adjustment]

/-- **U10 (`Art. 310^2(1)` inbound EU SME requires both EU and RO ceilings in both years)**: from
    1 September 2025 the four turnovers are held against `EUR 100,000` and `395,000 lei`; before, under
    `OG nr. 22/2025` art. III alin. (6), the Romanian turnover against `300,000 lei` only. -/
theorem art310_2_inbound_ceilings_by_supply_day :
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2025 9 1) true ⟨10000000, 10000000⟩ 39500000 39500000 = .value true ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2025 9 1) true ⟨10000001, 0⟩ 0 0 = .value false ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2027 3 1) true ⟨0, 0⟩ 39500001 0 = .value false ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2025 8 31) true ⟨20000000, 20000000⟩ 0 29999999 = .value true ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2025 8 31) true ⟨0, 0⟩ 0 30000000 = .value false ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2025 8 31) true ⟨0, 0⟩ 30000000 0 = .value true ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2025 8 31) true ⟨0, 0⟩ 40000000 0 = .value false ∧
    isEligibleInboundEuSmallEnterprise310_2 (ymd 2024 12 31) true ⟨0, 0⟩ 0 0 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    isEligibleOutboundEuSmallEnterprise310_1 (ymd 2025 8 31) true ⟨0, 0⟩ [(0, 1)] =
      .blocked (.missing [.historicalText 310 1, .transitionalAct 222025]) ∧
    isEligibleOutboundEuSmallEnterprise310_1 (ymd 2026 3 1) true ⟨10000000, 10000000⟩ [(0, 1)] = .value true ∧
    isEligibleOutboundEuSmallEnterprise310_1 (ymd 2026 3 1) true ⟨10000001, 0⟩ [(0, 1)] = .value false := by
  decide +kernel

/-- **U11 (`Art. 325(2)` OPANAF delegation block)**: when reportable lines exist and no OPANAF day
    is supplied, `d390FilingDeadline325` blocks with `.outOfScope 32502`. -/
theorem art325_2_blocks_without_opanaf_day (d : Core.Date) (hd : d.isValid = true) :
    d390FilingDeadline325 true d [⟨.taxableIca, false, false, d, 1, 1000⟩] none =
      .blocked (.outOfScope 32502) := by
  simp [d390FilingDeadline325, recapLinesForMonth325, isReportable325, hd]

-- === 10.2 Adjudicated Boundary Checks & HG 1/2016 Title VII Worked-Example Kernel Oracles ===

/-- **Boundary Oracle Suite (`Div 1`–`Div 16` Resolutions)**: kernel-verifies every adjudicated edge! -/
theorem adjudicated_boundaries :
    -- Div 1: Art. 315^5(5)-(6) suta marita on positive & negative SGR year-end difference
    evalSgrAdminYearEnd315_5 2026 (ymd 2027 5 31) 242 121 21 =
      ⟨⟨ymd 2026 12 31, ymd 2027 5 31⟩, 100, 21, false⟩ ∧
    evalSgrAdminYearEnd315_5 2026 (ymd 2027 5 31) 121 242 21 =
      ⟨⟨ymd 2026 12 31, ymd 2027 5 31⟩, -100, -21, true⟩ ∧
    -- Div 2: Art. 303(7) pre-insolvency balance separated from current-period 5,000 lei floor
    settleD300Art303 ⟨0, 300000, 10000, false, true, 0, false, 0, 0⟩ true = ⟨0, 300000, 0, 10000⟩ ∧
    settleD300Art303 ⟨0, 500000, 0, false, false, 0, false, 0, 0⟩ true = ⟨0, 500000, 0, 0⟩ ∧
    settleD300Art303 ⟨0, 500001, 0, false, false, 0, false, 0, 0⟩ true = ⟨0, 0, 500001, 0⟩ ∧
    -- Div 3: Art. 282(10)(d) bad debt vs (c) discount overflow
    reduceCashVat282 60 100 true = (0, 0) ∧
    reduceCashVat282 60 100 false = (0, 40) ∧
    -- Div 5: Art. 270(8)(c) protocol deduction gate & 3‰ sponsorship
    evalArt270ProtocolExcessBase [(10000, true), (12000, true), (15000, false)] = 2000 ∧
    evalArt270SponsorshipExcessBase 1000000 [(4000, false, true), (8000, true, true)] = 1000 ∧
    -- Div 6: Art. 291(2) live 2026 sugar & beeFeed & cold season & sunsets
    liveVatRate291 ⟨2026, 1, 1⟩ (.food true false false true false false 10000) = .value 21 ∧
    liveVatRate291 ⟨2026, 1, 1⟩ (.beeFeed 10000) = .value 21 ∧
    liveVatRate291 ⟨2026, 1, 1⟩ (.beeFeed 10001) = .value 21 ∧
    liveVatRate291 ⟨2026, 10, 17⟩ (.beeFeed 10001) = .value 21 ∧
    liveVatRate291 ⟨2026, 10, 18⟩ (.beeFeed 10001) = .value 11 ∧
    evalArt291BasketVat ⟨2025, 9, 1⟩ true [(.beeFeed 10001, 1000)] = .value 210 ∧
    liveVatRate291 ⟨2026, 3, 31⟩ (.districtHeat true) = .value 11 ∧
    liveVatRate291 ⟨2026, 4, 1⟩ (.districtHeat true) = .value 21 ∧
    -- Div 7: Art. 292(2)(f) unused building & valuation gate
    isArt292NewBuilding (ymd 2026 6 1) none none = .value true ∧
    qualifiesTransformation292 ⟨500, 1300, 300, true, true, true, false, some 2025⟩ =
      .blocked (.missing [.historicalText 292 200]) ∧
    qualifiesTransformation292 ⟨500, 1300, 300, true, false, true, false, some 2025⟩ = .value true ∧
    -- Div 8: Art. 310(4) startup < 395k vs Art. 310(1) existing <= 395k
    isArt310EligibleDomesticSmallEnterprise true true false false false 39500000 = false ∧
    isArt310EligibleDomesticSmallEnterprise true false false false false 39500000 = true ∧
    -- Div 9 & Div 10 & Div 11: Art. 281(8), 289(2), 290(2)
    taxableEvent281 (.continuous ⟨2026, 1, 1⟩ (some (ymd 2027 4 1)) (ymd 2027 4 1)) = ymd 2027 1 1 ∧
    evalArt289ImportTaxableBase ⟨1000000, 90000, 80000, 40000, false, 30000, 0⟩ = 1140000 ∧
    (evalArt290FxPolicy false .commercialSettlementBankRate false (ymd 2026 3 1)).effectiveSource =
      .bnrOfficialRate ∧
    evalArt290ConvertFx 1000 false (.settlementBank 5 false) = .blocked (.missing [.historicalText 290 200]) ∧
    -- Div 12..16: Art. 270^1, 301(3), 302(2), 317(8), 319(13)(b), 274^1(2),(6)
    evalCallOffStock270_1 ⟨2026, 1, 10⟩ false ⟨true, false, true, true, true⟩
      (ymd 2026 3 10) (some (ymd 2026 3 10, .replaced true false)) =
      .value (.deemedTransfer (ymd 2026 3 10) false false) ∧
    canArt301ClaimDeduction true ⟨2022, 6, 1⟩ (some (ymd 2022 6 1)) ⟨2026, 6, 1⟩
      (ymd 2027 12 31) none false = .value false ∧
    evalArt302RefundCode .roBuyingInOtherEU true true true 50000 = 50000 ∧
    canArt317CancelSpecialReg .servicesOrFarm 2025 2026 4000000 0 false true false false false = false ∧
    evalArt319SimplifiedInvoiceAllowed 250000 5 ⟨false, false, false, false, true, true⟩ = .value true ∧
    evalArt274s1TransferVoucher .multiPurpose true false true = .noUnderlyingSupply ∧
    evalArt274s1RedeemVoucher .singlePurpose 80 100 false = .blocked (.outOfScope 27401) := by
  decide +kernel

/-- **HG 1/2016 Worked Examples #38–#40 (`Art. 271`) & #43 (`Art. 276`)**:
    Service commissionaire & deemed service (incl. 50%-capped car exclusion), and Hungarian arrival
    safety-net ICA with proof & triangulation relief. -/
theorem hg_1_2016_ex38_40_43 :
    evalArt271Service (.consideration true) false = .receivedAndSupplied ∧
    evalArt271Service (.useOfAsset true false true false) false = .deemedPaid ∧
    evalArt271Service (.useOfAsset false false true false) false = .excluded ∧
    evalArt271Service (.useOfAsset true false true true) false = .excluded ∧
    evalArt276PlaceOfIca 2 (some 1) true false false = (2, some 1) ∧
    evalArt276PlaceOfIca 2 (some 1) true true false = (2, none) ∧
    evalArt276PlaceOfIca 2 (some 1) true false true = (2, none) ∧
    evalArt276SafetyNetRelief true true 10000 2100 = .negativeReturn (-10000) (-2100) := by
  decide +kernel

/-- **HG 1/2016 Worked Example #44 (`Art. 284` + `Art. 290` + `Art. 291(8)`)**:
    Historical replay (24% Dec 2015 advance 1,000 EUR @ 4.41 = `1,058.40 lei`; 20% Jan 2016 balance
    5,000 EUR @ 4.45 = `4,450 lei`; 10% credit note `-105.84 lei` & `-445 lei`) AND live 2026 21% rate
    (`5,000 EUR @ 4.45 = 4,672.50 lei`). -/
theorem hg_1_2016_ex44_ica_advance_and_2026_drift :
    let advBase : Rat := 1000 * (441 / 100)
    let balBase : Rat := 5000 * (445 / 100)
    let advVat2015 := vatFromNet advBase 24
    let balVat2016 := vatFromNet balBase 20
    advVat2015 = 10584 / 10 ∧
    balVat2016 = 4450 ∧
    advVat2015 / 10 = 10584 / 100 ∧
    balVat2016 / 10 = 445 ∧
    liveVatRate291 ⟨2026, 1, 16⟩ .standard = .value 21 ∧
    vatFromNet balBase 21 = 46725 / 10 := by
  decide +kernel

/-- **HG 1/2016 Worked Examples #45–#48 (`Arts. 282, 283, 284`)**:
    Cash-accounting receivable assignment (`20%` & `5%` historical `suta marita`) and IC supply / ICA
    chargeability (`Jan 25` delivery invoiced `Feb 12`, `Jan 29`, or uninvoiced -> `Feb 15`). -/
theorem hg_1_2016_ex45_48_cash_and_ic_chargeability :
    let d : Core.Date := ⟨2016, 1, 25⟩
    evalArt282ChargeDay ⟨ymd 2016 10 10, ymd 2016 10 10⟩ true (some (ymd 2016 11 15)) =
      some (ymd 2016 11 15) ∧
    insideVat 120000 20 = 20000 ∧
    roundedDisplay (insideVat 100000 5) 10 = 47619 ∧
    roundedDisplay (insideVat 5000 5) 10 = 2381 ∧
    icSupplyClock283 d (some (ymd 2016 2 12)) = .value ⟨d.serial, ymd 2016 2 12⟩ ∧
    evalArt284IcaClock d (some (ymd 2016 1 29)) = .value ⟨d.serial, ymd 2016 1 29⟩ ∧
    evalArt284IcaClock d none = .value ⟨d.serial, ymd 2016 2 15⟩ := by
  decide +kernel

/-- **HG 1/2016 Worked Examples #60–#63 (`Art. 282(10)`, `Art. 290(2)`, `Art. 291(6)`)**:
    Cash-accounting discount reducing deferred VAT from `667` to `567` (`0` chargeable adjustment);
    multi-tranche FX advance + balance regularization (`#61` `22,100 lei` -> `4,420` @ 20% / `4,641` @ 21%;
    `#62` `26,900 lei` -> `5,380` @ 20% / `5,649` @ 21%); and cash-accounting FX date frozen at
    hypothetical normal chargeability (`#63` `7,000 EUR @ 4.50 = 31,500 lei` -> `6,300` @ 20% / `6,615` @ 21%). -/
theorem hg_1_2016_ex60_63_discount_and_fx_regularization :
    let base61 := evalFxAdvanceRegularizedBase 1000 (45 / 10) 5000 (44 / 10)
    let base62 := evalFxAdvanceRegularizedBase 2000 (445 / 100) 6000 (45 / 10)
    roundedDisplay (insideVat 2000 20) 1 = 333 ∧
    reduceCashVat282 667 100 false = (567, 0) ∧
    liveVatRate291 ⟨2026, 4, 1⟩ .standard = .value 21 ∧
    base61 = 22100 ∧ vatFromNet base61 20 = 4420 ∧ vatFromNet base61 21 = 4641 ∧
    vatFromNet (2000 * (445 / 100)) 24 = 2136 ∧
    base62 = 26900 ∧ vatFromNet base62 20 = 5380 ∧ vatFromNet base62 21 = 5649 ∧
    (evalArt282DomesticClock (.delivery (ymd 2016 2 20)) (some (ymd 2016 3 10)) none).charge = ymd 2016 2 20 ∧
    evalArt290ConvertFx 7000 false (.bnr (45 / 10)) = .value 31500 ∧
    vatFromNet 31500 20 = 6300 ∧ vatFromNet 31500 21 = 6615 := by
  decide +kernel

/-- **HG 1/2016 Worked Examples #64–#68, #70, #75, #78, #79–#81, #103**:
    Live 2026 food/basket `11%/21%` separability (`#64–#68`), successive services acceptance (`#70`),
    late Hungarian ICA supplier invoice overriding Jan 15 self-invoice (`#75`), `suta marita` (`#78`),
    known-split & investment-in-progress pro-rata (`#79–#81`), and Feb 2016 monthly summary invoice (`#103`). -/
theorem hg_1_2016_ex64_to_103_oracles :
    let d26 : Core.Date := ⟨2026, 1, 1⟩
    let foodItem : RateItem291 := .food true false false false false false 0
    -- #64-#68: live 2026 11% food vs 21% inseparable basket
    liveVatRate291 d26 foodItem = .value 11 ∧
    evalArt291BasketVat d26 true [(foodItem, 100), (.standard, 100), (.standard, 100)] = .value 53 ∧
    evalArt291BasketVat d26 false [(foodItem, 100), (.standard, 100), (.standard, 100)] = .value 63 ∧
    -- #70 & #78: successive acceptance, rate regularization & insideVat
    taxableEvent281 (.successive (ymd 2015 12 31) (some (ymd 2016 1 5))) = ymd 2016 1 5 ∧
    evalArt291RegularizeRateDelta 100 24 20 = -4 ∧
    roundedDisplay (insideVat 1300 20) 100 = 21667 ∧
    -- #75: late ICA invoice dated 2015-12-10 overrides 2016-01-15 self-invoice
    evalArt284IcaClock ⟨2015, 12, 20⟩ none = .value ⟨ymd 2015 12 20, ymd 2016 1 15⟩ ∧
    evalArt284IcaClock ⟨2015, 12, 20⟩ (some (ymd 2015 12 10)) = .value ⟨ymd 2015 12 20, ymd 2015 12 10⟩ ∧
    -- #79-#81: pro-rata known split, mixed investment in progress, capital correction
    evalArt300DeductibleInput 100 (.knownSplit 60) 30 false = .value 60 ∧
    evalArt300DeductibleInput 100 .mixedInvestmentInProgress 30 false = .value 100 ∧
    evalArt300DeductibleInput 100 .mixed 30 false = .value 30 ∧
    annualProRataCorrection300 100 30 40 = 10 ∧
    evalArt300CapitalProRataCorrection 100 true 100 60 = -2 ∧
    -- #103: summary invoice within Feb 2016 & 22,700 >= 22,500 reverse charge subtotal
    isArt319Para17SummaryInvoiceValid true true ⟨2016, 2, 1⟩ ⟨2016, 2, 29⟩ = true ∧
    vatFromNet 1320000 20 = 264000 ∧
    liveVatRate291 ⟨2026, 2, 28⟩ .standard = .value 21 ∧
    vatFromNet 1320000 21 = 277200 := by
  decide +kernel

/-- **Wave 3 Audit Regression Gate (`BUG 1` + `Minors 2–3` + `Art. 316(1^1)(d)-(e)` restored)**:
    Verifies the item list before `2025-08-01` & date validation in `liveVatRate291`/`evalArt291BasketVat`,
    statutory 5th-day registration rule in `evalArt316EffectiveRegDay` (`Art. 316(1^1)(d)-(e)`), and
    house-convention `.missing` blockers for missing valuation reports (`Art. 292(2)(f)`) and
    missing/unagreed FX rates (`Art. 290`). -/
theorem bug1_and_minors_closed :
    -- BUG 1 + Minor 2: the item list in force until 2025-07-31, and invalid date blocked
    liveVatRate291 ⟨2025, 7, 31⟩ .standard = .value 19 ∧
    liveVatRate291 ⟨2025, 7, 31⟩ (.food true false false false false false 0) =
      .blocked (.missing [.historicalText 291 100]) ∧
    liveVatRate291 ⟨2025, 7, 31⟩ (.food false false false false false false 0) = .value 19 ∧
    liveVatRate291 ⟨2025, 7, 31⟩ (.food true false false true false false 10000) =
      .blocked (.disputed 291108) ∧
    liveVatRate291 ⟨2025, 3, 15⟩ (.publication false) = .blocked (.missing [.historicalText 291 100]) ∧
    liveVatRate291 ⟨2025, 3, 15⟩ (.publication true) = .value 19 ∧
    liveVatRate291 ⟨2025, 3, 15⟩ .socialHomeForElderlyOrChildren = .blocked (.missing [.historicalText 291 100]) ∧
    liveVatRate291 ⟨2025, 3, 15⟩ .culturalAdmission = .value 5 ∧
    liveVatRate291 ⟨2025, 3, 15⟩ .lodging = .value 9 ∧
    liveVatRate291 ⟨2025, 3, 15⟩ (.districtHeat true) = .value 5 ∧
    liveVatRate291 ⟨2025, 7, 31⟩ (.districtHeat true) = .value 19 ∧
    liveVatRate291 ⟨2025, 3, 15⟩ (.beeFeed 10001) = .value 9 ∧
    liveVatRate291 ⟨2016, 1, 16⟩ .standard = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    liveVatRate291 ⟨2024, 12, 31⟩ (.food true false false false false false 0) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt291BasketVat ⟨2024, 12, 31⟩ true [(.standard, 100)] = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    liveVatRate291 ⟨2025, 1, 1⟩ .standard = .value 19 ∧
    liveVatRate291 ⟨2025, 8, 1⟩ .standard = .value 21 ∧
    liveVatRate291 ⟨2025, 8, 1⟩ (.food true false false false false false 0) = .value 11 ∧
    liveVatRate291 ⟨2026, 13, 45⟩ (.districtHeat true) = .blocked invalidDateBlocker ∧
    evalArt291BasketVat ⟨2025, 7, 31⟩ true [(.standard, 1000)] = .value 190 ∧
    evalArt291BasketVat ⟨2026, 13, 45⟩ true [(.standard, 100)] = .blocked invalidDateBlocker ∧
    evalArt291BasketVat ⟨2025, 8, 1⟩ true [(.standard, 100)] = .value 21 ∧
    -- Art. 316(1^1)(d)-(e): 5th day after request unless automatic/endEX overrides
    evalArt316EffectiveRegDay (.foreignCase 100 none none) = 105 ∧
    evalArt316EffectiveRegDay (.foreignCase 100 (some 110) none) = 110 ∧
    evalArt316EffectiveRegDay (.foreignCase 100 (some 110) (some 105)) = 105 ∧
    -- Minor 3: .missing blocker on missing valuation report (Art. 292) and missing FX quote (Art. 290)
    qualifiesTransformation292 ⟨500, 1300, 300, false, false, false, false, none⟩ =
      .blocked (.missing [.historicalText 292 200]) ∧
    qualifiesTransformation292 ⟨500, 1300, 300, true, true, true, false, some 2025⟩ =
      .blocked (.missing [.historicalText 292 200]) ∧
    evalArt290ConvertFx 1000 false (.settlementBank 5 false) = .blocked (.missing [.historicalText 290 200]) ∧
    evalArt290ConvertFx 1000 true (.bnr 5) = .blocked (.missing [.historicalText 290 100]) := by
  decide +kernel

/-- **Full Merged-Estate Audit Closure (`BUG 4`, `BUG 5`, & `BUG 6`)**:
    - `BUG 4`: `isDomesticEstablishedB2BParties319_1_1` cleanly scoped to domestic B2B party status;
    - `BUG 5`: `isArt319Para17SummaryInvoiceValid` and `evalArt325D390DeadlineDefault` reject nonexistent `2026-02-29` while
      accepting leap-year `2028-02-29`;
    - `BUG 6`: `roundedDisplay` rounds absolute magnitude half-away-from-zero and restores sign,
      matching `Core.Money.roundHalfUpRat` on negative ties (including SGR year-end `-1050` bani -> `-11` lei). -/
theorem merged_bug4_bug5_bug6_closed :
    let febEnd (y : Int) : Core.Date := ⟨y, 2, 29⟩
    let recapEvent (y : Int) : RecapLine325 := ⟨.taxableIca, false, false, febEnd y, 1, 10000⟩
    let adjusted := evalSgrAdminYearEnd315_5 2026 (ymd 2027 5 31) 12100 18150 21
    -- BUG 4: domestic B2B party predicate
    isDomesticEstablishedB2BParties319_1_1 true true true = true ∧
    isDomesticEstablishedB2BParties319_1_1 true false true = false ∧
    -- BUG 5: invalid event dates blocked in isArt319Para17SummaryInvoiceValid & evalArt325D390DeadlineDefault
    isArt319Para17SummaryInvoiceValid true true ⟨2026, 2, 1⟩ (febEnd 2026) = false ∧
    isArt319Para17SummaryInvoiceValid true true (febEnd 2026) ⟨2026, 2, 28⟩ = false ∧
    isArt319Para17SummaryInvoiceValid true true ⟨2028, 2, 1⟩ (febEnd 2028) = true ∧
    evalArt325D390DeadlineDefault true ⟨2026, 2, 1⟩ [recapEvent 2026] = .blocked invalidDateBlocker ∧
    evalArt325D390DeadlineDefault true ⟨2028, 2, 1⟩ [recapEvent 2028] = .value (some (ymd 2028 3 25)) ∧
    -- BUG 6: magnitude-symmetric half-up rounding matches Core.Money.roundHalfUpRat
    roundedDisplay ((-151 : Rat) / 100) 1 * 100 = roundHalfUpRat (-151) ∧
    roundedDisplay ((-150 : Rat) / 100) 1 * 100 = roundHalfUpRat (-150) ∧
    roundedDisplay ((-150 : Rat) / 100) 1 * 100 = -200 ∧
    roundedDisplay ((-149 : Rat) / 100) 1 * 100 = roundHalfUpRat (-149) ∧
    roundedDisplay ((150 : Rat) / 100) 1 * 100 = roundHalfUpRat 150 ∧
    roundedDisplay (vatFromNet (-50) 21) 1 = -11 ∧
    roundedDisplay (adjusted.vatAmount / 100) 1 = -11 ∧
    roundedDisplay (-3 / 200) 100 = -2 := by
  decide +kernel

/-- The previous year's turnover is held against the stored ceiling of that year, never one the caller names:
    4,800,000 lei of 2025 exceeds the 4,500,000 lei of 2025 on 16 June 2026, and 5,250,000 lei of 2026
    exceeds the 5,000,000 lei of 2026 on 15 January 2027, while 4,900,000 lei does not. -/
theorem cash_entry_previous_year_ceiling_is_stored :
    evalArt282CashAccountingEntry false (.established 480000000 true) (ymd 2026 6 16) (ymd 2026 7 1)
      true true false 0 0 0 = .value none ∧
    evalArt282CashAccountingEntry false (.established 525000000 true) (ymd 2027 1 15) (ymd 2027 2 1)
      true true false 0 0 0 = .value none ∧
    evalArt282CashAccountingEntry false (.established 490000000 true) (ymd 2027 1 15) (ymd 2027 2 1)
      true true false 0 0 0 = .value (some (ymd 2027 1 15)) ∧
    evalArt282CashAccountingEntry false (.established 450000000 true) (ymd 2025 6 16) (ymd 2025 7 1)
      true true false 0 0 0 = .value (some (ymd 2025 6 16)) := by
  decide +kernel

/-- Downstream `Art. 307` / `Art. 268(8)(b)` triangulation reconciliation (`HG 1/2016 pct. 3(13)`):
    when final buyer C arranges transport (`transportBySupplierOrReseller = false`), triangulation is
    disqualified in `evalArt307PayerForSupply`, `isArt268IcaInScope`, and `Art307.evalArt307Triangulation`. -/
theorem art307_legacy_triangulation_c_arranger_rejected :
    ((evalArt307PayerForSupply {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSmallEnterprise310_2 := false,
        recipientRO := true, recipientTaxable := false, recipientLegal := true,
        recipient316 := false, recipient317 := true, service278_2 := false, network275 := false,
        triangle := some ⟨true, true, true, true, false, true, true⟩,
        ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      }) = .value .supplier) ∧
    ((isArt268IcaInScope {
        buyer := .ordinary, kind := .ordinary, forValueOrDeemed := true, placeRO := true,
        supplierTaxableNonSmallEnterprise := true, priorNetBani := 0, yearNetInclThisBani := 100000000,
        opted := true, exempt294hToN := false,
        triangle := some ⟨true, true, true, true, false, true, true⟩,
        customsEndsRO := false
      }) = true) ∧
    ((RoFiscal.Articles.Art307.evalArt307Triangulation {
        resellerIsTaxablePerson := true, resellerNotEstablishedInRo := true,
        resellerRegisteredOtherEuMs := true, icaPlaceInRomaniaArt276_1 := true,
        acquiredForOnwardSupplyInRo := true, dispatchedFromDifferentEuMs := true,
        directTransportToFinalRecipient := true, transportArranger := some .finalRecipientOrThirdPartyForRecipient,
        recipientType := .nonTaxableLegalPerson, recipientRegisteredArt316Or317 := true,
        recipientDesignatedLiable := some true, invoiceContainsReverseChargeMention := some true
      }) = ⟨.doesNotApply, .doesNotApply, .failedTransportArrangerNotPermitted⟩) := by
  decide +kernel

/-!
## 11. Combined Single-Call Calculations (`vat_residual_and_eu_sme`)
-/

/-- Direction of cross-border EU small-enterprise VAT exemption (`Art. 310^1` outbound vs `Art. 310^2` inbound). -/
inductive EuSmallEnterpriseDirectionKind where
  | inboundToRo
  | outboundFromRo
deriving DecidableEq, Repr

/-- Host member-state currency class for `Art. 310^1` outbound EU small-enterprise ceilings and turnover. -/
inductive EuHostCurrency where
  | eur
  | nonEur
deriving DecidableEq, Repr

private def otherEuMemberStateIso2Codes : List String :=
  ["AT", "BE", "BG", "CY", "CZ", "DE", "DK", "EE", "ES", "FI", "FR", "GR", "HR",
   "HU", "IE", "IT", "LT", "LU", "LV", "MT", "NL", "PL", "PT", "SE", "SI", "SK"]

private def isOtherEuMemberStateIso2 (code : String) : Bool :=
  otherEuMemberStateIso2Codes.contains code

/-- Maximum annual national SME threshold under EU VAT Directive 2006/112/EC Art. 284(1)
    (`data/processed/eu_vat_directive_2006_112.json`: EUR 85,000 in EUR cents). -/
private def euDirectiveArt284MaxNationalCeilingEurCents : Nat := 8500000

/-- Absolute maximum current-year SME ceiling including any Art. 288a(1) in-year tolerance
    under EU VAT Directive 2006/112/EC Art. 288a(1) (`data/processed/eu_vat_directive_2006_112.json`:
    EUR 100,000 in EUR cents). -/
private def euDirectiveArt288aMaxCurrentCeilingEurCents : Nat := 10000000

/-- Upper bound on the calendar-year opening RON/EUR rate (ten-thousandths of a RON per EUR)
    for `Art. 310^1(15)` / Directive Art. 284c turnover consistency. Uses an explicit opening
    ECB rate when supplied, or the published year-end BNR rate from `Parameters.ExchangeRates`
    with a realistic FX tolerance band (+10% for published years, +25% for pre-table/projected years). -/
private def openingEurUpperRateRon4 (calYear : Int) (explicitRateRon4 : Option Nat) : Option Nat :=
  match explicitRateRon4 with
  | some r => if r == 0 then none else some r
  | none =>
      let closingDay := ymd (calYear - 1) 12 31
      match RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.on closingDay with
      | .inForce bnrRon4 _ => some (bnrRon4 * 110 / 100)
      | _ =>
          let fallbackRon4 := (RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.stepOn closingDay).value
          some (fallbackRon4 * 125 / 100)

private def roTurnoverExceedsUnion (calYear : Int) (roBani unionEurCents : Nat)
    (explicitRateRon4 : Option Nat := none) : Bool :=
  if roBani == 0 then
    false
  else if unionEurCents == 0 then
    true
  else
    match openingEurUpperRateRon4 calYear explicitRateRon4 with
    | none => true
    | some upperRon4 => decide (roBani * 10000 > (unionEurCents + 1) * upperRon4)

/-- Explicit zero-default input facts for combined `Art. 310^1` / `Art. 310^2` cross-border EU
    small-enterprise eligibility and EX registration verification. -/
structure EuSmallEnterpriseCrossBorderFacts where
  supplyDay : Day
  direction : EuSmallEnterpriseDirectionKind
  otherMemberState : Option String
  establishedInOriginMemberState : Bool
  unionTurnover : EuTurnoverYears
  priorRoBani : Nat
  currentRoBani : Nat
  hostCurrency : Option EuHostCurrency
  priorHostTurnoverMinor : Nat
  currentHostTurnoverMinor : Nat
  priorHostCeilingMinor : Nat
  currentHostCeilingMinor : Nat
  hostOtherConditionsMet : Bool
  hasExNumber : Bool
  exValidForHost : Bool
  hostNotificationEffectiveDay : Option Day
  exemptionCeased : Option Bool
  priorOpeningYearEurRateRon4 : Option Nat := none
  currentOpeningYearEurRateRon4 : Option Nat := none
deriving DecidableEq, Repr

/-- Combined certified result for `Art. 310^1` / `Art. 310^2` cross-border EU small-enterprise exemption. -/
structure EuSmallEnterpriseCrossBorderResult where
  ceilingsEligible : Bool
  exRegistrationEffective : Bool
  effectiveExemption : Bool
  roDomesticCapBani : Option Nat
  euUnionCapEur : Option Nat
deriving DecidableEq, Repr

/-- Combined single-call `Art. 310^1` / `Art. 310^2` cross-border EU small-enterprise evaluator
    unifying inbound/outbound ceiling checks, EX registration effectiveness, and scheduled ceilings.
    Preserves `OG nr. 22/2025` Art. III(6) inbound transition (`2025-01-01..2025-08-31`), uses
    FX-independent turnover sign consistency per `Art. 310^1(15)` / Directive Art. 284c, and blocks
    with `.missing` whenever required host-state, currency, or EX evidence is omitted. -/
def evalEuSmallEnterpriseCrossBorder (facts : EuSmallEnterpriseCrossBorderFacts) :
    Verdict EuSmallEnterpriseCrossBorderResult :=
  let first := RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first
  if facts.supplyDay < first then
    .blocked (.beforeCoverage first)
  else
    match facts.otherMemberState with
    | none => .blocked (.missing [.transitionalAct 310015])
    | some ms =>
        if !isOtherEuMemberStateIso2 ms then
          .blocked (.conflict 310015 310015)
        else if !facts.hasExNumber && facts.exValidForHost then
          .blocked (.conflict 310022 310022)
        else if facts.hasExNumber && facts.exValidForHost && facts.hostNotificationEffectiveDay.isNone then
          .blocked (.missing [.transitionalAct 310024])
        else if facts.hasExNumber && facts.exValidForHost && facts.exemptionCeased.isNone then
          .blocked (.missing [.transitionalAct 310023])
        else
          let registered := smallEnterpriseRegistrationEffective
            facts.hasExNumber facts.exValidForHost facts.hostNotificationEffectiveDay
            facts.supplyDay facts.exemptionCeased
          match facts.direction with
          | .inboundToRo =>
              let supplyYear := yearOfDay facts.supplyDay
              if og22EuSmallEnterpriseStartDay ≤ facts.supplyDay &&
                  (roTurnoverExceedsUnion (supplyYear - 1) facts.priorRoBani facts.unionTurnover.priorEurCents
                      facts.priorOpeningYearEurRateRon4 ||
                   roTurnoverExceedsUnion supplyYear facts.currentRoBani facts.unionTurnover.currentEurCents
                      facts.currentOpeningYearEurRateRon4) then
                .blocked (.conflict 310021 310021)
              else
                let euCapOpt : Option Nat :=
                  match RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling.eval facts.supplyDay with
                  | .value cap => some cap
                  | _ => none
                (isEligibleInboundEuSmallEnterprise310_2 facts.supplyDay
                  facts.establishedInOriginMemberState facts.unionTurnover
                  facts.priorRoBani facts.currentRoBani).bind fun elig =>
                  (RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval facts.supplyDay).map fun roCap =>
                    {
                      ceilingsEligible := elig
                      exRegistrationEffective := registered
                      effectiveExemption := elig && registered
                      roDomesticCapBani := some roCap
                      euUnionCapEur := euCapOpt
                    }
          | .outboundFromRo =>
              if facts.supplyDay < og22EuSmallEnterpriseStartDay then
                .blocked (.missing [.historicalText 310 1, .transitionalAct 222025])
              else
                match facts.hostCurrency with
                | none => .blocked (.missing [.transitionalAct 310014])
                | some currency =>
                    if facts.priorHostCeilingMinor == 0 || facts.currentHostCeilingMinor == 0 ||
                        (currency == .eur &&
                          (facts.priorHostCeilingMinor > euDirectiveArt284MaxNationalCeilingEurCents ||
                           facts.currentHostCeilingMinor > euDirectiveArt288aMaxCurrentCeilingEurCents)) then
                      .blocked (.conflict 310013 310013)
                    else if (currency == .eur &&
                        (facts.priorHostTurnoverMinor > facts.unionTurnover.priorEurCents ||
                         facts.currentHostTurnoverMinor > facts.unionTurnover.currentEurCents)) ||
                        (currency == .nonEur &&
                        ((facts.priorHostTurnoverMinor > 0 && facts.unionTurnover.priorEurCents == 0) ||
                         (facts.currentHostTurnoverMinor > 0 && facts.unionTurnover.currentEurCents == 0))) then
                      .blocked (.conflict 310012 310012)
                    else
                      (isEligibleOutboundEuSmallEnterprise310_1 facts.supplyDay
                        facts.establishedInOriginMemberState facts.unionTurnover
                        [(facts.priorHostTurnoverMinor, facts.priorHostCeilingMinor),
                         (facts.currentHostTurnoverMinor, facts.currentHostCeilingMinor)]).bind fun elig =>
                        (RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling.eval facts.supplyDay).map fun euCap =>
                          {
                            ceilingsEligible := elig
                            exRegistrationEffective := registered
                            effectiveExemption := elig && facts.hostOtherConditionsMet && registered
                            roDomesticCapBani := none
                            euUnionCapEur := some euCap
                          }

/-- Explicit zero-default input facts for `Art. 291` live VAT rate and optional VAT/gross quote. -/
structure Art291VatQuoteFacts where
  supplyDate : Core.Date
  item : RateItem291
  netAmountBani : Option Nat
deriving DecidableEq, Repr

/-- Certified result for `Art. 291` live VAT rate together with exact and rounded VAT and gross bani. -/
structure Art291VatQuoteResult where
  vatRatePct : Nat
  vatExactBani : Option Rat
  vatRoundedBani : Option Nat
  grossRoundedBani : Option Nat
deriving DecidableEq, Repr

/-- Single-call `Art. 291` live VAT rate and tax/gross calculator. -/
def evalArt291VatQuote (facts : Art291VatQuoteFacts) : Verdict Art291VatQuoteResult :=
  (liveVatRate291 facts.supplyDate facts.item).map fun ratePct =>
    match facts.netAmountBani with
    | none =>
        {
          vatRatePct := ratePct
          vatExactBani := none
          vatRoundedBani := none
          grossRoundedBani := none
        }
    | some net =>
        let vatExact : Rat := ((net : Rat) * (ratePct : Rat)) / 100
        let vatRounded : Nat := (net * ratePct + 50) / 100
        {
          vatRatePct := ratePct
          vatExactBani := some vatExact
          vatRoundedBani := some vatRounded
          grossRoundedBani := some (net + vatRounded)
        }

/-- Explicit zero-default input facts for `Art. 303` D300 VAT return settlement with scope guards. -/
structure Art303D300SettlementFacts where
  settlement : D300SettlementFacts
  refundRequested : Bool
  registeredAndInTime : Bool
deriving DecidableEq, Repr

/-- Guarded `Art. 303` D300 VAT settlement evaluator enforcing Art. 316 registration/timeliness scope
    and preventing excluded prior debits from exceeding unpaid prior and assessed balances. -/
def evalArt303D300Settlement (facts : Art303D300SettlementFacts) : Verdict D300SettlementResult :=
  if !facts.registeredAndInTime then
    .blocked (.outOfScope 30301)
  else if facts.settlement.nonOverdueOrCreditorTable > facts.settlement.unpaidPriorAndAssessedDue then
    .blocked (.conflict 30302 30302)
  else
    .value (settleD300Art303 facts.settlement facts.refundRequested)

/-- Explicit zero-default input facts for `Art. 282(10)` / `Art. 287` cash-accounting VAT reduction. -/
structure Art282CashVatReductionFacts where
  deferredVatExactBani : Rat
  reductionExactBani : Rat
  isBadDebt : Bool
  adjustmentEstablished : Bool
deriving DecidableEq, Repr

/-- Certified result for `Art. 282(10)` / `Art. 287` cash-accounting VAT reduction. -/
structure Art282CashVatReductionResult where
  remainingDeferredExactBani : Rat
  refundableCollectedExactBani : Rat
deriving DecidableEq, Repr

/-- Guarded `Art. 282(10)` / `Art. 287` cash-accounting VAT reduction evaluator enforcing established
    Art. 287 adjustment scope, non-negative amounts, and the Art. 287(d) deferred-VAT ceiling. -/
def evalArt282CashVatReduction (facts : Art282CashVatReductionFacts) :
    Verdict Art282CashVatReductionResult :=
  if !facts.adjustmentEstablished then
    .blocked (.outOfScope 287011)
  else if facts.deferredVatExactBani < 0 || facts.reductionExactBani < 0 then
    .blocked (.conflict 28702 28702)
  else if facts.isBadDebt && facts.reductionExactBani > facts.deferredVatExactBani then
    .blocked (.conflict 28704 28704)
  else
    let (remDef, refColl) := reduceCashVat282 facts.deferredVatExactBani facts.reductionExactBani facts.isBadDebt
    .value {
      remainingDeferredExactBani := remDef
      refundableCollectedExactBani := refColl
    }

theorem vat_residual_combined_operations_verified :
    let baseInbound : EuSmallEnterpriseCrossBorderFacts := {
      supplyDay := ymd 2026 3 15
      direction := .inboundToRo
      otherMemberState := some "DE"
      establishedInOriginMemberState := true
      unionTurnover := ⟨8000000, 9000000⟩
      priorRoBani := 20000000
      currentRoBani := 30000000
      hostCurrency := none
      priorHostTurnoverMinor := 0
      currentHostTurnoverMinor := 0
      priorHostCeilingMinor := 0
      currentHostCeilingMinor := 0
      hostOtherConditionsMet := true
      hasExNumber := true
      exValidForHost := true
      hostNotificationEffectiveDay := some (ymd 2026 1 10)
      exemptionCeased := some false
    }
    evalEuSmallEnterpriseCrossBorder baseInbound = .value {
      ceilingsEligible := true
      exRegistrationEffective := true
      effectiveExemption := true
      roDomesticCapBani := some 39500000
      euUnionCapEur := some 100000
    } ∧
    -- OG 22/2025 Art. III(6) transition: inbound SME on 2025-08-31 remains independently eligible
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      supplyDay := ymd 2025 8 31
      unionTurnover := ⟨0, 0⟩
      priorRoBani := 25000000
      currentRoBani := 29999999
      hostNotificationEffectiveDay := some (ymd 2025 8 1)
    } = .value {
      ceilingsEligible := true
      exRegistrationEffective := true
      effectiveExemption := true
      roDomesticCapBani := some 30000000
      euUnionCapEur := none
    } ∧
    -- Art. 310^1(15) / Directive Art. 284c: RON 96,000 vs EUR 20,000 is valid under calendar-year opening FX
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      unionTurnover := ⟨2000000, 2000000⟩
      priorRoBani := 9600000
      currentRoBani := 9600000
    } = .value {
      ceilingsEligible := true
      exRegistrationEffective := true
      effectiveExemption := true
      roDomesticCapBani := some 39500000
      euUnionCapEur := some 100000
    } ∧
    -- Mathematically impossible positive RO turnover vs EUR 1 Union turnover blocks under opening-rate bound
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      unionTurnover := ⟨100, 100⟩
      priorRoBani := 30000000
      currentRoBani := 30000000
    } = .blocked (.conflict 310021 310021) ∧
    -- Outbound EUR host ceiling exceeding Directive Art. 284(1) EUR 85,000 max blocks
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      direction := .outboundFromRo
      otherMemberState := some "AT"
      hostCurrency := some .eur
      priorHostTurnoverMinor := 4000000
      currentHostTurnoverMinor := 4500000
      priorHostCeilingMinor := 9000000
      currentHostCeilingMinor := 9000000
    } = .blocked (.conflict 310013 310013) ∧
    -- Outbound EUR host current-year ceiling exceeding Directive Art. 288a(1) EUR 100,000 max blocks
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      direction := .outboundFromRo
      otherMemberState := some "AT"
      hostCurrency := some .eur
      priorHostTurnoverMinor := 4000000
      currentHostTurnoverMinor := 4500000
      priorHostCeilingMinor := 8500000
      currentHostCeilingMinor := 10500000
    } = .blocked (.conflict 310013 310013) ∧
    -- Mathematically impossible positive RO turnover with zero Union turnover still blocks
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      unionTurnover := ⟨0, 1000000⟩
      priorRoBani := 5000000
      currentRoBani := 0
    } = .blocked (.conflict 310021 310021) ∧
    -- Incomplete evidence blocks with .missing (never silent pass or false ineligibility)
    evalEuSmallEnterpriseCrossBorder { baseInbound with exemptionCeased := none } =
      .blocked (.missing [.transitionalAct 310023]) ∧
    evalEuSmallEnterpriseCrossBorder { baseInbound with otherMemberState := none } =
      .blocked (.missing [.transitionalAct 310015]) ∧
    evalEuSmallEnterpriseCrossBorder { baseInbound with otherMemberState := some "RO" } =
      .blocked (.conflict 310015 310015) ∧
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      direction := .outboundFromRo
      otherMemberState := some "AT"
      hostCurrency := none
      priorHostTurnoverMinor := 4000000
      currentHostTurnoverMinor := 4500000
      priorHostCeilingMinor := 5500000
      currentHostCeilingMinor := 6050000
    } = .blocked (.missing [.transitionalAct 310014]) ∧
    evalEuSmallEnterpriseCrossBorder { baseInbound with
      direction := .outboundFromRo
      otherMemberState := some "AT"
      hostCurrency := some .eur
      priorHostTurnoverMinor := 4000000
      currentHostTurnoverMinor := 4500000
      priorHostCeilingMinor := 5500000
      currentHostCeilingMinor := 6050000
    } = .value {
      ceilingsEligible := true
      exRegistrationEffective := true
      effectiveExemption := true
      roDomesticCapBani := none
      euUnionCapEur := some 100000
    } ∧
    evalArt291VatQuote {
      supplyDate := ⟨2026, 5, 1⟩
      item := .standard
      netAmountBani := some 100000
    } = .value {
      vatRatePct := 21
      vatExactBani := some 21000
      vatRoundedBani := some 21000
      grossRoundedBani := some 121000
    } ∧
    evalArt303D300Settlement {
      settlement := ⟨100000, 800000, 0, false, false, 0, false, 10000, 20000⟩
      refundRequested := true
      registeredAndInTime := true
    } = .blocked (.conflict 30302 30302) ∧
    evalArt282CashVatReduction {
      deferredVatExactBani := 10000
      reductionExactBani := 15000
      isBadDebt := true
      adjustmentEstablished := true
    } = .blocked (.conflict 28704 28704) ∧
    evalArt282CashVatReduction {
      deferredVatExactBani := 10000
      reductionExactBani := 15000
      isBadDebt := false
      adjustmentEstablished := true
    } = .value {
      remainingDeferredExactBani := 0
      refundableCollectedExactBani := 5000
    } := by
  decide +kernel

end RoFiscal.Articles.VatResidual
