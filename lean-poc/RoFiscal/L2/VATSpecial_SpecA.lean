-- ABOUTME: Blind formalization SpecA for Legea nr. 227/2015 Title VII VAT Special Regimes (Lane F).
-- ABOUTME: Covers Arts. 311, 312, 313, 314-315^4, 269(9), 305, 270(15)-(16), 275, 278^1, 292^1, 293(1), 331(2)(h) with 164 live T08 cites.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.BatchA.Provenance
import RoFiscal.Generated.CF.T08
import RoFiscal.L1.Resolve

namespace RoFiscal.L2.VATSpecial_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchA.Provenance

/-!
## 1. Pinned Statutory Citations (`normalize_v1` SHA-256 digests from `T08.tree`, 2026-12-10 snapshot)

Pins all 143 active statutory nodes of the 10 Core Lane F articles (`Arts. 269, 305, 311, 312, 313,
314, 315, 315^1, 315^2, 315^3`) plus 21 directly cross-referenced Title VII operational nodes
(`Arts. 270(15)-(16), 275(2)-(6), 278^1(1)-(3),(5), 291(1), 292^1, 293(1), 315^4(1)-(2), 331(1)-(3),(5)-(6)`),
totalling 164 verified, unique, unrepealed nodes against `RoFiscal.Generated.CF.T08.tree`.
-/

def vatSpecial_specA_cites : List Cite := [
  -- Art. 269: Persoane impozabile si activitatea economica (incl. Art. 269(9) grup fiscal unic)
  { art := 26900, para := 100, textSha := 0x2a9723440475d740e7b6ebf1540a993c03dffa7a909653fcd824bf5214d83dba }, -- Art. 269(1)
  { art := 26900, para := 200, textSha := 0x76012b9314ff0674529749aa7ac6610d05e2443f45cb7cfac9d7dc5f277f3ba8 }, -- Art. 269(2)
  { art := 26900, para := 300, textSha := 0xd1168d5a818677d9778c42a41107b9f9ffcb6921fbe3350c2e72056d889375ed }, -- Art. 269(3)
  { art := 26900, para := 400, textSha := 0x4b2e7f9bea7366176094301a039af4e2c05a11fd84f3bad9bc75f5a7312d21ea }, -- Art. 269(4)
  { art := 26900, para := 500, textSha := 0xf87cf9bfc79c15fa3521886eeb6f47c9a57dda6d80efe828fbc711a7d61863b6 }, -- Art. 269(5)
  { art := 26900, para := 600, textSha := 0xce9f6af325c7110d59fa07595ed8163e0ee26a6852bc4b994fbb3a7c7379c018 }, -- Art. 269(6)
  { art := 26900, para := 700, textSha := 0x9c58bfc635568fcebb31014263e9b8a53ad8fb1731be4bffcdde0cc9b938255a }, -- Art. 269(7)
  { art := 26900, para := 800, textSha := 0x7da91dbaa48b75082ef07d5ecfe80fe9e820cb12c0889eea4589265e1adf9d6e }, -- Art. 269(8)
  { art := 26900, para := 900, textSha := 0x84aba619a5f2bfcdcce2e6143da8c1b14ac19467e6cb93346d340ef11bec5b44 }, -- Art. 269(9)
  { art := 26900, para := 1000, textSha := 0x2ae7f8f3962d93273ad20532ec1992d0e700e9d5da1091a7440273c98d31d9ab }, -- Art. 269(10)
  { art := 26900, para := 1100, textSha := 0x08bc21b8f17d2bf969ed338681325e69f22624e39d61dc954e1d2f8ffc869115 }, -- Art. 269(11)
  -- Art. 305: Ajustarea taxei deductibile in cazul bunurilor de capital (5/20 ani)
  { art := 30500, para := 100, textSha := 0xcbd03e8ba8e3d05b35a3adc55f4dd8cf013d5dc7bf32f68501b33a505b682fc3 }, -- Art. 305(1)
  { art := 30500, para := 200, textSha := 0x4a29203b9e9a12375a5c377ebc3c72e1fb3dc06813e98c1924705d014caeefdf }, -- Art. 305(2)
  { art := 30500, para := 300, textSha := 0x6703ca9c681b4650e9b6e8bc6507daad9e1a8bfe31ce0259d4b45a7cea7dd2e7 }, -- Art. 305(3)
  { art := 30500, para := 400, textSha := 0xfe3433d610a197f7fae18788077f4889e1c76e39d96ca71de2e8e1c30fcb0327 }, -- Art. 305(4)
  { art := 30500, para := 500, textSha := 0x00bf3491f30257679c2de29f5dc58ac567fbbb2c4759b7786aa55a224a367512 }, -- Art. 305(5)
  { art := 30500, para := 501, textSha := 0x0073e361963afe6e8c3c2b0d6a258a1c5438186722e80bf955aa57f75da6600d }, -- Art. 305(5^1)
  { art := 30500, para := 600, textSha := 0xe1b9f5e75385a449798abd243e1fb94d76ebe3ff32b11dbd54be0da7ac2f57d0 }, -- Art. 305(6)
  { art := 30500, para := 700, textSha := 0xa1041fbe64d97e816b0892bb052b4fc54322e448ded307ae743a2035a62d84dc }, -- Art. 305(7)
  { art := 30500, para := 800, textSha := 0xe8e8bfa8f2117541374bf0e7a15ef72acb6417eca264141d605e1a456d0eed03 }, -- Art. 305(8)
  -- Art. 311: Regimul special pentru agentiile de turism (TOMS)
  { art := 31100, para := 100, textSha := 0x550cad01b7fa66ed446e256f75f7eeec8499ef36458f292683ff7df9e5c02387 }, -- Art. 311(1)
  { art := 31100, para := 200, textSha := 0x4b42e9199c6dde9065f4bda3ae053966a981658adfe04bf8a5151d0f3abe1fba }, -- Art. 311(2)
  { art := 31100, para := 300, textSha := 0xa671e9138c3f4734d54c267bd911c803b068a78b1cd1e3969b69859b271522d9 }, -- Art. 311(3)
  { art := 31100, para := 400, textSha := 0x0c00dfc3a73131f2b2a3cb239c59eaed36bdfbdc05e527703f3f44f8bef20c6d }, -- Art. 311(4)
  { art := 31100, para := 500, textSha := 0x67a9485213fff098948143c341a6460e7d50e096cef0605a15b57100d95130c5 }, -- Art. 311(5)
  { art := 31100, para := 600, textSha := 0x94dffd26e930336baa9257775dde4180ddfa9064808c9bad1d4030cdb3f63181 }, -- Art. 311(6)
  { art := 31100, para := 700, textSha := 0x2cf147235ec8a8fb4dce7d9f18039a312e0674988e5f9ec9b1d18ff601cd7b32 }, -- Art. 311(7)
  { art := 31100, para := 800, textSha := 0x9064f4e01063bffb1dbc4c29b0cdc35ad4c90f532d53674cf241543181ccbe49 }, -- Art. 311(8)
  { art := 31100, para := 900, textSha := 0x75fe916598a7e65ec40e14de001e3f4284aa9907b1b86c8c2bb9d948adaa8e90 }, -- Art. 311(9)
  { art := 31100, para := 1000, textSha := 0x71106ee62f615f2c3c0c12dcfe37f3821c86448ae1a398f5582c9057c04938ec }, -- Art. 311(10)
  { art := 31100, para := 1100, textSha := 0x0ee62ed964d0b8657fd3948bc00d3009db41c27d93577639afe213f2729fbb63 }, -- Art. 311(11)
  { art := 31100, para := 1200, textSha := 0x24fc397732370590ba53c84a3232110170b1d0e7804e08f28477cd798a33a733 }, -- Art. 311(12)
  -- Art. 312: Bunuri second-hand, opere de arta, obiecte de colectie si antichitati
  { art := 31200, para := 100, textSha := 0x7c5ebeacb6ca311b5645b0d2c98ad73273245f94d9b7e4549250b70fc928d3ab }, -- Art. 312(1)
  { art := 31200, para := 200, textSha := 0x7f650c570eefbae7d39e85a3290aeadad52f0f105a8ff151e19a2da13f139fe5 }, -- Art. 312(2)
  { art := 31200, para := 300, textSha := 0x41443e037c87abd0c33355484a9fa2b542f85ba51ca418a3c5f75caf3d243a0c }, -- Art. 312(3)
  { art := 31200, para := 400, textSha := 0x3b332aeeb794f047c8592ccb6210470190878eaeed06cec34154423f6059be5f }, -- Art. 312(4)
  { art := 31200, para := 500, textSha := 0x5eeb624b06c8487fe8b0eca1b61c35cd49007c372ea9a706f17e0875682d0a13 }, -- Art. 312(5)
  { art := 31200, para := 600, textSha := 0x22f390b7918a0dacbb8534610137700c099784ab5bd6bd25dd3119fcf8f05375 }, -- Art. 312(6)
  { art := 31200, para := 700, textSha := 0x6563570ef237baa0c17a648432e9beaaf4fa80da40c779ca067a04e8f05a251a }, -- Art. 312(7)
  { art := 31200, para := 800, textSha := 0xd3a19d58318061c47c9dd1a227addc5d5ea052ace6a00ab1e196c5223a41fbbe }, -- Art. 312(8)
  { art := 31200, para := 900, textSha := 0xe8d317a7540a85d3f3065d314aa8351d3079582bcc7e8c3a6119d17f45adbb63 }, -- Art. 312(9)
  { art := 31200, para := 1000, textSha := 0xaef24008c46361f09ed46bb336354f8ab28bd6a52fae8b821145f94538b9ef9e }, -- Art. 312(10)
  { art := 31200, para := 1100, textSha := 0x563d4cada604486da8a74bc1195992538ee0d84afdb567e287407efd0887ee58 }, -- Art. 312(11)
  { art := 31200, para := 1200, textSha := 0xae606015846979ae127b68bd1df0b926f50df31f1ade2dccd2ee020cffcb55da }, -- Art. 312(12)
  { art := 31200, para := 1300, textSha := 0xe451ee69af25e937c687db9103720579aa4eb34bf4d33b9741b67cc781b00359 }, -- Art. 312(13)
  { art := 31200, para := 1400, textSha := 0xfcea58c70bb66421fd793d4a5470463686343a50fe45b842cb9e907726b1447c }, -- Art. 312(14)
  { art := 31200, para := 1500, textSha := 0x920934dc92252031d26bad5f951bb8e970665e15641a4884b7c7143f0b8def95 }, -- Art. 312(15)
  -- Art. 313: Regimul special pentru aurul de investitii
  { art := 31300, para := 100, textSha := 0x2ade9f89f0587e39aad432f93f1e1562515f6e249870cf9d960ea782afae7a62 }, -- Art. 313(1)
  { art := 31300, para := 200, textSha := 0x35b980b3d21f40877b7b09a9bbd610e246128f50fe5a6a098f60fddbef5f9d93 }, -- Art. 313(2)
  { art := 31300, para := 300, textSha := 0xa0f0d5f0f946a590039e106234b5052ed32ae1a6deaf005e644d313a453dd1eb }, -- Art. 313(3)
  { art := 31300, para := 400, textSha := 0x02a9adb98f9633ed3016206f8dab1f988bb077799e565e6f2d83506bd0fd9b3a }, -- Art. 313(4)
  { art := 31300, para := 500, textSha := 0x7a045df795ea22cdce244e2e9f0c95570a6b1c6725446526f8ede7d0514d811d }, -- Art. 313(5)
  { art := 31300, para := 600, textSha := 0xf304deba8e7be3e111d1797d322715e7763ed5822ca29d684e9bb11d42ed3335 }, -- Art. 313(6)
  { art := 31300, para := 700, textSha := 0x88af6c7da33dde84819de03a326e707547e0b518ef2286d051cacfb8dc9b74e3 }, -- Art. 313(7)
  { art := 31300, para := 800, textSha := 0x2ac5677688521a9e10d355fd0258dc4e5892dd1126c52d39859d28c56808c24c }, -- Art. 313(8)
  { art := 31300, para := 900, textSha := 0xa8e399eb6e34b3acc29cc896251098766d00be8451e709e248f55158522d529a }, -- Art. 313(9)
  { art := 31300, para := 1000, textSha := 0x01efc9e614243cd8099e3a947e7580df7f4fd5c851ed934ff86f945a37d94d5d }, -- Art. 313(10)
  -- Art. 314: Regimul special Non-UE OSS (servicii prestate de persoane nestabilite in UE)
  { art := 31400, para := 100, textSha := 0xda9a837150de8f4d1efc407caa8e4d1d0f27ffdda07350b9310e32bc5e0c302f }, -- Art. 314(1)
  { art := 31400, para := 200, textSha := 0x3cbf67f922da63fa37447faa26872104e6804a56c341ff48f23ae4dcf9099d7d }, -- Art. 314(2)
  { art := 31400, para := 300, textSha := 0xae8d2c6ed3a33898a2d6673d512800ce38eca9ff8bc21d2ff62e4599206323ea }, -- Art. 314(3)
  { art := 31400, para := 400, textSha := 0xd9b3b06961f8191ad765511a7240ff89bfd21549f6e9aef3942aec84ce36f32c }, -- Art. 314(4)
  { art := 31400, para := 500, textSha := 0xf913430abce3a698731eac0d68fc2fa228446cb0b5cea0919c9845412772509e }, -- Art. 314(5)
  { art := 31400, para := 600, textSha := 0x5f942e03737531c3fa7cf78ca37d50ca43a0178bbf68642e8a5c6aa951e71d34 }, -- Art. 314(6)
  { art := 31400, para := 700, textSha := 0xb83d30ea4b75de3f56b131ea03bcb34a856d74f100e55af29c6c05442d6adb8f }, -- Art. 314(7)
  { art := 31400, para := 701, textSha := 0x73e69c7ac0bbf176e6eefe2525efc3d8e553b6049676739b6daf72bd39fe5b89 }, -- Art. 314(7^1)
  { art := 31400, para := 800, textSha := 0xfe6fe03d9755d84d67b54c24cd9cbaa0e9dd4c264f5e2ab0157d47cc9f40d853 }, -- Art. 314(8)
  { art := 31400, para := 900, textSha := 0x0bd27dafe4f39c207ce086fafccf54c283e7070b418a32231e0c3523da22ab10 }, -- Art. 314(9)
  { art := 31400, para := 1000, textSha := 0x54b2556189ededc7e04ba269bd33e736733de9d66848bfd8362b9011ef041e14 }, -- Art. 314(10)
  { art := 31400, para := 1100, textSha := 0xfff10d6fdad4c65866b4654ef1ed3e57b211f21ab4db2aacb91777a113e22392 }, -- Art. 314(11)
  { art := 31400, para := 1200, textSha := 0x7bd5ce5a681ddc0ba6b6d16a16337e9b51af36870cd8423a5f9c21c29dee1864 }, -- Art. 314(12)
  { art := 31400, para := 1300, textSha := 0x1d1e2ab52f6e143241847fc5a1a747018b8157c87f6f90fc588af063b84c03b1 }, -- Art. 314(13)
  { art := 31400, para := 1400, textSha := 0xa47b45180fa9d19912f91a8ab7c2f91f28780f3d9f4e60368f9d69f8ecd68163 }, -- Art. 314(14)
  -- Art. 315: Regimul special UE OSS (vanzari intracomunitare la distanta, interfete electronice, servicii UE)
  { art := 31500, para := 100, textSha := 0xdddf5b63f74c007c0933b9a0f3b5ab0386ba79c15f36168f6ca16feb47cd3954 }, -- Art. 315(1)
  { art := 31500, para := 200, textSha := 0xd99d2c279989ec2b93857035dd3495b3aeab569bacad6611c0fb40e6332f49bf }, -- Art. 315(2)
  { art := 31500, para := 201, textSha := 0xed9fcbf8a15a47b58aba327c22382c5f99cd64e175d96b9ffe1e7bd48ddb69c4 }, -- Art. 315(2^1)
  { art := 31500, para := 300, textSha := 0x4b120a71f6cfbb28172655626b7ff38baee44baf716d5a24a5b42b060fd72977 }, -- Art. 315(3)
  { art := 31500, para := 400, textSha := 0xf0b7c9c5eb34fb138a5fc615cd0bcabef129f6fef15fa404dfe787e54a5c4cc1 }, -- Art. 315(4)
  { art := 31500, para := 500, textSha := 0x876fd833a63779747dbe8521b23353d354d88d786eeade4f21b24d8d558cc7f8 }, -- Art. 315(5)
  { art := 31500, para := 600, textSha := 0x2de09409234fccd2826e936ee3f00ebb83c038e77dee2448c4d491d2c06172d0 }, -- Art. 315(6)
  { art := 31500, para := 601, textSha := 0x718eca6d3911c4e23fa470b16960c3e65dce39957537852c6305a7d4e8f73f70 }, -- Art. 315(6^1)
  { art := 31500, para := 700, textSha := 0x3ec7a5f79c47145c1ac38bf6e907d2d6ac903dd8b0f7c113dcf2969826d96f1e }, -- Art. 315(7)
  { art := 31500, para := 800, textSha := 0xb4e8400214a1285fda22b891e1a43bcf3cfaa98002c63ee93aa4d30f501a44e1 }, -- Art. 315(8)
  { art := 31500, para := 900, textSha := 0x4079ef6e84835466850ad0610158c743098992bd3bbc954909b7ee040d4cd696 }, -- Art. 315(9)
  { art := 31500, para := 1000, textSha := 0xfa8cb2217dfdd90ecd2c4ec0798430e5551188619cb0fcaa7152b0145be7a7ed }, -- Art. 315(10)
  { art := 31500, para := 1100, textSha := 0xc40c92e8dbb7da4187bc4737afaeab98aed150a9d285737c520ac767a5c31236 }, -- Art. 315(11)
  { art := 31500, para := 1200, textSha := 0x53782c566f58b3f0b28e983955399ac74097a2f237ab499c2e2f10116584846b }, -- Art. 315(12)
  { art := 31500, para := 1300, textSha := 0xda93160b2a00f294602d38733dfbf77c13ec770cfff7e8192cefd39de4ae5b7a }, -- Art. 315(13)
  { art := 31500, para := 1400, textSha := 0x05e3c60b6de119f94473dda5519ed0a8407671db0c132bb3df8a48fa855fd494 }, -- Art. 315(14)
  { art := 31500, para := 1500, textSha := 0x3f2a2f64d7dbc4f57267a1e60892c5a4549ad2c08826299cc54dbd9228f8920c }, -- Art. 315(15)
  { art := 31500, para := 1600, textSha := 0x667a5cb69180e75af01e86fa4bd9e89286ad8bf1eaf5d6164cec1b97f32e371e }, -- Art. 315(16)
  -- Art. 315^1: Regimul special pentru agricultori (cota forfetara 1%/4%/8%)
  { art := 31501, para := 100, textSha := 0xd37da1bc24efab710a784df406ffc67adacad70458431449086b60d2d2405e4b }, -- Art. 315^1(1)
  { art := 31501, para := 200, textSha := 0x82f51deffb60b74cbdf77b636dad19c92fa4347b672cd4df52332a145caf4630 }, -- Art. 315^1(2)
  { art := 31501, para := 300, textSha := 0xb15dd38bed40cabbdcea285e51cfac812658aebbb2ca1ba1cf72e153b303b357 }, -- Art. 315^1(3)
  { art := 31501, para := 400, textSha := 0x3caf5763e0f44bd31873de5ae37e13d0191d9f52943725a28f147dd35931b8d4 }, -- Art. 315^1(4)
  { art := 31501, para := 500, textSha := 0xe3f8bdc93c98718437de07a0e8528f8010cfa8e83dda75c444a3ba2de3f4e384 }, -- Art. 315^1(5)
  { art := 31501, para := 600, textSha := 0x75732beae8c4aa40a1ab2e0aceedb4e6b8adf627d821a5778586c90ceea2bc75 }, -- Art. 315^1(6)
  { art := 31501, para := 700, textSha := 0x3b81ac3c41bf585261b362dc909e8736a16061e4c5ac7d4be93f89338d6e4ced }, -- Art. 315^1(7)
  { art := 31501, para := 800, textSha := 0x31f5bb7ac27f1c8d28a443896c34d94006e9820722fb8eb8b74a1eed5f9088a0 }, -- Art. 315^1(8)
  { art := 31501, para := 900, textSha := 0xcfa0637ba448f841b59e145b356feea9de4c388449b1f3177393b8e8c56f140c }, -- Art. 315^1(9)
  { art := 31501, para := 1000, textSha := 0x66660da614a09824d9541f59c907220d6a966d40e93f9bca860f24e1eb39cfdd }, -- Art. 315^1(10)
  { art := 31501, para := 1100, textSha := 0x83b22546c3917b7b0a29ef72f47eb83146b2fa6efbd43e5f0672956c68d1614b }, -- Art. 315^1(11)
  { art := 31501, para := 1200, textSha := 0x7450de9dcfd1e55b5793867371f3057da722addb66834299276affe5f59e74ca }, -- Art. 315^1(12)
  { art := 31501, para := 1300, textSha := 0x011aa17c067cd8034781baa411033bf5ac8e7b8e07ed1b553723858300befb21 }, -- Art. 315^1(13)
  { art := 31501, para := 1400, textSha := 0x25ed68d40d70849acceaa76dc1926c2cd4600cf31397eba2dc288a87fac21609 }, -- Art. 315^1(14)
  { art := 31501, para := 1500, textSha := 0x370b741cb5a55a56ec219f2e15c2482537a96f51479cab1266efc08af982a636 }, -- Art. 315^1(15)
  { art := 31501, para := 1600, textSha := 0xf53421843b0f9590694a54bef46d686fd8c3f065a49a0443f2e24e3b3b5ef835 }, -- Art. 315^1(16)
  { art := 31501, para := 1700, textSha := 0x56d36ef122de878d56b12c65e922052a14f7087a41206cdb84d314d2d1b6137e }, -- Art. 315^1(17)
  { art := 31501, para := 1800, textSha := 0x7e10e0539d6a6ea6068346710e09f0504081bfabd59cfa1a4ac6454cf551ddb2 }, -- Art. 315^1(18)
  -- Art. 315^2: Regimul special IOSS (vanzare la distanta bunuri importate <= 150 EUR)
  { art := 31502, para := 100, textSha := 0xf5ea28a7022c57357d6a4bb390f05bea8d0640fdcec732e3ab14c4ce9f9bf605 }, -- Art. 315^2(1)
  { art := 31502, para := 200, textSha := 0xfe1aa047ffe8012c2b7fb10880e54d28979f50115c6da9fcaa0acc03f5708092 }, -- Art. 315^2(2)
  { art := 31502, para := 300, textSha := 0x47eb29cc791ba289884c2d1da835791561c68ca0a1b4b3bb4c34031bd67c9f0e }, -- Art. 315^2(3)
  { art := 31502, para := 400, textSha := 0x4abf457c0045e8a641614199c1bc3232e62b5c6277cb6b6cbf41239fc306a676 }, -- Art. 315^2(4)
  { art := 31502, para := 500, textSha := 0x92e31ded29a230afc36138625c4c10a82e052fa95481aaee5a1e4601b713f374 }, -- Art. 315^2(5)
  { art := 31502, para := 600, textSha := 0xf4e0f7cc76ca2a73a2231e922c0bc8842cf30b5de4524a6395e1ed797855e30d }, -- Art. 315^2(6)
  { art := 31502, para := 700, textSha := 0x8216b7fbcaea51f391dc54000f038481f9cf7b6c81f266d5c249680a87f5a3e3 }, -- Art. 315^2(7)
  { art := 31502, para := 800, textSha := 0xa3c9dc8674f523086f6b06a830497c6706458a0420ac913bb94eb98b79bb2f94 }, -- Art. 315^2(8)
  { art := 31502, para := 900, textSha := 0xc548b81e9c2c94504494c1bae11564ae2a630954fce73e86965c12b9a15de4ed }, -- Art. 315^2(9)
  { art := 31502, para := 1000, textSha := 0x390ac290a37fa287ee26074345c3c189c6b78c943f0ed120d17669766a5d2293 }, -- Art. 315^2(10)
  { art := 31502, para := 1100, textSha := 0xf95f8600ba7f0b8f03e31c304fee054979bd7a4131b7d20790494c5086fe5455 }, -- Art. 315^2(11)
  { art := 31502, para := 1200, textSha := 0xe0c0f8385f79326f4e538190428479a362c5c12445cabf29fb05bb3b968cfed0 }, -- Art. 315^2(12)
  { art := 31502, para := 1300, textSha := 0xe7137c108f00eaca8f407c864cd872622b2caacdf3b6b43e254cfab4d5f4dd2f }, -- Art. 315^2(13)
  { art := 31502, para := 1400, textSha := 0x3c2b932e9b7a72e7597e3872ede44ae3a9c4c37ab9984d9e6bc318599ab20330 }, -- Art. 315^2(14)
  { art := 31502, para := 1500, textSha := 0xd0c45f15018a022f766b7489da3ed13f64ef1f414b487a8f76c554c532020fa5 }, -- Art. 315^2(15)
  { art := 31502, para := 1600, textSha := 0xe182b65b0d7ab7f5f76bc49f4e30881acfc82e1e3747455a0ab265aea4df96c3 }, -- Art. 315^2(16)
  { art := 31502, para := 1700, textSha := 0x3c484f83837b8e2f837e7ba0fde58a5dab35c3e2bc8787d098f88c074530ef48 }, -- Art. 315^2(17)
  { art := 31502, para := 1800, textSha := 0xabf40bc0996683ba1e014bb281787532b4a10141a0627d12ecc41c50120fc303 }, -- Art. 315^2(18)
  { art := 31502, para := 1801, textSha := 0x8e1ea59a374818f5a202cb30b96f7d97d02cbde2966d0ecf9d079d7dd6342af0 }, -- Art. 315^2(18^1)
  { art := 31502, para := 1900, textSha := 0x13451a861a2fe65091b4f84980e6106aca5d0fe09694c5ca96d116593f2911fe }, -- Art. 315^2(19)
  { art := 31502, para := 2000, textSha := 0x4c48b7ceddcc3229a6e5ec33569e477b5f84016104f09893fcc07040aa21d608 }, -- Art. 315^2(20)
  { art := 31502, para := 2100, textSha := 0xe1a4137a878eaf5b3997645087305a1f7340b442ef8b4089706e4dd79b92ebcc }, -- Art. 315^2(21)
  { art := 31502, para := 2200, textSha := 0xf626f82bd159ad2c61e7280f4589b80ea55014d339938829c9b5b4e43cf6247c }, -- Art. 315^2(22)
  { art := 31502, para := 2300, textSha := 0x4f774f125922f1c32ae55c03b595c16d868e6b32a78b66e779522ff2a91ecfbe }, -- Art. 315^2(23)
  { art := 31502, para := 2400, textSha := 0x5c9bd60b7318b199753273adfe96dcf1df6a0c4d24e7471fcb76034188ad105b }, -- Art. 315^2(24)
  { art := 31502, para := 2500, textSha := 0xb65dae05657e5807433f8fab0d8fbf93ed7206463fce21529542774c326a319d }, -- Art. 315^2(25)
  { art := 31502, para := 2600, textSha := 0x990253b1861a26357f6be276683866286f89bc0ae202364cb4820dfaa48ce528 }, -- Art. 315^2(26)
  { art := 31502, para := 2700, textSha := 0xa4057bf8d65afaa6c8c6730e10fbaadaa393a73b96081b0df97992b5e5711c4d }, -- Art. 315^2(27)
  -- Art. 315^3: Mecanism special pentru declararea si plata TVA la import (amanare pana pe 16 ale lunii urmatoare)
  { art := 31503, para := 100, textSha := 0x07e9f5a64bda0e57c86f5c4192f73d65a6df14e5a15418383b39791c90cb92d3 }, -- Art. 315^3(1)
  { art := 31503, para := 200, textSha := 0x302cdc4455b24df020150b8d36a3dfec205727a2e9ab597071fe7509931ea6a8 }, -- Art. 315^3(2)
  { art := 31503, para := 300, textSha := 0xc738a276c933a3010e746e261c14dd76233fb1b993bd4b3fd82db1f6f9f002cb }, -- Art. 315^3(3)
  { art := 31503, para := 400, textSha := 0x9c223bcca979946e05d38c6e7a4d7792c61c9f2c1d81369d3e7df8f173bd55a4 }, -- Art. 315^3(4)
  { art := 31503, para := 500, textSha := 0xe47e31f0c9b30cb5171938f7d60477f018e52f72f0557372ced42aff8f57eb6f }, -- Art. 315^3(5)
  { art := 31503, para := 600, textSha := 0xf2c16edce5b4d8f982727a2807a965c06f72e6b312054d450b2e82867253084a }, -- Art. 315^3(6)
  { art := 31503, para := 700, textSha := 0x8432cb72035dbbb692ff80d6ee7d99b0a87686085667036e290c0e565c215c8a }, -- Art. 315^3(7)
  -- Companion Title VII operational nodes directly governing Lane F rules
  { art := 31504, para := 100, textSha := 0x9e8a8d19c6c137d5d2ea31ed82ee944778676db587ab2c0d4d9ad26880e8db1f }, -- Art. 315^4(1)
  { art := 31504, para := 200, textSha := 0xb6a00fe86d5b8fb9b0235b17a54d5fab1c29e44261f4310de315aae2021b0d99 }, -- Art. 315^4(2)
  { art := 27000, para := 1500, textSha := 0x6b5d1fc07b61f7b0cd4110ddf1dd7f506a44c381f48a6cca85b55cc4f7672458 }, -- Art. 270(15)
  { art := 27000, para := 1600, textSha := 0xa74234a3b6b38d6cebc23c34b0b75497afe82a91cdffc87256530351e0515d92 }, -- Art. 270(16)
  { art := 27500, para := 200, textSha := 0x51ecbf66f379831326b791bf126fbc7bd2a18902ebbf08021a748f88319ae0f4 }, -- Art. 275(2)
  { art := 27500, para := 300, textSha := 0xf1d37b8817e887c844f99b66f7261035990e232a3ad06f277370f253996c67ea }, -- Art. 275(3)
  { art := 27500, para := 400, textSha := 0x439f295b503cb4777015a70c3f3bbc6db00b165d2743e19b5e7d35dd77b6758f }, -- Art. 275(4)
  { art := 27500, para := 500, textSha := 0x0f65ce97613074b07ebe0a6c3be5ff53b2a6604a4405d62a1e096c0858714a05 }, -- Art. 275(5)
  { art := 27500, para := 600, textSha := 0xfd996cf5aaee87508fbadfc6e77afe71a82687336a38f274f5f717737e12fb69 }, -- Art. 275(6)
  { art := 27801, para := 100, textSha := 0x8f17f815a0a91d40c3dc97f51837ecc6f3ed3d61df9dc5d625ed6ed5bb76b249 }, -- Art. 278^1(1)
  { art := 27801, para := 200, textSha := 0xc5fee5dbe33f84ba7ea7c20b3b5189a47240ee6cc7689dae96135bf95e108637 }, -- Art. 278^1(2)
  { art := 27801, para := 300, textSha := 0x5cb8bfbb5acfd7c759b2021b8c45e193422f59a05f82b163a21bf2fc3c12edec }, -- Art. 278^1(3)
  { art := 27801, para := 500, textSha := 0xaf6eb4affdbd9c7234670457ac39ce5a908549fbe9f4f2b6ffa9554b774d98f8 }, -- Art. 278^1(5)
  { art := 29100, para := 100, textSha := 0x5fa4dc1742015689e2cf33e1fa07c156ade55aeaf0ae64af0db72236df69824c }, -- Art. 291(1)
  { art := 29201, para := 0, textSha := 0xdcfc96d15a79c2b74cbf8b13e37c3bf9e95b07820ba07693725f719f9422f88d }, -- Art. 292^1
  { art := 29300, para := 100, textSha := 0xb6eef670add8d073848b969914a10e32d9f34d215f22040622d6d02533fe729a }, -- Art. 293(1)
  { art := 33100, para := 100, textSha := 0x7c8ca79124e69080c690d19940250ed888ba9a7cef95d439ed40a3f2c8110dd2 }, -- Art. 331(1)
  { art := 33100, para := 200, textSha := 0xd21bb771b154663e082c15b647bdf1b63f076eb1056e761e960198fb9bd9f231 }, -- Art. 331(2)
  { art := 33100, para := 300, textSha := 0x88dba4fb4a98b109043a04e6dcd9bf53e56c0c0fb0d61ee02aaae16f61e05472 }, -- Art. 331(3)
  { art := 33100, para := 500, textSha := 0x0e23c4a8e23c46c209abb523b3b191615f89feff9860ce3ae5950e65e3eba30b }, -- Art. 331(5)
  { art := 33100, para := 600, textSha := 0x6dcf6e25736ff34ef59060bcc9acabdceb80d1745c441577c94d591726629e93 }  -- Art. 331(6)
]

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Exact count of pinned active Title VII Special Regimes statutory nodes (164 nodes across 18 articles). -/
theorem vatSpecial_specA_cites_count : vatSpecial_specA_cites.length = 164 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 164 pinned citations is live, unrepealed, and
    byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T08.tree`, with zero duplicate keys. -/
theorem vatSpecial_specA_cites_fresh :
    vatSpecial_specA_cites.all (RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    uniqueCiteKeys (vatSpecial_specA_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned SHA-256 digest immediately fails `citeFresh`. -/
theorem vatSpecial_specA_cites_catches_mutation :
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 31100, para := 400, textSha := 123456 } = false := by
  decide +kernel

/-!
## 2. Core Helpers, Dates, Missing-Fact Combinators, & Temporal Standard VAT Rate (`Art. 291(1)`)
-/

def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

def ratNonNeg (a : Rat) : Rat :=
  ratMax 0 a

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin; split
  · exact Rat.le_refl
  · next h => exact Rat.le_of_lt (Rat.not_le.mp h)

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin; split
  · next h => exact h
  · exact Rat.le_refl

theorem ratNonNeg_nonneg (a : Rat) : 0 ≤ ratNonNeg a := by
  unfold ratNonNeg ratMax; split
  · next h => exact h
  · exact Rat.le_refl

theorem ratNonNeg_eq_zero_of_le (a : Rat) (h : a ≤ 0) : ratNonNeg a = 0 := by
  unfold ratNonNeg ratMax
  split
  · next h0 => exact Rat.le_antisymm h h0
  · rfl

theorem ratNonNeg_eq_self_of_ge (a : Rat) (h : 0 ≤ a) : ratNonNeg a = a := by
  unfold ratNonNeg ratMax
  simp [h]

/-- Civil calendar date (`y-m-d`) with zero default field values. -/
structure CivilDate where
  y : Int
  m : Nat
  d : Nat
deriving DecidableEq, Repr

def CivilDate.day (c : CivilDate) : Day := ymd c.y c.m c.d
def CivilDate.valid (c : CivilDate) : Bool := validDate c.y c.m c.d

/-- First day of Legea nr. 227/2015 entry into force (`Art. 501`). -/
def codeInForceDay : Day := ymd 2016 1 1

/-- Start of the 19% standard VAT rate regime (`Legea nr. 227/2015`, 2017-01-01). -/
def vatStandard19StartDay : Day := ymd 2017 1 1

/-- Entry into force of the 21% standard VAT rate (`Legea nr. 141/2025`, 2025-08-01). -/
def vatStandard21StartDay : Day := ymd 2025 8 1

/-- Entry into force of the EU e-commerce OSS/IOSS/Art. 315^3 package in Romania (`OUG nr. 59/2021`, 2021-07-01). -/
def euEcommercePackageStartDay : Day := ymd 2021 7 1

/-- Entry into force of the amended `Art. 305(5)` adjustment rules (`2017-01-01`). -/
def art305AmendedStartDay : Day := ymd 2017 1 1

/-! Blocker IDs for invalid dates and statutory out-of-scope conditions. -/
namespace BlockId
def invalidDate     : Nat := 1
def invalidProRata  : Nat := 30504
def invalidQuarter  : Nat := 31407
def invalidMonth    : Nat := 31528
end BlockId

/-- Typed missing-fact evidence keys for Lane F special regimes. -/
def fkArt269GroupMember      : FactKey := .transitionalAct 26909
def fkArt305SaleCollectedVat : FactKey := .transitionalAct 30504
def fkArt311Establishment    : FactKey := .transitionalAct 31103
def fkArt311NormalOpt        : FactKey := .transitionalAct 31110
def fkArt312Option3          : FactKey := .transitionalAct 31203
def fkArt312NormalOpt        : FactKey := .transitionalAct 31207
def fkArt313OptionNotified   : FactKey := .transitionalAct 31307
def fkArt313BuyerTaxable     : FactKey := .transitionalAct 31304
def fkArt313Domestic         : FactKey := .transitionalAct 33105
def fkArt313VatReg316        : FactKey := .transitionalAct 33101
def fkArt278_1MicroFacts     : FactKey := .transitionalAct 27801
def fkArt270Marketplace      : FactKey := .transitionalAct 27016
def fkArt314NonEuStatus      : FactKey := .transitionalAct 31401
def fkArt315UnionOssFacts    : FactKey := .transitionalAct 31502
def fkArt315_1FarmerFacts    : FactKey := .transitionalAct 31501
def fkArt315_2IossFacts      : FactKey := .transitionalAct 315022
def fkArt315_3DeferralFacts  : FactKey := .transitionalAct 31503

/-- Deduplicate `FactKey` lists preserving first occurrence. -/
def dedupKeysFrom (seen : List FactKey) : List FactKey → List FactKey
  | [] => []
  | k :: ks => if seen.contains k then dedupKeysFrom seen ks else k :: dedupKeysFrom (k :: seen) ks

def dedupKeys (ks : List FactKey) : List FactKey := dedupKeysFrom [] ks

/-- Cumulative tri-state conjunction: any `some false` immediately short-circuits to `.value false`;
    all `some true` yield `.value true`; otherwise collects all missing `FactKey`s. -/
def allOfFacts (cs : List (Option Bool × FactKey)) : Verdict Bool :=
  if cs.any (fun c => c.1 == some false) then .value false
  else
    let unknown := cs.filter (fun c => c.1 == none)
    if unknown.isEmpty then .value true
    else .blocked (.missing (dedupKeys (unknown.map Prod.snd)))

/-- Exact temporal standard VAT rate (`Art. 291(1)`):
    - `[2017-01-01, 2025-08-01)` -> `19%`
    - `[2025-08-01, ∞)`          -> `21%`
    - `< 2017-01-01`             -> blocked (2016 was 20%, pre-2016 was Legea 571/2003). -/
def evalStandardVatRatePct (d : Day) : Verdict Nat :=
  if d < vatStandard19StartDay then
    .blocked (.missing [.historicalText 291 1])
  else if d < vatStandard21StartDay then
    .value 19
  else
    .value 21

/-- Exact VAT extraction from a VAT-inclusive profit margin (`procedeul sutei marite`, `Arts. 311(4), 312(4)`):
    Returns `(taxableBaseExclVat, vatDue)` in exact `Rat` bani.
    For `grossMargin ≤ 0`, both `taxableBase` and `vatDue` are `0`.
    For `grossMargin > 0` and rate `p%`, `taxableBase = M * 100 / (100 + p)` and `vatDue = M * p / (100 + p)`. -/
def extractVatFromGrossMargin (grossMargin : Rat) (ratePct : Nat) : Rat × Rat :=
  if grossMargin ≤ 0 then (0, 0)
  else
    let denom : Rat := ((100 + ratePct : Nat) : Rat)
    let netBase : Rat := grossMargin * (100 : Rat) / denom
    let vatDue : Rat := grossMargin * (ratePct : Rat) / denom
    (netBase, vatDue)

private theorem rat_nat_pos (n : Nat) (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have : ((0 : Nat) : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr h
  simpa using this

private theorem rat_nat_ne_zero (n : Nat) (h : 0 < n) : ((n : Rat) ≠ 0) := by
  intro heq
  have hlt := rat_nat_pos n h
  rw [heq] at hlt
  exact Rat.lt_irrefl hlt

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_sub_pos_of_lt {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 : b + (-b) < a + (-b) := Rat.add_lt_add_right.mpr h
  rw [Rat.add_neg_cancel] at h1
  rw [Rat.sub_eq_add_neg]
  exact h1

private theorem rat_sub_nonpos_of_le {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 : a + (-b) ≤ b + (-b) := Rat.add_le_add_right.mpr h
  rw [Rat.add_neg_cancel] at h1
  rw [Rat.sub_eq_add_neg]
  exact h1

private theorem rat_intCast_natCast (n : Nat) : ((n : Int) : Rat) = (n : Rat) := by
  rfl

/-- Universal invariant: negative or zero gross margin always produces `0` taxable base and `0` VAT. -/
theorem extractVat_nonpos_zero (grossMargin : Rat) (ratePct : Nat) (h : grossMargin ≤ 0) :
    extractVatFromGrossMargin grossMargin ratePct = (0, 0) := by
  unfold extractVatFromGrossMargin
  simp [h]

/-- Universal invariant: extracted taxable base and VAT are always non-negative. -/
theorem extractVat_nonneg (grossMargin : Rat) (ratePct : Nat) :
    0 ≤ (extractVatFromGrossMargin grossMargin ratePct).1 ∧
    0 ≤ (extractVatFromGrossMargin grossMargin ratePct).2 := by
  unfold extractVatFromGrossMargin
  split
  · exact ⟨Rat.le_refl, Rat.le_refl⟩
  · next h =>
    have hpos : (0 : Rat) < grossMargin := Rat.not_le.mp h
    have hge : (0 : Rat) ≤ grossMargin := Rat.le_of_lt hpos
    have hd : (0 : Rat) < ((100 + ratePct : Nat) : Rat) := rat_nat_pos (100 + ratePct) (by omega)
    have h100 : (0 : Rat) ≤ (100 : Rat) := Rat.le_of_lt (rat_nat_pos 100 (by omega))
    have hp : (0 : Rat) ≤ (ratePct : Rat) := by
      have : ((0 : Nat) : Rat) ≤ (ratePct : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le ratePct)
      simpa using this
    exact ⟨rat_div_nonneg (Rat.mul_nonneg hge h100) hd,
           rat_div_nonneg (Rat.mul_nonneg hge hp) hd⟩

/-- Universal algebraic invariant: on any positive gross margin, `taxableBase + vatDue = grossMargin`. -/
theorem extractVat_reconstructs_gross (grossMargin : Rat) (ratePct : Nat) (h : 0 < grossMargin) :
    (extractVatFromGrossMargin grossMargin ratePct).1 +
    (extractVatFromGrossMargin grossMargin ratePct).2 = grossMargin := by
  unfold extractVatFromGrossMargin
  have hn : ¬ (grossMargin ≤ 0) := Rat.not_le.mpr h
  simp only [hn, ↓reduceIte]
  have hd_ne : (((100 + ratePct : Nat) : Rat)) ≠ 0 := rat_nat_ne_zero (100 + ratePct) (by omega)
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.mul_add]
  have hcast : (100 : Rat) + (ratePct : Rat) = ((100 + ratePct : Nat) : Rat) := by
    rw [Rat.natCast_add]; rfl
  rw [hcast, Rat.mul_assoc, Rat.mul_inv_cancel _ hd_ne, Rat.mul_one]

/-- Universal algebraic invariant: on any positive gross margin, `vatDue = taxableBase * (ratePct / 100)`. -/
theorem extractVat_exact_rate_relation (grossMargin : Rat) (ratePct : Nat) (h : 0 < grossMargin) :
    (extractVatFromGrossMargin grossMargin ratePct).2 =
    (extractVatFromGrossMargin grossMargin ratePct).1 * ((ratePct : Rat) / (100 : Rat)) := by
  unfold extractVatFromGrossMargin
  have hn : ¬ (grossMargin ≤ 0) := Rat.not_le.mpr h
  simp only [hn, ↓reduceIte]
  have h100_ne : (100 : Rat) ≠ 0 := rat_nat_ne_zero 100 (by omega)
  let d : Rat := ((100 + ratePct : Nat) : Rat)
  change grossMargin * (ratePct : Rat) / d = grossMargin * (100 : Rat) / d * ((ratePct : Rat) / (100 : Rat))
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  calc
    grossMargin * (ratePct : Rat) * d⁻¹
      = grossMargin * ((ratePct : Rat) * d⁻¹) := by rw [Rat.mul_assoc]
    _ = grossMargin * ((100 : Rat) * (100 : Rat)⁻¹ * ((ratePct : Rat) * d⁻¹)) := by
          rw [Rat.mul_inv_cancel (100 : Rat) h100_ne, Rat.one_mul]
    _ = grossMargin * (100 : Rat) * d⁻¹ * ((ratePct : Rat) * (100 : Rat)⁻¹) := by
          rw [Rat.mul_assoc (100 : Rat) (100 : Rat)⁻¹ _,
              Rat.mul_comm (100 : Rat)⁻¹ ((ratePct : Rat) * d⁻¹),
              Rat.mul_assoc (ratePct : Rat) d⁻¹ (100 : Rat)⁻¹,
              Rat.mul_comm d⁻¹ (100 : Rat)⁻¹,
              ← Rat.mul_assoc (ratePct : Rat) (100 : Rat)⁻¹ d⁻¹,
              Rat.mul_comm ((ratePct : Rat) * (100 : Rat)⁻¹) d⁻¹,
              ← Rat.mul_assoc (100 : Rat) d⁻¹ _,
              ← Rat.mul_assoc grossMargin ((100 : Rat) * d⁻¹) _,
              ← Rat.mul_assoc grossMargin (100 : Rat) d⁻¹]

/-- Universal temporal rate invariant: `19%` on `[2017-01-01, 2025-08-01)` and `21%` from `2025-08-01`. -/
theorem standardVatRate_transition :
    evalStandardVatRatePct (ymd 2025 7 31) = .value 19 ∧
    evalStandardVatRatePct (ymd 2025 8 1) = .value 21 ∧
    evalStandardVatRatePct (ymd 2016 12 31) = .blocked (.missing [.historicalText 291 1]) := by
  decide +kernel

/-!
## 3. `Art. 311` TOMS Travel Agency Margin Scheme (`Regimul special pentru agentiile de turism`)

Verbatim rules (`Art. 311(1)-(12)`):
- `(1)-(2)`: Travel agency / tour operator acting in its own name for the direct benefit of the
  traveller using third-party goods/services supplies a single service (`serviciu unic`).
- `(3)`: Place of supply is in Romania if the agency is established or has a fixed establishment in RO.
- `(4)`: Taxable base = profit margin excl. VAT = `(customerTotalPayment - vatDue) - directSupplierCostInclVat`.
- `(5)`: Direct supplies performed outside EU -> 0% exempt; mixed EU/non-EU -> prorated by direct costs,
  only the non-EU portion is exempt.
- `(6)`: No right to deduct or refund input VAT on direct third-party traveller supplies.
- `(8)`: VAT may NOT be shown separately on invoices to the traveller.
- `(9)`: Disclosed intermediaries (`Art. 286(4)(e)`) are excluded from TOMS.
- `(10)-(11)`: Normal-regime option is permitted ONLY when the traveller is NOT a natural person
  (`lit. a)`) AND no component has place of supply outside Romania (`lit. b)`).
-/

inductive TomsCapacity where
  | ownName
  | disclosedIntermediary
deriving DecidableEq, Repr

inductive TomsTravellerKind where
  | naturalPerson
  | legalOrTaxablePerson
deriving DecidableEq, Repr

/-- `Art. 311` TOMS input facts (zero default field values). -/
structure TomsInput where
  supplyDate : CivilDate
  agencyEstablishedInRO : Option Bool
  capacity : TomsCapacity
  travellerKind : TomsTravellerKind
  hasComponentsOutsideRO : Option Bool
  optedForNormalRegime : Option Bool
  customerPaymentBani : Bani
  euDirectCostInclVatBani : Nat
  nonEuDirectCostInclVatBani : Nat
deriving DecidableEq, Repr

/-- `Art. 311` TOMS evaluation outcome. -/
inductive TomsOutcome where
  | notApplicableIntermediary
  | notApplicableNoThirdPartySupplies
  | outsideRoPlaceOfSupply
  | normalRegimeByOption
  | tomsApplied
      (grossMarginBani : Rat)
      (euGrossMarginBani : Rat)
      (nonEuExemptMarginBani : Rat)
      (taxableBaseBani : Rat)
      (vatDueBani : Rat)
      (ratePct : Nat)
      (inputVatDeductible : Bool)
      (mayShowVatSeparately : Bool)
deriving DecidableEq, Repr

/-- Pure `Art. 311(4)-(5)` margin & EU/non-EU proration calculation in exact `Rat` bani. -/
def computeTomsMargin (customerPaymentBani : Bani) (euCost nonEuCost : Nat) (ratePct : Nat) :
    Rat × Rat × Rat × Rat × Rat :=
  let totalCost : Nat := euCost + nonEuCost
  let grossMargin : Rat := ratNonNeg ((customerPaymentBani : Rat) - (totalCost : Rat))
  if totalCost = 0 then
    (grossMargin, 0, 0, 0, 0)
  else
    let euGross : Rat := grossMargin * (euCost : Rat) / (totalCost : Rat)
    let nonEuGross : Rat := grossMargin * (nonEuCost : Rat) / (totalCost : Rat)
    let (base, vat) := extractVatFromGrossMargin euGross ratePct
    (grossMargin, euGross, nonEuGross, base, vat)

/-- Complete `Art. 311` TOMS evaluator with honest missing-fact blocking & statutory short-circuiting. -/
def evalToms (inp : TomsInput) : Verdict TomsOutcome :=
  if !inp.supplyDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.capacity == .disclosedIntermediary then
    -- Art. 311(9): disclosed intermediary is outside TOMS (Art. 286(4)(e))
    .value .notApplicableIntermediary
  else if inp.euDirectCostInclVatBani + inp.nonEuDirectCostInclVatBani = 0 then
    -- Art. 311(2): TOMS requires third-party goods/services in the direct benefit of the traveller
    .value .notApplicableNoThirdPartySupplies
  else
    match inp.agencyEstablishedInRO with
    | none => .blocked (.missing [fkArt311Establishment])
    | some false => .value .outsideRoPlaceOfSupply
    | some true =>
        -- Art. 311(10): normal-regime option is barred for natural-person travellers (a) or foreign components (b)
        let normalOptVerdict : Verdict Bool :=
          match inp.travellerKind with
          | .naturalPerson => .value false
          | .legalOrTaxablePerson =>
              match inp.optedForNormalRegime with
              | some false => .value false
              | some true =>
                  match inp.hasComponentsOutsideRO with
                  | some true => .value false
                  | some false => .value true
                  | none => .blocked (.missing [fkArt311NormalOpt])
              | none =>
                  match inp.hasComponentsOutsideRO with
                  | some true => .value false
                  | _ => .blocked (.missing [fkArt311NormalOpt])
        match normalOptVerdict with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value true => .value .normalRegimeByOption
        | .value false =>
            match evalStandardVatRatePct inp.supplyDate.day with
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
            | .value ratePct =>
                let (gm, euGm, nonEuGm, base, vat) :=
                  computeTomsMargin inp.customerPaymentBani inp.euDirectCostInclVatBani
                    inp.nonEuDirectCostInclVatBani ratePct
                -- Art. 311(6) inputVatDeductible = false; Art. 311(8) mayShowVatSeparately = false
                .value (.tomsApplied gm euGm nonEuGm base vat ratePct false false)

/-- Universal `Art. 311(5)` invariant: pure non-EU travel (`euCost = 0`) is 0% exempt (`taxableBase = 0, vatDue = 0`). -/
theorem toms_pure_non_eu_exempt (payment : Bani) (nonEuCost ratePct : Nat) :
    let (_, euGm, _, base, vat) := computeTomsMargin payment 0 nonEuCost ratePct
    euGm = 0 ∧ base = 0 ∧ vat = 0 := by
  unfold computeTomsMargin
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · have h0 : ratNonNeg ((payment : Rat) - ((0 + nonEuCost : Nat) : Rat)) * ((0 : Nat) : Rat) /
        ((0 + nonEuCost : Nat) : Rat) = 0 := by
      rw [Rat.div_def]
      simp
    rw [h0]
    exact ⟨rfl, rfl, rfl⟩

/-- Universal `Art. 311(5)` invariant: for any positive direct costs, `euGrossMargin + nonEuExemptMargin = grossMargin`. -/
theorem toms_proration_partition (payment : Bani) (euCost nonEuCost ratePct : Nat)
    (hPos : 0 < euCost + nonEuCost) :
    let (gm, euGm, nonEuGm, _, _) := computeTomsMargin payment euCost nonEuCost ratePct
    euGm + nonEuGm = gm := by
  unfold computeTomsMargin
  have hne0 : ¬ (euCost + nonEuCost = 0) := by omega
  simp only [hne0, ↓reduceIte]
  have hd_ne : (((euCost + nonEuCost : Nat) : Rat)) ≠ 0 := rat_nat_ne_zero (euCost + nonEuCost) hPos
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.mul_add]
  have hcast : (euCost : Rat) + (nonEuCost : Rat) = ((euCost + nonEuCost : Nat) : Rat) := by
    rw [Rat.natCast_add]
  rw [hcast, Rat.mul_assoc, Rat.mul_inv_cancel _ hd_ne, Rat.mul_one]

/-- Universal `Art. 311(4)` fixed-point invariant: on pure EU travel (`nonEuCost = 0, euCost > 0`) with positive margin
    (`euCost < payment`), the extracted `base` and `vat` satisfy the exact verbatim statutory equation
    `base = (payment - vat) - euCost ∧ vat = base * (ratePct / 100)`. -/
theorem toms_pure_eu_fixed_point (payment : Bani) (euCost ratePct : Nat)
    (hCost : 0 < euCost) (hMargin : (euCost : Int) < payment) :
    let (_, _, _, base, vat) := computeTomsMargin payment euCost 0 ratePct
    base = ((payment : Rat) - vat) - (euCost : Rat) ∧
    vat = base * ((ratePct : Rat) / (100 : Rat)) := by
  unfold computeTomsMargin
  have hne0 : ¬ (euCost = 0) := by omega
  simp only [Nat.add_zero, hne0, ↓reduceIte]
  have hpos_m : (0 : Rat) < (payment : Rat) - (euCost : Rat) := by
    have hlt : ((euCost : Int) : Rat) < (payment : Rat) := Rat.intCast_lt_intCast.mpr hMargin
    rw [rat_intCast_natCast] at hlt
    exact rat_sub_pos_of_lt hlt
  have hgm : ratNonNeg ((payment : Rat) - (euCost : Rat)) = (payment : Rat) - (euCost : Rat) :=
    ratNonNeg_eq_self_of_ge _ (Rat.le_of_lt hpos_m)
  have hd_ne : (euCost : Rat) ≠ 0 := rat_nat_ne_zero euCost hCost
  have heu : ratNonNeg ((payment : Rat) - (euCost : Rat)) * (euCost : Rat) / (euCost : Rat) =
      (payment : Rat) - (euCost : Rat) := by
    rw [hgm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hd_ne, Rat.mul_one]
  rw [heu]
  have hsum := extractVat_reconstructs_gross ((payment : Rat) - (euCost : Rat)) ratePct hpos_m
  have hrate := extractVat_exact_rate_relation ((payment : Rat) - (euCost : Rat)) ratePct hpos_m
  refine ⟨?_, hrate⟩
  have hsub : (extractVatFromGrossMargin ((payment : Rat) - (euCost : Rat)) ratePct).1 =
      (payment : Rat) - (euCost : Rat) -
      (extractVatFromGrossMargin ((payment : Rat) - (euCost : Rat)) ratePct).2 := by
    have h1 := congrArg (fun x => x - (extractVatFromGrossMargin ((payment : Rat) - (euCost : Rat)) ratePct).2) hsum
    rw [Rat.add_sub_cancel] at h1
    exact h1
  rw [hsub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  rw [Rat.add_assoc, Rat.add_comm (-(euCost : Rat)) _, ← Rat.add_assoc]

/-- Universal `Art. 311(4)` invariant: negative or zero margin produces `0` taxable base and `0` VAT. -/
theorem toms_neg_margin_zero_vat (payment : Bani) (euCost nonEuCost ratePct : Nat)
    (hLe : payment ≤ ((euCost + nonEuCost : Nat) : Int)) :
    let (_, _, _, base, vat) := computeTomsMargin payment euCost nonEuCost ratePct
    base = 0 ∧ vat = 0 := by
  unfold computeTomsMargin
  dsimp only
  have hle_rat : (payment : Rat) - ((euCost + nonEuCost : Nat) : Rat) ≤ 0 := by
    have h1 : (payment : Rat) ≤ (((euCost + nonEuCost : Nat) : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr hLe
    rw [rat_intCast_natCast] at h1
    exact rat_sub_nonpos_of_le h1
  have hgm0 : ratNonNeg ((payment : Rat) - ((euCost + nonEuCost : Nat) : Rat)) = 0 :=
    ratNonNeg_eq_zero_of_le _ hle_rat
  split
  · exact ⟨rfl, rfl⟩
  · rw [hgm0]
    have hz : (0 : Rat) * (euCost : Rat) / ((euCost + nonEuCost : Nat) : Rat) = 0 := by
      rw [Rat.div_def, Rat.zero_mul, Rat.zero_mul]
    rw [hz]
    simp [extractVatFromGrossMargin]

/-- Universal `Art. 311(6),(8)` invariant: whenever TOMS applies, input VAT deduction is `false` and
    separate invoice VAT display is `false`. -/
theorem toms_no_input_deduction_no_separate_invoice (inp : TomsInput)
    (gm euGm nonEuGm base vat : Rat) (ratePct : Nat) (deduct sep : Bool)
    (h : evalToms inp = .value (.tomsApplied gm euGm nonEuGm base vat ratePct deduct sep)) :
    deduct = false ∧ sep = false := by
  unfold evalToms at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hEst : inp.agencyEstablishedInRO with
        | none => simp [hEst] at h
        | some b =>
            cases b
            · simp [hEst] at h
            · simp only [hEst] at h
              generalize hOpt : (match inp.travellerKind with
                | .naturalPerson => Verdict.value false
                | .legalOrTaxablePerson =>
                    match inp.optedForNormalRegime with
                    | some false => Verdict.value false
                    | some true =>
                        match inp.hasComponentsOutsideRO with
                        | some true => Verdict.value false
                        | some false => Verdict.value true
                        | none => Verdict.blocked (Blocker.missing [fkArt311NormalOpt])
                    | none =>
                        match inp.hasComponentsOutsideRO with
                        | some true => Verdict.value false
                        | _ => Verdict.blocked (Blocker.missing [fkArt311NormalOpt])) = optV at h
              cases optV with
              | blocked _ => cases h
              | ask _ _ _ => cases h
              | value opted =>
                  cases opted
                  · dsimp only at h
                    cases hR : evalStandardVatRatePct inp.supplyDate.day with
                    | blocked _ => simp [hR] at h
                    | ask _ _ _ => simp [hR] at h
                    | value rp =>
                        simp only [hR] at h
                        injection h with hEq
                        injection hEq with _ _ _ _ _ _ hDed hSep
                        exact ⟨hDed.symm, hSep.symm⟩
                  · cases h

/-- Universal `Art. 311(10)(a)` invariant: a natural-person traveller can NEVER be placed under
    `.normalRegimeByOption`. -/
theorem toms_natural_person_cannot_opt_out (inp : TomsInput)
    (hNat : inp.travellerKind = .naturalPerson) :
    evalToms inp ≠ .value .normalRegimeByOption := by
  unfold evalToms
  intro h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hEst : inp.agencyEstablishedInRO with
        | none => simp [hEst] at h
        | some b =>
            cases b
            · simp [hEst] at h
            · simp only [hEst, hNat] at h
              cases hR : evalStandardVatRatePct inp.supplyDate.day with
              | blocked _ => simp [hR] at h
              | ask _ _ _ => simp [hR] at h
              | value rp => simp [hR] at h

/-!
## 4. `Art. 312` Second-Hand Goods, Works of Art, Collectibles & Antiques Margin Scheme

Verbatim rules (`Art. 312(1)-(15)` & `Art. 275(5)`):
- `(1)`: Defines works of art, collectibles, antiques (`age > 100 years`), second-hand movable goods,
  taxable dealer (`persoana impozabila revanzatoare`), auction organizer, and profit margin (`sellingPrice - purchasePrice`).
- `(2)`: Eligible EU purchase channels without deductible VAT: (a) non-taxable person, (b) exempt under Art. 292(2)(g),
  (c) small enterprise (Art. 310) capital goods, (d) another reseller under Art. 312 margin scheme.
- `(3)`: Optional margin-scheme channels: (a) directly imported art/collectibles/antiques (purchase price =
  import base Art. 289 + import VAT per `alin. (4)`), (b) art bought from authors/successors, (c) art bought
  from non-reseller taxable persons.
- `(4)`: Taxable base = VAT-inclusive profit margin minus VAT; negative/zero margin = 0 VAT.
- `(5)`: Exports & diplomatic supplies (`Art. 294(1)(a),(b),(h)-(n),(p)`) are exempt (0% VAT) even under margin scheme.
- `(6)`: Reseller cannot deduct input VAT on goods taxed under the margin scheme.
- `(7)-(9)`: Reseller may elect normal VAT regime on any supply; on `alin. (3)(a)-(b)` goods this restores
  input VAT deduction arising at resale exigibility.
- `(10)`: Buyer has NO right to deduct VAT on goods acquired under the margin scheme.
- `(11)`: Mandatory exclusions: (a) goods bought from persons who benefited from Art. 293(1)(a),(e)-(h) or
  Art. 294(1)(h)-(n) exemptions or refunds; (b) intra-EU supply of new means of transport exempt under Art. 294(2)(b).
- `(12)`: VAT may NOT be shown separately on invoices.
- `Art. 275(5)`: Margin-scheme goods are excluded from distance-sales place-of-supply rules (`Art. 275(2)-(4)`).
-/

inductive Art312GoodsCategory where
  | secondHandGood
  | workOfArt
  | collectible
  | antique (ageYears : Nat)
deriving DecidableEq, Repr

/-- `Art. 312(1)(c)`: antiques must be strictly older than 100 years (`vechime mai mare de 100 de ani`). -/
def Art312GoodsCategory.isQualifying : Art312GoodsCategory → Bool
  | .secondHandGood => true
  | .workOfArt => true
  | .collectible => true
  | .antique ageYears => decide (100 < ageYears)

inductive Art312PurchaseChannel where
  | euNonTaxablePerson                         -- Art. 312(2)(a)
  | euExemptArt292_2g                          -- Art. 312(2)(b)
  | euSmallEnterpriseCapitalGood               -- Art. 312(2)(c)
  | euAnotherResellerMarginScheme              -- Art. 312(2)(d)
  | directImportByReseller (importBaseBani : Nat) (importVatBani : Nat) -- Art. 312(3)(a) & (4)
  | artFromAuthorOrSuccessorWithVat            -- Art. 312(3)(b)
  | artFromNonResellerTaxablePerson            -- Art. 312(3)(c)
  | normalTaxableSupplyWithDeductibleVat       -- ineligible
  | excludedArt312_11aExemptOrRefunded         -- Art. 312(11)(a)
deriving DecidableEq, Repr

/-- `Art. 312` input facts (zero default field values). -/
structure Art312Input where
  supplyDate : CivilDate
  category : Art312GoodsCategory
  channel : Art312PurchaseChannel
  isNewMeansOfTransportIntraEU : Bool
  isExemptExportOrArt294 : Bool
  optedIntoArt312_3 : Option Bool
  optedForNormalRegime : Option Bool
  sellingPriceBani : Bani
  purchasePriceBani : Bani
deriving DecidableEq, Repr

/-- `Art. 312` evaluation outcome. -/
inductive Art312Outcome where
  | excludedNotQualifyingAntique
  | excludedArt312_11
  | ineligibleChannelNormalRegime (outputVatBani : Rat) (ratePct : Nat)
  | normalRegimeByOption (resellerDeductsArt312_8Vat : Bool) (outputVatBani : Rat) (ratePct : Nat)
  | marginSchemeExemptExport (grossMarginBani : Rat)
  | marginSchemeTaxed
      (grossMarginBani : Rat)
      (taxableBaseBani : Rat)
      (vatDueBani : Rat)
      (ratePct : Nat)
      (resellerCanDeductInputVat : Bool)
      (buyerCanDeductVat : Bool)
      (mayShowVatSeparately : Bool)
deriving DecidableEq, Repr

/-- Effective purchase price per `Art. 312(1)(g)` and `Art. 312(4)` second sentence (imports = base + import VAT). -/
def effectiveArt312PurchasePrice (inp : Art312Input) : Bani :=
  match inp.channel with
  | .directImportByReseller base vat => ((base + vat : Nat) : Int)
  | _ => inp.purchasePriceBani

/-- Checks whether `(category, channel)` is an `Art. 312(2)` mandatory-eligible channel (no deductible VAT). -/
def isArt312_2Channel : Art312PurchaseChannel → Bool
  | .euNonTaxablePerson => true
  | .euExemptArt292_2g => true
  | .euSmallEnterpriseCapitalGood => true
  | .euAnotherResellerMarginScheme => true
  | _ => false

/-- Checks whether `(category, channel)` is an `Art. 312(3)` optional channel. -/
def isArt312_3Channel (cat : Art312GoodsCategory) (ch : Art312PurchaseChannel) : Bool :=
  match ch with
  | .directImportByReseller _ _ =>
      match cat with
      | .workOfArt | .collectible | .antique _ => true
      | .secondHandGood => false
  | .artFromAuthorOrSuccessorWithVat => cat == .workOfArt
  | .artFromNonResellerTaxablePerson => cat == .workOfArt
  | _ => false

/-- `Art. 312(8)`: reseller opting for normal regime on `(3)(a)` or `(3)(b)` acquires input VAT deduction right. -/
def grantsArt312_8Deduction (ch : Art312PurchaseChannel) : Bool :=
  match ch with
  | .directImportByReseller _ _ => true
  | .artFromAuthorOrSuccessorWithVat => true
  | _ => false

/-- Complete `Art. 312` second-hand / art / collectibles / antiques margin scheme evaluator. -/
def evalArt312 (inp : Art312Input) : Verdict Art312Outcome :=
  if !inp.supplyDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if !inp.category.isQualifying then
    .value .excludedNotQualifyingAntique
  else if inp.isNewMeansOfTransportIntraEU then
    -- Art. 312(11)(b)
    .value .excludedArt312_11
  else if inp.channel == .excludedArt312_11aExemptOrRefunded then
    -- Art. 312(11)(a)
    .value .excludedArt312_11
  else
    match evalStandardVatRatePct inp.supplyDate.day with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value ratePct =>
        let normalOutputVat : Rat :=
          if inp.isExemptExportOrArt294 then 0
          else ratNonNeg (inp.sellingPriceBani : Rat) * ((ratePct : Rat) / (100 : Rat))
        if isArt312_2Channel inp.channel then
          match inp.optedForNormalRegime with
          | none => .blocked (.missing [fkArt312NormalOpt])
          | some true =>
              .value (.normalRegimeByOption false normalOutputVat ratePct)
          | some false =>
              let effPurchase := effectiveArt312PurchasePrice inp
              let gm : Rat := ratNonNeg ((inp.sellingPriceBani : Rat) - (effPurchase : Rat))
              if inp.isExemptExportOrArt294 then
                .value (.marginSchemeExemptExport gm)
              else
                let (base, vat) := extractVatFromGrossMargin gm ratePct
                .value (.marginSchemeTaxed gm base vat ratePct false false false)
        else if isArt312_3Channel inp.category inp.channel then
          match inp.optedIntoArt312_3 with
          | none => .blocked (.missing [fkArt312Option3])
          | some false =>
              .value (.normalRegimeByOption (grantsArt312_8Deduction inp.channel) normalOutputVat ratePct)
          | some true =>
              match inp.optedForNormalRegime with
              | none => .blocked (.missing [fkArt312NormalOpt])
              | some true =>
                  .value (.normalRegimeByOption (grantsArt312_8Deduction inp.channel) normalOutputVat ratePct)
              | some false =>
                  let effPurchase := effectiveArt312PurchasePrice inp
                  let gm : Rat := ratNonNeg ((inp.sellingPriceBani : Rat) - (effPurchase : Rat))
                  if inp.isExemptExportOrArt294 then
                    .value (.marginSchemeExemptExport gm)
                  else
                    let (base, vat) := extractVatFromGrossMargin gm ratePct
                    .value (.marginSchemeTaxed gm base vat ratePct false false false)
        else
          .value (.ineligibleChannelNormalRegime normalOutputVat ratePct)

/-- Universal `Art. 312(1)(c)` invariant: objects aged `≤ 100` years NEVER qualify as antiques. -/
theorem art312_antique_requires_over_100 (ageYears : Nat) (h : ageYears ≤ 100) :
    (Art312GoodsCategory.antique ageYears).isQualifying = false := by
  unfold Art312GoodsCategory.isQualifying
  have : ¬ (100 < ageYears) := by omega
  simp [this]

/-- Universal `Art. 312(4)` invariant: negative or zero margin always yields `0` VAT under margin scheme. -/
theorem art312_negative_margin_zero_vat (inp : Art312Input)
    (hNeg : inp.sellingPriceBani ≤ effectiveArt312PurchasePrice inp)
    (gm base vat : Rat) (rp : Nat) (rDed bDed sep : Bool)
    (hEval : evalArt312 inp = .value (.marginSchemeTaxed gm base vat rp rDed bDed sep)) :
    gm = 0 ∧ base = 0 ∧ vat = 0 := by
  have hle_rat : (inp.sellingPriceBani : Rat) - (effectiveArt312PurchasePrice inp : Rat) ≤ 0 :=
    rat_sub_nonpos_of_le (Rat.intCast_le_intCast.mpr hNeg)
  have hgm0 : ratNonNeg ((inp.sellingPriceBani : Rat) - (effectiveArt312PurchasePrice inp : Rat)) = 0 :=
    ratNonNeg_eq_zero_of_le _ hle_rat
  unfold evalArt312 at hEval
  split at hEval
  · cases hEval
  · split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · split at hEval
        · cases hEval
        · cases hR : evalStandardVatRatePct inp.supplyDate.day with
          | blocked _ => simp [hR] at hEval
          | ask _ _ _ => simp [hR] at hEval
          | value ratePct =>
              simp only [hR] at hEval
              split at hEval
              · cases hOpt : inp.optedForNormalRegime with
                | none => simp [hOpt] at hEval
                | some b =>
                    cases b
                    · simp only [hOpt] at hEval
                      split at hEval
                      · cases hEval
                      · simp only [hgm0, extractVatFromGrossMargin, Rat.le_refl, ↓reduceIte] at hEval
                        injection hEval with hEq
                        injection hEq with h1 h2 h3 _ _ _ _
                        exact ⟨h1.symm, h2.symm, h3.symm⟩
                    · simp [hOpt] at hEval
              · split at hEval
                · cases hOpt3 : inp.optedIntoArt312_3 with
                  | none => simp [hOpt3] at hEval
                  | some b3 =>
                      cases b3
                      · simp [hOpt3] at hEval
                      · cases hOptN : inp.optedForNormalRegime with
                        | none => simp [hOpt3, hOptN] at hEval
                        | some bN =>
                            cases bN
                            · simp only [hOpt3, hOptN] at hEval
                              split at hEval
                              · cases hEval
                              · simp only [hgm0, extractVatFromGrossMargin, Rat.le_refl, ↓reduceIte] at hEval
                                injection hEval with hEq
                                injection hEq with h1 h2 h3 _ _ _ _
                                exact ⟨h1.symm, h2.symm, h3.symm⟩
                            · simp [hOpt3, hOptN] at hEval
                · cases hEval

/-- Universal `Art. 312(6),(10),(12)` invariant: whenever margin-scheme taxation applies, reseller input
    deduction is `false`, buyer VAT deduction is `false`, and separate invoice VAT display is `false`. -/
theorem art312_no_reseller_or_buyer_deduction (inp : Art312Input)
    (gm base vat : Rat) (rp : Nat) (rDed bDed sep : Bool)
    (hEval : evalArt312 inp = .value (.marginSchemeTaxed gm base vat rp rDed bDed sep)) :
    rDed = false ∧ bDed = false ∧ sep = false := by
  unfold evalArt312 at hEval
  split at hEval
  · cases hEval
  · split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · split at hEval
        · cases hEval
        · cases hR : evalStandardVatRatePct inp.supplyDate.day with
          | blocked _ => simp [hR] at hEval
          | ask _ _ _ => simp [hR] at hEval
          | value ratePct =>
              simp only [hR] at hEval
              split at hEval
              · cases hOpt : inp.optedForNormalRegime with
                | none => simp [hOpt] at hEval
                | some b =>
                    cases b
                    · simp only [hOpt] at hEval
                      split at hEval
                      · cases hEval
                      · injection hEval with hEq
                        injection hEq with _ _ _ _ h1 h2 h3
                        exact ⟨h1.symm, h2.symm, h3.symm⟩
                    · simp [hOpt] at hEval
              · split at hEval
                · cases hOpt3 : inp.optedIntoArt312_3 with
                  | none => simp [hOpt3] at hEval
                  | some b3 =>
                      cases b3
                      · simp [hOpt3] at hEval
                      · cases hOptN : inp.optedForNormalRegime with
                        | none => simp [hOpt3, hOptN] at hEval
                        | some bN =>
                            cases bN
                            · simp only [hOpt3, hOptN] at hEval
                              split at hEval
                              · cases hEval
                              · injection hEval with hEq
                                injection hEq with _ _ _ _ h1 h2 h3
                                exact ⟨h1.symm, h2.symm, h3.symm⟩
                            · simp [hOpt3, hOptN] at hEval
                · cases hEval

/-!
## 5. `Art. 313` Investment Gold & `Art. 331(2)(h)` Reverse Charge

Verbatim rules (`Art. 313(1)-(10)` & `Art. 331(1),(2)(h),(5),(6)`):
- `(1)(a)` Bars/wafers: accepted on bullion markets, purity `≥ 995/1000`, weight strictly `> 1 g` (`> 1000 mg`).
- `(1)(b)` Coins: purity `≥ 900/1000`, minted strictly after `1800`, legal tender (present or past) in country
  of origin, normal sale price `≤ 180%` of open-market gold value (`5 * salePrice ≤ 9 * marketValue`, `marketValue > 0`).
- `(3)`: Exempt WITHOUT general deduction right (except narrow statutory deductions in `(8)-(9)`).
- `(4)-(7)`: Irrevocable B2B option to tax (via notification):
  - `(4)`: producer/transformer may opt on ANY investment gold (bars or coins) supplied B2B;
  - `(5)`: regular industrial-gold supplier may opt ONLY on `(1)(a)` bars/wafers supplied B2B;
  - `(6)`: disclosed intermediary may opt if principal exercised option;
  - `(7)`: irrevocable (`nu pot reveni la regimul special`).
- `Art. 331(1),(2)(h),(5),(6)`: Domestic B2B supply of opted-in investment gold OR raw/semi-finished gold
  with purity `≥ 325/1000` between two Art. 316 VAT-registered persons -> **permanent reverse charge**
  (outside `Art. 331(6)` through 2030-12-31, which covers `c)-f)` and `i)-l)` only).
- `(10)`: Client-identification record retention = minimum 5 years from end of year of operation.
-/

def goldBarMinPurityPerThousand : Nat := 995
def goldBarMinWeightExclMg : Nat := 1000 -- strictly > 1000 mg (> 1 g)
def goldCoinMinPurityPerThousand : Nat := 900
def goldCoinMinMintYearExcl : Nat := 1800 -- strictly > 1800
def goldRawReverseChargeMinPurity : Nat := 325 -- Art. 331(2)(h)
def goldRecordRetentionYears : Nat := 5 -- Art. 313(10)

inductive GoldItemKind where
  | barOrWafer (purityPerThousand : Nat) (weightMg : Nat) (acceptedOnBullionMarkets : Bool)
  | goldCoin (purityPerThousand : Nat) (mintYear : Nat) (wasOrIsLegalTender : Bool)
      (normalSalePriceBani : Nat) (openMarketGoldValueBani : Nat)
  | rawOrSemiFinishedGold (purityPerThousand : Nat)
deriving DecidableEq, Repr

/-- Exact `Art. 313(1)` investment-gold qualification predicate. -/
def isInvestmentGold : GoldItemKind → Bool
  | .barOrWafer purity weightMg accepted =>
      accepted && decide (goldBarMinPurityPerThousand ≤ purity) &&
      decide (goldBarMinWeightExclMg < weightMg)
  | .goldCoin purity mintYear legalTender salePrice marketVal =>
      legalTender &&
      decide (goldCoinMinPurityPerThousand ≤ purity) &&
      decide (goldCoinMinMintYearExcl < mintYear) &&
      decide (0 < marketVal) &&
      decide (5 * salePrice ≤ 9 * marketVal)
  | .rawOrSemiFinishedGold _ => false

/-- `Art. 313(1)(a)` bar/wafer check (relevant for `Art. 313(5)` industrial-dealer option). -/
def isInvestmentGoldBar : GoldItemKind → Bool
  | g@(.barOrWafer _ _ _) => isInvestmentGold g
  | _ => false

inductive GoldSupplierKind where
  | producerOrTransformer
  | industrialGoldRegularSupplier
  | ordinaryDealer
  | disclosedIntermediary (principalOpted : Bool)
deriving DecidableEq, Repr

/-- Checks whether the supplier category may validly exercise the `Art. 313(4)-(6)` B2B option to tax
    for this specific investment-gold item. -/
def supplierMayOptToTaxGold (sup : GoldSupplierKind) (item : GoldItemKind) : Bool :=
  if !isInvestmentGold item then false
  else match sup with
    | .producerOrTransformer => true               -- Art. 313(4): bars OR coins
    | .industrialGoldRegularSupplier => isInvestmentGoldBar item -- Art. 313(5): bars/wafers ONLY
    | .ordinaryDealer => false
    | .disclosedIntermediary principalOpted => principalOpted    -- Art. 313(6)

/-- `Art. 313` + `Art. 331(2)(h)` input facts (zero default field values). -/
structure InvestmentGoldInput where
  supplyDate : CivilDate
  item : GoldItemKind
  supplierKind : GoldSupplierKind
  optionToTaxNotified : Option Bool
  buyerIsTaxablePerson : Option Bool
  isDomesticInRomania : Option Bool
  supplierVatRegArt316 : Option Bool
  buyerVatRegArt316 : Option Bool
  taxableBaseBani : Bani
deriving DecidableEq, Repr

inductive InvestmentGoldOutcome where
  | exemptInvestmentGold (generalDeductionAllowed : Bool)
  | taxedReverseChargeArt331_2h (supplierVatBani : Rat) (buyerSelfAssessedVatBani : Rat)
      (ratePct : Nat) (optionIrrevocable : Bool)
  | taxedNormalBySupplier (supplierVatBani : Rat) (ratePct : Nat) (optionIrrevocable : Bool)
  | nonInvestmentRawReverseChargeArt331_2h (supplierVatBani : Rat) (buyerSelfAssessedVatBani : Rat)
      (ratePct : Nat)
  | nonInvestmentNormalTax (supplierVatBani : Rat) (ratePct : Nat)
deriving DecidableEq, Repr

/-- Complete `Art. 313` & `Art. 331(2)(h)` investment-gold evaluator. -/
def evalInvestmentGold (inp : InvestmentGoldInput) : Verdict InvestmentGoldOutcome :=
  if !inp.supplyDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if isInvestmentGold inp.item then
    if !supplierMayOptToTaxGold inp.supplierKind inp.item then
      -- Art. 313(3): ordinary dealer (or industrial dealer selling coins) cannot opt -> exempt
      .value (.exemptInvestmentGold false)
    else
      -- Option to tax requires BOTH notification (Art. 313(7)) AND taxable buyer (Art. 313(4)-(5))
      match allOfFacts [(inp.optionToTaxNotified, fkArt313OptionNotified),
                        (inp.buyerIsTaxablePerson, fkArt313BuyerTaxable)] with
      | .blocked b => .blocked b
      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
      | .value false => .value (.exemptInvestmentGold false)
      | .value true =>
          match evalStandardVatRatePct inp.supplyDate.day with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value ratePct =>
              let vatDue : Rat := ratNonNeg (inp.taxableBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat))
              -- Art. 331(1),(2)(h),(5): domestic + both registered under Art. 316 -> reverse charge (permanent!)
              match allOfFacts [(inp.isDomesticInRomania, fkArt313Domestic),
                                (inp.supplierVatRegArt316, fkArt313VatReg316),
                                (inp.buyerVatRegArt316, fkArt313VatReg316)] with
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
              | .value true => .value (.taxedReverseChargeArt331_2h 0 vatDue ratePct true)
              | .value false => .value (.taxedNormalBySupplier vatDue ratePct true)
  else
    -- Not investment gold: check Art. 331(2)(h) raw/semi-finished gold >= 325/1000 reverse charge
    match evalStandardVatRatePct inp.supplyDate.day with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value ratePct =>
        let vatDue : Rat := ratNonNeg (inp.taxableBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat))
        match inp.item with
        | .rawOrSemiFinishedGold purity =>
            if goldRawReverseChargeMinPurity ≤ purity then
              match allOfFacts [(inp.isDomesticInRomania, fkArt313Domestic),
                                (inp.supplierVatRegArt316, fkArt313VatReg316),
                                (inp.buyerVatRegArt316, fkArt313VatReg316)] with
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
              | .value true => .value (.nonInvestmentRawReverseChargeArt331_2h 0 vatDue ratePct)
              | .value false => .value (.nonInvestmentNormalTax vatDue ratePct)
            else
              .value (.nonInvestmentNormalTax vatDue ratePct)
        | _ => .value (.nonInvestmentNormalTax vatDue ratePct)

/-- Specific input-VAT deduction exceptions on exempt investment-gold supplies (`Art. 313(8)-(9)`). -/
inductive Art313InputPurchaseKind where
  | investmentGoldFromOptedSupplier            -- Art. 313(8)(a)
  | goldImportedOrIcaForTransformation         -- Art. 313(8)(b)
  | servicesChangingFormWeightPurity           -- Art. 313(8)(c)
  | productionOrTransformationInputByProducer  -- Art. 313(9)
  | generalOverheadOrOtherInput                -- NOT deductible on exempt gold supply
deriving DecidableEq, Repr

def evalArt313SpecificInputDeduction (k : Art313InputPurchaseKind) (isProducerOrTransformer : Bool) : Bool :=
  match k with
  | .investmentGoldFromOptedSupplier => true
  | .goldImportedOrIcaForTransformation => true
  | .servicesChangingFormWeightPurity => true
  | .productionOrTransformationInputByProducer => isProducerOrTransformer
  | .generalOverheadOrOtherInput => false

/-- Universal `Art. 313(1)(a)` invariant: gold bars/wafers of `≤ 1 g` (`≤ 1000 mg`) are NEVER investment gold. -/
theorem gold_bar_1g_or_less_excluded (purity weightMg : Nat) (acc : Bool) (h : weightMg ≤ 1000) :
    isInvestmentGold (.barOrWafer purity weightMg acc) = false := by
  unfold isInvestmentGold goldBarMinWeightExclMg
  have : ¬ (1000 < weightMg) := by omega
  simp [this]

/-- Universal `Art. 313(1)(a)` invariant: gold bars/wafers with purity `< 995‰` are NEVER investment gold. -/
theorem gold_bar_below_995_excluded (purity weightMg : Nat) (acc : Bool) (h : purity < 995) :
    isInvestmentGold (.barOrWafer purity weightMg acc) = false := by
  unfold isInvestmentGold goldBarMinPurityPerThousand
  have : ¬ (995 ≤ purity) := by omega
  simp [this]

/-- Universal `Art. 313(1)(b)` invariant: gold coins minted in or before `1800` are NEVER investment gold. -/
theorem gold_coin_1800_or_earlier_excluded (purity mintYear : Nat) (lt : Bool) (sp mv : Nat)
    (h : mintYear ≤ 1800) :
    isInvestmentGold (.goldCoin purity mintYear lt sp mv) = false := by
  unfold isInvestmentGold goldCoinMinMintYearExcl
  have : ¬ (1800 < mintYear) := by omega
  simp [this]

/-- Universal `Art. 313(1)(b)` invariant: gold coins sold above `180%` of gold value are NEVER investment gold. -/
theorem gold_coin_over_80pct_premium_excluded (purity mintYear : Nat) (lt : Bool) (sp mv : Nat)
    (h : 9 * mv < 5 * sp) :
    isInvestmentGold (.goldCoin purity mintYear lt sp mv) = false := by
  unfold isInvestmentGold
  have : ¬ (5 * sp ≤ 9 * mv) := by omega
  simp [this]

/-- Universal `Art. 313(5)` invariant: a regular industrial-gold supplier can NEVER opt to tax gold coins. -/
theorem gold_industrial_supplier_cannot_opt_coins (p y : Nat) (lt : Bool) (sp mv : Nat) :
    supplierMayOptToTaxGold .industrialGoldRegularSupplier (.goldCoin p y lt sp mv) = false := by
  unfold supplierMayOptToTaxGold isInvestmentGoldBar
  split <;> rfl

/-- Universal `Art. 313(3)-(5)` invariant: any qualifying investment-gold supply to a non-taxable buyer (B2C)
    is ALWAYS exempt even if the supplier notified an option to tax! -/
theorem gold_b2c_always_exempt (inp : InvestmentGoldInput)
    (hValid : inp.supplyDate.valid = true)
    (hGold : isInvestmentGold inp.item = true)
    (hB2C : inp.buyerIsTaxablePerson = some false) :
    evalInvestmentGold inp = .value (.exemptInvestmentGold false) := by
  unfold evalInvestmentGold
  simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGold]
  split
  · rfl
  · unfold allOfFacts
    simp [hB2C]

/-!
## 6. `Arts. 314, 315, 315^1, 315^2, 315^3, 315^4` + `270(15)-(16)`, `275(2)-(6)`, `278^1`, `292^1`, `293(1)(d^1)`
##    EU OSS (Non-Union & Union), Farmers Flat-Rate Scheme, IOSS, Marketplaces & Import-VAT Deferral
-/

/-- Statutory thresholds and retention periods. -/
def ossMicroThresholdEurCents : Nat := 1000000    -- EUR 10,000.00 (Art. 278^1(1)(c))
def ossMicroThresholdRoBani : Nat := 4633700      -- 46,337.00 lei (Art. 278^1(5))
def iossConsignmentCapEurCents : Nat := 15000     -- EUR 150.00 (Art. 315^2(1), Art. 315^3(1), Art. 270(15))
def ossCorrectionWindowYears : Nat := 3           -- Arts. 314(9), 315(11), 315^2(21)
def ossRecordRetentionYears : Nat := 10           -- Arts. 314(13), 315(15), 315^2(26), 315^3(7)
def art278_1OptionLockInYears : Nat := 2          -- Art. 278^1(3)
def farmerIcaThresholdEurCents : Nat := 1000000   -- EUR 10,000.00 (Art. 315^1(9))
def farmerOptNormalLockInYears : Nat := 2         -- Art. 315^1(15)

/-- `Art. 315^4(1)-(2)`: Annual RON equivalent of `EUR 150` using the Oct 1st working-day exchange rate,
    rounded HALF-UP to whole leu (`>= 50 bani` rounds up, `< 50 bani` rounds down). -/
def art315_4Eur150InRonBani (oct1Rate : BnrRate) : Bani :=
  let exactBani : Rat := (150 : Rat) * (oct1Rate.ron4 : Rat) / (100 : Rat)
  roundHalfUpRat exactBani

/-- `Arts. 314(7),(7^1)` & `315(6),(6^1)` quarterly OSS filing & payment deadline:
    last calendar day of the month following the end of calendar quarter `q ∈ {1, 2, 3, 4}`,
    even if that day is a non-working day. -/
def ossQuarterlyDeadline (year : Int) (quarter : Nat) : Option CivilDate :=
  match quarter with
  | 1 => some { y := year, m := 4, d := 30 }
  | 2 => some { y := year, m := 7, d := 31 }
  | 3 => some { y := year, m := 10, d := 31 }
  | 4 => some { y := year + 1, m := 1, d := 31 }
  | _ => none

/-- `Art. 315^2(18),(18^1),(23)` monthly IOSS filing & payment deadline:
    last calendar day of the month following reporting calendar month `m ∈ 1..12`,
    even if that day is a non-working day (handles leap-year Feb 29). -/
def iossMonthlyDeadline (year : Int) (month : Nat) : Option CivilDate :=
  if month = 0 || 12 < month then none
  else if month < 12 then
    let nm := month + 1
    some { y := year, m := nm, d := daysInMonth year nm }
  else
    some { y := year + 1, m := 1, d := 31 }

/-- `Art. 315^3(5)-(6)` monthly import-VAT deferral declaration & payment deadline:
    the **16th day** of the month following reporting calendar month `m ∈ 1..12`. -/
def importDeferralMonthlyDeadline (year : Int) (month : Nat) : Option CivilDate :=
  if month = 0 || 12 < month then none
  else if month < 12 then
    some { y := year, m := month + 1, d := 16 }
  else
    some { y := year + 1, m := 1, d := 16 }

private theorem ymd_lt_of_day_lt (y : Int) (m d1 d2 : Nat) (h : d1 < d2) :
    ymd y m d1 < ymd y m d2 := by
  unfold ymd
  dsimp only
  have hd : (d1 : Int) < (d2 : Int) := Int.ofNat_lt.mpr h
  exact Int.sub_lt_sub_right
    (Int.add_lt_add_left
      (Int.add_lt_add_left
        (Int.sub_lt_sub_right (Int.add_lt_add_left hd _) 1) _) _) 719468

/-- Universal deadline invariant: for every year and valid month `1..12`, the `Art. 315^3(6)`
    import-VAT deferral deadline (16th) is strictly earlier than the `Art. 315^2(18)` IOSS deadline (month-end). -/
theorem importDeferral_deadline_strictly_before_ioss (year : Int) (month : Nat)
    (hLo : 1 ≤ month) (hHi : month ≤ 12) :
    ∃ dDef dIoss,
      importDeferralMonthlyDeadline year month = some dDef ∧
      iossMonthlyDeadline year month = some dIoss ∧
      dDef.day < dIoss.day := by
  have hbad : (month = 0 || 12 < month) = false := by
    have h1 : ¬ (month = 0) := by omega
    have h2 : ¬ (12 < month) := by omega
    simp [h1, h2]
  unfold importDeferralMonthlyDeadline iossMonthlyDeadline
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  by_cases h12 : month < 12
  · simp only [h12, ↓reduceIte]
    refine ⟨{ y := year, m := month + 1, d := 16 },
            { y := year, m := month + 1, d := daysInMonth year (month + 1) },
            rfl, rfl, ?_⟩
    have hdays : 16 < daysInMonth year (month + 1) := by
      unfold daysInMonth
      have hcases : month + 1 = 2 ∨ month + 1 = 3 ∨ month + 1 = 4 ∨ month + 1 = 5 ∨
                    month + 1 = 6 ∨ month + 1 = 7 ∨ month + 1 = 8 ∨ month + 1 = 9 ∨
                    month + 1 = 10 ∨ month + 1 = 11 ∨ month + 1 = 12 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
      split <;> omega
    exact ymd_lt_of_day_lt year (month + 1) 16 (daysInMonth year (month + 1)) hdays
  · simp only [h12, ↓reduceIte]
    refine ⟨{ y := year + 1, m := 1, d := 16 }, { y := year + 1, m := 1, d := 31 }, rfl, rfl, ?_⟩
    exact ymd_lt_of_day_lt (year + 1) 1 16 31 (by omega)

/-! ### 6A. `Art. 278^1` EU Micro-Threshold (`EUR 10,000` / `46,337 lei`) -/

inductive EuTurnoverAmount where
  | eurCents (amount : Nat)
  | roBani (amount : Nat)
deriving DecidableEq, Repr

def EuTurnoverAmount.withinMicroThreshold : EuTurnoverAmount → Bool
  | .eurCents n => decide (n ≤ ossMicroThresholdEurCents)
  | .roBani n   => decide (n ≤ ossMicroThresholdRoBani)

/-- `Art. 278^1` EU cross-border B2C TBE/distance-sales threshold input (zero defaults). -/
structure EuMicroThresholdInput where
  operationDate : CivilDate
  establishedSingleEuMs : Option Bool
  customerInOtherEuMsNonTaxable : Option Bool
  optedIntoDestinationRule : Option Bool
  priorYearTurnover : Option EuTurnoverAmount
  currentYearTurnoverInclTxn : Option EuTurnoverAmount
deriving DecidableEq, Repr

inductive EuMicroThresholdOutcome where
  | originStateTaxationArt278_1
  | destinationStateOrUnionOssRequired
deriving DecidableEq, Repr

/-- `Art. 278^1(1)-(3),(5)` evaluator: origin-state taxation applies ONLY if all cumulative conditions hold
    (single EU MS, B2C to other EU MS, no opt-in, both prior and current year `≤ EUR 10,000` / `46,337 lei`). -/
def evalEuMicroThreshold (inp : EuMicroThresholdInput) : Verdict EuMicroThresholdOutcome :=
  if !inp.operationDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.operationDate.day < euEcommercePackageStartDay then
    .blocked (.missing [.historicalText 27801 1])
  else
    let priorOk : Option Bool := inp.priorYearTurnover.map EuTurnoverAmount.withinMicroThreshold
    let currOk : Option Bool := inp.currentYearTurnoverInclTxn.map EuTurnoverAmount.withinMicroThreshold
    let notOpted : Option Bool := inp.optedIntoDestinationRule.map (!·)
    match allOfFacts [(inp.establishedSingleEuMs, fkArt278_1MicroFacts),
                      (inp.customerInOtherEuMsNonTaxable, fkArt278_1MicroFacts),
                      (notOpted, fkArt278_1MicroFacts),
                      (priorOk, fkArt278_1MicroFacts),
                      (currOk, fkArt278_1MicroFacts)] with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value true => .value .originStateTaxationArt278_1
    | .value false => .value .destinationStateOrUnionOssRequired

/-! ### 6B. `Art. 270(15)-(16)`, `Art. 275(6)` & `Art. 292^1` Deemed-Supplier Electronic Interfaces -/

inductive MarketplaceSupplyFlow where
  | importedDistanceSale (consignmentIntrinsicEurCents : Nat) (isExcisable : Bool)
  | intraEuOrDomesticSupply (underlyingSellerEstablishedInEU : Option Bool) (buyerIsNonTaxable : Option Bool)
deriving DecidableEq, Repr

/-- Deemed-supplier marketplace input (zero defaults). -/
structure DeemedSupplierInput where
  operationDate : CivilDate
  facilitatedByElectronicInterface : Bool
  flow : MarketplaceSupplyFlow
deriving DecidableEq, Repr

inductive DeemedSupplierOutcome where
  | notDeemedSupplier
  | deemedSupplierArt270_15Import (iossEligible : Bool) (transportAttributedToB2C : Bool)
  | deemedSupplierArt270_16Eu (b2bLegExemptArt292_1 : Bool) (unionOssEligible : Bool)
      (transportAttributedToB2C : Bool)
deriving DecidableEq, Repr

/-- `Art. 270(15)-(16)` + `Art. 275(6)` + `Art. 292^1` deemed-supplier marketplace evaluator. -/
def evalDeemedSupplier (inp : DeemedSupplierInput) : Verdict DeemedSupplierOutcome :=
  if !inp.operationDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.operationDate.day < euEcommercePackageStartDay then
    .blocked (.missing [.historicalText 270 15])
  else if !inp.facilitatedByElectronicInterface then
    .value .notDeemedSupplier
  else
    match inp.flow with
    | .importedDistanceSale valCents isExcisable =>
        if valCents ≤ iossConsignmentCapEurCents then
          -- Art. 270(15) + Art. 275(6): deemed supplier; IOSS eligible iff non-excisable (Art. 315^2(1))
          .value (.deemedSupplierArt270_15Import (!isExcisable) true)
        else
          .value .notDeemedSupplier
    | .intraEuOrDomesticSupply sellerInEU buyerNonTax =>
        let sellerNonEU : Option Bool := sellerInEU.map (!·)
        match allOfFacts [(sellerNonEU, fkArt270Marketplace),
                          (buyerNonTax, fkArt270Marketplace)] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value true =>
            -- Art. 270(16) + Art. 292^1 + Art. 315(2)(b) + Art. 275(6)
            .value (.deemedSupplierArt270_16Eu true true true)
        | .value false => .value .notDeemedSupplier

/-! ### 6C. `Art. 314` Non-Union OSS & `Art. 315` Union OSS -/

/-- `Art. 314` Non-Union OSS input (zero defaults). -/
structure NonUnionOssInput where
  supplyDate : CivilDate
  supplierHasSeatOrFixedEstInEU : Option Bool
  isServiceToNonTaxableInEU : Option Bool
  reportingYear : Int
  reportingQuarter : Nat
deriving DecidableEq, Repr

inductive NonUnionOssOutcome where
  | ineligible
  | eligible (filingPaymentDeadline : CivilDate) (nilReturnMandatory : Bool)
      (fiscalRepRequired : Bool) (correctionWindowYears : Nat) (recordRetentionYears : Nat)
deriving DecidableEq, Repr

/-- `Art. 314` Non-Union OSS evaluator. -/
def evalNonUnionOss (inp : NonUnionOssInput) : Verdict NonUnionOssOutcome :=
  if !inp.supplyDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.day < euEcommercePackageStartDay then
    .blocked (.missing [.historicalText 314 2])
  else
    match ossQuarterlyDeadline inp.reportingYear inp.reportingQuarter with
    | none => .blocked (.outOfScope BlockId.invalidQuarter)
    | some dl =>
        let nonEuEst : Option Bool := inp.supplierHasSeatOrFixedEstInEU.map (!·)
        match allOfFacts [(nonEuEst, fkArt314NonEuStatus),
                          (inp.isServiceToNonTaxableInEU, fkArt314NonEuStatus)] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value false => .value .ineligible
        | .value true =>
            -- Art. 314(4),(7),(9),(13): no fiscal rep, nil return mandatory, 3y corrections, 10y records
            .value (.eligible dl true false ossCorrectionWindowYears ossRecordRetentionYears)

inductive UnionOssSupplyKind where
  | intraEuDistanceSaleOfGoods (isArt312MarginSchemeGood : Bool)
  | domesticSupplyByDeemedSupplierArt270_16
  | crossBorderB2CServiceNonEstInConsumptionMs
deriving DecidableEq, Repr

/-- `Art. 315` Union OSS input (zero defaults). -/
structure UnionOssInput where
  supplyDate : CivilDate
  supplyKind : UnionOssSupplyKind
  usesArt310_1SmeExemptionInConsumptionMs : Option Bool
  reportingYear : Int
  reportingQuarter : Nat
deriving DecidableEq, Repr

inductive UnionOssOutcome where
  | excludedArt275_5MarginSchemeGoods
  | excludedArt315_2_1SmeExemption
  | eligible (filingPaymentDeadline : CivilDate) (nilReturnMandatory : Bool)
      (correctionWindowYears : Nat) (recordRetentionYears : Nat)
deriving DecidableEq, Repr

/-- `Art. 315` Union OSS evaluator (respecting `Art. 275(5)` Art. 312 exclusion & `Art. 315(2^1)` SME exclusion). -/
def evalUnionOss (inp : UnionOssInput) : Verdict UnionOssOutcome :=
  if !inp.supplyDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.day < euEcommercePackageStartDay then
    .blocked (.missing [.historicalText 315 2])
  else
    match ossQuarterlyDeadline inp.reportingYear inp.reportingQuarter with
    | none => .blocked (.outOfScope BlockId.invalidQuarter)
    | some dl =>
        match inp.supplyKind with
        | .intraEuDistanceSaleOfGoods true =>
            -- Art. 275(5): Art. 312 margin-scheme goods excluded from distance-sales rules
            .value .excludedArt275_5MarginSchemeGoods
        | _ =>
            match inp.usesArt310_1SmeExemptionInConsumptionMs with
            | none => .blocked (.missing [fkArt315UnionOssFacts])
            | some true => .value .excludedArt315_2_1SmeExemption
            | some false =>
                .value (.eligible dl true ossCorrectionWindowYears ossRecordRetentionYears)

/-! ### 6D. `Art. 315^1` Special Flat-Rate Scheme for Farmers (`Regimul special pentru agricultori`) -/

inductive FarmerLegalForm where
  | naturalPerson
  | pfa
  | intreprindereIndividuala
  | intreprindereFamiliala
  | corporateEntitySrlSa
deriving DecidableEq, Repr

def FarmerLegalForm.isEligibleArt315_1 : FarmerLegalForm → Bool
  | .naturalPerson => true
  | .pfa => true
  | .intreprindereIndividuala => true
  | .intreprindereFamiliala => true
  | .corporateEntitySrlSa => false

/-- `Art. 315^1(2)` exact flat-rate compensation percentage: `1%` (2017), `4%` (2018), `8%` (from 2019). -/
def farmerFlatRatePct (year : Int) : Option Nat :=
  if year < 2017 then none
  else if year = 2017 then some 1
  else if year = 2018 then some 4
  else some 8

/-- `Art. 315^1` farmers scheme input (zero defaults). -/
structure FarmerSchemeInput where
  supplyDate : CivilDate
  legalForm : FarmerLegalForm
  establishedInRomania : Option Bool
  otherActivitiesBelowArt310Threshold : Option Bool
  buyerIsEligibleTaxablePerson : Option Bool
  netPriceBani : Bani
deriving DecidableEq, Repr

inductive FarmerSchemeOutcome where
  | ineligibleForFarmerScheme
  | farmerSchemeNoFlatRateCompensation (farmerCollectsVat : Bool) (farmerDeductsInputVat : Bool)
  | farmerSchemeFlatRateApplied
      (flatRatePct : Nat)
      (compensationBani : Rat)
      (farmerCollectsVat : Bool)
      (farmerDeductsInputVat : Bool)
      (buyerCanDeductCompensation : Bool)
deriving DecidableEq, Repr

/-- `Art. 315^1` Farmers special flat-rate scheme evaluator. -/
def evalFarmerFlatRateScheme (inp : FarmerSchemeInput) : Verdict FarmerSchemeOutcome :=
  if !inp.supplyDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else
    match farmerFlatRatePct inp.supplyDate.y with
    | none => .blocked (.missing [.historicalText 31501 2])
    | some pct =>
        if !inp.legalForm.isEligibleArt315_1 then
          .value .ineligibleForFarmerScheme
        else
          match allOfFacts [(inp.establishedInRomania, fkArt315_1FarmerFacts),
                            (inp.otherActivitiesBelowArt310Threshold, fkArt315_1FarmerFacts)] with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value false => .value .ineligibleForFarmerScheme
          | .value true =>
              match inp.buyerIsEligibleTaxablePerson with
              | none => .blocked (.missing [fkArt315_1FarmerFacts])
              | some false => .value (.farmerSchemeNoFlatRateCompensation false false)
              | some true =>
                  let comp : Rat := ratNonNeg (inp.netPriceBani : Rat) * ((pct : Rat) / (100 : Rat))
                  -- Art. 315^1(4)(a)-(b): no VAT collection, no input deduction; Art. 315^1(17): buyer deducts
                  .value (.farmerSchemeFlatRateApplied pct comp false false true)

/-! ### 6E. `Art. 315^2` IOSS (`<= EUR 150`) & `Art. 293(1)(d^1)` Import Exemption -/

inductive IossSupplierRoute where
  | establishedInEU                                    -- Art. 315^2(2)(a)
  | representedByEuIntermediary (intermediaryCount : Nat) -- Art. 315^2(2)(b) & (4): exactly 1 intermediary!
  | thirdCountryWithMutualAssistance                   -- Art. 315^2(2)(c)
  | nonEuWithoutIntermediaryOrAgreement                -- ineligible
deriving DecidableEq, Repr

def IossSupplierRoute.isEligible : IossSupplierRoute → Bool
  | .establishedInEU => true
  | .representedByEuIntermediary cnt => decide (cnt == 1)
  | .thirdCountryWithMutualAssistance => true
  | .nonEuWithoutIntermediaryOrAgreement => false

/-- `Art. 315^2` IOSS input (zero defaults). -/
structure IossInput where
  paymentAcceptedDate : CivilDate
  supplierRoute : IossSupplierRoute
  consignmentIntrinsicEurCents : Nat
  isExcisableGood : Bool
  validIossIdProvidedToCustoms : Option Bool
  reportingYear : Int
  reportingMonth : Nat
deriving DecidableEq, Repr

inductive IossOutcome where
  | excludedOverEur150Cap
  | excludedExcisableGoods
  | ineligibleSupplierOrMultipleIntermediaries
  | iossApplied
      (customsImportExemptArt293_1d1 : Bool)
      (filingPaymentDeadline : CivilDate)
      (nilReturnMandatory : Bool)
      (correctionWindowYears : Nat)
      (recordRetentionYears : Nat)
deriving DecidableEq, Repr

/-- `Art. 315^2` & `Art. 293(1)(d^1)` IOSS evaluator. -/
def evalIoss (inp : IossInput) : Verdict IossOutcome :=
  if !inp.paymentAcceptedDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.paymentAcceptedDate.day < euEcommercePackageStartDay then
    .blocked (.missing [.historicalText 31502 1])
  else if inp.isExcisableGood then
    .value .excludedExcisableGoods
  else if iossConsignmentCapEurCents < inp.consignmentIntrinsicEurCents then
    .value .excludedOverEur150Cap
  else if !inp.supplierRoute.isEligible then
    .value .ineligibleSupplierOrMultipleIntermediaries
  else
    match iossMonthlyDeadline inp.reportingYear inp.reportingMonth with
    | none => .blocked (.outOfScope BlockId.invalidMonth)
    | some dl =>
        match inp.validIossIdProvidedToCustoms with
        | none => .blocked (.missing [fkArt315_2IossFacts])
        | some hasId =>
            .value (.iossApplied hasId dl true ossCorrectionWindowYears ossRecordRetentionYears)

/-! ### 6F. `Art. 315^3` Special Import-VAT Deferral Mechanism (Postal/Courier `<= EUR 150`, 16th-day payment) -/

/-- `Art. 315^3` import-VAT deferral input (zero defaults). -/
structure ImportVatDeferralInput where
  importDate : CivilDate
  consignmentIntrinsicEurCents : Nat
  isExcisableGood : Bool
  iossUsed : Bool
  transportEndsInRomania : Option Bool
  customsAuthorizedWithGuarantee : Option Bool
  customsValueBaseBani : Bani
  reportingYear : Int
  reportingMonth : Nat
deriving DecidableEq, Repr

inductive ImportVatDeferralOutcome where
  | ineligibleExcisableOrOverEur150
  | ineligibleIossAlreadyUsed
  | ineligibleNotEndingInRoOrUnauthorized
  | deferralApplied
      (mandatoryStandardRatePct : Nat)
      (importVatCollectedBani : Rat)
      (declarationPaymentDeadline : CivilDate)
      (recordRetentionYears : Nat)
deriving DecidableEq, Repr

/-- `Art. 315^3(1)-(7)` import-VAT deferral evaluator:
    - Applies ONLY if non-excisable, `≤ EUR 150`, IOSS NOT used, transport ends in Romania, customs authorized
      with guarantee.
    - Mandatory STANDARD VAT rate (`Art. 315^3(4)`: derogates from reduced rates `Art. 291(2),(3)`!).
    - Monthly declaration & payment due **16th day of following month** (`Art. 315^3(6)`). -/
def evalImportVatDeferral (inp : ImportVatDeferralInput) : Verdict ImportVatDeferralOutcome :=
  if !inp.importDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.importDate.day < euEcommercePackageStartDay then
    .blocked (.missing [.historicalText 31503 1])
  else if inp.isExcisableGood || iossConsignmentCapEurCents < inp.consignmentIntrinsicEurCents then
    .value .ineligibleExcisableOrOverEur150
  else if inp.iossUsed then
    .value .ineligibleIossAlreadyUsed
  else
    match importDeferralMonthlyDeadline inp.reportingYear inp.reportingMonth with
    | none => .blocked (.outOfScope BlockId.invalidMonth)
    | some dl =>
        match allOfFacts [(inp.transportEndsInRomania, fkArt315_3DeferralFacts),
                          (inp.customsAuthorizedWithGuarantee, fkArt315_3DeferralFacts)] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value false => .value .ineligibleNotEndingInRoOrUnauthorized
        | .value true =>
            match evalStandardVatRatePct inp.importDate.day with
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
            | .value ratePct =>
                let vatDue : Rat := ratNonNeg (inp.customsValueBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat))
                .value (.deferralApplied ratePct vatDue dl ossRecordRetentionYears)

/-- Universal `Art. 315^2(1)` invariant: consignments strictly above `EUR 150` (`> 15000` euro-cents)
    are NEVER eligible for IOSS. -/
theorem ioss_over_150_excluded (inp : IossInput)
    (hValid : inp.paymentAcceptedDate.valid = true)
    (hDate : euEcommercePackageStartDay ≤ inp.paymentAcceptedDate.day)
    (hNotExc : inp.isExcisableGood = false)
    (hOver : iossConsignmentCapEurCents < inp.consignmentIntrinsicEurCents) :
    evalIoss inp = .value .excludedOverEur150Cap := by
  unfold evalIoss
  have hnotLt : ¬ (inp.paymentAcceptedDate.day < euEcommercePackageStartDay) := Int.not_lt.mpr hDate
  simp [hValid, hnotLt, hNotExc, hOver]

/-- Universal `Art. 315^2(4)` invariant: naming 2 or more intermediaries disqualifies IOSS. -/
theorem ioss_multiple_intermediaries_disqualified (cnt : Nat) (h : 2 ≤ cnt) :
    (IossSupplierRoute.representedByEuIntermediary cnt).isEligible = false := by
  unfold IossSupplierRoute.isEligible
  have : ¬ (cnt = 1) := by omega
  simp [this]

/-- Universal `Art. 315^3(1)` invariant: IOSS and `Art. 315^3` import-VAT deferral are mutually exclusive. -/
theorem importDeferral_excludes_ioss (inp : ImportVatDeferralInput)
    (hValid : inp.importDate.valid = true)
    (hDate : euEcommercePackageStartDay ≤ inp.importDate.day)
    (hNotExc : inp.isExcisableGood = false)
    (hCap : inp.consignmentIntrinsicEurCents ≤ iossConsignmentCapEurCents)
    (hIoss : inp.iossUsed = true) :
    evalImportVatDeferral inp = .value .ineligibleIossAlreadyUsed := by
  unfold evalImportVatDeferral
  have hnotLt : ¬ (inp.importDate.day < euEcommercePackageStartDay) := Int.not_lt.mpr hDate
  have hnotOver : ¬ (iossConsignmentCapEurCents < inp.consignmentIntrinsicEurCents) := by omega
  simp [hValid, hnotLt, hNotExc, hnotOver, hIoss]

/-- Universal `Art. 315^1(4)` invariant: a farmer under the special flat-rate scheme NEVER collects VAT
    and NEVER deducts input VAT. -/
theorem farmer_scheme_no_vat_collection_or_input_deduction (inp : FarmerSchemeInput)
    (pct : Nat) (comp : Rat) (collects deducts buyerDed : Bool)
    (h : evalFarmerFlatRateScheme inp =
      .value (.farmerSchemeFlatRateApplied pct comp collects deducts buyerDed)) :
    collects = false ∧ deducts = false ∧ buyerDed = true := by
  unfold evalFarmerFlatRateScheme at h
  split at h
  · cases h
  · cases hPct : farmerFlatRatePct inp.supplyDate.y with
    | none => simp [hPct] at h
    | some p =>
        simp only [hPct] at h
        split at h
        · cases h
        · cases hAll : allOfFacts [(inp.establishedInRomania, fkArt315_1FarmerFacts),
                                   (inp.otherActivitiesBelowArt310Threshold, fkArt315_1FarmerFacts)] with
          | blocked _ => simp [hAll] at h
          | ask _ _ _ => simp [hAll] at h
          | value ok =>
              cases ok
              · simp [hAll] at h
              · simp only [hAll] at h
                cases hBuy : inp.buyerIsEligibleTaxablePerson with
                | none => simp [hBuy] at h
                | some b =>
                    cases b
                    · simp [hBuy] at h
                    · simp only [hBuy] at h
                      injection h with hEq
                      injection hEq with _ _ h1 h2 h3
                      exact ⟨h1.symm, h2.symm, h3.symm⟩

/-!
## 7. `Art. 269(9)` VAT Fiscal Group (`Grup fiscal unic`)

Verbatim `Art. 269(9)` & implementing norm rules (`HG 1/2016 Titlul VII pct. 5`):
- Group of at least 2 legally independent taxable persons established in Romania closely bound
  financially, economically, and organizationally (`relatii stranse din punct de vedere organizatoric,
  financiar si economic`), sharing the same VAT fiscal period and not belonging to another VAT group.
- Minimum duration: **2 years** (voluntary exit before 2 years is disallowed unless statutory links cease).
- HG 1/2016 VII point 5(15) preserves ordinary taxation for supplies between members.
  Consolidation of balances does not waive output VAT on a taxable supply.
- Joint and several liability (`raspundere solidara`): every group member is jointly and severally liable
  for the full VAT liability of the VAT group.
-/

def vatGroupMinMembers : Nat := 2
def vatGroupMinDurationYears : Nat := 2

/-- `Art. 269(9)` VAT fiscal group formation facts (zero defaults). -/
structure VatGroupFormationInput where
  formationDate : CivilDate
  memberCount : Nat
  allTaxablePersons : Option Bool
  allEstablishedInRO : Option Bool
  allLegallyIndependent : Option Bool
  closelyLinkedFinancial : Option Bool
  closelyLinkedEconomic : Option Bool
  closelyLinkedOrganizational : Option Bool
  sameFiscalPeriod : Option Bool
  anyMemberAlreadyInOtherGroup : Option Bool
deriving DecidableEq, Repr

/-- `Art. 269(9)` VAT fiscal group eligibility evaluator (short-circuits on `< 2` members or any `some false`). -/
def evalVatGroupEligibility (inp : VatGroupFormationInput) : Verdict Bool :=
  if !inp.formationDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.formationDate.day < codeInForceDay then
    .blocked (.missing [.historicalText 269 9])
  else if inp.memberCount < vatGroupMinMembers then
    .value false
  else
    let noneInOtherGroup : Option Bool := inp.anyMemberAlreadyInOtherGroup.map (!·)
    allOfFacts [
      (inp.allTaxablePersons, fkArt269GroupMember),
      (inp.allEstablishedInRO, fkArt269GroupMember),
      (inp.allLegallyIndependent, fkArt269GroupMember),
      (inp.closelyLinkedFinancial, fkArt269GroupMember),
      (inp.closelyLinkedEconomic, fkArt269GroupMember),
      (inp.closelyLinkedOrganizational, fkArt269GroupMember),
      (inp.sameFiscalPeriod, fkArt269GroupMember),
      (noneInOtherGroup, fkArt269GroupMember)
    ]

/-- `Art. 269(9)` 2-year minimum commitment: voluntary exit is allowed only after `≥ 2` years
    or if the mandatory statutory links cease to hold. -/
def vatGroupCanExit (elapsedYears : Nat) (statutoryLinksStillHold : Bool) : Bool :=
  !statutoryLinksStillHold || decide (vatGroupMinDurationYears ≤ elapsedYears)

inductive VatGroupSupplyOutcome where
  | taxable (vatDueBani : Rat)
deriving DecidableEq, Repr

/-- On an otherwise taxable supply, group membership does not alter the applicable rate. -/
def evalVatGroupSupply (_supplierGroupId _recipientGroupId : Option Nat)
    (netBaseBani : Bani) (ratePct : Nat) : VatGroupSupplyOutcome :=
  .taxable (ratNonNeg (netBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat)))

/-- `Art. 269(9)` joint and several liability: every group member is liable for the full group VAT debt. -/
def vatGroupMemberJointLiability (isGroupMember : Bool) (groupTotalVatDueBani : Bani) : Bani :=
  if isGroupMember then groupTotalVatDueBani else 0

/-- Universal `Art. 269(9)` invariant: fewer than 2 members ALWAYS disqualifies VAT group formation. -/
theorem vatGroup_requires_two_members (inp : VatGroupFormationInput)
    (hValid : inp.formationDate.valid = true)
    (hDate : codeInForceDay ≤ inp.formationDate.day)
    (hFew : inp.memberCount < 2) :
    evalVatGroupEligibility inp = .value false := by
  unfold evalVatGroupEligibility vatGroupMinMembers
  have hnotLt : ¬ (inp.formationDate.day < codeInForceDay) := Int.not_lt.mpr hDate
  simp [hValid, hnotLt, hFew]

/-- Universal `Art. 269(9)` invariant: voluntary exit before 2 years while links still hold is ALWAYS disallowed. -/
theorem vatGroup_exit_blocked_under_two_years (elapsed : Nat) (h : elapsed < 2) :
    vatGroupCanExit elapsed true = false := by
  unfold vatGroupCanExit vatGroupMinDurationYears
  have : ¬ (2 ≤ elapsed) := by omega
  simp [this]

/-- HG VII point 5(15): the same taxable supply bears the same VAT inside and outside the group. -/
theorem vatGroup_intra_supply_taxed_normally (gid : Nat) (base : Bani) (ratePct : Nat) :
    evalVatGroupSupply (some gid) (some gid) base ratePct =
      evalVatGroupSupply (some gid) none base ratePct := by
  rfl

/-- Universal `Art. 269(9)` invariant: joint liability of any member equals the entire group VAT liability. -/
theorem vatGroup_joint_liability_full (debt : Bani) :
    vatGroupMemberJointLiability true debt = debt ∧
    vatGroupMemberJointLiability false debt = 0 := by
  exact ⟨rfl, rfl⟩

/-!
## 8. `Art. 305` Capital-Goods Adjustments (`Ajustarea taxei deductibile in cazul bunurilor de capital`)

Verbatim rules (`Art. 305(1)-(8)`):
- `(1)(a),(c),(d)` & `(2)`:
  - Movable fixed assets: **5-year** adjustment period (`1/5` annual);
  - Immovable goods (acquired or constructed, whether booked as fixed assets or inventory): **20-year** period (`1/20` annual);
  - Immovable transformations/modernizations (incl. by lessee): **20-year** period iff `postModValue > 0`
    and `modValue ≥ 20%` of `postModValue` (`postModValue ≤ 5 * modValue`), excluding repairs/maintenance;
  - Reusable packaging (`lit. c)`): EXCLUDED (not capital goods -> `0` years).
- `(3)`: Adjustment period begins January 1 of the acquisition/manufacture/reception/first-use year.
- `(4)-(5)`:
  - `(4)(a),(5)(a)`: Annual `-1/5` or `-1/20` change of use (EXCEPT Art. 298 50%-limited vehicles for non-economic use!),
    with **one-shot remaining-period adjustment** (`-rem/n`) on transition to Art. 310 SME exemption or Art. 292 exempt sale!
  - `(4)(b),(5)(b)`: Annual pro-rata delta adjustment `(1/n) * (currPct - initPct) / 100`.
  - `(4)(c),(5)(c)`: Annual `+1/5` or `+1/20` positive recovery of initially non-deducted VAT, with
    **one-shot remaining-period adjustment** (`+rem/n`) on transition from Art. 310 SME exemption to normal regime
    or taxable sale — **capped at output VAT collected on a taxable sale** (`(4)(c)` second sentence)!
  - `(4)(d),(5)(d)`: One-shot remaining-period cancellation adjustment (`-rem/n`) when asset ceases to exist,
    EXCEPT 4 statutory exclusions (`0` adjustment): (1) taxable supply/self-supply, (2) proven loss/destruction/theft,
    (3) Art. 270(8) transfer of going concern, (4) scrapping (`casare`)!
- `(8)`: Capital-goods register retention = adjustment period + **5 years** (`10` yrs movable, `25` yrs immovable).
-/

inductive CapitalAssetClass where
  | movable5Yr
  | immovable20Yr
  | immovableModernization (modValueBani : Nat) (postModTotalValueBani : Nat)
  | repairOrMaintenance
  | reusablePackaging
deriving DecidableEq, Repr

/-- `Art. 305(1)(a),(2)(b)`: modernization qualifies as a 20-year capital good iff `post > 0` and `mod ≥ 20% * post`. -/
def isQualifyingModernization (modValueBani postModTotalValueBani : Nat) : Bool :=
  decide (0 < postModTotalValueBani) && decide (postModTotalValueBani ≤ 5 * modValueBani)

/-- `Art. 305(1)-(2)` adjustment period in calendar years (`5`, `20`, or `0` if excluded). -/
def capitalAssetPeriodYears : CapitalAssetClass → Nat
  | .movable5Yr => 5
  | .immovable20Yr => 20
  | .immovableModernization modVal postVal =>
      if isQualifyingModernization modVal postVal then 20 else 0
  | .repairOrMaintenance => 0
  | .reusablePackaging => 0

/-- `Art. 305(8)` capital-goods register retention period: adjustment period + 5 years (`0` if non-capital). -/
def capitalAssetRetentionYears (c : CapitalAssetClass) : Nat :=
  let n := capitalAssetPeriodYears c
  if n = 0 then 0 else n + 5

/-- `Art. 305(3),(5)`: remaining years in the adjustment period (including `eventYear` itself). -/
def remainingAdjustmentYears (startYear eventYear periodYears : Nat) : Nat :=
  if eventYear < startYear then 0
  else
    let elapsed := eventYear - startYear
    if periodYears ≤ elapsed then 0
    else periodYears - elapsed

inductive Art305EventKind where
  | annualChangeToNonEconomic (isArt298Vehicle50Pct : Bool)
  | annualChangeToExemptUse
  | annualProRataDelta (initialProRataPct : Nat) (currentProRataPct : Nat)
  | annualPositiveChangeToTaxableUse
  | oneShotTransitionToSmeArt310
  | oneShotExemptSaleArt292
  | oneShotTransitionFromSmeArt310
  | oneShotTaxableSaleRecovery (collectedSaleVatBani : Option Bani)
  | oneShotCessationUnexcused
  | cessationTaxableSupply
  | cessationProvenLossDestructionTheft
  | cessationTransferGoingConcernArt270_8
  | cessationScrapping
deriving DecidableEq, Repr

/-- `Art. 305` capital-goods adjustment input (zero default field values). -/
structure Art305Input where
  eventDate : CivilDate
  asset : CapitalAssetClass
  startYear : Nat
  relevantInitialVatBani : Bani
  eventKind : Art305EventKind
deriving DecidableEq, Repr

/-- Pure `Art. 305(5)` signed adjustment formula in exact `Rat` bani (`< 0` clawback to State, `> 0` recovery). -/
def computeArt305Adjustment (asset : CapitalAssetClass) (startYear eventYear : Nat)
    (initVatBani : Bani) (kind : Art305EventKind) : Rat :=
  let n := capitalAssetPeriodYears asset
  let rem := remainingAdjustmentYears startYear eventYear n
  if n = 0 || rem = 0 then 0
  else
    let oneShare : Rat := (initVatBani : Rat) / (n : Rat)
    let remShare : Rat := (initVatBani : Rat) * (rem : Rat) / (n : Rat)
    match kind with
    | .annualChangeToNonEconomic true => 0        -- Art. 305(4)(a) pct. 1: Art. 298 50%-limited vehicle excluded
    | .annualChangeToNonEconomic false => -oneShare
    | .annualChangeToExemptUse => -oneShare       -- Art. 305(5)(a): -1/5 or -1/20
    | .annualProRataDelta initPct currPct =>
        if eventYear = startYear then 0
        else oneShare * ((currPct : Rat) - (initPct : Rat)) / (100 : Rat)
    | .annualPositiveChangeToTaxableUse => oneShare -- Art. 305(5)(c): +1/5 or +1/20
    | .oneShotTransitionToSmeArt310 => -remShare  -- Art. 305(5)(a) exception
    | .oneShotExemptSaleArt292 => -remShare       -- Art. 305(5)(a) exception
    | .oneShotTransitionFromSmeArt310 => remShare -- Art. 305(5)(c) exception
    | .oneShotTaxableSaleRecovery capOpt =>
        match capOpt with
        | none => remShare
        | some cap => ratMin remShare (cap : Rat)
    | .oneShotCessationUnexcused => -remShare     -- Art. 305(4)(d),(5)(d)
    | .cessationTaxableSupply => 0                -- Art. 305(4)(d) pct. 1
    | .cessationProvenLossDestructionTheft => 0   -- Art. 305(4)(d) pct. 2
    | .cessationTransferGoingConcernArt270_8 => 0 -- Art. 305(4)(d) pct. 3
    | .cessationScrapping => 0                    -- Art. 305(4)(d) pct. 4

/-- Complete `Art. 305` capital-goods adjustment evaluator with validation and missing-fact blocking. -/
def evalArt305Adjustment (inp : Art305Input) : Verdict Rat :=
  if !inp.eventDate.valid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.eventDate.day < art305AmendedStartDay then
    .blocked (.missing [.historicalText 305 5])
  else if inp.eventDate.y < 0 then
    .value 0
  else
    match inp.eventKind with
    | .annualProRataDelta initPct currPct =>
        if 100 < initPct || 100 < currPct then
          .blocked (.outOfScope BlockId.invalidProRata)
        else
          .value (computeArt305Adjustment inp.asset inp.startYear inp.eventDate.y.toNat
            inp.relevantInitialVatBani inp.eventKind)
    | .oneShotTaxableSaleRecovery none =>
        -- Art. 305(4)(c) second sentence: taxable sale recovery cap is mandatory; missing collected VAT MUST block
        let n := capitalAssetPeriodYears inp.asset
        let rem := remainingAdjustmentYears inp.startYear inp.eventDate.y.toNat n
        if n = 0 || rem = 0 then .value 0
        else .blocked (.missing [fkArt305SaleCollectedVat])
    | _ =>
        .value (computeArt305Adjustment inp.asset inp.startYear inp.eventDate.y.toNat
          inp.relevantInitialVatBani inp.eventKind)

/-- Universal `Art. 305(2),(5)` invariant: remaining years never exceed period length, expire to `0` at `start + n`,
    and one-shot cancellation adjustment equals `rem * annual (1/n)` adjustment identically! -/
theorem art305_oneShot_equals_rem_times_annual (asset : CapitalAssetClass)
    (startYear eventYear : Nat) (initVat : Bani) :
    let n := capitalAssetPeriodYears asset
    remainingAdjustmentYears startYear eventYear n ≤ n ∧
    (startYear + n ≤ eventYear → remainingAdjustmentYears startYear eventYear n = 0) ∧
    computeArt305Adjustment asset startYear eventYear initVat .oneShotCessationUnexcused =
      (remainingAdjustmentYears startYear eventYear n : Rat) *
        computeArt305Adjustment asset startYear eventYear initVat .annualChangeToExemptUse := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · unfold remainingAdjustmentYears
    by_cases h1 : eventYear < startYear
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n ≤ eventYear - startYear
      · simp [h2]
      · simp only [h2, ↓reduceIte]; omega
  · intro hGe
    unfold remainingAdjustmentYears
    have h1 : ¬ (eventYear < startYear) := by omega
    have h2 : n ≤ eventYear - startYear := by omega
    simp [h1, h2]
  · unfold computeArt305Adjustment
    dsimp only [n]
    split
    · simp
    · rw [Rat.mul_neg, Rat.div_def, Rat.div_def]
      congr 1
      rw [Rat.mul_comm ((remainingAdjustmentYears startYear eventYear (capitalAssetPeriodYears asset) : Nat) : Rat) _]
      rw [Rat.mul_assoc, Rat.mul_comm ((remainingAdjustmentYears startYear eventYear (capitalAssetPeriodYears asset) : Nat) : Rat) _, ← Rat.mul_assoc]

/-- Universal `Art. 305(1)(a)` guard: `0` post-modernization value NEVER falsely classifies as a 20-year capital good. -/
theorem art305_modernization_zero_post_value_excluded (modVal : Nat) :
    capitalAssetPeriodYears (.immovableModernization modVal 0) = 0 := by
  unfold capitalAssetPeriodYears isQualifyingModernization
  simp

/-- Universal `Art. 305(1)(c)` invariant: reusable packaging always yields `0` capital-goods adjustment. -/
theorem art305_reusable_packaging_zero (startYear eventYear : Nat) (initVat : Bani) (k : Art305EventKind) :
    computeArt305Adjustment .reusablePackaging startYear eventYear initVat k = 0 := by
  unfold computeArt305Adjustment capitalAssetPeriodYears
  rfl

/-- Universal `Art. 305(4)(a) pct. 1` invariant: Art. 298 50%-limited vehicles are exempt from non-economic-use adjustment. -/
theorem art305_art298_vehicle_zero (asset : CapitalAssetClass) (startYear eventYear : Nat) (initVat : Bani) :
    computeArt305Adjustment asset startYear eventYear initVat (.annualChangeToNonEconomic true) = 0 := by
  unfold computeArt305Adjustment
  dsimp only
  split <;> rfl

/-- Universal `Art. 305(4)(d) pct. 1-4` invariant: all 4 statutory cessation exceptions yield `0` adjustment. -/
theorem art305_four_cessation_exceptions_zero (asset : CapitalAssetClass) (startYear eventYear : Nat) (initVat : Bani) :
    computeArt305Adjustment asset startYear eventYear initVat .cessationTaxableSupply = 0 ∧
    computeArt305Adjustment asset startYear eventYear initVat .cessationProvenLossDestructionTheft = 0 ∧
    computeArt305Adjustment asset startYear eventYear initVat .cessationTransferGoingConcernArt270_8 = 0 ∧
    computeArt305Adjustment asset startYear eventYear initVat .cessationScrapping = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold computeArt305Adjustment; dsimp only; split <;> rfl)

/-- Universal `Art. 305(4)(c)` cap invariant: positive recovery on a taxable sale never exceeds collected output VAT
    (assuming `0 ≤ collectedSaleVat`). -/
theorem art305_taxable_sale_recovery_capped (asset : CapitalAssetClass) (startYear eventYear : Nat)
    (initVat collectedSaleVat : Bani) (hCap : 0 ≤ collectedSaleVat) :
    computeArt305Adjustment asset startYear eventYear initVat (.oneShotTaxableSaleRecovery (some collectedSaleVat)) ≤
      (collectedSaleVat : Rat) := by
  unfold computeArt305Adjustment
  dsimp only
  split
  · have h0 : ((0 : Int) : Rat) ≤ (collectedSaleVat : Rat) := Rat.intCast_le_intCast.mpr hCap
    simpa using h0
  · exact ratMin_le_right _ _

/-!
## 9. Comprehensive `decide +kernel` Verification Suite

Concrete end-to-end tests covering every statutory regime, rate transition (`19%` vs `21%`), threshold,
cap, deadline, proration, exception, and missing-fact blocker in Lane F.
-/

-- 9.1 TOMS (Art. 311): pure EU 19% pre-2025-08-01 vs 21% from 2025-08-01, non-EU 0%, mixed 60/40, negative margin, opt-out
theorem test_toms_pure_eu_19_vs_21 :
    let preAug : TomsInput := {
      supplyDate := { y := 2025, m := 7, d := 31 }
      agencyEstablishedInRO := some true
      capacity := .ownName
      travellerKind := .naturalPerson
      hasComponentsOutsideRO := some false
      optedForNormalRegime := some false
      customerPaymentBani := 219000   -- 2,190 lei
      euDirectCostInclVatBani := 100000 -- 1,000 lei -> gross margin = 1,190 lei -> base = 1,000 lei, VAT = 190 lei (19%)
      nonEuDirectCostInclVatBani := 0
    }
    let postAug : TomsInput := {
      supplyDate := { y := 2025, m := 8, d := 1 }
      agencyEstablishedInRO := some true
      capacity := .ownName
      travellerKind := .naturalPerson
      hasComponentsOutsideRO := some false
      optedForNormalRegime := some false
      customerPaymentBani := 221000   -- 2,210 lei
      euDirectCostInclVatBani := 100000 -- 1,000 lei -> gross margin = 1,210 lei -> base = 1,000 lei, VAT = 210 lei (21%)
      nonEuDirectCostInclVatBani := 0
    }
    evalToms preAug = .value (.tomsApplied 119000 119000 0 100000 19000 19 false false) ∧
    evalToms postAug = .value (.tomsApplied 121000 121000 0 100000 21000 21 false false) := by
  decide +kernel

theorem test_toms_mixed_eu_non_eu_proration_and_pure_non_eu :
    let mixedClean : TomsInput := {
      supplyDate := { y := 2025, m := 9, d := 15 }
      agencyEstablishedInRO := some true
      capacity := .ownName
      travellerKind := .naturalPerson
      hasComponentsOutsideRO := some true
      optedForNormalRegime := some false
      customerPaymentBani := 221000       -- 2,210 lei; total cost 100,000 -> gross margin = 121,000
      euDirectCostInclVatBani := 60000    -- 60% EU -> euGross = 72,600 -> at 21%: base = 60,000, VAT = 12,600
      nonEuDirectCostInclVatBani := 40000 -- 40% non-EU -> nonEuExempt = 48,400 (0% VAT)
    }
    let pureNonEu : TomsInput := {
      supplyDate := { y := 2025, m := 9, d := 15 }
      agencyEstablishedInRO := some true
      capacity := .ownName
      travellerKind := .naturalPerson
      hasComponentsOutsideRO := some true
      optedForNormalRegime := some false
      customerPaymentBani := 300000
      euDirectCostInclVatBani := 0
      nonEuDirectCostInclVatBani := 200000
    }
    evalToms mixedClean = .value (.tomsApplied 121000 72600 48400 60000 12600 21 false false) ∧
    evalToms pureNonEu = .value (.tomsApplied 100000 0 100000 0 0 21 false false) := by
  decide +kernel

theorem test_toms_opt_out_b2b_domestic_vs_blocked_foreign_and_intermediary :
    let b2bDomestic : TomsInput := {
      supplyDate := { y := 2025, m := 10, d := 1 }
      agencyEstablishedInRO := some true
      capacity := .ownName
      travellerKind := .legalOrTaxablePerson
      hasComponentsOutsideRO := some false
      optedForNormalRegime := some true
      customerPaymentBani := 200000
      euDirectCostInclVatBani := 100000
      nonEuDirectCostInclVatBani := 0
    }
    let b2bForeign : TomsInput := { b2bDomestic with hasComponentsOutsideRO := some true }
    let intermediary : TomsInput := { b2bDomestic with capacity := .disclosedIntermediary }
    evalToms b2bDomestic = .value .normalRegimeByOption ∧
    evalToms b2bForeign = .value (.tomsApplied 100000 100000 0 ((10000000 : Rat) / 121) ((2100000 : Rat) / 121) 21 false false) ∧
    evalToms intermediary = .value .notApplicableIntermediary := by
  decide +kernel

-- 9.2 Art. 312 Second-Hand / Art / Collectibles / Antiques
theorem test_art312_second_hand_margin_neg_margin_and_buyer_nondeduct :
    let sale21 : Art312Input := {
      supplyDate := { y := 2025, m := 8, d := 10 }
      category := .secondHandGood
      channel := .euNonTaxablePerson
      isNewMeansOfTransportIntraEU := false
      isExemptExportOrArt294 := false
      optedIntoArt312_3 := none
      optedForNormalRegime := some false
      sellingPriceBani := 5210000   -- 52,100 lei
      purchasePriceBani := 4000000  -- 40,000 lei -> margin = 12,100 lei -> base = 10,000 lei, VAT = 2,100 lei
    }
    let lossSale : Art312Input := { sale21 with sellingPriceBani := 3500000 }
    let normalOpt : Art312Input := { sale21 with optedForNormalRegime := some true }
    evalArt312 sale21 = .value (.marginSchemeTaxed 1210000 1000000 210000 21 false false false) ∧
    evalArt312 lossSale = .value (.marginSchemeTaxed 0 0 0 21 false false false) ∧
    evalArt312 normalOpt = .value (.normalRegimeByOption false 1094100 21) := by
  decide +kernel

theorem test_art312_imported_antique_age_boundary_and_new_car_ics :
    let antique101 : Art312Input := {
      supplyDate := { y := 2025, m := 9, d := 1 }
      category := .antique 101
      channel := .directImportByReseller 100000 11000 -- effective purchase = 111,000 bani
      isNewMeansOfTransportIntraEU := false
      isExemptExportOrArt294 := false
      optedIntoArt312_3 := some true
      optedForNormalRegime := some false
      sellingPriceBani := 232000 -- gross margin = 232,000 - 111,000 = 121,000 -> base 100,000, VAT 21,000
      purchasePriceBani := 999999 -- overridden by Art. 312(4) importBase + importVat!
    }
    let antique100 : Art312Input := { antique101 with category := .antique 100 }
    let newCarIcs : Art312Input := { antique101 with category := .secondHandGood, isNewMeansOfTransportIntraEU := true }
    evalArt312 antique101 = .value (.marginSchemeTaxed 121000 100000 21000 21 false false false) ∧
    evalArt312 antique100 = .value .excludedNotQualifyingAntique ∧
    evalArt312 newCarIcs = .value .excludedArt312_11 := by
  decide +kernel

-- 9.3 Art. 313 Investment Gold & Art. 331(2)(h) Reverse Charge
theorem test_art313_gold_bars_coins_option_and_2027_reverse_charge :
    let barExempt : InvestmentGoldInput := {
      supplyDate := { y := 2025, m := 9, d := 1 }
      item := .barOrWafer 995 10000 true -- 995/1000, 10g
      supplierKind := .ordinaryDealer
      optionToTaxNotified := some false
      buyerIsTaxablePerson := some true
      isDomesticInRomania := some true
      supplierVatRegArt316 := some true
      buyerVatRegArt316 := some true
      taxableBaseBani := 1000000
    }
    let bar1gExcluded : InvestmentGoldInput := { barExempt with item := .barOrWafer 999 1000 true }
    let producerOpted2027 : InvestmentGoldInput := {
      barExempt with
        supplyDate := { y := 2027, m := 3, d := 15 } -- Art. 331(2)(h) is outside the temporary measures.
        supplierKind := .producerOrTransformer
        optionToTaxNotified := some true
    }
    let coinQualifying : GoldItemKind := .goldCoin 900 1801 true 180000 100000 -- exact 80% premium cap
    let coinOverCap : GoldItemKind := .goldCoin 900 1801 true 180001 100000
    let rawGold325 : InvestmentGoldInput := {
      barExempt with item := .rawOrSemiFinishedGold 325
    }
    evalInvestmentGold barExempt = .value (.exemptInvestmentGold false) ∧
    evalInvestmentGold bar1gExcluded = .value (.nonInvestmentNormalTax 210000 21) ∧
    evalInvestmentGold producerOpted2027 = .value (.taxedReverseChargeArt331_2h 0 210000 21 true) ∧
    isInvestmentGold coinQualifying = true ∧
    isInvestmentGold coinOverCap = false ∧
    evalInvestmentGold rawGold325 = .value (.nonInvestmentRawReverseChargeArt331_2h 0 210000 21) := by
  decide +kernel

-- 9.4 Arts. 278^1, 270(15)-(16), 314, 315, 315^1, 315^2, 315^3, 315^4
theorem test_oss_micro_threshold_and_marketplaces :
    let underRo : EuMicroThresholdInput := {
      operationDate := { y := 2025, m := 10, d := 1 }
      establishedSingleEuMs := some true
      customerInOtherEuMsNonTaxable := some true
      optedIntoDestinationRule := some false
      priorYearTurnover := some (.roBani 4633700)
      currentYearTurnoverInclTxn := some (.eurCents 1000000)
    }
    let overEur : EuMicroThresholdInput := { underRo with currentYearTurnoverInclTxn := some (.eurCents 1000001) }
    let mpImport150 : DeemedSupplierInput := {
      operationDate := { y := 2025, m := 10, d := 1 }
      facilitatedByElectronicInterface := true
      flow := .importedDistanceSale 15000 false
    }
    let mpImport151 : DeemedSupplierInput := { mpImport150 with flow := .importedDistanceSale 15001 false }
    let mpEuNonEuSeller : DeemedSupplierInput := {
      operationDate := { y := 2025, m := 10, d := 1 }
      facilitatedByElectronicInterface := true
      flow := .intraEuOrDomesticSupply (some false) (some true)
    }
    evalEuMicroThreshold underRo = .value .originStateTaxationArt278_1 ∧
    evalEuMicroThreshold overEur = .value .destinationStateOrUnionOssRequired ∧
    evalDeemedSupplier mpImport150 = .value (.deemedSupplierArt270_15Import true true) ∧
    evalDeemedSupplier mpImport151 = .value .notDeemedSupplier ∧
    evalDeemedSupplier mpEuNonEuSeller = .value (.deemedSupplierArt270_16Eu true true true) := by
  decide +kernel

theorem test_oss_ioss_deferral_deadlines_and_art315_3_4 :
    let iossJan2024 : IossInput := {
      paymentAcceptedDate := { y := 2024, m := 1, d := 15 }
      supplierRoute := .representedByEuIntermediary 1
      consignmentIntrinsicEurCents := 15000
      isExcisableGood := false
      validIossIdProvidedToCustoms := some true
      reportingYear := 2024
      reportingMonth := 1
    }
    let deferral21 : ImportVatDeferralInput := {
      importDate := { y := 2025, m := 8, d := 5 }
      consignmentIntrinsicEurCents := 15000
      isExcisableGood := false
      iossUsed := false
      transportEndsInRomania := some true
      customsAuthorizedWithGuarantee := some true
      customsValueBaseBani := 75000 -- 750 lei -> mandatory 21% standard rate = 157.50 lei (15750 bani)
      reportingYear := 2025
      reportingMonth := 8
    }
    let rate50033 : BnrRate := { ron4 := 50033, pos := by omega } -- 150 * 5.0033 = 750.495 lei -> 750 lei; 50034 -> 750.51 -> 751 lei
    let rate50034 : BnrRate := { ron4 := 50034, pos := by omega }
    ossQuarterlyDeadline 2025 1 = some { y := 2025, m := 4, d := 30 } ∧
    ossQuarterlyDeadline 2025 4 = some { y := 2026, m := 1, d := 31 } ∧
    evalIoss iossJan2024 = .value (.iossApplied true { y := 2024, m := 2, d := 29 } true 3 10) ∧
    evalImportVatDeferral deferral21 = .value (.deferralApplied 21 15750 { y := 2025, m := 9, d := 16 } 10) ∧
    art315_4Eur150InRonBani rate50033 = 75000 ∧
    art315_4Eur150InRonBani rate50034 = 75100 := by
  decide +kernel

theorem test_art315_1_farmers_flat_rate_scheme :
    let farmer2025 : FarmerSchemeInput := {
      supplyDate := { y := 2025, m := 10, d := 1 }
      legalForm := .pfa
      establishedInRomania := some true
      otherActivitiesBelowArt310Threshold := some true
      buyerIsEligibleTaxablePerson := some true
      netPriceBani := 100000
    }
    let farmerSrl : FarmerSchemeInput := { farmer2025 with legalForm := .corporateEntitySrlSa }
    farmerFlatRatePct 2017 = some 1 ∧
    farmerFlatRatePct 2018 = some 4 ∧
    farmerFlatRatePct 2025 = some 8 ∧
    evalFarmerFlatRateScheme farmer2025 = .value (.farmerSchemeFlatRateApplied 8 8000 false false true) ∧
    evalFarmerFlatRateScheme farmerSrl = .value .ineligibleForFarmerScheme := by
  decide +kernel

-- 9.5 Art. 269(9) VAT Fiscal Group
theorem test_art269_9_vat_group :
    let validGrp : VatGroupFormationInput := {
      formationDate := { y := 2025, m := 1, d := 1 }
      memberCount := 3
      allTaxablePersons := some true
      allEstablishedInRO := some true
      allLegallyIndependent := some true
      closelyLinkedFinancial := some true
      closelyLinkedEconomic := some true
      closelyLinkedOrganizational := some true
      sameFiscalPeriod := some true
      anyMemberAlreadyInOtherGroup := some false
    }
    let missingOrg : VatGroupFormationInput := { validGrp with closelyLinkedOrganizational := none }
    evalVatGroupEligibility validGrp = .value true ∧
    evalVatGroupEligibility missingOrg = .blocked (.missing [fkArt269GroupMember]) ∧
    vatGroupCanExit 1 true = false ∧
    vatGroupCanExit 2 true = true ∧
    vatGroupCanExit 1 false = true ∧
    evalVatGroupSupply (some 42) (some 42) 100000 21 = .taxable 21000 ∧
    evalVatGroupSupply (some 42) (some 99) 100000 21 = .taxable 21000 := by
  decide +kernel

-- 9.6 Art. 305 Capital-Goods Adjustments
theorem test_art305_capital_goods_annual_and_one_shot :
    let movableAnnual : Art305Input := {
      eventDate := { y := 2025, m := 12, d := 31 }
      asset := .movable5Yr
      startYear := 2023 -- rem = 5 - 2 = 3 years; annual = -1/5
      relevantInitialVatBani := 500000
      eventKind := .annualChangeToExemptUse
    }
    let movableCancel : Art305Input := { movableAnnual with eventKind := .oneShotCessationUnexcused }
    let immovAnnual : Art305Input := {
      eventDate := { y := 2025, m := 12, d := 31 }
      asset := .immovable20Yr
      startYear := 2021 -- rem = 20 - 4 = 16 years; annual = -1/20
      relevantInitialVatBani := 2000000
      eventKind := .annualChangeToExemptUse
    }
    let immovCancel : Art305Input := { immovAnnual with eventKind := .oneShotExemptSaleArt292 }
    let immovSaleCapped : Art305Input := {
      immovAnnual with eventKind := .oneShotTaxableSaleRecovery (some 1000000) -- raw = 1,600,000, capped at 1,000,000!
    }
    let immovSaleMissingCap : Art305Input := {
      immovAnnual with eventKind := .oneShotTaxableSaleRecovery none
    }
    evalArt305Adjustment movableAnnual = .value (-100000) ∧
    evalArt305Adjustment movableCancel = .value (-300000) ∧
    evalArt305Adjustment immovAnnual = .value (-100000) ∧
    evalArt305Adjustment immovCancel = .value (-1600000) ∧
    evalArt305Adjustment immovSaleCapped = .value 1000000 ∧
    evalArt305Adjustment immovSaleMissingCap = .blocked (.missing [fkArt305SaleCollectedVat]) ∧
    capitalAssetRetentionYears .movable5Yr = 10 ∧
    capitalAssetRetentionYears .immovable20Yr = 25 ∧
    capitalAssetPeriodYears (.immovableModernization 200000 1000000) = 20 ∧
    capitalAssetPeriodYears (.immovableModernization 199999 1000000) = 0 := by
  decide +kernel

end RoFiscal.L2.VATSpecial_SpecA
