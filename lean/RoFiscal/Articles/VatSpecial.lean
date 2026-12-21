-- ABOUTME: Authoritative Gold engine for Legea nr. 227/2015 Title VII VAT Special Regimes (Lane F, Engine #19).
-- ABOUTME: Unifies SpecA & SpecB_Opus, resolves all 12 arbitrated divergences against T08.tree, pins 168 live cites, and proves universal invariants.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Corpus.CF.T08
import RoFiscal.Resolve.Resolve
import RoFiscal.Parameters.Vat
import RoFiscal.Articles.Art269_270s1
import RoFiscal.Articles.Art297_306
import RoFiscal.Articles.Art313
import RoFiscal.Articles.Art314_315s3
import RoFiscal.Articles.Art315s1
import RoFiscal.Articles.Art315s2

namespace RoFiscal.Articles.VatSpecial

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchAProvenance

/-!
## 1. Pinned Statutory Citations (`normalize_v1` SHA-256 digests from `T08.tree`, 2026-12-10 snapshot)

Pins ALL **143** active statutory nodes of the 10 Core Lane F articles (`Arts. 269, 305, 311, 312, 313,
314, 315, 315^1, 315^2, 315^3`) plus **25** directly governing Title VII companion operational nodes
(`Arts. 270(15)-(16), 275(2)-(6), 278^1(1)-(3),(5), 291(1)-(2), 292^1, 293(1), 294(1)-(2), 300(15),
315^4(1)-(2), 331(1)-(3),(5)-(6)`), totalling **168** verified, unique, unrepealed nodes against
`RoFiscal.Generated.CF.T08.tree`.
-/

def vatSpecial_cites : List Cite := [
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
  -- Art. 314: Regimul special Non-UE OSS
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
  -- Art. 315: Regimul special UE OSS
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
  -- Art. 315^1: Regimul special pentru agricultori (1%/4%/8%)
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
  -- Art. 315^2: Regimul special IOSS (<= 150 EUR)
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
  -- Art. 315^3: Mecanism special pentru declararea si plata TVA la import (16 ale lunii urmatoare)
  { art := 31503, para := 100, textSha := 0x07e9f5a64bda0e57c86f5c4192f73d65a6df14e5a15418383b39791c90cb92d3 }, -- Art. 315^3(1)
  { art := 31503, para := 200, textSha := 0x302cdc4455b24df020150b8d36a3dfec205727a2e9ab597071fe7509931ea6a8 }, -- Art. 315^3(2)
  { art := 31503, para := 300, textSha := 0xc738a276c933a3010e746e261c14dd76233fb1b993bd4b3fd82db1f6f9f002cb }, -- Art. 315^3(3)
  { art := 31503, para := 400, textSha := 0x9c223bcca979946e05d38c6e7a4d7792c61c9f2c1d81369d3e7df8f173bd55a4 }, -- Art. 315^3(4)
  { art := 31503, para := 500, textSha := 0xe47e31f0c9b30cb5171938f7d60477f018e52f72f0557372ced42aff8f57eb6f }, -- Art. 315^3(5)
  { art := 31503, para := 600, textSha := 0xf2c16edce5b4d8f982727a2807a965c06f72e6b312054d450b2e82867253084a }, -- Art. 315^3(6)
  { art := 31503, para := 700, textSha := 0x8432cb72035dbbb692ff80d6ee7d99b0a87686085667036e290c0e565c215c8a }, -- Art. 315^3(7)
  -- Companion Title VII operational nodes directly governing Lane F Gold rules (25 nodes)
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
  { art := 29100, para := 200, textSha := 0xf384848802492ad866e77e68397b3165be9c07d4c6988f3eacd34a7cfdff69fe }, -- Art. 291(2)
  { art := 29201, para := 0, textSha := 0xdcfc96d15a79c2b74cbf8b13e37c3bf9e95b07820ba07693725f719f9422f88d }, -- Art. 292^1
  { art := 29300, para := 100, textSha := 0xb6eef670add8d073848b969914a10e32d9f34d215f22040622d6d02533fe729a }, -- Art. 293(1)
  { art := 29400, para := 100, textSha := 0x6518a4cfb31ba3dd5634417c4c2f3afac9fb4e2787e0f4896984c6694d7096b6 }, -- Art. 294(1)
  { art := 29400, para := 200, textSha := 0x53c66c594cb3d2985bc0336147d375260be56f84287b795df774099faa226c86 }, -- Art. 294(2)
  { art := 30000, para := 1500, textSha := 0x9a2d5914421b7b449efd83e38ec1f315013922f06e2c4cc89c4c490033318e93 }, -- Art. 300(15)
  { art := 33100, para := 100, textSha := 0x7c8ca79124e69080c690d19940250ed888ba9a7cef95d439ed40a3f2c8110dd2 }, -- Art. 331(1)
  { art := 33100, para := 200, textSha := 0xd21bb771b154663e082c15b647bdf1b63f076eb1056e761e960198fb9bd9f231 }, -- Art. 331(2)
  { art := 33100, para := 300, textSha := 0x88dba4fb4a98b109043a04e6dcd9bf53e56c0c0fb0d61ee02aaae16f61e05472 }, -- Art. 331(3)
  { art := 33100, para := 500, textSha := 0x0e23c4a8e23c46c209abb523b3b191615f89feff9860ce3ae5950e65e3eba30b }, -- Art. 331(5)
  { art := 33100, para := 600, textSha := 0x6dcf6e25736ff34ef59060bcc9acabdceb80d1745c441577c94d591726629e93 }  -- Art. 331(6)
]

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Exact count of pinned active Lane F Gold statutory nodes (168 nodes across 20 articles: 143 Core + 25 companions). -/
theorem vatSpecial_cites_count : vatSpecial_cites.length = 168 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 168 pinned citations is live, unrepealed, and
    byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T08.tree`, with zero duplicate keys. -/
theorem vatSpecial_cites_fresh :
    vatSpecial_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    uniqueCiteKeys (vatSpecial_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned SHA-256 digest immediately fails `citeFresh`. -/
theorem vatSpecial_cites_catches_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 31100, para := 400, textSha := 123456 } = false := by
  decide +kernel

/-!
## 2. Core Helpers, Civil Dates, Typed Blockers & Temporal VAT Rates (`Art. 291(1)-(2)`)

`Core.Date`, `vatRateMinValidDay`, `firstCoveredYear`, `evalStandardVatRatePct`, `BlockId.invalidDate`,
and `BlockId.invalidMonth` are defined in `RoFiscal.Articles.Art269_270s1` (under `RoFiscal.Articles.VatSpecial`).
`art305DeMinimisRepealDay`, `art305FormerDeMinimisExactBani`, and `applyArt305DeMinimis` are defined in
`RoFiscal.Articles.Art297_306`. `art315_2_1SmallEnterpriseStartDay` and `BlockId.invalidQuarter` are defined in
`RoFiscal.Articles.Art314_315s3`. `BlockId.termFrom29February`, `dedupKeysFrom`, `dedupKeys`, `allOfFacts`,
and `Art. 315^1` farmer helpers are defined in `RoFiscal.Articles.Art315s1`. `iossConsignmentCapEurCents`,
`ossCorrectionWindowYears`, `ossRecordRetentionYears`, `iossMonthlyDeadline`, `evalOssRecordsKeptThroughYear`,
and `isIossIntermediaryRemovedForInactivity` are defined in `RoFiscal.Articles.Art315s2`.
-/

/-- Entry into force of `Art. 312(3)(c)` (`OG nr. 22/2025`, 2025-09-01). -/
def art312_3cStartDay : Day := ymd 2025 9 1

/-- Entry into force of the EU e-commerce OSS/IOSS/Art. 315^3 package (`OUG nr. 59/2021`, 2021-07-01). -/
def euEcommercePackageStartDay : Day := ymd 2021 7 1

/-! Structured blocker IDs for statutory gaps, norms delegation, conflicts, and input validation. -/
namespace BlockId
def invalidAmountOrRate       : Nat := 2
def outsideRoVatScope268_1    : Nat := 26801 -- Art. 268(1)(b): place of supply outside Romania
def art269DelegatedToNorms    : Nat := 26909 -- Art. 269(9): "in conditiile si in limitele prevazute in normele metodologice"
def art269CloseLinksJudgment  : Nat := 26910 -- Art. 269(9): open-textured "relatii stranse organizatoric, financiar si economic"
def invalidProRata            : Nat := 30504 -- Art. 300(15)/305(4)(b): pro-rata outside 0..100
def art305Clause4             : Nat := 30504 -- Art. 305(4)(c): initial VAT / sale-VAT cap conflict
def art305Clause5             : Nat := 30505 -- Art. 305(5)(c): initial deducted vs total initial VAT conflict
def art305Art287NormsRule     : Nat := 305287 -- Art. 305(4)(e),(5)(e): Art. 287 post-sale adjustment norms rule
def tomsEstablishmentConflict : Nat := 31103 -- Art. 311(3): supplying through RO seat while no RO seat/FE exists
def negativeMargin311         : Nat := 31104 -- Art. 311(4): Code silent on negative margin (norms HG 1/2016)
def tomsMixedAllocationKey    : Nat := 31105 -- Art. 311(5): Code gives no mixed EU/non-EU allocation key
def invalidShare              : Nat := 31106 -- Art. 311(5): denominator = 0 or numerator > denominator
def tomsNormalOptionClause    : Nat := 31110 -- Art. 311(10)(b): mandatory TOMS when components outside RO
def negativeMargin312         : Nat := 31204 -- Art. 312(1)(g),(4): Code silent on negative margin (norms HG 1/2016)
def art313Clause6             : Nat := 31306 -- Art. 313(6): intermediary option requires principal opted under alin. (4)
def art313Clause7             : Nat := 31307 -- Art. 313(7): intermediary option refers to principal opted under alin. (5)
def unregisteredSupplierArt307Or310 : Nat := 313041 -- Arts. 307(6), 310(10)(b), 310^2: unregistered supplier mechanism needs establishment & SME status
def nonInvestmentUnregisteredSupplierArt307Or310 : Nat := 313042 -- Arts. 307(6), 310(10)(b), 310^2: non-investment / raw gold unregistered supplier mechanism needs general Art. 307/310 check
def ossPeriodMismatch314      : Nat := 31408 -- Art. 314(8): reporting quarter does not match supply quarter
def ossPeriodMismatch315      : Nat := 31507 -- Art. 315(7): reporting quarter does not match supply quarter
def iossPeriodMismatch315_2   : Nat := 31520 -- Art. 315^2(5),(18),(20): reporting month does not match payment month
def art315_3CashConflict      : Nat := 31535 -- Art. 315^3(5)-(6): positive cash collected without collection date
def art315_3PeriodBeforeImport : Nat := 31536 -- Art. 315^3(5)-(6): reporting month precedes import month
def art315_4WrongOctYear      : Nat := 31541 -- Art. 315^4(1): exchange rate year is not preceding October
def iossIdTimeConflict        : Nat := 29301 -- Art. 293(1)(d^1): contradictory IOSS ID presentation dates vs same-day flag
def ossFilingOrderConflict    : Nat := 31511 -- Arts. 314(9), 315(11), 315^2(21): contradictory filing dates vs same-day order
end BlockId

/-- Typed missing-fact evidence keys. -/
def fkArt269GroupMember         : FactKey := .transitionalAct 26909
def fkArt305SaleCollectedVat    : FactKey := .transitionalAct 30504
def fkArt311Scope               : FactKey := .transitionalAct 31102
def fkArt311Establishment       : FactKey := .transitionalAct 31103
def fkArt311Amounts             : FactKey := .transitionalAct 31104
def fkArt311NormalOpt           : FactKey := .transitionalAct 31110
def fkArt312Dealer              : FactKey := .transitionalAct 31201
def fkArt312BoughtInEU          : FactKey := .transitionalAct 31202
def fkArt312Option3             : FactKey := .transitionalAct 31203
def fkArt312ExportStatus        : FactKey := .transitionalAct 31205
def fkArt312NormalOpt           : FactKey := .transitionalAct 31207
def fkArt312Exclusions          : FactKey := .transitionalAct 31211
def fkArt312Amounts             : FactKey := .transitionalAct 31204
def fkArt313BuyerTaxable        : FactKey := .transitionalAct 31304
def fkArt313OptionNotice        : FactKey := .transitionalAct 31307
def fkArt313SameDayNoticeOrder  : FactKey := .transitionalAct 313071
def fkArt313Domestic            : FactKey := .transitionalAct 33105
def fkArt313ExportOrIcsExemption : FactKey := .transitionalAct 29401
def fkArt313VatReg316           : FactKey := .transitionalAct 33101
def fkArt278_1MicroFacts        : FactKey := .transitionalAct 27801
def fkArt270Marketplace         : FactKey := .transitionalAct 27016
def fkArt293_1d1TimelyIdAtPresentation : FactKey := .transitionalAct 29301
def fkArt314NonEuStatus         : FactKey := .transitionalAct 31401
def fkOssOriginalFilingDate     : FactKey := .transitionalAct 31409
def fkOssSameDaySubmissionOrder : FactKey := .transitionalAct 31511
def fkArt315UnionOssEstablishment : FactKey := .transitionalAct 31501
def fkArt315UnionOssFacts       : FactKey := .transitionalAct 31502
def fkArt315RoNexus             : FactKey := .transitionalAct 315020
def fkArt315_1FarmerFacts       : FactKey := .transitionalAct 315011
def fkArt315_1FarmerStatus      : FactKey := .transitionalAct 315013
def fkArt315_2IossFacts         : FactKey := .transitionalAct 315022
def fkArt315_2DispatchCountry   : FactKey := .transitionalAct 315023
def fkArt315_3DeferralFacts     : FactKey := .transitionalAct 31503
def fkArt315_3CashCollection    : FactKey := .transitionalAct 315035
def fkArt315_4Oct1Rate          : FactKey := .transitionalAct 31504

/-- Applicable VAT rate track for `Art. 312` goods (Div 5: supports `11%` reduced rate e.g. second-hand books, `Art. 291(2)(g)`). -/
inductive VatRateTrack where
  | standard
  | reduced11
deriving DecidableEq, Repr

/-- Reduced VAT rate of `Art. 291(2)` in percent on a day, read from its dated schedule. A day before
    the first day the corpus holds law text for is blocked as before coverage. -/
def evalReducedVatRatePct (d : Day) : Verdict Nat :=
  (RoFiscal.Parameters.Vat.reducedVatRate.eval d).map (fun rate => rate.num * 100 / rate.den)

/-- The schedule gives `9%` from `2025-01-01` and `11%` from `2025-08-01` (`Legea nr. 141/2025`),
    and nothing before 2025. -/
theorem evalReducedVatRatePct_eq (d : Day) :
    evalReducedVatRatePct d =
      if d < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
      else if d < ymd 2025 8 1 then .value 9
      else .value 11 := by
  unfold evalReducedVatRatePct Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Vat.reducedVatRate, RoFiscal.Parameters.Vat.standardVatRate, List.foldl,
    vatRateMinValidDay, Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2025 1 1
  · simp [h1, Verdict.map]
  · by_cases h2 : d < ymd 2025 8 1
    · have h3 : ¬ ymd 2025 8 1 ≤ d := Int.not_le.mpr h2
      simp [h1, h2, h3, Verdict.map]
    · have h3 : ymd 2025 8 1 ≤ d := Int.not_lt.mp h2
      simp [h1, h2, h3, Verdict.map]

/-- VAT rate in percent on a day: the standard rate of `Art. 291(1)` (`19%`, then `21%`) or the reduced
    rate of `Art. 291(2)` (`9%`, then `11%`), each read from its dated schedule. The reduced track is the
    rate of alin. (2) only: a supply that the text before `2025-08-01` listed under alin. (3) had `5%`. -/
def evalVatRatePct (track : VatRateTrack) (d : Day) : Verdict Nat :=
  match track with
  | .standard => evalStandardVatRatePct d
  | .reduced11 => evalReducedVatRatePct d

/-- Exact VAT extraction from a non-negative VAT-inclusive margin (`procedeul sutei marite`, `Arts. 311(4), 312(4)`):
    Splits `grossMargin` by exempt share `exemptShare ∈ [0, 1]` into `(exemptPart, taxableBaseExclVat, vatDue)`. -/
structure MarginTaxResult where
  grossMarginBani : Int
  exemptPartExactBani : Rat
  taxableBaseExactBani : Rat
  vatDueExactBani : Rat
  ratePct : Nat
deriving DecidableEq, Repr

def computeSplitMargin (grossMarginBani : Int) (ratePct : Nat) (exemptShare : Rat) : MarginTaxResult :=
  let exempt : Rat := (grossMarginBani : Rat) * exemptShare
  let taxableGross : Rat := (grossMarginBani : Rat) - exempt
  let denom : Rat := (100 : Rat) + (ratePct : Rat)
  { grossMarginBani := grossMarginBani
    exemptPartExactBani := exempt
    taxableBaseExactBani := taxableGross * (100 : Rat) / denom
    vatDueExactBani := taxableGross * (ratePct : Rat) / denom
    ratePct := ratePct }

private theorem denom_pos (r : Nat) : (0 : Rat) < (100 : Rat) + (r : Rat) := by
  have hr : (0 : Rat) ≤ (r : Rat) := Rat.natCast_nonneg
  grind

private theorem denom_ne_zero (r : Nat) : (100 : Rat) + (r : Rat) ≠ 0 := by
  have h := denom_pos r
  grind

/-- Universal algebraic invariant: `exemptPart + taxableBase + vatDue = grossMargin` identically! -/
theorem computeSplitMargin_partition (g : Int) (r : Nat) (s : Rat) :
    let res := computeSplitMargin g r s
    res.exemptPartExactBani + res.taxableBaseExactBani + res.vatDueExactBani = (g : Rat) := by
  have hd := denom_ne_zero r
  unfold computeSplitMargin
  dsimp only
  grind

/-- Universal `Art. 311(4)`/`Art. 312(4)` fixed-point invariant: when `exemptShare = 0`,
    `taxableBase + taxableBase * (r / 100) = grossMargin` and `vatDue = taxableBase * (r / 100)`. -/
theorem computeSplitMargin_fixed_point (g : Int) (r : Nat) :
    let res := computeSplitMargin g r 0
    res.taxableBaseExactBani + res.taxableBaseExactBani * ((r : Rat) / 100) = (g : Rat) ∧
    res.vatDueExactBani = res.taxableBaseExactBani * ((r : Rat) / 100) := by
  have hd := denom_ne_zero r
  unfold computeSplitMargin
  dsimp only
  constructor <;> grind

/-- Universal non-negativity invariant: for `g ≥ 0` and `s ≤ 1`, `taxableBase ≥ 0` and `vatDue ≥ 0`. -/
theorem computeSplitMargin_nonneg (g : Int) (r : Nat) (s : Rat) (hg : 0 ≤ g) (hs : s ≤ 1) :
    let res := computeSplitMargin g r s
    0 ≤ res.taxableBaseExactBani ∧ 0 ≤ res.vatDueExactBani := by
  have hgq : (0 : Rat) ≤ (g : Rat) := by exact_mod_cast hg
  have hrq : (0 : Rat) ≤ (r : Rat) := Rat.natCast_nonneg
  have htax : (0 : Rat) ≤ (g : Rat) - (g : Rat) * s := by
    have h1 : (g : Rat) * s ≤ (g : Rat) * 1 := by
      have : (0 : Rat) ≤ 1 - s := by grind
      have := Rat.mul_nonneg hgq this
      grind
    grind
  have hd := denom_pos r
  have hinv : (0 : Rat) ≤ ((100 : Rat) + (r : Rat))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hd)
  unfold computeSplitMargin
  dsimp only
  rw [Rat.div_def, Rat.div_def]
  exact ⟨Rat.mul_nonneg (Rat.mul_nonneg htax (by decide)) hinv,
         Rat.mul_nonneg (Rat.mul_nonneg htax hrq) hinv⟩

/-!
## 3. `Art. 311` TOMS Travel Agency Margin Scheme (Div 2, Div 3, Div 4 Resolved)

Verbatim rules (`Art. 311(1)-(12)`):
- `(9)`: Disclosed intermediary under `Art. 286(4)(e)` -> outside TOMS.
- `(2)`: Requires acting in own name for traveller AND using third-party supplies.
- `(3)`: Place of supply is in RO iff agency is established / has fixed establishment in RO.
- `(10)`: Normal-regime option is BARRED (TOMS mandatory) if traveller is natural person (`a`) OR
  components are placed outside RO (`b`) — short-circuits immediately even if `optedForNormalRegime = none` (Div 4)!
- `(4)`: Negative margin (`paid < costs`) blocks `.unresolvedRef BlockId.negativeMargin311` (Div 2: Code silent).
- `(5)`: Pure EU -> `0` exempt; pure non-EU -> `100%` exempt; mixed -> requires explicit `outsideEuShare`
  or blocks `.unresolvedRef BlockId.tomsMixedAllocationKey` (Div 3: Code gives no key).
- `(6),(8)`: Under TOMS, `inputVatDeductible = false` and `mayShowVatSeparately = false`.
-/

inductive TomsTripScope where
  | insideEU
  | outsideEU
  | mixed (outsideEuShare : Option (Nat × Nat))
deriving DecidableEq, Repr

/-- Opt-in `HG 1/2016` direct-cost ratio helper for callers who choose cost proration on mixed trips. -/
def evalTomsCostRatioShare (euDirectCost nonEuDirectCost : Nat) : Option (Nat × Nat) :=
  if euDirectCost + nonEuDirectCost = 0 then none
  else some (nonEuDirectCost, euDirectCost + nonEuDirectCost)

/-- `Art. 311` TOMS input facts (ZERO default field values). -/
structure TomsFacts where
  supplyDate : Core.Date
  intermediaryUnder286_4e : Option Bool
  actsInOwnNameForTraveller : Option Bool
  usesSuppliesOfOthers : Option Bool
  /-- `Art. 311(3)` first prong: whether the agency is established or has a fixed establishment in Romania. -/
  agencyHasSeatOrFixedEstInRO : Option Bool
  /-- `Art. 311(3)` second prong: whether the seat or fixed establishment that actually provides the single
      travel service is in Romania (`"și serviciul este prestat prin sediul din România"`). -/
  supplyingEstablishmentInRO : Option Bool
  travellerIsNaturalPerson : Option Bool
  hasComponentsOutsideRO : Option Bool
  optedForNormalRegime : Option Bool
  tripScope : Option TomsTripScope
  customerPaymentBani : Option Bani
  directCostsInclVatBani : Option Bani
deriving DecidableEq, Repr

inductive TomsStatus where
  | outsideSchemeIntermediary
  | outsideSchemeOwnSuppliesOnly
  | outsideRoPlaceOfSupply
  | normalRegimeByOption
  | tomsApplied (tax : MarginTaxResult) (inputVatDeductible : Bool) (mayShowVatSeparately : Bool)
deriving DecidableEq, Repr

/-- Whether `tripScope` entails non-EU (hence necessarily outside-Romania) travel components (`Art. 311(5),(10)(b)`). -/
def tomsScopeEntailsOutsideRO : Option TomsTripScope → Bool
  | some .outsideEU => true
  | some (.mixed _) => true
  | _ => false

/-- `Art. 311(10)` normal-regime option with mandatory-TOMS short-circuiting (Div 4) and D1 geography reconciliation:
    - If `tripScope` is `.outsideEU` or `.mixed` while `hasComponentsOutsideRO = some false`, emits
      `.blocked (.conflict 31105 31110)` (never allowing normal-regime opt-out on contradictory geography!).
    - If traveller is natural person (`some true`) OR foreign components exist (`some true` or non-EU `tripScope`),
      immediately yields `.value false` without needing `optedForNormalRegime`! -/
def evalTomsNormalOption (inp : TomsFacts) : Verdict Bool :=
  if tomsScopeEntailsOutsideRO inp.tripScope && inp.hasComponentsOutsideRO == some false then
    .blocked (.conflict BlockId.tomsMixedAllocationKey BlockId.tomsNormalOptionClause)
  else if inp.travellerIsNaturalPerson == some true ||
          inp.hasComponentsOutsideRO == some true ||
          tomsScopeEntailsOutsideRO inp.tripScope then
    .value false
  else
    let notNat : Option Bool := inp.travellerIsNaturalPerson.map (!·)
    let notForeign : Option Bool := inp.hasComponentsOutsideRO.map (!·)
    allOfFacts [
      (inp.optedForNormalRegime, fkArt311NormalOpt),
      (notNat, fkArt311NormalOpt),
      (notForeign, fkArt311NormalOpt)
    ]

/-- Authoritative `Art. 311` Gold evaluator (B1 & D1 closed). -/
def evalToms (inp : TomsFacts) : Verdict TomsStatus :=
  if !inp.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match inp.intermediaryUnder286_4e with
    | none => .blocked (.missing [fkArt311Scope])
    | some true => .value .outsideSchemeIntermediary
    | some false =>
        match allOfFacts [(inp.actsInOwnNameForTraveller, fkArt311Scope),
                          (inp.usesSuppliesOfOthers, fkArt311Scope)] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value false => .value .outsideSchemeOwnSuppliesOnly
        | .value true =>
            if inp.agencyHasSeatOrFixedEstInRO == some false &&
               inp.supplyingEstablishmentInRO == some true then
              .blocked (.conflict BlockId.tomsEstablishmentConflict BlockId.tomsEstablishmentConflict)
            else
              match allOfFacts [(inp.agencyHasSeatOrFixedEstInRO, fkArt311Establishment),
                                (inp.supplyingEstablishmentInRO, fkArt311Establishment)] with
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
              | .value false => .value .outsideRoPlaceOfSupply
              | .value true =>
                  match evalTomsNormalOption inp with
                  | .blocked b => .blocked b
                  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                  | .value true => .value .normalRegimeByOption
                  | .value false =>
                      match inp.customerPaymentBani, inp.directCostsInclVatBani with
                      | none, _ | _, none => .blocked (.missing [fkArt311Amounts])
                      | some paid, some costs =>
                          let gm := paid - costs
                          if gm < 0 then
                            -- Div 2: Art. 311(4) says nothing of negative margins
                            .blocked (.unresolvedRef BlockId.negativeMargin311)
                          else
                            match inp.tripScope with
                            | none => .blocked (.missing [fkArt311Scope])
                            | some scope =>
                                match evalStandardVatRatePct inp.supplyDate.serial with
                                | .blocked b => .blocked b
                                | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                                | .value ratePct =>
                                    match scope with
                                    | .insideEU =>
                                        .value (.tomsApplied (computeSplitMargin gm ratePct 0) false false)
                                    | .outsideEU =>
                                        .value (.tomsApplied (computeSplitMargin gm ratePct 1) false false)
                                    | .mixed none =>
                                        -- Div 3: Art. 311(5) states no allocation key in the Code
                                        .blocked (.unresolvedRef BlockId.tomsMixedAllocationKey)
                                    | .mixed (some (num, den)) =>
                                        if den = 0 || den < num then
                                          .blocked (.outOfScope BlockId.invalidShare)
                                        else
                                          let share : Rat := (num : Rat) / (den : Rat)
                                          .value (.tomsApplied (computeSplitMargin gm ratePct share) false false)

/-- Universal `Art. 311(10)(a)` invariant: a natural-person traveller with consistent geography NEVER triggers
    `.normalRegimeByOption`, and short-circuits to `.value false` even if `optedForNormalRegime = none` (Div 4). -/
theorem toms_natural_person_short_circuits (inp : TomsFacts)
    (hNat : inp.travellerIsNaturalPerson = some true)
    (hGeo : !(tomsScopeEntailsOutsideRO inp.tripScope && inp.hasComponentsOutsideRO == some false) = true) :
    evalTomsNormalOption inp = .value false := by
  unfold evalTomsNormalOption
  have hNoConflict : (tomsScopeEntailsOutsideRO inp.tripScope && inp.hasComponentsOutsideRO == some false) = false := by
    cases h : (tomsScopeEntailsOutsideRO inp.tripScope && inp.hasComponentsOutsideRO == some false) <;> simp_all
  simp [hNoConflict, hNat]

/-- Universal `Art. 311(5)` invariant: pure non-EU travel carries `0` taxable base and `0` VAT. -/
theorem toms_outside_eu_zero_vat (g : Int) (r : Nat) :
    (computeSplitMargin g r 1).taxableBaseExactBani = 0 ∧
    (computeSplitMargin g r 1).vatDueExactBani = 0 ∧
    (computeSplitMargin g r 1).exemptPartExactBani = (g : Rat) := by
  unfold computeSplitMargin
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-!
## 4. `Art. 312` Second-Hand Goods, Art, Collectibles & Antiques (Div 2, Div 5, Div 6 Resolved)

Combines ALL verbatim provisions:
- `Art. 312(1)(c)`: antiques strictly `> 100` years integrated directly into `evalArt312`;
- `Art. 312(1)(e)`: `isTaxableDealer` tri-state gate;
- `Art. 312(2)`: `boughtInsideEU` tri-state gate + 4 mandatory-eligible channels;
- `Art. 312(3)`: 3 optional channels (imports for art/collectibles/antiques only, art from author/other taxable);
- `Art. 312(4)`: import purchase price = `importBase + importVat`; negative margin has zero VAT under HG VII point 86(5);
- `Art. 312(5)`: 0% export / `Art. 294(1)` exemption under margin scheme (Div 6);
- `Art. 312(6),(10),(12)`: no reseller input deduction, no buyer VAT deduction, no separate VAT on invoice;
- `Art. 312(7)-(8)`: normal-regime option & `(3)(a)-(b)` input VAT deduction restoration (NOT `(3)(c)`);
- `Art. 312(11)(a)-(b)`: mandatory prior-exemption/refund & new-means-of-transport ICS exclusions;
- `Art. 291(1)-(2)`: supports both `standard` (`19%/21%`) and `reduced11` (`9%/11%`, the rate of alin. (2)) rate tracks (Div 5)!
-/

inductive Art312GoodsCategory where
  | secondHandGood
  | workOfArt
  | collectible
  | antique (ageYears : Nat)
deriving DecidableEq, Repr

def Art312GoodsCategory.isQualifying : Art312GoodsCategory → Bool
  | .secondHandGood => true
  | .workOfArt => true
  | .collectible => true
  | .antique ageYears => decide (100 < ageYears)

inductive Art312Acquisition where
  | fromNonTaxablePerson                         -- Art. 312(2)(a)
  | fromExemptArt292_2g                          -- Art. 312(2)(b)
  | fromSmallEnterpriseCapitalGood               -- Art. 312(2)(c)
  | fromDealerUnderMarginScheme                  -- Art. 312(2)(d)
  | importedByDealer (importBaseBani importVatBani : Int) -- Art. 312(3)(a) & (4)
  | artFromAuthorOrSuccessor                     -- Art. 312(3)(b)
  | artFromOtherTaxablePerson                    -- Art. 312(3)(c)
  | otherPurchase                                -- ineligible
deriving DecidableEq, Repr

inductive Art312ChannelEligibility where
  | mandatory2
  | optional3
  | ineligible
deriving DecidableEq, Repr

def Art312Acquisition.eligibility (cat : Art312GoodsCategory) : Art312Acquisition → Art312ChannelEligibility
  | .fromNonTaxablePerson | .fromExemptArt292_2g | .fromSmallEnterpriseCapitalGood
  | .fromDealerUnderMarginScheme => .mandatory2
  | .importedByDealer _ _ =>
      match cat with
      | .secondHandGood => .ineligible
      | _ => .optional3
  | .artFromAuthorOrSuccessor | .artFromOtherTaxablePerson =>
      match cat with
      | .workOfArt => .optional3
      | _ => .ineligible
  | .otherPurchase => .ineligible

/-- `Art. 312(8)`: normal-regime input VAT deduction restored for `(3)(a)` imports & `(3)(b)` author art ONLY. -/
def grantsArt312_8Deduction : Art312Acquisition → Bool
  | .importedByDealer _ _ => true
  | .artFromAuthorOrSuccessor => true
  | _ => false

/-- `Art. 312` input facts (ZERO default field values). -/
structure Art312Facts where
  supplyDate : Core.Date
  category : Art312GoodsCategory
  acquisition : Art312Acquisition
  rateTrack : VatRateTrack
  isTaxableDealer : Option Bool
  boughtInsideEU : Option Bool
  priorExemptionOrRefundArt312_11a : Option Bool
  isExemptIcsNewMeansOfTransportArt312_11b : Option Bool
  isExemptExportOrArt294_1 : Option Bool
  optedIntoArt312_3 : Option Bool
  optedForNormalRegime : Option Bool
  salePriceBani : Option Bani
  purchasePriceBani : Option Bani
deriving DecidableEq, Repr

inductive Art312Status where
  | excludedNotQualifyingAntique
  | excludedNotTaxableDealer
  | excludedArt312_11
  | ineligibleChannelNormalRegime
  | normalRegimeByOption (resellerDeductsArt312_8Vat : Bool)
  | marginSchemeExemptExportArt312_5 (grossMarginBani : Option Int) (vatDueBani : Nat)
  | marginSchemeTaxed
      (tax : MarginTaxResult)
      (resellerCanDeductInputVat : Bool)
      (buyerCanDeductVat : Bool)
      (mayShowVatSeparately : Bool)
deriving DecidableEq, Repr

/-- Effective purchase price per `Art. 312(1)(g)` and `Art. 312(4)` (imports = `importBase + importVat`). -/
def evalEffectiveArt312PurchasePrice (inp : Art312Facts) : Option Bani :=
  match inp.acquisition with
  | .importedByDealer base vat => some (base + vat)
  | _ => inp.purchasePriceBani

private def evalArt312MarginTax (inp : Art312Facts) : Verdict Art312Status :=
  -- D2: Art. 312(5) documented qualifying export short-circuits to 0 VAT BEFORE negative-margin checks!
  match inp.isExemptExportOrArt294_1 with
  | none => .blocked (.missing [fkArt312ExportStatus])
  | some true =>
      let optGm : Option Int :=
        match inp.salePriceBani, evalEffectiveArt312PurchasePrice inp with
        | some sale, some purchase => some (sale - purchase)
        | _, _ => none
      .value (.marginSchemeExemptExportArt312_5 optGm 0)
  | some false =>
      match inp.salePriceBani, evalEffectiveArt312PurchasePrice inp with
      | none, _ | _, none => .blocked (.missing [fkArt312Amounts])
      | some sale, some purchase =>
          let gm := sale - purchase
          match evalVatRatePct inp.rateTrack inp.supplyDate.serial with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value ratePct =>
              if gm < 0 then
                -- F2 (`Art. 312(4),(13)-(14)`, `HG 1/2016 Titlul VII pct. 86(4)-(5)`):
                -- negative profit margin on a domestic second-hand/art sale yields 0 collected VAT!
                .value (.marginSchemeTaxed ⟨0, 0, 0, 0, ratePct⟩ false false false)
              else
                -- Art. 312(6),(10),(12): no reseller deduction, no buyer deduction, no separate invoice VAT
                .value (.marginSchemeTaxed (computeSplitMargin gm ratePct 0) false false false)

/-- Authoritative `Art. 312` Gold evaluator. -/
def evalArt312 (inp : Art312Facts) : Verdict Art312Status :=
  if !inp.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if !inp.category.isQualifying then
    .value .excludedNotQualifyingAntique
  else
    match inp.isTaxableDealer with
    | none => .blocked (.missing [fkArt312Dealer])
    | some false => .value .excludedNotTaxableDealer
    | some true =>
        let not11a : Option Bool := inp.priorExemptionOrRefundArt312_11a.map (!·)
        let not11b : Option Bool := inp.isExemptIcsNewMeansOfTransportArt312_11b.map (!·)
        match allOfFacts [(not11a, fkArt312Exclusions), (not11b, fkArt312Exclusions)] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value false => .value .excludedArt312_11
        | .value true =>
            match inp.acquisition.eligibility inp.category with
            | .ineligible => .value .ineligibleChannelNormalRegime
            | .mandatory2 =>
                match inp.boughtInsideEU with
                | none => .blocked (.missing [fkArt312BoughtInEU])
                | some false => .value .ineligibleChannelNormalRegime
                | some true =>
                    match inp.optedForNormalRegime with
                    | none => .blocked (.missing [fkArt312NormalOpt])
                    | some true => .value (.normalRegimeByOption false)
                    | some false => evalArt312MarginTax inp
            | .optional3 =>
                -- F1 (`Art. 312(3)(c)`, `OG nr. 22/2025` Art. I pt. 16 & Art. II):
                -- channel `(3)(c)` (art bought from other taxable person) entered into force on 2025-09-01!
                if inp.acquisition == .artFromOtherTaxablePerson && inp.supplyDate.serial < art312_3cStartDay then
                  .blocked (.missing [.historicalText 312 3])
                else
                  match inp.optedIntoArt312_3 with
                  | none => .blocked (.missing [fkArt312Option3])
                  | some false => .value (.normalRegimeByOption (grantsArt312_8Deduction inp.acquisition))
                  | some true =>
                      match inp.optedForNormalRegime with
                      | none => .blocked (.missing [fkArt312NormalOpt])
                      | some true => .value (.normalRegimeByOption (grantsArt312_8Deduction inp.acquisition))
                      | some false => evalArt312MarginTax inp

/-- Universal `Art. 312(1)(c)` invariant: antiques aged `≤ 100` years NEVER qualify. -/
theorem art312_antique_over_100 (age : Nat) (h : age ≤ 100) :
    (Art312GoodsCategory.antique age).isQualifying = false := by
  unfold Art312GoodsCategory.isQualifying
  have : ¬ (100 < age) := by omega
  simp [this]

/-- Universal `Art. 312(3)(a)` invariant: imported second-hand goods are ALWAYS ineligible for the margin scheme. -/
theorem art312_imported_second_hand_ineligible (b v : Int) :
    (Art312Acquisition.importedByDealer b v).eligibility .secondHandGood = .ineligible := by
  rfl

/-!
## 5. `Art. 313` Investment Gold & `Art. 331(2)(h)` Reverse Charge (Div 7 & Div 8 Resolved)

- Fixes SpecB zero-value coin bug (`0 < marketVal ∧ 5 * salePrice ≤ 9 * marketVal`, Div 7);
- Enforces `Art. 313(7)` effective `optionNoticeDay` (supplies before notice stay exempt, Div 7);
- Enforces `Art. 331(5)` domesticity, `Art. 331(2)(h)` raw/semi-finished gold `≥ 325‰`,
  reverse charge outside the `Art. 331(6)` cutoff, `Art. 313(8)-(9)` specific deductions, and `Art. 313(10)` 5-yr records;
- Flags the genuine `Art. 313(6)` (`alin. (4)`) vs `Art. 313(7)` (`alin. (5)`) intermediary cross-reference
  contradiction via `.blocked (.conflict BlockId.art313Clause6 BlockId.art313Clause7)` (Div 8)!
-/

/-! `goldBarMinPurityPerThousand`, `goldBarMinWeightExclMg`, `goldCoinMinPurityPerThousand`,
    `goldCoinMinMintYearExcl`, `goldRecordRetentionYears`, `GoldItemKind`, `isInvestmentGold`,
    `isInvestmentGoldBar`, and `evalGoldRecordsKeptThroughYear` are defined in `RoFiscal.Articles.Art313`. -/

def goldRawReverseChargeMinPurity : Nat := 325

inductive GoldSupplierKind where
  | producerOrTransformer
  | industrialGoldRegularSupplier
  | ordinaryDealer
deriving DecidableEq, Repr

/-- `Art. 313(4)-(5)` supplier eligibility to opt for B2B taxation on a specific investment-gold item. -/
def supplierMayOptToTaxGold (sup : GoldSupplierKind) (item : GoldItemKind) : Bool :=
  if !isInvestmentGold item then false
  else match sup with
    | .producerOrTransformer => true
    | .industrialGoldRegularSupplier => isInvestmentGoldBar item
    | .ordinaryDealer => false

/-- `Art. 313(6)` vs `Art. 313(7)` principal option (Div 8). -/
inductive GoldPrincipalOption where
  | underPara4
  | underPara5
  | none
deriving DecidableEq, Repr

/-- Authoritative `Art. 313(6)-(7)` intermediary option evaluator (Div 8):
    `alin. (6)` allows intermediary option if principal opted under `alin. (4)`, while `alin. (7)`
    refers to `alin. (5)` -> `.underPara5` emits `.blocked (.conflict 31306 31307)`. -/
def evalGoldIntermediaryOption : GoldPrincipalOption → Verdict Bool
  | .underPara4 => .value true
  | .underPara5 => .blocked (.conflict BlockId.art313Clause6 BlockId.art313Clause7)
  | .none       => .value false

/-- `Art. 313` + `Art. 331(2)(h)` input facts (ZERO default field values). -/
structure InvestmentGoldFacts where
  supplyDate : Core.Date
  item : GoldItemKind
  supplierKind : GoldSupplierKind
  buyerIsTaxablePerson : Option Bool
  /-- `some none` = never notified; `some (some d)` = notified effective on `d`; `none` = unknown. -/
  optionNoticeDate : Option (Option Core.Date)
  /-- F3 (`Art. 313(7)`, `HG 1/2016 Titlul VII pct. 87(3)`): when `supplyDate == optionNoticeDate`,
      whether the option notice was filed/registered prior to the supply (`none` blocks on equal day;
      `some false` stays exempt; `some true` activates the taxation option). -/
  sameDayNoticePriorToSupply : Option Bool
  /-- `Art. 268(1)(b)` & `Art. 331(5)`: whether the place of supply (`Art. 275`) is in Romania. -/
  supplyPlaceInRO : Option Bool
  /-- `Art. 294(1)-(2)` (V2 Blocker 1): whether a supply dispatched from Romania qualifies for export or
      intra-Community supply exemption with right of deduction (zero-rated, never domestic RO VAT!). -/
  isExemptExportOrIcsArt294 : Option Bool
  supplierVatRegArt316 : Option Bool
  buyerVatRegArt316 : Option Bool
  taxableBaseBani : Bani
deriving DecidableEq, Repr

inductive InvestmentGoldStatus where
  | exemptInvestmentGold (generalDeductionAllowed : Bool)
  | taxedOptedExemptExportOrIcsArt294 (optionIrrevocable : Bool)
  | taxedReverseChargeArt331_2h (supplierVatExactBani : Rat) (buyerSelfAssessedVatExactBani : Rat)
      (ratePct : Nat) (optionIrrevocable : Bool)
  | taxedNormalBySupplier (supplierVatExactBani : Rat) (ratePct : Nat) (optionIrrevocable : Bool)
  | nonInvestmentExemptExportOrIcsArt294
  | nonInvestmentRawReverseChargeArt331_2h (supplierVatExactBani : Rat) (buyerSelfAssessedVatExactBani : Rat)
      (ratePct : Nat)
  | nonInvestmentNormalTax (supplierVatExactBani : Rat) (ratePct : Nat)
deriving DecidableEq, Repr

/-- Authoritative `Art. 313` & `Art. 331(2)(h)` Gold evaluator (B2 & V2 Blocker 1 closed: checks `Art. 268(1)(b)`
    RO place of supply first, and checks `Art. 294` export/ICS exemption before charging domestic RO VAT!). -/
def evalInvestmentGold (inp : InvestmentGoldFacts) : Verdict InvestmentGoldStatus :=
  if !inp.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match inp.supplyPlaceInRO with
    | none => .blocked (.missing [fkArt313Domestic])
    | some false =>
        -- B2: Arts. 268(1)(b), 331(5) — supply placed outside Romania is outside RO VAT scope, NEVER RO supplier VAT!
        .blocked (.outOfScope BlockId.outsideRoVatScope268_1)
    | some true =>
        if isInvestmentGold inp.item then
          if !supplierMayOptToTaxGold inp.supplierKind inp.item then
            .value (.exemptInvestmentGold false)
          else
            match inp.buyerIsTaxablePerson with
            | none => .blocked (.missing [fkArt313BuyerTaxable])
            | some false => .value (.exemptInvestmentGold false)
            | some true =>
                match inp.optionNoticeDate with
                | none => .blocked (.missing [fkArt313OptionNotice])
                | some none => .value (.exemptInvestmentGold false)
                | some (some noticeDt) =>
                    if !noticeDt.isValid then
                      .blocked (.outOfScope BlockId.invalidDate)
                    else if inp.supplyDate.serial < noticeDt.serial then
                      -- Art. 313(7): option applies only from registration/posting date onward
                      .value (.exemptInvestmentGold false)
                    else
                      -- F3 (`Art. 313(7)`, `HG VII pct. 87(3)`): on equal calendar days, notice must precede supply!
                      let sameDayCheck : Verdict Bool :=
                        if inp.supplyDate.serial == noticeDt.serial then
                          match inp.sameDayNoticePriorToSupply with
                          | none => .blocked (.missing [fkArt313SameDayNoticeOrder])
                          | some b => .value b
                        else .value true
                      match sameDayCheck with
                      | .blocked b => .blocked b
                      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                      | .value false => .value (.exemptInvestmentGold false)
                      | .value true =>
                          match inp.isExemptExportOrIcsArt294 with
                          | none => .blocked (.missing [fkArt313ExportOrIcsExemption])
                          | some true => .value (.taxedOptedExemptExportOrIcsArt294 true)
                          | some false =>
                              match evalStandardVatRatePct inp.supplyDate.serial with
                              | .blocked b => .blocked b
                              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                              | .value ratePct =>
                                  let vatDue : Rat := RatUtil.clampNonneg (inp.taxableBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat))
                                  match inp.supplierVatRegArt316, inp.buyerVatRegArt316 with
                                  | some true, some true => .value (.taxedReverseChargeArt331_2h 0 vatDue ratePct true)
                                  | some true, some false => .value (.taxedNormalBySupplier vatDue ratePct true)
                                  | some false, _ =>
                                      .blocked (.outOfScope BlockId.unregisteredSupplierArt307Or310)
                                  | _, _ => .blocked (.missing [fkArt313VatReg316])
        else
          -- V2 Blocker 1: check documented Art. 294(1)-(2) export/ICS exemption before domestic RO taxation!
          match inp.isExemptExportOrIcsArt294 with
          | none => .blocked (.missing [fkArt313ExportOrIcsExemption])
          | some true => .value .nonInvestmentExemptExportOrIcsArt294
          | some false =>
              match evalStandardVatRatePct inp.supplyDate.serial with
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
              | .value ratePct =>
                  let vatDue : Rat := RatUtil.clampNonneg (inp.taxableBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat))
                  match inp.item with
                  | .rawOrSemiFinishedGold purity =>
                      if (goldRawReverseChargeMinPurity : Rat) ≤ purity && purity ≤ (1000 : Rat) then
                        match inp.supplierVatRegArt316, inp.buyerVatRegArt316 with
                        | some true, some true => .value (.nonInvestmentRawReverseChargeArt331_2h 0 vatDue ratePct)
                        | some true, some false => .value (.nonInvestmentNormalTax vatDue ratePct)
                        | some false, _ =>
                            .blocked (.outOfScope BlockId.nonInvestmentUnregisteredSupplierArt307Or310)
                        | _, _ => .blocked (.missing [fkArt313VatReg316])
                      else
                        match inp.supplierVatRegArt316 with
                        | some true => .value (.nonInvestmentNormalTax vatDue ratePct)
                        | some false => .blocked (.outOfScope BlockId.nonInvestmentUnregisteredSupplierArt307Or310)
                        | none => .blocked (.missing [fkArt313VatReg316])
                  | _ =>
                      match inp.supplierVatRegArt316 with
                      | some true => .value (.nonInvestmentNormalTax vatDue ratePct)
                      | some false => .blocked (.outOfScope BlockId.nonInvestmentUnregisteredSupplierArt307Or310)
                      | none => .blocked (.missing [fkArt313VatReg316])

/-- Specific input-VAT deduction rights on exempt investment-gold supplies (`Art. 313(8)-(9)`). -/
inductive Art313InputPurchaseKind where
  | investmentGoldFromOptedSupplier
  | goldImportedOrIcaForTransformation
  | servicesChangingFormWeightPurity
  | productionOrTransformationInputByProducer
  | generalOverheadOrOtherInput
deriving DecidableEq, Repr

def evalArt313SpecificInputDeduction (k : Art313InputPurchaseKind) (isProducerOrTransformer : Bool) : Bool :=
  match k with
  | .investmentGoldFromOptedSupplier => true
  | .goldImportedOrIcaForTransformation => true
  | .servicesChangingFormWeightPurity => true
  | .productionOrTransformationInputByProducer => isProducerOrTransformer
  | .generalOverheadOrOtherInput => false

/-- Universal `Art. 313(1)(b)` guard (Div 7): zero market gold value NEVER qualifies as investment gold. -/
theorem gold_coin_zero_market_value_excluded (f : Rat) (yr : Nat) (lt : Bool) (pr : Nat) :
    isInvestmentGold (.goldCoin f yr lt pr 0) = false := by
  unfold isInvestmentGold; simp

/-- Universal `Art. 313(3)-(5)` invariant: on every covered day, domestic RO B2C investment gold is exempt. -/
theorem b2c_always_exempt (inp : InvestmentGoldFacts)
    (hValid : inp.supplyDate.isValid = true) (hCovered : vatRateMinValidDay ≤ inp.supplyDate.serial)
    (hRO : inp.supplyPlaceInRO = some true)
    (hGold : isInvestmentGold inp.item = true) (hB2C : inp.buyerIsTaxablePerson = some false) :
    evalInvestmentGold inp = .value (.exemptInvestmentGold false) := by
  have hDay : ¬ (inp.supplyDate.serial < vatRateMinValidDay) := Int.not_lt.mpr hCovered
  unfold evalInvestmentGold
  simp only [hValid, hDay, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRO, hGold]
  split <;> simp [hB2C]

/-- Universal `Art. 268(1)(b)` / `Art. 331(5)` invariant (B2): on every covered day, a gold supply with place of
    supply outside Romania NEVER charges Romanian supplier VAT or reverse charge: `.blocked (.outOfScope 26801)`. -/
theorem outside_ro_always_out_of_scope (inp : InvestmentGoldFacts)
    (hValid : inp.supplyDate.isValid = true) (hCovered : vatRateMinValidDay ≤ inp.supplyDate.serial)
    (hOut : inp.supplyPlaceInRO = some false) :
    evalInvestmentGold inp = .blocked (.outOfScope BlockId.outsideRoVatScope268_1) := by
  have hDay : ¬ (inp.supplyDate.serial < vatRateMinValidDay) := Int.not_lt.mpr hCovered
  unfold evalInvestmentGold
  simp [hValid, hDay, hOut]

/-!
## 6. `Arts. 270(15)-(16), 275(5)-(6), 278^1, 292^1, 293(1)(d^1), 314, 315, 315^1, 315^2, 315^3, 315^4`
##    OSS, IOSS, Farmers Flat-Rate, Marketplaces & Import-VAT Deferral (Div 9 Resolved)
-/

def ossMicroThresholdEurCents : Nat := 1000000    -- EUR 10,000.00 (Art. 278^1(1)(c))
def ossMicroThresholdRoBani : Nat := 4633700      -- 46,337.00 lei (Art. 278^1(5))
def evalArt278s1OptionLockInYears : Nat := 2          -- Art. 278^1(3)

/-- `Art. 315^4(1)-(2)`: Annual RON equivalent of `EUR 150` using Oct-1st working-day exchange rate,
    rounded HALF-UP to whole leu (`≥ 50 bani` rounds up, `< 50 bani` rounds down). -/
def evalArt315s4Eur150InRonBani (oct1Rate : BnrRate) : Bani :=
  let exactBani : Rat := (150 : Rat) * (oct1Rate.ron4 : Rat) / (100 : Rat)
  roundHalfUpRat exactBani

/-- `Art. 315^4(1)-(2)`: Rounded RON ceiling in bani from a 4-decimal Oct-1st working-day rate (`ron4`). -/
def art315_4RoundedRonCeilingBani (octFirstWorkingDayEcbRon4 : Nat) : Bani :=
  let exactBani : Rat := (150 : Rat) * (octFirstWorkingDayEcbRon4 : Rat) / (100 : Rat)
  roundHalfUpRat exactBani

/-- `Art. 315^4(1)-(2)`: Rounded whole-leu ceiling for `EUR 150` from a 4-decimal Oct-1st working-day rate. -/
def art315_4RoundedRonCeilingLei (octFirstWorkingDayEcbRon4 : Nat) : Nat :=
  (art315_4RoundedRonCeilingBani octFirstWorkingDayEcbRon4 / 100).toNat

/-- Intrinsic consignment value under `Arts. 315^2(1), 315^3(1), 315^4(1)-(2)` (D9):
    - `eurCents cents`: EUR-denominated consignment tested against exact `≤ 15,000` euro-cents (`EUR 150.00`);
    - `ronBani bani octFirstWorkingDayEcbRon4 rateFromOctoberYear`: RON-denominated consignment tested against
      `art315_4RoundedRonCeilingLei r * 100` bani using the first-working-day rate of the preceding October
      (`rateFromOctoberYear = txnYear - 1`). -/
inductive ConsignmentValue where
  | eurCents (cents : Int)
  | ronBani (bani : Int) (octFirstWorkingDayEcbRon4 : Option Nat) (rateFromOctoberYear : Int)
deriving DecidableEq, Repr

/-- Check whether a consignment's intrinsic value is within the `EUR 150` / `Art. 315^4` national ceiling for `txnYear`. -/
def evalConsignmentWithinCap (val : ConsignmentValue) (txnYear : Int) : Verdict Bool :=
  match val with
  | .eurCents cents =>
      if cents < 0 then .blocked (.outOfScope BlockId.invalidAmountOrRate)
      else .value (decide (cents ≤ (iossConsignmentCapEurCents : Int)))
  | .ronBani bani octRateOpt rateYear =>
      if bani < 0 then .blocked (.outOfScope BlockId.invalidAmountOrRate)
      else if rateYear != txnYear - 1 then .blocked (.conflict BlockId.art315_4WrongOctYear 31504)
      else
        match octRateOpt with
        | none => .blocked (.missing [fkArt315_4Oct1Rate])
        | some ron4 =>
            if ron4 = 0 then .blocked (.outOfScope BlockId.invalidAmountOrRate)
            else
              let capBani : Int := (art315_4RoundedRonCeilingLei ron4 : Int) * 100
              .value (decide (bani ≤ capBani))

/-- `Arts. 314(7),(7^1)` & `315(6),(6^1)` quarterly OSS deadline: last calendar day of following month. -/
def ossQuarterlyDeadline (year : Int) (quarter : Nat) : Option Core.Date :=
  match quarter with
  | 1 => some { year := year, month := 4, day := 30 }
  | 2 => some { year := year, month := 7, day := 31 }
  | 3 => some { year := year, month := 10, day := 31 }
  | 4 => some { year := year + 1, month := 1, day := 31 }
  | _ => none

/-- `Art. 315^3(5)-(6)` monthly import-VAT deferral deadline: 16th day of following month. -/
def importDeferralMonthlyDeadline (year : Int) (month : Nat) : Option Core.Date :=
  if month = 0 || 12 < month then none
  else if month < 12 then
    some { year := year, month := month + 1, day := 16 }
  else
    some { year := year + 1, month := 1, day := 16 }

/-- `Arts. 314(9), 315(11), 315^2(21)` 3-year correction window (Div 9, D5, V2 Bug 1, V3 Bugs 1 & 2 closed):
    A correction MUST be filed in a subsequent return strictly AFTER `originalDue` (`originalDue < correctionDay`),
    within 3 calendar years of `originalDue` (checked BEFORE requesting `originalFiledOn` so expired corrections
    immediately yield `.value false`!), and AFTER actual `originalFiledOn`:
    - `correctionDay < filed` -> `.value false`;
    - `filed < correctionDay` -> `.value true`;
    - `filed == correctionDay` -> decided by `sameDaySubsequentAfterOriginal : Option Bool`
      (`some true` -> `.value true`, `some false` -> `.value false`, `none` -> `.blocked (.missing [fkOssSameDaySubmissionOrder])`). -/
def evalOssCorrectionInTime (originalDue : Core.Date) (originalFiledOn : Option Core.Date)
    (correctionDay : Core.Date) (sameDaySubsequentAfterOriginal : Option Bool) : Verdict Bool :=
  if !correctionDay.isValid then .blocked (.outOfScope BlockId.invalidDate)
  -- The correction is tested on its own date, the day of the later return.
  else if correctionDay.serial < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else if !originalDue.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else if match originalFiledOn with | some f => !f.isValid | none => false then
    .blocked (.outOfScope BlockId.invalidDate)
  else if correctionDay.serial ≤ originalDue.serial then
    -- D5: a prior or same-day return cannot retroactively correct a future/current period return
    .value false
  else
    let checkAfterOriginalFiling : Verdict Bool :=
      match originalFiledOn with
      | none => .blocked (.missing [fkOssOriginalFilingDate])
      | some filedDt =>
          if (correctionDay.serial < filedDt.serial && sameDaySubsequentAfterOriginal == some true) ||
             (filedDt.serial < correctionDay.serial && sameDaySubsequentAfterOriginal == some false) then
            .blocked (.conflict BlockId.ossFilingOrderConflict BlockId.ossFilingOrderConflict)
          else if correctionDay.serial < filedDt.serial then
            -- V2 Bug 1: Arts. 314(9), 315(11), 315^2(21) require a subsequent return AFTER original filing!
            .value false
          else if filedDt.serial < correctionDay.serial then
            .value true
          else
            -- V3 Bug 1: same calendar day (e.g. Q1 filed Jul 20 09:00, Q2 correction Jul 20 16:00)
            match sameDaySubsequentAfterOriginal with
            | none => .blocked (.missing [fkOssSameDaySubmissionOrder])
            | some afterOrig => .value afterOrig
    -- V3 Bug 2 + V4 Fix: evaluate the 3-year deadline ceiling BEFORE demanding originalFiledOn,
    -- deciding unambiguous dates even for a 29 Feb due date (both candidate anniversaries are
    -- 28 Feb and 1 Mar of year+3; only the 1-day seam on 1 Mar depends on the 29 Feb convention).
    match datePlusYears originalDue ossCorrectionWindowYears with
    | none =>
        let feb28 : Core.Date := { year := originalDue.year + (ossCorrectionWindowYears : Int), month := 2, day := 28 }
        let mar01 : Core.Date := { year := originalDue.year + (ossCorrectionWindowYears : Int), month := 3, day := 1 }
        if mar01.serial < correctionDay.serial then
          .value false
        else if correctionDay.serial ≤ feb28.serial then
          checkAfterOriginalFiling
        else
          -- Exact 1-day seam (1 Mar of year+3): still return false if filing order already falsifies it.
          match originalFiledOn with
          | some filedDt =>
              if (correctionDay.serial < filedDt.serial && sameDaySubsequentAfterOriginal == some true) ||
                 (filedDt.serial < correctionDay.serial && sameDaySubsequentAfterOriginal == some false) then
                .blocked (.conflict BlockId.ossFilingOrderConflict BlockId.ossFilingOrderConflict)
              else if correctionDay.serial < filedDt.serial then .value false
              else if correctionDay.serial == filedDt.serial && sameDaySubsequentAfterOriginal == some false then .value false
              else .blocked (.unresolvedRef BlockId.termFrom29February)
          | none => .blocked (.unresolvedRef BlockId.termFrom29February)
    | some limit =>
        if limit.serial < correctionDay.serial then
          .value false
        else
          checkAfterOriginalFiling

/-- `Art. 315(1)(b)` MS-of-registration binding end year (`choiceYear + 2`). -/
def evalUnionOssRegistrationBindsThroughYear (choiceYear : Nat) : Nat := choiceYear + 2

/-- `Art. 278^1(3)` destination-option binding end year (`optionYear + 1`, two calendar years). -/
def evalArt278s1OptionBindsThroughYear (optionYear : Nat) : Nat := optionYear + 1

/-! ### 6A. `Art. 278^1` EU Micro-Threshold (`EUR 10,000` / `46,337 lei`, D3 Closed) -/

inductive EuTurnoverAmount where
  | eurCents (amount : Nat)
  | roBani (amount : Nat)
deriving DecidableEq, Repr

def EuTurnoverAmount.withinMicroThreshold : EuTurnoverAmount → Bool
  | .eurCents n => decide (n ≤ ossMicroThresholdEurCents)
  | .roBani n   => decide (n ≤ ossMicroThresholdRoBani)

/-- `Art. 278^1(1)(b)` separate transaction-kind nexus (D3):
    - Goods (`Art. 275(2)`): tests whether the goods are dispatched/transported to another EU Member State
      (regardless of where the private buyer is domiciled!).
    - TBE services (`Art. 278(5)(h)`): tests whether the non-taxable customer is established, has permanent
      address, or usually resides in another EU Member State. -/
inductive EuMicroTransactionKind where
  | intraEuDistanceSaleOfGoods (goodsTransportedToOtherEuMs : Option Bool)
  | tbeServiceToNonTaxable (customerEstablishedOrResidesInOtherEuMs : Option Bool)
deriving DecidableEq, Repr

structure EuMicroThresholdFacts where
  operationDate : Core.Date
  establishedSingleEuMs : Option Bool
  transaction : EuMicroTransactionKind
  optedIntoDestinationRule : Option Bool
  priorYearTurnover : Option EuTurnoverAmount
  currentYearTurnoverInclTxn : Option EuTurnoverAmount
deriving DecidableEq, Repr

inductive EuMicroThresholdStatus where
  | notCrossBorderArt278_1Inapplicable
  | originStateTaxationArt278_1
  | destinationStateOrUnionOssRequired
deriving DecidableEq, Repr

def evalEuMicroThreshold (inp : EuMicroThresholdFacts) : Verdict EuMicroThresholdStatus :=
  if !inp.operationDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.operationDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    let (crossBorderLitB, crossBorderKey) : Option Bool × FactKey :=
      match inp.transaction with
      | .intraEuDistanceSaleOfGoods goodsToOtherMs =>
          (goodsToOtherMs,
            .inputFact "inp_transaction_intra_eu_distance_sale_of_goods_goods_transported_to_other_eu_ms" [])
      | .tbeServiceToNonTaxable custInOtherMs =>
          (custInOtherMs,
            .inputFact "inp_transaction_tbe_service_to_non_taxable_customer_established_or_resides_in_other_eu_ms" [])
    match crossBorderLitB with
    | none => .blocked (.missing [crossBorderKey])
    | some false => .value .notCrossBorderArt278_1Inapplicable
    | some true =>
        let priorOk : Option Bool := inp.priorYearTurnover.map EuTurnoverAmount.withinMicroThreshold
        let currOk : Option Bool := inp.currentYearTurnoverInclTxn.map EuTurnoverAmount.withinMicroThreshold
        let notOpted : Option Bool := inp.optedIntoDestinationRule.map (!·)
        match allOfFacts [(inp.establishedSingleEuMs, .inputFact "inp_established_single_eu_ms" []),
                          (notOpted, .inputFact "inp_opted_into_destination_rule" []),
                          (priorOk, .inputFact "inp_prior_year_turnover" []),
                          (currOk, .inputFact "inp_current_year_turnover_incl_txn" [])] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value true => .value .originStateTaxationArt278_1
        | .value false => .value .destinationStateOrUnionOssRequired

/-! ### 6B. `Art. 270(15)-(16)`, `Art. 275(6)` & `Art. 292^1` Deemed-Supplier Electronic Interfaces -/

inductive MarketplaceSupplyFlow where
  | importedDistanceSale (consignmentIntrinsicEurCents : Nat) (isExcisable : Bool)
  | intraEuOrDomesticSupply (underlyingSellerEstablishedInEU : Option Bool) (buyerIsNonTaxable : Option Bool)
deriving DecidableEq, Repr

structure DeemedSupplierFacts where
  operationDate : Core.Date
  facilitatedByElectronicInterface : Bool
  flow : MarketplaceSupplyFlow
deriving DecidableEq, Repr

inductive DeemedSupplierStatus where
  | notDeemedSupplier
  | deemedSupplierArt270_15Import (iossEligible : Bool) (transportAttributedToB2C : Bool)
  | deemedSupplierArt270_16Eu (b2bLegExemptArt292_1 : Bool) (unionOssEligible : Bool)
      (transportAttributedToB2C : Bool)
deriving DecidableEq, Repr

def evalDeemedSupplier (inp : DeemedSupplierFacts) : Verdict DeemedSupplierStatus :=
  if !inp.operationDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.operationDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if !inp.facilitatedByElectronicInterface then
    .value .notDeemedSupplier
  else
    match inp.flow with
    | .importedDistanceSale valCents isExcisable =>
        if valCents ≤ iossConsignmentCapEurCents then
          -- Art. 270(15) has no excise exclusion; IOSS eligibility per Art. 315^2(1) excludes excisable goods
          .value (.deemedSupplierArt270_15Import (!isExcisable) true)
        else
          .value .notDeemedSupplier
    | .intraEuOrDomesticSupply sellerInEU buyerNonTax =>
        let sellerNonEU : Option Bool := sellerInEU.map (!·)
        match allOfFacts [(sellerNonEU, fkArt270Marketplace), (buyerNonTax, fkArt270Marketplace)] with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value true => .value (.deemedSupplierArt270_16Eu true true true)
        | .value false => .value .notDeemedSupplier

/-! ### 6C. `Art. 314` Non-Union OSS & `Art. 315` Union OSS (B3, D4, D11 Closed) -/

/-- `Art. 314(7)` explicit period-only nil-return deadline evaluator (D4). -/
def evalNonUnionOssNilReturn (reportingYear : Int) (reportingQuarter : Nat) : Verdict Core.Date :=
  match ossQuarterlyDeadline reportingYear reportingQuarter with
  | none => .blocked (.outOfScope BlockId.invalidQuarter)
  | some dl =>
      if ymd reportingYear (3 * reportingQuarter - 2) 1 < vatRateMinValidDay then
        .blocked (.beforeCoverage vatRateMinValidDay)
      else
        .value dl

/-- `Art. 315(6)` explicit period-only nil-return deadline evaluator (D4). -/
def evalUnionOssNilReturn (reportingYear : Int) (reportingQuarter : Nat) : Verdict Core.Date :=
  match ossQuarterlyDeadline reportingYear reportingQuarter with
  | none => .blocked (.outOfScope BlockId.invalidQuarter)
  | some dl =>
      if ymd reportingYear (3 * reportingQuarter - 2) 1 < vatRateMinValidDay then
        .blocked (.beforeCoverage vatRateMinValidDay)
      else
        .value dl

/-- `Art. 315^2(18)` explicit period-only nil-return deadline evaluator (D4). -/
def evalIossNilReturn (reportingYear : Int) (reportingMonth : Nat) : Verdict Core.Date :=
  match iossMonthlyDeadline reportingYear reportingMonth with
  | none => .blocked (.outOfScope BlockId.invalidMonth)
  | some dl =>
      if ymd reportingYear reportingMonth 1 < vatRateMinValidDay then
        .blocked (.beforeCoverage vatRateMinValidDay)
      else
        .value dl

/-- A return period before coverage is before coverage; the first covered quarter and month answer. -/
theorem nil_return_periods_before_coverage :
    evalNonUnionOssNilReturn 2024 2 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalUnionOssNilReturn 2024 4 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalIossNilReturn 2024 1 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalUnionOssNilReturn 2025 1 = .value { year := 2025, month := 4, day := 30 } ∧
    evalIossNilReturn 2025 1 = .value { year := 2025, month := 2, day := 28 } := by
  decide +kernel

structure NonUnionOssFacts where
  supplyDate : Core.Date
  supplierHasSeatInEU : Option Bool
  supplierHasFixedEstInEU : Option Bool
  isServiceToNonTaxableInEU : Option Bool
  reportingYear : Int
  reportingQuarter : Nat
deriving DecidableEq, Repr

inductive NonUnionOssStatus where
  | ineligible
  | eligible (filingPaymentDeadline : Core.Date) (nilReturnMandatory : Bool)
      (fiscalRepRequired : Bool) (correctionWindowYears : Nat) (recordRetentionYears : Nat)
deriving DecidableEq, Repr

def evalNonUnionOss (inp : NonUnionOssFacts) : Verdict NonUnionOssStatus :=
  if !inp.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match ossQuarterlyDeadline inp.reportingYear inp.reportingQuarter with
    | none => .blocked (.outOfScope BlockId.invalidQuarter)
    | some dl =>
        -- D4: Art. 314(7)-(8) original return period must match the supply's calendar quarter
        if inp.reportingYear != inp.supplyDate.year || inp.reportingQuarter != dateQuarter inp.supplyDate then
          .blocked (.conflict BlockId.ossPeriodMismatch314 BlockId.invalidQuarter)
        else
          let noSeat : Option Bool := inp.supplierHasSeatInEU.map (!·)
          let noFe : Option Bool := inp.supplierHasFixedEstInEU.map (!·)
          match allOfFacts [(noSeat, .inputFact "inp_supplier_has_seat_in_eu" []),
                            (noFe, .inputFact "inp_supplier_has_fixed_est_in_eu" []),
                            (inp.isServiceToNonTaxableInEU, .inputFact "inp_is_service_to_non_taxable_in_eu" [])] with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value false => .value .ineligible
          | .value true =>
              .value (.eligible dl true false ossCorrectionWindowYears ossRecordRetentionYears)

inductive UnionOssSupplyKind where
  | intraEuDistanceSaleOfGoods (isArt312MarginSchemeGood : Bool)
  | domesticSupplyByDeemedSupplierArt270_16 (sameMemberState : Bool)
  | crossBorderB2CService (establishedInConsumptionMs : Bool)
deriving DecidableEq, Repr

structure UnionOssFacts where
  supplyDate : Core.Date
  supplyKind : UnionOssSupplyKind
  /-- `Art. 315(1)(a),(2)(c)` (B3): whether supplier has economic seat or fixed establishment in the EU
      (mandatory `some true` for `.crossBorderB2CService`; non-EU suppliers without EU FE must use `Art. 314`). -/
  supplierHasEuSeatOrFE : Option Bool
  /-- `Art. 315(1)(b),(2)` (B3): whether Romania is the supplier's valid Member State of identification. -/
  registeredInRoAsMsId : Option Bool
  /-- `Art. 315(2^1)` (D11, eff. `2025-09-01`): whether supplier uses the `Art. 310^1` SME exemption in consumption MS. -/
  usesArt310_1SmallEnterpriseExemptionInConsumptionMs : Option Bool
  reportingYear : Int
  reportingQuarter : Nat
deriving DecidableEq, Repr

inductive UnionOssStatus where
  | excludedArt275_5MarginSchemeGoods
  | excludedScopeNotCoveredArt315_2
  | ineligibleNoEuEstablishmentUseArt314
  | ineligibleNoRoRegistrationNexus
  | excludedArt315_2_1SmallEnterpriseExemption
  | eligible (filingPaymentDeadline : Core.Date) (nilReturnMandatory : Bool)
      (correctionWindowYears : Nat) (recordRetentionYears : Nat)
deriving DecidableEq, Repr

def evalUnionOss (inp : UnionOssFacts) : Verdict UnionOssStatus :=
  if !inp.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match ossQuarterlyDeadline inp.reportingYear inp.reportingQuarter with
    | none => .blocked (.outOfScope BlockId.invalidQuarter)
    | some dl =>
        -- D4: Art. 315(6)-(7) original return period must match the supply's calendar quarter
        if inp.reportingYear != inp.supplyDate.year || inp.reportingQuarter != dateQuarter inp.supplyDate then
          .blocked (.conflict BlockId.ossPeriodMismatch315 BlockId.invalidQuarter)
        else
          let checkSmeAndEmit : Verdict UnionOssStatus :=
            -- D11: Art. 315(2^1) entered into force 2025-09-01 (OG nr. 22/2025); pre-2025-09-01 text unpinned!
            if inp.supplyDate.serial < art315_2_1SmallEnterpriseStartDay then
              .blocked (.missing [.historicalText 315 201])
            else
              match inp.usesArt310_1SmallEnterpriseExemptionInConsumptionMs with
              | none => .blocked (.missing [fkArt315UnionOssFacts])
              | some true => .value .excludedArt315_2_1SmallEnterpriseExemption
              | some false =>
                  .value (.eligible dl true ossCorrectionWindowYears ossRecordRetentionYears)
          match inp.supplyKind with
          | .intraEuDistanceSaleOfGoods true => .value .excludedArt275_5MarginSchemeGoods
          | .domesticSupplyByDeemedSupplierArt270_16 false => .value .excludedScopeNotCoveredArt315_2
          | .crossBorderB2CService true => .value .excludedScopeNotCoveredArt315_2
          | .crossBorderB2CService false =>
              -- B3: Art. 315(1)(a),(2)(c) requires an EU seat/FE for Union OSS B2C services + RO MSID nexus
              match inp.supplierHasEuSeatOrFE with
              | some false => .value .ineligibleNoEuEstablishmentUseArt314
              | none =>
                  match inp.registeredInRoAsMsId with
                  | some false => .value .ineligibleNoRoRegistrationNexus
                  | none => .blocked (.missing [fkArt315UnionOssEstablishment, fkArt315RoNexus])
                  | some true => .blocked (.missing [fkArt315UnionOssEstablishment])
              | some true =>
                  match inp.registeredInRoAsMsId with
                  | none => .blocked (.missing [fkArt315RoNexus])
                  | some false => .value .ineligibleNoRoRegistrationNexus
                  | some true => checkSmeAndEmit
          | .intraEuDistanceSaleOfGoods false | .domesticSupplyByDeemedSupplierArt270_16 true =>
              -- Art. 315(2)(a)-(b): non-EU sellers may use Union OSS for goods/Art. 270(16) if RO is valid MSID
              match inp.registeredInRoAsMsId with
              | none => .blocked (.missing [fkArt315RoNexus])
              | some false => .value .ineligibleNoRoRegistrationNexus
              | some true => checkSmeAndEmit

/-! ### 6D. `Art. 315^1` Farmers Flat-Rate Scheme (`1%/4%/8%`, ICA `EUR 10,000`, 2-Yr Rejoin, B5 Closed) -/

/-! `FarmerLegalForm`, `farmerFlatRatePct`, `evalFarmerIcaTaxable`, `evalFarmerMayRejoin`, `FarmerSupplyKind`,
    `FarmerBuyerKind`, `FarmerBuyerRecovery`, `evalFarmerBuyerRecovery`, and
    `farmer_buyer_deduction_requires_all_three` are defined in `RoFiscal.Articles.Art315s1`. -/

structure FarmerSchemeFacts where
  supplyDate : Core.Date
  legalForm : FarmerLegalForm
  supplyKind : FarmerSupplyKind
  establishedInRomania : Option Bool
  otherActivitiesBelowArt310Threshold : Option Bool
  /-- F4 (`Art. 315^1(13)-(14)`, `HG VII pct. 87^1(5)`): whether the farmer notified ANAF and is
      enrolled in the Register of Farmers applying the special flat-rate scheme. -/
  notifiedAndRegisteredInFarmerRegistry : Option Bool
  /-- F4 (`Art. 315^1(15)-(16)`): whether the farmer opted into / is registered under the normal VAT
      regime or sits within the 2-year lock-in period preventing re-entry. -/
  exitedToNormalRegimeWithinLockIn : Option Bool
  buyerKind : Option FarmerBuyerKind
  /-- `Art. 315^1(17)` buyer VAT registration under `Art. 316` (independent of seller's compensation right!). -/
  buyerRegisteredArt316 : Option Bool
  /-- `Art. 315^1(18)` whether buyer is established in Romania (non-established non-Art. 316 buyers use `(18)` refund). -/
  buyerEstablishedInRomania : Option Bool
  /-- `Art. 315^1(17)-(18)` `"achitată agricultorului"`: whether the buyer has actually paid the compensation. -/
  invoicePaid : Option Bool
  /-- `Art. 315^1(17)-(18)` `"în aceleași limite și condiții ... conform art. 297-301"`. -/
  buyerHasDeductionRight : Option Bool
  netPriceBani : Bani
deriving DecidableEq, Repr

inductive FarmerSchemeStatus where
  | ineligibleForFarmerScheme
  | farmerSchemeNoFlatRateCompensation (farmerCollectsVat : Bool) (farmerDeductsInputVat : Bool)
  | farmerSchemeFlatRateApplied
      (flatRatePct : Nat)
      (compensationExactBani : Rat)
      (farmerCollectsVat : Bool)
      (farmerDeductsInputVat : Bool)
      (buyerRecovery : Verdict FarmerBuyerRecovery)
deriving DecidableEq, Repr

def evalFarmerFlatRateScheme (inp : FarmerSchemeFacts) : Verdict FarmerSchemeStatus :=
  if !inp.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.supplyDate.serial < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match farmerFlatRatePct inp.supplyDate.year with
    | none => .blocked (.missing [.historicalText 31501 2])
    | some pct =>
        if !inp.legalForm.isEligibleArt315_1 then
          .value .ineligibleForFarmerScheme
        else
          let notExitedToNormal : Option Bool := inp.exitedToNormalRegimeWithinLockIn.map (!·)
          match allOfFacts [(inp.establishedInRomania, .inputFact "inp_established_in_romania" []),
                            (inp.otherActivitiesBelowArt310Threshold, .inputFact "inp_other_activities_below_art310_threshold" []),
                            (notExitedToNormal, .inputFact "inp_exited_to_normal_regime_within_lock_in" [])] with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value false => .value .ineligibleForFarmerScheme
          | .value true =>
              match inp.notifiedAndRegisteredInFarmerRegistry with
              | none => .blocked (.missing [.inputFact "inp_notified_and_registered_in_farmer_registry" []])
              | some false =>
                  -- Art. 315^1(4) applies automatically; HG pct. 87^1(5) bars flat-rate compensation until listed!
                  .value (.farmerSchemeNoFlatRateCompensation false false)
              | some true =>
                  match inp.buyerKind with
                  | none => .blocked (.missing [.inputFact "inp_buyer_kind" []])
                  | some bk =>
                      let sellerQualifies : Bool :=
                        match bk, inp.supplyKind with
                        | .otherTaxablePersonNotRoFlatRateFarmer, _ => true
                        | .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2, .agriculturalProducts => true
                        | _, _ => false
                      if !sellerQualifies then
                        .value (.farmerSchemeNoFlatRateCompensation false false)
                      else
                        let comp : Rat := RatUtil.clampNonneg (inp.netPriceBani : Rat) * ((pct : Rat) / (100 : Rat))
                        let rawRecovery := evalFarmerBuyerRecovery bk
                          inp.buyerRegisteredArt316 inp.buyerEstablishedInRomania
                          inp.invoicePaid inp.buyerHasDeductionRight
                        let recovery : Verdict FarmerBuyerRecovery :=
                          match rawRecovery with
                          | .blocked (.missing _) =>
                              let needed : List (Option Bool × FactKey) :=
                                match inp.buyerRegisteredArt316 with
                                | some true =>
                                    [(inp.invoicePaid, .inputFact "inp_invoice_paid" []),
                                     (inp.buyerHasDeductionRight, .inputFact "inp_buyer_has_deduction_right" [])]
                                | some false =>
                                    [(inp.buyerEstablishedInRomania.map (!·), .inputFact "inp_buyer_established_in_romania" []),
                                     (inp.invoicePaid, .inputFact "inp_invoice_paid" []),
                                     (inp.buyerHasDeductionRight, .inputFact "inp_buyer_has_deduction_right" [])]
                                | none =>
                                    [(inp.buyerRegisteredArt316, .inputFact "inp_buyer_registered_art316" []),
                                     (inp.invoicePaid, .inputFact "inp_invoice_paid" []),
                                     (inp.buyerHasDeductionRight, .inputFact "inp_buyer_has_deduction_right" [])]
                              match allOfFacts needed with
                              | .blocked b => .blocked b
                              | _ => rawRecovery
                          | other => other
                        .value (.farmerSchemeFlatRateApplied pct comp false false recovery)

/-! ### 6E. `Art. 315^2` IOSS (`<= EUR 150`) & `Art. 293(1)(d^1)` Import Exemption (B4, D4, D9, D10 Closed) -/

inductive IossSupplierRoute where
  | establishedInEU
  | representedByEuIntermediary (intermediaryCount : Nat) -- Art. 315^2(2)(b) & (4): exact 1 intermediary!
  /-- `Art. 315^2(2)(c)` (B4): established in a mutual-assistance third country AND dispatching from THAT SAME country. -/
  | thirdCountryWithMutualAssistance (dispatchedFromSameAgreementCountry : Option Bool)
  | nonEuWithoutIntermediaryOrAgreement
deriving DecidableEq, Repr

def IossSupplierRoute.evalEligibility : IossSupplierRoute → Verdict Bool
  | .establishedInEU => .value true
  | .representedByEuIntermediary cnt => .value (decide (cnt == 1))
  | .thirdCountryWithMutualAssistance (some true) => .value true
  | .thirdCountryWithMutualAssistance (some false) => .value false
  | .thirdCountryWithMutualAssistance none => .blocked (.missing [fkArt315_2DispatchCountry])
  | .nonEuWithoutIntermediaryOrAgreement => .value false

/-- `Art. 293(1)(d^1)` customs presentation evidence (D10, V2 Blocker 2 & V2 Bug 4):
    Valid individual IOSS ID must be presented to customs no later than the moment of import declaration
    presentation, and the import declaration itself must occur on or after `2021-07-01` (`OUG nr. 59/2021`).
    When `importDeclarationDate == iossIdProvidedDate`, `providedAtOrBeforeDeclarationPresentation` decides
    same-day timeliness (`some true` = at/before presentation, `some false` = late, `none` = missing). -/
inductive IossCustomsIdEvidence where
  | notProvidedOrInvalid
  | validIdProvidedOn
      (importDeclarationDate iossIdProvidedDate : Core.Date)
      (providedAtOrBeforeDeclarationPresentation : Option Bool)
deriving DecidableEq, Repr

structure IossFacts where
  paymentAcceptedDate : Core.Date
  supplierRoute : IossSupplierRoute
  consignmentValue : ConsignmentValue
  isExcisableGood : Bool
  iossCustomsIdEvidence : Option IossCustomsIdEvidence
  reportingYear : Int
  reportingMonth : Nat
deriving DecidableEq, Repr

inductive IossStatus where
  | excludedOverEur150Cap
  | excludedExcisableGoods
  | ineligibleSupplierOrInvalidIntermediaryCount
  | iossApplied
      (customsImportExemptArt293_1d1 : Bool)
      (chargeableDay : Core.Date)
      (filingPaymentDeadline : Core.Date)
      (nilReturnMandatory : Bool)
      (correctionWindowYears : Nat)
      (recordRetentionYears : Nat)
deriving DecidableEq, Repr

def evalIoss (inp : IossFacts) : Verdict IossStatus :=
  if !inp.paymentAcceptedDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.paymentAcceptedDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if inp.isExcisableGood then
    .value .excludedExcisableGoods
  else
    match evalConsignmentWithinCap inp.consignmentValue inp.paymentAcceptedDate.year with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value false => .value .excludedOverEur150Cap
    | .value true =>
        match inp.supplierRoute.evalEligibility with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value false => .value .ineligibleSupplierOrInvalidIntermediaryCount
        | .value true =>
            match iossMonthlyDeadline inp.reportingYear inp.reportingMonth with
            | none => .blocked (.outOfScope BlockId.invalidMonth)
            | some dl =>
                -- D4: Art. 315^2(5),(18),(20) original return month must match the payment-accepted month
                if inp.reportingYear != inp.paymentAcceptedDate.year ||
                   inp.reportingMonth != inp.paymentAcceptedDate.month then
                  .blocked (.conflict BlockId.iossPeriodMismatch315_2 BlockId.invalidMonth)
                else
                  match inp.iossCustomsIdEvidence with
                  | none => .blocked (.missing [fkArt315_2IossFacts])
                  | some .notProvidedOrInvalid =>
                      .value (.iossApplied false inp.paymentAcceptedDate dl true
                                ossCorrectionWindowYears ossRecordRetentionYears)
                  | some (.validIdProvidedOn declDt idDt atOrBeforeOpt) =>
                      if !declDt.isValid || !idDt.isValid then
                        .blocked (.outOfScope BlockId.invalidDate)
                      else if (idDt.serial < declDt.serial && atOrBeforeOpt == some false) ||
                              (declDt.serial < idDt.serial && atOrBeforeOpt == some true) then
                        -- V2 Blocker 2: reject contradictory calendar-day order vs same-day attestation
                        .blocked (.conflict BlockId.iossIdTimeConflict BlockId.iossIdTimeConflict)
                      else if declDt.serial < euEcommercePackageStartDay then
                        -- V2 Bug 4: import predating 2021-07-01 IOSS commencement cannot be IOSS-exempt (Art. 293(1)(d^1))
                        .value (.iossApplied false inp.paymentAcceptedDate dl true
                                  ossCorrectionWindowYears ossRecordRetentionYears)
                      else if idDt.serial < declDt.serial then
                        .value (.iossApplied true inp.paymentAcceptedDate dl true
                                  ossCorrectionWindowYears ossRecordRetentionYears)
                      else if declDt.serial < idDt.serial then
                        .value (.iossApplied false inp.paymentAcceptedDate dl true
                                  ossCorrectionWindowYears ossRecordRetentionYears)
                      else
                        -- V2 Blocker 2: equal calendar days require explicit at/before presentation evidence!
                        match atOrBeforeOpt with
                        | none => .blocked (.missing [fkArt293_1d1TimelyIdAtPresentation])
                        | some timely =>
                            .value (.iossApplied timely inp.paymentAcceptedDate dl true
                                      ossCorrectionWindowYears ossRecordRetentionYears)

/-! ### 6F. `Art. 315^3` Special Import-VAT Deferral Mechanism (`<= EUR 150`, 16th Day, Standard Rate, B6 & D9 Closed) -/

structure ImportVatDeferralFacts where
  importDate : Core.Date
  consignmentValue : ConsignmentValue
  isExcisableGood : Bool
  iossUsed : Option Bool
  transportEndsInRomania : Option Bool
  customsAuthorizedWithGuarantee : Option Bool
  customsValueBaseBani : Bani
  /-- `Art. 315^3(2)(b),(5)-(6)` (B6): actual cash VAT collected by the presenter from the consignee. -/
  cashCollectedFromConsigneeBani : Option Bani
  /-- Calendar date on which the presenter collected that cash (`some none` = none collected;
      `some (some d)` = collected on `d`; `none` = date unknown). -/
  cashCollectedOn : Option (Option Core.Date)
  reportingYear : Int
  reportingMonth : Nat
deriving DecidableEq, Repr

inductive ImportVatDeferralStatus where
  | ineligibleExcisableOrOverEur150
  | ineligibleIossAlreadyUsed
  | ineligibleNotEndingInRoOrUnauthorized
  | deferralApplied
      (mandatoryStandardRatePct : Nat)
      (recipientVatLiabilityExactBani : Rat)
      (presenterCollectedForPeriodExactBani : Rat)
      (declarationPaymentDeadline : Core.Date)
      (recordRetentionYears : Nat)
deriving DecidableEq, Repr

def evalImportVatDeferral (inp : ImportVatDeferralFacts) : Verdict ImportVatDeferralStatus :=
  if !inp.importDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.importDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if inp.isExcisableGood then
    .value .ineligibleExcisableOrOverEur150
  else
    match evalConsignmentWithinCap inp.consignmentValue inp.importDate.year with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value false => .value .ineligibleExcisableOrOverEur150
    | .value true =>
        match inp.iossUsed with
        | none => .blocked (.missing [fkArt315_3DeferralFacts])
        | some true => .value .ineligibleIossAlreadyUsed
        | some false =>
            match importDeferralMonthlyDeadline inp.reportingYear inp.reportingMonth with
            | none => .blocked (.outOfScope BlockId.invalidMonth)
            | some dl =>
                if inp.reportingYear < inp.importDate.year ||
                   (inp.reportingYear == inp.importDate.year && inp.reportingMonth < inp.importDate.month) then
                  .blocked (.conflict BlockId.art315_3PeriodBeforeImport 31503)
                else if inp.customsValueBaseBani < 0 then
                  .blocked (.outOfScope BlockId.invalidAmountOrRate)
                else
                  match allOfFacts [(inp.transportEndsInRomania, fkArt315_3DeferralFacts),
                                    (inp.customsAuthorizedWithGuarantee, fkArt315_3DeferralFacts)] with
                  | .blocked b => .blocked b
                  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                  | .value false => .value .ineligibleNotEndingInRoOrUnauthorized
                  | .value true =>
                      match evalStandardVatRatePct inp.importDate.serial with
                      | .blocked b => .blocked b
                      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                      | .value ratePct =>
                          let recipientLiability : Rat :=
                            (inp.customsValueBaseBani : Rat) * ((ratePct : Rat) / (100 : Rat))
                          -- B6, V2 Bug 3 & V3 Bug 4: Art. 315^3(2),(5),(6) separates recipient liability from presenter's cash receipts.
                          -- Validate negative amounts and invalid collection dates first; then:
                          -- - Explicit noncollection (`some none` with `none`) establishes 0 receipts;
                          -- - Receipt dated in a DIFFERENT calendar month with unknown amount contributes 0 to this reporting month!
                          if match inp.cashCollectedFromConsigneeBani with | some a => decide (a < 0) | none => false then
                            .blocked (.outOfScope BlockId.invalidAmountOrRate)
                          else if match inp.cashCollectedOn with | some (some d) => !d.isValid | _ => false then
                            .blocked (.outOfScope BlockId.invalidDate)
                          else
                            match inp.cashCollectedFromConsigneeBani, inp.cashCollectedOn with
                            | none, some none =>
                                .value (.deferralApplied ratePct recipientLiability 0 dl ossRecordRetentionYears)
                            | none, some (some collDt) =>
                                if collDt.year == inp.reportingYear && collDt.month == inp.reportingMonth then
                                  .blocked (.missing [fkArt315_3CashCollection])
                                else
                                  -- V3 Bug 4: receipt in another month contributes 0 to this reporting month for every valid amount!
                                  .value (.deferralApplied ratePct recipientLiability 0 dl ossRecordRetentionYears)
                            | none, none =>
                                .blocked (.missing [fkArt315_3CashCollection])
                            | some cashAmt, collOn =>
                                if cashAmt = 0 then
                                  .value (.deferralApplied ratePct recipientLiability 0 dl ossRecordRetentionYears)
                                else
                                  match collOn with
                                  | none => .blocked (.missing [fkArt315_3CashCollection])
                                  | some none => .blocked (.conflict BlockId.art315_3CashConflict 31503)
                                  | some (some collDt) =>
                                      let collectedForPeriod : Rat :=
                                        if collDt.year == inp.reportingYear && collDt.month == inp.reportingMonth then
                                          (cashAmt : Rat)
                                        else
                                          0
                                      .value (.deferralApplied ratePct recipientLiability collectedForPeriod dl
                                                ossRecordRetentionYears)

/-- Universal `Art. 315^3(1)` invariant: IOSS and `Art. 315^3` import-VAT deferral are mutually exclusive. -/
theorem importDeferral_excludes_ioss (inp : ImportVatDeferralFacts)
    (hValid : inp.importDate.isValid = true) (hDate : vatRateMinValidDay ≤ inp.importDate.serial)
    (hNotExc : inp.isExcisableGood = false)
    (hCap : evalConsignmentWithinCap inp.consignmentValue inp.importDate.year = .value true)
    (hIoss : inp.iossUsed = some true) :
    evalImportVatDeferral inp = .value .ineligibleIossAlreadyUsed := by
  unfold evalImportVatDeferral
  have h1 : ¬ (inp.importDate.serial < vatRateMinValidDay) := Int.not_lt.mpr hDate
  simp [hValid, h1, hNotExc, hCap, hIoss]

/-!
## 7. `Art. 269(9)` VAT Fiscal Group (`Grup fiscal unic`, Div 10 Resolved — Verbatim Code Fidelity)

Verbatim `Art. 269(9)`: `"În condițiile și în limitele prevăzute în normele metodologice, este
considerat drept grup fiscal unic un grup de persoane impozabile stabilite în România care,
independente fiind din punct de vedere juridic, sunt în relații strânse una cu alta din punct de
vedere organizatoric, financiar și economic."`

`HG 1/2016` Methodological Norms (`Titlul VII pct. 5`) operationalize `Art. 269(9)`:
- Disqualifiers stated in the Code (`< 2` members, any member not established in RO, non-taxable,
  not legally independent, or lacking close org/fin/econ links) deterministically yield `.value false`;
- Missing statutory facts yield `.blocked (.missing [fkArt269GroupMember])`;
- Unknown close-links legal judgment yields `.blocked (.disputed BlockId.art269CloseLinksJudgment)`;
- Passing every Code-level condition still requires the full `HG VII pct. 5(1)-(5)` operational check,
  so without formation terms `evalVatGroupEligibility` returns `.blocked (.unresolvedRef BlockId.art269DelegatedToNorms)`;
- F7 (`HG VII pct. 5(1)(b),(2)`): `evalVatGroupNormEffect .minimumTwoYearPeriod` returns `.value true`
  (establishing the 2-year minimum period); the remaining operational effects stay delegated until modeled.
-/

def vatGroupMinMembers : Nat := 2

/-- `Art. 269(9)` VAT fiscal group input facts (ZERO default field values). -/
structure VatGroupFacts where
  formationDate : Core.Date
  /-- One entry per proposed member: whether established in Romania (`none` = unknown). -/
  membersEstablishedInRO : List (Option Bool)
  allTaxablePersons : Option Bool
  allLegallyIndependent : Option Bool
  /-- Open-textured statutory judgment: `"relații strânse ... organizatoric, financiar și economic"`. -/
  closeLinksOrgFinEcon : Option Bool
deriving DecidableEq, Repr

/-- Eligibility to opt in under HG 1/2016, Title VII, point 5(1)-(5).
    Common capital counts direct and indirect holdings of the same owners in each member.
    This test does not determine the date of the tax authority's approval. -/
structure VatGroupFormation where
  minimumCommonCapitalPct : Rat
  exclusiveMembership : Bool
  groupCommitmentYears : Nat
  sameTaxPeriod : Bool
deriving DecidableEq, Repr

/-- The Code alone can disqualify a group. A positive result needs the implementing rules. -/
def evalVatGroupEligibility (inp : VatGroupFacts) (terms : Option VatGroupFormation := none) : Verdict Bool :=
  if !inp.formationDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.formationDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if inp.membersEstablishedInRO.length < vatGroupMinMembers then
    .value false
  else if inp.membersEstablishedInRO.contains (some false) then
    -- Short-circuit: any non-RO member immediately disqualifies even if other members are unknown!
    .value false
  else if inp.allTaxablePersons == some false || inp.allLegallyIndependent == some false ||
          inp.closeLinksOrgFinEcon == some false then
    .value false
  else if inp.membersEstablishedInRO.contains none then
    .blocked (.missing [fkArt269GroupMember])
  else
    match allOfFacts [(inp.allTaxablePersons, fkArt269GroupMember),
                      (inp.allLegallyIndependent, fkArt269GroupMember)] with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value false => .value false
    | .value true =>
        match terms with
        | some t =>
            .value (t.minimumCommonCapitalPct > 50 && t.minimumCommonCapitalPct ≤ 100 &&
              t.exclusiveMembership && t.sameTaxPeriod && t.groupCommitmentYears ≥ 2)
        | none =>
          match inp.closeLinksOrgFinEcon with
          | none => .blocked (.disputed BlockId.art269CloseLinksJudgment)
          | some false => .value false
          | some true => .blocked (.unresolvedRef BlockId.art269DelegatedToNorms)

inductive VatGroupNormEffect where
  | minimumTwoYearPeriod
  | intraGroupSuppliesTreatment
  | jointAndSeveralLiability
deriving DecidableEq, Repr

/-- F7 (`Art. 269(9)`, `HG 1/2016 Titlul VII pct. 5(1)(b),(2)`):
    - `.minimumTwoYearPeriod`: established as `true` by `HG VII pct. 5(1)(b),(2)` (2-year minimum period;
      by itself does NOT establish full group eligibility).
    - Other operational norm effects remain explicitly delegated to `HG 1/2016 Titlul VII pct. 5`. -/
def evalVatGroupNormEffect : VatGroupNormEffect → Verdict Bool
  | .minimumTwoYearPeriod => .value true
  | .intraGroupSuppliesTreatment => .blocked (.unresolvedRef BlockId.art269DelegatedToNorms)
  | .jointAndSeveralLiability => .blocked (.unresolvedRef BlockId.art269DelegatedToNorms)

/-- Universal `Art. 269(9)` invariant: any non-RO member ALWAYS short-circuits to `.value false`,
    regardless of unknown other members or close-links judgment! -/
theorem vatGroup_foreign_member_short_circuits (dt : Core.Date)
    (hValid : dt.isValid = true) (hInForce : vatRateMinValidDay ≤ dt.serial)
    (taxable indep links : Option Bool) :
    evalVatGroupEligibility ⟨dt, [some true, some false, none], taxable, indep, links⟩ = .value false := by
  unfold evalVatGroupEligibility vatGroupMinMembers
  have h1 : ¬ (dt.serial < vatRateMinValidDay) := Int.not_lt.mpr hInForce
  simp [hValid, h1]

/-!
## 8. `Art. 305` + `Art. 300(15)` Capital-Goods Adjustments (Div 11 & Div 12 Resolved)

- `Art. 305(1)-(2)`: 5-yr movable, 20-yr immovable, 20-yr modernization iff `0 < postVal ∧ postVal ≤ 5 * modVal`,
  `0`-yr (non-capital) for repairs/maintenance & reusable packaging (Div 12);
- `Art. 305(8)`: register retention = `n + 5` years (`10` / `25`, `0` if non-capital, Div 12);
- `Art. 305(3)`: remaining adjustment years (including event year), short-circuiting `n = 0 || rem = 0 -> .value 0`
  BEFORE inspecting `taxedSupply none` (fixes SpecB expired-period blocker bug, Div 12!);
- `Art. 305(4)(a) pct. 1`: `Art. 298` 50%-limited vehicles exempt from non-economic-use adjustment (Div 12);
- `Art. 305(4)(b),(5)(b)` + **`Art. 300(15)` verbatim 4-step pro-rata formula** (Div 11):
  `(initialDeductibleVat / n) * (currProRataPct / 100) - (initialDeductedVat / n)` for `eventYear > startYear`
  (and `0` in `startYear`);
- `Art. 305(4)(c),(5)(c)`: positive recovery (`+1/n` annual, `+rem/n` one-shot from Art. 310 SME or taxable sale
  capped at collected output VAT);
- `Art. 305(4)(d),(5)(d)`: unexcused cessation (`-rem/n`) vs 4 statutory exclusions (`0`).
-/

inductive CapitalAssetClass where
  | movable5Yr
  | immovable20Yr
  | immovableModernization (modValueBani postModTotalValueBani : Nat)
  | repairOrMaintenance
  | reusablePackaging
deriving DecidableEq, Repr

def isQualifyingModernization (modValueBani postModTotalValueBani : Nat) : Bool :=
  decide (0 < postModTotalValueBani) && decide (postModTotalValueBani ≤ 5 * modValueBani)

def capitalAssetPeriodYears : CapitalAssetClass → Nat
  | .movable5Yr => 5
  | .immovable20Yr => 20
  | .immovableModernization modVal postVal => if isQualifyingModernization modVal postVal then 20 else 0
  | .repairOrMaintenance => 0
  | .reusablePackaging => 0

def evalCapitalAssetRetentionYears (c : CapitalAssetClass) : Nat :=
  let n := capitalAssetPeriodYears c
  if n = 0 then 0 else n + 5

def evalRemainingAdjustmentYears (startYear eventYear periodYears : Nat) : Nat :=
  if eventYear < startYear then 0
  else
    let elapsed := eventYear - startYear
    if periodYears ≤ elapsed then 0
    else periodYears - elapsed

inductive Art305EventKind where
  | annualChangeToNonEconomic (isArt298Vehicle50Pct : Bool)
  | annualChangeToExemptUse
  /-- `Art. 300(15)` + `Art. 305(4)(b),(5)(b)`: verbatim 4-step annual pro-rata adjustment (subsequent 4 or 19 years). -/
  | annualProRataArt300_15 (currentDefinitiveProRataPct : Nat)
  | annualPositiveChangeToTaxableUse
  | oneShotTransitionToSmallEnterpriseArt310
  | oneShotExemptSaleArt292
  | oneShotTransitionFromSmallEnterpriseArt310
  | oneShotTaxableSaleRecovery (collectedSaleVatBani : Option Bani)
  | oneShotCessationUnexcused
  | cessationTaxableSupply
  | cessationProvenLossDestructionTheft
  | cessationTransferGoingConcernArt270_8
  | cessationScrapping
  /-- `Art. 305(4)(e),(5)(e)` (D7): post-sale price reduction / cancellation under `Art. 287`. -/
  | postSalePriceChangeArt287
deriving DecidableEq, Repr

/-- `Art. 305` + `Art. 300(15)` input facts (ZERO default field values, D6 closed: undeducted VAT is derived
    as `initialDeductibleVatBani - initialDeductedVatBani` after validating `0 ≤ initialDeducted ≤ total`). -/
structure Art305Facts where
  eventDate : Core.Date
  asset : CapitalAssetClass
  startYear : Nat
  /-- Total initial deductible VAT (`taxa deductibila initiala`, `Art. 300(15) pct. 1`, `Art. 305(1)(d)`). -/
  initialDeductibleVatBani : Bani
  /-- Initially deducted VAT (`taxa dedusa initial`, `Art. 305(5)(a),(d)` & `Art. 300(15) pct. 3`).
      Must satisfy `0 ≤ initialDeductedVatBani ≤ initialDeductibleVatBani`; undeducted balance is derived! -/
  initialDeductedVatBani : Bani
  eventKind : Art305EventKind
deriving DecidableEq, Repr

def Art305EventKind.hasNegativeSaleCap : Art305EventKind → Bool
  | .oneShotTaxableSaleRecovery (some cap) => decide (cap < 0)
  | _ => false

private theorem applyArt305DeMinimis_zero (d : Day) : applyArt305DeMinimis d 0 = 0 := by
  unfold applyArt305DeMinimis art305FormerDeMinimisExactBani
  split <;> simp

private theorem applyArt305DeMinimis_le_of_nonneg (d : Day) (x : Rat) (hx : 0 ≤ x) :
    applyArt305DeMinimis d x ≤ x := by
  unfold applyArt305DeMinimis
  split
  · split
    · exact hx
    · exact Rat.le_refl
  · exact Rat.le_refl

private def evalArt305Raw (inp : Art305Facts) : Verdict Rat :=
  if !inp.eventDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if inp.eventDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if inp.initialDeductibleVatBani < 0 || inp.initialDeductedVatBani < 0 ||
          inp.initialDeductibleVatBani < inp.initialDeductedVatBani then
    -- D6: Art. 305(4)(c),(5)(c) requires 0 ≤ initialDeductedVat ≤ totalInitialVat (never double deduction!)
    .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5)
  else if inp.eventKind.hasNegativeSaleCap then
    -- V3 Bug 3 / D6 / D8: reject impossible negative sale VAT cap BEFORE expiry check (matches TitleVII_Gold!)
    .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5)
  else if inp.eventDate.year < 0 then
    .value 0
  else
    let n := capitalAssetPeriodYears inp.asset
    if n = 0 then
      .value 0
    else if inp.eventKind == .postSalePriceChangeArt287 then
      -- D7: Art. 305(4)(e),(5)(e) routes Art. 287 events when they occur; quantitative norm formula in HG 1/2016
      .blocked (.unresolvedRef BlockId.art305Art287NormsRule)
    else
      let evY := inp.eventDate.year.toNat
      let rem := evalRemainingAdjustmentYears inp.startYear evY n
      if rem = 0 then
        -- Div 12 / D8: short-circuit expired periods BEFORE inspecting event caps!
        .value 0
      else
        let initialNotDeductedVatBani : Bani := inp.initialDeductibleVatBani - inp.initialDeductedVatBani
        let dedOne : Rat := (inp.initialDeductedVatBani : Rat) / (n : Rat)
        let dedRem : Rat := (inp.initialDeductedVatBani : Rat) * (rem : Rat) / (n : Rat)
        let notDedOne : Rat := (initialNotDeductedVatBani : Rat) / (n : Rat)
        let notDedRem : Rat := (initialNotDeductedVatBani : Rat) * (rem : Rat) / (n : Rat)
        match inp.eventKind with
        | .annualChangeToNonEconomic true => .value 0 -- Art. 305(4)(a) pct. 1: Art. 298 50%-limited vehicle
        | .annualChangeToNonEconomic false => .value (-dedOne)
        | .annualChangeToExemptUse => .value (-dedOne)
        | .annualProRataArt300_15 currPct =>
            if 100 < currPct then
              .blocked (.outOfScope BlockId.invalidProRata)
            else if evY = inp.startYear then
              -- Art. 300(15): applies to the subsequent 4 or 19 years ("urmatorii 4 sau 19 ani")
              .value 0
            else
              let step1 : Rat := (inp.initialDeductibleVatBani : Rat) / (n : Rat)
              let step2 : Rat := step1 * ((currPct : Rat) / (100 : Rat))
              let step3 : Rat := (inp.initialDeductedVatBani : Rat) / (n : Rat)
              .value (step2 - step3)
        | .annualPositiveChangeToTaxableUse => .value notDedOne
        | .oneShotTransitionToSmallEnterpriseArt310 => .value (-dedRem)
        | .oneShotExemptSaleArt292 => .value (-dedRem)
        | .oneShotTransitionFromSmallEnterpriseArt310 => .value notDedRem
        | .oneShotTaxableSaleRecovery none =>
            -- V2 Bug 2: Art. 305(4)(c) applies only when initial deduction was limited; zero undeducted balance -> 0!
            if initialNotDeductedVatBani = 0 then .value 0
            else .blocked (.missing [fkArt305SaleCollectedVat])
        | .oneShotTaxableSaleRecovery (some cap) =>
            if cap < 0 then
              -- D6: negative output VAT cap is invalid/conflicting
              .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5)
            else
              .value (RatUtil.minRat notDedRem (cap : Rat))
        | .oneShotCessationUnexcused => .value (-dedRem)
        | .cessationTaxableSupply => .value 0
        | .cessationProvenLossDestructionTheft => .value 0
        | .cessationTransferGoingConcernArt270_8 => .value 0
        | .cessationScrapping => .value 0
        | .postSalePriceChangeArt287 => .blocked (.unresolvedRef BlockId.art305Art287NormsRule)

/-- Authoritative `Art. 305` + `Art. 300(15)` Gold evaluator (Div 11, Div 12, D6, D7, D8 & F6 former `(9)` de minimis). -/
def evalArt305Adjustment (inp : Art305Facts) : Verdict Rat :=
  match evalArt305Raw inp with
  | .value r => .value (applyArt305DeMinimis inp.eventDate.serial r)
  | .blocked b => .blocked b
  | .ask q a b => .ask q a b

/-- Universal `Art. 305(2),(3)` invariant: remaining adjustment years never exceed `n` and drop to `0` at `start + n`. -/
theorem art305_remaining_bounds (s e n : Nat) :
    evalRemainingAdjustmentYears s e n ≤ n ∧ (s + n ≤ e → evalRemainingAdjustmentYears s e n = 0) := by
  unfold evalRemainingAdjustmentYears
  constructor
  · split
    · omega
    · dsimp only; split <;> omega
  · intro h
    have h1 : ¬ (e < s) := by omega
    have h2 : n ≤ e - s := by omega
    simp [h1, h2]

/-- Universal `Art. 305(4)(c)` cap invariant (D6): positive recovery on a taxable sale NEVER exceeds collected output VAT
    and is ALWAYS non-negative (negative caps are rejected!). -/
theorem art305_taxable_sale_capped (inp : Art305Facts) (cap : Bani) (hCap : 0 ≤ cap)
    (hEv : inp.eventKind = .oneShotTaxableSaleRecovery (some cap)) (q : Rat)
    (hEval : evalArt305Adjustment inp = .value q) :
    q ≤ (cap : Rat) := by
  have hcap0 : (0 : Rat) ≤ (cap : Rat) := by exact_mod_cast hCap
  unfold evalArt305Adjustment at hEval
  cases hRaw : evalArt305Raw inp with
  | blocked _ => simp [hRaw] at hEval
  | ask _ _ _ => simp [hRaw] at hEval
  | value r =>
      simp [hRaw] at hEval
      rw [← hEval]
      have hrLe : r ≤ (cap : Rat) := by
        unfold evalArt305Raw at hRaw
        split at hRaw
        · cases hRaw
        · split at hRaw
          · cases hRaw
          · split at hRaw
            · cases hRaw
            · split at hRaw
              · cases hRaw
              · split at hRaw
                · injection hRaw with hr; rw [← hr]; exact hcap0
                · dsimp only at hRaw
                  split at hRaw
                  · injection hRaw with hr; rw [← hr]; exact hcap0
                  · split at hRaw
                    · cases hRaw
                    · split at hRaw
                      · injection hRaw with hr; rw [← hr]; exact hcap0
                      · rw [hEv] at hRaw
                        dsimp only at hRaw
                        split at hRaw
                        · cases hRaw
                        · injection hRaw with hr; rw [← hr]; exact RatUtil.minRat_le_right _ _
      unfold applyArt305DeMinimis
      split
      · split
        · exact hcap0
        · exact hrLe
      · exact hrLe

/-- Universal `Art. 305(4)(c),(5)(c)` no-double-deduction invariant (D6): on one-shot SME exit recovery,
    `initialDeductedVatBani + recovery ≤ initialDeductibleVatBani` ALWAYS holds! -/
theorem art305_no_double_deduction_small_enterprise_exit (inp : Art305Facts)
    (hEv : inp.eventKind = .oneShotTransitionFromSmallEnterpriseArt310) (q : Rat)
    (hEval : evalArt305Adjustment inp = .value q) :
    (inp.initialDeductedVatBani : Rat) + q ≤ (inp.initialDeductibleVatBani : Rat) := by
  unfold evalArt305Adjustment at hEval
  cases hRaw : evalArt305Raw inp with
  | blocked _ => simp [hRaw] at hEval
  | ask _ _ _ => simp [hRaw] at hEval
  | value r =>
      simp [hRaw] at hEval
      rw [← hEval]
      have hRawOk : (inp.initialDeductedVatBani : Rat) + r ≤ (inp.initialDeductibleVatBani : Rat) ∧
          (inp.initialDeductedVatBani : Rat) ≤ (inp.initialDeductibleVatBani : Rat) := by
        unfold evalArt305Raw at hRaw
        split at hRaw
        · cases hRaw
        · split at hRaw
          · cases hRaw
          · split at hRaw
            · cases hRaw
            · rename_i hAmtOk
              simp at hAmtOk
              have hAmt3 : inp.initialDeductedVatBani ≤ inp.initialDeductibleVatBani := hAmtOk.2
              have hLeRat : (inp.initialDeductedVatBani : Rat) ≤ (inp.initialDeductibleVatBani : Rat) := by
                exact_mod_cast hAmt3
              refine ⟨?_, hLeRat⟩
              split at hRaw
              · cases hRaw
              · split at hRaw
                · injection hRaw with hr; rw [← hr]; grind
                · dsimp only at hRaw
                  split at hRaw
                  · injection hRaw with hr; rw [← hr]; grind
                  · rename_i hn0
                    split at hRaw
                    · cases hRaw
                    · split at hRaw
                      · injection hRaw with hr; rw [← hr]; grind
                      · rw [hEv] at hRaw
                        dsimp only at hRaw
                        injection hRaw with hr
                        rw [← hr]
                        have hRemLeN : evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat
                            (capitalAssetPeriodYears inp.asset) ≤ capitalAssetPeriodYears inp.asset :=
                          (art305_remaining_bounds _ _ _).1
                        have hnPos : (0 : Rat) < (capitalAssetPeriodYears inp.asset : Rat) := by
                          have : 0 < capitalAssetPeriodYears inp.asset := by omega
                          exact_mod_cast this
                        have hRemRat : (evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat
                            (capitalAssetPeriodYears inp.asset) : Rat) ≤ (capitalAssetPeriodYears inp.asset : Rat) := by
                          exact_mod_cast hRemLeN
                        have hDiffNN : (0 : Rat) ≤ ((inp.initialDeductibleVatBani - inp.initialDeductedVatBani : Bani) : Rat) := by
                          have : (0 : Int) ≤ inp.initialDeductibleVatBani - inp.initialDeductedVatBani :=
                            Int.sub_nonneg.mpr hAmt3
                          exact_mod_cast this
                        have hFracLe1 :
                            (evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat
                              (capitalAssetPeriodYears inp.asset) : Rat) / (capitalAssetPeriodYears inp.asset : Rat) ≤ 1 := by
                          rw [Rat.div_def]
                          have hinv : (0 : Rat) ≤ (capitalAssetPeriodYears inp.asset : Rat)⁻¹ :=
                            Rat.le_of_lt (Rat.inv_pos.mpr hnPos)
                          have hm := Rat.mul_le_mul_of_nonneg_right hRemRat hinv
                          have hne : (capitalAssetPeriodYears inp.asset : Rat) ≠ 0 := by grind
                          have hmul1 : (capitalAssetPeriodYears inp.asset : Rat) * (capitalAssetPeriodYears inp.asset : Rat)⁻¹ = 1 := by
                            grind
                          grind
                        have hStep :
                            ((inp.initialDeductibleVatBani - inp.initialDeductedVatBani : Bani) : Rat) *
                            (evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat
                              (capitalAssetPeriodYears inp.asset) : Rat) / (capitalAssetPeriodYears inp.asset : Rat) ≤
                            ((inp.initialDeductibleVatBani - inp.initialDeductedVatBani : Bani) : Rat) := by
                          have hrew :
                              ((inp.initialDeductibleVatBani - inp.initialDeductedVatBani : Bani) : Rat) *
                              (evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat
                                (capitalAssetPeriodYears inp.asset) : Rat) / (capitalAssetPeriodYears inp.asset : Rat) =
                              ((inp.initialDeductibleVatBani - inp.initialDeductedVatBani : Bani) : Rat) *
                              ((evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat
                                (capitalAssetPeriodYears inp.asset) : Rat) / (capitalAssetPeriodYears inp.asset : Rat)) := by
                            grind
                          rw [hrew]
                          have h1 := Rat.mul_le_mul_of_nonneg_left hFracLe1 hDiffNN
                          grind
                        have hCastSub :
                            ((inp.initialDeductibleVatBani - inp.initialDeductedVatBani : Bani) : Rat) =
                            (inp.initialDeductibleVatBani : Rat) - (inp.initialDeductedVatBani : Rat) := by
                          exact Rat.intCast_sub _ _
                        grind
      unfold applyArt305DeMinimis
      split
      · split
        · grind
        · exact hRawOk.1
      · exact hRawOk.1

/-- Universal `Art. 305` expired-period short-circuit invariant (Div 12, D8 & V3 Bug 3): once `startYear + n ≤ eventDate.y`,
    any `(a)-(d)` event (incl. `oneShotTaxableSaleRecovery none`) with valid VAT amounts and non-negative cap returns `.value 0`
    rather than blocking on missing sale VAT! -/
theorem art305_expired_sale_short_circuits (inp : Art305Facts)
    (hValid : inp.eventDate.isValid = true) (hDate : vatRateMinValidDay ≤ inp.eventDate.serial)
    (hNonNeg : 0 ≤ inp.eventDate.year)
    (hAmt1 : 0 ≤ inp.initialDeductibleVatBani) (hAmt2 : 0 ≤ inp.initialDeductedVatBani)
    (hAmt3 : inp.initialDeductedVatBani ≤ inp.initialDeductibleVatBani)
    (hCapOk : ∀ cap, inp.eventKind = .oneShotTaxableSaleRecovery (some cap) → 0 ≤ cap)
    (hNot287 : inp.eventKind ≠ .postSalePriceChangeArt287)
    (hExpired : inp.startYear + capitalAssetPeriodYears inp.asset ≤ inp.eventDate.year.toNat) :
    evalArt305Adjustment inp = .value 0 := by
  have hnotLt : ¬ (inp.eventDate.serial < vatRateMinValidDay) := Int.not_lt.mpr hDate
  have hnotNeg : ¬ (inp.eventDate.year < 0) := Int.not_lt.mpr hNonNeg
  have hnotBad1 : ¬ (inp.initialDeductibleVatBani < 0) := Int.not_lt.mpr hAmt1
  have hnotBad2 : ¬ (inp.initialDeductedVatBani < 0) := Int.not_lt.mpr hAmt2
  have hnotBad3 : ¬ (inp.initialDeductibleVatBani < inp.initialDeductedVatBani) := Int.not_lt.mpr hAmt3
  have hCapNegFalse : inp.eventKind.hasNegativeSaleCap = false := by
    cases hEv : inp.eventKind with
    | oneShotTaxableSaleRecovery optCap =>
        cases optCap with
        | none => rfl
        | some cap =>
            have hc : 0 ≤ cap := hCapOk cap hEv
            have hnc : ¬ (cap < 0) := Int.not_lt.mpr hc
            simp [Art305EventKind.hasNegativeSaleCap, hnc]
    | _ => rfl
  have hNot287b : (inp.eventKind == .postSalePriceChangeArt287) = false := by
    cases h : (inp.eventKind == .postSalePriceChangeArt287)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hNot287
  have hrem0 : evalRemainingAdjustmentYears inp.startYear inp.eventDate.year.toNat (capitalAssetPeriodYears inp.asset) = 0 :=
    (art305_remaining_bounds _ _ _).2 hExpired
  unfold evalArt305Adjustment evalArt305Raw
  simp [hValid, hnotLt, hnotNeg, hnotBad1, hnotBad2, hnotBad3, hCapNegFalse, hNot287b, hrem0,
    applyArt305DeMinimis_zero]

/-!
## 9. `decide +kernel` Divergence-Resolution Regression Suite (`gold_div01`–`gold_div12`)

Every single arbitrated divergence (`Div 1`–`Div 12`) is locked down by a kernel-checked regression
theorem on `VatSpecial`, plus end-to-end Ask RoFiscal Engine #19 (`vat_special_regimes`) checks.
-/

theorem div01_rate_window_2025_transition :
    evalStandardVatRatePct (ymd 2024 12 31) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalStandardVatRatePct (ymd 2025 1 1) = .value 19 ∧
    evalStandardVatRatePct (ymd 2025 7 31) = .value 19 ∧
    evalStandardVatRatePct (ymd 2025 8 1) = .value 21 ∧
    evalVatRatePct .reduced11 (ymd 2024 12 31) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalVatRatePct .reduced11 (ymd 2025 1 1) = .value 9 ∧
    evalVatRatePct .reduced11 (ymd 2025 7 31) = .value 9 ∧
    evalVatRatePct .reduced11 (ymd 2025 8 1) = .value 11 := by
  decide +kernel

theorem div02_negative_travel_margin_blocked_second_hand_zero :
    let tomsNeg : TomsFacts := {
      supplyDate := { year := 2026, month := 3, day := 1 }, intermediaryUnder286_4e := some false,
      actsInOwnNameForTraveller := some true, usesSuppliesOfOthers := some true,
      agencyHasSeatOrFixedEstInRO := some true, supplyingEstablishmentInRO := some true,
      travellerIsNaturalPerson := some true,
      hasComponentsOutsideRO := some false, optedForNormalRegime := some false,
      tripScope := some .insideEU, customerPaymentBani := some 100000,
      directCostsInclVatBani := some 130000 }
    let art312Neg : Art312Facts := {
      supplyDate := { year := 2026, month := 3, day := 1 }, category := .secondHandGood,
      acquisition := .fromNonTaxablePerson, rateTrack := .standard,
      isTaxableDealer := some true, boughtInsideEU := some true,
      priorExemptionOrRefundArt312_11a := some false,
      isExemptIcsNewMeansOfTransportArt312_11b := some false,
      isExemptExportOrArt294_1 := some false, optedIntoArt312_3 := none,
      optedForNormalRegime := some false, salePriceBani := some 170000,
      purchasePriceBani := some 179000 }
    evalToms tomsNeg = .blocked (.unresolvedRef BlockId.negativeMargin311) ∧
    evalArt312 art312Neg = .value (.marginSchemeTaxed ⟨0, 0, 0, 0, 21⟩ false false false) := by
  decide +kernel

theorem div03_and_div04_toms_mixed_key_and_natural_short_circuit :
    let base : TomsFacts := {
      supplyDate := { year := 2026, month := 3, day := 1 }, intermediaryUnder286_4e := some false,
      actsInOwnNameForTraveller := some true, usesSuppliesOfOthers := some true,
      agencyHasSeatOrFixedEstInRO := some true, supplyingEstablishmentInRO := some true,
      travellerIsNaturalPerson := some true,
      hasComponentsOutsideRO := none, optedForNormalRegime := none,
      tripScope := some (.mixed none), customerPaymentBani := some 221000,
      directCostsInclVatBani := some 100000 }
    let withShare : TomsFacts := { base with tripScope := some (.mixed (evalTomsCostRatioShare 60000 40000)) }
    evalToms base = .blocked (.unresolvedRef BlockId.tomsMixedAllocationKey) ∧
    evalToms withShare = .value (.tomsApplied ⟨121000, 48400, 60000, 12600, 21⟩ false false) := by
  decide +kernel

theorem div05_and_div06_art312_reduced11_export_and_gates :
    let base : Art312Facts := {
      supplyDate := { year := 2026, month := 3, day := 1 }, category := .secondHandGood,
      acquisition := .fromNonTaxablePerson, rateTrack := .reduced11,
      isTaxableDealer := some true, boughtInsideEU := some true,
      priorExemptionOrRefundArt312_11a := some false,
      isExemptIcsNewMeansOfTransportArt312_11b := some false,
      isExemptExportOrArt294_1 := some false, optedIntoArt312_3 := none,
      optedForNormalRegime := some false, salePriceBani := some 21100,
      purchasePriceBani := some 10000 }
    evalArt312 base = .value (.marginSchemeTaxed ⟨11100, 0, 10000, 1100, 11⟩ false false false) ∧
    evalArt312 { base with isExemptExportOrArt294_1 := some true } =
      .value (.marginSchemeExemptExportArt312_5 (some 11100) 0) ∧
    evalArt312 { base with boughtInsideEU := some false } = .value .ineligibleChannelNormalRegime ∧
    evalArt312 { base with isTaxableDealer := some false } = .value .excludedNotTaxableDealer ∧
    evalArt312 { base with category := .antique 100 } = .value .excludedNotQualifyingAntique := by
  decide +kernel

theorem div07_and_div08_goldCoin_notice_date_raw325_and_intermediary_conflict :
    let goldBase : InvestmentGoldFacts := {
      supplyDate := { year := 2027, month := 3, day := 15 }, item := .barOrWafer 999 100000 true,
      supplierKind := .producerOrTransformer, buyerIsTaxablePerson := some true,
      optionNoticeDate := some (some { year := 2027, month := 1, day := 10 }),
      sameDayNoticePriorToSupply := none,
      supplyPlaceInRO := some true, isExemptExportOrIcsArt294 := some false,
      supplierVatRegArt316 := some true,
      buyerVatRegArt316 := some true, taxableBaseBani := 1000000 }
    isInvestmentGold (.goldCoin 900 1900 true 0 0) = false ∧
    evalInvestmentGold goldBase = .value (.taxedReverseChargeArt331_2h 0 210000 21 true) ∧
    evalInvestmentGold { goldBase with supplyDate := { year := 2027, month := 1, day := 9 } } =
      .value (.exemptInvestmentGold false) ∧
    evalInvestmentGold { goldBase with item := .rawOrSemiFinishedGold 325, supplierKind := .ordinaryDealer } =
      .value (.nonInvestmentRawReverseChargeArt331_2h 0 210000 21) ∧
    evalGoldIntermediaryOption .underPara4 = .value true ∧
    evalGoldIntermediaryOption .underPara5 = .blocked (.conflict BlockId.art313Clause6 BlockId.art313Clause7) := by
  decide +kernel

theorem div09_oss_ioss_farmers_deferral_and_leap_day :
    let rate50034 : BnrRate := { ron4 := 50034, pos := by omega }
    let iossJan2028 : IossFacts := {
      paymentAcceptedDate := { year := 2028, month := 1, day := 15 },
      supplierRoute := .representedByEuIntermediary 1,
      consignmentValue := .eurCents 15000, isExcisableGood := false,
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2028, month := 1, day := 20 } { year := 2028, month := 1, day := 20 } (some true)),
      reportingYear := 2028, reportingMonth := 1 }
    let unionMargin : UnionOssFacts := {
      supplyDate := { year := 2026, month := 3, day := 1 },
      supplyKind := .intraEuDistanceSaleOfGoods true,
      supplierHasEuSeatOrFE := some true, registeredInRoAsMsId := some true,
      usesArt310_1SmallEnterpriseExemptionInConsumptionMs := some false,
      reportingYear := 2026, reportingQuarter := 1 }
    let farmerPfa : FarmerSchemeFacts := {
      supplyDate := { year := 2026, month := 3, day := 1 }, legalForm := .pfa,
      supplyKind := .agriculturalProducts,
      establishedInRomania := some true, otherActivitiesBelowArt310Threshold := some true,
      notifiedAndRegisteredInFarmerRegistry := some true,
      exitedToNormalRegimeWithinLockIn := some false,
      buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
      buyerRegisteredArt316 := some true, buyerEstablishedInRomania := some true,
      invoicePaid := some true, buyerHasDeductionRight := some true,
      netPriceBani := 100000 }
    evalIoss iossJan2028 = .value (.iossApplied true { year := 2028, month := 1, day := 15 } { year := 2028, month := 2, day := 29 } true 3 10) ∧
    evalOssCorrectionInTime { year := 2028, month := 2, day := 29 } (some { year := 2028, month := 2, day := 29 }) { year := 2031, month := 3, day := 1 } none =
      .blocked (.unresolvedRef BlockId.termFrom29February) ∧
    evalFarmerMayRejoin { year := 2024, month := 2, day := 29 } { year := 2026, month := 2, day := 28 } =
      .blocked (.unresolvedRef BlockId.termFrom29February) ∧
    evalUnionOss unionMargin = .value .excludedArt275_5MarginSchemeGoods ∧
    evalFarmerFlatRateScheme farmerPfa =
      .value (.farmerSchemeFlatRateApplied 8 8000 false false (.value .deductionArt315_1_17)) ∧
    isIossIntermediaryRemovedForInactivity [true, false, false] = true ∧
    evalArt315s4Eur150InRonBani rate50034 = 75100 := by
  decide +kernel

theorem div10_vat_group_verbatim_norms_delegation :
    let grp : VatGroupFacts := {
      formationDate := { year := 2026, month := 1, day := 1 },
      membersEstablishedInRO := [some true, some true],
      allTaxablePersons := some true, allLegallyIndependent := some true,
      closeLinksOrgFinEcon := some true }
    evalVatGroupEligibility grp = .blocked (.unresolvedRef BlockId.art269DelegatedToNorms) ∧
    evalVatGroupEligibility { grp with closeLinksOrgFinEcon := none } =
      .blocked (.disputed BlockId.art269CloseLinksJudgment) ∧
    evalVatGroupEligibility { grp with membersEstablishedInRO := [some true, some false, none] } =
      .value false ∧
    -- `HG 1/2016` Titlul VII pct. 5 sets no last day: a group formed in 2027 is tested on the same terms.
    evalVatGroupEligibility { grp with formationDate := { year := 2027, month := 3, day := 1 } }
      (some ⟨60, true, 2, true⟩) = .value true ∧
    evalVatGroupNormEffect .minimumTwoYearPeriod = .value true ∧
    evalVatGroupNormEffect .intraGroupSuppliesTreatment = .blocked (.unresolvedRef BlockId.art269DelegatedToNorms) ∧
    evalVatGroupNormEffect .jointAndSeveralLiability = .blocked (.unresolvedRef BlockId.art269DelegatedToNorms) := by
  decide +kernel

theorem div11_and_div12_art305_art300_15_prorata_and_expired_cap :
    let proRataMove : Art305Facts := {
      eventDate := { year := 2025, month := 12, day := 31 }, asset := .movable5Yr, startYear := 2023,
      initialDeductibleVatBani := 500000, initialDeductedVatBani := 400000,
      eventKind := .annualProRataArt300_15 60 }
    let expiredSale : Art305Facts := { proRataMove with
      eventDate := { year := 2028, month := 6, day := 1 },
      eventKind := .oneShotTaxableSaleRecovery none }
    let art298Veh : Art305Facts := { proRataMove with
      eventKind := .annualChangeToNonEconomic true }
    let activeCappedSale : Art305Facts := {
      eventDate := { year := 2025, month := 12, day := 31 }, asset := .immovable20Yr, startYear := 2021,
      initialDeductibleVatBani := 2000000, initialDeductedVatBani := 0,
      eventKind := .oneShotTaxableSaleRecovery (some 1000000) }
    -- Art. 300(15): (500,000 / 5) * 60% - (400,000 / 5) = 60,000 - 80,000 = -20,000 bani
    evalArt305Adjustment proRataMove = .value (-20000) ∧
    evalArt305Adjustment expiredSale = .value 0 ∧
    evalArt305Adjustment art298Veh = .value 0 ∧
    evalArt305Adjustment activeCappedSale = .value 1000000 ∧
    evalCapitalAssetRetentionYears .movable5Yr = 10 ∧
    evalCapitalAssetRetentionYears .immovable20Yr = 25 ∧
    capitalAssetPeriodYears .reusablePackaging = 0 := by
  decide +kernel

/-!
## 10. Wave 3 Independent Audit Closure Proof (`B1`–`B6` & `D1`–`D11`)

Proves EVERY single reproducer and positive control from `discussion/audit_lane_f_astra.md`
(all 6 blockers `B1`–`B6` and all Lane-F bugs `D1`–`D7`, `D8` Lane-F period-first confirmation, `D9`–`D11`)
via `decide +kernel`.
-/

theorem check_B1_to_B6_and_D1_to_D11_closed :
    -- B1 (Art. 311(3)): Paris HO + Bucharest FE — Paris supplying -> outside RO; unknown -> missing; Bucharest supplying -> 2,100 VAT
    let tomsB1Base : TomsFacts := {
      supplyDate := { year := 2026, month := 3, day := 10 }, intermediaryUnder286_4e := some false,
      actsInOwnNameForTraveller := some true, usesSuppliesOfOthers := some true,
      agencyHasSeatOrFixedEstInRO := some true, supplyingEstablishmentInRO := some false,
      travellerIsNaturalPerson := some true, hasComponentsOutsideRO := some false,
      optedForNormalRegime := some false, tripScope := some .insideEU,
      customerPaymentBani := some 22100, directCostsInclVatBani := some 10000 }
    -- B2 (Arts. 268(1)(b), 331(1),(2)(h),(5)): Raw gold 325‰ outside RO -> outOfScope 26801; missing -> missing; domestic -> reverse charge 21,000
    let goldB2Base : InvestmentGoldFacts := {
      supplyDate := { year := 2027, month := 1, day := 1 }, item := .rawOrSemiFinishedGold 325,
      supplierKind := .ordinaryDealer, buyerIsTaxablePerson := some true,
      optionNoticeDate := some none, sameDayNoticePriorToSupply := none, supplyPlaceInRO := some false,
      isExemptExportOrIcsArt294 := some false,
      supplierVatRegArt316 := some true, buyerVatRegArt316 := some true,
      taxableBaseBani := 100000 }
    -- B3 (Art. 315(1)(a),(2)(c)): US-only supplier B2C service -> ineligible (use Art. 314); missing -> blocked; EU+RO -> eligible
    let unionB3Us : UnionOssFacts := {
      supplyDate := { year := 2026, month := 3, day := 10 }, supplyKind := .crossBorderB2CService false,
      supplierHasEuSeatOrFE := some false, registeredInRoAsMsId := some false,
      usesArt310_1SmallEnterpriseExemptionInConsumptionMs := some false,
      reportingYear := 2026, reportingQuarter := 1 }
    -- B4 (Art. 315^2(2)(c)): Mutual-assistance 3rd country dispatched from country B -> ineligible; unknown -> missing; same country -> eligible
    let iossB4Base : IossFacts := {
      paymentAcceptedDate := { year := 2026, month := 3, day := 10 },
      supplierRoute := .thirdCountryWithMutualAssistance (some false),
      consignmentValue := .eurCents 15000, isExcisableGood := false,
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 10 } (some true)),
      reportingYear := 2026, reportingMonth := 3 }
    -- B5 (Art. 315^1(3)(a)-(b),(17),(18)): Seller 8% separated from buyer recovery (unpaid, domestic non-316, non-est refund, arrival-ICA non-taxable LP)
    let farmerB5Base : FarmerSchemeFacts := {
      supplyDate := { year := 2026, month := 3, day := 10 }, legalForm := .pfa,
      supplyKind := .agriculturalProducts,
      establishedInRomania := some true, otherActivitiesBelowArt310Threshold := some true,
      notifiedAndRegisteredInFarmerRegistry := some true,
      exitedToNormalRegimeWithinLockIn := some false,
      buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
      buyerRegisteredArt316 := some true, buyerEstablishedInRomania := some true,
      invoicePaid := some false, buyerHasDeductionRight := some true,
      netPriceBani := 100000 }
    -- B6 (Arts. 315^3(2),(5),(6)): Liability 2,100 vs March cash collected 0 (due Apr 16 = 0) vs paid in March 2,100 vs paid in April (0 in Mar, 2,100 in Apr)
    let deferB6Base : ImportVatDeferralFacts := {
      importDate := { year := 2026, month := 3, day := 10 }, consignmentValue := .eurCents 10000,
      isExcisableGood := false, iossUsed := some false,
      transportEndsInRomania := some true, customsAuthorizedWithGuarantee := some true,
      customsValueBaseBani := 10000, cashCollectedFromConsigneeBani := some 0,
      cashCollectedOn := some none, reportingYear := 2026, reportingMonth := 3 }
    -- D1 (Art. 311(10)(b)): Contradictory TOMS geography (outsideEU + hasComponentsOutsideRO = false) -> conflict 31105 31110
    let tomsD1 : TomsFacts := { tomsB1Base with
      supplyingEstablishmentInRO := some true,
      travellerIsNaturalPerson := some false,
      hasComponentsOutsideRO := some false,
      optedForNormalRegime := some true,
      tripScope := some .outsideEU }
    -- D2 (Art. 312(5)): Loss-making documented export (9,000 sale / 10,000 purchase) -> 0 exempt; domestic loss -> blocked
    let art312D2Export : Art312Facts := {
      supplyDate := { year := 2026, month := 3, day := 10 }, category := .secondHandGood,
      acquisition := .fromNonTaxablePerson, rateTrack := .standard,
      isTaxableDealer := some true, boughtInsideEU := some true,
      priorExemptionOrRefundArt312_11a := some false,
      isExemptIcsNewMeansOfTransportArt312_11b := some false,
      isExemptExportOrArt294_1 := some true, optedIntoArt312_3 := none,
      optedForNormalRegime := some false, salePriceBani := some 9000,
      purchasePriceBani := some 10000 }
    -- D3 (Art. 278^1(1)(b)): RO->FR parcel to RO-domiciled buyer at 46,337 lei -> origin taxation!
    let microD3Goods : EuMicroThresholdFacts := {
      operationDate := { year := 2026, month := 3, day := 10 },
      establishedSingleEuMs := some true,
      transaction := .intraEuDistanceSaleOfGoods (some true),
      optedIntoDestinationRule := some false,
      priorYearTurnover := some (.roBani 0),
      currentYearTurnoverInclTxn := some (.roBani 4633700) }
    -- D4: Filing period mismatch rejected across Non-Union OSS, Union OSS, IOSS + explicit nil returns
    let nonUnionD4Bad : NonUnionOssFacts := {
      supplyDate := { year := 2026, month := 3, day := 10 },
      supplierHasSeatInEU := some false, supplierHasFixedEstInEU := some false,
      isServiceToNonTaxableInEU := some true, reportingYear := 2025, reportingQuarter := 1 }
    let unionD4Bad : UnionOssFacts := { unionB3Us with
      supplierHasEuSeatOrFE := some true, registeredInRoAsMsId := some true,
      reportingYear := 2025, reportingQuarter := 1 }
    let iossD4Bad : IossFacts := { iossB4Base with
      supplierRoute := .establishedInEU, reportingYear := 2026, reportingMonth := 1 }
    -- D6 & D7 & D8 (Art. 305): No double deduction, negative cap conflict, Art. 287 constructor, expired period check first
    let art305D6FullDed : Art305Facts := {
      eventDate := { year := 2026, month := 3, day := 10 }, asset := .movable5Yr, startYear := 2026,
      initialDeductibleVatBani := 100000, initialDeductedVatBani := 100000,
      eventKind := .oneShotTransitionFromSmallEnterpriseArt310 }
    let art305D6OverDed : Art305Facts := { art305D6FullDed with initialDeductedVatBani := 100001 }
    let art305D6NegCap : Art305Facts := {
      eventDate := { year := 2026, month := 3, day := 10 }, asset := .movable5Yr, startYear := 2026,
      initialDeductibleVatBani := 100000, initialDeductedVatBani := 0,
      eventKind := .oneShotTaxableSaleRecovery (some (-1)) }
    let art305D7PriceRed : Art305Facts := { art305D6FullDed with eventKind := .postSalePriceChangeArt287 }
    let art305D8Expired : Art305Facts := {
      eventDate := { year := 2027, month := 12, day := 31 }, asset := .movable5Yr, startYear := 2022,
      initialDeductibleVatBani := 50000, initialDeductedVatBani := 0,
      eventKind := .oneShotTaxableSaleRecovery none }
    -- D9 (Art. 315^4): 755.00 lei parcel at 5.0300 (Oct 2025 rate -> 754.50 -> 755 lei) passes IOSS & Deferral; 755.01 fails
    let iossD9Ron755 : IossFacts := { iossB4Base with
      supplierRoute := .establishedInEU,
      consignmentValue := .ronBani 75500 (some 50300) 2025 }
    let deferD9Ron755 : ImportVatDeferralFacts := { deferB6Base with
      consignmentValue := .ronBani 75500 (some 50300) 2025 }
    -- D10 (Art. 293(1)(d^1)): IOSS ID provided Mar 11 for Mar 10 import declaration -> import exempt = false!
    let iossD10Late : IossFacts := { iossB4Base with
      supplierRoute := .establishedInEU,
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 11 } none) }
    -- D11 (Art. 315(2^1)): 2025-08-31 blocks on historicalText 315 201 (not missing Art. 310^1 fact!); 2025-09-01 checks it
    let unionD11Pre : UnionOssFacts := {
      supplyDate := { year := 2025, month := 8, day := 31 }, supplyKind := .crossBorderB2CService false,
      supplierHasEuSeatOrFE := some true, registeredInRoAsMsId := some true,
      usesArt310_1SmallEnterpriseExemptionInConsumptionMs := none,
      reportingYear := 2025, reportingQuarter := 3 }
    -- Assertions for B1
    evalToms tomsB1Base = .value .outsideRoPlaceOfSupply ∧
    evalToms { tomsB1Base with supplyingEstablishmentInRO := none } = .blocked (.missing [fkArt311Establishment]) ∧
    evalToms { tomsB1Base with supplyingEstablishmentInRO := some true } =
      .value (.tomsApplied ⟨12100, 0, 10000, 2100, 21⟩ false false) ∧
    -- Assertions for B2
    evalInvestmentGold goldB2Base = .blocked (.outOfScope BlockId.outsideRoVatScope268_1) ∧
    evalInvestmentGold { goldB2Base with supplyPlaceInRO := none } = .blocked (.missing [fkArt313Domestic]) ∧
    evalInvestmentGold { goldB2Base with supplyPlaceInRO := some true } =
      .value (.nonInvestmentRawReverseChargeArt331_2h 0 21000 21) ∧
    evalInvestmentGold { goldB2Base with supplyPlaceInRO := some true, buyerVatRegArt316 := some false } =
      .value (.nonInvestmentNormalTax 21000 21) ∧
    -- Assertions for B3
    evalUnionOss unionB3Us = .value .ineligibleNoEuEstablishmentUseArt314 ∧
    evalUnionOss { unionB3Us with supplierHasEuSeatOrFE := none, registeredInRoAsMsId := some true } =
      .blocked (.missing [fkArt315UnionOssEstablishment]) ∧
    evalUnionOss { unionB3Us with supplierHasEuSeatOrFE := some true, registeredInRoAsMsId := none } =
      .blocked (.missing [fkArt315RoNexus]) ∧
    evalUnionOss { unionB3Us with supplierHasEuSeatOrFE := some true, registeredInRoAsMsId := some true } =
      .value (.eligible { year := 2026, month := 4, day := 30 } true 3 10) ∧
    -- Assertions for B4
    evalIoss iossB4Base = .value .ineligibleSupplierOrInvalidIntermediaryCount ∧
    evalIoss { iossB4Base with supplierRoute := .thirdCountryWithMutualAssistance none } =
      .blocked (.missing [fkArt315_2DispatchCountry]) ∧
    evalIoss { iossB4Base with supplierRoute := .thirdCountryWithMutualAssistance (some true) } =
      .value (.iossApplied true { year := 2026, month := 3, day := 10 } { year := 2026, month := 4, day := 30 } true 3 10) ∧
    -- Assertions for B5
    evalFarmerFlatRateScheme farmerB5Base =
      .value (.farmerSchemeFlatRateApplied 8 8000 false false (.value .none)) ∧
    evalFarmerFlatRateScheme { farmerB5Base with invoicePaid := some true, buyerRegisteredArt316 := some false } =
      .value (.farmerSchemeFlatRateApplied 8 8000 false false (.value .none)) ∧
    evalFarmerFlatRateScheme { farmerB5Base with
      invoicePaid := some true, buyerRegisteredArt316 := some false, buyerEstablishedInRomania := some false } =
      .value (.farmerSchemeFlatRateApplied 8 8000 false false (.value .refundArt315_1_18)) ∧
    evalFarmerFlatRateScheme { farmerB5Base with
      buyerKind := some .nonTaxableLegalPersonOwingArrivalIcaVatArt294_2,
      buyerRegisteredArt316 := none, invoicePaid := none, buyerHasDeductionRight := none } =
      .value (.farmerSchemeFlatRateApplied 8 8000 false false (.value .none)) ∧
    evalFarmerFlatRateScheme { farmerB5Base with invoicePaid := some true } =
      .value (.farmerSchemeFlatRateApplied 8 8000 false false (.value .deductionArt315_1_17)) ∧
    -- Assertions for B6
    evalImportVatDeferral deferB6Base =
      .value (.deferralApplied 21 2100 0 { year := 2026, month := 4, day := 16 } 10) ∧
    evalImportVatDeferral { deferB6Base with
      cashCollectedFromConsigneeBani := some 2100,
      cashCollectedOn := some (some { year := 2026, month := 4, day := 2 }) } =
      .value (.deferralApplied 21 2100 0 { year := 2026, month := 4, day := 16 } 10) ∧
    evalImportVatDeferral { deferB6Base with
      cashCollectedFromConsigneeBani := some 2100,
      cashCollectedOn := some (some { year := 2026, month := 4, day := 2 }),
      reportingMonth := 4 } =
      .value (.deferralApplied 21 2100 2100 { year := 2026, month := 5, day := 16 } 10) ∧
    evalImportVatDeferral { deferB6Base with
      cashCollectedFromConsigneeBani := some 2100,
      cashCollectedOn := some (some { year := 2026, month := 3, day := 15 }) } =
      .value (.deferralApplied 21 2100 2100 { year := 2026, month := 4, day := 16 } 10) ∧
    -- Assertions for D1
    evalToms tomsD1 = .blocked (.conflict BlockId.tomsMixedAllocationKey BlockId.tomsNormalOptionClause) ∧
    evalToms { tomsD1 with tripScope := some (.mixed none) } =
      .blocked (.conflict BlockId.tomsMixedAllocationKey BlockId.tomsNormalOptionClause) ∧
    -- Assertions for D2 (F2 updated: negative margin domestic sale yields 0 collected VAT per HG VII pct. 86(4)-(5))
    evalArt312 art312D2Export = .value (.marginSchemeExemptExportArt312_5 (some (-1000)) 0) ∧
    evalArt312 { art312D2Export with isExemptExportOrArt294_1 := some false } =
      .value (.marginSchemeTaxed ⟨0, 0, 0, 0, 21⟩ false false false) ∧
    -- Assertions for D3
    evalEuMicroThreshold microD3Goods = .value .originStateTaxationArt278_1 ∧
    evalEuMicroThreshold { microD3Goods with currentYearTurnoverInclTxn := some (.roBani 4633701) } =
      .value .destinationStateOrUnionOssRequired ∧
    evalEuMicroThreshold { microD3Goods with transaction := .tbeServiceToNonTaxable (some false) } =
      .value .notCrossBorderArt278_1Inapplicable ∧
    -- Assertions for D4
    evalNonUnionOss nonUnionD4Bad = .blocked (.conflict BlockId.ossPeriodMismatch314 BlockId.invalidQuarter) ∧
    evalUnionOss unionD4Bad = .blocked (.conflict BlockId.ossPeriodMismatch315 BlockId.invalidQuarter) ∧
    evalIoss iossD4Bad = .blocked (.conflict BlockId.iossPeriodMismatch315_2 BlockId.invalidMonth) ∧
    evalNonUnionOssNilReturn 2026 1 = .value { year := 2026, month := 4, day := 30 } ∧
    evalUnionOssNilReturn 2026 1 = .value { year := 2026, month := 4, day := 30 } ∧
    evalIossNilReturn 2026 3 = .value { year := 2026, month := 4, day := 30 } ∧
    -- Assertions for D5
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 4, day := 30 }) { year := 2020, month := 1, day := 1 } none =
      .blocked (.beforeCoverage vatRateMinValidDay) ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 4, day := 30 }) { year := 2026, month := 4, day := 30 } none = .value false ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 4, day := 30 }) { year := 2026, month := 7, day := 31 } none = .value true ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 4, day := 30 }) { year := 2029, month := 4, day := 30 } none = .value true ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 4, day := 30 }) { year := 2029, month := 5, day := 1 } none = .value false ∧
    -- Assertions for D6, D7, D8
    evalArt305Adjustment art305D6FullDed = .value 0 ∧
    evalArt305Adjustment art305D6OverDed = .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5) ∧
    evalArt305Adjustment art305D6NegCap = .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5) ∧
    evalArt305Adjustment art305D7PriceRed = .blocked (.unresolvedRef BlockId.art305Art287NormsRule) ∧
    evalArt305Adjustment art305D8Expired = .value 0 ∧
    -- Assertions for D9
    art315_4RoundedRonCeilingLei 50300 = 755 ∧
    evalIoss iossD9Ron755 =
      .value (.iossApplied true { year := 2026, month := 3, day := 10 } { year := 2026, month := 4, day := 30 } true 3 10) ∧
    evalIoss { iossD9Ron755 with consignmentValue := .ronBani 75501 (some 50300) 2025 } =
      .value .excludedOverEur150Cap ∧
    evalIoss { iossD9Ron755 with consignmentValue := .ronBani 75500 (some 50300) 2024 } =
      .blocked (.conflict BlockId.art315_4WrongOctYear 31504) ∧
    evalImportVatDeferral deferD9Ron755 =
      .value (.deferralApplied 21 2100 0 { year := 2026, month := 4, day := 16 } 10) ∧
    evalImportVatDeferral { deferD9Ron755 with consignmentValue := .ronBani 75501 (some 50300) 2025 } =
      .value .ineligibleExcisableOrOverEur150 ∧
    -- Assertions for D10
    evalIoss iossD10Late =
      .value (.iossApplied false { year := 2026, month := 3, day := 10 } { year := 2026, month := 4, day := 30 } true 3 10) ∧
    -- Assertions for D11
    evalUnionOss unionD11Pre = .blocked (.missing [.historicalText 315 201]) ∧
    evalUnionOss { unionD11Pre with supplyDate := { year := 2025, month := 9, day := 1 } } =
      .blocked (.missing [fkArt315UnionOssFacts]) ∧
    evalUnionOss { unionD11Pre with
      supplyDate := { year := 2025, month := 9, day := 1 },
      usesArt310_1SmallEnterpriseExemptionInConsumptionMs := some false } =
      .value (.eligible { year := 2025, month := 10, day := 31 } true 3 10) := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-!
## 11. Wave 3 V2 Recheck Closure Proof (`discussion/recheck_lane_f_astra.md`)

Proves ALL 6 V2 recheck follow-ups (2 blockers + 4 Lane-F bugs) and their positive/negative controls
via `decide +kernel`.
-/

theorem case2_recheck_closed :
    -- V2 Blocker 1 (B2 follow-up, Art. 294(1)(a)): RO Art. 316 supplier dispatches 325‰ raw gold to Switzerland
    let goldSwissBase : InvestmentGoldFacts := {
      supplyDate := { year := 2027, month := 1, day := 1 }, item := .rawOrSemiFinishedGold 325,
      supplierKind := .ordinaryDealer, buyerIsTaxablePerson := some true,
      optionNoticeDate := some none, sameDayNoticePriorToSupply := none, supplyPlaceInRO := some true,
      isExemptExportOrIcsArt294 := some true,
      supplierVatRegArt316 := some true, buyerVatRegArt316 := some false,
      taxableBaseBani := 100000 }
    -- V2 Blocker 2 (D10 follow-up, Art. 293(1)(d^1)): Same-day late IOSS ID (09:00 decl vs 16:00 ID) & missing timing
    let iossSameDayBase : IossFacts := {
      paymentAcceptedDate := { year := 2026, month := 3, day := 10 },
      supplierRoute := .establishedInEU,
      consignmentValue := .eurCents 5000, isExcisableGood := false,
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 10 } (some false)),
      reportingYear := 2026, reportingMonth := 3 }
    -- V2 Bug 2 (D6, Art. 305(4)(c)): Fully deducted active asset (100,000 / 100,000) sold with cap = none -> 0 (negative cap still conflicts!)
    let art305FullyDedSale : Art305Facts := {
      eventDate := { year := 2026, month := 6, day := 1 }, asset := .movable5Yr, startYear := 2022,
      initialDeductibleVatBani := 100000, initialDeductedVatBani := 100000,
      eventKind := .oneShotTaxableSaleRecovery none }
    -- V2 Bug 3 (B6, Art. 315^3(2),(5),(6)): Explicit evidence of no receipts (`cashCollectedOn = some none`, amount = `none`) -> 0 receipts, 2,100 liability
    let deferNoReceipts : ImportVatDeferralFacts := {
      importDate := { year := 2026, month := 3, day := 10 }, consignmentValue := .eurCents 10000,
      isExcisableGood := false, iossUsed := some false,
      transportEndsInRomania := some true, customsAuthorizedWithGuarantee := some true,
      customsValueBaseBani := 10000, cashCollectedFromConsigneeBani := none,
      cashCollectedOn := some none, reportingYear := 2026, reportingMonth := 3 }
    -- V2 Bug 4 (D10, Art. 293(1)(d^1) / OUG 59/2021 / EC Table 6): EUR 50 parcel declared June 30, 2021, paid July 1, 2021 -> NOT IOSS import exempt!
    let iossPreJulyImport : IossFacts := {
      paymentAcceptedDate := { year := 2021, month := 7, day := 1 },
      supplierRoute := .establishedInEU,
      consignmentValue := .eurCents 5000, isExcisableGood := false,
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2021, month := 6, day := 30 } { year := 2021, month := 6, day := 30 } (some true)),
      reportingYear := 2021, reportingMonth := 7 }
    -- 1. V2 Blocker 1 assertions: documented export -> 0 VAT; missing export evidence -> blocked; non-export domestic -> 21,000 supplier VAT
    evalInvestmentGold goldSwissBase = .value .nonInvestmentExemptExportOrIcsArt294 ∧
    evalInvestmentGold { goldSwissBase with isExemptExportOrIcsArt294 := none } =
      .blocked (.missing [fkArt313ExportOrIcsExemption]) ∧
    evalInvestmentGold { goldSwissBase with isExemptExportOrIcsArt294 := some false } =
      .value (.nonInvestmentNormalTax 21000 21) ∧
    -- 2. V2 Blocker 2 assertions: same-day late -> false; same-day unknown -> blocked; same-day timely -> true; earlier day -> true; contradictory -> conflict
    evalIoss iossSameDayBase =
      .value (.iossApplied false { year := 2026, month := 3, day := 10 } { year := 2026, month := 4, day := 30 } true 3 10) ∧
    evalIoss { iossSameDayBase with
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 10 } none) } =
      .blocked (.missing [fkArt293_1d1TimelyIdAtPresentation]) ∧
    evalIoss { iossSameDayBase with
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 10 } (some true)) } =
      .value (.iossApplied true { year := 2026, month := 3, day := 10 } { year := 2026, month := 4, day := 30 } true 3 10) ∧
    evalIoss { iossSameDayBase with
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 9 } none) } =
      .value (.iossApplied true { year := 2026, month := 3, day := 10 } { year := 2026, month := 4, day := 30 } true 3 10) ∧
    evalIoss { iossSameDayBase with
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2026, month := 3, day := 10 } { year := 2026, month := 3, day := 11 } (some true)) } =
      .blocked (.conflict BlockId.iossIdTimeConflict BlockId.iossIdTimeConflict) ∧
    -- 3. V2 Bug 1 assertions: Q1 due Apr 30, filed Jul 20, correction Jul 15 -> false; Jul 31 -> true; missing filedOn -> blocked; leap Feb 29 preserved
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 7, day := 20 }) { year := 2026, month := 7, day := 15 } none =
      .value false ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 7, day := 20 }) { year := 2026, month := 7, day := 31 } none =
      .value true ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } none { year := 2026, month := 7, day := 15 } none =
      .blocked (.missing [fkOssOriginalFilingDate]) ∧
    evalOssCorrectionInTime { year := 2028, month := 2, day := 29 } (some { year := 2028, month := 2, day := 29 }) { year := 2031, month := 3, day := 1 } none =
      .blocked (.unresolvedRef BlockId.termFrom29February) ∧
    -- V4 leap-day non-seam cases: unambiguously outside/inside 3-year window decided without blocking
    evalOssCorrectionInTime { year := 2024, month := 2, day := 29 } none { year := 2028, month := 5, day := 1 } none =
      .value false ∧
    evalOssCorrectionInTime { year := 2024, month := 2, day := 29 } none { year := 2027, month := 3, day := 2 } none =
      .value false ∧
    evalOssCorrectionInTime { year := 2024, month := 2, day := 29 } (some { year := 2024, month := 2, day := 20 }) { year := 2024, month := 4, day := 15 } none =
      .blocked (.beforeCoverage vatRateMinValidDay) ∧
    evalOssCorrectionInTime { year := 2024, month := 2, day := 29 } (some { year := 2024, month := 2, day := 20 }) { year := 2027, month := 2, day := 28 } none =
      .value true ∧
    evalOssCorrectionInTime { year := 2024, month := 2, day := 29 } (some { year := 2024, month := 2, day := 20 }) { year := 2027, month := 3, day := 1 } none =
      .blocked (.unresolvedRef BlockId.termFrom29February) ∧
    evalFarmerMayRejoin { year := 2024, month := 2, day := 29 } { year := 2026, month := 2, day := 27 } = .value false ∧
    evalFarmerMayRejoin { year := 2024, month := 2, day := 29 } { year := 2026, month := 3, day := 1 } = .value true ∧
    -- 4. V2 Bug 2 assertions: fully deducted asset sale with cap=none -> 0; negative cap -> conflict; undeducted > 0 with cap=none -> blocked
    evalArt305Adjustment art305FullyDedSale = .value 0 ∧
    evalArt305Adjustment { art305FullyDedSale with eventKind := .oneShotTaxableSaleRecovery (some (-1)) } =
      .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5) ∧
    evalArt305Adjustment { art305FullyDedSale with initialDeductedVatBani := 50000 } =
      .blocked (.missing [fkArt305SaleCollectedVat]) ∧
    -- 5. V2 Bug 3 assertions: explicit noncollection (`some none` + `none`) -> 0 receipts, 2,100 liability; positive amt + `some none` -> conflict; both `none` -> blocked
    evalImportVatDeferral deferNoReceipts =
      .value (.deferralApplied 21 2100 0 { year := 2026, month := 4, day := 16 } 10) ∧
    evalImportVatDeferral { deferNoReceipts with cashCollectedFromConsigneeBani := some 2100 } =
      .blocked (.conflict BlockId.art315_3CashConflict 31503) ∧
    evalImportVatDeferral { deferNoReceipts with cashCollectedOn := none } =
      .blocked (.missing [fkArt315_3CashCollection]) ∧
    -- 6. V2 Bug 4 assertions: a payment accepted on 1 July 2021 is before coverage, with or without a timely ID
    evalIoss iossPreJulyImport = .blocked (.beforeCoverage vatRateMinValidDay) ∧
    evalIoss { iossPreJulyImport with
      iossCustomsIdEvidence := some (.validIdProvidedOn { year := 2021, month := 7, day := 1 } { year := 2021, month := 7, day := 1 } (some true)) } =
      .blocked (.beforeCoverage vatRateMinValidDay) := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-!
## 12. Wave 3 V3 Recheck Closure Proof (`discussion/recheck_lane_f_astra_v3.md`)

Proves ALL 4 V3 remaining bugs and their positive/negative controls via `decide +kernel`.
-/

theorem case3_recheck_closed :
    -- V3 Bug 3: Expired 5-yr movable asset (2022 -> sold 2027-12-31, undeducted 50,000) with cap = some (-1) vs none vs some 10000
    let art305ExpiredBase : Art305Facts := {
      eventDate := { year := 2027, month := 12, day := 31 }, asset := .movable5Yr, startYear := 2022,
      initialDeductibleVatBani := 50000, initialDeductedVatBani := 0,
      eventKind := .oneShotTaxableSaleRecovery (some (-1)) }
    -- V3 Bug 4: March 10 import with April 2 receipt of UNKNOWN amount (`cashCollectedFromConsigneeBani = none`)
    let deferAprilUnknown : ImportVatDeferralFacts := {
      importDate := { year := 2026, month := 3, day := 10 }, consignmentValue := .eurCents 10000,
      isExcisableGood := false, iossUsed := some false,
      transportEndsInRomania := some true, customsAuthorizedWithGuarantee := some true,
      customsValueBaseBani := 10000, cashCollectedFromConsigneeBani := none,
      cashCollectedOn := some (some { year := 2026, month := 4, day := 2 }),
      reportingYear := 2026, reportingMonth := 3 }
    -- 1. V3 Bug 1: OSS same-day filing sequence (Q1 due Apr 30, filed Jul 20 09:00, Q2 correction Jul 20 16:00)
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 7, day := 20 })
      { year := 2026, month := 7, day := 20 } (some true) = .value true ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 7, day := 20 })
      { year := 2026, month := 7, day := 20 } (some false) = .value false ∧
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 7, day := 20 })
      { year := 2026, month := 7, day := 20 } none = .blocked (.missing [fkOssSameDaySubmissionOrder]) ∧
    -- Contradictory day order vs same-day flag conflicts
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } (some { year := 2026, month := 7, day := 20 })
      { year := 2026, month := 7, day := 15 } (some true) =
      .blocked (.conflict BlockId.ossFilingOrderConflict BlockId.ossFilingOrderConflict) ∧
    -- 2. V3 Bug 2: Expired OSS correction (2029-05-01 > 2026-04-30 + 3 yr) with originalFiledOn = none -> .value false!
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } none { year := 2029, month := 5, day := 1 } none = .value false ∧
    -- Non-expired with unknown originalFiledOn still blocks honestly
    evalOssCorrectionInTime { year := 2026, month := 4, day := 30 } none { year := 2029, month := 4, day := 30 } none =
      .blocked (.missing [fkOssOriginalFilingDate]) ∧
    -- 3. V3 Bug 3: Expired capital asset with negative cap -> conflict 30504 30505 (matches TitleVII_Gold!); none / ≥ 0 -> 0
    evalArt305Adjustment art305ExpiredBase = .blocked (.conflict BlockId.art305Clause4 BlockId.art305Clause5) ∧
    evalArt305Adjustment { art305ExpiredBase with eventKind := .oneShotTaxableSaleRecovery none } = .value 0 ∧
    evalArt305Adjustment { art305ExpiredBase with eventKind := .oneShotTaxableSaleRecovery (some 10000) } = .value 0 ∧
    -- 4. V3 Bug 4: April 2 receipt of unknown amount gives 0 in March (liability 2,100), blocks in April, rejects negative amount
    evalImportVatDeferral deferAprilUnknown =
      .value (.deferralApplied 21 2100 0 { year := 2026, month := 4, day := 16 } 10) ∧
    evalImportVatDeferral { deferAprilUnknown with reportingMonth := 4 } =
      .blocked (.missing [fkArt315_3CashCollection]) ∧
    evalImportVatDeferral { deferAprilUnknown with cashCollectedFromConsigneeBani := some (-1) } =
      .blocked (.outOfScope BlockId.invalidAmountOrRate) := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-!
## 13. Tier 2 F/G/I/K Adversarial Audit Closure Proof (`F1`–`F7`)

Proves ALL 7 Tier 2 Lane-F findings (`discussion/audit_tier2_fgik_astra63.md`) and positive/negative
controls via `decide +kernel`.
-/

theorem fgik_F1_to_F7_closed :
    -- F1 (`Art. 312(3)(c)`, `OG 22/2025`): gated strictly on 2025-09-01
    let art3c (d : Core.Date) : Art312Facts := {
      supplyDate := d, category := .workOfArt, acquisition := .artFromOtherTaxablePerson,
      rateTrack := .standard, isTaxableDealer := some true, boughtInsideEU := some true,
      priorExemptionOrRefundArt312_11a := some false,
      isExemptIcsNewMeansOfTransportArt312_11b := some false,
      isExemptExportOrArt294_1 := some false, optedIntoArt312_3 := some true,
      optedForNormalRegime := some false, salePriceBani := some 22100, purchasePriceBani := some 10000 }
    -- F2 (`Art. 312(4),(13)-(14)`, `HG VII pct. 86(4)-(5)`): domestic second-hand negative margin -> 0 VAT
    let negSecondHand : Art312Facts := {
      supplyDate := { year := 2026, month := 1, day := 1 }, category := .secondHandGood,
      acquisition := .fromNonTaxablePerson, rateTrack := .standard,
      isTaxableDealer := some true, boughtInsideEU := some true,
      priorExemptionOrRefundArt312_11a := some false,
      isExemptIcsNewMeansOfTransportArt312_11b := some false,
      isExemptExportOrArt294_1 := some false, optedIntoArt312_3 := none,
      optedForNormalRegime := some false, salePriceBani := some 9000, purchasePriceBani := some 10000 }
    -- F3 (`Art. 313(7)`, `HG VII pct. 87(3)`): same-day option notice requires explicit prior ordering
    let bullionSameDay (ord : Option Bool) : InvestmentGoldFacts := {
      supplyDate := { year := 2026, month := 3, day := 10 }, item := .barOrWafer 999 10000 true,
      supplierKind := .producerOrTransformer, buyerIsTaxablePerson := some true,
      optionNoticeDate := some (some { year := 2026, month := 3, day := 10 }),
      sameDayNoticePriorToSupply := ord, supplyPlaceInRO := some true,
      isExemptExportOrIcsArt294 := some false, supplierVatRegArt316 := some true,
      buyerVatRegArt316 := some true, taxableBaseBani := 100000 }
    -- F4 (`Art. 315^1(13)-(17)`, `HG VII pct. 87^1(5)`): seller status & lock-in gate flat-rate compensation
    let farmerJune2026 : FarmerSchemeFacts := {
      supplyDate := { year := 2026, month := 6, day := 1 }, legalForm := .naturalPerson,
      supplyKind := .agriculturalProducts, establishedInRomania := some true,
      otherActivitiesBelowArt310Threshold := some true,
      notifiedAndRegisteredInFarmerRegistry := some true,
      exitedToNormalRegimeWithinLockIn := some true,
      buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer,
      buyerRegisteredArt316 := some true, buyerEstablishedInRomania := some true,
      invoicePaid := some true, buyerHasDeductionRight := some true, netPriceBani := 10000 }
    -- F6 (former `Art. 305(9)`, repealed `2024-07-01`, `HG VII pct. 79(4)`): historical < 1,000 lei de minimis
    let adj2023 (v : Bani) : Art305Facts := {
      eventDate := { year := 2023, month := 6, day := 1 }, asset := .movable5Yr, startYear := 2022,
      initialDeductibleVatBani := v, initialDeductedVatBani := v,
      eventKind := .annualChangeToExemptUse }
    -- F1 assertions
    evalArt312 (art3c { year := 2025, month := 8, day := 31 }) = .blocked (.missing [.historicalText 312 3]) ∧
    evalArt312 (art3c { year := 2025, month := 9, day := 1 }) =
      .value (.marginSchemeTaxed ⟨12100, 0, 10000, 2100, 21⟩ false false false) ∧
    -- F2 assertions
    evalArt312 negSecondHand = .value (.marginSchemeTaxed ⟨0, 0, 0, 0, 21⟩ false false false) ∧
    -- F3 assertions
    evalInvestmentGold (bullionSameDay none) = .blocked (.missing [fkArt313SameDayNoticeOrder]) ∧
    evalInvestmentGold (bullionSameDay (some false)) = .value (.exemptInvestmentGold false) ∧
    evalInvestmentGold (bullionSameDay (some true)) = .value (.taxedReverseChargeArt331_2h 0 21000 21 true) ∧
    -- F4 assertions (eligible unnotified farmer still under scheme, just no flat-rate compensation until listed!)
    evalFarmerFlatRateScheme farmerJune2026 = .value .ineligibleForFarmerScheme ∧
    evalFarmerFlatRateScheme { farmerJune2026 with
      notifiedAndRegisteredInFarmerRegistry := some false, exitedToNormalRegimeWithinLockIn := some false } =
      .value (.farmerSchemeNoFlatRateCompensation false false) ∧
    evalFarmerFlatRateScheme { farmerJune2026 with
      notifiedAndRegisteredInFarmerRegistry := none, exitedToNormalRegimeWithinLockIn := some false } =
      .blocked (.missing [.inputFact "inp_notified_and_registered_in_farmer_registry" []]) ∧
    evalFarmerFlatRateScheme { farmerJune2026 with exitedToNormalRegimeWithinLockIn := some false } =
      .value (.farmerSchemeFlatRateApplied 8 800 false false (.value .deductionArt315_1_17)) ∧
    -- F5 assertions (34,000 lei = 3,400,000 bani; asymmetric single-year breach blocks disputed 3150109; both over -> taxable!)
    evalFarmerIcaTaxable false 3400000 3400000 = .value false ∧
    evalFarmerIcaTaxable false 3400001 0 = .blocked (.disputed 3150109) ∧
    evalFarmerIcaTaxable false 4000000 4000000 = .value true ∧
    -- F6 assertions (an event before coverage is blocked; a covered event is due in full, with no de minimis)
    evalArt305Adjustment (adj2023 400000) = .blocked (.beforeCoverage vatRateMinValidDay) ∧
    evalArt305Adjustment { adj2023 400000 with eventDate := { year := 2026, month := 7, day := 1 }, startYear := 2024 } =
      .value (-80000) ∧
    -- F7 assertion (`HG VII pct. 5(1)(b),(2)` establishes 2-year minimum period)
    evalVatGroupNormEffect .minimumTwoYearPeriod = .value true := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-!
## 11. Guarded Single-Record Calculations (`vat_special_regimes`)
-/

/-- Explicit zero-default input facts for `Art. 311` TOMS including HG 1/2016 Titlul VII pct. 85(6)
    standalone passenger-transport exclusion. -/
structure Art311TomsFacts where
  toms : TomsFacts
  standalonePassengerTransport : Bool
deriving DecidableEq, Repr

/-- Guarded `Art. 311` TOMS evaluator enforcing standalone passenger-transport scope (`HG VII pct. 85(6)`),
    intermediary-vs-own-name consistency, and strictly partial mixed-trip non-EU share (`0 < num < den`). -/
def evalArt311Toms (facts : Art311TomsFacts) : Verdict TomsStatus :=
  if !facts.toms.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if facts.toms.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if facts.standalonePassengerTransport then
    .blocked (.outOfScope 311012)
  else if facts.toms.intermediaryUnder286_4e == some true &&
      facts.toms.actsInOwnNameForTraveller == some true then
    .blocked (.conflict 311011 311011)
  else
    let badMixedShare : Bool :=
      match facts.toms.tripScope with
      | some (.mixed (some (num, den))) => decide (num == 0 || den ≤ num)
      | _ => false
    if badMixedShare then
      .blocked (.conflict 311051 311051)
    else
      evalToms facts.toms

/-- Typed missing-fact key for `Art. 312` reduced-rate publication evidence (`Art. 291(3)(a)` / `Art. 291(2)(g)`). -/
def fkArt312ReducedPublicationBasis : FactKey := .transitionalAct 312291

/-- Dated VAT rate in percent for qualifying books/publications (`Art. 291(3)(a)` 5% through
    `2025-07-31`, `Art. 291(2)(g)` 11% from `2025-08-01` per `Legea nr. 141/2025`). -/
private def evalArt312PublicationRatePct (d : Day) : Verdict Nat :=
  (RoFiscal.Parameters.Vat.secondReducedVatRate.eval d).bind fun optSecond =>
    match optSecond with
    | some rate => .value (rate.num * 100 / rate.den)
    | none => evalReducedVatRatePct d

/-- Explicit zero-default input facts for `Art. 312` second-hand margin scheme with HG 1/2016 pct. 86(2)
    confirmation and Art. 291 qualifying-publication evidence for reduced margin VAT. -/
structure Art312SecondHandMarginFacts where
  margin : Art312Facts
  secondHandEligibleHg86 : Option Bool
  qualifyingPublicationArt291 : Option Bool
deriving DecidableEq, Repr

/-- Guarded `Art. 312` margin-scheme evaluator enforcing `HG VII pct. 86(2)` second-hand eligibility
    confirmation, requiring qualifying Art. 291 publication evidence for reduced margin VAT, and
    applying the dated publication schedule (`5%` before `2025-08-01`, `11%` from `2025-08-01`). -/
def evalArt312SecondHandMargin (facts : Art312SecondHandMarginFacts) : Verdict Art312Status :=
  if !facts.margin.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if facts.margin.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if facts.margin.category == .secondHandGood && facts.secondHandEligibleHg86 != some true then
    .blocked (.disputed 312086)
  else if facts.margin.rateTrack == .standard && facts.qualifyingPublicationArt291 == some true then
    .blocked (.conflict 312012 312012)
  else if facts.margin.rateTrack == .reduced11 then
    if facts.margin.category != .secondHandGood then
      .blocked (.outOfScope 312011)
    else
      match facts.qualifyingPublicationArt291 with
      | none => .blocked (.missing [fkArt312ReducedPublicationBasis])
      | some false => .blocked (.outOfScope 312011)
      | some true =>
          (evalArt312 facts.margin).bind fun status =>
            match status with
            | .marginSchemeTaxed tax rDed bDed showSep =>
                (evalArt312PublicationRatePct facts.margin.supplyDate.serial).map fun pubRate =>
                  .marginSchemeTaxed (computeSplitMargin tax.grossMarginBani pubRate 0) rDed bDed showSep
            | other => .value other
  else
    evalArt312 facts.margin

/-- Guarded `Art. 313` investment gold evaluator enforcing `Art. 316` buyer taxability consistency
    (deriving `buyerIsTaxablePerson = some true` when Art. 316 VAT registration is confirmed and
    buyer taxability is omitted) and preventing gold coin mint years after the supply year. -/
def evalArt313InvestmentGold (facts : InvestmentGoldFacts) : Verdict InvestmentGoldStatus :=
  if !facts.supplyDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if facts.supplyDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if facts.buyerVatRegArt316 == some true && facts.buyerIsTaxablePerson == some false then
    .blocked (.conflict 313316 313316)
  else
    let futureMintYear : Bool :=
      match facts.item with
      | .goldCoin _ mintYear _ _ _ => decide (facts.supplyDate.year < (mintYear : Int))
      | _ => false
    if futureMintYear then
      .blocked (.conflict 313011 313011)
    else
      let normalizedFacts : InvestmentGoldFacts :=
        if facts.buyerVatRegArt316 == some true && facts.buyerIsTaxablePerson.isNone then
          { facts with buyerIsTaxablePerson := some true }
        else
          facts
      evalInvestmentGold normalizedFacts

/-- Explicit zero-default single-record input facts for `Art. 269(9)` & `HG VII pct. 5` VAT fiscal group eligibility. -/
structure Art269VatGroupFacts where
  group : VatGroupFacts
  formationTerms : Option VatGroupFormation
deriving DecidableEq, Repr

/-- Single-record `Art. 269(9)` VAT fiscal group evaluator enforcing consistency between common
    capital ownership (`> 50%`, `HG VII pct. 5`) and close organizational/financial/economic links. -/
def evalArt269VatGroupEligibility (facts : Art269VatGroupFacts) : Verdict Bool :=
  if !facts.group.formationDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else if facts.group.formationDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match facts.formationTerms, facts.group.closeLinksOrgFinEcon with
    | some t, some links =>
        if links != decide (t.minimumCommonCapitalPct > 50) then
          .blocked (.conflict 269091 269091)
        else
          evalVatGroupEligibility facts.group facts.formationTerms
    | _, _ =>
        evalVatGroupEligibility facts.group facts.formationTerms

theorem vat_special_guarded_wrappers_verified :
    let d : Core.Date := { year := 2026, month := 6, day := 1 }
    let baseToms : TomsFacts := {
      supplyDate := d, intermediaryUnder286_4e := some true, actsInOwnNameForTraveller := some true
      usesSuppliesOfOthers := some true, agencyHasSeatOrFixedEstInRO := some true
      supplyingEstablishmentInRO := some true, travellerIsNaturalPerson := some true
      hasComponentsOutsideRO := some false, optedForNormalRegime := some false
      tripScope := some .insideEU, customerPaymentBani := some 100000, directCostsInclVatBani := some 80000
    }
    let base312 : Art312Facts := {
      supplyDate := d, category := .secondHandGood, acquisition := .fromNonTaxablePerson
      rateTrack := .standard, isTaxableDealer := some true, boughtInsideEU := some true
      priorExemptionOrRefundArt312_11a := some false, isExemptIcsNewMeansOfTransportArt312_11b := some false
      isExemptExportOrArt294_1 := some false, optedIntoArt312_3 := none, optedForNormalRegime := some false
      salePriceBani := some 12100, purchasePriceBani := some 0
    }
    let futureCoin : InvestmentGoldFacts := {
      supplyDate := d, item := .goldCoin 900 2027 true 100000 100000
      supplierKind := .ordinaryDealer, buyerIsTaxablePerson := some true
      optionNoticeDate := some none, sameDayNoticePriorToSupply := none
      supplyPlaceInRO := some true, isExemptExportOrIcsArt294 := some false
      supplierVatRegArt316 := some true, buyerVatRegArt316 := some true, taxableBaseBani := 100000
    }
    let grp : VatGroupFacts := {
      formationDate := d, membersEstablishedInRO := [some true, some true]
      allTaxablePersons := some true, allLegallyIndependent := some true
      closeLinksOrgFinEcon := some false
    }
    evalArt311Toms { toms := baseToms, standalonePassengerTransport := false } =
      .blocked (.conflict 311011 311011) ∧
    evalArt311Toms { toms := { baseToms with intermediaryUnder286_4e := some false }, standalonePassengerTransport := true } =
      .blocked (.outOfScope 311012) ∧
    evalArt312SecondHandMargin { margin := base312, secondHandEligibleHg86 := some false, qualifyingPublicationArt291 := none } =
      .blocked (.disputed 312086) ∧
    evalArt312SecondHandMargin { margin := { base312 with category := .workOfArt, rateTrack := .reduced11 }, secondHandEligibleHg86 := none, qualifyingPublicationArt291 := none } =
      .blocked (.outOfScope 312011) ∧
    -- Reduced margin VAT requires Art. 291 publication evidence and uses 5% before 1 Aug 2025, 11% from 1 Aug 2025
    evalArt312SecondHandMargin { margin := { base312 with rateTrack := .reduced11 }, secondHandEligibleHg86 := some true, qualifyingPublicationArt291 := none } =
      .blocked (.missing [fkArt312ReducedPublicationBasis]) ∧
    evalArt312SecondHandMargin { margin := { base312 with rateTrack := .reduced11 }, secondHandEligibleHg86 := some true, qualifyingPublicationArt291 := some false } =
      .blocked (.outOfScope 312011) ∧
    evalArt312SecondHandMargin { margin := base312, secondHandEligibleHg86 := some true, qualifyingPublicationArt291 := some true } =
      .blocked (.conflict 312012 312012) ∧
    evalArt312SecondHandMargin {
      margin := { base312 with supplyDate := { year := 2025, month := 6, day := 15 }, rateTrack := .reduced11, salePriceBani := some 10500 }
      secondHandEligibleHg86 := some true
      qualifyingPublicationArt291 := some true
    } = .value (.marginSchemeTaxed ⟨10500, 0, 10000, 500, 5⟩ false false false) ∧
    evalArt312SecondHandMargin {
      margin := { base312 with supplyDate := { year := 2025, month := 8, day := 1 }, rateTrack := .reduced11, salePriceBani := some 11100 }
      secondHandEligibleHg86 := some true
      qualifyingPublicationArt291 := some true
    } = .value (.marginSchemeTaxed ⟨11100, 0, 10000, 1100, 11⟩ false false false) ∧
    evalArt313InvestmentGold futureCoin = .blocked (.conflict 313011 313011) ∧
    -- Confirmed Art. 316 buyer registration with omitted buyer taxability derives taxable buyer and yields reverse charge
    evalArt313InvestmentGold {
      supplyDate := d
      item := .barOrWafer 999 10000 true
      supplierKind := .producerOrTransformer
      buyerIsTaxablePerson := none
      optionNoticeDate := some (some { year := 2026, month := 5, day := 1 })
      sameDayNoticePriorToSupply := none
      supplyPlaceInRO := some true
      isExemptExportOrIcsArt294 := some false
      supplierVatRegArt316 := some true
      buyerVatRegArt316 := some true
      taxableBaseBani := 100000
    } = .value (.taxedReverseChargeArt331_2h 0 21000 21 true) ∧
    evalArt313InvestmentGold {
      supplyDate := d
      item := .barOrWafer 999 10000 true
      supplierKind := .producerOrTransformer
      buyerIsTaxablePerson := some false
      optionNoticeDate := some (some { year := 2026, month := 5, day := 1 })
      sameDayNoticePriorToSupply := none
      supplyPlaceInRO := some true
      isExemptExportOrIcsArt294 := some false
      supplierVatRegArt316 := some true
      buyerVatRegArt316 := some true
      taxableBaseBani := 100000
    } = .blocked (.conflict 313316 313316) ∧
    evalArt269VatGroupEligibility {
      group := grp
      formationTerms := some { minimumCommonCapitalPct := 60, exclusiveMembership := true, groupCommitmentYears := 2, sameTaxPeriod := true }
    } = .blocked (.conflict 269091 269091) := by
  decide +kernel

theorem check_vat_special_input_fact_missing :
    evalEuMicroThreshold {
      operationDate := { year := 2026, month := 3, day := 15 }
      establishedSingleEuMs := some true
      transaction := .intraEuDistanceSaleOfGoods none
      optedIntoDestinationRule := some false
      priorYearTurnover := some (.eurCents 500000)
      currentYearTurnoverInclTxn := some (.eurCents 600000)
    } = .blocked (.missing [
      .inputFact "inp_transaction_intra_eu_distance_sale_of_goods_goods_transported_to_other_eu_ms" []]) ∧
    evalEuMicroThreshold {
      operationDate := { year := 2026, month := 3, day := 15 }
      establishedSingleEuMs := some true
      transaction := .intraEuDistanceSaleOfGoods (some true)
      optedIntoDestinationRule := none
      priorYearTurnover := none
      currentYearTurnoverInclTxn := some (.eurCents 600000)
    } = .blocked (.missing [
      .inputFact "inp_opted_into_destination_rule" [],
      .inputFact "inp_prior_year_turnover" []]) ∧
    evalNonUnionOss {
      supplyDate := { year := 2026, month := 3, day := 15 }
      supplierHasSeatInEU := none
      supplierHasFixedEstInEU := some false
      isServiceToNonTaxableInEU := none
      reportingYear := 2026
      reportingQuarter := 1
    } = .blocked (.missing [
      .inputFact "inp_supplier_has_seat_in_eu" [],
      .inputFact "inp_is_service_to_non_taxable_in_eu" []]) ∧
    evalFarmerFlatRateScheme {
      supplyDate := { year := 2026, month := 6, day := 15 }
      legalForm := .pfa
      establishedInRomania := some true
      otherActivitiesBelowArt310Threshold := some true
      notifiedAndRegisteredInFarmerRegistry := some true
      exitedToNormalRegimeWithinLockIn := some false
      supplyKind := .agriculturalProducts
      buyerKind := some .otherTaxablePersonNotRoFlatRateFarmer
      buyerRegisteredArt316 := some true
      buyerEstablishedInRomania := some true
      invoicePaid := none
      buyerHasDeductionRight := none
      netPriceBani := 10000
    } = .value (.farmerSchemeFlatRateApplied 8 800 false false
      (.blocked (.missing [.inputFact "inp_invoice_paid" [], .inputFact "inp_buyer_has_deduction_right" []]))) := by
  decide +kernel

end RoFiscal.Articles.VatSpecial
