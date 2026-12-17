-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title VII (TVA, Arts. 265-334).
-- ABOUTME: Formalizes place of supply, cash accounting, rates/zero-rating, 50% vehicle cap, pro-rata, capital goods, reverse charge, and D300.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.L3.VATDirectiveBridge
import RoFiscal.Generated.CF.T08
import RoFiscal.L1.Resolve

namespace RoFiscal.L2.TitleVII_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L3.VATDirectiveBridge

/-!
## 1. Pinned Statutory Citations (`normalize_v1` SHA-256 digests from `fiscal_code_official.json`)

Every operational Title VII rule formalized below is pinned to its exact `desig_num` and
256-bit `Nat` SHA-256 digest of `normalize_v1(text)` from the live 2026-12-10 `legislatie.just.ro`
snapshot (`RoFiscal.Generated.CF.T08.tree`).
-/

def titleVII_cites : List Cite := [
  -- Art. 268: Operatiuni impozabile
  { art := 26800, para := 100, textSha := 0xcef3dba0344e5c3abaa08c77ac26824ca6dec581b28828d1e1aa47e2cc3da209 }, -- Art. 268(1)
  { art := 26800, para := 200, textSha := 0xa57b772b649cde46604b93e0c8d189c3b7d02afed589684a5debe377d6c5fad3 }, -- Art. 268(2)
  { art := 26800, para := 300, textSha := 0x87fbaa45c190a235cc2c8ca38447746e6399a4463603fefae84c39f5199cf642 }, -- Art. 268(3)
  { art := 26800, para := 400, textSha := 0xdf2c833023f7a1e28965a98cd50a9881fe579945aa8dd753e9d5c6957e86c531 }, -- Art. 268(4)
  -- Art. 278 & Art. 278^1: Locul prestarii de servicii & pragul OSS EUR 10.000 / 46.337 lei
  { art := 27800, para := 100, textSha := 0x2fa21f257bc73cdb335adc55a788a34d46a34d2afcbb99d5f87cabe4a8cf4b4c }, -- Art. 278(1)
  { art := 27800, para := 200, textSha := 0xa6984474bf48c7a67f688245cebba4055256c8f96407b54119e4ecee1e2a8ef4 }, -- Art. 278(2)
  { art := 27800, para := 300, textSha := 0x238efb511b006ff0e4b66295c0eee55b618d2a996fd652bd84d00723ea18d15f }, -- Art. 278(3)
  { art := 27800, para := 400, textSha := 0x13e92480d5c57a1defc25e160cacfc0549b03c7632b16ba11d197fca863d8bfd }, -- Art. 278(4)
  { art := 27800, para := 500, textSha := 0x0bbfaeaf4971e2a39901a153a8fa1188816a48ccf6be5c72e2119774b8eac748 }, -- Art. 278(5)
  { art := 27800, para := 600, textSha := 0xa1f6172a69b059cdcdbf473f4b96907ef05e395e6a89922a623e48978d98f39c }, -- Art. 278(6)
  { art := 27801, para := 100, textSha := 0x8f17f815a0a91d40c3dc97f51837ecc6f3ed3d61df9dc5d625ed6ed5bb76b249 }, -- Art. 278^1(1)
  { art := 27801, para := 200, textSha := 0xc5fee5dbe33f84ba7ea7c20b3b5189a47240ee6cc7689dae96135bf95e108637 }, -- Art. 278^1(2)
  { art := 27801, para := 300, textSha := 0x5cb8bfbb5acfd7c759b2021b8c45e193422f59a05f82b163a21bf2fc3c12edec }, -- Art. 278^1(3)
  { art := 27801, para := 500, textSha := 0xaf6eb4affdbd9c7234670457ac39ce5a908549fbe9f4f2b6ffa9554b774d98f8 }, -- Art. 278^1(5)
  -- Arts. 280-282: Faptul generator, exigibilitatea, TVA la incasare
  { art := 28000, para := 100, textSha := 0xcaac077c7667c27ab8a1babd202eb3f8d9230e951b3570b37efee621cc3f5e48 }, -- Art. 280(1)
  { art := 28000, para := 200, textSha := 0x2f2e0153788436da78f458c2b0ab47044866a97da29943f614435bbf5d8254e1 }, -- Art. 280(2)
  { art := 28000, para := 400, textSha := 0x6b6c9b201e7e7c135bf85f629f9d93dc264bb3a13aa0592f2612e8cda7be3894 }, -- Art. 280(4)
  { art := 28000, para := 500, textSha := 0x5c60ea8c4642beb4eb22f5a4c6a839daf4c923ef4e878062043aae31d8e87f82 }, -- Art. 280(5)
  { art := 28000, para := 700, textSha := 0x77607ffbed7c29cddcc4b7084c619be095f66aa811d0e8b608ef397df9cb6541 }, -- Art. 280(7)
  { art := 28100, para := 100, textSha := 0x3c389406b00bcfb3a1b9042d0a53f87da1c0a52029cc88da82984cb37af90743 }, -- Art. 281(1)
  { art := 28200, para := 100, textSha := 0x3a8b1aaae09cc8bdca8732802305a1799b125a4d94537f95928f7ab59ce90697 }, -- Art. 282(1)
  { art := 28200, para := 200, textSha := 0x52bca0996e40568e912d6becfabfb9fd99b8ad4a9bff0e6a1a6a140abb12e7ed }, -- Art. 282(2)
  { art := 28200, para := 300, textSha := 0x2f61e382785aaa607a1369902f61d7fefd92ecebfbceae2eade67f51e828134f }, -- Art. 282(3)
  { art := 28200, para := 301, textSha := 0x24a236cc74860ad7d0b3a3dfc846b827ce5adfba2b3d7d4a09a63f5c5e19cb60 }, -- Art. 282(3^1)
  { art := 28200, para := 400, textSha := 0x4309bd6b1902d6ee8294d12b8002bec1632fa44181519efdedba2cff50b0813f }, -- Art. 282(4)
  { art := 28200, para := 600, textSha := 0x8ba7522081a1822302237dc8c65bb89d7c7768b52292659700972a023c802ac5 }, -- Art. 282(6)
  { art := 28200, para := 800, textSha := 0x2da5893d46bf0af88039b106b28fad1808ae366d73ade7787bfed51a023b3b59 }, -- Art. 282(8)
  -- Arts. 286-287: Baza de impozitare si ajustarea bazei
  { art := 28600, para := 100, textSha := 0x4ea7eaf60dc30690c1d23fe1f2a5cef00fa9f5a702deb9eda7466bafccdc89a8 }, -- Art. 286(1)
  { art := 28600, para := 300, textSha := 0xf2109b1c5156b2478f36c83991fcb88ee8b8bf39ebac0f0d22d4d8e35442be16 }, -- Art. 286(3)
  { art := 28600, para := 400, textSha := 0x26bf87654ae5a461b655077126b50e316c40c792dbb835d093123073d5cfe758 }, -- Art. 286(4)
  { art := 28700, para := 0,   textSha := 0xf795d39941f15c5c3096a2506a5da39f2b1de3b354b216f4e5415718accff77b }, -- Art. 287
  -- Arts. 291 & 294: Cotele TVA & scutiri cu drept de deducere (export, LIC)
  { art := 29100, para := 100, textSha := 0x5fa4dc1742015689e2cf33e1fa07c156ade55aeaf0ae64af0db72236df69824c }, -- Art. 291(1)
  { art := 29100, para := 200, textSha := 0xf384848802492ad866e77e68397b3165be9c07d4c6988f3eacd34a7cfdff69fe }, -- Art. 291(2)
  { art := 29100, para := 400, textSha := 0xd5dc832fd9a6fa8d93a88aecae01270f8dbf487945673ddc03ca0a9f722a5722 }, -- Art. 291(4)
  { art := 29100, para := 500, textSha := 0x4268e53d98a853f416bd51f0373e214249fc1bee3620e378513c3975d1217d0b }, -- Art. 291(5)
  { art := 29100, para := 600, textSha := 0x1963debadb64bda6dbb163ad505734ea8e0eb907eaf37f63e0435bd5fd0734df }, -- Art. 291(6)
  { art := 29400, para := 100, textSha := 0x6518a4cfb31ba3dd5634417c4c2f3afac9fb4e2787e0f4896984c6694d7096b6 }, -- Art. 294(1)
  { art := 29400, para := 200, textSha := 0x53c66c594cb3d2985bc0336147d375260be56f84287b795df774099faa226c86 }, -- Art. 294(2)
  { art := 29400, para := 201, textSha := 0x479114541bd7e681615b4735f34bfe975badd6176435ae736f91fb0a1012620f }, -- Art. 294(2^1)
  { art := 29400, para := 300, textSha := 0x5960514ee1872b153471a4dfd45547ab5defc1f03b913b2543d5264e4b9409ae }, -- Art. 294(3)
  -- Arts. 297, 298, 300: Drept de deducere, limitare 50% vehicule, pro-rata
  { art := 29700, para := 100, textSha := 0x32308d91a43ea94ef674e6cc541bc99887116cc8da8cbabff2d90d5eca724397 }, -- Art. 297(1)
  { art := 29700, para := 200, textSha := 0x21c68b5f7e08c85d37bedb329e12896be9d3558728bde9a25fde853cd3c52a7e }, -- Art. 297(2)
  { art := 29700, para := 300, textSha := 0x8655e1048d1b6414a0f1029b563a87f4cb2dddd9316332a32d8e16678221a030 }, -- Art. 297(3)
  { art := 29700, para := 400, textSha := 0x16676fbb23ebd4d152db5883555f43284a20c1be1252dd19657390e9eac6b35e }, -- Art. 297(4)
  { art := 29700, para := 700, textSha := 0x4705771ee85d3982a3646dcfe7589161a1912a81d83d3779ea684bd5695c853e }, -- Art. 297(7)
  { art := 29800, para := 100, textSha := 0x1137cbc3fd57f95ca6100cbf7318cbcc01475b24a0c10a691c0571250e608077 }, -- Art. 298(1)
  { art := 29800, para := 200, textSha := 0xa8315e921fd354b2a53783b400a37c30f5a58ea72367717b1b250d1ee5d7ec38 }, -- Art. 298(2)
  { art := 29800, para := 300, textSha := 0x8dde432da78a1e52c60416ba3a0759233339b9373dce48e5f52f0b417cc80389 }, -- Art. 298(3)
  { art := 29800, para := 400, textSha := 0x81b0e407811b6b6d530af66e763a432263dabc50c591e600bc7c60a15eb26b69 }, -- Art. 298(4)
  { art := 30000, para := 300, textSha := 0x592c3b0429c3785e4a6c2a4189963eaa639a74fa71c98adcec0c7699963690f3 }, -- Art. 300(3)
  { art := 30000, para := 400, textSha := 0xa7db2d4beb3bae7c3f35592927425d8ef51ef28462e425593df631ec7448de14 }, -- Art. 300(4)
  { art := 30000, para := 500, textSha := 0xfe39632807c4f9614f1f9471c331a737f5ca6074aa39c4884b35e6f20e44a554 }, -- Art. 300(5)
  { art := 30000, para := 600, textSha := 0x30767c53e5858bdff82fe086884975bd62a9d053573591802dd3aae84b241553 }, -- Art. 300(6)
  { art := 30000, para := 700, textSha := 0xda4ae7f9b90c113f5d4463be095063753144cb803a8594e189e850749abf09e0 }, -- Art. 300(7)
  { art := 30000, para := 800, textSha := 0xf02db17a8abe5f18ec9b4862f14c5d10b94d1ed18cd2b02b8c93136bb65adf34 }, -- Art. 300(8)
  { art := 30000, para := 1400, textSha := 0x84ae2c51ddab27fcc8ff1c7de421aac20df3655689a0cda079df88ca4767fffb }, -- Art. 300(14)
  { art := 30000, para := 1500, textSha := 0x9a2d5914421b7b449efd83e38ec1f315013922f06e2c4cc89c4c490033318e93 }, -- Art. 300(15)
  -- Arts. 303 & 305: Rambursari (> 5.000 lei) & ajustarea bunurilor de capital (5/20 ani)
  { art := 30300, para := 600, textSha := 0xc8325b64d7e204d20e7d31bd55bde811f8938d97a0e6eec2bcabcdaafb3740a7 }, -- Art. 303(6)
  { art := 30300, para := 700, textSha := 0x46c226274a4a8107a3593777c2c4b764fcecccb095ebf5febbb0c4633862fd58 }, -- Art. 303(7)
  { art := 30500, para := 100, textSha := 0xcbd03e8ba8e3d05b35a3adc55f4dd8cf013d5dc7bf32f68501b33a505b682fc3 }, -- Art. 305(1)
  { art := 30500, para := 200, textSha := 0x4a29203b9e9a12375a5c377ebc3c72e1fb3dc06813e98c1924705d014caeefdf }, -- Art. 305(2)
  { art := 30500, para := 300, textSha := 0x6703ca9c681b4650e9b6e8bc6507daad9e1a8bfe31ce0259d4b45a7cea7dd2e7 }, -- Art. 305(3)
  { art := 30500, para := 400, textSha := 0xfe3433d610a197f7fae18788077f4889e1c76e39d96ca71de2e8e1c30fcb0327 }, -- Art. 305(4)
  { art := 30500, para := 500, textSha := 0x00bf3491f30257679c2de29f5dc58ac567fbbb2c4759b7786aa55a224a367512 }, -- Art. 305(5)
  -- Arts. 307, 310, 310^2, 316: Persoana obligata, regim intreprinderi mici, inregistrare TVA
  { art := 30700, para := 100, textSha := 0xb5af083185ef257ba03a58dd053bbeb9d3705acd8a1c4c05ca71007cbf647719 }, -- Art. 307(1)
  { art := 30700, para := 200, textSha := 0x496f438804db50d333220cf43ce0d5e0aa03223d451ae9010bc2dddeecec4bed }, -- Art. 307(2)
  { art := 30700, para := 600, textSha := 0xbcb60543874e6b2bef1597deeb5a0476608868688651743cbb47a06106b5a77e }, -- Art. 307(6)
  { art := 31000, para := 100, textSha := 0xea0f452de862220278f3a1d8a66116c6a52ce0b6c6322e8dcf87ad4d9929268d }, -- Art. 310(1)
  { art := 31000, para := 200, textSha := 0x50b90728ceb0f54a0ef19420ffd17f7c823746654db3765ae91535ac085e4040 }, -- Art. 310(2)
  { art := 31000, para := 300, textSha := 0x66293f7e7dce3c2c88f500cc9a73d083d04ceab25b14198428120851f6f374a8 }, -- Art. 310(3)
  { art := 31000, para := 600, textSha := 0x3655f47270f4786d25d63c60740b9f684aee89f11a2ca3ede7ae41e7bd851df9 }, -- Art. 310(6)
  { art := 31002, para := 100, textSha := 0x3b258b5dd5030876445a14a203080fc2308b877338f08bd994bc4bd885ff34bd }, -- Art. 310^2(1)
  { art := 31002, para := 200, textSha := 0xee94045b4640440493bba943565bd4ffd33631fac8f15d131f09f892312af76a }, -- Art. 310^2(2)
  { art := 31600, para := 100, textSha := 0x26a5a7ba9c558bda7a299af9b15acd4b1fbc4acfafd405a05d0453edd53b07d8 }, -- Art. 316(1)
  { art := 31600, para := 200, textSha := 0xcd984c21f501d2b1da38c5fdb306ccaa4f735af73ea1b83ab5ce9047fbfe5951 }, -- Art. 316(2)
  -- Arts. 322, 323, 326, 331: Perioada fiscala, decont D300, plata, taxare inversa
  { art := 32200, para := 100, textSha := 0x0e425bff1c73cc09f4f877803396dcf930d4f6acc08f8c26a7de0960adc8b201 }, -- Art. 322(1)
  { art := 32200, para := 200, textSha := 0xcbb7d32f65feb52e040c2bc41486e9e0f6480b6465a4921709fb59fead7d28ee }, -- Art. 322(2)
  { art := 32200, para := 700, textSha := 0x976de65bff5c6c61b57a04651cb9af02ab6c8c3435cb1ef876a0916f62a4ba60 }, -- Art. 322(7)
  { art := 32200, para := 800, textSha := 0x2c80b48e130cca010c7bdbff04ced17833ca10bbe7136d33136af78abfb0ebd1 }, -- Art. 322(8)
  { art := 32300, para := 100, textSha := 0xe887e72d58efbde1435849a253f7badcb52559f2ee0554acadaf505233f25aae }, -- Art. 323(1)
  { art := 32300, para := 200, textSha := 0x015060d8a75814742d1956730e8cccf3552814359d8979fd6c2f72caac6ec698 }, -- Art. 323(2)
  { art := 32600, para := 100, textSha := 0x92ecf7d01934b774bce9c0b7c4431e68151fd7dfc2418f34f02b7948e3300077 }, -- Art. 326(1)
  { art := 32600, para := 200, textSha := 0x34e5b283ae2f5635be178ca69c639bfcda85b931563be45a934d5361a9f84630 }, -- Art. 326(2)
  { art := 33100, para := 100, textSha := 0x7c8ca79124e69080c690d19940250ed888ba9a7cef95d439ed40a3f2c8110dd2 }, -- Art. 331(1)
  { art := 33100, para := 200, textSha := 0xd21bb771b154663e082c15b647bdf1b63f076eb1056e761e960198fb9bd9f231 }, -- Art. 331(2)
  { art := 33100, para := 300, textSha := 0x88dba4fb4a98b109043a04e6dcd9bf53e56c0c0fb0d61ee02aaae16f61e05472 }, -- Art. 331(3)
  { art := 33100, para := 500, textSha := 0x0e23c4a8e23c46c209abb523b3b191615f89feff9860ce3ae5950e65e3eba30b }, -- Art. 331(5)
  { art := 33100, para := 600, textSha := 0x6dcf6e25736ff34ef59060bcc9acabdceb80d1745c441577c94d591726629e93 }, -- Art. 331(6)
  { art := 33100, para := 700, textSha := 0x958d3fa2b865c3a27a9566065b27b96639d0d6b832fa44a2ddd6fec4f43b93af }  -- Art. 331(7)
]

/-- Executable uniqueness checker for `(Desig × Desig)` citation keys. -/
private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Exact count of pinned active Title VII statutory nodes (89 nodes across 23 articles). -/
theorem titleVII_cites_count : titleVII_cites.length = 89 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 89 pinned Title VII citations is live,
    unrepealed, and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T08.tree`,
    with zero duplicate `(art, para)` keys! -/
theorem titleVII_cites_fresh :
    titleVII_cites.all (RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    uniqueCiteKeys (titleVII_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned Title VII SHA-256 digest immediately fails `citeFresh`. -/
theorem titleVII_cites_fresh_catches_mutation :
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 33100, para := 700, textSha := 12345 } = false := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers & Typed VAT Evidence Keys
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

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_of_lt (Rat.not_le.mp h)

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin
  split
  · next h => exact h
  · exact Rat.le_refl

theorem ratNonNeg_nonneg (a : Rat) : 0 ≤ ratNonNeg a := by
  unfold ratNonNeg ratMax
  split
  · next h => exact h
  · exact Rat.le_refl

/-- Missing customs / transport proof for Art. 294(1) export exemption (OMFP per Art. 294(3)). -/
def fkExportTransportProof : FactKey := .transitionalAct 29401

/-- Missing intra-Community transport proof for Art. 294(2)(a) LIC exemption (OMFP per Art. 294(3)). -/
def fkLicTransportProof : FactKey := .transitionalAct 29402

/-- Missing / unverified buyer EU VIES VAT ID for Art. 294(2)(a) LIC exemption. -/
def fkLicViesVatId : FactKey := .transitionalAct 29403

/-- Missing D390 VIES recapitulative statement compliance evidence per Art. 294(2^1) & Art. 325. -/
def fkLicD390Proof : FactKey := .transitionalAct 29404

/-- Missing estimated pro-rata when annual denominator turnover is zero (Art. 300(10)(d)). -/
def fkProRataZeroTurnover : FactKey := .transitionalAct 30010

/-- Missing ANAF licensed electricity/gas trader self-declaration list proof (Art. 331(2)(e),(l)). -/
def fkTraderAnreList : FactKey := .transitionalAct 33102

/-!
## 3. Taxable Operations (`Art. 268`) & Place of Supply for Services (`Arts. 278, 278^1`)

- `Art. 268(1)`: Four cumulative conditions for a taxable supply of goods/services in Romania.
- `Art. 278(1)(b)`: A non-taxable legal person registered for VAT is treated as a taxable person for services.
- `Art. 278(2)`: B2B general rule -> beneficiary's establishment.
- `Art. 278(3)`: B2C general rule -> supplier's establishment.
- `Art. 278(4)`: Exceptions overriding BOTH `(2)` and `(3)`:
  - `lit. a)`: Immovable property -> property location.
  - `lit. b)`: Passenger transport -> where transport takes place (proportional to distance).
  - `lit. c)`: Restaurant & catering -> where physically performed (except onboard EU leg -> `lit. e)` departure).
  - `lit. d)`: Short-term hiring of means of transport (`≤ 30` days; `≤ 90` days for maritime vessels) -> disposal location.
- `Art. 278(5)`: B2C-only exceptions:
  - `lit. e)`: Intangibles/consulting/advertising/IP/data to non-EU B2C -> customer's location outside EU.
  - `lit. f)` vs `lit. i)`: Physical B2C events -> event location; virtual B2C events -> beneficiary location.
  - `lit. g)`: Long-term hiring of means of transport to B2C -> beneficiary location.
  - `lit. h)` + **`Art. 278^1`**: TBE (telecom, broadcasting, electronically supplied services) to EU B2C ->
    beneficiary location (OSS destination principle), EXCEPT if supplier is established in a single EU MS,
    did not opt in (`Art. 278^1(3)`), AND total EU B2C TBE + distance sales `≤ EUR 10,000`
    (`46,337 lei` statutory RO equivalent per `Art. 278^1(5)`) in BOTH the preceding and current calendar years,
    in which case place of supply stays in the supplier's Member State!
- `Art. 278(6)(b)`: B2B admission to physical cultural/artistic/sporting/trade-fair events -> event location.
-/

/-- VAT territorial classification for place-of-supply rules. -/
inductive Territory where
  | romania
  | otherEU (msCode : Nat)
  | nonEU
deriving DecidableEq, Repr

/-- Whether a territory lies inside the European Union (Romania or another EU Member State). -/
def Territory.isEU : Territory → Bool
  | .romania => true
  | .otherEU _ => true
  | .nonEU => false

/-- Art. 268(1) cumulative conditions for a taxable supply of goods or services in Romania. -/
structure TaxableOpFacts where
  forConsideration : Bool
  placeInRomania : Bool
  byTaxablePersonActingAsSuch : Bool
  fromEconomicActivity : Bool
deriving DecidableEq, Repr

/-- Art. 268(1) cumulative taxable-operation predicate. -/
def isTaxableOpInRO (f : TaxableOpFacts) : Bool :=
  f.forConsideration &&
  f.placeInRomania &&
  f.byTaxablePersonActingAsSuch &&
  f.fromEconomicActivity

/-- Art. 268(4)(b) intra-Community acquisition exemption threshold for exempt/non-taxable legal buyers (`EUR 10,000`). -/
def art268IcaThresholdEurCents : Nat := 1000000

/-- Art. 278^1(1)(c) Union-wide TBE/OSS micro-business threshold (`EUR 10,000.00` in euro-cents). -/
def art278_1OssThresholdEurCents : Nat := 1000000

/-- Art. 278^1(5) exact statutory RON equivalent of EUR 10,000 for Romania (`46,337 lei` = `4,633,700 bani`,
    converted at the ECB rate on 5 December 2017). -/
def art278_1RoThresholdBani : Nat := 4633700

/-- Art. 278(1) customer status for service place-of-supply rules. -/
inductive CustomerStatus where
  | taxable                    -- Art. 269 taxable person acting as such
  | nonTaxableVatRegistered    -- Art. 278(1)(b): non-taxable legal person registered for VAT -> treated as taxable!
  | nonTaxable                 -- B2C final consumer / unregistered non-taxable entity
deriving DecidableEq, Repr

/-- Whether customer is treated as a taxable person under Art. 278(1)-(2) (B2B). -/
def CustomerStatus.isB2B : CustomerStatus → Bool
  | .taxable => true
  | .nonTaxableVatRegistered => true
  | .nonTaxable => false

/-- Kind of hired means of transport for Art. 278(4)(d) and (5)(g) short-term duration cap. -/
inductive TransportKind where
  | landOrOther     -- short-term <= 30 continuous days
  | maritimeVessel  -- short-term <= 90 continuous days
deriving DecidableEq, Repr

/-- Art. 278(4)(d) & (5)(g) short-term hiring predicate: `≤ 30` days (or `≤ 90` days for maritime vessels). -/
def isShortTermHire (kind : TransportKind) (continuousDays : Nat) : Bool :=
  match kind with
  | .landOrOther => decide (continuousDays ≤ 30)
  | .maritimeVessel => decide (continuousDays ≤ 90)

/-- Art. 278^1 SME cross-border TBE/distance-sales threshold facts. -/
structure OssThresholdFacts where
  establishedSingleEUState : Bool
  optedIntoDestination : Bool          -- Art. 278^1(3) voluntary opt-in (minimum 2 calendar years)
  priorYearCrossBorderEurCents : Nat   -- preceding calendar year EU B2C TBE + distance sales (excl. VAT)
  currentYearCrossBorderEurCents : Nat -- current calendar year EU B2C TBE + distance sales (excl. VAT, incl. this txn)
deriving DecidableEq, Repr

/-- Art. 278^1(1)-(2) predicate: whether the EUR 10,000 origin-principle exception applies to EU B2C TBE services.
    Requires ALL of: single EU MS establishment, cross-border EU B2C, no opt-in, AND BOTH prior and current
    calendar-year totals `≤ EUR 10,000.00` (`1,000,000` euro-cents). -/
def ossMicroExceptionApplies (supplierLoc beneficiaryLoc : Territory) (oss : OssThresholdFacts) : Bool :=
  supplierLoc.isEU &&
  beneficiaryLoc.isEU &&
  (supplierLoc != beneficiaryLoc) &&
  oss.establishedSingleEUState &&
  !oss.optedIntoDestination &&
  decide (oss.priorYearCrossBorderEurCents ≤ art278_1OssThresholdEurCents) &&
  decide (oss.currentYearCrossBorderEurCents ≤ art278_1OssThresholdEurCents)

/-- Art. 278^1(1),(5) Romanian domestic-currency check (`46,337 lei` = `4,633,700 bani`) for RO-established suppliers. -/
def ossRoMicroExceptionApplies
    (establishedSingleEUState optedIntoDestination : Bool)
    (priorYearRoBani currentYearRoBani : Nat) : Bool :=
  establishedSingleEUState &&
  !optedIntoDestination &&
  decide (priorYearRoBani ≤ art278_1RoThresholdBani) &&
  decide (currentYearRoBani ≤ art278_1RoThresholdBani)

/-- Service category determining place of supply under Art. 278(2)-(6) and Art. 278^1. -/
inductive ServiceKind where
  | general
  | immovableProperty (propertyLoc : Territory)
  | passengerTransport (transportLoc : Territory)
  | restaurantCatering (physicalLoc : Territory)
  | onboardEUCatering (departureLoc : Territory)
  | vehicleHire (kind : TransportKind) (days : Nat) (disposalLoc : Territory)
  | tbeElectronic (oss : OssThresholdFacts)
  | physicalEventAccess (eventLoc : Territory)
  | virtualEvent
  | intangibleConsulting
deriving DecidableEq, Repr

/-- Input facts for determining the place of supply of a service under Art. 278 & Art. 278^1. -/
structure ServiceSupplyFacts where
  supplierLoc : Territory
  beneficiaryLoc : Territory
  customerStatus : CustomerStatus
  serviceKind : ServiceKind
deriving DecidableEq, Repr

/-- Authoritative place of supply of services under Romanian Fiscal Code Art. 278(1)-(6) & Art. 278^1. -/
def servicePlaceOfSupply (f : ServiceSupplyFacts) : Territory :=
  match f.serviceKind with
  -- Art. 278(4) exceptions override BOTH B2B (alin. 2) and B2C (alin. 3)
  | .immovableProperty propLoc => propLoc
  | .passengerTransport routeLoc => routeLoc
  | .restaurantCatering physLoc => physLoc
  | .onboardEUCatering depLoc => depLoc
  | .vehicleHire kind days dispLoc =>
      if isShortTermHire kind days then
        dispLoc -- Art. 278(4)(d): short-term hire (<= 30 / <= 90 days) -> disposal location
      else if f.customerStatus.isB2B then
        f.beneficiaryLoc -- Art. 278(2): long-term B2B -> beneficiary establishment
      else
        f.beneficiaryLoc -- Art. 278(5)(g): long-term B2C -> customer establishment/residence
  | .physicalEventAccess evLoc => evLoc -- Art. 278(6)(b) (B2B) & Art. 278(5)(f) (B2C)
  | .virtualEvent =>
      f.beneficiaryLoc -- Art. 278(2) (B2B) & Art. 278(5)(i) (B2C virtual events -> beneficiary)
  | .tbeElectronic oss =>
      if f.customerStatus.isB2B then
        f.beneficiaryLoc -- Art. 278(2): B2B general rule
      else if ossMicroExceptionApplies f.supplierLoc f.beneficiaryLoc oss then
        f.supplierLoc    -- Art. 278^1(1): <= EUR 10,000 origin principle
      else
        f.beneficiaryLoc -- Art. 278(5)(h): destination / OSS principle
  | .intangibleConsulting =>
      if f.customerStatus.isB2B then
        f.beneficiaryLoc -- Art. 278(2): B2B general rule
      else if f.beneficiaryLoc == .nonEU then
        .nonEU           -- Art. 278(5)(e): specified intangibles/consulting to non-EU B2C -> outside EU
      else
        f.supplierLoc    -- Art. 278(3): EU B2C general rule -> supplier establishment
  | .general =>
      if f.customerStatus.isB2B then
        f.beneficiaryLoc -- Art. 278(2): B2B general rule
      else
        f.supplierLoc    -- Art. 278(3): B2C general rule

/-- Universal Art. 278(2) B2B general rule: for ANY supplier/beneficiary territory and ANY B2B customer
    (including Art. 278(1)(b) VAT-registered non-taxable legal persons), general services are supplied at
    the beneficiary's establishment. -/
theorem art278_b2b_general_is_beneficiary (sLoc bLoc : Territory) (cs : CustomerStatus)
    (hB2B : cs.isB2B = true) :
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := cs, serviceKind := .general } = bLoc := by
  simp [servicePlaceOfSupply, hB2B]

/-- Universal Art. 278(3) B2C general rule: for ANY supplier/beneficiary territory, general services to a
    non-taxable customer are supplied at the supplier's establishment. -/
theorem art278_b2c_general_is_supplier (sLoc bLoc : Territory) :
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := .nonTaxable, serviceKind := .general } = sLoc := by
  rfl

/-- Universal Art. 278(4)(a) immovable-property override: place of supply is ALWAYS the property's territory,
    overriding BOTH B2B and B2C general rules for every supplier and beneficiary location. -/
theorem art278_immovable_overrides_b2b_b2c (sLoc bLoc pLoc : Territory) (cs : CustomerStatus) :
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := cs, serviceKind := .immovableProperty pLoc } = pLoc := by
  rfl

/-- Universal Art. 278(4)(b),(c),(e) overrides: passenger transport, restaurant/catering, and onboard EU catering
    always take their statutory physical/departure territory regardless of customer status. -/
theorem art278_transport_catering_overrides (sLoc bLoc loc : Territory) (cs : CustomerStatus) :
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := cs, serviceKind := .passengerTransport loc } = loc ∧
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := cs, serviceKind := .restaurantCatering loc } = loc ∧
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := cs, serviceKind := .onboardEUCatering loc } = loc := by
  exact ⟨rfl, rfl, rfl⟩

/-- Exact Art. 278(4)(d) vs Art. 278(5)(g) short-term vehicle hire boundaries:
    - Land vehicles: `30` days -> disposal location; `31` days -> beneficiary location.
    - Maritime vessels: `90` days -> disposal location; `91` days -> beneficiary location. -/
theorem art278_vehicle_hire_30_90_boundaries :
    servicePlaceOfSupply { supplierLoc := .romania, beneficiaryLoc := .otherEU 1,
                           customerStatus := .nonTaxable,
                           serviceKind := .vehicleHire .landOrOther 30 .romania } = .romania ∧
    servicePlaceOfSupply { supplierLoc := .romania, beneficiaryLoc := .otherEU 1,
                           customerStatus := .nonTaxable,
                           serviceKind := .vehicleHire .landOrOther 31 .romania } = .otherEU 1 ∧
    servicePlaceOfSupply { supplierLoc := .romania, beneficiaryLoc := .otherEU 1,
                           customerStatus := .nonTaxable,
                           serviceKind := .vehicleHire .maritimeVessel 90 .romania } = .romania ∧
    servicePlaceOfSupply { supplierLoc := .romania, beneficiaryLoc := .otherEU 1,
                           customerStatus := .nonTaxable,
                           serviceKind := .vehicleHire .maritimeVessel 91 .romania } = .otherEU 1 := by
  decide +kernel

/-- Exact Art. 278(5)(h) & Art. 278^1 TBE/OSS EUR 10,000 (`1,000,000` cents) and `46,337 lei` boundaries:
    - Single-MS supplier with `≤ EUR 10,000.00` in BOTH prior and current years -> supplier MS (`romania`).
    - Exceeding EUR 10,000 by `1 cent` in EITHER current OR prior year -> beneficiary MS (`otherEU 2`).
    - Opting into OSS (`optedIntoDestination = true`) or multi-MS establishment -> beneficiary MS.
    - Romanian statutory equivalent (`Art. 278^1(5)`): `46,337.00 lei` stays origin, `46,337.01 lei` switches to OSS! -/
theorem art278_1_tbe_oss_boundaries :
    servicePlaceOfSupply
      { supplierLoc := .romania, beneficiaryLoc := .otherEU 2, customerStatus := .nonTaxable,
        serviceKind := .tbeElectronic ⟨true, false, 1000000, 1000000⟩ } = .romania ∧
    servicePlaceOfSupply
      { supplierLoc := .romania, beneficiaryLoc := .otherEU 2, customerStatus := .nonTaxable,
        serviceKind := .tbeElectronic ⟨true, false, 1000000, 1000001⟩ } = .otherEU 2 ∧
    servicePlaceOfSupply
      { supplierLoc := .romania, beneficiaryLoc := .otherEU 2, customerStatus := .nonTaxable,
        serviceKind := .tbeElectronic ⟨true, false, 1000001, 500000⟩ } = .otherEU 2 ∧
    servicePlaceOfSupply
      { supplierLoc := .romania, beneficiaryLoc := .otherEU 2, customerStatus := .nonTaxable,
        serviceKind := .tbeElectronic ⟨true, true, 100000, 100000⟩ } = .otherEU 2 ∧
    servicePlaceOfSupply
      { supplierLoc := .romania, beneficiaryLoc := .otherEU 2, customerStatus := .nonTaxable,
        serviceKind := .tbeElectronic ⟨false, false, 100000, 100000⟩ } = .otherEU 2 ∧
    ossRoMicroExceptionApplies true false 4633700 4633700 = true ∧
    ossRoMicroExceptionApplies true false 4633700 4633701 = false ∧
    ossRoMicroExceptionApplies true false 4633701 0 = false := by
  decide +kernel

/-!
## 4. Chargeable Event, Cash Accounting (`TVA la încasare`), & Buyer Deduction Deferral
    (`Arts. 280–282`, `Art. 297(2)-(3)`)

Verbatim statutory finding from `fiscal_code_official.json` (`Art. 282(3)`):
The cash-accounting turnover threshold in live 2026 Romanian law is NOT a flat `4,500,000 lei`:
- `[2025-01-01, 2026-03-01)`: **`4,500,000 lei`** (`450,000,000 bani`, prior statutory cap),
- `[2026-03-01, 2027-01-01)` (`Art. 282(3) lit. a)`): **`5,000,000 lei`** (`500,000,000 bani`),
- `[2027-01-01, ∞)` (`Art. 282(3) lit. b)`): **`5,500,000 lei`** (`550,000,000 bani`).
-/

def cashAccountingCapPreMar2026Bani : Nat := 450000000  -- 4,500,000.00 lei (through 2026-02-28)
def cashAccountingCapMar2026Bani    : Nat := 500000000  -- 5,000,000.00 lei (2026-03-01..2026-12-31, Art. 282(3)(a))
def cashAccountingCap2027Bani       : Nat := 550000000  -- 5,500,000.00 lei (from 2027-01-01, Art. 282(3)(b))

def cashAccountingStep1Day : Day := ymd 2026 3 1
def cashAccountingStep2Day : Day := ymd 2027 1 1

/-- Statutory `TVA la încasare` turnover ceiling in bani on civil day `d` (`Art. 282(3)`).
    Returns `none` for pre-2025 historical dates outside the verified corpus window. -/
def cashAccountingCapOn (d : Day) : Option Nat :=
  if d < vatRateMinValidDay then none
  else if d < cashAccountingStep1Day then some cashAccountingCapPreMar2026Bani
  else if d < cashAccountingStep2Day then some cashAccountingCapMar2026Bani
  else some cashAccountingCap2027Bani

/-- Facts for checking `TVA la încasare` eligibility under Art. 282(3), (3^1), and (4). -/
structure CashAccountingEligibilityFacts where
  establishedInRomania : Bool     -- Art. 266(2)(a)
  registeredArt316 : Bool         -- Art. 316 VAT registration
  inSingleVatGroup : Bool         -- Art. 282(4)(a): VAT group members are ineligible
  priorYearTurnoverBani : Nat     -- Art. 282(3^1)(a) & (4)(c)
  currentYearTurnoverBani : Nat   -- Art. 282(3^1)(a) & (4)(d)
deriving DecidableEq, Repr

/-- Evaluate `TVA la încasare` eligibility on civil day `d` under Art. 282(3)-(4).
    Short-circuits to `.value false` on structural disqualifiers (not RO-established, unregistered,
    or member of a single VAT group) even on pre-2025 dates. -/
def evalCashAccountingEligible (d : Day) (f : CashAccountingEligibilityFacts) : Verdict Bool :=
  if !f.establishedInRomania || !f.registeredArt316 || f.inSingleVatGroup then
    .value false
  else match cashAccountingCapOn d with
    | none => .blocked (.missing [.historicalText 282 3])
    | some cap =>
        .value (decide (f.priorYearTurnoverBani ≤ cap) && decide (f.currentYearTurnoverBani ≤ cap))

/-- Transaction-level exclusions from `TVA la încasare` under Art. 282(6). -/
structure CashAccountingOpFacts where
  supplierUsesCashAccounting : Bool
  placeInRomania : Bool
  isReverseCharge : Bool          -- Art. 282(6)(a): Art. 307(2)-(6) or Art. 331 -> excluded
  isExempt : Bool                 -- Art. 282(6)(b): exempt supplies -> excluded
  isSpecialRegime311_313 : Bool   -- Art. 282(6)(c): travel/margin/gold -> excluded
  buyerIsAffiliated : Bool        -- Art. 282(6)(d): affiliated party Art. 7 pct. 26 -> excluded
deriving DecidableEq, Repr

/-- Whether `TVA la încasare` actually governs exigibility of a specific supply (`Art. 282(6)`). -/
def cashAccountingAppliesToOp (f : CashAccountingOpFacts) : Bool :=
  f.supplierUsesCashAccounting &&
  f.placeInRomania &&
  !f.isReverseCharge &&
  !f.isExempt &&
  !f.isSpecialRegime311_313 &&
  !f.buyerIsAffiliated

/-- Art. 282(1)-(2) standard accrual exigibility date: earliest of chargeable event (delivery/completion),
    pre-delivery invoice (`Art. 282(2)(a)`), or pre-delivery advance receipt (`Art. 282(2)(b)`). -/
def accrualExigibilityDay (deliveryDay : Day) (earlyInvoiceDay advanceReceiptDay : Option Day) : Day :=
  let d1 := match earlyInvoiceDay with
    | some inv => if inv < deliveryDay then inv else deliveryDay
    | none => deliveryDay
  match advanceReceiptDay with
  | some adv => if adv < d1 then adv else d1
  | none => d1

/-- Art. 282(8) exact `Rat` VAT exigible on a gross partial or full payment (`suta mărită`):
    "fiecare încasare totală sau parțială se consideră că include și taxa aferentă."
    Formula: `grossPayment * r / (1 + r)`. -/
def cashAccountingPartialVat (grossPaymentBani : Bani) (r : Rate) : Rat :=
  (grossPaymentBani : Rat) * r.toRat / (1 + r.toRat)

/-- Art. 297(2)-(3) acquisition kind for buyer cash-accounting deduction deferral carve-outs. -/
inductive AcquisitionKind where
  | standardDomestic
  | intraCommunityAcquisition   -- Art. 297(3) carve-out: no deferral for buyer's own cash accounting
  | importOfGoods               -- Art. 297(3) carve-out
  | reverseChargeArt307Or331    -- Art. 297(3) carve-out
deriving DecidableEq, Repr

/-- Art. 297(2)-(3) buyer input-VAT deduction deferral predicate:
    - `Art. 297(2)`: buying from a cash-accounting supplier defers deduction until payment
      (when the operation itself is subject to cash accounting per Art. 282(6)).
    - `Art. 297(3)`: a buyer who applies cash accounting has deduction deferred until payment
      EVEN on purchases from normal-accrual suppliers, EXCEPT for AIC, imports, and reverse-charge
      acquisitions (`Art. 307(2)-(6)` or `Art. 331`)! -/
def buyerDeductionDeferredUntilPayment
    (supplierCashAccountingApplies : Bool)
    (buyerUsesCashAccounting : Bool)
    (acqKind : AcquisitionKind) : Bool :=
  match acqKind with
  | .intraCommunityAcquisition | .importOfGoods | .reverseChargeArt307Or331 => false
  | .standardDomestic => supplierCashAccountingApplies || buyerUsesCashAccounting

/-- Exact Art. 282(3) 3-tier temporal threshold boundaries (`4.5M` -> `5.0M` on 2026-03-01 -> `5.5M` on 2027-01-01)
    and 1-ban over rejection. -/
theorem art282_3_cash_accounting_cap_boundaries :
    cashAccountingCapOn (ymd 2026 2 28) = some 450000000 ∧
    cashAccountingCapOn (ymd 2026 3 1)  = some 500000000 ∧
    cashAccountingCapOn (ymd 2026 12 31) = some 500000000 ∧
    cashAccountingCapOn (ymd 2027 1 1)  = some 550000000 ∧
    evalCashAccountingEligible (ymd 2026 2 28) ⟨true, true, false, 450000000, 450000000⟩ = .value true ∧
    evalCashAccountingEligible (ymd 2026 2 28) ⟨true, true, false, 450000001, 0⟩ = .value false ∧
    evalCashAccountingEligible (ymd 2026 3 1)  ⟨true, true, false, 500000000, 500000000⟩ = .value true ∧
    evalCashAccountingEligible (ymd 2026 3 1)  ⟨true, true, false, 500000001, 0⟩ = .value false ∧
    evalCashAccountingEligible (ymd 2027 1 1)  ⟨true, true, false, 550000000, 550000000⟩ = .value true ∧
    evalCashAccountingEligible (ymd 2027 1 1)  ⟨true, true, false, 550000001, 0⟩ = .value false := by
  decide +kernel

/-- Universal Art. 282(4)(a) VAT group disqualifier: a single-VAT-group member is NEVER eligible for
    cash accounting on ANY day. -/
theorem art282_4_vat_group_ineligible (d : Day) (est reg : Bool) (p c : Nat) :
    evalCashAccountingEligible d ⟨est, reg, true, p, c⟩ = .value false := by
  simp [evalCashAccountingEligible]

/-- Universal Art. 282(6)(d) affiliated-party exclusion: supplies to affiliated parties NEVER use cash accounting. -/
theorem art282_6_affiliated_excluded (s p rc ex sr : Bool) :
    cashAccountingAppliesToOp ⟨s, p, rc, ex, sr, true⟩ = false := by
  simp [cashAccountingAppliesToOp]

/-- Universal Art. 282(8) partial-payment additivity: splitting a gross invoice into two partial payments `p1 + p2`
    yields the EXACT same total exigible VAT as a single payment `p1 + p2` in exact `Rat` (zero penny drift!). -/
theorem art282_8_partial_payments_additive (p1 p2 : Bani) (r : Rate) :
    cashAccountingPartialVat p1 r + cashAccountingPartialVat p2 r =
      cashAccountingPartialVat (p1 + p2) r := by
  unfold cashAccountingPartialVat
  have hCast : ((p1 + p2 : Int) : Rat) = (p1 : Rat) + (p2 : Rat) := by grind
  rw [hCast]
  grind

/-- Exact Art. 282(8) gross-to-VAT conservation witness at 21%: on a `10,000 lei` (`1,000,000` bani) net base,
    gross invoice is `12,100 lei` (`1,210,000` bani); collecting `6,050 lei` + `6,050 lei` yields
    `1,050 lei + 1,050 lei = 2,100 lei` (`210,000` bani) identically! -/
theorem art282_8_gross_conservation_21pct :
    let r := pctRate 21
    cashAccountingPartialVat 605000 r = 105000 ∧
    cashAccountingPartialVat 605000 r + cashAccountingPartialVat 605000 r = r.exactBani 1000000 := by
  decide +kernel

/-- Universal Art. 297(2)-(3) buyer deduction deferral & carve-out theorems:
    - Domestic purchase from cash-accounting supplier or by cash-accounting buyer -> deferred (`true`).
    - Reverse-charge, AIC, or import -> NEVER deferred (`false`) even when buyer uses cash accounting! -/
theorem art297_buyer_deferral_and_carveouts (supCash buyCash : Bool) :
    buyerDeductionDeferredUntilPayment true buyCash .standardDomestic = true ∧
    buyerDeductionDeferredUntilPayment supCash true .standardDomestic = true ∧
    buyerDeductionDeferredUntilPayment false false .standardDomestic = false ∧
    buyerDeductionDeferredUntilPayment supCash buyCash .intraCommunityAcquisition = false ∧
    buyerDeductionDeferredUntilPayment supCash buyCash .importOfGoods = false ∧
    buyerDeductionDeferredUntilPayment supCash buyCash .reverseChargeArt307Or331 = false := by
  cases supCash <;> cases buyCash <;> decide +kernel

/-!
## 5. Taxable Base, Adjustments, Rates & Zero-Rated Operations (`Arts. 286, 287, 291, 294`)

Reuses `RoFiscal.L3.VATDirectiveBridge` (`vatTransitionDay`, `vatRateOn`, `vatRateOnVerdict`,
`evalResidentialHousingRate`, `legea161ArtIIRefundEligibleVerdict`, `regularizationDelta`,
`deliverySettlementVat`) directly for 2025/2026 VAT rate schedules (`19/9/5%` -> `21/11%` + `Legea 141/2025`
& `Legea 161/2026` transitional `9%` housing).
-/

/-- Art. 286(1),(3),(4) taxable base components in bani. -/
structure TaxableBaseFacts where
  considerationBani : Bani        -- Art. 286(1)(a) contrapartida
  priceLinkedSubsidiesBani : Bani -- Art. 286(1)(a) subventii direct legate de pret
  otherTaxesExciseBani : Bani     -- Art. 286(3)(a) impozite/taxe (altele decat TVA)
  ancillaryChargesBani : Bani     -- Art. 286(3)(b) ambalare, transport, asigurare, comisioane
  contemporaneousDiscountBani : Bani -- Art. 286(4)(a) rabaturi/remize la data exigibilitatii (excluded)
  isAffiliatedParty : Bool        -- Art. 286(1)(e) affiliated market-value override trigger
  marketValueOverride : Option Bani  -- Some mv when Art. 286(1)(e) pct. 1-3 conditions hold
deriving DecidableEq, Repr

/-- Compute taxable base in bani under Art. 286(1),(3),(4).
    Note: penalties/late interest (`Art. 286(4)(b)-(c)`), uninvoiced returnable packaging (`lit. d)`),
    and pass-through disbursements (`lit. e)`) are excluded by definition and not added here. -/
def computeTaxableBaseBani (f : TaxableBaseFacts) : Bani :=
  match f.isAffiliatedParty, f.marketValueOverride with
  | true, some mv => mv
  | _, _ =>
      f.considerationBani + f.priceLinkedSubsidiesBani + f.otherTaxesExciseBani +
      f.ancillaryChargesBani - f.contemporaneousDiscountBani

/-- Art. 287(f) individual bad-debt adjustment eligibility:
    - Non-affiliated individual beneficiary (`Art. 7 pct. 26` excluded),
    - Overdue `≥ 12` months from due date (or invoice date),
    - Within 5-year prescription window from Jan 1 of following year,
    - Commercial recovery proof if receivable `≤ 1,000 lei` (`100,000 bani`), OR judicial proceedings
      (not abandoned before final ruling) if receivable `> 1,000 lei`! -/
def art287BadDebtIndividualThresholdBani : Nat := 100000  -- 1,000.00 lei

def art287IndividualBadDebtEligible
    (isAffiliated : Bool)
    (monthsOverdue : Nat)
    (withinFiveYearWindow : Bool)
    (receivableBani : Nat)
    (hasCommercialRecoveryProof : Bool)
    (hasActiveJudicialProceedings : Bool) : Bool :=
  !isAffiliated &&
  decide (12 ≤ monthsOverdue) &&
  withinFiveYearWindow &&
  (if receivableBani ≤ art287BadDebtIndividualThresholdBani then
     hasCommercialRecoveryProof || hasActiveJudicialProceedings
   else
     hasActiveJudicialProceedings)

/-- Exact `Rat` output VAT in bani for a taxable Romanian supply on chargeable-event day `d`
    (delegating directly to `VATDirectiveBridge.vatRateOnVerdict` for 2025/2026 schedules). -/
def evalSupplyVat (chargeableEventDay : Day) (cat : VatSupplyCategory) (baseBani : Bani) : Verdict Rat :=
  match vatRateOnVerdict cat chargeableEventDay with
  | .value r => .value (r.exactBani baseBani)
  | .blocked b => .blocked b
  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Exact `Rat` output VAT in bani for private residential housing using `VATDirectiveBridge.evalResidentialHousingRate`
    (covering pre-Aug 2025 `9%/19%`, `Legea 141/2025 Art. III`, `Legea 161/2026` extension through `2026-09-30`,
    and `21%` standard rate from `2026-10-01`). -/
def evalHousingSupplyVat
    (deliveryDay : Day)
    (meetsPreAug2025Criteria hasPreAug2025AdvanceContract : Bool)
    (baseBani : Bani) : Verdict Rat :=
  match evalResidentialHousingRate deliveryDay meetsPreAug2025Criteria hasPreAug2025AdvanceContract with
  | .value pct => .value ((pctRate pct).exactBani baseBani)
  | .blocked b => .blocked b
  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Art. 294(1)(a)-(b) export zero-rating facts. -/
structure ExportFacts where
  destination : Territory
  isPrivatePleasureTransportEquipmentByBuyer : Bool -- Art. 294(1)(b) exclusion
  hasExportTransportProof : Option Bool             -- OMFP per Art. 294(3): `none` MUST block `.missing`!
deriving DecidableEq, Repr

/-- Evaluate Art. 294(1)(a)-(b) export zero-rating (exempt with deduction right).
    Short-circuits to `.value false` if destination is EU or excluded pleasure-transport equipment;
    blocks `.missing [fkExportTransportProof]` when export transport proof is unknown (`none`). -/
def evalExportZeroRate (f : ExportFacts) : Verdict Bool :=
  if f.destination != .nonEU || f.isPrivatePleasureTransportEquipmentByBuyer then
    .value false
  else match f.hasExportTransportProof with
    | some true => .value true
    | some false => .value false
    | none => .blocked (.missing [fkExportTransportProof])

/-- Art. 294(1)(b)(i)-(iii) non-EU traveler personal-luggage VAT refund eligibility:
    non-EU resident, exported before end of 3rd month following delivery (`monthsElapsed ≤ 3`),
    and gross value incl. VAT strictly `> EUR 175` (`17,500` euro-cents). -/
def travelerLuggageExportThresholdEurCents : Nat := 17500

def travelerLuggageZeroRateEligible
    (travelerIsNonEU : Bool)
    (exportedWithinThreeMonths : Bool)
    (grossValueEurCents : Nat)
    (hasValidatedInvoiceProof : Bool) : Bool :=
  travelerIsNonEU &&
  exportedWithinThreeMonths &&
  decide (travelerLuggageExportThresholdEurCents < grossValueEurCents) &&
  hasValidatedInvoiceProof

/-- Art. 294(2)(a) & (2^1) intra-Community supply of goods (`LIC`) zero-rating facts. -/
structure LicFacts where
  destination : Territory
  isNewMeansOfTransport : Bool            -- Art. 294(2)(b): exempt even without buyer VIES ID
  supplierIsArt310Sme : Bool              -- Art. 294(2)(a)(1): excluded (except new vehicles)
  isMarginSchemeArt312 : Bool             -- Art. 294(2)(a)(2): excluded
  hasTransportProof : Option Bool         -- Goods dispatched/transported outside RO to another EU MS
  hasValidBuyerViesId : Option Bool       -- Valid EU VAT ID from another MS communicated to supplier
  d390RecapitulativeCompliant : Option Bool -- Art. 294(2^1) & Art. 325 D390 filing (or justified)
deriving DecidableEq, Repr

/-- Evaluate Art. 294(2)(a)-(b) & (2^1) intra-Community supply zero-rating.
    - Short-circuits to `.value false` if destination is NOT another EU Member State, or under Art. 312 margin scheme,
      or (for non-new-transport goods) supplier is an Art. 310 SME, or ANY confirmed proof is `some false`.
    - For standard LIC (`!isNewMeansOfTransport`), collects ALL missing (`none`) required proofs
      (`fkLicTransportProof`, `fkLicViesVatId`, `fkLicD390Proof`) into `.blocked (.missing keys)`!
    - For new means of transport (`Art. 294(2)(b)`), buyer VIES ID is NOT required, only transport proof. -/
def evalLicZeroRate (f : LicFacts) : Verdict Bool :=
  let destOtherEU := match f.destination with | .otherEU _ => true | _ => false
  if !destOtherEU || f.isMarginSchemeArt312 then
    .value false
  else if f.isNewMeansOfTransport then
    match f.hasTransportProof with
    | some true => .value true
    | some false => .value false
    | none => .blocked (.missing [fkLicTransportProof])
  else if f.supplierIsArt310Sme then
    .value false
  else
    -- If any required proof is explicitly confirmed false, short-circuit to `.value false`!
    if f.hasTransportProof == some false ||
       f.hasValidBuyerViesId == some false ||
       f.d390RecapitulativeCompliant == some false then
      .value false
    else
      let missingKeys : List FactKey :=
        (if f.hasTransportProof.isNone then [fkLicTransportProof] else []) ++
        (if f.hasValidBuyerViesId.isNone then [fkLicViesVatId] else []) ++
        (if f.d390RecapitulativeCompliant.isNone then [fkLicD390Proof] else [])
      if missingKeys.isEmpty then .value true
      else .blocked (.missing missingKeys)

/-- Art. 291 & 2025-08-01 rate transition verification across all 4 categories and pre-2025 blocking. -/
theorem art291_supply_vat_2025_2026_verified :
    evalSupplyVat (ymd 2025 7 31) .standard 100000 = .value 19000 ∧
    evalSupplyVat (ymd 2025 7 31) .reduced9to11 100000 = .value 9000 ∧
    evalSupplyVat (ymd 2025 7 31) .former5to11 100000 = .value 5000 ∧
    evalSupplyVat (ymd 2025 8 1)  .standard 100000 = .value 21000 ∧
    evalSupplyVat (ymd 2025 8 1)  .reduced9to11 100000 = .value 11000 ∧
    evalSupplyVat (ymd 2025 8 1)  .former5to11 100000 = .value 11000 ∧
    evalSupplyVat (ymd 2025 8 1)  .reclassified9to21 100000 = .value 21000 ∧
    evalSupplyVat (ymd 2024 12 31) .standard 100000 = .blocked (.missing [.historicalText 291 1]) ∧
    evalHousingSupplyVat (ymd 2026 9 30) true true 50000000 = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalHousingSupplyVat (ymd 2026 10 1) true true 50000000 = .value 10500000 := by
  decide +kernel

/-- Universal Art. 294(1) export blocking theorem: non-EU export with unknown transport proof (`none`)
    ALWAYS blocks with `.blocked (.missing [fkExportTransportProof])`. -/
theorem art294_export_blocks_unknown_transport :
    evalExportZeroRate ⟨.nonEU, false, none⟩ = .blocked (.missing [fkExportTransportProof]) ∧
    evalExportZeroRate ⟨.nonEU, false, some true⟩ = .value true ∧
    evalExportZeroRate ⟨.nonEU, false, some false⟩ = .value false ∧
    evalExportZeroRate ⟨.otherEU 1, false, none⟩ = .value false := by
  decide +kernel

/-- Art. 294(2)(a) & (2^1) intra-Community supply zero-rating & missing-evidence blocking theorems:
    - Unknown transport proof blocks `[fkLicTransportProof]`.
    - Unknown VIES VAT ID blocks `[fkLicViesVatId]`.
    - Both unknown blocks `[fkLicTransportProof, fkLicViesVatId]`.
    - Confirmed missing VIES (`some false`) short-circuits to `.value false` even if transport proof is `none`.
    - New means of transport (`Art. 294(2)(b)`) qualifies with transport proof even with `hasValidBuyerViesId = none`! -/
theorem art294_lic_vies_and_transport_blocking :
    evalLicZeroRate ⟨.otherEU 3, false, false, false, some true, some true, some true⟩ = .value true ∧
    evalLicZeroRate ⟨.otherEU 3, false, false, false, none, some true, some true⟩ =
      .blocked (.missing [fkLicTransportProof]) ∧
    evalLicZeroRate ⟨.otherEU 3, false, false, false, some true, none, some true⟩ =
      .blocked (.missing [fkLicViesVatId]) ∧
    evalLicZeroRate ⟨.otherEU 3, false, false, false, none, none, some true⟩ =
      .blocked (.missing [fkLicTransportProof, fkLicViesVatId]) ∧
    evalLicZeroRate ⟨.otherEU 3, false, false, false, none, some false, none⟩ = .value false ∧
    evalLicZeroRate ⟨.otherEU 3, true, true, false, some true, none, none⟩ = .value true := by
  decide +kernel

/-- Exact Art. 287(f) 1,000 lei judicial-proceedings threshold boundary:
    `1,000.00 lei` (`100,000` bani) suffices with commercial recovery proof;
    `1,000.01 lei` (`100,001` bani) REQUIRES active judicial proceedings! -/
theorem art287_f_bad_debt_1000_lei_boundary :
    art287IndividualBadDebtEligible false 12 true 100000 true false = true ∧
    art287IndividualBadDebtEligible false 12 true 100001 true false = false ∧
    art287IndividualBadDebtEligible false 12 true 100001 false true = true ∧
    art287IndividualBadDebtEligible true 24 true 50000 true true = false := by
  decide +kernel

/-!
## 6. Input VAT Deduction, 50% Vehicle Cap & Mixed-Taxpayer Pro-Rata (`Arts. 297, 298, 300`)

- `Art. 297(4)`: Full deduction for taxable ops, foreign-place ops that would be deductible in RO,
  and Art. 292^1/294/295/296 exempt-with-deduction ops; zero for Art. 292 exempt-without-deduction
  and Art. 297(7) pass-through disbursements or non-resale alcohol/tobacco.
- `Art. 298(1)-(4)`: **50% vehicle deduction limitation** for motorized road vehicles with
  `maxAuthorizedMassKg ≤ 3,500` AND `seatCount ≤ 9` (including driver) when not used exclusively
  for economic activity and not in an Art. 298(3) exempt category.
- `Art. 300(6),(8)`: **Mixed-taxpayer pro-rata** = `deductibleTurnover / (deductibleTurnover + exemptNoDeductTurnover)`,
  **rounded UP (`ceiling`) to the next whole percentage point** per verbatim `Art. 300(8)`:
  *"Pro rata definitivă se determină procentual și se rotunjește până la cifra unităților imediat următoare."*
-/

/-- Art. 297 & Art. 300(3)-(5) input purchase allocation category. -/
inductive InputAllocation where
  | taxableOrZeroRated         -- Art. 297(4) & Art. 300(3): 100% deductible
  | exemptNoDeductArt292       -- Art. 292 & Art. 300(4): 0% deductible
  | mixedUseProRata            -- Art. 300(5): deductible via pro-rata
  | nonDeductAlcoholTobacco    -- Art. 297(7)(b): 0% deductible (not for resale/services/protocol)
  | passThroughDisbursement    -- Art. 297(7)(a): 0% deductible
deriving DecidableEq, Repr

/-- Art. 298(3) statutory exceptions to the 50% vehicle deduction limitation (100% general rules apply). -/
inductive VehicleException where
  | none
  | emergencySecurityCourier   -- Art. 298(3)(a)
  | salesPurchasingAgent       -- Art. 298(3)(b)
  | paidPassengerTaxi          -- Art. 298(3)(c)
  | paidServiceDrivingSchool   -- Art. 298(3)(d)
  | rentalOrLeasing            -- Art. 298(3)(e)
  | goodsForResale             -- Art. 298(3)(f)
deriving DecidableEq, Repr

/-- Art. 298(1)-(4) motorized road vehicle deduction facts. -/
structure VehicleVatFacts where
  vehicleId : Nat
  inputVatBani : Bani
  maxAuthorizedMassKg : Nat          -- Art. 298(2): > 3,500 kg -> exempt from 50% cap
  seatCountInclDriver : Nat          -- Art. 298(2): > 9 seats -> exempt from 50% cap
  exception : VehicleException       -- Art. 298(3)(a)-(f) -> exempt from 50% cap
  exclusiveBusinessUse : Option Bool -- Art. 298(1),(4): `none` emits `Verdict.ask (.exclusiveBusinessUse vehicleId)`
deriving DecidableEq, Repr

/-- Whether a motorized road vehicle falls structurally outside the Art. 298(1) 50% cap
    via Art. 298(2) (> 3,500 kg or > 9 seats) or Art. 298(3) statutory activity exceptions. -/
def vehicleExemptFrom50PctCap (f : VehicleVatFacts) : Bool :=
  decide (3500 < f.maxAuthorizedMassKg) ||
  decide (9 < f.seatCountInclDriver) ||
  (f.exception != .none)

/-- Compute deductible input VAT (exact `Rat` in bani) on a motorized road vehicle or related expense
    under Art. 298(1)-(4) (assuming underlying activity gives right of deduction under Art. 297(4)).
    - If `> 3,500 kg`, `> 9` seats, or Art. 298(3) exception -> `.value inputVat` (`100%`).
    - If `exclusiveBusinessUse = some true` -> `.value inputVat` (`100%`).
    - If `exclusiveBusinessUse = some false` -> `.value (inputVat / 2)` (`50%`).
    - If `exclusiveBusinessUse = none` -> collapsed `Verdict.ask (.exclusiveBusinessUse vehicleId)`. -/
def evalVehicleInputVat (f : VehicleVatFacts) : Verdict Rat :=
  let full : Rat := (f.inputVatBani : Rat)
  let half : Rat := (f.inputVatBani : Rat) / 2
  if vehicleExemptFrom50PctCap f then
    .value full
  else match f.exclusiveBusinessUse with
    | some true => .value full
    | some false => .value half
    | none => Verdict.collapse (.ask (.exclusiveBusinessUse f.vehicleId) (.value full) (.value half))

/-- Art. 300(6),(8) exact ceiling pro-rata percentage (`0..100`) rounded UP to the next whole percentage point:
    `ceil(100 * deductibleTurnover / (deductibleTurnover + exemptNoDeductTurnover))`.
    Returns `none` when denominator is zero (`Art. 300(10)(d)` estimated pro-rata required). -/
def proRataCeilPct (deductibleTurnoverBani exemptNoDeductBani : Nat) : Option Nat :=
  let den := deductibleTurnoverBani + exemptNoDeductBani
  if den = 0 then none
  else some ((100 * deductibleTurnoverBani + den - 1) / den)

/-- Verdict wrapper for Art. 300(6),(8) pro-rata percentage: blocks `.missing [fkProRataZeroTurnover]`
    when annual denominator turnover is zero. -/
def evalProRataPct (deductibleTurnoverBani exemptNoDeductBani : Nat) : Verdict Nat :=
  match proRataCeilPct deductibleTurnoverBani exemptNoDeductBani with
  | some p => .value p
  | none => .blocked (.missing [fkProRataZeroTurnover])

/-- Apply a whole-percentage pro-rata (`0..100`) to mixed-use input VAT in exact `Rat` bani (`Art. 300(11)-(12)`). -/
def applyProRataVat (inputVatBani : Bani) (proRataPct : Nat) : Rat :=
  (inputVatBani : Rat) * (proRataPct : Rat) / 100

/-- Art. 300(14) year-end regularization adjustment: `definitiveDeductible - provisionalDeducted`.
    Positive = additional deduction; negative = clawback payable. -/
def proRataYearEndRegularization (totalMixedInputVatBani : Bani) (provisionalPct definitivePct : Nat) : Rat :=
  applyProRataVat totalMixedInputVatBani definitivePct - applyProRataVat totalMixedInputVatBani provisionalPct

/-- Compute deductible input VAT under Art. 297(4),(7) and Art. 300(3)-(5) for a general (non-vehicle) purchase. -/
def evalGeneralInputVat (alloc : InputAllocation) (inputVatBani : Bani)
    (deductibleTurnoverBani exemptNoDeductBani : Nat) : Verdict Rat :=
  match alloc with
  | .taxableOrZeroRated => .value (inputVatBani : Rat)
  | .exemptNoDeductArt292 | .nonDeductAlcoholTobacco | .passThroughDisbursement => .value 0
  | .mixedUseProRata =>
      match evalProRataPct deductibleTurnoverBani exemptNoDeductBani with
      | .value pct => .value (applyProRataVat inputVatBani pct)
      | .blocked b => .blocked b
      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Universal Art. 298(2) heavy-vehicle exemption: ANY vehicle `> 3,500 kg` gets 100% input VAT deduction
    regardless of seat count, exception, or `exclusiveBusinessUse` status. -/
theorem art298_heavy_vehicle_100pct (vid : Nat) (vat : Bani) (kg seats : Nat)
    (exc : VehicleException) (exUse : Option Bool) (hKg : 3500 < kg) :
    evalVehicleInputVat ⟨vid, vat, kg, seats, exc, exUse⟩ = .value (vat : Rat) := by
  unfold evalVehicleInputVat vehicleExemptFrom50PctCap
  simp [hKg]

/-- Universal Art. 298(2) > 9-seat vehicle exemption: ANY vehicle with `> 9` seats (incl. driver)
    gets 100% input VAT deduction regardless of weight or `exclusiveBusinessUse`. -/
theorem art298_bus_over_9_seats_100pct (vid : Nat) (vat : Bani) (kg seats : Nat)
    (exc : VehicleException) (exUse : Option Bool) (hSeats : 9 < seats) :
    evalVehicleInputVat ⟨vid, vat, kg, seats, exc, exUse⟩ = .value (vat : Rat) := by
  unfold evalVehicleInputVat vehicleExemptFrom50PctCap
  simp [hSeats]

/-- Universal Art. 298(3) statutory exception theorem: taxi, driving school, resale, leasing, courier,
    and sales-agent vehicles ALWAYS receive 100% deduction. -/
theorem art298_statutory_exception_100pct (vid : Nat) (vat : Bani) (kg seats : Nat)
    (exc : VehicleException) (exUse : Option Bool) (hExc : exc ≠ .none) :
    evalVehicleInputVat ⟨vid, vat, kg, seats, exc, exUse⟩ = .value (vat : Rat) := by
  unfold evalVehicleInputVat vehicleExemptFrom50PctCap
  have hBne : (exc != .none) = true := by cases exc <;> simp_all
  simp [hBne]

/-- Exact Art. 298(1)-(2) vehicle cap boundaries & Verdict decision-tree behavior:
    - `3,500 kg, 9 seats`, non-exclusive -> exact `50%` (`1050.5` bani on `2101` bani, no truncation!).
    - `3,501 kg, 5 seats` or `2,500 kg, 10 seats` -> `100%`.
    - Unknown `exclusiveBusinessUse = none` with `vat > 0` emits `Verdict.ask (.exclusiveBusinessUse 42)`.
    - Unknown `exclusiveBusinessUse = none` with `vat = 0` collapses cleanly to `.value 0`! -/
theorem art298_vehicle_50pct_boundaries_and_verdict :
    evalVehicleInputVat ⟨1, 2101, 3500, 9, .none, some false⟩ = .value ((2101 : Rat) / 2) ∧
    evalVehicleInputVat ⟨1, 2101, 3500, 9, .none, some true⟩  = .value 2101 ∧
    evalVehicleInputVat ⟨1, 2101, 3501, 5, .none, some false⟩ = .value 2101 ∧
    evalVehicleInputVat ⟨1, 2101, 2500, 10, .none, some false⟩ = .value 2101 ∧
    evalVehicleInputVat ⟨42, 10000, 1800, 5, .none, none⟩ =
      .ask (.exclusiveBusinessUse 42) (.value 10000) (.value 5000) ∧
    evalVehicleInputVat ⟨42, 0, 1800, 5, .none, none⟩ = .value 0 := by
  decide +kernel

/-- **Universal Art. 300(8) Pro-Rata Ceiling Specification Theorem**:
    For ANY non-zero total turnover `den = num + ex > 0`, the computed whole percentage `p`:
    1. Satisfies `0 ≤ p ≤ 100`,
    2. Never understates the true ratio: `100 * num ≤ p * den`, AND
    3. Is the LEAST such integer (exact ceiling): if `p > 0` then `(p - 1) * den < 100 * num`! -/
theorem art300_8_proRata_exact_ceiling_spec (num ex : Nat) (hPos : 0 < num + ex) :
    let den := num + ex
    let p := (100 * num + den - 1) / den
    p ≤ 100 ∧ 100 * num ≤ p * den ∧ (0 < p → (p - 1) * den < 100 * num) := by
  intro den p
  have hDenPos : 0 < den := hPos
  have hNumLeDen : num ≤ den := Nat.le_add_right num ex
  have hModLt : (100 * num + den - 1) % den < den := Nat.mod_lt _ hDenPos
  have hDivMod : den * p + (100 * num + den - 1) % den = 100 * num + den - 1 :=
    Nat.div_add_mod (100 * num + den - 1) den
  have hComm : p * den = den * p := Nat.mul_comm p den
  refine ⟨?_, ?_, ?_⟩
  · -- p ≤ 100
    have hLe : 100 * num + den - 1 < 101 * den := by
      have h100 : 100 * num ≤ 100 * den := Nat.mul_le_mul_left 100 hNumLeDen
      omega
    have hMul : den * p < den * 101 := by
      have : 101 * den = den * 101 := Nat.mul_comm 101 den
      omega
    have hLt101 : p < 101 := Nat.lt_of_mul_lt_mul_left hMul
    omega
  · -- 100 * num ≤ p * den
    omega
  · -- 0 < p → (p - 1) * den < 100 * num
    intro hp
    have hSub : (p - 1) * den + den = p * den := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp
      calc (p - 1) * den + den = (p - 1) * den + 1 * den := by rw [Nat.one_mul]
        _ = (p - 1 + 1) * den := by rw [← Nat.add_mul]
        _ = p * den := by rw [this]
    omega

/-- Concrete Art. 300(8) pro-rata ceiling witnesses (exact integers stay exact; any positive fraction rounds UP!)
    plus zero-turnover blocking. -/
theorem art300_8_proRata_ceiling_witnesses :
    proRataCeilPct 0 10000 = some 0 ∧
    proRataCeilPct 1 9999 = some 1 ∧
    proRataCeilPct 5000 5000 = some 50 ∧
    proRataCeilPct 5001 4999 = some 51 ∧
    proRataCeilPct 9901 99 = some 100 ∧
    proRataCeilPct 10000 0 = some 100 ∧
    evalProRataPct 0 0 = .blocked (.missing [fkProRataZeroTurnover]) := by
  decide +kernel

/-!
## 7. Capital Goods Adjustment (`Art. 305` & `Art. 300(15)`)

- `Art. 305(1)(a)` & `(2)`:
  - `5-year` adjustment period for movable/other capital goods (`1/5` per year).
  - `20-year` adjustment period for immovable property (construction, acquisition, or transformation/modernization
    whose value is `≥ 20%` of post-transformation value of the immovable property/part: `1/20` per year).
- `Art. 305(3)`: Adjustment period begins **1 January** of the year of acquisition/reception/first use.
- `Art. 305(4)-(5)`:
  - One-time lump-sum adjustment (e.g., SME switch, exempt/taxed sale, non-exempt cessation): covers all remaining
    years of the adjustment period **including the year in which the event occurs**.
  - Positive deduction recovery on a taxable sale is **capped at output VAT collected on that sale**
    (`Art. 305(4)(c)` second sentence).
  - Annual adjustment (`Art. 305(5)(a),(b),(c)` & `Art. 300(15)`): `1/5` or `1/20` per year.
-/

/-- Art. 305(1)-(2) capital good classification. -/
inductive CapitalGoodKind where
  | movable5Yr
  | immovable20Yr
  | immovableModernization (modernizationValueBani postModernizationTotalBani : Nat)
deriving DecidableEq, Repr

/-- Exact integer check for Art. 305(1)(a) & (2)(b) `≥ 20%` immovable modernization threshold:
    `modernizationValue * 5 ≥ postModernizationTotal` (zero division truncation!). -/
def isCapitalGoodModernization (modValueBani postModTotalBani : Nat) : Bool :=
  decide (0 < postModTotalBani) && decide (postModTotalBani ≤ modValueBani * 5)

/-- Statutory adjustment period in years under Art. 305(2): `5` (movable), `20` (immovable / `≥ 20%` modernization),
    or `0` (immovable work `< 20%` — repair/minor improvement, not a capital good). -/
def capitalGoodPeriodYears : CapitalGoodKind → Nat
  | .movable5Yr => 5
  | .immovable20Yr => 20
  | .immovableModernization modVal postTotal =>
      if isCapitalGoodModernization modVal postTotal then 20 else 0

/-- Remaining adjustment years (including the event year!) under Art. 305(3) & (5):
    period starts Jan 1 of `startYear`; an event in `eventYear` with `startYear ≤ eventYear < startYear + N`
    has `N - (eventYear - startYear)` remaining years; outside `[startYear, startYear + N)` returns `0`. -/
def remainingAdjustmentYears (startYear eventYear periodYears : Nat) : Nat :=
  if eventYear < startYear then 0
  else
    let elapsed := eventYear - startYear
    if periodYears ≤ elapsed then 0
    else periodYears - elapsed

/-- Direction of a one-time capital-goods adjustment under Art. 305(4)-(5). -/
inductive CapitalAdjDirection where
  | negativeClawback   -- Art. 305(5)(a),(d): pay back deducted VAT (negative signed adjustment)
  | positiveRecovery   -- Art. 305(5)(c): recover non-deducted VAT (positive signed adjustment)
deriving DecidableEq, Repr

/-- Exact `Rat` signed one-time capital-goods adjustment in bani under Art. 305(4)-(5).
    - Negative (`< 0`): reduces deductible VAT (increases VAT payable).
    - Positive (`> 0`): increases deductible VAT; if `saleCollectedVatCap = some cap`, capped at `cap`
      per verbatim Art. 305(4)(c) second sentence! -/
def capitalGoodLumpSumAdjustment
    (kind : CapitalGoodKind)
    (startYear eventYear : Nat)
    (initialVatBani : Bani)
    (direction : CapitalAdjDirection)
    (saleCollectedVatCap : Option Rat := none) : Rat :=
  let n := capitalGoodPeriodYears kind
  let rem := remainingAdjustmentYears startYear eventYear n
  if n = 0 || rem = 0 then 0
  else
    let raw : Rat := (initialVatBani : Rat) * (rem : Rat) / (n : Rat)
    match direction with
    | .negativeClawback => -raw
    | .positiveRecovery =>
        match saleCollectedVatCap with
        | none => raw
        | some cap => ratMin raw cap

/-- Art. 305(5)(a)/(c) single-year (`1/5` or `1/20`) adjustment for one year of changed use within the period. -/
def capitalGoodSingleYearAdjustment
    (kind : CapitalGoodKind)
    (startYear eventYear : Nat)
    (initialVatBani : Bani)
    (direction : CapitalAdjDirection) : Rat :=
  let n := capitalGoodPeriodYears kind
  let rem := remainingAdjustmentYears startYear eventYear n
  if n = 0 || rem = 0 then 0
  else
    let oneShare : Rat := (initialVatBani : Rat) / (n : Rat)
    match direction with
    | .negativeClawback => -oneShare
    | .positiveRecovery => oneShare

/-- Art. 300(15) annual pro-rata capital-goods adjustment for years `2..N` of the adjustment period:
    `(initialDeductibleVat / N) * (definitiveProRataPct - initialProRataPct) / 100`. -/
def capitalGoodAnnualProRataAdjustment
    (kind : CapitalGoodKind)
    (startYear eventYear : Nat)
    (initialDeductibleVatBani : Bani)
    (initialProRataPct currentProRataPct : Nat) : Rat :=
  let n := capitalGoodPeriodYears kind
  let rem := remainingAdjustmentYears startYear eventYear n
  if n = 0 || rem = 0 || eventYear = startYear then 0
  else
    let share : Rat := (initialDeductibleVatBani : Rat) / (n : Rat)
    share * ((currentProRataPct : Rat) - (initialProRataPct : Rat)) / 100

/-- Universal Art. 305(3),(5) remaining-years theorem:
    - Always `≤ periodYears`.
    - Zero once `startYear + periodYears ≤ eventYear` (post-period expiry).
    - Full `periodYears` when `eventYear = startYear`. -/
theorem art305_remaining_years_bounds (startYear eventYear n : Nat) :
    remainingAdjustmentYears startYear eventYear n ≤ n ∧
    (startYear + n ≤ eventYear → remainingAdjustmentYears startYear eventYear n = 0) ∧
    remainingAdjustmentYears startYear startYear n = n := by
  unfold remainingAdjustmentYears
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : eventYear < startYear
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n ≤ eventYear - startYear
      · simp [h2]
      · simp only [h2, ↓reduceIte]; omega
  · intro hGe
    have h1 : ¬ (eventYear < startYear) := by omega
    have h2 : n ≤ eventYear - startYear := by omega
    simp [h1, h2]
  · simp; omega

/-- Universal Art. 305(4)(c) taxable-sale recovery cap theorem:
    a positive adjustment on the taxable sale of a previously non-deductible capital good
    NEVER exceeds the output VAT collected on the sale (for non-negative `cap`). -/
theorem art305_4_c_positive_recovery_capped_at_sale_vat
    (kind : CapitalGoodKind) (startYear eventYear : Nat) (initVat : Bani) (cap : Rat)
    (hCapNonNeg : 0 ≤ cap) :
    capitalGoodLumpSumAdjustment kind startYear eventYear initVat .positiveRecovery (some cap) ≤ cap := by
  unfold capitalGoodLumpSumAdjustment
  dsimp only
  split
  · exact hCapNonNeg
  · exact ratMin_le_right _ _

/-- Exact Art. 305 5-year movable, 20-year immovable, 20% modernization, and sale-cap witnesses:
    - 5-yr movable acquired 2026 (`10,000 lei` VAT = `1,000,000` bani):
      event in 2026 -> `-10,000 lei` (`5/5`), 2028 -> `-6,000 lei` (`3/5`), 2030 -> `-2,000 lei` (`1/5`), 2031 -> `0`!
    - 20-yr immovable acquired 2026 (`200,000 lei` VAT = `20,000,000` bani):
      event in 2031 (6th year, 15 remaining) -> `-150,000 lei` (`15/20`), 2045 (20th yr) -> `-10,000 lei` (`1/20`), 2046 -> `0`!
    - 20% modernization boundary: `19,999 / 100,000` -> `0` years (not capital good); `20,000 / 100,000` -> `20` years!
    - Art. 305(4)(c) sale cap: `15/20 * 200,000 = 150,000 lei` recovery capped at `120,000 lei` collected VAT -> `120,000 lei`! -/
theorem art305_capital_goods_5yr_20yr_boundaries :
    capitalGoodLumpSumAdjustment .movable5Yr 2026 2026 1000000 .negativeClawback = -1000000 ∧
    capitalGoodLumpSumAdjustment .movable5Yr 2026 2028 1000000 .negativeClawback = -600000 ∧
    capitalGoodLumpSumAdjustment .movable5Yr 2026 2030 1000000 .negativeClawback = -200000 ∧
    capitalGoodLumpSumAdjustment .movable5Yr 2026 2031 1000000 .negativeClawback = 0 ∧
    capitalGoodLumpSumAdjustment .immovable20Yr 2026 2031 20000000 .negativeClawback = -15000000 ∧
    capitalGoodLumpSumAdjustment .immovable20Yr 2026 2045 20000000 .negativeClawback = -1000000 ∧
    capitalGoodLumpSumAdjustment .immovable20Yr 2026 2046 20000000 .negativeClawback = 0 ∧
    capitalGoodPeriodYears (.immovableModernization 19999 100000) = 0 ∧
    capitalGoodPeriodYears (.immovableModernization 20000 100000) = 20 ∧
    capitalGoodLumpSumAdjustment .immovable20Yr 2026 2031 20000000 .positiveRecovery (some 12000000) = 12000000 := by
  decide +kernel

/-!
## 8. Domestic Reverse Charge (`Art. 331`) & Person Liable for Tax (`Art. 307`)

Verbatim statutory findings from `fiscal_code_official.json` (`Art. 331`):
- `Art. 331(1),(5)`: Mandatory condition: domestic RO taxable supply AND **both supplier and buyer**
  registered for VAT in Romania under `Art. 316`.
- `Art. 331(6)` under OUG 52/2026 Art. I point 1 and Art. XV(1): Sunset clause **`2030-12-31` inclusive** applies to `lit. c)-f)` (cereals, CO2 allowances,
  electricity to traders, green certificates) and `lit. i)-l)` (mobile phones, integrated circuits,
  consoles/tablets/laptops, natural gas to traders); `lit. a) scrap/waste`, `lit. b) timber`,
  `lit. g) taxed real estate`, and `lit. h) investment gold` have NO 2030-12-31 sunset!
- `Art. 331(7)`: For `lit. i)-k)` (mobile phones, microprocessors/ICs, gaming consoles, tablet PCs, laptops),
  reverse charge applies ONLY if the invoice value (excl. VAT) of those goods is **`≥ 22,500 lei`** (`2,250,000 bani`).
-/

/-- Art. 331(7) invoice base threshold for electronics/phones/ICs/consoles/tablets/laptops (`22,500.00 lei`). -/
def art331ElectronicsThresholdBani : Nat := 2250000

/-- Art. 331(6) inclusive sunset date for `lit. c)-f)` and `lit. i)-l)` (`2030-12-31`). -/
def art331SunsetDay : Day := ymd 2030 12 31

/-- Art. 331(2)(a)-(l) qualifying domestic reverse-charge categories. -/
inductive ReverseChargeCategory where
  | scrapWaste             -- Art. 331(2)(a): ferrous/non-ferrous scrap, waste, recyclables
  | timber                 -- Art. 331(2)(b): wood & timber materials
  | cerealsTechPlants      -- Art. 331(2)(c): cereals & technical plants (sunset 2030-12-31)
  | co2Allowances          -- Art. 331(2)(d): GHG emission allowances (sunset 2030-12-31)
  | electricityTrader      -- Art. 331(2)(e): electricity to licensed RO trader (sunset 2030-12-31, ANAF list)
  | greenCertificates      -- Art. 331(2)(f): renewable energy green certificates (sunset 2030-12-31)
  | taxedRealEstate        -- Art. 331(2)(g): buildings/land taxed by law or option
  | investmentGold         -- Art. 331(2)(h): taxed investment gold / gold >= 325/1000
  | mobilePhones           -- Art. 331(2)(i): mobile phones (>= 22,500 lei, sunset 2030-12-31)
  | integratedCircuits     -- Art. 331(2)(j): microprocessors/CPUs pre-integration (>= 22,500 lei, sunset 2030-12-31)
  | consolesTabletsLaptops -- Art. 331(2)(k): gaming consoles, tablets, laptops (>= 22,500 lei, sunset 2030-12-31)
  | naturalGasTrader       -- Art. 331(2)(l): natural gas to licensed RO trader (sunset 2030-12-31, ANAF list)
deriving DecidableEq, Repr

/-- Whether an Art. 331(2) category is subject to the Art. 331(6) `2030-12-31` inclusive sunset. -/
def ReverseChargeCategory.hasArt331Sunset : ReverseChargeCategory → Bool
  | .scrapWaste | .timber | .taxedRealEstate | .investmentGold => false
  | .cerealsTechPlants | .co2Allowances | .electricityTrader | .greenCertificates
  | .mobilePhones | .integratedCircuits | .consolesTabletsLaptops | .naturalGasTrader => true

/-- Whether an Art. 331(2) category is subject to the Art. 331(7) `≥ 22,500 lei` invoice threshold (`lit. i)-k)`). -/
def ReverseChargeCategory.requires22500Threshold : ReverseChargeCategory → Bool
  | .mobilePhones | .integratedCircuits | .consolesTabletsLaptops => true
  | _ => false

/-- Whether an Art. 331(2) category requires buyer inclusion in the ANAF licensed-trader list (`lit. e), l)`). -/
def ReverseChargeCategory.requiresAnafTraderList : ReverseChargeCategory → Bool
  | .electricityTrader | .naturalGasTrader => true
  | _ => false

/-- Facts for evaluating domestic reverse charge (`taxare inversă`) under Art. 331(1)-(7). -/
structure DomesticReverseChargeFacts where
  exigibilityDay : Day                      -- Art. 280(7) & Art. 331(6): exigibility date governs Art. 331 regime
  placeInRomania : Bool                     -- Art. 331(5)
  isTaxableOp : Bool                        -- Art. 331(1): must be taxable (not exempt)
  supplierRegisteredArt316 : Bool           -- Art. 331(1)
  buyerRegisteredArt316 : Bool              -- Art. 331(1)
  category : Option ReverseChargeCategory   -- `none` for non-qualifying goods/services
  invoiceQualifyingBaseBani : Nat           -- Art. 331(7): excl. VAT invoice base for `lit. i)-k)`
  buyerOnAnafTraderList : Option Bool       -- Art. 331(2)(e),(l): ANAF trader list evidence (`none` blocks!)
deriving DecidableEq, Repr

/-- Evaluate whether domestic reverse charge (`taxare inversă`) applies under Art. 331(1)-(7). -/
def evalDomesticReverseCharge (f : DomesticReverseChargeFacts) : Verdict Bool :=
  if !f.placeInRomania || !f.isTaxableOp || !f.supplierRegisteredArt316 || !f.buyerRegisteredArt316 then
    .value false
  else match f.category with
    | none => .value false
    | some cat =>
        if cat.hasArt331Sunset && decide (art331SunsetDay < f.exigibilityDay) then
          .value false
        else if cat.requires22500Threshold && decide (f.invoiceQualifyingBaseBani < art331ElectronicsThresholdBani) then
          .value false
        else if cat.requiresAnafTraderList then
          match f.buyerOnAnafTraderList with
          | some true => .value true
          | some false => .value false
          | none => .blocked (.missing [fkTraderAnreList])
        else
          .value true

/-- Person liable for Romanian VAT under Art. 307(1)-(2),(6) and Art. 331(1). -/
inductive PersonLiable where
  | supplierArt307_1          -- Default: supplier collects and remits VAT
  | beneficiaryArt307_2       -- Cross-border B2B services from non-RO-established supplier (Art. 278(2))
  | beneficiaryArt307_6       -- Other RO-place supplies by non-established, non-registered supplier (non-OSS)
  | beneficiaryArt331         -- Domestic reverse charge (`taxare inversă`)
  | noneExemptOrOutsideRO     -- Exempt supply or place of supply outside Romania
deriving DecidableEq, Repr

/-- Input facts for determining the person liable for VAT under Art. 307 & Art. 331. -/
structure PersonLiableFacts where
  placeInRomania : Bool
  isTaxableOp : Bool
  supplierEstablishedInRO : Bool
  supplierRegisteredArt316 : Bool
  supplierUsesArt310_2Sme : Bool     -- Art. 307(2),(6): EU SME applying Art. 310^2 in RO -> exempt, no reverse charge
  supplierUsesOssOrIoss : Bool       -- Art. 307(6) exception for Arts. 314, 315, 315^2
  isB2BServiceArt278_2 : Bool
  buyerIsTaxableOrArt316_317 : Bool
  buyerEstablishedInRO : Bool
  domesticRC : DomesticReverseChargeFacts
deriving DecidableEq, Repr

/-- Determine the person liable for VAT in Romania under Art. 307(1),(2),(6) & Art. 331(1). -/
def evalPersonLiable (f : PersonLiableFacts) : Verdict PersonLiable :=
  if !f.placeInRomania || !f.isTaxableOp then
    .value .noneExemptOrOutsideRO
  else if !f.supplierEstablishedInRO && !f.supplierUsesArt310_2Sme then
    if f.isB2BServiceArt278_2 && f.buyerIsTaxableOrArt316_317 then
      .value .beneficiaryArt307_2
    else if !f.supplierRegisteredArt316 && !f.supplierUsesOssOrIoss &&
            (f.buyerEstablishedInRO || f.buyerIsTaxableOrArt316_317) then
      .value .beneficiaryArt307_6
    else
      .value .supplierArt307_1
  else
    match evalDomesticReverseCharge f.domesticRC with
    | .value true => .value .beneficiaryArt331
    | .value false => .value .supplierArt307_1
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Universal Art. 331(1) dual-registration invariant: if EITHER supplier OR buyer lacks Art. 316
    Romanian VAT registration, domestic reverse charge is ALWAYS `.value false`. -/
theorem art331_requires_both_art316_registered (f : DomesticReverseChargeFacts)
    (hMissing : f.supplierRegisteredArt316 = false ∨ f.buyerRegisteredArt316 = false) :
    evalDomesticReverseCharge f = .value false := by
  unfold evalDomesticReverseCharge
  rcases hMissing with hs | hb
  · simp [hs]
  · simp [hb]

/-- Universal Art. 331(7) `22,500 lei` electronics reverse-charge boundary theorem:
    for ANY electronics category (`mobilePhones`, `integratedCircuits`, `consolesTabletsLaptops`)
    on a domestic taxable RO supply between two Art. 316 taxpayers on `d ≤ 2030-12-31`,
    reverse charge applies IF AND ONLY IF `invoiceBaseBani ≥ 2,250,000` (`22,500.00 lei`)! -/
theorem art331_7_electronics_22500_iff (d : Day) (cat : ReverseChargeCategory)
    (baseBani : Nat) (trList : Option Bool)
    (hDay : d ≤ art331SunsetDay)
    (hElec : cat = .mobilePhones ∨ cat = .integratedCircuits ∨ cat = .consolesTabletsLaptops) :
    evalDomesticReverseCharge ⟨d, true, true, true, true, some cat, baseBani, trList⟩ =
      .value (decide (art331ElectronicsThresholdBani ≤ baseBani)) := by
  have hNotAfter : ¬ (art331SunsetDay < d) := Int.not_lt.mpr hDay
  unfold evalDomesticReverseCharge
  rcases hElec with rfl | rfl | rfl <;> (
    simp only [ReverseChargeCategory.hasArt331Sunset, ReverseChargeCategory.requires22500Threshold,
      ReverseChargeCategory.requiresAnafTraderList, hNotAfter, decide_false, Bool.and_false,
      Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : baseBani < art331ElectronicsThresholdBani
    · have hNotLe : ¬ (art331ElectronicsThresholdBani ≤ baseBani) := by omega
      simp [hLt, hNotLe]
    · have hLe : art331ElectronicsThresholdBani ≤ baseBani := by omega
      simp [hLt, hLe]
  )

/-- Concrete Art. 331(6)-(7) boundaries:
    - Electronics (`mobilePhones`, `consolesTabletsLaptops`): `22,499.99 lei` (`2,249,999` bani) -> `false`;
      `22,500.00 lei` (`2,250,000` bani) -> `true`.
    - Sunset `2030-12-31` inclusive for cereals and qualified electronics, expired on `2031-01-01`;
      scrap, timber, and taxed real estate remain active on `2031-01-01`!
    - Electricity trader without ANAF list proof (`none`) blocks `.missing [fkTraderAnreList]`. -/
theorem art331_boundaries_and_sunset :
    evalDomesticReverseCharge ⟨ymd 2026 6 15, true, true, true, true, some .mobilePhones, 2249999, none⟩ = .value false ∧
    evalDomesticReverseCharge ⟨ymd 2026 6 15, true, true, true, true, some .mobilePhones, 2250000, none⟩ = .value true ∧
    evalDomesticReverseCharge ⟨ymd 2026 12 31, true, true, true, true, some .cerealsTechPlants, 10000, none⟩ = .value true ∧
    evalDomesticReverseCharge ⟨ymd 2030 12 31, true, true, true, true, some .cerealsTechPlants, 10000, none⟩ = .value true ∧
    evalDomesticReverseCharge ⟨ymd 2031 1 1,  true, true, true, true, some .cerealsTechPlants, 10000, none⟩ = .value false ∧
    evalDomesticReverseCharge ⟨ymd 2031 1 1,  true, true, true, true, some .consolesTabletsLaptops, 5000000, none⟩ = .value false ∧
    evalDomesticReverseCharge ⟨ymd 2031 1 1,  true, true, true, true, some .scrapWaste, 10000, none⟩ = .value true ∧
    evalDomesticReverseCharge ⟨ymd 2031 1 1,  true, true, true, true, some .timber, 10000, none⟩ = .value true ∧
    evalDomesticReverseCharge ⟨ymd 2031 1 1,  true, true, true, true, some .taxedRealEstate, 10000, none⟩ = .value true ∧
    evalDomesticReverseCharge ⟨ymd 2026 6 15, true, true, true, true, some .electricityTrader, 10000, none⟩ =
      .blocked (.missing [fkTraderAnreList]) := by
  decide +kernel

/-!
## 9. VAT Registration (`Arts. 310, 316`), Fiscal Period (`Art. 322`), & D300 Net VAT (`Arts. 303, 323, 326`)

- `Art. 310(1),(3),(6)` & `Art. 316(1)`: `395,000 lei` (`39,500,000` bani, effective `2025-09-01` via
  `VATDirectiveBridge.roSmeThresholdBani` & `roSme395kEffectiveDay`).
  - Exclusively `Art. 292` exempt-without-deduction taxpayers do NOT exceed the `Art. 310` threshold (`Art. 310(3)`).
  - Normal VAT applies starting WITH the transaction that crosses `395,000 lei` (`Art. 310(6)`).
- `Art. 322(1)-(2),(7)-(8)`:
  - Default fiscal period = **monthly**; **quarterly** if prior-year turnover `≤ EUR 100,000` (at Dec 31 BNR fixing,
    `eur100kInBani`) AND zero taxable intra-Community acquisitions (`AIC`) in prior year.
  - Mid-year taxable `AIC` by a quarterly filer switches to monthly per `Art. 322(7)` (`m1`, `m2` with 2-month
    transitional D300, or `m3` next quarter) for the rest of the current year AND the entire next year (`Art. 322(8)`).
- `Art. 303(6)-(7)`, `Art. 323(1)-(2)`, `Art. 326(1)-(2)`:
  - D300 net VAT = `(collected + reverseChargeCollected + priorPayableCarry) - (deductible + reverseChargeDeductible + inputAdjustments + priorNegativeCarry)`.
  - Refund claim eligible ONLY when negative balance is **strictly `> 5,000 lei`** (`> 500,000` bani; verbatim `Art. 303(7)`:
    *"mai mic de 5.000 lei inclusiv"* is mandatorily carried forward!).
-/

/-- Art. 310 & Art. 316 domestic VAT registration status. -/
inductive VatRegistrationStatus where
  | exemptSmeArt310
  | exemptExclusivelyArt292    -- Art. 310(3): exclusively Art. 292 exempt ops never breach 395,000 lei cap
  | mandatoryArt316FromCrossingTxn
  | optedNormalArt316
deriving DecidableEq, Repr

/-- Facts for domestic VAT registration under Art. 310(1)-(3),(6) & Art. 316(1). -/
structure VatRegistrationFacts where
  establishedInRomania : Bool
  exclusivelyExemptArt292 : Bool      -- Art. 310(3) second sentence
  optedForNormalRegime : Bool         -- Art. 310(3) first sentence / Art. 316(1)(a)(2),(c)
  qualifyingAnnualTurnoverBani : Nat  -- Art. 310(2): excl. fixed/intangible asset disposals
deriving DecidableEq, Repr

/-- Evaluate domestic Romanian VAT registration status on civil day `d ≥ 2025-09-01` (`roSme395kEffectiveDay`). -/
def evalDomesticVatRegistration (d : Day) (f : VatRegistrationFacts) : Verdict VatRegistrationStatus :=
  if f.exclusivelyExemptArt292 && !f.optedForNormalRegime then
    .value .exemptExclusivelyArt292
  else if f.optedForNormalRegime then
    .value .optedNormalArt316
  else if !f.establishedInRomania then
    .value .mandatoryArt316FromCrossingTxn
  else if d < roSme395kEffectiveDay then
    .blocked (.missing [.historicalText 310 1])
  else if f.qualifyingAnnualTurnoverBani ≤ roSmeThresholdBani then
    .value .exemptSmeArt310
  else
    .value .mandatoryArt316FromCrossingTxn

/-- Art. 322(1)-(2) D300 fiscal period. -/
inductive FiscalPeriod where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- Evaluate annual D300 fiscal period under Art. 322(1)-(2).
    Independent-disqualifier short-circuit: if `hadPriorYearIca = true`, immediately returns `.value .monthly`
    WITHOUT requiring the BNR closing exchange rate! Otherwise blocks `.missing [.bnrFixingCloseFY]` if rate is `none`. -/
def evalFiscalPeriod
    (priorYearTurnoverBani : Nat)
    (hadPriorYearIca : Bool)
    (bnrClosePriorYear : Option BnrRate) : Verdict FiscalPeriod :=
  if hadPriorYearIca then
    .value .monthly
  else match bnrClosePriorYear with
    | none => .blocked (.missing [.bnrFixingCloseFY])
    | some rate =>
        if priorYearTurnoverBani ≤ eur100kInBani rate then
          .value .quarterly
        else
          .value .monthly

/-- Position (1st, 2nd, or 3rd month) within a calendar quarter when a taxable AIC occurs (`Art. 322(7)`). -/
inductive QuarterMonthPos where
  | month1   -- e.g. Jan, Apr, Jul, Oct
  | month2   -- e.g. Feb, May, Aug, Nov
  | month3   -- e.g. Mar, Jun, Sep, Dec
deriving DecidableEq, Repr

/-- Art. 322(7)(a)-(c) statutory transition from quarterly to monthly D300 upon a taxable AIC. -/
inductive IcaSwitchTransition where
  | monthlyFromMonth1OfQuarter        -- Art. 322(7)(a)
  | biMonthlyM1M2ThenMonthlyFromM3    -- Art. 322(7)(b): M1+M2 distinct 2-month D300, monthly from M3
  | monthlyFromNextQuarter            -- Art. 322(7)(c)
deriving DecidableEq, Repr

/-- Art. 322(7) exact switch rule from quarterly to monthly D300 upon a taxable intra-Community acquisition. -/
def icaMidYearPeriodSwitch : QuarterMonthPos → IcaSwitchTransition
  | .month1 => .monthlyFromMonth1OfQuarter
  | .month2 => .biMonthlyM1M2ThenMonthlyFromM3
  | .month3 => .monthlyFromNextQuarter

/-- Art. 303(7) statutory refund minimum threshold (`5,000.00 lei` = `500,000` bani):
    refund is permitted ONLY when negative balance is STRICTLY GREATER than `5,000 lei`! -/
def art303RefundMinExclusiveBani : Nat := 500000

/-- Input ledger summary for a D300 VAT return (`Arts. 303, 323, 326, 331(3)`), in exact `Rat` bani. -/
structure D300ReturnFacts where
  collectedVatRat : Rat            -- Regular output VAT exigible in period (Art. 323(2))
  deductibleVatRat : Rat           -- Regular input VAT deductible in period (Arts. 297-300)
  reverseChargeCollectedRat : Rat  -- Self-assessed collected VAT under Art. 307(2)-(6) / Art. 331(3)
  reverseChargeDeductibleRat : Rat -- Corresponding deductible VAT under Art. 326(2) / Art. 331(3)
  inputAdjustmentsRat : Rat        -- Signed adjustments (Art. 300(14)-(15), Art. 305: negative=clawback, positive=recovery)
  priorPayableCarryRat : Rat       -- Prior cumulative unpaid VAT carried forward (Art. 303(4)-(5))
  priorNegativeCarryRat : Rat      -- Prior cumulative negative VAT carried forward (Art. 303(3))
deriving DecidableEq, Repr

/-- Computed D300 net settlement outcome (`Arts. 303(6)-(7), 323, 326(1)`). -/
structure D300Settlement where
  netBalanceRat : Rat              -- Positive = TVA de plata; Negative = suma negativa de recuperat
  vatPayableRat : Rat              -- >= 0: due by 25th of following month (Art. 323(1), Art. 326(1))
  negativeBalanceRat : Rat         -- >= 0: carryforward or refund pool
  canRequestRefund : Bool          -- Art. 303(7): true iff negativeBalanceRat > 5,000.00 lei (500,000 bani)
deriving DecidableEq, Repr

/-- Compute D300 net VAT payable / refundable in exact `Rat` bani (`Arts. 303(6)-(7), 323, 326`). -/
def evalD300 (f : D300ReturnFacts) : D300Settlement :=
  let totalDebit : Rat := f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat
  let totalCredit : Rat := f.deductibleVatRat + f.reverseChargeDeductibleRat +
                           f.inputAdjustmentsRat + f.priorNegativeCarryRat
  let net : Rat := totalDebit - totalCredit
  let payable : Rat := ratNonNeg net
  let negBal : Rat := ratNonNeg (-net)
  let canRef : Bool := decide ((art303RefundMinExclusiveBani : Rat) < negBal)
  { netBalanceRat := net
    vatPayableRat := payable
    negativeBalanceRat := negBal
    canRequestRefund := canRef }

/-- Exact Art. 310 `395,000 lei` boundary & Art. 310(3) exclusively-exempt immunity theorem. -/
theorem art310_registration_395k_boundaries :
    evalDomesticVatRegistration (ymd 2026 5 1) ⟨true, false, false, 39500000⟩ = .value .exemptSmeArt310 ∧
    evalDomesticVatRegistration (ymd 2026 5 1) ⟨true, false, false, 39500001⟩ = .value .mandatoryArt316FromCrossingTxn ∧
    evalDomesticVatRegistration (ymd 2026 5 1) ⟨true, true, false, 999999999⟩ = .value .exemptExclusivelyArt292 ∧
    evalDomesticVatRegistration (ymd 2026 5 1) ⟨true, false, true, 0⟩ = .value .optedNormalArt316 ∧
    evalDomesticVatRegistration (ymd 2025 8 31) ⟨true, false, false, 35000000⟩ = .blocked (.missing [.historicalText 310 1]) := by
  decide +kernel

/-- Universal Art. 322(2) ICA independent-disqualifier short-circuit:
    any taxpayer with a prior-year taxable ICA is `.value .monthly` even when the BNR fixing is missing (`none`)! -/
theorem art322_prior_ica_short_circuits_missing_bnr (turnover : Nat) :
    evalFiscalPeriod turnover true none = .value .monthly := by
  rfl

/-- Exact Art. 322(2) `EUR 100,000` boundary using the pinned BNR 2025-12-31 closing rate (`5.0985` -> `509,850.00 RON`),
    missing BNR blocking, and exhaustive Art. 322(7) mid-year ICA quarterly-to-monthly switch rules. -/
theorem art322_fiscal_period_boundaries_and_ica_switch :
    let bnr2025 : BnrRate := ⟨RoFiscal.BatchA.Provenance.bnr2025CloseEurRon4, by decide +kernel⟩
    evalFiscalPeriod 50985000 false (some bnr2025) = .value .quarterly ∧
    evalFiscalPeriod 50985001 false (some bnr2025) = .value .monthly ∧
    evalFiscalPeriod 10000000 true  (some bnr2025) = .value .monthly ∧
    evalFiscalPeriod 10000000 false none = .blocked (.missing [.bnrFixingCloseFY]) ∧
    icaMidYearPeriodSwitch .month1 = .monthlyFromMonth1OfQuarter ∧
    icaMidYearPeriodSwitch .month2 = .biMonthlyM1M2ThenMonthlyFromM3 ∧
    icaMidYearPeriodSwitch .month3 = .monthlyFromNextQuarter := by
  decide +kernel

/-- **Universal D300 Reverse-Charge Neutrality Theorem (`Art. 331(3)` & `Art. 326(2)`)**:
    For ANY full-deduction taxpayer, adding a reverse-charge transaction with VAT `v` to BOTH
    collected and deductible VAT leaves the entire D300 settlement (`netBalanceRat`, `vatPayableRat`,
    `negativeBalanceRat`, `canRequestRefund`) identically invariant! -/
theorem d300_reverse_charge_full_deduction_neutral (f : D300ReturnFacts) (v : Rat) :
    evalD300 { f with
      reverseChargeCollectedRat := f.reverseChargeCollectedRat + v
      reverseChargeDeductibleRat := f.reverseChargeDeductibleRat + v } = evalD300 f := by
  unfold evalD300
  have hNet :
      (f.collectedVatRat + (f.reverseChargeCollectedRat + v) + f.priorPayableCarryRat) -
        (f.deductibleVatRat + (f.reverseChargeDeductibleRat + v) + f.inputAdjustmentsRat + f.priorNegativeCarryRat) =
      (f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat) -
        (f.deductibleVatRat + f.reverseChargeDeductibleRat + f.inputAdjustmentsRat + f.priorNegativeCarryRat) := by
    grind
  simp only [hNet]

/-- **Universal D300 Accounting Partition Theorem (`Art. 303(6)`)**:
    For EVERY D300 return, `vatPayableRat ≥ 0`, `negativeBalanceRat ≥ 0`,
    `vatPayableRat - negativeBalanceRat = netBalanceRat`, and at least one of payable/negative is `0`. -/
theorem d300_accounting_partition (f : D300ReturnFacts) :
    let s := evalD300 f
    0 ≤ s.vatPayableRat ∧
    0 ≤ s.negativeBalanceRat ∧
    s.vatPayableRat - s.negativeBalanceRat = s.netBalanceRat ∧
    (s.vatPayableRat = 0 ∨ s.negativeBalanceRat = 0) := by
  intro s
  have hP : 0 ≤ s.vatPayableRat := ratNonNeg_nonneg _
  have hN : 0 ≤ s.negativeBalanceRat := ratNonNeg_nonneg _
  refine ⟨hP, hN, ?_, ?_⟩
  · dsimp only [s, evalD300, ratNonNeg, ratMax]
    split
    · next hPos =>
        have hNeg : ¬ ((0 : Rat) ≤ -((f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat) -
            (f.deductibleVatRat + f.reverseChargeDeductibleRat + f.inputAdjustmentsRat + f.priorNegativeCarryRat))) ∨
            ((f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat) -
            (f.deductibleVatRat + f.reverseChargeDeductibleRat + f.inputAdjustmentsRat + f.priorNegativeCarryRat)) = 0 := by
          grind
        split <;> grind
    · next hNeg =>
        split <;> grind
  · dsimp only [s, evalD300, ratNonNeg, ratMax]
    split
    · next hPos =>
        by_cases h0 : (f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat) -
            (f.deductibleVatRat + f.reverseChargeDeductibleRat + f.inputAdjustmentsRat + f.priorNegativeCarryRat) = 0
        · left; exact h0
        · right
          have hNotNeg : ¬ ((0 : Rat) ≤ -((f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat) -
              (f.deductibleVatRat + f.reverseChargeDeductibleRat + f.inputAdjustmentsRat + f.priorNegativeCarryRat))) := by
            grind
          simp [hNotNeg]
    · left; rfl

/-- Exact Art. 303(7) `5,000 lei` VAT refund threshold boundary:
    - Negative balance of `5,000.00 lei` (`500,000` bani) -> `canRequestRefund = false` (mandatory carryforward!).
    - Negative balance of `5,000.01 lei` (`500,001` bani) -> `canRequestRefund = true`!
    - End-to-end D300 with Art. 305 clawback (`-6,000 lei`) increases payable VAT by exactly `+6,000 lei`! -/
theorem d300_art303_7_refund_5000_boundary_and_clawback :
    (evalD300 ⟨0, 500000, 0, 0, 0, 0, 0⟩).canRequestRefund = false ∧
    (evalD300 ⟨0, 500000, 0, 0, 0, 0, 0⟩).negativeBalanceRat = 500000 ∧
    (evalD300 ⟨0, 500001, 0, 0, 0, 0, 0⟩).canRequestRefund = true ∧
    (evalD300 ⟨0, 500001, 0, 0, 0, 0, 0⟩).negativeBalanceRat = 500001 ∧
    (evalD300 ⟨2100000, 1000000, 420000, 420000, -600000, 0, 0⟩).vatPayableRat = 1700000 := by
  decide +kernel

/-- Universal Art. 278(2) B2B TBE invariance: B2B electronically supplied services ALWAYS take
    the beneficiary's establishment regardless of the B2C Art. 278^1 OSS EUR 10,000 threshold. -/
theorem art278_b2b_tbe_ignores_oss (sLoc bLoc : Territory) (cs : CustomerStatus) (oss : OssThresholdFacts)
    (hB2B : cs.isB2B = true) :
    servicePlaceOfSupply { supplierLoc := sLoc, beneficiaryLoc := bLoc,
                           customerStatus := cs, serviceKind := .tbeElectronic oss } = bLoc := by
  simp [servicePlaceOfSupply, hB2B]

/-- Universal Art. 300(14) zero-regularization invariant: when definitive pro-rata equals provisional pro-rata,
    year-end regularization is identically `0` for ANY mixed input VAT amount. -/
theorem art300_14_regularization_zero_when_equal (vat : Bani) (pct : Nat) :
    proRataYearEndRegularization vat pct pct = 0 := by
  unfold proRataYearEndRegularization applyProRataVat
  grind

/-- Universal Art. 305(5) lump-sum equals `rem` annual shares: for ANY capital good in its adjustment period,
    the one-time lump-sum negative clawback equals `rem` times the single-year (`1/5` or `1/20`) clawback! -/
theorem art305_lump_sum_eq_rem_mul_single_year (kind : CapitalGoodKind) (startYear eventYear : Nat) (initVat : Bani) :
    capitalGoodLumpSumAdjustment kind startYear eventYear initVat .negativeClawback =
      (remainingAdjustmentYears startYear eventYear (capitalGoodPeriodYears kind) : Rat) *
        capitalGoodSingleYearAdjustment kind startYear eventYear initVat .negativeClawback := by
  unfold capitalGoodLumpSumAdjustment capitalGoodSingleYearAdjustment
  dsimp only
  split
  · simp
  · grind

/-- Universal Art. 307(2) cross-border B2B reverse charge theorem: ANY non-RO-established, non-Art. 310^2-SME
    supplier performing an Art. 278(2) B2B service with place of supply in Romania shifts VAT liability
    to the Romanian taxable / Art. 316-317 beneficiary (regardless of domestic Art. 331 status!). -/
theorem art307_2_non_established_b2b_service_beneficiary_liable
    (supReg oss bEst : Bool) (drc : DomesticReverseChargeFacts) :
    evalPersonLiable
      { placeInRomania := true
        isTaxableOp := true
        supplierEstablishedInRO := false
        supplierRegisteredArt316 := supReg
        supplierUsesArt310_2Sme := false
        supplierUsesOssOrIoss := oss
        isB2BServiceArt278_2 := true
        buyerIsTaxableOrArt316_317 := true
        buyerEstablishedInRO := bEst
        domesticRC := drc } = .value .beneficiaryArt307_2 := by
  rfl

/-- Universal Art. 310(3) exclusively-exempt immunity: a taxpayer performing exclusively Art. 292
    exempt-without-deduction operations (without opting into normal VAT) is NEVER forced into
    Art. 316 registration regardless of turnover or civil date. -/
theorem art310_3_exclusively_exempt_never_mandatory (d : Day) (est : Bool) (turnover : Nat) :
    evalDomesticVatRegistration d ⟨est, true, false, turnover⟩ = .value .exemptExclusivelyArt292 := by
  rfl

/-- Universal Art. 282(8) exact gross-to-VAT recovery for EVERY positive statutory VAT rate `pct`:
    when gross payment equals `base * (100 + pct)` bani (representing `base * 100` net base plus VAT),
    `cashAccountingPartialVat` recovers `base * pct` bani identically! -/
theorem art282_8_exact_suta_marita_recovery (base : Int) (pct : Nat) :
    cashAccountingPartialVat (base * ((100 + pct : Nat) : Int)) (pctRate pct) =
      (base : Rat) * (pct : Rat) := by
  unfold cashAccountingPartialVat pctRate Rate.toRat
  have hGe : (0 : Rat) ≤ (pct : Rat) := Rat.natCast_nonneg
  have hPos : (0 : Rat) < 1 + (pct : Rat) / 100 := by grind
  have hNe : 1 + (pct : Rat) / 100 ≠ 0 := by
    intro h0; rw [h0] at hPos; exact absurd hPos (by decide +kernel)
  have hNat : (((100 + pct : Nat) : Int) : Rat) = (100 : Rat) + (pct : Rat) := by
    rw [Rat.intCast_natCast, Rat.natCast_add]
    rfl
  have hCast : ((base * ((100 + pct : Nat) : Int) : Int) : Rat) =
      (base : Rat) * (100 + (pct : Rat)) := by
    rw [Rat.intCast_mul, hNat]
  rw [hCast]
  grind

end RoFiscal.L2.TitleVII_SpecA
