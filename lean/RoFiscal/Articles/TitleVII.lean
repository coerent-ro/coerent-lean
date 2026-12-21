-- ABOUTME: Unified audit-remediated Gold engine for Legea nr. 227/2015 Title VII (TVA, Arts. 265-334).
-- ABOUTME: Unifies SpecA (Neon) & SpecB (Opus), fixes all 12 arbitrated divergences, pins 98 live T08 citations, and proves universal VAT invariants.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.OtherActs.VatDirectiveBridge
import RoFiscal.Corpus.CF.T08
import RoFiscal.Resolve.Resolve
import RoFiscal.Parameters.Vat
import RoFiscal.Parameters.ExchangeRates
import RoFiscal.Articles.Art268
import RoFiscal.Articles.Art298
import RoFiscal.Articles.Art300
import RoFiscal.Articles.Art307
import RoFiscal.Articles.Art321s2_331

namespace RoFiscal.Articles.TitleVII

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchAProvenance
open RoFiscal.OtherActs.VatDirectiveBridge

/-!
## 1. Pinned Statutory Citations (`normalize_v1` SHA-256 digests from `fiscal_code_official.json`)

Every operational Title VII rule in this Gold engine is pinned to its exact `desig_num` and 256-bit
`Nat` SHA-256 digest of `normalize_v1(text)` from the live 2026-12-10 `legislatie.just.ro` snapshot
(`RoFiscal.Generated.CF.T08.tree`), covering 98 active nodes across 25 articles.
-/

def titleVII_vat_cites : List Cite := [
  -- Art. 268: Operatiuni impozabile & clasificarea operatiunilor
  { art := 26800, para := 100, textSha := 0xcef3dba0344e5c3abaa08c77ac26824ca6dec581b28828d1e1aa47e2cc3da209 }, -- Art. 268(1)
  { art := 26800, para := 200, textSha := 0xa57b772b649cde46604b93e0c8d189c3b7d02afed589684a5debe377d6c5fad3 }, -- Art. 268(2)
  { art := 26800, para := 300, textSha := 0x87fbaa45c190a235cc2c8ca38447746e6399a4463603fefae84c39f5199cf642 }, -- Art. 268(3)
  { art := 26800, para := 400, textSha := 0xdf2c833023f7a1e28965a98cd50a9881fe579945aa8dd753e9d5c6957e86c531 }, -- Art. 268(4)
  { art := 26800, para := 900, textSha := 0x0ea5baf787af35b2152c7a4b567c4fa21f80c6dd47c1feef6a7898a4160ac7af }, -- Art. 268(9)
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
  { art := 28200, para := 500, textSha := 0xaef322ed7279de4343019044ea1c2e795007c0f187f1a2158079c42c15f41807 }, -- Art. 282(5)
  { art := 28200, para := 600, textSha := 0x8ba7522081a1822302237dc8c65bb89d7c7768b52292659700972a023c802ac5 }, -- Art. 282(6)
  { art := 28200, para := 800, textSha := 0x2da5893d46bf0af88039b106b28fad1808ae366d73ade7787bfed51a023b3b59 }, -- Art. 282(8)
  { art := 28200, para := 900, textSha := 0x3c8cc6479cc2a38c02c23508ea7a20a2c6feb7f47bc619fcd767931d72e830c6 }, -- Art. 282(9)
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
  -- Arts. 297, 298, 299, 300: Drept de deducere, limitare 50% vehicule, factura, pro-rata
  { art := 29700, para := 100, textSha := 0x32308d91a43ea94ef674e6cc541bc99887116cc8da8cbabff2d90d5eca724397 }, -- Art. 297(1)
  { art := 29700, para := 200, textSha := 0x21c68b5f7e08c85d37bedb329e12896be9d3558728bde9a25fde853cd3c52a7e }, -- Art. 297(2)
  { art := 29700, para := 300, textSha := 0x8655e1048d1b6414a0f1029b563a87f4cb2dddd9316332a32d8e16678221a030 }, -- Art. 297(3)
  { art := 29700, para := 400, textSha := 0x16676fbb23ebd4d152db5883555f43284a20c1be1252dd19657390e9eac6b35e }, -- Art. 297(4)
  { art := 29700, para := 700, textSha := 0x4705771ee85d3982a3646dcfe7589161a1912a81d83d3779ea684bd5695c853e }, -- Art. 297(7)
  { art := 29800, para := 100, textSha := 0x1137cbc3fd57f95ca6100cbf7318cbcc01475b24a0c10a691c0571250e608077 }, -- Art. 298(1)
  { art := 29800, para := 200, textSha := 0xa8315e921fd354b2a53783b400a37c30f5a58ea72367717b1b250d1ee5d7ec38 }, -- Art. 298(2)
  { art := 29800, para := 300, textSha := 0x8dde432da78a1e52c60416ba3a0759233339b9373dce48e5f52f0b417cc80389 }, -- Art. 298(3)
  { art := 29800, para := 400, textSha := 0x81b0e407811b6b6d530af66e763a432263dabc50c591e600bc7c60a15eb26b69 }, -- Art. 298(4)
  { art := 29900, para := 100, textSha := 0xc80df3dc846c95cdae5db479a585a1dcdc921a43d3b8416ce8695c5d7e913945 }, -- Art. 299(1)
  { art := 30000, para := 300, textSha := 0x592c3b0429c3785e4a6c2a4189963eaa639a74fa71c98adcec0c7699963690f3 }, -- Art. 300(3)
  { art := 30000, para := 400, textSha := 0xa7db2d4beb3bae7c3f35592927425d8ef51ef28462e425593df631ec7448de14 }, -- Art. 300(4)
  { art := 30000, para := 500, textSha := 0xfe39632807c4f9614f1f9471c331a737f5ca6074aa39c4884b35e6f20e44a554 }, -- Art. 300(5)
  { art := 30000, para := 600, textSha := 0x30767c53e5858bdff82fe086884975bd62a9d053573591802dd3aae84b241553 }, -- Art. 300(6)
  { art := 30000, para := 700, textSha := 0xda4ae7f9b90c113f5d4463be095063753144cb803a8594e189e850749abf09e0 }, -- Art. 300(7)
  { art := 30000, para := 800, textSha := 0xf02db17a8abe5f18ec9b4862f14c5d10b94d1ed18cd2b02b8c93136bb65adf34 }, -- Art. 300(8)
  { art := 30000, para := 1000, textSha := 0xf382a19edcf95debfdc7612c45f0a12af19406d0cb5109efcc01cee3119aab92 }, -- Art. 300(10)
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
  { art := 31600, para := 101, textSha := 0x570d3e4ef65bceb21872db93152042782d5106844209f1ad4a2b326e4d564786 }, -- Art. 316(1^1)
  { art := 31600, para := 200, textSha := 0xcd984c21f501d2b1da38c5fdb306ccaa4f735af73ea1b83ab5ce9047fbfe5951 }, -- Art. 316(2)
  { art := 31600, para := 400, textSha := 0xf22b341ba06e0dcd541cbb08c7c8865214cf143b1ecd0d35cc331ef8bcddfdc0 }, -- Art. 316(4)
  -- Arts. 322, 323, 325, 326, 331: Perioada fiscala, D300, D390, plata, taxare inversa
  { art := 32200, para := 100, textSha := 0x0e425bff1c73cc09f4f877803396dcf930d4f6acc08f8c26a7de0960adc8b201 }, -- Art. 322(1)
  { art := 32200, para := 200, textSha := 0xcbb7d32f65feb52e040c2bc41486e9e0f6480b6465a4921709fb59fead7d28ee }, -- Art. 322(2)
  { art := 32200, para := 300, textSha := 0x9b02d4d4f614bc67cb63a3c7eff5674d8e9757b4c018d60e45e5d82c2125d9f4 }, -- Art. 322(3)
  { art := 32200, para := 700, textSha := 0x976de65bff5c6c61b57a04651cb9af02ab6c8c3435cb1ef876a0916f62a4ba60 }, -- Art. 322(7)
  { art := 32200, para := 800, textSha := 0x2c80b48e130cca010c7bdbff04ced17833ca10bbe7136d33136af78abfb0ebd1 }, -- Art. 322(8)
  { art := 32300, para := 100, textSha := 0xe887e72d58efbde1435849a253f7badcb52559f2ee0554acadaf505233f25aae }, -- Art. 323(1)
  { art := 32300, para := 200, textSha := 0x015060d8a75814742d1956730e8cccf3552814359d8979fd6c2f72caac6ec698 }, -- Art. 323(2)
  { art := 32500, para := 100, textSha := 0x129c815ae33ffaa1dcaf939fb859cf1cb83e5ce1d298fd1a4b54ea2deec9f1b8 }, -- Art. 325(1)
  { art := 32600, para := 100, textSha := 0x92ecf7d01934b774bce9c0b7c4431e68151fd7dfc2418f34f02b7948e3300077 }, -- Art. 326(1)
  { art := 32600, para := 200, textSha := 0x34e5b283ae2f5635be178ca69c639bfcda85b931563be45a934d5361a9f84630 }, -- Art. 326(2)
  { art := 33100, para := 100, textSha := 0x7c8ca79124e69080c690d19940250ed888ba9a7cef95d439ed40a3f2c8110dd2 }, -- Art. 331(1)
  { art := 33100, para := 200, textSha := 0xd21bb771b154663e082c15b647bdf1b63f076eb1056e761e960198fb9bd9f231 }, -- Art. 331(2)
  { art := 33100, para := 300, textSha := 0x88dba4fb4a98b109043a04e6dcd9bf53e56c0c0fb0d61ee02aaae16f61e05472 }, -- Art. 331(3)
  { art := 33100, para := 500, textSha := 0x0e23c4a8e23c46c209abb523b3b191615f89feff9860ce3ae5950e65e3eba30b }, -- Art. 331(5)
  { art := 33100, para := 600, textSha := 0x6dcf6e25736ff34ef59060bcc9acabdceb80d1745c441577c94d591726629e93 }, -- Art. 331(6)
  { art := 33100, para := 700, textSha := 0x958d3fa2b865c3a27a9566065b27b96639d0d6b832fa44a2ddd6fec4f43b93af }  -- Art. 331(7)
]

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Exact count of pinned active Title VII Gold statutory nodes (98 nodes across 25 articles). -/
theorem titleVII_cites_count : titleVII_vat_cites.length = 98 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 98 pinned Title VII Gold citations is live,
    unrepealed, and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T08.tree`,
    with zero duplicate `(art, para)` keys! -/
theorem titleVII_cites_fresh :
    titleVII_vat_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    uniqueCiteKeys (titleVII_vat_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any pinned Title VII Gold SHA-256 digest immediately fails `citeFresh`. -/
theorem titleVII_cites_fresh_catches_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree
      { art := 33100, para := 700, textSha := 99999 } = false := by
  decide +kernel

/-!
## 2. `CivilDate` helpers, Typed Blocker IDs, & Tri-State Combinators
-/

/-- Exact calendar year inverse of `ymd` (for `Art. 310` annual turnover reset). -/
def civilYearOfDay (z : Day) : Int :=
  RoFiscal.Core.yearOfDay z

inductive FiscalPeriod where
  | monthly
  | quarterly
deriving DecidableEq, Repr

/-- Last calendar day of the fiscal period FOLLOWING the period containing `cross`
    (`Art. 282(5)` & `HG 1/2016 Titlul VII pct. 26`). -/
def endOfFollowingFiscalPeriod (cross : Core.Date) (fp : FiscalPeriod) : Core.Date :=
  match fp with
  | .monthly =>
      if cross.month < 12 then
        let nm := cross.month + 1
        ⟨cross.year, nm, daysInMonth cross.year nm⟩
      else
        ⟨cross.year + 1, 1, 31⟩
  | .quarterly =>
      if cross.month ≤ 3 then ⟨cross.year, 6, 30⟩
      else if cross.month ≤ 6 then ⟨cross.year, 9, 30⟩
      else if cross.month ≤ 9 then ⟨cross.year, 12, 31⟩
      else ⟨cross.year + 1, 3, 31⟩

/-- First day of the dated text of Title VII that the corpus holds. An earlier day is before coverage. -/
def firstCoveredDay : Day := RoFiscal.OtherActs.VatDirectiveBridge.vatRateMinValidDay

/-! Structured blocker IDs for `.disputed`, `.unresolvedRef`, and `.outOfScope` verdicts. -/
namespace BlockId
def invalidDate                  : Nat := 1
def inlandVesselShortTermReading : Nat := 27804 -- Art. 278(4)(d),(5)(g): RO "ambarcatiuni maritime" vs EU Directive Art. 56(3) "vessels"
def termWithoutCorrespondingDay : Nat := 28701 -- Art. 287(f): 29 Feb 12-month anniversary
def repealed291_3               : Nat := 29103 -- Art. 291(3): "Abrogat." from 2025-08-01
def unorderedTransactions       : Nat := 31001 -- Art. 310(6): non-chronological transaction list
def monthsRemaining322          : Nat := 32203 -- Art. 322(3): remaining months outside 1..12
end BlockId

/-- Missing-fact evidence keys (typed via `Core.FactKey`). -/
def fkArt278MaritimeVessel     : FactKey := .transitionalAct 27804
def fkArt278PleasureBoatEst    : FactKey := .transitionalAct 27805
def fkCashCrossingDate         : FactKey := .transitionalAct 28205
def fkArt286AffiliatedDeduct   : FactKey := .transitionalAct 28601
def fkExportTransportProof     : FactKey := .transitionalAct 29401
def fkLicTransportProof        : FactKey := .transitionalAct 29402
def fkLicViesVatId             : FactKey := .transitionalAct 29403
def fkLicD390Proof             : FactKey := .transitionalAct 29404
def fkLicBuyerTaxable          : FactKey := .transitionalAct 29405
def fkArt294JustifyingDocs     : FactKey := .transitionalAct 29406
def fkExportBuyerOutsideRO     : FactKey := .transitionalAct 29407
def fkLicExciseTransportRules  : FactKey := .transitionalAct 29408
def fkExportTransportRoute     : FactKey := .transitionalAct 29409
def fkArt305SaleOutputVat      : FactKey := .transitionalAct 30504
def fkOg22_2025Crossing      : FactKey := .transitionalAct 222025
def fkSmallEnterpriseCeilingCrossingDay    : FactKey := .transitionalAct 31006
def fkCpf219RefundPrescription : FactKey := .inputFact "f_refund_claim_prescribed_cpf219" []

/-- Tri-state disjunction: `some true` on either side decides `true`; two `some false` decide `false`. -/
def orFact : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Tri-state conjunction: `some false` on either side decides `false`; two `some true` decide `true`. -/
def andFact : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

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

/-- Predicate asserting every `.value` leaf of a `Verdict` tree satisfies `P`. -/
def EveryValue {α : Type} (P : α → Prop) : Verdict α → Prop
  | .value x => P x
  | .ask _ y n => EveryValue P y ∧ EveryValue P n
  | .blocked _ => True

/-!
## 3. Taxable Operations (`Art. 268`) & Place of Supply for Services (`Arts. 278, 278^1`)

Unifies SpecA's full `Art. 278(1)-(6)` exception coverage (immovable, passenger transport, restaurant,
onboard EU catering, 30/90-day vehicle hire, physical/virtual events, non-EU intangibles, TBE/OSS in
both `EUR 10,000` and `46,337 lei`) with SpecB's `Option` missing-fact blocking and `2016-01-01` /
`2025-09-01` temporal gating. Remediates **Divergence 3**: respects EU-wide OSS opt-in symmetrically
(`Directive 2006/112/EC Art. 59c(4)` + `Art. 278^1(3)`) while blocking if opt-in is `none`.
-/

inductive Territory where
  | romania
  | otherEU (msCode : Nat)
  | nonEU
deriving DecidableEq, Repr

def Territory.isEU : Territory → Bool
  | .romania => true
  | .otherEU _ => true
  | .nonEU => false

/-- Art. 268(1) cumulative taxable-operation facts (`Option Bool` for partial evidence). -/
structure TaxableOpFacts where
  forConsideration : Option Bool
  placeInRomania : Option Bool
  byTaxablePersonActingAsSuch : Option Bool
  fromEconomicActivity : Option Bool
deriving DecidableEq, Repr

/-- Art. 268(1) evaluator: blocks a day before coverage; delegates the four cumulative scope gates
    to `Art268.evalArt268DomesticScope`, short-circuiting on any `some false` and blocking on `none`. -/
def evalTaxableOpInRO (d : Day) (f : TaxableOpFacts) : Verdict Bool :=
  match RoFiscal.Articles.Art268.evalArt268DomesticScope {
    supplyDay := d
    supplyOrDeemedWithConsideration := f.forConsideration
    placeInRomaniaArt275Or278 := f.placeInRomania
    byTaxablePersonActingAsSuch := f.byTaxablePersonActingAsSuch
    fromEconomicActivity := f.fromEconomicActivity
  } with
  | .blocked b => .blocked b
  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
  | .value res =>
      match res.inScope with
      | some b => .value b
      | none =>
          allOfFacts [
            (f.forConsideration, .inputFact "f_for_consideration" []),
            (f.placeInRomania, .inputFact "f_place_in_romania" []),
            (f.byTaxablePersonActingAsSuch, .inputFact "f_by_taxable_person_acting_as_such" []),
            (f.fromEconomicActivity, .inputFact "f_from_economic_activity" [])]

/-- Art. 268(4)(b) ICA exemption threshold (`EUR 10,000`), delegating to `Art268`. -/
def evalArt268IcaThresholdEurCents : Nat := RoFiscal.Articles.Art268.art268IcaThresholdEurCents

/-- Art. 278^1(1)(c) Union-wide TBE/OSS threshold (`EUR 10,000.00` = `1,000,000` euro-cents). -/
def art278_1OssThresholdEurCents : Nat := 1000000

/-- Art. 278^1(5) exact statutory RON equivalent for Romania (`46,337 lei` = `4,633,700 bani`). -/
def art278_1RoThresholdBani : Nat := 4633700

/-- Cross-border B2C TBE/distance-sales total expressed in euro-cents OR Romanian bani (`Art. 278^1(1),(5)`). -/
inductive OssTurnoverTotal where
  | eurCents (n : Nat)
  | leiBani (n : Nat)
deriving DecidableEq, Repr

def OssTurnoverTotal.withinThreshold : OssTurnoverTotal → Bool
  | .eurCents n => decide (n ≤ art278_1OssThresholdEurCents)
  | .leiBani n  => decide (n ≤ art278_1RoThresholdBani)

/-- Art. 278(1) customer status (including `Art. 278(1)(b)` VAT-registered non-taxable legal persons). -/
inductive CustomerStatus where
  | taxable
  | nonTaxableVatRegistered
  | nonTaxable
deriving DecidableEq, Repr

def CustomerStatus.isB2B : CustomerStatus → Bool
  | .taxable => true
  | .nonTaxableVatRegistered => true
  | .nonTaxable => false

inductive TransportKind where
  | landOrOther     -- Art. 278(4)(d): <= 30 continuous days
  | maritimeVessel  -- Art. 278(4)(d): <= 90 continuous days (non-pleasure vessel)
  | pleasureBoat    -- Art. 278(4)(d) <= 90 days & Art. 278(5)(g) long-term pleasure-boat exception
deriving DecidableEq, Repr

def isShortTermHire (kind : TransportKind) (continuousDays : Nat) : Bool :=
  match kind with
  | .landOrOther => decide (continuousDays ≤ 30)
  | .maritimeVessel | .pleasureBoat => decide (continuousDays ≤ 90)

/-- Art. 278^1(1)-(3),(5) TBE/OSS threshold facts (`Option` fields for honest partial-fact blocking). -/
structure OssThresholdFacts where
  establishedSingleEUState : Option Bool
  optedIntoDestination : Option Bool
  priorYearTotal : Option OssTurnoverTotal
  currentYearTotal : Option OssTurnoverTotal
deriving DecidableEq, Repr

inductive ServiceKind where
  | general
  | immovableProperty (propertyLoc : Territory)
  | passengerTransport (transportLoc : Territory)
  | restaurantCatering (physicalLoc : Territory)
  | onboardEUCatering (departureLoc : Territory)
  | vehicleHire (kind : TransportKind) (days : Nat) (disposalLoc : Territory)
      (supplierOperatingEstLoc : Option Territory := none)
      (isMaritimeVessel : Option Bool := none) -- Art. 278(4)(d),(5)(g): distinguishes maritime craft ("ambarcatiuni maritime", <= 90d) from inland-only craft (RO <= 30d vs EU Directive Art. 56(3) "vessels" <= 90d)
  | tbeElectronic (oss : OssThresholdFacts)
  | physicalEventAccess (eventLoc : Territory)
  | virtualEvent
  | intangibleConsulting
deriving DecidableEq, Repr

structure ServiceSupplyFacts where
  supplierLoc : Territory
  beneficiaryLoc : Territory
  customerStatus : Option CustomerStatus
  serviceKind : ServiceKind
deriving DecidableEq, Repr

/-- Gold place-of-supply evaluator under `Art. 278(1)-(6)` and `Art. 278^1(1)-(5)` (with EU-wide
    `Directive 2006/112/EC Art. 59c(4)` / `Art. 278^1(3)` opt-in symmetry and `Art. 278(5)(g)`
    long-term pleasure-boat exception). -/
def evalServicePlaceOfSupply (d : Day) (f : ServiceSupplyFacts) : Verdict Territory :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else
    match f.serviceKind with
    | .immovableProperty propLoc => .value propLoc
    | .passengerTransport routeLoc => .value routeLoc
    | .restaurantCatering physLoc => .value physLoc
    | .onboardEUCatering depLoc => .value depLoc
    | .physicalEventAccess evLoc => .value evLoc
    | .virtualEvent => .value f.beneficiaryLoc
    | .vehicleHire kind days dispLoc supOpEst isMaritime =>
        let evalLongTermPleasureBoat : Verdict Territory :=
          -- Art. 278(5)(g): long-term B2C hire of a pleasure boat put at customer's disposal
          -- at the supplier's operating establishment (seat / fixed establishment) is taxed
          -- at the place of disposal (`dispLoc`), whereas B2B follows Art. 278(2) (`beneficiaryLoc`).
          match f.customerStatus with
          | some cs =>
              if cs.isB2B then .value f.beneficiaryLoc
              else match supOpEst with
                | some opEst =>
                    if opEst == dispLoc then .value dispLoc else .value f.beneficiaryLoc
                | none =>
                    if dispLoc == f.beneficiaryLoc then .value f.beneficiaryLoc
                    else .blocked (.missing [fkArt278PleasureBoatEst])
          | none =>
              if dispLoc == f.beneficiaryLoc then .value f.beneficiaryLoc
              else .blocked (.missing [.historicalText 278 2, .historicalText 278 5])
        match kind with
        | .landOrOther =>
            if days ≤ 30 then .value dispLoc else .value f.beneficiaryLoc
        | .maritimeVessel =>
            if days ≤ 30 then .value dispLoc
            else if days ≤ 90 then
              match isMaritime with
              | some false =>
                  -- Inland-only non-pleasure vessel on 31..90 days: RO Art. 278(4)(d) ("ambarcatiuni maritime")
                  -- treats > 30 days as long-term (`beneficiaryLoc`), whereas EU Directive Art. 56(3) ("vessels")
                  -- treats <= 90 days as short-term (`dispLoc`). Surface `.disputed` whenever locations diverge!
                  if dispLoc == f.beneficiaryLoc then .value dispLoc
                  else .blocked (.disputed BlockId.inlandVesselShortTermReading)
              | some true | none => .value dispLoc
            else .value f.beneficiaryLoc
        | .pleasureBoat =>
            if days ≤ 30 then .value dispLoc
            else if days ≤ 90 then
              match isMaritime with
              | some true => .value dispLoc
              | some false =>
                  -- 31..90 day inland-only pleasure boat: RO Art. 278(4)(d)/(5)(g) reserves 90 days for
                  -- "ambarcatiuni maritime", whereas EU Directive Art. 56(3) uses broader "vessels".
                  -- Agree if both readings yield `dispLoc`, block missing facts if long-term cannot resolve,
                  -- otherwise emit `.blocked (.disputed BlockId.inlandVesselShortTermReading)`!
                  match evalLongTermPleasureBoat with
                  | .blocked (.missing ks) => .blocked (.missing ks)
                  | longRes =>
                      if longRes == .value dispLoc then .value dispLoc
                      else .blocked (.disputed BlockId.inlandVesselShortTermReading)
              | none =>
                  if evalLongTermPleasureBoat == .value dispLoc then .value dispLoc
                  else .blocked (.missing [fkArt278MaritimeVessel])
            else evalLongTermPleasureBoat
    | .general =>
        match f.customerStatus with
        | none => .blocked (.missing [.historicalText 278 2, .historicalText 278 3])
        | some cs => if cs.isB2B then .value f.beneficiaryLoc else .value f.supplierLoc
    | .intangibleConsulting =>
        match f.customerStatus with
        | none => .blocked (.missing [.historicalText 278 2, .historicalText 278 5])
        | some cs =>
            if cs.isB2B then .value f.beneficiaryLoc
            else if f.beneficiaryLoc == .nonEU then .value .nonEU
            else .value f.supplierLoc
    | .tbeElectronic oss =>
        match f.customerStatus with
        | none => .blocked (.missing [.historicalText 278 2, .historicalText 278 5])
        | some cs =>
            if cs.isB2B then .value f.beneficiaryLoc
            else
              let crossBorderEU : Bool :=
                f.supplierLoc.isEU && f.beneficiaryLoc.isEU && (f.supplierLoc != f.beneficiaryLoc)
              match allOfFacts
                [(some crossBorderEU, .historicalText 27801 1),
                 (oss.establishedSingleEUState, .historicalText 27801 1),
                 (oss.priorYearTotal.map OssTurnoverTotal.withinThreshold, .historicalText 27801 1),
                 (oss.currentYearTotal.map OssTurnoverTotal.withinThreshold, .historicalText 27801 1),
                 (oss.optedIntoDestination.map (!·), .historicalText 27801 3)] with
              | .value true => .value f.supplierLoc
              | .value false => .value f.beneficiaryLoc
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Universal `Art. 278(2)` B2B & `Art. 278(3)` B2C general rules, for every covered day. -/
theorem art278_general_b2b_b2c (d : Day) (hd : firstCoveredDay ≤ d)
    (sLoc bLoc : Territory) (cs : CustomerStatus) (hB2B : cs.isB2B = true) :
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, some cs, .general⟩ = .value bLoc ∧
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, some .nonTaxable, .general⟩ = .value sLoc := by
  have h : ¬ (d < firstCoveredDay) := Int.not_lt.mpr hd
  exact ⟨by simp [evalServicePlaceOfSupply, h, hB2B], by simp [evalServicePlaceOfSupply, h, CustomerStatus.isB2B]⟩

/-- Universal `Art. 278(4)` overrides: immovable property, passenger transport, restaurant/catering,
    onboard EU catering, and physical events ignore customer status completely. -/
theorem art278_4_overrides (d : Day) (hd : firstCoveredDay ≤ d)
    (sLoc bLoc loc : Territory) (ocs : Option CustomerStatus) :
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, ocs, .immovableProperty loc⟩ = .value loc ∧
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, ocs, .passengerTransport loc⟩ = .value loc ∧
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, ocs, .restaurantCatering loc⟩ = .value loc ∧
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, ocs, .onboardEUCatering loc⟩ = .value loc ∧
    evalServicePlaceOfSupply d ⟨sLoc, bLoc, ocs, .physicalEventAccess loc⟩ = .value loc := by
  have h : ¬ (d < firstCoveredDay) := Int.not_lt.mpr hd
  simp [evalServicePlaceOfSupply, h]

/-!
## 4. Chargeable Event, Cash Accounting (`TVA la încasare`), & Buyer Deferral
    (`Arts. 280–282, 297(2)-(3)`, `OUG nr. 8/2026 Art. 9`)

Remediates **Divergences 1 & 2**:
- Before `2025-01-01`: blocked as before coverage. In 2025: `4,500,000 lei` (`Art. 282(3)` lit. a) of the
  text in force until `OUG nr. 8/2026`, stored in the 2025-03-15 archive snapshot).
- Jan–Feb 2026 (`2026-01-01 .. 2026-02-28`): grounded in `OUG nr. 8/2026 Art. 9(1)-(2)` (`MO 147/2026-02-25`,
  pinned in `Corpus.BatchAProvenance` as `oug_8_2026`): `4,500,000 lei` statutory cap with `≤ 5,000,000 lei`
  non-deregistration safe harbor for taxpayers ALREADY applying cash accounting!
- `2026-03-01 .. 2026-12-31`: `5,000,000 lei` (`Art. 282(3)(a)`).
- `2027-01-01+`: `5,500,000 lei` (`Art. 282(3)(b)`).
- Enforces BOTH current-year ceiling (`Art. 282(3^1)(a), (4)(d)`) AND prior-year ceiling (`Art. 282(4)(c)`):
  - The prior-year ceiling is `cashAccountingPriorYearCapOn`: `4,500,000 lei` for a day until `2026-02-28`,
    then the ceiling "prevăzut pentru anul respectiv", so `5,000,000 lei` for a `2027` entrant and
    `5,500,000 lei` from `2028`. A new entrant needs a prior-year turnover "inferioară plafonului".
- For existing cash-accounting filers (`alreadyApplyingCash = true`) whose `currentYearTurnoverBani ≤ curCap`:
  - A recorded `crossingDate` in Jan–Feb 2026 (`2026-01-01 .. 2026-02-28`) with `evalDate.y == 2026` and
    `currentYearTurnoverBani ≤ 5,000,000 lei` is a protected crossing of the old `4.5M` ceiling under
    `OUG nr. 8/2026 Art. 9(1)-(2)` -> stays `.value .activeContinuing` (`.value true`);
  - Any other `crossingDate` while `currentYearTurnoverBani ≤ curCap` is contradictory -> `.blocked (.conflict 2825 2825)`. -/

def cashCapPreReformBani : Nat := 450000000 -- 4,500,000.00 lei (OUG 8/2026 Art. 9 pre-2026-03-01 cap)
def cashCapPostReformBani    : Nat := 500000000 -- 5,000,000.00 lei (2026-03-01..2026-12-31, Art. 282(3)(a))

/-- First day the stored text of `Art. 282(3)` governs. An earlier day is before coverage. -/
def cashCeilingFirstCoveredDay : Day := RoFiscal.Parameters.Vat.cashAccountingVatCeiling.earliest.first

/-- First day of the ceilings that `OUG nr. 8/2026` art. 6 pct. 38 wrote into `Art. 282(3)`. -/
def oug8CashCeilingStartDay : Day := ymd 2026 3 1

/-- The two caps this module names are the scheduled ceiling of `Art. 282(3)` on every covered day
    until 31 December 2026. -/
theorem cash_caps_are_the_scheduled_ceiling (d : Day) (hCovered : cashCeilingFirstCoveredDay ≤ d)
    (hBefore : d < ymd 2027 1 1) :
    RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval d =
      .value (if d < oug8CashCeilingStartDay then cashCapPreReformBani else cashCapPostReformBani) := by
  have h1 : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr hCovered
  have h6 : ¬ ymd 2027 1 1 ≤ d := Int.not_le.mpr hBefore
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Vat.cashAccountingVatCeiling, List.foldl, oug8CashCeilingStartDay,
    cashCapPreReformBani, cashCapPostReformBani, Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h2 : d < ymd 2026 3 1
  · have h3 : ¬ ymd 2026 3 1 ≤ d := Int.not_le.mpr h2
    simp [h1, h2, h3, h6]
  · have h3 : ymd 2026 3 1 ≤ d := Int.not_lt.mp h2
    simp [h1, h2, h3, h6]

/-- Current-year cash-accounting turnover cap on civil day `d`, read from the dated schedule of
    `Art. 282(3)`. In January and February 2026 a taxpayer that already applies cash accounting has the
    ceiling of `2026-03-01` (`OUG nr. 8/2026 Art. 9`). A day before the first stored day is before
    coverage. -/
def cashAccountingCurrentYearCapOn (d : Day) (alreadyApplyingCash : Bool) : Verdict Nat :=
  if d < cashCeilingFirstCoveredDay then .blocked (.beforeCoverage cashCeilingFirstCoveredDay)
  else if alreadyApplyingCash && ymd 2026 1 1 ≤ d && d < oug8CashCeilingStartDay then
    RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval oug8CashCeilingStartDay
  else RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval d

/-- The ceiling the prior calendar year's turnover is held against on day `d`. Until `2026-02-28` the text of
    `Art. 282(3)` lit. a) names it ("nu a depășit plafonul de 4.500.000 lei"), so it is the ceiling of `d`.
    From `2026-03-01` alin. (3^1) lit. a) takes "plafonul ... prevăzut pentru anul respectiv": the scheduled
    ceiling on the last day of the prior year. -/
def cashAccountingPriorYearCapOn (d : Day) : Verdict Nat :=
  if d < oug8CashCeilingStartDay then RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval d
  else RoFiscal.Parameters.Vat.cashAccountingVatCeiling.eval (ymd ((RoFiscal.Core.dayToYmd d).1 - 1) 12 31)

inductive CashAccountingEntryRoute where
  | existingRegistrantArt282_3s1a       -- Art. 282(3^1)(a) & (4)(c)-(d): existing Art. 316 registrant (prior-year + current-year cap)
  | inYearRegistrantAtRegArt282_3s1b    -- Art. 282(3^1)(b) & (4)(d): in-year Art. 316 registrant opting at registration (still subject to Art. 282(4)(c)-(d)!)
  | inYearRegistrantLaterArt282_3s1b    -- Art. 282(3^1)(b) & (4)(d): in-year Art. 316 registrant opting later in registration year (subject to Art. 282(4)(c)-(d)!)
deriving DecidableEq, Repr

inductive CashAccountingStatus where
  | ineligible
  | eligibleNewEntrant (route : CashAccountingEntryRoute)
  | activeContinuing
  | activeUntilExitDay (crossingDay : Day) (lastDayOnCashAccounting : Day)
  | exitedAfterPeriodEnd (crossingDay : Day) (lastDayOnCashAccounting : Day)
deriving DecidableEq, Repr

def CashAccountingStatus.isOnCashAccounting : CashAccountingStatus → Bool
  | .activeContinuing | .activeUntilExitDay _ _ => true
  | .eligibleNewEntrant _ | .ineligible | .exitedAfterPeriodEnd _ _ => false

structure CashAccountingEligibilityFacts where
  establishedInRomania : Bool     -- Art. 266(2)(a)
  registeredArt316 : Bool         -- Art. 316
  inSingleVatGroup : Bool         -- Art. 282(4)(a)
  alreadyApplyingCash : Bool      -- Distinguishes ongoing continuation (Art. 282(5) / OUG 8/2026 Art. 9) vs new option
  priorYearTurnoverBani : Nat     -- Art. 282(3^1)(a) & (4)(c)
  currentYearTurnoverBani : Nat   -- Art. 282(3^1)(a) & (4)(d) & (5)
  entryRoute : CashAccountingEntryRoute := .existingRegistrantArt282_3s1a
  fiscalPeriod : FiscalPeriod := .monthly
  crossingDate : Option Core.Date := none -- Art. 282(5): date when ceiling was first crossed
deriving DecidableEq, Repr

/-- Gold `TVA la încasare` status evaluator (`Art. 282(3),(3^1)(a)-(b),(4),(5)`, `HG Titlul VII pct. 26`,
    & `OUG 8/2026 Art. 9`):
    - Distinguishes initial entry (`Art. 282(3^1)(a)` vs `(3^1)(b)` in-year VAT registrant),
      mid-year threshold crossing (`crossingDate`), and the mandatory exit date at the
      **end of the fiscal period FOLLOWING the period of crossing** (`Art. 282(5)`).
    - Never drops an existing cash-accounting filer immediately to `false` on the crossing day:
      if `crossingDate` is supplied, the filer stays active through `endOfFollowingFiscalPeriod`;
      if `crossingDate` is missing while `currentYearTurnoverBani > curCap`, blocks `[fkCashCrossingDate]`! -/
def evalCashAccountingStatus (evalDate : Core.Date) (f : CashAccountingEligibilityFacts) :
    Verdict CashAccountingStatus :=
  if !evalDate.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else
    match cashAccountingCurrentYearCapOn evalDate.serial f.alreadyApplyingCash with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value curCap =>
        if !f.establishedInRomania || !f.registeredArt316 || f.inSingleVatGroup then
          .value .ineligible
        else if f.alreadyApplyingCash then
          match f.crossingDate with
          | some cross =>
              if cross.year + 1 < evalDate.year then .blocked (.outOfScope 2825)
              else if !cross.isValid then .blocked (.outOfScope BlockId.invalidDate)
              else if evalDate.serial < cross.serial then
                .blocked (.conflict 2825 2825)
              else if cross.year == evalDate.year - 1 then
                -- Prior-year rollover crossing (e.g. Dec 15, 2026 crossing evaluated in Jan/Feb 2027):
                -- check consistency against the crossing year's turnover (`priorYearTurnoverBani`)
                -- and the crossing year's ceiling (`priorCap`), per ANAF Art. 282(5) rollover rules.
                match cashAccountingPriorYearCapOn evalDate.serial with
                | .blocked b => .blocked b
                | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                | .value priorCap =>
                    if f.priorYearTurnoverBani ≤ priorCap then
                      if cross.year == 2026 && -- statutory-date: OUG nr. 8/2026 Art. 9(1)-(2)
                         ymd 2026 1 1 ≤ cross.serial &&
                         cross.serial ≤ ymd 2026 2 28 &&
                         f.priorYearTurnoverBani ≤ cashCapPostReformBani then
                        .value .activeContinuing
                      else
                        .blocked (.conflict 2825 2825)
                    else
                      let lastDay : Day := (endOfFollowingFiscalPeriod cross f.fiscalPeriod).serial
                      if evalDate.serial ≤ lastDay then
                        .value (.activeUntilExitDay cross.serial lastDay)
                      else
                        .value (.exitedAfterPeriodEnd cross.serial lastDay)
              else if f.currentYearTurnoverBani ≤ curCap then
                if evalDate.year == 2026 && -- statutory-date: OUG nr. 8/2026 Art. 9(1)-(2)
                   ymd 2026 1 1 ≤ cross.serial &&
                   cross.serial ≤ ymd 2026 2 28 &&
                   f.currentYearTurnoverBani ≤ cashCapPostReformBani then
                  -- OUG nr. 8/2026 Art. 9(1)-(2): crossing the old 4.5M ceiling in Jan–Feb 2026
                  -- without exceeding 5.0M does NOT trigger exit from the cash-accounting register.
                  .value .activeContinuing
                else
                  -- Contradictory facts: claiming an exit-triggering ceiling crossing on `cross`
                  -- while cumulative current-year turnover does not exceed the applicable ceiling.
                  .blocked (.conflict 2825 2825)
              else
                let lastDay : Day := (endOfFollowingFiscalPeriod cross f.fiscalPeriod).serial
                if evalDate.serial ≤ lastDay then
                  .value (.activeUntilExitDay cross.serial lastDay)
                else
                  .value (.exitedAfterPeriodEnd cross.serial lastDay)
          | none =>
              match cashAccountingPriorYearCapOn evalDate.serial with
              | .value priorCap =>
                  if f.priorYearTurnoverBani > priorCap || f.currentYearTurnoverBani > curCap then
                    .blocked (.missing [fkCashCrossingDate])
                  else .value .activeContinuing
              | .blocked b => .blocked b
              | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        else
          -- Art. 282(4)(c)-(d) applies BEFORE selecting ANY option under Art. 282(3^1)(a) or (3^1)(b):
          -- a taxpayer exceeding the current-year cap OR exceeding the prior-year cap is ineligible
          -- even on both Art. 282(3^1)(b) in-year Art. 316 registration routes!
          if curCap < f.currentYearTurnoverBani then
            .value .ineligible
          else
            match cashAccountingPriorYearCapOn evalDate.serial with
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
            | .value priorCap =>
                -- Art. 282(3^1)(a): a registrant that did not apply the system in the prior year needs a
                -- turnover "inferioară plafonului ... prevăzut pentru anul respectiv"; art. 282(4)(c)-(d)
                -- excludes an in-year registrant that exceeded it.
                let strict := f.entryRoute == .existingRegistrantArt282_3s1a
                .value (if f.priorYearTurnoverBani < priorCap ||
                  (!strict && f.priorYearTurnoverBani == priorCap) then .eligibleNewEntrant f.entryRoute else .ineligible)

/-- Boolean projection of `evalCashAccountingStatus`: returns `true` for eligible new entrants,
    continuing filers, and mid-year crossers still within the grace period through the end of the
    following fiscal period (`Art. 282(5)`), and `false` only when ineligible or already exited. -/
def evalCashAccountingEligible (evalDate : Core.Date) (f : CashAccountingEligibilityFacts) : Verdict Bool :=
  match evalCashAccountingStatus evalDate f with
  | .value (.eligibleNewEntrant _) => .value true
  | .value s => .value s.isOnCashAccounting
  | .blocked b => .blocked b
  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Transaction-level exclusions from `TVA la încasare` under `Art. 282(6)`. -/
structure CashAccountingOpFacts where
  supplierUsesCashAccounting : Bool
  placeInRomania : Bool
  isReverseCharge : Bool
  isExempt : Bool
  isSpecialRegime311_313 : Bool
  buyerIsAffiliated : Bool
deriving DecidableEq, Repr

def isCashAccountingAppliesToOp (f : CashAccountingOpFacts) : Bool :=
  f.supplierUsesCashAccounting && f.placeInRomania &&
  !f.isReverseCharge && !f.isExempt && !f.isSpecialRegime311_313 && !f.buyerIsAffiliated

/-- Art. 282(1)-(2) standard accrual exigibility day: earliest of chargeable event and early invoices/advances. -/
def evalAccrualChargeabilityDay (chargeableEvent : Day) (earlyDocs : List Day) : Day :=
  earlyDocs.foldl min chargeableEvent

/-- Art. 282(8) exact `Rat` VAT exigible on a gross partial or full payment (*suta mărită*):
    `grossPayment * r / (1 + r)`. -/
def evalCashAccountingPartialVat (grossPaymentBani : Bani) (r : Rate) : Rat :=
  (grossPaymentBani : Rat) * r.toRat / (1 + r.toRat)

/-- Universal `Art. 282(8)` partial-payment additivity theorem (zero penny drift in exact `Rat`!). -/
theorem art282_8_partial_payments_additive (p1 p2 : Bani) (r : Rate) :
    evalCashAccountingPartialVat p1 r + evalCashAccountingPartialVat p2 r =
      evalCashAccountingPartialVat (p1 + p2) r := by
  unfold evalCashAccountingPartialVat
  have hCast : ((p1 + p2 : Int) : Rat) = (p1 : Rat) + (p2 : Rat) := by grind
  rw [hCast]; grind

/-- Universal `Art. 282(8)` exact *suta mărită* recovery theorem for EVERY integer percentage rate `pct : Nat`:
    gross payment `base * (100 + pct)` recovers VAT `base * pct` identically! -/
theorem art282_8_exact_gross_extraction_recovery (base : Int) (pct : Nat) :
    evalCashAccountingPartialVat (base * ((100 + pct : Nat) : Int)) (pctRate pct) =
      (base : Rat) * (pct : Rat) := by
  unfold evalCashAccountingPartialVat pctRate Rate.toRat
  have hGe : (0 : Rat) ≤ (pct : Rat) := Rat.natCast_nonneg
  have hPos : (0 : Rat) < 1 + (pct : Rat) / 100 := by grind
  have hNe : 1 + (pct : Rat) / 100 ≠ 0 := by
    intro h0; rw [h0] at hPos; exact absurd hPos (by decide +kernel)
  have hNat : (((100 + pct : Nat) : Int) : Rat) = (100 : Rat) + (pct : Rat) := by
    rw [Rat.intCast_natCast, Rat.natCast_add]; rfl
  have hCast : ((base * ((100 + pct : Nat) : Int) : Int) : Rat) =
      (base : Rat) * (100 + (pct : Rat)) := by
    rw [Rat.intCast_mul, hNat]
  rw [hCast]; grind

/-- Universal `Art. 297(2)-(3)` buyer deferral & carve-out theorem. -/
theorem art297_buyer_deferral_carveouts (supCash buyCash : Bool) :
    isBuyerDeductionDeferredUntilPayment true buyCash .standardDomestic = true ∧
    isBuyerDeductionDeferredUntilPayment supCash true .standardDomestic = true ∧
    isBuyerDeductionDeferredUntilPayment supCash buyCash .ica = false ∧
    isBuyerDeductionDeferredUntilPayment supCash buyCash .importOfGoods = false ∧
    isBuyerDeductionDeferredUntilPayment supCash buyCash .reverseChargeArt307Or331 = false := by
  cases supCash <;> cases buyCash <;> decide +kernel

/-!
## 5. Taxable Base, Adjustments, Rates & Zero-Rating (`Arts. 286, 287, 291, 294`)

Remediates **Divergences 4, 5, 6**:
- `Art. 286`: combines SpecA's affiliated market-value override (`Art. 286(1)(e)`) with SpecB's explicit
  `Art. 286(4)(b)-(e)` zero-contribution invoice-item model.
- `Art. 287`: combines SpecB's exact calendar-date `Art. 287(d)` insolvency/pre-2019 & `Art. 287(f)`
  12-month anniversary + 5-year window (`ymd (s.y + 6) 1 1`) + leap-day block with strict statutory
  limb separation (`≤ 1,000 lei` requires commercial recovery measures; `> 1,000 lei` requires active
  non-abandoned judicial proceedings per `Art. 287(f)` last sentence)!
- `Art. 291`: delegates to `VatDirectiveBridge` for all 4 reclassified tracks (`19/9/5% -> 21/11%`) and
  `Legea 141/2025` / `Legea 161/2026` transitional housing, while also rejecting raw unreclassified
  `Art. 291(3)` post-`2025-08-01` as `.blocked (.unresolvedRef BlockId.repealed291_3)`!
- `Art. 294`: combines SpecA's `isNewMeansOfTransport` (`Art. 294(2)(a) pct. 1` & `(2)(b)` SME exemption!)
  and `> EUR 175` traveler luggage refund with SpecB's explicit `customerTaxableInOtherMemberState`,
  `orFact d390Correct d390DeficiencyJustified` (`Art. 294(2^1)`), and `hasJustifyingDocuments` (`Art. 294(3)`)!
-/

inductive BaseItem where
  | consideration (bani : Bani)
  | priceSubsidy (bani : Bani)
  | taxOrDuty (bani : Bani)
  | incidentalCost (bani : Bani)
  | discountAtChargeability (bani : Bani)
  | damagesOrPenalty (bani : Bani)
  | latePaymentInterest (bani : Bani)
  | returnablePackagingNoInvoice (bani : Bani)
  | paidOnBehalfOfCustomer (bani : Bani)
deriving DecidableEq, Repr

def BaseItem.contribution : BaseItem → Bani
  | .consideration b | .priceSubsidy b | .taxOrDuty b | .incidentalCost b => b
  | .discountAtChargeability b => -b
  | .damagesOrPenalty _ | .latePaymentInterest _
  | .returnablePackagingNoInvoice _ | .paidOnBehalfOfCustomer _ => 0

/-- Art. 286(1)(e) pct. 1–3 statutory conditions for affiliated-party market valuation:
    affiliation alone NEVER triggers market value when both parties have full deduction rights! -/
structure AffiliatedValuationFacts where
  marketValueBani : Bani
  buyerHasFullDeductionRight : Option Bool      -- Arts. 297, 298, 300
  supplierHasFullDeductionRight : Option Bool   -- Arts. 297, 300
  supplyIsExemptArt292 : Option Bool := some false
deriving DecidableEq, Repr

/-- Art. 286(1),(3),(4) taxable base with exact `Art. 286(1)(e)` pct. 1–3 market-value conditions:
    1. `consideration < marketValue` ∧ buyer lacks full deduction right (`Arts. 297, 298, 300`);
    2. `consideration < marketValue` ∧ supplier lacks full deduction right (`Arts. 297, 300`) ∧ supply exempt `Art. 292`;
    3. `consideration > marketValue` ∧ supplier lacks full deduction right (`Arts. 297, 300`). -/
def evalTaxableBase (chargeabilityDay : Day) (items : List BaseItem)
    (affiliated : Option AffiliatedValuationFacts := none) : Verdict Bani :=
  if chargeabilityDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else
    let consideration : Bani := (items.map BaseItem.contribution).sum
    match affiliated with
    | none => .value consideration
    | some aff =>
        let mv := aff.marketValueBani
        let cond1 : Option Bool :=
          if consideration < mv then aff.buyerHasFullDeductionRight.map (!·) else some false
        let cond2 : Option Bool :=
          if consideration < mv then
            andFact (aff.supplierHasFullDeductionRight.map (!·)) aff.supplyIsExemptArt292
          else some false
        let cond3 : Option Bool :=
          if mv < consideration then aff.supplierHasFullDeductionRight.map (!·) else some false
        match orFact cond1 (orFact cond2 cond3) with
        | some true => .value mv
        | some false => .value consideration
        | none => .blocked (.missing [fkArt286AffiliatedDeduct])

/-- Universal `Art. 286(4)(b)-(e)` invariance: penalties, late interest, returnable uninvoiced packaging,
    and pass-through disbursements NEVER affect the taxable base. -/
theorem art286_excluded_items_invariant (d : Day) (items : List BaseItem) (x : Bani) :
    evalTaxableBase d (items ++ [.damagesOrPenalty x, .latePaymentInterest x,
      .returnablePackagingNoInvoice x, .paidOnBehalfOfCustomer x]) =
      evalTaxableBase d items := by
  simp [evalTaxableBase, BaseItem.contribution, List.sum_append]

inductive InsolvencyKind where
  | reorganizationPlanConfirmed
  | bankruptcyOpened
deriving DecidableEq, Repr

structure InsolvencyFacts where
  kind : InsolvencyKind
  judgment : Core.Date
  closedBefore2019 : Option Bool
deriving DecidableEq, Repr

inductive BadDebtTermStart where
  | agreedPaymentTerm (d : Core.Date)
  | invoiceIssued (d : Core.Date)
deriving DecidableEq, Repr

def BadDebtTermStart.date : BadDebtTermStart → Core.Date
  | .agreedPaymentTerm d | .invoiceIssued d => d

def art287BadDebtIndividualThresholdBani : Nat := 100000 -- 1,000.00 lei

structure UnpaidIndividualFacts where
  termStart : BadDebtTermStart
  affiliated : Option Bool
  claimBani : Nat
  commercialMeasures : Option Bool
  activeJudicialProceedings : Option Bool -- Active & NOT abandoned before final ruling (Art. 287(f) last sentence)
deriving DecidableEq, Repr

inductive BaseReductionEvent where
  | cancelledAfterAdvanceInvoice
  | refusalOrCancellation
  | priceReductionAfterSupply
  | customerInsolvency (f : InsolvencyFacts)
  | packagingReturned
  | unpaidByIndividual (f : UnpaidIndividualFacts)
deriving DecidableEq, Repr

def fiveYearWindowEnd (y : Int) : Day := ymd (y + 6) 1 1

/-- Gold `Art. 287(a)-(f)` base reduction eligibility on `adjustmentDate`. -/
def evalArt287BaseReduction (adjustment : Core.Date) (ev : BaseReductionEvent) : Verdict Bool :=
  if !adjustment.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else if adjustment.serial < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else
    let a := adjustment.serial
    match ev with
    | .cancelledAfterAdvanceInvoice | .refusalOrCancellation
    | .priceReductionAfterSupply | .packagingReturned => .value true
    | .customerInsolvency f =>
        if !f.judgment.isValid then .blocked (.outOfScope BlockId.invalidDate)
        else
          let opened := decide (f.judgment.serial ≤ a)
          let inNormal := decide (a < fiveYearWindowEnd f.judgment.year)
          let inSpecial := decide (a < ymd 2024 1 1)
          if f.kind == .bankruptcyOpened && decide (f.judgment.serial < ymd 2019 1 1) then
            if inNormal == inSpecial then .value (opened && inNormal)
            else match f.closedBefore2019 with
              | none => .blocked (.missing [.historicalText 287 0])
              | some true => .value (opened && inNormal)
              | some false => .value (opened && inSpecial)
          else .value (opened && inNormal)
    | .unpaidByIndividual f =>
        let s := f.termStart.date
        let anniversary : Core.Date := ⟨s.year + 1, s.month, s.day⟩
        if !s.isValid then .blocked (.outOfScope BlockId.invalidDate)
        else if !anniversary.isValid then .blocked (.outOfScope BlockId.termWithoutCorrespondingDay)
        else
          -- Art. 287(f): <= 1,000 lei strictly requires proof of commercial recovery measures;
          -- > 1,000 lei strictly requires active (non-abandoned) judicial proceedings!
          let proof : Option Bool :=
            if f.claimBani ≤ art287BadDebtIndividualThresholdBani then
              f.commercialMeasures
            else
              f.activeJudicialProceedings
          let k := FactKey.historicalText 287 0
          allOfFacts [(some (decide (anniversary.serial < a)), k),
                      (some (decide (a < fiveYearWindowEnd s.year)), k),
                      (f.affiliated.map (!·), k),
                      (proof, k)]

/-- Gold `Art. 291` supply rate query: supports all 4 reclassified `VatDirectiveBridge` tracks PLUS
    an explicit `.repealedArt291_3Unreclassified` variant that reads the dated rate of `Art. 291(3)`:
    before coverage before `2025-01-01`, `5%` until `Legea nr. 141/2025` art. II pct. 43 repealed the
    paragraph on `2025-08-01`, and blocked from then on! -/
inductive SupplyRateTrack where
  | reclassified (cat : VatSupplyCategory)
  | repealedArt291_3Unreclassified
deriving DecidableEq, Repr

def evalSupplyVat (chargeableEventDay : Day) (track : SupplyRateTrack) (baseBani : Bani) : Verdict Rat :=
  match track with
  | .reclassified cat =>
      match vatRateOnVerdict cat chargeableEventDay with
      | .value r => .value (r.exactBani baseBani)
      | .blocked b => .blocked b
      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
  | .repealedArt291_3Unreclassified =>
      match RoFiscal.Parameters.Vat.secondReducedVatRate.eval chargeableEventDay with
      | .value (some rate) => .value (rate.exactBani baseBani)
      | .value none => .blocked (.unresolvedRef BlockId.repealed291_3)
      | .blocked b => .blocked b
      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Art. 291 + `Legea 141/2025 Art. III` + `Legea 161/2026` residential housing output VAT. -/
def evalHousingSupplyVat (deliveryDay : Day)
    (meetsPreAug2025Criteria hasPreAug2025AdvanceContract : Bool) (baseBani : Bani) : Verdict Rat :=
  match evalResidentialHousingRate deliveryDay meetsPreAug2025Criteria hasPreAug2025AdvanceContract with
  | .value pct => .value ((pctRate pct).exactBani baseBani)
  | .blocked b => .blocked b
  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- Export transport route under `Art. 294(1)(a)` vs `(1)(b)`:
    - `(1)(a)`: dispatched/transported outside EU by the supplier or on supplier's behalf;
    - `(1)(b)`: dispatched/transported outside EU by a buyer NOT established in Romania (or on buyer's behalf);
    - `unknown`: route omitted/unverified (blocks `.missing [fkExportTransportRoute]` instead of assuming `(1)(a)` — G09!). -/
inductive ExportTransportRoute where
  | unknown
  | supplierOrOnBehalfArt294_1a
  | buyerOrOnBehalfArt294_1b (buyerEstablishedOutsideRO : Option Bool)
deriving DecidableEq, Repr

/-- Art. 294(1)(a)-(b) & (3) export zero-rating facts (no fact-asserting defaults — G09!). -/
structure ExportFacts where
  destination : Territory
  isPrivatePleasureTransportEquipmentByBuyer : Bool
  hasExportTransportProof : Option Bool := none
  hasJustifyingDocuments : Option Bool := none
  transportRoute : ExportTransportRoute := .unknown
deriving DecidableEq, Repr

def evalExportZeroRate (d : Day) (f : ExportFacts) : Verdict Bool :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if f.destination != .nonEU then
    .value false
  else if f.isPrivatePleasureTransportEquipmentByBuyer then
    .value false
  else match f.transportRoute with
    | .unknown =>
        allOfFacts [(none, fkExportTransportRoute),
                    (f.hasExportTransportProof, fkExportTransportProof),
                    (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
    | .supplierOrOnBehalfArt294_1a =>
        allOfFacts [(f.hasExportTransportProof, fkExportTransportProof),
                    (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
    | .buyerOrOnBehalfArt294_1b buyerOutsideRO =>
        allOfFacts [(buyerOutsideRO, fkExportBuyerOutsideRO),
                    (f.hasExportTransportProof, fkExportTransportProof),
                    (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]

/-- Art. 294(1)(b)(i)-(iii) non-EU traveler luggage refund (`> EUR 175`). -/
def travelerLuggageExportThresholdEurCents : Nat := 17500

def isTravelerLuggageZeroRateEligible (travelerIsNonEU exportedWithinThreeMonths : Bool)
    (grossValueEurCents : Nat) (hasValidatedInvoiceProof : Bool) : Bool :=
  travelerIsNonEU && exportedWithinThreeMonths &&
  decide (travelerLuggageExportThresholdEurCents < grossValueEurCents) &&
  hasValidatedInvoiceProof

/-- Art. 294(2)(a)-(c), (2^1), (3) intra-Community supply (`LIC`) zero-rating facts:
    - `(2)(a)` + `(2^1)`: communicated valid buyer VIES ID for a taxable person OR non-taxable legal person
      (applies ALSO to new means of transport when buyer communicates a valid VIES ID, while `(2)(a) pct. 1`
      preserves SME eligibility for new transport!);
    - `(2)(b)`: new means of transport WITHOUT a communicated valid buyer VIES ID (no D390 `(2^1)` bar);
    - `(2)(c)`: qualifying excise goods transported under Title VIII excise rules (`Arts. 407, 408` or
      `370, 371, 375`) to a taxable person OR non-taxable legal person (`customerIsNonTaxableLegalPerson`)
      WITHOUT a communicated valid buyer VIES ID!
    `customerIsNonTaxableLegalPerson` defaults to `some false` so `customerTaxableInOtherMemberState = some false`
    alone represents an ordinary private individual while `some true` represents a non-taxable legal person
    and `none` explicitly marks legal-person status as unknown. -/
structure LicFacts where
  destination : Territory
  isNewMeansOfTransport : Bool
  customerTaxableInOtherMemberState : Option Bool
  supplierIsArt310SmallEnterprise : Bool
  isMarginSchemeArt312 : Bool
  hasTransportProof : Option Bool
  hasValidBuyerViesId : Option Bool
  d390Correct : Option Bool
  d390DeficiencyJustified : Option Bool
  hasJustifyingDocuments : Option Bool
  isExciseGoods : Bool
  exciseTransportUnderTitleVIII : Option Bool := none
  customerIsNonTaxableLegalPerson : Option Bool := some false
deriving DecidableEq, Repr

def evalLicZeroRate (d : Day) (f : LicFacts) : Verdict Bool :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else
    let destOtherEU := match f.destination with | .otherEU _ => true | _ => false
    if !destOtherEU || f.isMarginSchemeArt312 then
      .value false
    else
      let buyerQualifyingEntity : Option Bool :=
        orFact f.customerTaxableInOtherMemberState f.customerIsNonTaxableLegalPerson
      let route2a : Verdict Bool :=
        if f.supplierIsArt310SmallEnterprise && !f.isNewMeansOfTransport then .value false
        else
          allOfFacts [(buyerQualifyingEntity, fkLicBuyerTaxable),
                      (f.hasTransportProof, fkLicTransportProof),
                      (f.hasValidBuyerViesId, fkLicViesVatId),
                      (orFact f.d390Correct f.d390DeficiencyJustified, fkLicD390Proof),
                      (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
      if f.isNewMeansOfTransport then
        let route2b : Verdict Bool :=
          allOfFacts [(f.hasTransportProof, fkLicTransportProof),
                      (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
        match f.hasValidBuyerViesId with
        | some true =>
            -- Communicated valid buyer VIES ID -> governed by Art. 294(2)(a) + (2^1) (incl. D390 check!)
            route2a
        | some false =>
            -- No communicated valid buyer VIES ID -> governed by Art. 294(2)(b)
            route2b
        | none =>
            -- Private consumer (neither taxable nor non-taxable legal person) cannot hold a (2)(a) buyer
            -- VIES ID -> unambiguously (2)(b); otherwise agree if (2)(a) with VIES=true matches (2)(b),
            -- else block missing VIES ID!
            if buyerQualifyingEntity == some false then route2b
            else
              let route2aAssumingId :=
                allOfFacts [(buyerQualifyingEntity, fkLicBuyerTaxable),
                            (f.hasTransportProof, fkLicTransportProof),
                            (orFact f.d390Correct f.d390DeficiencyJustified, fkLicD390Proof),
                            (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
              if route2aAssumingId == route2b then route2b
              else .blocked (.missing [fkLicViesVatId])
      else if f.supplierIsArt310SmallEnterprise then
        .value false
      else if f.isExciseGoods then
        let route2c : Verdict Bool :=
          allOfFacts [(buyerQualifyingEntity, fkLicBuyerTaxable),
                      (f.exciseTransportUnderTitleVIII, fkLicExciseTransportRules),
                      (f.hasTransportProof, fkLicTransportProof),
                      (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
        match f.hasValidBuyerViesId with
        | some true => route2a
        | some false => route2c
        | none =>
            let route2aAssumingId :=
              allOfFacts [(buyerQualifyingEntity, fkLicBuyerTaxable),
                          (f.hasTransportProof, fkLicTransportProof),
                          (orFact f.d390Correct f.d390DeficiencyJustified, fkLicD390Proof),
                          (f.hasJustifyingDocuments, fkArt294JustifyingDocs)]
            if route2aAssumingId == route2c then route2c
            else .blocked (.missing [fkLicViesVatId])
      else
        route2a

/-- Universal `Art. 294` zero-rating evidence-blocking theorem:
    - Non-EU export with unknown transport proof ALWAYS blocks `[fkExportTransportProof]`;
    - Standard LIC with unknown VIES ID ALWAYS blocks `[fkLicViesVatId]`;
    - Standard LIC with incorrect D390 and unknown justification ALWAYS blocks `[fkLicD390Proof]`. -/
theorem art294_zero_rating_evidence_blocking (d : Day) (hd : firstCoveredDay ≤ d) (ms : Nat) :
    evalExportZeroRate d { destination := .nonEU, isPrivatePleasureTransportEquipmentByBuyer := false,
                           hasExportTransportProof := none, hasJustifyingDocuments := some true,
                           transportRoute := .supplierOrOnBehalfArt294_1a } =
      .blocked (.missing [fkExportTransportProof]) ∧
    evalLicZeroRate d { destination := .otherEU ms, isNewMeansOfTransport := false,
                        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
                        isMarginSchemeArt312 := false, hasTransportProof := some true,
                        hasValidBuyerViesId := none, d390Correct := some true,
                        d390DeficiencyJustified := none, hasJustifyingDocuments := some true , isExciseGoods := false } =
      .blocked (.missing [fkLicViesVatId]) ∧
    evalLicZeroRate d { destination := .otherEU ms, isNewMeansOfTransport := false,
                        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
                        isMarginSchemeArt312 := false, hasTransportProof := some true,
                        hasValidBuyerViesId := some true, d390Correct := some false,
                        d390DeficiencyJustified := none, hasJustifyingDocuments := some true , isExciseGoods := false } =
      .blocked (.missing [fkLicD390Proof]) := by
  have h1 : ¬ (d < firstCoveredDay) := Int.not_lt.mpr hd
  simp [evalExportZeroRate, evalLicZeroRate, allOfFacts, orFact, dedupKeys, dedupKeysFrom, h1]

/-!
## 6. Input VAT Deduction, Formal Invoice, 50% Vehicle Cap & Mixed Pro-Rata
    (`Arts. 297, 298, 299, 300`)

Vehicle deduction types and evaluators (`InputAllocation`, `VehicleException`, `VehicleVatFacts`,
`isVehicleExemptFrom50PctCap`, `evalVehicleInputVat`, `isVehicleNeedsAgent3bSlot`, and
`evalAgentFleetVehicleInputVat`) are owned by `RoFiscal.Articles.Art298`.
-/

/-- Kernel-verified regression examples for symmetric repeated-vehicle fleets (`Art. 298(3)(b)`):
    verifies four concrete 7-row vehicle-17 patterns (`all absent`, `first known 1`, `last known 1` -> `700 lei`,
    and `7 all-capped` -> `350 lei`) without search exhaustion. -/
theorem art298_fleet_seven_repeated_vehicle_exact :
    let d := ymd 2026 6 15
    let v17 (capped : Bool) : VehicleVatFacts := {
      vehicleId := 17, inputVatBani := 10000, maxAuthorizedMassKg := 3500, seatCountInclDriver := 9,
      exception := .salesPurchasingAgent, documentHeldArt299 := some true, proRataPct := some 100,
      exclusiveBusinessUse := some false, agentAlreadyHasExemptVehicle := some capped,
      isExemptNoDeductActivity := false
    }
    let rowNone : Option Nat × VehicleVatFacts := (none, v17 false)
    let rowA1 : Option Nat × VehicleVatFacts := (some 1, v17 false)
    let rowCap : Option Nat × VehicleVatFacts := (none, v17 true)
    evalAgentFleetVehicleInputVat d [rowNone, rowNone, rowNone, rowNone, rowNone, rowNone, rowNone] = .value 70000 ∧
    evalAgentFleetVehicleInputVat d [rowA1, rowNone, rowNone, rowNone, rowNone, rowNone, rowNone] = .value 70000 ∧
    evalAgentFleetVehicleInputVat d [rowNone, rowNone, rowNone, rowNone, rowNone, rowNone, rowA1] = .value 70000 ∧
    evalAgentFleetVehicleInputVat d [rowCap, rowCap, rowCap, rowCap, rowCap, rowCap, rowCap] = .value 35000 := by
  decide +kernel

/-- Kernel-verified regression proofs for proper-subset split disturbance and resolved already-capped groups:
    1. `[(1,17,100,none),(1,18,100,none),(none,17,50,false),(none,17,100,none)]` blocks `29804` because assigning
       `(2,1)` disturbs agent 1's 17/18 tie (yielding `250` vs `300`), while making both unassigned rows explicit
       `false` yields `300` invariantly;
    2. `[(1,17,100,none),(1,17,100,true),(none,17,100,true)]` resolves car 17 as already capped on agent 1 and
       certifies `150` (and `350` for 7 rows), while the genuine two-row clash `[(1,17,100,none),(none,17,100,true)]`
       still blocks `29804`. -/
theorem art298_fleet_split_and_resolved_cap_exact :
    let d := ymd 2026 6 15
    let mkCar (vid : Nat) (vat : Bani) (flag : Option Bool) : VehicleVatFacts := {
      vehicleId := vid, inputVatBani := vat, maxAuthorizedMassKg := 3500, seatCountInclDriver := 9,
      exception := .salesPurchasingAgent, documentHeldArt299 := some true, proRataPct := some 100,
      exclusiveBusinessUse := some false, agentAlreadyHasExemptVehicle := flag,
      isExemptNoDeductActivity := false
    }
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 none), (some 1, mkCar 18 10000 none),
       (none, mkCar 17 5000 (some false)), (none, mkCar 17 10000 none)] =
      .blocked (.missing [fkArt298AgentSingleVehicle]) ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 none), (some 1, mkCar 18 10000 none),
       (none, mkCar 17 5000 (some false)), (none, mkCar 17 10000 (some false))] =
      .value 30000 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 none), (some 1, mkCar 17 10000 (some true)),
       (none, mkCar 17 10000 (some true))] =
      .value 15000 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 none), (some 1, mkCar 17 10000 none),
       (some 1, mkCar 17 10000 none), (some 1, mkCar 17 10000 none),
       (some 1, mkCar 17 10000 none), (some 1, mkCar 17 10000 (some true)),
       (none, mkCar 17 10000 (some true))] =
      .value 35000 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 none), (none, mkCar 17 10000 (some true))] =
      .blocked (.missing [fkArt298AgentSingleVehicle]) := by
  decide +kernel

/-- Kernel-verified regression proofs for retaining common conditional `ask` verdicts across agent assignments:
    1. `[(1,17,100,false,none),(1,18,200,none,none),(none,19,100,false,true)]` preserves
       `ask(exclusiveBusinessUse 18, value 350, missing 29804)` (both single-invoice and split-18 two-100 variants);
    2. Replacing row 3 with `(none,17,200,false,none)` leaves mixed totals unequal either way (100 vs 200 or 300 vs 200)
       and preserves `ask(exclusiveBusinessUse 18, value 500, missing 29804)` (both single and split-18 variants);
    3. Replacing row 3 with `(none,17,100,false,none)` creates a 200/200 tie on agent 1 (value 300) while a fresh ID
       leaves the mixed branch unresolved, so it genuinely blocks on `missing 29804` (both single and split-18 variants). -/
theorem art298_fleet_common_conditional_ask_exact :
    let d := ymd 2026 6 15
    let mkCar (vid : Nat) (vat : Bani) (excl flag : Option Bool) : VehicleVatFacts := {
      vehicleId := vid, inputVatBani := vat, maxAuthorizedMassKg := 3500, seatCountInclDriver := 9,
      exception := .salesPurchasingAgent, documentHeldArt299 := some true, proRataPct := some 100,
      exclusiveBusinessUse := excl, agentAlreadyHasExemptVehicle := flag,
      isExemptNoDeductActivity := false
    }
    let ask350 : Verdict Rat :=
      .ask (.exclusiveBusinessUse 18) (.value 35000) (.blocked (.missing [fkArt298AgentSingleVehicle]))
    let ask500 : Verdict Rat :=
      .ask (.exclusiveBusinessUse 18) (.value 50000) (.blocked (.missing [fkArt298AgentSingleVehicle]))
    let miss : Verdict Rat := .blocked (.missing [fkArt298AgentSingleVehicle])
    -- Single-invoice vehicle 18 (200 lei)
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (none, mkCar 19 10000 (some false) (some true))] = ask350 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (none, mkCar 17 20000 (some false) none)] = ask500 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (none, mkCar 17 10000 (some false) none)] = miss ∧
    -- Split-invoice vehicle 18 (two 100 lei invoices)
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 10000 none none),
       (some 1, mkCar 18 10000 none none), (none, mkCar 19 10000 (some false) (some true))] = ask350 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 10000 none none),
       (some 1, mkCar 18 10000 none none), (none, mkCar 17 20000 (some false) none)] = ask500 ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 10000 none none),
       (some 1, mkCar 18 10000 none none), (none, mkCar 17 10000 (some false) none)] = miss := by
  decide +kernel

/-- Kernel-verified regression proofs for consistent conflict precedence and agent-ID renaming invariance
    across completed and partial fleets (`Art. 298(3)(b)`):
    1. Disjoint 4-vehicle swap: Agent 1 missing (17/100, 18/200) + Agent 2 conflict (19/100, 20/100) returns
       `conflict 2983 2983` under BOTH agent-ID orderings and with an extra capped 21/100 row (assigned or unassigned);
    2. 6-row shared-vehicle partial vs completed fleets: unassigned row 6 returns `missing 29804`, assigning row 6
       to agent 3 returns `ask(18, 800, conflict 2983 2983)` identically when swapping IDs 1 and 3 (`id-3-3` vs `id-1-1`),
       and assigning row 6 to a fresh agent (0 or 4) returns `ask(18, 800, missing 29804)`;
    3. 5-row conditional precedence variant (`precedence-1-*`): returns `ask(18, 550, conflict 2983 2983)` under both ID swaps. -/
theorem art298_fleet_conflict_precedence_and_id_renaming :
    let d := ymd 2026 6 15
    let mkCar (vid : Nat) (vat : Bani) (excl flag : Option Bool) : VehicleVatFacts := {
      vehicleId := vid, inputVatBani := vat, maxAuthorizedMassKg := 3500, seatCountInclDriver := 9,
      exception := .salesPurchasingAgent, documentHeldArt299 := some true, proRataPct := some 100,
      exclusiveBusinessUse := excl, agentAlreadyHasExemptVehicle := flag,
      isExemptNoDeductActivity := false
    }
    let conf : Verdict Rat := .blocked (.conflict 2983 2983)
    let miss : Verdict Rat := .blocked (.missing [fkArt298AgentSingleVehicle])
    let ask800Conf : Verdict Rat := .ask (.exclusiveBusinessUse 18) (.value 80000) conf
    let ask800Miss : Verdict Rat := .ask (.exclusiveBusinessUse 18) (.value 80000) miss
    let ask550Conf : Verdict Rat := .ask (.exclusiveBusinessUse 18) (.value 55000) conf
    -- 1. Disjoint 4-vehicle swap + optional capped 21/100 (unassigned & assigned)
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 (some false) none),
       (some 2, mkCar 19 10000 (some false) (some false)), (some 2, mkCar 20 10000 (some false) (some false))] = conf ∧
    evalAgentFleetVehicleInputVat d
      [(some 2, mkCar 17 10000 (some false) none), (some 2, mkCar 18 20000 (some false) none),
       (some 1, mkCar 19 10000 (some false) (some false)), (some 1, mkCar 20 10000 (some false) (some false))] = conf ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 (some false) none),
       (some 2, mkCar 19 10000 (some false) (some false)), (some 2, mkCar 20 10000 (some false) (some false)),
       (none, mkCar 21 10000 (some false) (some true))] = conf ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 (some false) none),
       (some 2, mkCar 19 10000 (some false) (some false)), (some 2, mkCar 20 10000 (some false) (some false)),
       (some 3, mkCar 21 10000 (some false) (some true))] = conf ∧
    -- 2. 6-row partial vs completed + positive-ID swap (id-3-3 vs id-1-1)
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (some 2, mkCar 17 10000 (some false) none), (some 2, mkCar 18 20000 none none),
       (some 3, mkCar 18 10000 none (some false)), (none, mkCar 17 10000 (some false) (some false))] = miss ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (some 2, mkCar 17 10000 (some false) none), (some 2, mkCar 18 20000 none none),
       (some 3, mkCar 18 10000 none (some false)), (some 3, mkCar 17 10000 (some false) (some false))] = ask800Conf ∧
    evalAgentFleetVehicleInputVat d
      [(some 3, mkCar 17 10000 (some false) none), (some 3, mkCar 18 20000 none none),
       (some 2, mkCar 17 10000 (some false) none), (some 2, mkCar 18 20000 none none),
       (some 1, mkCar 18 10000 none (some false)), (some 1, mkCar 17 10000 (some false) (some false))] = ask800Conf ∧
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (some 2, mkCar 17 10000 (some false) none), (some 2, mkCar 18 20000 none none),
       (some 3, mkCar 18 10000 none (some false)), (some 4, mkCar 17 10000 (some false) (some false))] = ask800Miss ∧
    -- 3. 5-row conditional precedence variant (550 on yes, conflict on no under both ID orders)
    evalAgentFleetVehicleInputVat d
      [(some 1, mkCar 17 10000 (some false) none), (some 1, mkCar 18 20000 none none),
       (some 2, mkCar 18 10000 none (some false)), (some 2, mkCar 19 10000 (some false) (some false)),
       (some 3, mkCar 20 10000 (some false) (some true))] = ask550Conf ∧
    evalAgentFleetVehicleInputVat d
      [(some 2, mkCar 17 10000 (some false) none), (some 2, mkCar 18 20000 none none),
       (some 1, mkCar 18 10000 none (some false)), (some 1, mkCar 19 10000 (some false) (some false)),
       (some 3, mkCar 20 10000 (some false) (some true))] = ask550Conf := by
  decide +kernel

/-- Kernel-verified regression proofs for linear-time factoring of independent constant agents in completed fleets:
    1. 12 independent agents (`agent = vehicle = 1..12`, `100 lei` each, omitted `exclusiveBusinessUse`) -> `1,200 lei`;
    2. 10 independent agents (`1..10`) + 1 unresolved 2-vehicle agent (`11`: car 11 `100 lei` mixed, car 12 `200 lei` unknown use)
       -> `ask(exclusiveBusinessUse 12, value 1,300 lei, missing 29804)`;
    3. 10 independent agents (`1..10`) + 1 missing agent (`11`) + 1 conditional-conflict agent (`12`, car 13 unknown use)
       -> `ask(exclusiveBusinessUse 13, missing 29804, conflict 2983 2983)`. -/
theorem art298_fleet_twelve_independent_and_companion_ask :
    let d := ymd 2026 6 15
    let mkCar (vid : Nat) (vat : Bani) (excl flag : Option Bool) : VehicleVatFacts := {
      vehicleId := vid, inputVatBani := vat, maxAuthorizedMassKg := 3500, seatCountInclDriver := 9,
      exception := .salesPurchasingAgent, documentHeldArt299 := some true, proRataPct := some 100,
      exclusiveBusinessUse := excl, agentAlreadyHasExemptVehicle := flag,
      isExemptNoDeductActivity := false
    }
    let indep10 : List (Option Nat × VehicleVatFacts) :=
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun i => (some i, mkCar i 10000 none (some false)))
    let indep12 : List (Option Nat × VehicleVatFacts) :=
      indep10 ++ [(some 11, mkCar 11 10000 none (some false)), (some 12, mkCar 12 10000 none (some false))]
    let withSingleAsk : List (Option Nat × VehicleVatFacts) :=
      indep10 ++ [(some 11, mkCar 11 10000 (some false) none), (some 11, mkCar 12 20000 none none)]
    let withMissingAndCondConflict : List (Option Nat × VehicleVatFacts) :=
      indep10 ++
      [(some 11, mkCar 11 10000 (some false) none), (some 11, mkCar 12 20000 (some false) none),
       (some 12, mkCar 13 10000 none (some false)), (some 12, mkCar 14 10000 (some false) (some false))]
    evalAgentFleetVehicleInputVat d indep12 = .value 120000 ∧
    evalAgentFleetVehicleInputVat d withSingleAsk =
      .ask (.exclusiveBusinessUse 12) (.value 130000) (.blocked (.missing [fkArt298AgentSingleVehicle])) ∧
    evalAgentFleetVehicleInputVat d withMissingAndCondConflict =
      .ask (.exclusiveBusinessUse 13)
        (.blocked (.missing [fkArt298AgentSingleVehicle])) (.blocked (.conflict 2983 2983)) := by
  decide +kernel

/-- Universal `Art. 298` 50% vehicle cap bounds theorem: for EVERY day, EVERY vehicle (including any
    general pro-rata `0..100%` or wholly exempt activity), and EVERY non-negative `inputVatBani ≥ 0`,
    every leaf value `r` of `evalVehicleInputVat` satisfies `0 ≤ r ≤ inputVat`! -/
theorem art298_vehicle_cap_bounds (d : Day) (f : VehicleVatFacts)
    (hNonNeg : (0 : Bani) ≤ f.inputVatBani) :
    EveryValue (fun r => (0 : Rat) ≤ r ∧ r ≤ (f.inputVatBani : Rat)) (evalVehicleInputVat d f) := by
  have hx : (0 : Rat) ≤ (f.inputVatBani : Rat) := by exact_mod_cast hNonNeg
  have hPctBounds : ∀ pct : Nat, pct ≤ 100 →
      (0 : Rat) ≤ (f.inputVatBani : Rat) * (pct : Rat) / 100 ∧
      (f.inputVatBani : Rat) * (pct : Rat) / 100 ≤ (f.inputVatBani : Rat) := by
    intro pct hp
    have hp0 : (0 : Rat) ≤ (pct : Rat) := Rat.natCast_nonneg
    have hp100 : (pct : Rat) ≤ 100 := by exact_mod_cast hp
    have hmul0 : (0 : Rat) ≤ (f.inputVatBani : Rat) * (pct : Rat) := Rat.mul_nonneg hx hp0
    have hmul100 : (f.inputVatBani : Rat) * (pct : Rat) ≤ (f.inputVatBani : Rat) * 100 := by
      have hdiff : (0 : Rat) ≤ (f.inputVatBani : Rat) * (100 - (pct : Rat)) :=
        Rat.mul_nonneg hx (by grind)
      grind
    constructor <;> grind
  unfold evalVehicleInputVat
  split
  · trivial
  · cases hdoc : f.documentHeldArt299 with
    | none => trivial
    | some b =>
      cases b
      · exact ⟨Rat.le_refl, hx⟩
      · dsimp only
        split
        · exact ⟨Rat.le_refl, hx⟩
        · cases hpr : f.proRataPct with
          | none => trivial
          | some pct =>
            dsimp only
            by_cases hgt : 100 < pct
            · simp only [hgt, ↓reduceIte]; trivial
            · by_cases hzero : (f.inputVatBani == 0 || pct == 0) = true
              · simp only [hgt, hzero, ↓reduceIte]; exact ⟨Rat.le_refl, hx⟩
              · have hp : pct ≤ 100 := by omega
                have hfull := hPctBounds pct hp
                have hhalf : (0 : Rat) ≤ ((f.inputVatBani : Rat) * (pct : Rat) / 100) / 2 ∧
                    ((f.inputVatBani : Rat) * (pct : Rat) / 100) / 2 ≤ (f.inputVatBani : Rat) := by
                  constructor <;> grind
                have hOrd : EveryValue (fun r => (0 : Rat) ≤ r ∧ r ≤ (f.inputVatBani : Rat))
                    (match f.exclusiveBusinessUse with
                     | some true => .value ((f.inputVatBani : Rat) * (pct : Rat) / 100)
                     | some false => .value (((f.inputVatBani : Rat) * (pct : Rat) / 100) / 2)
                     | none => Verdict.collapse (.ask (.exclusiveBusinessUse f.vehicleId)
                         (.value ((f.inputVatBani : Rat) * (pct : Rat) / 100))
                         (.value (((f.inputVatBani : Rat) * (pct : Rat) / 100) / 2)))) := by
                  cases f.exclusiveBusinessUse with
                  | some u =>
                    cases u
                    · exact hhalf
                    · exact hfull
                  | none =>
                    simp only [Verdict.collapse]
                    split
                    · exact hfull
                    · exact ⟨hfull, hhalf⟩
                simp only [hgt, hzero, Bool.false_eq_true, ↓reduceIte]
                split
                · exact hfull
                · cases f.exception with
                  | emergencySecurityCourier =>
                    cases f.exclusiveBusinessUse with
                    | none => trivial
                    | some u =>
                      cases u
                      · exact hhalf
                      · exact hfull
                  | salesPurchasingAgent =>
                    dsimp only
                    split
                    · exact hfull
                    · cases f.agentAlreadyHasExemptVehicle with
                      | none => trivial
                      | some a =>
                        cases a
                        · exact hfull
                        · exact hOrd
                  | paidPassengerTaxi | paidServiceDrivingSchool | rentalOrLeasing | goodsForResale =>
                    exact hfull
                  | none => exact hOrd

/-- Art. 300(6),(8) exact ceiling pro-rata percentage (`0..100`), delegating to `Art300.ceilProRataPct300`. -/
def proRataCeilPct (deductibleTurnoverBani exemptNoDeductBani : Nat) : Option Nat :=
  RoFiscal.Articles.Art300.ceilProRataPct300 deductibleTurnoverBani (deductibleTurnoverBani + exemptNoDeductBani)

def evalProRataPct (d : Day) (deductibleTurnoverBani exemptNoDeductBani : Nat) : Verdict Nat :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else match proRataCeilPct deductibleTurnoverBani exemptNoDeductBani with
    | some p => .value p
    | none => .blocked (.missing [fkProRataZeroTurnover])

def applyProRataVat (inputVatBani : Bani) (proRataPct : Nat) : Rat :=
  (inputVatBani : Rat) * (proRataPct : Rat) / 100

def evalProRataYearEndRegularization (totalMixedInputVatBani : Bani) (provisionalPct definitivePct : Nat) : Rat :=
  applyProRataVat totalMixedInputVatBani definitivePct - applyProRataVat totalMixedInputVatBani provisionalPct

/-- Gold `Art. 297(4),(7)` + `Art. 299(1)` + `Art. 300(3)-(5)` general input VAT evaluator. -/
def evalGeneralInputVat (d : Day) (alloc : InputAllocation) (inputVatBani : Bani)
    (documentHeldArt299 : Option Bool) (deductibleTurnoverBani exemptNoDeductBani : Nat) : Verdict Rat :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  -- `Art. 300(4)` and `Art. 297(7)(a)-(b)`: this tax "nu se deduce" or is "nu sunt deductibile", so no
  -- document is needed to answer zero. None of these texts changed in 2025.
  else if alloc == .exemptNoDeductArt292 || alloc == .nonDeductAlcoholTobacco ||
      alloc == .passThroughDisbursement then .value 0
  else if d < ymd 2025 9 1 then .blocked (.missing [.historicalText 297 4]) -- statutory-date: OG nr. 22/2025 Art. I pct. 8, Art. II
  else match documentHeldArt299 with
    | none => .blocked (.missing [fkArt299InvoiceDoc])
    | some false => .value 0
    | some true =>
        match alloc with
        | .taxableOrZeroRated => .value (inputVatBani : Rat)
        | .exemptNoDeductArt292 | .nonDeductAlcoholTobacco | .passThroughDisbursement => .value 0
        | .mixedUseProRata =>
            match evalProRataPct d deductibleTurnoverBani exemptNoDeductBani with
            | .value pct => .value (applyProRataVat inputVatBani pct)
            | .blocked b => .blocked b
            | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))

/-- **Universal `Art. 300(8)` Pro-Rata Ceiling Exact Bounds Theorem**:
    For EVERY non-zero total turnover `den = num + ex > 0`, the computed whole percentage `p`:
    1. `p ≤ 100`,
    2. `100 * num ≤ p * den` (never understates the ratio), AND
    3. `0 < p → (p - 1) * den < 100 * num` (exact ceiling — least such integer!). -/
theorem art300_8_proRata_exact_ceiling (num ex : Nat) (hPos : 0 < num + ex) :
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
  · have hLe : 100 * num + den - 1 < 101 * den := by
      have h100 : 100 * num ≤ 100 * den := Nat.mul_le_mul_left 100 hNumLeDen
      omega
    have hMul : den * p < den * 101 := by
      have : 101 * den = den * 101 := Nat.mul_comm 101 den
      omega
    have hLt101 : p < 101 := Nat.lt_of_mul_lt_mul_left hMul
    omega
  · omega
  · intro hp
    have hSub : (p - 1) * den + den = p * den := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp
      calc (p - 1) * den + den = (p - 1) * den + 1 * den := by rw [Nat.one_mul]
        _ = (p - 1 + 1) * den := by rw [← Nat.add_mul]
        _ = p * den := by rw [this]
    omega

/-!
## 7. Capital Goods Adjustment (`Art. 305` & `Art. 300(15)`)

Remediates **Divergence 8**:
- `isCapitalGoodModernization` requires `0 < postModTotalBani ∧ postModTotalBani ≤ modValueBani * 5`
  (prevents SpecB's `0/0` false-positive 20-year classification!).
- Supports BOTH negative clawback (`< 0`) AND `Art. 305(4)(c)` positive recovery (`> 0`) capped at
  output VAT collected on a taxable sale (`saleCollectedVatCap`).
- Blocks an adjustment event before coverage.
-/

inductive CapitalGoodKind where
  | movable5Yr
  | immovable20Yr
  | immovableModernization (modernizationValueBani postModernizationTotalBani : Nat)
deriving DecidableEq, Repr

def isCapitalGoodModernization (modValueBani postModTotalBani : Nat) : Bool :=
  decide (0 < postModTotalBani) && decide (postModTotalBani ≤ modValueBani * 5)

def capitalGoodPeriodYears : CapitalGoodKind → Nat
  | .movable5Yr => 5
  | .immovable20Yr => 20
  | .immovableModernization modVal postTotal =>
      if isCapitalGoodModernization modVal postTotal then 20 else 0

def remainingAdjustmentYears (startYear eventYear periodYears : Nat) : Nat :=
  if eventYear < startYear then 0
  else
    let elapsed := eventYear - startYear
    if periodYears ≤ elapsed then 0
    else periodYears - elapsed

inductive CapitalAdjDirection where
  | negativeClawback
  | positiveRecovery
deriving DecidableEq, Repr

def capitalGoodLumpSumAdjustment (kind : CapitalGoodKind) (startYear eventYear : Nat)
    (initialVatBani : Bani) (direction : CapitalAdjDirection)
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
        | some cap => RatUtil.minRat raw cap

def evalCapitalGoodLumpSumAdjustment (eventDate : Core.Date) (kind : CapitalGoodKind)
    (startYear : Nat) (initialVatBani : Bani) (direction : CapitalAdjDirection)
    (saleCollectedVatCap : Option Rat := none) (isTaxableSale : Bool := false) : Verdict Rat :=
  if !eventDate.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else if eventDate.serial < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if eventDate.year < 0 then .value 0
  else
    match saleCollectedVatCap with
    | some cap =>
        if cap < 0 then .blocked (.conflict 30504 30505)
        else
          let n := capitalGoodPeriodYears kind
          let rem := remainingAdjustmentYears startYear eventDate.year.toNat n
          if n == 0 || rem == 0 then .value 0
          else .value (applyArt305DeMinimis eventDate.serial
                (capitalGoodLumpSumAdjustment kind startYear eventDate.year.toNat
                  initialVatBani direction (some cap)))
    | none =>
        let n := capitalGoodPeriodYears kind
        let rem := remainingAdjustmentYears startYear eventDate.year.toNat n
        if n == 0 || rem == 0 then .value 0
        else if direction == .positiveRecovery && isTaxableSale && initialVatBani == 0 then .value 0
        else if direction == .positiveRecovery && isTaxableSale then
          -- Art. 305(4)(c) second sentence: on a taxable sale within the adjustment period with
          -- positive undeducted VAT, positive adjustment is mandatorily capped at output VAT collected.
          .blocked (.missing [fkArt305SaleOutputVat])
        else .value (applyArt305DeMinimis eventDate.serial
              (capitalGoodLumpSumAdjustment kind startYear eventDate.year.toNat
                initialVatBani direction none))

def capitalGoodSingleYearAdjustment (kind : CapitalGoodKind) (startYear eventYear : Nat)
    (initialVatBani : Bani) (direction : CapitalAdjDirection) : Rat :=
  let n := capitalGoodPeriodYears kind
  let rem := remainingAdjustmentYears startYear eventYear n
  if n = 0 || rem = 0 then 0
  else
    let oneShare : Rat := (initialVatBani : Rat) / (n : Rat)
    match direction with
    | .negativeClawback => -oneShare
    | .positiveRecovery => oneShare

/-- Dated `Art. 305(4)(a),(c),(5)(a),(c)` single-year capital-good adjustment evaluator with former `Art. 305(9)`
    (`1,000 lei` / `100,000 bani` pre-`2024-07-01` de minimis suppression, matching `VatSpecial` — F6!). -/
def evalCapitalGoodSingleYearAdjustment (eventDate : Core.Date) (kind : CapitalGoodKind)
    (startYear : Nat) (initialVatBani : Bani) (direction : CapitalAdjDirection) : Verdict Rat :=
  if !eventDate.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else if eventDate.serial < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if eventDate.year < 0 then .value 0
  else
    .value (applyArt305DeMinimis eventDate.serial
      (capitalGoodSingleYearAdjustment kind startYear eventDate.year.toNat initialVatBani direction))

def capitalGoodAnnualProRataAdjustment (kind : CapitalGoodKind) (startYear eventYear : Nat)
    (initialDeductibleVatBani : Bani) (initialProRataPct currentProRataPct : Nat) : Rat :=
  let n := capitalGoodPeriodYears kind
  let rem := remainingAdjustmentYears startYear eventYear n
  if n = 0 || rem = 0 || eventYear = startYear then 0
  else
    let share : Rat := (initialDeductibleVatBani : Rat) / (n : Rat)
    share * ((currentProRataPct : Rat) - (initialProRataPct : Rat)) / 100

/-- Dated `Art. 305(4)(b),(5)(b)` annual pro-rata adjustment evaluator with former `Art. 305(9)` pre-`2024-07-01`
    `1,000 lei` (`100,000 bani`) de minimis suppression (`HG VII pct. 79(4)` — F6!). -/
def evalCapitalGoodAnnualProRataAdjustment (eventDate : Core.Date) (kind : CapitalGoodKind)
    (startYear : Nat) (initialDeductibleVatBani : Bani) (initialProRataPct currentProRataPct : Nat) : Verdict Rat :=
  if !eventDate.isValid then .blocked (.outOfScope BlockId.invalidDate)
  else if eventDate.serial < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if eventDate.year < 0 then .value 0
  else
    .value (applyArt305DeMinimis eventDate.serial
      (capitalGoodAnnualProRataAdjustment kind startYear eventDate.year.toNat
        initialDeductibleVatBani initialProRataPct currentProRataPct))

/-- Universal `Art. 305(3),(5)` remaining-years & `Art. 305(5)` lump-sum = `rem * singleYear` theorem. -/
theorem art305_remaining_and_lump_sum (kind : CapitalGoodKind) (startYear eventYear : Nat)
    (initVat : Bani) :
    let n := capitalGoodPeriodYears kind
    remainingAdjustmentYears startYear eventYear n ≤ n ∧
    (startYear + n ≤ eventYear → remainingAdjustmentYears startYear eventYear n = 0) ∧
    capitalGoodLumpSumAdjustment kind startYear eventYear initVat .negativeClawback =
      (remainingAdjustmentYears startYear eventYear n : Rat) *
        capitalGoodSingleYearAdjustment kind startYear eventYear initVat .negativeClawback := by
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
  · unfold capitalGoodLumpSumAdjustment capitalGoodSingleYearAdjustment
    dsimp only [n]
    split
    · simp
    · grind

/-- Universal `Art. 305(4)(c)` taxable-sale recovery cap theorem: positive recovery on a taxable sale
    NEVER exceeds output VAT collected on that sale (`∀ cap ≥ 0`). -/
theorem art305_4_c_sale_vat_cap (kind : CapitalGoodKind) (startYear eventYear : Nat)
    (initVat : Bani) (cap : Rat) (hCap : 0 ≤ cap) :
    capitalGoodLumpSumAdjustment kind startYear eventYear initVat .positiveRecovery (some cap) ≤ cap := by
  unfold capitalGoodLumpSumAdjustment
  dsimp only
  split
  · exact hCap
  · exact RatUtil.minRat_le_right _ _

/-!
## 8. Domestic Reverse Charge (`Art. 331`) & Person Liable (`Art. 307`)

Remediates **Divergences 9 & 10**:
- `Art. 331`: enforces `Art. 331(1)` `isTaxableOp` + dual Art. 316 registration, `Art. 331(5)` domestic RO,
  `Art. 331(6)` `2030-12-31` inclusive sunset, `Art. 331(7)` `≥ 22,500 lei` electronics threshold,
  `Art. 331(2)(e),(l)` ANAF trader list (`none` blocks `.missing [fkTraderAnreList]`), AND `2023-01-01` date gate!
- `Art. 307`: fixes SpecA's critical `Art. 310^2` fallthrough bug — a non-established EU SME applying
  `Art. 310^2` in Romania is explicitly classified as `.exemptSmallEnterpriseArt310_2` (neither buyer nor EU SME owes VAT!).
-/

/-- OUG 52/2026 Art. I point 1 and Art. XV(1), Monitorul Oficial 1019 of 11 December 2026.
    SHA-256 of data/raw/legislatie_just_ro_317178.html, supplementing the archived CF text. -/
def art331Oug52PortalSha256 : Nat :=
  0x89183bb4fb30fe030f1304c5743093c28de276025fd80e22540631a488014eb9

/-- Person liable for Romanian VAT under `Art. 307(1)-(6)`, `Art. 310^2(1)`, and `Art. 331(1)`. -/
inductive PersonLiable where
  | supplierArt307_1
  | beneficiaryArt307_2
  | beneficiaryArt307_3             -- Art. 307(3): Art. 275(1)(e)-(f) network energy from non-established supplier
  | beneficiaryArt307_4             -- Art. 307(4): EU triangulation subsequent supply
  | personCausingExitArt307_5       -- Art. 307(5): exit from Art. 295(1)(a),(d) suspension regime
  | beneficiaryArt307_6
  | beneficiaryArt331
  | exemptSmallEnterpriseArt310_2               -- Remediates D10: non-RO EU SME applying Art. 310^2 in RO owes no RO VAT!
  | noneExemptOrOutsideRO
deriving DecidableEq, Repr

structure PersonLiableFacts where
  supplyDay : Day
  placeInRomania : Bool
  isTaxableOp : Bool
  supplierEstablishedInRO : Bool
  supplierRegisteredArt316 : Bool
  supplierUsesArt310_2SmallEnterprise : Bool
  supplierUsesOssOrIoss : Bool
  isB2BServiceArt278_2 : Bool
  buyerType : BuyerKind
  buyerEstablishedInRO : Bool
  buyerRegisteredArt316 : Bool
  buyerRegisteredArt317 : Bool
  isNetworkEnergyArt275_1ef : Bool
  isTriangulationArt307_4 : Bool
  isExitFromSuspensionRegimeArt307_5 : Bool
  supplyCoveredByOssOrIoss : Bool -- Art. 307(6) sentence 2: THIS supply is an Art. 278(4)-(5) service or Art. 275(2)-(4) distance sale covered by supplier's OSS/IOSS scheme
  domesticRC : DomesticReverseChargeFacts
deriving DecidableEq, Repr

/-- Gold `Art. 307(1)-(6)` + `Art. 310^2` + `Art. 331` person-liable evaluator:
    - Validates shared transaction & registration consistency against nested `domesticRC`
      (returning `.blocked (.conflict 3071 3311)` on any contradiction!).
    - Splits `BuyerKind` from registration so `Art. 307(6)` NEVER shifts VAT onto a `privateConsumer`.
    - Handles `Art. 307(3)` network gas/electricity/heating/cooling (`Art. 275(1)(e)-(f)`) even when
      the non-established supplier holds a Romanian `Art. 316(4)/(6)` registration! -/
def evalPersonLiable (f : PersonLiableFacts) : Verdict PersonLiable :=
  if f.supplyDay < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay) else
  let outerVsRcConflict : Bool :=
    f.domesticRC.placeInRomania != f.placeInRomania ||
    f.domesticRC.isTaxableOp != f.isTaxableOp ||
    f.domesticRC.supplierRegisteredArt316 != f.supplierRegisteredArt316 ||
    f.domesticRC.buyerRegisteredArt316 != f.buyerRegisteredArt316 ||
    (f.buyerType == .privateConsumer && (f.buyerRegisteredArt316 || f.buyerRegisteredArt317))
  if outerVsRcConflict then
    .blocked (.conflict 3071 3311)
  else if f.supplierUsesArt310_2SmallEnterprise && f.supplierRegisteredArt316 then
    .blocked (.conflict 31002 316)
  else if !f.placeInRomania || !f.isTaxableOp then
    .value .noneExemptOrOutsideRO
  else if f.isExitFromSuspensionRegimeArt307_5 then
    .value .personCausingExitArt307_5
  else if f.supplierUsesArt310_2SmallEnterprise then
    if f.supplyDay < roSmallEnterprise395kEffectiveDay then .blocked (.missing [.historicalText 31002 1])
    else .value .exemptSmallEnterpriseArt310_2
  else
    let buyerReg316Or317 : Bool := f.buyerRegisteredArt316 || f.buyerRegisteredArt317
    let buyerQualifyingEntity : Bool :=
      f.buyerType == .taxablePerson || f.buyerType == .nonTaxableLegalPerson
    let fallbackArt331Or307_1 : Verdict PersonLiable :=
      match evalDomesticReverseCharge f.domesticRC with
      | .value true => .value .beneficiaryArt331
      | .value false => .value .supplierArt307_1
      | .blocked b => .blocked b
      | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    if !f.supplierEstablishedInRO then
      if f.isB2BServiceArt278_2 &&
         (f.buyerType == .taxablePerson || (f.buyerType == .nonTaxableLegalPerson && buyerReg316Or317)) then
        .value .beneficiaryArt307_2
      else if f.isNetworkEnergyArt275_1ef && buyerReg316Or317 then
        -- Art. 307(3): applies EVEN IF the non-established supplier is RO-registered under Art. 316(4)/(6)!
        .value .beneficiaryArt307_3
      else if f.isTriangulationArt307_4 && buyerQualifyingEntity && buyerReg316Or317 then
        .value .beneficiaryArt307_4
      else if !f.supplierRegisteredArt316 &&
              ((buyerQualifyingEntity && f.buyerEstablishedInRO &&
                !(f.supplierUsesOssOrIoss && f.supplyCoveredByOssOrIoss && !buyerReg316Or317)) ||
               (!f.buyerEstablishedInRO && f.buyerRegisteredArt316)) then
        -- Art. 307(6): RO-established taxable persons and non-taxable legal persons owe VAT even when
        -- unregistered under Art. 316/317, EXCEPT when THIS supply is an Art. 278(4)-(5) service or
        -- Art. 275(2)-(4) distance sale covered by the supplier's Art. 314/315/315^2 OSS/IOSS scheme
        -- (sentence 2). NEVER shifts VAT onto an ordinary private consumer!
        .value .beneficiaryArt307_6
      else
        fallbackArt331Or307_1
    else
      fallbackArt331Or307_1

/-- Universal `Art. 331(7)` `22,500 lei` electronics reverse-charge iff theorem (`2025-01-01 ≤ d ≤ 2030-12-31`). -/
theorem art331_7_electronics_22500_iff (d : Day) (cat : ReverseChargeCategory)
    (baseBani : Nat) (trList : Option Bool) (route : EnergyTraderRoute)
    (hGe : firstCoveredDay ≤ d) (hLe : d ≤ ymd 2030 12 31)
    (hElec : cat = .mobilePhones ∨ cat = .integratedCircuits ∨ cat = .consolesTabletsLaptops) :
    evalDomesticReverseCharge ⟨d, true, true, true, true, some cat, baseBani, trList, route⟩ =
      .value (decide (art331ElectronicsThresholdBani ≤ baseBani)) := by
  have h1 : ¬ (d < vatRateMinValidDay) := Int.not_lt.mpr hGe
  have h2 : ¬ (art331SunsetDayOn d < d) := fun h => Int.not_lt.mpr hLe ((art331_sunset_has_no_gap d).mp h)
  unfold evalDomesticReverseCharge
  rcases hElec with rfl | rfl | rfl <;> (
    simp only [ReverseChargeCategory.hasArt331Sunset, ReverseChargeCategory.requires22500Threshold,
      ReverseChargeCategory.requiresAnafTraderList, h1, h2, decide_false, Bool.and_false,
      Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : baseBani < art331ElectronicsThresholdBani
    · have hNotLe : ¬ (art331ElectronicsThresholdBani ≤ baseBani) := by omega
      simp [hLt, hNotLe]
    · have hGe' : art331ElectronicsThresholdBani ≤ baseBani := by omega
      simp [hLt, hGe']
  )

/-- Cross-evaluator reconciliation theorem (`Art. 307(3)` & `Art. 310^2`):
    Proves that `Art307.evalArt307Liability`, `TitleVII.evalPersonLiable`, and
    `VatResidual.evalArt307PayerForSupply` agree across:
    1. Non-SME non-established supplier (even with RO `Art. 316(4)/(6)`) -> registered buyer owes under `Art. 307(3)`;
    2. Effective `Art. 310^2` EU SME (no RO FE) on/after `2025-09-01` -> exempt (`Art. 268(9)(e)`);
    3. Effective `Art. 310^2` EU SME with a participating RO FE (`Art. 317` legal buyer) -> exempt across
       all three evaluators (per `Art. 310^2(1)` EU-seat test);
    4. Simultaneous active `Art. 316` + effective `Art. 310^2` (`Art. 310^2(7)`) -> rejected as conflict on both
       dated evaluators;
    5. Pre-`2025-09-01` date with effective `Art. 310^2` -> blocked on both dated evaluators (while `evalArt307PayerForSupply`
       has no date parameter). -/
theorem art307_3_reconciled_across_all_three_evaluators :
    let drc316 : DomesticReverseChargeFacts := {
      chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
      supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
      category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none
    }
    let drcNo316 : DomesticReverseChargeFacts := {
      chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
      supplierRegisteredArt316 := false, buyerRegisteredArt316 := false,
      category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none
    }
    -- 1. Non-SME non-established supplier registered under Art. 316 -> recipient owes under Art. 307(3)
    ((RoFiscal.Articles.Art307.evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplierEffectiveArt310_2Exemption := false, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .value ⟨.beneficiaryArt307_3, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := true,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true, domesticRC := drc316
        isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false
      } = .value .beneficiaryArt307_3) ∧
    (RoFiscal.Articles.VatResidual.evalArt307PayerForSupply {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSmallEnterprise310_2 := false,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := true, recipient317 := false, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .value .recipient) ∧
    -- 2. Effective Art. 310^2 EU SME (no RO FE) -> exempt across all three evaluators
    ((RoFiscal.Articles.Art307.evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .value ⟨.exemptEuSmallEnterpriseArt310_2, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true,
        domesticRC := { drc316 with supplierRegisteredArt316 := false }
        isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false
      } = .value .exemptSmallEnterpriseArt310_2) ∧
    (RoFiscal.Articles.VatResidual.evalArt307PayerForSupply {
        taxableHere := true, supplierOutside := true, supplier316 := false, supplierSmallEnterprise310_2 := true,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := true, recipient317 := false, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .value .none) ∧
    -- 3. EU seat with participating RO FE + Art. 317 legal buyer + effective Art. 310^2 -> exempt on all three
    ((RoFiscal.Articles.Art307.evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatWithParticipatingRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .nonTaxableLegalPerson, buyerEstablishedInRo := true,
        buyerRegisteredArt316 := false, buyerRegisteredArt317 := true
      }) = .value ⟨.exemptEuSmallEnterpriseArt310_2, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := true, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .nonTaxableLegalPerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := false, buyerRegisteredArt317 := true,
        isNetworkEnergyArt275_1ef := true, domesticRC := drcNo316
        isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false
      } = .value .exemptSmallEnterpriseArt310_2) ∧
    (RoFiscal.Articles.VatResidual.evalArt307PayerForSupply {
        taxableHere := true, supplierOutside := false, supplier316 := false, supplierSmallEnterprise310_2 := true,
        recipientRO := true, recipientTaxable := false, recipientLegal := true,
        recipient316 := false, recipient317 := true, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .value .none) ∧
    -- 4. Art. 310^2(7) conflict: simultaneous active Art. 316 + effective Art. 310^2 rejected on all three paths
    ((RoFiscal.Articles.Art307.evalArt307Liability {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := true,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .value ⟨.conflictingFacts, .notApplicableOtherPartyLiable, .notApplicable, .doesNotApply, false, false, none⟩) ∧
    (evalPersonLiable {
        supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := true,
        supplierUsesArt310_2SmallEnterprise := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true, domesticRC := drc316
        isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false
      } = .blocked (.conflict 31002 316)) ∧
    (RoFiscal.Articles.VatResidual.evalArt307PayerForSupply {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSmallEnterprise310_2 := true,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := true, recipient317 := false, service278_2 := false, network275 := true,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .blocked (.conflict 31002 316)) ∧
    (RoFiscal.Articles.VatResidual.evalArt307PayerForSupply {
        taxableHere := true, supplierOutside := true, supplier316 := true, supplierSmallEnterprise310_2 := true,
        recipientRO := true, recipientTaxable := true, recipientLegal := false,
        recipient316 := false, recipient317 := false, service278_2 := true, network275 := false,
        triangle := none, ending295 := false, ossServiceOrDistanceException := false, reverse331 := false
      } = .blocked (.conflict 31002 316)) ∧
    -- 5. Pre-2025-09-01 effective-date guard: both dated paths block on historical Art. 310^2 text
    ((RoFiscal.Articles.Art307.evalArt307Liability {
        supplyDay := ymd 2025 8 31, placeInRomania := true, isTaxableOp := true,
        supplierEstablishment := .euSeatNoRoFe, supplierRegisteredArt316 := false,
        supplierEffectiveArt310_2Exemption := true, supplyCategory := .networkEnergyArt275_1ef,
        buyerType := .taxablePerson, buyerEstablishedInRo := true, buyerRegisteredArt316 := true
      }) = .blocked (.missing [.historicalText 31002 1])) ∧
    (evalPersonLiable {
        supplyDay := ymd 2025 8 31, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        isNetworkEnergyArt275_1ef := true,
        domesticRC := { drc316 with chargeabilityDay := ymd 2025 8 31, supplierRegisteredArt316 := false }
        isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false
      } = .blocked (.missing [.historicalText 31002 1])) := by
  decide +kernel

/-!
## 9. VAT Registration (`Arts. 310, 310^2, 316`), Fiscal Period (`Art. 322`), & D300 Net VAT
    (`Arts. 303, 323, 326`)

Remediates **Divergences 11 & 12**:
- `Art. 310`: combines SpecA's `Art. 310(3)` exclusively `Art. 292` exempt immunity with SpecB's
  chronological `Art. 310(2)` fixed/intangible asset exclusion and `Art. 310(6)` crossing transaction finder!
- `Art. 316(1),(1^1),(4)`: fixes SpecA's non-established registration bug by honoring BOTH `Art. 310^2` SME
  and `Art. 307(2)-(6)` buyer-liable carveouts AND `Art. 316(1^1)` validity dates (`day (r + 5)` for alin. 4)!
- `Art. 322`: combines SpecA's `Art. 322(1)-(2)` (with `HG 1/2016` `.missing [.bnrFixingCloseFiscalYear]` and
  `Corpus.BatchAProvenance.bnrPriorYearEndEurRon4`) & `Art. 322(7)-(8)` mid-year ICA switch with SpecB's
  `Art. 322(3)` new-registrant pro-rating!
- `Art. 303(6)-(7)`, `Art. 323`, `Art. 326`: exact `Rat` D300 settlement (`> 5,000 lei` refund threshold),
  universal reverse-charge neutrality, and universal accounting partition!
-/

inductive SmallEnterpriseTurnoverKind where
  | qualifying
  | tangibleFixedAssetDisposal
  | intangibleAssetTransfer
deriving DecidableEq, Repr

structure SmallEnterpriseTxn where
  day : Day
  bani : Nat
  kind : SmallEnterpriseTurnoverKind
deriving DecidableEq, Repr

def SmallEnterpriseTxn.counted (t : SmallEnterpriseTxn) : Nat :=
  match t.kind with
  | .qualifying => t.bani
  | .tangibleFixedAssetDisposal | .intangibleAssetTransfer => 0

/-- Finds the first transaction exceeding `threshold` within its calendar year, resetting the
    running annual turnover accumulator whenever `civilYearOfDay t.day` changes (`Art. 310(1),(6)`). -/
def firstExceedingFrom (threshold : Nat) (curYear : Option Int) (acc i : Nat) :
    List SmallEnterpriseTxn → Option (Nat × Day)
  | [] => none
  | t :: ts =>
      let y := civilYearOfDay t.day
      let baseAcc := match curYear with
        | some cy => if cy == y then acc else 0
        | none => 0
      let nextAcc := baseAcc + t.counted
      if threshold < nextAcc then some (i, t.day)
      else firstExceedingFrom threshold (some y) nextAcc (i + 1) ts

def chronological : List SmallEnterpriseTxn → Bool
  | t :: u :: rest => decide (t.day ≤ u.day) && chronological (u :: rest)
  | _ => true

structure SmallEnterpriseExceeding where
  firstTaxedTxnIndex : Nat
  registrationRequestDeadline : Day
deriving DecidableEq, Repr

/-- `OG 22/2025 Art. III(1)` August 2025 transitional window constants (`G11`):
    - Taxpayers crossing `300,000 lei` in August 2025 (`2025-08-01..2025-08-31`) do NOT register until crossing `395,000 lei`;
    - If `395,000 lei` is ALSO crossed in August 2025, BOTH the registration request deadline AND the normal-regime
      validity start date are fixed at `2025-09-10`! -/
def og22_2025StartDay : Day := ymd 2025 8 1
def og22_2025RegDeadlineDay : Day := ymd 2025 9 10
def roSmallEnterpriseFormer300kThresholdBani : Nat := 30000000

/-- First day the stored text of `Art. 310` governs. An earlier day is before coverage. -/
def smallEnterpriseCeilingFirstCoveredDay : Day :=
  RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first

/-- The two ceilings this module names are the scheduled ceiling of `Art. 310(1)` on every covered day:
    `300,000 lei` before `OG nr. 22/2025` art. I took effect on `2025-09-01`, `395,000 lei` from that day. -/
theorem small_enterprise_ceilings_are_the_scheduled_ceiling (d : Day) (hCovered : smallEnterpriseCeilingFirstCoveredDay ≤ d) :
    RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval d =
      .value (if d < roSmallEnterprise395kEffectiveDay then roSmallEnterpriseFormer300kThresholdBani else roSmallEnterpriseThresholdBani) := by
  have h1 : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr hCovered
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling, List.foldl, roSmallEnterprise395kEffectiveDay,
    roSmallEnterpriseFormer300kThresholdBani, roSmallEnterpriseThresholdBani, Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h2 : d < ymd 2025 9 1
  · have h3 : ¬ ymd 2025 9 1 ≤ d := Int.not_le.mpr h2
    simp [h1, h2, h3]
  · have h3 : ymd 2025 9 1 ≤ d := Int.not_lt.mp h2
    simp [h1, h2, h3]

/-- First 0-based index in `txns` with `cutoff ≤ t.day` (or `txns.length` if all precede `cutoff`). -/
def firstIndexOnOrAfterDay (cutoff : Day) (idx : Nat) : List SmallEnterpriseTxn → Nat
  | [] => idx
  | t :: ts => if cutoff ≤ t.day then idx else firstIndexOnOrAfterDay cutoff (idx + 1) ts

/-- Finds the first transaction reaching (`threshold ≤ nextAcc`) within its calendar year, resetting the
    running annual turnover accumulator whenever `civilYearOfDay t.day` changes (`former Art. 310(1),(6)` `≥ 300,000 lei` — `G11`). -/
def firstReachingFrom (threshold : Nat) (curYear : Option Int) (acc i : Nat) :
    List SmallEnterpriseTxn → Option (Nat × Day)
  | [] => none
  | t :: ts =>
      let y := civilYearOfDay t.day
      let baseAcc := match curYear with
        | some cy => if cy == y then acc else 0
        | none => 0
      let nextAcc := baseAcc + t.counted
      if threshold ≤ nextAcc then some (i, t.day)
      else firstReachingFrom threshold (some y) nextAcc (i + 1) ts

/-- The coverage test reads the earliest day of the ledger first. An empty ledger has no day and no crossing. -/
def evalSmallEnterpriseExceeding310 (exclusivelyExemptArt292 : Bool) (txns : List SmallEnterpriseTxn) :
    Verdict (Option SmallEnterpriseExceeding) :=
  match txns with
    | [] => .value none
    | first :: _ =>
        if txns.foldl (fun earliest t => min earliest t.day) first.day < smallEnterpriseCeilingFirstCoveredDay then
          .blocked (.beforeCoverage smallEnterpriseCeilingFirstCoveredDay)
        else if exclusivelyExemptArt292 then .value none -- Art. 310(3) second sentence
        else if !chronological txns then .blocked (.outOfScope BlockId.unorderedTransactions)
        else
          -- OG 22/2025 Art. III(1),(5) (G11): pre-August 2025 rows trigger the historical 300k regime
          -- whenever cumulative qualifying turnover reached or exceeded 300,000 lei (`≥ 30,000,000` bani) BEFORE 2025-08-01!
          let preAug300kReached : Bool :=
            match firstReachingFrom roSmallEnterpriseFormer300kThresholdBani none 0 0 txns with
            | some (_, d300) => d300 < og22_2025StartDay
            | none => false
          if preAug300kReached then
            .blocked (.missing [.historicalText 310 1])
          else
            .value ((firstExceedingFrom roSmallEnterpriseThresholdBani none 0 0 txns).map fun (i, d) =>
              if d < roSmallEnterprise395kEffectiveDay then
                -- OG 22/2025 Art. III(1) (G11): crossing 395,000 in August 2025 fixes both registration
                -- deadline and normal-regime start at 2025-09-10; transactions before 2025-09-10 are NOT taxed!
                ⟨firstIndexOnOrAfterDay og22_2025RegDeadlineDay 0 txns, og22_2025RegDeadlineDay⟩
              else
                ⟨i, d⟩)

inductive VatRegistrationStatus where
  | noRegistrationNeededExemptSmallEnterpriseArt310
  | noRegistrationNeededExemptArt292
  | noRegistrationNeededNonEstArt310_2Or307   -- Art. 316(4) carveouts
  | noRegistrationNeededNonEstOssArt316_5     -- Art. 316(5) other-MS OSS/IOSS carveout
  | mandatoryArt316 (validFromDay : Option Day) -- `none` = fiscal registration date (`Art. 316(1^1)(a)`)
  | optedNormalArt316 (validFromDay : Day)
deriving DecidableEq, Repr

structure VatRegistrationFacts where
  actionDay : Day                      -- Operation / exceed / request day
  establishedInRomania : Bool
  exclusivelyExemptArt292 : Bool
  optedForNormalRegime : Bool
  qualifyingAnnualTurnoverBani : Nat
  nonEstAppliesArt310_2 : Bool
  nonEstBuyerLiableArt307 : Bool
  preOperationDeclaredOverCap : Bool -- Art. 316(1)(a)(1): pre-operation declared turnover > 395,000 lei
  usesOtherMsOssScheme : Bool        -- Art. 316(5): registered in another MS under Art. 314, 315, or 315^2
  supplyCoveredByOtherMsOss : Bool   -- Art. 316(5): THIS RO supply is a B2C service / distance sale actually covered by that other-MS OSS/IOSS scheme
  /-- `OG 22/2025 Art. III(1)` (`G11`): whether the `395,000 lei` cap was already crossed in August 2025
      (`some true` fixes registration deadline and normal-regime start at `2025-09-10`; required during `2025-09-01..2025-09-09`
      whenever `crossingHistory` is omitted and turnover exceeds `395,000 lei`!). -/
  exceeded395kInAug2025 : Option Bool := none
  /-- Optional chronological `Art. 310(2)` turnover ledger wired directly into `evalSmallEnterpriseExceeding310` (`G11`). -/
  crossingHistory : Option (List SmallEnterpriseTxn) := none
  /-- Optional explicit day on which qualifying turnover strictly exceeded `395,000 lei` (`G11`),
      preventing a later registration request `actionDay` in `2025-09-02..2025-12-31` from being silently
      substituted for an earlier September crossing day when `crossingHistory` is omitted. -/
  crossingDay : Option Day := none
deriving DecidableEq, Repr

/-- First day of the month that starts `months` months after the month of `d`. -/
def firstDayOfLaterMonth (d : Day) (months : Nat) : Day :=
  let civil := RoFiscal.Core.dayToYmd d
  let index := civil.2.1 - 1 + months
  ymd (civil.1 + ((index / 12 : Nat) : Int)) (index % 12 + 1) 1

/-- Day from which a registration owed for reaching the ceiling is valid under the text in force before
    `OG nr. 22/2025` (`HG nr. 1/2016` Titlul VII pct. 88 alin. (1) lit. c): the first day of the month after
    the month of the request). A request in the month of the crossing gives the first day of the next month.
    A later request gives the first day of the second month after the crossing: the request is due within
    10 days from the end of the month of the crossing (`Art. 316(1)(b)`), and a late one is assessed from the
    day an in-term request would have given (`Art. 310(6)(a)-(b)`). -/
def registrationValidFromBeforeOg22 (crossingDay requestDay : Day) : Day :=
  if requestDay < firstDayOfLaterMonth crossingDay 1 then firstDayOfLaterMonth crossingDay 1
  else firstDayOfLaterMonth crossingDay 2

/-- VAT registration under the text in force before `OG nr. 22/2025` (`Art. 310(1),(3),(6)` and `Art. 316(1)`
    as consolidated on `2025-01-01`), which `OG nr. 22/2025` art. III alin. (5) keeps for a ceiling reached
    before `2025-08-01`:
    - turnover that reaches or exceeds the scheduled ceiling of `Art. 310(1)` on the crossing day binds the
      person to register (`Art. 310(6)`, `Art. 316(1)(b)`), from `registrationValidFromBeforeOg22`; without the
      crossing day the registration date is unknown, so the day is asked for (`fkSmallEnterpriseCeilingCrossingDay`);
    - below the ceiling, an option for the normal regime is valid from the first day of the month after the
      request (`Art. 316(1)(c)-(d)`, norms pct. 88 alin. (1) lit. b)-c)), and otherwise no registration is due;
    - a person with only exempt operations of `Art. 292` does not exceed the ceiling (`Art. 310(3)`).
    A person not established in Romania, a turnover ledger and a turnover declared before the first operation
    are not modeled for this text and stay blocked. -/
def evalVatRegistrationBeforeOg22 (f : VatRegistrationFacts) : Verdict VatRegistrationStatus :=
  let crossingDay := f.crossingDay.getD f.actionDay
  (RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval crossingDay).bind fun ceilingBani =>
    if !f.establishedInRomania || f.crossingHistory.isSome || f.preOperationDeclaredOverCap then
      .blocked (.missing [.historicalText 310 1, .historicalText 316 1])
    else if f.actionDay < crossingDay then
      .blocked (.conflict 3106 3161)
    else if f.exclusivelyExemptArt292 then
      if f.optedForNormalRegime then .value (.optedNormalArt316 (firstDayOfLaterMonth f.actionDay 1))
      else .value .noRegistrationNeededExemptArt292
    else if ceilingBani ≤ f.qualifyingAnnualTurnoverBani then
      match f.crossingDay with
      | some cd => .value (.mandatoryArt316 (some (registrationValidFromBeforeOg22 cd f.actionDay)))
      | none => .blocked (.missing [fkSmallEnterpriseCeilingCrossingDay])
    else if f.crossingDay.isSome then
      .blocked (.conflict 3106 3161)
    else if f.optedForNormalRegime then
      .value (.optedNormalArt316 (firstDayOfLaterMonth f.actionDay 1))
    else
      .value .noRegistrationNeededExemptSmallEnterpriseArt310

/-- Gold `Art. 310(1),(3),(6)`, `OG 22/2025 Art. III(1)`, & `Art. 316(1),(1^1),(4),(5)` VAT registration evaluator:
    - A day before the first day the stored text of `Art. 310` governs is blocked as before coverage;
    - An action day, or a named crossing day, before `2025-08-01` follows the text in force before
      `OG nr. 22/2025` (`evalVatRegistrationBeforeOg22`, `OG 22/2025 Art. III(5)`);
    - Honors `OG 22/2025 Art. III(1)` August 2025 transitional window (crossing `395,000 lei` in August 2025 fixes
      BOTH registration deadline and normal-regime start at `2025-09-10`, wiring `crossingHistory` directly into
      `evalSmallEnterpriseExceeding310` and blocking in `2025-09-01..2025-09-09` if August crossing history is omitted — G11!);
    - Honors `Art. 316(5)` other-MS OSS/IOSS registration carveout ONLY when the Romanian supply is
      actually covered by that scheme (`usesOtherMsOssScheme && supplyCoveredByOtherMsOss`);
    - Enforces mandatory threshold crossing (`Art. 316(1)(b)`) AND pre-operation declared over-cap
      (`Art. 316(1)(a)(1)`) STRICTLY BEFORE optional normal regime (`optedForNormalRegime`)! -/
def evalVatRegistration (f : VatRegistrationFacts) : Verdict VatRegistrationStatus :=
  if f.actionDay < smallEnterpriseCeilingFirstCoveredDay then
    .blocked (.beforeCoverage smallEnterpriseCeilingFirstCoveredDay)
  else if f.actionDay < og22_2025StartDay || f.crossingDay.any (· < og22_2025StartDay) then
    evalVatRegistrationBeforeOg22 f
  else if !f.establishedInRomania then
    if f.actionDay < roSmallEnterprise395kEffectiveDay then
      .blocked (.missing [.historicalText 310 1, .historicalText 316 1])
    else if f.usesOtherMsOssScheme && f.supplyCoveredByOtherMsOss then
      -- Art. 316(5): non-established seller using another MS's OSS/IOSS scheme waives RO registration
      -- ONLY for B2C services / distance sales covered by that scheme
      .value .noRegistrationNeededNonEstOssArt316_5
    else if f.nonEstAppliesArt310_2 || f.nonEstBuyerLiableArt307 then
      -- Art. 316(4): non-established person is exempt when buyer owes VAT under Art. 307(2)-(6) or Art. 310^2 applies
      .value .noRegistrationNeededNonEstArt310_2Or307
    else
      -- Art. 316(1^1)(d): valid from the 5th day following request!
      .value (.mandatoryArt316 (some (f.actionDay + 5)))
  else if f.exclusivelyExemptArt292 && !f.optedForNormalRegime then
    .value .noRegistrationNeededExemptArt292
  else
    let fallbackNoCrossing : Verdict VatRegistrationStatus :=
      if f.preOperationDeclaredOverCap then
        .value (.mandatoryArt316 none)
      else if f.optedForNormalRegime then
        if f.actionDay < roSmallEnterprise395kEffectiveDay then
          .blocked (.missing [.historicalText 316 1])
        else
          .value (.optedNormalArt316 f.actionDay)
      else
        .value .noRegistrationNeededExemptSmallEnterpriseArt310
    match f.crossingHistory with
    | some txns =>
        match evalSmallEnterpriseExceeding310 f.exclusivelyExemptArt292 txns with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
        | .value (some exc) =>
            let crossedInfo := firstExceedingFrom roSmallEnterpriseThresholdBani none 0 0 txns
            let crossedInAug2025 : Bool :=
              match crossedInfo with
              | some (_, crossDay) => og22_2025StartDay ≤ crossDay && crossDay < roSmallEnterprise395kEffectiveDay
              | none => false
            let crossingDayMismatch : Bool :=
              match f.crossingDay, crossedInfo with
              | some cd, some (_, crossDay) => cd != crossDay
              | _, _ => false
            let crossingAfterAction : Bool :=
              match crossedInfo with
              | some (_, crossDay) => decide (f.actionDay < crossDay)
              | none => false
            if !(roSmallEnterpriseThresholdBani < f.qualifyingAnnualTurnoverBani) ||
               crossingAfterAction ||
               crossingDayMismatch ||
               (f.exceeded395kInAug2025 == some false && crossedInAug2025) ||
               (f.exceeded395kInAug2025 == some true && !crossedInAug2025) then
              .blocked (.conflict 3106 3161)
            else
              .value (.mandatoryArt316 (some exc.registrationRequestDeadline))
        | .value none =>
            if roSmallEnterpriseThresholdBani < f.qualifyingAnnualTurnoverBani ||
               f.exceeded395kInAug2025 == some true ||
               f.crossingDay.isSome then
              .blocked (.conflict 3106 3161)
            else
              fallbackNoCrossing
    | none =>
        if roSmallEnterpriseThresholdBani < f.qualifyingAnnualTurnoverBani then
          -- Art. 316(1)(b) & (1^1)(b) + OG 22/2025 Art. III(1): mandatory crossing takes precedence over optional election!
          match f.crossingDay with
          | some cd =>
              if f.actionDay < cd then
                .blocked (.conflict 3106 3161)
              else if cd < roSmallEnterprise395kEffectiveDay then
                if f.exceeded395kInAug2025 == some false then
                  .blocked (.conflict 3106 3161)
                else
                  .value (.mandatoryArt316 (some og22_2025RegDeadlineDay))
              else
                if f.exceeded395kInAug2025 == some true then
                  .blocked (.conflict 3106 3161)
                else
                  .value (.mandatoryArt316 (some cd))
          | none =>
              if f.actionDay < roSmallEnterprise395kEffectiveDay then
                -- Crossed 395,000 lei in August 2025 -> fixed Sep 10, 2025 deadline & normal-regime start
                if f.exceeded395kInAug2025 == some false then
                  .blocked (.conflict 3106 3161)
                else
                  .value (.mandatoryArt316 (some og22_2025RegDeadlineDay))
              else if f.exceeded395kInAug2025 == some true then
                .value (.mandatoryArt316 (some og22_2025RegDeadlineDay))
              else if f.actionDay == roSmallEnterprise395kEffectiveDay && f.exceeded395kInAug2025 == some false then
                .value (.mandatoryArt316 (some roSmallEnterprise395kEffectiveDay))
              else
                -- On 2025-09-02 onward (including 2026+), `actionDay` may be a late filing date distinct from
                -- the actual crossing day (`CF Art. 310(6),(6^2)(a), 316(1^1)(b)`); require `crossingDay` or `crossingHistory` (`G11`).
                .blocked (.missing [fkOg22_2025Crossing])
        else if f.exceeded395kInAug2025 == some true then
          .blocked (.conflict 3106 3161)
        else if roSmallEnterpriseFormer300kThresholdBani ≤ f.qualifyingAnnualTurnoverBani &&
                civilYearOfDay f.actionDay == civilYearOfDay og22_2025StartDay then
          -- OG 22/2025 Art. III(1),(5): the former ceiling reached before 2025-08-01 keeps the earlier text
          -- (handled above when that day is named); reached from 2025-08-01 on, no registration is due
          -- below 395,000 lei. Without the day the two cannot be told apart.
          match f.crossingDay with
          | some cd => if f.actionDay < cd then .blocked (.conflict 3106 3161) else fallbackNoCrossing
          | none => .blocked (.missing [fkOg22_2025Crossing])
        else if f.crossingDay.isSome then
          .blocked (.conflict 3106 3161)
        else
          fallbackNoCrossing

/-- Registration on dates around coverage and under the text in force before `OG nr. 22/2025`:
    - `2024-12-31` is before coverage;
    - on `2025-03-15`, `299,999.99 lei` needs no registration; `300,000 lei` needs the day the ceiling was
      reached, and binds from `2025-04-01` when it was reached in March and the request is filed in March,
      or from `2025-03-01` when it was reached on `2025-01-20` (request due in February);
    - a ceiling reached on `2025-05-20` and acted on in October 2025 keeps the earlier text (`OG 22/2025 Art. III(5)`);
    - `320,000 lei` on `2025-10-20` needs the day `300,000 lei` was reached: from `2025-08-01` on no registration
      is due (`OG 22/2025 Art. III(1)`), and from 2026 the question does not arise;
    - an option for the normal regime on `2025-03-15` is valid from `2025-04-01`;
    - `firstDayOfLaterMonth` carries a December month into the next year. -/
theorem vat_registration_before_og22_boundaries :
    let base : VatRegistrationFacts :=
      { actionDay := ymd 2025 3 15, establishedInRomania := true, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 29999999 , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false }
    evalVatRegistration { base with actionDay := ymd 2024 12 31 } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalVatRegistration base = .value .noRegistrationNeededExemptSmallEnterpriseArt310 ∧
    evalVatRegistration { base with qualifyingAnnualTurnoverBani := 30000000 } =
      .blocked (.missing [fkSmallEnterpriseCeilingCrossingDay]) ∧
    evalVatRegistration { base with qualifyingAnnualTurnoverBani := 30000000, crossingDay := some (ymd 2025 1 20) } =
      .value (.mandatoryArt316 (some (ymd 2025 3 1))) ∧
    evalVatRegistration { base with qualifyingAnnualTurnoverBani := 30000000, crossingDay := some (ymd 2025 3 10) } =
      .value (.mandatoryArt316 (some (ymd 2025 4 1))) ∧
    evalVatRegistration { base with actionDay := ymd 2025 10 20, qualifyingAnnualTurnoverBani := 32000000,
                                    crossingDay := some (ymd 2025 5 20) } =
      .value (.mandatoryArt316 (some (ymd 2025 7 1))) ∧
    evalVatRegistration { base with actionDay := ymd 2025 10 20, qualifyingAnnualTurnoverBani := 32000000,
                                    crossingDay := some (ymd 2024 11 20) } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalVatRegistration { base with optedForNormalRegime := true } = .value (.optedNormalArt316 (ymd 2025 4 1)) ∧
    evalVatRegistration { base with crossingHistory := some [] } =
      .blocked (.missing [.historicalText 310 1, .historicalText 316 1]) ∧
    evalVatRegistration { base with actionDay := ymd 2025 10 20, qualifyingAnnualTurnoverBani := 32000000 } =
      .blocked (.missing [fkOg22_2025Crossing]) ∧
    evalVatRegistration { base with actionDay := ymd 2025 10 20, qualifyingAnnualTurnoverBani := 32000000,
                                    crossingDay := some (ymd 2025 8 12) } =
      .value .noRegistrationNeededExemptSmallEnterpriseArt310 ∧
    evalVatRegistration { base with actionDay := ymd 2026 3 20, qualifyingAnnualTurnoverBani := 32000000 } =
      .value .noRegistrationNeededExemptSmallEnterpriseArt310 ∧
    firstDayOfLaterMonth (ymd 2025 11 30) 2 = ymd 2026 1 1 ∧
    firstDayOfLaterMonth (ymd 2025 12 31) 1 = ymd 2026 1 1 := by
  decide +kernel

/-- Art. 310^2 cross-border SME eligibility (`EUR 100k` Union & `395k RON` RO, `d ≥ 2025-09-01`). -/
def evalArt310s2CrossBorderSmallEnterprise (d : Day)
    (unionPriorEurCents unionCurEurCents roPriorBani roCurBani : Nat)
    (hasExIdentifier : Bool) : Verdict Bool :=
  if d < smallEnterpriseCeilingFirstCoveredDay then .blocked (.beforeCoverage smallEnterpriseCeilingFirstCoveredDay)
  else if d < roSmallEnterprise395kEffectiveDay then .blocked (.missing [.historicalText 31002 1])
  else .value (roCrossBorderSmallEnterpriseEligible unionPriorEurCents unionCurEurCents
                 roPriorBani roCurBani hasExIdentifier)

/-- The ceiling of `100,000 euro` of `Art. 322(2)` in bani for the year of `d`. `HG 1/2016` Titlul VII
    pct. 103 alin. (2) converts it "pe baza cursului de schimb comunicat de Banca Națională a României valabil
    pentru data de 31 decembrie a anului precedent", in every case and for a registration during the year.
    A published rate decides; where the bank has not published it, the rate the user gives stands in, or the
    result is the `pendingAct` blocker. At a rate of `ron4` ten-thousandths of a leu the ceiling is
    `ron4 * 1000` bani (`eur100kInBani`). -/
private def fiscalPeriodCeilingBani322 (d : Day) (givenRate : Option BnrRate) : Verdict Nat :=
  (RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.evalOr (givenRate.map (·.ron4))
    (ymd ((RoFiscal.Core.dayToYmd d).1 - 1) 12 31)).map (· * 1000)

/-- Gold `Art. 322(1)-(2)` annual fiscal period (`HG 1/2016 Norme` Dec 31 BNR fixing + ICA short-circuit).
    A zero turnover is below the positive ceiling of `100,000 euro` whatever the fixing, so it needs none. -/
def evalFiscalPeriod (d : Day) (priorYearTurnoverBani : Nat) (hadPriorYearIca : Bool)
    (bnrClosePriorYear : Option BnrRate) : Verdict FiscalPeriod :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if hadPriorYearIca then .value .monthly
  else if priorYearTurnoverBani = 0 then .value .quarterly
  else (fiscalPeriodCeilingBani322 d bnrClosePriorYear).map fun ceiling =>
    if priorYearTurnoverBani ≤ ceiling then .quarterly else .monthly

/-- Gold `Art. 322(3)` new-registrant pro-rated fiscal period (`est * 12 ≤ eur100k * monthsRemaining`).
    A zero estimate is below the positive prorated ceiling whatever the fixing, so it needs none. -/
def evalFiscalPeriodNewRegistrant (d : Day) (estimatedRemainingBani monthsRemaining : Nat)
    (bnrClosePriorYear : Option BnrRate) : Verdict FiscalPeriod :=
  if d < firstCoveredDay then .blocked (.beforeCoverage firstCoveredDay)
  else if monthsRemaining = 0 ∨ 12 < monthsRemaining then
    .blocked (.outOfScope BlockId.monthsRemaining322)
  else if estimatedRemainingBani = 0 then .value .quarterly
  else (fiscalPeriodCeilingBani322 d bnrClosePriorYear).map fun ceiling =>
    if estimatedRemainingBani * 12 ≤ ceiling * monthsRemaining then .quarterly else .monthly

/-- A zero turnover gives the quarter without a BNR fixing. A positive one reads the stored rate of
    31 December of the previous year: 500,000 lei is below the 509,850 lei of the 5.0985 rate of 2025,
    and a lower rate the user gives does not replace it. For 2027 the rate of 31 December 2026 is not
    published yet, so a positive turnover waits for it. -/
theorem fiscal_period_zero_turnover_needs_no_fixing :
    let given : BnrRate := ⟨40000, by decide⟩
    evalFiscalPeriod (ymd 2026 3 1) 0 false none = .value .quarterly ∧
    evalFiscalPeriodNewRegistrant (ymd 2026 3 1) 0 10 none = .value .quarterly ∧
    evalFiscalPeriod (ymd 2026 3 1) 50000000 false (some given) = .value .quarterly ∧
    evalFiscalPeriod (ymd 2026 3 1) 50985001 false none = .value .monthly ∧
    evalFiscalPeriod (ymd 2025 6 1) 49741000 false none = .value .quarterly ∧
    evalFiscalPeriod (ymd 2027 3 1) 1 false none =
      .blocked (.pendingAct "bnrYearEndEurRate" (ymd 2026 12 31)) ∧
    evalFiscalPeriod (ymd 2027 3 1) 40000001 false (some given) = .value .monthly := by
  decide +kernel

inductive QuarterMonthPos where
  | month1 | month2 | month3
deriving DecidableEq, Repr

inductive IcaSwitchTransition where
  | monthlyFromMonth1OfQuarter
  | biMonthlyM1M2ThenMonthlyFromM3
  | monthlyFromNextQuarter
deriving DecidableEq, Repr

def evalIcaMidYearPeriodSwitch : QuarterMonthPos → IcaSwitchTransition
  | .month1 => .monthlyFromMonth1OfQuarter
  | .month2 => .biMonthlyM1M2ThenMonthlyFromM3
  | .month3 => .monthlyFromNextQuarter

/-- Art. 303(7) statutory refund minimum threshold (`> 5,000.00 lei` = `500,000` bani). -/
def art303RefundMinExclusiveBani : Nat := 500000

/-- Legal treatment of a D300 negative VAT balance under `Art. 303(7)`. -/
inductive D300NegativeBalanceTreatment where
  | nonePayableOrZero
  | mandatoryCarryforwardArt303_7      -- 0 < negBal <= 5,000 lei on ordinary return
  | optionalRefundOrCarryforward       -- negBal > 5,000 lei on ordinary return
  | mandatoryRefundInsolvencyArt303_7  -- 0 < negBal (even <= 5,000 lei!) on pre-opening insolvency return; no carryforward!
deriving DecidableEq, Repr

structure D300ReturnFacts where
  collectedVatRat : Rat
  deductibleVatRat : Rat
  reverseChargeCollectedRat : Rat
  reverseChargeDeductibleRat : Rat
  inputAdjustmentsRat : Rat
  priorPayableCarryRat : Rat
  priorNegativeCarryRat : Rat
  isPreOpeningInsolvencyReturn : Bool -- Art. 303(7) final sentence: return preceding insolvency opening
  /-- `CPF Art. 219(1)` vs `ÎCCJ RIL 6/2026` (`M4`): whether the 5-year refund-claim limitation period
      under `CPF Art. 219(1)` has expired for the negative VAT balance (`none` = not assessed / threshold-only
      check; `some true` = refund claim prescribed while carryforward continues per `ÎCCJ RIL 6/2026`;
      `some false` = refund claim within prescription). -/
  refundClaimPrescribedCpf219 : Option Bool := none
deriving DecidableEq, Repr

structure D300Settlement where
  netBalanceRat : Rat
  vatPayableRat : Rat
  negativeBalanceRat : Rat
  /-- `Art. 303(7)` `5,000 lei` statutory threshold check ONLY (`negBal > 5,000 lei` or pre-opening insolvency return).
      Separate from `CPF Art. 219(1)` refund prescription (see `refundPermittedAfterCpf219`) and
      `ÎCCJ RIL 6/2026` carryforward continuity (see `carryforwardContinuesPerIccjRil6_2026`) (`M4`)! -/
  canRequestRefund : Bool
  /-- Combined refund availability incorporating `CPF Art. 219(1)` prescription (`M4`):
      `.value false` if below `Art. 303(7)` threshold or `refundClaimPrescribedCpf219 = some true`;
      `.value true` if threshold met and `refundClaimPrescribedCpf219 = some false`;
      `.blocked (.missing [fkCpf219RefundPrescription])` if threshold met and `refundClaimPrescribedCpf219 = none`. -/
  refundPermittedAfterCpf219 : Verdict Bool
  /-- `ÎCCJ RIL 6/2026` (paragraphs 109–114 & holding, `M4`): carryforward of a negative VAT balance
      under `Art. 303(6)-(7)` is NOT subject to `CPF Art. 219(1)` prescription and continues uninterrupted
      for any ordinary (non-pre-opening-insolvency) return with `negativeBalanceRat > 0`! -/
  carryforwardContinuesPerIccjRil6_2026 : Bool
  mandatoryRefundNoCarryforward : Bool
  negativeTreatment : D300NegativeBalanceTreatment
deriving DecidableEq, Repr

def evalD300 (f : D300ReturnFacts) : D300Settlement :=
  let totalDebit : Rat := f.collectedVatRat + f.reverseChargeCollectedRat + f.priorPayableCarryRat
  let totalCredit : Rat := f.deductibleVatRat + f.reverseChargeDeductibleRat +
                           f.inputAdjustmentsRat + f.priorNegativeCarryRat
  let net : Rat := totalDebit - totalCredit
  let payable : Rat := RatUtil.clampNonneg net
  let negBal : Rat := RatUtil.clampNonneg (-net)
  let hasNeg : Bool := decide ((0 : Rat) < negBal)
  let (canRef, mandRef, treatment) :=
    if !hasNeg then
      (false, false, D300NegativeBalanceTreatment.nonePayableOrZero)
    else if f.isPreOpeningInsolvencyReturn then
      -- Art. 303(7) final sentence: NO carryforward into insolvency opening period; mandatory refund!
      (true, true, D300NegativeBalanceTreatment.mandatoryRefundInsolvencyArt303_7)
    else if decide ((art303RefundMinExclusiveBani : Rat) < negBal) then
      (true, false, D300NegativeBalanceTreatment.optionalRefundOrCarryforward)
    else
      (false, false, D300NegativeBalanceTreatment.mandatoryCarryforwardArt303_7)
  let refAfterCpf219 : Verdict Bool :=
    if !canRef then .value false
    else match f.refundClaimPrescribedCpf219 with
      | some true => .value false
      | some false => .value true
      | none => .blocked (.missing [fkCpf219RefundPrescription])
  let carryContinues : Bool := hasNeg && !f.isPreOpeningInsolvencyReturn
  { netBalanceRat := net
    vatPayableRat := payable
    negativeBalanceRat := negBal
    canRequestRefund := canRef
    refundPermittedAfterCpf219 := refAfterCpf219
    carryforwardContinuesPerIccjRil6_2026 := carryContinues
    mandatoryRefundNoCarryforward := mandRef
    negativeTreatment := treatment }

/-- **Universal `ÎCCJ RIL 6/2026` Carryforward Non-Prescription Theorem (`M4`)**:
    For ANY ordinary (non-pre-opening-insolvency) D300 return with a positive `negativeBalanceRat`,
    carryforward continues uninterrupted (`carryforwardContinuesPerIccjRil6_2026 = true`) REGARDLESS
    of whether the refund claim is prescribed under `CPF Art. 219(1)`! -/
theorem iccj_ril_6_2026_carryforward_never_prescribes (f : D300ReturnFacts)
    (hOrd : f.isPreOpeningInsolvencyReturn = false)
    (hPos : (0 : Rat) < (evalD300 f).negativeBalanceRat) :
    (evalD300 f).carryforwardContinuesPerIccjRil6_2026 = true := by
  unfold evalD300 at hPos ⊢
  simp [hOrd, hPos]

/-- **Universal D300 Reverse-Charge Neutrality Theorem (`Art. 331(3)` & `Art. 326(2)`)**:
    For ANY full-deduction taxpayer, adding reverse-charge VAT `v` to BOTH collected and deductible
    VAT leaves the entire D300 settlement identically invariant! -/
theorem d300_reverse_charge_neutral (f : D300ReturnFacts) (v : Rat) :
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
    `vatPayableRat - negativeBalanceRat = netBalanceRat`, and at least one of them is `0`. -/
theorem d300_accounting_partition (f : D300ReturnFacts) :
    let s := evalD300 f
    0 ≤ s.vatPayableRat ∧ 0 ≤ s.negativeBalanceRat ∧
    s.vatPayableRat - s.negativeBalanceRat = s.netBalanceRat ∧
    (s.vatPayableRat = 0 ∨ s.negativeBalanceRat = 0) := by
  intro s
  refine ⟨RatUtil.clampNonneg_nonneg _, RatUtil.clampNonneg_nonneg _, ?_, ?_⟩
  · dsimp only [s, evalD300, RatUtil.clampNonneg]
    split <;> split <;> grind
  · dsimp only [s, evalD300, RatUtil.clampNonneg]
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

/-- Universal `Art. 322(2)` prior-year ICA short-circuit theorem, for every covered day. -/
theorem art322_prior_ica_short_circuits_bnr (d : Day) (hd : firstCoveredDay ≤ d) (turnover : Nat) :
    evalFiscalPeriod d turnover true none = .value .monthly := by
  have h : ¬ (d < firstCoveredDay) := Int.not_lt.mpr hd
  simp [evalFiscalPeriod, h]

/-!
## 10. Regression Proof Suite for ALL 12 Divergences Arbitrated in `TitleVII_Equiv.lean`
-/

/-- Regression D1 (`Art. 282(3),(5)` + `OUG nr. 8/2026 Art. 9`):
    - 2025 holds the `4,500,000 lei` ceiling of the text then in force;
    - Jan–Feb 2026 enforces `4.5M` for new entrants AND grants existing cash-accounting taxpayers
      the `≤ 5.0M` non-deregistration safe harbor per `OUG 8/2026 Art. 9(1)-(2)`!
    - Exceeding `5.0M` on `2026-02-15` for an existing monthly filer stays active through `2026-03-31`
      (and blocks `[fkCashCrossingDate]` if `crossingDate` is omitted instead of dropping to `false`!). -/
theorem div01_cash_accounting_pre2026_and_oug8_safe_harbor :
    evalCashAccountingEligible ⟨2025, 6, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 400000000 } = .value true ∧
    evalCashAccountingEligible ⟨2025, 6, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 450000001 } = .value false ∧
    evalCashAccountingEligible ⟨2026, 2, 15⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := true, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 480000000 } = .value true ∧
    evalCashAccountingEligible ⟨2026, 2, 15⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := true, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 500000001 } = .blocked (.missing [fkCashCrossingDate]) ∧
    evalCashAccountingEligible ⟨2026, 2, 15⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 450000000 } = .value true ∧
    evalCashAccountingEligible ⟨2026, 2, 15⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 450000001 } = .value false := by
  decide +kernel

/-- Regression D2 (`Art. 282(3^1)(a)` & `(4)(c)-(d)`):
    - Current-year turnover `> 5.5M` in `2028` immediately disqualifies a new entrant (fixes SpecB!);
    - On `2027-01-01` a new entrant's prior-year turnover is held against the 2026 ceiling of `5.0M`:
      `5,250,000 lei` and exactly `5,000,000 lei` are ineligible, `4,999,999.99 lei` is eligible. -/
theorem div02_cash_accounting_current_cap_and_2027_prior_year_cap :
    evalCashAccountingEligible ⟨2028, 6, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 560000000 } = .value false ∧
    evalCashAccountingEligible ⟨2027, 1, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 525000000,
        currentYearTurnoverBani := 0 } = .value false ∧
    evalCashAccountingEligible ⟨2027, 1, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 500000000,
        currentYearTurnoverBani := 0 } = .value false ∧
    evalCashAccountingEligible ⟨2027, 1, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 499999999,
        currentYearTurnoverBani := 0 } = .value true ∧
    evalCashAccountingEligible ⟨2027, 1, 1⟩
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 550000001,
        currentYearTurnoverBani := 0 } = .value false := by
  decide +kernel

/-- Regression D3 (`Art. 278^1(3)` + `Directive Art. 59c(4)` + `Art. 278(4)(d)`):
    - Non-RO EU supplier who opted into OSS is placed at destination (`.romania`) (fixes SpecB!);
    - RO supplier `46,337.00 lei` stays `.romania`, `46,337.01 lei` moves to `.otherEU 2`;
    - Short-term vs long-term land vehicle hire (`30` vs `31` days) is decided without `.outOfScope`! -/
theorem div03_oss_eu_opt_in_and_vehicle_hire :
    evalServicePlaceOfSupply (ymd 2026 6 1)
      ⟨.otherEU 1, .romania, some .nonTaxable,
       .tbeElectronic ⟨some true, some true, some (.eurCents 100000), some (.eurCents 100000)⟩⟩ =
      .value .romania ∧
    evalServicePlaceOfSupply (ymd 2026 6 1)
      ⟨.romania, .otherEU 2, some .nonTaxable,
       .tbeElectronic ⟨some true, some false, some (.leiBani 4633700), some (.leiBani 4633700)⟩⟩ =
      .value .romania ∧
    evalServicePlaceOfSupply (ymd 2026 6 1)
      ⟨.romania, .otherEU 2, some .nonTaxable,
       .tbeElectronic ⟨some true, some false, some (.leiBani 4633700), some (.leiBani 4633701)⟩⟩ =
      .value (.otherEU 2) ∧
    evalServicePlaceOfSupply (ymd 2026 6 1)
      ⟨.romania, .otherEU 1, some .nonTaxable, .vehicleHire .landOrOther 30 .romania⟩ = .value .romania ∧
    evalServicePlaceOfSupply (ymd 2026 6 1)
      ⟨.romania, .otherEU 1, some .nonTaxable, .vehicleHire .landOrOther 31 .romania⟩ = .value (.otherEU 1) := by
  decide +kernel

/-- Regression D4 (`Art. 287(d),(f)`):
    - `≤ 1,000 lei` unpaid claim with `commercialMeasures = some false` is DENIED (`false`) even when
      `activeJudicialProceedings = some true` (`Art. 287(f)` small-debt limb requires commercial measures);
    - `> 1,000 lei` requires active judicial proceedings;
    - Exact 12-month anniversary (`2026-03-15` false, `2026-03-16` true), 5-year window, and leap-day block! -/
theorem div04_art287_bad_debt_and_insolvency :
    evalArt287BaseReduction ⟨2026, 6, 1⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 50000, some false, some true⟩) =
      .value false ∧
    evalArt287BaseReduction ⟨2026, 3, 15⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 100000, some true, none⟩) =
      .value false ∧
    evalArt287BaseReduction ⟨2026, 3, 16⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 100000, some true, none⟩) =
      .value true ∧
    evalArt287BaseReduction ⟨2026, 6, 1⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 100001, some true, some false⟩) =
      .value false ∧
    evalArt287BaseReduction ⟨2026, 6, 1⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2024, 2, 29⟩, some false, 10000, some true, none⟩) =
      .blocked (.outOfScope BlockId.termWithoutCorrespondingDay) := by
  decide +kernel

/-- Regression D5 (`Art. 291(3)` repealed vs reclassified + `Legea 141/2025` / `Legea 161/2026` housing). -/
theorem div05_art291_reclassified_and_repealed_block :
    evalSupplyVat (ymd 2025 8 1) (.reclassified .former5to11) 100000 = .value 11000 ∧
    evalSupplyVat (ymd 2025 8 1) .repealedArt291_3Unreclassified 100000 =
      .blocked (.unresolvedRef BlockId.repealed291_3) ∧
    evalSupplyVat (ymd 2025 7 31) .repealedArt291_3Unreclassified 100000 = .value 5000 ∧
    evalHousingSupplyVat (ymd 2026 9 30) true true 50000000 = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalHousingSupplyVat (ymd 2026 10 1) true true 50000000 = .value 10500000 := by
  decide +kernel

/-- Regression D6 (`Art. 294(2)(a) pct. 1`, `(2)(b)`, `(2^1)`):
    - New means of transport by Art. 310 SME to private consumer without buyer VIES ID IS exempt (fixes SpecB bug!);
    - Erroneous D390 properly justified to ANAF IS exempt (fixes SpecA omission!);
    - Erroneous D390 NOT justified (`some false, some false`) is NOT exempt! -/
theorem div06_art294_new_transport_small_enterprise_and_justified_d390 :
    evalLicZeroRate (ymd 2026 6 1)
      { destination := .otherEU 3, isNewMeansOfTransport := true,
        customerTaxableInOtherMemberState := some false, supplierIsArt310SmallEnterprise := true,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := none, d390Correct := none,
        d390DeficiencyJustified := none, hasJustifyingDocuments := some true , isExciseGoods := false } = .value true ∧
    evalLicZeroRate (ymd 2026 6 1)
      { destination := .otherEU 3, isNewMeansOfTransport := false,
        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := some true, d390Correct := some false,
        d390DeficiencyJustified := some true, hasJustifyingDocuments := some true , isExciseGoods := false } = .value true ∧
    evalLicZeroRate (ymd 2026 6 1)
      { destination := .otherEU 3, isNewMeansOfTransport := false,
        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := some true, d390Correct := some false,
        d390DeficiencyJustified := some false, hasJustifyingDocuments := some true , isExciseGoods := false } = .value false := by
  decide +kernel

/-- Regression D7 (`Art. 298` zero-VAT collapse + `Art. 299(1)` formal invoice gate + `Art. 300` pro-rata). -/
theorem div07_art298_collapse_and_art299_invoice :
    evalVehicleInputVat (ymd 2026 6 1)
      { vehicleId := 7, inputVatBani := 0, maxAuthorizedMassKg := 1800, seatCountInclDriver := 5,
        exception := .none, exclusiveBusinessUse := none, documentHeldArt299 := some true,
        proRataPct := some 100 , isExemptNoDeductActivity := false } = .value 0 ∧
    evalVehicleInputVat (ymd 2026 6 1)
      { vehicleId := 7, inputVatBani := 10000, maxAuthorizedMassKg := 1800, seatCountInclDriver := 5,
        exception := .none, exclusiveBusinessUse := none, documentHeldArt299 := some true,
        proRataPct := some 100 , isExemptNoDeductActivity := false } =
      .ask (.exclusiveBusinessUse 7) (.value 10000) (.value 5000) ∧
    evalVehicleInputVat (ymd 2026 6 1)
      { vehicleId := 7, inputVatBani := 10000, maxAuthorizedMassKg := 4000, seatCountInclDriver := 5,
        exception := .none, exclusiveBusinessUse := some false, documentHeldArt299 := some false,
        proRataPct := some 100 , isExemptNoDeductActivity := false } = .value 0 ∧
    evalGeneralInputVat (ymd 2026 6 1) .taxableOrZeroRated 21000 none 100 0 =
      .blocked (.missing [fkArt299InvoiceDoc]) ∧
    evalGeneralInputVat (ymd 2026 3 1) .exemptNoDeductArt292 100000 none 0 0 = .value 0 ∧
    evalGeneralInputVat (ymd 2025 3 1) .passThroughDisbursement 10000 none 0 0 = .value 0 ∧
    evalGeneralInputVat (ymd 2025 3 1) .taxableOrZeroRated 10000 (some true) 0 0 =
      .blocked (.missing [.historicalText 297 4]) := by
  decide +kernel

/-- Regression D8 (`Art. 305(1)(a)` zero-value modernization fix + `Art. 305(4)(c)` sale-VAT cap). -/
theorem div08_art305_zero_modernization_and_sale_cap :
    capitalGoodPeriodYears (.immovableModernization 0 0) = 0 ∧
    capitalGoodPeriodYears (.immovableModernization 19999 100000) = 0 ∧
    capitalGoodPeriodYears (.immovableModernization 20000 100000) = 20 ∧
    evalCapitalGoodLumpSumAdjustment ⟨2031, 6, 1⟩ .immovable20Yr 2026 20000000 .positiveRecovery (some 12000000) true =
      .value 12000000 ∧
    evalCapitalGoodLumpSumAdjustment ⟨2024, 6, 1⟩ .movable5Yr 2023 1000000 .negativeClawback =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression D9 (`Art. 331(2)(e),(l)` ANAF trader list + `Art. 331(1)` taxable-op precondition + sunset). -/
theorem div09_art331_anaf_trader_list_and_taxable_gate :
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .electricityTrader, invoiceQualifyingBaseBani := 10000,
        buyerOnAnafTraderList := some false } = .value false ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .electricityTrader, invoiceQualifyingBaseBani := 10000,
        buyerOnAnafTraderList := none } = .blocked (.missing [fkTraderAnreList]) ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := false,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .taxedRealEstate, invoiceQualifyingBaseBani := 10000,
        buyerOnAnafTraderList := none } = .value false ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 12 31, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .mobilePhones, invoiceQualifyingBaseBani := 2250000,
        buyerOnAnafTraderList := none } = .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2027 1 1, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .mobilePhones, invoiceQualifyingBaseBani := 2250000,
        buyerOnAnafTraderList := none } = .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2030 12 31, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .mobilePhones, invoiceQualifyingBaseBani := 2250000,
        buyerOnAnafTraderList := none } = .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2031 1 1, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .mobilePhones, invoiceQualifyingBaseBani := 2250000,
        buyerOnAnafTraderList := none } = .value false := by
  decide +kernel

/-- Regression D10 (`Art. 307(2),(6)` & `Art. 310^2` — FIXES SPECA CRITICAL FALLTHROUGH BUG!):
    Non-RO-established EU SME applying `Art. 310^2` in Romania resolves to `.exemptSmallEnterpriseArt310_2`
    (NOT `.supplierArt307_1` and NOT `.beneficiaryArt307_2`)! -/
theorem div10_art307_non_established_art310s2_small_enterprise_fixed :
    let drcFalse : DomesticReverseChargeFacts :=
      { chargeabilityDay := ymd 2026 6 1, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := false, buyerRegisteredArt316 := true,
        category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none }
    evalPersonLiable
      { supplyDay := ymd 2026 6 1, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := true, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := true, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true,
        domesticRC := drcFalse , buyerRegisteredArt317 := false, isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false } = .value .exemptSmallEnterpriseArt310_2 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 1, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := true, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true,
        domesticRC := drcFalse , buyerRegisteredArt317 := false, isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false } = .value .beneficiaryArt307_2 := by
  decide +kernel

/-- Regression D11 (`Art. 316(4)` non-established carveouts + `Art. 316(1^1)(d)` `r + 5` + `Art. 310(3)`):
    Fixes SpecA's non-established registration bug while preserving `Art. 310(3)` exempt-292 immunity
    and chronological `Art. 310(2),(6)` fixed-asset exclusion! -/
theorem div11_art316_4_carveouts_and_art310_3_immunity :
    evalVatRegistration
      { actionDay := ymd 2026 6 1, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000,
        nonEstAppliesArt310_2 := true , nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false } = .value .noRegistrationNeededNonEstArt310_2Or307 ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 1, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000,
        nonEstBuyerLiableArt307 := true , nonEstAppliesArt310_2 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false } = .value .noRegistrationNeededNonEstArt310_2Or307 ∧
    evalVatRegistration
      { actionDay := ymd 2026 3 2, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000 , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false } =
      .value (.mandatoryArt316 (some (ymd 2026 3 7))) ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 1, establishedInRomania := true, exclusivelyExemptArt292 := true,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 999999999 , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false } =
      .value .noRegistrationNeededExemptArt292 ∧
    evalSmallEnterpriseExceeding310 false
      [⟨ymd 2026 2 10, 30000000, .qualifying⟩,
       ⟨ymd 2026 5 14, 20000000, .tangibleFixedAssetDisposal⟩,
       ⟨ymd 2026 6 20, 9500000, .qualifying⟩,
       ⟨ymd 2026 7 1, 100, .qualifying⟩] = .value (some ⟨3, ymd 2026 7 1⟩) := by
  decide +kernel

/-- Regression D12 (`Art. 322(2),(3),(7)` + `Corpus.BatchAProvenance.bnrPriorYearEndEurRon4` + `Art. 303(7)` D300). -/
theorem div12_art322_bnr_new_registrant_ica_and_d300 :
    let bnr2025 : BnrRate := ⟨bnrPriorYearEndEurRon4, by decide +kernel⟩
    evalFiscalPeriod (ymd 2026 1 1) 50985000 false (some bnr2025) = .value .quarterly ∧
    evalFiscalPeriod (ymd 2026 1 1) 50985001 false (some bnr2025) = .value .monthly ∧
    evalFiscalPeriod (ymd 2026 1 1) 40000000 false none = .value .quarterly ∧
    evalFiscalPeriodNewRegistrant (ymd 2026 7 1) 25492500 6 (some bnr2025) = .value .quarterly ∧
    evalFiscalPeriodNewRegistrant (ymd 2026 7 1) 25492501 6 (some bnr2025) = .value .monthly ∧
    evalIcaMidYearPeriodSwitch .month2 = .biMonthlyM1M2ThenMonthlyFromM3 ∧
    (evalD300 { collectedVatRat := 0, deductibleVatRat := 500000, reverseChargeCollectedRat := 0,
                reverseChargeDeductibleRat := 0, inputAdjustmentsRat := 0, priorPayableCarryRat := 0,
                priorNegativeCarryRat := 0 , isPreOpeningInsolvencyReturn := false }).canRequestRefund = false ∧
    (evalD300 { collectedVatRat := 0, deductibleVatRat := 500001, reverseChargeCollectedRat := 0,
                reverseChargeDeductibleRat := 0, inputAdjustmentsRat := 0, priorPayableCarryRat := 0,
                priorNegativeCarryRat := 0 , isPreOpeningInsolvencyReturn := false }).canRequestRefund = true := by
  decide +kernel

/-!
## 11. Astra Audit Closure Regression Proofs (ALL 5 BLOCKERs + ALL 5 BUGs)
-/

/-- **Audit BLOCKER 1 (`Art. 282(4)(c)-(d), (5)` & `Art. 282(3^1)(b)`, `HG Titlul VII pct. 26`)**:
    - Monthly filer crossing 5M on `2026-06-15` stays ON cash accounting through `2026-07-31`
      and exits on `2026-08-01`;
    - Quarterly filer crossing 5M on `2026-06-15` stays ON cash accounting through `2026-09-30`
      and exits on `2026-10-01`;
    - Without `crossingDate`, exceeding 5M blocks `[fkCashCrossingDate]` (never drops immediately to `false`!);
    - Under `Art. 282(4)(c)-(d)`, an in-year Art. 316 registrant with `9M` prior-year turnover is EXCLUDED
      (`.value .ineligible` / `.value false`) on BOTH `(3^1)(b)` entry routes, while a compliant in-year
      registrant (`priorYearTurnoverBani ≤ cap`, `currentYearTurnoverBani ≤ cap`) IS eligible! -/
theorem cash_accounting_exit_and_in_year_entrant :
    let monthlyCross : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := true, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 500000001, fiscalPeriod := .monthly,
        crossingDate := some ⟨2026, 6, 15⟩ }
    let quarterlyCross : CashAccountingEligibilityFacts :=
      { monthlyCross with fiscalPeriod := .quarterly }
    let excludedInYearAtReg : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 900000000,
        currentYearTurnoverBani := 0, entryRoute := .inYearRegistrantAtRegArt282_3s1b }
    let excludedInYearLater : CashAccountingEligibilityFacts :=
      { excludedInYearAtReg with entryRoute := .inYearRegistrantLaterArt282_3s1b }
    let compliantInYearAtReg : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 400000000,
        currentYearTurnoverBani := 100000000, entryRoute := .inYearRegistrantAtRegArt282_3s1b }
    evalCashAccountingStatus ⟨2026, 6, 15⟩ monthlyCross =
      .value (.activeUntilExitDay (ymd 2026 6 15) (ymd 2026 7 31)) ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ monthlyCross = .value true ∧
    evalCashAccountingEligible ⟨2026, 7, 31⟩ monthlyCross = .value true ∧
    evalCashAccountingStatus ⟨2026, 8, 1⟩ monthlyCross =
      .value (.exitedAfterPeriodEnd (ymd 2026 6 15) (ymd 2026 7 31)) ∧
    evalCashAccountingEligible ⟨2026, 8, 1⟩ monthlyCross = .value false ∧
    evalCashAccountingStatus ⟨2026, 9, 30⟩ quarterlyCross =
      .value (.activeUntilExitDay (ymd 2026 6 15) (ymd 2026 9 30)) ∧
    evalCashAccountingEligible ⟨2026, 10, 1⟩ quarterlyCross = .value false ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ { monthlyCross with crossingDate := none } =
      .blocked (.missing [fkCashCrossingDate]) ∧
    evalCashAccountingStatus ⟨2026, 6, 15⟩ excludedInYearAtReg = .value .ineligible ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ excludedInYearAtReg = .value false ∧
    evalCashAccountingStatus ⟨2026, 6, 15⟩ excludedInYearLater = .value .ineligible ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ excludedInYearLater = .value false ∧
    evalCashAccountingStatus ⟨2026, 6, 15⟩ compliantInYearAtReg =
      .value (.eligibleNewEntrant .inYearRegistrantAtRegArt282_3s1b) ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ compliantInYearAtReg = .value true := by
  decide +kernel

/-- **Audit BLOCKER 2 (`Art. 294(1)(a)-(b)` & `Art. 294(2)(a)-(c), (2^1)`)**:
    - RO-established buyer collecting goods for export does NOT qualify under `(1)(b)` (`false`);
    - Non-RO-established buyer collecting goods for export DOES qualify under `(1)(b)` (`true`);
    - Supplier-transported export qualifies under `(1)(a)` (`true`);
    - New vehicle WITH communicated valid buyer VIES ID, incorrect D390, and unjustified deficiency
      is governed by `(2)(a)+(2^1)` -> `false` (NOT `true`!);
    - New vehicle WITHOUT communicated buyer VIES ID (`some false`) falls under `(2)(b)` -> `true`;
    - Qualifying excise goods under Title VIII rules without buyer VIES ID fall under `(2)(c)` -> `true`! -/
theorem art294_export_and_lic_routes :
    evalExportZeroRate (ymd 2026 6 15)
      { destination := .nonEU, isPrivatePleasureTransportEquipmentByBuyer := false,
        hasExportTransportProof := some true, hasJustifyingDocuments := some true,
        transportRoute := .buyerOrOnBehalfArt294_1b (some false) } = .value false ∧
    evalExportZeroRate (ymd 2026 6 15)
      { destination := .nonEU, isPrivatePleasureTransportEquipmentByBuyer := false,
        hasExportTransportProof := some true, hasJustifyingDocuments := some true,
        transportRoute := .buyerOrOnBehalfArt294_1b (some true) } = .value true ∧
    evalExportZeroRate (ymd 2026 6 15)
      { destination := .nonEU, isPrivatePleasureTransportEquipmentByBuyer := false,
        hasExportTransportProof := some true, hasJustifyingDocuments := some true,
        transportRoute := .supplierOrOnBehalfArt294_1a } = .value true ∧
    evalLicZeroRate (ymd 2026 6 15)
      { destination := .otherEU 4, isNewMeansOfTransport := true,
        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := some true, d390Correct := some false,
        d390DeficiencyJustified := some false, hasJustifyingDocuments := some true , isExciseGoods := false } = .value false ∧
    evalLicZeroRate (ymd 2026 6 15)
      { destination := .otherEU 4, isNewMeansOfTransport := true,
        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := some false, d390Correct := some false,
        d390DeficiencyJustified := some false, hasJustifyingDocuments := some true , isExciseGoods := false } = .value true ∧
    evalLicZeroRate (ymd 2026 6 15)
      { destination := .otherEU 4, isNewMeansOfTransport := false,
        customerTaxableInOtherMemberState := some true, supplierIsArt310SmallEnterprise := false,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := some false, d390Correct := none,
        d390DeficiencyJustified := none, hasJustifyingDocuments := some true,
        isExciseGoods := true, exciseTransportUnderTitleVIII := some true } = .value true := by
  decide +kernel

/-- **Audit BLOCKER 3 (`Arts. 307(3),(6)` & `Art. 331` consistency)**:
    - `Art. 307(6)` NEVER shifts VAT onto an ordinary `privateConsumer` in RO (remains `.supplierArt307_1`);
    - `Art. 307(3)` shifts VAT onto RO VAT-registered buyer for `Art. 275(1)(e)-(f)` network energy
      EVEN WHEN the non-established supplier is RO-registered under `Art. 316`;
    - Contradictory outer vs nested `Art. 331` registration flags return `.blocked (.conflict 3071 3311)`! -/
theorem art307_consumer_network_and_conflict :
    let drcPrivate : DomesticReverseChargeFacts :=
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := false, buyerRegisteredArt316 := false,
        category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none }
    let drcRegBoth : DomesticReverseChargeFacts :=
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none }
    let drcContradictory : DomesticReverseChargeFacts :=
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .scrapWaste, invoiceQualifyingBaseBani := 500000, buyerOnAnafTraderList := none }
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .privateConsumer,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := false,
        domesticRC := drcPrivate , buyerRegisteredArt317 := false, isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false } = .value .supplierArt307_1 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := true,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true,
        isNetworkEnergyArt275_1ef := true,
        domesticRC := drcRegBoth , buyerRegisteredArt317 := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false } = .value .beneficiaryArt307_3 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := true, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := false,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true,
        domesticRC := drcContradictory , buyerRegisteredArt317 := false, isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false, supplyCoveredByOssOrIoss := false } = .blocked (.conflict 3071 3311) := by
  decide +kernel

/-- **Audit BLOCKER 4 (`Art. 298` + `HG Titlul VII pct. 68(4)` pro-rata before 50% vehicle cap)**:
    - `1,000` input VAT × `34%` pro-rata × `50%` = `170` on a 3,500 kg, 9-seat mixed-use car;
    - `1,000` input VAT × `34%` pro-rata = `340` when `> 3,500 kg` (outside 50% cap);
    - `0` on a wholly exempt `Art. 292` activity even for a `> 3,500 kg` vehicle! -/
theorem art298_prorata_before_vehicle_cap :
    evalVehicleInputVat (ymd 2026 6 15)
      { vehicleId := 1, inputVatBani := 1000, maxAuthorizedMassKg := 3500, seatCountInclDriver := 9,
        exception := .none, exclusiveBusinessUse := some false, documentHeldArt299 := some true,
        isExemptNoDeductActivity := false, proRataPct := some 34 } = .value 170 ∧
    evalVehicleInputVat (ymd 2026 6 15)
      { vehicleId := 2, inputVatBani := 1000, maxAuthorizedMassKg := 3501, seatCountInclDriver := 9,
        exception := .none, exclusiveBusinessUse := some false, documentHeldArt299 := some true,
        isExemptNoDeductActivity := false, proRataPct := some 34 } = .value 340 ∧
    evalVehicleInputVat (ymd 2026 6 15)
      { vehicleId := 3, inputVatBani := 1000, maxAuthorizedMassKg := 4000, seatCountInclDriver := 9,
        exception := .none, exclusiveBusinessUse := some true, documentHeldArt299 := some true,
        isExemptNoDeductActivity := true, proRataPct := some 34 } = .value 0 := by
  decide +kernel

/-- **Audit BLOCKER 5 (`Arts. 310/316` calendar-year reset, mandatory precedence, pre-op & OSS)**:
    - `300,000 lei` on `2025-12-31` + `100,000 lei` on `2026-01-01` resets at New Year -> `none` (no crossing!);
    - `400,000 lei` realized turnover with `optedForNormalRegime = true` -> mandatory crossing (NOT optional!);
    - Pre-operation declared over cap (`Art. 316(1)(a)(1)`) -> `.mandatoryArt316 none`;
    - Non-established seller using another MS's OSS scheme (`Art. 316(5)`) -> `.noRegistrationNeededNonEstOssArt316_5`! -/
theorem art310_year_reset_and_art316_precedence :
    civilYearOfDay (ymd 2025 12 31) = 2025 ∧
    civilYearOfDay (ymd 2026 1 1) = 2026 ∧
    evalSmallEnterpriseExceeding310 false
      [⟨ymd 2025 12 31, 30000000, .qualifying⟩,
       ⟨ymd 2026 1 1, 10000000, .qualifying⟩] = .value none ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 15, establishedInRomania := true, exclusivelyExemptArt292 := false,
        optedForNormalRegime := true, qualifyingAnnualTurnoverBani := 40000000,
        crossingDay := some (ymd 2026 6 15) , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false } =
      .value (.mandatoryArt316 (some (ymd 2026 6 15))) ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 15, establishedInRomania := true, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 0,
        preOperationDeclaredOverCap := true , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false } = .value (.mandatoryArt316 none) ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 15, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000,
        usesOtherMsOssScheme := true, supplyCoveredByOtherMsOss := true , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false } =
      .value .noRegistrationNeededNonEstOssArt316_5 ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 15, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000,
        usesOtherMsOssScheme := true, supplyCoveredByOtherMsOss := false , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false } =
      .value (.mandatoryArt316 (some (ymd 2026 6 20))) := by
  decide +kernel

/-- **Audit BUG 1 (`Art. 278(5)(g)` long-term pleasure-boat hire)**:
    91-day hire of a pleasure boat to a private resident of another MS, handed over at the Romanian
    operator's operating establishment in Romania, has place of supply `.romania`! -/
theorem bug01_art278_5g_pleasure_boat_long_term :
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.romania, .otherEU 1, some .nonTaxable,
       .vehicleHire .pleasureBoat 91 .romania (some .romania)⟩ = .value .romania ∧
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.romania, .otherEU 1, some .nonTaxable,
       .vehicleHire .pleasureBoat 91 (.otherEU 2) (some .romania)⟩ = .value (.otherEU 1) ∧
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.romania, .otherEU 1, some .taxable,
       .vehicleHire .pleasureBoat 91 .romania (some .romania)⟩ = .value (.otherEU 1) := by
  decide +kernel

/-- **Audit BUG 2 (`Art. 286(1)(e)` pct. 1–3 affiliated market valuation)**:
    - Affiliated parties with BOTH full deduction rights (`100` vs MV `120`) stay at `100` (NO override!);
    - Underpriced sale (`100 < 120`) when buyer lacks full deduction (`pct. 1`) overrides to `120`;
    - Overpriced sale (`150 > 120`) when supplier lacks full deduction (`pct. 3`) overrides to `120`! -/
theorem bug02_art286_1e_affiliated_conditions :
    evalTaxableBase (ymd 2026 6 15) [.consideration 100]
      (some { marketValueBani := 120, buyerHasFullDeductionRight := some true,
              supplierHasFullDeductionRight := some true }) = .value 100 ∧
    evalTaxableBase (ymd 2026 6 15) [.consideration 100]
      (some { marketValueBani := 120, buyerHasFullDeductionRight := some false,
              supplierHasFullDeductionRight := some true }) = .value 120 ∧
    evalTaxableBase (ymd 2026 6 15) [.consideration 150]
      (some { marketValueBani := 120, buyerHasFullDeductionRight := some true,
              supplierHasFullDeductionRight := some false }) = .value 120 := by
  decide +kernel

/-- **Audit BUG 3 (`Art. 305(4)(c)` mandatory sale output-VAT cap)**:
    - Taxable sale (`isTaxableSale = true`) with `saleCollectedVatCap = none` blocks `[fkArt305SaleOutputVat]`
      instead of returning uncapped `8,000`;
    - Supplying collected output VAT `2,000` caps recovery at `2,000`;
    - Non-sale recovery event (`isTaxableSale = false`) legitimately recovers `8,000`! -/
theorem bug03_art305_4c_taxable_sale_requires_cap :
    evalCapitalGoodLumpSumAdjustment ⟨2026, 6, 15⟩ .movable5Yr 2025 10000 .positiveRecovery none true =
      .blocked (.missing [fkArt305SaleOutputVat]) ∧
    evalCapitalGoodLumpSumAdjustment ⟨2026, 6, 15⟩ .movable5Yr 2025 10000 .positiveRecovery (some 2000) true =
      .value 2000 ∧
    evalCapitalGoodLumpSumAdjustment ⟨2026, 6, 15⟩ .movable5Yr 2025 10000 .positiveRecovery none false =
      .value 8000 := by
  decide +kernel

/-- **Audit BUG 4 (`Art. 331(2)(e)` energy trader routes)**:
    - First-year ANRE-licensed trader with buyer-to-seller declaration qualifies (`true`) even when
      `buyerOnAnafTraderList = some false`;
    - Specified ANRE market operator / single acquirer qualifies (`true`);
    - Existing annual-list trader with `buyerOnAnafTraderList = some false` remains `false`! -/
theorem bug04_art331_2e_energy_trader_routes :
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .electricityTrader, invoiceQualifyingBaseBani := 100000,
        buyerOnAnafTraderList := some false,
        energyTraderRoute := .firstYearLicenceSellerDeclaration (some true) (some true) } = .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .electricityTrader, invoiceQualifyingBaseBani := 100000,
        buyerOnAnafTraderList := some false,
        energyTraderRoute := .marketOperatorOrSingleAcquirer } = .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .electricityTrader, invoiceQualifyingBaseBani := 100000,
        buyerOnAnafTraderList := some false,
        energyTraderRoute := .annualAnafTraderList } = .value false := by
  decide +kernel

/-- **Audit BUG 5 (`Art. 303(7)` pre-opening insolvency return mandatory refund)**:
    A pre-opening insolvency return with `1,000 lei` (`100,000` bani, `≤ 5,000 lei`) negative balance
    has `canRequestRefund = true`, `mandatoryRefundNoCarryforward = true`, and
    `negativeTreatment = .mandatoryRefundInsolvencyArt303_7` (no carryforward into opening period!). -/
theorem bug05_art303_7_pre_opening_insolvency_refund :
    let preInsolv := evalD300
      { collectedVatRat := 0, deductibleVatRat := 100000, reverseChargeCollectedRat := 0,
        reverseChargeDeductibleRat := 0, inputAdjustmentsRat := 0, priorPayableCarryRat := 0,
        priorNegativeCarryRat := 0, isPreOpeningInsolvencyReturn := true }
    let ordinary := evalD300
      { collectedVatRat := 0, deductibleVatRat := 100000, reverseChargeCollectedRat := 0,
        reverseChargeDeductibleRat := 0, inputAdjustmentsRat := 0, priorPayableCarryRat := 0,
        priorNegativeCarryRat := 0, isPreOpeningInsolvencyReturn := false }
    preInsolv.canRequestRefund = true ∧
    preInsolv.mandatoryRefundNoCarryforward = true ∧
    preInsolv.negativeTreatment = .mandatoryRefundInsolvencyArt303_7 ∧
    ordinary.canRequestRefund = false ∧
    ordinary.mandatoryRefundNoCarryforward = false ∧
    ordinary.negativeTreatment = .mandatoryCarryforwardArt303_7 := by
  decide +kernel

/-!
## 12. Astra Recheck V2 Closure Regression Proofs (2 BLOCKERs + 2 BUGs + 1 Interpretation Note)
-/

/-- **Recheck V2 BLOCKER 1 (`Art. 282(4)(c),(d)` prior-year exclusion before `Art. 282(3^1)(b)`)**:
    Astra's exact reproducer: June 15, 2026, RO-established in-year Art. 316 registrant outside VAT group,
    `9,000,000 lei` prior-year turnover, `0` current turnover, no existing election -> `.value .ineligible`
    (`evalCashAccountingEligible = .value false`) on BOTH `(3^1)(b)` entry routes, while a compliant
    in-year registrant (`prior = 0`, `current = 0`) is eligible on BOTH routes! -/
theorem recheck_case2_art282_4_prior_year_exclusion :
    let baseExcluded : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 900000000,
        currentYearTurnoverBani := 0, entryRoute := .inYearRegistrantAtRegArt282_3s1b }
    let baseCompliant : CashAccountingEligibilityFacts :=
      { baseExcluded with priorYearTurnoverBani := 0 }
    evalCashAccountingStatus ⟨2026, 6, 15⟩ baseExcluded = .value .ineligible ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ baseExcluded = .value false ∧
    evalCashAccountingStatus ⟨2026, 6, 15⟩
      { baseExcluded with entryRoute := .inYearRegistrantLaterArt282_3s1b } = .value .ineligible ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩
      { baseExcluded with entryRoute := .inYearRegistrantLaterArt282_3s1b } = .value false ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ baseCompliant = .value true ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩
      { baseCompliant with entryRoute := .inYearRegistrantLaterArt282_3s1b } = .value true := by
  decide +kernel

/-- **Recheck V2 BLOCKER 2 (`Arts. 316(5)` & `307(6)` transaction-scoped OSS facts)**:
    - Non-established ordinary seller using OSS elsewhere selling from RO stock (`supplyCoveredByOtherMsOss = false`)
      to an RO consumer STILL requires `Art. 316(4)` registration (`.mandatoryArt316`);
    - For the SAME domestic RO-stock goods (`supplyCoveredByOssOrIoss = false`) sold to an RO-established
      taxable business unregistered under Art. 316/317, the buyer owes VAT under `Art. 307(6)`!
    - For an OSS-covered distance sale / `Art. 278(4)-(5)` service (`supplyCoveredByOssOrIoss = true`) by an
      OSS-registered seller to an unregistered RO taxable business, liability stays on the supplier (`Art. 307(6)`
      sentence 2), while a VAT-registered RO buyer still owes under `Art. 307(6)`! -/
theorem recheck_case2_art316_5_and_art307_6_transaction_scoped :
    let drcUnregBoth : DomesticReverseChargeFacts :=
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := false, buyerRegisteredArt316 := false,
        category := none, invoiceQualifyingBaseBani := 0, buyerOnAnafTraderList := none }
    let drcBuyerReg : DomesticReverseChargeFacts :=
      { drcUnregBoth with buyerRegisteredArt316 := true }
    evalVatRegistration
      { actionDay := ymd 2026 6 15, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000,
        usesOtherMsOssScheme := true, supplyCoveredByOtherMsOss := false , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false } =
      .value (.mandatoryArt316 (some (ymd 2026 6 20))) ∧
    evalVatRegistration
      { actionDay := ymd 2026 6 15, establishedInRomania := false, exclusivelyExemptArt292 := false,
        optedForNormalRegime := false, qualifyingAnnualTurnoverBani := 10000000,
        usesOtherMsOssScheme := true, supplyCoveredByOtherMsOss := true , nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false } =
      .value .noRegistrationNeededNonEstOssArt316_5 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := true,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        supplyCoveredByOssOrIoss := false, domesticRC := drcUnregBoth , isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false } =
      .value .beneficiaryArt307_6 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := true,
        isB2BServiceArt278_2 := false, buyerType := .privateConsumer,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        supplyCoveredByOssOrIoss := false, domesticRC := drcUnregBoth , isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false } =
      .value .supplierArt307_1 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := true,
        isB2BServiceArt278_2 := false, buyerType := .taxablePerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := false, buyerRegisteredArt317 := false,
        supplyCoveredByOssOrIoss := true, domesticRC := drcUnregBoth , isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false } =
      .value .supplierArt307_1 ∧
    evalPersonLiable
      { supplyDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierEstablishedInRO := false, supplierRegisteredArt316 := false,
        supplierUsesArt310_2SmallEnterprise := false, supplierUsesOssOrIoss := true,
        isB2BServiceArt278_2 := false, buyerType := .nonTaxableLegalPerson,
        buyerEstablishedInRO := true, buyerRegisteredArt316 := true, buyerRegisteredArt317 := false,
        supplyCoveredByOssOrIoss := true, domesticRC := drcBuyerReg , isNetworkEnergyArt275_1ef := false, isTriangulationArt307_4 := false, isExitFromSuspensionRegimeArt307_5 := false } =
      .value .beneficiaryArt307_6 := by
  decide +kernel

/-- **Recheck V2 BUG 1 (`Art. 294(2)(c)` excise goods to non-taxable legal person without VAT ID)**:
    - Qualifying excise goods under Title VIII transport to a non-taxable legal person in another MS
      (`customerTaxableInOtherMemberState = some false, customerIsNonTaxableLegalPerson = some true`)
      without a VAT ID return `.value true`;
    - Same supply to an ordinary private individual (`some false, some false`) returns `.value false`;
    - Same supply with unknown legal-person status (`some false, none`) blocks `[fkLicBuyerTaxable]`! -/
theorem recheck_case2_bug01_art294_2c_excise_non_taxable_legal_person :
    let baseExcise : LicFacts :=
      { destination := .otherEU 4, isNewMeansOfTransport := false,
        customerTaxableInOtherMemberState := some false, supplierIsArt310SmallEnterprise := false,
        isMarginSchemeArt312 := false, hasTransportProof := some true,
        hasValidBuyerViesId := some false, d390Correct := none,
        d390DeficiencyJustified := none, hasJustifyingDocuments := some true,
        isExciseGoods := true, exciseTransportUnderTitleVIII := some true,
        customerIsNonTaxableLegalPerson := some true }
    evalLicZeroRate (ymd 2026 6 15) baseExcise = .value true ∧
    evalLicZeroRate (ymd 2026 6 15) { baseExcise with customerIsNonTaxableLegalPerson := some false } =
      .value false ∧
    evalLicZeroRate (ymd 2026 6 15) { baseExcise with customerIsNonTaxableLegalPerson := none } =
      .blocked (.missing [fkLicBuyerTaxable]) := by
  decide +kernel

/-- **Recheck V2 BUG 2 (`Art. 287(f)` small-debt commercial measures & `Art. 331(2)(l)` gas trader route)**:
    - 500 lei personal debt overdue > 12m with `commercialMeasures = some false` and `activeJudicialProceedings = some true`
      returns `.value false` (commercial measures strictly required for `≤ 1,000 lei`);
    - Natural-gas purchase with `buyerOnAnafTraderList = some false` returns `.value false` on electricity-only
      `.marketOperatorOrSingleAcquirer`, and `.value true` ONLY on gas-specific
      `.gasCentralizedMarketOperatorCounterparty` (or valid first-year license + seller decl / ANAF list)! -/
theorem recheck_case2_bug02_art287f_and_art331_2l_gas_route :
    evalArt287BaseReduction ⟨2026, 6, 15⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 50000, some false, some true⟩) =
      .value false ∧
    evalArt287BaseReduction ⟨2026, 6, 15⟩
      (.unpaidByIndividual ⟨.agreedPaymentTerm ⟨2025, 3, 15⟩, some false, 50000, some true, some false⟩) =
      .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .naturalGasTrader, invoiceQualifyingBaseBani := 100000,
        buyerOnAnafTraderList := some false,
        energyTraderRoute := .marketOperatorOrSingleAcquirer } = .value false ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .naturalGasTrader, invoiceQualifyingBaseBani := 100000,
        buyerOnAnafTraderList := some false,
        energyTraderRoute := .gasCentralizedMarketOperatorCounterparty } = .value true ∧
    evalDomesticReverseCharge
      { chargeabilityDay := ymd 2026 6 15, placeInRomania := true, isTaxableOp := true,
        supplierRegisteredArt316 := true, buyerRegisteredArt316 := true,
        category := some .electricityTrader, invoiceQualifyingBaseBani := 100000,
        buyerOnAnafTraderList := some false,
        energyTraderRoute := .gasCentralizedMarketOperatorCounterparty } = .value false := by
  decide +kernel

/-- **Recheck V2 Interpretation Note (`Art. 278(4)(d),(5)(g)` inland vs maritime pleasure boat)**:
    - 60-day inland-only pleasure boat handed over in RO with customer and supplier est. elsewhere
      surfaces `.blocked (.disputed BlockId.inlandVesselShortTermReading)` (RO "ambarcatiuni maritime"
      30-day limit vs EU Directive Art. 56(3) "vessels" 90-day limit);
    - 60-day maritime pleasure boat (`isMaritimeVessel = some true`) unambiguously returns `.value .romania`;
    - 60-day pleasure boat with unknown maritime status (`none`) blocks `[fkArt278MaritimeVessel]` when
      readings diverge, while an inland 60-day boat handed over at the supplier's RO establishment agrees
      on `.value .romania` under both readings! -/
theorem recheck_case2_interp_art278_inland_vs_maritime_pleasure_boat :
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.otherEU 2, .otherEU 1, some .nonTaxable,
       .vehicleHire .pleasureBoat 60 .romania (some (.otherEU 2)) (some false)⟩ =
      .blocked (.disputed BlockId.inlandVesselShortTermReading) ∧
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.otherEU 2, .otherEU 1, some .nonTaxable,
       .vehicleHire .pleasureBoat 60 .romania (some (.otherEU 2)) (some true)⟩ =
      .value .romania ∧
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.otherEU 2, .otherEU 1, some .nonTaxable,
       .vehicleHire .pleasureBoat 60 .romania (some (.otherEU 2)) none⟩ =
      .blocked (.missing [fkArt278MaritimeVessel]) ∧
    evalServicePlaceOfSupply (ymd 2026 6 15)
      ⟨.romania, .otherEU 1, some .nonTaxable,
       .vehicleHire .pleasureBoat 60 .romania (some .romania) (some false)⟩ =
      .value .romania := by
  decide +kernel

/-!
## 13. Astra Final Recheck Closure Regression Proofs (`OUG 8/2026 Art. 9(1)` & `Art. 282(4)(c)`)
-/

/-- **Final Recheck Finding 1 (`OUG 8/2026 Art. 9(1)-(2)` protected Jan–Feb 2026 crossing & conflict check)**:
    - Existing monthly filer with `100 lei` prior-year turnover who crossed `4.5M` on `2026-01-15`
      and stands at `4.8M` (`≤ 5.0M`) on `2026-03-01` stays eligible (`.value .activeContinuing` / `.value true`),
      matching the omitted-`crossingDate` result;
    - Same protection for a Feb 2026 crossing (`2026-02-20`) at `5.0M` on `2026-04-01`;
    - Any non-Jan-Feb 2026 `crossingDate` (e.g. `2026-06-15`) while `currentYearTurnoverBani ≤ curCap`
      returns `.blocked (.conflict 2825 2825)` (never silently `.value false`!). -/
theorem final_recheck_01_protected_jan_feb_crossing_and_conflict :
    let janCrossProtected : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := true, priorYearTurnoverBani := 10000,
        currentYearTurnoverBani := 480000000, fiscalPeriod := .monthly,
        crossingDate := some ⟨2026, 1, 15⟩ }
    let febCrossProtected : CashAccountingEligibilityFacts :=
      { janCrossProtected with currentYearTurnoverBani := 500000000, crossingDate := some ⟨2026, 2, 20⟩ }
    let contradictoryJunCross : CashAccountingEligibilityFacts :=
      { janCrossProtected with crossingDate := some ⟨2026, 6, 15⟩ }
    evalCashAccountingStatus ⟨2026, 3, 1⟩ janCrossProtected = .value .activeContinuing ∧
    evalCashAccountingEligible ⟨2026, 3, 1⟩ janCrossProtected = .value true ∧
    evalCashAccountingEligible ⟨2026, 3, 1⟩ { janCrossProtected with crossingDate := none } = .value true ∧
    evalCashAccountingEligible ⟨2026, 4, 1⟩ febCrossProtected = .value true ∧
    evalCashAccountingStatus ⟨2026, 8, 1⟩ contradictoryJunCross = .blocked (.conflict 2825 2825) ∧
    evalCashAccountingEligible ⟨2026, 8, 1⟩ contradictoryJunCross = .blocked (.conflict 2825 2825) := by
  decide +kernel

/-- **Final Recheck Finding 2 (`Art. 282(4)(c)-(d)` FY 2025 `4,500,000 lei` ceiling for 2026 entrants)**:
    - On `2026-06-15`, an applicant (`inYearRegistrantAtRegArt282_3s1b`, `inYearRegistrantLaterArt282_3s1b`,
      or `existingRegistrantArt282_3s1a`) with `currentYearTurnoverBani = 0` and
      `priorYearTurnoverBani = 4,500,000.01 lei` (`450,000,001` bani) is determinately excluded
      (`.value .ineligible` / `.value false`), NOT `.blocked (.disputed 28201)`!
    - At exactly `4,500,000.00 lei` (`450,000,000` bani), the 2026 applicant IS eligible (`.value true`). -/
theorem final_recheck_02_art282_4c_2026_prior_year_4_5m :
    let over45AtReg : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := false, priorYearTurnoverBani := 450000001,
        currentYearTurnoverBani := 0, entryRoute := .inYearRegistrantAtRegArt282_3s1b }
    let over45Later : CashAccountingEligibilityFacts :=
      { over45AtReg with entryRoute := .inYearRegistrantLaterArt282_3s1b }
    let over45Existing : CashAccountingEligibilityFacts :=
      { over45AtReg with entryRoute := .existingRegistrantArt282_3s1a }
    let at45AtReg : CashAccountingEligibilityFacts :=
      { over45AtReg with priorYearTurnoverBani := 450000000 }
    evalCashAccountingStatus ⟨2026, 6, 15⟩ over45AtReg = .value .ineligible ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ over45AtReg = .value false ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ over45Later = .value false ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ over45Existing = .value false ∧
    evalCashAccountingEligible ⟨2026, 6, 15⟩ at45AtReg = .value true := by
  decide +kernel

/-- **Final V2 Rollover Regression (`Art. 282(5)` December-to-January crossing)**:
    A monthly filer who crossed the 2026 ceiling on `2026-12-15` (closing 2026 at `6,000,000 lei`)
    with `0` turnover so far in 2027 remains active on `2027-01-15` and `2027-01-31` and exits on
    `2027-02-01` (consistency is checked against `priorYearTurnoverBani` vs 2026 cap, not 2027 turnover).
    Conversely, claiming a `2026-12-15` crossing with `priorYearTurnoverBani = 4,000,000 ≤ 5,000,000`
    blocks as contradictory `.conflict 2825 2825`. -/
theorem final_case2_december_to_january_rollover_crossing :
    let decCross : CashAccountingEligibilityFacts :=
      { establishedInRomania := true, registeredArt316 := true, inSingleVatGroup := false,
        alreadyApplyingCash := true, priorYearTurnoverBani := 600000000,
        currentYearTurnoverBani := 0, fiscalPeriod := .monthly,
        crossingDate := some ⟨2026, 12, 15⟩ }
    let badDecCross : CashAccountingEligibilityFacts :=
      { decCross with priorYearTurnoverBani := 400000000 }
    evalCashAccountingStatus ⟨2027, 1, 15⟩ decCross =
      .value (.activeUntilExitDay (ymd 2026 12 15) (ymd 2027 1 31)) ∧
    evalCashAccountingEligible ⟨2027, 1, 15⟩ decCross = .value true ∧
    evalCashAccountingEligible ⟨2027, 1, 31⟩ decCross = .value true ∧
    evalCashAccountingStatus ⟨2027, 2, 1⟩ decCross =
      .value (.exitedAfterPeriodEnd (ymd 2026 12 15) (ymd 2027 1 31)) ∧
    evalCashAccountingEligible ⟨2027, 2, 1⟩ decCross = .value false ∧
    evalCashAccountingStatus ⟨2027, 1, 15⟩ badDecCross = .blocked (.conflict 2825 2825) := by
  decide +kernel

/-- **Lane F Audit D8 Sync Regression (`Art. 305(2),(4)(c),(5)(c)`)**:
    After the 5-year movable capital-good adjustment period expires (`startYear = 2022` -> ends
    `2026`), a taxable sale on `2027-12-31` requires no adjustment (`.value 0`) even without a
    sale output-VAT cap, matching `VatSpecial`; inside the window (`2026-12-31`), omitting
    `saleCollectedVatCap` on a taxable sale still blocks on `fkArt305SaleOutputVat`. -/
theorem d8_expired_capital_good_sale_cap :
    evalCapitalGoodLumpSumAdjustment ⟨2027, 12, 31⟩ .movable5Yr 2022 50000
      .positiveRecovery none true = .value 0 ∧
    evalCapitalGoodLumpSumAdjustment ⟨2026, 12, 31⟩ .movable5Yr 2022 50000
      .positiveRecovery none true = .blocked (.missing [fkArt305SaleOutputVat]) ∧
    evalCapitalGoodLumpSumAdjustment ⟨2026, 12, 31⟩ .movable5Yr 2022 50000
      .positiveRecovery (some (-1)) true = .blocked (.conflict 30504 30505) ∧
    evalCapitalGoodLumpSumAdjustment ⟨2026, 12, 31⟩ .movable5Yr 2022 0
      .positiveRecovery none true = .value 0 := by
  decide +kernel

/-!
## 14. Tier 0/1 & Tier 2 Audit Closure Regression Proofs (`B5`, `G09`, `G10`, `G11`, `M4`, `F6`)
-/

/-- **Tier 0/1 BLOCKER B5 (`Art. 298(1),(3)(a)`, `HG VII pct. 68(4)-(6)`)**:
    `.emergencySecurityCourier` requires EXCLUSIVE business use (`some true`):
    - Mixed private/courier use (`some false`) on 2,500 kg, 2-seat M1 van gets **50%** (`10,500` bani = `105` lei, NOT `210`!);
    - Exclusive courier use (`some true`) gets **100%** (`21,000` bani = `210` lei);
    - Unknown exclusivity (`none`) blocks `.missing [fkArt298ExclusiveUse]`! -/
theorem check_B5_courier_vehicle_requires_exclusive_use :
    let d := ymd 2026 4 15
    let van : VehicleVatFacts := {
      vehicleId := 1, inputVatBani := 21000, maxAuthorizedMassKg := 2500, seatCountInclDriver := 2,
      exception := .emergencySecurityCourier, exclusiveBusinessUse := some false,
      documentHeldArt299 := some true, proRataPct := some 100
      isExemptNoDeductActivity := false
    }
    evalVehicleInputVat d van = .value 10500 ∧
    evalVehicleInputVat d { van with exclusiveBusinessUse := some true } = .value 21000 ∧
    evalVehicleInputVat d { van with exclusiveBusinessUse := none } = .blocked (.missing [fkArt298ExclusiveUse]) ∧
    isVehicleExemptFrom50PctCap van = false ∧
    isVehicleExemptFrom50PctCap { van with exclusiveBusinessUse := some true } = true := by
  decide +kernel

/-- **Tier 0/1 BUG G09 (`Arts. 294(1)(a)-(b),(3), 299(1)(a), 300`)**:
    No fact-asserting defaults on `VehicleVatFacts` or `ExportFacts`:
    - Omitting `documentHeldArt299` blocks `[fkArt299InvoiceDoc]`;
    - Omitting `proRataPct` blocks `[fkArt300ProRataEntitlement]`;
    - Omitting `hasJustifyingDocuments` or `transportRoute` on `ExportFacts` blocks cleanly instead of returning `true`! -/
theorem check_G09_no_fact_asserting_defaults_vehicle_and_export :
    let d := ymd 2026 4 15
    let vanDefault : VehicleVatFacts := {
      vehicleId := 1, inputVatBani := 21000, maxAuthorizedMassKg := 2500, seatCountInclDriver := 2,
      exception := .none, exclusiveBusinessUse := some true
      isExemptNoDeductActivity := false
    }
    let exportDefault : ExportFacts := {
      destination := .nonEU, isPrivatePleasureTransportEquipmentByBuyer := false,
      hasExportTransportProof := some true
    }
    evalVehicleInputVat d vanDefault = .blocked (.missing [fkArt299InvoiceDoc]) ∧
    evalVehicleInputVat d { vanDefault with documentHeldArt299 := some true } =
      .blocked (.missing [fkArt300ProRataEntitlement]) ∧
    evalVehicleInputVat d { vanDefault with documentHeldArt299 := some false } = .value 0 ∧
    evalVehicleInputVat d { vanDefault with documentHeldArt299 := some true, proRataPct := some 100 } =
      .value 21000 ∧
    evalExportZeroRate d exportDefault =
      .blocked (.missing [fkExportTransportRoute, fkArt294JustifyingDocs]) ∧
    evalExportZeroRate d { exportDefault with transportRoute := .supplierOrOnBehalfArt294_1a } =
      .blocked (.missing [fkArt294JustifyingDocs]) ∧
    evalExportZeroRate d { exportDefault with hasJustifyingDocuments := some true, transportRoute := .supplierOrOnBehalfArt294_1a } = .value true := by
  decide +kernel

/-- **Tier 0/1 BUG G10 (`Art. 298(3)(b)`, `HG VII pct. 68(6)(b)-(c)`)**:
    Sales/purchasing agent exemption is limited to AT MOST ONE vehicle per agent:
    - Omitting `agentAlreadyHasExemptVehicle` on mixed-use `.salesPurchasingAgent` blocks `[fkArt298AgentSingleVehicle]`;
    - First car (`some false`) gets `100%` (`21,000` bani); second concurrent mixed-use car (`some true`) gets `50%` (`10,500` bani);
    - Fleet evaluator on two concurrent mixed-use cars for the SAME agent `1` totals `31,500` bani (`315` lei, NOT `420`!),
      while two distinct agents (`1` and `2`) total `42,000` bani (`420` lei)! -/
theorem check_G10_sales_agent_single_vehicle_limit :
    let d := ymd 2026 4 15
    let car1 : VehicleVatFacts := {
      vehicleId := 1, inputVatBani := 21000, maxAuthorizedMassKg := 2500, seatCountInclDriver := 2,
      exception := .salesPurchasingAgent, exclusiveBusinessUse := some false,
      documentHeldArt299 := some true, proRataPct := some 100
      isExemptNoDeductActivity := false
    }
    let car2 : VehicleVatFacts := { car1 with vehicleId := 2 }
    let allocated : VehicleVatFacts := { car1 with agentAlreadyHasExemptVehicle := some true }
    let exclusive1 : VehicleVatFacts := { car1 with exclusiveBusinessUse := some true }
    let heavyTruck : VehicleVatFacts := { car1 with maxAuthorizedMassKg := 4000 }
    evalVehicleInputVat d car1 = .blocked (.missing [fkArt298AgentSingleVehicle]) ∧
    evalVehicleInputVat d { car1 with agentAlreadyHasExemptVehicle := some false } = .value 21000 ∧
    evalVehicleInputVat d allocated = .value 10500 ∧
    evalAgentFleetVehicleInputVat d [(some 1, car1), (some 1, car2)] = .value 31500 ∧
    evalAgentFleetVehicleInputVat d [(some 1, car1), (some 2, car2)] = .value 42000 ∧
    -- G10 V2 closure: singleton fleet preserves explicit agentAlreadyHasExemptVehicle := some true (105, NOT 210!)
    evalAgentFleetVehicleInputVat d [(some 7, allocated)] = .value 10500 ∧
    -- Exclusive-use or >3,500 kg car does NOT consume agent's (3)(b) mixed-use slot -> 420 in BOTH orders!
    evalAgentFleetVehicleInputVat d [(some 7, exclusive1), (some 7, car2)] = .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, exclusive1)] = .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, heavyTruck), (some 7, car2)] = .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, heavyTruck)] = .value 42000 ∧
    -- G10 V3 closure: zero-input, 0% pro-rata, no-doc, >9-seat, and pre-allocated cars are order-invariant!
    let zeroVat : VehicleVatFacts := { car1 with inputVatBani := 0 }
    let zeroPr : VehicleVatFacts := { car1 with proRataPct := some 0 }
    let noDoc : VehicleVatFacts := { car1 with documentHeldArt299 := some false }
    let minibus : VehicleVatFacts := { car1 with seatCountInclDriver := 10 }
    evalAgentFleetVehicleInputVat d [(some 7, zeroVat), (some 7, car2)] = .value 21000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, zeroVat)] = .value 21000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, zeroPr), (some 7, car2)] = .value 21000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, zeroPr)] = .value 21000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, noDoc), (some 7, car2)] = .value 21000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, noDoc)] = .value 21000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, minibus), (some 7, car2)] = .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, minibus)] = .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, allocated), (some 7, car2)] = .value 31500 ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, allocated)] = .value 31500 ∧
    -- G10 V4 closure: 100% permutation-invariant across differing-VAT pairs and unknown exclusivity!
    let expensive : VehicleVatFacts := { car2 with inputVatBani := 42000 }
    let unkExcl : VehicleVatFacts := { car1 with exclusiveBusinessUse := none }
    evalAgentFleetVehicleInputVat d [(some 7, car1), (some 7, expensive)] =
      .blocked (.missing [fkArt298AgentSingleVehicle]) ∧
    evalAgentFleetVehicleInputVat d [(some 7, expensive), (some 7, car1)] =
      .blocked (.missing [fkArt298AgentSingleVehicle]) ∧
    evalAgentFleetVehicleInputVat d [(some 7, { car1 with agentAlreadyHasExemptVehicle := some false }), (some 7, expensive)] =
      .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, expensive), (some 7, { car1 with agentAlreadyHasExemptVehicle := some false })] =
      .value 42000 ∧
    evalAgentFleetVehicleInputVat d [(some 7, allocated), (some 7, expensive)] = .value 52500 ∧
    evalAgentFleetVehicleInputVat d [(some 7, expensive), (some 7, allocated)] = .value 52500 ∧
    evalAgentFleetVehicleInputVat d [(some 7, unkExcl), (some 7, car2)] =
      .ask (.exclusiveBusinessUse 1) (.value 42000) (.value 31500) ∧
    evalAgentFleetVehicleInputVat d [(some 7, car2), (some 7, unkExcl)] =
      .ask (.exclusiveBusinessUse 1) (.value 42000) (.value 31500) ∧
    evalAgentFleetVehicleInputVat d [(some 7, unkExcl), (some 7, expensive)] =
      .ask (.exclusiveBusinessUse 1) (.value 63000) (.blocked (.missing [fkArt298AgentSingleVehicle])) ∧
    evalAgentFleetVehicleInputVat d [(some 7, expensive), (some 7, unkExcl)] =
      .ask (.exclusiveBusinessUse 1) (.value 63000) (.blocked (.missing [fkArt298AgentSingleVehicle])) ∧
    -- G10 V5 closure: canonical sorting ensures missing-evidence blockers and ordinary-car ask order are permutation-invariant!
    let lostInv : VehicleVatFacts := { car1 with documentHeldArt299 := none }
    let lostPct : VehicleVatFacts := { car2 with proRataPct := none }
    let ord1 : VehicleVatFacts := { car1 with vehicleId := 1, exception := .none, exclusiveBusinessUse := none }
    let ord2 : VehicleVatFacts := { car1 with vehicleId := 2, exception := .none, exclusiveBusinessUse := none }
    evalAgentFleetVehicleInputVat d [(some 7, lostInv), (some 7, lostPct)] =
      evalAgentFleetVehicleInputVat d [(some 7, lostPct), (some 7, lostInv)] ∧
    evalAgentFleetVehicleInputVat d [(none, lostInv), (none, lostPct)] =
      evalAgentFleetVehicleInputVat d [(none, lostPct), (none, lostInv)] ∧
    evalAgentFleetVehicleInputVat d [(some 7, ord1), (some 7, ord2)] =
      evalAgentFleetVehicleInputVat d [(some 7, ord2), (some 7, ord1)] ∧
    -- G10 V6 closure: injective canonical key includes `exception`, keeping tied-ID fleets 100% permutation-invariant!
    let tieSales : VehicleVatFacts := { car1 with exclusiveBusinessUse := none }
    let tieCourier : VehicleVatFacts := { tieSales with exception := .emergencySecurityCourier }
    evalAgentFleetVehicleInputVat d [(none, tieSales), (none, tieCourier)] =
      evalAgentFleetVehicleInputVat d [(none, tieCourier), (none, tieSales)] := by
  decide +kernel

/-- **Tier 0/1 BUG G11 (`Art. 310`, `OG 22/2025 Art. III(1)`)**:
    - Crossing both `300,000` and `395,000` on `2025-08-20` (`400k`) fixes BOTH registration deadline and normal-regime
      start at **`2025-09-10`** (`evalSmallEnterpriseExceeding310` AND `evalVatRegistration` with `crossingHistory` or `exceeded395kInAug2025 := some true`);
    - Crossing `300,000` (e.g. `350k`) in August 2025 WITHOUT crossing `395,000` requires NO registration until `395,000` is crossed;
    - Filing on `2025-09-02` at `400k` WITHOUT August crossing history blocks `[fkOg22_2025Crossing]` instead of silently returning `2025-09-02`,
      while explicit `exceeded395kInAug2025 := some false` returns `2025-09-02`! -/
theorem check_G11_og22_aug2025_small_enterprise_transitional_window :
    let aug400k : List SmallEnterpriseTxn := [⟨ymd 2025 8 20, 40000000, .qualifying⟩]
    let aug350k : List SmallEnterpriseTxn := [⟨ymd 2025 8 20, 35000000, .qualifying⟩]
    let augAndSep : List SmallEnterpriseTxn :=
      [⟨ymd 2025 8 20, 40000000, .qualifying⟩,
       ⟨ymd 2025 9 2, 10000, .qualifying⟩,
       ⟨ymd 2025 9 10, 10000, .qualifying⟩]
    let aug350Sep10_50 : List SmallEnterpriseTxn :=
      [⟨ymd 2025 8 20, 35000000, .qualifying⟩,
       ⟨ymd 2025 9 10, 5000000, .qualifying⟩]
    let sep2Base : VatRegistrationFacts := {
      actionDay := ymd 2025 9 2, establishedInRomania := true,
      exclusivelyExemptArt292 := false, optedForNormalRegime := false,
      qualifyingAnnualTurnoverBani := 40000000
      nonEstAppliesArt310_2 := false, nonEstBuyerLiableArt307 := false, preOperationDeclaredOverCap := false, usesOtherMsOssScheme := false, supplyCoveredByOtherMsOss := false
    }
    let sep10Later : VatRegistrationFacts := {
      sep2Base with actionDay := ymd 2025 9 10, crossingHistory := some aug350Sep10_50
    }
    -- Aug 20 crossing alone: deadline 2025-09-10, index 1 (past Aug 20; Aug 20 txn NOT taxed!)
    evalSmallEnterpriseExceeding310 false aug400k = .value (some ⟨1, ymd 2025 9 10⟩) ∧
    -- G11 V2 closure: Aug 20 (400k) + Sep 2 + Sep 10 -> firstTaxedTxnIndex = 2 (Sep 10 txn, NOT 0!)
    evalSmallEnterpriseExceeding310 false augAndSep = .value (some ⟨2, ymd 2025 9 10⟩) ∧
    evalSmallEnterpriseExceeding310 false aug350k = .value none ∧
    evalSmallEnterpriseExceeding310 false aug350Sep10_50 = .value (some ⟨1, ymd 2025 9 10⟩) ∧
    evalVatRegistration { sep2Base with crossingHistory := some aug400k } =
      .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalVatRegistration { sep2Base with crossingHistory := some aug400k, exceeded395kInAug2025 := some false } =
      .blocked (.conflict 3106 3161) ∧
    -- G11 V2 closure: 350k Aug + 50k Sep 10 crossed on Sep 10 (NOT Aug) -> truthful exceeded395kInAug2025 := some false succeeds!
    evalVatRegistration sep10Later = .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalVatRegistration { sep10Later with exceeded395kInAug2025 := some false } =
      .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalVatRegistration { sep10Later with exceeded395kInAug2025 := some true } =
      .blocked (.conflict 3106 3161) ∧
    evalVatRegistration { sep2Base with exceeded395kInAug2025 := some true } =
      .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalVatRegistration sep2Base = .blocked (.missing [fkOg22_2025Crossing]) ∧
    evalVatRegistration { sep2Base with exceeded395kInAug2025 := some false } =
      .blocked (.missing [fkOg22_2025Crossing]) ∧
    evalVatRegistration { sep2Base with exceeded395kInAug2025 := some false, crossingDay := some (ymd 2025 9 2) } =
      .value (.mandatoryArt316 (some (ymd 2025 9 2))) ∧
    -- G11 V3 closure: July 2025 turnover <= 300,000 lei accumulates cleanly into Aug/Sep; > 300,000 before Aug 1 blocks!
    let withJuly : List SmallEnterpriseTxn :=
      [⟨ymd 2025 7 31, 100000, .qualifying⟩,
       ⟨ymd 2025 8 20, 34900000, .qualifying⟩,
       ⟨ymd 2025 9 10, 5000000, .qualifying⟩]
    let augCross : List SmallEnterpriseTxn :=
      [⟨ymd 2025 7 31, 100000, .qualifying⟩,
       ⟨ymd 2025 8 20, 39900000, .qualifying⟩,
       ⟨ymd 2025 9 2, 10000, .qualifying⟩,
       ⟨ymd 2025 9 10, 10000, .qualifying⟩]
    evalSmallEnterpriseExceeding310 false withJuly = .value (some ⟨2, ymd 2025 9 10⟩) ∧
    evalSmallEnterpriseExceeding310 false augCross = .value (some ⟨3, ymd 2025 9 10⟩) ∧
    evalVatRegistration { sep10Later with crossingHistory := some withJuly, exceeded395kInAug2025 := some false } =
      .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalSmallEnterpriseExceeding310 false
      [⟨ymd 2025 7 31, 100000, .qualifying⟩, ⟨ymd 2025 8 20, 40000000, .qualifying⟩, ⟨ymd 2025 9 10, 10000, .qualifying⟩] =
      .value (some ⟨2, ymd 2025 9 10⟩) ∧
    evalSmallEnterpriseExceeding310 false
      [⟨ymd 2025 7 31, 30100000, .qualifying⟩, ⟨ymd 2025 8 20, 40000000, .qualifying⟩, ⟨ymd 2025 9 10, 10000, .qualifying⟩] =
      .blocked (.missing [.historicalText 310 1]) ∧
    -- G11 V4 closure: former 300k pre-August threshold includes equality (`≥ 30,000,000` bani);
    -- Sep 11+ unknown Aug crossing blocks; contradictory `exceeded395kInAug2025 = some true` at `≤ 395k` conflicts consistently!
    evalSmallEnterpriseExceeding310 false [⟨ymd 2025 6 30, 29999999, .qualifying⟩] = .value none ∧
    evalSmallEnterpriseExceeding310 false [⟨ymd 2025 6 30, 30000000, .qualifying⟩] = .blocked (.missing [.historicalText 310 1]) ∧
    evalSmallEnterpriseExceeding310 false
      [⟨ymd 2025 5 1, 10000000, .qualifying⟩, ⟨ymd 2025 7 31, 20000000, .qualifying⟩,
       ⟨ymd 2025 8 1, 10000000, .qualifying⟩, ⟨ymd 2025 9 10, 1, .qualifying⟩] =
      .blocked (.missing [.historicalText 310 1]) ∧
    let lateBase : VatRegistrationFacts := { sep2Base with actionDay := ymd 2025 9 11 }
    evalVatRegistration lateBase = .blocked (.missing [fkOg22_2025Crossing]) ∧
    evalVatRegistration { lateBase with exceeded395kInAug2025 := some true } =
      .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalVatRegistration { lateBase with exceeded395kInAug2025 := some false } =
      .blocked (.missing [fkOg22_2025Crossing]) ∧
    evalVatRegistration { lateBase with exceeded395kInAug2025 := some false, crossingDay := some (ymd 2025 9 3) } =
      .value (.mandatoryArt316 (some (ymd 2025 9 3))) ∧
    evalVatRegistration { lateBase with exceeded395kInAug2025 := some false,
                                        crossingHistory := some [⟨ymd 2025 9 2, 39000000, .qualifying⟩, ⟨ymd 2025 9 3, 1000000, .qualifying⟩] } =
      .value (.mandatoryArt316 (some (ymd 2025 9 3))) ∧
    evalVatRegistration { lateBase with crossingHistory := some aug400k } =
      .value (.mandatoryArt316 (some (ymd 2025 9 10))) ∧
    evalVatRegistration { lateBase with crossingHistory := some [⟨ymd 2025 9 11, 40000000, .qualifying⟩] } =
      .value (.mandatoryArt316 (some (ymd 2025 9 11))) ∧
    evalVatRegistration { sep2Base with qualifyingAnnualTurnoverBani := 39500000, exceeded395kInAug2025 := some true } =
      .blocked (.conflict 3106 3161) ∧
    evalVatRegistration { sep2Base with qualifyingAnnualTurnoverBani := 39500000, exceeded395kInAug2025 := some true,
                                        crossingHistory := some [⟨ymd 2025 8 20, 39500000, .qualifying⟩] } =
      .blocked (.conflict 3106 3161) ∧
    evalVatRegistration { sep2Base with qualifyingAnnualTurnoverBani := 39500000, exceeded395kInAug2025 := some true,
                                        crossingHistory := some aug400k } =
      .blocked (.conflict 3106 3161) ∧
    evalVatRegistration { sep2Base with actionDay := ymd 2025 8 20, exceeded395kInAug2025 := some false } =
      .blocked (.conflict 3106 3161) ∧
    -- G11 V6 closure: future ledger crossings (`actionDay < crossDay`) conflict; 2026 requests require crossing evidence!
    let sep3Hist : List SmallEnterpriseTxn :=
      [⟨ymd 2025 9 2, 39000000, .qualifying⟩, ⟨ymd 2025 9 3, 1000000, .qualifying⟩]
    let feb2026 : VatRegistrationFacts := { sep2Base with actionDay := ymd 2026 2 11 }
    evalVatRegistration { sep2Base with exceeded395kInAug2025 := some false, crossingHistory := some sep3Hist } =
      .blocked (.conflict 3106 3161) ∧
    evalVatRegistration { sep2Base with exceeded395kInAug2025 := some false, crossingDay := some (ymd 2025 9 3),
                                        crossingHistory := some sep3Hist } =
      .blocked (.conflict 3106 3161) ∧
    evalVatRegistration feb2026 = .blocked (.missing [fkOg22_2025Crossing]) ∧
    evalVatRegistration { feb2026 with crossingDay := some (ymd 2026 2 3) } =
      .value (.mandatoryArt316 (some (ymd 2026 2 3))) ∧
    evalVatRegistration { feb2026 with crossingHistory := some [⟨ymd 2026 2 3, 40000000, .qualifying⟩] } =
      .value (.mandatoryArt316 (some (ymd 2026 2 3))) := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-- **Tier 2 BUG F6 (former `Art. 305(9)`, repealed `2024-07-01`, `HG VII pct. 79(4)`)**:
    an event before coverage is blocked, so the de minimis of the repealed paragraph is never reached;
    a covered event is due in full (matching `VatSpecial`). -/
theorem check_F6_art305_9_pre_jul2024_de_minimis :
    evalCapitalGoodSingleYearAdjustment ⟨2024, 6, 30⟩ .movable5Yr 2022 400000 .negativeClawback =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalCapitalGoodSingleYearAdjustment ⟨2026, 7, 1⟩ .movable5Yr 2024 400000 .negativeClawback = .value (-80000) ∧
    evalCapitalGoodLumpSumAdjustment ⟨2026, 7, 1⟩ .movable5Yr 2024 100000 .negativeClawback = .value (-60000) := by
  decide +kernel

/-- **Tier 0/1 MINOR M4 (`Art. 303(7)`, `ÎCCJ RIL 6/2026`, `CPF Art. 219(1)`)**:
    On `6,000 lei` (`600,000` bani) carried negative VAT credit:
    - `canRequestRefund = true` reports ONLY the `Art. 303(7)` `5,000 lei` threshold;
    - When `refundClaimPrescribedCpf219 = none`, `refundPermittedAfterCpf219` blocks `[fkCpf219RefundPrescription]`;
    - When `refundClaimPrescribedCpf219 = some true`, `refundPermittedAfterCpf219 = .value false` while
      `carryforwardContinuesPerIccjRil6_2026 = true` (carryforward NEVER prescribes per `ÎCCJ RIL 6/2026`!);
    - When `refundClaimPrescribedCpf219 = some false`, `refundPermittedAfterCpf219 = .value true`! -/
theorem check_M4_d300_iccj_ril_6_2026_vs_cpf219 :
    let base : D300ReturnFacts := {
      collectedVatRat := 0, deductibleVatRat := 0, reverseChargeCollectedRat := 0,
      reverseChargeDeductibleRat := 0, inputAdjustmentsRat := 0,
      priorPayableCarryRat := 0, priorNegativeCarryRat := 600000
      isPreOpeningInsolvencyReturn := false
    }
    let sUnk := evalD300 base
    let sPresc := evalD300 { base with refundClaimPrescribedCpf219 := some true }
    let sTimely := evalD300 { base with refundClaimPrescribedCpf219 := some false }
    sUnk.canRequestRefund = true ∧
    sUnk.refundPermittedAfterCpf219 = .blocked (.missing [fkCpf219RefundPrescription]) ∧
    sUnk.carryforwardContinuesPerIccjRil6_2026 = true ∧
    sPresc.canRequestRefund = true ∧
    sPresc.refundPermittedAfterCpf219 = .value false ∧
    sPresc.carryforwardContinuesPerIccjRil6_2026 = true ∧
    sTimely.refundPermittedAfterCpf219 = .value true ∧
    sTimely.carryforwardContinuesPerIccjRil6_2026 = true := by
  decide +kernel

/-!
## 10. Combined Single-Call Calculations (`title7_vat_operations`)
-/

/-- Explicit zero-default input facts for combined `Art. 282` cash-accounting status and eligibility. -/
structure CashAccountingSummaryFacts where
  evalDate : Core.Date
  establishedInRomania : Bool
  registeredArt316 : Bool
  inSingleVatGroup : Bool
  alreadyApplyingCash : Bool
  priorYearTurnoverBani : Nat
  currentYearTurnoverBani : Nat
  entryRoute : CashAccountingEntryRoute
  fiscalPeriod : FiscalPeriod
  crossingDate : Option Core.Date
deriving DecidableEq, Repr

/-- Combined certified result for `Art. 282` cash-accounting status and eligibility. -/
structure CashAccountingSummaryResult where
  status : CashAccountingStatus
  onCashAccounting : Bool
  eligibleOrActive : Bool
  crossingDay : Option Day
  lastDayOnCashAccounting : Option Day
deriving DecidableEq, Repr

/-- Combined single-call `Art. 282` cash-accounting evaluator unifying `evalCashAccountingStatus`
    and `evalCashAccountingEligible` with registration and prior-year rollover crossing guards. -/
def evalCashAccountingSummary (facts : CashAccountingSummaryFacts) : Verdict CashAccountingSummaryResult :=
  if !facts.evalDate.isValid then
    .blocked (.outOfScope BlockId.invalidDate)
  else
    match cashAccountingCurrentYearCapOn facts.evalDate.serial facts.alreadyApplyingCash with
    | .blocked b => .blocked b
    | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
    | .value _ =>
        match facts.crossingDate with
        | some cross =>
            if !facts.alreadyApplyingCash then
              .blocked (.conflict 28251 28251)
            else if cross.year != facts.evalDate.year &&
                (cross.year != facts.evalDate.year - 1 || cross.month < 10) then
              .blocked (.conflict 28252 28252)
            else
              let inner : CashAccountingEligibilityFacts := {
                establishedInRomania := facts.establishedInRomania
                registeredArt316 := facts.registeredArt316
                inSingleVatGroup := facts.inSingleVatGroup
                alreadyApplyingCash := facts.alreadyApplyingCash
                priorYearTurnoverBani := facts.priorYearTurnoverBani
                currentYearTurnoverBani := facts.currentYearTurnoverBani
                entryRoute := facts.entryRoute
                fiscalPeriod := facts.fiscalPeriod
                crossingDate := facts.crossingDate
              }
              (evalCashAccountingStatus facts.evalDate inner).map fun st =>
                let (cDay, lDay) := match st with
                  | .activeUntilExitDay c l | .exitedAfterPeriodEnd c l => (some c, some l)
                  | _ => (facts.crossingDate.map Core.Date.serial, none)
                let elig := match st with
                  | .eligibleNewEntrant _ => true
                  | other => other.isOnCashAccounting
                {
                  status := st
                  onCashAccounting := st.isOnCashAccounting
                  eligibleOrActive := elig
                  crossingDay := cDay
                  lastDayOnCashAccounting := lDay
                }
        | none =>
            let inner : CashAccountingEligibilityFacts := {
              establishedInRomania := facts.establishedInRomania
              registeredArt316 := facts.registeredArt316
              inSingleVatGroup := facts.inSingleVatGroup
              alreadyApplyingCash := facts.alreadyApplyingCash
              priorYearTurnoverBani := facts.priorYearTurnoverBani
              currentYearTurnoverBani := facts.currentYearTurnoverBani
              entryRoute := facts.entryRoute
              fiscalPeriod := facts.fiscalPeriod
              crossingDate := none
            }
            (evalCashAccountingStatus facts.evalDate inner).map fun st =>
              let elig := match st with
                | .eligibleNewEntrant _ => true
                | other => other.isOnCashAccounting
              {
                status := st
                onCashAccounting := st.isOnCashAccounting
                eligibleOrActive := elig
                crossingDay := none
                lastDayOnCashAccounting := none
              }

/-- Explicit zero-default input facts for `Art. 278` / `Art. 278^1` service place of supply. -/
structure ServicePlaceFacts where
  evalDay : Day
  supplierLoc : Territory
  beneficiaryLoc : Territory
  customerStatus : Option CustomerStatus
  serviceKind : ServiceKind
deriving DecidableEq, Repr

/-- Single-record `Art. 278` / `Art. 278^1` service place of supply evaluator enforcing the
    unspecified-EU-pair border guard for electronically supplied services. -/
def evalServicePlace (facts : ServicePlaceFacts) : Verdict Territory :=
  if facts.evalDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let unspecifiedEuElectronic : Bool :=
      match facts.serviceKind, facts.supplierLoc, facts.beneficiaryLoc with
      | .tbeElectronic _, .otherEU a, .otherEU b => a == b
      | _, _, _ => false
    if unspecifiedEuElectronic then
      .blocked (.outOfScope 278011)
    else
      evalServicePlaceOfSupply facts.evalDay {
        supplierLoc := facts.supplierLoc
        beneficiaryLoc := facts.beneficiaryLoc
        customerStatus := facts.customerStatus
        serviceKind := facts.serviceKind
      }

/-- Explicit zero-default input facts for `Art. 298` vehicle input VAT deduction percentage and amount. -/
structure VehicleVatDeductionFacts where
  evalDay : Day
  vehicleId : Nat
  inputVatBani : Option Bani
  maxAuthorizedMassKg : Nat
  seatCountInclDriver : Nat
  exception : VehicleException
  exclusiveBusinessUse : Option Bool
  documentHeldArt299 : Option Bool
  isExemptNoDeductActivity : Bool
  proRataPct : Option Nat
  agentAlreadyHasExemptVehicle : Option Bool
deriving DecidableEq, Repr

/-- Certified result for `Art. 298` vehicle input VAT deduction returning both exact share and amount. -/
structure VehicleVatDeductionResult where
  deductibleShare : Option Rat
  deductibleSharePct : Option Rat
  deductibleVatExactBani : Option Rat
deriving DecidableEq, Repr

/-- Single-call `Art. 298` vehicle input VAT deduction evaluator returning exact deductible share,
    percentage, and (when an invoice VAT amount is supplied) exact deductible bani. -/
def evalVehicleVatDeduction (facts : VehicleVatDeductionFacts) : Verdict VehicleVatDeductionResult :=
  if facts.evalDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else
    match facts.inputVatBani with
    | none =>
        let inner : VehicleVatFacts := {
          vehicleId := facts.vehicleId
          inputVatBani := 100
          maxAuthorizedMassKg := facts.maxAuthorizedMassKg
          seatCountInclDriver := facts.seatCountInclDriver
          exception := facts.exception
          exclusiveBusinessUse := facts.exclusiveBusinessUse
          documentHeldArt299 := facts.documentHeldArt299
          isExemptNoDeductActivity := facts.isExemptNoDeductActivity
          proRataPct := facts.proRataPct
          agentAlreadyHasExemptVehicle := facts.agentAlreadyHasExemptVehicle
        }
        (evalVehicleInputVat facts.evalDay inner).map fun pct =>
          {
            deductibleShare := some (pct / 100)
            deductibleSharePct := some pct
            deductibleVatExactBani := none
          }
    | some amt =>
        if amt < 0 then
          .blocked (.conflict 29801 29801)
        else
          let inner : VehicleVatFacts := {
            vehicleId := facts.vehicleId
            inputVatBani := amt
            maxAuthorizedMassKg := facts.maxAuthorizedMassKg
            seatCountInclDriver := facts.seatCountInclDriver
            exception := facts.exception
            exclusiveBusinessUse := facts.exclusiveBusinessUse
            documentHeldArt299 := facts.documentHeldArt299
            isExemptNoDeductActivity := facts.isExemptNoDeductActivity
            proRataPct := facts.proRataPct
            agentAlreadyHasExemptVehicle := facts.agentAlreadyHasExemptVehicle
          }
          (evalVehicleInputVat facts.evalDay inner).map fun dedExactBani =>
            if amt == 0 then
              {
                deductibleShare := none
                deductibleSharePct := none
                deductibleVatExactBani := some dedExactBani
              }
            else
              let share : Rat := dedExactBani / (amt : Rat)
              {
                deductibleShare := some share
                deductibleSharePct := some (share * 100)
                deductibleVatExactBani := some dedExactBani
              }

/-- Explicit zero-default input facts for `Art. 331` domestic reverse charge summary. -/
structure DomesticReverseChargeSummaryFacts where
  chargeabilityDay : Day
  placeInRomania : Bool
  isTaxableOp : Bool
  supplierRegisteredArt316 : Bool
  buyerRegisteredArt316 : Bool
  category : Option ReverseChargeCategory
  invoiceQualifyingBaseBani : Nat
  buyerOnAnafTraderList : Option Bool
  energyTraderRoute : EnergyTraderRoute
deriving DecidableEq, Repr

/-- Combined certified result for `Art. 331` domestic reverse charge applicability and metadata. -/
structure DomesticReverseChargeSummaryResult where
  reverseChargeApplies : Bool
  hasArt331Sunset : Bool
  art331SunsetDay : Option Day
  requires22500Threshold : Bool
  requiresAnafTraderList : Bool
deriving DecidableEq, Repr

/-- Single-call `Art. 331` domestic reverse charge evaluator enforcing energy-trader route
    compatibility and returning sunset, threshold, and ANAF trader-list indicators together. -/
def evalDomesticReverseChargeSummary (facts : DomesticReverseChargeSummaryFacts) :
    Verdict DomesticReverseChargeSummaryResult :=
  if facts.chargeabilityDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if facts.energyTraderRoute == .marketOperatorOrSingleAcquirer &&
      facts.category != some .electricityTrader then
    .blocked (.conflict 331021 331021)
  else if facts.energyTraderRoute == .gasCentralizedMarketOperatorCounterparty &&
      facts.category != some .naturalGasTrader then
    .blocked (.conflict 331022 331022)
  else
    let inner : DomesticReverseChargeFacts := {
      chargeabilityDay := facts.chargeabilityDay
      placeInRomania := facts.placeInRomania
      isTaxableOp := facts.isTaxableOp
      supplierRegisteredArt316 := facts.supplierRegisteredArt316
      buyerRegisteredArt316 := facts.buyerRegisteredArt316
      category := facts.category
      invoiceQualifyingBaseBani := facts.invoiceQualifyingBaseBani
      buyerOnAnafTraderList := facts.buyerOnAnafTraderList
      energyTraderRoute := facts.energyTraderRoute
    }
    let hasSunset := facts.category.any ReverseChargeCategory.hasArt331Sunset
    let req22500 := facts.category.any ReverseChargeCategory.requires22500Threshold
    let reqTrader :=
      facts.category.any ReverseChargeCategory.requiresAnafTraderList &&
      facts.energyTraderRoute == .annualAnafTraderList
    (evalDomesticReverseCharge inner).map fun applies =>
      {
        reverseChargeApplies := applies
        hasArt331Sunset := hasSunset
        art331SunsetDay := if hasSunset then some (art331SunsetDayOn facts.chargeabilityDay) else none
        requires22500Threshold := req22500
        requiresAnafTraderList := reqTrader
      }

theorem title7_combined_operations_verified :
    evalCashAccountingSummary {
      evalDate := ⟨2026, 6, 15⟩
      establishedInRomania := true
      registeredArt316 := true
      inSingleVatGroup := false
      alreadyApplyingCash := true
      priorYearTurnoverBani := 400000000
      currentYearTurnoverBani := 520000000
      entryRoute := .existingRegistrantArt282_3s1a
      fiscalPeriod := .monthly
      crossingDate := some ⟨2026, 5, 10⟩
    } = .value {
      status := .activeUntilExitDay (ymd 2026 5 10) (ymd 2026 6 30)
      onCashAccounting := true
      eligibleOrActive := true
      crossingDay := some (ymd 2026 5 10)
      lastDayOnCashAccounting := some (ymd 2026 6 30)
    } ∧
    evalCashAccountingSummary {
      evalDate := ⟨2026, 6, 15⟩
      establishedInRomania := true
      registeredArt316 := true
      inSingleVatGroup := false
      alreadyApplyingCash := false
      priorYearTurnoverBani := 400000000
      currentYearTurnoverBani := 520000000
      entryRoute := .existingRegistrantArt282_3s1a
      fiscalPeriod := .monthly
      crossingDate := some ⟨2026, 5, 10⟩
    } = .blocked (.conflict 28251 28251) ∧
    evalServicePlace {
      evalDay := ymd 2026 6 1
      supplierLoc := .otherEU 1
      beneficiaryLoc := .otherEU 1
      customerStatus := some .nonTaxable
      serviceKind := .tbeElectronic ⟨none, none, none, none⟩
    } = .blocked (.outOfScope 278011) ∧
    evalVehicleVatDeduction {
      evalDay := ymd 2026 6 1
      vehicleId := 1
      inputVatBani := none
      maxAuthorizedMassKg := 2000
      seatCountInclDriver := 5
      exception := .none
      exclusiveBusinessUse := some false
      documentHeldArt299 := some true
      isExemptNoDeductActivity := false
      proRataPct := some 100
      agentAlreadyHasExemptVehicle := none
    } = .value {
      deductibleShare := some ((1 : Rat) / 2)
      deductibleSharePct := some 50
      deductibleVatExactBani := none
    } ∧
    evalDomesticReverseChargeSummary {
      chargeabilityDay := ymd 2026 12 15
      placeInRomania := true
      isTaxableOp := true
      supplierRegisteredArt316 := true
      buyerRegisteredArt316 := true
      category := some .mobilePhones
      invoiceQualifyingBaseBani := 2500000
      buyerOnAnafTraderList := none
      energyTraderRoute := .annualAnafTraderList
    } = .value {
      reverseChargeApplies := true
      hasArt331Sunset := true
      art331SunsetDay := some (ymd 2030 12 31)
      requires22500Threshold := true
      requiresAnafTraderList := false
    } ∧
    evalDomesticReverseChargeSummary {
      chargeabilityDay := ymd 2026 12 15
      placeInRomania := true
      isTaxableOp := true
      supplierRegisteredArt316 := true
      buyerRegisteredArt316 := true
      category := some .naturalGasTrader
      invoiceQualifyingBaseBani := 1000000
      buyerOnAnafTraderList := none
      energyTraderRoute := .marketOperatorOrSingleAcquirer
    } = .blocked (.conflict 331021 331021) := by
  decide +kernel

theorem check_title7_input_fact_missing :
    evalTaxableOpInRO (ymd 2026 3 15) {
      forConsideration := some true
      placeInRomania := none
      byTaxablePersonActingAsSuch := some true
      fromEconomicActivity := none
    } = .blocked (.missing [
      .inputFact "f_place_in_romania" [],
      .inputFact "f_from_economic_activity" []]) ∧
    (evalD300 {
      collectedVatRat := 0, deductibleVatRat := 0, reverseChargeCollectedRat := 0,
      reverseChargeDeductibleRat := 0, inputAdjustmentsRat := 0,
      priorPayableCarryRat := 0, priorNegativeCarryRat := 600000
      isPreOpeningInsolvencyReturn := false
    }).refundPermittedAfterCpf219 =
      .blocked (.missing [.inputFact "f_refund_claim_prescribed_cpf219" []]) := by
  decide +kernel

end RoFiscal.Articles.TitleVII
