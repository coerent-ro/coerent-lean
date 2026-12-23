-- ABOUTME: Unified audit-remediated Gold engine for Legea 227/2015 Title IX (Local Taxes, Arts. 453-491) and Title X (Construction Tax, Arts. 496-499).
-- ABOUTME: Enforces 2026 whole-leu rounding, year/indexation/registration guards (B1-B3, Opus audit), and pins 124 active Title IX-X SHA-256 cites.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Corpus.CF.T11
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Articles.Art455_465
import RoFiscal.Articles.Art457
import RoFiscal.Articles.Art460
import RoFiscal.Articles.Art461_462
import RoFiscal.Articles.Art499

namespace RoFiscal.Articles.TitleIX_X

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Parameters.LocalTaxes

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests pinned against `T10.tree` & `T11.tree`)

Every operational Title IX (`Arts. 453–491`, `RoFiscal.Generated.CF.T10.tree`) and Title X
(`Arts. 496–499`, `RoFiscal.Generated.CF.T11.tree`) statutory node formalized in this Gold engine
is pinned below and kernel-verified fresh against the official `legislatie.just.ro` 2026 consolidated
Fiscal Code (`OUG 156/2024`, `OUG 21/2025`, `Legea 239/2025`, `OUG 78/2025`,
`OUG 7/2026`, `OUG 9/2026`). These are the assessment-year snapshot pins.
OUG 52/2026 (M.Of. 1019 of 11 December 2026, document 317178), Arts. I, II
and XV, is a separate amendment, read from `RoFiscal.Parameters.LocalTaxes`: the 2026 assessments
keep the 2025 rate comparator, later fiscal years compare with the 2026 rate, and the tax of
2027 under `Arts. 457, 465, 470(2), (3^1)` takes the supplementary rate of the council.
-/

/-- All 124 active operational Titlul IX (102 nodes) and Titlul X (22 nodes) statutory citations
    pinned fresh against `T10.tree` and `T11.tree`. -/
def titleIX_X_tax_cites : List Cite := [
  -- Title IX: General & Building Tax (Arts. 453, 455-462)
  { art := 45300, para :=    0, textSha := 0x2593f6ad0b9c141816428130f6a59c71a6023ed1a92ca11b843df6fa5dcd6653 }, -- Art. 453
  { art := 45500, para :=  100, textSha := 0x200961dc78db21450cc6ef3a430661758d0176b4077d548766ee40d4dde0b131 }, -- Art. 455(1)
  { art := 45500, para :=  200, textSha := 0x916aab11813c0cafbe3725861d6c3890cb1331119c1574d4b86c0c20a45fdab4 }, -- Art. 455(2)
  { art := 45500, para :=  400, textSha := 0x30102197c7a0939f0319401e93a24a2eb629370fb3f5cc222e65b07cde199f9d }, -- Art. 455(4)
  { art := 45500, para :=  401, textSha := 0xae716512005be10697fe0a966ab9fd0c7857c8c784f8d3d8c4a150266d46d6a3 }, -- Art. 455(4^1)
  { art := 45500, para :=  500, textSha := 0x98cf4bc8e8c9c784c1f41bd990a0b8a6a24e6a3784809c027ceb6f59ad89fc59 }, -- Art. 455(5)
  { art := 45500, para :=  600, textSha := 0xb84ba6686ad852d7d4ce0e90f84e0fffed3b3ab42e2b3490906d75c32ff06ab0 }, -- Art. 455(6)
  { art := 45600, para :=  100, textSha := 0x2b5201a3ae53bec00feda680293540e226a27a6036ba11f2bd30a0b8be861a45 }, -- Art. 456(1)
  { art := 45600, para :=  205, textSha := 0x50dafbfd04601823c68798bd5be225fef4994dcf93f902259d8d7d250a0a09e0 }, -- Art. 456(2^5)
  { art := 45600, para :=  206, textSha := 0x2872669d8b09a096a4edf165e833250ec3872daf418369606c4acfe18d651d49 }, -- Art. 456(2^6)
  { art := 45600, para :=  300, textSha := 0x6b1aa61a5a31f07cb3c557e407a868c453df0b1ac323373446b65617e2a6c79e }, -- Art. 456(3)
  { art := 45700, para :=  100, textSha := 0xc03ba403ac2088204d9a9be3aee21e60d7171e87cc896e1f4a1778febfd48b54 }, -- Art. 457(1)
  { art := 45700, para :=  101, textSha := 0x5f3639752238fa14cc447bf90fa9ad1d08f571911eec4a058ba7e46af4927436 }, -- Art. 457(1^1)
  { art := 45700, para :=  200, textSha := 0x7cdaec5955d8f632bd58eb1233e36a6ef4679857c2705e58e04243663458c548 }, -- Art. 457(2)
  { art := 45700, para :=  300, textSha := 0x61046dac092e0ad392b2f082299f2119d3aecc3baae9fd02994c0bd5ba9b888a }, -- Art. 457(3)
  { art := 45700, para :=  400, textSha := 0xcb15d58550158d4da41553afbf089fb767e2444478d8a1b08df4f094bab25866 }, -- Art. 457(4)
  { art := 45700, para :=  500, textSha := 0x577f1c1dccc7c9b63053e60bceeac8770cbf09621c1287c21b5cc43f1ed81b3a }, -- Art. 457(5)
  { art := 45700, para :=  600, textSha := 0x05b586c505671d882c12bcd0bf3cef6a7f046b19d0cd4687679fb2626ef76143 }, -- Art. 457(6)
  { art := 45700, para :=  601, textSha := 0x78cd2e450a4ec535099851312f8d2a4b4d14a3d8966cabebec65c5458b64c607 }, -- Art. 457(6^1)
  { art := 45700, para :=  602, textSha := 0xa7993e7ee8c1d6235a5e0fa469f93d4ce10dc34d107bc11c37798dd9dca06f62 }, -- Art. 457(6^2)
  { art := 45800, para :=  100, textSha := 0x43149713a6342c85c0260f503e973fd1d1e06c01f623eb89ae0254a9071a3da7 }, -- Art. 458(1)
  { art := 45800, para :=  200, textSha := 0x434e7e23f9ea82c6f5628a6a6e55819e91ed5ffd20d249a659d01a7779859936 }, -- Art. 458(2)
  { art := 45800, para :=  400, textSha := 0xe9b40b032273b98487da8ed66fe1dbef9d3f56ea96e9f03863003e97b9abedf2 }, -- Art. 458(4)
  { art := 45900, para :=  100, textSha := 0x3c2eef227ae9f645f62ce010b90b5b69555affa0853cbbaa7423e6a76c07cece }, -- Art. 459(1)
  { art := 45900, para :=  200, textSha := 0xc9cecb7d4e915267ee490d1de12558d2bb67d9d06d2f04367f957188aa361d8e }, -- Art. 459(2)
  { art := 45900, para :=  300, textSha := 0x8e7f1bc09397a6d3a7935c0e27116eae9c69b6e1f953d015672704f067164c87 }, -- Art. 459(3)
  { art := 46000, para :=  100, textSha := 0x94566fd4bb2f44f612438fad38130fd6aba867996dcd0d5c60af910bf24dcc28 }, -- Art. 460(1)
  { art := 46000, para :=  200, textSha := 0x2b7743bd9c92600222d01895741346eaf76f1e3e7603f3a23de3e2fd3d284c12 }, -- Art. 460(2)
  { art := 46000, para :=  300, textSha := 0x01fe109e39fc5055f2851669624d58ea663bf3569d9dfec28f074e670c0bae73 }, -- Art. 460(3)
  { art := 46000, para :=  400, textSha := 0x0ac75cb61c40287b8ac19e12455475b4ab7c832ca233814db122880390da2909 }, -- Art. 460(4)
  { art := 46000, para :=  500, textSha := 0xf23ea7a7237b5552d4158282ad7fc1af21aaec56d3f2a82899975c262da8eadb }, -- Art. 460(5)
  { art := 46000, para :=  600, textSha := 0x45a92e6bd361648b3ed7022b8a89b48f172b40451ee0944be8fa2dbd51153eda }, -- Art. 460(6)
  { art := 46000, para :=  700, textSha := 0xe8157d8847f3b8042f004a93a8a6d6f16869672dd6bf7fae195df1685efdc6a4 }, -- Art. 460(7)
  { art := 46000, para :=  701, textSha := 0x70095b74c0a303e605046c999f1383e3802b7b321d14e23b33a37ec3c4f1370c }, -- Art. 460(7^1)
  { art := 46000, para :=  800, textSha := 0x374c5100c36b0a7a725406340dc0ed4ed6a01854f584ad35a779a12108174680 }, -- Art. 460(8)
  { art := 46000, para :=  900, textSha := 0xec70060f1d6b7e9c2ef4d0d6f35404e4aae3258c7ef20c46c568c689b55f8d36 }, -- Art. 460(9)
  { art := 46000, para := 1000, textSha := 0x00a086654f5cc3b36f822573b4beb7eefbaf7cb764bea2ab22baedbe9190aa56 }, -- Art. 460(10)
  { art := 46100, para :=  100, textSha := 0x714d64eb266964a5a920b5b64e5b936419b3f0a1d0fb2d15fb40accbebf94cd3 }, -- Art. 461(1)
  { art := 46100, para :=  200, textSha := 0x1ccc940a6eb2effd81ed4a2ee6215f06a4dbf6be663190f8303dbffcb0f81d07 }, -- Art. 461(2)
  { art := 46100, para :=  400, textSha := 0x819e0595ff45e1648b27acbdc38f7b40798071875ec99bb00a286e8277dccc36 }, -- Art. 461(4)
  { art := 46100, para :=  500, textSha := 0xf237b31ab2a73fc12465f01f878b8ae2340fda7f691e8124ef0eb1b34494c476 }, -- Art. 461(5)
  { art := 46100, para := 1000, textSha := 0x095b917b3919f41fdad916db7a6e4245f4574bec277009b3b39a64def4572236 }, -- Art. 461(10)
  { art := 46200, para :=  100, textSha := 0x1e505ad7bc1457c5f4e98f7cc6ab5d5fefe96ee39346dd331b1d2385611fc76d }, -- Art. 462(1)
  { art := 46200, para :=  200, textSha := 0x3c176f794eeada90ebe17a76baa03b3496d07f585c6e85e3277f8a09de195f13 }, -- Art. 462(2)
  { art := 46200, para :=  300, textSha := 0x6e2fa3a3573f52f83068ed617cfe73689c434d9e08bdeb8d034c3f584dce91b5 }, -- Art. 462(3)
  { art := 46200, para :=  400, textSha := 0x5aa1eebee2a323e71100a5a30aacfb608acabf761726e4f0f81ef5c9fb5312a6 }, -- Art. 462(4)
  { art := 46200, para :=  401, textSha := 0xea5fc48dfc5950c18c97c4faff66f2da5b286f868527c85da6f581186971047d }, -- Art. 462(4^1)
  -- Title IX: Land Tax (Arts. 463-467)
  { art := 46300, para :=  100, textSha := 0xfca12b3a48585683688c7d80cd803fa29b7dd1d7cd310bbe0fca37e8cf3bd9d0 }, -- Art. 463(1)
  { art := 46300, para :=  200, textSha := 0x77d82bab116fa46e882f99511da107c1c93b4f9331af4fe110156c31c2e6743e }, -- Art. 463(2)
  { art := 46300, para :=  500, textSha := 0x2b8737df2c5bf2186efd393ca5f8f316931d2032d1b9d8657232f20bde10588b }, -- Art. 463(5)
  { art := 46300, para :=  600, textSha := 0x1055228b28a8bc9c4e258af609333cf31de0b3e612e5ccac905c83c398f26f76 }, -- Art. 463(6)
  { art := 46400, para :=  100, textSha := 0xeefbcade40567f2cbf38c1eacef8fabb9a0747cdbcf51f20aa2a4f77e52cb8a8 }, -- Art. 464(1)
  { art := 46500, para :=  100, textSha := 0x271db1ca7aff0fab8399c14d82b77f52bbc566de446d284976efafc073474e10 }, -- Art. 465(1)
  { art := 46500, para :=  200, textSha := 0x0bb3e58c7743622f17431b7286869d43a3cac57942f334aef810284583318cd8 }, -- Art. 465(2)
  { art := 46500, para :=  300, textSha := 0xa4072f2be82b1e64abd7af9f6abf24bb07a2e4652e1a9c8ba68b68ce4c374a84 }, -- Art. 465(3)
  { art := 46500, para :=  400, textSha := 0xaff27548519e27b9f90967df34fe8422810c92881c2d907e37c522e1a37122f9 }, -- Art. 465(4)
  { art := 46500, para :=  500, textSha := 0xd541292351581cf63a0bbe24f3e3a1ef95daa2737a6a1276c94620496320eafa }, -- Art. 465(5)
  { art := 46500, para :=  600, textSha := 0x1a3d1d2d8419787aea60d4ff4194e016dbf461307dd34afd072d37a1b78cb11d }, -- Art. 465(6)
  { art := 46500, para :=  700, textSha := 0x4840f17c46d71b3a697e58eb401c4d5f26f5b07abc77e8e83abca6e9c07768af }, -- Art. 465(7)
  { art := 46500, para :=  701, textSha := 0x11c7bff2626cc866fbd5f482f1c11504b3169a3bb4c3882203c316d4cabf348f }, -- Art. 465(7^1)
  { art := 46500, para :=  900, textSha := 0xd5fb7236526242dcfb464e1c312123ecc5bc23ba964fa57f887839cfcfb1c7f3 }, -- Art. 465(9)
  { art := 46600, para :=  100, textSha := 0xd00e990cb3f964700214c0bee1c88c17ef3bb82d0c8fd6fb72db1487ce69426a }, -- Art. 466(1)
  { art := 46600, para :=  200, textSha := 0x765702c357258ac6aefc838b109ef2c6dd2b0fc75f6c9e101c1f5e4158703142 }, -- Art. 466(2)
  { art := 46600, para :=  300, textSha := 0x6f69f3d67705b9dcaf0dc85d818d38e2478669191e989a5c594550720a915bc5 }, -- Art. 466(3)
  { art := 46600, para :=  700, textSha := 0x8c2e9dfd728ae36c4c3b007205c8a0a4a844fc46c229010adc06965a88d11988 }, -- Art. 466(7)
  { art := 46700, para :=  100, textSha := 0x1cb075fc004373fb9bf8a27ed596be3dbab34c2c2e7bfa1f6b8ef08dfac91b10 }, -- Art. 467(1)
  { art := 46700, para :=  200, textSha := 0xebb360da4d65f3919a8ca017f9d1c1180bf171a35170078077b38eda454139ba }, -- Art. 467(2)
  { art := 46700, para :=  300, textSha := 0xdb8428ae16a9ba3d32259e46de106bfb78c7d329aea9c734604d2e88eedf4b80 }, -- Art. 467(3)
  { art := 46700, para :=  400, textSha := 0x99e61253b926a03ef33ee374e7f21897e82a00595b6a7b07cf0de6c95606d9f9 }, -- Art. 467(4)
  { art := 46700, para :=  401, textSha := 0x77bedf5791d664c7746a33390c88794404583ba2ca3854aa8c0f0ae6b126cd37 }, -- Art. 467(4^1)
  -- Title IX: Vehicle Tax (Arts. 468-472)
  { art := 46800, para :=  100, textSha := 0x3f49153e94d33b965df2d0aca3e3c4e690d3d9eba293b279b35b753202517c76 }, -- Art. 468(1)
  { art := 46800, para :=  200, textSha := 0xf0fc084c2ba09ef1aa018a7726b0cebd0d495f91a4febd06750b816df944135c }, -- Art. 468(2)
  { art := 46800, para :=  400, textSha := 0x771dbcb01e000b7d8eb17d1884a417153ba8659c212b7cdc79633918d10380e5 }, -- Art. 468(4)
  { art := 46900, para :=  100, textSha := 0x014ea364b5eb37780e49bcae2a26a5415989b4ad8c0d31af4f386349a31cfb0f }, -- Art. 469(1)
  { art := 46900, para :=  201, textSha := 0x13f93b5956c0fa1c933de9db1fd5316b1ee4ae38850c98077042e333392a315a }, -- Art. 469(2^1)
  { art := 46900, para :=  202, textSha := 0x0d91420579763c0e681e8503f3c128ddef6c65d50f1ad27484fe98d9b5adccd6 }, -- Art. 469(2^2)
  { art := 47000, para :=  100, textSha := 0x9ba41fc65a2ef0733ee24deaab84b9d7fa355a4e4e7bf73ab6f95f22048ebaad }, -- Art. 470(1)
  { art := 47000, para :=  200, textSha := 0x7174db1766f1c1af06f2265c077222d4c5e282b570447010df3593887f4e0553 }, -- Art. 470(2)
  { art := 47000, para :=  202, textSha := 0x0fc0140ed6f80099f6827e6ef04a73a7f77207581688d70ed2d8b88bbb7f26ee }, -- Art. 470(2^2)
  { art := 47000, para :=  300, textSha := 0x5ba773ad6a34500b1c18632d73a69c518422c563ba892f4b56907a5f8de2e1e3 }, -- Art. 470(3)
  { art := 47000, para :=  301, textSha := 0x26acd88aa2bf64a7d24c8cb69ba2f2f43874a4edf92899949bed51fa171d6f67 }, -- Art. 470(3^1)
  { art := 47000, para :=  400, textSha := 0x9df52b5a4726d89345e855cc9a57f6b74895e22572e6570e5d1d2f466b0cca74 }, -- Art. 470(4)
  { art := 47000, para :=  700, textSha := 0xb86bf3f8305cdbadac04f656c6de55a5c05b9c05cbee200db46278e5a0609073 }, -- Art. 470(7)
  { art := 47000, para :=  900, textSha := 0x37e570f9a15e880d2f4043aec6f1f612c5c21c2aedb69c01e25473188b8e8137 }, -- Art. 470(9)
  { art := 47100, para :=  100, textSha := 0x4394be08b7dc14ac70128b03888a277b31a0435352ab6ac51a8b9591c4c0eac4 }, -- Art. 471(1)
  { art := 47100, para :=  101, textSha := 0x9a3dc01167b33f599561122ad915c579ef74a79a4ad6aca675b55ba48ff712ec }, -- Art. 471(1^1)
  { art := 47100, para :=  200, textSha := 0x843871ae5d3479315b3a70ae2688ea372348aa18360de9e3b43af8e2bea96e68 }, -- Art. 471(2)
  { art := 47100, para :=  400, textSha := 0xb79d211c5df2487f93ce6a21a4c08856426d98d4cf603cfd2d4faf96bd768fef }, -- Art. 471(4)
  { art := 47100, para :=  401, textSha := 0xac2f216f3ba48b7b8421541a4d6b13718ec12c8c007fb55b11fe16859efa02b0 }, -- Art. 471(4^1)
  { art := 47100, para :=  600, textSha := 0x5cdaf62a9f931414d84b0df53f4eaa645e2b2313f3807dee7090dd55b3c2d742 }, -- Art. 471(6)
  { art := 47200, para :=  100, textSha := 0x2dae3ace9aa0b0fc817d7243ee29624b47eadd4a1563ca581257b0bd746eebc5 }, -- Art. 472(1)
  { art := 47200, para :=  200, textSha := 0xee8d03f931453d9e7225a5396fe4dd5506c8ea36263aa7157d3f635f4a57d0d0 }, -- Art. 472(2)
  { art := 47200, para :=  300, textSha := 0xebde407b17ecc7693f958cf6f0d15170f2fe26e296343ec2205ea4c1ed57fbd1 }, -- Art. 472(3)
  -- Title IX: Local Surcharges, Relief Caps, Indexation (Arts. 489-491)
  { art := 48900, para :=  100, textSha := 0xc98f787b6e2fd5acf26b96a27af5a96539a07288c5b82ce4d232f8ee40ed8ed9 }, -- Art. 489(1)
  { art := 48900, para :=  200, textSha := 0xe0b5277cf343c796d52669d7b264b364042b7116569ed52b12512f3cddd9b96e }, -- Art. 489(2)
  { art := 48900, para :=  400, textSha := 0x1ad98d25a4a77d180425a492dba8b8df23f752972c378e927f673a69ac2361a5 }, -- Art. 489(4)
  { art := 48900, para :=  500, textSha := 0x481467406ab724f433de38f159813cff82a7574c617af2e6c85baefc251ada80 }, -- Art. 489(5)
  { art := 48901, para :=  100, textSha := 0xfda7253d3b43f511c6d0621b29c838e9d324d91b702e4129716384e435e15eca }, -- Art. 489^1(1)
  { art := 48901, para :=  300, textSha := 0x10f5e5db281a264e1f0a32dde08fea844324336e02572875a7daabddf9b663f0 }, -- Art. 489^1(3)
  { art := 48902, para :=  100, textSha := 0x76cd089f73823da0271940449a944897b5288d1815c392dfaeb5e023aaf054af }, -- Art. 489^2(1)
  { art := 49100, para :=  100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa }, -- Art. 491(1)
  { art := 49100, para :=  400, textSha := 0xa0e81a0f16f2c779b39c376ebd01a4e729c8116acd3f3f8939dc852af58eeaf7 }, -- Art. 491(4)
  -- Title X: Construction Tax (Arts. 496-499; Art. 500 repealed)
  { art := 49600, para :=  100, textSha := 0xaf5a2bff606706dbf965e279305a5fc3aee660533e2202b63ef8fec326e70b45 }, -- Art. 496(1)
  { art := 49600, para :=  200, textSha := 0x115b964bf7af2b21ad4d05b8b695735dfa9cf99964bfb93b6d59c301ad9c6f8d }, -- Art. 496(2)
  { art := 49700, para :=    0, textSha := 0x5fc9f9752b40380b18b7568dab22c4cdbf2c39c8b359dd635f539c077d566918 }, -- Art. 497
  { art := 49800, para :=  100, textSha := 0x136d38af6a4c2269ab1f8e0fb33cc11a11ca09bbbe53a13fbc7aaead71be0c20 }, -- Art. 498(1)
  { art := 49800, para :=  101, textSha := 0x20b303cf569d5fbf926a9280b5f1a74d32aa9da44b5a3a1d83fe6b816b3070e6 }, -- Art. 498(1^1)
  { art := 49800, para :=  102, textSha := 0x2d510fe1e75e81d074db323df41a8240cb06929cdf79438fc1b07dd8c4ff45fe }, -- Art. 498(1^2)
  { art := 49800, para :=  103, textSha := 0x22158a61906842f3f004244e5b595f589a36a701de385f8f4a2f71866e6e682d }, -- Art. 498(1^3)
  { art := 49800, para :=  104, textSha := 0x634e0363a5d6be8bfd9163c838a4a62ad070fead144aa6c0f19747a7b9fa6e7e }, -- Art. 498(1^4)
  { art := 49800, para :=  200, textSha := 0x635555454da0d172af4e82f11b635d8d107616cfa44226163db5ba18e5a78864 }, -- Art. 498(2)
  { art := 49800, para :=  201, textSha := 0xbd72cf4bc7ceeb8a2b6a77d12a6471359c1cf7e18105570f1b5019996be3ea9b }, -- Art. 498(2^1)
  { art := 49800, para :=  202, textSha := 0xc4d964fed7196b99b30cafef2da20b0c4eed0ebfcf2f27b102b99586fe05a364 }, -- Art. 498(2^2)
  { art := 49800, para :=  300, textSha := 0xd8926ef537b9594247cbaeea867e4e46761ace62213a9850f8bf7b2bb9ded4f1 }, -- Art. 498(3)
  { art := 49800, para :=  400, textSha := 0x0dba9f6adf2614ca22d02b091a97b8e7c4f80934ed8270e8e1a2fa890bf071d7 }, -- Art. 498(4)
  { art := 49900, para :=  100, textSha := 0xa08574d0fa17d2fb10c94aad896cf2654befe0dbbcb139e8c4432fafc15ab887 }, -- Art. 499(1)
  { art := 49900, para :=  200, textSha := 0x528248ff3768bfc78635f4ab6035685485c53cfa2e9f7ab4702a2d6064d07773 }, -- Art. 499(2)
  { art := 49900, para :=  201, textSha := 0x3b64f72e0d38a680e2f66e8f50395846011f19b3439a1c73a84d75d7fe3c92d0 }, -- Art. 499(2^1)
  { art := 49900, para :=  300, textSha := 0xdf520afa2c1db726613447a1d479195e4347a3a63dd1e02948c5c7401a8acd35 }, -- Art. 499(3)
  { art := 49900, para :=  400, textSha := 0xf07d319720771bfbe668f4260f9774bf917ff51495373519ed5d0d46e113d3ed }, -- Art. 499(4)
  { art := 49900, para :=  401, textSha := 0xe76e0b84235382abee60ad79e0636b1fab2e0f450532e75e3fd2d25208f8a913 }, -- Art. 499(4^1)
  { art := 49900, para :=  402, textSha := 0xa0673d7566c1f8f449a070f9f9417c35fbddf110a054cb71073fcec99de0c69d }, -- Art. 499(4^2)
  { art := 49900, para :=  500, textSha := 0xc2ffd8155a3a127ac99abd44d4e3209214adc414308073a4b6ab3d9988ba15d4 }, -- Art. 499(5)
  { art := 49900, para :=  600, textSha := 0xbf27ef2bc5e41d1bb89b7b47b6e4c030cfc74f0733e7915f321344d0f92a3bc6 }  -- Art. 499(6)
]

/-- Dispatch each citation to `T10.tree` (Title IX, `art < 49600`) or `T11.tree` (Title X). -/
def citeMatchesTitleIX_X (c : Cite) : Bool :=
  if c.art < 49600 then Corpus.citeFresh RoFiscal.Generated.CF.T10.tree c
  else Corpus.citeFresh RoFiscal.Generated.CF.T11.tree c

theorem titleIX_X_cites_count : titleIX_X_tax_cites.length = 124 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 124 Title IX & Title X statutory citations is live and
    byte-identical (after `normalize_v1`) to `T10.tree` / `T11.tree` from `legislatie.just.ro`. -/
theorem titleIX_X_cites_fresh :
    titleIX_X_tax_cites.all citeMatchesTitleIX_X = true := by
  decide +kernel

/-- Negative control: mutating a cited SHA-256 digest immediately fails `citeMatchesTitleIX_X`. -/
theorem titleIX_X_cites_catches_mutation :
    citeMatchesTitleIX_X { art := 45700, para := 101, textSha := 12345 } = false ∧
    citeMatchesTitleIX_X { art := 49800, para := 100, textSha := 99999 } = false := by
  decide +kernel

/-- Corpus sentinels: 2026-repealed paragraphs `Art. 457(7)-(9)`, `Art. 458(3)`, `Art. 465(2^1)`,
    and repealed `Art. 500` are confirmed repealed in `T10.tree` and `T11.tree`. -/
theorem titleIX_X_repealed_sentinels :
    (match RoFiscal.Generated.CF.T10.tree.find 45700 with
     | some a =>
         (match a.paras.find 700 with | some p => p.repealed | none => false) &&
         (match a.paras.find 800 with | some p => p.repealed | none => false) &&
         (match a.paras.find 900 with | some p => p.repealed | none => false)
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T10.tree.find 45800 with
     | some a => match a.paras.find 300 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T10.tree.find 46500 with
     | some a => match a.paras.find 201 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T11.tree.find 50000 with
     | some a => a.repealed
     | none => false) = true := by
  decide +kernel

/-!
## 2. Statutory Constants, Rounding & Payment Schedule Helpers
-/

/-- Statutory rate and threshold constants for 2026 Titles IX & X. -/
def rateNonResFallbackPF    : Rat := 2 / 100       -- 2.00% (Art. 458(4) notified by Oct 31)
def rateMixedUndeclPF       : Rat := 3 / 1000      -- 0.30% (Art. 459(3))
def rateMaxHybridRed        : Rat := 30 / 100      -- ≤ 30% max reduction for hybrids ≤ 50 g/km (Art. 470(3))
def electricVehicleTaxLei   : Rat := 40            -- 40 lei/year flat tax for electric vehicles (Art. 470(3^1))
def rateTitleXOwn           : Rat := 5 / 1000      -- 0.50% own Group 1 constructions net book value (Art. 498(1)(a))
def rateTitleXPublic        : Rat := 25 / 10000    -- 0.25% public-domain contractual constructions (Art. 498(1)(b))
def rateTitleXBonus         : Rat := 10 / 100      -- 10% early declaration & payment bonificatie (Art. 499(4^1))

/-- `Arts. 461(1), 466(1), 471(1)`: ordinary ownership liability for tax year `fiscalYear` depends strictly on
    ownership on Dec 31 of `fy - 1`. `Window.stop` is the first day no longer owned. -/
def ownerLiableForYear (fiscalYear : Int) (owned : Option Window) : Verdict Bool :=
  Core.Verdict.bind (requireInputFact (FactKey.inputFact "owned_first_date" []) owned) fun w =>
    if !w.wellFormed then .blocked (.conflict 4611 4612)
    else .value (w.contains (ymd (fiscalYear - 1) 12 31))

def evalOwnerAnnualTax (fiscalYear : Int) (owned : Option Window) (liableShare : Option Rat)
    (baseTax : Verdict Rat)
    (registeredInRoOnDec31 : Bool := true)
    (deregisteredBeforeTaxYear : Bool := false) : Verdict Rat :=
  if fiscalYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if !registeredInRoOnDec31 || deregisteredBeforeTaxYear then .value 0
  else
    Core.Verdict.bind (ownerLiableForYear fiscalYear owned) fun liable =>
      if !liable then .value 0
      else
        Core.Verdict.bind (requireInBandFact 4556 (FactKey.inputFact "liable_share_pct" []) 0 1 liableShare) fun f =>
          if f == 0 then .value 0
          else Core.Verdict.bind baseTax fun t =>
            if t < 0 then .blocked (.conflict 461 471)
            else .value (roundHalfUpLei (t * f) : Rat)

/-!
## 3. Title IX Chapter II — Building Tax (`Arts. 458–459`)
-/

/-- `Art. 458(1)(a)–(c)` non-residential PF valuation evidence (`D03` fix). -/
inductive IndividualBasis458 where
  | unknown
  | noQualifyingBasis
  | appraisal (drawnYear : Nat) (filed : Delivery) (lei : Rat)
  | newBuild (completedYear : Nat) (finalWorksLei : Rat)
  | acquisition (acquiredYear : Nat) (deedLei rollLei : Option Rat)
deriving DecidableEq, Repr

/-- Resolve `Art. 458(1)(a)–(c)` qualifying basis for reference year `refYear` (default 2026):
    checks 5-year window, March 31 filing deadline for appraisals, and deed-or-roll fallback for acquisitions (`D03`). -/
def evalIndividualBasis458 (refYear : Nat) : IndividualBasis458 → Verdict (Option Rat)
  | .unknown => .blocked (.missing [FactKey.inputFact "basis" []])
  | .noQualifyingBasis => .value none
  | .appraisal y filing amount =>
      if !inPriorFiveYears refYear y then .value none
      else match filing with
        | .unknown => .blocked (.missing [FactKey.inputFact "basis_appraisal_filed" []])
        | _ =>
            Core.Verdict.bind (evalTimely 4581 (ymd (refYear : Int) 3 31) filing) fun ok =>
              .value (if ok then some amount else none)
  | .newBuild y v =>
      .value (if inPriorFiveYears refYear y then some v else none)
  | .acquisition y deed roll =>
      if !inPriorFiveYears refYear y then .value none
      else match deed.orElse (fun _ => roll) with
        | none => .blocked (.missing [FactKey.inputFact "basis_acquisition_deed_lei" [], FactKey.inputFact "basis_acquisition_roll_lei" []])
        | some v => .value (some v)

/-- Exact (pre-rounding) `Art. 458(1)–(4)` PF non-residential building tax (`D01`, `D03`, `B2`, `BL-03` fixes):
    - Blocks a `refYear` before `firstCoveredTaxYear` as before coverage.
    - Applies `Art. 456(1)` & `Art. 456(3)` greenhouse/silo relief (`BL-03` fix!; domicile reliefs rejected as `.conflict 456 458`).
    - If a qualifying basis exists within prior 5 years (and timely filed by March 31 for appraisals):
      `val * rate458 * mult` (with the mandatory floor check of `Art. 458(2)`).
    - Otherwise (`Art. 458(4)`): if fiscal organ notified owner by Oct 31 of `refYear - 1`, `2%`
      of `residentialFallback * mult`; if NOT notified by Oct 31, normal `rate458` applied to `residentialFallback * mult`;
      if notification unknown, `.blocked (.disputed 4584)`. -/
def evalBuildingTaxNonResPFExact (refYear : Nat) (basis : IndividualBasis458)
    (residentialFallback : Rat) (notice : Delivery) (c : CouncilRate)
    (relief : BuildingRelief456 := .none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if refYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else
    let multV : Verdict Rat := match relief with
      | .none => .value 1
      | .exemptArt456_1 =>
          withExemptionDocumentsFacts
            (FactKey.inputFact "documents_filing" [])
            (FactKey.inputFact "documents_issued_date" [])
            (FactKey.inputFact "documents_lodged_date" [])
            refYear documents (.value 0)
      | .greenhouseSilo fy => evalBuildingReliefMult456 refYear (.greenhouseSilo fy)
      | .apuseniOrDanubeDeltaDomicile | .domicileSevereDisability | .domicileAccentuatedDisability =>
          .blocked (.conflict 456 458)
    Core.Verdict.bind multV fun mult =>
      if mult == 0 then .value 0
      else
        Core.Verdict.bind (evalIndividualBasis458 refYear basis) fun optVal =>
          match optVal with
          | some v =>
              if v < 0 then .blocked (.conflict 4581 4581)
              else Core.Verdict.bind
                (validateBuildingRateFacts false true c
                  (FactKey.inputFact "c_current_rate_pct" [])
                  (FactKey.inputFact "c_prior2025_rate_pct" []) refYear) fun r => .value (v * r * mult)
          | none =>
              if residentialFallback < 0 then .blocked (.conflict 457 4584)
              else
                let noticeV : Verdict Bool := match notice with
                  | .unknown => .blocked (.missing [FactKey.inputFact "notice" []])
                  | _ => evalTimely 4584 (ymd ((refYear : Int) - 1) 10 31) notice
                Core.Verdict.bind noticeV fun notified =>
                  if notified then .value (residentialFallback * rateNonResFallbackPF * mult)
                  else Core.Verdict.bind
                    (validateBuildingRateFacts false true c
                      (FactKey.inputFact "c_current_rate_pct" [])
                      (FactKey.inputFact "c_prior2025_rate_pct" []) refYear) fun r => .value (residentialFallback * r * mult)

/-- Whole-leu rounded (`B1` fix!) `Art. 458(1)–(4)` PF non-residential building tax. -/
def evalBuildingTaxNonResPF (refYear : Nat) (basis : IndividualBasis458)
    (residentialFallback : Rat) (notice : Delivery) (c : CouncilRate)
    (relief : BuildingRelief456) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind (evalBuildingTaxNonResPFExact refYear basis residentialFallback notice c relief documents)
    fun exact =>
    .value (roundHalfUpLei exact : Rat)

/-- `Art. 459(1)–(3)` PF mixed-use building regime. -/
inductive MixedUsePF where
  | unknown
  | fiscalDomicileNoEconomicActivity
  | nonresAreaUndeclared
  | declaredNonResBase (nonresBase457 : Rat)
deriving DecidableEq, Repr

/-- Exact (pre-rounding) `Art. 459(1)–(3)` PF mixed-use building tax (`D01`, `D04`, `B2`, `BL-10` fixes):
    - Blocks a `refYear` before `firstCoveredTaxYear` as before coverage.
    - The residential share is a tax computed under `Art. 457`, so it takes the supplementary rate of the council.
    - Applies `residentialRelief : BuildingRelief456` (`Art. 456(2^4)–(2^6)`) on the residential share (`BL-10` fix!).
    - Short-circuits zero residential share (`nonres == total`) or zero non-res share (`nonres == 0`)
      so the unused council rate is NOT required (`D04` fix!).
    - `nonresAreaUndeclared` applies flat `0.3%` (`Art. 459(3)`). -/
def evalBuildingTaxMixedPFExact (totalBase457 : Rat) (useCase : MixedUsePF)
    (homeRate businessRate : CouncilRate)
    (residentialRelief : BuildingRelief456 := .none) (refYear : Nat := 2026)
    (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if refYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else if totalBase457 < 0 then .blocked (.conflict 459 457)
  else match useCase with
  | .unknown => .blocked (.disputed 459)
  | .fiscalDomicileNoEconomicActivity =>
      evalBuildingTaxResPFFromBaseExact totalBase457 residentialRelief homeRate refYear disabilityTiming
        councilSupplement documents
  | .nonresAreaUndeclared =>
      Core.Verdict.bind (evalBuildingReliefMult456 refYear residentialRelief disabilityTiming documents) fun mult =>
        .value (totalBase457 * rateMixedUndeclPF * mult)
  | .declaredNonResBase n =>
      if n < 0 || totalBase457 < n then .blocked (.conflict 459 457)
      else
        let homeV :=
          if totalBase457 == n then .value (0 : Rat)
          else evalBuildingTaxResPFFromBaseExact (totalBase457 - n) residentialRelief homeRate refYear disabilityTiming
            councilSupplement documents
        Core.Verdict.bind homeV fun home =>
          if n == 0 then .value home
          else Core.Verdict.bind (validateBuildingRate false true businessRate refYear) fun rNr =>
            .value (home + n * rNr)

/-- Whole-leu rounded (`B1` fix!) `Art. 459(1)–(3)` PF mixed-use building tax. -/
def evalBuildingTaxMixedPF (totalBase457 : Rat) (useCase : MixedUsePF)
    (homeRate businessRate : CouncilRate)
    (residentialRelief : BuildingRelief456 := .none) (refYear : Nat := 2026)
    (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind (evalBuildingTaxMixedPFExact totalBase457 useCase homeRate businessRate residentialRelief refYear
    disabilityTiming councilSupplement documents)
    fun exact => .value (roundHalfUpLei exact : Rat)

/-!
## 4. Title IX Chapter III — Land Tax (`Arts. 463–467`)
-/

/-- Statutory land use categories (`Art. 465(2), (4), (7)`).
    Note: `Art. 465(7^1)` religious non-economic land is modeled as an owner overlay (`D09`),
    NOT a mutually exclusive category! -/
inductive LandUseCategory where
  | construction
  | arable
  | pasture
  | hayfield
  | vineyard
  | orchard
  | forest
  | water
  | roadsRailways
  | nonProductive
  | economicBeach
deriving DecidableEq, Repr

/-- Exact `Art. 465(2)` unindexed statutory `(min, max)` band (lei/ha) for intravilan land with constructions. -/
def builtUpAreaConstrBand465_2 (z : LocalityZone) (r : LocalityRank) : Nat × Nat :=
  match z, r with
  | .zoneA, .rank0   => (8282, 20706)
  | .zoneA, .rankI   => (6878, 17194)
  | .zoneA, .rankII  => (6042, 15106)
  | .zoneA, .rankIII => (5236, 13090)
  | .zoneA, .rankIV  => ( 711,  1788)
  | .zoneA, .rankV   => ( 569,  1422)
  | .zoneB, .rank0   => (6878, 17194)
  | .zoneB, .rankI   => (5199, 12998)
  | .zoneB, .rankII  => (4215, 10538)
  | .zoneB, .rankIII => (3558,  8894)
  | .zoneB, .rankIV  => ( 569,  1422)
  | .zoneB, .rankV   => ( 427,  1068)
  | .zoneC, .rank0   => (5199, 12998)
  | .zoneC, .rankI   => (3558,  8894)
  | .zoneC, .rankII  => (2668,  6670)
  | .zoneC, .rankIII => (1690,  4226)
  | .zoneC, .rankIV  => ( 427,  1068)
  | .zoneC, .rankV   => ( 284,   710)
  | .zoneD, .rank0   => (3558,  8894)
  | .zoneD, .rankI   => (1690,  4226)
  | .zoneD, .rankII  => (1410,  3526)
  | .zoneD, .rankIII => ( 984,  2439)
  | .zoneD, .rankIV  => ( 278,   696)
  | .zoneD, .rankV   => ( 142,   356)

/-- Exact 2026 `Art. 465(4)` unit tax (lei/ha) for intravilan land with other use categories (exempt from Art. 491 indexation). -/
def builtUpAreaOtherUnitTax465_4 (cat : LandUseCategory) (z : LocalityZone) : Option Nat :=
  match cat, z with
  | .construction,  _      => none
  | .arable,        .zoneA => some 75
  | .arable,        .zoneB => some 56
  | .arable,        .zoneC => some 51
  | .arable,        .zoneD => some 41
  | .pasture,       .zoneA => some 56
  | .pasture,       .zoneB => some 51
  | .pasture,       .zoneC => some 41
  | .pasture,       .zoneD => some 36
  | .hayfield,      .zoneA => some 56
  | .hayfield,      .zoneB => some 51
  | .hayfield,      .zoneC => some 41
  | .hayfield,      .zoneD => some 36
  | .vineyard,      .zoneA => some 122
  | .vineyard,      .zoneB => some 94
  | .vineyard,      .zoneC => some 75
  | .vineyard,      .zoneD => some 51
  | .orchard,       .zoneA => some 143
  | .orchard,       .zoneB => some 122
  | .orchard,       .zoneC => some 94
  | .orchard,       .zoneD => some 75
  | .forest,        .zoneA => some 75
  | .forest,        .zoneB => some 56
  | .forest,        .zoneC => some 51
  | .forest,        .zoneD => some 41
  | .water,         .zoneA => some 41
  | .water,         .zoneB => some 36
  | .water,         .zoneC => some 22
  | .water,         .zoneD => some 0
  | .economicBeach, .zoneA => some 41
  | .economicBeach, .zoneB => some 36
  | .economicBeach, .zoneC => some 22
  | .economicBeach, .zoneD => some 0
  | .roadsRailways, _      => some 0
  | .nonProductive, _      => some 0

/-- Exact `Art. 465(5)` locality rank correction coefficients (for `Art. 465(3)-(4)` ONLY). -/
def rankCoeff465_5 : LocalityRank → Rat
  | .rank0   => 8
  | .rankI   => 5
  | .rankII  => 4
  | .rankIII => 3
  | .rankIV  => 11 / 10
  | .rankV   => 1

/-- Exact 2026 `Art. 465(7)` extravilan `(min, max)` unit tax bands (lei/ha; exempt from Art. 491 indexation). -/
def outsideBuiltUpAreaBand465_7 : LandUseCategory → Nat × Nat
  | .construction  => ( 60,  83)
  | .arable        => (112, 134)
  | .pasture       => ( 54,  75)
  | .hayfield      => ( 54,  75)
  | .vineyard      => (129, 148)
  | .orchard       => (129, 150)
  | .forest        => ( 22,  43)
  | .water         => (  3,  15)
  | .economicBeach => (  3,  15)
  | .roadsRailways => (  0,   0)
  | .nonProductive => (  0,   0)

/-- Evidence for one `Art. 465(2)` + `Art. 491(1)` indexed intravilan construction cell (`D07` fix).
    If `indexedIn2025 = false`, verbatim `Art. 491(1)` mandates applying `indexedHigh`! -/
structure IndexedCell465_2 where
  zone          : LocalityZone
  rank          : LocalityRank
  statutoryBand : Nat × Nat
  indexedLow    : Nat
  indexedHigh   : Nat
  indexedIn2025 : Bool
  chosenRate    : Option Rat
deriving DecidableEq, Repr

/-- Land location and legal regime (`D07`, `D08` fixes). -/
inductive LandRegime where
  | builtUpAreaConstruction (cell : Option IndexedCell465_2)
  | builtUpAreaOther (pjHasAgriculturalCharter : Bool) (pjHasAgriculturalRevExp : Option Bool)
  | outsideBuiltUpArea
deriving DecidableEq, Repr

/-- `Art. 464(1), (2^4)–(2^6)` land tax reliefs active in 2026 (`BL-05` fix):
    - `exemptArt464_1`: `100%` statutory exemption (`Art. 464(1)`)
    - `apuseniOrDanubeDeltaDomicile`: `50%` reduction on land appurtenant to domicile (`Art. 464(2^4)`)
    - `domicileSevereDisability`: `50%` reduction on land appurtenant to domicile (`Art. 464(2^5)`)
    - `domicileAccentuatedDisability`: `25%` reduction on land appurtenant to domicile (`Art. 464(2^6)`). -/
inductive LandRelief464 where
  | none
  | exemptArt464_1
  | apuseniOrDanubeDeltaDomicile    -- Art. 464(2^4): 50% reduction
  | domicileSevereDisability        -- Art. 464(2^5): 50% reduction
  | domicileAccentuatedDisability   -- Art. 464(2^6): 25% reduction
deriving DecidableEq, Repr

/-- Full-year baseline `Art. 464(1), (2^4)–(2^6)` land tax multiplier (for disability reliefs with mid-year
    `OUG 9/2026` + `OUG 17/2026 Art. XVII` timing, use `evalLandReliefMult464`). -/
def evalArt464ReliefMultiplier : LandRelief464 → Rat
  | .none                          => 1
  | .exemptArt464_1                => 0
  | .apuseniOrDanubeDeltaDomicile  => 1 / 2
  | .domicileSevereDisability      => 1 / 2
  | .domicileAccentuatedDisability => 3 / 4

/-- Timing-aware `Art. 464(1), (2^4)–(2^8)` land tax multiplier (`B6` closure):
    requires explicit `disabilityTiming` whenever `landRelief` is `.domicileSevereDisability` or
    `.domicileAccentuatedDisability` (blocking cleanly if omitted!). -/
def evalLandReliefMult464 (landRelief : LandRelief464)
    (disabilityTiming : Option DisabilityTiming := none) : Verdict Rat :=
  match landRelief with
  | .none                          => .value 1
  | .exemptArt464_1                => .value 0
  | .apuseniOrDanubeDeltaDomicile  => .value (1 / 2)
  | .domicileSevereDisability      => evalDisabilityTaxableMultiplier (1 / 2) disabilityTiming
  | .domicileAccentuatedDisability => evalDisabilityTaxableMultiplier (1 / 4) disabilityTiming

/-- Exact (pre-rounding) `Art. 465` + `Art. 491(1)` land tax in lei (`D07`, `D08`, `D09`, `B2`, `B6`, `BL-05`, `BL-07` fixes):
    - Blocks a `taxYear` before `firstCoveredTaxYear` as before coverage, and adds the supplementary rate of
      the council for the year to a tax above zero (`evalCouncilSupplement`)
    - `roadsRailways` and `nonProductive` -> unconditional `0`
    - `landRelief : LandRelief464` (`Art. 464(1), (2^4)–(2^8)`, `BL-05` & `B6` fixes): `exemptArt464_1` short-circuits
      to `0`, from `exemptionDocumentsFirstYear` with its `documents` (`withExemptionDocuments`); disability reliefs require explicit `disabilityTiming` (`OUG 9/2026` + `OUG 17/2026 Art. XVII`)
    - `religiousNonEconomic : Option Bool` overlay (`Art. 465(7^1)`, `D09`): blocks `.disputed 46571`
      if unknown, returns `0` when `some true` across ANY category
    - `builtUpAreaConstruction`: validates indexed `Art. 491(1)` cell (including `indexedLow ≥ statutoryBand.1` and
      `indexedHigh ≥ statutoryBand.2`, `BL-07` fix) and applies `indexedHigh` when `indexedIn2025 = false` (`D07`)
    - `builtUpAreaOther`: if `pjHasAgriCharter = true`, requires `pjHasAgriRevExp : Option Bool`
      (blocking `.disputed 4656` if unknown, `D08`), switching to `Art. 465(7)` iff `some true`
    - `outsideBuiltUpArea`: `hectares * councilRate * zoneCoeff457 zone rank`. -/
def evalLandTaxExact (hectares : Rat) (z : LocalityZone) (r : LocalityRank)
    (cat : LandUseCategory) (regime : LandRegime)
    (extraCouncilLeiHa : Option Rat) (religiousNonEconomic : Option Bool)
    (landRelief : LandRelief464 := .none) (taxYear : Nat := 2026)
    (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if taxYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else if hectares < 0 then .blocked (.conflict 4651 4651)
  else if cat == .roadsRailways || cat == .nonProductive then .value 0
  else
    let multV : Verdict Rat :=
      if landRelief == .exemptArt464_1 then
        withExemptionDocumentsFacts
          (FactKey.inputFact "documents_filing" [])
          (FactKey.inputFact "documents_issued_date" [])
          (FactKey.inputFact "documents_lodged_date" [])
          taxYear documents (.value 0)
      else match evalLandReliefMult464 landRelief disabilityTiming with
        | .blocked (.missing [.transitionalAct 45628]) =>
            .blocked (.missing [FactKey.inputFact "disability_timing" []])
        | v => v
    Core.Verdict.bind multV fun mult =>
      if mult == 0 then .value 0
      else
        Core.Verdict.bind (requireInputFact (FactKey.inputFact "religious_non_economic" []) religiousNonEconomic) fun isRelig =>
          if isRelig then .value 0
          else
            let baseV : Verdict Rat := match regime with
              | .builtUpAreaConstruction cellOpt =>
                  if cat != .construction then .blocked (.conflict 4652 4653)
                  else
                    match cellOpt with
                    | none =>
                        .blocked (.missing [
                          FactKey.inputFact "regime_built_up_area_construction_cell_zone" [],
                          FactKey.inputFact "regime_built_up_area_construction_cell_rank" [],
                          FactKey.inputFact "regime_built_up_area_construction_cell_statutory_band_first_lei" [],
                          FactKey.inputFact "regime_built_up_area_construction_cell_statutory_band_second_lei" [],
                          FactKey.inputFact "regime_built_up_area_construction_cell_indexed_low_lei" [],
                          FactKey.inputFact "regime_built_up_area_construction_cell_indexed_high_lei" [],
                          FactKey.inputFact "regime_built_up_area_construction_cell_indexed_in2025" []])
                    | some c =>
                      if c.zone != z || c.rank != r || c.statutoryBand != builtUpAreaConstrBand465_2 z r ||
                         c.indexedHigh < c.indexedLow || c.indexedLow == 0 ||
                         c.indexedLow < c.statutoryBand.1 || c.indexedHigh < c.statutoryBand.2 then
                        .blocked (.conflict 4652 4911)
                      else
                        let rateV :=
                          if c.indexedIn2025 then
                            requireInBandFact 4652 (FactKey.inputFact "regime_built_up_area_construction_cell_chosen_rate_lei" [])
                              (c.indexedLow : Rat) (c.indexedHigh : Rat) c.chosenRate
                          else .value (c.indexedHigh : Rat)
                        Core.Verdict.bind rateV fun rate => .value (hectares * rate)
              | .builtUpAreaOther agriCharter agriBooks =>
                  if cat == .construction then .blocked (.conflict 4653 4652)
                  else
                    let useExtraV :=
                      if agriCharter then
                        requireInputFact (FactKey.inputFact "regime_built_up_area_other_pj_has_agricultural_rev_exp" []) agriBooks
                      else .value false
                    Core.Verdict.bind useExtraV fun useExtra =>
                      if !useExtra then
                        Core.Verdict.bind (requireDisputedFact 4654 (builtUpAreaOtherUnitTax465_4 cat z)) fun unit =>
                          .value (hectares * (unit : Rat) * rankCoeff465_5 r)
                      else
                        let (lo, hi) := outsideBuiltUpAreaBand465_7 cat
                        Core.Verdict.bind (requireInBandFact 4657 (FactKey.inputFact "extra_council_lei_ha_lei" []) (lo : Rat) (hi : Rat) extraCouncilLeiHa) fun rate =>
                          .value (hectares * rate * zoneCoeff457 z r)
              | .outsideBuiltUpArea =>
                  let (lo, hi) := outsideBuiltUpAreaBand465_7 cat
                  Core.Verdict.bind (requireInBandFact 4657 (FactKey.inputFact "extra_council_lei_ha_lei" []) (lo : Rat) (hi : Rat) extraCouncilLeiHa) fun rate =>
                    .value (hectares * rate * zoneCoeff457 z r)
            Core.Verdict.bind baseV fun base =>
              Core.Verdict.bind (evalCouncilSupplement taxYear councilSupplement) fun supplement =>
                .value (applyCouncilSupplement (base * mult) supplement)

/-- Whole-leu rounded (`HG 1/2016 pct. 11 lit. n)`, `B1` fix!) `Art. 465` + `Art. 491(1)` land tax. -/
def evalLandTax (hectares : Rat) (z : LocalityZone) (r : LocalityRank)
    (cat : LandUseCategory) (regime : LandRegime)
    (extraCouncilLeiHa : Option Rat) (religiousNonEconomic : Option Bool)
    (landRelief : LandRelief464) (taxYear : Nat := 2026)
    (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind (evalLandTaxExact hectares z r cat regime extraCouncilLeiHa religiousNonEconomic landRelief taxYear
    disabilityTiming councilSupplement documents)
    fun exact => .value (roundHalfUpLei exact : Rat)

/-!
## 5. Title IX Chapter IV — Vehicle Tax (`Arts. 468–472`)
-/

/-- 2026 `Art. 470(2)` registered motor vehicle classes (8 table rows). -/
inductive EngineClass where
  | car
  | motorcycleTricycleQuad
  | busMinibus
  | otherAtMost12t
deriving DecidableEq, Repr

/-- `Art. 470(2)` pollution norms (`cols 3–6`). -/
inductive EuroNorm where
  | nonEuroOrE0E3
  | euro4
  | euro5
  | euro6
deriving DecidableEq, Repr

/-- Vehicle propulsion (`Art. 470(2), (3), (3^1)`): low-CO2 hybrid applies across ALL engine classes (`D13`). -/
inductive Propulsion where
  | electric
  | combustion (norm : Option EuroNorm)
  | hybrid (gramsCO2Km : Option Rat) (localDiscountRate : Option Rat)
deriving DecidableEq, Repr

/-- `Art. 469(2^1)–(2^2)` disability relief on one vehicle strictly `< 2000 cmc` (`D16`). -/
inductive VehicleDisabilityRelief where
  | none
  | severe      -- 50% reduction (strictly cc < 2000)
  | accentuated -- 25% reduction (strictly cc < 2000)
deriving DecidableEq, Repr

/-- Exact ceiling division into 200 cm³ groups (`Art. 470(2)`). -/
def groups200 (cc : Nat) : Nat := (cc + 199) / 200

/-- Exact 2026 `Art. 470(2)` table row (in tenths of lei per 200 cm³ group; col 0..3 = E0-3..E6, col 4 = hybrid).
    Enforces the exact verbatim statutory drafting gap at `cc == 3001` for passenger cars (`D10` fix!). -/
def per200Row470_2 (kind : EngineClass) (cc : Nat) : Verdict (Vector Nat 5) :=
  match kind with
  | .busMinibus             => .value #v[312, 300, 281, 264, 259]
  | .otherAtMost12t         => .value #v[390, 375, 351, 330, 324]
  | .motorcycleTricycleQuad =>
      .value (if cc ≤ 1600 then #v[195, 188, 176, 165, 162] else #v[221, 213, 199, 187, 184])
  | .car =>
      if cc ≤ 1600 then .value #v[195, 188, 176, 165, 162]
      else if cc ≤ 2000 then .value #v[297, 285, 267, 251, 246]
      else if cc ≤ 2600 then .value #v[922, 886, 828, 778, 763]
      else if cc ≤ 3000 then .value #v[1829, 1728, 1541, 1512, 1498]
      else if cc == 3001 then
        -- D10: Verbatim row 5 ends at 3,000 cmc and row 6 says "peste 3.001 cmc" (> 3001)!
        .blocked (.disputed 470206)
      else .value #v[3190, 2973, 2944, 2900, 2755]

/-- Full-year baseline `Art. 469(2^1)–(2^2)` multiplier for vehicles with recorded cylinder capacity (`cc < 2000`).
    For mid-year `OUG 9/2026` + `OUG 17/2026 Art. XVII` timing, use `evalVehicleDisabilityMult469`. -/
def evalArt469VehicleDisabilityMult (relief : VehicleDisabilityRelief) (cc : Nat) : Rat :=
  match relief with
  | .none        => 1
  | .severe      => if cc < 2000 then 1 / 2 else 1
  | .accentuated => if cc < 2000 then 3 / 4 else 1

/-- Timing-aware `Art. 469(2^1)–(2^3)` vehicle disability multiplier (`B6` & `I3` closure):
    - `cc ≥ 2000` is dispositively ineligible (`Art. 469(2^1)` strictly `< 2000 cmc`) -> `.value 1`.
    - `cc < 2000` with `.severe` or `.accentuated` requires explicit `disabilityTiming`
      (`OUG 9/2026` + `OUG 17/2026 Art. XVII`), blocking cleanly when omitted! -/
def evalVehicleDisabilityMult469 (relief : VehicleDisabilityRelief) (cc : Nat)
    (disabilityTiming : Option DisabilityTiming := none) : Verdict Rat :=
  match relief with
  | .none        => .value 1
  | .severe      => if cc < 2000 then evalDisabilityTaxableMultiplier (1 / 2) disabilityTiming else .value 1
  | .accentuated => if cc < 2000 then evalDisabilityTaxableMultiplier (1 / 4) disabilityTiming else .value 1

/-- Exact (pre-rounding) `Art. 470(2), (3), (3^1)` & `Art. 469(1), (2^1)–(2^3)` motor vehicle tax in lei, by
    the table of the Code, before the supplementary rate of the council:
    - `exempt469 = some true` -> `0` (`none` blocks `.disputed 469`)
    - `.electric` -> `40 lei` flat (`Art. 470(3^1)`) when `disability == .none`; blocks `.disputed 46921`
      when `disability ≠ .none` because electric vehicles have no cylinder capacity (`VX-F7` fix!)
    - Rejects `cc == 0` for combustion/hybrid (`D12` fix!)
    - Blocks `cc == 3001` for passenger cars (`D10` fix!)
    - Applies `Art. 470(3)` low-CO2 hybrid (`≤ 50 g/km`, `≤ 30%` local reduction) across ALL 4 engine classes (`D13` fix!)
    - Applies `Art. 469(2^1)–(2^3)` + `OUG 9/2026` + `OUG 17/2026 Art. XVII` disability relief strictly `< 2000 cmc`
      with mandatory `disabilityTiming` (`D16`, `B6`, `I3` fixes!). -/
def evalMotorVehicleTableTaxExact (kind : EngineClass) (ccOpt : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) (disability : VehicleDisabilityRelief := .none)
    (disabilityTiming : Option DisabilityTiming := none) : Verdict Rat :=
  Core.Verdict.bind (requireDisputedFact 469 exempt469) fun isExempt =>
    if isExempt then .value 0
    else match prop with
    | .electric =>
        match disability with
        | .none => .value electricVehicleTaxLei
        | .severe | .accentuated => .blocked (.disputed 46921)
    | .combustion normOpt =>
        Core.Verdict.bind (requireDisputedFact 4709 ccOpt) fun cc =>
          if cc == 0 then .blocked (.conflict 4702 4709)
          else
            Core.Verdict.bind (per200Row470_2 kind cc) fun row =>
              Core.Verdict.bind (requireDisputedFact 4702 normOpt) fun norm =>
                Core.Verdict.bind (evalVehicleDisabilityMult469 disability cc disabilityTiming) fun disMult =>
                  let idx : Fin 5 := match norm with
                    | .nonEuroOrE0E3 => 0 | .euro4 => 1 | .euro5 => 2 | .euro6 => 3
                  let base := (groups200 cc : Rat) * ((row[idx] : Nat) : Rat) / 10
                  .value (base * disMult)
    | .hybrid gramsOpt redOpt =>
        Core.Verdict.bind (requireDisputedFact 4709 ccOpt) fun cc =>
          if cc == 0 then .blocked (.conflict 4702 4709)
          else
            Core.Verdict.bind (per200Row470_2 kind cc) fun row =>
              Core.Verdict.bind (requireDisputedFact 4703 gramsOpt) fun g =>
                if g < 0 then .blocked (.conflict 4703 4703)
                else
                  let base := (groups200 cc : Rat) * ((row[4] : Nat) : Rat) / 10
                  let afterHybridV :=
                    if g > 50 then .value base
                    else
                      Core.Verdict.bind (requireInBand 4703 0 rateMaxHybridRed redOpt) fun red =>
                        .value (base * (1 - red))
                  Core.Verdict.bind afterHybridV fun afterHybrid =>
                    Core.Verdict.bind (evalVehicleDisabilityMult469 disability cc disabilityTiming) fun disMult =>
                      .value (afterHybrid * disMult)

/-- Exact (pre-rounding) motor vehicle tax of a fiscal year: the table tax of `evalMotorVehicleTableTaxExact`
    plus the supplementary rate of the council for that year (`evalCouncilSupplement`). A year before
    `firstCoveredTaxYear` is blocked as before coverage. A tax of zero needs no supplementary rate. An exemption of
    `Art. 469(1)` owes nothing, from `exemptionDocumentsFirstYear` with its `documents` (`withExemptionDocuments`).
    Without them the vehicle is taxed like any other. -/
def evalMotorVehicleTaxExact (kind : EngineClass) (ccOpt : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) (disability : VehicleDisabilityRelief := .none)
    (taxYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if taxYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else
    let tableV : Verdict Rat :=
      if exempt469 == some true then
        Core.Verdict.bind (withExemptionDocuments taxYear documents (.value 0)) fun taxedShare =>
          if taxedShare == 0 then .value 0
          else evalMotorVehicleTableTaxExact kind ccOpt prop (some false) disability disabilityTiming
      else evalMotorVehicleTableTaxExact kind ccOpt prop exempt469 disability disabilityTiming
    Core.Verdict.bind tableV fun tax =>
      if tax == 0 then .value 0
      else Core.Verdict.bind (evalCouncilSupplement taxYear councilSupplement) fun supplement =>
        .value (applyCouncilSupplement tax supplement)

/-- Whole-leu rounded (`HG 1/2016 pct. 114`, `B1` fix!) motor vehicle tax (`e.g. 225.9 -> 226`). -/
def evalMotorVehicleTax (kind : EngineClass) (ccOpt : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) (disability : VehicleDisabilityRelief := .none)
    (taxYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind (evalMotorVehicleTaxExact kind ccOpt prop exempt469 disability taxYear disabilityTiming
    councilSupplement documents) fun exact =>
    .value (roundHalfUpLei exact : Rat)

/-- Exact (pre-rounding) `Art. 470(4)` standalone sidecar tax: `50%` of the motorcycle's tax (`D14`). -/
def evalSidecarStandaloneTaxExact (motorcycleTax : Verdict Rat) : Verdict Rat :=
  Core.Verdict.bind motorcycleTax fun t =>
    if t < 0 then .blocked (.conflict 4704 4704) else .value (t / 2)

/-- Whole-leu rounded (`HG 1/2016 pct. 114`) `Art. 470(4)` standalone sidecar tax.
    NOTE (`HG 1/2016 pct. 11 lit. n) (ii)`): callers MUST pass an unrounded `*Exact` motorcycle tax
    (`evalMotorVehicleTaxExact`) so `roundHalfUpLei` is applied ONCE at the end. -/
def evalSidecarStandaloneTax (motorcycleTax : Verdict Rat) : Verdict Rat :=
  Core.Verdict.bind (evalSidecarStandaloneTaxExact motorcycleTax) fun exact =>
    .value (roundHalfUpLei exact : Rat)

/-- Exact (pre-rounding) `Art. 470(4)` combined motorcycle + sidecar total tax (`150%`, `D14`). -/
def evalMotorcycleWithSidecarTaxExact (motorcycleTax : Verdict Rat) : Verdict Rat :=
  Core.Verdict.bind motorcycleTax fun t =>
    if t < 0 then .blocked (.conflict 4704 4704) else .value (t + t / 2)

/-- Whole-leu rounded (`HG 1/2016 pct. 114`, `HG pct. 11 lit. n) (ii)`, Opus `N2`) `Art. 470(4)` combined
    motorcycle + sidecar total tax. Callers MUST pass an unrounded `*Exact` motorcycle tax
    (`evalMotorVehicleTaxExact`) so `roundHalfUpLei` is applied ONCE at the end (`600 cmc` Euro 6: `74.25 -> 74`,
    not `75`). For single-call end-to-end evaluation from vehicle specs, use `evalMotorcycleWithSidecarTaxFromSpec`. -/
def evalMotorcycleWithSidecarTax (motorcycleTax : Verdict Rat) : Verdict Rat :=
  Core.Verdict.bind (evalMotorcycleWithSidecarTaxExact motorcycleTax) fun exact =>
    .value (roundHalfUpLei exact : Rat)

/-- End-to-end `Art. 470(4)` combined motorcycle + sidecar tax composing `evalMotorVehicleTaxExact` and
    `evalMotorcycleWithSidecarTaxExact` with a SINGLE `roundHalfUpLei` at the end (`HG pct. 11 lit. n) (ii)`,
    Opus `N2`: `600 cmc` Euro 6 = `49.5 + 24.75 = 74.25 -> 74`, never double-rounded to `75`). An exempt
    motorcycle owes nothing, from `exemptionDocumentsFirstYear` with its `documents` (`Art. 469(1^1)`). -/
def evalMotorcycleWithSidecarTaxFromSpec (ccOpt : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) (disability : VehicleDisabilityRelief)
    (taxYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  let mapMotoMissing {α : Type} : Verdict α → Verdict α
    | .blocked (.disputed 469) => .blocked (.missing [FactKey.inputFact "exempt469" []])
    | .blocked (.disputed 4709) => .blocked (.missing [FactKey.inputFact "cc_opt" []])
    | .blocked (.disputed 4702) => .blocked (.missing [FactKey.inputFact "prop_combustion_norm" []])
    | .blocked (.disputed 4703) =>
        match prop with
        | .hybrid none _ => .blocked (.missing [FactKey.inputFact "prop_hybrid_grams_co2_km" []])
        | _ => .blocked (.missing [FactKey.inputFact "prop_hybrid_local_discount_rate_pct" []])
    | .blocked (.missing [.transitionalAct 45628]) =>
        .blocked (.missing [FactKey.inputFact "disability_timing" []])
    | .blocked (.disputed 45611) =>
        .blocked (.missing (documents.missingFacts
          (FactKey.inputFact "documents_filing" [])
          (FactKey.inputFact "documents_issued_date" [])
          (FactKey.inputFact "documents_lodged_date" [])))
    | v => v
  mapMotoMissing <|
    evalMotorcycleWithSidecarTax
      (evalMotorVehicleTaxExact .motorcycleTricycleQuad ccOpt prop exempt469 disability taxYear disabilityTiming
        councilSupplement documents)

/-- Unindexed 2016 statutory base amounts for `Art. 470(7)` trailers/semitrailers/caravans by MTMA (kg):
    `≤ 1t -> 9`, `(1t, 3t] -> 34`, `(3t, 5t] -> 52`, `> 5t -> 64` lei.
    NOTE: `Art. 470(7)` is NOT on the `Art. 491(1)` indexation exception list (`B3`). -/
def trailerBase2016_470_7 (mtmaKg : Nat) : Verdict Rat :=
  if mtmaKg == 0 then .blocked (.conflict 4707 4707)
  else if mtmaKg ≤ 1000 then .value 9
  else if mtmaKg ≤ 3000 then .value 34
  else if mtmaKg ≤ 5000 then .value 52
  else .value 64

/-- `Art. 470(7)` + `Art. 491` trailer/semitrailer/caravan tax (`B3` fix!). `indexed2026Amount` is the amount
    the council indexed for `taxYear`:
    - If `taxYear` is before `TitleIX_Rem.storedTextFirstYear` -> blocked as before coverage. `Art. 470(7)`
      keeps its wording of 1 January 2016, so 2025 computes.
    - If `partOfArt470_6Combination = true` -> `.blocked (.outOfScope 4706)` (governed by `Art. 470(6)`, not `(7)`).
    - If `indexed2026Amount = none` -> `.blocked (.missing [.historicalText 491 1])` (never silently returns
      unindexed 2016 base `9 lei` as the tax of the year!).
    - If `indexed2026Amount = some amt`: validates `amt ≥ base2016` (else `.blocked (.conflict 4707 4911)`)
      and returns whole-leu `roundHalfUpLei amt`. -/
def evalTrailerTax470_7 (mtmaKg : Nat) (taxYear : Nat := 2026)
    (indexed2026Amount : Option Rat := none)
    (partOfArt470_6Combination : Bool) : Verdict Rat :=
  if taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if partOfArt470_6Combination then .blocked (.outOfScope 4706)
  else
    Core.Verdict.bind (trailerBase2016_470_7 mtmaKg) fun base2016 =>
      match indexed2026Amount with
      | none => .blocked (.missing [FactKey.inputFact "indexed2026_amount_lei" []])
      | some amt =>
          if amt < base2016 then .blocked (.conflict 4707 4911)
          else .value (roundHalfUpLei amt : Rat)

/-- `Art. 470(2^2)` registered tractor / locally registered vehicle tariff category (`D11`). -/
inductive RegistrationTariff470_2_2 where
  | registeredTractor
  | localRecordedCapacity (cc : Nat)
  | localNoRecordedCapacity
deriving DecidableEq, Repr

/-- Exact `Art. 470(2^2)` statutory `(min, max)` band (before `Art. 491` indexation), in force from
    1 January 2026 (`Legea nr. 239/2025 art. XII pct. 44`). Blocks an earlier year as before coverage and
    keeps the exact verbatim drafting gap at `cc == 4800` (`D11` fix!). -/
def evalRegistrationBand470_2_2 (tariff : RegistrationTariff470_2_2)
    (taxYear : Nat := 2026) : Verdict (Nat × Nat) :=
  if taxYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else match tariff with
  | .registeredTractor => .value (18, 18)
  | .localNoRecordedCapacity => .value (50, 150)
  | .localRecordedCapacity cc =>
      if cc == 0 then .blocked (.conflict 47022 4709)
      else if cc < 4800 then .value (2, 4)
      else if 4800 < cc then .value (4, 6)
      else
        -- D11: Verbatim II.1.1 says `< 4.800 cmc` and II.1.2 says `> 4.800 cmc`!
        .blocked (.disputed 47022)

/-- The first day of `Art. 471(1^1)` (`OUG 7/2026 art. V`, in force from 25 February 2026). -/
def sameYearSaleFirstDay : Day := ymd 2026 2 25

/-- `Art. 471(1^1)`: same-year vehicle acquisition, registration, and sale generates a single whole-leu tax
    due on `sold` (`D15`, `B1` fixes!). A sale before `sameYearSaleFirstDay` is before coverage, and a sale in
    another calendar year than the acquisition is `.outOfScope 471101`. -/
def evalSameYearVehicleSale (acquired registered sold : Day) (annualTax : Rat) : Verdict Due :=
  if sold < sameYearSaleFirstDay then .blocked (.beforeCoverage sameYearSaleFirstDay)
  else if annualTax < 0 || registered < acquired || sold < registered then
    .blocked (.conflict 4711 471101)
  else if (Core.dayToYmd acquired).1 != (Core.dayToYmd sold).1 then
    .blocked (.outOfScope 471101)
  else
    .value (Due.mk sold (roundHalfUpLei annualTax : Rat))

/-!
## 6. Title X — Construction Tax (`Arts. 496–500`)
-/

/-- `Art. 496(1)` entity classification for Title X scope. -/
inductive TaxpayerKindX where
  | romanianCompany
  | publicInstitution
  | nationalResearchInstitute
  | nonProfit
  | foreignEntity (hasRomanianPermanentEstablishment : Bool)
  | euLawCompany (seatedInRomania : Bool)
  | other
deriving DecidableEq, Repr

/-- `Art. 496(1)`: entities subject to Title X construction tax. -/
def inScope496 : TaxpayerKindX → Bool
  | .romanianCompany => true
  | .foreignEntity pe => pe
  | .euLawCompany ro  => ro
  | _                 => false

/-- `Art. 496(2)` lease attribution role. -/
inductive LeaseRoleX where
  | ordinary
  | financialLessor
  | financialLessee
  | operatingLessor
  | operatingLessee
deriving DecidableEq, Repr

/-- `Art. 496(2)`: financial lessee and operating lessor owe the construction tax. -/
def liableParty496 : LeaseRoleX → Bool
  | .financialLessor | .operatingLessee => false
  | _ => true

/-- `Art. 498(1), (1^4)` Title IX building-tax status of a construction (`D17`). -/
inductive LocalBuildingStatusX where
  | outsideBuildingTax
  | buildingTaxDue
  | buildingExempt
deriving DecidableEq, Repr

/-- `Art. 498(1^1)` territorial location of a construction. -/
inductive SiteX where
  | romanianLandOrInland
  | territorialSea
  | outsideRomania
deriving DecidableEq, Repr

/-- `Art. 498(1)(a)–(b), (1^2)` asset valuation basis. -/
inductive AssetBasisX where
  | own (grossBookVal accumulatedDep : Option Rat)
  | publicRight (contractVal : Option Rat)
deriving DecidableEq, Repr

/-- One Group 1 construction asset at the statutory observation date. -/
structure ConstructionAssetX where
  assetId     : Nat
  role        : LeaseRoleX
  isGroup1    : Bool
  site        : SiteX
  localStatus : Option LocalBuildingStatusX
  basis       : AssetBasisX
deriving DecidableEq, Repr

/-- Exact `Art. 498(1)–(1^4)` annual construction tax for one asset (`D17` fix!):
    - Excludes territorial sea, outside Romania, non-Group-1, non-liable lease party -> `0`
    - Requires `localStatus : Option LocalBuildingStatusX` (blocking `.missing [.inputFact "a_local_status" []]` if `none`)
    - Excludes `buildingTaxDue` and `buildingExempt` -> `0`
    - Own construction (`Art. 498(1)(a),(1^2)`): rejects `dep < 0 || gross < dep` as `.conflict 4981 49812`,
      computes exact `0.5% * (gross - dep)`
    - Public-domain right (`Art. 498(1)(b)`): rejects `contractVal < 0`, computes exact `0.25% * contractVal`. -/
def evalConstructionAssetTax (a : ConstructionAssetX) : Verdict Rat :=
  match a.site with
  | .territorialSea | .outsideRomania => .value 0
  | .romanianLandOrInland =>
      if !a.isGroup1 || !liableParty496 a.role then .value 0
      else
        Core.Verdict.bind (requireInputFact (FactKey.inputFact "a_local_status" []) a.localStatus) fun st =>
          match st with
          | .buildingTaxDue | .buildingExempt => .value 0
          | .outsideBuildingTax =>
              match a.basis with
              | .own grossOpt depOpt =>
                  match grossOpt, depOpt with
                  | none, none =>
                      .blocked (.missing [
                        FactKey.inputFact "a_basis_own_gross_book_val_lei" [],
                        FactKey.inputFact "a_basis_own_accumulated_dep_lei" []])
                  | none, some _ =>
                      .blocked (.missing [FactKey.inputFact "a_basis_own_gross_book_val_lei" []])
                  | some _, none =>
                      .blocked (.missing [FactKey.inputFact "a_basis_own_accumulated_dep_lei" []])
                  | some gross, some dep =>
                      if dep < 0 || gross < dep then .blocked (.conflict 4981 49812)
                      else .value ((gross - dep) * rateTitleXOwn)
              | .publicRight contractOpt =>
                  Core.Verdict.bind (requireInputFact (FactKey.inputFact "a_basis_public_right_contract_val_lei" []) contractOpt) fun v =>
                    if v < 0 then .blocked (.conflict 4981 4981)
                    else .value (v * rateTitleXPublic)

/-- Sum exact annual taxes across an asset list. -/
def sumConstructionAssets : List ConstructionAssetX → Verdict Rat
  | [] => .value 0
  | a :: rest =>
      Core.Verdict.bind (evalConstructionAssetTax a) fun t =>
        Core.Verdict.bind (sumConstructionAssets rest) fun s => .value (t + s)

/-- Calendar or modified 12-month fiscal year (`Art. 16(5)`, `Art. 499(2^1)`). `startMonth = 0` is January. -/
structure TaxPeriodX where
  startYear  : Nat
  startMonth : Fin 12
deriving DecidableEq, Repr

/-- Exact calendar date `offset` months after `p`'s start (`day = none` means last day of month). -/
def monthDayX (p : TaxPeriodX) (offset : Nat) (day : Option Nat) : Day :=
  let m := p.startMonth.val + offset
  let year : Int := (p.startYear + m / 12 : Nat)
  let month := m % 12 + 1
  ymd year month (day.getD (daysInMonth year month))

/-- Entity lifecycle during the Title X tax period (`Art. 498(2), (2^1), (2^2)`). -/
inductive EntityLifeX where
  | ongoing
  | newEntity (registered : Day)
  | ceasing (lastDay : Day)
deriving DecidableEq, Repr

/-- Asset inventory snapshot observed on `observedOn`. -/
structure InventoryX where
  observedOn : Day
  assets     : List ConstructionAssetX
deriving DecidableEq, Repr

/-- Early settlement evidence (`Art. 499(4^1)`): BOTH declaration AND full payment must occur
    on or before the 25th of month 5 (May 25 for calendar year) (`D18` fix!). -/
structure EarlySettlementX where
  declarationDay : Day
  paidInFullDay  : Day
deriving DecidableEq, Repr

/-- Computed Title X bill with assessed tax, 10% bonificatie, declaration deadline, payment dues,
    and rectification flag. -/
structure ConstructionBillX where
  assessed  : Rat
  discount  : Rat
  declareBy : Day
  payments  : List Due
  rectifies : Bool
deriving DecidableEq, Repr

/-- The first fiscal year of the stored Title X text: `OUG nr. 156/2024 art. LXIV pct. 16-18` amended
    `Arts. 498, 499` from 1 January 2025, and the corpus holds no law text before that day. -/
def constructionTaxFirstCoveredYear : Nat := 2025

/-- Exact Title X assessment & payment schedule (`Arts. 496–499`, `OUG 21/2025`, `D18` & `VX-F5` fixes!):
    - `startYear` before `constructionTaxFirstCoveredYear`: blocked as before coverage
    - `startYear` after `Art499.constructionTaxLastYear`: `.value none`, no construction tax is owed
    - `!inScope496 person`: `.value none`
    - `newEntity d`: 30th day = `d + 29`; if `d + 29 ≥ stop`, a bill of 0 lei without payments, because the declaration
      of `Art. 499(4)` stays due (`CPF Art. 101(3)(c)`); else prorated `(stop - d) / 365`, due 25th of month 13
    - `ceasing d`: prorated `(d - start + 1) / 365`, due on `d`, `rectifies := filing < d`. After an advance payment the
      bonus is 10% of the prorated tax (`Art. 499(4^2)`) and only what the prorated tax less 10% exceeds the prepaid
      annual tax less 10% is left to pay, which happens on 31 December of a leap year (366 days over 365)
    - `ongoing`: observed on `start - 1`, filing 25th of month 5, equal halves end of month 6 & end of month 10
    - `Art. 499(4^1)` dual gate: 10% bonificatie iff BOTH `declarationDay` AND `paidInFullDay` keep their last day!
    - Every declaration and payment day that is not a working day moves (`CPF Art. 75, 155(2)`,
      `Art499.centralMandatoryDueDay`), and the voluntary advance payment to the next working day -/
def evalConstructionBill (p : TaxPeriodX) (person : TaxpayerKindX) (life : EntityLifeX)
    (invOpt : Option InventoryX) (advance : Option EarlySettlementX) :
    Verdict (Option ConstructionBillX) :=
  if p.startYear < constructionTaxFirstCoveredYear then
    .blocked (.beforeCoverage (ymd constructionTaxFirstCoveredYear 1 1))
  else if Art499.constructionTaxLastYear < p.startYear then .value none
  else if !inScope496 person then .value none
  else
    let start  := monthDayX p 0 (some 1)
    let stop   := monthDayX p 12 (some 1)
    let filing := monthDayX p 4 (some 25)
    Core.Verdict.bind (Art499.centralMandatoryDueDay filing) fun filingDue =>
    Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict filing) fun advancePaymentDue =>
    let lifeParams : Verdict (Day × Rat × Day × Bool) :=
      match life with
      | .ongoing =>
          .value (start - 1, 1, filing, false)
      | .ceasing d =>
          if d < start || stop ≤ d then .blocked (.conflict 49821 4993)
          else .value (start - 1, ((d - start + 1 : Int) : Rat) / 365, d, decide (filingDue < d))
      | .newEntity d =>
          if d < start || stop ≤ d then .blocked (.conflict 49822 4994)
          else .value (d + 29, ((stop - d : Int) : Rat) / 365, monthDayX p 12 (some 25), false)
    Core.Verdict.bind lifeParams fun (obs, fraction, deadline, rectifies) =>
      Core.Verdict.bind (Art499.centralMandatoryDueDay deadline) fun declareBy =>
        if stop ≤ obs then .value (some (ConstructionBillX.mk 0 0 declareBy [] false))
        else
          Core.Verdict.bind (requireDisputedFact 4981 invOpt) fun inv =>
            if inv.observedOn != obs then .blocked (.conflict 4981 4982)
            else if !(inv.assets.map (·.assetId)).Nodup then .blocked (.conflict 4981 4981)
            else
              Core.Verdict.bind (sumConstructionAssets inv.assets) fun annualSum =>
                let tax := annualSum * fraction
                let prepaidV : Verdict Bool :=
                  match advance with
                  | none => .value false
                  | some a =>
                      let (earliest, lastDeclaration, lastPayment) := match life with
                        | .newEntity _ => (obs, advancePaymentDue, advancePaymentDue)
                        | .ceasing d   => (start, min d filingDue, min d advancePaymentDue)
                        | .ongoing     => (start, filingDue, advancePaymentDue)
                      if a.declarationDay < earliest || a.paidInFullDay < earliest then
                        .blocked (.conflict 49941 4981)
                      else
                        .value (decide (a.declarationDay ≤ lastDeclaration ∧ a.paidInFullDay ≤ lastPayment))
                Core.Verdict.bind prepaidV fun prepaid =>
                Core.Verdict.bind (Art499.centralMandatoryDueDay (monthDayX p 5 none)) fun firstDue =>
                Core.Verdict.bind (Art499.centralMandatoryDueDay (monthDayX p 9 none)) fun secondDue =>
                  let discount := if prepaid then tax * rateTitleXBonus else 0
                  let dues :=
                    match life with
                    | .ceasing _ =>
                        let prepaidLei := annualSum - annualSum * rateTitleXBonus
                        if !prepaid then [Due.mk declareBy tax]
                        else if prepaidLei < tax - discount then [Due.mk declareBy (tax - discount - prepaidLei)]
                        else []
                    | .newEntity _ => [Due.mk (if prepaid then advancePaymentDue else declareBy) (tax - discount)]
                    | .ongoing =>
                        if prepaid then [Due.mk advancePaymentDue (tax - discount)]
                        else [Due.mk firstDue (tax / 2), Due.mk secondDue (tax / 2)]
                  .value (some (ConstructionBillX.mk tax discount declareBy dues rectifies))

/-!
## 7. Universal Mathematical Properties (Zero Mathlib, Kernel-Checked)
-/

/-- **U05 (`Art. 470(2)`)**: Every engine capacity `cc` satisfies exact 200 cm³ ceiling bounds. -/
theorem groups200_exact_ceiling (cc : Nat) :
    cc ≤ groups200 cc * 200 ∧ groups200 cc * 200 < cc + 200 := by
  unfold groups200; omega

/-- **U06 (`Art. 470(4)`)**: Combined motorcycle + sidecar exact tax ALWAYS equals `motoTax + sidecarStandaloneTax` (`D14`). -/
theorem art470_4_sidecar_additivity (t : Rat) (ht : 0 ≤ t) :
    ∃ s comb : Rat,
      evalSidecarStandaloneTaxExact (.value t) = .value s ∧
      evalMotorcycleWithSidecarTaxExact (.value t) = .value comb ∧
      comb = t + s ∧ s = t / 2 := by
  have hnt : ¬(t < 0) := Rat.not_lt.mpr ht
  refine ⟨t / 2, t + t / 2, ?_, ?_, rfl, rfl⟩
  · unfold evalSidecarStandaloneTaxExact Core.Verdict.bind; simp [hnt]
  · unfold evalMotorcycleWithSidecarTaxExact Core.Verdict.bind; simp [hnt]

/-- **U07 (`Art. 498(1)(a)-(b), (1^2)`)**: Universal exact formulas for Title X own Group 1 constructions
    (`0.5% * (gross - dep)`) and public-domain contractual constructions (`0.25% * contractVal`). -/
theorem art498_titleX_exact_rates (gross dep contractVal : Rat)
    (hd : 0 ≤ dep) (hgd : dep ≤ gross) (hc : 0 ≤ contractVal) :
    evalConstructionAssetTax ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax,
                              .own (some gross) (some dep)⟩ =
      .value ((gross - dep) * (5 / 1000)) ∧
    evalConstructionAssetTax ⟨2, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax,
                              .publicRight (some contractVal)⟩ =
      .value (contractVal * (25 / 10000)) := by
  have hnd : ¬(dep < 0) := Rat.not_lt.mpr hd
  have hngd : ¬(gross < dep) := Rat.not_lt.mpr hgd
  have hnc : ¬(contractVal < 0) := Rat.not_lt.mpr hc
  constructor
  · unfold evalConstructionAssetTax liableParty496 requireInputFact rateTitleXOwn
    simp [Core.Verdict.bind, hnd, hngd]
  · unfold evalConstructionAssetTax liableParty496 requireInputFact rateTitleXPublic
    simp [Core.Verdict.bind, hnc]

/-!
## 8. Kernel-Checked Regression Proofs for All 18 `TitleIX_X_Equiv` Divergences (`D01`–`D18`)
-/

private def sampleApt : Building457Facts :=
  { fabric := .typeA, allUtilities := true, floorArea := .builtSqm 100,
    zone := .zoneA, rank := .rank0, refYear := 2026, effectiveYear := 2000, relief := .none }

private def fixedCouncilRate (r : Rat) : CouncilRate := ⟨some r, some r⟩
private def noCouncilRate : CouncilRate := ⟨none, none⟩
private def oct31Delivery : Delivery := .onDay (ymd 2025 10 31)
private def nov01 : Delivery := .onDay (ymd 2025 11 1)
private def mar31Delivery : Delivery := .onDay (ymd 2026 3 31)
private def apr01 : Delivery := .onDay (ymd 2026 4 1)

/-- **R01–R04 (`D01`–`D04`)**: Building tax PF fixes:
    - `D01`: Missing 2025 floor rate blocks `.disputed 4571` / `.disputed 4581`; rate below 2025 blocks `.conflict`.
    - `D02`: `effectiveYear = 2027` or `0` blocks `.conflict 457 457`; `before = 0` renovation blocks `.disputed 45762`.
    - `D03`: Appraisal filed `2026-04-01` or drawn in `2020` falls back to `Art. 458(4)` `2%`; acquisition uses roll fallback.
    - `D04`: Zero residential/non-res share in mixed-use PF short-circuits without requiring unused council rate
      (exact `696.02` / `3480.1` -> whole-leu rounded `696` / `3480`). -/
theorem check_D01_to_D04_pf_building_fixes :
    -- D01
    evalBuildingTaxResPF sampleApt ⟨some (10 / 10000), none⟩ =
      .blocked (.missing [FactKey.inputFact "c_prior2025_rate_pct" []]) ∧
    evalBuildingTaxResPF sampleApt ⟨some (8 / 10000), some (9 / 10000)⟩ = .blocked (.conflict 4571 2025) ∧
    evalBuildingTaxNonResPF 2026 (.newBuild 2025 100000) 696020 .unknown ⟨some (50 / 10000), none⟩ .none =
      .blocked (.missing [FactKey.inputFact "c_prior2025_rate_pct" []]) ∧
    -- D02
    evalResidentialBase457 { sampleApt with effectiveYear := 2027 } = .blocked (.conflict 457 457) ∧
    evalResidentialBase457 { sampleApt with effectiveYear := 0 } = .blocked (.conflict 457 457) ∧
    evalArt457EffectiveCompletionYear 2000 2020 true 0 100000 = .blocked (.disputed 45762) ∧
    evalArt457EffectiveCompletionYear 1900 2025 true 200 300 = .value 2025 ∧
    -- D03
    evalBuildingTaxNonResPF 2026 (.appraisal 2025 apr01 200000) 100000 oct31Delivery (fixedCouncilRate (50 / 10000)) .none =
      .value 2000 ∧
    evalBuildingTaxNonResPF 2026 (.appraisal 2020 mar31Delivery 200000) 100000 oct31Delivery noCouncilRate .none =
      .value 2000 ∧
    evalBuildingTaxNonResPF 2026 (.acquisition 2023 none (some 90000)) 100000 .unknown (fixedCouncilRate (50 / 10000)) .none =
      .value 450 ∧
    -- D04 (whole-leu rounded & exact)
    evalBuildingTaxMixedPF 696020 (.declaredNonResBase 0) (fixedCouncilRate (10 / 10000)) noCouncilRate = .value 696 ∧
    evalBuildingTaxMixedPF 696020 (.declaredNonResBase 696020) noCouncilRate (fixedCouncilRate (50 / 10000)) = .value 3480 ∧
    evalBuildingTaxMixedPFExact 696020 (.declaredNonResBase 0) (fixedCouncilRate (10 / 10000)) noCouncilRate =
      .value (69602 / 100) ∧
    evalBuildingTaxMixedPFExact 696020 (.declaredNonResBase 696020) noCouncilRate (fixedCouncilRate (50 / 10000)) =
      .value (34801 / 10) := by
  decide +kernel

/-- **R05–R06 (`D05`–`D06`)**: Building tax PJ fixes:
    - `D05`: Stale + unnotified agricultural PJ building blocks `.disputed 46008` (surfacing verbatim `Art. 460(8)` defect!),
      while stale + notified gets `5%` and stale + unnotified ordinary non-res gets normal `Art. 460(2)` rate.
    - `D06`: Zero home component skips residential rate; 3-way mixed PJ (`home + nonres + agri`) computes exact sum! -/
theorem check_D05_to_D06_pj_building_fixes :
    -- D05
    evalBuildingTaxPJ 2026 ⟨0, 0, 100000⟩ .stale nov01 noCouncilRate (fixedCouncilRate (130 / 10000)) =
      .blocked (.disputed 46008) ∧
    evalBuildingTaxPJ 2026 ⟨0, 0, 100000⟩ .stale oct31Delivery noCouncilRate noCouncilRate = .value 5000 ∧
    evalBuildingTaxPJ 2026 ⟨0, 100000, 0⟩ .stale nov01 noCouncilRate (fixedCouncilRate (130 / 10000)) = .value 1300 ∧
    -- D06
    evalBuildingTaxPJ 2026 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate (fixedCouncilRate (100 / 10000)) = .value 1000 ∧
    evalBuildingTaxPJ 2026 ⟨10000, 5000, 10000⟩ .current .unknown (fixedCouncilRate (10 / 10000)) (fixedCouncilRate (100 / 10000)) =
      .value 100 ∧
    evalRevaluationStatusPJ 2026 (some 2019) 2025 apr01 = .value .stale ∧
    evalRevaluationStatusPJ 2026 (some 2019) 2025 mar31Delivery = .value .current ∧
    evalRevaluationStatusPJ 2027 (some 2020) 2026 (.onDay (ymd 2027 3 31)) = .value .current ∧
    evalRevaluationStatusPJ 2024 (some 2017) 2023 (.onDay (ymd 2024 3 31)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- **R07–R09 (`D07`–`D09`)**: Land tax fixes:
    - `D07`: `Art. 465(2)` + `Art. 491(1)` accepts indexed 2026 rate `380 ∈ [160, 400]` and falls back to `indexedHigh = 400`
      when `indexedIn2025 = false`.
    - `D08`: Unknown PJ agricultural accounting books (`none`) blocks `.disputed 4656`.
    - `D09`: `Art. 465(7^1)` religious non-economic overlay blocks `.disputed 46571` when `none` and zeroes `.orchard` when `some true`. -/
theorem check_D07_to_D09_land_tax_fixes :
    let cell : IndexedCell465_2 := ⟨.zoneD, .rankV, (142, 356), 160, 400, true, some 380⟩
    -- D07
    evalLandTax 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell)) none (some false) .none = .value 380 ∧
    evalLandTax 1 .zoneD .rankV .construction
      (.builtUpAreaConstruction (some { cell with indexedIn2025 := false, chosenRate := none })) none (some false) .none =
      .value 400 ∧
    -- D08
    evalLandTax 1 .zoneA .rank0 .arable (.builtUpAreaOther true none) (some 120) (some false) .none =
      .blocked (.missing [FactKey.inputFact "regime_built_up_area_other_pj_has_agricultural_rev_exp" []]) ∧
    evalLandTax (1 / 2) .zoneB .rankI .orchard (.builtUpAreaOther true (some true)) (some 150) (some false) .none =
      .value 180 ∧
    -- D09
    evalLandTax 1 .zoneB .rankI .orchard .outsideBuiltUpArea (some 150) none .none =
      .blocked (.missing [FactKey.inputFact "religious_non_economic" []]) ∧
    evalLandTax 1 .zoneB .rankI .orchard .outsideBuiltUpArea none (some true) .none = .value 0 := by
  decide +kernel

/-- **R10–R16 (`D10`–`D16`)**: Vehicle tax, `OUG 7/2026` same-year sale, reliefs, trailers & surcharges:
    - `D10`: Exact `cc = 3001` passenger car blocks `.disputed 470206`.
    - `D11`: Exact `cc = 4800` local-registered vehicle blocks `.disputed 47022`.
    - `D12`: `cc = 0` combustion vehicle blocks `.conflict 4702 4709`.
    - `D13`: Low-CO2 hybrid bus (`≤ 50 g/km`) gets 30% local discount (exact `362.6`, whole-leu `363`).
    - `D14`: Standalone sidecar (`25 lei` rounded / `24.75` exact) and combined moto+sidecar (`75 lei` / `74.25` exact).
    - `D15`: `OUG 7/2026` same-year vehicle sale is before coverage ahead of `2026-02-25`, blocks misordered dates and a
      sale in another year than the acquisition, and succeeds on `2026-02-25` and in 2027.
    - `D16`: Disability building/vehicle (`< 2000 cmc`), 2026 greenhouse, indexed trailers, `Art. 461(4)`, `Art. 489` surcharges! -/
theorem check_D10_to_D16_vehicle_and_relief_fixes :
    -- D10, D11, D12
    evalMotorVehicleTax .car (some 3001) (.combustion (some .euro6)) (some false) = .blocked (.disputed 470206) ∧
    evalRegistrationBand470_2_2 (.localRecordedCapacity 4800) = .blocked (.disputed 47022) ∧
    evalMotorVehicleTax .car (some 0) (.combustion (some .euro6)) (some false) = .blocked (.conflict 4702 4709) ∧
    -- D13 (whole-leu rounded & exact)
    evalMotorVehicleTax .busMinibus (some 4000) (.hybrid (some 40) (some (30 / 100))) (some false) = .value 363 ∧
    evalMotorVehicleTaxExact .busMinibus (some 4000) (.hybrid (some 40) (some (30 / 100))) (some false) =
      .value (1813 / 5) ∧
    -- D14 & Opus N2 (single whole-leu rounding from `*Exact` intermediate evaluators, HG pct. 11 lit. n) (ii))
    evalSidecarStandaloneTax (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false)) =
      .value 25 ∧
    evalMotorcycleWithSidecarTax (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false)) =
      .value 74 ∧
    evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion (some .euro6)) (some false) .none =
      .value 74 ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some (1 / 2))
      (evalSidecarStandaloneTaxExact (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false))) =
      .value 12 ∧
    evalSidecarStandaloneTaxExact (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false)) =
      .value (99 / 4) ∧
    evalMotorcycleWithSidecarTaxExact (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false)) =
      .value (297 / 4) ∧
    -- D15
    evalSameYearVehicleSale (ymd 2026 1 15) (ymd 2026 1 20) (ymd 2026 2 10) 132 =
      .blocked (.beforeCoverage (ymd 2026 2 25)) ∧
    evalSameYearVehicleSale (ymd 2026 12 15) (ymd 2026 12 20) (ymd 2027 1 10) 132 = .blocked (.outOfScope 471101) ∧
    evalSameYearVehicleSale (ymd 2027 1 15) (ymd 2027 1 20) (ymd 2027 2 25) 132 = .value (Due.mk (ymd 2027 2 25) 132) ∧
    evalSameYearVehicleSale (ymd 2026 3 10) (ymd 2026 3 5) (ymd 2026 4 1) 132 = .blocked (.conflict 4711 471101) ∧
    evalSameYearVehicleSale (ymd 2026 1 15) (ymd 2026 1 20) (ymd 2026 2 25) 132 = .value (Due.mk (ymd 2026 2 25) 132) ∧
    -- D16
    evalBuildingTaxResPF { sampleApt with relief := .domicileSevereDisability, disabilityTiming := some .fullYearPriorDec31 } (fixedCouncilRate (10 / 10000)) = .value 348 ∧
    evalBuildingTaxResPF { sampleApt with relief := .greenhouseSilo 2026 } noCouncilRate = .value 0 ∧
    evalMotorVehicleTax .car (some 1999) (.combustion (some .euro6)) (some false) .severe 2026 (some .fullYearPriorDec31) = .value 126 ∧
    evalMotorVehicleTax .car (some 2000) (.combustion (some .euro6)) (some false) .severe = .value 251 ∧
    evalMotorVehicleTax .car none .electric (some false) = .value 40 ∧
    evalTrailerTax470_7 3500 2026 (some 78) false = .value 78 ∧
    evalArt461NonDeclarationSurcharge (ymd 2026 12 10) 1000 2 = 1600 ∧
    evalArt461NonDeclarationSurcharge (ymd 2026 12 11) 1000 2 = 1000 ∧
    evalArt489Surcharge 1000 (50 / 100) 2 = .value 4500 := by
  decide +kernel

/-- **R17–R18 (`D17`–`D18`)**: Title X construction tax fixes:
    - `D17`: `dep > gross` blocks `.conflict 4981 49812`; unknown Title IX status blocks `.disputed 49814`.
    - `D18` & `VX-F5`: `2029` owes no construction tax (`OUG nr. 89/2025 art. I pct. 52`, as changed by
      `OUG nr. 54/2026 art. 11`), `2028` does, `2024` is before coverage;
      dual May 25 gate rejects May 26 declaration; new entity on `2026-12-03` owes 0 lei and still declares;
      modified FY July 1 uses `Nov 25 / Dec 31 / Apr 30`! -/
theorem check_D17_to_D18_titleX_fixes :
    let aOwn : ConstructionAssetX :=
      ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .own (some 1000000) (some 200000)⟩
    let aPub : ConstructionAssetX :=
      ⟨2, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .publicRight (some 800000)⟩
    let inv26 : Option InventoryX := some ⟨ymd 2025 12 31, [aOwn, aPub]⟩
    let invJul : Option InventoryX := some ⟨ymd 2026 6 30, [aOwn]⟩
    -- D17
    evalConstructionAssetTax { aOwn with basis := .own (some 100000) (some 150000) } =
      .blocked (.conflict 4981 49812) ∧
    evalConstructionAssetTax { aOwn with localStatus := none } =
      .blocked (.missing [FactKey.inputFact "a_local_status" []]) ∧
    -- VX-F5: Title X is repealed from fiscal year 2029, and the stored text starts with fiscal year 2025
    evalConstructionBill ⟨2029, 0⟩ .romanianCompany .ongoing none none = .value none ∧
    evalConstructionBill ⟨2029, 6⟩ .romanianCompany .ongoing none none = .value none ∧
    evalConstructionBill ⟨2028, 0⟩ .romanianCompany .ongoing (some ⟨ymd 2027 12 31, [aOwn, aPub]⟩) none =
      .value (some ⟨6000, 0, ymd 2028 5 25, [Due.mk (ymd 2028 6 30) 3000, Due.mk (ymd 2028 10 31) 3000], false⟩) ∧
    evalConstructionBill ⟨2027, 0⟩ .romanianCompany .ongoing (some ⟨ymd 2026 12 31, [aOwn, aPub]⟩) none =
      .value (some ⟨6000, 0, ymd 2027 5 25, [Due.mk (ymd 2027 6 30) 3000, Due.mk (ymd 2027 11 1) 3000], false⟩) ∧
    evalConstructionBill ⟨2024, 0⟩ .romanianCompany .ongoing none none =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- D18: Dual May 25 gate (both timely -> 10% bonificatie; declaration May 26 -> no bonificatie!)
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv26 (some ⟨ymd 2026 5 25, ymd 2026 5 25⟩) =
      .value (some ⟨6000, 600, ymd 2026 5 25, [Due.mk (ymd 2026 5 25) 5400], false⟩) ∧
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv26 (some ⟨ymd 2026 5 26, ymd 2026 5 25⟩) =
      .value (some ⟨6000, 0, ymd 2026 5 25, [Due.mk (ymd 2026 6 30) 3000, Due.mk (ymd 2026 11 2) 3000], false⟩) ∧
    -- D18: New entity Dec 3 -> 0 tax; new entity Dec 2 -> 30/365; cessation June 30 -> 181/365; modified FY July 1
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany (.newEntity (ymd 2026 12 3)) none none =
      .value (some ⟨0, 0, ymd 2027 1 25, [], false⟩) ∧
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany (.newEntity (ymd 2026 12 2))
      (some ⟨ymd 2026 12 31, [aOwn, aPub]⟩) none =
      .value (some ⟨6000 * 30 / 365, 0, ymd 2027 1 25, [Due.mk (ymd 2027 1 25) (6000 * 30 / 365)], false⟩) ∧
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany (.ceasing (ymd 2026 6 30)) inv26
      (some ⟨ymd 2026 5 25, ymd 2026 5 25⟩) =
      .value (some ⟨6000 * 181 / 365, 6000 * 181 / 365 * (10 / 100), ymd 2026 6 30, [], true⟩) ∧
    evalConstructionBill ⟨2026, 6⟩ (.foreignEntity true) .ongoing invJul none =
      .value (some ⟨4000, 0, ymd 2026 11 25, [Due.mk (ymd 2026 12 31) 2000, Due.mk (ymd 2027 5 4) 2000], false⟩) := by
  decide +kernel

/-!
## 9. Kernel-Checked Opus Audit Closure Proofs (`B1`–`B3`, `BL-03/04/05/07/10`, `VX-F2/F5/F7`)
-/

/-- **B1 Closure (`HG 1/2016 pct. 11 lit. n)` & `pct. 114`)**:
    Kernel-proves every worked example and reproducer from Opus Audit `B1`:
    - `67 lei × 10% = 6.70 -> bonificatie 6 lei -> payable 61 lei` (NOT `60.30` or `60`!)
    - `67 lei` two instalments -> `34 + 33` (NOT `33.50 + 33.50`!)
    - `50.40 lei -> 50 lei` -> single March 31 payment (`Art. 462(3)`); `50.50 lei -> 51 lei` -> `26 + 25`
    - `1800 cc Euro 6` car: `225.9 -> 226` (`Norme pct. 114`)
    - `80 m² Type A, Zone A Rank I, 0.1%`: `535.40 -> 535`. -/
theorem check_B1_whole_leu_and_bonus_rounding :
    roundHalfUpLei (53540 / 100) = 535 ∧
    roundHalfUpLei (53550 / 100) = 536 ∧
    roundHalfUpLei (2259 / 10) = 226 ∧
    roundHalfUpLei (5040 / 100) = 50 ∧
    bonusLei 67 (1 / 10) = 6 ∧
    bonusLei 71 (5 / 100) = 4 ∧
    bonusLei 75 (5 / 100) = 4 ∧
    bonusLei 100 (1 / 10) = 10 ∧
    evalTitleIXInstalments 2027 71 none none =
      .value [Due.mk (ymd 2027 3 31) 36, Due.mk (ymd 2027 9 30) 35] ∧
    evalTitleIXInstalments 2024 71 none none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTitleIXInstalments 2028 71 none none =
      .value [Due.mk (ymd 2028 3 31) 36, Due.mk (ymd 2028 10 2) 35] ∧
    evalTitleIXInstalments 2026 71 (some (ymd 2026 3 31)) (some (5 / 100)) =
      .value [Due.mk (ymd 2026 3 31) 67] ∧
    evalTitleIXInstalments 2026 67 (some (ymd 2026 3 31)) (some (1 / 10)) =
      .value [Due.mk (ymd 2026 3 31) 61] ∧
    evalTitleIXInstalments 2026 67 none none =
      .value [Due.mk (ymd 2026 3 31) 34, Due.mk (ymd 2026 9 30) 33] ∧
    evalTitleIXInstalments 2026 (5040 / 100) none none =
      .value [Due.mk (ymd 2026 3 31) 50] ∧
    evalTitleIXInstalments 2026 (5050 / 100) none none =
      .value [Due.mk (ymd 2026 3 31) 26, Due.mk (ymd 2026 9 30) 25] ∧
    evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false) = .value 226 ∧
    evalBuildingTaxResPF ⟨.typeA, true, .ordinary, .builtSqm 80, .zoneA, .rankI, 2026, 2000, .none, none, {}⟩
      (fixedCouncilRate (1 / 1000)) = .value 535 := by
  decide +kernel

/-- **B2 Closure (fiscal years by the dates of the law)**:
    - A year before 2026 is before coverage in every table evaluator (buildings PF/PJ, mixed-use, land,
      vehicles, registration band, owner annual tax).
    - 2026 keeps the amounts of the Code and has no supplementary rate, whatever rate is given.
    - 2027 under `Arts. 457, 465, 470(2), (3^1)` is a pending act until the supplementary rate of the council
      is given: zero keeps the 2026 amount, the inflation rate `7.3%` adds it, any other rate conflicts.
    - From 2028 the amounts are indexed by an inflation rate that is not published.
    - The rate floor names 2025 for 2026 and 2026 from 2027, and binds a company from 2027.
    - Greenhouses and silos are exempt in 2026 and 2027 and pay half from 2028.
    - A company's residential building has no stored rate from 2028. -/
theorem tax_years_follow_the_stored_law :
    let inflation : Rate := ⟨73, 1000, by decide⟩
    let none0 : Rate := ⟨0, 1, by decide⟩
    let car := fun (year : Nat) (given : Option Rate) =>
      evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false) .none year none given
    let home := fun (year : Nat) (given : Option Rate) =>
      evalBuildingTaxResPF { sampleApt with refYear := year } (fixedCouncilRate (1 / 1000)) given
    -- before coverage
    car 2025 none = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    home 2025 none = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalMotorVehicleTax .car none .electric (some false) .none 2025 = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalBuildingTaxNonResPF 2025 (.newBuild 2024 100000) 100000 .unknown (fixedCouncilRate (50 / 10000)) .none =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalBuildingTaxMixedPF 100000 (.declaredNonResBase 0) (fixedCouncilRate (10 / 10000)) noCouncilRate .none 2025 =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalBuildingTaxPJ 2024 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate (fixedCouncilRate (100 / 10000)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalLandTax 1 .zoneB .rankI .orchard .outsideBuiltUpArea (some 150) (some false) .none 2025 =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalRegistrationBand470_2_2 .registeredTractor 2025 = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalOwnerAnnualTax 2024 (some ⟨ymd 2020 1 1, none⟩) (some 1) (car 2026 none) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 2026: the amounts of the Code, and a given rate never replaces the stored one
    car 2026 none = .value 226 ∧
    car 2026 (some inflation) = .value 226 ∧
    home 2026 none = .value 696 ∧
    -- 2027: pending until the supplementary rate of the council is given
    car 2027 none = .blocked (.pendingAct "councilSupplementaryRate" (ymd 2027 1 1)) ∧
    car 2027 (some none0) = .value 226 ∧
    car 2027 (some inflation) = .value 242 ∧
    car 2027 (some ⟨5, 100, by decide⟩) = .blocked (.conflict 522026 2) ∧
    evalMotorVehicleTax .car none .electric (some false) .none 2027 none (some inflation) = .value 43 ∧
    evalMotorVehicleTax .car none .electric (some true) .none 2027 = .blocked (.disputed 45611) ∧
    home 2027 none = .blocked (.pendingAct "councilSupplementaryRate" (ymd 2027 1 1)) ∧
    home 2027 (some none0) = .value 696 ∧
    home 2027 (some inflation) = .value 747 ∧
    evalLandTax 1 .zoneB .rankI .orchard .outsideBuiltUpArea (some 150) (some false) .none 2027 none (some inflation) =
      .value 386 ∧
    -- from 2028: indexed amounts, inflation rate not published
    car 2028 (some inflation) = .blocked (.pendingAct "localTaxInflationRate" (ymd 2028 1 1)) ∧
    home 2030 (some none0) = .blocked (.pendingAct "localTaxInflationRate" (ymd 2028 1 1)) ∧
    -- the rate floor: 2025 for 2026, 2026 from 2027, and a company from 2027
    evalBuildingTaxNonResPF 2027 (.newBuild 2026 100000) 100000 .unknown ⟨some (40 / 10000), some (50 / 10000)⟩ .none =
      .blocked (.conflict 4581 2026) ∧
    evalBuildingTaxNonResPF 2027 (.newBuild 2026 100000) 100000 .unknown (fixedCouncilRate (50 / 10000)) .none = .value 500 ∧
    evalBuildingTaxPJ 2026 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate ⟨some (100 / 10000), none⟩ = .value 1000 ∧
    evalBuildingTaxPJ 2027 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate ⟨some (100 / 10000), none⟩ =
      .blocked (.disputed 46010) ∧
    evalBuildingTaxPJ 2027 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate ⟨some (100 / 10000), some (120 / 10000)⟩ =
      .blocked (.conflict 46010 2026) ∧
    evalBuildingTaxPJ 2027 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate (fixedCouncilRate (100 / 10000)) = .value 1000 ∧
    -- greenhouses and silos: exempt in 2026 and 2027, half from 2028
    evalBuildingTaxPJ 2027 ⟨0, 0, 100000⟩ .current .unknown noCouncilRate noCouncilRate (.greenhouseSilo 2027) = .value 0 ∧
    evalBuildingTaxPJ 2028 ⟨0, 0, 100000⟩ .current .unknown noCouncilRate noCouncilRate (.greenhouseSilo 2028) = .value 200 ∧
    evalBuildingTaxPJ 2027 ⟨0, 0, 100000⟩ .current .unknown noCouncilRate noCouncilRate = .value 400 ∧
    evalBuildingReliefMult456 2025 (.greenhouseSilo 2025) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    -- a company's residential building from 2028
    evalBuildingTaxPJ 2028 ⟨100000, 0, 0⟩ .current .unknown (fixedCouncilRate (10 / 10000)) noCouncilRate =
      .blocked (.unresolvedRef 4601) := by
  decide +kernel

/-- The cases of the second reading: 2025 under the stored wording of `Arts. 460, 461(1)`, a greenhouse relief of
    another year, the two decimals before the supplementary rate, and an exemption of `Art. 456(1)` that owes
    nothing although the amounts or the rate of the year are not stored. -/
theorem second_reading_cases :
    let inflation : Rate := ⟨73, 1000, by decide⟩
    let docs : ExemptionDocuments := ⟨some (ymd 2027 12 31), some (ymd 2028 3 31), none⟩
    evalBuildingTaxPJ 2025 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate (fixedCouncilRate (100 / 10000)) = .value 1000 ∧
    evalOwnerAnnualTax 2025 (some ⟨ymd 2020 1 1, none⟩) (some 1) (.value 226) = .value 226 ∧
    evalOwnerAnnualTax 2025 (some ⟨ymd 2025 6 1, none⟩) (some 1) (.value 226) = .value 0 ∧
    evalBuildingTaxPJ 2028 ⟨0, 0, 100000⟩ .current .unknown noCouncilRate noCouncilRate (.greenhouseSilo 2027) =
      .blocked (.conflict 456 456) ∧
    -- 1.398 lei becomes 1.39, times 1.073 is 1.49
    evalBuildingTaxResPFFromBase 1398 .none ⟨some (10 / 10000), some (10 / 10000)⟩ 2027 none (some inflation) =
      .value 1 ∧
    evalBuildingTaxPJ 2028 ⟨100000, 0, 0⟩ .current .unknown noCouncilRate noCouncilRate .exemptArt456_1 docs = .value 0 ∧
    evalBuildingTaxPJ 2028 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate .none docs = .value 0 ∧
    evalBuildingTaxResPF
      { sampleApt with refYear := 2028, relief := .exemptArt456_1, exemptionDocuments := docs } noCouncilRate =
      .value 0 := by
  decide +kernel

/-- From 2027 an exemption of `Arts. 456(1), 464(1), 469(1)` asks for the days of its documents in every
    calculator of this module, and 2026 needs none. -/
theorem exemptions_ask_for_their_documents :
    let docs : ExemptionDocuments := ⟨some (ymd 2026 12 31), some (ymd 2027 3 31), none⟩
    evalBuildingTaxPJ 2027 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate =
      .blocked (.disputed 45611) ∧
    evalBuildingTaxPJ 2027 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate .none docs = .value 0 ∧
    evalBuildingTaxPJ 2027 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate .none
      ⟨some (ymd 2027 1 5), some (ymd 2027 3 31), some .fileForTheYear⟩ = .blocked (.disputed 4606) ∧
    evalBuildingTaxPJ 2026 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate = .value 0 ∧
    evalBuildingTaxResPF { sampleApt with refYear := 2027, relief := .exemptArt456_1 } noCouncilRate =
      .blocked (.missing [FactKey.inputFact "b_exemption_documents_filing" [], FactKey.inputFact "b_exemption_documents_issued_date" [],
        FactKey.inputFact "b_exemption_documents_lodged_date" []]) ∧
    evalBuildingTaxNonResPF 2027 .unknown 0 .unknown noCouncilRate .exemptArt456_1 =
      .blocked (.missing [FactKey.inputFact "documents_filing" [], FactKey.inputFact "documents_issued_date" [],
        FactKey.inputFact "documents_lodged_date" []]) ∧
    evalBuildingTaxMixedPF 100000 .fiscalDomicileNoEconomicActivity noCouncilRate noCouncilRate .exemptArt456_1 2027 =
      .blocked (.disputed 45611) ∧
    evalLandTax 1 .zoneA .rank0 .arable .outsideBuiltUpArea none (some false) .exemptArt464_1 2027 =
      .blocked (.missing [FactKey.inputFact "documents_filing" [], FactKey.inputFact "documents_issued_date" [],
        FactKey.inputFact "documents_lodged_date" []]) ∧
    evalLandTax 1 .zoneA .rank0 .arable .outsideBuiltUpArea none (some false) .exemptArt464_1 2027 none none docs =
      .value 0 ∧
    evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2027 = .blocked (.disputed 45611) ∧
    evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2027 none none docs = .value 0 ∧
    evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2026 = .value 0 ∧
    evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion none) (some true) .none 2027 =
      .blocked (.missing [FactKey.inputFact "documents_filing" [], FactKey.inputFact "documents_issued_date" [],
        FactKey.inputFact "documents_lodged_date" []]) ∧
    evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion none) (some true) .none 2027 none none docs = .value 0 ∧
    evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion none) (some true) .none 2026 = .value 0 := by
  decide +kernel

/-- `Arts. 456(1^1), 464(1^1), 469(1^1)`: from 2027 every calculator of this module charges the ordinary tax when the
    documents of a claimed exemption came late or no valid documents were filed, exactly as without the claim. -/
theorem lost_exemptions_owe_the_ordinary_tax :
    let homeRate : CouncilRate := ⟨some (10 / 10000), some (10 / 10000)⟩
    let businessRate : CouncilRate := ⟨some (100 / 10000), some (100 / 10000)⟩
    let noSupplement : Option Rate := some ⟨0, 1, by decide⟩
    [(⟨some (ymd 2027 1 5), some (ymd 2027 3 31), some .fileForTheYear⟩ : ExemptionDocuments),
     ⟨some (ymd 2026 12 31), some (ymd 2027 4 1), some .fileForTheYear⟩,
     { filing := some .noValidDocumentsFiled }].all (fun documents =>
      evalBuildingTaxPJ 2027 ⟨0, 100000, 0⟩ .current .unknown homeRate businessRate .exemptArt456_1 documents ==
        .value 1000 &&
      evalBuildingTaxNonResPF 2027 (.newBuild 2026 100000) 0 .unknown businessRate .exemptArt456_1 documents ==
        .value 1000 &&
      evalBuildingTaxResPFFromBase 100000 .exemptArt456_1 homeRate 2027 none noSupplement documents == .value 100 &&
      evalBuildingTaxResPF { sampleApt with refYear := 2027, relief := .exemptArt456_1, exemptionDocuments := documents }
          homeRate noSupplement ==
        evalBuildingTaxResPF { sampleApt with refYear := 2027, relief := .none } homeRate noSupplement &&
      evalLandTax 1 .zoneB .rankI .orchard .outsideBuiltUpArea (some 150) (some false) .exemptArt464_1 2027 none
          noSupplement documents ==
        evalLandTax 1 .zoneB .rankI .orchard .outsideBuiltUpArea (some 150) (some false) .none 2027 none noSupplement &&
      evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2027 none noSupplement documents ==
        evalMotorVehicleTax .car (some 1500) (.combustion none) (some false) .none 2027 none noSupplement &&
      evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion none) (some true) .none 2027 none noSupplement
          documents ==
        evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion none) (some false) .none 2027 none noSupplement) =
      true ∧
    evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion (some .euro6)) (some true) .none 2027 none noSupplement
      { filing := some .noValidDocumentsFiled } = .value 74 := by
  decide +kernel

/-- **B3 Closure (`Art. 470(7)` trailer tax 2026 indexation per `Art. 491(1)` + non-combination guard)**:
    - Missing indexed 2026 amount blocks `.missing [.historicalText 491 1]` (NEVER returns unindexed 2016 base `9`!).
    - Trailer part of an `Art. 470(6)` combination blocks `.outOfScope 4706`.
    - A year before 2026 is before coverage.
    - Indexed amount below 2016 base blocks `.conflict 4707 4911`.
    - Valid indexed 2026 amount returns whole-leu `roundHalfUpLei amt`. -/
theorem check_B3_trailer_indexation_and_combination_guard :
    evalTrailerTax470_7 750 2026 none false = .blocked (.missing [FactKey.inputFact "indexed2026_amount_lei" []]) ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some 1) (evalTrailerTax470_7 750 2026 none false) =
      .blocked (.missing [FactKey.inputFact "indexed2026_amount_lei" []]) ∧
    evalTrailerTax470_7 750 2026 (some 14) false = .value 14 ∧
    evalTrailerTax470_7 3500 2026 (some (796 / 10)) false = .value 80 ∧
    evalTrailerTax470_7 3500 2026 (some 40) false = .blocked (.conflict 4707 4911) ∧
    evalTrailerTax470_7 3500 2026 (some 80) true = .blocked (.outOfScope 4706) ∧
    evalTrailerTax470_7 750 2025 (some 14) false = .value 14 ∧
    evalTrailerTax470_7 750 2024 (some 14) true = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTrailerTax470_7 750 2027 (some 15) false = .value 15 := by
  decide +kernel

/-- **Opus BUGs Closure (`BL-03`, `BL-04`, `BL-05`, `BL-07`, `BL-10`, `VX-F2`, `VX-F5`, `VX-F7`)**:
    - `BL-03`: `Art. 456(3)` 2026 greenhouse/silo 100% exemption works on PJ and PF non-residential paths
      (while non-res rooms used for other economic activities on PJ remain taxable!).
    - `BL-04` & `BL-10`: `Art. 456(2^4)` Apuseni/Danube Delta 50% domicile relief added, and residential reliefs
      apply on the residential share of mixed-use PF buildings (`Art. 459(2)`).
    - `BL-05` & `BL-07`: `Art. 464(2^4)–(2^6)` land reliefs (`50%`/`50%`/`25%`) apply on `evalLandTax`, and
      indexed `Art. 465(2)` rates below the statutory 2016 floor block `.conflict 4652 4911`.
    - `VX-F2`: Vehicles not registered in Romania on Dec 31 or deregistered before tax year owe `0` (`Art. 471(1),(4)`).
    - `VX-F5`: Title X `startYear ≥ 2029` owes no construction tax (`OUG nr. 89/2025 art. I pct. 52`, as changed by
      `OUG nr. 54/2026 art. 11`).
    - `VX-F7`: Electric vehicles with disability relief block `.disputed 46921` instead of silent `< 2000 cmc` cut. -/
theorem bugs_closure :
    let cell500 : IndexedCell465_2 := ⟨.zoneD, .rankV, (142, 356), 200, 500, true, some 500⟩
    let cellBad : IndexedCell465_2 := ⟨.zoneA, .rankI, (6878, 17194), 50, 100, true, some 100⟩
    -- BL-03: Art. 456(3) greenhouse/silo 100% exempt in 2026 on PJ & PF non-residential
    evalBuildingTaxPJ 2026 ⟨0, 0, 100000⟩ .current .unknown noCouncilRate noCouncilRate (.greenhouseSilo 2026) =
      .value 0 ∧
    evalBuildingTaxPJ 2026 ⟨0, 50000, 100000⟩ .current .unknown noCouncilRate (fixedCouncilRate (100 / 10000)) (.greenhouseSilo 2026) =
      .value 500 ∧
    evalBuildingTaxNonResPF 2026 (.newBuild 2025 100000) 100000 .unknown noCouncilRate (.greenhouseSilo 2026) =
      .value 0 ∧
    -- BL-04 & BL-10: Apuseni/Danube Delta 50% domicile relief & mixed-use PF residential relief
    evalBuildingTaxResPF ⟨.typeA, true, .ordinary, .builtSqm 80, .zoneA, .rankI, 2026, 2000, .apuseniOrDanubeDeltaDomicile, none, {}⟩
      (fixedCouncilRate (1 / 1000)) = .value 268 ∧
    evalBuildingTaxMixedPF 100000 (.declaredNonResBase 0) (fixedCouncilRate (10 / 10000)) noCouncilRate .domicileSevereDisability 2026 (some .fullYearPriorDec31) =
      .value 50 ∧
    evalBuildingTaxMixedPF 200000 (.declaredNonResBase 100000) (fixedCouncilRate (10 / 10000)) (fixedCouncilRate (20 / 10000))
      .domicileSevereDisability 2026 (some .fullYearPriorDec31) = .value 250 ∧
    evalBuildingTaxMixedPF 100000 .fiscalDomicileNoEconomicActivity (fixedCouncilRate (10 / 10000)) noCouncilRate
      .apuseniOrDanubeDeltaDomicile = .value 50 ∧
    -- BL-05 & BL-07: Land reliefs Art. 464(2^4)-(2^6) & indexed cell floor validation
    evalLandTax 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell500)) none (some false)
      .domicileSevereDisability 2026 (some .fullYearPriorDec31) = .value 250 ∧
    evalLandTax 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell500)) none (some false)
      .apuseniOrDanubeDeltaDomicile = .value 250 ∧
    evalLandTax 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell500)) none (some false)
      .domicileAccentuatedDisability 2026 (some .fullYearPriorDec31) = .value 375 ∧
    evalLandTax (5 / 100) .zoneA .rankI .construction (.builtUpAreaConstruction (some cellBad)) none (some false) .none =
      .blocked (.conflict 4652 4911) ∧
    -- VX-F2: Vehicle registration on Dec 31 & deregistration before tax year (Art. 471(1),(4))
    evalOwnerAnnualTax 2026 (some ⟨ymd 2025 11 15, none⟩) (some 1)
      (evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false)) false false = .value 0 ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some 1)
      (evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false)) true true = .value 0 ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some 1)
      (evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false)) true false = .value 226 ∧
    -- VX-F5: Title X startYear >= 2029 owes no construction tax
    evalConstructionBill ⟨2029, 0⟩ .romanianCompany .ongoing none none = .value none ∧
    -- VX-F7: Electric vehicles with disability relief block .disputed 46921 (no silent < 2000 cmc cut!)
    evalMotorVehicleTax .car none .electric (some false) .severe = .blocked (.disputed 46921) ∧
    evalMotorVehicleTax .car none .electric (some false) .accentuated = .blocked (.disputed 46921) ∧
    evalMotorVehicleTax .car none .electric (some false) .none = .value 40 := by
  decide +kernel

/-- **B6 & I3 Closure (`OUG 9/2026 Art. VII pts. 2, 4, 5 & Art. XIII`, `OUG 17/2026 Art. XVII`)**:
    Mid-year disability supporting-document proration wired directly into building, land, and vehicle evaluators:
    - Severe disability first filed June (`6..12` -> July..Dec = `6/12` at `50%` = `25%` off -> **`3/4` taxable**):
      home `1.2M * 0.1% = 1,200 -> 900` (NOT `600`!), 1,600 cc Euro 6 car `132 -> 99` (NOT `66`!),
      land `1,200 -> 900` (NOT `600`!).
    - Severe disability first filed April (`4..12` -> May..Dec = `8/12` at `50%` = `1/3` off -> **`2/3` taxable**):
      1,800 cc Euro 6 car `225.90 * 2/3 = 150.60` (`753 / 5`, whole-leu `151`, NOT `112.95`!).
    - Full-year pre-existing severe disability (`.fullYearPriorDec31`) retains `50%` (`600` / `66` / `112.95` / `600`).
    - Omitting `disabilityTiming` when disability ≠ `.none` blocks cleanly across building, land, and `< 2000 cc` vehicles! -/
theorem check_B6_I3_midyear_disability_timing_proration :
    let cell1200 : IndexedCell465_2 := ⟨.zoneD, .rankV, (142, 356), 200, 1200, true, some 1200⟩
    -- June filing (6..12 -> 6/12 at 50% -> 3/4 taxable): home 900, 1600cc Euro 6 car 99, land 900
    evalBuildingTaxResPFFromBaseExact 1200000 .domicileSevereDisability (fixedCouncilRate (1 / 1000)) 2026
      (some (.filedInYear 6 12)) = .value 900 ∧
    evalMotorVehicleTaxExact .car (some 1600) (.combustion (some .euro6)) (some false) .severe 2026
      (some (.filedInYear 6 12)) = .value 99 ∧
    evalLandTaxExact 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell1200)) none (some false)
      .domicileSevereDisability 2026 (some (.filedInYear 6 12)) = .value 900 ∧
    -- April filing (4..12 -> 8/12 at 50% -> 2/3 taxable): 1800cc Euro 6 car 225.90 * 2/3 = 150.60 (753/5)
    evalMotorVehicleTaxExact .car (some 1800) (.combustion (some .euro6)) (some false) .severe 2026
      (some (.filedInYear 4 12)) = .value (753 / 5) ∧
    evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false) .severe 2026
      (some (.filedInYear 4 12)) = .value 151 ∧
    -- Full-year pre-existing severe disability retains 50% (600 / 66 / 112.95 / 600)
    evalBuildingTaxResPFFromBaseExact 1200000 .domicileSevereDisability (fixedCouncilRate (1 / 1000)) 2026
      (some .fullYearPriorDec31) = .value 600 ∧
    evalMotorVehicleTaxExact .car (some 1600) (.combustion (some .euro6)) (some false) .severe 2026
      (some .fullYearPriorDec31) = .value 66 ∧
    evalMotorVehicleTaxExact .car (some 1800) (.combustion (some .euro6)) (some false) .severe 2026
      (some .fullYearPriorDec31) = .value (2259 / 20) ∧
    evalLandTaxExact 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell1200)) none (some false)
      .domicileSevereDisability 2026 (some .fullYearPriorDec31) = .value 600 ∧
    -- Omitting timing when disability != .none blocks cleanly on building, land, and < 2000 cc vehicles
    evalBuildingTaxResPFFromBaseExact 1200000 .domicileSevereDisability (fixedCouncilRate (1 / 1000)) =
      .blocked (.missing [.transitionalAct 45628]) ∧
    evalLandTaxExact 1 .zoneD .rankV .construction (.builtUpAreaConstruction (some cell1200)) none (some false)
      .domicileSevereDisability = .blocked (.missing [FactKey.inputFact "disability_timing" []]) ∧
    evalMotorVehicleTaxExact .car (some 1600) (.combustion (some .euro6)) (some false) .severe =
      .blocked (.missing [.transitionalAct 45628]) ∧
    evalMotorVehicleTaxExact .car (some 1800) (.combustion (some .euro6)) (some false) .severe =
      .blocked (.missing [.transitionalAct 45628]) ∧
    -- Invalid months block cleanly as conflict
    evalDisabilityTaxableMultiplier (1 / 2) (some (.filedInYear 0 12)) = .blocked (.conflict 45628 45628) ∧
    evalDisabilityTaxableMultiplier (1 / 2) (some (.filedInYear 6 13)) = .blocked (.conflict 45628 45628) := by
  decide +kernel

/-!
## 9. Combined Certified Calculations (Local Property, Company Building, Mixed Building, Vehicle, Instalments, Title X)
-/

private def sumDuesLei (dues : List Due) : Rat :=
  dues.foldl (fun acc d => acc + d.lei) 0

/-- Single-record input for corporate building revaluation status (`Art. 460(6), (8)`). -/
structure CompanyRevaluationFacts where
  taxYear : Nat
  priorEffectiveYear : Option Nat
  valuationReferenceYear : Option Nat
  valuationFiledDay : Option Day
deriving DecidableEq, Repr

/-- Certified corporate building revaluation status and currency flag (`Art. 460(6)`). -/
structure CompanyRevaluationResult where
  status : UpdateStatusPJ
  valuationCurrent : Bool
deriving DecidableEq, Repr

/-- Evaluates corporate building revaluation status while enforcing filing-year consistency
    and requiring both reference year and filing date whenever an appraisal is stated (`Art. 460(6)`). -/
def evalCompanyRevaluation (facts : CompanyRevaluationFacts) : Verdict CompanyRevaluationResult :=
  if (facts.taxYear : Int) < instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd instalmentsFirstCoveredYear 1 1))
  else
    match facts.valuationReferenceYear, facts.valuationFiledDay with
    | some _, none =>
        .blocked (.missing [FactKey.inputFact "facts_valuation_filed_date" []])
    | none, some _ =>
        .blocked (.missing [FactKey.inputFact "facts_valuation_reference_year" []])
    | some refYear, some filedDay =>
        if yearOfDay filedDay != (facts.taxYear : Int) then
          .blocked (.conflict 46061 46061)
        else
          (evalRevaluationStatusPJ facts.taxYear facts.priorEffectiveYear refYear (.onDay filedDay)).map fun s =>
            { status := s, valuationCurrent := s == .current }
    | none, none =>
        match facts.priorEffectiveYear with
        | none => .blocked (.missing [FactKey.inputFact "facts_prior_effective_year" []])
        | some priorYear =>
            (evalRevaluationStatusPJ facts.taxYear (some priorYear) priorYear .never).map fun s =>
              { status := s, valuationCurrent := s == .current }

/-- Corporate building use split category (`Art. 460(1)-(5)`, `Art. 456(3)`). -/
inductive CompanyBuildingUseKind where
  | residential
  | nonResidential
  | agricultural
  | greenhouseSilo
  | mixed
  | mixedGreenhouseSilo
deriving DecidableEq, Repr

/-- Single-record input for corporate building tax combining revaluation status and `Art. 460` tax calculation. -/
structure CompanyBuildingTaxFacts where
  taxYear : Nat
  buildingUse : CompanyBuildingUseKind
  totalBaseLei : Rat
  residentialShareLei : Option Rat
  agriculturalShareLei : Option Rat
  explicitStatus : Option UpdateStatusPJ
  priorEffectiveYear : Option Nat
  valuationReferenceYear : Option Nat
  valuationFiledDay : Option Day
  valuationNoticeReceived : Option Bool
  valuationNoticeDay : Option Day
  homeRate : CouncilRate
  businessRate : CouncilRate
  exemptionDocuments : ExemptionDocuments
deriving DecidableEq, Repr

/-- Certified corporate building tax result (`Art. 460(1)-(8)`). -/
structure CompanyBuildingTaxResult where
  revaluationStatus : UpdateStatusPJ
  taxExactLei : Rat
  taxLei : Rat
deriving DecidableEq, Repr

/-- Evaluates corporate building tax (`Arts. 456, 460`) combining revaluation currency,
    mixed-share validation, valuation notice validation, and exact plus whole-leu tax. -/
def evalCompanyBuildingTax (facts : CompanyBuildingTaxFacts) : Verdict CompanyBuildingTaxResult :=
  let hasRevalFields : Bool :=
    facts.priorEffectiveYear.isSome || facts.valuationReferenceYear.isSome || facts.valuationFiledDay.isSome
  if facts.explicitStatus.isSome && hasRevalFields then
    .blocked (.conflict 46062 46062)
  else if facts.valuationNoticeReceived == some false && facts.valuationNoticeDay.isSome then
    .blocked (.conflict 4608 4608)
  else if match facts.valuationNoticeDay with
          | some d => decide ((facts.taxYear : Int) < yearOfDay d)
          | none => false then
    .blocked (.conflict 4608 4608)
  else
    let baseV : Verdict CorporateBasePJ :=
      match facts.buildingUse with
      | .residential =>
          if facts.residentialShareLei.isSome || facts.agriculturalShareLei.isSome then
            .blocked (.conflict 46005 46005)
          else .value ⟨facts.totalBaseLei, 0, 0⟩
      | .nonResidential =>
          if facts.residentialShareLei.isSome || facts.agriculturalShareLei.isSome then
            .blocked (.conflict 46005 46005)
          else .value ⟨0, facts.totalBaseLei, 0⟩
      | .agricultural | .greenhouseSilo =>
          if facts.residentialShareLei.isSome || facts.agriculturalShareLei.isSome then
            .blocked (.conflict 46005 46005)
          else .value ⟨0, 0, facts.totalBaseLei⟩
      | .mixed | .mixedGreenhouseSilo =>
          match facts.residentialShareLei, facts.agriculturalShareLei with
          | some res, some agri =>
              let nonres := facts.totalBaseLei - res - agri
              let posCount : Nat :=
                (if 0 < res then 1 else 0) + (if 0 < nonres then 1 else 0) + (if 0 < agri then 1 else 0)
              if res < 0 || nonres < 0 || agri < 0 || posCount < 2 then
                .blocked (.conflict 46005 46005)
              else if facts.buildingUse == CompanyBuildingUseKind.mixedGreenhouseSilo && agri ≤ 0 then
                .blocked (.conflict 46003 46003)
              else .value ⟨res, nonres, agri⟩
          | _, _ => .blocked (.conflict 46005 46005)
    Core.Verdict.bind baseV fun base =>
      let statusV : Verdict UpdateStatusPJ :=
        if hasRevalFields then
          (evalCompanyRevaluation
            { taxYear := facts.taxYear
              priorEffectiveYear := facts.priorEffectiveYear
              valuationReferenceYear := facts.valuationReferenceYear
              valuationFiledDay := facts.valuationFiledDay }).map (fun r : CompanyRevaluationResult => r.status)
        else
          .value (facts.explicitStatus.getD .unknown)
      Core.Verdict.bind statusV fun status =>
        let effectiveNoticeDay : Option Day :=
          match facts.valuationNoticeDay with
          | some d =>
              if yearOfDay d < (facts.taxYear : Int) - 1 && facts.valuationNoticeReceived != some true then
                none
              else some d
          | none => none
        let notice : Delivery :=
          match effectiveNoticeDay with
          | some d => .onDay d
          | none => if facts.valuationNoticeReceived == some false then .never else .unknown
        let relief : BuildingRelief456 :=
          match facts.buildingUse with
          | .greenhouseSilo | .mixedGreenhouseSilo => .greenhouseSilo (facts.taxYear : Int)
          | _ => .none
        let mapCompanyMissing {α : Type} : Verdict α → Verdict α
          | .blocked (.disputed 4606) => .blocked (.missing [FactKey.inputFact "facts_explicit_status" []])
          | .blocked (.disputed 4608) =>
              if facts.valuationNoticeReceived == some true then
                .blocked (.missing [FactKey.inputFact "facts_valuation_notice_date" []])
              else
                .blocked (.missing [FactKey.inputFact "facts_valuation_notice_received" []])
          | .blocked (.disputed 45611) =>
              .blocked (.missing (facts.exemptionDocuments.missingFacts
                (FactKey.inputFact "facts_exemption_documents_filing" [])
                (FactKey.inputFact "facts_exemption_documents_issued_date" [])
                (FactKey.inputFact "facts_exemption_documents_lodged_date" [])))
          | .blocked (.disputed 4601) =>
              let needsFloor : Bool := companyRateFloorFirstDay ≤ ymd facts.taxYear 1 1
              let m : List FactKey :=
                if facts.homeRate.currentRate.isNone then [FactKey.inputFact "facts_home_rate_current_rate_pct" []]
                else if needsFloor && facts.homeRate.prior2025Rate.isNone then [FactKey.inputFact "facts_home_rate_prior2025_rate_pct" []]
                else []
              .blocked (.missing (if m.isEmpty then [FactKey.inputFact "facts_home_rate_current_rate_pct" []] else m))
          | .blocked (.disputed 4602) =>
              let needsFloor : Bool := companyRateFloorFirstDay ≤ ymd facts.taxYear 1 1
              let m : List FactKey :=
                if facts.businessRate.currentRate.isNone then [FactKey.inputFact "facts_business_rate_current_rate_pct" []]
                else if needsFloor && facts.businessRate.prior2025Rate.isNone then [FactKey.inputFact "facts_business_rate_prior2025_rate_pct" []]
                else []
              .blocked (.missing (if m.isEmpty then [FactKey.inputFact "facts_business_rate_current_rate_pct" []] else m))
          | .blocked (.disputed 46010) =>
              let needsFloor : Bool := companyRateFloorFirstDay ≤ ymd facts.taxYear 1 1
              let m : List FactKey :=
                (if 0 < base.home then
                  if facts.homeRate.currentRate.isNone then [FactKey.inputFact "facts_home_rate_current_rate_pct" []]
                  else if needsFloor && facts.homeRate.prior2025Rate.isNone then [FactKey.inputFact "facts_home_rate_prior2025_rate_pct" []]
                  else []
                else []) ++
                (if 0 < base.nonres then
                  if facts.businessRate.currentRate.isNone then [FactKey.inputFact "facts_business_rate_current_rate_pct" []]
                  else if needsFloor && facts.businessRate.prior2025Rate.isNone then [FactKey.inputFact "facts_business_rate_prior2025_rate_pct" []]
                  else []
                else [])
              .blocked (.missing (if m.isEmpty then [FactKey.inputFact "facts_business_rate_current_rate_pct" []] else m))
          | v => v
        mapCompanyMissing <|
          Core.Verdict.bind
            (evalBuildingTaxPJExact facts.taxYear base status notice facts.homeRate facts.businessRate
              relief facts.exemptionDocuments) fun exact =>
            .value
              { revaluationStatus := status
                taxExactLei := exact
                taxLei := (roundHalfUpLei exact : Rat) }

/-- Individual mixed-use building occupancy declaration status (`Art. 459(1)-(3)`). -/
inductive MixedUseStatus where
  | declaredArea
  | undeclaredArea
  | noEconomicActivity
deriving DecidableEq, Repr

/-- Single-record input for individual mixed-use building tax (`Arts. 457-459`). -/
structure MixedBuildingTaxFacts where
  taxYear : Nat
  mixedUseStatus : MixedUseStatus
  totalBaseLei : Rat
  ordinaryMixedOwner : Bool
  totalBuildingSqm : Option Rat
  businessSqm : Option Rat
  homeRate : CouncilRate
  businessRate : CouncilRate
  councilSupplement : Option Rate
deriving DecidableEq

/-- Certified individual mixed-use building tax result (`Art. 459`). -/
structure MixedBuildingTaxResult where
  taxExactLei : Rat
  taxLei : Rat
deriving DecidableEq, Repr

/-- Evaluates individual mixed-use building tax (`Art. 459`) computing the proportional business base
    in Lean and enforcing ordinary ownership and positive strict-part area guards. -/
def evalMixedBuildingTax (facts : MixedBuildingTaxFacts) : Verdict MixedBuildingTaxResult :=
  if !facts.ordinaryMixedOwner then
    .blocked (.outOfScope 45901)
  else
    let useV : Verdict MixedUsePF :=
      match facts.mixedUseStatus with
      | .undeclaredArea => .value .nonresAreaUndeclared
      | .noEconomicActivity => .value .fiscalDomicileNoEconomicActivity
      | .declaredArea =>
          match facts.totalBuildingSqm, facts.businessSqm with
          | some totalSqm, some bizSqm =>
              if bizSqm ≤ 0 || totalSqm ≤ bizSqm then
                .blocked (.conflict 459 457)
              else
                .value (.declaredNonResBase (facts.totalBaseLei * bizSqm / totalSqm))
          | _, _ => .blocked (.conflict 459 457)
    Core.Verdict.bind useV fun useCase =>
      let mapMixedMissing {α : Type} : Verdict α → Verdict α
        | .blocked (.disputed 4571) =>
            let m : List FactKey :=
              (if facts.homeRate.currentRate.isNone then [FactKey.inputFact "facts_home_rate_current_rate_pct" []] else []) ++
              (if facts.homeRate.prior2025Rate.isNone then [FactKey.inputFact "facts_home_rate_prior2025_rate_pct" []] else [])
            .blocked (.missing (if m.isEmpty then [FactKey.inputFact "facts_home_rate_current_rate_pct" []] else m))
        | .blocked (.disputed 4581) =>
            let m : List FactKey :=
              (if facts.businessRate.currentRate.isNone then [FactKey.inputFact "facts_business_rate_current_rate_pct" []] else []) ++
              (if facts.businessRate.prior2025Rate.isNone then [FactKey.inputFact "facts_business_rate_prior2025_rate_pct" []] else [])
            .blocked (.missing (if m.isEmpty then [FactKey.inputFact "facts_business_rate_current_rate_pct" []] else m))
        | v => v
      mapMixedMissing <|
        Core.Verdict.bind
          (evalBuildingTaxMixedPFExact facts.totalBaseLei useCase facts.homeRate facts.businessRate
            .none facts.taxYear none facts.councilSupplement {}) fun exact =>
          .value { taxExactLei := exact, taxLei := (roundHalfUpLei exact : Rat) }

/-- Single-record input combining motor vehicle tax (`Arts. 469-470`) with the Title IX local budget
    payment schedule and early-payment bonus (`Art. 472`). -/
structure VehicleTaxAndInstalmentsFacts where
  taxYear : Nat
  vehicleClass : EngineClass
  engineCmc : Option Nat
  propulsion : Propulsion
  exemptVehicle : Option Bool
  disability : VehicleDisabilityRelief
  disabilityTiming : Option DisabilityTiming
  disabilityVehicleOwned : Option Bool
  disabilityVehicleChosen : Option Bool
  councilSupplement : Option Rate
  exemptionDocuments : ExemptionDocuments
  otherVehicleTaxLei : Option Rat
  fullAdvancePaidDay : Option Day
  bonusRate : Option Rat
deriving DecidableEq

/-- Certified motor vehicle tax and local-budget payment schedule (`Arts. 470, 472`). -/
structure VehicleTaxAndInstalmentsResult where
  annualTaxExactLei : Rat
  annualTaxLei : Rat
  aggregateBaseLei : Option Rat
  bonusSavedLei : Option Rat
  totalPayableLei : Option Rat
  instalmentCount : Nat
  instalments : List Due
deriving DecidableEq, Repr

/-- Evaluates annual motor vehicle tax and, when the rest of the local-budget vehicle tax is stated,
    the combined `Art. 472` payment schedule, early-payment bonus savings, and total payable in lei.
    Requires ownership and single-vehicle choice evidence before granting `Art. 469(2^1)-(2^2)`
    disability relief, also when an exemption of `Art. 469(1)` fails for want of documents (`Art. 469(1^1)`) and leaves
    the ordinary tax, and requires a payment date whenever an early-payment bonus rate is given. -/
def evalVehicleTaxAndInstalments (facts : VehicleTaxAndInstalmentsFacts) :
    Verdict VehicleTaxAndInstalmentsResult :=
  if facts.taxYear < firstCoveredTaxYear then
    .blocked (.beforeCoverage firstCoveredDay)
  else if match facts.fullAdvancePaidDay with
          | some d => yearOfDay d != (facts.taxYear : Int)
          | none => false then
    .blocked (.conflict 472 472)
  else if facts.fullAdvancePaidDay.isNone && facts.bonusRate.isSome then
    .blocked (.missing [FactKey.inputFact "facts_full_advance_paid_date" []])
  else if match facts.otherVehicleTaxLei with
          | some o => decide (o < 0)
          | none => false then
    .blocked (.conflict 462 467)
  else
    let isExemptionLost : Bool :=
      withExemptionDocuments facts.taxYear facts.exemptionDocuments (.value 0) == .value 1
    let disabilityV : Verdict VehicleDisabilityRelief :=
      if facts.disability == .none || (facts.exemptVehicle == some true && !isExemptionLost) ||
          facts.propulsion == .electric then
        .value facts.disability
      else
        match facts.engineCmc with
        | some cc =>
            if 2000 ≤ cc then .value .none
            else if facts.disabilityVehicleOwned == some false || facts.disabilityVehicleChosen == some false then
              .value .none
            else if facts.disabilityVehicleOwned == some true && facts.disabilityVehicleChosen == some true then
              .value facts.disability
            else
              let m : List FactKey :=
                (if facts.disabilityVehicleOwned.isNone then [FactKey.inputFact "facts_disability_vehicle_owned" []] else []) ++
                (if facts.disabilityVehicleChosen.isNone then [FactKey.inputFact "facts_disability_vehicle_chosen" []] else [])
              .blocked (.missing m)
        | none =>
            if facts.disabilityVehicleOwned == some false || facts.disabilityVehicleChosen == some false then
              .value .none
            else
              .value facts.disability
    let mapVehMissing {α : Type} : Verdict α → Verdict α
      | .blocked (.disputed 469) => .blocked (.missing [FactKey.inputFact "facts_exempt_vehicle" []])
      | .blocked (.disputed 4709) => .blocked (.missing [FactKey.inputFact "facts_engine_cmc" []])
      | .blocked (.disputed 4702) => .blocked (.missing [FactKey.inputFact "facts_propulsion_combustion_norm" []])
      | .blocked (.disputed 4703) =>
          match facts.propulsion with
          | .hybrid none _ => .blocked (.missing [FactKey.inputFact "facts_propulsion_hybrid_grams_co2_km" []])
          | _ => .blocked (.missing [FactKey.inputFact "facts_propulsion_hybrid_local_discount_rate_pct" []])
      | .blocked (.missing [.transitionalAct 45628]) =>
          .blocked (.missing [FactKey.inputFact "facts_disability_timing" []])
      | .blocked (.disputed 45611) =>
          .blocked (.missing (facts.exemptionDocuments.missingFacts
            (FactKey.inputFact "facts_exemption_documents_filing" [])
            (FactKey.inputFact "facts_exemption_documents_issued_date" [])
            (FactKey.inputFact "facts_exemption_documents_lodged_date" [])))
      | .blocked (.disputed 4622) => .blocked (.missing [FactKey.inputFact "facts_bonus_rate_pct" []])
      | v => v
    mapVehMissing <|
    Core.Verdict.bind disabilityV fun effDisability =>
      Core.Verdict.bind
        (evalMotorVehicleTaxExact facts.vehicleClass facts.engineCmc facts.propulsion facts.exemptVehicle
          effDisability facts.taxYear facts.disabilityTiming facts.councilSupplement facts.exemptionDocuments)
        fun exact =>
          let rounded : Rat := (roundHalfUpLei exact : Rat)
          match facts.otherVehicleTaxLei with
          | none =>
              if facts.fullAdvancePaidDay.isSome || facts.bonusRate.isSome then
                .blocked (.missing [FactKey.inputFact "facts_other_vehicle_tax_lei" []])
              else
                .value
                  { annualTaxExactLei := exact
                    annualTaxLei := rounded
                    aggregateBaseLei := none
                    bonusSavedLei := none
                    totalPayableLei := none
                    instalmentCount := 0
                    instalments := [] }
          | some otherTax =>
              let aggregateInput : Rat := rounded + otherTax
              Core.Verdict.bind
                (evalTitleIXInstalments (facts.taxYear : Int) aggregateInput facts.fullAdvancePaidDay facts.bonusRate)
                fun dues =>
                  let totalPayable : Rat := sumDuesLei dues
                  let aggRounded : Rat := (roundHalfUpLei aggregateInput : Rat)
                  let bonusGranted : Bool :=
                    facts.fullAdvancePaidDay.isSome && facts.bonusRate.isSome && decide (totalPayable < aggRounded)
                  let bonusSaved : Rat := if bonusGranted then aggregateInput - totalPayable else 0
                  .value
                    { annualTaxExactLei := exact
                      annualTaxLei := rounded
                      aggregateBaseLei := some aggregateInput
                      bonusSavedLei := some bonusSaved
                      totalPayableLei := some totalPayable
                      instalmentCount := dues.length
                      instalments := dues }

/-- Single-record input for Title IX local-tax payment instalments and early-payment bonus (`Arts. 462, 467, 472`). -/
structure LocalTaxInstalmentsFacts where
  taxYear : Int
  annualTaxLei : Rat
  fullAdvancePaidDay : Option Day
  bonusRate : Option Rat
deriving DecidableEq

/-- Certified Title IX payment schedule with whole-leu rounding, bonus savings, and total payable. -/
structure LocalTaxInstalmentsResult where
  annualTaxRoundedLei : Int
  bonusSavedLei : Rat
  totalPayableLei : Rat
  singleMarch31Payment : Bool
  instalmentCount : Nat
  instalments : List Due
deriving DecidableEq, Repr

/-- Evaluates Title IX payment instalments (`Arts. 462, 467, 472`) certifying rounded tax, bonus saved,
    total payable, single-payment indicator, and instalment schedule inside Lean. -/
def evalLocalTaxInstalments (facts : LocalTaxInstalmentsFacts) : Verdict LocalTaxInstalmentsResult :=
  if facts.taxYear < instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd instalmentsFirstCoveredYear 1 1))
  else if match facts.fullAdvancePaidDay with
          | some d => yearOfDay d != facts.taxYear
          | none => false then
    .blocked (.conflict 472 472)
  else if facts.fullAdvancePaidDay.isNone && facts.bonusRate.isSome then
    .blocked (.missing [FactKey.inputFact "facts_full_advance_paid_date" []])
  else
    let mapInstMissing {α : Type} : Verdict α → Verdict α
      | .blocked (.disputed 4622) => .blocked (.missing [FactKey.inputFact "facts_bonus_rate_pct" []])
      | v => v
    mapInstMissing <|
    Core.Verdict.bind
      (evalTitleIXInstalments facts.taxYear facts.annualTaxLei facts.fullAdvancePaidDay facts.bonusRate)
      fun dues =>
        let rounded : Int := roundHalfUpLei facts.annualTaxLei
        let totalPayable : Rat := sumDuesLei dues
        .value
          { annualTaxRoundedLei := rounded
            bonusSavedLei := (rounded : Rat) - totalPayable
            totalPayableLei := totalPayable
            singleMarch31Payment := dues.length == 1
            instalmentCount := dues.length
            instalments := dues }

/-- Single-record input for calendar-year Title X construction tax (`Arts. 496-499`, `OUG 21/2025`).
    `paidByMay25` and `filedByMay25` say whether the last day of `Art. 499(4^1)` was kept. That is 25 May, or the next
    working day when 25 May is not one (`CPF Art. 75`): 26 May in 2025. -/
structure ConstructionTaxBillFacts where
  taxYear : Nat
  taxpayerKind : TaxpayerKindX
  entityLife : EntityLifeX
  ordinaryGroup1Inventory : Option Bool
  netConstructionValueLei : Rat
  publicDomainValueLei : Rat
  paidByMay25 : Option Bool
  filedByMay25 : Option Bool
deriving DecidableEq, Repr

/-- Certified Title X construction tax bill with assessed tax, 10% bonus, net payable, and payment schedule. -/
structure ConstructionTaxBillResult where
  inScope : Bool
  repealedForYear : Bool
  assessedTaxLei : Rat
  bonusSavedLei : Rat
  netPayableLei : Rat
  declareBy : Option Day
  payments : List Due
  rectifies : Bool
deriving DecidableEq, Repr

/-- Whether the thirtieth day of a new taxpayer falls after the year, so that no inventory of the year exists and no tax is
    owed for it (`Art. 498(2^2)`). -/
private def isWithoutInventoryDay (facts : ConstructionTaxBillFacts) : Bool :=
  match facts.entityLife with
  | .newEntity d => decide (ymd (facts.taxYear : Int) 12 31 < d + 29)
  | .ongoing | .ceasing _ => false

/-- Whether the taxpayer existed in May and can have paid by the last day of `Art. 499(4^1)`. -/
private def hasExistedInMay (facts : ConstructionTaxBillFacts) : Bool :=
  match facts.entityLife with
  | .newEntity d => decide (d < ymd (facts.taxYear : Int) 6 1)
  | .ongoing | .ceasing _ => true

/-- Whether a payment by 25 May can be the advance payment of `Art. 499(4^1)` for this taxpayer. -/
private def isAdvancePaymentAccepted (facts : ConstructionTaxBillFacts) : Bool :=
  match facts.entityLife with
  | .ongoing => true
  | .ceasing d => decide (ymd (facts.taxYear : Int) 5 25 ≤ d)
  | .newEntity _ => false

/-- Evaluates calendar-year Title X construction tax (`Arts. 496-499`), enforcing entity-life date bounds,
    Group 1 inventory confirmation, and `Art. 499(4^1)` early-settlement guards while certifying `netPayableLei`.
    An advance payment by 25 May goes with an ongoing taxpayer or one that ceases on 25 May or later (`Art. 499(4^2)`).
    For a cessation before 25 May and for a new taxpayer the two yes-or-no facts do not say that the payment came in
    time, so the combination is refused. The inventory is asked only when the year has a day on which it is observed, and
    the advance payment only of a taxpayer that existed in May. -/
def evalConstructionTaxBill (facts : ConstructionTaxBillFacts) : Verdict ConstructionTaxBillResult :=
  if facts.taxYear < constructionTaxFirstCoveredYear then
    .blocked (.beforeCoverage (ymd constructionTaxFirstCoveredYear 1 1))
  else if Art499.constructionTaxLastYear < facts.taxYear then
    .value
      { inScope := false
        repealedForYear := true
        assessedTaxLei := 0
        bonusSavedLei := 0
        netPayableLei := 0
        declareBy := none
        payments := []
        rectifies := false }
  else
    let lifeDateConflict : Option Blocker :=
      match facts.entityLife with
      | .ongoing => none
      | .newEntity d =>
          if yearOfDay d != (facts.taxYear : Int) then some (.conflict 49822 4994) else none
      | .ceasing d =>
          if yearOfDay d != (facts.taxYear : Int) then some (.conflict 49821 4993) else none
    match lifeDateConflict with
    | some blk => .blocked blk
    | none =>
        if !inScope496 facts.taxpayerKind then
          .value
            { inScope := false
              repealedForYear := false
              assessedTaxLei := 0
              bonusSavedLei := 0
              netPayableLei := 0
              declareBy := none
              payments := []
              rectifies := false }
        else if !isWithoutInventoryDay facts && facts.ordinaryGroup1Inventory.isNone then
          .blocked (.missing [FactKey.inputFact "facts_ordinary_group1_inventory" []])
        else if !isWithoutInventoryDay facts && facts.ordinaryGroup1Inventory != some true then
          .blocked (.disputed 49701)
        else if hasExistedInMay facts && facts.paidByMay25.isNone then
          .blocked (.missing [FactKey.inputFact "facts_paid_by_may25" []])
        else if facts.paidByMay25 == some true && facts.filedByMay25.isNone then
          .blocked (.missing [FactKey.inputFact "facts_filed_by_may25" []])
        else if facts.paidByMay25 == some true && !isAdvancePaymentAccepted facts then
          .blocked (.conflict 49941 4981)
        else
          let period : TaxPeriodX := { startYear := facts.taxYear, startMonth := ⟨0, by decide⟩ }
          let observedOn : Day :=
            match facts.entityLife with
            | .newEntity d => d + 29
            | .ongoing | .ceasing _ => monthDayX period 0 (some 1) - 1
          let inv : InventoryX :=
            { observedOn := observedOn
              assets :=
                [ { assetId := 1, role := .ordinary, isGroup1 := true, site := .romanianLandOrInland,
                    localStatus := some .outsideBuildingTax,
                    basis := .own (some facts.netConstructionValueLei) (some 0) },
                  { assetId := 2, role := .ordinary, isGroup1 := true, site := .romanianLandOrInland,
                    localStatus := some .outsideBuildingTax,
                    basis := .publicRight (some facts.publicDomainValueLei) } ] }
          let advance : Option EarlySettlementX :=
            if facts.paidByMay25 == some true && facts.filedByMay25 == some true then
              some { declarationDay := ymd (facts.taxYear : Int) 5 25,
                     paidInFullDay := ymd (facts.taxYear : Int) 5 25 }
            else none
          Core.Verdict.bind
            (evalConstructionBill period facts.taxpayerKind facts.entityLife (some inv) advance)
            fun billOpt =>
              match billOpt with
              | none =>
                  .value
                    { inScope := false
                      repealedForYear := false
                      assessedTaxLei := 0
                      bonusSavedLei := 0
                      netPayableLei := 0
                      declareBy := none
                      payments := []
                      rectifies := false }
              | some b =>
                  .value
                    { inScope := true
                      repealedForYear := false
                      assessedTaxLei := b.assessed
                      bonusSavedLei := b.discount
                      netPayableLei := b.assessed - b.discount
                      declareBy := some b.declareBy
                      payments := b.payments
                      rectifies := b.rectifies }

/-- `Art. 469(1^1), (2^1)`: a vehicle whose exemption fails for want of documents has the 50% disability reduction only
    when the person owns it and chose it (car of 1,600 cm³, Euro 6: `132`, reduced `66`). The rule asks for these facts
    then, and not while the exemption holds or its own documents are still open. -/
theorem lost_vehicle_exemption_checks_the_disability_choice :
    let tax (taxYear : Nat) (filing : Option ExemptionDocumentFilingKind) (owned chosen : Option Bool) :=
      (evalVehicleTaxAndInstalments
        { taxYear := taxYear, vehicleClass := .car, engineCmc := some 1600, propulsion := .combustion (some .euro6)
          exemptVehicle := some true, disability := .severe, disabilityTiming := some .fullYearPriorDec31
          disabilityVehicleOwned := owned, disabilityVehicleChosen := chosen
          councilSupplement := some ⟨0, 1, by decide⟩, exemptionDocuments := { filing := filing }
          otherVehicleTaxLei := none, fullAdvancePaidDay := none, bonusRate := none }).map (·.annualTaxLei)
    tax 2027 (some .noValidDocumentsFiled) (some true) (some false) = .value 132 ∧
    tax 2027 (some .noValidDocumentsFiled) (some false) (some true) = .value 132 ∧
    tax 2027 (some .noValidDocumentsFiled) (some true) (some true) = .value 66 ∧
    tax 2027 (some .noValidDocumentsFiled) (some true) none =
      .blocked (.missing [FactKey.inputFact "facts_disability_vehicle_chosen" []]) ∧
    tax 2027 (some .coveredByEarlierExemption) none none = .value 0 ∧
    tax 2027 none none none =
      .blocked (.missing [FactKey.inputFact "facts_exemption_documents_filing" [],
        FactKey.inputFact "facts_exemption_documents_issued_date" [],
        FactKey.inputFact "facts_exemption_documents_lodged_date" []]) ∧
    tax 2026 (some .noValidDocumentsFiled) none none = .value 0 := by
  decide +kernel

theorem vehicle_instalments_and_construction_bill_sanity :
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .none
        disabilityTiming := none
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := some 0
        fullAdvancePaidDay := some (ymd 2026 3 15)
        bonusRate := some (10 / 100) }).map (fun r => (r.annualTaxLei, r.bonusSavedLei, r.totalPayableLei)) =
      .value (132, some 13, some 119) ∧
    -- Fractional other vehicle tax bonus savings matches exact aggregateInput - totalPayable (13.49)
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .none
        disabilityTiming := none
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := some (49 / 100)
        fullAdvancePaidDay := some (ymd 2026 3 15)
        bonusRate := some (10 / 100) }).map (fun r => (r.annualTaxLei, r.bonusSavedLei, r.totalPayableLei)) =
      .value (132, some (1349 / 100), some 119) ∧
    -- Bonus rate without payment date blocks cleanly as missing fact
    evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .none
        disabilityTiming := none
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := some 0
        fullAdvancePaidDay := none
        bonusRate := some (10 / 100) } =
      .blocked (.missing [FactKey.inputFact "facts_full_advance_paid_date" []]) ∧
    -- Disability vehicle reduction requires ownership and single-vehicle choice (Art. 469(2^1)-(2^2))
    evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .severe
        disabilityTiming := some .fullYearPriorDec31
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := none
        fullAdvancePaidDay := none
        bonusRate := none } =
      .blocked (.missing [FactKey.inputFact "facts_disability_vehicle_owned" [], FactKey.inputFact "facts_disability_vehicle_chosen" []]) ∧
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .severe
        disabilityTiming := some .fullYearPriorDec31
        disabilityVehicleOwned := some true
        disabilityVehicleChosen := some false
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := none
        fullAdvancePaidDay := none
        bonusRate := none }).map (·.annualTaxLei) =
      .value 132 ∧
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .severe
        disabilityTiming := some .fullYearPriorDec31
        disabilityVehicleOwned := some true
        disabilityVehicleChosen := some true
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := none
        fullAdvancePaidDay := none
        bonusRate := none }).map (·.annualTaxLei) =
      .value 66 ∧
    -- Appraisal reference year without filing date (and vice versa) blocks cleanly instead of 5% penalty
    evalCompanyRevaluation
      { taxYear := 2026
        priorEffectiveYear := some 2020
        valuationReferenceYear := some 2025
        valuationFiledDay := none } =
      .blocked (.missing [FactKey.inputFact "facts_valuation_filed_date" []]) ∧
    evalCompanyRevaluation
      { taxYear := 2026
        priorEffectiveYear := some 2020
        valuationReferenceYear := none
        valuationFiledDay := some (ymd 2026 3 15) } =
      .blocked (.missing [FactKey.inputFact "facts_valuation_reference_year" []]) ∧
    evalCompanyBuildingTax
      { taxYear := 2026
        buildingUse := .nonResidential
        totalBaseLei := 100000
        residentialShareLei := none
        agriculturalShareLei := none
        explicitStatus := none
        priorEffectiveYear := some 2020
        valuationReferenceYear := some 2025
        valuationFiledDay := none
        valuationNoticeReceived := some true
        valuationNoticeDay := some (ymd 2025 10 15)
        homeRate := ⟨none, none⟩
        businessRate := ⟨some (5 / 1000), some (5 / 1000)⟩
        exemptionDocuments := {} } =
      .blocked (.missing [FactKey.inputFact "facts_valuation_filed_date" []]) ∧
    (evalCompanyBuildingTax
      { taxYear := 2026
        buildingUse := .nonResidential
        totalBaseLei := 100000
        residentialShareLei := none
        agriculturalShareLei := none
        explicitStatus := none
        priorEffectiveYear := some 2020
        valuationReferenceYear := some 2025
        valuationFiledDay := some (ymd 2026 3 15)
        valuationNoticeReceived := some true
        valuationNoticeDay := some (ymd 2025 10 15)
        homeRate := ⟨none, none⟩
        businessRate := ⟨some (5 / 1000), some (5 / 1000)⟩
        exemptionDocuments := {} }).map (·.taxLei) =
      .value 500 ∧
    (evalLocalTaxInstalments
      { taxYear := 2026
        annualTaxLei := 67
        fullAdvancePaidDay := some (ymd 2026 3 10)
        bonusRate := some (10 / 100) }).map (fun r => (r.annualTaxRoundedLei, r.bonusSavedLei, r.totalPayableLei, r.singleMarch31Payment)) =
      .value (67, 6, 61, true) ∧
    evalLocalTaxInstalments
      { taxYear := 2026
        annualTaxLei := 67
        fullAdvancePaidDay := none
        bonusRate := some (10 / 100) } =
      .blocked (.missing [FactKey.inputFact "facts_full_advance_paid_date" []]) ∧
    (evalConstructionTaxBill
      { taxYear := 2026
        taxpayerKind := .romanianCompany
        entityLife := .ongoing
        ordinaryGroup1Inventory := some true
        netConstructionValueLei := 1000000
        publicDomainValueLei := 0
        paidByMay25 := some true
        filedByMay25 := some true }).map (fun r => (r.assessedTaxLei, r.bonusSavedLei, r.netPayableLei)) =
      .value (5000, 500, 4500) := by
  decide +kernel

/-- The yearly construction tax bill on both sides of the repeal of Title X (`OUG nr. 89/2025 art. I pct. 52`, as
    changed by `OUG nr. 54/2026 art. 11`): 2026, 2027 and 2028 pay `0.5%` of the net value, `10%` less when declared and
    paid by 25 May; 2029 owes nothing. -/
theorem construction_tax_bill_until_repeal :
    let bill := fun (year : Nat) => evalConstructionTaxBill
      { taxYear := year
        taxpayerKind := .romanianCompany
        entityLife := .ongoing
        ordinaryGroup1Inventory := some true
        netConstructionValueLei := 1000000
        publicDomainValueLei := 0
        paidByMay25 := some true
        filedByMay25 := some true }
    let paidEarly := fun (due : Day) => Verdict.value (ConstructionTaxBillResult.mk
      true false 5000 500 4500 (some due) [Due.mk due 4500] false)
    bill 2026 = paidEarly (ymd 2026 5 25) ∧
    bill 2027 = paidEarly (ymd 2027 5 25) ∧
    bill 2028 = paidEarly (ymd 2028 5 25) ∧
    bill 2029 = .value ⟨false, true, 0, 0, 0, none, [], false⟩ := by
  decide +kernel

/-- The construction tax bill of a taxpayer that ends or begins during the year, for a net value of 730,000 lei:
    - paid in advance and ceased on 30 June 2027: 1,810 lei of tax, 181 lei of bonus, a rectifying declaration and no
      further payment (`Art. 499(4^2)`). The same holds for a cessation on 25 May, while one on 24 May is refused;
    - ceased on Saturday 31 July 2027: declaration and payment on Monday 2 August;
    - founded on 3 December 2028, so that the thirtieth day falls in 2029: 0 lei, and the declaration on 25 January 2029.
      One day earlier the tax is owed for 30 days;
    - 25 May 2025 is a Sunday, so the declaration and the advance payment are due on Monday 26 May (`CPF Art. 75`). A
      company that kept that day pays 3,285 lei instead of 3,650. -/
theorem construction_tax_bill_ceasing_new_and_working_days :
    let bill := fun (year : Nat) (life : EntityLifeX) (paidEarly : Bool) => evalConstructionTaxBill
      { taxYear := year, taxpayerKind := .romanianCompany, entityLife := life, ordinaryGroup1Inventory := some true
        netConstructionValueLei := 730000, publicDomainValueLei := 0
        paidByMay25 := some paidEarly, filedByMay25 := some paidEarly }
    bill 2027 (.ceasing (ymd 2027 6 30)) true =
      .value ⟨true, false, 1810, 181, 1629, some (ymd 2027 6 30), [], true⟩ ∧
    bill 2027 (.ceasing (ymd 2027 5 25)) true =
      .value ⟨true, false, 1450, 145, 1305, some (ymd 2027 5 25), [], false⟩ ∧
    bill 2027 (.ceasing (ymd 2027 5 24)) true = .blocked (.conflict 49941 4981) ∧
    bill 2027 (.newEntity (ymd 2027 3 1)) true = .blocked (.conflict 49941 4981) ∧
    bill 2027 (.ceasing (ymd 2027 7 31)) false =
      .value ⟨true, false, 2120, 0, 2120, some (ymd 2027 8 2), [Due.mk (ymd 2027 8 2) 2120], true⟩ ∧
    bill 2028 (.newEntity (ymd 2028 12 3)) false =
      .value ⟨true, false, 0, 0, 0, some (ymd 2029 1 25), [], false⟩ ∧
    bill 2028 (.newEntity (ymd 2028 12 2)) false =
      .value ⟨true, false, 300, 0, 300, some (ymd 2029 1 25), [Due.mk (ymd 2029 1 25) 300], false⟩ ∧
    bill 2025 .ongoing false =
      .value ⟨true, false, 3650, 0, 3650, some (ymd 2025 5 26),
        [Due.mk (ymd 2025 6 30) 1825, Due.mk (ymd 2025 10 31) 1825], false⟩ ∧
    bill 2025 .ongoing true =
      .value ⟨true, false, 3650, 365, 3285, some (ymd 2025 5 26), [Due.mk (ymd 2025 5 26) 3285], false⟩ := by
  decide +kernel

/-- `Art. 499(4^2)` after an advance payment of 3,285 lei (730,000 lei of net value): a cessation on 31 December 2028
    owes 3,294 lei, of which 9 lei are left to pay by 3 January 2029. One day earlier and on the last day of a year of
    365 days nothing is left. -/
theorem construction_tax_bill_rest_after_advance_payment :
    let bill := fun (year : Nat) (lastDay : Day) => evalConstructionTaxBill
      { taxYear := year, taxpayerKind := .romanianCompany, entityLife := .ceasing lastDay
        ordinaryGroup1Inventory := some true, netConstructionValueLei := 730000, publicDomainValueLei := 0
        paidByMay25 := some true, filedByMay25 := some true }
    bill 2028 (ymd 2028 12 31) = .value ⟨true, false, 3660, 366, 3294, some (ymd 2029 1 3), [Due.mk (ymd 2029 1 3) 9], true⟩ ∧
    bill 2028 (ymd 2028 12 30) = .value ⟨true, false, 3650, 365, 3285, some (ymd 2029 1 3), [], true⟩ ∧
    (bill 2027 (ymd 2027 12 31)).map (fun r => (r.netPayableLei, r.payments)) = .value (3285, []) := by
  decide +kernel

/-- `Art. 498(2^2)`: a company founded on 3 December 2028 has its thirtieth day in 2029. It gets the bill of 0 lei without
    being asked for an inventory or an advance payment. One founded on 2 December is asked for the inventory of 31
    December but not for a payment in May, and one founded in March is asked for both. -/
theorem construction_tax_bill_asks_a_new_company_only_what_counts :
    let bill := fun (founded : Day) (inventory : Option Bool) => evalConstructionTaxBill
      { taxYear := 2028, taxpayerKind := .romanianCompany, entityLife := .newEntity founded
        ordinaryGroup1Inventory := inventory, netConstructionValueLei := 0, publicDomainValueLei := 0
        paidByMay25 := none, filedByMay25 := none }
    let zeroBill := Verdict.value (ConstructionTaxBillResult.mk true false 0 0 0 (some (ymd 2029 1 25)) [] false)
    bill (ymd 2028 12 3) none = zeroBill ∧
    bill (ymd 2028 12 3) (some false) = zeroBill ∧
    bill (ymd 2028 12 2) none = .blocked (.missing [FactKey.inputFact "facts_ordinary_group1_inventory" []]) ∧
    (bill (ymd 2028 12 2) (some true)).map (·.assessedTaxLei) = .value 0 ∧
    bill (ymd 2028 3 1) (some true) = .blocked (.missing [FactKey.inputFact "facts_paid_by_may25" []]) := by
  decide +kernel

theorem title_ix_x_bonus_and_conflict_checks :
    -- Without advance bonus, fractional otherVehicleTaxLei never leaks rounding noise into bonusSavedLei
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .none
        disabilityTiming := none
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := some (51 / 100)
        fullAdvancePaidDay := none
        bonusRate := none }).map (fun r => (r.bonusSavedLei, r.totalPayableLei)) =
      .value (some 0, some 133) ∧
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .none
        disabilityTiming := none
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := some (49 / 100)
        fullAdvancePaidDay := none
        bonusRate := none }).map (fun r => (r.bonusSavedLei, r.totalPayableLei)) =
      .value (some 0, some 132) ∧
    (evalVehicleTaxAndInstalments
      { taxYear := 2026
        vehicleClass := .car
        engineCmc := some 1600
        propulsion := .combustion (some .euro6)
        exemptVehicle := some false
        disability := .none
        disabilityTiming := none
        disabilityVehicleOwned := none
        disabilityVehicleChosen := none
        councilSupplement := none
        exemptionDocuments := {}
        otherVehicleTaxLei := some (49 / 100)
        fullAdvancePaidDay := some (ymd 2026 3 10)
        bonusRate := some (10 / 100) }).map (fun r => (r.bonusSavedLei, r.totalPayableLei)) =
      .value (some (1349 / 100), some 119) ∧
    evalCompanyRevaluation
      { taxYear := 2026
        priorEffectiveYear := some 2020
        valuationReferenceYear := some 2025
        valuationFiledDay := some (ymd 2025 3 15) } =
      .blocked (.conflict 46061 46061) := by
  decide +kernel

theorem titleIX_x_missing_facts_checks :
    (evalOwnerAnnualTax 2026 none (some 1) (.value 100)
      = .blocked (.missing [FactKey.inputFact "owned_first_date" []])) ∧
    (evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) none (.value 100)
      = .blocked (.missing [FactKey.inputFact "liable_share_pct" []])) ∧
    (evalBuildingTaxNonResPF 2026 .unknown 100000 .unknown noCouncilRate .none
      = .blocked (.missing [FactKey.inputFact "basis" []])) ∧
    (evalLandTax 1 .zoneA .rank0 .arable .outsideBuiltUpArea none none .none
      = .blocked (.missing [FactKey.inputFact "religious_non_economic" []])) ∧
    (evalLandTax 1 .zoneA .rank0 .arable .outsideBuiltUpArea none (some false) .none
      = .blocked (.missing [FactKey.inputFact "extra_council_lei_ha_lei" []])) ∧
    (evalMotorcycleWithSidecarTaxFromSpec none (.combustion none) none .none
      = .blocked (.missing [FactKey.inputFact "exempt469" []])) ∧
    (evalConstructionAssetTax
      ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .own none none⟩
      = .blocked (.missing [
        FactKey.inputFact "a_basis_own_gross_book_val_lei" [],
        FactKey.inputFact "a_basis_own_accumulated_dep_lei" []])) ∧
    (evalConstructionAssetTax
      ⟨2, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .publicRight none⟩
      = .blocked (.missing [FactKey.inputFact "a_basis_public_right_contract_val_lei" []])) ∧
    (evalCompanyBuildingTax
      { taxYear := 2026, buildingUse := .nonResidential, totalBaseLei := 100000,
        residentialShareLei := none, agriculturalShareLei := none,
        explicitStatus := some .current, priorEffectiveYear := none,
        valuationReferenceYear := none, valuationFiledDay := none,
        valuationNoticeReceived := none, valuationNoticeDay := none,
        homeRate := noCouncilRate, businessRate := noCouncilRate,
        exemptionDocuments := {} }
      = .blocked (.missing [FactKey.inputFact "facts_business_rate_current_rate_pct" []])) ∧
    (evalCompanyBuildingTax
      { taxYear := 2027, buildingUse := .nonResidential, totalBaseLei := 100000,
        residentialShareLei := none, agriculturalShareLei := none,
        explicitStatus := some .current, priorEffectiveYear := none,
        valuationReferenceYear := none, valuationFiledDay := none,
        valuationNoticeReceived := none, valuationNoticeDay := none,
        homeRate := noCouncilRate, businessRate := ⟨some (100 / 10000), none⟩,
        exemptionDocuments := {} }
      = .blocked (.missing [FactKey.inputFact "facts_business_rate_prior2025_rate_pct" []])) ∧
    (evalCompanyBuildingTax
      { taxYear := 2026, buildingUse := .nonResidential, totalBaseLei := 100000,
        residentialShareLei := none, agriculturalShareLei := none,
        explicitStatus := some .stale, priorEffectiveYear := none,
        valuationReferenceYear := none, valuationFiledDay := none,
        valuationNoticeReceived := some true, valuationNoticeDay := none,
        homeRate := noCouncilRate, businessRate := fixedCouncilRate (100 / 10000),
        exemptionDocuments := {} }
      = .blocked (.missing [FactKey.inputFact "facts_valuation_notice_date" []])) ∧
    (evalBuildingTaxResPF { sampleApt with relief := .domicileSevereDisability, disabilityTiming := none }
      (fixedCouncilRate (10 / 10000))
      = .blocked (.missing [FactKey.inputFact "b_disability_timing" []])) ∧
    (evalBuildingTaxResPFFromBase 1200000 .domicileSevereDisability (fixedCouncilRate (10 / 10000)) 2026 none
      = .blocked (.missing [FactKey.inputFact "disability_timing" []])) ∧
    (evalConstructionTaxBill
      { taxYear := 2026, taxpayerKind := .romanianCompany, entityLife := .ongoing,
        ordinaryGroup1Inventory := none, netConstructionValueLei := 1000000,
        publicDomainValueLei := 0, paidByMay25 := none, filedByMay25 := none }
      = .blocked (.missing [FactKey.inputFact "facts_ordinary_group1_inventory" []])) := by
  decide +kernel

end RoFiscal.Articles.TitleIX_X
