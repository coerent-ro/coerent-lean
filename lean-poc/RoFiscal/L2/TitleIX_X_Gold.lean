-- ABOUTME: Unified audit-remediated Gold engine for Legea 227/2015 Title IX (Local Taxes, Arts. 453-491) and Title X (Construction Tax, Arts. 496-499).
-- ABOUTME: Enforces 2026 whole-leu rounding, year/indexation/registration guards (B1-B3, Opus audit), and pins 124 active Title IX-X SHA-256 cites.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T10
import RoFiscal.Generated.CF.T11
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.L2.Art489_495s2_Gold

namespace RoFiscal.L2.TitleIX_X_Gold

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

theorem titleIX_X_gold_cites_count : titleIX_X_tax_cites.length = 124 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 124 Title IX & Title X statutory citations is live and
    byte-identical (after `normalize_v1`) to `T10.tree` / `T11.tree` from `legislatie.just.ro`. -/
theorem titleIX_X_gold_cites_fresh :
    titleIX_X_tax_cites.all citeMatchesTitleIX_X = true := by
  decide +kernel

/-- Negative control: mutating a cited SHA-256 digest immediately fails `citeMatchesTitleIX_X`. -/
theorem titleIX_X_gold_cites_catches_mutation :
    citeMatchesTitleIX_X { art := 45700, para := 101, textSha := 12345 } = false ∧
    citeMatchesTitleIX_X { art := 49800, para := 100, textSha := 99999 } = false := by
  decide +kernel

/-- Corpus sentinels: 2026-repealed paragraphs `Art. 457(7)-(9)`, `Art. 458(3)`, `Art. 465(2^1)`,
    and repealed `Art. 500` are confirmed repealed in `T10.tree` and `T11.tree`. -/
theorem titleIX_X_gold_repealed_sentinels :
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
## 2. Verdict Combinators, Typed Fact Keys / Blockers, Statutory Constants, and Core Helpers
-/

/-- Require an optional factual input, blocking with `.disputed code` if omitted. -/
def requireDisputedFact (code : Nat) : Option α → Verdict α
  | none   => .blocked (.disputed code)
  | some a => .value a

/-- Require an optional `Rat` value within `[lo, hi]`, blocking `.disputed` if missing or `.conflict` if out of range. -/
def requireInBand (code : Nat) (lo hi : Rat) (opt : Option Rat) : Verdict Rat :=
  match opt with
  | none => .blocked (.disputed code)
  | some v => if v < lo || hi < v then .blocked (.conflict code code) else .value v

/-- The first fiscal year whose amounts the stored Title IX text sets. `Legea nr. 239/2025 art. XII` and
    `OUG nr. 78/2025 art. I` rewrote the tables of `Arts. 457, 465, 470` from 1 January 2026, and the corpus
    holds no earlier wording of them. -/
def firstCoveredTaxYear : Nat := 2026

/-- 1 January of `firstCoveredTaxYear`. -/
def firstCoveredDay : Day := ymd firstCoveredTaxYear 1 1

/-- The dated values of a local tax start on the first covered day. -/
theorem dated_values_start_on_first_covered_day :
    councilSupplementaryRate.earliest.first = firstCoveredDay ∧
    buildingRateFloorYear.earliest.first = firstCoveredDay ∧
    greenhouseBuildingTaxReduction.earliest.first = firstCoveredDay := by
  decide +kernel

/-- Whether the lei amounts of the Code apply unchanged in a fiscal year. `Art. 491(1)` excepts the tables of
    `Arts. 457, 465(4), (7), 470(2), (3^1)` from the 2026 indexation, and `OUG nr. 52/2026 art. II alin. (1)`
    stops the indexation of `Arts. 457, 465, 470(2), (3^1)` for 2027. From 2028 `Art. 491(1^1)` indexes them
    by an inflation rate that is not published, so the year is blocked as a pending act. -/
def evalCodeAmountsYear (taxYear : Nat) : Verdict Unit :=
  if taxYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else match localTaxInflationRate.on (ymd taxYear 1 1) with
    | .pendingAct day => .blocked (.pendingAct localTaxInflationRate.name day)
    | _ => .value ()

/-- The first fiscal year with a supplementary rate: `OUG nr. 52/2026 art. II alin. (2)` creates it
    "pentru anul fiscal 2027". -/
private def councilSupplementFirstYear : Nat := 2027

/-- The supplementary rate of a fiscal year over a tax of `Arts. 457, 465, 470(2), (3^1)`
    (`OUG nr. 52/2026 art. II alin. (2)`). A year before `councilSupplementFirstYear` has none and reads no
    parameter. For 2027 no council decision is stored, so the rate the taxpayer gives stands in: zero, or the
    inflation rate of that year. Any other rate is blocked as `.conflict 522026 2`. -/
def evalCouncilSupplement (taxYear : Nat) (givenRate : Option Rate := none) : Verdict Rat :=
  Core.Verdict.bind (evalCodeAmountsYear taxYear) fun _ =>
    if taxYear < councilSupplementFirstYear then .value 0 else
    let day := ymd taxYear 1 1
    Core.Verdict.bind (councilSupplementaryRate.evalOr givenRate day) fun rate =>
      match localTaxInflationRate.on day with
      | .inForce inflation _ =>
          if rate.toRat == 0 || rate.toRat == inflation.toRat then .value rate.toRat
          else .blocked (.conflict 522026 2)
      | _ => .value rate.toRat

/-- A tax of `Arts. 457, 465, 470` with the supplementary rate of the council. The tax before the rate is an
    intermediate calculation, so it keeps its first two decimals (`HG 1/2016 Titlul IX pct. 11 lit. n)
    (ii)–(iv)`), and the rounding to whole lei comes after the rate, as after a majoration of `Art. 489`. -/
def applyCouncilSupplement (tax supplement : Rat) : Rat :=
  if supplement == 0 then tax else TitleIX_Rem_Gold.trunc2Decimals tax * (1 + supplement)

/-- `Art. 460(10)` in the wording of `OUG nr. 52/2026 art. I`, in force from 11 December 2026
    (`art. XV alin. (1)`): from then the rate of a company's building has a floor too. -/
def companyRateFloorFirstDay : Day := ymd 2026 12 11

/-- The first covered year keeps the amounts of the Code. -/
theorem first_covered_year_keeps_code_amounts : evalCodeAmountsYear 2026 = .value () := by
  decide +kernel

/-- Distinguishes unknown delivery/filing status from established non-delivery and dated delivery. -/
inductive Delivery where
  | unknown
  | never
  | onDay (day : Day)
deriving DecidableEq, Repr

/-- Evaluate whether a statutory notice or filing was delivered on or before `cutoff`. -/
def evalTimely (code : Nat) (cutoff : Day) : Delivery → Verdict Bool
  | .unknown => .blocked (.disputed code)
  | .never   => .value false
  | .onDay d => .value (decide (d ≤ cutoff))

/-- Statutory rate and threshold constants for 2026 Titles IX & X. -/
def rateResMin              : Rat := 8 / 10000     -- 0.08% (Arts. 457(1), 460(1))
def rateResMax              : Rat := 20 / 10000    -- 0.20% (Arts. 457(1), 460(1))
def rateNonResMin           : Rat := 2 / 1000      -- 0.20% (Arts. 458(1), 460(2))
def rateNonResMax           : Rat := 13 / 1000     -- 1.30% (Arts. 458(1), 460(2))
def rateNonResFallbackPF    : Rat := 2 / 100       -- 2.00% (Art. 458(4) notified by Oct 31)
def rateMixedUndeclPF       : Rat := 3 / 1000      -- 0.30% (Art. 459(3))
def rateAgriPJ              : Rat := 4 / 1000      -- 0.40% (Art. 460(3))
def ratePenaltyPJ5Pct       : Rat := 5 / 100       -- 5.00% (Art. 460(8) notified by Oct 31)
def rateMaxBonificatieTitleIX     : Rat := 10 / 100      -- 10% max local bonificatie (Arts. 462(2), 467(2), 472(2))
def singlePaymentThreshold  : Rat := 50            -- ≤ 50 lei single March 31 payment (Arts. 462(3), 467(3), 472(3))
def rateMaxHybridRed        : Rat := 30 / 100      -- ≤ 30% max reduction for hybrids ≤ 50 g/km (Art. 470(3))
def electricVehicleTaxLei   : Rat := 40            -- 40 lei/year flat tax for electric vehicles (Art. 470(3^1))
def rateTitleXOwn           : Rat := 5 / 1000      -- 0.50% own Group 1 constructions net book value (Art. 498(1)(a))
def rateTitleXPublic        : Rat := 25 / 10000    -- 0.25% public-domain contractual constructions (Art. 498(1)(b))
def rateTitleXBonificatie         : Rat := 10 / 100      -- 10% early declaration & payment bonificatie (Art. 499(4^1))

/-- Locality urban zone (`A–D`, `Art. 457(6)` and `Art. 465`). -/
inductive LocalityZone where
  | zoneA | zoneB | zoneC | zoneD
deriving DecidableEq, Repr

/-- Locality administrative rank (`0, I–V`, `Art. 457(6)` and `Art. 465`). -/
inductive LocalityRank where
  | rank0 | rankI | rankII | rankIII | rankIV | rankV
deriving DecidableEq, Repr

/-- Exact `Art. 457(6)` 24-cell zone/rank correction coefficient table (also incorporated by `Art. 465(7)`). -/
def zoneCoeff457 (z : LocalityZone) (r : LocalityRank) : Rat :=
  match z, r with
  | .zoneA, .rank0   => 260 / 100
  | .zoneA, .rankI   => 250 / 100
  | .zoneA, .rankII  => 240 / 100
  | .zoneA, .rankIII => 230 / 100
  | .zoneA, .rankIV  => 110 / 100
  | .zoneA, .rankV   => 105 / 100
  | .zoneB, .rank0   => 250 / 100
  | .zoneB, .rankI   => 240 / 100
  | .zoneB, .rankII  => 230 / 100
  | .zoneB, .rankIII => 220 / 100
  | .zoneB, .rankIV  => 105 / 100
  | .zoneB, .rankV   => 100 / 100
  | .zoneC, .rank0   => 240 / 100
  | .zoneC, .rankI   => 230 / 100
  | .zoneC, .rankII  => 220 / 100
  | .zoneC, .rankIII => 210 / 100
  | .zoneC, .rankIV  => 100 / 100
  | .zoneC, .rankV   =>  95 / 100
  | .zoneD, .rank0   => 230 / 100
  | .zoneD, .rankI   => 220 / 100
  | .zoneD, .rankII  => 210 / 100
  | .zoneD, .rankIII => 200 / 100
  | .zoneD, .rankIV  =>  95 / 100
  | .zoneD, .rankV   =>  90 / 100

theorem zoneCoeff457_bounds (z : LocalityZone) (r : LocalityRank) :
    (90 / 100 : Rat) ≤ zoneCoeff457 z r ∧ zoneCoeff457 z r ≤ 260 / 100 := by
  cases z <;> cases r <;> decide +kernel

/-- Local council rate evidence (exact rational ratios, e.g. `10 / 10000` for `0.10%`).
    `prior2025Rate` holds the rate of the floor year: 2025 for a 2026 assessment, 2026 for a later one
    (`buildingRateFloorYear`). For PF (`Arts. 457(1^1)` & `458(2)`) it is MANDATORY (`D01` fix): the rate
    cannot be lower than the rate of the floor year. -/
structure CouncilRate where
  currentRate   : Option Rat
  prior2025Rate : Option Rat := none
deriving DecidableEq, Repr

/-- Validate a local building tax rate against its statutory `[lo, hi]` band and the rate floor of
    `Art. 457(1^1)` / `Art. 458(2)` (`D01` fix) and, from `companyRateFloorFirstDay`, of `Art. 460(10)`.
    A rate under the floor is blocked as `.conflict code floorYear`. -/
def validateBuildingRate (residential individual : Bool) (c : CouncilRate)
    (taxYear : Nat := firstCoveredTaxYear) : Verdict Rat :=
  let code := if individual then (if residential then 4571 else 4581) else 46010
  let lo := if residential then rateResMin else rateNonResMin
  let hi := if residential then rateResMax else rateNonResMax
  Core.Verdict.bind (requireInBand code lo hi c.currentRate) fun r =>
    if individual || companyRateFloorFirstDay ≤ ymd taxYear 1 1 then
      Core.Verdict.bind (buildingRateFloorYear.eval (ymd taxYear 1 1)) fun floorYear =>
        Core.Verdict.bind (requireDisputedFact code c.prior2025Rate) fun old =>
          if old < 0 || r < old then .blocked (.conflict code floorYear)
          else .value r
    else
      .value r

/-- Nonnegative helper for `HG 1/2016 pct. 11 lit. n)` & `pct. 114` whole-leu half-up rounding:
    `< 50 bani` (`< 1/2` leu) rounds down, `≥ 50 bani` (`≥ 1/2` leu) rounds up. -/
def roundHalfUpPosLei (q : Rat) : Int :=
  let d : Int := (q.den : Int)
  let leu : Int := q.num / d
  let rem : Int := q.num % d
  if 2 * rem < d then leu else leu + 1

/-- Exact whole-leu half-up rounding (`HG 1/2016 pct. 11 lit. n)` & `pct. 114`, `B1` fix):
    fractions `< 50 bani` round down, fractions `≥ 50 bani` round up (magnitude-symmetric on negatives). -/
def roundHalfUpLei (q : Rat) : Int :=
  if 0 ≤ q then roundHalfUpPosLei q else -roundHalfUpPosLei (-q)

/-- Exact floor to whole lei (`⌊q⌋`). -/
def floorNonNegLei (q : Rat) : Int :=
  q.floor

/-- `HG 1/2016 pct. 11 lit. n) (v)` whole-leu bonificatie rounding (`B1` & Opus `N1` fix):
    half-up rounds `exact = taxLei * bonifRate` and ONLY rounds down via floor when the half-up
    rounded value exceeds the statutory `10%` cap `taxLei * (10 / 100)` (NOT `taxLei * bonifRate`!).
    Worked examples:
    - `71 lei × 5% = 3.55 -> 4 lei ≤ 7.10 -> payable 71 - 4 = 67 lei`
    - `67 lei × 10% = 6.70 -> 7 > 6.70 (10% cap) -> floor 6 lei -> payable 67 - 6 = 61 lei`. -/
def bonificatieLei (taxLei : Int) (bonifRate : Rat) : Int :=
  if taxLei ≤ 0 || bonifRate ≤ 0 then 0
  else
    let exact := (taxLei : Rat) * bonifRate
    let halfUp := roundHalfUpLei exact
    let maxCap := (taxLei : Rat) * rateMaxBonificatieTitleIX
    if maxCap < (halfUp : Rat) then floorNonNegLei exact else halfUp

/-- Single payment due date and RON amount (whole lei for Title IX per `HG 1/2016 pct. 11 lit. n)`). -/
structure Due where
  day : Day
  lei : Rat
deriving DecidableEq, Repr

/-- Payment schedule arithmetic for Title IX local taxes (`Arts. 462, 467, 472`, `HG 1/2016 pct. 11 lit. n)`, `B1` fix):
    - `annual < 0`: `.blocked (.conflict 462 467)`
    - First rounds `annual` to whole lei: `taxLei := roundHalfUpLei annual`
    - Full advance paid on `paidDay ∈ [Jan 1, Mar 31]` with council `bonificatie ∈ [0, 10%]`:
      single March 31 due `taxLei - bonificatieLei taxLei r` (`67 -> 61`)
    - `paidDay < Jan 1`: `.blocked (.outOfScope fy)`
    - `taxLei ≤ 50`: single March 31 due `taxLei` (`50.40 -> 50 -> single payment`, `Art. 462(3)`)
    - `taxLei > 50`: two whole-leu instalments `(taxLei + 1) / 2` on March 31 and `taxLei / 2` on Sept 30
      (`67 -> 34 + 33`, conserving `first + second = taxLei`).
    `first` and `second` are the two terms as they fall due (`evalTitleIXInstalments`). -/
def titleIXInstalmentSchedule (fy : Int) (first second : Day) (annual : Rat)
    (fullAdvancePaidDay : Option Day) (bonificatieRate : Option Rat) : Verdict (List Due) :=
  if annual < 0 then .blocked (.conflict 462 467)
  else
    let taxLei : Int := roundHalfUpLei annual
    let splitDues : List Due :=
      if taxLei ≤ 50 then
        [Due.mk first (taxLei : Rat)]
      else
        let inst1 : Int := (taxLei + 1) / 2
        let inst2 : Int := taxLei / 2
        [Due.mk first (inst1 : Rat), Due.mk second (inst2 : Rat)]
    match fullAdvancePaidDay with
    | some paid =>
        if paid < ymd fy 1 1 then .blocked (.outOfScope fy.toNat)
        else if paid ≤ first then
          Core.Verdict.bind (requireInBand 4622 0 rateMaxBonificatieTitleIX bonificatieRate) fun r =>
            let bonif : Int := bonificatieLei taxLei r
            .value [Due.mk first ((taxLei - bonif : Int) : Rat)]
        else
          .value splitDues
    | none =>
        .value splitDues

/-- The first fiscal year of the declaration and payment terms. `Arts. 462, 467, 472` were last amended on
    24 December 2020, and the corpus and its working-day calendar hold nothing before 1 January 2025. -/
def instalmentsFirstCoveredYear : Int := 2025

/-- The payment terms of `Arts. 462, 467, 472` for a tax of fiscal year `fy`: 31 March and 30 September, each
    moved to the next working day when it falls on a day that is not one (CPF `Art. 75`, CPC `Art. 181(2)`). -/
def evalTitleIXInstalments (fy : Int) (annual : Rat)
    (fullAdvancePaidDay : Option Day) (bonificatieRate : Option Rat) : Verdict (List Due) :=
  if fy < instalmentsFirstCoveredYear then .blocked (.beforeCoverage (ymd instalmentsFirstCoveredYear 1 1))
  else
    Core.Verdict.bind (RoFiscal.L3.CPFBridge.nextWorkingDayVerdict (ymd fy 3 31)) fun first =>
      Core.Verdict.bind (RoFiscal.L3.CPFBridge.nextWorkingDayVerdict (ymd fy 9 30)) fun second =>
        titleIXInstalmentSchedule fy first second annual fullAdvancePaidDay bonificatieRate

/-- `Arts. 461(1), 466(1), 471(1)`: ordinary ownership liability for tax year `fy` depends strictly on
    ownership on Dec 31 of `fy - 1`. `Window.stop` is the first day no longer owned. -/
def ownerLiableForYear (fy : Int) (owned : Option Window) : Verdict Bool :=
  Core.Verdict.bind (requireDisputedFact 4611 owned) fun w =>
    if !w.wellFormed then .blocked (.conflict 4611 4612)
    else .value (w.contains (ymd (fy - 1) 12 31))

/-- Ordinary owner's annual liability for a fiscal year from `TitleIX_Rem_Gold.storedTextFirstYear` after ownership check
    (`Arts. 461(1), 466(1), 471(1)`), vehicle registration/deregistration gates (`Art. 471(1), (4)`, `VX-F2` fix!),
    co-ownership/liable share `f ∈ [0, 1]`, and whole-leu rounding (`HG 1/2016 pct. 11 lit. n)`).
    Non-owners, unregistered/deregistered vehicles, and `f == 0` short-circuit to `0`.
    NOTE (`HG 1/2016 pct. 11 lit. n) (ii)`, Opus `N2`): callers composing intermediate calculations MUST pass
    unrounded `*Exact` outputs into `baseTax` (e.g., `evalSidecarStandaloneTaxExact`, `evalMotorVehicleTaxExact`)
    so whole-leu rounding is applied ONCE at the end (no double rounding). -/
def evalOwnerAnnualTax (fy : Int) (owned : Option Window) (liableShare : Option Rat)
    (baseTax : Verdict Rat)
    (registeredInRoOnDec31 : Bool := true)
    (deregisteredBeforeTaxYear : Bool := false) : Verdict Rat :=
  if fy < TitleIX_Rem_Gold.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd TitleIX_Rem_Gold.storedTextFirstYear 1 1))
  else if !registeredInRoOnDec31 || deregisteredBeforeTaxYear then .value 0
  else
    Core.Verdict.bind (ownerLiableForYear fy owned) fun liable =>
      if !liable then .value 0
      else
        Core.Verdict.bind (requireInBand 4556 0 1 liableShare) fun f =>
          if f == 0 then .value 0
          else Core.Verdict.bind baseTax fun t =>
            if t < 0 then .blocked (.conflict 461 471)
            else .value (roundHalfUpLei (t * f) : Rat)

/-- Historical Art. 461(4) charged 30% per six-month interval or fraction.
    OUG 52/2026 Art. I pt. 7 and XV(1) retain the declaration duty but remove this
    surcharge. The input is the applicable version day, not the date of payment. -/
def nonDeclarationSurcharge461 (lawDay : Day) (baseTax : Rat) (sixMonthPeriods : Nat) : Rat :=
  if lawDay < ymd 2026 12 11 then baseTax * (1 + (sixMonthPeriods : Rat) * (30 / 100))
  else baseTax

/-- `Art. 489(2), (4)-(5)` local additional (`≤ 100%`) and neglected-property (`≤ 500%`) surcharges (`D16`).
    NOTE (`HG 1/2016 pct. 11 lit. n) (ii), (iv)`, Opus `N2`): callers composing intermediate calculations MUST pass
    an unrounded `*Exact` `baseTax` and apply whole-leu `roundHalfUpLei` ONCE AFTER the Art. 489 surcharge. -/
def applyArt489Surcharge (baseTax : Rat) (additionalRate : Rat) (neglectedRate : Rat) : Verdict Rat :=
  if baseTax < 0 then .blocked (.conflict 489 489)
  else if additionalRate < 0 || 1 < additionalRate then .blocked (.conflict 4892 4892)
  else if neglectedRate < 0 || 5 < neglectedRate then .blocked (.conflict 4894 4895)
  else .value (baseTax * (1 + additionalRate) * (1 + neglectedRate))

/-!
## 3. Title IX Chapter II — Building Tax (`Arts. 455–462`)
-/

/-- Building structural fabric (`Art. 457(2)` types A–D). -/
inductive BuildingFabric where
  | typeA   -- Concrete frame / exterior walls of burnt brick or thermally/chemically treated materials
  | typeB   -- Exterior walls of wood, natural stone, unburnt brick, cob or untreated materials
  | typeC   -- Annex building with concrete frame / burnt brick / treated materials
  | typeD   -- Annex building with wood, natural stone, unburnt brick, cob or untreated materials
deriving DecidableEq, Repr

/-- Room level factor (`Art. 457(2)` last rows: 100% ordinary, 75% basement/attic dwelling, 50% other). -/
inductive RoomLevel where
  | ordinary
  | basementAtticDwelling
  | basementAtticOther
deriving DecidableEq, Repr

/-- Building surface input (`Art. 457(4)–(5)`): gross floor area, or usable area × `1.4`. -/
inductive FloorAreaInput where
  | builtSqm (m2 : Rat)
  | usefulSqm (m2 : Rat)
deriving DecidableEq, Repr

/-- The first fiscal year of `Arts. 456(1^1), 464(1^1), 469(1^1)`, in force from 11 December 2026
    (`OUG nr. 52/2026 art. I pct. 2, 8, 10, art. XV alin. (1)`): "se aplică, începând cu data de 1 ianuarie a
    anului fiscal". -/
def exemptionDocumentsFirstYear : Nat := 2027

/-- The first fiscal year of `Art. 464(2)(m)` in the wording of `OUG nr. 52/2026 art. I pct. 9`, in force from
    11 December 2026: the land under the monuments "prevăzute la art. 456 alin. (2) lit. s)". -/
def art464MonumentReferenceFirstYear : Nat := 2027

/-- The days on which the supporting documents of a mandatory exemption of `Arts. 456(1), 464(1), 469(1)` were
    issued and lodged. `none` is a day nobody stated. -/
structure ExemptionDocuments where
  issued : Option Day := none
  lodged : Option Day := none
deriving DecidableEq, Repr

/-- A mandatory exemption of `Arts. 456(1), 464(1), 469(1)` in a fiscal year from `exemptionDocumentsFirstYear`
    applies from 1 January to "persoanelor care dețin documente justificative emise până la data de 31 decembrie
    a anului fiscal anterior și care sunt depuse ... până la primul termen de plată" (`Art. 456(1^1)`, and in the
    same words `464(1^1)`, `469(1^1)`). `result` is the taxable multiplier the exemption leaves, and it is decided
    first: a multiplier of 1 grants nothing, so it needs no documents. The first term is 31 March (`Art. 462(1)`,
    "până la datele de 31 martie și 30 septembrie"), moved to the next working day (`CPF Art. 75`,
    `CPC Art. 181(2)`). An unknown day is `.disputed 45611`. The paragraphs do not say from when a later document
    counts, so that case is `.outOfScope 45611`. -/
def withExemptionDocuments (taxYear : Nat) (documents : ExemptionDocuments) (result : Verdict Rat) :
    Verdict Rat :=
  if taxYear < exemptionDocumentsFirstYear then result
  else Core.Verdict.bind result fun mult =>
    if mult == 1 then .value 1
    else match documents.issued, documents.lodged with
    | some issued, some lodged =>
        Core.Verdict.bind (RoFiscal.L3.CPFBridge.nextWorkingDayVerdict (ymd taxYear 3 31)) fun firstTerm =>
          if ymd ((taxYear : Int) - 1) 12 31 < issued || firstTerm < lodged || lodged < issued then
            .blocked (.outOfScope 45611)
          else .value mult
    | _, _ => .blocked (.disputed 45611)

/-- `Art. 456(1), (2^4)–(2^6), (3)` building tax reliefs active in 2026 (`D16`, `BL-03`, `BL-04`). -/
inductive BuildingRelief456 where
  | none
  | exemptArt456_1
  | apuseniOrDanubeDeltaDomicile    -- Art. 456(2^4): 50% reduction on domicile building (HG 323/1996 & HG 395/1996)
  | domicileSevereDisability        -- Art. 456(2^5): 50% reduction on domicile building
  | domicileAccentuatedDisability   -- Art. 456(2^6): 25% reduction on domicile building
  | greenhouseSilo (fy : Int)       -- Art. 456(3), (3^1): the reduction of `greenhouseBuildingTaxReduction`
deriving DecidableEq, Repr

/-- Exact 2026 `Art. 457(2)` unit taxable values (lei/sqm) for PF residential buildings (`Legea 239/2025`). -/
def unitValue457 (f : BuildingFabric) (allUtilities : Bool) : Rat :=
  match f, allUtilities with
  | .typeA, true  => 2677
  | .typeA, false => 1606
  | .typeB, true  =>  803
  | .typeB, false =>  535
  | .typeC, true  =>  535
  | .typeC, false =>  469
  | .typeD, true  =>  335
  | .typeD, false =>  201

/-- Room level multiplier (`Art. 457(2)`). -/
def roomFactor457 : RoomLevel → Rat
  | .ordinary              => 1
  | .basementAtticDwelling => 3 / 4
  | .basementAtticOther    => 1 / 2

/-- Gross floor surface in sqm (`Art. 457(4)–(5)`). -/
def surfaceSqm457 : FloorAreaInput → Rat
  | .builtSqm m2  => m2
  | .usefulSqm m2 => m2 * (14 / 10)

/-- `Art. 457(6^2)` major structural renovation completion-year update (`D02` fix):
    - Rejects negative before/after values or `renovationYear < builtYear` as `.conflict 45762 45762`
    - Blocks `major && before == 0` as `.disputed 45762` (cannot establish ≥ 50% value increase)
    - Updates completion year to `renovationYear` iff `major && before * 3 ≤ after * 2` (i.e. `after ≥ 1.5 * before`). -/
def evalEffectiveCompletionYear457 (builtYear renovationYear : Nat) (isMajorRenovation : Bool)
    (valueBefore valueAfter : Rat) : Verdict Nat :=
  if valueBefore < 0 || valueAfter < 0 || renovationYear < builtYear then
    .blocked (.conflict 45762 45762)
  else if isMajorRenovation && valueBefore == 0 then
    .blocked (.disputed 45762)
  else
    .value (if isMajorRenovation && valueBefore * 3 ≤ valueAfter * 2 then renovationYear else builtYear)

/-- `Art. 457(6^1)` building age multiplier restored for 2026 by `OUG 9/2026 Art. VII`:
    - `age > 100`: `25%` reduction (`3 / 4`)
    - `50 ≤ age ≤ 100`: `15%` reduction (`85 / 100`)
    - `age < 50`: `0%` reduction (`1`). -/
def ageMultiplier457 (refYear effCompletionYear : Nat) : Rat :=
  let age := refYear - effCompletionYear
  if age > 100 then 3 / 4
  else if age ≥ 50 then 85 / 100
  else 1

/-- Supporting-document timing for 2026 disability tax reductions (`Arts. 456(2^5)–(2^8)`,
    `464(2^5)–(2^8)`, `469(2^1)–(2^3)`, `OUG 9/2026 Art. VII pts. 2, 4, 5 & Art. XIII` as amended by
    `OUG 17/2026 Art. XVII`, `B6` & `I3` closure):
    - `.fullYearPriorDec31`: disability certificate/documents already valid on Dec 31 of the prior year ->
      full annual reduction (`50%` severe / `25%` accentuated, taxable fraction `1/2` / `3/4`).
    - `.filedInYear filingMonth validEndMonth`: first claimed in `filingMonth ∈ 1..12`, valid through
      `validEndMonth ∈ 1..12` -> relief starts on the 1st of the month following filing (`filingMonth + 1`),
      giving `max(0, validEndMonth - filingMonth)` eligible months out of `12`
      (`taxableFraction = 1 - reduction * (eligibleMonths / 12)`).
    - `.unfiled`: no qualifying documents filed -> `0` eligible months (`taxableFraction = 1`). -/
inductive DisabilityTiming where
  | fullYearPriorDec31
  | filedInYear (filingMonth validEndMonth : Nat)
  | unfiled
deriving DecidableEq, Repr

/-- Exact annual taxable multiplier `1 - baseReduction * (eligibleMonths / 12)` for `OUG 9/2026 Art. XIII`
    + `OUG 17/2026 Art. XVII` disability relief (`B6` & `I3` closure):
    - Omitting `timingOpt` (`none`) blocks cleanly with `.missing [.transitionalAct 45628]`.
    - Invalid months outside `1..12` block cleanly with `.conflict 45628 45628`. -/
def evalDisabilityTaxableMultiplier (baseReduction : Rat) (timingOpt : Option DisabilityTiming) : Verdict Rat :=
  match timingOpt with
  | none => .blocked (.missing [.transitionalAct 45628])
  | some .fullYearPriorDec31 => .value (1 - baseReduction)
  | some .unfiled => .value 1
  | some (.filedInYear filingMonth validEndMonth) =>
      if filingMonth == 0 || filingMonth > 12 || validEndMonth == 0 || validEndMonth > 12 then
        .blocked (.conflict 45628 45628)
      else if validEndMonth ≤ filingMonth then
        .value 1
      else
        let eligibleMonths : Nat := validEndMonth - filingMonth
        .value (1 - baseReduction * ((eligibleMonths : Rat) / 12))

/-- Full-year baseline `Art. 456(1), (2^4)–(2^6), (3)` multiplier (for disability reliefs with mid-year
    `OUG 9/2026` + `OUG 17/2026 Art. XVII` timing, use `evalBuildingReliefMult456`). A greenhouse relief
    keeps the blocker of its schedule for a fiscal year the schedule does not cover. -/
def reliefMultiplier456 : BuildingRelief456 → Verdict Rat
  | .none                          => .value 1
  | .exemptArt456_1                => .value 0
  | .apuseniOrDanubeDeltaDomicile  => .value (1 / 2)
  | .domicileSevereDisability      => .value (1 / 2)
  | .domicileAccentuatedDisability => .value (3 / 4)
  | .greenhouseSilo fy             =>
      (greenhouseBuildingTaxReduction.eval (ymd fy 1 1)).map fun reduction => 1 - reduction.toRat

/-- A greenhouse relief claimed for 2025 is before coverage instead of a multiplier of 1, and the 2027
    greenhouse is fully exempt. -/
theorem reliefMultiplier456_keeps_greenhouse_coverage :
    reliefMultiplier456 (.greenhouseSilo 2025) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    reliefMultiplier456 (.greenhouseSilo 2027) = .value 0 := by
  decide +kernel

/-- Timing-aware `Art. 456(1), (2^4)–(2^8), (3)` taxable multiplier (`B6` closure):
    requires explicit `disabilityTiming` whenever `relief` is `.domicileSevereDisability` or
    `.domicileAccentuatedDisability` (blocking cleanly if omitted!). A greenhouse relief claimed for another
    fiscal year than `taxYear` is blocked as `.conflict 456 456`: `Art. 456(3^1)` sets the reduction per year.
    An exemption of `Art. 456(1)` reads its `documents` (`withExemptionDocuments`). -/
def evalBuildingReliefMult456 (taxYear : Nat) (relief : BuildingRelief456)
    (disabilityTiming : Option DisabilityTiming := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  match relief with
  | .none                          => .value 1
  | .exemptArt456_1                => withExemptionDocuments taxYear documents (.value 0)
  | .apuseniOrDanubeDeltaDomicile  => .value (1 / 2)
  | .domicileSevereDisability      => evalDisabilityTaxableMultiplier (1 / 2) disabilityTiming
  | .domicileAccentuatedDisability => evalDisabilityTaxableMultiplier (1 / 4) disabilityTiming
  | .greenhouseSilo fy             =>
      if fy != (taxYear : Int) then .blocked (.conflict 456 456)
      else (greenhouseBuildingTaxReduction.eval (ymd fy 1 1)).map fun reduction => 1 - reduction.toRat

/-- Input for computing a PF residential building's `Art. 457` taxable base. -/
structure Building457Input where
  fabric           : BuildingFabric
  allUtilities     : Bool
  level            : RoomLevel := .ordinary
  floorArea        : FloorAreaInput
  zone             : LocalityZone
  rank             : LocalityRank
  refYear          : Nat := 2026
  effectiveYear    : Nat
  relief           : BuildingRelief456 := .none
  disabilityTiming : Option DisabilityTiming := none
  exemptionDocuments : ExemptionDocuments := {}
deriving DecidableEq, Repr

/-- Exact `Art. 457(2)–(6^1)` taxable base in lei for a fiscal year whose unit values are those of the Code
    (`evalCodeAmountsYear`), guarding negative area, `effectiveYear = 0`, and `effectiveYear > refYear`
    (`D02` fix!). -/
def evalResidentialBase457 (b : Building457Input) : Verdict Rat :=
  Core.Verdict.bind (evalCodeAmountsYear b.refYear) fun _ =>
    let m := surfaceSqm457 b.floorArea
    if m < 0 || b.effectiveYear == 0 || b.effectiveYear > b.refYear then
      .blocked (.conflict 457 457)
    else
      .value (m * unitValue457 b.fabric b.allUtilities *
              zoneCoeff457 b.zone b.rank *
              roomFactor457 b.level *
              ageMultiplier457 b.refYear b.effectiveYear)

/-- Exact (pre-rounding) `Art. 457` PF residential building tax in lei (given `base ≥ 0`,
    `relief`, `CouncilRate`, `refYear`, and `disabilityTiming`). Short-circuits `0%` exemptions without requiring
    council rates, blocks a year before `firstCoveredTaxYear`, enforces the rate floor (`D01` fix!),
    applies `OUG 9/2026` + `OUG 17/2026 Art. XVII` monthly disability proration (`B6` fix!), and adds the
    supplementary rate of the council for the year (`evalCouncilSupplement`). -/
def evalBuildingTaxResPFFromBaseExact (base : Rat) (relief : BuildingRelief456) (c : CouncilRate)
    (refYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if refYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else if base < 0 then .blocked (.conflict 457 457)
  else
    Core.Verdict.bind (evalBuildingReliefMult456 refYear relief disabilityTiming documents) fun mult =>
      if mult == 0 then .value 0
      else Core.Verdict.bind (validateBuildingRate true true c refYear) fun r =>
        Core.Verdict.bind (evalCouncilSupplement refYear councilSupplement) fun supplement =>
          .value (applyCouncilSupplement (base * r * mult) supplement)

/-- Whole-leu rounded (`HG 1/2016 pct. 11 lit. n)`, `B1` fix!) `Art. 457` PF residential building tax
    from an already computed `base ≥ 0`. -/
def evalBuildingTaxResPFFromBase (base : Rat) (relief : BuildingRelief456) (c : CouncilRate)
    (refYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind
    (evalBuildingTaxResPFFromBaseExact base relief c refYear disabilityTiming councilSupplement documents)
    fun exact => .value (roundHalfUpLei exact : Rat)

/-- Exact (pre-rounding) end-to-end `Art. 457` PF residential building tax from full `Building457Input`.
    An exemption of `Art. 456(1)` owes nothing in a covered year with its documents (`withExemptionDocuments`),
    before any amount of the year is read. -/
def evalBuildingTaxResPFExact (b : Building457Input) (c : CouncilRate)
    (councilSupplement : Option Rate := none) : Verdict Rat :=
  if b.refYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else if b.relief == .exemptArt456_1 then withExemptionDocuments b.refYear b.exemptionDocuments (.value 0)
  else Core.Verdict.bind (evalResidentialBase457 b) fun base =>
    evalBuildingTaxResPFFromBaseExact base b.relief c b.refYear b.disabilityTiming councilSupplement

/-- Whole-leu rounded (`B1` fix!) end-to-end `Art. 457` PF residential building tax from full `Building457Input`. -/
def evalBuildingTaxResPF (b : Building457Input) (c : CouncilRate)
    (councilSupplement : Option Rate := none) : Verdict Rat :=
  Core.Verdict.bind (evalBuildingTaxResPFExact b c councilSupplement) fun exact =>
    .value (roundHalfUpLei exact : Rat)

/-- `Art. 458(1)(a)–(c)` non-residential PF valuation evidence (`D03` fix). -/
inductive IndividualBasis458 where
  | unknown
  | noQualifyingBasis
  | appraisal (drawnYear : Nat) (filed : Delivery) (lei : Rat)
  | newBuild (completedYear : Nat) (finalWorksLei : Rat)
  | acquisition (acquiredYear : Nat) (deedLei rollLei : Option Rat)
deriving DecidableEq, Repr

/-- True iff `year` lies strictly in the 5 preceding years (`refYear - 5 ≤ year ≤ refYear - 1`). -/
def inPriorFiveYears (refYear year : Nat) : Bool :=
  decide (refYear - 5 ≤ year ∧ year < refYear)

/-- Resolve `Art. 458(1)(a)–(c)` qualifying basis for reference year `refYear` (default 2026):
    checks 5-year window, March 31 filing deadline for appraisals, and deed-or-roll fallback for acquisitions (`D03`). -/
def resolveIndividualBasis458 (refYear : Nat) : IndividualBasis458 → Verdict (Option Rat)
  | .unknown => .blocked (.disputed 4581)
  | .noQualifyingBasis => .value none
  | .appraisal y filing amount =>
      if !inPriorFiveYears refYear y then .value none
      else Core.Verdict.bind (evalTimely 4581 (ymd (refYear : Int) 3 31) filing) fun ok =>
        .value (if ok then some amount else none)
  | .newBuild y v =>
      .value (if inPriorFiveYears refYear y then some v else none)
  | .acquisition y deed roll =>
      if !inPriorFiveYears refYear y then .value none
      else Core.Verdict.bind (requireDisputedFact 4581 (deed.orElse (fun _ => roll))) fun v => .value (some v)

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
      | .exemptArt456_1 => withExemptionDocuments refYear documents (.value 0)
      | .greenhouseSilo fy => evalBuildingReliefMult456 refYear (.greenhouseSilo fy)
      | .apuseniOrDanubeDeltaDomicile | .domicileSevereDisability | .domicileAccentuatedDisability =>
          .blocked (.conflict 456 458)
    Core.Verdict.bind multV fun mult =>
      if mult == 0 then .value 0
      else
        Core.Verdict.bind (resolveIndividualBasis458 refYear basis) fun optVal =>
          match optVal with
          | some v =>
              if v < 0 then .blocked (.conflict 4581 4581)
              else Core.Verdict.bind (validateBuildingRate false true c refYear) fun r => .value (v * r * mult)
          | none =>
              if residentialFallback < 0 then .blocked (.conflict 457 4584)
              else
                Core.Verdict.bind (evalTimely 4584 (ymd ((refYear : Int) - 1) 10 31) notice) fun notified =>
                  if notified then .value (residentialFallback * rateNonResFallbackPF * mult)
                  else Core.Verdict.bind (validateBuildingRate false true c refYear) fun r => .value (residentialFallback * r * mult)

/-- Whole-leu rounded (`B1` fix!) `Art. 458(1)–(4)` PF non-residential building tax. -/
def evalBuildingTaxNonResPF (refYear : Nat) (basis : IndividualBasis458)
    (residentialFallback : Rat) (notice : Delivery) (c : CouncilRate)
    (relief : BuildingRelief456 := .none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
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

/-- Allocated `Art. 460(5)` PJ building taxable values as of prior Dec 31 (disjoint 3-way split, `D06`). -/
structure CorporateBasePJ where
  home         : Rat
  nonres       : Rat
  agricultural : Rat
deriving DecidableEq, Repr

/-- `Art. 460(6), (7), (7^1), (8)` revaluation / exemption status for a PJ building. -/
inductive UpdateStatusPJ where
  | unknown
  | current
  | stale
  | finalBankruptcy
  | exemptArt456_1
deriving DecidableEq, Repr

/-- `Art. 460(6)` revaluation currency check: a late appraisal filed after March 31 takes effect
    starting next year. `Art. 460(6)` was last amended on 24 December 2020, and a fiscal year before
    `instalmentsFirstCoveredYear`, the first year of the corpus, is before coverage. -/
def evalRevaluationStatusPJ (refYear : Nat) (priorEffectiveYear : Option Nat)
    (valuationRefYear : Nat) (filed : Delivery) : Verdict UpdateStatusPJ :=
  if (refYear : Int) < instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd instalmentsFirstCoveredYear 1 1))
  else
  let prevOk : Verdict Bool :=
    match priorEffectiveYear with
    | none => .value false
    | some old =>
        if old ≥ refYear then .blocked (.conflict 4606 4606)
        else .value (inPriorFiveYears refYear old)
  Core.Verdict.bind prevOk fun alreadyCurrent =>
    if alreadyCurrent then .value .current
    else if valuationRefYear == refYear - 1 then
      Core.Verdict.bind (evalTimely 4606 (ymd (refYear : Int) 3 31) filed) fun timelyFiled =>
        if timelyFiled then .value .current
        else Core.Verdict.bind (requireDisputedFact 4606 priorEffectiveYear) fun _ => .value .stale
    else
      Core.Verdict.bind (requireDisputedFact 4606 priorEffectiveYear) fun _ => .value .stale

/-- Shared `Art. 460(4)` & `HG 1/2016 Titlul IX pct. 11 lit. n)(ii)–(iii)` ordinary-rate component sum:
    when two or more ordinary-rate components are added under `Art. 460(4)`, retains the first two decimal
    places (`TitleIX_Rem_Gold.trunc2Decimals`) of each separately calculated component BEFORE addition
    (without intermediate whole-leu rounding). Single-component buildings preserve exact `h + n + a`. -/
def sumOrdinaryComponentsArt460 (h n a : Rat) : Rat :=
  if (h == 0 && a == 0) || (n == 0 && a == 0) || (h == 0 && n == 0) then
    h + n + a
  else
    TitleIX_Rem_Gold.trunc2Decimals h + TitleIX_Rem_Gold.trunc2Decimals n + TitleIX_Rem_Gold.trunc2Decimals a

/-- The first fiscal year without `Art. 460(1)` and `(4)`: `Legea nr. 239/2025 art. XII pct. 32` repeals them,
    and `art. XIII alin. (1) lit. c)`, in the wording of `OUG nr. 52/2026 art. III`, sets 1 January 2028. -/
def residentialCompanyRateLastYear : Nat := 2027

/-- Exact (pre-rounding) `Art. 460(1)–(8)` PJ building tax (`D05`, `D06`, `B2`, `BL-03` fixes):
    - Blocks a `refYear` before `TitleIX_Rem_Gold.storedTextFirstYear` as before coverage. `Art. 460(1)–(10)` were
      last amended on 25 July 2022 (`alin. (8), (9)`), so the stored wording governs 2025 too.
    - An exemption of `Art. 456(1)` owes nothing in any covered year (`Art. 460(7^1)`), from
      `exemptionDocumentsFirstYear` with its `documents` (`withExemptionDocuments`).
    - A residential share after `residentialCompanyRateLastYear` is blocked as `.unresolvedRef 4601`: the
      stored text of that year holds no rate for it.
    - Applies `Art. 456(3)`, `(3^1)` greenhouse/silo relief (`greenhouseBuildingTaxReduction` on `b.agricultural`, while rooms
      used for other economic activities `b.nonres` / `b.home` remain taxable per verbatim `Art. 456(3)`, `BL-03` fix!).
    - 3-way `CorporateBasePJ` (`home`, `nonres`, `agricultural`) with zero-component short-circuit (`D06`)
    - `.exemptArt456_1` -> `0` (`Art. 460(7^1)`)
    - `.finalBankruptcy` -> normal `Art. 460(1)/(2)/(3)` rates (`Art. 460(7)`)
    - `.stale` + timely Oct 31 notice -> `5%` penalty on taxable components (`Art. 460(8)`)
    - `.stale` + NOT notified by Oct 31:
      - If `b.agricultural > 0` (and not exempt under `Art. 456(3)`): **`.blocked (.disputed 46008)`**
        surfacing the verbatim textual omission in `Art. 460(8)` last sentence (`D05` Gold arbitration!).
      - Otherwise: normal `Art. 460(1)/(2)` rates! -/
def evalBuildingTaxPJExact (refYear : Nat) (b : CorporateBasePJ) (status : UpdateStatusPJ)
    (notice : Delivery) (homeRate businessRate : CouncilRate)
    (relief : BuildingRelief456 := .none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if refYear < TitleIX_Rem_Gold.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd TitleIX_Rem_Gold.storedTextFirstYear 1 1))
  else if b.home < 0 || b.nonres < 0 || b.agricultural < 0 then .blocked (.conflict 460 460)
  else if relief == .exemptArt456_1 || status == .exemptArt456_1 then
    withExemptionDocuments refYear documents (.value 0)
  else if residentialCompanyRateLastYear < refYear && 0 < b.home then .blocked (.unresolvedRef 4601)
  else
    let agriMultV : Verdict (Option Rat) := match relief with
      | .none => .value (some 1)
      | .exemptArt456_1 => .value none
      | .greenhouseSilo fy => Core.Verdict.bind (evalBuildingReliefMult456 refYear (.greenhouseSilo fy)) fun m => .value (some m)
      | .apuseniOrDanubeDeltaDomicile | .domicileSevereDisability | .domicileAccentuatedDisability =>
          .blocked (.conflict 456 460)
    Core.Verdict.bind agriMultV fun agriMultOpt =>
      match agriMultOpt with
      | none => .value 0
      | some agriMult =>
          let effAgri := b.agricultural * agriMult
          if b.home == 0 && b.nonres == 0 && effAgri == 0 then .value 0
          else match status with
          | .exemptArt456_1 => .value 0
          | .unknown => .blocked (.disputed 4606)
          | .stale =>
              Core.Verdict.bind (evalTimely 4608 (ymd ((refYear : Int) - 1) 10 31) notice) fun notified =>
                if notified then
                  .value ((b.home + b.nonres + effAgri) * ratePenaltyPJ5Pct)
                else if effAgri > 0 then
                  -- D05 Gold arbitration: verbatim Art. 460(8) last sentence omits alin. (3) agricultural 0.4%!
                  .blocked (.disputed 46008)
                else
                  let hV :=
                    if b.home == 0 then .value (0 : Rat)
                    else Core.Verdict.bind (validateBuildingRate true false homeRate refYear) fun r => .value (b.home * r)
                  Core.Verdict.bind hV fun h =>
                    let nV :=
                      if b.nonres == 0 then .value (0 : Rat)
                      else Core.Verdict.bind (validateBuildingRate false false businessRate refYear) fun r => .value (b.nonres * r)
                    Core.Verdict.bind nV fun n => .value (sumOrdinaryComponentsArt460 h n 0)
          | .current | .finalBankruptcy =>
              let hV :=
                if b.home == 0 then .value (0 : Rat)
                else Core.Verdict.bind (validateBuildingRate true false homeRate refYear) fun r => .value (b.home * r)
              Core.Verdict.bind hV fun h =>
                let nV :=
                  if b.nonres == 0 then .value (0 : Rat)
                  else Core.Verdict.bind (validateBuildingRate false false businessRate refYear) fun r => .value (b.nonres * r)
                Core.Verdict.bind nV fun n => .value (sumOrdinaryComponentsArt460 h n (effAgri * rateAgriPJ))

/-- Whole-leu rounded (`B1` fix!) `Art. 460(1)–(8)` PJ building tax. -/
def evalBuildingTaxPJ (refYear : Nat) (b : CorporateBasePJ) (status : UpdateStatusPJ)
    (notice : Delivery) (homeRate businessRate : CouncilRate)
    (relief : BuildingRelief456 := .none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  Core.Verdict.bind (evalBuildingTaxPJExact refYear b status notice homeRate businessRate relief documents)
    fun exact =>
    .value (roundHalfUpLei exact : Rat)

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
def intravilanConstrBand465_2 (z : LocalityZone) (r : LocalityRank) : Nat × Nat :=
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
def intravilanOtherUnitTax465_4 (cat : LandUseCategory) (z : LocalityZone) : Option Nat :=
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
def extravilanBand465_7 : LandUseCategory → Nat × Nat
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
  | intravilanConstruction (cell : Option IndexedCell465_2)
  | intravilanOther (pjHasAgriCharter : Bool) (pjHasAgriRevExp : Option Bool)
  | extravilan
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
def reliefMultiplier464 : LandRelief464 → Rat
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
    - `intravilanConstruction`: validates indexed `Art. 491(1)` cell (including `indexedLow ≥ statutoryBand.1` and
      `indexedHigh ≥ statutoryBand.2`, `BL-07` fix) and applies `indexedHigh` when `indexedIn2025 = false` (`D07`)
    - `intravilanOther`: if `pjHasAgriCharter = true`, requires `pjHasAgriRevExp : Option Bool`
      (blocking `.disputed 4656` if unknown, `D08`), switching to `Art. 465(7)` iff `some true`
    - `extravilan`: `hectares * councilRate * zoneCoeff457 zone rank`. -/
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
      if landRelief == .exemptArt464_1 then withExemptionDocuments taxYear documents (.value 0)
      else evalLandReliefMult464 landRelief disabilityTiming
    Core.Verdict.bind multV fun mult =>
      if mult == 0 then .value 0
      else
        Core.Verdict.bind (requireDisputedFact 46571 religiousNonEconomic) fun isRelig =>
          if isRelig then .value 0
          else
            let baseV : Verdict Rat := match regime with
              | .intravilanConstruction cellOpt =>
                  if cat != .construction then .blocked (.conflict 4652 4653)
                  else
                    Core.Verdict.bind (requireDisputedFact 4911 cellOpt) fun c =>
                      if c.zone != z || c.rank != r || c.statutoryBand != intravilanConstrBand465_2 z r ||
                         c.indexedHigh < c.indexedLow || c.indexedLow == 0 ||
                         c.indexedLow < c.statutoryBand.1 || c.indexedHigh < c.statutoryBand.2 then
                        .blocked (.conflict 4652 4911)
                      else
                        let rateV :=
                          if c.indexedIn2025 then requireInBand 4652 (c.indexedLow : Rat) (c.indexedHigh : Rat) c.chosenRate
                          else .value (c.indexedHigh : Rat)
                        Core.Verdict.bind rateV fun rate => .value (hectares * rate)
              | .intravilanOther agriCharter agriBooks =>
                  if cat == .construction then .blocked (.conflict 4653 4652)
                  else
                    let useExtraV :=
                      if agriCharter then requireDisputedFact 4656 agriBooks else .value false
                    Core.Verdict.bind useExtraV fun useExtra =>
                      if !useExtra then
                        Core.Verdict.bind (requireDisputedFact 4654 (intravilanOtherUnitTax465_4 cat z)) fun unit =>
                          .value (hectares * (unit : Rat) * rankCoeff465_5 r)
                      else
                        let (lo, hi) := extravilanBand465_7 cat
                        Core.Verdict.bind (requireInBand 4657 (lo : Rat) (hi : Rat) extraCouncilLeiHa) fun rate =>
                          .value (hectares * rate * zoneCoeff457 z r)
              | .extravilan =>
                  let (lo, hi) := extravilanBand465_7 cat
                  Core.Verdict.bind (requireInBand 4657 (lo : Rat) (hi : Rat) extraCouncilLeiHa) fun rate =>
                    .value (hectares * rate * zoneCoeff457 z r)
            Core.Verdict.bind baseV fun base =>
              Core.Verdict.bind (evalCouncilSupplement taxYear councilSupplement) fun supplement =>
                .value (applyCouncilSupplement (base * mult) supplement)

/-- Whole-leu rounded (`HG 1/2016 pct. 11 lit. n)`, `B1` fix!) `Art. 465` + `Art. 491(1)` land tax. -/
def evalLandTax (hectares : Rat) (z : LocalityZone) (r : LocalityRank)
    (cat : LandUseCategory) (regime : LandRegime)
    (extraCouncilLeiHa : Option Rat) (religiousNonEconomic : Option Bool)
    (landRelief : LandRelief464 := .none) (taxYear : Nat := 2026)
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
def vehicleDisabilityMult469 (relief : VehicleDisabilityRelief) (cc : Nat) : Rat :=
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
    `Art. 469(1)` owes nothing, from `exemptionDocumentsFirstYear` with its `documents` (`withExemptionDocuments`). -/
def evalMotorVehicleTaxExact (kind : EngineClass) (ccOpt : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) (disability : VehicleDisabilityRelief := .none)
    (taxYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) (documents : ExemptionDocuments := {}) : Verdict Rat :=
  if taxYear < firstCoveredTaxYear then .blocked (.beforeCoverage firstCoveredDay)
  else
    let tableV : Verdict Rat :=
      if exempt469 == some true then withExemptionDocuments taxYear documents (.value 0)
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
    Opus `N2`: `600 cmc` Euro 6 = `49.5 + 24.75 = 74.25 -> 74`, never double-rounded to `75`). -/
def evalMotorcycleWithSidecarTaxFromSpec (ccOpt : Option Nat) (prop : Propulsion)
    (exempt469 : Option Bool) (disability : VehicleDisabilityRelief := .none)
    (taxYear : Nat := 2026) (disabilityTiming : Option DisabilityTiming := none)
    (councilSupplement : Option Rate := none) : Verdict Rat :=
  evalMotorcycleWithSidecarTax
    (evalMotorVehicleTaxExact .motorcycleTricycleQuad ccOpt prop exempt469 disability taxYear disabilityTiming
      councilSupplement)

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
    - If `taxYear` is before `TitleIX_Rem_Gold.storedTextFirstYear` -> blocked as before coverage. `Art. 470(7)`
      keeps its wording of 1 January 2016, so 2025 computes.
    - If `partOfArt470_6Combination = true` -> `.blocked (.outOfScope 4706)` (governed by `Art. 470(6)`, not `(7)`).
    - If `indexed2026Amount = none` -> `.blocked (.missing [.historicalText 491 1])` (never silently returns
      unindexed 2016 base `9 lei` as the tax of the year!).
    - If `indexed2026Amount = some amt`: validates `amt ≥ base2016` (else `.blocked (.conflict 4707 4911)`)
      and returns whole-leu `roundHalfUpLei amt`. -/
def evalTrailerTax470_7 (mtmaKg : Nat) (taxYear : Nat := 2026)
    (indexed2026Amount : Option Rat := none)
    (partOfArt470_6Combination : Bool := false) : Verdict Rat :=
  if taxYear < TitleIX_Rem_Gold.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd TitleIX_Rem_Gold.storedTextFirstYear 1 1))
  else if partOfArt470_6Combination then .blocked (.outOfScope 4706)
  else
    Core.Verdict.bind (trailerBase2016_470_7 mtmaKg) fun base2016 =>
      match indexed2026Amount with
      | none => .blocked (.missing [.historicalText 491 1])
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
def evalSameYearVehicleSale2026 (acquired registered sold : Day) (annualTax : Rat) : Verdict Due :=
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
  | foreignEntity (hasRomanianPE : Bool)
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
    - Requires `localStatus : Option LocalBuildingStatusX` (blocking `.disputed 49814` if `none`!)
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
        Core.Verdict.bind (requireDisputedFact 49814 a.localStatus) fun st =>
          match st with
          | .buildingTaxDue | .buildingExempt => .value 0
          | .outsideBuildingTax =>
              match a.basis with
              | .own grossOpt depOpt =>
                  Core.Verdict.bind (requireDisputedFact 49812 grossOpt) fun gross =>
                    Core.Verdict.bind (requireDisputedFact 49812 depOpt) fun dep =>
                      if dep < 0 || gross < dep then .blocked (.conflict 4981 49812)
                      else .value ((gross - dep) * rateTitleXOwn)
              | .publicRight contractOpt =>
                  Core.Verdict.bind (requireDisputedFact 4981 contractOpt) fun v =>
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

/-- The last fiscal year of the construction tax: `OUG nr. 89/2025 art. I pct. 52` repeals Title X "începând
    cu anul 2027/anul fiscal modificat care începe în anul 2027". -/
def constructionTaxLastYear : Nat := 2026

/-- Exact Title X assessment & payment schedule (`Arts. 496–499`, `OUG 21/2025`, `D18` & `VX-F5` fixes!):
    - `startYear` before `constructionTaxFirstCoveredYear`: blocked as before coverage
    - `startYear` after `constructionTaxLastYear`: `.value none`, no construction tax is owed
    - `!inScope496 person`: `.value none`
    - `newEntity d`: 30th day = `d + 29`; if `d + 29 ≥ stop`, `.value none` (0 tax); else prorated `(stop - d) / 365`, due 25th of month 13
    - `ceasing d`: prorated `(d - start + 1) / 365`, due on `d`, `rectifies := filing < d`
    - `ongoing`: observed on `start - 1`, filing 25th of month 5, equal halves end of month 6 & end of month 10
    - `Art. 499(4^1)` dual gate: 10% bonificatie iff BOTH `declarationDay ≤ latest` AND `paidInFullDay ≤ latest`! -/
def evalConstructionBill (p : TaxPeriodX) (person : TaxpayerKindX) (life : EntityLifeX)
    (invOpt : Option InventoryX) (advance : Option EarlySettlementX) :
    Verdict (Option ConstructionBillX) :=
  if p.startYear < constructionTaxFirstCoveredYear then
    .blocked (.beforeCoverage (ymd constructionTaxFirstCoveredYear 1 1))
  else if constructionTaxLastYear < p.startYear then .value none
  else if !inScope496 person then .value none
  else
    let start  := monthDayX p 0 (some 1)
    let stop   := monthDayX p 12 (some 1)
    let filing := monthDayX p 4 (some 25)
    let lifeParams : Verdict (Option (Day × Rat × Day × Bool × Bool)) :=
      match life with
      | .ongoing =>
          .value (some (start - 1, 1, filing, false, false))
      | .ceasing d =>
          if d < start || stop ≤ d then .blocked (.conflict 49821 4993)
          else .value (some (start - 1, ((d - start + 1 : Int) : Rat) / 365, d, decide (filing < d), true))
      | .newEntity d =>
          if d < start || stop ≤ d then .blocked (.conflict 49822 4994)
          else
            let obs := d + 29
            if stop ≤ obs then .value none
            else .value (some (obs, ((stop - d : Int) : Rat) / 365, monthDayX p 12 (some 25), false, true))
    Core.Verdict.bind lifeParams fun optParams =>
      match optParams with
      | none => .value none
      | some (obs, fraction, deadline, rectifies, isSpecial) =>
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
                      let (earliest, latest) := match life with
                        | .newEntity _ => (obs, filing)
                        | .ceasing d   => (start, min d filing)
                        | .ongoing     => (start, filing)
                      if a.declarationDay < earliest || a.paidInFullDay < earliest then
                        .blocked (.conflict 49941 4981)
                      else
                        .value (decide (a.declarationDay ≤ latest ∧ a.paidInFullDay ≤ latest))
                Core.Verdict.bind prepaidV fun prepaid =>
                  let discount := if prepaid then tax * rateTitleXBonificatie else 0
                  let dues :=
                    if isSpecial then [Due.mk deadline (tax - discount)]
                    else if prepaid then [Due.mk filing (tax - discount)]
                    else
                      -- CPF 75, CPC 181(2): Saturday 31 October 2026 rolls to Monday.
                      let statutory := monthDayX p 9 none
                      let effective := if statutory == ymd 2026 10 31 then ymd 2026 11 2 else statutory
                      [Due.mk (monthDayX p 5 none) (tax / 2), Due.mk effective (tax / 2)]
                  .value (some (ConstructionBillX.mk tax discount deadline dues rectifies))

/-!
## 7. Universal Mathematical Properties (Zero Mathlib, Kernel-Checked)
-/

/-- **U01 (`Art. 457(6^1)`)**: Building age multiplier lies in `[3/4, 1]` for all years. -/
theorem ageMultiplier457_bounds (refYear effYear : Nat) :
    (3 / 4 : Rat) ≤ ageMultiplier457 refYear effYear ∧ ageMultiplier457 refYear effYear ≤ 1 := by
  unfold ageMultiplier457
  by_cases h1 : refYear - effYear > 100
  · simp [h1]; decide +kernel
  · by_cases h2 : refYear - effYear ≥ 50
    · simp [h1, h2]; decide +kernel
    · simp [h1, h2]; decide +kernel

/-- **U02 (`Art. 457(2)-(6^1)`)**: For every valid 2026 residential building (`refYear = 2026`, `area ≥ 0`,
    `0 < effYear ≤ 2026`), `evalResidentialBase457` produces a non-negative taxable value. -/
theorem residentialBase457_nonneg (b : Building457Input)
    (hy2026 : b.refYear = 2026)
    (harea : 0 ≤ surfaceSqm457 b.floorArea)
    (hy0 : 0 < b.effectiveYear) (hy : b.effectiveYear ≤ b.refYear) :
    ∃ v : Rat, evalResidentialBase457 b = .value v ∧ 0 ≤ v := by
  have hna : ¬(surfaceSqm457 b.floorArea < 0) := Rat.not_lt.mpr harea
  have hne0 : (b.effectiveYear == 0) = false := beq_false_of_ne (by omega)
  have hu : 0 ≤ unitValue457 b.fabric b.allUtilities := by cases b.fabric <;> cases b.allUtilities <;> decide +kernel
  have hzc : 0 ≤ zoneCoeff457 b.zone b.rank :=
    Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 90 / 100) (zoneCoeff457_bounds b.zone b.rank).1
  have hrf : 0 ≤ roomFactor457 b.level := by cases b.level <;> decide +kernel
  have ham : 0 ≤ ageMultiplier457 b.refYear b.effectiveYear :=
    Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 3 / 4) (ageMultiplier457_bounds b.refYear b.effectiveYear).1
  refine ⟨_, ?_, Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg harea hu) hzc) hrf) ham⟩
  unfold evalResidentialBase457
  have hng26 : ¬(b.effectiveYear > 2026) := by omega
  simp [hy2026, first_covered_year_keeps_code_amounts, Core.Verdict.bind, hna, hne0, hng26]

/-- **U03 (`Art. 460(8)` vs `Art. 460(2)`)**: For any positive non-residential PJ building value `v > 0`
    and any valid normal non-res rate `r ∈ [0.2%, 1.3%]`, the notified 5% penalty strictly exceeds normal
    exact tax (`evalBuildingTaxPJExact`). -/
theorem art460_5pct_penalty_strictly_exceeds_normal (v r : Rat)
    (hv : 0 < v) (hlo : rateNonResMin ≤ r) (hhi : r ≤ rateNonResMax) :
    ∃ pen norm : Rat,
      evalBuildingTaxPJExact 2026 ⟨0, v, 0⟩ .stale (.onDay (ymd 2025 10 31)) ⟨none, none⟩ ⟨some r, none⟩ = .value pen ∧
      evalBuildingTaxPJExact 2026 ⟨0, v, 0⟩ .current .unknown ⟨none, none⟩ ⟨some r, none⟩ = .value norm ∧
      norm < pen := by
  have hv0 : 0 ≤ v := Rat.le_of_lt hv
  have hnv : ¬(v < 0) := Rat.not_lt.mpr hv0
  have hvne0 : (v == 0) = false := beq_false_of_ne (fun h => by rw [h] at hv; exact Rat.lt_irrefl hv)
  have hnlo : ¬(r < rateNonResMin) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateNonResMax < r) := Rat.not_lt.mpr hhi
  have hlt : r < ratePenaltyPJ5Pct := by
    have h13 : rateNonResMax < ratePenaltyPJ5Pct := by decide +kernel
    grind
  refine ⟨(0 + v + 0 * 1) * ratePenaltyPJ5Pct, 0 + v * r + 0 * 1 * rateAgriPJ, ?_, ?_, ?_⟩
  · unfold evalBuildingTaxPJExact evalTimely
    simp [Core.Verdict.bind, hnv, hvne0, TitleIX_Rem_Gold.storedTextFirstYear, residentialCompanyRateLastYear]
  · have hfloor : ¬ (companyRateFloorFirstDay ≤ ymd 2026 1 1) := by decide +kernel
    unfold evalBuildingTaxPJExact validateBuildingRate requireInBand sumOrdinaryComponentsArt460
    simp [Core.Verdict.bind, hnv, hvne0, hnlo, hnhi, TitleIX_Rem_Gold.storedTextFirstYear, residentialCompanyRateLastYear,
      hfloor]
  · have hmul : v * r < v * ratePenaltyPJ5Pct := by
      rw [Rat.mul_comm v r, Rat.mul_comm v ratePenaltyPJ5Pct]
      exact Rat.mul_lt_mul_of_pos_right hlt hv
    grind

/-- Helper: `roundHalfUpLei q ≥ 0` whenever `q ≥ 0`. -/
theorem roundHalfUpLei_nonneg (q : Rat) (hq : 0 ≤ q) : 0 ≤ roundHalfUpLei q := by
  unfold roundHalfUpLei roundHalfUpPosLei
  simp [hq]
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hden : (0 : Int) < (q.den : Int) := by
    have := q.den_nz
    omega
  have hdiv : 0 ≤ q.num / (q.den : Int) := Int.ediv_nonneg hnum (Int.le_of_lt hden)
  split <;> omega

/-- Helper: `floorNonNegLei q` is non-negative and never exceeds `q` for `q ≥ 0`. -/
theorem floorNonNegLei_bounds (q : Rat) (hq : 0 ≤ q) :
    0 ≤ floorNonNegLei q ∧ (floorNonNegLei q : Rat) ≤ q :=
  ⟨Rat.le_floor_iff.mpr hq, Rat.floor_le q⟩

/-- **U04a (`HG 1/2016 pct. 11 lit. n) (v)`, Opus `N1`)**: for any `taxLei ≥ 0` and statutory council rate
    `r ∈ [0, 10%]`, `bonificatieLei` is ALWAYS non-negative and NEVER exceeds the statutory `10%` cap
    `taxLei * (10 / 100)`! -/
theorem bonificatieLei_bounds (taxLei : Int) (r : Rat)
    (ht : 0 ≤ taxLei) (hr : 0 ≤ r) (hr10 : r ≤ rateMaxBonificatieTitleIX) :
    0 ≤ bonificatieLei taxLei r ∧ (bonificatieLei taxLei r : Rat) ≤ (taxLei : Rat) * rateMaxBonificatieTitleIX := by
  unfold bonificatieLei
  have ht' : (0 : Rat) ≤ (taxLei : Rat) := by exact_mod_cast ht
  have h10 : (0 : Rat) ≤ rateMaxBonificatieTitleIX := Rat.le_trans hr hr10
  by_cases hc : taxLei ≤ 0 || r ≤ 0
  · simp [hc]
    exact Rat.mul_nonneg ht' h10
  · simp [hc]
    have hexact : 0 ≤ (taxLei : Rat) * r := Rat.mul_nonneg ht' hr
    have hcap : (taxLei : Rat) * r ≤ (taxLei : Rat) * rateMaxBonificatieTitleIX := by
      rw [Rat.mul_comm _ r, Rat.mul_comm _ rateMaxBonificatieTitleIX]
      exact Rat.mul_le_mul_of_nonneg_right hr10 ht'
    split
    · have hfl := floorNonNegLei_bounds ((taxLei : Rat) * r) hexact
      exact ⟨hfl.1, Rat.le_trans hfl.2 hcap⟩
    · next hnot =>
      exact ⟨roundHalfUpLei_nonneg _ hexact, Rat.not_lt.mp hnot⟩

/-- **U04 (`Arts. 462, 467, 472`, `HG 1/2016 pct. 11 lit. n) (v)`, `B1` & Opus `N1` fix)**: Whole-leu payment schedule conservation:
    - Without advance bonificatie, the sum of whole-leu instalments ALWAYS equals `roundHalfUpLei annual`
      (both for `≤ 50 lei` single payment and `> 50 lei` `(n+1)/2 + n/2` split!).
    - With advance bonificatie `r ∈ [0, 10%]`, single March 31 payment equals `taxLei - bonificatieLei taxLei r`,
      where `0 ≤ bonificatieLei taxLei r ≤ taxLei * 10%`! -/
theorem titleIX_instalments_sum_conservation :
    (∀ (fy : Int) (first second : Day) (annual : Rat), 0 ≤ annual →
      ∃ dues, titleIXInstalmentSchedule fy first second annual none none = .value dues ∧
        (dues.foldl (fun acc d => acc + d.lei) 0) = (roundHalfUpLei annual : Rat)) ∧
    (∀ (fy : Int) (first second : Day) (annual r : Rat) (paid : Day),
      0 ≤ annual → ymd fy 1 1 ≤ paid → paid ≤ first →
      0 ≤ r → r ≤ rateMaxBonificatieTitleIX →
      let taxLei := roundHalfUpLei annual
      let bonif := bonificatieLei taxLei r
      titleIXInstalmentSchedule fy first second annual (some paid) (some r) =
        .value [Due.mk first ((taxLei - bonif : Int) : Rat)] ∧
      0 ≤ bonif ∧ (bonif : Rat) ≤ (taxLei : Rat) * rateMaxBonificatieTitleIX) := by
  constructor
  · intro fy first second annual h0
    have hnt : ¬(annual < 0) := Rat.not_lt.mpr h0
    have htax0 : 0 ≤ roundHalfUpLei annual := roundHalfUpLei_nonneg annual h0
    unfold titleIXInstalmentSchedule
    by_cases h50 : roundHalfUpLei annual ≤ 50
    · refine ⟨[Due.mk first (roundHalfUpLei annual : Rat)], ?_, by simp; grind⟩
      simp [hnt, h50]
    · refine ⟨[Due.mk first (((roundHalfUpLei annual + 1) / 2 : Int) : Rat),
               Due.mk second ((roundHalfUpLei annual / 2 : Int) : Rat)], ?_, ?_⟩
      · simp [hnt, h50]
      · simp
        have hsplit : (roundHalfUpLei annual + 1) / 2 + roundHalfUpLei annual / 2 =
            roundHalfUpLei annual := by omega
        have hcast : (((roundHalfUpLei annual + 1) / 2 : Int) : Rat) +
            ((roundHalfUpLei annual / 2 : Int) : Rat) =
            (((roundHalfUpLei annual + 1) / 2 + roundHalfUpLei annual / 2 : Int) : Rat) := by
          grind
        rw [Rat.zero_add, hcast, hsplit]
  · intro fy first second annual r paid h0 hp1 hp2 hr0 hr10
    have hnt : ¬(annual < 0) := Rat.not_lt.mpr h0
    have hnp1 : ¬(paid < ymd fy 1 1) := Int.not_lt.mpr hp1
    have hnr0 : ¬(r < 0) := Rat.not_lt.mpr hr0
    have hnr10 : ¬(rateMaxBonificatieTitleIX < r) := Rat.not_lt.mpr hr10
    have htax0 : 0 ≤ roundHalfUpLei annual := roundHalfUpLei_nonneg annual h0
    have hbon := bonificatieLei_bounds (roundHalfUpLei annual) r htax0 hr0 hr10
    refine ⟨?_, hbon.1, hbon.2⟩
    unfold titleIXInstalmentSchedule Core.Verdict.bind requireInBand
    simp [hnt, hnp1, hp2, hnr0, hnr10]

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
  · unfold evalConstructionAssetTax liableParty496 requireDisputedFact rateTitleXOwn
    simp [Core.Verdict.bind, hnd, hngd]
  · unfold evalConstructionAssetTax liableParty496 requireDisputedFact rateTitleXPublic
    simp [Core.Verdict.bind, hnc]

/-!
## 8. Kernel-Checked Regression Proofs for All 18 `TitleIX_X_Equiv` Divergences (`D01`–`D18`)
-/

private def sampleApt : Building457Input :=
  { fabric := .typeA, allUtilities := true, floorArea := .builtSqm 100,
    zone := .zoneA, rank := .rank0, refYear := 2026, effectiveYear := 2000 }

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
theorem reg_D01_to_D04_pf_building_fixes :
    -- D01
    evalBuildingTaxResPF sampleApt ⟨some (10 / 10000), none⟩ = .blocked (.disputed 4571) ∧
    evalBuildingTaxResPF sampleApt ⟨some (8 / 10000), some (9 / 10000)⟩ = .blocked (.conflict 4571 2025) ∧
    evalBuildingTaxNonResPF 2026 (.newBuild 2025 100000) 696020 .unknown ⟨some (50 / 10000), none⟩ =
      .blocked (.disputed 4581) ∧
    -- D02
    evalResidentialBase457 { sampleApt with effectiveYear := 2027 } = .blocked (.conflict 457 457) ∧
    evalResidentialBase457 { sampleApt with effectiveYear := 0 } = .blocked (.conflict 457 457) ∧
    evalEffectiveCompletionYear457 2000 2020 true 0 100000 = .blocked (.disputed 45762) ∧
    evalEffectiveCompletionYear457 1900 2025 true 200 300 = .value 2025 ∧
    -- D03
    evalBuildingTaxNonResPF 2026 (.appraisal 2025 apr01 200000) 100000 oct31Delivery (fixedCouncilRate (50 / 10000)) =
      .value 2000 ∧
    evalBuildingTaxNonResPF 2026 (.appraisal 2020 mar31Delivery 200000) 100000 oct31Delivery noCouncilRate =
      .value 2000 ∧
    evalBuildingTaxNonResPF 2026 (.acquisition 2023 none (some 90000)) 100000 .unknown (fixedCouncilRate (50 / 10000)) =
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
theorem reg_D05_to_D06_pj_building_fixes :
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
theorem reg_D07_to_D09_land_tax_fixes :
    let cell : IndexedCell465_2 := ⟨.zoneD, .rankV, (142, 356), 160, 400, true, some 380⟩
    -- D07
    evalLandTax 1 .zoneD .rankV .construction (.intravilanConstruction (some cell)) none (some false) = .value 380 ∧
    evalLandTax 1 .zoneD .rankV .construction
      (.intravilanConstruction (some { cell with indexedIn2025 := false, chosenRate := none })) none (some false) =
      .value 400 ∧
    -- D08
    evalLandTax 1 .zoneA .rank0 .arable (.intravilanOther true none) (some 120) (some false) =
      .blocked (.disputed 4656) ∧
    evalLandTax (1 / 2) .zoneB .rankI .orchard (.intravilanOther true (some true)) (some 150) (some false) =
      .value 180 ∧
    -- D09
    evalLandTax 1 .zoneB .rankI .orchard .extravilan (some 150) none = .blocked (.disputed 46571) ∧
    evalLandTax 1 .zoneB .rankI .orchard .extravilan none (some true) = .value 0 := by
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
theorem reg_D10_to_D16_vehicle_and_relief_fixes :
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
    evalMotorcycleWithSidecarTaxFromSpec (some 600) (.combustion (some .euro6)) (some false) =
      .value 74 ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some (1 / 2))
      (evalSidecarStandaloneTaxExact (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false))) =
      .value 12 ∧
    evalSidecarStandaloneTaxExact (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false)) =
      .value (99 / 4) ∧
    evalMotorcycleWithSidecarTaxExact (evalMotorVehicleTaxExact .motorcycleTricycleQuad (some 600) (.combustion (some .euro6)) (some false)) =
      .value (297 / 4) ∧
    -- D15
    evalSameYearVehicleSale2026 (ymd 2026 1 15) (ymd 2026 1 20) (ymd 2026 2 10) 132 =
      .blocked (.beforeCoverage (ymd 2026 2 25)) ∧
    evalSameYearVehicleSale2026 (ymd 2026 12 15) (ymd 2026 12 20) (ymd 2027 1 10) 132 = .blocked (.outOfScope 471101) ∧
    evalSameYearVehicleSale2026 (ymd 2027 1 15) (ymd 2027 1 20) (ymd 2027 2 25) 132 = .value (Due.mk (ymd 2027 2 25) 132) ∧
    evalSameYearVehicleSale2026 (ymd 2026 3 10) (ymd 2026 3 5) (ymd 2026 4 1) 132 = .blocked (.conflict 4711 471101) ∧
    evalSameYearVehicleSale2026 (ymd 2026 1 15) (ymd 2026 1 20) (ymd 2026 2 25) 132 = .value (Due.mk (ymd 2026 2 25) 132) ∧
    -- D16
    evalBuildingTaxResPF { sampleApt with relief := .domicileSevereDisability, disabilityTiming := some .fullYearPriorDec31 } (fixedCouncilRate (10 / 10000)) = .value 348 ∧
    evalBuildingTaxResPF { sampleApt with relief := .greenhouseSilo 2026 } noCouncilRate = .value 0 ∧
    evalMotorVehicleTax .car (some 1999) (.combustion (some .euro6)) (some false) .severe 2026 (some .fullYearPriorDec31) = .value 126 ∧
    evalMotorVehicleTax .car (some 2000) (.combustion (some .euro6)) (some false) .severe = .value 251 ∧
    evalMotorVehicleTax .car none .electric (some false) = .value 40 ∧
    evalTrailerTax470_7 3500 2026 (some 78) = .value 78 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 10) 1000 2 = 1600 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 11) 1000 2 = 1000 ∧
    applyArt489Surcharge 1000 (50 / 100) 2 = .value 4500 := by
  decide +kernel

/-- **R17–R18 (`D17`–`D18`)**: Title X construction tax fixes:
    - `D17`: `dep > gross` blocks `.conflict 4981 49812`; unknown Title IX status blocks `.disputed 49814`.
    - `D18` & `VX-F5`: `2027` owes no construction tax (`OUG nr. 89/2025 art. I pct. 52`), `2024` is before coverage;
      dual May 25 gate rejects May 26 declaration; new entity on `2026-12-03` returns `.value none`;
      modified FY July 1 uses `Nov 25 / Dec 31 / Apr 30`! -/
theorem reg_D17_to_D18_titleX_fixes :
    let aOwn : ConstructionAssetX :=
      ⟨1, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .own (some 1000000) (some 200000)⟩
    let aPub : ConstructionAssetX :=
      ⟨2, .ordinary, true, .romanianLandOrInland, some .outsideBuildingTax, .publicRight (some 800000)⟩
    let inv26 : Option InventoryX := some ⟨ymd 2025 12 31, [aOwn, aPub]⟩
    let invJul : Option InventoryX := some ⟨ymd 2026 6 30, [aOwn]⟩
    -- D17
    evalConstructionAssetTax { aOwn with basis := .own (some 100000) (some 150000) } =
      .blocked (.conflict 4981 49812) ∧
    evalConstructionAssetTax { aOwn with localStatus := none } = .blocked (.disputed 49814) ∧
    -- VX-F5: Title X is repealed from fiscal year 2027, and the stored text starts with fiscal year 2025
    evalConstructionBill ⟨2027, 0⟩ .romanianCompany .ongoing none none = .value none ∧
    evalConstructionBill ⟨2024, 0⟩ .romanianCompany .ongoing none none =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- D18: Dual May 25 gate (both timely -> 10% bonificatie; declaration May 26 -> no bonificatie!)
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv26 (some ⟨ymd 2026 5 25, ymd 2026 5 25⟩) =
      .value (some ⟨6000, 600, ymd 2026 5 25, [Due.mk (ymd 2026 5 25) 5400], false⟩) ∧
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany .ongoing inv26 (some ⟨ymd 2026 5 26, ymd 2026 5 25⟩) =
      .value (some ⟨6000, 0, ymd 2026 5 25, [Due.mk (ymd 2026 6 30) 3000, Due.mk (ymd 2026 11 2) 3000], false⟩) ∧
    -- D18: New entity Dec 3 -> 0 tax; new entity Dec 2 -> 30/365; cessation June 30 -> 181/365; modified FY July 1
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany (.newEntity (ymd 2026 12 3)) none none = .value none ∧
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany (.newEntity (ymd 2026 12 2))
      (some ⟨ymd 2026 12 31, [aOwn, aPub]⟩) none =
      .value (some ⟨6000 * 30 / 365, 0, ymd 2027 1 25, [Due.mk (ymd 2027 1 25) (6000 * 30 / 365)], false⟩) ∧
    evalConstructionBill ⟨2026, 0⟩ .romanianCompany (.ceasing (ymd 2026 6 30)) inv26
      (some ⟨ymd 2026 5 25, ymd 2026 5 25⟩) =
      .value (some ⟨6000 * 181 / 365, 6000 * 181 / 365 * (10 / 100), ymd 2026 6 30,
        [Due.mk (ymd 2026 6 30) (6000 * 181 / 365 - 6000 * 181 / 365 * (10 / 100))], true⟩) ∧
    evalConstructionBill ⟨2026, 6⟩ (.foreignEntity true) .ongoing invJul none =
      .value (some ⟨4000, 0, ymd 2026 11 25, [Due.mk (ymd 2026 12 31) 2000, Due.mk (ymd 2027 4 30) 2000], false⟩) := by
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
theorem audit_B1_whole_leu_and_bonificatie_rounding :
    roundHalfUpLei (53540 / 100) = 535 ∧
    roundHalfUpLei (53550 / 100) = 536 ∧
    roundHalfUpLei (2259 / 10) = 226 ∧
    roundHalfUpLei (5040 / 100) = 50 ∧
    bonificatieLei 67 (1 / 10) = 6 ∧
    bonificatieLei 71 (5 / 100) = 4 ∧
    bonificatieLei 75 (5 / 100) = 4 ∧
    bonificatieLei 100 (1 / 10) = 10 ∧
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
    evalBuildingTaxNonResPF 2025 (.newBuild 2024 100000) 100000 .unknown (fixedCouncilRate (50 / 10000)) =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalBuildingTaxMixedPF 100000 (.declaredNonResBase 0) (fixedCouncilRate (10 / 10000)) noCouncilRate .none 2025 =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalBuildingTaxPJ 2024 ⟨0, 100000, 0⟩ .current .unknown noCouncilRate (fixedCouncilRate (100 / 10000)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalLandTax 1 .zoneB .rankI .orchard .extravilan (some 150) (some false) .none 2025 =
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
    evalLandTax 1 .zoneB .rankI .orchard .extravilan (some 150) (some false) .none 2027 none (some inflation) =
      .value 386 ∧
    -- from 2028: indexed amounts, inflation rate not published
    car 2028 (some inflation) = .blocked (.pendingAct "localTaxInflationRate" (ymd 2028 1 1)) ∧
    home 2030 (some none0) = .blocked (.pendingAct "localTaxInflationRate" (ymd 2028 1 1)) ∧
    -- the rate floor: 2025 for 2026, 2026 from 2027, and a company from 2027
    evalBuildingTaxNonResPF 2027 (.newBuild 2026 100000) 100000 .unknown ⟨some (40 / 10000), some (50 / 10000)⟩ =
      .blocked (.conflict 4581 2026) ∧
    evalBuildingTaxNonResPF 2027 (.newBuild 2026 100000) 100000 .unknown (fixedCouncilRate (50 / 10000)) = .value 500 ∧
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
    let docs : ExemptionDocuments := ⟨some (ymd 2027 12 31), some (ymd 2028 3 31)⟩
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
    let docs : ExemptionDocuments := ⟨some (ymd 2026 12 31), some (ymd 2027 3 31)⟩
    evalBuildingTaxPJ 2027 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate =
      .blocked (.disputed 45611) ∧
    evalBuildingTaxPJ 2027 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate .none docs = .value 0 ∧
    evalBuildingTaxPJ 2027 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate .none
      ⟨some (ymd 2027 1 5), some (ymd 2027 3 31)⟩ = .blocked (.outOfScope 45611) ∧
    evalBuildingTaxPJ 2026 ⟨100000, 0, 0⟩ .exemptArt456_1 .unknown noCouncilRate noCouncilRate = .value 0 ∧
    evalBuildingTaxResPF { sampleApt with refYear := 2027, relief := .exemptArt456_1 } noCouncilRate =
      .blocked (.disputed 45611) ∧
    evalBuildingTaxNonResPF 2027 .unknown 0 .unknown noCouncilRate .exemptArt456_1 =
      .blocked (.disputed 45611) ∧
    evalBuildingTaxMixedPF 100000 .fiscalDomicileNoEconomicActivity noCouncilRate noCouncilRate .exemptArt456_1 2027 =
      .blocked (.disputed 45611) ∧
    evalLandTax 1 .zoneA .rank0 .arable .extravilan none (some false) .exemptArt464_1 2027 =
      .blocked (.disputed 45611) ∧
    evalLandTax 1 .zoneA .rank0 .arable .extravilan none (some false) .exemptArt464_1 2027 none none docs =
      .value 0 ∧
    evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2027 = .blocked (.disputed 45611) ∧
    evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2027 none none docs = .value 0 ∧
    evalMotorVehicleTax .car (some 1500) (.combustion none) (some true) .none 2026 = .value 0 := by
  decide +kernel

/-- **B3 Closure (`Art. 470(7)` trailer tax 2026 indexation per `Art. 491(1)` + non-combination guard)**:
    - Missing indexed 2026 amount blocks `.missing [.historicalText 491 1]` (NEVER returns unindexed 2016 base `9`!).
    - Trailer part of an `Art. 470(6)` combination blocks `.outOfScope 4706`.
    - A year before 2026 is before coverage.
    - Indexed amount below 2016 base blocks `.conflict 4707 4911`.
    - Valid indexed 2026 amount returns whole-leu `roundHalfUpLei amt`. -/
theorem audit_B3_trailer_indexation_and_combination_guard :
    evalTrailerTax470_7 750 = .blocked (.missing [.historicalText 491 1]) ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some 1) (evalTrailerTax470_7 750) =
      .blocked (.missing [.historicalText 491 1]) ∧
    evalTrailerTax470_7 750 2026 (some 14) = .value 14 ∧
    evalTrailerTax470_7 3500 2026 (some (796 / 10)) = .value 80 ∧
    evalTrailerTax470_7 3500 2026 (some 40) = .blocked (.conflict 4707 4911) ∧
    evalTrailerTax470_7 3500 2026 (some 80) true = .blocked (.outOfScope 4706) ∧
    evalTrailerTax470_7 750 2025 (some 14) = .value 14 ∧
    evalTrailerTax470_7 750 2024 (some 14) true = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTrailerTax470_7 750 2027 (some 15) = .value 15 := by
  decide +kernel

/-- **Opus BUGs Closure (`BL-03`, `BL-04`, `BL-05`, `BL-07`, `BL-10`, `VX-F2`, `VX-F5`, `VX-F7`)**:
    - `BL-03`: `Art. 456(3)` 2026 greenhouse/silo 100% exemption works on PJ and PF non-residential paths
      (while non-res rooms used for other economic activities on PJ remain taxable!).
    - `BL-04` & `BL-10`: `Art. 456(2^4)` Apuseni/Danube Delta 50% domicile relief added, and residential reliefs
      apply on the residential share of mixed-use PF buildings (`Art. 459(2)`).
    - `BL-05` & `BL-07`: `Art. 464(2^4)–(2^6)` land reliefs (`50%`/`50%`/`25%`) apply on `evalLandTax`, and
      indexed `Art. 465(2)` rates below the statutory 2016 floor block `.conflict 4652 4911`.
    - `VX-F2`: Vehicles not registered in Romania on Dec 31 or deregistered before tax year owe `0` (`Art. 471(1),(4)`).
    - `VX-F5`: Title X `startYear ≥ 2027` owes no construction tax (`OUG nr. 89/2025 art. I pct. 52`).
    - `VX-F7`: Electric vehicles with disability relief block `.disputed 46921` instead of silent `< 2000 cmc` cut. -/
theorem audit_opus_bugs_closure :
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
    evalLandTax 1 .zoneD .rankV .construction (.intravilanConstruction (some cell500)) none (some false)
      .domicileSevereDisability 2026 (some .fullYearPriorDec31) = .value 250 ∧
    evalLandTax 1 .zoneD .rankV .construction (.intravilanConstruction (some cell500)) none (some false)
      .apuseniOrDanubeDeltaDomicile = .value 250 ∧
    evalLandTax 1 .zoneD .rankV .construction (.intravilanConstruction (some cell500)) none (some false)
      .domicileAccentuatedDisability 2026 (some .fullYearPriorDec31) = .value 375 ∧
    evalLandTax (5 / 100) .zoneA .rankI .construction (.intravilanConstruction (some cellBad)) none (some false) =
      .blocked (.conflict 4652 4911) ∧
    -- VX-F2: Vehicle registration on Dec 31 & deregistration before tax year (Art. 471(1),(4))
    evalOwnerAnnualTax 2026 (some ⟨ymd 2025 11 15, none⟩) (some 1)
      (evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false)) false false = .value 0 ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some 1)
      (evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false)) true true = .value 0 ∧
    evalOwnerAnnualTax 2026 (some ⟨ymd 2020 1 1, none⟩) (some 1)
      (evalMotorVehicleTax .car (some 1800) (.combustion (some .euro6)) (some false)) true false = .value 226 ∧
    -- VX-F5: Title X startYear >= 2027 owes no construction tax
    evalConstructionBill ⟨2027, 0⟩ .romanianCompany .ongoing none none = .value none ∧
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
theorem audit_B6_I3_midyear_disability_timing_proration :
    let cell1200 : IndexedCell465_2 := ⟨.zoneD, .rankV, (142, 356), 200, 1200, true, some 1200⟩
    -- June filing (6..12 -> 6/12 at 50% -> 3/4 taxable): home 900, 1600cc Euro 6 car 99, land 900
    evalBuildingTaxResPFFromBaseExact 1200000 .domicileSevereDisability (fixedCouncilRate (1 / 1000)) 2026
      (some (.filedInYear 6 12)) = .value 900 ∧
    evalMotorVehicleTaxExact .car (some 1600) (.combustion (some .euro6)) (some false) .severe 2026
      (some (.filedInYear 6 12)) = .value 99 ∧
    evalLandTaxExact 1 .zoneD .rankV .construction (.intravilanConstruction (some cell1200)) none (some false)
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
    evalLandTaxExact 1 .zoneD .rankV .construction (.intravilanConstruction (some cell1200)) none (some false)
      .domicileSevereDisability 2026 (some .fullYearPriorDec31) = .value 600 ∧
    -- Omitting timing when disability != .none blocks cleanly on building, land, and < 2000 cc vehicles
    evalBuildingTaxResPFFromBaseExact 1200000 .domicileSevereDisability (fixedCouncilRate (1 / 1000)) =
      .blocked (.missing [.transitionalAct 45628]) ∧
    evalLandTaxExact 1 .zoneD .rankV .construction (.intravilanConstruction (some cell1200)) none (some false)
      .domicileSevereDisability = .blocked (.missing [.transitionalAct 45628]) ∧
    evalMotorVehicleTaxExact .car (some 1600) (.combustion (some .euro6)) (some false) .severe =
      .blocked (.missing [.transitionalAct 45628]) ∧
    evalMotorVehicleTaxExact .car (some 1800) (.combustion (some .euro6)) (some false) .severe =
      .blocked (.missing [.transitionalAct 45628]) ∧
    -- Invalid months block cleanly as conflict
    evalDisabilityTaxableMultiplier (1 / 2) (some (.filedInYear 0 12)) = .blocked (.conflict 45628 45628) ∧
    evalDisabilityTaxableMultiplier (1 / 2) (some (.filedInYear 6 13)) = .blocked (.conflict 45628 45628) := by
  decide +kernel

end RoFiscal.L2.TitleIX_X_Gold
