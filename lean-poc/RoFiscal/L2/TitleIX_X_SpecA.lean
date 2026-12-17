-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title IX (Local Taxes, Arts. 453-495) and Title X (Construction Tax, Arts. 496-500).
-- ABOUTME: Uses core Lean 4 with exact Rat arithmetic, Verdict uncertainty/blocking, 2026 statutory tables, and kernel-verified SHA-256 citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T10
import RoFiscal.Generated.CF.T11

namespace RoFiscal.L2.TitleIX_X_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `fiscal_code_official.json`)

Every operational Title IX (`Arts. 453–491`, `T10.tree`) and Title X (`Arts. 496–499`, `T11.tree`)
statutory node formalized in this module is pinned below and kernel-verified fresh against the
generated official Fiscal Code trees (`legislatie.just.ro`, 2026 consolidated text reflecting
`OUG 156/2024`, `OUG 21/2025`, `Legea 239/2025`, and `OUG 89/2025`).
-/

/-- Exact active Title IX (99 nodes) and Title X (21 nodes) statutory citations pinned to 2026 text. -/
def titleIX_X_cites : List Cite := [
  -- Title IX: General & Building Tax (Arts. 453, 455-462)
  { art := 45300, para :=    0, textSha := 0x2593f6ad0b9c141816428130f6a59c71a6023ed1a92ca11b843df6fa5dcd6653 }, -- Art. 453
  { art := 45500, para :=  100, textSha := 0x200961dc78db21450cc6ef3a430661758d0176b4077d548766ee40d4dde0b131 }, -- Art. 455(1)
  { art := 45500, para :=  200, textSha := 0x916aab11813c0cafbe3725861d6c3890cb1331119c1574d4b86c0c20a45fdab4 }, -- Art. 455(2)
  { art := 45500, para :=  400, textSha := 0x30102197c7a0939f0319401e93a24a2eb629370fb3f5cc222e65b07cde199f9d }, -- Art. 455(4)
  { art := 45500, para :=  401, textSha := 0xae716512005be10697fe0a966ab9fd0c7857c8c784f8d3d8c4a150266d46d6a3 }, -- Art. 455(4^1)
  { art := 45500, para :=  500, textSha := 0x98cf4bc8e8c9c784c1f41bd990a0b8a6a24e6a3784809c027ceb6f59ad89fc59 }, -- Art. 455(5)
  { art := 45500, para :=  600, textSha := 0xb84ba6686ad852d7d4ce0e90f84e0fffed3b3ab42e2b3490906d75c32ff06ab0 }, -- Art. 455(6)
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
  -- Title IX: Land Tax (Arts. 463, 465-467)
  { art := 46300, para :=  100, textSha := 0xfca12b3a48585683688c7d80cd803fa29b7dd1d7cd310bbe0fca37e8cf3bd9d0 }, -- Art. 463(1)
  { art := 46300, para :=  200, textSha := 0x77d82bab116fa46e882f99511da107c1c93b4f9331af4fe110156c31c2e6743e }, -- Art. 463(2)
  { art := 46300, para :=  500, textSha := 0x2b8737df2c5bf2186efd393ca5f8f316931d2032d1b9d8657232f20bde10588b }, -- Art. 463(5)
  { art := 46300, para :=  600, textSha := 0x1055228b28a8bc9c4e258af609333cf31de0b3e612e5ccac905c83c398f26f76 }, -- Art. 463(6)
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
  -- Title X: Construction Tax (Arts. 496-499)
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
  { art := 49900, para :=  600, textSha := 0xbf27ef2bc5e41d1bb89b7b47b6e4c030cfc74f0733e7915f321344d0f92a3bc6 }  -- Art. 499(6)
]

/-- Check that a pinned `Cite` exists, is active (not repealed/eliminated), and matches `t`. -/
def citeMatchesTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Dispatch each citation to its generated Fiscal Code title tree (`T10` = Title IX, `T11` = Title X). -/
def citeMatchesTitleIX_X (c : Cite) : Bool :=
  if c.art < 49600 then citeMatchesTree RoFiscal.Generated.CF.T10.tree c
  else citeMatchesTree RoFiscal.Generated.CF.T11.tree c

theorem titleIX_X_cites_count : titleIX_X_cites.length = 120 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 120 Title IX & Title X statutory nodes is live and
    byte-identical (after `normalize_v1`) to `T10.tree` / `T11.tree` from `legislatie.just.ro`. -/
theorem titleIX_X_cites_fresh :
    titleIX_X_cites.all citeMatchesTitleIX_X = true := by
  decide +kernel

/-- Negative control: mutating a cited SHA-256 digest immediately fails `citeMatchesTitleIX_X`. -/
theorem titleIX_X_cites_catches_mutation :
    citeMatchesTitleIX_X { art := 49800, para := 100, textSha := 12345 } = false ∧
    citeMatchesTitleIX_X { art := 45700, para := 100, textSha := 99999 } = false := by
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
## 2. Typed `FactKey` & `Blocker` Aliases, Statutory Constants, and Core `Rat` Lemmas
-/

/-- Named `FactKey` aliases for missing local council rates, valuations, and fiscal notices. -/
def fkLocalBuildingResRate       : FactKey := .historicalText 457 1
def fkLocalBuildingNonResRate    : FactKey := .historicalText 458 1
def fkLocalBuildingPJResRate     : FactKey := .historicalText 460 1
def fkLocalBuildingPJNonResRate  : FactKey := .historicalText 460 2
def fkFiscalNotificationStatus   : FactKey := .historicalText 460 8
def fkLocalBonificatieRate       : FactKey := .historicalText 462 2
def fkLocalLandRate              : FactKey := .historicalText 465 9
def fkLocalHybridReduction       : FactKey := .historicalText 470 3
def fkLocalVehicleRegisteredRate : FactKey := .historicalText 470 202

/-- Named `Blocker.conflict` codes for statutory band/floor/domain violations. -/
def conflictNegativeBase   : Blocker := .conflict 45300 45300
def conflictBand457        : Blocker := .conflict 45701 45701
def conflictFloor457_2025  : Blocker := .conflict 45701 45702
def conflictBand458        : Blocker := .conflict 45801 45801
def conflictFloor458_2025  : Blocker := .conflict 45801 45802
def conflictMixedAreaSum   : Blocker := .conflict 45901 45901
def conflictBand460Res     : Blocker := .conflict 46001 46001
def conflictBand460NonRes  : Blocker := .conflict 46002 46002
def conflictBonificatie    : Blocker := .conflict 46202 46202
def conflictLandBand       : Blocker := .conflict 46502 46502
def conflictHybridRed      : Blocker := .conflict 47003 47003
def conflictRegVehicleBand : Blocker := .conflict 47022 47022
def conflictSurcharge489   : Blocker := .conflict 48902 48902
def conflictInvalidDays498 : Blocker := .conflict 49821 49821

/-- Exact statutory rate constants for Titles IX & X. -/
def rateResMin        : Rat := 8 / 10000     -- 0.08% (Art. 457(1), Art. 460(1))
def rateResMax        : Rat := 20 / 10000    -- 0.20% (Art. 457(1), Art. 460(1))
def rateNonResMin     : Rat := 2 / 1000      -- 0.20% (Art. 458(1), Art. 460(2))
def rateNonResMax     : Rat := 13 / 1000     -- 1.30% (Art. 458(1), Art. 460(2))
def rateNonResFallbackPF : Rat := 2 / 100    -- 2.00% (Art. 458(4) when notified by Oct 31)
def rateMixedUndeclPF : Rat := 3 / 1000      -- 0.30% (Art. 459(3))
def rateAgriPJ        : Rat := 4 / 1000      -- 0.40% (Art. 460(3))
def ratePenaltyPJ5Pct : Rat := 5 / 100       -- 5.00% (Art. 460(8) when notified by Oct 31)
def rateMaxBonifTitleIX : Rat := 10 / 100    -- 10% max local bonificatie (Arts. 462(2), 467(2), 472(2))
def singlePaymentThresholdLei : Rat := 50    -- <= 50 lei single March 31 payment (Arts. 462(3), 467(3), 472(3))
def rateMaxHybridRed  : Rat := 30 / 100      -- <= 30% max reduction for hybrids <= 50 g/km (Art. 470(3))
def electricVehicleTaxLei : Rat := 40        -- 40 lei/year flat tax for electric vehicles (Art. 470(3^1))
def rateTitleXOwn     : Rat := 5 / 1000      -- 0.50% own constructions net book value (Art. 498(1)(a))
def rateTitleXPublic  : Rat := 25 / 10000    -- 0.25% public-domain concession/admin/use/lease (Art. 498(1)(b))
def rateTitleXBonif   : Rat := 10 / 100      -- 10% early payment bonificatie by May 25 (Art. 499(4^1))

/-- Core Rat algebraic helper: `a ≤ b → 0 ≤ c → c * a ≤ c * b`. -/
private theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b]
  exact Rat.mul_le_mul_of_nonneg_right hab hc

/-- Core Rat algebraic helper: `a < b → 0 < c → c * a < c * b`. -/
private theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  rw [Rat.mul_comm c a, Rat.mul_comm c b]
  exact Rat.mul_lt_mul_of_pos_right hab hc

/-- Core Rat algebraic helper: `a ≤ b → -b ≤ -a`. -/
private theorem rat_neg_le_neg {a b : Rat} (hab : a ≤ b) : -b ≤ -a := by
  have h1 : a + (-b) ≤ b + (-b) := Rat.add_le_add_right.mpr hab
  rw [Rat.add_neg_cancel] at h1
  have h2 : (-a) + (a + (-b)) ≤ (-a) + 0 := Rat.add_le_add_left.mpr h1
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
  exact h2

/-- Core Rat algebraic helper: `a ≤ b → 1 - b ≤ 1 - a`. -/
private theorem rat_one_sub_le_one_sub {a b : Rat} (hab : a ≤ b) :
    (1 : Rat) - b ≤ 1 - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_left.mpr (rat_neg_le_neg hab)

/-- Core Rat algebraic helper: `a ≤ b → b < c → a < c`. -/
private theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  by_cases hca : c ≤ a
  · exfalso
    exact Rat.not_le.mpr hbc (Rat.le_trans hca hab)
  · exact Rat.not_le.mp hca

/-- Core Rat algebraic helper: `a < b → b < c → a < c`. -/
private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  rat_lt_of_le_of_lt (Rat.le_of_lt hab) hbc

/-- Core Rat algebraic helper: `(x / 2) + (x / 2) = x`. -/
private theorem rat_half_add_half (x : Rat) : x / 2 + x / 2 = x := by
  rw [Rat.div_def, ← Rat.mul_add]
  have h1 : ((2 : Rat)⁻¹ + (2 : Rat)⁻¹) = 1 := by decide +kernel
  rw [h1, Rat.mul_one]

/-- Core Rat algebraic helper: `x * (1 - r) + x * r = x`. -/
private theorem rat_complement_sum (x r : Rat) : x * (1 - r) + x * r = x := by
  rw [← Rat.mul_add]
  have h : (1 - r) + r = 1 := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [h, Rat.mul_one]

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-!
## 3. Shared Title IX Locality Grid, Dec 31 Ownership, Payment Schedule & Art. 489 Surcharges
-/

/-- Locality rank (`Art. 453 lit. h)`, `Art. 457(6)`, `Art. 465(2),(5)`). -/
inductive LocalityRank where
  | rank0   -- Capital (Bucharest)
  | rankI   -- Rank I municipalities
  | rankII  -- Rank II municipalities
  | rankIII -- Rank III towns
  | rankIV  -- Rank IV commune residences
  | rankV   -- Rank V component villages
deriving DecidableEq, Repr

/-- Intra-locality zone (`Art. 453 lit. i)`, `Art. 457(6)`, `Art. 465`). -/
inductive LocalityZone where
  | zoneA
  | zoneB
  | zoneC
  | zoneD
deriving DecidableEq, Repr

/-- Exact 24-cell correction coefficient table from `Art. 457(6)` (also used in `Art. 465(7)` for extravilan land). -/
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
    (90 / 100 : Rat) ≤ zoneCoeff457 z r ∧ zoneCoeff457 z r ≤ (260 / 100 : Rat) := by
  cases z <;> cases r <;> decide +kernel

theorem zoneCoeff457_pos (z : LocalityZone) (r : LocalityRank) :
    (0 : Rat) < zoneCoeff457 z r := by
  cases z <;> cases r <;> decide +kernel

theorem zoneCoeff457_zone_strict_monotone (r : LocalityRank) :
    zoneCoeff457 .zoneD r < zoneCoeff457 .zoneC r ∧
    zoneCoeff457 .zoneC r < zoneCoeff457 .zoneB r ∧
    zoneCoeff457 .zoneB r < zoneCoeff457 .zoneA r := by
  cases r <;> decide +kernel

theorem zoneCoeff457_rank_strict_monotone (z : LocalityZone) :
    zoneCoeff457 z .rankV < zoneCoeff457 z .rankIV ∧
    zoneCoeff457 z .rankIV < zoneCoeff457 z .rankIII ∧
    zoneCoeff457 z .rankIII < zoneCoeff457 z .rankII ∧
    zoneCoeff457 z .rankII < zoneCoeff457 z .rankI ∧
    zoneCoeff457 z .rankI < zoneCoeff457 z .rank0 := by
  cases z <;> decide +kernel

/-- Dec 31 ownership rule (`Art. 461(1),(2),(5)`, `Art. 466(1)–(3)`, `Art. 471(1),(1^1),(2)`). -/
inductive OwnershipLiability where
  | owesFullYear                           -- Owned on Dec 31 of fiscalYear - 1
  | noLiabilityStartsNextJan1              -- Acquired during fiscalYear -> owes starting Jan 1 of fiscalYear + 1
  | vehicleSameYearRoundTrip (saleDate : Day) -- Art. 471(1^1): vehicle acquired, registered & sold in same year
deriving DecidableEq, Repr

/-- Determine Title IX annual tax liability for calendar year `fy` from ownership dates.
    - Buildings & land (`isVehicle = false`): owned on `Dec 31` of `fy - 1` owes full year (`Art. 461(1)`, `Art. 466(1)`),
      even if sold during `fy` (`Art. 461(5)`, `Art. 466(3)`).
    - Vehicles (`isVehicle = true`): same Dec 31 rule (`Art. 471(1)`), PLUS `Art. 471(1^1)` carve-out
      when acquired, registered, and sold within the same calendar year `fy`. -/
def ownershipLiabilityForYear (fy : Int) (isVehicle : Bool)
    (ownedOnDec31Prev : Bool) (sameYearSaleDate : Option Day := none) : OwnershipLiability :=
  if ownedOnDec31Prev then .owesFullYear
  else if isVehicle then
    match sameYearSaleDate with
    | some d =>
        if ymd fy 1 1 ≤ d && d ≤ ymd fy 12 31 then .vehicleSameYearRoundTrip d
        else .noLiabilityStartsNextJan1
    | none => .noLiabilityStartsNextJan1
  else .noLiabilityStartsNextJan1

theorem dec31_owner_owes_full_year (fy : Int) (isVeh : Bool) (sale : Option Day) :
    ownershipLiabilityForYear fy isVeh true sale = .owesFullYear := by
  rfl

theorem midyear_building_buyer_starts_next_year (fy : Int) (sale : Option Day) :
    ownershipLiabilityForYear fy false false sale = .noLiabilityStartsNextJan1 := by
  rfl

theorem vehicle_same_year_roundtrip_taxable :
    ownershipLiabilityForYear 2026 true false (some (ymd 2026 8 15)) =
      .vehicleSameYearRoundTrip (ymd 2026 8 15) := by
  decide +kernel

/-- Payment schedule produced by `Art. 462`, `Art. 467`, and `Art. 472`. -/
structure LocalPaymentSchedule where
  instalment1Lei   : Rat
  dueDate1         : Day
  instalment2Lei   : Rat
  dueDate2         : Option Day
  bonificatieLei   : Rat
  isSinglePayment  : Bool
deriving DecidableEq, Repr

/-- Compute the exact Title IX payment schedule (`Art. 462`, `Art. 467`, `Art. 472`) for cumulative
    annual tax owed to the same local budget (`cumulativeAnnualTaxLei ≥ 0`):
    - If `paidInFullByMar31 = true`, validates local council bonificatie `0 ≤ bonif ≤ 10%`
      (blocking `.missing` if omitted, `.conflict` if outside `[0, 10%]`), yielding a single
      March 31 payment of `annualTax * (1 - bonif)`.
    - Otherwise, if `cumulativeAnnualTaxLei ≤ 50 lei`, single full payment by March 31 (`Art. 462(3)`, `467(3)`, `472(3)`).
    - Otherwise (`> 50 lei`), two equal instalments due March 31 and September 30 (`Art. 462(1)`, `467(1)`, `472(1)`). -/
def evalTitleIXPaymentSchedule (fy : Int) (cumulativeAnnualTaxLei : Rat)
    (paidInFullByMar31 : Bool) (localBonificatieRate : Option Rat) :
    Verdict LocalPaymentSchedule :=
  if cumulativeAnnualTaxLei < 0 then
    .blocked conflictNegativeBase
  else
    let mar31 := ymd fy 3 31
    let sep30 := ymd fy 9 30
    if paidInFullByMar31 then
      match localBonificatieRate with
      | none => .blocked (.missing [fkLocalBonificatieRate])
      | some b =>
          if b < 0 || rateMaxBonifTitleIX < b then
            .blocked conflictBonificatie
          else
            let disc := cumulativeAnnualTaxLei * b
            let net  := cumulativeAnnualTaxLei * (1 - b)
            .value {
              instalment1Lei := net
              dueDate1 := mar31
              instalment2Lei := 0
              dueDate2 := none
              bonificatieLei := disc
              isSinglePayment := true
            }
    else if cumulativeAnnualTaxLei ≤ singlePaymentThresholdLei then
      .value {
        instalment1Lei := cumulativeAnnualTaxLei
        dueDate1 := mar31
        instalment2Lei := 0
        dueDate2 := none
        bonificatieLei := 0
        isSinglePayment := true
      }
    else
      let half := cumulativeAnnualTaxLei / 2
      .value {
        instalment1Lei := half
        dueDate1 := mar31
        instalment2Lei := half
        dueDate2 := some sep30
        bonificatieLei := 0
        isSinglePayment := false
      }

/-- Universal theorem (`Arts. 462(3), 467(3), 472(3)`): cumulative annual local tax `0 ≤ tax ≤ 50 lei`
    is ALWAYS paid in a single full instalment by March 31 (`dueDate2 = none`, `instalment2 = 0`). -/
theorem titleIX_le50_single_instalment (fy : Int) (tax : Rat) (bonif : Option Rat)
    (h0 : 0 ≤ tax) (h50 : tax ≤ 50) :
    evalTitleIXPaymentSchedule fy tax false bonif =
      .value {
        instalment1Lei := tax
        dueDate1 := ymd fy 3 31
        instalment2Lei := 0
        dueDate2 := none
        bonificatieLei := 0
        isSinglePayment := true
      } := by
  unfold evalTitleIXPaymentSchedule singlePaymentThresholdLei
  have hnotlt : ¬(tax < 0) := Rat.not_lt.mpr h0
  simp [hnotlt, h50]

/-- Universal theorem (`Arts. 462(1), 467(1), 472(1)`): cumulative annual local tax `> 50 lei`
    (when not paid early) splits into two EQUAL instalments due March 31 & Sept 30 that sum to `tax`. -/
theorem titleIX_gt50_two_equal_instalments (fy : Int) (tax : Rat) (bonif : Option Rat)
    (hgt : 50 < tax) :
    ∃ s : LocalPaymentSchedule,
      evalTitleIXPaymentSchedule fy tax false bonif = .value s ∧
      s.isSinglePayment = false ∧
      s.instalment1Lei = s.instalment2Lei ∧
      s.instalment1Lei + s.instalment2Lei = tax ∧
      s.dueDate1 = ymd fy 3 31 ∧
      s.dueDate2 = some (ymd fy 9 30) := by
  have hpos : (0 : Rat) ≤ tax := Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 50) (Rat.le_of_lt hgt)
  have hnotlt : ¬(tax < 0) := Rat.not_lt.mpr hpos
  have hnotle : ¬(tax ≤ 50) := Rat.not_le.mpr hgt
  refine ⟨{
    instalment1Lei := tax / 2
    dueDate1 := ymd fy 3 31
    instalment2Lei := tax / 2
    dueDate2 := some (ymd fy 9 30)
    bonificatieLei := 0
    isSinglePayment := false
  }, ?_, rfl, rfl, rat_half_add_half tax, rfl, rfl⟩
  unfold evalTitleIXPaymentSchedule singlePaymentThresholdLei
  simp [hnotlt, hnotle]

/-- Boundary verification: exact `50` lei is a single March 31 payment; `50.01` lei splits into two
    equal instalments of `25.005` lei (March 31 & Sept 30). -/
theorem titleIX_50lei_boundary :
    (match evalTitleIXPaymentSchedule 2026 50 false none with
     | .value s => s.isSinglePayment && (s.instalment1Lei == 50) && (s.dueDate2 == none)
     | _ => false) = true ∧
    (match evalTitleIXPaymentSchedule 2026 (5001 / 100) false none with
     | .value s => !s.isSinglePayment && (s.instalment1Lei == 5001 / 200) && (s.instalment2Lei == 5001 / 200) && (s.dueDate2 == some (ymd 2026 9 30))
     | _ => false) = true := by
  decide +kernel

/-- Missing local council bonificatie blocks early-payment calculation (never silently assumes 10%). -/
theorem titleIX_early_payment_missing_bonif_blocks (fy : Int) (tax : Rat) (h0 : 0 ≤ tax) :
    evalTitleIXPaymentSchedule fy tax true none = .blocked (.missing [fkLocalBonificatieRate]) := by
  unfold evalTitleIXPaymentSchedule
  have hnotlt : ¬(tax < 0) := Rat.not_lt.mpr h0
  simp [hnotlt]

/-- Local bonificatie above 10% (`Art. 462(2)` cap) triggers a statutory `.conflict`. -/
theorem titleIX_early_payment_bonif_gt10_conflicts (fy : Int) (tax b : Rat)
    (h0 : 0 ≤ tax) (hb : 10 / 100 < b) :
    evalTitleIXPaymentSchedule fy tax true (some b) = .blocked conflictBonificatie := by
  unfold evalTitleIXPaymentSchedule rateMaxBonifTitleIX
  have hnotlt : ¬(tax < 0) := Rat.not_lt.mpr h0
  simp [hnotlt, hb]

/-- Universal sandwich theorem (`Arts. 462(2), 467(2), 472(2)`): for any valid local bonificatie
    `0 ≤ b ≤ 10%` and `0 ≤ tax`, early full payment satisfies `9/10 * tax ≤ net ≤ tax` and `net + disc = tax`. -/
theorem titleIX_bonificatie_bounds (fy : Int) (tax b : Rat)
    (ht : 0 ≤ tax) (hb0 : 0 ≤ b) (hb10 : b ≤ 10 / 100) :
    ∃ s : LocalPaymentSchedule,
      evalTitleIXPaymentSchedule fy tax true (some b) = .value s ∧
      tax * (9 / 10) ≤ s.instalment1Lei ∧
      s.instalment1Lei ≤ tax ∧
      s.instalment1Lei + s.bonificatieLei = tax := by
  have hnotlt_t : ¬(tax < 0) := Rat.not_lt.mpr ht
  have hnotlt_b : ¬(b < 0) := Rat.not_lt.mpr hb0
  have hnotgt_b : ¬((10 / 100 : Rat) < b) := Rat.not_lt.mpr hb10
  refine ⟨{
    instalment1Lei := tax * (1 - b)
    dueDate1 := ymd fy 3 31
    instalment2Lei := 0
    dueDate2 := none
    bonificatieLei := tax * b
    isSinglePayment := true
  }, ?_, ?_, ?_, rat_complement_sum tax b⟩
  · unfold evalTitleIXPaymentSchedule rateMaxBonifTitleIX
    simp [hnotlt_t, hnotlt_b, hnotgt_b]
  · have h1 : (9 / 10 : Rat) = 1 - 10 / 100 := by decide +kernel
    rw [h1]
    exact rat_mul_le_mul_of_nonneg_left (rat_one_sub_le_one_sub hb10) ht
  · have h2 : (1 : Rat) - b ≤ 1 := by
      have h0' : (1 : Rat) - b ≤ 1 - 0 := rat_one_sub_le_one_sub hb0
      have hz : (1 : Rat) - 0 = 1 := by decide +kernel
      rw [hz] at h0'
      exact h0'
    have hmul := rat_mul_le_mul_of_nonneg_left h2 ht
    rw [Rat.mul_one] at hmul
    exact hmul

/-- `Art. 489(1)–(2),(4)–(5)` local council surcharge application:
    - General additional rate (`Art. 489(2)`): `0 ≤ addRate ≤ 100%` (`1`).
    - Neglected intravilan building/land or agricultural land unworked ≥ 2 consecutive years (`Art. 489(4)–(5)`):
      `0 ≤ neglectedRate ≤ 500%` (`5`). -/
def applyArt489Surcharge (baseTax : Rat) (additionalRate : Rat) (neglectedRate : Rat) : Verdict Rat :=
  if baseTax < 0 then .blocked conflictNegativeBase
  else if additionalRate < 0 || 1 < additionalRate then .blocked conflictSurcharge489
  else if neglectedRate < 0 || 5 < neglectedRate then .blocked conflictSurcharge489
  else .value (baseTax * (1 + additionalRate) * (1 + neglectedRate))

theorem art489_surcharge_rejects_excess :
    applyArt489Surcharge 1000 (101 / 100) 0 = .blocked conflictSurcharge489 ∧
    applyArt489Surcharge 1000 0 (501 / 100) = .blocked conflictSurcharge489 ∧
    applyArt489Surcharge 1000 1 5 = .value 12000 := by
  decide +kernel

/-!
## 4. Building Tax (`Arts. 455–462`)
-/

/-- Building structural category in `Art. 457(2)` table (lit. A–D). -/
inductive BuildingType457 where
  | typeA -- Reinforced concrete frame or fired brick / thermally or chemically treated materials
  | typeB -- Wood, natural stone, unfired brick, adobe, untreated materials
  | typeC -- Annex building with type A materials
  | typeD -- Annex building with type B materials
deriving DecidableEq, Repr

/-- Room multiplier from `Art. 457(2)` rows E and F (basement/semi-basement/attic). -/
inductive RoomKind457 where
  | standard                -- 100%
  | basementAtticDwelling   -- Row E: 75% of building unit value
  | basementAtticNonDwelling -- Row F: 50% of building unit value
deriving DecidableEq, Repr

/-- Exact 2026 taxable value per sqm (`lei/mp`) from `Art. 457(2)` (`Legea 239/2025` updated table). -/
def unitValue457 (bt : BuildingType457) (hasAllUtilities : Bool) : Rat :=
  match bt, hasAllUtilities with
  | .typeA, true  => 2677
  | .typeA, false => 1606
  | .typeB, true  =>  803
  | .typeB, false =>  535
  | .typeC, true  =>  535
  | .typeC, false =>  469
  | .typeD, true  =>  335
  | .typeD, false =>  201

def roomFactor457 : RoomKind457 → Rat
  | .standard => 1
  | .basementAtticDwelling => 75 / 100
  | .basementAtticNonDwelling => 50 / 100

theorem unitValue457_utilities_strictly_higher (bt : BuildingType457) :
    unitValue457 bt false < unitValue457 bt true := by
  cases bt <;> decide +kernel

theorem unitValue457_type_ordering (u : Bool) :
    unitValue457 .typeD u < unitValue457 .typeC u ∧
    unitValue457 .typeC u ≤ unitValue457 .typeB u ∧
    unitValue457 .typeB u < unitValue457 .typeA u := by
  cases u <;> decide +kernel

/-- Surface area determination under `Art. 457(4)–(5)`: measured gross floor area,
    or usable area multiplied by `1.4` (`14 / 10`) when exterior dimensions cannot be measured. -/
inductive SurfaceInput457 where
  | grossFloorArea (sqm : Rat)
  | usableAreaConverted (usableSqm : Rat)
deriving DecidableEq, Repr

def surfaceSqm457 : SurfaceInput457 → Rat
  | .grossFloorArea sqm => sqm
  | .usableAreaConverted u => u * (14 / 10)

/-- Effective completion year under `Art. 457(6^2)`: updated to major renovation reception year
    iff major renovation increased building value by at least `50%`. -/
def effectiveCompletionYear457 (origCompletionYear : Nat)
    (majorRenovReceptionYear : Option Nat) (renovValueIncreaseRatio : Rat) : Nat :=
  match majorRenovReceptionYear with
  | some ry => if (50 / 100 : Rat) ≤ renovValueIncreaseRatio then ry else origCompletionYear
  | none => origCompletionYear

/-- Building age reduction multiplier under `Art. 457(6^1)` as of January 1 of `refYear`:
    - `age < 50`: `0%` reduction (multiplier `1`)
    - `50 ≤ age ≤ 100`: `15%` reduction (multiplier `85 / 100`)
    - `age > 100`: `25%` reduction (multiplier `75 / 100`)
    (Note: old `Art. 457(7)–(9)` were repealed effective 2026-01-01 and replaced by `Art. 457(6^1)–(6^2)`!) -/
def ageMultiplier457 (refYear : Nat) (effCompletionYear : Nat) : Rat :=
  let age := refYear - effCompletionYear
  if age > 100 then 75 / 100
  else if age ≥ 50 then 85 / 100
  else 1

theorem ageMultiplier457_boundaries :
    ageMultiplier457 2026 1977 = 1 ∧          -- age 49: no reduction
    ageMultiplier457 2026 1976 = 85 / 100 ∧   -- age 50: 15% reduction
    ageMultiplier457 2026 1926 = 85 / 100 ∧   -- age 100: 15% reduction (inclusive!)
    ageMultiplier457 2026 1925 = 75 / 100 := by -- age 101: 25% reduction
  decide +kernel

theorem ageMultiplier457_bounds (refYear effYear : Nat) :
    (75 / 100 : Rat) ≤ ageMultiplier457 refYear effYear ∧
    ageMultiplier457 refYear effYear ≤ 1 := by
  unfold ageMultiplier457
  dsimp only
  by_cases h1 : refYear - effYear > 100
  · simp only [h1, ↓reduceIte]; decide +kernel
  · simp only [h1, ↓reduceIte]
    by_cases h2 : refYear - effYear ≥ 50
    · simp only [h2, ↓reduceIte]; decide +kernel
    · simp only [h2, ↓reduceIte]; decide +kernel

theorem major_renovation_resets_age :
    effectiveCompletionYear457 1950 (some 2020) (50 / 100) = 2020 ∧
    effectiveCompletionYear457 1950 (some 2020) (49 / 100) = 1950 := by
  decide +kernel

/-- Disability / 2026 agricultural-building relief under `Art. 456(2^5), (2^6), (3)`. -/
inductive BuildingRelief456 where
  | none
  | domicileSevereDisability        -- Art. 456(2^5): 50% reduction
  | domicileAccentuatedDisability   -- Art. 456(2^6): 25% reduction
  | greenhouseSilo2026 (fy : Nat)   -- Art. 456(3), (3^1): exempt 2026–27, half reduction from 2028
deriving DecidableEq, Repr

def reliefMultiplier456 : BuildingRelief456 → Rat
  | .none => 1
  | .domicileSevereDisability => 50 / 100
  | .domicileAccentuatedDisability => 75 / 100
  | .greenhouseSilo2026 fy => if fy < 2026 then 1 else if fy ≤ 2027 then 0 else 50 / 100

/-- Full input for `Art. 457` residential building taxable value calculation. -/
structure Building457Input where
  buildingType            : BuildingType457
  hasAllUtilities         : Bool
  roomKind                : RoomKind457 := .standard
  surface                 : SurfaceInput457
  zone                    : LocalityZone
  rank                    : LocalityRank
  refYear                 : Nat := 2026
  origCompletionYear      : Nat := 2010
  majorRenovReceptionYear : Option Nat := none
  renovValueIncreaseRatio : Rat := 0
  relief                  : BuildingRelief456 := .none
deriving DecidableEq, Repr

/-- Exact `Art. 457(2)–(6^2)` taxable value in lei (before applying the local council rate). -/
def taxableValue457 (b : Building457Input) : Rat :=
  let area := surfaceSqm457 b.surface
  let baseUnit := unitValue457 b.buildingType b.hasAllUtilities * roomFactor457 b.roomKind
  let effYear := effectiveCompletionYear457 b.origCompletionYear b.majorRenovReceptionYear b.renovValueIncreaseRatio
  area * baseUnit * zoneCoeff457 b.zone b.rank * ageMultiplier457 b.refYear effYear

/-- Validate local council rate for residential buildings (`Art. 457(1)` band `[0.08%, 0.2%]`
    and `Art. 457(1^1)` 2025 floor rule). -/
def validateRate457 (localRate : Option Rat) (prior2025Rate : Option Rat := none) : Verdict Rat :=
  match localRate with
  | none => .blocked (.missing [fkLocalBuildingResRate])
  | some r =>
      if r < rateResMin || rateResMax < r then
        .blocked conflictBand457
      else match prior2025Rate with
        | some r25 => if r < r25 then .blocked conflictFloor457_2025 else .value r
        | none => .value r

/-- Exact `Art. 457` residential building tax for individuals (PF), in lei. -/
def evalBuildingTaxResPF (b : Building457Input) (localRate : Option Rat)
    (prior2025Rate : Option Rat := none) : Verdict Rat :=
  let area := surfaceSqm457 b.surface
  if area < 0 then .blocked conflictNegativeBase
  else match validateRate457 localRate prior2025Rate with
    | .blocked why => .blocked why
    | .ask q y n => .ask q (y.collapse) (n.collapse) -- unreachable for validateRate457
    | .value r => .value (taxableValue457 b * r * reliefMultiplier456 b.relief)

theorem art457_missing_rate_blocks (b : Building457Input) (harea : 0 ≤ surfaceSqm457 b.surface) :
    evalBuildingTaxResPF b none none = .blocked (.missing [fkLocalBuildingResRate]) := by
  unfold evalBuildingTaxResPF validateRate457
  have hnotlt : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  simp [hnotlt]

theorem art457_out_of_band_conflicts (b : Building457Input) (r : Rat)
    (harea : 0 ≤ surfaceSqm457 b.surface) (hout : r < rateResMin ∨ rateResMax < r) :
    evalBuildingTaxResPF b (some r) none = .blocked conflictBand457 := by
  unfold evalBuildingTaxResPF validateRate457
  have hnotlt : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  rcases hout with hlo | hhi
  · simp [hnotlt, hlo]
  · simp [hnotlt, hhi]

theorem art457_floor2025_conflicts (b : Building457Input)
    (harea : 0 ≤ surfaceSqm457 b.surface) :
    evalBuildingTaxResPF b (some (10 / 10000)) (some (12 / 10000)) = .blocked conflictFloor457_2025 := by
  unfold evalBuildingTaxResPF validateRate457 rateResMin rateResMax
  have hnotlt : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  have h1 : ¬((10 / 10000 : Rat) < 8 / 10000) := by decide +kernel
  have h2 : ¬((20 / 10000 : Rat) < 10 / 10000) := by decide +kernel
  have h3 : (10 / 10000 : Rat) < 12 / 10000 := by decide +kernel
  simp [hnotlt, h1, h2, h3]

/-- Universal rate-band sandwich theorem (`Art. 457(1)`): for any valid local rate `r ∈ [0.08%, 0.2%]`
    and non-negative taxable value (no special relief), `0.08% * V ≤ tax ≤ 0.2% * V`. -/
theorem art457_rate_band_sandwich (b : Building457Input) (r : Rat)
    (harea : 0 ≤ surfaceSqm457 b.surface)
    (hrel : b.relief = .none)
    (hlo : rateResMin ≤ r) (hhi : r ≤ rateResMax) :
    ∃ tax : Rat,
      evalBuildingTaxResPF b (some r) none = .value tax ∧
      taxableValue457 b * rateResMin ≤ tax ∧
      tax ≤ taxableValue457 b * rateResMax := by
  have hnotlt_a : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  have hnotlt_r : ¬(r < rateResMin) := Rat.not_lt.mpr hlo
  have hnotgt_r : ¬(rateResMax < r) := Rat.not_lt.mpr hhi
  have hv0 : 0 ≤ taxableValue457 b := by
    unfold taxableValue457
    have hu : 0 ≤ unitValue457 b.buildingType b.hasAllUtilities := by
      cases b.buildingType <;> cases b.hasAllUtilities <;> decide +kernel
    have hrf : 0 ≤ roomFactor457 b.roomKind := by
      cases b.roomKind <;> decide +kernel
    have hzc : 0 ≤ zoneCoeff457 b.zone b.rank := Rat.le_of_lt (zoneCoeff457_pos b.zone b.rank)
    have ham : 0 ≤ ageMultiplier457 b.refYear
        (effectiveCompletionYear457 b.origCompletionYear b.majorRenovReceptionYear b.renovValueIncreaseRatio) :=
      Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 75 / 100) (ageMultiplier457_bounds _ _).1
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg harea (Rat.mul_nonneg hu hrf)) hzc) ham
  refine ⟨taxableValue457 b * r, ?_, rat_mul_le_mul_of_nonneg_left hlo hv0, rat_mul_le_mul_of_nonneg_left hhi hv0⟩
  unfold evalBuildingTaxResPF validateRate457
  simp [hnotlt_a, hnotlt_r, hnotgt_r, hrel, reliefMultiplier456]

/-- Concrete 2026 Bucharest Zone A apartment check: 70 sqm usable (`* 1.4 = 98 sqm` gross),
    Type A with utilities (`2677 lei/mp`), Rank 0 Zone A (`2.60`), built 1975 (age 51 -> `0.85`),
    local rate `0.1%` (`1/1000`). -/
theorem art457_2026_bucharest_example :
    let apt : Building457Input := {
      buildingType := .typeA
      hasAllUtilities := true
      surface := .usableAreaConverted 70
      zone := .zoneA
      rank := .rank0
      refYear := 2026
      origCompletionYear := 1975
    }
    taxableValue457 apt = 98 * 2677 * (260 / 100) * (85 / 100) ∧
    evalBuildingTaxResPF apt (some (1 / 1000)) (some (1 / 1000)) =
      .value (98 * 2677 * (260 / 100) * (85 / 100) * (1 / 1000)) := by
  decide +kernel

/-- Art. 456(3), (3^1), OUG 52/2026 Art. I pt. 3. The relief fraction changes in 2028. -/
theorem art456_3_greenhouse_2026_vs_2027 :
    let b26 : Building457Input := {
      buildingType := .typeC, hasAllUtilities := false,
      surface := .grossFloorArea 100, zone := .zoneD, rank := .rankV,
      refYear := 2026, origCompletionYear := 2020, relief := .greenhouseSilo2026 2026
    }
    evalBuildingTaxResPF b26 (some (1 / 1000)) none = .value 0 ∧
    reliefMultiplier456 (.greenhouseSilo2026 2027) = 0 ∧
    reliefMultiplier456 (.greenhouseSilo2026 2028) = 1 / 2 := by
  decide +kernel

/-! ### `Art. 458` — Non-Residential Buildings Owned by Individuals (PF) -/

/-- Validate local council rate for non-residential PF buildings (`Art. 458(1)` band `[0.2%, 1.3%]`
    and `Art. 458(2)` 2025 floor rule). -/
def validateRate458 (localRate : Option Rat) (prior2025Rate : Option Rat := none) : Verdict Rat :=
  match localRate with
  | none => .blocked (.missing [fkLocalBuildingNonResRate])
  | some r =>
      if r < rateNonResMin || rateNonResMax < r then
        .blocked conflictBand458
      else match prior2025Rate with
        | some r25 => if r < r25 then .blocked conflictFloor458_2025 else .value r
        | none => .value r

/-- Valuation status for `Art. 458` non-residential PF buildings:
    - `recentWithin5Years valLei`: valuation report / new build / acquisition deed within last 5 years (`Art. 458(1)`).
    - `staleOrMissing notifiedByOct31`: no report submitted by first payment deadline (`Art. 458(4)`):
      - `notifiedByOct31 = none` -> `.blocked (.missing [fkFiscalNotificationStatus])`
      - `notifiedByOct31 = some true` -> **2%** over `taxableValue457`!
      - `notifiedByOct31 = some false` -> normal `Art. 458(1)` local rate over `taxableValue457`! -/
inductive ValuationStatus458 where
  | recentWithin5Years (valLei : Rat)
  | staleOrMissing (notifiedByOct31 : Option Bool)
deriving DecidableEq, Repr

/-- Exact `Art. 458` non-residential building tax for individuals (PF), in lei. -/
def evalBuildingTaxNonResPF (b457 : Building457Input) (valStatus : ValuationStatus458)
    (localNonResRate : Option Rat) (prior2025Rate : Option Rat := none) : Verdict Rat :=
  match valStatus with
  | .recentWithin5Years valLei =>
      if valLei < 0 then .blocked conflictNegativeBase
      else match validateRate458 localNonResRate prior2025Rate with
        | .blocked why => .blocked why
        | .ask q y n => .ask q y n
        | .value r => .value (valLei * r)
  | .staleOrMissing notifiedOpt =>
      if surfaceSqm457 b457.surface < 0 then .blocked conflictNegativeBase
      else match notifiedOpt with
        | none => .blocked (.missing [fkFiscalNotificationStatus])
        | some true =>
            -- Art. 458(4): 2% applied to Art. 457 taxable value (does not even depend on local HCL rate!)
            .value (taxableValue457 b457 * rateNonResFallbackPF)
        | some false =>
            -- Art. 458(4) last sentence: if NOT notified by Oct 31, normal Art. 458(1) rate over Art. 457 value
            match validateRate458 localNonResRate prior2025Rate with
            | .blocked why => .blocked why
            | .ask q y n => .ask q y n
            | .value r => .value (taxableValue457 b457 * r)

theorem art458_band_sandwich (b : Building457Input) (val r : Rat)
    (hv : 0 ≤ val) (hlo : rateNonResMin ≤ r) (hhi : r ≤ rateNonResMax) :
    ∃ tax : Rat,
      evalBuildingTaxNonResPF b (.recentWithin5Years val) (some r) none = .value tax ∧
      val * rateNonResMin ≤ tax ∧ tax ≤ val * rateNonResMax := by
  have hnv : ¬(val < 0) := Rat.not_lt.mpr hv
  have hnlo : ¬(r < rateNonResMin) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateNonResMax < r) := Rat.not_lt.mpr hhi
  refine ⟨val * r, ?_, rat_mul_le_mul_of_nonneg_left hlo hv, rat_mul_le_mul_of_nonneg_left hhi hv⟩
  unfold evalBuildingTaxNonResPF validateRate458
  simp [hnv, hnlo, hnhi]

/-- Universal theorem (`Art. 458(4)`): the 2% stale-valuation penalty (when notified by Oct 31)
    STRICTLY exceeds the tax computed under ANY valid normal `Art. 458(1)` rate `r ∈ [0.2%, 1.3%]`
    on the same positive `Art. 457` taxable value! -/
theorem art458_notified_2pct_strictly_exceeds_normal (b : Building457Input) (r : Rat)
    (harea : 0 ≤ surfaceSqm457 b.surface) (hvpos : 0 < taxableValue457 b)
    (hlo : rateNonResMin ≤ r) (hhi : r ≤ rateNonResMax) :
    ∃ taxPen taxNorm : Rat,
      evalBuildingTaxNonResPF b (.staleOrMissing (some true)) (some r) none = .value taxPen ∧
      evalBuildingTaxNonResPF b (.staleOrMissing (some false)) (some r) none = .value taxNorm ∧
      taxNorm < taxPen := by
  have hna : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  have hnlo : ¬(r < rateNonResMin) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateNonResMax < r) := Rat.not_lt.mpr hhi
  have hrlt : r < rateNonResFallbackPF :=
    rat_lt_of_le_of_lt hhi (by decide +kernel : rateNonResMax < rateNonResFallbackPF)
  refine ⟨taxableValue457 b * rateNonResFallbackPF, taxableValue457 b * r, ?_, ?_,
          rat_mul_lt_mul_of_pos_left hrlt hvpos⟩
  · unfold evalBuildingTaxNonResPF; simp [hna]
  · unfold evalBuildingTaxNonResPF validateRate458; simp [hna, hnlo, hnhi]

theorem art458_missing_notification_blocks (b : Building457Input)
    (harea : 0 ≤ surfaceSqm457 b.surface) (r : Option Rat) :
    evalBuildingTaxNonResPF b (.staleOrMissing none) r none =
      .blocked (.missing [fkFiscalNotificationStatus]) := by
  unfold evalBuildingTaxNonResPF
  have hna : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  simp [hna]

theorem art458_missing_and_out_of_band (b : Building457Input) (val : Rat) (hv : 0 ≤ val) :
    evalBuildingTaxNonResPF b (.recentWithin5Years val) none none =
      .blocked (.missing [fkLocalBuildingNonResRate]) ∧
    evalBuildingTaxNonResPF b (.recentWithin5Years val) (some (1 / 1000)) none =
      .blocked conflictBand458 ∧
    evalBuildingTaxNonResPF b (.recentWithin5Years val) (some (14 / 1000)) none =
      .blocked conflictBand458 ∧
    evalBuildingTaxNonResPF b (.recentWithin5Years val) (some (5 / 1000)) (some (8 / 1000)) =
      .blocked conflictFloor458_2025 := by
  have hnv : ¬(val < 0) := Rat.not_lt.mpr hv
  have h1 : (1 / 1000 : Rat) < rateNonResMin := by decide +kernel
  have h2 : rateNonResMax < (14 / 1000 : Rat) := by decide +kernel
  have h3a : ¬((5 / 1000 : Rat) < rateNonResMin) := by decide +kernel
  have h3b : ¬(rateNonResMax < (5 / 1000 : Rat)) := by decide +kernel
  have h3c : (5 / 1000 : Rat) < (8 / 1000 : Rat) := by decide +kernel
  unfold evalBuildingTaxNonResPF validateRate458
  simp [hnv, h1, h2, h3a, h3b, h3c]

/-! ### `Art. 459` — Mixed-Use Buildings Owned by Individuals (PF) -/

/-- Mixed-use declaration status under `Art. 459(1)–(3)` (2026 verbatim text):
    - `fiscalDomicileNoActivity`: `Art. 459(2)` — taxed 100% under `Art. 457`.
    - `declaredNonResArea nonResSqm`: `Art. 459(1)` — residential area taxed under `Art. 457`,
      non-residential area taxed at `Art. 458` local rate applied to `Art. 457` taxable value
      (no separate valuation report required!).
    - `undeclaredNonResArea`: `Art. 459(3)` — flat `0.3%` applied to full `Art. 457` taxable value. -/
inductive MixedUseStatus459 where
  | fiscalDomicileNoActivity
  | declaredNonResArea (nonResSqm : Rat)
  | undeclaredNonResArea
deriving DecidableEq, Repr

/-- Exact `Art. 459` mixed-use building tax for individuals (PF), in lei. -/
def evalBuildingTaxMixedPF (b457 : Building457Input) (status : MixedUseStatus459)
    (localResRate : Option Rat) (localNonResRate : Option Rat)
    (prior2025Res : Option Rat := none) (prior2025NonRes : Option Rat := none) : Verdict Rat :=
  let totalArea := surfaceSqm457 b457.surface
  if totalArea < 0 then .blocked conflictNegativeBase
  else match status with
    | .fiscalDomicileNoActivity =>
        -- Art. 459(2): taxed identically to Art. 457
        evalBuildingTaxResPF b457 localResRate prior2025Res
    | .declaredNonResArea nonResSqm =>
        if nonResSqm < 0 || totalArea < nonResSqm then
          .blocked conflictMixedAreaSum
        else
          let resSqm := totalArea - nonResSqm
          let bRes : Building457Input := { b457 with surface := .grossFloorArea resSqm }
          let bNonRes : Building457Input := { b457 with surface := .grossFloorArea nonResSqm }
          match validateRate457 localResRate prior2025Res with
          | .blocked why => .blocked why
          | .ask q y n => .ask q y n
          | .value rRes =>
              match validateRate458 localNonResRate prior2025NonRes with
              | .blocked why => .blocked why
              | .ask q y n => .ask q y n
              | .value rNonRes =>
                  .value (taxableValue457 bRes * rRes * reliefMultiplier456 b457.relief +
                          taxableValue457 bNonRes * rNonRes)
    | .undeclaredNonResArea =>
        -- Art. 459(3): flat 0.3% on full Art. 457 taxable value (no local rate needed!)
        .value (taxableValue457 b457 * rateMixedUndeclPF)

theorem art459_domicile_no_activity_eq_art457 (b : Building457Input)
    (harea : 0 ≤ surfaceSqm457 b.surface) (rRes rNonRes pRes pNonRes : Option Rat) :
    evalBuildingTaxMixedPF b .fiscalDomicileNoActivity rRes rNonRes pRes pNonRes =
      evalBuildingTaxResPF b rRes pRes := by
  unfold evalBuildingTaxMixedPF
  have hna : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  simp [hna]

theorem art459_nonres_exceeds_total_conflicts (b : Building457Input) (nonRes : Rat)
    (harea : 0 ≤ surfaceSqm457 b.surface) (hgt : surfaceSqm457 b.surface < nonRes) :
    evalBuildingTaxMixedPF b (.declaredNonResArea nonRes) (some (1 / 1000)) (some (5 / 1000)) =
      .blocked conflictMixedAreaSum := by
  unfold evalBuildingTaxMixedPF
  have hna : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  simp [hna, hgt]

/-- `Art. 459(3)` undeclared mixed-use `0.3%` rate strictly exceeds the maximum `Art. 457(1)`
    residential rate `0.2%` on any positive building value! -/
theorem art459_undeclared_exceeds_max_residential (b : Building457Input)
    (harea : 0 ≤ surfaceSqm457 b.surface) (hvpos : 0 < taxableValue457 b) (hrel : b.relief = .none) :
    ∃ taxUndecl taxMaxRes : Rat,
      evalBuildingTaxMixedPF b .undeclaredNonResArea none none = .value taxUndecl ∧
      evalBuildingTaxResPF b (some rateResMax) none = .value taxMaxRes ∧
      taxMaxRes < taxUndecl := by
  have hna : ¬(surfaceSqm457 b.surface < 0) := Rat.not_lt.mpr harea
  have hlt : rateResMax < rateMixedUndeclPF := by decide +kernel
  refine ⟨taxableValue457 b * rateMixedUndeclPF, taxableValue457 b * rateResMax, ?_, ?_,
          rat_mul_lt_mul_of_pos_left hlt hvpos⟩
  · unfold evalBuildingTaxMixedPF; simp [hna]
  · unfold evalBuildingTaxResPF validateRate457 rateResMin rateResMax
    have h1 : ¬((20 / 10000 : Rat) < 8 / 10000) := by decide +kernel
    have h2 : ¬((20 / 10000 : Rat) < 20 / 10000) := by decide +kernel
    simp [hna, h1, h2, hrel, reliefMultiplier456]

/-- Concrete `Art. 459(1)` declared split check: 100 sqm Type A Rank 0 Zone A (60 sqm res at `0.1%`,
    40 sqm non-res at `0.5%`, both over `Art. 457` value without requiring an appraisal report!). -/
theorem art459_1_declared_split_exact :
    let b : Building457Input := {
      buildingType := .typeA, hasAllUtilities := true,
      surface := .grossFloorArea 100, zone := .zoneA, rank := .rank0,
      refYear := 2026, origCompletionYear := 2015
    }
    evalBuildingTaxMixedPF b (.declaredNonResArea 40) (some (1 / 1000)) (some (5 / 1000)) =
      .value (60 * 2677 * (260 / 100) * (1 / 1000) + 40 * 2677 * (260 / 100) * (5 / 1000)) := by
  decide +kernel

/-! ### `Art. 460` — Buildings Owned/Held by Legal Persons (PJ) -/

/-- Usage regime for a building owned/held by a legal person (`Art. 460(1)–(4)`). -/
inductive BuildingUsePJ where
  | residential (valLei : Rat)
  | nonResidential (valLei : Rat)
  | nonResidentialAgricultural (valLei : Rat)  -- Art. 460(3): fixed 0.4%
  | mixed (resValLei : Rat) (nonResValLei : Rat) (nonResIsAgricultural : Bool) -- Art. 460(4)
deriving DecidableEq, Repr

def totalTaxableValuePJ : BuildingUsePJ → Rat
  | .residential v => v
  | .nonResidential v => v
  | .nonResidentialAgricultural v => v
  | .mixed r nr _ => r + nr

def validValuesPJ : BuildingUsePJ → Bool
  | .residential v => decide (0 ≤ v)
  | .nonResidential v => decide (0 ≤ v)
  | .nonResidentialAgricultural v => decide (0 ≤ v)
  | .mixed r nr _ => decide (0 ≤ r) && decide (0 ≤ nr)

/-- Full input for `Art. 460` legal-person building tax. -/
structure BuildingPJInput where
  use                  : BuildingUsePJ
  revaluedWithin5Years : Bool
  notifiedByOct31      : Option Bool  -- Art. 460(8): required for 5% penalty rate!
  inBankruptcy         : Bool := false -- Art. 460(7): final bankruptcy judgment exempts from 5-yr revaluation
  exemptArt456_1       : Bool := false -- Art. 460(7^1): Art. 456(1) exempt buildings exempt from 5-yr revaluation
  localResRate         : Option Rat := none
  localNonResRate      : Option Rat := none
deriving DecidableEq, Repr

private def validateRate460Res (rOpt : Option Rat) : Verdict Rat :=
  match rOpt with
  | none => .blocked (.missing [fkLocalBuildingPJResRate])
  | some r => if r < rateResMin || rateResMax < r then .blocked conflictBand460Res else .value r

private def validateRate460NonRes (rOpt : Option Rat) : Verdict Rat :=
  match rOpt with
  | none => .blocked (.missing [fkLocalBuildingPJNonResRate])
  | some r => if r < rateNonResMin || rateNonResMax < r then .blocked conflictBand460NonRes else .value r

private def evalNormalPJTax (use : BuildingUsePJ) (rResOpt rNonResOpt : Option Rat) : Verdict Rat :=
  match use with
  | .residential v =>
      match validateRate460Res rResOpt with
      | .blocked w => .blocked w
      | .ask q y n => .ask q y n
      | .value r => .value (v * r)
  | .nonResidential v =>
      match validateRate460NonRes rNonResOpt with
      | .blocked w => .blocked w
      | .ask q y n => .ask q y n
      | .value r => .value (v * r)
  | .nonResidentialAgricultural v =>
      -- Art. 460(3): fixed statutory 0.4% (independent of local HCL rate!)
      .value (v * rateAgriPJ)
  | .mixed rv nrv isAgri =>
      match validateRate460Res rResOpt with
      | .blocked w => .blocked w
      | .ask q y n => .ask q y n
      | .value rRes =>
          if isAgri then
            .value (rv * rRes + nrv * rateAgriPJ)
          else
            match validateRate460NonRes rNonResOpt with
            | .blocked w => .blocked w
            | .ask q y n => .ask q y n
            | .value rNonRes => .value (rv * rRes + nrv * rNonRes)

/-- Exact `Art. 460` legal-person building tax evaluation in lei, implementing:
    - `Art. 460(7^1)` Art. 456(1) exemption (`0`, no 5-year revaluation penalty)
    - `Art. 460(7)` bankruptcy carve-out (normal rate applies even without 5-year revaluation)
    - `Art. 460(6),(8)` 5-year revaluation penalty (`5%` ONLY if fiscal organ notified owner by Oct 31;
      blocks `.missing` if notification status unknown; falls back to normal rate if not notified!). -/
def evalBuildingTaxPJ (inp : BuildingPJInput) : Verdict Rat :=
  if !validValuesPJ inp.use then .blocked conflictNegativeBase
  else if inp.exemptArt456_1 then .value 0
  else if !inp.revaluedWithin5Years && !inp.inBankruptcy then
    match inp.notifiedByOct31 with
    | none => .blocked (.missing [fkFiscalNotificationStatus])
    | some true => .value (totalTaxableValuePJ inp.use * ratePenaltyPJ5Pct)
    | some false => evalNormalPJTax inp.use inp.localResRate inp.localNonResRate
  else
    evalNormalPJTax inp.use inp.localResRate inp.localNonResRate

/-- Universal theorem (`Art. 460(8)`): an un-revalued non-bankrupt PJ building whose owner was
    notified by Oct 31 ALWAYS incurs the exact 5% penalty rate, strictly exceeding ANY valid
    normal non-residential rate (`≤ 1.3%`) on a positive taxable value! -/
theorem art460_5pct_penalty_strictly_exceeds_normal (v r : Rat)
    (hvpos : 0 < v) (hlo : rateNonResMin ≤ r) (hhi : r ≤ rateNonResMax) :
    let base : BuildingPJInput := {
      use := .nonResidential v
      revaluedWithin5Years := false
      notifiedByOct31 := some true
      localNonResRate := some r
    }
    let unnotified : BuildingPJInput := { base with notifiedByOct31 := some false }
    ∃ taxPen taxNorm : Rat,
      evalBuildingTaxPJ base = .value taxPen ∧
      evalBuildingTaxPJ unnotified = .value taxNorm ∧
      taxPen = v * (5 / 100) ∧
      taxNorm < taxPen := by
  have hv0 : 0 ≤ v := Rat.le_of_lt hvpos
  have hnlo : ¬(r < rateNonResMin) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateNonResMax < r) := Rat.not_lt.mpr hhi
  have hrlt : r < ratePenaltyPJ5Pct :=
    rat_lt_of_le_of_lt hhi (by decide +kernel : rateNonResMax < ratePenaltyPJ5Pct)
  refine ⟨v * ratePenaltyPJ5Pct, v * r, ?_, ?_, rfl, rat_mul_lt_mul_of_pos_left hrlt hvpos⟩
  · unfold evalBuildingTaxPJ validValuesPJ totalTaxableValuePJ
    simp [hv0]
  · unfold evalBuildingTaxPJ validValuesPJ evalNormalPJTax validateRate460NonRes
    simp [hv0, hnlo, hnhi]

/-- Universal theorem (`Art. 460(7)`): a legal person under a final bankruptcy judgment is exempt
    from the 5-year revaluation requirement and NEVER pays the 5% penalty even when notified! -/
theorem art460_bankruptcy_blocks_5pct_penalty (v r : Rat)
    (hv : 0 ≤ v) (hlo : rateNonResMin ≤ r) (hhi : r ≤ rateNonResMax) :
    evalBuildingTaxPJ {
      use := .nonResidential v
      revaluedWithin5Years := false
      notifiedByOct31 := some true
      inBankruptcy := true
      localNonResRate := some r
    } = .value (v * r) := by
  have hnlo : ¬(r < rateNonResMin) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateNonResMax < r) := Rat.not_lt.mpr hhi
  unfold evalBuildingTaxPJ validValuesPJ evalNormalPJTax validateRate460NonRes
  simp [hv, hnlo, hnhi]

/-- Universal theorem (`Art. 460(7^1)`): Art. 456(1) exempt building owes 0 even if un-revalued & notified. -/
theorem art460_exempt_carveout (use : BuildingUsePJ) (hval : validValuesPJ use = true) :
    evalBuildingTaxPJ {
      use := use
      revaluedWithin5Years := false
      notifiedByOct31 := some true
      exemptArt456_1 := true
    } = .value 0 := by
  unfold evalBuildingTaxPJ
  simp [hval]

/-- `Art. 460(3)` agricultural non-residential PJ building uses fixed statutory `0.4%` with no HCL rate needed. -/
theorem art460_agri_fixed_04pct (v : Rat) (hv : 0 ≤ v) :
    evalBuildingTaxPJ {
      use := .nonResidentialAgricultural v
      revaluedWithin5Years := true
      notifiedByOct31 := none
      localResRate := none
      localNonResRate := none
    } = .value (v * (4 / 1000)) := by
  unfold evalBuildingTaxPJ validValuesPJ evalNormalPJTax rateAgriPJ
  simp [hv]

/-- `Art. 460(8)` missing fiscal-organ notification status blocks evaluation when not revalued in 5 years. -/
theorem art460_unrevalued_missing_notice_blocks (v : Rat) (hv : 0 ≤ v) :
    evalBuildingTaxPJ {
      use := .nonResidential v
      revaluedWithin5Years := false
      notifiedByOct31 := none
      localNonResRate := some (1 / 100)
    } = .blocked (.missing [fkFiscalNotificationStatus]) := by
  unfold evalBuildingTaxPJ validValuesPJ
  simp [hv]

/-- Universal theorem (`Art. 460(4)`): revalued mixed-use PJ building tax equals the exact sum of
    its residential tax (`Art. 460(1)`) and non-residential/agricultural tax (`Art. 460(2)/(3)`). -/
theorem art460_4_mixed_additivity (rv nrv rRes rNonRes : Rat)
    (hrv : 0 ≤ rv) (hnrv : 0 ≤ nrv)
    (hResLo : rateResMin ≤ rRes) (hResHi : rRes ≤ rateResMax)
    (hNrLo : rateNonResMin ≤ rNonRes) (hNrHi : rNonRes ≤ rateNonResMax) :
    evalBuildingTaxPJ {
      use := .mixed rv nrv false
      revaluedWithin5Years := true
      notifiedByOct31 := none
      localResRate := some rRes
      localNonResRate := some rNonRes
    } = .value (rv * rRes + nrv * rNonRes) ∧
    evalBuildingTaxPJ {
      use := .mixed rv nrv true
      revaluedWithin5Years := true
      notifiedByOct31 := none
      localResRate := some rRes
      localNonResRate := none
    } = .value (rv * rRes + nrv * rateAgriPJ) := by
  have h1 : ¬(rRes < rateResMin) := Rat.not_lt.mpr hResLo
  have h2 : ¬(rateResMax < rRes) := Rat.not_lt.mpr hResHi
  have h3 : ¬(rNonRes < rateNonResMin) := Rat.not_lt.mpr hNrLo
  have h4 : ¬(rateNonResMax < rNonRes) := Rat.not_lt.mpr hNrHi
  unfold evalBuildingTaxPJ validValuesPJ evalNormalPJTax validateRate460Res validateRate460NonRes
  simp [hrv, hnrv, h1, h2, h3, h4]

/-- Applicable Art. 461(4) text. OUG 52/2026 Art. I pt. 7 and XV(1) remove
    the surcharge on publication. Historical inputs count six-month intervals or fractions. -/
def nonDeclarationSurcharge461 (lawDay : Day) (initialTax : Rat) (delay6MonthIntervals : Nat) : Rat :=
  if lawDay < ymd 2026 12 11 then initialTax * (1 + (delay6MonthIntervals : Rat) * (30 / 100))
  else initialTax

theorem art461_4_non_declaration_examples :
    nonDeclarationSurcharge461 (ymd 2026 12 10) 1000 0 = 1000 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 10) 1000 1 = 1300 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 10) 1000 2 = 1600 ∧
    nonDeclarationSurcharge461 (ymd 2026 12 11) 1000 2 = 1000 := by
  decide +kernel

/-!
## 5. Land Tax (`Arts. 463–467`)
-/

/-- Land use categories registered in the agricultural register (`Art. 465(2),(4),(7),(7^1)`). -/
inductive LandUseCategory where
  | construction          -- Terenuri cu construcții
  | arable                -- Teren arabil
  | pasture               -- Pășune
  | hayfield              -- Fâneață
  | vineyard              -- Vie
  | orchard               -- Livadă
  | forest                -- Pădure sau alt teren cu vegetație forestieră
  | water                 -- Teren cu apă
  | roadsRailways         -- Drumuri și căi ferate
  | nonProductive         -- Teren neproductiv
  | economicBeach         -- Plaja folosită pentru activități economice
  | religiousNonEconomic  -- Art. 465(7^1): assimilated to non-productive (0)
deriving DecidableEq, Repr

/-- Exact 24-cell statutory `(minLeiHa, maxLeiHa)` band table from `Art. 465(2)` for intravilan land
    with constructions (`terenuri cu construcții`), in lei/hectare. -/
def intravilanConstrBand465_2 (z : LocalityZone) (r : LocalityRank) : Rat × Rat :=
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

theorem intravilanConstrBand_wellFormed (z : LocalityZone) (r : LocalityRank) :
    let (lo, hi) := intravilanConstrBand465_2 z r
    (0 : Rat) < lo ∧ lo < hi := by
  cases z <;> cases r <;> decide +kernel

/-- Exact 2026 fixed lei/ha table from `Art. 465(4)` for intravilan land in non-construction categories. -/
def intravilanOtherUnitTax465_4 (cat : LandUseCategory) (z : LocalityZone) : Rat :=
  match cat, z with
  | .arable, .zoneA        => 75 | .arable, .zoneB        => 56 | .arable, .zoneC        => 51 | .arable, .zoneD        => 41
  | .pasture, .zoneA       => 56 | .pasture, .zoneB       => 51 | .pasture, .zoneC       => 41 | .pasture, .zoneD       => 36
  | .hayfield, .zoneA      => 56 | .hayfield, .zoneB      => 51 | .hayfield, .zoneC      => 41 | .hayfield, .zoneD      => 36
  | .vineyard, .zoneA      => 122 | .vineyard, .zoneB     => 94 | .vineyard, .zoneC      => 75 | .vineyard, .zoneD      => 51
  | .orchard, .zoneA       => 143 | .orchard, .zoneB      => 122 | .orchard, .zoneC      => 94 | .orchard, .zoneD       => 75
  | .forest, .zoneA        => 75 | .forest, .zoneB        => 56 | .forest, .zoneC        => 51 | .forest, .zoneD        => 41
  | .water, .zoneA         => 41 | .water, .zoneB         => 36 | .water, .zoneC         => 22 | .water, .zoneD         => 0
  | .economicBeach, .zoneA => 41 | .economicBeach, .zoneB => 36 | .economicBeach, .zoneC => 22 | .economicBeach, .zoneD => 0
  | .roadsRailways, _      => 0
  | .nonProductive, _      => 0
  | .religiousNonEconomic, _ => 0
  | .construction, _       => 0 -- Handled by Art. 465(2)

/-- Exact rank correction coefficient from `Art. 465(5)` for intravilan non-construction land. -/
def rankCoeff465_5 : LocalityRank → Rat
  | .rank0   => 8
  | .rankI   => 5
  | .rankII  => 4
  | .rankIII => 3
  | .rankIV  => 110 / 100
  | .rankV   => 1

theorem rankCoeff465_5_strict_monotone :
    rankCoeff465_5 .rankV < rankCoeff465_5 .rankIV ∧
    rankCoeff465_5 .rankIV < rankCoeff465_5 .rankIII ∧
    rankCoeff465_5 .rankIII < rankCoeff465_5 .rankII ∧
    rankCoeff465_5 .rankII < rankCoeff465_5 .rankI ∧
    rankCoeff465_5 .rankI < rankCoeff465_5 .rank0 := by
  decide +kernel

/-- Exact 2026 statutory `(minLeiHa, maxLeiHa)` band table from `Art. 465(7)` for extravilan land. -/
def extravilanBand465_7 : LandUseCategory → Rat × Rat
  | .construction         => ( 60,  83)
  | .arable               => (112, 134)
  | .pasture              => ( 54,  75)
  | .hayfield             => ( 54,  75)
  | .vineyard             => (129, 148)
  | .orchard              => (129, 150)
  | .forest               => ( 22,  43)
  | .water                => (  3,  15)
  | .economicBeach        => (  3,  15)
  | .roadsRailways        => (  0,   0)
  | .nonProductive        => (  0,   0)
  | .religiousNonEconomic => (  0,   0)

theorem extravilanBand_wellFormed (cat : LandUseCategory) :
    let (lo, hi) := extravilanBand465_7 cat
    (0 : Rat) ≤ lo ∧ lo ≤ hi := by
  cases cat <;> decide +kernel

/-- Location of land parcel (intravilan vs extravilan). -/
inductive LandLocation where
  | intravilan
  | extravilan
deriving DecidableEq, Repr

/-- Input for `Art. 465` land tax calculation. -/
structure LandTaxInput where
  location         : LandLocation
  category         : LandUseCategory
  areaHa           : Rat
  zone             : LocalityZone
  rank             : LocalityRank
  localUnitTaxLeiHa : Option Rat := none -- Required for Art. 465(2) and non-zero Art. 465(7)
  -- Art. 465(6) exception for legal persons with agricultural activity on intravilan non-construction land:
  isLegalPerson    : Bool := false
  hasAgriCharter   : Bool := false
  hasAgriRevExp    : Bool := false
deriving DecidableEq, Repr

private def evalExtravilanFormula (areaHa : Rat) (cat : LandUseCategory)
    (z : LocalityZone) (r : LocalityRank) (localUnitTax : Option Rat) : Verdict Rat :=
  let (lo, hi) := extravilanBand465_7 cat
  if hi == 0 then
    .value 0
  else match localUnitTax with
    | none => .blocked (.missing [fkLocalLandRate])
    | some u =>
        if u < lo || hi < u then .blocked conflictLandBand
        else .value (areaHa * u * zoneCoeff457 z r)

/-- Exact `Art. 465` land tax computation in lei covering all three regimes plus the `Art. 465(6)` PJ carve-out. -/
def evalLandTax (inp : LandTaxInput) : Verdict Rat :=
  if inp.areaHa < 0 then .blocked conflictNegativeBase
  else if inp.category == .religiousNonEconomic || inp.category == .nonProductive || inp.category == .roadsRailways then
    .value 0
  else match inp.location with
    | .extravilan =>
        evalExtravilanFormula inp.areaHa inp.category inp.zone inp.rank inp.localUnitTaxLeiHa
    | .intravilan =>
        if inp.category == .construction then
          let (lo, hi) := intravilanConstrBand465_2 inp.zone inp.rank
          match inp.localUnitTaxLeiHa with
          | none => .blocked (.missing [fkLocalLandRate])
          | some u =>
              if u < lo || hi < u then .blocked conflictLandBand
              else .value (inp.areaHa * u)
        else if inp.isLegalPerson && inp.hasAgriCharter && inp.hasAgriRevExp then
          -- Art. 465(6): PJ meeting BOTH cumulative agricultural conditions uses Art. 465(7) formula!
          evalExtravilanFormula inp.areaHa inp.category inp.zone inp.rank inp.localUnitTaxLeiHa
        else
          -- Art. 465(3)-(5): areaHa * table(4) * rankCoeff(5)
          .value (inp.areaHa * intravilanOtherUnitTax465_4 inp.category inp.zone * rankCoeff465_5 inp.rank)

/-- Universal theorem (`Art. 465(2)`): intravilan construction land tax lies within `[areaHa * min, areaHa * max]`
    for every valid local council unit rate. -/
theorem art465_intravilan_constr_sandwich (areaHa u : Rat) (z : LocalityZone) (r : LocalityRank)
    (ha : 0 ≤ areaHa)
    (hlo : (intravilanConstrBand465_2 z r).1 ≤ u)
    (hhi : u ≤ (intravilanConstrBand465_2 z r).2) :
    ∃ tax : Rat,
      evalLandTax { location := .intravilan, category := .construction, areaHa := areaHa,
                    zone := z, rank := r, localUnitTaxLeiHa := some u } = .value tax ∧
      areaHa * (intravilanConstrBand465_2 z r).1 ≤ tax ∧
      tax ≤ areaHa * (intravilanConstrBand465_2 z r).2 := by
  have hna : ¬(areaHa < 0) := Rat.not_lt.mpr ha
  have hnlo : ¬(u < (intravilanConstrBand465_2 z r).1) := Rat.not_lt.mpr hlo
  have hnhi : ¬((intravilanConstrBand465_2 z r).2 < u) := Rat.not_lt.mpr hhi
  refine ⟨areaHa * u, ?_, rat_mul_le_mul_of_nonneg_left hlo ha, rat_mul_le_mul_of_nonneg_left hhi ha⟩
  unfold evalLandTax
  simp [hna, hnlo, hnhi]

/-- Universal theorem (`Art. 465(7^1)`): non-productive, roads/railways, and religious non-economic land
    ALWAYS owe `0` lei even without a local council unit tax rate! -/
theorem art465_zero_categories_unconditional (loc : LandLocation) (areaHa : Rat)
    (z : LocalityZone) (r : LocalityRank) (ha : 0 ≤ areaHa) :
    evalLandTax { location := loc, category := .nonProductive, areaHa := areaHa, zone := z, rank := r } = .value 0 ∧
    evalLandTax { location := loc, category := .roadsRailways, areaHa := areaHa, zone := z, rank := r } = .value 0 ∧
    evalLandTax { location := loc, category := .religiousNonEconomic, areaHa := areaHa, zone := z, rank := r } = .value 0 := by
  have hna : ¬(areaHa < 0) := Rat.not_lt.mpr ha
  unfold evalLandTax
  simp [hna]

/-- `Art. 465(6)` cumulative switch test: a PJ owning 2 ha of intravilan arable land in Rank 0 Zone A
    switches from `2 * 75 * 8 = 1200 lei` to `Art. 465(7)` (`2 * 120 * 2.60 = 624 lei`) ONLY when BOTH
    charter AND accounting revenue/expenses conditions hold! -/
theorem art465_6_pj_agri_switch_boundary :
    let base : LandTaxInput := {
      location := .intravilan, category := .arable, areaHa := 2,
      zone := .zoneA, rank := .rank0, localUnitTaxLeiHa := some 120,
      isLegalPerson := true, hasAgriCharter := true, hasAgriRevExp := true
    }
    evalLandTax base = .value (2 * 120 * (260 / 100)) ∧
    evalLandTax { base with hasAgriRevExp := false } = .value 1200 ∧
    evalLandTax { base with hasAgriCharter := false } = .value 1200 ∧
    evalLandTax { base with isLegalPerson := false } = .value 1200 := by
  decide +kernel

theorem art465_extravilan_missing_and_conflict :
    evalLandTax { location := .extravilan, category := .arable, areaHa := 5, zone := .zoneB, rank := .rankII,
                  localUnitTaxLeiHa := none } = .blocked (.missing [fkLocalLandRate]) ∧
    evalLandTax { location := .extravilan, category := .arable, areaHa := 5, zone := .zoneB, rank := .rankII,
                  localUnitTaxLeiHa := some 111 } = .blocked conflictLandBand ∧
    evalLandTax { location := .extravilan, category := .arable, areaHa := 5, zone := .zoneB, rank := .rankII,
                  localUnitTaxLeiHa := some 135 } = .blocked conflictLandBand ∧
    evalLandTax { location := .extravilan, category := .arable, areaHa := 5, zone := .zoneB, rank := .rankII,
                  localUnitTaxLeiHa := some 120 } = .value (5 * 120 * (230 / 100)) := by
  decide +kernel

/-- Universal theorem (`Art. 465(7)`): extravilan arable land tax lies within
    `[areaHa * 112 * zoneCoeff457 z r, areaHa * 134 * zoneCoeff457 z r]` for any valid HCL unit tax. -/
theorem art465_extravilan_arable_sandwich (areaHa u : Rat) (z : LocalityZone) (r : LocalityRank)
    (ha : 0 ≤ areaHa) (hlo : 112 ≤ u) (hhi : u ≤ 134) :
    ∃ tax : Rat,
      evalLandTax { location := .extravilan, category := .arable, areaHa := areaHa,
                    zone := z, rank := r, localUnitTaxLeiHa := some u } = .value tax ∧
      areaHa * 112 * zoneCoeff457 z r ≤ tax ∧
      tax ≤ areaHa * 134 * zoneCoeff457 z r := by
  have hna : ¬(areaHa < 0) := Rat.not_lt.mpr ha
  have hnlo : ¬(u < 112) := Rat.not_lt.mpr hlo
  have hnhi : ¬(134 < u) := Rat.not_lt.mpr hhi
  have hzc : 0 ≤ zoneCoeff457 z r := Rat.le_of_lt (zoneCoeff457_pos z r)
  refine ⟨areaHa * u * zoneCoeff457 z r, ?_,
          Rat.mul_le_mul_of_nonneg_right (rat_mul_le_mul_of_nonneg_left hlo ha) hzc,
          Rat.mul_le_mul_of_nonneg_right (rat_mul_le_mul_of_nonneg_left hhi ha) hzc⟩
  unfold evalLandTax evalExtravilanFormula extravilanBand465_7
  simp [hna, hnlo, hnhi]

/-!
## 6. Vehicle Tax (`Arts. 468–472`, 2026 Pollution-Norm Overhaul)
-/

/-- Exact count of 200 cmc groups or fraction thereof (`Art. 470(2)`: "fiecare grupă de 200 cmc sau fracțiune"). -/
def groups200 (cc : Nat) : Nat :=
  if cc == 0 then 0 else (cc + 199) / 200

theorem groups200_zero : groups200 0 = 0 := by rfl

theorem groups200_exact_mul (k : Nat) : groups200 (k * 200) = k := by
  cases k with
  | zero => rfl
  | succ n =>
      unfold groups200
      have hne : ((n + 1) * 200 == 0) = false := by
        simp [Nat.mul_ne_zero]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

theorem groups200_ceiling_spec (cc : Nat) (hpos : 0 < cc) :
    (groups200 cc - 1) * 200 < cc ∧ cc ≤ groups200 cc * 200 := by
  unfold groups200
  have hne : (cc == 0) = false := by
    have : cc ≠ 0 := by omega
    simp [this]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem groups200_monotone {cc1 cc2 : Nat} (hle : cc1 ≤ cc2) :
    groups200 cc1 ≤ groups200 cc2 := by
  unfold groups200
  by_cases h1 : cc1 = 0
  · subst h1; simp
  · have h2 : cc2 ≠ 0 := by omega
    simp [h1, h2]
    omega

theorem groups200_boundaries :
    groups200 1 = 1 ∧ groups200 200 = 1 ∧ groups200 201 = 2 ∧
    groups200 1600 = 8 ∧ groups200 1601 = 9 ∧
    groups200 2000 = 10 ∧ groups200 2001 = 11 ∧
    groups200 2600 = 13 ∧ groups200 2601 = 14 ∧
    groups200 3000 = 15 ∧ groups200 3001 = 16 := by
  decide +kernel

/-- Five pollution/emission columns of the 2026 `Art. 470(2)` table. -/
inductive EmissionNorm470 where
  | nonEuroOrE0E3  -- Col 3: Non-euro, E0-E3
  | euro4          -- Col 4: E4
  | euro5          -- Col 5: E5
  | euro6          -- Col 6: E6
  | hybridOver50g  -- Col 7: Hibride cu emisii de CO2 peste 50 g/km (also base for Art. 470(3) <= 50 g/km!)
deriving DecidableEq, Repr

/-- Eight vehicle classes in the 2026 `Art. 470(2)` table (rows 1–8). -/
inductive VehicleClass470_2 where
  | motoOrCarUpTo1600  -- Row 1: Motociclete/tricicluri/cvadricicluri & autoturisme <= 1600 cmc
  | motoOver1600       -- Row 2: Motociclete/tricicluri/cvadricicluri > 1600 cmc
  | car1601To2000      -- Row 3: Autoturisme 1601..2000 cmc
  | car2001To2600      -- Row 4: Autoturisme 2001..2600 cmc
  | car2601To3000      -- Row 5: Autoturisme 2601..3000 cmc
  | carOver3000        -- Row 6: Autoturisme > 3000 cmc (statute text: "peste 3.001 cmc")
  | busMinibus         -- Row 7: Autobuze, autocare, microbuze
  | otherUpTo12t       -- Row 8: Alte vehicule cu tracțiune mecanică <= 12t
deriving DecidableEq, Repr

/-- Exact 2026 statutory `lei / 200 cmc` rates from `Art. 470(2)` (`Legea 239/2025`, all 40 cells exact). -/
def ratePer200cc470_2 (vc : VehicleClass470_2) (norm : EmissionNorm470) : Rat :=
  match vc, norm with
  -- Row 1: <= 1600 cmc
  | .motoOrCarUpTo1600, .nonEuroOrE0E3 =>  195 / 10
  | .motoOrCarUpTo1600, .euro4         =>  188 / 10
  | .motoOrCarUpTo1600, .euro5         =>  176 / 10
  | .motoOrCarUpTo1600, .euro6         =>  165 / 10
  | .motoOrCarUpTo1600, .hybridOver50g =>  162 / 10
  -- Row 2: motorcycles > 1600 cmc
  | .motoOver1600, .nonEuroOrE0E3      =>  221 / 10
  | .motoOver1600, .euro4              =>  213 / 10
  | .motoOver1600, .euro5              =>  199 / 10
  | .motoOver1600, .euro6              =>  187 / 10
  | .motoOver1600, .hybridOver50g      =>  184 / 10
  -- Row 3: cars 1601..2000 cmc
  | .car1601To2000, .nonEuroOrE0E3     =>  297 / 10
  | .car1601To2000, .euro4             =>  285 / 10
  | .car1601To2000, .euro5             =>  267 / 10
  | .car1601To2000, .euro6             =>  251 / 10
  | .car1601To2000, .hybridOver50g     =>  246 / 10
  -- Row 4: cars 2001..2600 cmc
  | .car2001To2600, .nonEuroOrE0E3     =>  922 / 10
  | .car2001To2600, .euro4             =>  886 / 10
  | .car2001To2600, .euro5             =>  828 / 10
  | .car2001To2600, .euro6             =>  778 / 10
  | .car2001To2600, .hybridOver50g     =>  763 / 10
  -- Row 5: cars 2601..3000 cmc
  | .car2601To3000, .nonEuroOrE0E3     => 1829 / 10
  | .car2601To3000, .euro4             => 1728 / 10
  | .car2601To3000, .euro5             => 1541 / 10
  | .car2601To3000, .euro6             => 1512 / 10
  | .car2601To3000, .hybridOver50g     => 1498 / 10
  -- Row 6: cars > 3000 cmc
  | .carOver3000, .nonEuroOrE0E3       => 3190 / 10
  | .carOver3000, .euro4               => 2973 / 10
  | .carOver3000, .euro5               => 2944 / 10
  | .carOver3000, .euro6               => 2900 / 10
  | .carOver3000, .hybridOver50g       => 2755 / 10
  -- Row 7: buses / minibuses
  | .busMinibus, .nonEuroOrE0E3        =>  312 / 10
  | .busMinibus, .euro4                =>  300 / 10
  | .busMinibus, .euro5                =>  281 / 10
  | .busMinibus, .euro6                =>  264 / 10
  | .busMinibus, .hybridOver50g        =>  259 / 10
  -- Row 8: other mechanical traction <= 12t
  | .otherUpTo12t, .nonEuroOrE0E3      =>  390 / 10
  | .otherUpTo12t, .euro4              =>  375 / 10
  | .otherUpTo12t, .euro5              =>  351 / 10
  | .otherUpTo12t, .euro6              =>  330 / 10
  | .otherUpTo12t, .hybridOver50g      =>  324 / 10

/-- Universal theorem (`Art. 470(2)`): for EVERY vehicle class, cleaner emission norms ALWAYS yield
    strictly lower per-200cmc rates (`hybridOver50g < euro6 < euro5 < euro4 < nonEuroOrE0E3`). -/
theorem art470_emission_norm_strict_monotone (vc : VehicleClass470_2) :
    ratePer200cc470_2 vc .hybridOver50g < ratePer200cc470_2 vc .euro6 ∧
    ratePer200cc470_2 vc .euro6 < ratePer200cc470_2 vc .euro5 ∧
    ratePer200cc470_2 vc .euro5 < ratePer200cc470_2 vc .euro4 ∧
    ratePer200cc470_2 vc .euro4 < ratePer200cc470_2 vc .nonEuroOrE0E3 := by
  cases vc <;> decide +kernel

/-- Universal theorem (`Art. 470(2)`): for EVERY emission norm, passenger-car per-200cmc bracket rates
    are strictly increasing across engine-displacement brackets! -/
theorem art470_car_bracket_rate_strict_monotone (norm : EmissionNorm470) :
    ratePer200cc470_2 .motoOrCarUpTo1600 norm < ratePer200cc470_2 .car1601To2000 norm ∧
    ratePer200cc470_2 .car1601To2000 norm < ratePer200cc470_2 .car2001To2600 norm ∧
    ratePer200cc470_2 .car2001To2600 norm < ratePer200cc470_2 .car2601To3000 norm ∧
    ratePer200cc470_2 .car2601To3000 norm < ratePer200cc470_2 .carOver3000 norm := by
  cases norm <;> decide +kernel

/-- Map a passenger car's engine capacity (`cc`) to its `Art. 470(2)` bracket class.
    Note on statutory drafting: row 5 covers `2601..3000 cmc` inclusive and row 6 says
    "peste 3.001 cmc"; operationally every engine `> 3000 cmc` (`≥ 3001`) enters row 6. -/
def passengerCarClass (cc : Nat) : VehicleClass470_2 :=
  if cc ≤ 1600 then .motoOrCarUpTo1600
  else if cc ≤ 2000 then .car1601To2000
  else if cc ≤ 2600 then .car2001To2600
  else if cc ≤ 3000 then .car2601To3000
  else .carOver3000

def passengerCarRate (cc : Nat) (norm : EmissionNorm470) : Rat :=
  ratePer200cc470_2 (passengerCarClass cc) norm

/-- Exact `Art. 470(2)` passenger-car annual tax in lei (for `non-electric`, non-low-CO2-hybrid cars). -/
def passengerCarTax470 (cc : Nat) (norm : EmissionNorm470) : Rat :=
  (groups200 cc : Rat) * passengerCarRate cc norm

private theorem passengerCarRate_monotone (norm : EmissionNorm470) {cc1 cc2 : Nat} (hle : cc1 ≤ cc2) :
    passengerCarRate cc1 norm ≤ passengerCarRate cc2 norm := by
  have ⟨h12, h23, h34, h45⟩ := art470_car_bracket_rate_strict_monotone norm
  have h13 := rat_lt_trans h12 h23
  have h14 := rat_lt_trans h13 h34
  have h15 := rat_lt_trans h14 h45
  have h24 := rat_lt_trans h23 h34
  have h25 := rat_lt_trans h24 h45
  have h35 := rat_lt_trans h34 h45
  unfold passengerCarRate passengerCarClass
  by_cases a1 : cc1 ≤ 1600
  · simp only [a1, ↓reduceIte]
    by_cases b1 : cc2 ≤ 1600
    · simp only [b1, ↓reduceIte]; exact Rat.le_refl
    · simp only [b1, ↓reduceIte]
      by_cases b2 : cc2 ≤ 2000
      · simp only [b2, ↓reduceIte]; exact Rat.le_of_lt h12
      · simp only [b2, ↓reduceIte]
        by_cases b3 : cc2 ≤ 2600
        · simp only [b3, ↓reduceIte]; exact Rat.le_of_lt h13
        · simp only [b3, ↓reduceIte]
          by_cases b4 : cc2 ≤ 3000
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h14
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h15
  · simp only [a1, ↓reduceIte]
    have b1 : ¬(cc2 ≤ 1600) := by omega
    simp only [b1, ↓reduceIte]
    by_cases a2 : cc1 ≤ 2000
    · simp only [a2, ↓reduceIte]
      by_cases b2 : cc2 ≤ 2000
      · simp only [b2, ↓reduceIte]; exact Rat.le_refl
      · simp only [b2, ↓reduceIte]
        by_cases b3 : cc2 ≤ 2600
        · simp only [b3, ↓reduceIte]; exact Rat.le_of_lt h23
        · simp only [b3, ↓reduceIte]
          by_cases b4 : cc2 ≤ 3000
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h24
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h25
    · simp only [a2, ↓reduceIte]
      have b2 : ¬(cc2 ≤ 2000) := by omega
      simp only [b2, ↓reduceIte]
      by_cases a3 : cc1 ≤ 2600
      · simp only [a3, ↓reduceIte]
        by_cases b3 : cc2 ≤ 2600
        · simp only [b3, ↓reduceIte]; exact Rat.le_refl
        · simp only [b3, ↓reduceIte]
          by_cases b4 : cc2 ≤ 3000
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h34
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h35
      · simp only [a3, ↓reduceIte]
        have b3 : ¬(cc2 ≤ 2600) := by omega
        simp only [b3, ↓reduceIte]
        by_cases a4 : cc1 ≤ 3000
        · simp only [a4, ↓reduceIte]
          by_cases b4 : cc2 ≤ 3000
          · simp only [b4, ↓reduceIte]; exact Rat.le_refl
          · simp only [b4, ↓reduceIte]; exact Rat.le_of_lt h45
        · simp only [a4, ↓reduceIte]
          have b4 : ¬(cc2 ≤ 3000) := by omega
          simp only [b4, ↓reduceIte]; exact Rat.le_refl

private theorem ratePer200cc470_2_nonneg (vc : VehicleClass470_2) (norm : EmissionNorm470) :
    (0 : Rat) ≤ ratePer200cc470_2 vc norm := by
  cases vc <;> cases norm <;> decide +kernel

/-- Universal theorem (`Art. 470(2)`): for ANY fixed emission norm and ANY engine displacements
    `cc1 ≤ cc2`, passenger-car tax is monotonically non-decreasing (across both 200 cmc steps and
    all four major bracket jumps at 1600/2000/2600/3000 cmc)! -/
theorem art470_passengerCarTax_monotone (norm : EmissionNorm470) {cc1 cc2 : Nat} (hle : cc1 ≤ cc2) :
    passengerCarTax470 cc1 norm ≤ passengerCarTax470 cc2 norm := by
  unfold passengerCarTax470
  have hg : (groups200 cc1 : Rat) ≤ (groups200 cc2 : Rat) :=
    Rat.natCast_le_natCast.mpr (groups200_monotone hle)
  have hr : passengerCarRate cc1 norm ≤ passengerCarRate cc2 norm :=
    passengerCarRate_monotone norm hle
  have hr1_nn : 0 ≤ passengerCarRate cc1 norm := ratePer200cc470_2_nonneg _ _
  have hg2_nn : (0 : Rat) ≤ (groups200 cc2 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right hg hr1_nn)
    (rat_mul_le_mul_of_nonneg_left hr hg2_nn)

/-- Exact 2026 Euro 6 & Non-Euro bracket-jump verification across `1600/1601`, `2000/2001`,
    `2600/2601`, and `3000/3001` cmc. -/
theorem art470_2026_euro6_bracket_jumps :
    passengerCarTax470 1600 .euro6 = 132 ∧          -- 8 * 16.5 = 132 lei
    passengerCarTax470 1601 .euro6 = 2259 / 10 ∧    -- 9 * 25.1 = 225.9 lei
    passengerCarTax470 2000 .euro6 = 251 ∧          -- 10 * 25.1 = 251 lei
    passengerCarTax470 2001 .euro6 = 8558 / 10 ∧    -- 11 * 77.8 = 855.8 lei
    passengerCarTax470 2600 .euro6 = 10114 / 10 ∧   -- 13 * 77.8 = 1011.4 lei
    passengerCarTax470 2601 .euro6 = 21168 / 10 ∧   -- 14 * 151.2 = 2116.8 lei
    passengerCarTax470 3000 .euro6 = 2268 ∧         -- 15 * 151.2 = 2268 lei
    passengerCarTax470 3001 .euro6 = 4640 := by     -- 16 * 290.0 = 4640 lei
  decide +kernel

/-- Trailer MTMA bracket tax (`Art. 470(7)`), in lei/year. -/
def trailerTax470_7 (mtmaKg : Nat) : Rat :=
  if mtmaKg ≤ 1000 then 9
  else if mtmaKg ≤ 3000 then 34
  else if mtmaKg ≤ 5000 then 52
  else 64

theorem art470_7_trailer_monotone {w1 w2 : Nat} (hle : w1 ≤ w2) :
    trailerTax470_7 w1 ≤ trailerTax470_7 w2 := by
  unfold trailerTax470_7
  by_cases a1 : w1 ≤ 1000
  · simp only [a1, ↓reduceIte]
    by_cases b1 : w2 ≤ 1000
    · simp only [b1, ↓reduceIte]; exact Rat.le_refl
    · simp only [b1, ↓reduceIte]
      by_cases b2 : w2 ≤ 3000
      · simp only [b2, ↓reduceIte]; decide +kernel
      · simp only [b2, ↓reduceIte]
        by_cases b3 : w2 ≤ 5000
        · simp only [b3, ↓reduceIte]; decide +kernel
        · simp only [b3, ↓reduceIte]; decide +kernel
  · simp only [a1, ↓reduceIte]
    have b1 : ¬(w2 ≤ 1000) := by omega
    simp only [b1, ↓reduceIte]
    by_cases a2 : w1 ≤ 3000
    · simp only [a2, ↓reduceIte]
      by_cases b2 : w2 ≤ 3000
      · simp only [b2, ↓reduceIte]; exact Rat.le_refl
      · simp only [b2, ↓reduceIte]
        by_cases b3 : w2 ≤ 5000
        · simp only [b3, ↓reduceIte]; decide +kernel
        · simp only [b3, ↓reduceIte]; decide +kernel
    · simp only [a2, ↓reduceIte]
      have b2 : ¬(w2 ≤ 3000) := by omega
      simp only [b2, ↓reduceIte]
      by_cases a3 : w1 ≤ 5000
      · simp only [a3, ↓reduceIte]
        by_cases b3 : w2 ≤ 5000
        · simp only [b3, ↓reduceIte]; exact Rat.le_refl
        · simp only [b3, ↓reduceIte]; decide +kernel
      · simp only [a3, ↓reduceIte]
        have b3 : ¬(w2 ≤ 5000) := by omega
        simp only [b3, ↓reduceIte]; exact Rat.le_refl

/-- Disability vehicle reduction under `Art. 469(2^1)–(2^2)` (applies ONLY when `cc < 2000`!). -/
inductive VehicleDisabilityRelief469 where
  | none
  | severe       -- 50% reduction if cc < 2000
  | accentuated  -- 25% reduction if cc < 2000
deriving DecidableEq, Repr

def vehicleDisabilityMult469 (cc : Nat) : VehicleDisabilityRelief469 → Rat
  | .none => 1
  | .severe => if cc < 2000 then 50 / 100 else 1
  | .accentuated => if cc < 2000 then 75 / 100 else 1

/-- Comprehensive vehicle specification for `Art. 470` evaluation. -/
inductive VehicleSpec470 where
  | passengerCar (cc : Nat) (norm : EmissionNorm470)
  | hybridLowCO2Car (cc : Nat) (localReduction : Option Rat)  -- Art. 470(3): <= 50 g/km, max 30% off col 7!
  | electric                                                  -- Art. 470(3^1): flat 40 lei/year!
  | motorcycle (cc : Nat) (norm : EmissionNorm470) (hasSidecar : Bool) -- Art. 470(2) rows 1-2 + Art. 470(4) 50% sidecar
  | busMinibus (cc : Nat) (norm : EmissionNorm470)
  | otherUpTo12t (cc : Nat) (norm : EmissionNorm470)
  | tractorRegistered (cc : Nat)                              -- Art. 470(2^2): 18 lei/200cmc
  | localRegisteredWithCC (cc : Nat) (localRate : Option Rat) -- Art. 470(2^2): 2-4 (<4800) or 4-6 (>4800)
  | localRegisteredNoCC (localTaxLei : Option Rat)            -- Art. 470(2^2): 50-150 lei/year
  | trailer (mtmaKg : Nat)                                    -- Art. 470(7)
deriving DecidableEq, Repr

/-- Exact `Art. 470` + `Art. 469(2^1)-(2^2)` vehicle tax evaluation in lei. -/
def evalVehicleTax (spec : VehicleSpec470) (exemptArt469_1 : Bool := false)
    (disability : VehicleDisabilityRelief469 := .none) : Verdict Rat :=
  if exemptArt469_1 then .value 0
  else match spec with
    | .passengerCar cc norm =>
        .value (passengerCarTax470 cc norm * vehicleDisabilityMult469 cc disability)
    | .hybridLowCO2Car cc redOpt =>
        match redOpt with
        | none => .blocked (.missing [fkLocalHybridReduction])
        | some red =>
            if red < 0 || rateMaxHybridRed < red then .blocked conflictHybridRed
            else
              let col7 := passengerCarTax470 cc .hybridOver50g
              .value (col7 * (1 - red) * vehicleDisabilityMult469 cc disability)
    | .electric =>
        -- Art. 470(3^1): flat 40 lei/year (no longer exempt in 2026!)
        .value electricVehicleTaxLei
    | .motorcycle cc norm hasSidecar =>
        let cls := if cc ≤ 1600 then VehicleClass470_2.motoOrCarUpTo1600 else .motoOver1600
        let motoTax := (groups200 cc : Rat) * ratePer200cc470_2 cls norm
        let total := if hasSidecar then motoTax + motoTax * (50 / 100) else motoTax
        .value (total * vehicleDisabilityMult469 cc disability)
    | .busMinibus cc norm =>
        .value ((groups200 cc : Rat) * ratePer200cc470_2 .busMinibus norm * vehicleDisabilityMult469 cc disability)
    | .otherUpTo12t cc norm =>
        .value ((groups200 cc : Rat) * ratePer200cc470_2 .otherUpTo12t norm * vehicleDisabilityMult469 cc disability)
    | .tractorRegistered cc =>
        .value ((groups200 cc : Rat) * 18)
    | .localRegisteredWithCC cc rOpt =>
        let (lo, hi) : Rat × Rat := if cc < 4800 then (2, 4) else (4, 6)
        match rOpt with
        | none => .blocked (.missing [fkLocalVehicleRegisteredRate])
        | some r =>
            if r < lo || hi < r then .blocked conflictRegVehicleBand
            else .value ((groups200 cc : Rat) * r)
    | .localRegisteredNoCC tOpt =>
        match tOpt with
        | none => .blocked (.missing [fkLocalVehicleRegisteredRate])
        | some t =>
            if t < 50 || 150 < t then .blocked conflictRegVehicleBand
            else .value t
    | .trailer mtmaKg =>
        .value (trailerTax470_7 mtmaKg)

/-- `Art. 470(3^1)` electric vehicle flat 40 lei tax AND automatic `≤ 50 lei` single March 31 payment! -/
theorem art470_electric_40lei_single_payment (fy : Int) :
    evalVehicleTax .electric = .value 40 ∧
    evalTitleIXPaymentSchedule fy electricVehicleTaxLei false none =
      .value {
        instalment1Lei := 40
        dueDate1 := ymd fy 3 31
        instalment2Lei := 0
        dueDate2 := none
        bonificatieLei := 0
        isSinglePayment := true
      } := by
  refine ⟨rfl, titleIX_le50_single_instalment fy 40 none (by decide +kernel) (by decide +kernel)⟩

/-- Universal sandwich theorem (`Art. 470(3)`): for any valid local reduction `0 ≤ red ≤ 30%`,
    a low-emission hybrid (`CO2 ≤ 50 g/km`) pays between `70%` and `100%` of column 7! -/
theorem art470_hybrid_low_co2_bounds (cc : Nat) (red : Rat)
    (hlo : 0 ≤ red) (hhi : red ≤ 30 / 100) :
    ∃ tax : Rat,
      evalVehicleTax (.hybridLowCO2Car cc (some red)) = .value tax ∧
      passengerCarTax470 cc .hybridOver50g * (7 / 10) ≤ tax ∧
      tax ≤ passengerCarTax470 cc .hybridOver50g := by
  have hnlo : ¬(red < 0) := Rat.not_lt.mpr hlo
  have hnhi : ¬(rateMaxHybridRed < red) := Rat.not_lt.mpr hhi
  have hc0 : 0 ≤ passengerCarTax470 cc .hybridOver50g := by
    unfold passengerCarTax470
    exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (ratePer200cc470_2_nonneg _ _)
  refine ⟨passengerCarTax470 cc .hybridOver50g * (1 - red), ?_, ?_, ?_⟩
  · unfold evalVehicleTax vehicleDisabilityMult469
    simp [hnlo, hnhi]
  · have h1 : (7 / 10 : Rat) = 1 - 30 / 100 := by decide +kernel
    rw [h1]
    exact rat_mul_le_mul_of_nonneg_left (rat_one_sub_le_one_sub hhi) hc0
  · have h2 : (1 : Rat) - red ≤ 1 := by
      have h0' := rat_one_sub_le_one_sub hlo
      have hz : (1 : Rat) - 0 = 1 := by decide +kernel
      rw [hz] at h0'
      exact h0'
    have hm := rat_mul_le_mul_of_nonneg_left h2 hc0
    rw [Rat.mul_one] at hm
    exact hm

theorem art470_hybrid_low_co2_missing_and_conflict (cc : Nat) :
    evalVehicleTax (.hybridLowCO2Car cc none) = .blocked (.missing [fkLocalHybridReduction]) ∧
    evalVehicleTax (.hybridLowCO2Car cc (some (50 / 100))) = .blocked conflictHybridRed := by
  unfold evalVehicleTax rateMaxHybridRed
  simp
  decide +kernel

/-- `Art. 469(2^1)` disability reduction boundary: strictly `< 2000 cmc` (`1999 cmc` gets 50% off;
    `2000 cmc` gets 0% off!). -/
theorem art469_disability_strict_lt_2000_boundary :
    evalVehicleTax (.passengerCar 1999 .euro6) false .severe = .value (251 * (50 / 100)) ∧
    evalVehicleTax (.passengerCar 2000 .euro6) false .severe = .value 251 := by
  decide +kernel

/-- `Art. 470(4)` sidecar adds exactly 50% of the motorcycle tax. -/
theorem art470_4_sidecar_adds_50pct :
    evalVehicleTax (.motorcycle 600 .euro6 false) = .value (3 * (165 / 10)) ∧
    evalVehicleTax (.motorcycle 600 .euro6 true)  = .value (3 * (165 / 10) * (150 / 100)) := by
  decide +kernel

/-!
## 7. Title X Construction Tax (`Arts. 496–500`, 2025/2026 Overhaul via `OUG 156/2024` & `OUG 21/2025`)
-/

/-- Taxpayer category under `Art. 496(1)`. -/
inductive ConstructionTaxpayerKind where
  | roCommercialLegalPerson   -- Art. 496(1)(a): IN SCOPE
  | roPublicInstitution       -- Art. 496(1)(a) exception: EXEMPT
  | roNationalRDInstitute     -- Art. 496(1)(a) exception: EXEMPT
  | roNonProfit               -- Art. 496(1)(a) exception (associations, foundations, non-profits): EXEMPT
  | foreignPermanentEstab     -- Art. 496(1)(b): IN SCOPE
  | europeanCompanyInRO       -- Art. 496(1)(c): IN SCOPE
deriving DecidableEq, Repr

def isTitleXTaxpayer : ConstructionTaxpayerKind → Bool
  | .roCommercialLegalPerson => true
  | .foreignPermanentEstab   => true
  | .europeanCompanyInRO     => true
  | .roPublicInstitution     => false
  | .roNationalRDInstitute   => false
  | .roNonProfit             => false

/-- Leasing attribution rule under `Art. 496(2)`. -/
inductive LeaseKind where
  | financialLease
  | operationalLease
deriving DecidableEq, Repr

inductive LeaseTaxpayerRole where
  | lesseeUser -- Utilizator (financial lease)
  | lessor     -- Locator (operational lease)
deriving DecidableEq, Repr

def titleXLeaseTaxpayer : LeaseKind → LeaseTaxpayerRole
  | .financialLease   => .lesseeUser
  | .operationalLease => .lessor

/-- Individual Group 1 construction asset record (`Art. 497`, `Art. 498(1)–(1^4)`). -/
structure ConstructionAsset where
  isGroup1Catalog        : Bool  -- Art. 497: Group 1 of Fixed Assets Classification Catalog
  inRomanianTerritory    : Bool  -- Art. 498(1^1): within Romanian state border
  inTerritorialSea       : Bool := false -- Art. 498(1^1): territorial sea is EXCLUDED!
  subjectToTitleIXTax    : Bool := false -- Art. 498(1)(a)/(b): if Title IX building tax/fee owed -> EXCLUDED
  exemptUnderTitleIX     : Bool := false -- Art. 498(1^4): if exempt from Title IX building tax/fee -> EXCLUDED
  unconcretizedTenantInv : Bool := false -- Art. 498(1^3): tenant investment not concretized into Group 1 construction -> EXCLUDED
  isPublicDomainContract : Bool := false -- Art. 498(1)(b): public/private domain of state/UAT under admin/concession/free use/lease (0.25%)
  grossBookOrContractVal : Rat   -- Art. 498(1^2) debit balance (own) OR Art. 498(1)(b) contractual value (public domain)
  accumulatedDep         : Rat := 0 -- Art. 498(1^2): subtracted ONLY for Art. 498(1)(a) own constructions!
deriving DecidableEq, Repr

/-- Exact annual Title X construction tax for a single asset (`Art. 498(1)–(1^4)`), in lei.
    - Own constructions (`Art. 498(1)(a)`): `0.5%` on net book value `max(0, gross - accumDep)`.
    - Public-domain contractual constructions (`Art. 498(1)(b)`): `0.25%` on contractual value.
    - Returns `0` for non-Group-1, extraterritorial/territorial-sea, Title-IX-taxed, Title-IX-exempt,
      or unconcretized tenant investments! -/
def evalConstructionAssetTax (a : ConstructionAsset) : Verdict Rat :=
  if a.grossBookOrContractVal < 0 || a.accumulatedDep < 0 then
    .blocked conflictNegativeBase
  else if !a.isGroup1Catalog || !a.inRomanianTerritory || a.inTerritorialSea ||
          a.subjectToTitleIXTax || a.exemptUnderTitleIX || a.unconcretizedTenantInv then
    .value 0
  else if a.isPublicDomainContract then
    .value (a.grossBookOrContractVal * rateTitleXPublic)
  else
    let netVal := ratMax 0 (a.grossBookOrContractVal - a.accumulatedDep)
    .value (netVal * rateTitleXOwn)

/-- Sum exact Title X annual tax across a portfolio of constructions (`Art. 496` + `Art. 498(1)`). -/
def evalTitleXPortfolioTax (kind : ConstructionTaxpayerKind) (assets : List ConstructionAsset) : Verdict Rat :=
  if !isTitleXTaxpayer kind then .value 0
  else
    let rec go : List ConstructionAsset → Rat → Verdict Rat
      | [], acc => .value acc
      | a :: rest, acc =>
          match evalConstructionAssetTax a with
          | .blocked w => .blocked w
          | .ask q y n => .ask q y n
          | .value t => go rest (acc + t)
    go assets 0

/-- Exact pro-rata recalculation for taxpayers ceasing to exist (`Art. 498(2^1)`) or newly
    incorporated (`Art. 498(2^2)`): `annualTax / 365 * activeDays`. -/
def proRataTitleX (annualTax : Rat) (activeDays : Nat) : Verdict Rat :=
  if annualTax < 0 then .blocked conflictNegativeBase
  else if activeDays > 365 then .blocked conflictInvalidDays498
  else .value ((annualTax / 365) * (activeDays : Rat))

/-- Title X payment schedule produced under `Art. 499(1), (2), (4^1)`. -/
structure TitleXPaymentSchedule where
  declarationDeadline : Day
  instalment1Lei      : Rat
  dueDate1            : Day
  instalment2Lei      : Rat
  dueDate2            : Option Day
  bonificatieLei      : Rat
  isEarlyPaid         : Bool
deriving DecidableEq, Repr

/-- Exact calendar-year Title X declaration & payment schedule (`Art. 499(1), (2), (4^1)`):
    - Declaration deadline: **May 25** inclusive (`Art. 499(1)`).
    - Regular payment (`paidEarlyByMay25 = false`): two equal instalments by **June 30** and **October 31**
      inclusive (`Art. 499(2)` — note: NOT May 25 & Oct 25!).
    - Early full payment & declaration by **May 25** inclusive (`paidEarlyByMay25 = true`):
      statutory **10% bonificatie** (`Art. 499(4^1)`), net payable `annualTax * 9 / 10`! -/
def evalTitleXCalendarSchedule (fy : Int) (annualTax : Rat) (paidEarlyByMay25 : Bool) :
    Verdict TitleXPaymentSchedule :=
  if annualTax < 0 then .blocked conflictNegativeBase
  else
    let may25 := ymd fy 5 25
    let jun30 := ymd fy 6 30
    let oct31 := ymd fy 10 31
    if paidEarlyByMay25 then
      .value {
        declarationDeadline := may25
        instalment1Lei := annualTax * (1 - rateTitleXBonif)
        dueDate1 := may25
        instalment2Lei := 0
        dueDate2 := none
        bonificatieLei := annualTax * rateTitleXBonif
        isEarlyPaid := true
      }
    else
      let half := annualTax / 2
      .value {
        declarationDeadline := may25
        instalment1Lei := half
        dueDate1 := jun30
        instalment2Lei := half
        dueDate2 := some oct31
        bonificatieLei := 0
        isEarlyPaid := false
      }

/-- Universal theorem (`Art. 496(1)`): exempt entities (public institutions, R&D institutes, non-profits)
    ALWAYS owe 0 Title X construction tax regardless of portfolio! -/
theorem art496_exempt_entities_pay_zero (assets : List ConstructionAsset) :
    evalTitleXPortfolioTax .roPublicInstitution assets = .value 0 ∧
    evalTitleXPortfolioTax .roNationalRDInstitute assets = .value 0 ∧
    evalTitleXPortfolioTax .roNonProfit assets = .value 0 := by
  exact ⟨rfl, rfl, rfl⟩

/-- `Art. 496(2)` leasing attribution: financial lease -> lessee/user; operational lease -> lessor. -/
theorem art496_2_leasing_attribution :
    titleXLeaseTaxpayer .financialLease = .lesseeUser ∧
    titleXLeaseTaxpayer .operationalLease = .lessor := by
  decide +kernel

/-- Universal theorem (`Art. 498(1)(a)` vs `(1)(b)`): public-domain rate (`0.25%`) is exact half
    of own-construction rate (`0.50%`), and both are non-negative. -/
theorem art498_public_rate_is_half_own :
    rateTitleXPublic = rateTitleXOwn / 2 ∧
    (0 : Rat) < rateTitleXPublic ∧
    rateTitleXPublic < rateTitleXOwn := by
  decide +kernel

/-- Universal exclusion theorem (`Art. 498(1), (1^1), (1^3), (1^4)`): Title IX-taxed constructions,
    Title IX-exempt constructions, territorial-sea constructions, and unconcretized tenant investments
    ALL yield exact `0` Title X tax! -/
theorem art498_statutory_exclusions (gross dep : Rat) (hg : 0 ≤ gross) (hd : 0 ≤ dep) :
    let base : ConstructionAsset := {
      isGroup1Catalog := true, inRomanianTerritory := true,
      grossBookOrContractVal := gross, accumulatedDep := dep
    }
    evalConstructionAssetTax { base with subjectToTitleIXTax := true } = .value 0 ∧
    evalConstructionAssetTax { base with exemptUnderTitleIX := true } = .value 0 ∧
    evalConstructionAssetTax { base with inTerritorialSea := true } = .value 0 ∧
    evalConstructionAssetTax { base with unconcretizedTenantInv := true } = .value 0 := by
  have hng : ¬(gross < 0) := Rat.not_lt.mpr hg
  have hnd : ¬(dep < 0) := Rat.not_lt.mpr hd
  unfold evalConstructionAssetTax
  simp [hng, hnd]

/-- Universal theorem (`Art. 498(1)(a) & (1^2)`): own Group 1 construction tax equals `0.5% * (gross - dep)`
    when `0 ≤ dep ≤ gross`. -/
theorem art498_own_net_book_value_exact (gross dep : Rat) (hd : 0 ≤ dep) (hgd : dep ≤ gross) :
    evalConstructionAssetTax {
      isGroup1Catalog := true, inRomanianTerritory := true,
      isPublicDomainContract := false,
      grossBookOrContractVal := gross, accumulatedDep := dep
    } = .value ((gross - dep) * (5 / 1000)) := by
  have hg : 0 ≤ gross := Rat.le_trans hd hgd
  have hng : ¬(gross < 0) := Rat.not_lt.mpr hg
  have hnd : ¬(dep < 0) := Rat.not_lt.mpr hd
  have hdiff : 0 ≤ gross - dep := by
    have h1 : dep + (-dep) ≤ gross + (-dep) := Rat.add_le_add_right.mpr hgd
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1
  unfold evalConstructionAssetTax ratMax rateTitleXOwn
  simp [hng, hnd, hdiff]

/-- Universal theorem (`Art. 498(1)(b)`): public-domain concession/administration/use/lease construction
    tax equals `0.25%` of contractual value (without depreciation deduction!). -/
theorem art498_public_domain_025pct_exact (contractVal dep : Rat) (hv : 0 ≤ contractVal) (hd : 0 ≤ dep) :
    evalConstructionAssetTax {
      isGroup1Catalog := true, inRomanianTerritory := true,
      isPublicDomainContract := true,
      grossBookOrContractVal := contractVal, accumulatedDep := dep
    } = .value (contractVal * (25 / 10000)) := by
  have hnv : ¬(contractVal < 0) := Rat.not_lt.mpr hv
  have hnd : ¬(dep < 0) := Rat.not_lt.mpr hd
  unfold evalConstructionAssetTax rateTitleXPublic
  simp [hnv, hnd]

/-- Universal theorem (`Art. 498(2^1)–(2^2)`): full-year `365` days reproduces `annualTax` identically;
    `0` days yields `0`; pro-rata tax is monotonically non-decreasing in `activeDays`. -/
theorem art498_proRata_properties (annualTax : Rat) (h0 : 0 ≤ annualTax) :
    proRataTitleX annualTax 365 = .value annualTax ∧
    proRataTitleX annualTax 0 = .value 0 := by
  have hnt : ¬(annualTax < 0) := Rat.not_lt.mpr h0
  constructor
  · unfold proRataTitleX
    simp only [hnt, ↓reduceIte, show ¬(365 > 365) by omega]
    congr 1
    rw [Rat.div_def, Rat.mul_assoc]
    have h1 : (365 : Rat)⁻¹ * ((365 : Nat) : Rat) = 1 := by decide +kernel
    rw [h1, Rat.mul_one]
  · unfold proRataTitleX
    simp [hnt]

theorem art498_proRata_monotone (annualTax : Rat) (d1 d2 : Nat)
    (h0 : 0 ≤ annualTax) (hle : d1 ≤ d2) (h2 : d2 ≤ 365) :
    ∃ t1 t2 : Rat,
      proRataTitleX annualTax d1 = .value t1 ∧
      proRataTitleX annualTax d2 = .value t2 ∧
      t1 ≤ t2 := by
  have hnt : ¬(annualTax < 0) := Rat.not_lt.mpr h0
  have h1 : d1 ≤ 365 := Nat.le_trans hle h2
  have hdiv0 : 0 ≤ annualTax / 365 := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg h0 (by decide +kernel : (0 : Rat) ≤ (365 : Rat)⁻¹)
  refine ⟨(annualTax / 365) * (d1 : Rat), (annualTax / 365) * (d2 : Rat), ?_, ?_,
          rat_mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hle) hdiv0⟩
  · unfold proRataTitleX; simp [hnt, Nat.not_lt.mpr h1]
  · unfold proRataTitleX; simp [hnt, Nat.not_lt.mpr h2]

/-- Universal theorem (`Art. 499(1)–(2)`): regular Title X payment splits into two EQUAL instalments
    due **June 30** and **October 31** (declaration May 25), summing exactly to `annualTax`. -/
theorem art499_two_equal_instalments_jun30_oct31 (fy : Int) (tax : Rat) (h0 : 0 ≤ tax) :
    ∃ s : TitleXPaymentSchedule,
      evalTitleXCalendarSchedule fy tax false = .value s ∧
      s.declarationDeadline = ymd fy 5 25 ∧
      s.dueDate1 = ymd fy 6 30 ∧
      s.dueDate2 = some (ymd fy 10 31) ∧
      s.instalment1Lei = s.instalment2Lei ∧
      s.instalment1Lei + s.instalment2Lei = tax := by
  have hnt : ¬(tax < 0) := Rat.not_lt.mpr h0
  refine ⟨{
    declarationDeadline := ymd fy 5 25
    instalment1Lei := tax / 2
    dueDate1 := ymd fy 6 30
    instalment2Lei := tax / 2
    dueDate2 := some (ymd fy 10 31)
    bonificatieLei := 0
    isEarlyPaid := false
  }, ?_, rfl, rfl, rfl, rfl, rat_half_add_half tax⟩
  unfold evalTitleXCalendarSchedule
  simp [hnt]

/-- Universal theorem (`Art. 499(4^1)`): early declaration & full payment by **May 25** yields
    exact 10% bonificatie (`net = 9/10 * tax`, `bonif = 1/10 * tax`, `net + bonif = tax`). -/
theorem art499_early_payment_10pct_bonificatie (fy : Int) (tax : Rat) (h0 : 0 ≤ tax) :
    ∃ s : TitleXPaymentSchedule,
      evalTitleXCalendarSchedule fy tax true = .value s ∧
      s.dueDate1 = ymd fy 5 25 ∧
      s.dueDate2 = none ∧
      s.instalment1Lei = tax * (9 / 10) ∧
      s.bonificatieLei = tax * (1 / 10) ∧
      s.instalment1Lei + s.bonificatieLei = tax := by
  have hnt : ¬(tax < 0) := Rat.not_lt.mpr h0
  have h9 : (1 : Rat) - rateTitleXBonif = 9 / 10 := by decide +kernel
  have h1 : rateTitleXBonif = 1 / 10 := by decide +kernel
  refine ⟨{
    declarationDeadline := ymd fy 5 25
    instalment1Lei := tax * (1 - rateTitleXBonif)
    dueDate1 := ymd fy 5 25
    instalment2Lei := 0
    dueDate2 := none
    bonificatieLei := tax * rateTitleXBonif
    isEarlyPaid := true
  }, ?_, rfl, rfl, ?_, ?_, rat_complement_sum tax rateTitleXBonif⟩
  · unfold evalTitleXCalendarSchedule; simp [hnt]
  · rw [h9]
  · rw [h1]

/-- Universal commutativity theorem (`Art. 499(4^2)`): recalculating the 10% bonificatie on the
    `Art. 498(2^1)` cessation pro-rata tax equals pro-rating the full-year early-paid net tax! -/
theorem art499_4_2_cessation_bonificatie_commutes (annualTax : Rat) (d : Nat) :
    ((annualTax / 365) * (d : Rat)) * (1 - rateTitleXBonif) =
    ((annualTax * (1 - rateTitleXBonif)) / 365) * (d : Rat) := by
  rw [Rat.div_def, Rat.div_def]
  rw [Rat.mul_assoc annualTax (365 : Rat)⁻¹ (d : Rat)]
  rw [Rat.mul_assoc annualTax ((365 : Rat)⁻¹ * (d : Rat)) (1 - rateTitleXBonif)]
  rw [Rat.mul_assoc annualTax (1 - rateTitleXBonif) (365 : Rat)⁻¹]
  rw [Rat.mul_assoc annualTax ((1 - rateTitleXBonif) * (365 : Rat)⁻¹) (d : Rat)]
  congr 1
  rw [Rat.mul_assoc (1 - rateTitleXBonif) (365 : Rat)⁻¹ (d : Rat)]
  rw [Rat.mul_comm ((365 : Rat)⁻¹ * (d : Rat)) (1 - rateTitleXBonif)]

/-- End-to-end 2026 Title X portfolio & early-payment check:
    - Own factory platform (Group 1, not taxed under Title IX): gross 10,000,000 lei, dep 2,000,000 -> net 8,000,000 * 0.5% = 40,000 lei
    - Public-domain port concession (Group 1, not taxed under Title IX): 4,000,000 * 0.25% = 10,000 lei
    - Office building (subject to Title IX building tax): 0 lei
    - Offshore rig in territorial sea: 0 lei
    - Total annual tax = 50,000 lei; early payment by May 25 -> 45,000 lei (5,000 lei bonificatie);
      regular payment -> 25,000 lei by June 30 + 25,000 lei by October 31! -/
theorem titleX_2026_end_to_end_example :
    let assets : List ConstructionAsset := [
      { isGroup1Catalog := true, inRomanianTerritory := true, isPublicDomainContract := false,
        grossBookOrContractVal := 10000000, accumulatedDep := 2000000 },
      { isGroup1Catalog := true, inRomanianTerritory := true, isPublicDomainContract := true,
        grossBookOrContractVal := 4000000 },
      { isGroup1Catalog := true, inRomanianTerritory := true, subjectToTitleIXTax := true,
        grossBookOrContractVal := 5000000 },
      { isGroup1Catalog := true, inRomanianTerritory := true, inTerritorialSea := true,
        grossBookOrContractVal := 9000000 }
    ]
    evalTitleXPortfolioTax .roCommercialLegalPerson assets = .value 50000 ∧
    evalTitleXCalendarSchedule 2026 50000 true = .value {
      declarationDeadline := ymd 2026 5 25
      instalment1Lei := 45000
      dueDate1 := ymd 2026 5 25
      instalment2Lei := 0
      dueDate2 := none
      bonificatieLei := 5000
      isEarlyPaid := true
    } ∧
    evalTitleXCalendarSchedule 2026 50000 false = .value {
      declarationDeadline := ymd 2026 5 25
      instalment1Lei := 25000
      dueDate1 := ymd 2026 6 30
      instalment2Lei := 25000
      dueDate2 := some (ymd 2026 10 31)
      bonificatieLei := 0
      isEarlyPaid := false
    } := by
  decide +kernel

end RoFiscal.L2.TitleIX_X_SpecA
