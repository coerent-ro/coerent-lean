-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title IV Caps. V-XI (Arts. 91-117, 119, 123(1^2)) and pension CASS interaction (Art. 157^6).
-- ABOUTME: Formalizes 2025-2026 investments, broker FIFO/WAC, crypto, pensions, agriculture, prizes/gambling, real-estate transfers, other sources, and 70% unidentified income.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T05
import RoFiscal.Generated.CF.T06
import RoFiscal.BatchA.Provenance

namespace RoFiscal.L2.CapGains_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests)

All 144 active Title IV nodes in `lane_b_capgains` (`Arts. 91–117`) plus the 6 directly coupled
Title IV nodes (`Art. 119(1)-(4)` loss carryforward and `Art. 123(1^2), (7)` annual capital-gains
tax rate and payment deadline) are pinned in `capGains_specA_cites` (150 `T05` nodes) and
kernel-verified fresh against `RoFiscal.Generated.CF.T05.tree`.

The 7 coupled Title V pension-CASS nodes (`Art. 154(1)`, `Art. 155(1)`, `Art. 156`, `Art. 157^6`,
`Art. 168(1), (5)`, and `Art. 220^8(4)`) are pinned in `capGains_titleV_cites` and kernel-verified
fresh against `RoFiscal.Generated.CF.T06.tree`.
-/

/-- All 150 active `T05` (Title IV) statutory nodes governing Arts. 91–117, 119, and 123(1^2),(7). -/
def capGains_specA_cites : List Cite := [
  { art :=  9100, para :=    0, textSha := 0x7f1cbe686a23ab6f946098cf08d4b67c1f31c4111999255bb18178ef590c3d9d }, -- Art. 91
  { art :=  9200, para :=    0, textSha := 0x6734c7a35aeaed79d9c7ce4f5287649f84e997fa0d49d89119c5abadff667342 }, -- Art. 92
  { art :=  9300, para :=  100, textSha := 0x7876d04503c2c310c941eba52d6d726d46fce4f288c399234e58d7201080ff50 }, -- Art. 93(1)
  { art :=  9300, para :=  200, textSha := 0xb10fc9f7707bd4efd04bbbff9f54f396917fbae466e76e0e23b089944a376e18 }, -- Art. 93(2)
  { art :=  9400, para :=  100, textSha := 0xdc637752f2cb88ae2c53caa54d10fa8a279ccfd92070816dad4d9316ea32b6ac }, -- Art. 94(1)
  { art :=  9400, para :=  200, textSha := 0xeae8c8e1ff9df24e255640558251fb2f0b43750b51eca03035f03b5f9baff85d }, -- Art. 94(2)
  { art :=  9400, para :=  300, textSha := 0x0f9b2d7a6b3b2b55d6cc26d2dc0acb719dc0b96ab66415c0b7ebbaa42045310e }, -- Art. 94(3)
  { art :=  9400, para :=  400, textSha := 0x96503907d4920f1f334c5668199ecc3d156686c71fdfdc67df7f5f489796a75f }, -- Art. 94(4)
  { art :=  9400, para :=  500, textSha := 0xbc63a2b8314df07261758521db114c3a2db8f3c455820e8bf56180d24f413ca2 }, -- Art. 94(5)
  { art :=  9400, para :=  600, textSha := 0xdbc4b948f0e6e4ec988224973f89293e90b6bd01e70cd23f859c74b3a69cf1d7 }, -- Art. 94(6)
  { art :=  9400, para :=  700, textSha := 0x5397564011b7e49c47b121867ddb9c878fa5bae34b4a5d8f2bba362225c14da6 }, -- Art. 94(7)
  { art :=  9400, para :=  800, textSha := 0xd94c53a3d3ceb30454ee8ad6eae4d9ab7f3ec7632c6f8929ef888f6fe8bf64af }, -- Art. 94(8)
  { art :=  9400, para :=  900, textSha := 0x5b5619b39a3a969f32cac1f81f910edfcc1eaf29d0ecb9e2e83e83be43dfbc00 }, -- Art. 94(9)
  { art :=  9400, para := 1000, textSha := 0xe1731f726854bf31cfdbcda9d09d7315bd47b2482b3c371dfa6f8e4e6bf57769 }, -- Art. 94(10)
  { art :=  9400, para := 1100, textSha := 0xc0c7e7e98237ad4d2fa5d01a37e0e484b0fbda7d24dd93abaf42cf5022ad6d90 }, -- Art. 94(11)
  { art :=  9500, para :=  100, textSha := 0xf68350ffd5a24ef7598b00da60969289c4e34901ab625c0bb51acb8518c78f21 }, -- Art. 95(1)
  { art :=  9500, para :=  200, textSha := 0x090fde3a3be5d7e1e6fb533acb842bb3dc843a37c031c8fb3fdee25ed6404643 }, -- Art. 95(2)
  { art :=  9500, para :=  300, textSha := 0xdc281517196de1d31d17d2cf128e45966be7a2162e36f173ae55a330a44c416c }, -- Art. 95(3)
  { art :=  9500, para :=  400, textSha := 0x76922e412805eca4c8114eeab681997c26f025c35746b12576fa2fc61b8a6447 }, -- Art. 95(4)
  { art :=  9500, para :=  500, textSha := 0x7dde12c1905e1512e2efefb92d1f287349143fef5130c956ca00c06380c68f95 }, -- Art. 95(5)
  { art :=  9501, para :=  100, textSha := 0xb81c21ce0438266256448045aee5839de047c68d478bcc603e7669dc9ded88bf }, -- Art. 95^1(1)
  { art :=  9501, para :=  200, textSha := 0x0e491638ba70c1df4ec8f4da9e9dd04bb3c5a570a3a9bc5f3d011032b7b32181 }, -- Art. 95^1(2)
  { art :=  9501, para :=  300, textSha := 0x452b7e43eceab29f11bf5617967db876cc97617dd94d78f624ae8efe294a5a82 }, -- Art. 95^1(3)
  { art :=  9600, para :=  100, textSha := 0x564c2ca0cbfb28da224025c17e1463b2d2cdcf3551905b72158f3c5966b85e82 }, -- Art. 96(1)
  { art :=  9600, para :=  200, textSha := 0xa1fee8191154d92f04d88f3842d57ca5075f0c60dfa4a9134c1bc3e515953959 }, -- Art. 96(2)
  { art :=  9601, para :=  100, textSha := 0x604ed59e6640f1d15efc12a819da217173ec984f2c25848f41c6f7b45bed8fda }, -- Art. 96^1(1)
  { art :=  9601, para :=  200, textSha := 0x19d93ed29da75ec2a1a4438c2715ca8628bddaa0528d1c6d544f668cc82e110a }, -- Art. 96^1(2)
  { art :=  9700, para :=  100, textSha := 0x758a0e6178750ed67b938955c2ea095f011136227bb4151d7673936321ce9595 }, -- Art. 97(1)
  { art :=  9700, para :=  200, textSha := 0x6cfe07db4d21fd11bb9e427e1d1fd411512e5379706879f655fc58bc1421bb60 }, -- Art. 97(2)
  { art :=  9700, para :=  300, textSha := 0x422f7e8caf9c5b334d6aab13a588e5c5b515606d1eaecbc1cb2a6f1d6e3d9789 }, -- Art. 97(3)
  { art :=  9700, para :=  400, textSha := 0xeac97c6d63acc1967854225dc88d1614e61759a3f7a006d6d23591748ba72485 }, -- Art. 97(4)
  { art :=  9700, para :=  500, textSha := 0x46f60068809da95761e417d8b6cb12bdfc430b24bf43b70a8308335b867dbd90 }, -- Art. 97(5)
  { art :=  9700, para :=  600, textSha := 0x50c95baf08aef9d8aaca62cf2bf5d281229cd2c2bff49f0358a6611b4c8bd8a9 }, -- Art. 97(6)
  { art :=  9700, para :=  700, textSha := 0x39745e96e3b33f60b454af738886309d1ae3b85c45793378b911959f69fede4e }, -- Art. 97(7)
  { art :=  9700, para :=  800, textSha := 0x92979300fb317bde2eed12bc864ed943717e2d082f1328d3f0677f3ec23a4e8e }, -- Art. 97(8)
  { art :=  9700, para :=  801, textSha := 0x2f822755455be9481c3a8fa27b2e927b6ed4a83201ad5b9cb2a57c0831de62aa }, -- Art. 97(8^1)
  { art :=  9700, para :=  802, textSha := 0x58d382675f3ee6571b0ee24be3b6f6901e98834e543a4d4433866ec962da64f1 }, -- Art. 97(8^2)
  { art :=  9700, para :=  803, textSha := 0xa109c4c00b655ac9ce8aaf5262281ca94a050143de19b526388381269e5301a1 }, -- Art. 97(8^3)
  { art :=  9700, para :=  804, textSha := 0xe02133d3b319afd8ccf8d90a47a590cc3a18f1d4f84a27076a12eae64f2418fa }, -- Art. 97(8^4)
  { art :=  9700, para :=  805, textSha := 0x8ddea8df9377f5b9769d7072171e1bbfd0107c81f2cbba6ae3fbc71f7e3bffa1 }, -- Art. 97(8^5)
  { art :=  9701, para :=  100, textSha := 0xb638037b599599a87d61db3cebd169dbcfe81d8b18265cef0d0a403a5d5c5f54 }, -- Art. 97^1(1)
  { art :=  9701, para :=  200, textSha := 0xc2b40e15b0b253eb0e6a819f93a5e92d67cfe4e5cef5077b82fc395e9ff550f0 }, -- Art. 97^1(2)
  { art :=  9800, para :=    0, textSha := 0xa2b1698fc5006edf034faeb65951a3223be6793e77fe9dcc90e4b2197631e4be }, -- Art. 98
  { art :=  9900, para :=  100, textSha := 0x8527bc47d09174ac7aaf3e08c0d44dd59bec132861c3c54ac4633c3f93b4b318 }, -- Art. 99(1)
  { art :=  9900, para :=  200, textSha := 0x1dbe3496bb95a4864b907c32608f7c2ffb2aefd5ba3865ec774774a90bc8db47 }, -- Art. 99(2)
  { art := 10000, para :=  100, textSha := 0xd82eabc3a94f9e32bebc27678d88edee9c13c186c9ede9d53d89f9b40dcd2028 }, -- Art. 100(1)
  { art := 10000, para :=  200, textSha := 0xb2fc1b3ed38535862cd1cee6e164cbfa06e543e169c6265fbd0d2758fe677d67 }, -- Art. 100(2)
  { art := 10000, para :=  300, textSha := 0xb1a8fe2ecca162a11b8e654b8dc4a99798f4864230d5dfb9cf4a4e2dea6a7f4a }, -- Art. 100(3)
  { art := 10000, para :=  400, textSha := 0x5864bd7696d329df4761f2904c3edf7a4873e7261d132cea45e4059402e30ed3 }, -- Art. 100(4)
  { art := 10000, para :=  500, textSha := 0x9e119a4f1ba6c3f8b73667270d676e9da62cc16c3d3436b746a009efcabf8b0a }, -- Art. 100(5)
  { art := 10100, para :=  100, textSha := 0xde065b4f7a04e72b18f40e5b9fb51d204a67bdb963285038a547a163aa15c6f1 }, -- Art. 101(1)
  { art := 10100, para :=  200, textSha := 0xd7025aa19ef4fed313c41db7f2a8ee78ccd8be9f03f62e5de86f517418a6c162 }, -- Art. 101(2)
  { art := 10100, para :=  300, textSha := 0x889aa10c57ccf381fc00eecde3506f21f0a5ad85e3a55a84739f8bba0300727e }, -- Art. 101(3)
  { art := 10100, para :=  400, textSha := 0x02dac59e71a5dd4ec910ea5c7c74b515e97950a2d5ee811aca4a44b802484948 }, -- Art. 101(4)
  { art := 10100, para :=  500, textSha := 0x69a00d007c8a3c8673a0c3c37de242a76d464cb3bef73711e01d5d3eb873de92 }, -- Art. 101(5)
  { art := 10100, para :=  600, textSha := 0x81fc4becde1211874a90abf3da3abb0b3fd69a1c0fd836f0c7971f1a82317e26 }, -- Art. 101(6)
  { art := 10300, para :=  100, textSha := 0xea790a7d3503c1a6aa3252c33b1f2224960b04e06ba58addbaacbd921436d55a }, -- Art. 103(1)
  { art := 10300, para :=  200, textSha := 0x2370b631db437c12b4380237daef4e7d97d111699467e301853fe85365e7dbe9 }, -- Art. 103(2)
  { art := 10400, para :=  100, textSha := 0xfa080494b872de487f7454287b77daa913b2c4dffe79a793288527e1f84c8a55 }, -- Art. 104(1)
  { art := 10400, para :=  200, textSha := 0x833ccccb33a367e962ae8dc9267cdbc90639614fe8572ea42a84f0fac3a1998e }, -- Art. 104(2)
  { art := 10400, para :=  300, textSha := 0xc4803f2f335acb387e822bad0b1bd9933301b3f50efffdccd77e2d8bd6524e2e }, -- Art. 104(3)
  { art := 10500, para :=  100, textSha := 0x5fbc754ca502ecde75bad25ec23a2f37490df4a36d4a473f3f3819abba988799 }, -- Art. 105(1)
  { art := 10500, para :=  200, textSha := 0x26f97ac1ccc997e2673d92a0675b2b3ceb40816b92d1fce4ed1f1b4337426d00 }, -- Art. 105(2)
  { art := 10500, para :=  300, textSha := 0x24d0704190e73aed7be6a172f8c892afbd04ca3d27af3d08a8be2d97b5b0020a }, -- Art. 105(3)
  { art := 10500, para :=  400, textSha := 0x843abe5e51c53608c0f2c7f6a19fc2e349c756347eda2d5c8c27449a2895481c }, -- Art. 105(4)
  { art := 10500, para :=  500, textSha := 0x0c55a3405cad8130247db9f9266cf1f2bef6aaf6623a79e3f68909a54e59ecdc }, -- Art. 105(5)
  { art := 10600, para :=  100, textSha := 0x66989e09f45ceac2ec5a859684f69576e38e899ba73210190c1840fcd02722f6 }, -- Art. 106(1)
  { art := 10600, para :=  200, textSha := 0x78d8742a4bbda7d435b2c933a8e73295155992dfa49931f5cf5e9f9cf0c6ae9f }, -- Art. 106(2)
  { art := 10600, para :=  300, textSha := 0x5df35b2661973f49b599db3c854a8d2f13f0a56fa689f1bab68578ca0e2b4ed5 }, -- Art. 106(3)
  { art := 10600, para :=  400, textSha := 0xc13090f033b684a9c3f91cc4c51d046e6e10d7c39ea3a1f961490fef29a1432d }, -- Art. 106(4)
  { art := 10600, para :=  500, textSha := 0xa112f856d57fb014ddfdffcbfb8398000871600aa2732d7086876e8a254427b8 }, -- Art. 106(5)
  { art := 10600, para :=  600, textSha := 0xb686dc1e78272669ea419aeabc2d3dd9f8496654880f0bc2a9f0da79dd0b8433 }, -- Art. 106(6)
  { art := 10600, para :=  700, textSha := 0xbed23351c5c82dda5104e1f6e69a48ddfd4774cf762691dffe9b3219ed624a7f }, -- Art. 106(7)
  { art := 10600, para :=  800, textSha := 0x5ac5c5ab8e4ea00eaf01b3a73c8994164248180b4d9f7b2bed73f2929ef7a8af }, -- Art. 106(8)
  { art := 10600, para :=  900, textSha := 0x1dafe00e38c29afbc9eb7734e4218b59fb5e433b9860683483a1e7d64ab455d8 }, -- Art. 106(9)
  { art := 10700, para :=  100, textSha := 0x463d8ca84b68dad75903b8572960a7ddc610a877a7340ed079f6aa6d64b73770 }, -- Art. 107(1)
  { art := 10700, para :=  200, textSha := 0x10dcd34cac77ba8afffed657843af470655b32318c233f10a495bed3db236fde }, -- Art. 107(2)
  { art := 10700, para :=  300, textSha := 0xf5c7e64a28e2c9e7791c4f872999056013de12419645d3c814b8c4d451faa4da }, -- Art. 107(3)
  { art := 10700, para :=  400, textSha := 0x6f8139b7065d31495cc712ee17ebd8b621660a51fe4373b8ef0365b22d25a619 }, -- Art. 107(4)
  { art := 10700, para :=  500, textSha := 0x01feccf0e80aef5132d3d4dbd5688634d1c9e986d8d7c617bce9392af26e8421 }, -- Art. 107(5)
  { art := 10700, para :=  600, textSha := 0xbe358959f5495a0feebd34fe16ddec8c450025ce7c0834f3af18599c7081329a }, -- Art. 107(6)
  { art := 10700, para :=  700, textSha := 0xb01c3fa15cd0debd8dc61c07819cc42be728e5085fd73c7811b34434b2b162e3 }, -- Art. 107(7)
  { art := 10700, para :=  800, textSha := 0x1aed3468b730cfeb3f93a38f8c09b14fe92958df35d3b4ac86c9a02907db4115 }, -- Art. 107(8)
  { art := 10700, para :=  900, textSha := 0xa94d56d3112973d21839187f84a3f21e14cd2a43389892df88c2eb1420df7708 }, -- Art. 107(9)
  { art := 10800, para :=  100, textSha := 0x5047dc60303abac41b109dcc8937c27305420b9d962dc75da6ea06e2188c1510 }, -- Art. 108(1)
  { art := 10800, para :=  200, textSha := 0xfc681d123547991aaf99bd049f3c23d75ae9796b2c5a678037a255bcbae23ddc }, -- Art. 108(2)
  { art := 10800, para :=  300, textSha := 0xbd68625d9f14b35537680fb6c279017eec90584d8b058b4ebae82e763806c089 }, -- Art. 108(3)
  { art := 10900, para :=    0, textSha := 0x89dbfec31e23899a4549e740b7c48bea14c26ca24c99038d0a2504d0c816f423 }, -- Art. 109
  { art := 11000, para :=  100, textSha := 0xc36f4cc85a804510cf65722913946b9bdfc638d5ce2ce7828ff6a6aeec319a7e }, -- Art. 110(1)
  { art := 11000, para :=  200, textSha := 0xe1f4851bed085798eb0f0b5e6eb802c9d5a2a40e99f5ef951ffd883d65758896 }, -- Art. 110(2)
  { art := 11000, para :=  201, textSha := 0x475f98f34aa89af980ff6cb486cf07e7b984f2416b1ef863089f8123bcbb247a }, -- Art. 110(2^1)
  { art := 11000, para :=  202, textSha := 0x99dc914201060ced9da4862bb8018a4a36813a418efbfe644f53b26881b9b3fe }, -- Art. 110(2^2)
  { art := 11000, para :=  300, textSha := 0xd01f10e5e5b38670d69ab4a636a3348714429c6ab282b6608913eb8980b3af31 }, -- Art. 110(3)
  { art := 11000, para :=  400, textSha := 0x747d3d803727e2274b93e6ac7b9133b855625d205218d1649ca6733d6461a52d }, -- Art. 110(4)
  { art := 11000, para :=  500, textSha := 0x24ac6123670078389877266f8ca1c4be750584d3fc789f4f794682fa13f6da64 }, -- Art. 110(5)
  { art := 11000, para :=  600, textSha := 0x11aad317387533398093a5ae5d5dea19f297887c18b24c6e97a40928986614c8 }, -- Art. 110(6)
  { art := 11100, para :=  100, textSha := 0x72e3ffec169bd7c16e420d14336cfe8599950047f51c6ecb427c5a5d6c0eca60 }, -- Art. 111(1)
  { art := 11100, para :=  200, textSha := 0x0209c20f5bfeef2445bcf57330ca360d5c0acf145eb641623641a14f45354e6e }, -- Art. 111(2)
  { art := 11100, para :=  201, textSha := 0xf76d8e9c4600d883a16218ade5125af5a2fd481ff295de1fe3f663c3f6a1c4a7 }, -- Art. 111(2^1)
  { art := 11100, para :=  202, textSha := 0xcd72a4baaf24ef32c8f993254d8f67d9a9bbce74bc58978e97721270598e7ce1 }, -- Art. 111(2^2)
  { art := 11100, para :=  203, textSha := 0x109378b62816073caa67323750b1162441e316a64b03c00b34d20c2aa9b23c65 }, -- Art. 111(2^3)
  { art := 11100, para :=  204, textSha := 0x5c1d1abfcf9b4a5b2f42b078e5c80fe29f911acb0e660e36b647b2456be4cdcf }, -- Art. 111(2^4)
  { art := 11100, para :=  205, textSha := 0xd968f865bcc99f44131d922d6cb074dd62ff4b84a8041528580bffac0900e283 }, -- Art. 111(2^5)
  { art := 11100, para :=  206, textSha := 0x98929a2a126d5b82ead9ff83e75d6feaa216af6cbf06c64eb9fb0d5414ec9e61 }, -- Art. 111(2^6)
  { art := 11100, para :=  207, textSha := 0x9f057258eb4998aef5dc78a8e4cd2dfd4e266f72df37fec9515b46082b70ecf7 }, -- Art. 111(2^7)
  { art := 11100, para :=  208, textSha := 0xd322d76883fc061473ec515f05f13440ee5fd7929467782b750a67ece77db733 }, -- Art. 111(2^8)
  { art := 11100, para :=  209, textSha := 0xc9fe50dc3824ee407742ccae47a83597d4e0a739128841bff76be63d5e9fc713 }, -- Art. 111(2^9)
  { art := 11100, para :=  300, textSha := 0x6cd58d647d0f65c7568cd3545d37f310f65e5f5ca0ff5f400a402f9dc048a63e }, -- Art. 111(3)
  { art := 11100, para :=  400, textSha := 0x971813dc29b4b73d5b3f0b02112807de350cc1622c565e144cdd102ead24d686 }, -- Art. 111(4)
  { art := 11100, para :=  401, textSha := 0x2177d8d46e5723b200323fc0660a3d50445fc4906973706355d3823730b51135 }, -- Art. 111(4^1)
  { art := 11100, para :=  500, textSha := 0x87d91b22586d37818cb80fd4db9c11756b51961f0119052da489e501ff79efd6 }, -- Art. 111(5)
  { art := 11100, para :=  600, textSha := 0x5ed3fc629661986c5f195ba57bb61b3b2102b7bde3a941b89a534935e0b7a0cb }, -- Art. 111(6)
  { art := 11100, para :=  601, textSha := 0xcb39e4404e491b9c09c61b3ed4eaec46b6c1c5145fa8b0ab4258fa993137c5bf }, -- Art. 111(6^1)
  { art := 11100, para :=  602, textSha := 0xbf2a5094e489c2be73bde8862321df5f78a95156e4ca6df3661dc8e8cd1895cf }, -- Art. 111(6^2)
  { art := 11100, para :=  603, textSha := 0xff4951968bd086ee5b564d2deb31a6040e0d88ef12f0357ade13e8ff8521cba4 }, -- Art. 111(6^3)
  { art := 11100, para :=  604, textSha := 0xa75e6e476d47d0c7f5ae84e5a6f1c380150207a98f987a937dea94d5060c4293 }, -- Art. 111(6^4)
  { art := 11100, para :=  605, textSha := 0x14faf66b1f9c22c3521587296b1bdb9cf0554f94baa0aad3ca6befc972caee1d }, -- Art. 111(6^5)
  { art := 11100, para :=  606, textSha := 0xcd0bbae3c4d20ff33d09b464e80197e2450d91bfe8df92ba83209216a551412a }, -- Art. 111(6^6)
  { art := 11100, para :=  607, textSha := 0x83e2a37da68e286ebcce09ac65afd9ee1c96e2e4bb8fc40fcf0f2bd7b9670818 }, -- Art. 111(6^7)
  { art := 11100, para :=  608, textSha := 0xeab546d45a5651e8e315d3fda866ff396a3fbf8fef2c883611137a542417d7af }, -- Art. 111(6^8)
  { art := 11100, para :=  700, textSha := 0x86edd3d12cfb88fe6dc425f8e697474d059cefdcf038b8ecd5300f809ada04cc }, -- Art. 111(7)
  { art := 11100, para :=  701, textSha := 0x802a3e9b24858487f6e14754a63963da5071537a49393624f998d5be8c206458 }, -- Art. 111(7^1)
  { art := 11100, para :=  800, textSha := 0x847cfd7495ccfbeb24a2577d040dafb1a5dd84d5a4e996351f5c88abda6bfb2e }, -- Art. 111(8)
  { art := 11200, para :=    0, textSha := 0x60d004f439855220b4cec5510d71df63b460072c5450b1d77c7683b57cac7720 }, -- Art. 112
  { art := 11300, para :=    0, textSha := 0xa5b7d0b1b25e648e522806b65f8f49906ad3040458fc678349c90f95ea4c7e0e }, -- Art. 113
  { art := 11400, para :=  100, textSha := 0x819d8c373d00fc221b3602aba1b2411ce798dd1199c135deca6e860e24154feb }, -- Art. 114(1)
  { art := 11400, para :=  200, textSha := 0x3250f04b2e7d4535c7fdaba0152bf56959ac079400f19c4afe2dc72061262f3e }, -- Art. 114(2)
  { art := 11400, para :=  300, textSha := 0xe1cd04c0a7709edd7124cc6c777cfde78a652ee97b847edacf394e4cf4bb8440 }, -- Art. 114(3)
  { art := 11500, para :=  100, textSha := 0x2b1883b3e078e5861bd4a457e332940f88bfb17c7050fe03058a1cb3f1206cb0 }, -- Art. 115(1)
  { art := 11500, para :=  101, textSha := 0xd60ed1fc1b0d825137dfb840f1f82f23ab2c7ad0759a0c566488c55ba363fe45 }, -- Art. 115(1^1)
  { art := 11500, para :=  102, textSha := 0xdff3fb536f2fc9fa22c01f005af69c63697d3a891d629c444c84677eb59ee86f }, -- Art. 115(1^2)
  { art := 11500, para :=  200, textSha := 0x5e3c651b2cef7e1b34ec422f7d5d0a728e04d67678fd41df6266adc3c229327e }, -- Art. 115(2)
  { art := 11500, para :=  201, textSha := 0xa555b595c7b6ef45dac2d061ac07063485e32686532058c79c044be4a8cae809 }, -- Art. 115(2^1)
  { art := 11500, para :=  300, textSha := 0x5150bf80fb06f0fdd7efd5a77bf28f5d69970289a04717e0576dfe39ab5989b7 }, -- Art. 115(3)
  { art := 11600, para :=  100, textSha := 0x40935fe3747ac53bbf8a092c7e3434805fb10b80e8d6f3c6f5c41bf89b2eda17 }, -- Art. 116(1)
  { art := 11600, para :=  101, textSha := 0xdb35c818fb4b9f7f2a605f700bc894d46f83fde1850078f5be0abe2a4359554a }, -- Art. 116(1^1)
  { art := 11600, para :=  200, textSha := 0x4f119f5a5fdf7462d86b2d26c11fb7e420474cb499873f631d9218918191ab8f }, -- Art. 116(2)
  { art := 11600, para :=  201, textSha := 0x81d6220a564c34c38a35a7162e065abb69d90e09680fd0300eddba612d54af57 }, -- Art. 116(2^1)
  { art := 11600, para :=  300, textSha := 0x23c43d29f8885c8e62c8b7acb086101e3e321af137ade5fcd07d176ae971bf68 }, -- Art. 116(3)
  { art := 11600, para :=  301, textSha := 0x33f0ed62bb7dfc69359eacb47b2ab330f080d91f14413b8fbc271f755cc63c17 }, -- Art. 116(3^1)
  { art := 11600, para :=  302, textSha := 0x8ffd20be75431582316524512792fa50fa2f29dd26ac415d0ceadac6b7737a8d }, -- Art. 116(3^2)
  { art := 11600, para :=  500, textSha := 0xc7fcd655240e91359e3d838c5462d27aaee79e83464dc00f1de24831360a02aa }, -- Art. 116(5)
  { art := 11600, para :=  700, textSha := 0x483a79f6404c4ea4e985b7cf360833b2352123bd9b38a99b4091948a506f5b7f }, -- Art. 116(7)
  { art := 11700, para :=    0, textSha := 0x4e32e4a61271bee6ec85749897ac80e4afeda047ed9d0ee3e24b0f12a7d1a884 }, -- Art. 117
  { art := 11900, para :=  100, textSha := 0x2bf3ea6937be34cd4073d702aed04b51eb7a5bf9f797bc5310e1b79c1861d73f }, -- Art. 119(1)
  { art := 11900, para :=  200, textSha := 0xae73c737138b6804d8c2008e03bb97a4f6eae013696986043e6011a824144a49 }, -- Art. 119(2)
  { art := 11900, para :=  300, textSha := 0x5082da2692bbe85eeb5eb08880081fb1ba2b526a8fb92eabcd571211787d15ea }, -- Art. 119(3)
  { art := 11900, para :=  400, textSha := 0xe12c7873315a96f0c19f0a5a9f6a98b45b47cde30a7a67b3e6c3f02d0b8c4f6b }, -- Art. 119(4)
  { art := 12300, para :=  102, textSha := 0x2adaca86d8d486316fc4f27b6e0c711286fea11a26eaebfa4a168c107dd2d39c }, -- Art. 123(1^2)
  { art := 12300, para :=  700, textSha := 0x422256a5a406f1676ef401cad71780955dd1ace5931138526bd2a11c7ae87a52 }  -- Art. 123(7)
]

/-- Coupled Title V (`T06`) statutory nodes governing monthly pension CASS and its 2028 sunset. -/
def capGains_titleV_cites : List Cite := [
  { art := 15400, para :=  100, textSha := 0x011ca1bab6135097e5bb1909cb978b21ea2867737313645280ca61d35042da94 }, -- Art. 154(1) lit. h^2)
  { art := 15500, para :=  100, textSha := 0x818186361731860f3dd7831392b5d6e80f0a7d967842c1dbdcd78856220a0028 }, -- Art. 155(1) lit. a^2)
  { art := 15600, para :=    0, textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156 (10% CASS)
  { art := 15706, para :=    0, textSha := 0x1024a6a098e59f7d093f4fbb5e09e74253a2401eaae1f8025c4f7523bc6b833f }, -- Art. 157^6 (pension - 3,000 lei)
  { art := 16800, para :=  100, textSha := 0xd6fa0d88f9d8c6d8a87215a4991ccf7d9a2abd7c466f1c79d18695aa8ff6728e }, -- Art. 168(1) withholding by pension payer
  { art := 16800, para :=  500, textSha := 0x9c01f68f350b57b616d657d7d20ad7e644ece4067dfc1b95013be0e108719356 }, -- Art. 168(5) 10% * Art. 157^6 base
  { art := 22008, para :=  400, textSha := 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250 }  -- Art. 220^8(4) sunset exempt from 2028-01-01
]

/-- Verify that a pinned `Cite` exists, is active (not repealed/eliminated), and matches `t`. -/
def citeMatchesTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem capGains_specA_cites_count : capGains_specA_cites.length = 150 := by
  decide +kernel

/-- Kernel freshness proof: all 150 cited Title IV (`T05`) nodes are active and SHA-256 identical to `T05.tree`. -/
theorem capGains_specA_cites_fresh :
    capGains_specA_cites.all (citeMatchesTree RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-- Kernel freshness proof: all 7 coupled Title V (`T06`) pension-CASS nodes are active and SHA-256 identical to `T06.tree`. -/
theorem capGains_titleV_cites_fresh :
    capGains_titleV_cites.all (citeMatchesTree RoFiscal.Generated.CF.T06.tree) = true := by
  decide +kernel

/-- Negative control: mutating any cited SHA-256 digest fails `citeMatchesTree`. -/
theorem capGains_specA_cites_catches_mutation :
    citeMatchesTree RoFiscal.Generated.CF.T05.tree { art := 9700, para := 801, textSha := 12345 } = false ∧
    citeMatchesTree RoFiscal.Generated.CF.T05.tree { art := 11600, para := 201, textSha := 99999 } = false ∧
    citeMatchesTree RoFiscal.Generated.CF.T06.tree { art := 15706, para := 0, textSha := 42 } = false := by
  decide +kernel

/-- Repealed-node sentinels in `T05.tree`: `Art. 101^1` (special pension progressive tiers repealed 2025-03-13),
    `Art. 102` (repealed 2019-04-01), `Art. 96(3)-(4)`, `Art. 97(9)`, `Art. 110(7)-(13)`, and `Art. 116(3^3),(4),(6)`. -/
theorem capGains_repealed_sentinels :
    (match RoFiscal.Generated.CF.T05.tree.find 10101 with
     | some a => a.repealed && a.repealedOn == some (ymd 2025 3 13)
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T05.tree.find 10200 with
     | some a => a.repealed && a.repealedOn == some (ymd 2019 4 1)
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T05.tree.find 9600 with
     | some a =>
         (match a.paras.find 300 with | some p => p.repealed | none => false) &&
         (match a.paras.find 400 with | some p => p.repealed | none => false)
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T05.tree.find 9700 with
     | some a => match a.paras.find 900 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T05.tree.find 11000 with
     | some a =>
         [700, 800, 900, 1000, 1100, 1200, 1300].all (fun d =>
           match a.paras.find d with | some p => p.repealed | none => false)
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T05.tree.find 11600 with
     | some a =>
         [303, 400, 600].all (fun d =>
           match a.paras.find d with | some p => p.repealed | none => false)
     | none => false) = true := by
  decide +kernel

/-!
## 2. Statutory Milestones, Rates, Typed Blockers, and Core `Rat` Helpers
-/

/-- Effective date of `OUG nr. 156/2024` (10% dividends on 2025 distributions): `2025-01-01`. -/
def dayOug156Start : Day := ymd 2025 1 1

/-- Repeal date of `Art. 101^1` progressive special-pension tiers (CCR Dec. 724/2024): `2025-03-13`. -/
def dayArt101_1Repealed : Day := ymd 2025 3 13

/-- Effective date of `Legea nr. 141/2025` Art. II pct. 6, 7, 8, 26–28 (Art. 97^1 foreign-market RO bonds,
    monthly pension CASS, and 4%/20%/40% gambling schedule): `2025-08-01`. -/
def dayLegea141Start : Day := ymd 2025 8 1

/-- Effective date of `Legea nr. 141/2025` Art. VII(1)(c) (16% dividends), `Legea nr. 239/2025`
    Art. XIII(1)(a),(2)(b)-(d) (broker 3%/6%, direct capgains 16%, crypto 16%), and `OUG nr. 89/2025`
    Art. I pct. 8 (Art. 115(1)(b) 16% shareholder personal-use benefits): `2026-01-01`. -/
def day2026ReformStart : Day := ymd 2026 1 1

/-- Statutory sunset of monthly pension CASS (`Art. 220^8(4)` & `Legea nr. 141/2025 Art. VII(3)`):
    exempt starting `2028-01-01` (half-open upper bound of `2025-08-01 .. 2027-12-31`). -/
def dayPensionCassSunset : Day := ymd 2028 1 1

/-- Half-open validity window `[2025-08-01, 2028-01-01)` for monthly pension CASS (`Art. 157^6`). -/
def pensionCassWindow : Window :=
  { first := dayLegea141Start, stop := some dayPensionCassSunset }

/-- Typed `FactKey` alias for missing notary chamber market-study minimum value (`Art. 111(4^1)`). -/
def fkNotaryMarketGrid : FactKey := .historicalText 111 401

/-- Exact statutory percentage rates (positive denominator proofs in core Lean). -/
def rate0Pct  : Rate := { num :=  0, den := 100, den_pos := by omega }
def rate1Pct  : Rate := { num :=  1, den := 100, den_pos := by omega }
def rate3Pct  : Rate := { num :=  3, den := 100, den_pos := by omega }
def rate4Pct  : Rate := { num :=  4, den := 100, den_pos := by omega }
def rate6Pct  : Rate := { num :=  6, den := 100, den_pos := by omega }
def rate8Pct  : Rate := { num :=  8, den := 100, den_pos := by omega }
def rate10Pct : Rate := { num := 10, den := 100, den_pos := by omega }
def rate16Pct : Rate := { num := 16, den := 100, den_pos := by omega }
def rate20Pct : Rate := { num := 20, den := 100, den_pos := by omega }
def rate40Pct : Rate := { num := 40, den := 100, den_pos := by omega }
def rate70Pct : Rate := { num := 70, den := 100, den_pos := by omega }
def rate80Pct : Rate := { num := 80, den := 100, den_pos := by omega }

/-- Exact nonnegative clamp `max(0, q)` on core Lean `Rat`. -/
def ratMaxZero (q : Rat) : Rat :=
  if q ≤ 0 then 0 else q

/-- Exact maximum of two core Lean `Rat` values. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Exact minimum of two core Lean `Rat` values. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Nonnegative integer clamp `max(0, x)` on `Int`. -/
def intMaxZero (x : Int) : Int :=
  if x ≤ 0 then 0 else x

/-- Civil-calendar date tuple `(year, month, day)` for exact multi-year anniversary checks (`Art. 111(1),(3)`). -/
structure CalDate where
  year : Nat
  month : Nat
  day : Nat
deriving DecidableEq, Repr

/-- Exact civil-calendar anniversary predicate: `endDate ≤ startDate + years` inclusive.
    Implements "până la 3 ani inclusiv" (`Art. 111(1)`) and "în termen de 2 ani" (`Art. 111(3)`). -/
def withinYearsInclusive (startDate endDate : CalDate) (years : Nat) : Bool :=
  let annivY := startDate.year + years
  if endDate.year < annivY then true
  else if annivY < endDate.year then false
  else if endDate.month < startDate.month then true
  else if startDate.month < endDate.month then false
  else decide (endDate.day ≤ startDate.day)

/-- Collection & payment channel for Title IV tax liabilities. -/
inductive CollectionChannel where
  | exemptZero
  | withholdingMonthly25        -- Art. 97(1)-(3),(7),(8^4), Art. 101(1), Art. 110(6), Art. 111(6), Art. 115(3)
  | withholdingJan25NextYear    -- Art. 97(7): dividends distributed but unpaid by Dec 31
  | withholdingLiquidationONRC  -- Art. 97(5): corporate liquidation by final financial statement filing
  | withholdingAdvanceD212      -- Art. 115(2^1) & Art. 123(8): ANRP claims lit. k^1) advance payment regularized in D212
  | selfAssessmentD212          -- Art. 97^1(2), Art. 107(1)-(2), Art. 116(1)-(2^1), Art. 123(1^2)
  | taxAuditDecision            -- Art. 117: ANAF assessment decision (decizie de impunere)
  | quarterly25thSuspensive     -- Art. 111(6^1)-(6^3): 25th of month following quarter of receipt
deriving DecidableEq, Repr

/-- Core `Rat` helper: `a ≤ b → 0 ≤ c → a * c ≤ b * c`. -/
private theorem rat_mul_le_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right hab hc

/-- Core `Rat` helper: `a ≤ b → a - c ≤ b - c`. -/
private theorem rat_sub_le_sub_right {a b c : Rat} (hab : a ≤ b) :
    a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr hab

/-- Core `Rat` helper: `a ≤ b → c ≤ d → a + c ≤ b + d`. -/
private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

/-- Core `Rat` helper: `x - 0 = x`. -/
private theorem rat_sub_zero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg]
  have h0 : -(0 : Rat) = 0 := by decide +kernel
  rw [h0, Rat.add_zero]

/-- Core `Rat` helper: `x * (a - b) = x * a - x * b`. -/
private theorem rat_mul_sub (x a b : Rat) : x * (a - b) = x * a - x * b := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

/-- Core `Rat` helper: `x - x * r = x * (1 - r)`. -/
private theorem rat_sub_mul (x r : Rat) : x - x * r = x * (1 - r) := by
  rw [rat_mul_sub, Rat.mul_one]

/-- Core `Rat` helper: `(a + x) - (b + x) = a - b`. -/
private theorem rat_add_sub_add_right (a b x : Rat) : (a + x) - (b + x) = a - b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc x,
      Rat.add_comm x (-b), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]

/-- Core `Rat` helper: `(a + x) - (b + y) = (a - b) + (x - y)`. -/
private theorem rat_add_sub_add (a b x y : Rat) : (a + x) - (b + y) = (a - b) + (x - y) := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc x,
      Rat.add_comm x (-b), Rat.add_assoc, ← Rat.add_assoc a,
      ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]

/-- Core `Rat` helper: `a + b - c = a + (b - c)`. -/
private theorem rat_add_sub_assoc (a b c : Rat) : a + b - c = a + (b - c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]

/-- Exact `toRat` evaluation lemmas for statutory rates. -/
private theorem rate1Pct_toRat  : rate1Pct.toRat  = 1 / 100  := by decide +kernel
private theorem rate3Pct_toRat  : rate3Pct.toRat  = 3 / 100  := by decide +kernel
private theorem rate4Pct_toRat  : rate4Pct.toRat  = 4 / 100  := by decide +kernel
private theorem rate6Pct_toRat  : rate6Pct.toRat  = 6 / 100  := by decide +kernel
private theorem rate10Pct_toRat : rate10Pct.toRat = 10 / 100 := by decide +kernel
private theorem rate20Pct_toRat : rate20Pct.toRat = 20 / 100 := by decide +kernel
private theorem rate40Pct_toRat : rate40Pct.toRat = 40 / 100 := by decide +kernel
private theorem rate70Pct_toRat : rate70Pct.toRat = 70 / 100 := by decide +kernel
private theorem rate80Pct_toRat : rate80Pct.toRat = 80 / 100 := by decide +kernel

/-- Core `Rat` helper: `a ≤ b → (a : Rat) ≤ (b : Rat)` for `Int`. -/
private theorem int_cast_le_rat {a b : Int} (hab : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  simpa using (Rat.intCast_le_intCast (a := a) (b := b)).mpr hab

/-- Core `Rat` helper: `a < b → (a : Rat) < (b : Rat)` for `Int`. -/
private theorem int_cast_lt_rat {a b : Int} (hab : a < b) : (a : Rat) < (b : Rat) := by
  simpa using (Rat.intCast_lt_intCast (a := a) (b := b)).mpr hab

/-!
## 3. Investments (`Arts. 91–98`, `Art. 119`, `Art. 123(1^2)`)
-/

/-- Statutory investment-income exemptions under `Art. 93(1)` and `Art. 93(2)`. -/
inductive Art93Exemption where
  | none
  | publicDebtInstrument         -- Art. 93(1) lit. a): state/UAT debt instruments (Fidelis, Tezaur, repo/reverse repo)
  | carMemberDistribution        -- Art. 93(1) lit. b): CAR social-fund distributions
  | fondulProprietateaFirstTrade -- Art. 93(1) lit. c): Fondul Proprietatea first trading (Legea 247/2005)
  | ccsdPaymentTitle             -- Art. 93(1) lit. d): CCSD compensation payment titles
  | nonTaxableTransferEvent      -- Art. 93(2): inheritance/donation acq., spousal/partition, bonus shares, contribution return, etc.
deriving DecidableEq, Repr

/-- `Art. 93(1)-(2)` exempt predicate. -/
def Art93Exemption.isExempt : Art93Exemption → Bool
  | .none => false
  | _ => true

/-- Interest income source categories (`Art. 97(1)-(3)` vs `Art. 97^1` foreign-market RO corporate bonds). -/
inductive InterestKind where
  | sightOrTermDeposit            -- Art. 97(1)-(2): bank deposits, savings instruments, civil loans
  | borrowedSecuritiesInterest    -- Art. 97(3): interest paid by issuer during securities lending
  | foreignMarketRoCorpBond       -- Art. 97^1 (eff. 2025-08-01): bonds issued by RO PJ on foreign capital markets
deriving DecidableEq, Repr

/-- Input facts for interest income (`Art. 97(1)-(3)` and `Art. 97^1`). -/
structure InterestFacts where
  creditOrPayDay : Day
  kind : InterestKind
  grossInterestBani : Int
  exemption : Art93Exemption := .none
deriving DecidableEq, Repr

/-- Computed interest tax output. -/
structure InterestTaxResult where
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate interest tax under `Art. 93(1)(a)`, `Art. 97(1)-(3)`, and `Art. 97^1` (eff. `2025-08-01`).
    For `foreignMarketRoCorpBond` paid & credited on or after `2025-08-01`, collection shifts from
    Art. 97(2) withholding to Art. 97^1(2) D212 self-assessment while remaining at `10%`. -/
def evalInterestTax (f : InterestFacts) : InterestTaxResult :=
  if f.exemption.isExempt || f.grossInterestBani ≤ 0 then
    { rateRat := 0
      taxExactBani := 0
      taxArt66RoundedBani := 0
      netExactBani := (intMaxZero f.grossInterestBani : Rat)
      channel := .exemptZero }
  else
    let tax := rate10Pct.exactBani f.grossInterestBani
    let ch : CollectionChannel :=
      match f.kind with
      | .foreignMarketRoCorpBond =>
          if dayLegea141Start ≤ f.creditOrPayDay then .selfAssessmentD212
          else .withholdingMonthly25
      | _ => .withholdingMonthly25
    { rateRat := rate10Pct.toRat
      taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      netExactBani := (f.grossInterestBani : Rat) - tax
      channel := ch }

/-- Input facts for corporate liquidation or non-contribution capital reduction (`Art. 94(11)` & `Art. 97(5)`). -/
structure LiquidationFacts where
  distributionBani : Int
  contributionOrFiscalValueBani : Int
  isCapitalReduction : Bool := false -- false = full liquidation (ONRC deadline), true = capital reduction (25th next month)
  isPureContributionReturn : Bool := false -- Art. 93(2) lit. g): non-taxable return of capital contribution
deriving DecidableEq, Repr

/-- Computed liquidation / capital-reduction tax output (`Art. 94(11)` & `Art. 97(5)`). -/
structure LiquidationTaxResult where
  taxableBaseBani : Int
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate `Art. 94(11)` + `Art. 97(5)` 10% final withholding tax on liquidation / capital reduction excess. -/
def evalLiquidationTax (f : LiquidationFacts) : LiquidationTaxResult :=
  if f.isPureContributionReturn then
    { taxableBaseBani := 0
      rateRat := 0
      taxExactBani := 0
      taxArt66RoundedBani := 0
      channel := .exemptZero }
  else
    let base := intMaxZero (f.distributionBani - f.contributionOrFiscalValueBani)
    if base ≤ 0 then
      { taxableBaseBani := 0
        rateRat := 0
        taxExactBani := 0
        taxArt66RoundedBani := 0
        channel := .exemptZero }
    else
      let tax := rate10Pct.exactBani base
      { taxableBaseBani := base
        rateRat := rate10Pct.toRat
        taxExactBani := tax
        taxArt66RoundedBani := roundArt66HalfDownRat tax
        channel := if f.isCapitalReduction then .withholdingMonthly25 else .withholdingLiquidationONRC }

/-- Input facts for dividend & collective-investment distributions (`Art. 97(7)`, `OUG 156/2024 Art. LXV`,
    `Legea 141/2025 Art. VII(1)(c),(2)`). -/
structure DividendFacts where
  distDay : Day
  grossDividendBani : Int
  is2024InterimProtected : Bool := false -- OUG 156/2024 Art. LXV(5): 8% protected
  is2025InterimProtected : Bool := false -- Legea 141/2025 Art. VII(2): 10% protected
  paidByYearEnd : Bool := true           -- false => tax due Jan 25 next year (Art. 97(7))
deriving DecidableEq, Repr

/-- Statutory dividend withholding rate selector (`Art. 97(7)` + transitional acts). -/
def dividendTaxRate (f : DividendFacts) : Rate :=
  if f.is2024InterimProtected then rate8Pct
  else if f.is2025InterimProtected then rate10Pct
  else if f.distDay < dayOug156Start then rate8Pct
  else if f.distDay < day2026ReformStart then rate10Pct
  else rate16Pct

/-- Computed dividend withholding result (`Art. 97(7)`). -/
structure DividendTaxResult where
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate `Art. 97(7)` final dividend withholding tax across 2024 (`8%`), 2025 & protected 2025
    interim (`10%`), and 2026+ distributions (`16%`). -/
def evalDividendTax (f : DividendFacts) : DividendTaxResult :=
  if f.grossDividendBani ≤ 0 then
    { rateRat := 0
      taxExactBani := 0
      taxArt66RoundedBani := 0
      netExactBani := 0
      channel := .exemptZero }
  else
    let r := dividendTaxRate f
    let tax := r.exactBani f.grossDividendBani
    { rateRat := r.toRat
      taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      netExactBani := (f.grossDividendBani : Rat) - tax
      channel := if f.paidByYearEnd then .withholdingMonthly25 else .withholdingJan25NextYear }

/-!
### 3.4 Resident Broker / `Art. 96^1` Intermediary Withholding (`Art. 97(8^1)–(8^5)`)
-/

/-- Financial instrument class eligible for resident-broker withholding (`Art. 97(8^1) lit. a), b)`).
    Note: investment gold (`Art. 96^1(2)`) is EXCLUDED from withholding and taxed via D212 (`Art. 96, 119, 123(1^2)`). -/
inductive BrokerInstrumentKind where
  | security    -- Art. 97(8^1) lit. a): titluri de valoare (Art. 94)
  | derivative  -- Art. 97(8^1) lit. b): instrumente financiare derivate (Art. 95)
deriving DecidableEq, Repr

/-- Statutory holding-period threshold in days (`Art. 97(8^1)`: "mai mare de 365 de zile inclusiv" = `≥ 365`). -/
def brokerLongTermDays : Nat := 365

/-- Statutory `Art. 97(8^1)` withholding rate:
    - Pre-`2026-01-01` (2025): `1%` (`≥ 365` days) / `3%` (`< 365` days).
    - From `2026-01-01` (`Legea 239/2025 Art. XII pct. 12`): `3%` (`≥ 365` days) / `6%` (`< 365` days). -/
def brokerHoldingRate (txDay : Day) (heldDays : Nat) : Rate :=
  if txDay < day2026ReformStart then
    if brokerLongTermDays ≤ heldDays then rate1Pct else rate3Pct
  else
    if brokerLongTermDays ≤ heldDays then rate3Pct else rate6Pct

/-- Single-transaction resident-broker withholding tax (`Art. 97(8^1), (8^5)`).
    Losses (`gainBani ≤ 0`) yield `0` tax and are definitive (never carried forward or offset). -/
def evalBrokerGainTax (txDay : Day) (heldDays : Nat) (gainBani : Int) : Rat :=
  if gainBani ≤ 0 then 0
  else (brokerHoldingRate txDay heldDays).exactBani gainBani

/-- An open acquisition lot for a single symbol in an `Art. 96^1` resident-broker account.
    FIFO order is list order (oldest lot first); `totalCostBani` includes acquisition & direct fees (`Art. 97(8^2)`). -/
structure SecurityLot where
  acquiredDay : Day
  quantity : Nat
  totalCostBani : Nat
deriving DecidableEq, Repr

/-- Total open share quantity across a symbol's FIFO lot queue. -/
def totalLotQty : List SecurityLot → Nat
  | [] => 0
  | l :: ls => l.quantity + totalLotQty ls

/-- Total fiscal cost basis across a symbol's FIFO lot queue (`Art. 97(8^2)`). -/
def totalLotCostBani : List SecurityLot → Nat
  | [] => 0
  | l :: ls => l.totalCostBani + totalLotCostBani ls

/-- Result of executing a single sale of `qtySold` units through an `Art. 96^1` resident broker
    using FIFO holding periods (`Art. 97(8^1)`) and weighted-average fiscal cost (`Art. 97(8^2)`). -/
structure BrokerSaleResult where
  remainingLots : List SecurityLot
  realizedGainOrLossBani : Rat
  taxWithheldExactBani : Rat
  taxArt66RoundedBani : Bani
  definitiveLossBani : Rat -- Art. 97(8^5): non-deductible, non-carryforwardable loss magnitude (>= 0)
deriving DecidableEq, Repr

/-- FIFO lot consumption helper: splits a sale across open lots (oldest first) using the symbol-wide
    weighted-average unit fiscal cost `wacUnitCostBani` (`Art. 97(8^2)`) and per-lot holding period
    `txDay - lot.acquiredDay` (`Art. 97(8^1)`). -/
private def consumeFifoLots (txDay : Day) (saleUnitPriceNetOfFeeBani wacUnitCostBani : Rat) :
    Nat → List SecurityLot → List SecurityLot × Rat × Rat × Rat
  | 0, lots => (lots, 0, 0, 0)
  | _, [] => ([], 0, 0, 0)
  | remQty, l :: ls =>
      let takeQty := min remQty l.quantity
      let heldDays : Nat := (intMaxZero (txDay - l.acquiredDay)).toNat
      let sliceGain : Rat := (takeQty : Rat) * (saleUnitPriceNetOfFeeBani - wacUnitCostBani)
      let sliceRate := brokerHoldingRate txDay heldDays
      let sliceTax : Rat := if sliceGain ≤ 0 then 0 else sliceGain * sliceRate.toRat
      let sliceDefLoss : Rat := if sliceGain < 0 then -sliceGain else 0
      if remQty < l.quantity then
        let keepQty := l.quantity - takeQty
        -- Proportionally preserve remaining integer cost on partial lot (exact when divisible)
        let keepCost := (l.totalCostBani * keepQty) / l.quantity
        let remLot : SecurityLot := { l with quantity := keepQty, totalCostBani := keepCost }
        (remLot :: ls, sliceGain, sliceTax, sliceDefLoss)
      else
        let (restLots, restGain, restTax, restLoss) :=
          consumeFifoLots txDay saleUnitPriceNetOfFeeBani wacUnitCostBani (remQty - takeQty) ls
        (restLots, sliceGain + restGain, sliceTax + restTax, sliceDefLoss + restLoss)

/-- Simulate a symbol sale through an `Art. 96^1` resident broker combining:
    1. Weighted-average fiscal cost per symbol regardless of holding period (`Art. 97(8^2)`),
    2. FIFO holding period per symbol (`Art. 97(8^1)` final sentence, `≥ 365` days vs `< 365` days),
    3. Definitive non-deductible losses (`Art. 97(8^5)`). -/
def simulateBrokerSaleFifoWac (txDay : Day) (qtySold : Nat) (grossProceedsBani sellFeeBani : Nat)
    (lots : List SecurityLot) : BrokerSaleResult :=
  let openQty := totalLotQty lots
  if qtySold == 0 || openQty == 0 then
    { remainingLots := lots
      realizedGainOrLossBani := 0
      taxWithheldExactBani := 0
      taxArt66RoundedBani := 0
      definitiveLossBani := 0 }
  else
    let effectiveSold := min qtySold openQty
    let wacUnit : Rat := (totalLotCostBani lots : Rat) / (openQty : Rat)
    let netUnitProceeds : Rat := ((grossProceedsBani : Int) - (sellFeeBani : Int) : Rat) / (effectiveSold : Rat)
    let (remLots, gain, tax, defLoss) := consumeFifoLots txDay netUnitProceeds wacUnit effectiveSold lots
    { remainingLots := remLots
      realizedGainOrLossBani := gain
      taxWithheldExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      definitiveLossBani := defLoss }

/-!
### 3.5 Direct / Foreign Broker Capital Gains & Investment Gold (`Arts. 94, 95^1, 96, 98, 119, 123(1^2)`)
-/

/-- Statutory acquisition-basis categories under `Art. 94(1)-(9)`. -/
inductive AcquisitionBasisKind where
  | purchase (purchasePriceBani directCostsBani : Int)        -- Art. 94(1),(4),(5),(6)
  | massPrivatization (nominalValueBani : Int)                -- Art. 94(2)
  | stockOptionsPlan (exercisePriceBani txCostsBani : Int)    -- Art. 94(3): 0 if free
  | inheritanceDocumented (deceasedPriceBani succFeesBani : Int) -- Art. 94(9) sentence 1
  | inheritanceUndocumented                                   -- Art. 94(9) sentence 2 => 0
  | donation                                                  -- Art. 94(9) sentence 3 => 0
deriving DecidableEq, Repr

/-- Fiscal value under `Art. 94(1)-(9)` (in bani). -/
def art94FiscalValueBani : AcquisitionBasisKind → Int
  | .purchase p c => p + c
  | .massPrivatization nom => nom
  | .stockOptionsPlan ex c => ex + c
  | .inheritanceDocumented p f => p + f
  | .inheritanceUndocumented => 0
  | .donation => 0

/-- Direct / foreign-broker annual capital-gains tax rate (`Art. 123(1^2)`):
    - `2025` income year: `10%`.
    - `2026+` income year (`Legea 239/2025 Art. XII pct. 16` & `Art. XIII(2)(b)`): `16%`. -/
def directCapGainsRate (incomeYear : Nat) : Rate :=
  if incomeYear < 2026 then rate10Pct else rate16Pct

/-- Prior-year carried-forward net capital loss vintage (`Art. 119(2)-(4)`). -/
structure LossVintage where
  lossYear : Nat
  remainingLossBani : Int
deriving DecidableEq, Repr

/-- Statutory carryforward horizon (`Art. 119(2),(3)(a),(4)`): `5` consecutive fiscal years. -/
def art119CarryforwardYears : Nat := 5

/-- Statutory annual offset cap (`Art. 119(2),(4)`): `70%` of current-year annual net gain. -/
def art119OffsetCapRate : Rate := rate70Pct

/-- Check if a prior-year loss vintage is still eligible in `currentYear` (strictly prior year and within 5 consecutive years). -/
def LossVintage.isEligible (currentYear : Nat) (v : LossVintage) : Bool :=
  decide (v.lossYear < currentYear) &&
  decide (currentYear - v.lossYear ≤ art119CarryforwardYears) &&
  decide (0 < v.remainingLossBani)

/-- Chronologically absorb eligible prior-year losses against a remaining `capBani` (`Art. 119(3)(a)`).
    Returns `(totalAbsorbedBani, updatedVintages)` where expired vintages are dropped (`Art. 119(3)(c)`). -/
def absorbArt119Losses (currentYear : Nat) : Rat → List LossVintage → Rat × List LossVintage
  | _, [] => (0, [])
  | remCap, v :: vs =>
      if !v.isEligible currentYear then
        absorbArt119Losses currentYear remCap vs
      else if remCap ≤ 0 then
        let (absRest, restV) := absorbArt119Losses currentYear 0 vs
        (absRest, v :: restV)
      else
        let vAmt : Rat := (v.remainingLossBani : Rat)
        let used : Rat := ratMin remCap vAmt
        let (absRest, restV) := absorbArt119Losses currentYear (remCap - used) vs
        -- Track surviving integer balance if partially used
        let leftoverRat := vAmt - used
        let restList :=
          if leftoverRat ≤ 0 then restV
          else { v with remainingLossBani := leftoverRat.num / (leftoverRat.den : Int) } :: restV
        (used + absRest, restList)

/-- Computed annual direct / foreign-broker capital-gains tax result (`Art. 96, 119, 123(1^2)`). -/
structure DirectCapGainsResult where
  annualNetGainBani : Int
  offsetCapExactBani : Rat
  lossOffsetAppliedBani : Rat
  taxableGainExactBani : Rat
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  updatedCarryforward : List LossVintage
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate annual direct / foreign-broker / investment-gold capital-gains tax via D212
    (`Art. 96, 119(1)-(4), 123(1^2)`). -/
def evalDirectCapGains (incomeYear : Nat) (annualNetGainBani : Int)
    (priorLosses : List LossVintage) : DirectCapGainsResult :=
  let r := directCapGainsRate incomeYear
  if annualNetGainBani ≤ 0 then
    let newVintage :=
      if annualNetGainBani < 0 then
        [{ lossYear := incomeYear, remainingLossBani := -annualNetGainBani }]
      else []
    let keptPrior := priorLosses.filter (LossVintage.isEligible incomeYear)
    { annualNetGainBani := annualNetGainBani
      offsetCapExactBani := 0
      lossOffsetAppliedBani := 0
      taxableGainExactBani := 0
      rateRat := r.toRat
      taxExactBani := 0
      taxArt66RoundedBani := 0
      updatedCarryforward := keptPrior ++ newVintage
      channel := .selfAssessmentD212 }
  else
    let cap : Rat := art119OffsetCapRate.exactBani annualNetGainBani
    let (applied, updated) := absorbArt119Losses incomeYear cap priorLosses
    let taxable : Rat := (annualNetGainBani : Rat) - applied
    let tax : Rat := taxable * r.toRat
    { annualNetGainBani := annualNetGainBani
      offsetCapExactBani := cap
      lossOffsetAppliedBani := applied
      taxableGainExactBani := taxable
      rateRat := r.toRat
      taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      updatedCarryforward := updated
      channel := .selfAssessmentD212 }

/-!
## 4. Pensions (`Arts. 99–101` & Title V `Art. 154(1) lit. h^2)`, `Art. 157^6`, `Art. 168(1),(5)`, `Art. 220^8(4)`)
-/

/-- Monthly non-taxable & non-CASS pension threshold per pension right (`Art. 100(1)` & `Art. 157^6`): `3,000.00 RON`. -/
def pensionThresholdBani : Int := 300000

/-- True iff monthly pension CASS is active on `monthDay` (`2025-08-01 .. 2027-12-31` inclusive,
    per `Legea 141/2025 Art. VII(3)` and `Art. 220^8(4)`). -/
def pensionCassActive (monthDay : Day) : Bool :=
  pensionCassWindow.contains monthDay

/-- Monthly pension CASS (`Art. 154(1) lit. h^2)`, `Art. 157^6`, `Art. 156`, `Art. 168(5)`):
    `10% * max(0, grossPensionBani - 3,000 lei)` during `2025-08-01 .. 2027-12-31`, else `0`. -/
def pensionMonthlyCassExact (monthDay : Day) (grossPensionBani : Int) : Rat :=
  if pensionCassActive monthDay && pensionThresholdBani < grossPensionBani then
    rate10Pct.exactBani (grossPensionBani - pensionThresholdBani)
  else 0

/-- Monthly taxable pension base (`Art. 100(1)`): `max(0, grossPensionBani - 3,000 lei - CASS)`. -/
def pensionMonthlyTaxableExact (monthDay : Day) (grossPensionBani : Int) : Rat :=
  let cass := pensionMonthlyCassExact monthDay grossPensionBani
  ratMaxZero ((grossPensionBani : Rat) - (pensionThresholdBani : Rat) - cass)

/-- Monthly pension PIT (`Art. 101(2)`): flat `10%` on `Art. 100(1)` monthly taxable base.
    (`Art. 101^1` progressive special-pension brackets were repealed `2025-03-13`.) -/
def pensionMonthlyPitExact (monthDay : Day) (grossPensionBani : Int) : Rat :=
  pensionMonthlyTaxableExact monthDay grossPensionBani * rate10Pct.toRat

/-- Monthly net pension after CASS and PIT (exact `Rat` in bani). -/
def pensionMonthlyNetExact (monthDay : Day) (grossPensionBani : Int) : Rat :=
  (grossPensionBani : Rat) -
    pensionMonthlyCassExact monthDay grossPensionBani -
    pensionMonthlyPitExact monthDay grossPensionBani

/-- Structured monthly pension tax & CASS breakdown for one pension right. -/
structure PensionMonthlyResult where
  grossPensionBani : Int
  cassActive : Bool
  cassExactBani : Rat
  cassArt66RoundedBani : Bani
  taxableBaseExactBani : Rat
  pitExactBani : Rat
  pitArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate monthly CASS and PIT for a single pension right (`Arts. 100(1), 101(1)-(2), 157^6, 168(1),(5)`). -/
def evalMonthlyPension (monthDay : Day) (grossPensionBani : Int) : PensionMonthlyResult :=
  let cass := pensionMonthlyCassExact monthDay grossPensionBani
  let taxable := pensionMonthlyTaxableExact monthDay grossPensionBani
  let pit := pensionMonthlyPitExact monthDay grossPensionBani
  { grossPensionBani := grossPensionBani
    cassActive := pensionCassActive monthDay
    cassExactBani := cass
    cassArt66RoundedBani := roundArt66HalfDownRat cass
    taxableBaseExactBani := taxable
    pitExactBani := pit
    pitArt66RoundedBani := roundArt66HalfDownRat pit
    netExactBani := (grossPensionBani : Rat) - cass - pit
    channel := if cass == 0 && pit == 0 then .exemptZero else .withholdingMonthly25 }

/-- Multi-right pension evaluator (`Art. 157^6` "pentru fiecare drept de pensie" & `Art. 100(1)`):
    each separate pension right receives its own `3,000 lei` threshold. -/
def evalMultiRightPensions (monthDay : Day) (rightsGrossBani : List Int) : Rat × Rat × Rat :=
  rightsGrossBani.foldl
    (fun (accCass, accPit, accNet) g =>
      (accCass + pensionMonthlyCassExact monthDay g,
       accPit + pensionMonthlyPitExact monthDay g,
       accNet + pensionMonthlyNetExact monthDay g))
    (0, 0, 0)

/-- Pillar II / Pillar III / Occupational pension payout (`Art. 100(2)-(5)`):
    taxable income is restricted to the excess over net participant contributions, with one `3,000 lei`
    allowance per lump sum (`(2),(4)`) or per monthly installment (`(3),(5)`), and CASS deducted up to taxable income. -/
def evalPrivatePensionPayout (monthDay : Day) (payoutBani netContributionsBani : Int) : PensionMonthlyResult :=
  let gainBani := intMaxZero (payoutBani - netContributionsBani)
  evalMonthlyPension monthDay gainBani

/-- Survivor pension individualization (`Art. 101(5)`): splits equally across `survivorCount` survivors,
    each receiving an individual `3,000 lei` threshold. -/
def evalSurvivorPensionPerHeir (monthDay : Day) (totalSurvivorPensionBani : Int) (survivorCount : Nat) :
    PensionMonthlyResult :=
  if survivorCount == 0 then evalMonthlyPension monthDay 0
  else evalMonthlyPension monthDay (totalSurvivorPensionBani / (survivorCount : Int))

/-!
## 5. Agriculture, Forestry & Pisciculture (`Arts. 103–107`)
-/

/-- All 16 statutory plant categories from the `Art. 105(2)` non-taxable table. -/
inductive PlantCategory where
  | cereals               -- 1. Cereale: <= 2 ha
  | oilseeds              -- 2. Plante oleaginoase: <= 2 ha
  | potatoes              -- 3. Cartof: <= 2 ha
  | sugarBeet             -- 4. Sfecla de zahar: <= 2 ha
  | tobacco               -- 5. Tutun: <= 1 ha
  | hopsBearing           -- 6. Hamei pe rod: <= 2 ha
  | fieldVegetables       -- 7. Legume in camp: <= 0.5 ha
  | protectedVegetables   -- 8. Legume in spatii protejate: <= 0.2 ha
  | grainLegumes          -- 9. Leguminoase pentru boabe: <= 1.5 ha
  | orchardsBearing       -- 10. Pomi pe rod: <= 1.5 ha
  | vineyardsBearing      -- 11. Vie pe rod: <= 1 ha
  | fruitShrubs           -- 12. Arbusti fructiferi: <= 1 ha
  | flowersOrnamentals    -- 13. Flori si plante ornamentale: <= 0.3 ha
  | medicinalAromatic     -- 14. Plante medicinale si aromatice: <= 2 ha
  | strawberries          -- 15. Capsun: <= 1.0 ha
  | fodderCrops           -- 16. Plante furajere: <= 2.0 ha inclusiv
deriving DecidableEq, Repr

/-- Exact `Art. 105(2)` non-taxable surface thresholds expressed in ares (`1 ha = 100 ares`, exact `Nat`). -/
def plantExemptLimitAres : PlantCategory → Nat
  | .cereals             => 200  -- 2.0 ha
  | .oilseeds            => 200  -- 2.0 ha
  | .potatoes            => 200  -- 2.0 ha
  | .sugarBeet           => 200  -- 2.0 ha
  | .tobacco             => 100  -- 1.0 ha
  | .hopsBearing         => 200  -- 2.0 ha
  | .fieldVegetables     => 50   -- 0.5 ha
  | .protectedVegetables => 20   -- 0.2 ha
  | .grainLegumes        => 150  -- 1.5 ha
  | .orchardsBearing     => 150  -- 1.5 ha
  | .vineyardsBearing    => 100  -- 1.0 ha
  | .fruitShrubs         => 100  -- 1.0 ha
  | .flowersOrnamentals  => 30   -- 0.3 ha
  | .medicinalAromatic   => 200  -- 2.0 ha
  | .strawberries        => 100  -- 1.0 ha
  | .fodderCrops         => 200  -- 2.0 ha

/-- All 7 statutory livestock / beekeeping categories from the `Art. 105(2)` non-taxable table. -/
inductive AnimalCategory where
  | cows        -- 1. Vaci: <= 2
  | buffaloes   -- 2. Bivolite: <= 2
  | sheep       -- 3. Oi: <= 50
  | goats       -- 4. Capre: <= 25 (strictly distinct from sheep!)
  | pigs        -- 5. Porci pentru ingrasat: <= 6
  | bees        -- 6. Albine: <= 75 familii
  | poultry     -- 7. Pasari de curte: <= 100
deriving DecidableEq, Repr

/-- Exact `Art. 105(2)` non-taxable livestock / hive counts. -/
def animalExemptLimitCount : AnimalCategory → Nat
  | .cows      => 2
  | .buffaloes => 2
  | .sheep     => 50
  | .goats     => 25
  | .pigs      => 6
  | .bees      => 75
  | .poultry   => 100

/-- Statutory annual exemption cap for timber from own forests (`Art. 105(1) lit. a)`): `20 mc/yr` inclusive. -/
def ownForestTimberExemptLimitMc : Nat := 20

/-- Check whether timber exploitation from a forest is exempt under `Art. 105(1) lit. a)`. -/
def isOwnForestTimberExempt (ownedByTaxpayer : Bool) (volumeMc : Nat) : Bool :=
  ownedByTaxpayer && decide (volumeMc ≤ ownForestTimberExemptLimitMc)

/-- Statutory disaster / epizootic damage threshold (`Art. 106(5)`): strictly `> 30%` ("peste 30%"). -/
def agriCalamityThresholdPct : Nat := 30

/-- Proportional income-norm multiplier under `Art. 106(5),(9)`:
    if attested disaster/epizootic damage exceeds `30%` (`damagePct > 30`), norm is reduced proportionally
    by `damagePct%` (i.e. multiplied by `(100 - min(100, damagePct)) / 100`); otherwise `1`. -/
def agriCalamityMultiplier (attestedDamagePct : Nat) : Rat :=
  if agriCalamityThresholdPct < attestedDamagePct then
    ((100 - min 100 attestedDamagePct : Nat) : Rat) / 100
  else 1

/-- Plant holding entry for `Art. 106` norm taxation (area in ares; county norm in bani per hectare = 100 ares). -/
structure AgriPlantEntry where
  category : PlantCategory
  heldAres : Nat
  normPerHaBani : Nat
  attestedDamagePct : Nat := 0
  forOwnNormOrExemptLivestockFodder : Bool := false -- Art. 105(4): fodder for own livestock exempt
deriving DecidableEq, Repr

/-- Livestock/beekeeping entry for `Art. 106` norm taxation (head/hive count; county norm in bani per unit). -/
structure AgriAnimalEntry where
  category : AnimalCategory
  heldCount : Nat
  normPerUnitBani : Nat
  attestedDamagePct : Nat := 0
deriving DecidableEq, Repr

/-- Taxable annual norm income for one plant category (`Art. 105(2),(4)` & `Art. 106(2),(5),(9)`). -/
def evalPlantEntryNormIncome (e : AgriPlantEntry) : Rat :=
  if e.forOwnNormOrExemptLivestockFodder then 0
  else
    let limit := plantExemptLimitAres e.category
    if e.heldAres ≤ limit then 0
    else
      let taxableAres : Nat := e.heldAres - limit
      (((taxableAres : Rat) / 100) * (e.normPerHaBani : Rat)) * agriCalamityMultiplier e.attestedDamagePct

/-- Taxable annual norm income for one livestock/beekeeping category (`Art. 105(2)` & `Art. 106(2),(5),(9)`). -/
def evalAnimalEntryNormIncome (e : AgriAnimalEntry) : Rat :=
  let limit := animalExemptLimitCount e.category
  if e.heldCount ≤ limit then 0
  else
    let taxableUnits : Nat := e.heldCount - limit
    ((taxableUnits : Rat) * (e.normPerUnitBani : Rat)) * agriCalamityMultiplier e.attestedDamagePct

/-- Combined agriculture norm-income tax evaluation (`Art. 106(4)` & `Art. 107(1)` at `10%`). -/
structure AgriNormTaxResult where
  totalNormIncomeExactBani : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  d212Required : Bool -- Art. 107(4): no D212 required if all income falls within Art. 105 limits
  channel : CollectionChannel
deriving DecidableEq, Repr

def evalAgriNormTax (plants : List AgriPlantEntry) (animals : List AgriAnimalEntry) : AgriNormTaxResult :=
  let pSum := plants.foldl (fun acc e => acc + evalPlantEntryNormIncome e) (0 : Rat)
  let aSum := animals.foldl (fun acc e => acc + evalAnimalEntryNormIncome e) (0 : Rat)
  let total := pSum + aSum
  let tax := total * rate10Pct.toRat
  let req := !(total == 0)
  { totalNormIncomeExactBani := total
    taxExactBani := tax
    taxArt66RoundedBani := roundArt66HalfDownRat tax
    d212Required := req
    channel := if req then .selfAssessmentD212 else .exemptZero }

/-- Real-system (`sistem real`) tax for forestry, pisciculture, or non-natural-state agricultural products (`Art. 104(1)-(3)`): `10%`. -/
def evalForestryPiscicultureRealTax (netIncomeBani : Int) : Rat :=
  if netIncomeBani ≤ 0 then 0 else rate10Pct.exactBani netIncomeBani

/-!
## 6. Prizes & Gambling (`Arts. 108–110`, `Legea 141/2025 Art. II pct. 8`)
-/

/-- Non-taxable threshold per individual prize (`Art. 110(4) lit. a)`): `600.00 RON` inclusive. -/
def prizeExemptThresholdBani : Int := 60000

/-- Evaluate final withholding tax on a single prize (`Art. 108(2)`, `Art. 109`, `Art. 110(1),(4) lit. a)`):
    `0` for promotional materials/discounts or `gross ≤ 600 lei`, else `10% * (gross - 600 lei)`. -/
def evalPrizeTax (isPromoOrDiscount : Bool) (grossPrizeBani : Int) : Rat :=
  if isPromoOrDiscount || grossPrizeBani ≤ prizeExemptThresholdBani then 0
  else rate10Pct.exactBani (grossPrizeBani - prizeExemptThresholdBani)

/-- Gambling income categories (`Art. 110(2), (2^1), (2^2), (4) lit. b)`). -/
inductive GamblingKind where
  | general                 -- Sports betting, lottery, bingo, other general gambling (Art. 110(2))
  | onlineWithdrawal        -- Remote/online gambling taxed per platform->bank transfer (Art. 110(2^1))
  | casinoPokerSlotScratch  -- Casinos, poker clubs, slot-machines, scratchcards ("lozuri") (Art. 110(2^2),(4)(b))
deriving DecidableEq, Repr

/-- Gambling bracket 1 upper bound (inclusive): `10,000.00 RON` (`1,000,000` bani). -/
def gamblingBracket1Bani : Int := 1000000

/-- Gambling bracket 2 upper bound (inclusive) & casino/slot exemption ceiling: `66,750.00 RON` (`6,675,000` bani). -/
def gamblingBracket2Bani : Int := 6675000

/-- Pre-`2025-08-01` fixed bracket base at `10,000 lei`: `300.00 RON`. -/
def gamblingPreAug2025Base1Bani : Int := 30000

/-- Pre-`2025-08-01` fixed bracket base at `66,750 lei` (and casino/slot deduction): `11,650.00 RON`. -/
def gamblingPreAug2025Base2Bani : Int := 1165000

/-- From-`2025-08-01` (`Legea 141/2025 Art. II pct. 8`) fixed bracket base at `10,000 lei`: `400.00 RON`. -/
def gamblingFromAug2025Base1Bani : Int := 40000

/-- From-`2025-08-01` (`Legea 141/2025 Art. II pct. 8`) fixed bracket base at `66,750 lei` (and Art. 110(2^2) deduction): `11,750.00 RON`. -/
def gamblingFromAug2025Base2Bani : Int := 1175000

/-- General gambling progressive withholding schedule BEFORE `2025-08-01` (`3%` / `300 + 20%` / `11,650 + 40%`). -/
def gamblingGeneralTaxPreAug2025 (grossBani : Int) : Rat :=
  if grossBani ≤ 0 then 0
  else if grossBani ≤ gamblingBracket1Bani then
    rate3Pct.exactBani grossBani
  else if grossBani ≤ gamblingBracket2Bani then
    (gamblingPreAug2025Base1Bani : Rat) + rate20Pct.exactBani (grossBani - gamblingBracket1Bani)
  else
    (gamblingPreAug2025Base2Bani : Rat) + rate40Pct.exactBani (grossBani - gamblingBracket2Bani)

/-- General gambling progressive withholding schedule FROM `2025-08-01` (`Legea 141/2025 Art. II pct. 8`:
    `4%` `≤ 10,000` / `400 + 20%` `(10,000, 66,750]` / `11,750 + 40%` `> 66,750`). -/
def gamblingGeneralTaxFromAug2025 (grossBani : Int) : Rat :=
  if grossBani ≤ 0 then 0
  else if grossBani ≤ gamblingBracket1Bani then
    rate4Pct.exactBani grossBani
  else if grossBani ≤ gamblingBracket2Bani then
    (gamblingFromAug2025Base1Bani : Rat) + rate20Pct.exactBani (grossBani - gamblingBracket1Bani)
  else
    (gamblingFromAug2025Base2Bani : Rat) + rate40Pct.exactBani (grossBani - gamblingBracket2Bani)

/-- Evaluate final gambling withholding tax per payout (`Art. 110(2), (2^1), (2^2), (4) lit. b)`). -/
def evalGamblingTax (payDay : Day) (kind : GamblingKind) (grossBani : Int) : Rat :=
  let postReform := decide (dayLegea141Start ≤ payDay)
  match kind with
  | .general | .onlineWithdrawal =>
      if postReform then gamblingGeneralTaxFromAug2025 grossBani
      else gamblingGeneralTaxPreAug2025 grossBani
  | .casinoPokerSlotScratch =>
      if grossBani ≤ gamblingBracket2Bani then 0
      else if postReform then
        gamblingGeneralTaxFromAug2025 grossBani - (gamblingFromAug2025Base2Bani : Rat)
      else
        gamblingGeneralTaxPreAug2025 grossBani - (gamblingPreAug2025Base2Bani : Rat)

/-- Net gambling payout kept by the player (`gross - tax`). -/
def evalGamblingNet (payDay : Day) (kind : GamblingKind) (grossBani : Int) : Rat :=
  (grossBani : Rat) - evalGamblingTax payDay kind grossBani

/-!
## 7. Real-Estate Transfer from Personal Patrimony (`Arts. 111–113`)
-/

/-- Property right transferred under `Art. 111(4^1)`. -/
inductive RealEstateRightKind where
  | fullOwnership   -- lit. a): 100% of notary market-study minimum
  | dismemberment   -- lit. b): 20% of notary market-study minimum (usufruct, habitation, superficies)
  | bareOwnership   -- lit. c): 80% of notary market-study minimum (nuda proprietate)
deriving DecidableEq, Repr

/-- Statutory exemptions under `Art. 111(2)` and `Art. 111(2^1)–(2^2)`. -/
inductive Art111Exemption where
  | none
  | restitutionSpecialLaw          -- Art. 111(2) lit. a)
  | familyDonationUpTo3rdDegree    -- Art. 111(2) lit. b): spouses & relatives/in-laws <= 3rd degree
  | retroactiveAnnulment           -- Art. 111(2) lit. c)
  | possessionNotationLegea7       -- Art. 111(2) lit. d)
  | firstDareInPlata               -- Art. 111(2) lit. e) & (2^1)-(2^2): first-ever Legea 77/2016 operation
  | subsequentDareInPlata          -- NOT exempt: Art. 111(2^2) limits exemption to ONE operation ever!
deriving DecidableEq, Repr

/-- True iff the `Art. 111(2)` exemption actually waives tax. -/
def Art111Exemption.isExempt : Art111Exemption → Bool
  | .none => false
  | .subsequentDareInPlata => false
  | _ => true

/-- Transfer mode under `Art. 111(1)` vs `Art. 111(3)`. -/
inductive RealEstateTransferMode where
  | interVivos (acqDate transferDate : CalDate)       -- Art. 111(1): 3% if <= 3 yrs incl., 1% if > 3 yrs
  | inheritance (deathDate finalizationDate : CalDate) -- Art. 111(3): 0% if <= 2 yrs incl., 1% if > 2 yrs
deriving DecidableEq, Repr

/-- Statutory rate selector under `Art. 111(1)` and `Art. 111(3)`. -/
def art111Rate : RealEstateTransferMode → Rate
  | .interVivos acq tr =>
      if withinYearsInclusive acq tr 3 then rate3Pct else rate1Pct
  | .inheritance death fin =>
      if withinYearsInclusive death fin 2 then rate0Pct else rate1Pct

/-- Statutory notary market-study minimum floor under `Art. 111(4^1) lit. a)-c)`. -/
def art111GridFloor (rightKind : RealEstateRightKind) (gridMinBani : Int) : Rat :=
  let g := intMaxZero gridMinBani
  match rightKind with
  | .fullOwnership => (g : Rat)
  | .dismemberment => rate20Pct.exactBani g
  | .bareOwnership => rate80Pct.exactBani g

/-- Input facts for a personal-patrimony real-estate transfer (`Art. 111`). -/
structure RealEstateTransferFacts where
  mode : RealEstateTransferMode
  rightKind : RealEstateRightKind := .fullOwnership
  declaredValueBani : Int
  notaryGridMinBani : Option Int
  exemption : Art111Exemption := .none
  isSuspensiveDismemberment : Bool := false -- Art. 111(6^1)-(6^5), (7^1): 100% state budget
deriving DecidableEq, Repr

/-- Structured real-estate transfer tax result including `Art. 111(7)/(7^1)` budget split. -/
structure RealEstateTaxResult where
  taxableBaseExactBani : Rat
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  stateBudgetShareExactBani : Rat -- Art. 111(7) lit. a) 50%, or 100% under Art. 111(7^1)
  uatBudgetShareExactBani : Rat   -- Art. 111(7) lit. b) 50%, or 0% under Art. 111(7^1)
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Zero-tax real-estate result helper. -/
def zeroRealEstateResult : RealEstateTaxResult :=
  { taxableBaseExactBani := 0
    rateRat := 0
    taxExactBani := 0
    taxArt66RoundedBani := 0
    stateBudgetShareExactBani := 0
    uatBudgetShareExactBani := 0
    channel := .exemptZero }

/-- Evaluate `Art. 111` real-estate transfer tax returning a `Verdict`:
    - Exempt transfers (`Art. 111(2)` or `≤ 2 yr` inheritance under `Art. 111(3)`) short-circuit to
      `.value zeroRealEstateResult` even when `notaryGridMinBani = none`.
    - Taxable transfers without `notaryGridMinBani` block on `.missing [fkNotaryMarketGrid]`. -/
def evalRealEstateTransfer (f : RealEstateTransferFacts) : Verdict RealEstateTaxResult :=
  if f.exemption.isExempt then .value zeroRealEstateResult
  else
    let r := art111Rate f.mode
    if r.num == 0 then .value zeroRealEstateResult
    else
      match f.notaryGridMinBani with
      | none => .blocked (.missing [fkNotaryMarketGrid])
      | some gridMin =>
          let declared := (intMaxZero f.declaredValueBani : Rat)
          let floor := art111GridFloor f.rightKind gridMin
          let base := ratMax declared floor
          let tax := base * r.toRat
          let stateShare := if f.isSuspensiveDismemberment then tax else tax / 2
          let uatShare := if f.isSuspensiveDismemberment then 0 else tax / 2
          let ch := if f.isSuspensiveDismemberment then .quarterly25thSuspensive else .withholdingMonthly25
          .value {
            taxableBaseExactBani := base
            rateRat := r.toRat
            taxExactBani := tax
            taxArt66RoundedBani := roundArt66HalfDownRat tax
            stateBudgetShareExactBani := stateShare
            uatBudgetShareExactBani := uatShare
            channel := ch
          }

/-!
## 8. Other Sources, Crypto & Unidentified-Source Income (`Arts. 114–117`)
-/

/-- Categories of `Art. 114(2)` other-source income subject to `Art. 115` withholding. -/
inductive OtherSourceWithholdingKind where
  | generalLitAG_JK_M2            -- Art. 115(1) lit. a): Art. 114(2) lit. a)-g), j)-k), m^2) -> 10% final
  | shareholderPersonalUseLitHI   -- Art. 115(1) lit. b): Art. 114(2) lit. h), i) -> 10% (2025) / 16% (2026+)
  | occasionalRegisteredLitG      -- Art. 115(1^1): affidavit of fiscal registration -> 0% withholding
  | anrpClaimLitK1                -- Art. 115(1^2),(2^1): 10% withheld by CEC Bank as advance payment for D212
  | ownForestTimber (volumeMc : Nat) -- Art. 114(2) lit. e), f): <= 20 mc/yr exempt, > 20 mc/yr 10%
deriving DecidableEq, Repr

/-- Computed `Art. 115` withholding result. -/
structure OtherSourceWithholdingResult where
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  isFinalTax : Bool
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate `Art. 115` withholding tax on other sources (`OUG 89/2025 Art. I pct. 8` eff. `2026-01-01`). -/
def evalOtherSourceWithholding (grantDay : Day) (kind : OtherSourceWithholdingKind)
    (grossBani : Int) : OtherSourceWithholdingResult :=
  if grossBani ≤ 0 then
    { rateRat := 0, taxExactBani := 0, taxArt66RoundedBani := 0, isFinalTax := true, channel := .exemptZero }
  else
    match kind with
    | .occasionalRegisteredLitG =>
        { rateRat := 0, taxExactBani := 0, taxArt66RoundedBani := 0, isFinalTax := false, channel := .exemptZero }
    | .ownForestTimber vol =>
        if vol ≤ ownForestTimberExemptLimitMc then
          { rateRat := 0, taxExactBani := 0, taxArt66RoundedBani := 0, isFinalTax := true, channel := .exemptZero }
        else
          let tax := rate10Pct.exactBani grossBani
          { rateRat := rate10Pct.toRat, taxExactBani := tax, taxArt66RoundedBani := roundArt66HalfDownRat tax
            isFinalTax := true, channel := .withholdingMonthly25 }
    | .generalLitAG_JK_M2 =>
        let tax := rate10Pct.exactBani grossBani
        { rateRat := rate10Pct.toRat, taxExactBani := tax, taxArt66RoundedBani := roundArt66HalfDownRat tax
          isFinalTax := true, channel := .withholdingMonthly25 }
    | .anrpClaimLitK1 =>
        let tax := rate10Pct.exactBani grossBani
        { rateRat := rate10Pct.toRat, taxExactBani := tax, taxArt66RoundedBani := roundArt66HalfDownRat tax
          isFinalTax := false, channel := .withholdingAdvanceD212 }
    | .shareholderPersonalUseLitHI =>
        let r := if grantDay < day2026ReformStart then rate10Pct else rate16Pct
        let tax := r.exactBani grossBani
        { rateRat := r.toRat, taxExactBani := tax, taxArt66RoundedBani := roundArt66HalfDownRat tax
          isFinalTax := true, channel := .withholdingMonthly25 }

/-- Evaluate `Art. 116(2) lit. a)-b)` self-assessed other-source D212 tax (`10%` on gross or on net per operation). -/
def evalOtherSourceD212Tax (isNetOperationLitK1OrL : Bool) (grossBani documentedExpensesBani : Int) : Rat :=
  let base :=
    if isNetOperationLitK1OrL then intMaxZero (grossBani - documentedExpensesBani)
    else intMaxZero grossBani
  if base ≤ 0 then 0 else rate10Pct.exactBani base

/-!
### 8.2 Crypto / Virtual Currency (`Art. 114(2) lit. m)` & `Art. 116(2^1)`)
-/

/-- Single virtual-currency transfer transaction (`Art. 116(2^1)`). -/
structure CryptoTx where
  salePriceBani : Int
  acquisitionPriceBani : Int
  directFeesBani : Int := 0
deriving DecidableEq, Repr

/-- Per-transaction positive gain ("diferență pozitivă între prețul de vânzare și prețul de achiziție,
    inclusiv costurile directe aferente tranzacției"): `max(0, sale - acquisition - directFees)`. -/
def cryptoTxGainBani (tx : CryptoTx) : Int :=
  intMaxZero (tx.salePriceBani - tx.acquisitionPriceBani - tx.directFeesBani)

/-- Statutory crypto tax rate (`Art. 116(2) lit. c)` in 2025 vs `Art. 116(2^1)` from `2026-01-01`,
    per `Legea 239/2025 Art. XII pct. 13-14` & `Art. XIII(2)(d)`). -/
def cryptoTaxRate (incomeYear : Nat) : Rate :=
  if incomeYear < 2026 then rate10Pct else rate16Pct

/-- Per-transaction strict de minimis ceiling (`Art. 116(2^1)`): `< 200.00 RON` (`< 20,000` bani). -/
def cryptoDeMinimisTxLimitBani : Int := 20000

/-- Annual total gains inclusive de minimis cap (`Art. 116(2^1)`): `≤ 600.00 RON` (`≤ 60,000` bani). -/
def cryptoDeMinimisAnnualCapBani : Int := 60000

/-- Sum of positive per-transaction crypto gains across the fiscal year. -/
def cryptoTotalPositiveGainsBani : List CryptoTx → Int
  | [] => 0
  | tx :: txs => cryptoTxGainBani tx + cryptoTotalPositiveGainsBani txs

/-- Sum of taxable crypto gains when annual total gains are within `≤ 600 lei` (only transactions with
    gain `≥ 200 lei` remain taxable; transactions strictly `< 200 lei` are exempt). -/
def cryptoTaxableGainsUnderAnnualCapBani : List CryptoTx → Int
  | [] => 0
  | tx :: txs =>
      let g := cryptoTxGainBani tx
      (if g < cryptoDeMinimisTxLimitBani then 0 else g) + cryptoTaxableGainsUnderAnnualCapBani txs

/-- Annual taxable crypto base (`Art. 116(2^1)`):
    - If `totalPositiveGains ≤ 600.00 RON`: every tx with gain `< 200.00 RON` is exempt; txs `≥ 200.00 RON` are taxed.
    - If `totalPositiveGains > 600.00 RON`: the annual cap condition fails, so ALL positive gains are taxed! -/
def cryptoAnnualTaxableBaseBani (txs : List CryptoTx) : Int :=
  let total := cryptoTotalPositiveGainsBani txs
  if total ≤ cryptoDeMinimisAnnualCapBani then
    cryptoTaxableGainsUnderAnnualCapBani txs
  else
    total

/-- Structured annual virtual-currency tax output (`Art. 116(2^1)`). -/
structure CryptoAnnualResult where
  totalPositiveGainsBani : Int
  taxableBaseBani : Int
  deMinimisAnnualCapMet : Bool
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Evaluate annual crypto tax via D212 (`Art. 116(2^1)`). -/
def evalCryptoAnnualTax (incomeYear : Nat) (txs : List CryptoTx) : CryptoAnnualResult :=
  let total := cryptoTotalPositiveGainsBani txs
  let base := cryptoAnnualTaxableBaseBani txs
  let r := cryptoTaxRate incomeYear
  let tax := if base ≤ 0 then 0 else r.exactBani base
  { totalPositiveGainsBani := total
    taxableBaseBani := base
    deMinimisAnnualCapMet := decide (total ≤ cryptoDeMinimisAnnualCapBani)
    rateRat := r.toRat
    taxExactBani := tax
    taxArt66RoundedBani := roundArt66HalfDownRat tax
    channel := if base ≤ 0 then .exemptZero else .selfAssessmentD212 }

/-!
### 8.3 Unidentified-Source Income (`Art. 117`)
-/

/-- Statutory `Art. 117` tax rate on adjusted taxable base whose source was not identified: `70%`. -/
def unidentifiedSourceRate : Rate := rate70Pct

/-- Evaluate `Art. 117` 70% tax on the adjusted taxable base established by ANAF assessment decision. -/
def evalUnidentifiedSourceTax (adjustedBaseBani : Int) : Rat :=
  if adjustedBaseBani ≤ 0 then 0
  else unidentifiedSourceRate.exactBani adjustedBaseBani

/-- Structured `Art. 117` assessment output. -/
structure UnidentifiedSourceResult where
  adjustedBaseBani : Int
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  retainedAfterTaxExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

def evalUnidentifiedSourceAssessment (adjustedBaseBani : Int) : UnidentifiedSourceResult :=
  let base := intMaxZero adjustedBaseBani
  let tax := evalUnidentifiedSourceTax base
  { adjustedBaseBani := base
    rateRat := unidentifiedSourceRate.toRat
    taxExactBani := tax
    taxArt66RoundedBani := roundArt66HalfDownRat tax
    retainedAfterTaxExactBani := (base : Rat) - tax
    channel := if base ≤ 0 then .exemptZero else .taxAuditDecision }

/-!
## 9. Universal & Boundary Kernel Theorems
-/

/-! ### 9.1 Investments: Broker 365-Day Boundary, 2025->2026 Hike, Non-Deductible Losses, Dividends, Art. 119 70% Cap -/

/-- Universal 365-day holding boundary (`Art. 97(8^1)`): for ANY positive gain `g > 0`, holding `365`
    days inclusive gets the reduced long-term rate (`1%` in 2025, `3%` in 2026), strictly less than
    holding `364` days (`3%` in 2025, `6%` in 2026). -/
theorem broker_365day_boundary_universal (txDay : Day) (g : Int) (hg : 0 < g) :
    evalBrokerGainTax txDay 365 g < evalBrokerGainTax txDay 364 g ∧
    (txDay < day2026ReformStart →
      evalBrokerGainTax txDay 365 g = (g : Rat) * (1 / 100) ∧
      evalBrokerGainTax txDay 364 g = (g : Rat) * (3 / 100)) ∧
    (day2026ReformStart ≤ txDay →
      evalBrokerGainTax txDay 365 g = (g : Rat) * (3 / 100) ∧
      evalBrokerGainTax txDay 364 g = (g : Rat) * (6 / 100)) := by
  have hgnle : ¬(g ≤ 0) := by omega
  have hgpos : (0 : Rat) < (g : Rat) := int_cast_lt_rat hg
  have h365 : brokerLongTermDays ≤ 365 := Nat.le_refl _
  have h364 : ¬(brokerLongTermDays ≤ 364) := by unfold brokerLongTermDays; omega
  by_cases hpre : txDay < day2026ReformStart
  · have hlt : (1 : Rat) / 100 < (3 : Rat) / 100 := by decide +kernel
    have hmul : (g : Rat) * (1 / 100) < (g : Rat) * (3 / 100) := by
      rw [Rat.mul_comm (g : Rat), Rat.mul_comm (g : Rat)]
      exact Rat.mul_lt_mul_of_pos_right hlt hgpos
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalBrokerGainTax, hgnle, ↓reduceIte, brokerHoldingRate, hpre, h365, h364,
        Rate.exactBani, rate1Pct_toRat, rate3Pct_toRat]
      exact hmul
    · intro _
      simp only [evalBrokerGainTax, hgnle, ↓reduceIte, brokerHoldingRate, hpre, h365, h364,
        Rate.exactBani, rate1Pct_toRat, rate3Pct_toRat, and_self]
    · intro hge
      exact absurd (Int.lt_of_lt_of_le hpre hge) (Int.lt_irrefl _)
  · have hlt : (3 : Rat) / 100 < (6 : Rat) / 100 := by decide +kernel
    have hmul : (g : Rat) * (3 / 100) < (g : Rat) * (6 / 100) := by
      rw [Rat.mul_comm (g : Rat), Rat.mul_comm (g : Rat)]
      exact Rat.mul_lt_mul_of_pos_right hlt hgpos
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalBrokerGainTax, hgnle, ↓reduceIte, brokerHoldingRate, hpre, h365, h364,
        Rate.exactBani, rate3Pct_toRat, rate6Pct_toRat]
      exact hmul
    · intro hlt'
      exact absurd hlt' hpre
    · intro _
      simp only [evalBrokerGainTax, hgnle, ↓reduceIte, brokerHoldingRate, hpre, h365, h364,
        Rate.exactBani, rate3Pct_toRat, rate6Pct_toRat, and_self]

/-- Universal 2025 -> 2026 broker rate multiplier (`Legea 239/2025 Art. XII pct. 12`):
    long-term (`≥ 365` days) triples (`1% -> 3%`) and short-term (`< 365` days) doubles (`3% -> 6%`). -/
theorem broker_2026_rate_hike_universal (d25 d26 : Day) (hd25 : d25 < day2026ReformStart)
    (hd26 : day2026ReformStart ≤ d26) (heldDays : Nat) (g : Int) :
    (brokerLongTermDays ≤ heldDays →
      evalBrokerGainTax d26 heldDays g = 3 * evalBrokerGainTax d25 heldDays g) ∧
    (heldDays < brokerLongTermDays →
      evalBrokerGainTax d26 heldDays g = 2 * evalBrokerGainTax d25 heldDays g) := by
  have hd26n : ¬(d26 < day2026ReformStart) := Int.not_lt.mpr hd26
  by_cases hg : g ≤ 0
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp [evalBrokerGainTax, hg]
    · simp [evalBrokerGainTax, hg]
  · refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · simp only [evalBrokerGainTax, hg, ↓reduceIte, brokerHoldingRate, hd25, hd26n, hge,
        Rate.exactBani, rate1Pct_toRat, rate3Pct_toRat]
      have h3 : (3 : Rat) / 100 = 3 * ((1 : Rat) / 100) := by decide +kernel
      rw [h3, ← Rat.mul_assoc, Rat.mul_comm (g : Rat) 3, Rat.mul_assoc]
    · have hnotge : ¬(brokerLongTermDays ≤ heldDays) := Nat.not_le.mpr hlt
      simp only [evalBrokerGainTax, hg, ↓reduceIte, brokerHoldingRate, hd25, hd26n, hnotge,
        Rate.exactBani, rate3Pct_toRat, rate6Pct_toRat]
      have h2 : (6 : Rat) / 100 = 2 * ((3 : Rat) / 100) := by decide +kernel
      rw [h2, ← Rat.mul_assoc, Rat.mul_comm (g : Rat) 2, Rat.mul_assoc]

/-- Universal non-deductibility of resident-broker losses (`Art. 97(8^5)`): any loss (`g ≤ 0`) produces
    `0` tax (never a negative credit), so offsetting `+10,000 lei` gain with `-10,000 lei` loss still
    pays full broker tax (`300 lei` / `600 lei`), unlike D212 direct netting (`0 lei`). -/
theorem broker_losses_non_deductible_universal (txDay : Day) (heldDays : Nat) (g : Int) (hg : g ≤ 0) :
    evalBrokerGainTax txDay heldDays g = 0 := by
  simp [evalBrokerGainTax, hg]

theorem broker_vs_direct_loss_offset_witness :
    let d26 := ymd 2026 3 15
    evalBrokerGainTax d26 400 1000000 + evalBrokerGainTax d26 400 (-1000000) = 30000 ∧
    evalBrokerGainTax d26 100 1000000 + evalBrokerGainTax d26 100 (-1000000) = 60000 ∧
    (evalDirectCapGains 2026 (1000000 - 1000000) []).taxExactBani = 0 := by
  decide +kernel

/-- Concrete FIFO + Weighted Average Cost witness (`Art. 97(8^1)-(8^2)`):
    - Lot 1: 100 shares bought `2024-06-01` for `10,000 lei` (`100 lei/sh`, held `≥ 365` days on `2026-03-01`)
    - Lot 2: 100 shares bought `2025-11-01` for `14,000 lei` (`140 lei/sh`, held `< 365` days on `2026-03-01`)
    - Symbol WAC = `(10,000 + 14,000) / 200 = 120 lei/sh`.
    - Selling 150 shares on `2026-03-01` at `150 lei/sh` (`22,500 lei`, `0` fee) yields `+30 lei/sh`:
      100 shares from Lot 1 (`+3,000 lei` @ `3%` = `90 lei`) + 50 shares from Lot 2 (`+1,500 lei` @ `6%` = `90 lei`) = `180 lei` total! -/
theorem broker_fifo_wac_witness :
    let lot1 : SecurityLot := { acquiredDay := ymd 2024 6 1, quantity := 100, totalCostBani := 1000000 }
    let lot2 : SecurityLot := { acquiredDay := ymd 2025 11 1, quantity := 100, totalCostBani := 1400000 }
    let res := simulateBrokerSaleFifoWac (ymd 2026 3 1) 150 2250000 0 [lot1, lot2]
    res.realizedGainOrLossBani = 450000 ∧
    res.taxWithheldExactBani = 18000 ∧
    res.taxArt66RoundedBani = 18000 ∧
    res.remainingLots.length = 1 ∧
    totalLotQty res.remainingLots = 50 := by
  decide +kernel

/-- Dividend 2024/2025/2026 transitions (`Art. 97(7)`, `OUG 156/2024`, `Legea 141/2025`) & `Art. 97^1`
    foreign-market RO corporate bond channel switch on `2025-08-01`. -/
theorem investments_dividend_and_bond_transitions :
    let g := 1000000 -- 10,000 lei
    -- 2024 protected interim dividend -> 8%
    (evalDividendTax { distDay := ymd 2025 2 1, grossDividendBani := g, is2024InterimProtected := true }).taxExactBani = 80000 ∧
    -- 2025-12-31 distribution -> 10%
    (evalDividendTax { distDay := ymd 2025 12 31, grossDividendBani := g }).taxExactBani = 100000 ∧
    -- 2025 protected interim dividend regularized/paid in 2026 -> 10%
    (evalDividendTax { distDay := ymd 2026 2 1, grossDividendBani := g, is2025InterimProtected := true }).taxExactBani = 100000 ∧
    -- 2026-01-01 distribution -> 16%
    (evalDividendTax { distDay := ymd 2026 1 1, grossDividendBani := g }).taxExactBani = 160000 ∧
    -- Unpaid at year-end -> Jan 25 deadline
    (evalDividendTax { distDay := ymd 2026 6 1, grossDividendBani := g, paidByYearEnd := false }).channel = .withholdingJan25NextYear ∧
    -- Art. 97^1 foreign-market RO corporate bond: withholding on 2025-07-31, D212 on 2025-08-01 (both 10%)
    (evalInterestTax { creditOrPayDay := ymd 2025 7 31, kind := .foreignMarketRoCorpBond, grossInterestBani := g }).channel = .withholdingMonthly25 ∧
    (evalInterestTax { creditOrPayDay := ymd 2025 8 1, kind := .foreignMarketRoCorpBond, grossInterestBani := g }).channel = .selfAssessmentD212 ∧
    (evalInterestTax { creditOrPayDay := ymd 2025 8 1, kind := .foreignMarketRoCorpBond, grossInterestBani := g }).taxExactBani = 100000 ∧
    -- Art. 93(1) lit. a) Romanian state bond (Fidelis/Tezaur) -> 0% exempt
    (evalInterestTax { creditOrPayDay := ymd 2026 4 1, kind := .sightOrTermDeposit, grossInterestBani := g, exemption := .publicDebtInstrument }).taxExactBani = 0 := by
  decide +kernel

/-- Auxiliary bound: `absorbArt119Losses` never absorbs more than `remCap` when `0 ≤ remCap`. -/
private theorem absorbArt119Losses_le_cap (currentYear : Nat) (vs : List LossVintage) :
    ∀ remCap : Rat, 0 ≤ remCap → (absorbArt119Losses currentYear remCap vs).1 ≤ remCap := by
  induction vs with
  | nil =>
      intro remCap hcap
      simpa [absorbArt119Losses] using hcap
  | cons v rest ih =>
      intro remCap hcap
      unfold absorbArt119Losses
      split
      · exact ih remCap hcap
      · split
        · have h0 : (absorbArt119Losses currentYear 0 rest).1 ≤ 0 := ih 0 Rat.le_refl
          exact Rat.le_trans h0 hcap
        · dsimp only
          have hused_le : ratMin remCap (v.remainingLossBani : Rat) ≤ remCap := by
            unfold ratMin
            split
            · exact Rat.le_refl
            · rename_i hnot; exact Rat.le_of_lt (Rat.not_le.mp hnot)
          have hrem_nonneg : 0 ≤ remCap - ratMin remCap (v.remainingLossBani : Rat) := by
            have h := rat_sub_le_sub_right (c := ratMin remCap (v.remainingLossBani : Rat)) hused_le
            rw [Rat.sub_self] at h
            exact h
          have hrest := ih (remCap - ratMin remCap (v.remainingLossBani : Rat)) hrem_nonneg
          have hsum := Rat.add_le_add_left (c := ratMin remCap (v.remainingLossBani : Rat)).mpr hrest
          have hcancel :
              ratMin remCap (v.remainingLossBani : Rat) +
                (remCap - ratMin remCap (v.remainingLossBani : Rat)) = remCap := by
            rw [Rat.sub_eq_add_neg, Rat.add_comm remCap, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hcancel] at hsum
          exact hsum

/-- Universal `Art. 119(2)` 70% offset ceiling theorem: for ANY income year, ANY positive annual net
    gain `g > 0`, and ANY list of prior-year carried-forward losses, at most `70%` of `g` can be offset,
    so the taxable annual net gain is ALWAYS at least `30%` of `g`! -/
theorem direct_capgains_art119_70pct_cap_universal (incomeYear : Nat) (g : Int) (hg : 0 < g)
    (priorLosses : List LossVintage) :
    let res := evalDirectCapGains incomeYear g priorLosses
    res.lossOffsetAppliedBani ≤ (g : Rat) * (70 / 100) ∧
    (g : Rat) * (30 / 100) ≤ res.taxableGainExactBani := by
  have hgnle : ¬(g ≤ 0) := by omega
  have hg0 : (0 : Int) ≤ g := by omega
  have hgpos : (0 : Rat) ≤ (g : Rat) := int_cast_le_rat hg0
  have h70nonneg : (0 : Rat) ≤ (70 : Rat) / 100 := by decide +kernel
  have hcapnonneg : (0 : Rat) ≤ (g : Rat) * (70 / 100) := by
    have := rat_mul_le_of_nonneg_right hgpos h70nonneg
    simpa using this
  have hbound : (absorbArt119Losses incomeYear ((g : Rat) * (70 / 100)) priorLosses).1 ≤ (g : Rat) * (70 / 100) :=
    absorbArt119Losses_le_cap incomeYear priorLosses ((g : Rat) * (70 / 100)) hcapnonneg
  dsimp only [evalDirectCapGains]
  simp only [hgnle, ↓reduceIte, art119OffsetCapRate, Rate.exactBani, rate70Pct_toRat]
  refine ⟨hbound, ?_⟩
  have hneg : -((g : Rat) * (70 / 100)) ≤ -(absorbArt119Losses incomeYear ((g : Rat) * (70 / 100)) priorLosses).1 := by
    have h1 := Rat.add_le_add_right (c := -((g : Rat) * (70 / 100))).mpr hbound
    rw [Rat.add_neg_cancel] at h1
    have h2 := Rat.add_le_add_left (c := -(absorbArt119Losses incomeYear ((g : Rat) * (70 / 100)) priorLosses).1).mpr h1
    rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
    exact h2
  have hadd := Rat.add_le_add_left (c := (g : Rat)).mpr hneg
  rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at hadd
  have hlhs : (g : Rat) - (g : Rat) * (70 / 100) = (g : Rat) * (30 / 100) := by
    rw [rat_sub_mul]
    have hc : (1 : Rat) - (70 : Rat) / 100 = 30 / 100 := by decide +kernel
    rw [hc]
  rw [hlhs] at hadd
  exact hadd

/-- Direct/foreign-broker capital-gains 2025 (`10%`) vs 2026 (`16%`) transition and 5-year loss expiration witness. -/
theorem direct_capgains_2025_vs_2026_and_5yr_expiry :
    -- 2020 loss (6 years old in 2026) expires; 2021 loss (5 years old) is eligible up to 70% cap
    let losses : List LossVintage := [
      { lossYear := 2020, remainingLossBani := 5000000 }, -- expired in 2026 (2026 - 2020 = 6 > 5)
      { lossYear := 2021, remainingLossBani := 9000000 }  -- eligible in 2026 (2026 - 2021 = 5 <= 5), capped at 70%
    ]
    let res25 := evalDirectCapGains 2025 1000000 []
    let res26 := evalDirectCapGains 2026 1000000 []
    let res26Loss := evalDirectCapGains 2026 1000000 losses
    res25.taxExactBani = 100000 ∧
    res26.taxExactBani = 160000 ∧
    res26Loss.lossOffsetAppliedBani = 700000 ∧
    res26Loss.taxableGainExactBani = 300000 ∧
    res26Loss.taxExactBani = 48000 := by
  decide +kernel

/-! ### 9.2 Pensions: CASS Window Boundaries, 19% Effective Algebra, Universal Net Monotonicity -/

/-- Exact statutory boundaries of the monthly pension CASS window (`2025-08-01 .. 2027-12-31` inclusive,
    per `Legea 141/2025 Art. VII(3)` and `Art. 220^8(4)`). -/
theorem pension_cass_window_boundaries :
    pensionCassActive (ymd 2025 7 31) = false ∧
    pensionCassActive (ymd 2025 8 1)  = true  ∧
    pensionCassActive (ymd 2027 12 31) = true ∧
    pensionCassActive (ymd 2028 1 1)  = false ∧
    -- Concrete 5,000 lei pension across all four boundary dates
    pensionMonthlyCassExact (ymd 2025 7 31) 500000 = 0 ∧
    pensionMonthlyPitExact  (ymd 2025 7 31) 500000 = 20000 ∧
    pensionMonthlyCassExact (ymd 2025 8 1)  500000 = 20000 ∧
    pensionMonthlyPitExact  (ymd 2025 8 1)  500000 = 18000 ∧
    pensionMonthlyCassExact (ymd 2027 12 31) 500000 = 20000 ∧
    pensionMonthlyPitExact  (ymd 2027 12 31) 500000 = 18000 ∧
    pensionMonthlyCassExact (ymd 2028 1 1)  500000 = 0 ∧
    pensionMonthlyPitExact  (ymd 2028 1 1)  500000 = 20000 := by
  decide +kernel

/-- Universal zero-tax theorem at or below `3,000 lei`: for ANY date and ANY gross pension `g ≤ 300,000`
    bani, both CASS and PIT are `0`, and net equals gross. -/
theorem pension_at_or_below_3000_zero_universal (d : Day) (g : Int) (hg : g ≤ pensionThresholdBani) :
    pensionMonthlyCassExact d g = 0 ∧
    pensionMonthlyPitExact d g = 0 ∧
    pensionMonthlyNetExact d g = (g : Rat) := by
  have hnotlt : ¬(pensionThresholdBani < g) := by omega
  have hsuble : (g : Rat) - (pensionThresholdBani : Rat) - 0 ≤ 0 := by
    rw [rat_sub_zero]
    have hle : (g : Rat) ≤ (pensionThresholdBani : Rat) := int_cast_le_rat hg
    have h2 := rat_sub_le_sub_right (c := (pensionThresholdBani : Rat)) hle
    rw [Rat.sub_self] at h2
    exact h2
  have hcass : pensionMonthlyCassExact d g = 0 := by
    simp [pensionMonthlyCassExact, hnotlt]
  have hpit : pensionMonthlyPitExact d g = 0 := by
    simp [pensionMonthlyPitExact, pensionMonthlyTaxableExact, hcass, ratMaxZero, hsuble]
  refine ⟨hcass, hpit, ?_⟩
  simp [pensionMonthlyNetExact, hcass, hpit, rat_sub_zero]

/-- Universal exact-algebra closed form for monthly pension inside and outside the `Art. 157^6` CASS
    window when `g > 3,000 lei`:
    - In-window (`2025-08-01 .. 2027-12-31`): `CASS = 10%*(g-3000)`, `PIT = 9%*(g-3000)`,
      `Net = (g-3000)*(81/100) + 3000` (effective combined marginal rate = `19%`, not `20%`!).
    - Out-of-window (`< 2025-08-01` or `≥ 2028-01-01`): `CASS = 0`, `PIT = 10%*(g-3000)`,
      `Net = (g-3000)*(90/100) + 3000`. -/
theorem pension_above_3000_closed_form_universal (d : Day) (g : Int) (hg : pensionThresholdBani < g) :
    (pensionCassActive d = true →
      pensionMonthlyCassExact d g = ((g - pensionThresholdBani : Int) : Rat) * (10 / 100) ∧
      pensionMonthlyPitExact d g = ((g - pensionThresholdBani : Int) : Rat) * (9 / 100) ∧
      pensionMonthlyNetExact d g = (pensionThresholdBani : Rat) + ((g - pensionThresholdBani : Int) : Rat) * (81 / 100)) ∧
    (pensionCassActive d = false →
      pensionMonthlyCassExact d g = 0 ∧
      pensionMonthlyPitExact d g = ((g - pensionThresholdBani : Int) : Rat) * (10 / 100) ∧
      pensionMonthlyNetExact d g = (pensionThresholdBani : Rat) + ((g - pensionThresholdBani : Int) : Rat) * (90 / 100)) := by
  have hex_int : (0 : Int) < g - pensionThresholdBani := by omega
  have hex_pos : (0 : Rat) < ((g - pensionThresholdBani : Int) : Rat) := int_cast_lt_rat hex_int
  have hcast : ((g - pensionThresholdBani : Int) : Rat) = (g : Rat) - (pensionThresholdBani : Rat) :=
    Rat.intCast_sub g pensionThresholdBani
  have hsplit : (g : Rat) = (pensionThresholdBani : Rat) + ((g - pensionThresholdBani : Int) : Rat) := by
    rw [hcast, Rat.sub_eq_add_neg, Rat.add_comm (g : Rat), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  constructor
  · intro hact
    have hcass : pensionMonthlyCassExact d g = ((g - pensionThresholdBani : Int) : Rat) * (10 / 100) := by
      simp [pensionMonthlyCassExact, hact, hg, Rate.exactBani, rate10Pct_toRat]
    have htax_arg :
        (g : Rat) - (pensionThresholdBani : Rat) - pensionMonthlyCassExact d g =
          ((g - pensionThresholdBani : Int) : Rat) * (90 / 100) := by
      rw [hcass, ← hcast, rat_sub_mul]
      have hc : (1 : Rat) - (10 : Rat) / 100 = 90 / 100 := by decide +kernel
      rw [hc]
    have h90pos : (0 : Rat) < (90 : Rat) / 100 := by decide +kernel
    have htax_pos : (0 : Rat) < ((g - pensionThresholdBani : Int) : Rat) * (90 / 100) := by
      have := Rat.mul_lt_mul_of_pos_right hex_pos h90pos
      simpa using this
    have htax_nle : ¬(((g - pensionThresholdBani : Int) : Rat) * (90 / 100) ≤ 0) :=
      Rat.not_le.mpr htax_pos
    have hpit : pensionMonthlyPitExact d g = ((g - pensionThresholdBani : Int) : Rat) * (9 / 100) := by
      unfold pensionMonthlyPitExact pensionMonthlyTaxableExact
      dsimp only
      rw [htax_arg]
      simp only [ratMaxZero, htax_nle, ↓reduceIte, rate10Pct_toRat]
      rw [Rat.mul_assoc]
      have hc : ((90 : Rat) / 100) * ((10 : Rat) / 100) = 9 / 100 := by decide +kernel
      rw [hc]
    refine ⟨hcass, hpit, ?_⟩
    unfold pensionMonthlyNetExact
    rw [hcass, hpit, hsplit, rat_add_sub_assoc, rat_add_sub_assoc]
    congr 1
    have hx : ∀ x : Rat, x - x * (10 / 100) - x * (9 / 100) = x * (81 / 100) := by
      intro x
      rw [rat_sub_mul]
      have h90 : (1 : Rat) - (10 : Rat) / 100 = 90 / 100 := by decide +kernel
      rw [h90, ← rat_mul_sub]
      have h81 : (90 : Rat) / 100 - (9 : Rat) / 100 = 81 / 100 := by decide +kernel
      rw [h81]
    exact hx _
  · intro hinact
    have hcass : pensionMonthlyCassExact d g = 0 := by
      simp [pensionMonthlyCassExact, hinact]
    have htax_arg : (g : Rat) - (pensionThresholdBani : Rat) - pensionMonthlyCassExact d g =
        ((g - pensionThresholdBani : Int) : Rat) := by
      rw [hcass, rat_sub_zero, ← hcast]
    have htax_nle : ¬(((g - pensionThresholdBani : Int) : Rat) ≤ 0) := Rat.not_le.mpr hex_pos
    have hpit : pensionMonthlyPitExact d g = ((g - pensionThresholdBani : Int) : Rat) * (10 / 100) := by
      unfold pensionMonthlyPitExact pensionMonthlyTaxableExact
      dsimp only
      rw [htax_arg]
      simp only [ratMaxZero, htax_nle, ↓reduceIte, rate10Pct_toRat]
    refine ⟨hcass, hpit, ?_⟩
    unfold pensionMonthlyNetExact
    rw [hcass, hpit, rat_sub_zero, hsplit, rat_add_sub_assoc]
    congr 1
    rw [rat_sub_mul]
    have hc : (1 : Rat) - (10 : Rat) / 100 = 90 / 100 := by decide +kernel
    rw [hc]

/-- Universal combined CASS+PIT net pension monotonicity theorem: for EVERY date `d` (inside OR
    outside the `2025-08-01 .. 2027-12-31` CASS window) and EVERY pair `g1 ≤ g2`, higher gross pension
    NEVER reduces net pension (`pensionMonthlyNetExact d g1 ≤ pensionMonthlyNetExact d g2`). -/
theorem pension_net_monotone_universal (d : Day) (g1 g2 : Int) (h : g1 ≤ g2) :
    pensionMonthlyNetExact d g1 ≤ pensionMonthlyNetExact d g2 := by
  by_cases h1 : g1 ≤ pensionThresholdBani
  · rw [(pension_at_or_below_3000_zero_universal d g1 h1).2.2]
    by_cases h2 : g2 ≤ pensionThresholdBani
    · rw [(pension_at_or_below_3000_zero_universal d g2 h2).2.2]
      exact int_cast_le_rat h
    · have hg2 : pensionThresholdBani < g2 := by omega
      have h1le : (g1 : Rat) ≤ (pensionThresholdBani : Rat) := int_cast_le_rat h1
      have hex_int : (0 : Int) ≤ g2 - pensionThresholdBani := by omega
      have hex_nonneg : (0 : Rat) ≤ ((g2 - pensionThresholdBani : Int) : Rat) := int_cast_le_rat hex_int
      cases hact : pensionCassActive d
      · rw [((pension_above_3000_closed_form_universal d g2 hg2).2 hact).2.2]
        have h90 : (0 : Rat) ≤ (90 : Rat) / 100 := by decide +kernel
        have hm : (0 : Rat) ≤ ((g2 - pensionThresholdBani : Int) : Rat) * (90 / 100) := by
          have := rat_mul_le_of_nonneg_right hex_nonneg h90; simpa using this
        have hstep := Rat.add_le_add_left (c := (pensionThresholdBani : Rat)).mpr hm
        rw [Rat.add_zero] at hstep
        exact Rat.le_trans h1le hstep
      · rw [((pension_above_3000_closed_form_universal d g2 hg2).1 hact).2.2]
        have h81 : (0 : Rat) ≤ (81 : Rat) / 100 := by decide +kernel
        have hm : (0 : Rat) ≤ ((g2 - pensionThresholdBani : Int) : Rat) * (81 / 100) := by
          have := rat_mul_le_of_nonneg_right hex_nonneg h81; simpa using this
        have hstep := Rat.add_le_add_left (c := (pensionThresholdBani : Rat)).mpr hm
        rw [Rat.add_zero] at hstep
        exact Rat.le_trans h1le hstep
  · have hg1 : pensionThresholdBani < g1 := by omega
    have hg2 : pensionThresholdBani < g2 := by omega
    have hdiff : ((g1 - pensionThresholdBani : Int) : Rat) ≤ ((g2 - pensionThresholdBani : Int) : Rat) :=
      int_cast_le_rat (by omega)
    cases hact : pensionCassActive d
    · rw [((pension_above_3000_closed_form_universal d g1 hg1).2 hact).2.2,
          ((pension_above_3000_closed_form_universal d g2 hg2).2 hact).2.2]
      have h90 : (0 : Rat) ≤ (90 : Rat) / 100 := by decide +kernel
      exact Rat.add_le_add_left.mpr (rat_mul_le_of_nonneg_right hdiff h90)
    · rw [((pension_above_3000_closed_form_universal d g1 hg1).1 hact).2.2,
          ((pension_above_3000_closed_form_universal d g2 hg2).1 hact).2.2]
      have h81 : (0 : Rat) ≤ (81 : Rat) / 100 := by decide +kernel
      exact Rat.add_le_add_left.mpr (rat_mul_le_of_nonneg_right hdiff h81)

/-- Per-pension-right threshold witness (`Art. 157^6` & `Art. 100(1)`):
    two separate pension rights of `3,000 lei` each (`6,000 lei` total) pay `0` CASS and `0` PIT,
    whereas one single `6,000 lei` pension right in 2026 pays `300 lei` CASS + `270 lei` PIT = `570 lei`. -/
theorem pension_per_right_vs_combined_witness :
    let d := ymd 2026 6 1
    evalMultiRightPensions d [300000, 300000] = (0, 0, 600000) ∧
    evalMultiRightPensions d [600000] = (30000, 27000, 543000) := by
  decide +kernel

/-! ### 9.3 Agriculture, Forestry & Pisciculture (`Arts. 103–107`) -/

/-- Exact kernel verification of all 16 plant & 7 animal thresholds from `Art. 105(2)` (including
    `sheep = 50` vs `goats = 25`!) plus the `Art. 105(1) lit. a)` `20 mc/yr` own-forest timber cap. -/
theorem agri_art105_table_verified :
    plantExemptLimitAres .cereals = 200 ∧
    plantExemptLimitAres .oilseeds = 200 ∧
    plantExemptLimitAres .potatoes = 200 ∧
    plantExemptLimitAres .sugarBeet = 200 ∧
    plantExemptLimitAres .tobacco = 100 ∧
    plantExemptLimitAres .hopsBearing = 200 ∧
    plantExemptLimitAres .fieldVegetables = 50 ∧
    plantExemptLimitAres .protectedVegetables = 20 ∧
    plantExemptLimitAres .grainLegumes = 150 ∧
    plantExemptLimitAres .orchardsBearing = 150 ∧
    plantExemptLimitAres .vineyardsBearing = 100 ∧
    plantExemptLimitAres .fruitShrubs = 100 ∧
    plantExemptLimitAres .flowersOrnamentals = 30 ∧
    plantExemptLimitAres .medicinalAromatic = 200 ∧
    plantExemptLimitAres .strawberries = 100 ∧
    plantExemptLimitAres .fodderCrops = 200 ∧
    animalExemptLimitCount .cows = 2 ∧
    animalExemptLimitCount .buffaloes = 2 ∧
    animalExemptLimitCount .sheep = 50 ∧
    animalExemptLimitCount .goats = 25 ∧
    animalExemptLimitCount .pigs = 6 ∧
    animalExemptLimitCount .bees = 75 ∧
    animalExemptLimitCount .poultry = 100 ∧
    isOwnForestTimberExempt true 20 = true ∧
    isOwnForestTimberExempt true 21 = false ∧
    isOwnForestTimberExempt false 10 = false := by
  decide +kernel

/-- Exact `Art. 106(5)` calamity boundary (`30%` gives no reduction; `31%` gives `69/100` multiplier)
    and `Art. 107(1)` 10% norm-tax calculation on excess over `Art. 105(2)` limits. -/
theorem agri_calamity_and_norm_tax_boundaries :
    agriCalamityMultiplier 30 = 1 ∧
    agriCalamityMultiplier 31 = (69 : Rat) / 100 ∧
    -- 50 sheep & 25 goats => 0 tax (no D212 required)
    (evalAgriNormTax [] [
      { category := .sheep, heldCount := 50, normPerUnitBani := 6500 },
      { category := .goats, heldCount := 25, normPerUnitBani := 6500 }
    ]).d212Required = false ∧
    -- 26 goats (1 excess) @ 65 lei norm => 10% * 65 = 6.50 lei (650 bani)
    (evalAgriNormTax [] [
      { category := .goats, heldCount := 26, normPerUnitBani := 6500 }
    ]).taxExactBani = 650 ∧
    -- 5 ha cereals (3 ha excess over 2 ha) @ 500 lei/ha with 40% calamity => 3 * 500 * 60% = 900 lei => 90 lei tax
    (evalAgriNormTax [
      { category := .cereals, heldAres := 500, normPerHaBani := 50000, attestedDamagePct := 40 }
    ] []).taxExactBani = 9000 := by
  decide +kernel

/-! ### 9.4 Prizes & Gambling (`Arts. 108–110`) -/

/-- Exact bracket continuity of BOTH pre-`2025-08-01` (`3%/20%/40%`) and post-`2025-08-01` (`4%/20%/40%`)
    gambling schedules at `10,000 lei` and `66,750 lei` (left limit equals right limit at every kink!). -/
theorem gambling_bracket_continuity :
    -- Pre-2025-08-01 continuity at 10,000 lei (300 lei) and 66,750 lei (11,650 lei)
    gamblingGeneralTaxPreAug2025 gamblingBracket1Bani = (gamblingPreAug2025Base1Bani : Rat) ∧
    (gamblingPreAug2025Base1Bani : Rat) + rate20Pct.exactBani (gamblingBracket2Bani - gamblingBracket1Bani) =
      (gamblingPreAug2025Base2Bani : Rat) ∧
    gamblingGeneralTaxPreAug2025 gamblingBracket2Bani = (gamblingPreAug2025Base2Bani : Rat) ∧
    -- Post-2025-08-01 continuity at 10,000 lei (400 lei) and 66,750 lei (11,750 lei)
    gamblingGeneralTaxFromAug2025 gamblingBracket1Bani = (gamblingFromAug2025Base1Bani : Rat) ∧
    (gamblingFromAug2025Base1Bani : Rat) + rate20Pct.exactBani (gamblingBracket2Bani - gamblingBracket1Bani) =
      (gamblingFromAug2025Base2Bani : Rat) ∧
    gamblingGeneralTaxFromAug2025 gamblingBracket2Bani = (gamblingFromAug2025Base2Bani : Rat) ∧
    -- Casino/poker/slots/scratchcards continuity at 66,750 lei (0 lei) & +1 ban jump is only 0.40 ban!
    evalGamblingTax (ymd 2025 8 1) .casinoPokerSlotScratch gamblingBracket2Bani = 0 ∧
    evalGamblingTax (ymd 2025 8 1) .casinoPokerSlotScratch (gamblingBracket2Bani + 1) = (40 : Rat) / 100 ∧
    -- Prize 600 lei boundary
    evalPrizeTax false 60000 = 0 ∧
    evalPrizeTax false 60001 = (1 : Rat) / 10 := by
  decide +kernel

/-- Universal algebraic invariance theorem (`Art. 110(2^2),(4) lit. b)`): for EVERY payout `g` and
    ANY two dates `d1, d2` (before or after `2025-08-01`), casino/poker/slot/scratchcard tax is
    IDENTICAL and equals `0` for `g ≤ 66,750 lei` and `40% * (g - 66,750 lei)` for `g > 66,750 lei`! -/
theorem gambling_casino_invariance_universal (d : Day) (g : Int) :
    evalGamblingTax d .casinoPokerSlotScratch g =
      if g ≤ gamblingBracket2Bani then 0
      else rate40Pct.exactBani (g - gamblingBracket2Bani) := by
  unfold evalGamblingTax
  by_cases hle : g ≤ gamblingBracket2Bani
  · simp [hle]
  · have hpos : ¬(g ≤ 0) := by unfold gamblingBracket2Bani at hle; omega
    have hgt1 : ¬(g ≤ gamblingBracket1Bani) := by
      unfold gamblingBracket1Bani gamblingBracket2Bani at *; omega
    simp only [hle, ↓reduceIte]
    split
    · unfold gamblingGeneralTaxFromAug2025
      simp only [hpos, hgt1, hle, ↓reduceIte]
      rw [Rat.add_comm, Rat.add_sub_cancel]
    · unfold gamblingGeneralTaxPreAug2025
      simp only [hpos, hgt1, hle, ↓reduceIte]
      rw [Rat.add_comm, Rat.add_sub_cancel]

/-- Universal `Legea 141/2025` delta theorem: for EVERY gambling payout `g > 10,000 lei`, the
    `2025-08-01` general gambling tax increase is EXACTLY `+100.00 RON` (`+10,000` bani)! -/
theorem gambling_aug2025_delta_above_10k_universal (g : Int) (hg : gamblingBracket1Bani < g) :
    gamblingGeneralTaxFromAug2025 g - gamblingGeneralTaxPreAug2025 g = 10000 := by
  have hpos : ¬(g ≤ 0) := by unfold gamblingBracket1Bani at hg; omega
  have hgt1 : ¬(g ≤ gamblingBracket1Bani) := by omega
  unfold gamblingGeneralTaxFromAug2025 gamblingGeneralTaxPreAug2025
  simp only [hpos, hgt1, ↓reduceIte]
  by_cases hle2 : g ≤ gamblingBracket2Bani
  · simp only [hle2, ↓reduceIte]
    rw [rat_add_sub_add_right]
    decide +kernel
  · simp only [hle2, ↓reduceIte]
    rw [rat_add_sub_add_right]
    decide +kernel

/-- Auxiliary helper: `g1 ≤ g2 → 0 ≤ g1 → g1 - gamblingGeneralTaxFromAug2025 g1 ≤ g2 - gamblingGeneralTaxFromAug2025 g2`. -/
private theorem gambling_fromAug2025_net_monotone (g1 g2 : Int) (hg1 : 0 ≤ g1) (hle : g1 ≤ g2) :
    (g1 : Rat) - gamblingGeneralTaxFromAug2025 g1 ≤ (g2 : Rat) - gamblingGeneralTaxFromAug2025 g2 := by
  have hnet : ∀ g : Int, 0 ≤ g →
      (g : Rat) - gamblingGeneralTaxFromAug2025 g =
        if g ≤ gamblingBracket1Bani then (g : Rat) * (96 / 100)
        else if g ≤ gamblingBracket2Bani then 960000 + ((g - gamblingBracket1Bani : Int) : Rat) * (80 / 100)
        else 5500000 + ((g - gamblingBracket2Bani : Int) : Rat) * (60 / 100) := by
    intro g hg
    unfold gamblingGeneralTaxFromAug2025
    by_cases h0 : g ≤ 0
    · have hgeq0 : g = 0 := by omega
      subst hgeq0
      decide +kernel
    · simp only [h0, ↓reduceIte]
      by_cases hb1 : g ≤ gamblingBracket1Bani
      · simp only [hb1, ↓reduceIte, Rate.exactBani, rate4Pct_toRat]
        rw [rat_sub_mul]
        have hc : (1 : Rat) - (4 : Rat) / 100 = 96 / 100 := by decide +kernel
        rw [hc]
      · simp only [hb1, ↓reduceIte]
        by_cases hb2 : g ≤ gamblingBracket2Bani
        · simp only [hb2, ↓reduceIte, Rate.exactBani, rate20Pct_toRat]
          have hcast : ((g - gamblingBracket1Bani : Int) : Rat) = (g : Rat) - (gamblingBracket1Bani : Rat) :=
            Rat.intCast_sub g gamblingBracket1Bani
          have hsplit : (g : Rat) = (gamblingBracket1Bani : Rat) + ((g - gamblingBracket1Bani : Int) : Rat) := by
            rw [hcast, Rat.sub_eq_add_neg, Rat.add_comm (g : Rat), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hsplit, rat_add_sub_add, rat_sub_mul]
          have hc1 : (gamblingBracket1Bani : Rat) - (gamblingFromAug2025Base1Bani : Rat) = 960000 := by decide +kernel
          have hc2 : (1 : Rat) - (20 : Rat) / 100 = 80 / 100 := by decide +kernel
          rw [hc1, hc2]
        · simp only [hb2, ↓reduceIte, Rate.exactBani, rate40Pct_toRat]
          have hcast : ((g - gamblingBracket2Bani : Int) : Rat) = (g : Rat) - (gamblingBracket2Bani : Rat) :=
            Rat.intCast_sub g gamblingBracket2Bani
          have hsplit : (g : Rat) = (gamblingBracket2Bani : Rat) + ((g - gamblingBracket2Bani : Int) : Rat) := by
            rw [hcast, Rat.sub_eq_add_neg, Rat.add_comm (g : Rat), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
          rw [hsplit, rat_add_sub_add, rat_sub_mul]
          have hc1 : (gamblingBracket2Bani : Rat) - (gamblingFromAug2025Base2Bani : Rat) = 5500000 := by decide +kernel
          have hc2 : (1 : Rat) - (40 : Rat) / 100 = 60 / 100 := by decide +kernel
          rw [hc1, hc2]
  have hg2 : 0 ≤ g2 := by omega
  rw [hnet g1 hg1, hnet g2 hg2]
  have h96 : (0 : Rat) ≤ 96 / 100 := by decide +kernel
  have h80 : (0 : Rat) ≤ 80 / 100 := by decide +kernel
  have h60 : (0 : Rat) ≤ 60 / 100 := by decide +kernel
  have hk1 : (gamblingBracket1Bani : Rat) * (96 / 100) = 960000 := by decide +kernel
  have hk2 : (960000 : Rat) + ((gamblingBracket2Bani - gamblingBracket1Bani : Int) : Rat) * (80 / 100) = 5500000 := by
    decide +kernel
  by_cases ha1 : g1 ≤ gamblingBracket1Bani <;> by_cases hb1 : g2 ≤ gamblingBracket1Bani
  · simp only [ha1, hb1, ↓reduceIte]
    exact rat_mul_le_of_nonneg_right (int_cast_le_rat hle) h96
  · simp only [ha1, hb1, ↓reduceIte]
    have h1 : (g1 : Rat) * (96 / 100) ≤ 960000 := by
      rw [← hk1]; exact rat_mul_le_of_nonneg_right (int_cast_le_rat ha1) h96
    by_cases hb2 : g2 ≤ gamblingBracket2Bani
    · simp only [hb2, ↓reduceIte]
      have hd : (0 : Int) ≤ g2 - gamblingBracket1Bani := by omega
      have hpos : (0 : Rat) ≤ ((g2 - gamblingBracket1Bani : Int) : Rat) * (80 / 100) := by
        have := rat_mul_le_of_nonneg_right (int_cast_le_rat hd) h80
        simpa using this
      have hstep := Rat.add_le_add_left (c := (960000 : Rat)).mpr hpos
      rw [Rat.add_zero] at hstep
      exact Rat.le_trans h1 hstep
    · simp only [hb2, ↓reduceIte]
      have hd : (0 : Int) ≤ g2 - gamblingBracket2Bani := by omega
      have hpos : (0 : Rat) ≤ ((g2 - gamblingBracket2Bani : Int) : Rat) * (60 / 100) := by
        have := rat_mul_le_of_nonneg_right (int_cast_le_rat hd) h60
        simpa using this
      have h96_550 : (960000 : Rat) ≤ 5500000 := by decide +kernel
      have hstep := Rat.add_le_add_left (c := (5500000 : Rat)).mpr hpos
      rw [Rat.add_zero] at hstep
      exact Rat.le_trans h1 (Rat.le_trans h96_550 hstep)
  · omega
  · simp only [ha1, hb1, ↓reduceIte]
    by_cases ha2 : g1 ≤ gamblingBracket2Bani <;> by_cases hb2 : g2 ≤ gamblingBracket2Bani
    · simp only [ha2, hb2, ↓reduceIte]
      exact Rat.add_le_add_left.mpr (rat_mul_le_of_nonneg_right (int_cast_le_rat (by omega)) h80)
    · simp only [ha2, hb2, ↓reduceIte]
      have h1 : (960000 : Rat) + ((g1 - gamblingBracket1Bani : Int) : Rat) * (80 / 100) ≤ 5500000 := by
        rw [← hk2]
        exact Rat.add_le_add_left.mpr (rat_mul_le_of_nonneg_right (int_cast_le_rat (by omega)) h80)
      have hd : (0 : Int) ≤ g2 - gamblingBracket2Bani := by omega
      have hpos : (0 : Rat) ≤ ((g2 - gamblingBracket2Bani : Int) : Rat) * (60 / 100) := by
        have := rat_mul_le_of_nonneg_right (int_cast_le_rat hd) h60
        simpa using this
      have hstep := Rat.add_le_add_left (c := (5500000 : Rat)).mpr hpos
      rw [Rat.add_zero] at hstep
      exact Rat.le_trans h1 hstep
    · omega
    · simp only [ha2, hb2, ↓reduceIte]
      exact Rat.add_le_add_left.mpr (rat_mul_le_of_nonneg_right (int_cast_le_rat (by omega)) h60)

/-- Universal monotonicity of post-`2025-08-01` general gambling net payout (`Art. 110(2)`):
    winning more ALWAYS leaves at least as much net cash (no bracket cliff!). -/
theorem gambling_2026_net_monotone_universal (d : Day) (hd : dayLegea141Start ≤ d)
    (g1 g2 : Int) (hg1 : 0 ≤ g1) (hle : g1 ≤ g2) :
    evalGamblingNet d .general g1 ≤ evalGamblingNet d .general g2 := by
  unfold evalGamblingNet evalGamblingTax
  simp only [hd, decide_true, ↓reduceIte]
  exact gambling_fromAug2025_net_monotone g1 g2 hg1 hle

/-! ### 9.5 Real-Estate Transfer (`Art. 111`) -/

/-- Exact 3-year inter-vivos (`Art. 111(1)`) and 2-year inheritance (`Art. 111(3)`) calendar boundaries,
    plus `Art. 111(2^2)` first vs subsequent `dare in plata` distinction. -/
theorem art111_boundaries_and_exemptions :
    let d0 : CalDate := { year := 2023, month := 5, day := 10 }
    let d3Eq : CalDate := { year := 2026, month := 5, day := 10 }
    let d3After : CalDate := { year := 2026, month := 5, day := 11 }
    let d2Eq : CalDate := { year := 2025, month := 5, day := 10 }
    let d2After : CalDate := { year := 2025, month := 5, day := 11 }
    -- Held <= 3 years inclusive -> 3%; > 3 years -> 1%
    (art111Rate (.interVivos d0 d3Eq)).toRat = rate3Pct.toRat ∧
    (art111Rate (.interVivos d0 d3After)).toRat = rate1Pct.toRat ∧
    -- Inheritance finalized <= 2 years inclusive -> 0%; > 2 years -> 1%
    (art111Rate (.inheritance d0 d2Eq)).toRat = rate0Pct.toRat ∧
    (art111Rate (.inheritance d0 d2After)).toRat = rate1Pct.toRat ∧
    -- Notary grid floor overrides lower declared price (500k declared vs 600k grid -> 3% * 600k = 18k)
    (match evalRealEstateTransfer {
      mode := .interVivos d0 d3Eq
      declaredValueBani := 50000000
      notaryGridMinBani := some 60000000
    } with
    | .value r => (r.taxExactBani, r.stateBudgetShareExactBani, r.uatBudgetShareExactBani) == (1800000, 900000, 900000)
    | _ => false) = true ∧
    -- Subsequent dare in plata is NOT exempt (Art. 111(2^2)), whereas first dare in plata IS exempt
    Art111Exemption.firstDareInPlata.isExempt = true ∧
    Art111Exemption.subsequentDareInPlata.isExempt = false := by
  decide +kernel

/-- Universal `Art. 111(4^1)` dismemberment + bare-ownership partition theorem: for ANY notary market-study
    minimum `gridMin`, `20%` (dismemberment) + `80%` (bare ownership) = `100%` (full ownership)! -/
theorem art111_grid_partition_universal (gridMin : Int) :
    art111GridFloor .dismemberment gridMin + art111GridFloor .bareOwnership gridMin =
      art111GridFloor .fullOwnership gridMin := by
  simp only [art111GridFloor, Rate.exactBani, rate20Pct_toRat, rate80Pct_toRat]
  rw [← Rat.mul_add]
  have h1 : ((20 : Rat) / 100) + ((80 : Rat) / 100) = 1 := by decide +kernel
  rw [h1, Rat.mul_one]

/-- Universal short-circuiting of exempt `Art. 111` transfers: family donations (`≤ 3rd degree`),
    restitution, first `dare in plata`, or `≤ 2 yr` inheritance return `.value zeroRealEstateResult`
    even when the notary market grid is missing (`none`). -/
theorem art111_exempt_short_circuits_missing_grid_universal (m : RealEstateTransferMode)
    (rk : RealEstateRightKind) (decl : Int) (ex : Art111Exemption) (hex : ex.isExempt = true) :
    evalRealEstateTransfer {
      mode := m
      rightKind := rk
      declaredValueBani := decl
      notaryGridMinBani := none
      exemption := ex
    } = .value zeroRealEstateResult := by
  simp [evalRealEstateTransfer, hex]

/-- Universal `Art. 111(7) / (7^1)` revenue-split conservation theorem: for ANY real-estate transfer
    evaluation yielding a `.value res`, `stateBudgetShare + uatBudgetShare = taxExactBani`. -/
theorem art111_revenue_split_conserves_tax_universal (f : RealEstateTransferFacts)
    (res : RealEstateTaxResult) (h : evalRealEstateTransfer f = .value res) :
    res.stateBudgetShareExactBani + res.uatBudgetShareExactBani = res.taxExactBani := by
  unfold evalRealEstateTransfer at h
  split at h
  · cases h; decide +kernel
  · dsimp only at h
    split at h
    · cases h; decide +kernel
    · cases hg : f.notaryGridMinBani with
      | none => rw [hg] at h; cases h
      | some gridMin =>
          rw [hg] at h
          cases h
          dsimp only
          cases hs : f.isSuspensiveDismemberment
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Rat.div_def, ← Rat.mul_add]
            have hhalf : ((2 : Rat)⁻¹ + (2 : Rat)⁻¹) = 1 := by decide +kernel
            rw [hhalf, Rat.mul_one]
          · simp only [↓reduceIte, Rat.add_zero]

/-! ### 9.6 Other Sources, Crypto De Minimis & 70% Unidentified-Source Income (`Arts. 114–117`) -/

/-- Exact crypto de minimis boundaries (`Art. 116(2^1)`):
    - Single tx `199.99 lei` (`19999` bani) -> `0` tax; `200.00 lei` (`20000` bani) -> `32.00 lei` (2026 16%) / `20.00 lei` (2025 10%).
    - Four txs of `150.00 lei` (`600.00 lei` total) -> `0` tax; adding a 5th tx of `0.01 lei` (`600.01 lei` total)
      triggers the annual cliff so ALL `600.01 lei` are taxed at `16%` = `96.0016 lei`!
    - Mixed `[199.99, 200.00]` (`399.99 ≤ 600`) -> `199.99` exempt, only `200.00` taxed (`32.00 lei` in 2026)! -/
theorem crypto_de_minimis_boundaries :
    let tx19999 : CryptoTx := { salePriceBani := 19999, acquisitionPriceBani := 0 }
    let tx20000 : CryptoTx := { salePriceBani := 20000, acquisitionPriceBani := 0 }
    let tx15000 : CryptoTx := { salePriceBani := 15000, acquisitionPriceBani := 0 }
    let tx1     : CryptoTx := { salePriceBani := 1,     acquisitionPriceBani := 0 }
    -- Single-tx boundary 199.99 vs 200.00 lei
    (evalCryptoAnnualTax 2026 [tx19999]).taxExactBani = 0 ∧
    (evalCryptoAnnualTax 2026 [tx20000]).taxExactBani = 3200 ∧
    (evalCryptoAnnualTax 2025 [tx20000]).taxExactBani = 2000 ∧
    -- Annual cap boundary 600.00 vs 600.01 lei
    (evalCryptoAnnualTax 2026 [tx15000, tx15000, tx15000, tx15000]).taxExactBani = 0 ∧
    (evalCryptoAnnualTax 2026 [tx15000, tx15000, tx15000, tx15000, tx1]).taxableBaseBani = 60001 ∧
    (evalCryptoAnnualTax 2026 [tx15000, tx15000, tx15000, tx15000, tx1]).taxExactBani = (60001 : Rat) * (16 / 100) ∧
    -- Mixed below annual cap: 199.99 exempt, 200.00 taxed
    (evalCryptoAnnualTax 2026 [tx19999, tx20000]).taxableBaseBani = 20000 ∧
    (evalCryptoAnnualTax 2026 [tx19999, tx20000]).taxExactBani = 3200 := by
  decide +kernel

/-- Auxiliary lemma: if every tx in `txs` has positive gain strictly `< 200 lei`, then
    `cryptoTaxableGainsUnderAnnualCapBani txs = 0`. -/
private theorem cryptoTaxableUnderCap_zero_of_all_lt_200 :
    ∀ txs : List CryptoTx,
      (∀ tx ∈ txs, cryptoTxGainBani tx < cryptoDeMinimisTxLimitBani) →
      cryptoTaxableGainsUnderAnnualCapBani txs = 0
  | [], _ => rfl
  | tx :: rest, hall => by
      have htx : cryptoTxGainBani tx < cryptoDeMinimisTxLimitBani := hall tx (by simp)
      have hrest : cryptoTaxableGainsUnderAnnualCapBani rest = 0 :=
        cryptoTaxableUnderCap_zero_of_all_lt_200 rest (fun t ht => hall t (by simp [ht]))
      simp [cryptoTaxableGainsUnderAnnualCapBani, htx, hrest]

/-- Universal `Art. 116(2^1)` crypto de minimis theorem:
    1. If annual total positive gains `≤ 600 lei` AND every tx has gain `< 200 lei`, taxable base is `0`.
    2. If annual total positive gains `> 600 lei`, NO transaction gets the `< 200 lei` exemption and
       taxable base equals the full annual total positive gains! -/
theorem crypto_de_minimis_universal (txs : List CryptoTx) :
    (cryptoTotalPositiveGainsBani txs ≤ cryptoDeMinimisAnnualCapBani →
      (∀ tx ∈ txs, cryptoTxGainBani tx < cryptoDeMinimisTxLimitBani) →
      cryptoAnnualTaxableBaseBani txs = 0) ∧
    (cryptoDeMinimisAnnualCapBani < cryptoTotalPositiveGainsBani txs →
      cryptoAnnualTaxableBaseBani txs = cryptoTotalPositiveGainsBani txs) := by
  constructor
  · intro hcap hall
    unfold cryptoAnnualTaxableBaseBani
    simp [hcap, cryptoTaxableUnderCap_zero_of_all_lt_200 txs hall]
  · intro hgt
    have hnotle : ¬(cryptoTotalPositiveGainsBani txs ≤ cryptoDeMinimisAnnualCapBani) := by omega
    unfold cryptoAnnualTaxableBaseBani
    simp [hnotle]

/-- `Art. 115(1)` withholding rate transition (`OUG 89/2025 Art. I pct. 8`, eff. `2026-01-01`):
    shareholder personal-use benefits (`Art. 114(2) lit. h), i)`) rise `10% -> 16%`, while general
    other-source withholding stays `10%`, and `lit. g)` registered taxpayers have `0%` withholding. -/
theorem other_sources_art115_2025_vs_2026 :
    let g := 1000000
    (evalOtherSourceWithholding (ymd 2025 12 31) .shareholderPersonalUseLitHI g).taxExactBani = 100000 ∧
    (evalOtherSourceWithholding (ymd 2026 1 1)   .shareholderPersonalUseLitHI g).taxExactBani = 160000 ∧
    (evalOtherSourceWithholding (ymd 2026 1 1)   .generalLitAG_JK_M2 g).taxExactBani = 100000 ∧
    (evalOtherSourceWithholding (ymd 2026 1 1)   .occasionalRegisteredLitG g).taxExactBani = 0 ∧
    (evalOtherSourceWithholding (ymd 2026 1 1)   .anrpClaimLitK1 g).isFinalTax = false ∧
    (evalOtherSourceWithholding (ymd 2026 1 1)   (.ownForestTimber 20) g).taxExactBani = 0 ∧
    (evalOtherSourceWithholding (ymd 2026 1 1)   (.ownForestTimber 21) g).taxExactBani = 100000 := by
  decide +kernel

/-- Universal `Art. 117` unidentified-source income theorem: for ANY nonnegative adjusted base `b ≥ 0`,
    tax is `70% * b` and retained share is `30% * b` (summing identically to `b`). -/
theorem unidentified_source_70pct_universal (b : Int) (hb : 0 ≤ b) :
    let res := evalUnidentifiedSourceAssessment b
    res.taxExactBani = (b : Rat) * (70 / 100) ∧
    res.retainedAfterTaxExactBani = (b : Rat) * (30 / 100) ∧
    res.taxExactBani + res.retainedAfterTaxExactBani = (b : Rat) := by
  have hint : intMaxZero b = b := by
    unfold intMaxZero
    split
    · omega
    · rfl
  by_cases h0 : b = 0
  · subst h0
    decide +kernel
  · have hpos : ¬(b ≤ 0) := by omega
    dsimp only [evalUnidentifiedSourceAssessment]
    rw [hint]
    have htax : evalUnidentifiedSourceTax b = (b : Rat) * (70 / 100) := by
      simp [evalUnidentifiedSourceTax, hpos, unidentifiedSourceRate, Rate.exactBani, rate70Pct_toRat]
    rw [htax]
    have hret : (b : Rat) - (b : Rat) * (70 / 100) = (b : Rat) * (30 / 100) := by
      rw [rat_sub_mul]
      have hc : (1 : Rat) - (70 : Rat) / 100 = 30 / 100 := by decide +kernel
      rw [hc]
    refine ⟨rfl, hret, ?_⟩
    rw [hret, ← Rat.mul_add]
    have hsum : (70 : Rat) / 100 + 30 / 100 = 1 := by decide +kernel
    rw [hsum, Rat.mul_one]

end RoFiscal.L2.CapGains_SpecA
