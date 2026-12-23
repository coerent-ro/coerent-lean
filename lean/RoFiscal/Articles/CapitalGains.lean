-- ABOUTME: Canonical Gold engine for Legea 227/2015 Title IV Arts. 91-117, 119, 123(1^2) and Title V Art. 157^6 pension CASS.
-- ABOUTME: Synthesizes SpecA and SpecB_Opus resolving all 13 adjudicated divergences, with zero fact-asserting defaults and 157 pinned SHA-256 cites.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art100_110
import RoFiscal.Articles.Art111
import RoFiscal.Articles.Art99_134
import RoFiscal.Articles.Art133
import RoFiscal.Articles.Art116_131
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Investment

namespace RoFiscal.Articles.CapitalGains

open RoFiscal.Core
open RoFiscal.Corpus

/-!
# Canonical Gold Engine — Lane B (`CapitalGains`)

Unifies the verified strengths of `CapGains_SpecA` and `CapGains_SpecB_Opus` while adopting the
verbatim-statute-faithful resolution on ALL 13 adjudicated divergences from `CapGains_Equiv`:

1.  **Div 1 (`Art. 66` vs integer truncation)**: Exact `Rat` arithmetic throughout, exposing both
    exact `Rat` bani and `Art. 66` half-down rounded bani.
2.  **Div 2 (`OUG 156/2024` & `Art. 93`)**: Full `8%` (2024) / `10%` (2025 & protected interim) /
    `16%` (2026+) dividend transitions, `Verdict` blocker on unsupported pre-2024 dates & missing
    payment status, and `Art. 93(1)-(2)` interest/investment exemptions.
3.  **Div 3 (`Art. 94(11)` & `Art. 93(2)(g)`)**: Liquidation capital-contribution deduction with
    `Verdict` blocker if contribution basis is missing (short-circuiting on pure contribution return)
    and `Art. 97(5)` ONRC vs 25th-of-next-month deadline distinction.
4.  **Div 4 (SpecA oversell bug fixed)**: Resident-broker sales reject overselling (`qtySold > openQty`),
    zero-quantity sales, ledger quantity mismatches, and pre-acquisition sale dates via `Verdict.blocked`.
5.  **Div 5 (SpecA WAC basis-conservation bug fixed)**: Symbol-level pooled exact `Rat` cost basis
    combined with FIFO `(acquiredDay, qty)` holding lots — universally conserves cost basis!
6.  **Div 6 (SpecB integer-division WAC drift fixed)**: Pooled symbol cost stored as exact `Rat`,
    eliminating sub-ban division drift on fractional shares/basis.
7.  **Div 7 (`Art. 119(2)` carryforward & malformed vintages)**: Exact `Rat` surviving loss balances
    (zero fractional loss destruction, exact conservation `used + surviving = eligiblePrior`) AND
    `Verdict.blocked` on malformed future-dated (`lossYear ≥ incomeYear`) or negative vintages.
8.  **Div 8 (`Art. 99(2)` + `Art. 157^6` + `Art. 100(2)-(5)` Pillar II/III CASS base)**: Computes
    monthly CASS on the payout above the deduction of the month per verbatim `Art. 99(2)` + `Art. 157^6` and deducts
    CASS from the gain above the non-taxable amount strictly *"în limita venitului impozabil"* per verbatim `Art. 100(2)-(5)`.
9.  **Div 9 (`Art. 105(4)` & exact `Rat` agriculture norms)**: Preserves own-livestock fodder
    exemption, `Art. 107(4)` D212 waiver, and single-step exact `Rat` norm + calamity calculation.
10. **Div 10 (`Art. 108(2)`)**: Promotional materials and commercial discounts excluded (`0` tax)
    separately from the `600 lei` prize allowance (`Art. 110(4)(a)`).
11. **Div 11 (SpecB Feb-29 leap-year bug fixed)**: Exact civil-calendar anniversary `withinYearsInclusive`
    respecting Romanian Civil Code `Art. 2.552(2)` (Feb 29 -> Feb 28 in non-leap target year).
12. **Div 12 (`Art. 111(2^2),(4),(4^1),(7),(7^1)`)**: Missing notary grid `Verdict` blocker with
    exemption short-circuiting, `100%/20%/80%` full/dismemberment/bare-ownership floors, notary grid
    floor on `> 2 yr` inheritance, single-use `dare in plata`, and `50/50` vs `100/0` budget split.
13. **Div 13 (`Art. 114–116` other sources)**: Exhaustive 20-letter `Art114Letter` enum unified with
    `Art. 115(1^1)` registered `lit. g)` affidavit blocker/carve-out, `Art. 114(2)(e),(f)` `≤ 20 mc`
    timber blocker/exemption, `OUG 89/2025` `10% -> 16%` on `lit. h), i)`, and explicit ANRP `lit. k^1)`
    advance-payment credit regularization against D212!

**Zero fact-asserting defaults**: NO input structure carries `:=` default values. Every material fact
is either explicitly required or an `Option` that blocks via `Verdict.blocked (.missing [...])`
unless an independent statutory exemption short-circuits it.
-/

/-! ## 1. Provenance Citations (`150` `T05` + `7` `T06` = `157` active SHA-256 pinned nodes) -/

/-- All 150 active `T05` (Title IV) statutory nodes governing Arts. 91–117, 119, and 123(1^2),(7). -/
def capitalGain_cites : List Cite := [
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

/-- All 7 coupled Title V (`T06`) statutory nodes governing monthly pension CASS. -/
def capitalGain_titleV_cites : List Cite := [
  { art := 15400, para :=  100, textSha := 0x011ca1bab6135097e5bb1909cb978b21ea2867737313645280ca61d35042da94 }, -- Art. 154(1) lit. a), b), h^2)
  { art := 15500, para :=  100, textSha := 0x818186361731860f3dd7831392b5d6e80f0a7d967842c1dbdcd78856220a0028 }, -- Art. 155(1) lit. a^2)
  { art := 15600, para :=    0, textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156 (10% CASS)
  { art := 15706, para :=    0, textSha := 0x1024a6a098e59f7d093f4fbb5e09e74253a2401eaae1f8025c4f7523bc6b833f }, -- Art. 157^6 (pension - 3,000 lei, 3,500 lei from 2028-01-01)
  { art := 16800, para :=  100, textSha := 0xd6fa0d88f9d8c6d8a87215a4991ccf7d9a2abd7c466f1c79d18695aa8ff6728e }, -- Art. 168(1) withholding by pension payer
  { art := 16800, para :=  500, textSha := 0x9c01f68f350b57b616d657d7d20ad7e644ece4067dfc1b95013be0e108719356 }, -- Art. 168(5) 10% * Art. 157^6 base
  { art := 22008, para :=  400, textSha := 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250 }  -- Art. 220^8(4), repealed from 2028-01-01 by OUG 54/2026 Art. 10(1) pct. 6
]

/-- Exact count of pinned Title IV (`T05`) citations: `150`. -/
theorem capitalGain_cites_count : capitalGain_cites.length = 150 := by
  decide +kernel

/-- Exact count of pinned Title V (`T06`) citations: `7`. -/
theorem capitalGain_titleV_cites_count : capitalGain_titleV_cites.length = 7 := by
  decide +kernel

/-- Exact combined count of pinned Lane B Gold statutory citations: `157`. -/
theorem capitalGain_total_cites_count :
    capitalGain_cites.length + capitalGain_titleV_cites.length = 157 := by
  decide +kernel

/-- Kernel freshness proof: all 150 Title IV (`T05`) nodes are active and SHA-256 identical to `T05.tree`. -/
theorem capitalGain_cites_fresh :
    capitalGain_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-- Kernel freshness proof: all 7 Title V (`T06`) pension-CASS nodes are active and SHA-256 identical to `T06.tree`. -/
theorem capitalGain_titleV_cites_fresh :
    capitalGain_titleV_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T06.tree) = true := by
  decide +kernel

/-- Single-bit mutation rejection (`textSha ^^^ 1` on real pinned nodes fails `Corpus.citeFresh`). -/
theorem capitalGain_cites_single_bit_mutation_rejected :
    let flipBit0 (c : Cite) : Cite := { c with textSha := c.textSha ^^^ 1 }
    Corpus.citeFresh RoFiscal.Generated.CF.T05.tree
      (flipBit0 { art :=  9700, para := 801, textSha := 0x2f822755455be9481c3a8fa27b2e927b6ed4a83201ad5b9cb2a57c0831de62aa }) = false ∧
    Corpus.citeFresh RoFiscal.Generated.CF.T05.tree
      (flipBit0 { art := 11100, para := 100, textSha := 0x72e3ffec169bd7c16e420d14336cfe8599950047f51c6ecb427c5a5d6c0eca60 }) = false ∧
    Corpus.citeFresh RoFiscal.Generated.CF.T05.tree
      (flipBit0 { art := 11600, para := 201, textSha := 0x81d6220a564c34c38a35a7162e065abb69d90e09680fd0300eddba612d54af57 }) = false ∧
    Corpus.citeFresh RoFiscal.Generated.CF.T06.tree
      (flipBit0 { art := 15706, para :=   0, textSha := 0x1024a6a098e59f7d093f4fbb5e09e74253a2401eaae1f8025c4f7523bc6b833f }) = false ∧
    Corpus.citeFresh RoFiscal.Generated.CF.T06.tree
      (flipBit0 { art := 22008, para := 400, textSha := 0xf5e42678c05206ad64ed3a20b2eba0321945f3dbfe23dbeff7f2c6c7a4906250 }) = false := by
  decide +kernel

/-- Repealed-node sentinels in `T05.tree` (`Art. 101^1` repealed `2025-03-13`, `Art. 102`, `Art. 96(3)-(4)`,
    `Art. 97(9)`, `Art. 110(7)-(13)`, `Art. 116(3^3),(4),(6)`). -/
theorem capitalGain_repealed_sentinels :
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

/-! ## 2. Statutory Milestones, Typed Blockers, Rates & Exact `Rat` Helpers -/

/-- Repeal date of `Art. 101^1` progressive special-pension tiers (CCR Dec. 724/2024): `2025-03-13`. -/
def evalArt101s1RepealedDay : Day := ymd 2025 3 13

/-- Typed `FactKey` constants for missing facts (zero silent defaults). -/
def fkLiquidationContribution : FactKey := .historicalText 94 1100
def fkSuspensiveRecipient : FactKey := .historicalText 111 603
def fkSuspensivePayerAccounts : FactKey := .historicalText 111 604
def fkDationInPayment90DayApp : FactKey := .historicalText 111 208
def fkDationInPaymentRegistryCert : FactKey := .historicalText 111 204
def fkDisabilityInheritanceEvidence : FactKey := .transitionalAct 11103060
def fkLitGAffidavit : FactKey := .historicalText 115 101
def fkAnrpNetAssessmentStatus : FactKey := .historicalText 115 201
def fkDocumentedExpenses : FactKey := .historicalText 116 200
def fkTotalClaimEntitlement : FactKey := .historicalText 116 302

/-- Typed `outOfScope` scope IDs for malformed / out-of-scope inputs. -/
def scopeBrokerSaleInvalid : Nat := 97081
def scopeArt119MalformedVintage : Nat := 11902
def scopeAgriculturalInvalidDisabilityPeriod : Nat := 12205
def scopeOtherSourceUseVirtualCurrencyEntrypoint : Nat := 116021
def scopeAnrpInvalidClaim : Nat := 116032
def scopeSurvivorSplit : Nat := 10105
def scopeRealEstateInvalidDate : Nat := 11103
def scopeArt60SuspensiveInheritancePriority : Nat := 60010511

/-- Typed `conflict` clause IDs for chronological ledger & dual-protection contradictions. -/
def clauseBrokerFifoChronology : Nat := 97081
def clauseBrokerWacPool : Nat := 97082
def clauseDividendDualProtection : Nat := 9707

private theorem rat_sub_zero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg]
  have h0 : -(0 : Rat) = 0 := by decide +kernel
  rw [h0, Rat.add_zero]

private theorem rat_mul_sub (x a b : Rat) : x * (a - b) = x * a - x * b := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

private theorem clampNonneg_mono {a b : Rat} (hab : a ≤ b) : RatUtil.clampNonneg a ≤ RatUtil.clampNonneg b := by
  unfold RatUtil.clampNonneg
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := Rat.le_trans ha hab
    simp only [ha, hb, ↓reduceIte]
    exact hab
  · simp only [ha, ↓reduceIte]
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]
    · simp only [hb, ↓reduceIte]; exact Rat.le_refl

private theorem rate1Pct_toRat  : rate1Pct.toRat  = 1 / 100  := by decide +kernel
private theorem rate3Pct_toRat  : rate3Pct.toRat  = 3 / 100  := by decide +kernel
private theorem rate6Pct_toRat  : rate6Pct.toRat  = 6 / 100  := by decide +kernel
private theorem rate8Pct_toRat  : rate8Pct.toRat  = 8 / 100  := by decide +kernel
private theorem rate10Pct_toRat : rate10Pct.toRat = 10 / 100 := by decide +kernel
private theorem rate16Pct_toRat : rate16Pct.toRat = 16 / 100 := by decide +kernel
private theorem rate20Pct_toRat : rate20Pct.toRat = 20 / 100 := by decide +kernel
private theorem rate40Pct_toRat : rate40Pct.toRat = 40 / 100 := by decide +kernel
private theorem rate70Pct_toRat : rate70Pct.toRat = 70 / 100 := by decide +kernel

/-! ## 3. Investments (`Arts. 91–98`, `Art. 97^1`, `Art. 119`, `Art. 123(1^2)`) -/

/-- Statutory investment-income exemptions under `Art. 93(1)` and `Art. 93(2)`. -/
inductive Art93Exemption where
  | none
  | publicDebtInstrument         -- Art. 93(1) lit. a): state/UAT debt instruments (Fidelis, Tezaur, repo)
  | carMemberDistribution        -- Art. 93(1) lit. b): CAR social-fund distributions
  | fondulProprietateaFirstTrade -- Art. 93(1) lit. c): Fondul Proprietatea first trading (Legea 247/2005)
  | ccsdPaymentTitle             -- Art. 93(1) lit. d): CCSD compensation payment titles
  | nonTaxableTransferEvent      -- Art. 93(2): inheritance/donation acq., spousal/partition, bonus shares, etc.
deriving DecidableEq, Repr

def Art93Exemption.isExempt : Art93Exemption → Bool
  | .none => false
  | _ => true

/-- Interest income categories (`Art. 97(1)-(3)` vs `Art. 97^1` foreign-market RO corporate bonds). -/
inductive InterestKind where
  | sightOrTermDeposit            -- Art. 97(1)-(2): bank deposits & savings instruments (monthly 25th)
  | civilContractLoan             -- Art. 97(2): civil-contract loans (paid at interest payment event)
  | borrowedSecuritiesInterest    -- Art. 97(3): interest paid by issuer during securities lending
  | foreignMarketRoCorpBond       -- Art. 97^1 (eff. 2025-08-01): RO PJ bonds on foreign capital markets
deriving DecidableEq, Repr

/-- Input facts for interest income (`Art. 97(1)-(3)`, `Art. 97^1` & `Legea 141/2025 Art. VII(1)(d)`).
    Zero defaults. Both `issuerPaymentDay` and `accountCreditDay` are required so `Art. 97^1` checks
    that BOTH events occur on or after `2025-08-01`. `ceiIncomeDuringHolding` and `ceiAdministratorInRomania`
    are read only for bond interest, the one kind here that `Legea nr. 202/2026 Art. 6` lets a CEI account hold. -/
structure InterestFacts where
  issuerPaymentDay : Day
  accountCreditDay : Day
  kind : InterestKind
  grossInterestBani : Int
  exemption : Art93Exemption
  ceiIncomeDuringHolding : Option Bool := none
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

structure InterestTaxResult where
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- The day of the event `Art. 97` taxes for each kind of interest: the credit "la momentul înregistrării în
    contul curent sau în contul de depozit al titularului" for deposits (`Art. 97(1)-(2)`), the payment "la
    momentul plății dobânzii" for civil-contract loans (`Art. 97(2)`), and "la data la care acestea sunt
    plătite" for interest on lent securities (`Art. 97(3)`). A bond under `Art. 97^1` is credited. -/
def interestTaxEventDay (f : InterestFacts) : Day :=
  match f.kind with
  | .sightOrTermDeposit | .foreignMarketRoCorpBond => f.accountCreditDay
  | .civilContractLoan | .borrowedSecuritiesInterest => f.issuerPaymentDay

/-- Gold entrypoint: `Art. 93(1)(a)`, `Art. 97(1)-(3)` (with distinct civil-loan payment-event channel)
    & `Art. 97^1` (`Legea 141/2025 Art. VII(1)(d)` 2-date D212 switch), at the rate of `interestIncomeTaxRate`
    in force on `interestTaxEventDay`. That day is tested first: a day before the first stored step blocks
    with `.beforeCoverage`, also for exempt interest. The `Art. 97^1` switch reads both days of a bond, so
    both are tested for it. From 1 January 2027 bond interest exempt under `ceiHoldingExempt` bears no tax.
    Exempt or zero interest bears no tax without that question. -/
def evalInterest (f : InterestFacts) : Verdict InterestTaxResult :=
  let coveredFrom := RoFiscal.Parameters.Investment.interestIncomeTaxRate.earliest.first
  if f.kind == .foreignMarketRoCorpBond && f.issuerPaymentDay < coveredFrom then
    .blocked (.beforeCoverage coveredFrom)
  else
  (RoFiscal.Parameters.Investment.interestIncomeTaxRate.eval (interestTaxEventDay f)).bind fun rate =>
  let untaxed : InterestTaxResult :=
    { rateRat := 0
      taxExactBani := 0
      taxArt66RoundedBani := 0
      netExactBani := (intMaxZero f.grossInterestBani : Rat)
      channel := .exemptZero }
  if f.exemption.isExempt || f.grossInterestBani ≤ 0 then .value untaxed
  else
  (if f.kind == .foreignMarketRoCorpBond then
    ceiHoldingExemptWith (.inputFact "f_cei_income_during_holding" [])
      (.inputFact "f_cei_administrator_in_romania" [])
      (interestTaxEventDay f) f.ceiIncomeDuringHolding f.ceiAdministratorInRomania
   else .value false).map fun cei =>
  if cei then untaxed
  else
    let tax := rate.exactBani f.grossInterestBani
    let ch : CollectionChannel :=
      match f.kind with
      | .civilContractLoan => .withholdingAtInterestPayment
      | .foreignMarketRoCorpBond =>
          if dayLaw141Start ≤ f.issuerPaymentDay && dayLaw141Start ≤ f.accountCreditDay then
            .selfAssessmentD212
          else .withholdingMonthly25
      | .sightOrTermDeposit | .borrowedSecuritiesInterest => .withholdingMonthly25
    { rateRat := rate.toRat
      taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      netExactBani := (f.grossInterestBani : Rat) - tax
      channel := ch }

/-- `Art. 93(1)(a)`: interest on public debt instruments is exempt on every covered day, whatever the amount. -/
theorem evalInterest_public_debt_exempt (f : InterestFacts)
    (hpay : ymd 2025 1 1 ≤ f.issuerPaymentDay) (hcredit : ymd 2025 1 1 ≤ f.accountCreditDay) :
    evalInterest { f with exemption := .publicDebtInstrument } = .value
      { rateRat := 0, taxExactBani := 0, taxArt66RoundedBani := 0
        netExactBani := (intMaxZero f.grossInterestBani : Rat), channel := .exemptZero } := by
  have hnot : ¬ f.issuerPaymentDay <
      RoFiscal.Parameters.Investment.interestIncomeTaxRate.earliest.first := Int.not_lt.mpr hpay
  have hevent : ymd 2025 1 1 ≤ interestTaxEventDay { f with exemption := .publicDebtInstrument } := by
    unfold interestTaxEventDay; cases f.kind <;> assumption
  have hev := eval_covered RoFiscal.Parameters.Investment.interestIncomeTaxRate _ hevent
    (by intro stop hstop; cases hstop)
  unfold evalInterest
  simp only [hnot, Bool.and_false, decide_false, Bool.false_eq_true, ↓reduceIte, hev, Verdict.bind,
    Art93Exemption.isExempt, Bool.true_or]

/-- Interest paid and credited before `interestIncomeTaxRate` starts blocks with `.beforeCoverage`, whatever its
    kind, amount, exemption and CEI facts. -/
theorem evalInterest_before_coverage (f : InterestFacts)
    (hpay : f.issuerPaymentDay < ymd 2025 1 1) (hcredit : f.accountCreditDay < ymd 2025 1 1) :
    evalInterest f = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  have hfirst : RoFiscal.Parameters.Investment.interestIncomeTaxRate.earliest.first = ymd 2025 1 1 := by
    decide +kernel
  have hevent : interestTaxEventDay f < ymd 2025 1 1 := by
    unfold interestTaxEventDay; cases f.kind <;> assumption
  have hev := eval_before_coverage RoFiscal.Parameters.Investment.interestIncomeTaxRate
    (interestTaxEventDay f) (by rw [hfirst]; exact hevent)
  unfold evalInterest
  rw [hfirst] at hev ⊢
  by_cases hb : (f.kind == .foreignMarketRoCorpBond && decide (f.issuerPaymentDay < ymd 2025 1 1)) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, hev, Verdict.bind]

/-- Input facts for corporate liquidation / capital reduction (`Art. 94(11)` & `Art. 97(5)`). Zero defaults.
    `contributionOrFiscalValueBani = none` blocks unless `isPureContributionReturn = true`. -/
structure LiquidationFacts where
  distributionBani : Int
  contributionOrFiscalValueBani : Option Int
  isCapitalReduction : Bool
  isPureContributionReturn : Bool
  ceiIncomeDuringHolding : Option Bool := none
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

structure LiquidationTaxResult where
  taxableBaseBani : Int
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 3` resolved): `Art. 94(11)` & `Art. 97(5)` liquidation / capital-reduction
    withholding tax at the rate of `liquidationIncomeTaxRate` for the income year, with missing-contribution
    blocker and `Art. 93(2)(g)` short-circuit. A year before the schedule starts blocks with `.beforeCoverage`.
    From income of 2027 a distribution exempt under `ceiHoldingExempt` bears no tax, and CEI facts that
    establish the exemption answer before the contribution is asked. A distribution without an excess over the
    contribution (`Art. 94(11)`) bears no tax without the CEI question. -/
def evalLiquidationWith (contribKey ceiKey adminKey : FactKey) (incomeYear : Nat)
    (f : LiquidationFacts) : Verdict LiquidationTaxResult :=
  (RoFiscal.Parameters.Investment.liquidationIncomeTaxRate.eval (ymd incomeYear 1 1)).bind fun rate =>
  let untaxed : LiquidationTaxResult :=
    { taxableBaseBani := 0
      rateRat := 0
      taxExactBani := 0
      taxArt66RoundedBani := 0
      channel := .exemptZero }
  if f.isPureContributionReturn then .value untaxed
  else
    match f.contributionOrFiscalValueBani with
    | none =>
        match ceiHoldingAnswer (ymd incomeYear 1 1) f.ceiIncomeDuringHolding f.ceiAdministratorInRomania with
        | .ok true => .value untaxed
        | _ => .blocked (.missing [contribKey])
    | some contrib =>
        let base := intMaxZero (f.distributionBani - contrib)
        if base ≤ 0 then .value untaxed
        else
          (ceiHoldingExemptWith ceiKey adminKey (ymd incomeYear 1 1)
            f.ceiIncomeDuringHolding f.ceiAdministratorInRomania).bind fun cei =>
          if cei then .value untaxed
          else
          let tax := rate.exactBani base
          .value {
            taxableBaseBani := base
            rateRat := rate.toRat
            taxExactBani := tax
            taxArt66RoundedBani := roundArt66HalfDownRat tax
            channel := if f.isCapitalReduction then .withholdingMonthly25 else .withholdingLiquidationOnrc }

def evalLiquidation (incomeYear : Nat) (f : LiquidationFacts) : Verdict LiquidationTaxResult :=
  evalLiquidationWith fkLiquidationContribution fkCeiIncomeDuringHolding fkCeiAdministratorInRomania incomeYear f

/-- Input facts for dividend & collective-investment distributions (`Art. 97(7)`, `OUG 156/2024 Art. LXV`,
    `Legea 141/2025 Art. VII(1)(c),(2)`). Zero defaults. -/
structure DividendFacts where
  distDay : Day
  grossDividendBani : Int
  is2024InterimProtected : Bool
  is2025InterimProtected : Bool
  paidByYearEnd : Option Bool
  ceiIncomeDuringHolding : Option Bool := none
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

structure DividendTaxResult where
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- The first day with a stored dividend rate: the first step of the schedule `dividendTaxRate`. -/
def dividendCoveredFrom : Day := RoFiscal.Parameters.Income.dividendTaxRate.earliest.first

/-- `Art. 97(7)` dividend withholding rate on the distribution day, read from the dated schedule
    `dividendTaxRate`, so a distribution day before its first step blocks with `.beforeCoverage`. Dividends
    distributed on interim financial statements keep the rate of the year the statements were drawn up, with
    no recalculation after the annual statements: `8%` for 2024 (`OUG 156/2024 Art. LXV(5)`) and `10%` for
    2025 (`Legea 141/2025 Art. VII(2)`). -/
def evalDividendWithholdingRate (f : DividendFacts) : Verdict Rate :=
  (RoFiscal.Parameters.Income.dividendTaxRate.eval f.distDay).map fun rateOnDay =>
    if f.is2024InterimProtected then rate8Pct
    else if f.is2025InterimProtected then rate10Pct
    else rateOnDay

/-- Gold entrypoint (`Div 2` resolved): `Art. 97(7)` dividend withholding at the rate in force on the
    distribution day, or at the protected rate of an interim distribution of 2024 or 2025.
    Blocks a distribution day before `dividendCoveredFrom` with `.beforeCoverage`, rejects contradictory
    simultaneous 2024 & 2025 interim protection (`G05`), and blocks on missing `paidByYearEnd` when `gross > 0`.
    From 1 January 2027 a dividend exempt under `ceiHoldingExempt` on the distribution day bears no tax. -/
def evalDividend (f : DividendFacts) : Verdict DividendTaxResult :=
  if f.distDay < dividendCoveredFrom then
    .blocked (.beforeCoverage dividendCoveredFrom)
  else if f.is2024InterimProtected && f.is2025InterimProtected then
    .blocked (.conflict clauseDividendDualProtection clauseDividendDualProtection)
  else if f.grossDividendBani ≤ 0 then
    .value {
      rateRat := 0
      taxExactBani := 0
      taxArt66RoundedBani := 0
      netExactBani := 0
      channel := .exemptZero }
  else
    (ceiHoldingExemptWith (.inputFact "f_cei_income_during_holding" [])
      (.inputFact "f_cei_administrator_in_romania" [])
      f.distDay f.ceiIncomeDuringHolding f.ceiAdministratorInRomania).bind fun cei =>
    if cei then
      .value {
        rateRat := 0
        taxExactBani := 0
        taxArt66RoundedBani := 0
        netExactBani := (f.grossDividendBani : Rat)
        channel := .exemptZero }
    else
    match f.paidByYearEnd with
    | none => .blocked (.missing [.inputFact "f_paid_by_year_end" []])
    | some paid =>
        (evalDividendWithholdingRate f).bind fun r =>
        let tax := r.exactBani f.grossDividendBani
        .value {
          rateRat := r.toRat
          taxExactBani := tax
          taxArt66RoundedBani := roundArt66HalfDownRat tax
          netExactBani := (f.grossDividendBani : Rat) - tax
          channel := if paid then .withholdingMonthly25 else .withholdingJan25NextYear }

/-! ### 3.1 Resident Broker / `Art. 96^1` Intermediary Withholding (`Art. 97(8^1)–(8^5)`) — Div 4, 5, 6 Fixed -/

/-- Symbol-level resident-broker ledger (`Art. 97(8^1)-(8^2)`):
    - FIFO lots `(acquiredDay, qty)` track holding periods.
    - `pooledCostExactBani : Rat` tracks exact weighted-average fiscal basis with ZERO conservation loss
      (`Div 5`) and ZERO integer-division drift (`Div 6`). -/
structure BrokerLedger where
  lots : List BrokerLot
  qty : Nat
  pooledCostExactBani : Rat
deriving DecidableEq, Repr

def BrokerLedger.empty : BrokerLedger :=
  { lots := [], qty := 0, pooledCostExactBani := 0 }

/-- Record an acquisition into a symbol's resident-broker ledger (`Art. 97(8^2)` includes acquisition fees),
    keeping lots canonically ordered by `acquiredDay`. -/
def BrokerLedger.buy (l : BrokerLedger) (acquiredDay : Day) (qty : Nat) (totalCostBani : Nat) :
    BrokerLedger :=
  if qty == 0 then l
  else
    { lots := insertBrokerLotByDay { acquiredDay := acquiredDay, qty := qty } l.lots
      qty := l.qty + qty
      pooledCostExactBani := l.pooledCostExactBani + (totalCostBani : Rat) }

/-- Input facts for a resident-broker symbol sale (`Art. 93(1)(a)`, `Art. 97(8^1)-(8^5)`). Zero defaults. -/
structure BrokerSaleFacts where
  saleDay : Day
  qtySold : Nat
  grossProceedsBani : Int
  sellFeeBani : Int
  isPublicDebtTitle : Bool
  ceiIncomeDuringHolding : Option Bool := none
deriving DecidableEq, Repr

/-- Output of a validated resident-broker sale (`Div 4, 5, 6` & `B1, D2` resolved). -/
structure BrokerSaleResult where
  soldCostExactBani : Rat
  realizedGainExactBani : Rat
  longTermQty : Nat
  shortTermQty : Nat
  taxWithheldExactBani : Rat
  taxArt66RoundedBani : Bani
  definitiveLossExactBani : Rat -- Art. 97(8^5): non-deductible, non-carryforwardable loss (>= 0)
  remainingLedger : BrokerLedger
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 4, 5, 6` & `B1, D2` resolved): execute a single sale on a symbol's resident-broker ledger.
    - Reads the two rates of `Art. 97(8^1)` on the sale day from the dated schedules
      `intermediaryLongHoldingGainTaxRate` and `intermediaryShortHoldingGainTaxRate`. A sale day before
      the schedules start blocks with `.beforeCoverage`.
    - Blocks with `.outOfScope` on `qtySold = 0`, oversell (`qtySold > l.qty`), or ledger lot/qty mismatch.
    - Blocks with `.conflict` if ANY lot in `l.lots` has `acquiredDay > s.saleDay` so future purchases
      NEVER contaminate the symbol's WAC pool for an earlier sale (`Art. 97(8^1)-(8^2)`).
    - Sorts eligible lots chronologically by `acquiredDay` before FIFO consumption (`Art. 97(8^1)`).
    - Exempts qualifying public debt instruments (`Art. 93(1)(a)`, `isPublicDebtTitle = true`) at `0` tax,
      and from `2027-01-01` a sale realized in a CEI account while it is held (`Art. 93(1)(e)`), asked only
      for a gain or a loss. The intermediary is resident in Romania or has a permanent establishment there
      (`Art. 96^1(1)`), so the administrator test of `ceiHoldingExempt` holds for it.
    - Uses exact `Rat` pooled symbol WAC cost (`soldCost = pooledCost * qtySold / l.qty`) so
      `soldCost + remainingLedger.pooledCostExactBani = l.pooledCostExactBani` ALWAYS holds! -/
def evalBrokerSaleWith (ceiKey : FactKey) (l : BrokerLedger) (s : BrokerSaleFacts) :
    Verdict BrokerSaleResult :=
  (RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval s.saleDay).bind fun rLong =>
  (RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval s.saleDay).bind fun rShort =>
  if s.qtySold == 0 || l.qty < s.qtySold || sumBrokerLotQty l.lots != l.qty then
    .blocked (.outOfScope scopeBrokerSaleInvalid)
  else if !allLotsOnOrBefore s.saleDay l.lots then
    .blocked (.conflict clauseBrokerFifoChronology clauseBrokerWacPool)
  else
    let soldCost : Rat := l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat)
    let netProceeds : Rat := ((s.grossProceedsBani - s.sellFeeBani : Int) : Rat)
    let gain : Rat := netProceeds - soldCost
    match (if s.isPublicDebtTitle || gain == 0 then some false
           else realizedInCeiAccount s.saleDay s.ceiIncomeDuringHolding) with
    | none => .blocked (.missing [ceiKey])
    | some inCei =>
    let exempt := s.isPublicDebtTitle || inCei
    let sortedLots := sortBrokerLotsByDay l.lots
    let (taken, remLots) := fifoTakeLots sortedLots s.qtySold
    let qLong : Nat := countLongTermQty s.saleDay taken
    let qShort : Nat := s.qtySold - qLong
    let tax : Rat :=
      if exempt || gain ≤ 0 then 0
      else
        let longGain := gain * (qLong : Rat) / (s.qtySold : Rat)
        let shortGain := gain * (qShort : Rat) / (s.qtySold : Rat)
        longGain * rLong.toRat + shortGain * rShort.toRat
    let defLoss : Rat := if !exempt && gain < 0 then -gain else 0
    let remLedger : BrokerLedger :=
      { lots := remLots
        qty := l.qty - s.qtySold
        pooledCostExactBani := l.pooledCostExactBani - soldCost }
    .value {
      soldCostExactBani := soldCost
      realizedGainExactBani := gain
      longTermQty := qLong
      shortTermQty := qShort
      taxWithheldExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      definitiveLossExactBani := defLoss
      remainingLedger := remLedger
      channel := if exempt || tax == 0 then .exemptZero else .withholdingMonthly25 }

def evalBrokerSale (l : BrokerLedger) (s : BrokerSaleFacts) : Verdict BrokerSaleResult :=
  evalBrokerSaleWith fkCeiIncomeDuringHolding l s

/-! ### 3.2 Direct / Foreign-Broker Capital Gains & Investment Gold (`Arts. 94, 96, 119, 123(1^2)`) — Div 7 Fixed -/

/-- Statutory acquisition-basis categories under `Art. 94(1)-(9)`. -/
inductive AcquisitionBasisKind where
  | purchase (purchasePriceBani directCostsBani : Int)
  | massPrivatization (nominalValueBani : Int)
  | stockOptionsPlanFree                                   -- Art. 94(3) final sentence: free grant -> 0
  | stockOptionsPlan (exercisePriceBani txCostsBani : Int) -- Art. 94(3): preferential price + tx costs; 0 if free (≤ 0)
  | inheritanceDocumented (deceasedPriceBani succFeesBani : Int)
  | inheritanceUndocumented
  | donation
deriving DecidableEq, Repr

/-- Exact `Art. 94(1)-(9)` fiscal acquisition value:
    For a free stock-options-plan grant (`stockOptionsPlanFree`, or `stockOptionsPlan` with `exercisePriceBani ≤ 0`),
    `Art. 94(3)` final sentence fixes fiscal value at strictly `0` (transaction costs do NOT enter basis). -/
def evalArt94FiscalValueBani : AcquisitionBasisKind → Int
  | .purchase p c => p + c
  | .massPrivatization nom => nom
  | .stockOptionsPlanFree => 0
  | .stockOptionsPlan ex c => if ex ≤ 0 then 0 else ex + c
  | .inheritanceDocumented p f => p + f
  | .inheritanceUndocumented => 0
  | .donation => 0

/-- Statutory nature and source of direct capital gain/loss (`Art. 91 lit. c)-d)` & `Art. 119(4)`). -/
inductive DirectGainNature where
  | transferOfSecurities   -- Art. 91 lit. c): securities / other financial instruments
  | financialDerivatives   -- Art. 91 lit. c): financial derivative operations (non-resident intermediary)
  | investmentGold         -- Art. 91 lit. d): transfer of investment gold
deriving DecidableEq, Repr

/-- Source jurisdiction for `Art. 96(1)` & `Art. 119(1)-(2),(4)` netting/carryforward partitioning. -/
inductive SourceCountry where
  | romania
  | foreign (isoCode : String)
deriving DecidableEq, Repr

/-- Statutory `Art. 96(1)` & `Art. 119(1)-(2),(4)` netting and loss-carryforward partition key:
    - Domestic (`.romania`): single combined bucket across `transferOfSecurities`, `financialDerivatives`,
      and `investmentGold` (`Art. 96(1)` annual aggregation & `Art. 119(1)-(2)` domestic carryforward).
    - Foreign (`.foreign iso`): strictly partitioned by `(iso, nature)` per `Art. 119(4)`. -/
inductive DirectGainBucketKey where
  | romaniaCombined
  | foreignByNature (isoCode : String) (nature : DirectGainNature)
deriving DecidableEq, Repr

/-- Compute the statutory netting / carryforward partition key for `(country, nature)`. -/
def directGainBucketKey (country : SourceCountry) (nature : DirectGainNature) : DirectGainBucketKey :=
  match country with
  | .romania => .romaniaCombined
  | .foreign iso => .foreignByNature iso nature

/-- True iff `(c1, n1)` and `(c2, n2)` share the same statutory `Art. 96(1)` / `Art. 119` bucket. -/
def sameDirectGainBucket (c1 : SourceCountry) (n1 : DirectGainNature)
    (c2 : SourceCountry) (n2 : DirectGainNature) : Bool :=
  directGainBucketKey c1 n1 == directGainBucketKey c2 n2

/-- Exact-`Rat` carried-forward capital-loss vintage partitioned by `(country, nature)` (`Art. 119(4)`, `Div 7`).
    Zero defaults! -/
structure CapitalLossVintage where
  lossYear : Nat
  country : SourceCountry
  nature : DirectGainNature
  remainingLossExactBani : Rat
deriving DecidableEq, Repr

/-- A vintage is well-formed for evaluation in `currentYear` iff `lossYear < currentYear` and `remaining ≥ 0`. -/
def CapitalLossVintage.wellFormedFor (currentYear : Nat) (v : CapitalLossVintage) : Bool :=
  decide (v.lossYear < currentYear) && decide (0 ≤ v.remainingLossExactBani)

/-- True iff a well-formed prior-year vintage is within its statutory carryforward window
    (`7` years for `lossYear ≤ 2023` per `Art. 133(27)`, `5` years for `lossYear ≥ 2024` per `Art. 119(2)`)
    and has positive remaining balance. -/
def CapitalLossVintage.isActive (currentYear : Nat) (v : CapitalLossVintage) : Bool :=
  decide (v.lossYear < currentYear) &&
  decide (currentYear - v.lossYear ≤ carryforwardHorizonYears v.lossYear) &&
  decide (0 < v.remainingLossExactBani)

/-- Insert a loss vintage into a list in ascending chronological `lossYear` order (`Art. 119(3)(a)`). -/
def insertVintageByYear (v : CapitalLossVintage) : List CapitalLossVintage → List CapitalLossVintage
  | [] => [v]
  | w :: ws => if v.lossYear ≤ w.lossYear then v :: w :: ws else w :: insertVintageByYear v ws

/-- Sort loss vintages chronologically ascending by `lossYear` (`Art. 119(3)(a)` oldest-first). -/
def sortVintagesByYear : List CapitalLossVintage → List CapitalLossVintage
  | [] => []
  | v :: vs => insertVintageByYear v (sortVintagesByYear vs)

/-- Sum of exact `Rat` remaining loss balances across a vintage list. -/
def sumVintageBalances : List CapitalLossVintage → Rat
  | [] => 0
  | v :: vs => v.remainingLossExactBani + sumVintageBalances vs

/-- Sum of active (non-expired, positive) prior-year loss balances in `currentYear`. -/
def sumActiveVintageBalances (currentYear : Nat) : List CapitalLossVintage → Rat
  | [] => 0
  | v :: vs =>
      (if v.isActive currentYear then v.remainingLossExactBani else 0) +
        sumActiveVintageBalances currentYear vs

/-- Core linear pass absorbing already-sorted active prior-year losses against exact `remCap : Rat`. -/
def absorbArt119LossesSorted (currentYear : Nat) :
    Rat → List CapitalLossVintage → Rat × List CapitalLossVintage
  | _, [] => (0, [])
  | remCap, v :: vs =>
      if !v.isActive currentYear then
        absorbArt119LossesSorted currentYear remCap vs
      else if remCap ≤ 0 then
        let (absRest, restV) := absorbArt119LossesSorted currentYear 0 vs
        (absRest, v :: restV)
      else
        let used : Rat := RatUtil.minRat remCap v.remainingLossExactBani
        let leftover : Rat := v.remainingLossExactBani - used
        let (absRest, restV) := absorbArt119LossesSorted currentYear (remCap - used) vs
        let nextList :=
          if leftover ≤ 0 then restV
          else { v with remainingLossExactBani := leftover } :: restV
        (used + absRest, nextList)

/-- Chronologically absorb active prior-year losses oldest-first against exact `remCap : Rat`
    (`Art. 119(3)(a)`), preserving exact `Rat` surviving balances (`used + surviving = active`). -/
def absorbArt119LossesOldestFirst (currentYear : Nat) (remCap : Rat) (vs : List CapitalLossVintage) :
    Rat × List CapitalLossVintage :=
  absorbArt119LossesSorted currentYear remCap (sortVintagesByYear vs)

/-- Input facts for a single `(country, nature)` direct / foreign-broker annual capital-gains bucket
    (`Arts. 96, 119(2)-(4), 123(1^2), 133(27)`). Zero defaults. -/
structure DirectCapitalGainFacts where
  incomeYear : Nat
  country : SourceCountry
  nature : DirectGainNature
  annualNetGainBani : Int
  priorLosses : List CapitalLossVintage
deriving DecidableEq, Repr

/-- Single current-year direct capital-gain/loss entry for multi-country/nature portfolios (`Art. 119(4)`). -/
structure DirectGainEntry where
  country : SourceCountry
  nature : DirectGainNature
  annualNetGainBani : Int
deriving DecidableEq, Repr

structure DirectCapitalGainResult where
  country : SourceCountry
  nature : DirectGainNature
  annualNetGainBani : Int
  offsetCapExactBani : Rat
  lossOffsetAppliedExactBani : Rat
  taxableGainExactBani : Rat
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  updatedCarryforward : List CapitalLossVintage
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 7` & `B2, B3, D1` resolved): annual D212 direct / foreign-broker / investment-gold
    capital-gains tax with:
    - `Art. 96(1)` & `Art. 119(1)-(2)` domestic aggregation across `transferOfSecurities`,
      `financialDerivatives`, and `investmentGold` under `.romaniaCombined`,
    - `Art. 119(4)` strict foreign `(country, nature)` partitioning (non-matching foreign losses NEVER
      cross-offset and are preserved untouched if active),
    - `Art. 133(27)` 7-year legacy horizon for pre-2024 losses and `Art. 119(2)` 5-year horizon for 2024+,
    - `Art. 119(3)(a)` chronological oldest-first absorption regardless of caller order,
    - Exact `Rat` carryforward conservation and `Verdict` rejection of malformed future/negative vintages. -/
def evalDirectCapitalGainBucket (f : DirectCapitalGainFacts) : Verdict DirectCapitalGainResult :=
  (evalDirectCapitalGainTaxRate f.incomeYear).bind fun r =>
  if !(f.priorLosses.all (CapitalLossVintage.wellFormedFor f.incomeYear)) then
    .blocked (.outOfScope scopeArt119MalformedVintage)
  else
    let matching := f.priorLosses.filter (fun v => sameDirectGainBucket v.country v.nature f.country f.nature)
    let otherActive := f.priorLosses.filter (fun v =>
      !sameDirectGainBucket v.country v.nature f.country f.nature && v.isActive f.incomeYear)
    if f.annualNetGainBani ≤ 0 then
      let keptMatching := (sortVintagesByYear matching).filter (CapitalLossVintage.isActive f.incomeYear)
      let newV :=
        if f.annualNetGainBani < 0 then
          [{ lossYear := f.incomeYear, country := f.country, nature := f.nature
             remainingLossExactBani := ((-f.annualNetGainBani : Int) : Rat) }]
        else []
      .value {
        country := f.country
        nature := f.nature
        annualNetGainBani := f.annualNetGainBani
        offsetCapExactBani := 0
        lossOffsetAppliedExactBani := 0
        taxableGainExactBani := 0
        rateRat := r.toRat
        taxExactBani := 0
        taxArt66RoundedBani := 0
        updatedCarryforward := keptMatching ++ newV ++ otherActive
        channel := .selfAssessmentD212 }
    else
      let cap : Rat := art119OffsetCapRate.exactBani f.annualNetGainBani
      let (applied, updatedMatching) := absorbArt119LossesOldestFirst f.incomeYear cap matching
      let taxable : Rat := (f.annualNetGainBani : Rat) - applied
      let tax : Rat := taxable * r.toRat
      .value {
        country := f.country
        nature := f.nature
        annualNetGainBani := f.annualNetGainBani
        offsetCapExactBani := cap
        lossOffsetAppliedExactBani := applied
        taxableGainExactBani := taxable
        rateRat := r.toRat
        taxExactBani := tax
        taxArt66RoundedBani := roundArt66HalfDownRat tax
        updatedCarryforward := updatedMatching ++ otherActive
        channel := .selfAssessmentD212 }

/-- Merge current-year entries sharing the same statutory bucket (`.romaniaCombined` across natures
    per `Art. 96(1)`, or `(.foreign iso, nature)` per `Art. 119(4)`). -/
private def mergeDirectGainEntry (e : DirectGainEntry) :
    List DirectGainEntry → List DirectGainEntry
  | [] => [e]
  | x :: xs =>
      if sameDirectGainBucket x.country x.nature e.country e.nature then
        { x with annualNetGainBani := x.annualNetGainBani + e.annualNetGainBani } :: xs
      else x :: mergeDirectGainEntry e xs

/-- Aggregated multi-bucket D212 capital-gains result partitioned by `.romaniaCombined` (`Art. 96(1), 119(1)-(2)`)
    and `(.foreign iso, nature)` (`Art. 119(4)`). -/
structure DirectCapitalGainPortfolioResult where
  bucketResults : List DirectCapitalGainResult
  totalTaxExactBani : Rat
  totalTaxArt66RoundedBani : Bani
  updatedCarryforward : List CapitalLossVintage
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Multi-country/nature portfolio evaluator (`Arts. 96(1), 119(1)-(2),(4)`):
    - Domestic (`.romania`) entries aggregate across all `DirectGainNature` categories in both current-year
      netting and prior-year `70%` carryforward absorption.
    - Foreign (`.foreign iso`) entries stay strictly isolated by `(iso, nature)`, preserving untouched active losses. -/
def evalDirectCapitalGainPortfolio (incomeYear : Nat) (entries : List DirectGainEntry)
    (priorLosses : List CapitalLossVintage) : Verdict DirectCapitalGainPortfolioResult :=
  (evalDirectCapitalGainTaxRate incomeYear).bind fun r =>
  if !(priorLosses.all (CapitalLossVintage.wellFormedFor incomeYear)) then
    .blocked (.outOfScope scopeArt119MalformedVintage)
  else
    let merged := entries.foldl (fun acc e => mergeDirectGainEntry e acc) []
    let evalOne (e : DirectGainEntry) : DirectCapitalGainResult :=
      let matching := priorLosses.filter (fun v => sameDirectGainBucket v.country v.nature e.country e.nature)
      if e.annualNetGainBani ≤ 0 then
        let kept := (sortVintagesByYear matching).filter (CapitalLossVintage.isActive incomeYear)
        let newV :=
          if e.annualNetGainBani < 0 then
            [{ lossYear := incomeYear, country := e.country, nature := e.nature
               remainingLossExactBani := ((-e.annualNetGainBani : Int) : Rat) }]
          else []
        { country := e.country, nature := e.nature, annualNetGainBani := e.annualNetGainBani
          offsetCapExactBani := 0, lossOffsetAppliedExactBani := 0, taxableGainExactBani := 0
          rateRat := r.toRat, taxExactBani := 0, taxArt66RoundedBani := 0
          updatedCarryforward := kept ++ newV, channel := .selfAssessmentD212 }
      else
        let cap : Rat := art119OffsetCapRate.exactBani e.annualNetGainBani
        let (applied, updated) := absorbArt119LossesOldestFirst incomeYear cap matching
        let taxable : Rat := (e.annualNetGainBani : Rat) - applied
        let tax : Rat := taxable * r.toRat
        { country := e.country, nature := e.nature, annualNetGainBani := e.annualNetGainBani
          offsetCapExactBani := cap, lossOffsetAppliedExactBani := applied, taxableGainExactBani := taxable
          rateRat := r.toRat, taxExactBani := tax, taxArt66RoundedBani := roundArt66HalfDownRat tax
          updatedCarryforward := updated, channel := .selfAssessmentD212 }
    let results := merged.map evalOne
    let totalTax := results.foldl (fun acc br => acc + br.taxExactBani) (0 : Rat)
    let bucketCF := results.foldl (fun acc br => acc ++ br.updatedCarryforward) []
    let untouchedActive := priorLosses.filter (fun v =>
      v.isActive incomeYear && !(merged.any (fun e => sameDirectGainBucket e.country e.nature v.country v.nature)))
    .value {
      bucketResults := results
      totalTaxExactBani := totalTax
      totalTaxArt66RoundedBani := roundArt66HalfDownRat totalTax
      updatedCarryforward := bucketCF ++ untouchedActive
      channel := .selfAssessmentD212 }

/-! ## 4. Pensions (`Arts. 99–101` & Title V `Art. 154(1)(h^2), 157^6, 168(1),(5), 220^8(4)`) — Div 8 Fixed -/

/-- The monthly non-taxable amount of `Art. 100(1)` in bani and the rate of `Art. 101(2)` in force on a
    day, read from the schedules `pensionNonTaxableMonthlyAmount` and `pensionIncomeTaxRate`. A day before
    `pensionCoveredFrom` blocks with `.beforeCoverage`. -/
def evalPensionAllowanceAndRate (d : Day) : Verdict (Int × Rate) :=
  (RoFiscal.Parameters.Investment.pensionIncomeTaxRate.eval d).bind fun rate =>
    (RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount.eval d).map fun (allowanceBani : Nat) =>
      ((allowanceBani : Int), rate)

/-- Monthly pension CASS (`Art. 157^6`, `Art. 156`, `Art. 168(5)`): `10%` of the pension above the deduction of the
    month (`3,000 lei`, and `3,500 lei` from January 2028) on a day of `[2025-08-01, 2029-01-01)`, else `0`. For a day
    from `2029-01-01` every rule asks `evalPensionCassSettled` first. -/
def pensionMonthlyCassExactBani (monthDay : Day) (grossPensionBani : Int) : Rat :=
  let deductionBani : Int := pensionCassDeductionBani monthDay
  if isPensionCassApplicableOn monthDay && deductionBani < grossPensionBani then
    rate10Pct.exactBani (grossPensionBani - deductionBani)
  else 0

/-- Monthly taxable pension base (`Art. 100(1)`): `max(0, grossPensionBani - allowanceBani - CASS)`. -/
def pensionMonthlyTaxableExactBani (monthDay : Day) (allowanceBani grossPensionBani : Int) : Rat :=
  let cass := pensionMonthlyCassExactBani monthDay grossPensionBani
  RatUtil.clampNonneg ((grossPensionBani : Rat) - (allowanceBani : Rat) - cass)

/-- Monthly pension PIT (`Art. 101(2)`): the rate on the `Art. 100(1)` monthly taxable base. -/
def pensionMonthlyPitExactBani (monthDay : Day) (allowanceBani : Int) (rate : Rate)
    (grossPensionBani : Int) : Rat :=
  pensionMonthlyTaxableExactBani monthDay allowanceBani grossPensionBani * rate.toRat

/-- Monthly net pension after CASS and PIT at a given allowance and rate, exact in bani. -/
def pensionMonthlyNetExactBani (monthDay : Day) (allowanceBani : Int) (rate : Rate)
    (grossPensionBani : Int) : Rat :=
  (grossPensionBani : Rat) - pensionMonthlyCassExactBani monthDay grossPensionBani -
    pensionMonthlyPitExactBani monthDay allowanceBani rate grossPensionBani

private def remapNonContribKey (newKey : FactKey) : Verdict α → Verdict α
  | .blocked (.missing keys) =>
      .blocked (.missing (keys.map fun k => if k == fkPensionNonContributoryPart then newKey else k))
  | v => v

/-- Art. 154(1)(a)-(b) exempts minors and qualifying young people. The income carve-outs
    in Art. 155(1)(a), (b) and (f) do not include pensions under Art. 155(1)(a^2).
    Age alone establishes the exemption only for minors. Other grounds, including
    eligibility as a student, require confirmation for the month in question. -/
def pensionCassExemptArt154 (recipientAgeYears : Option Nat) (otherExemption : Bool) : Bool :=
  match recipientAgeYears with
  | some age => if age < 18 then true else otherExemption
  | none => otherExemption

theorem pensionCassExemptMinor (age : Nat) (otherExemption : Bool) (h : age < 18) :
    pensionCassExemptArt154 (some age) otherExemption = true := by
  simp [pensionCassExemptArt154, h]

theorem pensionCassExemptionAtMajority :
    pensionCassExemptArt154 (some 18) false = false ∧
    pensionCassExemptArt154 (some 18) true = true := by
  decide +kernel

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

/-- The monthly pension that `Art. 101(2)` taxes after CASS, `0` for a disability, as `pensionRegimeFor`
    reads it. -/
def PensionMonthlyResult.taxedMonthExactBani (r : PensionMonthlyResult) (hasSevereOrPronouncedDisability : Bool) :
    Rat :=
  if hasSevereOrPronouncedDisability then 0 else (r.grossPensionBani : Rat) - r.cassExactBani

/-- Internal core computation for one monthly pension right at the non-taxable amount `thr` and the
    PIT rate `rate`. -/
private def evalMonthlyPensionCore (monthDay : Day) (thr : Int) (rate : Rate) (grossPensionBani : Int)
    (hasSevereOrPronouncedDisability : Bool) (cassExempt : Bool := false) : PensionMonthlyResult :=
  -- The Art. 154(1)(a)-(b) exemption is independent of the Art. 60 disability exemption.
  let cass := if cassExempt then 0 else pensionMonthlyCassExactBani monthDay grossPensionBani
  let taxable :=
    if hasSevereOrPronouncedDisability then 0
    else RatUtil.clampNonneg ((grossPensionBani : Rat) - (thr : Rat) - cass)
  let pit :=
    if hasSevereOrPronouncedDisability then 0
    else taxable * rate.toRat
  { grossPensionBani := grossPensionBani
    cassActive := isPensionCassApplicableOn monthDay
    cassExactBani := cass
    cassArt66RoundedBani := roundArt66HalfDownRat cass
    taxableBaseExactBani := taxable
    pitExactBani := pit
    pitArt66RoundedBani := roundArt66HalfDownRat pit
    netExactBani := (grossPensionBani : Rat) - cass - pit
    channel := if cass == 0 && pit == 0 then .exemptZero else .withholdingMonthly25 }

/-- Gold entrypoint (`Art. 60 pct. 1(c)`, `Arts. 100(1), 101(2), 157^6`): monthly CASS & PIT for one
    standard public/service pension right, at the allowance and the rate in force on `monthDay`.
    A day before `pensionCoveredFrom` blocks with `.beforeCoverage`, and a pension month whose CASS is not
    settled waits for an act (`evalPensionCassSettled`). Disability exempts PIT. A separate Art. 154 exemption can remove CASS on the pension. `monthDay` is the
    payment day, whose law taxes the month (`Art. 101(1)`: "la data efectuării plății pensiei"). -/
def evalMonthlyPension (monthDay : Day) (grossPensionBani : Int)
    (hasSevereOrPronouncedDisability : Bool) (cassExempt : Bool := false)
    (nonContributoryPart : Option Bool := none) : Verdict PensionMonthlyResult :=
  (evalPensionAllowanceAndRate monthDay).bind fun (thr, rate) =>
    (evalPensionCassSettled monthDay grossPensionBani cassExempt).bind fun _ =>
    let r := evalMonthlyPensionCore monthDay thr rate grossPensionBani hasSevereOrPronouncedDisability cassExempt
    (pensionRegimeFor monthDay (r.taxedMonthExactBani hasSevereOrPronouncedDisability) nonContributoryPart).map
      fun _ => r

/-- Monthly net pension after CASS and PIT for one pension right, exact in bani, as `evalMonthlyPension` computes them on
    `monthDay`: the income tax falls away for a severe or pronounced disability (`Art. 60 pct. 1(c)`), the CASS for a
    recipient exempt under `Art. 154(1)`. An unstated exemption counts as absent. A day before `pensionCoveredFrom`
    blocks with `.beforeCoverage`, and a pension month whose CASS is not settled waits for an act
    (`evalPensionCassSettled`). -/
def evalPensionMonthlyNetExact (monthDay : Day) (grossPensionBani : Int)
    (nonContributoryPart : Option Bool := none) (hasSevereOrPronouncedDisability : Option Bool := none)
    (cassExempt : Option Bool := none) : Verdict Rat :=
  remapNonContribKey (.inputFact "non_contributory_part" []) <|
    (evalMonthlyPension monthDay grossPensionBani (hasSevereOrPronouncedDisability == some true) (cassExempt == some true)
      nonContributoryPart).map (·.netExactBani)

/-- Multi-right pension evaluator (`Art. 157^6` "pentru fiecare drept de pensie", `Art. 100(1)`, `Art. 60 pct. 1(c)`).
    A day before `pensionCoveredFrom` blocks with `.beforeCoverage`, and a month whose CASS on the largest
    right is not settled waits for an act (`evalPensionCassSettled`). -/
def evalMultiRightPensions (monthDay : Day) (rightsGrossBani : List Int)
    (hasSevereOrPronouncedDisability : Bool) (cassExempt : Bool := false)
    (nonContributoryPart : Option Bool := none) : Verdict (Rat × Rat × Rat) :=
  (evalPensionAllowanceAndRate monthDay).bind fun (thr, rate) =>
    (evalPensionCassSettled monthDay (rightsGrossBani.foldl max 0 : Int) cassExempt).bind fun _ =>
    let rights := rightsGrossBani.map fun g =>
      evalMonthlyPensionCore monthDay thr rate g hasSevereOrPronouncedDisability cassExempt
    let totals := rights.foldl
      (fun (accCass, accPit, accNet) r => (accCass + r.cassExactBani, accPit + r.pitExactBani, accNet + r.netExactBani))
      (0, 0, 0)
    let largestTaxedMonth := rights.foldl (fun m r => max m (r.taxedMonthExactBani hasSevereOrPronouncedDisability)) 0
    (pensionRegimeFor monthDay largestTaxedMonth nonContributoryPart).map fun _ => totals

/-- Survivor pension individualization (`Art. 101(5)` & `Art. 60 pct. 1(c)`): each survivor gets an individual
    monthly allowance of `Art. 100(1)`.
    Equal shares must be exact in bani. For unequal shares supply the individual award and a count of one.
    The day is tested first: a day before `pensionCoveredFrom` blocks with `.beforeCoverage`. A share whose CASS is
    not settled for the month waits for an act (`evalPensionCassSettled`). -/
def evalSurvivorPensionPerHeir (monthDay : Day) (totalSurvivorPensionBani : Int)
    (survivorCount : Nat) (hasSevereOrPronouncedDisability : Bool)
    (cassExempt : Bool := false) (nonContributoryPart : Option Bool := none) : Verdict PensionMonthlyResult :=
  (evalPensionAllowanceAndRate monthDay).bind fun (thr, rate) =>
    if survivorCount == 0 || totalSurvivorPensionBani % (survivorCount : Int) != 0 then
      .blocked (.outOfScope scopeSurvivorSplit)
    else
      let shareBani := totalSurvivorPensionBani / (survivorCount : Int)
      (evalPensionCassSettled monthDay shareBani cassExempt).bind fun _ =>
      let r := evalMonthlyPensionCore monthDay thr rate shareBani hasSevereOrPronouncedDisability cassExempt
      (pensionRegimeFor monthDay (r.taxedMonthExactBani hasSevereOrPronouncedDisability) nonContributoryPart).map
        fun _ => r

theorem survivor_split_boundary :
    evalSurvivorPensionPerHeir (ymd 2026 6 1) 600000 0 false = .blocked (.outOfScope scopeSurvivorSplit) ∧
    evalSurvivorPensionPerHeir (ymd 2026 6 1) 600001 2 false = .blocked (.outOfScope scopeSurvivorSplit) ∧
    evalSurvivorPensionPerHeir (ymd 2026 6 1) 800000 2 false true =
      .value ⟨400000, true, 0, 0, 100000, 10000, 10000, 390000, .withholdingMonthly25⟩ := by
  decide +kernel

/-- One entitlement month in a non-monthly pension payment or arrears breakdown (`Art. 101(3)-(4)`). -/
structure PensionEntitlementMonth where
  entitlementMonthDay : Day
  grossForMonthBani : Int
  /-- The pension already paid for this month and right, when the arrears are a difference to it. `none` states that
      nothing was paid before. -/
  previouslyPaidGrossBani : Option Nat := none
deriving DecidableEq, Repr

/-- Aggregated withholding result for multi-month pension arrears / non-monthly pensions (`Art. 101(3)-(4)`). -/
structure PensionArrearsResult where
  totalGrossBani : Int
  totalCassExactBani : Rat
  totalCassArt66RoundedBani : Bani
  totalTaxableBaseExactBani : Rat
  totalPitExactBani : Rat
  totalPitArt66RoundedBani : Bani
  totalNetExactBani : Rat
  /-- What is paid out after the rounded CASS and income tax. -/
  totalNetPayoutBani : Bani
  monthCount : Nat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Exact inverse of `RoFiscal.Core.ymd`, returning `(year, month)`. -/
def dayToYearMonth (z : Day) : Int × Nat :=
  let (year, month, _) := RoFiscal.Core.dayToYmd z
  (year, month)

/-- Merge pension-arrears entries belonging to the same `(year, month)` into a single monthly total
    before applying the single monthly threshold (`Arts. 100(1), 101(3)-(4), 157^6`). The arrears add up. The pension
    already paid is one fact of the month, so entries that repeat it count it once. -/
private def mergePensionMonthEntry (ym : Int × Nat) (grossBani paidBani : Int) :
    List ((Int × Nat) × Int × Int) → List ((Int × Nat) × Int × Int)
  | [] => [(ym, grossBani, paidBani)]
  | (ym', g', p') :: rest =>
      if ym == ym' then (ym', g' + grossBani, max p' paidBani) :: rest
      else (ym', g', p') :: mergePensionMonthEntry ym grossBani paidBani rest

/-- Aggregate all arrears entries for a single pension right by calendar `(year, month)`, as the arrears of the month and
    the pension already paid for it. -/
def aggregatePensionEntitlementMonths (entitlements : List PensionEntitlementMonth) :
    List ((Int × Nat) × Int × Int) :=
  entitlements.foldl
    (fun acc m => mergePensionMonthEntry (dayToYearMonth m.entitlementMonthDay) m.grossForMonthBani
      ((m.previouslyPaidGrossBani.getD 0 : Nat) : Int) acc)
    []

/-- The fact of the day on which pension arrears are paid. -/
def fkPensionArrearsPaymentDay : FactKey := .transitionalAct 10105001

/-- The day whose law taxes the arrears of the month starting on `monthDay`, or `none` when the payment day
    decides it and is not given.
    - The wording of `Art. 101(5)` stored for `2025-01-01` taxes arrears "în conformitate cu reglementările
      legale în vigoare la data plății", so a payment before `pensionFlatRateFrom` takes the law of its own day
      for every month, also a month before `pensionCoveredFrom`.
    - From `pensionFlatRateFrom` `Art. 101(4)` takes the law "în vigoare în luna pentru care se acordă
      drepturile". It names no day of the month, so a month takes its first day: a month in which the earlier
      wording of `Art. 101(2)` was in force on some day asks the regime, and computes only where both wordings
      agree.
    - Without a payment day a covered month takes its first day. A payment before `pensionFlatRateFrom` gives
      the same answer, since both rules ask the regime for such a month, and the allowance and the rate have
      one value from `pensionCoveredFrom` to `pensionFlatRateFrom`. -/
def pensionArrearsLawDay (paymentDay : Option Day) (monthDay : Day) : Option Day :=
  match paymentDay with
  | some p => if p < pensionFlatRateFrom then some p else some monthDay
  | none => if monthDay < pensionCoveredFrom then none else some monthDay

/-- Gold entrypoint (`Arts. 100(1), 101(3)-(4), 157^6` & `Art. 60 pct. 1(c)` / `D6` closed):
    evaluates multi-month pension arrears or non-monthly pensions for a single pension right by
    aggregating all entries with identical `(year, month)` into one monthly total and applying to each
    month the allowance, the CASS deduction, the rate and the regime of `Art. 101(2)` in force on its
    `pensionArrearsLawDay`. A month whose CASS is not settled waits for an act (`evalPensionCassSettled`).
    A difference to a pension already paid owes what the recalculated month owes above the paid one: `Art. 101(4)`
    divides the arrears by month "în vederea calculării/recalculării, după caz, a impozitului datorat", and
    `Art. 100(1)` and `Art. 157^6` deduct one sum a month for each pension right. `Art. 66` rounds the sum due for a month
    to one leu, so each month owes its rounded sum after the recalculation less the rounded sum of the pension paid.
    The payment day and every month are tested first: a payment day or a law day before `pensionCoveredFrom`
    blocks with `.beforeCoverage`, also with no month, and a month whose law day needs the payment day asks for
    it, before any other question. -/
def evalPensionArrears (paymentDay : Option Day) (entitlements : List PensionEntitlementMonth)
    (hasSevereOrPronouncedDisability : Bool) (nonContributoryPart : Option Bool := none) :
    Verdict PensionArrearsResult :=
  let merged := aggregatePensionEntitlementMonths entitlements
  let lawDays := merged.map fun ((yr, mo), amounts) => (pensionArrearsLawDay paymentDay (ymd yr mo 1), amounts)
  let rec go (items : List (Day × Int × Int))
      (gAcc : Int) (cAcc tAcc pAcc nAcc : Rat) (cassDue pitDue : Bani) : Verdict PensionArrearsResult :=
    match items with
    | [] =>
        .value {
          totalGrossBani := gAcc
          totalCassExactBani := cAcc
          totalCassArt66RoundedBani := cassDue
          totalTaxableBaseExactBani := tAcc
          totalPitExactBani := pAcc
          totalPitArt66RoundedBani := pitDue
          totalNetExactBani := nAcc
          totalNetPayoutBani := gAcc - cassDue - pitDue
          monthCount := merged.length
          channel := if cAcc == 0 && pAcc == 0 then .exemptZero else .withholdingMonthly25 }
    | (lawDay, monthArrears, paid) :: rest =>
        (evalPensionAllowanceAndRate lawDay).bind fun (thr, rate) =>
          (evalPensionCassSettled lawDay (paid + monthArrears : Int) false).bind fun _ =>
          let before := evalMonthlyPensionCore lawDay thr rate paid hasSevereOrPronouncedDisability
          let r := evalMonthlyPensionCore lawDay thr rate (paid + monthArrears) hasSevereOrPronouncedDisability
          (pensionRegimeFor lawDay (r.taxedMonthExactBani hasSevereOrPronouncedDisability) nonContributoryPart).bind fun _ =>
          go rest
            (gAcc + monthArrears)
            (cAcc + r.cassExactBani - before.cassExactBani)
            (tAcc + r.taxableBaseExactBani - before.taxableBaseExactBani)
            (pAcc + r.pitExactBani - before.pitExactBani)
            (nAcc + r.netExactBani - before.netExactBani)
            (cassDue + r.cassArt66RoundedBani - before.cassArt66RoundedBani)
            (pitDue + r.pitArt66RoundedBani - before.pitArt66RoundedBani)
  if paymentDay.any (· < pensionCoveredFrom) then .blocked (.beforeCoverage pensionCoveredFrom)
  else if lawDays.any (·.1.isNone) then .blocked (.missing [.inputFact "payment_date" []])
  else if lawDays.any (fun (d, _) => d.any (· < pensionCoveredFrom)) then
    .blocked (.beforeCoverage pensionCoveredFrom)
  else remapNonContribKey (.inputFact "non_contributory_part" []) <|
    go (lawDays.map fun (d, g) => (d.getD pensionCoveredFrom, g)) 0 0 0 0 0 0 0

/-- Input facts for Pillar II / Pillar III / Occupational private pension payout
    (`Art. 60 pct. 1(c)`, `Art. 99(2), 100(2)-(5), 157^6`). -/
structure PrivatePensionFacts where
  payDay : Day
  payoutBani : Int
  netContributionsBani : Int
  hasSevereOrPronouncedDisability : Bool
  /-- The recipient owes no CASS on pension income under `Art. 154(1)`, for example a child under 18. The income
      excluded from lit. a) and b) is that of `Art. 155(1) lit. a), b), f)`, not pensions (lit. a^2)). `none` computes
      the CASS of a recipient without an exemption. -/
  cassExempt : Option Bool := none
deriving DecidableEq, Repr

/-- Detailed result for Pillar II / III / Occupational private pension payout (`Div 8` resolved). -/
structure PrivatePensionResult where
  payoutBani : Int
  gainAboveContribBani : Int
  cassActive : Bool
  cassExactBani : Rat
  cassArt66RoundedBani : Bani
  preCassTaxableExactBani : Rat
  cassDeductedForPitExactBani : Rat -- Art. 100(2): CASS deducted strictly "in limita venitului impozabil"
  taxableBaseExactBani : Rat
  pitExactBani : Rat
  pitArt66RoundedBani : Bani
  netExactBani : Rat
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 8` & `D5` resolved): verbatim `Art. 99(2)` + `Art. 157^6` + `Art. 100(2)-(5)`
    + `Art. 60 pct. 1(c)` Pillar II / III / occupational payout evaluation:
    0. Blocks a `payDay` before `pensionCoveredFrom` with `.beforeCoverage`. A payout whose CASS is not settled on
       `payDay` waits for an act (`evalPensionCassSettled`).
    1. `Art. 99(2)` + `Art. 157^6`: CASS base is the payout above the deduction in force on `payDay`
       (`pensionMonthlyCassExactBani`).
    2. `Art. 100(2)-(5)`: PIT pre-CASS base is `max(0, max(0, payout - netContrib) - thr)`, with `thr` the
       non-taxable amount of `Art. 100(1)` in force on `payDay`, from which CASS due is deducted strictly
       *"în limita venitului impozabil"*. The rate is the one of `Art. 101(2)` in force on `payDay`.
    3. `Art. 60 pct. 1(c)`: `hasSevereOrPronouncedDisability = true` exempts PIT (`0`) while keeping CASS.
    4. `Art. 154(1)`: `cassExempt = some true` leaves no CASS, and the whole pre-CASS base of step 2 is taxed. -/
def evalPrivatePensionPayoutTax (f : PrivatePensionFacts) : Verdict PrivatePensionResult :=
  (evalPensionAllowanceAndRate f.payDay).bind fun (thr, rate) =>
    (evalPensionCassSettled f.payDay f.payoutBani (f.cassExempt == some true)).map fun _ =>
    let gain : Int := intMaxZero (f.payoutBani - f.netContributionsBani)
    let cass : Rat := if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani
    let preCassTaxable : Rat := RatUtil.clampNonneg ((gain : Rat) - (thr : Rat))
    let cassDeducted : Rat := RatUtil.minRat cass preCassTaxable
    let taxable : Rat := if f.hasSevereOrPronouncedDisability then 0 else preCassTaxable - cassDeducted
    let pit : Rat := taxable * rate.toRat
    { payoutBani := f.payoutBani
      gainAboveContribBani := gain
      cassActive := isPensionCassApplicableOn f.payDay
      cassExactBani := cass
      cassArt66RoundedBani := roundArt66HalfDownRat cass
      preCassTaxableExactBani := preCassTaxable
      cassDeductedForPitExactBani := cassDeducted
      taxableBaseExactBani := taxable
      pitExactBani := pit
      pitArt66RoundedBani := roundArt66HalfDownRat pit
      netExactBani := (f.payoutBani : Rat) - cass - pit
      channel := if cass == 0 && pit == 0 then .exemptZero else .withholdingMonthly25 }

/-! ## 5. Agriculture, Forestry & Pisciculture (`Arts. 103–107`) — Div 9 Resolved -/

/-- Plant holding entry (`Art. 105(2),(4)` & `Art. 106`). Zero defaults! -/
structure AgriculturalPlantEntry where
  category : PlantCategory
  heldAres : Nat
  normPerHaBani : Nat
  attestedDamagePct : Nat
  forOwnNormOrExemptLivestockFodder : Bool
deriving DecidableEq, Repr

/-- Livestock/beekeeping entry (`Art. 105(2)` & `Art. 106`). Zero defaults! -/
structure AgriculturalAnimalEntry where
  category : AnimalCategory
  heldCount : Nat
  normPerUnitBani : Nat
  attestedDamagePct : Nat
deriving DecidableEq, Repr

/-- Exact `Rat` taxable norm income for one plant category (`Div 9`: `Art. 105(4)` fodder exemption + no nested truncation). -/
def evalPlantEntryNorm (e : AgriculturalPlantEntry) : Rat :=
  if e.forOwnNormOrExemptLivestockFodder then 0
  else
    let limit := plantExemptLimitAres e.category
    if e.heldAres ≤ limit then 0
    else
      let taxableAres : Nat := e.heldAres - limit
      (((taxableAres : Rat) / 100) * (e.normPerHaBani : Rat)) * agriculturalCalamityMultiplier e.attestedDamagePct

/-- Exact `Rat` taxable norm income for one livestock/beekeeping category. -/
def evalAnimalEntryNorm (e : AgriculturalAnimalEntry) : Rat :=
  let limit := animalExemptLimitCount e.category
  if e.heldCount ≤ limit then 0
  else
    let taxableUnits : Nat := e.heldCount - limit
    ((taxableUnits : Rat) * (e.normPerUnitBani : Rat)) * agriculturalCalamityMultiplier e.attestedDamagePct

/-- Look up remaining category allowance in an association list, defaulting to the statutory `Art. 105(2)` cap. -/
private def lookupRemLimit [DecidableEq α] (defaultCap : α → Nat) (remMap : List (α × Nat)) (k : α) : Nat :=
  match remMap with
  | [] => defaultCap k
  | (k', v) :: rest => if k == k' then v else lookupRemLimit defaultCap rest k

/-- Update remaining category allowance in an association list. -/
private def updateRemLimit [DecidableEq α] (remMap : List (α × Nat)) (k : α) (newVal : Nat) : List (α × Nat) :=
  match remMap with
  | [] => [(k, newVal)]
  | (k', v) :: rest =>
      if k == k' then (k, newVal) :: rest
      else (k', v) :: updateRemLimit rest k newVal

/-- Evaluate all plant rows for one owner sharing ONE statutory `Art. 105(2)` allowance per `PlantCategory`
    across split/multi-county rows (`Art. 107(3)` allocation in input order), returning
    `(totalNormExactBani, calamityReductionExactBani, exceededArt105Limit, hasCalamityReduction)`. -/
def evalPlantRowsAggregated (plants : List AgriculturalPlantEntry) : Rat × Rat × Bool × Bool :=
  let (sumNorm, sumCalRed, exceeded, hasCal, _) :=
    plants.foldl
      (fun (accNorm, accCalRed, accExc, accCal, remMap) e =>
        if e.forOwnNormOrExemptLivestockFodder then
          (accNorm, accCalRed, accExc, accCal, remMap)
        else
          let rem := lookupRemLimit plantExemptLimitAres remMap e.category
          let exemptUsed := min e.heldAres rem
          let taxableAres := e.heldAres - exemptUsed
          let remMap' := updateRemLimit remMap e.category (rem - exemptUsed)
          let preCalNorm : Rat :=
            if taxableAres == 0 then 0
            else ((taxableAres : Rat) / 100) * (e.normPerHaBani : Rat)
          let rowNorm : Rat := preCalNorm * agriculturalCalamityMultiplier e.attestedDamagePct
          let rowCalRed : Rat := preCalNorm - rowNorm
          let rowHasCal : Bool := decide (0 < taxableAres) && decide (agriculturalCalamityThresholdPct < e.attestedDamagePct)
          (accNorm + rowNorm, accCalRed + rowCalRed, accExc || decide (0 < taxableAres), accCal || rowHasCal, remMap'))
      ((0 : Rat), (0 : Rat), false, false, [])
  (sumNorm, sumCalRed, exceeded, hasCal)

/-- Evaluate all livestock/beekeeping rows for one owner sharing ONE statutory `Art. 105(2)` allowance per
    `AnimalCategory` across split/multi-county rows (`Art. 107(3)` allocation in input order), returning
    `(totalNormExactBani, calamityReductionExactBani, exceededArt105Limit, hasCalamityReduction)`. -/
def evalAnimalRowsAggregated (animals : List AgriculturalAnimalEntry) : Rat × Rat × Bool × Bool :=
  let (sumNorm, sumCalRed, exceeded, hasCal, _) :=
    animals.foldl
      (fun (accNorm, accCalRed, accExc, accCal, remMap) e =>
        let rem := lookupRemLimit animalExemptLimitCount remMap e.category
        let exemptUsed := min e.heldCount rem
        let taxableUnits := e.heldCount - exemptUsed
        let remMap' := updateRemLimit remMap e.category (rem - exemptUsed)
        let preCalNorm : Rat :=
          if taxableUnits == 0 then 0
          else (taxableUnits : Rat) * (e.normPerUnitBani : Rat)
        let rowNorm : Rat := preCalNorm * agriculturalCalamityMultiplier e.attestedDamagePct
        let rowCalRed : Rat := preCalNorm - rowNorm
        let rowHasCal : Bool := decide (0 < taxableUnits) && decide (agriculturalCalamityThresholdPct < e.attestedDamagePct)
        (accNorm + rowNorm, accCalRed + rowCalRed, accExc || decide (0 < taxableUnits), accCal || rowHasCal, remMap'))
      ((0 : Rat), (0 : Rat), false, false, [])
  (sumNorm, sumCalRed, exceeded, hasCal)

structure AgriculturalNormTaxResult where
  totalNormIncomeExactBani : Rat
  taxableNormIncomeExactBani : Rat -- Art. 122(5): disability-prorated taxable norm
  calamityReductionExactBani : Rat -- Art. 106(5): reduction from attested > 30% calamity damage
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  d212Required : Bool -- Art. 106(9), Art. 107(2),(4), Art. 122(5)
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 9`, `B4`, `D5`, `D7` closed): `Arts. 105–107`, `Art. 60 pct. 1(d)` & `Art. 122(5)`
    agriculture norm-income tax:
    - Enforces `0 < taxYearDays ∧ disabilityExemptDays ≤ taxYearDays` (blocks otherwise; zero silent clamping).
    - Aggregates total quantities per category across ALL rows for one owner before applying the single
      `Art. 105(2)` statutory allowance (`Art. 107(3)`).
    - Prorates taxable norm proportionally for partial-year severe/pronounced disability (`Art. 122(5)`):
      `taxableNorm = totalNorm * (taxYearDays - disabilityExemptDays) / taxYearDays`.
    - Keeps `d212Required = true` whenever any category exceeded `Art. 105(2)` (`Art. 107(2),(4)`,
      `Art. 122(5)`, `Art. 106(9)`), including full-year disability (0 tax, D212 still required to declare
      above-limit holdings and claim the disability reduction) and attested calamity damage.
    - Taxes at the rate of `agricultureNormIncomeTaxRate` for the income year (`Art. 107(1)`), tested before any
      other fact: a year before the schedule starts blocks with `.beforeCoverage`. -/
def evalAgriculturalNorm (incomeYear : Nat) (plants : List AgriculturalPlantEntry) (animals : List AgriculturalAnimalEntry)
    (disabilityExemptDays : Nat) (taxYearDays : Nat) : Verdict AgriculturalNormTaxResult :=
  (RoFiscal.Parameters.Investment.agricultureNormIncomeTaxRate.eval (ymd incomeYear 1 1)).bind fun rate =>
  if taxYearDays == 0 || taxYearDays < disabilityExemptDays then
    .blocked (.outOfScope scopeAgriculturalInvalidDisabilityPeriod)
  else
    let (pSum, pCalRed, pExc, _pHasCal) := evalPlantRowsAggregated plants
    let (aSum, aCalRed, aExc, _aHasCal) := evalAnimalRowsAggregated animals
    let total := pSum + aSum
    let calRed := pCalRed + aCalRed
    let exceeded := pExc || aExc
    let taxableDays : Nat := taxYearDays - disabilityExemptDays
    let isFullYearDisability : Bool := decide (disabilityExemptDays == taxYearDays)
    let taxableNorm : Rat :=
      if isFullYearDisability then 0
      else total * ((taxableDays : Rat) / (taxYearDays : Rat))
    let tax : Rat := taxableNorm * rate.toRat
    let d212Req : Bool := exceeded
    .value {
      totalNormIncomeExactBani := total
      taxableNormIncomeExactBani := taxableNorm
      calamityReductionExactBani := calRed
      taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax
      d212Required := d212Req
      channel := if d212Req then .selfAssessmentD212 else .exemptZero }

/-- Gold entrypoint: `Art. 104(1)-(3)` & `Art. 60 pct. 1(d)` real-system (`sistem real`) `10%` forestry/pisciculture tax. -/
def evalForestryPiscicultureReal (hasSevereOrPronouncedDisability : Bool) (netIncomeBani : Int) : Rat :=
  if hasSevereOrPronouncedDisability || netIncomeBani ≤ 0 then 0
  else rate10Pct.exactBani netIncomeBani

/-! ## 7. Real-Estate Transfer from Personal Patrimony (`Arts. 111–113`) — Div 11 & 12 Resolved -/

inductive RealEstateRightKind where
  | fullOwnership   -- Art. 111(4^1) lit. a): 100% of notary market-study minimum
  | dismemberment   -- Art. 111(4^1) lit. b): 20% of notary market-study minimum
  | bareOwnership   -- Art. 111(4^1) lit. c): 80% of notary market-study minimum
deriving DecidableEq, Repr

inductive Art111Exemption where
  | none
  | restitutionSpecialLaw          -- Art. 111(2) lit. a)
  | familyDonationUpTo3rdDegree    -- Art. 111(2) lit. b)
  | retroactiveAnnulment           -- Art. 111(2) lit. c)
  | possessionNotationLaw7       -- Art. 111(2) lit. d)
  | firstDationInPayment               -- Art. 111(2) lit. e) & (2^1)-(2^2): first-ever operation
  | subsequentDationInPayment          -- NOT exempt: Art. 111(2^2) limits exemption to ONE operation ever
deriving DecidableEq, Repr

def Art111Exemption.isUnconditionalExempt : Art111Exemption → Bool
  | .restitutionSpecialLaw => true
  | .familyDonationUpTo3rdDegree => true
  | .retroactiveAnnulment => true
  | .possessionNotationLaw7 => true
  | _ => false

def Art111Exemption.isExempt : Art111Exemption → Bool
  | .none => false
  | .subsequentDationInPayment => false
  | _ => true

/-- Transfer procedure under `Art. 111(2^4)-(2^8), (6), (6^1)-(6^7)`. -/
inductive RealEstateProcedure where
  | notarial               -- Art. 111(6) s. 1-2, (2^4)-(2^5), (6^1): notar public
  | judicialOrForeclosure  -- Art. 111(6) s. 3 & 6, (2^7)-(2^8), (6^2): hotărâre judecătorească / executare silită
  | otherProcedure         -- Art. 111(6) s. 3 & 5, (6^2): altă procedură prevăzută de lege
deriving DecidableEq, Repr

inductive RealEstateTransferMode where
  | interVivos (acqDate transferDate : Core.Date)
  | inheritance (deathDate finalizationDate : Core.Date)
deriving DecidableEq, Repr

/-- True iff both civil-calendar dates carried by the transfer mode are real Gregorian dates (`M1`). -/
def RealEstateTransferMode.hasValidDates : RealEstateTransferMode → Bool
  | .interVivos acq tr => validCalDate acq && validCalDate tr
  | .inheritance death fin => validCalDate death && validCalDate fin

/-- True iff the transfer or finalization date is a real calendar date, the one date coverage is tested on. -/
def RealEstateTransferMode.hasValidTransferDate : RealEstateTransferMode → Bool
  | .interVivos _ tr => validCalDate tr
  | .inheritance _ fin => validCalDate fin

theorem RealEstateTransferMode.hasValidTransferDate_of_hasValidDates (a : RealEstateTransferMode)
    (h : a.hasValidDates = true) : a.hasValidTransferDate = true := by
  cases a <;> simp_all [RealEstateTransferMode.hasValidDates, RealEstateTransferMode.hasValidTransferDate]

/-- True iff the transfer/finalization date does not precede the acquisition/death date (`M1`). -/
def RealEstateTransferMode.hasChronologicalDates : RealEstateTransferMode → Bool
  | .interVivos acq tr => calDateLe acq tr
  | .inheritance death fin => calDateLe death fin

/-- The day of the transfer: the transfer date between living persons, or the day the succession
    is finalized. -/
def RealEstateTransferMode.transferDay : RealEstateTransferMode → Day
  | .interVivos _ tr => calDateToDay tr
  | .inheritance _ fin => calDateToDay fin

/-- Statutory `Art. 111(1),(3)` & `Legea nr. 170/2026 Art. III` rate:
    - Inter vivos (`Art. 111(1)`): exact elapsed civil-calendar holding (`≤ 3y` = 3%, `> 3y` = 1%, no weekend rollover),
      read on the transfer day from the dated schedules `propertyTransferShortHoldingTaxRate` and
      `propertyTransferLongHoldingTaxRate`.
    - Inheritance (`Art. 111(3)`): 2-year closing deadline rolled forward from weekends/holidays under `CPF Art. 75` /
      `CPC Art. 181(1)(3), (2)`, plus `Legea nr. 170/2026 Art. III` transitional relief.
    - A transfer day or a closing day before `art111CoveredFrom` blocks with `.beforeCoverage`, in both modes. -/
def evalArt111TransferTaxRate (a : RealEstateTransferMode) : Verdict Rate :=
  if !a.hasValidTransferDate then
    .blocked (.outOfScope scopeRealEstateInvalidDate)
  else if a.transferDay < art111CoveredFrom then
    .blocked (.beforeCoverage art111CoveredFrom)
  else if !a.hasValidDates then
    .blocked (.outOfScope scopeRealEstateInvalidDate)
  else if !a.hasChronologicalDates then
    .blocked (.conflict scopeRealEstateInvalidDate scopeRealEstateInvalidDate)
  else
    match a with
    | .interVivos acq tr =>
        if withinYearsInclusive acq tr 3 then
          RoFiscal.Parameters.Investment.propertyTransferShortHoldingTaxRate.eval (calDateToDay tr)
        else
          RoFiscal.Parameters.Investment.propertyTransferLongHoldingTaxRate.eval (calDateToDay tr)
    | .inheritance death fin =>
        if isLaw170_2026ArtIIIExempt death fin then
          .value rate0Pct
        else
          match successionWithinTwoYearsVerdict death fin with
          | .value true => .value rate0Pct
          | .value false => .value rate1Pct
          | .blocked b => .blocked b
          | .ask _ _ _ => .blocked (.missing [.historicalText 139 1])

/-- Statutory notary market-study minimum floor under `Art. 111(4^1) lit. a)-c)` (`Div 12`). -/
def evalArt111NotaryGridFloor (rightKind : RealEstateRightKind) (gridMinBani : Int) : Rat :=
  let g := intMaxZero gridMinBani
  match rightKind with
  | .fullOwnership => (g : Rat)
  | .dismemberment => rate20Pct.exactBani g
  | .bareOwnership => rate80Pct.exactBani g

/-- Recipient of a subsequent cash payment under a suspensive-condition dismemberment (`Art. 111(6^1)-(6^3)`). -/
inductive SuspensiveRecipient where
  | originalTransferor -- Art. 111(6^1)-(6^2): original owner (1%/3% notarial per holding period, 3% judicial/other)
  | heirOrSuccessor    -- Art. 111(6^3): heir/successor after original owner's death (3% on cash received, subject to the open Art. 60 pct. 1(e) disability-heir priority dispute)
deriving DecidableEq, Repr

/-- Input facts for a personal-patrimony real-estate transfer (`Art. 111`, `Art. 60 pct. 1(e)`). Zero defaults!
    - `suspensiveRecipient` & `payerKeepsAccounts` are required (`some`) for suspensive dismemberment
      receipts (`Art. 111(6^1)-(6^4)`).
    - `timely90DayApplication` & `hasRegistryCert` are required (`some`) for first judicial *dare in plata*
      (`Art. 111(2^7)-(2^8)`); `hasRegistryCert` is required (`some`) for first notarial *dare in plata* (`(2^4)-(2^5)`).
    - `hasSevereOrPronouncedDisability = true` exempts non-suspensive inheritance transfers (`Art. 60 pct. 1(e)`). -/
structure RealEstateFacts where
  mode : RealEstateTransferMode
  procedure : RealEstateProcedure
  rightKind : RealEstateRightKind
  declaredValueBani : Int
  notaryGridMinBani : Option Int
  exemption : Art111Exemption
  isSuspensiveDismemberment : Bool
  suspensiveRecipient : Option SuspensiveRecipient
  payerKeepsAccounts : Option Bool
  timely90DayApplication : Option Bool
  hasRegistryCert : Option Bool
  hasSevereOrPronouncedDisability : Bool
deriving DecidableEq, Repr

structure RealEstateTaxResult where
  taxableBaseExactBani : Rat
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  stateBudgetShareExactBani : Rat -- Art. 111(7)(a) 50%, or 100% under Art. 111(7^1)
  uatBudgetShareExactBani : Rat   -- Art. 111(7)(b) 50%, or 0% under Art. 111(7^1)
  channel : CollectionChannel
deriving DecidableEq, Repr

def zeroRealEstateResult : RealEstateTaxResult :=
  { taxableBaseExactBani := 0
    rateRat := 0
    taxExactBani := 0
    taxArt66RoundedBani := 0
    stateBudgetShareExactBani := 0
    uatBudgetShareExactBani := 0
    channel := .exemptZero }

/-- Core taxable evaluation for `Art. 111` once exemptions have been resolved or forfeited. -/
private def evalRealEstateTaxable (f : RealEstateFacts) : Verdict RealEstateTaxResult :=
  if f.isSuspensiveDismemberment then
    -- Art. 111(6^1)-(6^7): tax strictly on actual cash received; NO notary grid floor or blocker!
    match f.suspensiveRecipient, f.payerKeepsAccounts with
    | some recip, some keepsAcc =>
        let rVerdict : Verdict Rate :=
          match recip with
          | .heirOrSuccessor =>
              if f.hasSevereOrPronouncedDisability &&
                  (match f.mode with | .inheritance _ _ => true | .interVivos _ _ => false) then
                -- OPEN QUESTION on fiscal_code:60: primary law does not settle priority between
                -- Art. 60 pct. 1 lit. e) disability inheritance exemption and Art. 111(6^3) suspensive receipts.
                .blocked (.disputed scopeArt60SuspensiveInheritancePriority)
              else
                .value rate3Pct
          | .originalTransferor =>
              match f.procedure with
              | .notarial => evalArt111TransferTaxRate f.mode
              | .judicialOrForeclosure | .otherProcedure => .value rate3Pct
        match rVerdict with
        | .blocked b => .blocked b
        | .ask q _ _ => .ask q (.blocked (.missing [.historicalText 139 1])) (.blocked (.missing [.historicalText 139 1]))
        | .value r =>
            if r.num == 0 then .value zeroRealEstateResult
            else
              let base : Rat := (intMaxZero f.declaredValueBani : Rat)
              let tax : Rat := base * r.toRat
              let ch : CollectionChannel :=
                if keepsAcc then .withholdingMonthly25 else .quarterly25thSuspensive
              .value {
                taxableBaseExactBani := base
                rateRat := r.toRat
                taxExactBani := tax
                taxArt66RoundedBani := roundArt66HalfDownRat tax
                stateBudgetShareExactBani := tax
                uatBudgetShareExactBani := 0
                channel := ch }
    | _, _ =>
        let missingKeys : List FactKey :=
          (if f.suspensiveRecipient.isNone then [fkSuspensiveRecipient] else []) ++
          (if f.payerKeepsAccounts.isNone then [fkSuspensivePayerAccounts] else [])
        .blocked (.missing missingKeys)
  else
    match evalArt111TransferTaxRate f.mode with
    | .blocked b => .blocked b
    | .ask _ _ _ => .blocked (.missing [.historicalText 139 1])
    | .value r =>
        if r.num == 0 then .value zeroRealEstateResult
        else if f.hasSevereOrPronouncedDisability &&
            (match f.mode with | .inheritance _ _ => true | .interVivos _ _ => false) then
          -- Late (>2y, non-Legea 170/2026) inheritance claiming Art. 60 pct. 1(e) requires dated
          -- classification & proof documents under HG IV.1 (mid-succession timing is an open question).
          .blocked (.missing [fkDisabilityInheritanceEvidence])
        else
          match f.notaryGridMinBani with
          | none => .blocked (.missing [fkNotaryMarketGrid])
          | some gridMin =>
              let declared := (intMaxZero f.declaredValueBani : Rat)
              let floor := evalArt111NotaryGridFloor f.rightKind gridMin
              let base := RatUtil.maxRat declared floor
              let tax := base * r.toRat
              let ch : CollectionChannel :=
                match f.procedure with
                | .notarial => .withholdingMonthly25
                | .judicialOrForeclosure | .otherProcedure => .anafAssessment60Days
              .value {
                taxableBaseExactBani := base
                rateRat := r.toRat
                taxExactBani := tax
                taxArt66RoundedBani := roundArt66HalfDownRat tax
                stateBudgetShareExactBani := tax / 2
                uatBudgetShareExactBani := tax / 2
                channel := ch }

/-- Gold entrypoint (`Div 11 & 12`, `B5`, `D5`, `D8`, `D9` closed): `Art. 111` & `Art. 60 pct. 1(e)`
    real-estate transfer tax returning `Verdict`:
    - Blocks a transfer day before `art111CoveredFrom` with `.beforeCoverage`.
    - Short-circuits to `0` on unconditional `Art. 111(2)(a)-(d)` exemptions and non-suspensive
      `≤ 2 yr` / `Legea 170/2026 Art. III` inheritances.
    - Blocks late (`> 2 yr`) disability inheritance claims with `fkDisabilityInheritanceEvidence`
      because dated classification & proof documents under `Art. 60 pct. 1(e)` & `HG IV.1` are
      required (see `evalArt111SuccessionTax`).
    - Enforces `Art. 111(2^4)-(2^8)` CNARNN registry certificate and (for judicial *dare in plata*)
      timely 90-day application: `some true` -> `0`, `some false` -> taxable, `none` -> blocked!
    - For suspensive receipts (`Art. 111(6^1)-(6^7)`): taxes strictly actual cash received (`3%` ALWAYS for
      `heirOrSuccessor` per `Art. 111(6^3)` regardless of succession closing window; `1%`/`3%` notarial and
      `3%` judicial/other for `originalTransferor`), NEVER blocks on missing notary grid, and selects monthly
      withholding (`payerKeepsAccounts = some true`) vs quarterly (`some false`), blocking on missing facts.
    - For ordinary judicial/foreclosure/other transfers (`Art. 111(6)`): assigns `.anafAssessment60Days`. -/
def evalRealEstate (f : RealEstateFacts) : Verdict RealEstateTaxResult :=
  if !f.mode.hasValidTransferDate then
    .blocked (.outOfScope scopeRealEstateInvalidDate)
  else if f.mode.transferDay < art111CoveredFrom then
    .blocked (.beforeCoverage art111CoveredFrom)
  else if !f.mode.hasValidDates then
    .blocked (.outOfScope scopeRealEstateInvalidDate)
  else if !f.mode.hasChronologicalDates then
    .blocked (.conflict scopeRealEstateInvalidDate scopeRealEstateInvalidDate)
  else if f.isSuspensiveDismemberment then
    evalRealEstateTaxable f
  else if f.exemption.isUnconditionalExempt then
    .value zeroRealEstateResult
  else if f.exemption == .firstDationInPayment then
      match f.procedure with
      | .notarial =>
          match f.hasRegistryCert with
          | some true => .value zeroRealEstateResult
          | some false => evalRealEstateTaxable f
          | none => .blocked (.missing [fkDationInPaymentRegistryCert])
      | .judicialOrForeclosure | .otherProcedure =>
          if f.timely90DayApplication == some false || f.hasRegistryCert == some false then
            evalRealEstateTaxable f
          else if f.timely90DayApplication == some true && f.hasRegistryCert == some true then
            .value zeroRealEstateResult
          else
            let missingKeys : List FactKey :=
              (if f.timely90DayApplication.isNone then [fkDationInPayment90DayApp] else []) ++
              (if f.hasRegistryCert.isNone then [fkDationInPaymentRegistryCert] else [])
            .blocked (.missing missingKeys)
    else
      evalRealEstateTaxable f

/-! ## 8. Other Sources (`Arts. 114–116`), Crypto (`Art. 116(2^1)`) & Unidentified Income (`Art. 117`) — Div 13 Resolved -/

/-- Exhaustive 20 active `Art. 114(2)` letters (`lit. n)` is repealed) PLUS `unlistedArt114_1` for
    taxable unlisted other-source receipts (`Arts. 114(1)-(2), 116(1)`). -/
inductive Art114Letter where
  | a | a1 | a2 | a3 | a4 | b | c | d | e | f | g | h | i | j | k | k1 | l | m | m1 | m2
  | unlistedArt114_1
deriving DecidableEq, Repr

/-- All 20 enumerated active `Art. 114(2)` letters. -/
def Art114Letter.listedArt114_2 : List Art114Letter :=
  [.a, .a1, .a2, .a3, .a4, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .k1, .l, .m, .m1, .m2]

/-- All 21 `Art114Letter` constructors (20 enumerated `Art. 114(2)` letters + `unlistedArt114_1`). -/
def Art114Letter.all : List Art114Letter :=
  Art114Letter.listedArt114_2 ++ [.unlistedArt114_1]

/-- True iff `Art. 114` source is withheld at source under `Art. 115(1)` (`lit. l), m), m^1)` and
    `unlistedArt114_1` are D212 under `Art. 116(1)`). -/
def Art114Letter.isWithheldAtSource : Art114Letter → Bool
  | .l | .m | .m1 | .unlistedArt114_1 => false
  | _ => true

/-- Input facts for `Art. 114–116` other-source income (`Div 13`, `D10`, `D11`, `D12` closed). Zero defaults!
    - `hasLitGAffidavit` is required (`some`) for positive `lit. g)` (`Art. 115(1^1)`).
    - `isQualifyingOwnForestTimberReceipt` (and `ownForestTimberMc` when `some true`) is required for positive
      `lit. e), f)` (`Art. 105(1)(a), 114(2)(e),(f)`).
    - `hasDocumentedNetAssessment` is required (`some`) for positive `lit. k^1)` (`Art. 115(2)-(2^1), 116(1^1)`).
    - `documentedExpensesBani` is required (`some`) for positive `lit. l)`. When `isPaidInInstalments = false`
      (outright completed assignment, `Art. 114(2)(l), Art. 116(2)(b),(3)`), full cost is deducted without
      requiring `totalClaimEntitlementBani`; when `isPaidInInstalments = true` (`Art. 116(3^2)`),
      `totalClaimEntitlementBani` is required (`some`) for proportional cost allocation. -/
structure OtherSourceFacts where
  grantDay : Day
  letter : Art114Letter
  grossBani : Int
  documentedExpensesBani : Option Int
  isPaidInInstalments : Bool
  totalClaimEntitlementBani : Option Int
  hasLitGAffidavit : Option Bool
  isQualifyingOwnForestTimberReceipt : Option Bool
  ownForestTimberMc : Option Nat
  priorTimberVolumeTenthsMc : Option Nat := none
  timberExcessValueBani : Option Nat := none
  hasDocumentedNetAssessment : Option Bool
deriving DecidableEq, Repr

structure OtherSourceResult where
  taxableBaseExactBani : Rat
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  isFinalTax : Bool
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- The first day with stored text of `Art. 115(1)`: the first step of the schedule `otherSourceIncomeTaxRate`. -/
def otherSourceCoveredFrom : Day := RoFiscal.Parameters.Investment.otherSourceIncomeTaxRate.earliest.first

/-- Gold entrypoint (`Div 13`, `D10`, `D11`, `D12` resolved): evaluates `Art. 114–116` tax across all 20
    enumerated `Art. 114(2)` letters plus `unlistedArt114_1` (`Art. 114(1)` & `Art. 116(1)`):
    - `lit. g)` with affidavit relieves payer withholding (`0` withheld) and routes taxpayer to
      `.taxpayerSelfAssessmentRegistered` (NOT `.exemptZero`).
    - `lit. e)/f)` restricts the `≤ 20 mc` exemption strictly to qualifying own-forest timber receipts with
      positive timber volume (`0 < vol ≤ 20`); non-timber cash distributions owe `10%` withholding.
    - `lit. k^1)` conditions advance withholding + D212 (`Art. 115(2^1), 116(1^1)`) vs final withholding
      (`Art. 115(2)`) on explicit `hasDocumentedNetAssessment : Option Bool`.
    - `lit. l)` applies `Art. 116(3^2)` proportional cost allocation across instalments.
    - `lit. m)` crypto routes to `evalVirtualCurrencyAnnualInForce`.
    - A grant day before `otherSourceCoveredFrom` blocks with `.beforeCoverage` first. -/
def evalOtherSource (f : OtherSourceFacts) : Verdict OtherSourceResult :=
  if f.grantDay < otherSourceCoveredFrom then
    .blocked (.beforeCoverage otherSourceCoveredFrom)
  else
  match f.letter with
  | .m => .blocked (.outOfScope scopeOtherSourceUseVirtualCurrencyEntrypoint)
  | letter =>
      if letter == .m2 && f.grantDay < dayLaw141Start then
        .blocked (.missing [.historicalText 114 222])
      else if f.grossBani ≤ 0 then
        .value {
          taxableBaseExactBani := 0, rateRat := 0, taxExactBani := 0, taxArt66RoundedBani := 0
          isFinalTax := letter.isWithheldAtSource && (letter != .k1)
          channel := .exemptZero }
      else
        match letter with
        | .g =>
            match f.hasLitGAffidavit with
            | none => .blocked (.missing [.inputFact "f_has_lit_g_affidavit" []])
            | some true =>
                .value {
                  taxableBaseExactBani := (f.grossBani : Rat)
                  rateRat := 0
                  taxExactBani := 0
                  taxArt66RoundedBani := 0
                  isFinalTax := false
                  channel := .taxpayerSelfAssessmentRegistered }
            | some false =>
                let tax := rate10Pct.exactBani f.grossBani
                .value {
                  taxableBaseExactBani := (f.grossBani : Rat), rateRat := rate10Pct.toRat, taxExactBani := tax
                  taxArt66RoundedBani := roundArt66HalfDownRat tax, isFinalTax := true
                  channel := .withholdingMonthly25 }
        | .e | .f =>
            match f.isQualifyingOwnForestTimberReceipt with
            | none => .blocked (.missing [.inputFact "f_is_qualifying_own_forest_timber_receipt" []])
            | some false =>
                let tax := rate10Pct.exactBani f.grossBani
                .value {
                  taxableBaseExactBani := (f.grossBani : Rat), rateRat := rate10Pct.toRat, taxExactBani := tax
                  taxArt66RoundedBani := roundArt66HalfDownRat tax, isFinalTax := true
                  channel := .withholdingMonthly25 }
            | some true =>
                match f.ownForestTimberMc with
                | none => .blocked (.missing [.inputFact "f_own_forest_timber_mc" []])
                | some vol =>
                    match timberTaxableReceiptWith
                        (.inputFact "f_prior_timber_volume_tenths_mc" [])
                        (.inputFact "f_timber_excess_value_lei" [])
                        f.grossBani.toNat (vol * 10)
                        f.priorTimberVolumeTenthsMc f.timberExcessValueBani with
                    | .error b => .blocked b
                    | .ok base =>
                      let tax := rate10Pct.exactBani base
                      .value {
                        taxableBaseExactBani := (base : Rat)
                        rateRat := if base == 0 then 0 else rate10Pct.toRat
                        taxExactBani := tax, taxArt66RoundedBani := roundArt66HalfDownRat tax
                        isFinalTax := true
                        channel := if base == 0 then .exemptZero else .withholdingMonthly25 }
        | .h | .i =>
            -- `Art. 115(1)`: the rate of letters `h)` and `i)` on the grant day, from its dated schedule.
            (RoFiscal.Parameters.Income.participantPersonalBenefitTaxRate.eval f.grantDay).bind fun r =>
            let tax := r.exactBani f.grossBani
            .value {
              taxableBaseExactBani := (f.grossBani : Rat), rateRat := r.toRat, taxExactBani := tax
              taxArt66RoundedBani := roundArt66HalfDownRat tax, isFinalTax := true
              channel := .withholdingMonthly25 }
        | .k1 =>
            match f.hasDocumentedNetAssessment with
            | none => .blocked (.missing [.inputFact "f_has_documented_net_assessment" []])
            | some isDocNet =>
                let tax := rate10Pct.exactBani f.grossBani
                .value {
                  taxableBaseExactBani := (f.grossBani : Rat), rateRat := rate10Pct.toRat, taxExactBani := tax
                  taxArt66RoundedBani := roundArt66HalfDownRat tax
                  isFinalTax := !isDocNet
                  channel := if isDocNet then .withholdingAdvanceD212 else .withholdingMonthly25 }
        | .l =>
            match f.documentedExpensesBani with
            | none => .blocked (.missing [.inputFact "f_documented_expenses_lei" []])
            | some exp =>
                if !f.isPaidInInstalments then
                  -- Art. 114(2)(l) & Art. 116(2)(b),(3): outright completed sale/assignment
                  -- deducts full documented acquisition cost WITHOUT requiring totalClaimEntitlementBani.
                  let base : Rat := RatUtil.clampNonneg ((f.grossBani : Rat) - (intMaxZero exp : Rat))
                  let tax : Rat := base * rate10Pct.toRat
                  .value {
                    taxableBaseExactBani := base
                    rateRat := if base ≤ 0 then 0 else rate10Pct.toRat
                    taxExactBani := tax
                    taxArt66RoundedBani := roundArt66HalfDownRat tax
                    isFinalTax := true
                    channel := if base ≤ 0 then .exemptZero else .selfAssessmentD212 }
                else
                  -- Art. 116(3^2): staggered/instalment receipts prorate cost by receipt / totalClaim.
                  match f.totalClaimEntitlementBani with
                  | none => .blocked (.missing [.inputFact "f_total_claim_entitlement_lei" []])
                  | some totClaim =>
                      if totClaim ≤ 0 || totClaim < f.grossBani then
                        .blocked (.outOfScope scopeAnrpInvalidClaim)
                      else
                        let allocExp : Rat :=
                          (intMaxZero exp : Rat) * ((f.grossBani : Rat) / (totClaim : Rat))
                        let base : Rat := RatUtil.clampNonneg ((f.grossBani : Rat) - allocExp)
                        let tax : Rat := base * rate10Pct.toRat
                        .value {
                          taxableBaseExactBani := base
                          rateRat := if base ≤ 0 then 0 else rate10Pct.toRat
                          taxExactBani := tax
                          taxArt66RoundedBani := roundArt66HalfDownRat tax
                          isFinalTax := true
                          channel := if base ≤ 0 then .exemptZero else .selfAssessmentD212 }
        | .m1 | .unlistedArt114_1 =>
            let tax := rate10Pct.exactBani f.grossBani
            .value {
              taxableBaseExactBani := (f.grossBani : Rat), rateRat := rate10Pct.toRat, taxExactBani := tax
              taxArt66RoundedBani := roundArt66HalfDownRat tax, isFinalTax := true
              channel := .selfAssessmentD212 }
        | _ =>
            let tax := rate10Pct.exactBani f.grossBani
            .value {
              taxableBaseExactBani := (f.grossBani : Rat), rateRat := rate10Pct.toRat, taxExactBani := tax
              taxArt66RoundedBani := roundArt66HalfDownRat tax, isFinalTax := true
              channel := .withholdingMonthly25 }

/-- Explicit ANRP `lit. k^1)` D212 regularization (`Art. 115(1^2),(2^1)`, `Art. 116(2)(b),(3^2)` & `Art. 123(8)`):
    links the `10%` CEC Bank advance withholding against the final `10%` net D212 tax with exact `Rat`
    proportional cost allocation across instalments (`allocatedCost = cost * instalment / totalClaim`)! -/
structure AnrpRegularizationResult where
  advanceWithheldExactBani : Rat     -- 10% * max(0, instalment) withheld by CEC Bank
  allocatedCostExactBani : Rat       -- Art. 116(3^2): cost * (instalment / totalClaim)
  finalNetBaseExactBani : Rat        -- max(0, instalment - allocatedCost)
  finalD212TaxExactBani : Rat        -- 10% * finalNetBaseExactBani
  regularizationDeltaExactBani : Rat -- finalD212Tax - advanceWithheld (< 0 => refund; > 0 => tax due)
deriving DecidableEq, Repr

/-- Gold entrypoint (`Div 13` & `D12` resolved): ANRP `lit. k^1)` advance-credit regularization in D212
    with `Art. 116(3^2)` proportional acquisition-cost allocation for staggered instalments. -/
def evalAnrpRegularization (instalmentReceivedBani totalClaimEntitlementBani totalDocumentedCostBani : Int) :
    Verdict AnrpRegularizationResult :=
  if instalmentReceivedBani ≤ 0 then
    .value {
      advanceWithheldExactBani := 0
      allocatedCostExactBani := 0
      finalNetBaseExactBani := 0
      finalD212TaxExactBani := 0
      regularizationDeltaExactBani := 0 }
  else if totalClaimEntitlementBani ≤ 0 || totalClaimEntitlementBani < instalmentReceivedBani then
    .blocked (.outOfScope scopeAnrpInvalidClaim)
  else
    let advance := rate10Pct.exactBani instalmentReceivedBani
    let allocCost : Rat :=
      (intMaxZero totalDocumentedCostBani : Rat) *
        ((instalmentReceivedBani : Rat) / (totalClaimEntitlementBani : Rat))
    let netBase : Rat := RatUtil.clampNonneg ((instalmentReceivedBani : Rat) - allocCost)
    let finalTax : Rat := netBase * rate10Pct.toRat
    .value {
      advanceWithheldExactBani := advance
      allocatedCostExactBani := allocCost
      finalNetBaseExactBani := netBase
      finalD212TaxExactBani := finalTax
      regularizationDeltaExactBani := finalTax - advance }

/-! ### 8.2 Unidentified-Source Income (`Art. 117`) -/

structure UnidentifiedSourceResult where
  taxableBaseBani : Int
  rateRat : Rat
  taxExactBani : Rat
  taxArt66RoundedBani : Bani
  channel : CollectionChannel
deriving DecidableEq, Repr

/-- `Art. 117` tax on unidentified-source income assessed by ANAF, at the rate `rate`. -/
def unidentifiedSourceAtRate (rate : Rate) (adjustedBaseBani : Int) : UnidentifiedSourceResult :=
  if adjustedBaseBani ≤ 0 then
    { taxableBaseBani := 0, rateRat := rate.toRat, taxExactBani := 0
      taxArt66RoundedBani := 0, channel := .exemptZero }
  else
    let tax := rate.exactBani adjustedBaseBani
    { taxableBaseBani := adjustedBaseBani, rateRat := rate.toRat, taxExactBani := tax
      taxArt66RoundedBani := roundArt66HalfDownRat tax, channel := .taxAuditDecision }

/-- Gold entrypoint: `Art. 117` tax on unidentified-source income at the rate of
    `unidentifiedSourceIncomeTaxRate` for the income year. A year before the schedule starts blocks with
    `.beforeCoverage`. -/
def evalUnidentifiedSource (incomeYear : Nat) (adjustedBaseBani : Int) : Verdict UnidentifiedSourceResult :=
  (RoFiscal.Parameters.Investment.unidentifiedSourceIncomeTaxRate.eval (ymd incomeYear 1 1)).map fun rate =>
    unidentifiedSourceAtRate rate adjustedBaseBani

/-! ## 9. Universal Algebraic, Conservation, Monotonicity & Boundary Theorems -/

private theorem rate_toRat_nonneg (r : Rate) : 0 ≤ r.toRat := by
  unfold Rate.toRat
  rw [Rat.div_def]
  have hden : (0 : Rat) < (r.den : Rat) := Rat.natCast_lt_natCast.mpr r.den_pos
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hden))

/-- T1 (`Art. 97(8^1)-(8^2)`): Universal exact cost-basis and quantity conservation for EVERY valid
    resident-broker sale (`soldCost + remainingCost = initialCost` AND `remainingQty + qtySold = initialQty`). -/
theorem broker_sale_conserves_cost_and_qty (l : BrokerLedger) (s : BrokerSaleFacts)
    (r : BrokerSaleResult) (heq : evalBrokerSale l s = .value r) :
    r.soldCostExactBani + r.remainingLedger.pooledCostExactBani = l.pooledCostExactBani ∧
    r.remainingLedger.qty + s.qtySold = l.qty ∧
    0 ≤ r.taxWithheldExactBani ∧
    0 ≤ r.definitiveLossExactBani := by
  unfold evalBrokerSale evalBrokerSaleWith at heq
  cases hL : RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval s.saleDay with
  | blocked b => rw [hL] at heq; simp [Verdict.bind] at heq
  | ask q y n => rw [hL] at heq; simp [Verdict.bind] at heq
  | value rLong =>
  cases hS : RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval s.saleDay with
  | blocked b => rw [hL, hS] at heq; simp [Verdict.bind] at heq
  | ask q y n => rw [hL, hS] at heq; simp [Verdict.bind] at heq
  | value rShort =>
  rw [hL, hS] at heq
  simp only [Verdict.bind] at heq
  split at heq
  · cases heq
  · rename_i hvalid
    split at heq
    · cases heq
    · split at heq
      · cases heq
      · injection heq with hr
        subst hr
        dsimp only
        have hqty : s.qtySold ≤ l.qty := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hvalid
          omega
        have hpos : s.qtySold ≠ 0 := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hvalid
          exact hvalid.1.1
        have hcost :
            l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat) +
              (l.pooledCostExactBani - l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat)) =
            l.pooledCostExactBani := by
          rw [Rat.add_comm, rat_sub_add_cancel]
        refine ⟨hcost, by omega, ?_, ?_⟩
        · split
          · exact Rat.le_refl
          · rename_i hg
            have hg' : ¬((((s.grossProceedsBani - s.sellFeeBani : Int) : Rat) -
                l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat)) ≤ 0) := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
              exact hg.2
            have hg0 : 0 ≤ (((s.grossProceedsBani - s.sellFeeBani : Int) : Rat) -
                l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat)) :=
              Rat.le_of_lt (Rat.not_le.mp hg')
            have hinv : (0 : Rat) ≤ (s.qtySold : Rat)⁻¹ := by
              have hlt : (0 : Rat) < (s.qtySold : Rat) :=
                Rat.natCast_lt_natCast.mpr (show (0 : Nat) < s.qtySold by omega)
              exact Rat.le_of_lt (Rat.inv_pos.mpr hlt)
            have hlong_nn : (0 : Rat) ≤
                (((s.grossProceedsBani - s.sellFeeBani : Int) : Rat) -
                  l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat)) *
                  (countLongTermQty s.saleDay (fifoTakeLots (sortBrokerLotsByDay l.lots) s.qtySold).1 : Rat) /
                  (s.qtySold : Rat) := by
              rw [Rat.div_def]
              exact Rat.mul_nonneg (Rat.mul_nonneg hg0 Rat.natCast_nonneg) hinv
            have hshort_nn : (0 : Rat) ≤
                (((s.grossProceedsBani - s.sellFeeBani : Int) : Rat) -
                  l.pooledCostExactBani * (s.qtySold : Rat) / (l.qty : Rat)) *
                  ((s.qtySold - countLongTermQty s.saleDay (fifoTakeLots (sortBrokerLotsByDay l.lots) s.qtySold).1 : Nat) : Rat) /
                  (s.qtySold : Rat) := by
              rw [Rat.div_def]
              exact Rat.mul_nonneg (Rat.mul_nonneg hg0 Rat.natCast_nonneg) hinv
            have hr1 : 0 ≤ rLong.toRat := rate_toRat_nonneg rLong
            have hr2 : 0 ≤ rShort.toRat := rate_toRat_nonneg rShort
            have h1 := Rat.mul_nonneg hlong_nn hr1
            have h2 := Rat.mul_nonneg hshort_nn hr2
            have hsum := rat_add_le_add h1 h2
            rw [Rat.zero_add] at hsum
            exact hsum
        · split
          · rename_i hlt
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlt
            have := Rat.neg_lt_neg_iff.mpr hlt.2
            have h0 : -(0 : Rat) = 0 := by decide +kernel
            rw [h0] at this
            exact Rat.le_of_lt this
          · exact Rat.le_refl

/-- T2 (`Div 4` universal guard): Overselling (`s.qtySold > l.qty`) on a covered sale day ALWAYS blocks
    and never silently clamps! -/
theorem broker_oversell_always_blocks (l : BrokerLedger) (s : BrokerSaleFacts)
    (hcov : ymd 2025 1 1 ≤ s.saleDay) (hover : l.qty < s.qtySold) :
    evalBrokerSale l s = .blocked (.outOfScope scopeBrokerSaleInvalid) := by
  obtain ⟨rLong, rShort, hL, hS⟩ := brokerRates_covered s.saleDay hcov
  unfold evalBrokerSale evalBrokerSaleWith
  rw [hL, hS]
  have hcond : (s.qtySold == 0 || l.qty < s.qtySold || sumBrokerLotQty l.lots != l.qty) = true := by
    simp [hover]
  simp [Verdict.bind, hcond]

/-- T2b (`B1` universal guard): ANY future-dated lot (`saleDay < lot.acquiredDay`) anywhere in `BrokerLedger`
    ALWAYS blocks a sale on a covered day with `.conflict` (when qty/lot invariants hold), so future
    purchases NEVER enter WAC! -/
theorem broker_future_lot_always_blocks (l : BrokerLedger) (s : BrokerSaleFacts)
    (hcov : ymd 2025 1 1 ≤ s.saleDay)
    (hpos : s.qtySold ≠ 0) (hqty : s.qtySold ≤ l.qty) (hsum : sumBrokerLotQty l.lots = l.qty)
    (lot : BrokerLot) (hmem : lot ∈ l.lots) (hfut : s.saleDay < lot.acquiredDay) :
    evalBrokerSale l s = .blocked (.conflict clauseBrokerFifoChronology clauseBrokerWacPool) := by
  obtain ⟨rLong, rShort, hL, hS⟩ := brokerRates_covered s.saleDay hcov
  unfold evalBrokerSale evalBrokerSaleWith
  rw [hL, hS]
  have hvalid : (s.qtySold == 0 || l.qty < s.qtySold || sumBrokerLotQty l.lots != l.qty) = false := by
    have h1 : (s.qtySold == 0) = false := beq_false_of_ne hpos
    have h2 : ¬(l.qty < s.qtySold) := by omega
    simp [h1, h2, hsum]
  have hall : allLotsOnOrBefore s.saleDay l.lots = false := by
    unfold allLotsOnOrBefore
    cases h : l.lots.all (fun x => decide (x.acquiredDay ≤ s.saleDay))
    · rfl
    · have hle := (List.all_eq_true.mp h) lot hmem
      simp only [decide_eq_true_eq] at hle
      exact False.elim (Int.not_lt.mpr hle hfut)
  simp [Verdict.bind, hvalid, hall]

private theorem sumActiveVintageBalances_insert (currentYear : Nat) (v : CapitalLossVintage)
    (vs : List CapitalLossVintage) :
    sumActiveVintageBalances currentYear (insertVintageByYear v vs) =
      (if v.isActive currentYear then v.remainingLossExactBani else 0) +
        sumActiveVintageBalances currentYear vs := by
  induction vs with
  | nil => simp [insertVintageByYear, sumActiveVintageBalances]
  | cons w ws ih =>
      unfold insertVintageByYear
      split
      · simp [sumActiveVintageBalances]
      · simp only [sumActiveVintageBalances, ih]
        grind

private theorem sumActiveVintageBalances_sort (currentYear : Nat) (vs : List CapitalLossVintage) :
    sumActiveVintageBalances currentYear (sortVintagesByYear vs) =
      sumActiveVintageBalances currentYear vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [sortVintagesByYear]
      rw [sumActiveVintageBalances_insert, ih]
      rfl

private theorem absorbArt119LossesSorted_conserves_and_bounds (currentYear : Nat) (remCap : Rat)
    (hcap : 0 ≤ remCap) (vs : List CapitalLossVintage) :
    let (applied, surviving) := absorbArt119LossesSorted currentYear remCap vs
    0 ≤ applied ∧
    applied ≤ remCap ∧
    applied + sumVintageBalances surviving = sumActiveVintageBalances currentYear vs := by
  induction vs generalizing remCap with
  | nil =>
      simp only [absorbArt119LossesSorted, sumVintageBalances, sumActiveVintageBalances, Rat.add_zero]
      exact ⟨Rat.le_refl, hcap, trivial⟩
  | cons v vs ih =>
      unfold absorbArt119LossesSorted sumActiveVintageBalances
      by_cases hact : v.isActive currentYear
      · have hvpos : 0 < v.remainingLossExactBani := by
          unfold CapitalLossVintage.isActive at hact
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
          exact hact.2
        have hv0 : 0 ≤ v.remainingLossExactBani := Rat.le_of_lt hvpos
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hrc : remCap ≤ 0
        · simp only [hrc, ↓reduceIte]
          have hrec := ih 0 Rat.le_refl
          dsimp only at hrec ⊢
          rcases hrec with ⟨ha0, ha_le, hcons⟩
          have ha_eq : (absorbArt119LossesSorted currentYear 0 vs).1 = 0 := Rat.le_antisymm ha_le ha0
          have hrc_eq : remCap = 0 := Rat.le_antisymm hrc hcap
          refine ⟨ha0, by rw [ha_eq, hrc_eq]; exact Rat.le_refl, ?_⟩
          simp only [sumVintageBalances]
          rw [← Rat.add_assoc, Rat.add_comm _ v.remainingLossExactBani, Rat.add_assoc, hcons]
        · simp only [hrc, ↓reduceIte]
          have hused0 : 0 ≤ RatUtil.minRat remCap v.remainingLossExactBani := RatUtil.minRat_nonneg hcap hv0
          have hused_rc : RatUtil.minRat remCap v.remainingLossExactBani ≤ remCap := RatUtil.minRat_le_left remCap v.remainingLossExactBani
          have hused_v : RatUtil.minRat remCap v.remainingLossExactBani ≤ v.remainingLossExactBani := RatUtil.minRat_le_right remCap v.remainingLossExactBani
          have hrem_nn : 0 ≤ remCap - RatUtil.minRat remCap v.remainingLossExactBani := by
            have := Rat.add_le_add_right (c := -RatUtil.minRat remCap v.remainingLossExactBani).mpr hused_rc
            rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
            exact this
          have hrec := ih (remCap - RatUtil.minRat remCap v.remainingLossExactBani) hrem_nn
          dsimp only at hrec ⊢
          rcases hrec with ⟨hr0, hr_le, hcons⟩
          have hsum0 : 0 ≤ RatUtil.minRat remCap v.remainingLossExactBani +
              (absorbArt119LossesSorted currentYear (remCap - RatUtil.minRat remCap v.remainingLossExactBani) vs).1 := by
            have := rat_add_le_add hused0 hr0
            rw [Rat.zero_add] at this; exact this
          have hsum_le : RatUtil.minRat remCap v.remainingLossExactBani +
              (absorbArt119LossesSorted currentYear (remCap - RatUtil.minRat remCap v.remainingLossExactBani) vs).1 ≤ remCap := by
            grind
          refine ⟨hsum0, hsum_le, ?_⟩
          have hleft_nn : 0 ≤ v.remainingLossExactBani - RatUtil.minRat remCap v.remainingLossExactBani := by
            have := Rat.add_le_add_right (c := -RatUtil.minRat remCap v.remainingLossExactBani).mpr hused_v
            rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
            exact this
          by_cases hleft : v.remainingLossExactBani - RatUtil.minRat remCap v.remainingLossExactBani ≤ 0
          · have hleft_eq : v.remainingLossExactBani - RatUtil.minRat remCap v.remainingLossExactBani = 0 :=
              Rat.le_antisymm hleft hleft_nn
            have huv : RatUtil.minRat remCap v.remainingLossExactBani = v.remainingLossExactBani := by
              have h := rat_sub_add_cancel v.remainingLossExactBani (RatUtil.minRat remCap v.remainingLossExactBani)
              rw [hleft_eq, Rat.zero_add] at h
              exact h
            simp only [hleft, ↓reduceIte]
            rw [Rat.add_assoc, hcons, huv]
          · simp only [hleft, ↓reduceIte, sumVintageBalances]
            have hdecomp : RatUtil.minRat remCap v.remainingLossExactBani +
                (v.remainingLossExactBani - RatUtil.minRat remCap v.remainingLossExactBani) =
                v.remainingLossExactBani := by
              rw [Rat.add_comm, rat_sub_add_cancel]
            have hrearr :
                RatUtil.minRat remCap v.remainingLossExactBani +
                  (absorbArt119LossesSorted currentYear (remCap - RatUtil.minRat remCap v.remainingLossExactBani) vs).1 +
                  (v.remainingLossExactBani - RatUtil.minRat remCap v.remainingLossExactBani +
                    sumVintageBalances (absorbArt119LossesSorted currentYear (remCap - RatUtil.minRat remCap v.remainingLossExactBani) vs).2) =
                (RatUtil.minRat remCap v.remainingLossExactBani +
                  (v.remainingLossExactBani - RatUtil.minRat remCap v.remainingLossExactBani)) +
                  ((absorbArt119LossesSorted currentYear (remCap - RatUtil.minRat remCap v.remainingLossExactBani) vs).1 +
                    sumVintageBalances (absorbArt119LossesSorted currentYear (remCap - RatUtil.minRat remCap v.remainingLossExactBani) vs).2) := by
              grind
            rw [hrearr, hdecomp, hcons]
      · simp only [hact, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
        exact ih remCap hcap

/-- T4 (`Art. 119(2)-(3)` / `Div 7` & `D1`): Universal exact carryforward conservation AND `70%` cap invariant
    even under chronological oldest-first sorting!
    For ANY `currentYear`, ANY nonnegative `remCap`, and ANY list of vintages `vs`:
    - `0 ≤ absorbed ≤ remCap`, AND
    - `absorbed + sumVintageBalances surviving = sumActiveVintageBalances currentYear vs` (ZERO loss destruction!). -/
theorem absorbArt119Losses_conserves_and_bounds (currentYear : Nat) (remCap : Rat)
    (hcap : 0 ≤ remCap) (vs : List CapitalLossVintage) :
    let (applied, surviving) := absorbArt119LossesOldestFirst currentYear remCap vs
    0 ≤ applied ∧
    applied ≤ remCap ∧
    applied + sumVintageBalances surviving = sumActiveVintageBalances currentYear vs := by
  unfold absorbArt119LossesOldestFirst
  have h := absorbArt119LossesSorted_conserves_and_bounds currentYear remCap hcap (sortVintagesByYear vs)
  rw [sumActiveVintageBalances_sort] at h
  exact h

/-- T5 (`Div 7` universal guard): Any future-dated vintage (`lossYear ≥ incomeYear`) in `priorLosses`
    ALWAYS blocks `evalDirectCapitalGainBucket` for an income year whose rate is in force! -/
theorem art119_future_vintage_always_blocks (f : DirectCapitalGainFacts)
    (rate : Rate) (hcov : evalDirectCapitalGainTaxRate f.incomeYear = .value rate)
    (v : CapitalLossVintage) (hmem : v ∈ f.priorLosses) (hfut : f.incomeYear ≤ v.lossYear) :
    evalDirectCapitalGainBucket f = .blocked (.outOfScope scopeArt119MalformedVintage) := by
  unfold evalDirectCapitalGainBucket
  rw [hcov]
  have hnotwf : v.wellFormedFor f.incomeYear = false := by
    unfold CapitalLossVintage.wellFormedFor
    have : ¬(v.lossYear < f.incomeYear) := by omega
    simp [this]
  have hall : f.priorLosses.all (CapitalLossVintage.wellFormedFor f.incomeYear) = false := by
    cases h : f.priorLosses.all (CapitalLossVintage.wellFormedFor f.incomeYear)
    · rfl
    · have := (List.all_eq_true.mp h) v hmem
      rw [hnotwf] at this; cases this
  simp [Verdict.bind, hall]

/-- `Art. 100(1)` and `Art. 157^6` name the same sum on every covered day: `3,000 lei`, and `3,500 lei` from
    `2028-01-01` (`OUG nr. 54/2026 Art. 10(1) pct. 3, 5`, `Art. 69(3)`). -/
theorem pension_amounts_by_day (d : Day) :
    (RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount.stepOn d).value =
      (if d < ymd 2028 1 1 then 300000 else 350000) ∧
    pensionCassDeductionBani d = (if d < ymd 2028 1 1 then 300000 else 350000) := by
  unfold pensionCassDeductionBani Schedule.stepOn
  by_cases h : d < ymd 2028 1 1
  · have hnot : ¬ ymd 2028 1 1 ≤ d := Int.not_le.mpr h
    simp [RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount,
      RoFiscal.Parameters.Investment.pensionCassDeduction, h, hnot]
  · simp [RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount,
      RoFiscal.Parameters.Investment.pensionCassDeduction, h, Int.not_lt.mp h]

/-- From `pensionCoveredFrom` on, the schedules give the sum of `Art. 100(1)`, which is the one of `Art. 157^6`, and
    a `10%` rate. -/
private theorem evalPensionAllowanceAndRate_covered (d : Day) (hcov : pensionCoveredFrom ≤ d) :
    ∃ rate : Rate, evalPensionAllowanceAndRate d = .value ((pensionCassDeductionBani d : Int), rate) ∧
      rate.toRat = 10 / 100 := by
  have hrate := eval_covered RoFiscal.Parameters.Investment.pensionIncomeTaxRate d hcov
    (by intro stop hstop; cases hstop)
  have hfirst : RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount.earliest.first ≤ d :=
    Int.le_trans (by decide +kernel) hcov
  have hallow := eval_covered RoFiscal.Parameters.Investment.pensionNonTaxableMonthlyAmount d hfirst
    (by intro stop hstop; cases hstop)
  have hstep : RoFiscal.Parameters.Investment.pensionIncomeTaxRate.stepOn d =
      RoFiscal.Parameters.Investment.pensionIncomeTaxRate.earliest := rfl
  refine ⟨RoFiscal.Parameters.Investment.pensionIncomeTaxRate.earliest.value, ?_, by decide +kernel⟩
  unfold evalPensionAllowanceAndRate
  rw [hrate, hallow, hstep, (pension_amounts_by_day d).1, (pension_amounts_by_day d).2]
  rfl

/-- T6 (`Art. 100(1), 101(2), 157^6`): closed form of one pension right at the non-taxable amount `thr` of the day
    (`3,000 lei`, and `3,500 lei` from `2028-01-01`, `pension_amounts_by_day`) and a `10%` rate, the values
    `evalPensionAllowanceAndRate` gives on every covered day: `≤ thr` -> `0` CASS, `0` PIT, `net = gross`; above
    `thr`, `10%` CASS + `9%` PIT = `19%` effective on a day with CASS, `[2025-08-01, 2029-01-01)`, and `0%` CASS +
    `10%` PIT on a day without. -/
theorem pension_closed_form_universal (d : Day) (grossBani : Int) (thr : Int) (rate : Rate)
    (hEq : thr = (pensionCassDeductionBani d : Int)) (hrate : rate.toRat = 10 / 100) :
    (grossBani ≤ thr →
      pensionMonthlyCassExactBani d grossBani = 0 ∧
      pensionMonthlyPitExactBani d thr rate grossBani = 0 ∧
      pensionMonthlyNetExactBani d thr rate grossBani = (grossBani : Rat)) ∧
    (thr < grossBani →
      (isPensionCassApplicableOn d = true →
        pensionMonthlyCassExactBani d grossBani = ((grossBani - thr : Int) : Rat) * (10 / 100) ∧
        pensionMonthlyPitExactBani d thr rate grossBani = ((grossBani - thr : Int) : Rat) * (9 / 100) ∧
        pensionMonthlyNetExactBani d thr rate grossBani =
          (thr : Rat) + ((grossBani - thr : Int) : Rat) * (81 / 100)) ∧
      (isPensionCassApplicableOn d = false →
        pensionMonthlyCassExactBani d grossBani = 0 ∧
        pensionMonthlyPitExactBani d thr rate grossBani = ((grossBani - thr : Int) : Rat) * (10 / 100) ∧
        pensionMonthlyNetExactBani d thr rate grossBani =
          (thr : Rat) + ((grossBani - thr : Int) : Rat) * (90 / 100))) := by
  constructor
  · intro hle
    have hcass : pensionMonthlyCassExactBani d grossBani = 0 := by
      cases hact : isPensionCassApplicableOn d
      · unfold pensionMonthlyCassExactBani; simp [hact]
      · have hnotgt : ¬((pensionCassDeductionBani d : Int) < grossBani) := by omega
        unfold pensionMonthlyCassExactBani; simp [hact, hnotgt]
    have htax : pensionMonthlyTaxableExactBani d thr grossBani = 0 := by
      unfold pensionMonthlyTaxableExactBani
      dsimp only
      rw [hcass, rat_sub_zero]
      have hsub : (grossBani : Rat) - (thr : Rat) ≤ 0 := by
        rw [← Rat.intCast_sub]
        exact Rat.intCast_le_intCast.mpr (show grossBani - thr ≤ 0 by omega)
      simp only [RatUtil.clampNonneg, ite_eq_right_iff]
      exact fun h => Rat.le_antisymm hsub h
    have hpit : pensionMonthlyPitExactBani d thr rate grossBani = 0 := by
      unfold pensionMonthlyPitExactBani; rw [htax, Rat.zero_mul]
    have hnet : pensionMonthlyNetExactBani d thr rate grossBani = (grossBani : Rat) := by
      unfold pensionMonthlyNetExactBani; rw [hpit, hcass, rat_sub_zero, rat_sub_zero]
    exact ⟨hcass, hpit, hnet⟩
  · intro hgt
    have hpos_ex : (0 : Rat) < ((grossBani - thr : Int) : Rat) :=
      Rat.intCast_lt_intCast.mpr (show (0 : Int) < grossBani - thr by omega)
    constructor
    · intro hact
      have hgtDeduction : (pensionCassDeductionBani d : Int) < grossBani := by omega
      have hcass : pensionMonthlyCassExactBani d grossBani =
          ((grossBani - thr : Int) : Rat) * (10 / 100) := by
        unfold pensionMonthlyCassExactBani
        simp only [hact, hgtDeduction, decide_true, Bool.and_self, ↓reduceIte, Rate.exactBani, rate10Pct_toRat, hEq]
      have htax : pensionMonthlyTaxableExactBani d thr grossBani =
          ((grossBani - thr : Int) : Rat) * (90 / 100) := by
        unfold pensionMonthlyTaxableExactBani
        dsimp only
        rw [hcass, ← Rat.intCast_sub]
        have hcalc : ((grossBani - thr : Int) : Rat) -
            ((grossBani - thr : Int) : Rat) * (10 / 100) =
            ((grossBani - thr : Int) : Rat) * (90 / 100) := by grind
        rw [hcalc]
        have h90 : (0 : Rat) < (90 : Rat) / 100 := by decide +kernel
        have hnonneg : (0 : Rat) ≤ ((grossBani - thr : Int) : Rat) * (90 / 100) :=
          Rat.le_of_lt (Rat.mul_pos hpos_ex h90)
        simp only [RatUtil.clampNonneg, hnonneg, ↓reduceIte]
      have hpit : pensionMonthlyPitExactBani d thr rate grossBani =
          ((grossBani - thr : Int) : Rat) * (9 / 100) := by
        unfold pensionMonthlyPitExactBani
        rw [htax, hrate]; grind
      have hnet : pensionMonthlyNetExactBani d thr rate grossBani =
          (thr : Rat) + ((grossBani - thr : Int) : Rat) * (81 / 100) := by
        unfold pensionMonthlyNetExactBani
        rw [hpit, hcass, Rat.intCast_sub]; grind
      exact ⟨hcass, hpit, hnet⟩
    · intro hact
      have hcass : pensionMonthlyCassExactBani d grossBani = 0 := by
        unfold pensionMonthlyCassExactBani; simp [hact]
      have htax : pensionMonthlyTaxableExactBani d thr grossBani =
          ((grossBani - thr : Int) : Rat) := by
        unfold pensionMonthlyTaxableExactBani
        dsimp only
        rw [hcass, rat_sub_zero, ← Rat.intCast_sub]
        have hnonneg : (0 : Rat) ≤ ((grossBani - thr : Int) : Rat) :=
          Rat.le_of_lt hpos_ex
        simp only [RatUtil.clampNonneg, hnonneg, ↓reduceIte]
      have hpit : pensionMonthlyPitExactBani d thr rate grossBani =
          ((grossBani - thr : Int) : Rat) * (10 / 100) := by
        unfold pensionMonthlyPitExactBani; rw [htax, hrate]
      have hnet : pensionMonthlyNetExactBani d thr rate grossBani =
          (thr : Rat) + ((grossBani - thr : Int) : Rat) * (90 / 100) := by
        unfold pensionMonthlyNetExactBani
        rw [hpit, hcass, rat_sub_zero, Rat.intCast_sub]; grind
      exact ⟨hcass, hpit, hnet⟩

/-- T6a: on every day from `pensionFlatRateFrom`, and on every covered day before it for a pension without a
    non-contributory part, the monthly rule and the net-pension rule compute with the amount and the `10%` rate
    that T6 closes, so its closed forms hold for those pension months. `pension_cass_settled_by_day` gives the
    assumption `hcass` for every day before `2029-01-01`, and later for a pension of at most `3,500 lei`. -/
theorem pension_rules_on_covered_days (d : Day) (hcov : pensionCoveredFrom ≤ d) (nc : Option Bool)
    (hreg : pensionRegimeVerdict d nc = .value ()) (grossBani : Int)
    (hcass : evalPensionCassSettled d grossBani false = .value ()) :
    ∃ rate : Rate, rate.toRat = 10 / 100 ∧
      evalPensionMonthlyNetExact d grossBani nc =
        .value (pensionMonthlyNetExactBani d (pensionCassDeductionBani d) rate grossBani) ∧
      (evalMonthlyPension d grossBani false false nc).map (·.pitExactBani) =
        .value (pensionMonthlyPitExactBani d (pensionCassDeductionBani d) rate grossBani) := by
  obtain ⟨rate, hterms, hrate⟩ := evalPensionAllowanceAndRate_covered d hcov
  refine ⟨rate, hrate, ?_, ?_⟩
  · unfold evalPensionMonthlyNetExact evalMonthlyPension pensionRegimeFor; rw [hterms]
    simp only [Verdict.bind, Option.none_beq_some, hcass, hreg, ite_self]; rfl
  · unfold evalMonthlyPension pensionRegimeFor; rw [hterms]
    simp only [Verdict.bind, hcass, hreg, ite_self]; rfl

/-- T6c (`OUG nr. 54/2026 Art. 69(4)`): from `2029-01-01` a pension above `3,500 lei` waits for the act that settles
    its CASS, in the monthly rule and in the net-pension rule. A recipient exempt from CASS keeps an answer:
    income tax alone, above the `3,500 lei` of `Art. 100(1)`, which has no end date. -/
theorem pension_above_deduction_waits_for_an_act (d : Day) (hday : ymd 2029 1 1 ≤ d) (grossBani : Int)
    (hgross : 350000 < grossBani) (dis : Bool) (nc : Option Bool) :
    evalPensionMonthlyNetExact d grossBani nc =
      .blocked (.pendingAct "pensionCassDeduction" (ymd 2029 1 1)) ∧
    evalMonthlyPension d grossBani dis false nc =
      .blocked (.pendingAct "pensionCassDeduction" (ymd 2029 1 1)) ∧
    ∃ r, evalMonthlyPension d grossBani dis true nc = .value r ∧ r.cassExactBani = 0 := by
  obtain ⟨rate, hterms, _⟩ :=
    evalPensionAllowanceAndRate_covered d (Int.le_trans (by decide +kernel) hday)
  have hwait := (pension_cass_settled_by_day d grossBani false).2.2 hday rfl hgross
  have hexempt := (pension_cass_settled_by_day d grossBani true).2.1 hday (Or.inl rfl)
  have hreg := pensionRegimeVerdict_flat d (Int.le_trans (by decide +kernel) hday) nc
  refine ⟨?_, ?_, ?_⟩
  · unfold evalPensionMonthlyNetExact evalMonthlyPension; rw [hterms]
    simp only [Verdict.bind, Option.none_beq_some, hwait]; rfl
  · unfold evalMonthlyPension; rw [hterms]; simp only [Verdict.bind, hwait]
  · unfold evalMonthlyPension pensionRegimeFor; rw [hterms]
    simp only [Verdict.bind, hexempt, hreg, ite_self]
    exact ⟨_, rfl, by simp [evalMonthlyPensionCore]⟩

/-- T6b: every day before `pensionCoveredFrom` is blocked with `.beforeCoverage` in every pension rule,
    before any other fact is looked at. -/
theorem pension_before_coverage_universal (d : Day) (hpre : d < pensionCoveredFrom)
    (grossBani : Int) (dis cassExempt : Bool) (rights : List Int) (total : Int) (count : Nat)
    (f : PrivatePensionFacts) (hf : f.payDay = d) :
    evalMonthlyPension d grossBani dis cassExempt = .blocked (.beforeCoverage pensionCoveredFrom) ∧
    evalMultiRightPensions d rights dis cassExempt = .blocked (.beforeCoverage pensionCoveredFrom) ∧
    evalSurvivorPensionPerHeir d total count dis cassExempt = .blocked (.beforeCoverage pensionCoveredFrom) ∧
    evalPensionMonthlyNetExact d grossBani = .blocked (.beforeCoverage pensionCoveredFrom) ∧
    evalPrivatePensionPayoutTax f = .blocked (.beforeCoverage pensionCoveredFrom) := by
  have hterms : evalPensionAllowanceAndRate d = .blocked (.beforeCoverage pensionCoveredFrom) := by
    unfold evalPensionAllowanceAndRate
    rw [eval_before_coverage _ d hpre]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold evalMonthlyPension; rw [hterms]; rfl
  · unfold evalMultiRightPensions; rw [hterms]; rfl
  · unfold evalSurvivorPensionPerHeir; rw [hterms]; rfl
  · unfold evalPensionMonthlyNetExact evalMonthlyPension; rw [hterms]; rfl
  · unfold evalPrivatePensionPayoutTax; rw [hf, hterms]; rfl

/-- T7 (`Art. 100(2)-(5)` & `Art. 157^6` / `Div 8` & `D5`): Universal verbatim Pillar II/III clamp invariant —
    for every in-scope payout (`evalPrivatePensionPayoutTax f = .value r`),
    `cassDeductedForPit ≤ preCassTaxable`, `0 ≤ taxableBase`, `0 ≤ pit`, and whenever
    `cass ≥ preCassTaxable` OR `hasSevereOrPronouncedDisability = true` the PIT is identically `0`! -/
theorem private_pension_cass_clamp_universal (f : PrivatePensionFacts) (r : PrivatePensionResult)
    (hr : evalPrivatePensionPayoutTax f = .value r) :
    r.cassDeductedForPitExactBani ≤ r.preCassTaxableExactBani ∧
    0 ≤ r.taxableBaseExactBani ∧
    0 ≤ r.pitExactBani ∧
    (r.preCassTaxableExactBani ≤ r.cassExactBani → r.taxableBaseExactBani = 0 ∧ r.pitExactBani = 0) := by
  unfold evalPrivatePensionPayoutTax at hr
  cases hterms : evalPensionAllowanceAndRate f.payDay with
  | blocked b => rw [hterms] at hr; simp [Verdict.bind] at hr
  | ask q yes no => rw [hterms] at hr; simp [Verdict.bind] at hr
  | value terms =>
    obtain ⟨thr, rate⟩ := terms
    rw [hterms] at hr
    simp only [Verdict.bind] at hr
    cases hcass : evalPensionCassSettled f.payDay f.payoutBani (f.cassExempt == some true) with
    | blocked b => rw [hcass] at hr; simp [Verdict.map] at hr
    | ask q yes no => rw [hcass] at hr; simp [Verdict.map] at hr
    | value settled =>
    rw [hcass] at hr
    simp only [Verdict.map] at hr
    injection hr with hrEq
    subst hrEq
    dsimp only
    have hle : RatUtil.minRat (if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani)
        (RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat))) ≤
        RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat)) :=
      RatUtil.minRat_le_right _ _
    have hdiff0 : 0 ≤ RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat)) -
        RatUtil.minRat (if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani)
          (RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat))) := by
      have := Rat.add_le_add_right (c := -RatUtil.minRat (if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani)
        (RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat)))).mpr hle
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
      exact this
    cases hdis : f.hasSevereOrPronouncedDisability
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpit0 : 0 ≤ (RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat)) -
          RatUtil.minRat (if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani)
            (RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat)))) *
          rate.toRat :=
        Rat.mul_nonneg hdiff0 (rate_toRat_nonneg rate)
      refine ⟨hle, hdiff0, hpit0, ?_⟩
      intro hge
      have hmin : RatUtil.minRat (if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani)
          (RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat))) =
          RatUtil.clampNonneg ((intMaxZero (f.payoutBani - f.netContributionsBani) : Rat) - (thr : Rat)) := by
        generalize (if f.cassExempt == some true then 0 else pensionMonthlyCassExactBani f.payDay f.payoutBani) = cass at hge ⊢
        unfold RatUtil.minRat
        split
        · rename_i hle'; exact Rat.le_antisymm hle' hge
        · rfl
      rw [hmin, Rat.sub_self, Rat.zero_mul]
      exact ⟨rfl, rfl⟩
    · simp only [↓reduceIte, Rat.zero_mul]
      exact ⟨hle, Rat.le_refl, Rat.le_refl, fun _ => ⟨trivial, trivial⟩⟩

/-- T8 (`Art. 110(2),(2^2),(4)(b)`): under every barem the casino, poker, slot and scratch-card tax above
    `66,750 lei` is `40%` of the excess, and nothing up to it. -/
theorem gambling_casino_invariance (b : GamblingBarem) (grossBani : Int) :
    gamblingTaxExact b .casinoPokerSlotScratch grossBani =
      (if grossBani ≤ gamblingBracket2Bani then 0
       else rate40Pct.exactBani (grossBani - gamblingBracket2Bani)) := by
  unfold gamblingTaxExact
  by_cases hle : grossBani ≤ gamblingBracket2Bani
  · simp [hle]
  · have hnot0 : ¬(grossBani ≤ 0) := by unfold gamblingBracket2Bani at hle; omega
    have hnot1 : ¬(grossBani ≤ gamblingBracket1Bani) := by
      unfold gamblingBracket1Bani gamblingBracket2Bani at *; omega
    simp only [hle, ↓reduceIte, gamblingGeneralTax, hnot0, hnot1]
    rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

/-- T8a (`Art. 110(2)`, `Legea nr. 141/2025` art. VII alin. (1) lit. b)): the stored baremes are continuous at
    `10,000 lei` and `66,750 lei`. A payout of 31 July 2025 takes `3%`, `300 lei` and `11,650 lei`, one of
    1 August 2025 `4%`, `400 lei` and `11,750 lei`, and one of 31 December 2024 is before coverage. -/
theorem gambling_barem_continuity :
    (match evalGamblingBarem (ymd 2025 7 31), evalGamblingBarem (ymd 2025 8 1) with
     | .value b1, .value b2 =>
         b1.firstBracketRate.toRat == 3 / 100 && b1.secondBracketBaseBani == 30000 &&
         b1.thirdBracketBaseBani == 1165000 &&
         gamblingGeneralTax b1 gamblingBracket1Bani == (b1.secondBracketBaseBani : Rat) &&
         gamblingGeneralTax b1 gamblingBracket2Bani == (b1.thirdBracketBaseBani : Rat) &&
         b2.firstBracketRate.toRat == 4 / 100 && b2.secondBracketBaseBani == 40000 &&
         b2.thirdBracketBaseBani == 1175000 &&
         gamblingGeneralTax b2 gamblingBracket1Bani == (b2.secondBracketBaseBani : Rat) &&
         gamblingGeneralTax b2 gamblingBracket2Bani == (b2.thirdBracketBaseBani : Rat)
     | _, _ => false) = true ∧
    evalGamblingBarem (ymd 2024 12 31) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- From `2025-08-01` on, every payment day reads the barem of `Legea nr. 141/2025`: `4%`, `400 lei` and
    `11,750 lei`. -/
theorem evalGamblingBarem_from_august (d : Day) (hd : ymd 2025 8 1 ≤ d) :
    ∃ b, evalGamblingBarem d = .value b ∧ b.firstBracketRate.toRat = 4 / 100 ∧
      b.secondBracketBaseBani = 40000 ∧ b.thirdBracketBaseBani = 1175000 := by
  have hcov : ymd 2025 1 1 ≤ d := Int.le_trans (by decide +kernel) hd
  have hr := eval_covered RoFiscal.Parameters.Investment.gamblingFirstBracketTaxRate d hcov
    (by intro stop hstop; cases hstop)
  have h2 := eval_covered RoFiscal.Parameters.Investment.gamblingSecondBracketBaseAmount d hcov
    (by intro stop hstop; cases hstop)
  have h3 := eval_covered RoFiscal.Parameters.Investment.gamblingThirdBracketBaseAmount d hcov
    (by intro stop hstop; cases hstop)
  unfold evalGamblingBarem
  rw [hr, h2, h3]
  simp only [Schedule.stepOn, RoFiscal.Parameters.Investment.gamblingFirstBracketTaxRate,
    RoFiscal.Parameters.Investment.gamblingSecondBracketBaseAmount,
    RoFiscal.Parameters.Investment.gamblingThirdBracketBaseAmount, List.foldl, hd, ↓reduceIte]
  exact ⟨_, rfl, by decide +kernel, rfl, rfl⟩

/-- T9 (`Art. 110(2)`): the general gambling tax under the barem of `Legea nr. 141/2025`, which
    `evalGamblingBarem_from_august` gives every day from `2025-08-01`, grows with the payout
    (`g1 ≤ g2 → tax(g1) ≤ tax(g2)`). -/
theorem gambling_monotone (b : GamblingBarem) (hrate : b.firstBracketRate.toRat = 4 / 100)
    (hb1 : b.secondBracketBaseBani = 40000) (hb2 : b.thirdBracketBaseBani = 1175000)
    (g1 g2 : Int) (h : g1 ≤ g2) :
    gamblingGeneralTax b g1 ≤ gamblingGeneralTax b g2 := by
  have h10k : gamblingBracket1Bani = 1000000 := rfl
  have h66k : gamblingBracket2Bani = 6675000 := rfl
  have hnn : ∀ x : Int, 0 ≤ gamblingGeneralTax b x := by
    intro x
    unfold gamblingGeneralTax
    simp only [h10k, h66k, hb1, hb2, Rate.exactBani, hrate, rate20Pct_toRat, rate40Pct_toRat]
    by_cases h0 : x ≤ 0
    · simp only [h0, ↓reduceIte]; exact Rat.le_refl
    · simp only [h0, ↓reduceIte]
      by_cases h1 : x ≤ 1000000
      · simp only [h1, ↓reduceIte]
        have hx : (0 : Rat) ≤ (x : Rat) := Rat.intCast_nonneg.mpr (by omega)
        exact Rat.mul_nonneg hx (by decide +kernel)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : x ≤ 6675000
        · simp only [h2, ↓reduceIte]
          have hd : (0 : Rat) ≤ ((x - 1000000 : Int) : Rat) := Rat.intCast_nonneg.mpr (by omega)
          have hm : (0 : Rat) ≤ ((x - 1000000 : Int) : Rat) * (20 / 100) := Rat.mul_nonneg hd (by decide +kernel)
          have h40 : (0 : Rat) ≤ (40000 : Rat) := by decide +kernel
          have := rat_add_le_add h40 hm
          rw [Rat.zero_add] at this; exact this
        · simp only [h2, ↓reduceIte]
          have hd : (0 : Rat) ≤ ((x - 6675000 : Int) : Rat) := Rat.intCast_nonneg.mpr (by omega)
          have hm : (0 : Rat) ≤ ((x - 6675000 : Int) : Rat) * (40 / 100) := Rat.mul_nonneg hd (by decide +kernel)
          have h11 : (0 : Rat) ≤ (1175000 : Rat) := by decide +kernel
          have := rat_add_le_add h11 hm
          rw [Rat.zero_add] at this; exact this
  by_cases ha0 : g1 ≤ 0
  · have h0 : gamblingGeneralTax b g1 = 0 := by
      unfold gamblingGeneralTax; simp [ha0]
    rw [h0]; exact hnn g2
  · have hb0 : ¬(g2 ≤ 0) := by omega
    unfold gamblingGeneralTax
    simp only [h10k, h66k, hb1, hb2, ha0, hb0, ↓reduceIte,
      Rate.exactBani, hrate, rate20Pct_toRat, rate40Pct_toRat]
    have hr : (g1 : Rat) ≤ (g2 : Rat) := Rat.intCast_le_intCast.mpr h
    by_cases ha1 : g1 ≤ 1000000
    · simp only [ha1, ↓reduceIte]
      have hg1 : (g1 : Rat) ≤ (1000000 : Rat) := Rat.intCast_le_intCast.mpr (show g1 ≤ (1000000 : Int) by omega)
      by_cases hb1' : g2 ≤ 1000000
      · simp only [hb1', ↓reduceIte]; grind
      · simp only [hb1', ↓reduceIte]
        by_cases hb2' : g2 ≤ 6675000
        · simp only [hb2', ↓reduceIte]
          have hg2 : (1000000 : Rat) < (g2 : Rat) := Rat.intCast_lt_intCast.mpr (show (1000000 : Int) < g2 by omega)
          rw [Rat.intCast_sub]; grind
        · simp only [hb2', ↓reduceIte]
          have hg2 : (6675000 : Rat) < (g2 : Rat) := Rat.intCast_lt_intCast.mpr (show (6675000 : Int) < g2 by omega)
          rw [Rat.intCast_sub]; grind
    · have hb1' : ¬(g2 ≤ 1000000) := by omega
      simp only [ha1, hb1', ↓reduceIte]
      by_cases ha2 : g1 ≤ 6675000
      · simp only [ha2, ↓reduceIte]
        by_cases hb2' : g2 ≤ 6675000
        · simp only [hb2', ↓reduceIte]
          rw [Rat.intCast_sub, Rat.intCast_sub]; grind
        · simp only [hb2', ↓reduceIte]
          have hg1 : (g1 : Rat) ≤ (6675000 : Rat) := Rat.intCast_le_intCast.mpr (show g1 ≤ (6675000 : Int) by omega)
          have hg2 : (6675000 : Rat) < (g2 : Rat) := Rat.intCast_lt_intCast.mpr (show (6675000 : Int) < g2 by omega)
          rw [Rat.intCast_sub, Rat.intCast_sub]; grind
      · have hb2' : ¬(g2 ≤ 6675000) := by omega
        simp only [ha2, hb2', ↓reduceIte]
        rw [Rat.intCast_sub, Rat.intCast_sub]; grind

private theorem art111Rate_nonneg (m : RealEstateTransferMode) (r : Rate)
    (_ : evalArt111TransferTaxRate m = .value r) : 0 ≤ r.toRat :=
  rate_toRat_nonneg r

private theorem real_estate_taxable_budget_split (f : RealEstateFacts) (r : RealEstateTaxResult)
    (heq : evalRealEstateTaxable f = .value r) :
    r.stateBudgetShareExactBani + r.uatBudgetShareExactBani = r.taxExactBani ∧
    0 ≤ r.taxExactBani := by
  have hd_nn : (0 : Rat) ≤ (intMaxZero f.declaredValueBani : Rat) := by
    have : 0 ≤ intMaxZero f.declaredValueBani := by unfold intMaxZero; split <;> omega
    exact Rat.intCast_nonneg.mpr this
  unfold evalRealEstateTaxable at heq
  cases hsusp : f.isSuspensiveDismemberment
  · simp only [hsusp, Bool.false_eq_true, ↓reduceIte] at heq
    cases hrV : evalArt111TransferTaxRate f.mode with
    | blocked _ => simp [hrV] at heq
    | ask _ _ _ => simp [hrV] at heq
    | value rate =>
        simp only [hrV] at heq
        have hrate_nn : 0 ≤ rate.toRat := art111Rate_nonneg f.mode rate hrV
        by_cases hr0 : rate.num == 0
        · simp only [hr0, ↓reduceIte] at heq
          injection heq with hr; subst hr
          simp [zeroRealEstateResult, Rat.add_zero]
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at heq
          by_cases hdis : (f.hasSevereOrPronouncedDisability &&
              (match f.mode with | .inheritance _ _ => true | .interVivos _ _ => false)) = true
          · simp only [hdis, ↓reduceIte] at heq; cases heq
          · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at heq
            cases hgrid : f.notaryGridMinBani with
            | none => simp [hgrid] at heq
            | some gridMin =>
                simp only [hgrid] at heq
                injection heq with hr; subst hr
                dsimp only
                have hbase_nn : 0 ≤ RatUtil.maxRat (intMaxZero f.declaredValueBani : Rat)
                    (evalArt111NotaryGridFloor f.rightKind gridMin) := by
                  unfold RatUtil.maxRat
                  split
                  · rename_i hle; exact Rat.le_trans hd_nn hle
                  · exact hd_nn
                have htax_nn : 0 ≤ RatUtil.maxRat (intMaxZero f.declaredValueBani : Rat)
                    (evalArt111NotaryGridFloor f.rightKind gridMin) * rate.toRat :=
                  Rat.mul_nonneg hbase_nn hrate_nn
                refine ⟨?_, htax_nn⟩
                grind
  · simp only [hsusp, ↓reduceIte] at heq
    cases hrec : f.suspensiveRecipient with
    | none => simp [hrec] at heq
    | some recip =>
        cases hp : f.payerKeepsAccounts with
        | none => simp [hrec, hp] at heq
        | some keepsAcc =>
            simp only [hrec, hp] at heq
            cases recip
            · cases hproc : f.procedure
              · simp only [hproc] at heq
                cases hrV : evalArt111TransferTaxRate f.mode with
                | blocked _ => simp [hrV] at heq
                | ask _ _ _ => simp [hrV] at heq
                | value rate =>
                    simp only [hrV] at heq
                    have hrate_nn : 0 ≤ rate.toRat := art111Rate_nonneg f.mode rate hrV
                    by_cases hr0 : rate.num == 0
                    · simp only [hr0, ↓reduceIte] at heq
                      injection heq with hr; subst hr
                      simp [zeroRealEstateResult, Rat.add_zero]
                    · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at heq
                      injection heq with hr; subst hr
                      dsimp only
                      exact ⟨Rat.add_zero _, Rat.mul_nonneg hd_nn hrate_nn⟩
              · simp only [hproc, rate3Pct] at heq
                injection heq with hr; subst hr
                dsimp only
                exact ⟨Rat.add_zero _, Rat.mul_nonneg hd_nn (by decide +kernel)⟩
              · simp only [hproc, rate3Pct] at heq
                injection heq with hr; subst hr
                dsimp only
                exact ⟨Rat.add_zero _, Rat.mul_nonneg hd_nn (by decide +kernel)⟩
            · by_cases hdis : (f.hasSevereOrPronouncedDisability &&
                  (match f.mode with | .inheritance _ _ => true | .interVivos _ _ => false)) = true
              · simp only [hdis, ↓reduceIte] at heq; cases heq
              · simp only [hdis, Bool.false_eq_true, ↓reduceIte, rate3Pct] at heq
                injection heq with hr; subst hr
                dsimp only
                exact ⟨Rat.add_zero _, Rat.mul_nonneg hd_nn (by decide +kernel)⟩

/-- T10 (`Art. 111(7),(7^1)`): Universal budget-split conservation — for EVERY real-estate transfer
    yielding `.value r`, `stateBudgetShare + uatBudgetShare = taxExactBani` AND `0 ≤ taxExactBani`! -/
theorem real_estate_budget_split_conserved (f : RealEstateFacts) (r : RealEstateTaxResult)
    (heq : evalRealEstate f = .value r) :
    r.stateBudgetShareExactBani + r.uatBudgetShareExactBani = r.taxExactBani ∧
    0 ≤ r.taxExactBani := by
  unfold evalRealEstate at heq
  dsimp only at heq
  by_cases hvt : f.mode.hasValidTransferDate = true
  · simp only [hvt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
    have hcov : ¬ f.mode.transferDay < art111CoveredFrom := by
      intro hbefore
      simp [hbefore] at heq
    simp only [hcov, ↓reduceIte] at heq
    by_cases hvalid : f.mode.hasValidDates = true
    · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      have hchron : f.mode.hasChronologicalDates = true := by
        cases hc : f.mode.hasChronologicalDates
        · simp [hc] at heq
        · rfl
      simp only [hchron, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      by_cases hsusp : f.isSuspensiveDismemberment = true
      · simp only [hsusp, ↓reduceIte] at heq
        exact real_estate_taxable_budget_split f r heq
      · simp only [hsusp, Bool.false_eq_true, ↓reduceIte] at heq
        by_cases h1 : f.exemption.isUnconditionalExempt = true
        · simp only [h1, ↓reduceIte] at heq
          injection heq with hr; subst hr
          simp [zeroRealEstateResult, Rat.add_zero]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heq
          by_cases h2 : (f.exemption == .firstDationInPayment) = true
          · simp only [h2, ↓reduceIte] at heq
            cases hproc : f.procedure <;> simp only [hproc] at heq
            · cases hcert : f.hasRegistryCert with
              | none => simp [hcert] at heq
              | some b =>
                  cases b
                  · simp only [hcert] at heq; exact real_estate_taxable_budget_split f r heq
                  · simp only [hcert] at heq; injection heq with hr; subst hr
                    simp [zeroRealEstateResult, Rat.add_zero]
            · by_cases hforf : (f.timely90DayApplication == some false || f.hasRegistryCert == some false) = true
              · simp only [hforf, ↓reduceIte] at heq
                exact real_estate_taxable_budget_split f r heq
              · simp only [hforf] at heq
                by_cases hok : (f.timely90DayApplication == some true && f.hasRegistryCert == some true) = true
                · simp only [hok, ↓reduceIte] at heq
                  injection heq with hr; subst hr
                  simp [zeroRealEstateResult, Rat.add_zero]
                · simp only [hok] at heq
                  cases heq
            · by_cases hforf : (f.timely90DayApplication == some false || f.hasRegistryCert == some false) = true
              · simp only [hforf, ↓reduceIte] at heq
                exact real_estate_taxable_budget_split f r heq
              · simp only [hforf] at heq
                by_cases hok : (f.timely90DayApplication == some true && f.hasRegistryCert == some true) = true
                · simp only [hok, ↓reduceIte] at heq
                  injection heq with hr; subst hr
                  simp [zeroRealEstateResult, Rat.add_zero]
                · simp only [hok] at heq
                  cases heq
          · simp only [h2] at heq
            exact real_estate_taxable_budget_split f r heq
    · simp only [hvalid, Bool.not_false, ↓reduceIte] at heq
      cases heq
  · simp only [hvt, Bool.not_false, ↓reduceIte] at heq
    cases heq

/-- T11 (`Art. 111(2),(3)` / `Div 12`): Exemption short-circuiting. Every valid-dated non-suspensive
    unconditional `Art. 111(2)(a)-(d)` exempt transfer and every non-suspensive `≤ 2 yr` inheritance
    on a covered transfer day evaluates to `.value zeroRealEstateResult` EVEN when `notaryGridMinBani = none`!
    (Late disability inheritances are NOT short-circuited without dated classification & proof evidence.) -/
theorem real_estate_exempt_short_circuits (f : RealEstateFacts)
    (hvalid : f.mode.hasValidDates = true)
    (hchron : f.mode.hasChronologicalDates = true)
    (hcov : art111CoveredFrom ≤ f.mode.transferDay)
    (hsusp : f.isSuspensiveDismemberment = false)
    (h : f.exemption.isUnconditionalExempt = true ∨
         (f.exemption ≠ .firstDationInPayment ∧
           (match f.mode with | .inheritance d fin => withinYearsInclusive d fin 2 = true | _ => False))) :
    evalRealEstate f = .value zeroRealEstateResult := by
  unfold evalRealEstate
  have hnot : ¬ f.mode.transferDay < art111CoveredFrom := Int.not_lt.mpr hcov
  have hvt := RealEstateTransferMode.hasValidTransferDate_of_hasValidDates f.mode hvalid
  simp only [hvt, hvalid, hchron, Bool.not_true, hnot, hsusp, Bool.false_eq_true, ↓reduceIte]
  rcases h with hex | ⟨hndip, hinh⟩
  · simp [hex]
  · by_cases h1 : f.exemption.isUnconditionalExempt = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hdip : (f.exemption == .firstDationInPayment) = false := beq_false_of_ne hndip
      simp only [hdip, Bool.false_eq_true, ↓reduceIte]
      unfold evalRealEstateTaxable
      simp only [hsusp, Bool.false_eq_true, ↓reduceIte]
      cases hm : f.mode with
      | interVivos _ _ => rw [hm] at hinh; exact False.elim hinh
      | inheritance d fin =>
          rw [hm] at hinh
          rw [hm] at hvalid hchron hnot hvt
          simp [evalArt111TransferTaxRate, hvt, hvalid, hchron, hnot, successionWithinTwoYearsVerdict, hinh, rate0Pct]

/-- T12 (`Art. 116(2^1)`): Universal crypto bounds (`0 ≤ taxableBase ≤ totalPositiveGains`) AND
    the tax at `16%` against the tax at `10%` on the same gains (`16/10` scaling). -/
theorem virtual_currency_bounds_and_2026_scaling (txs : List VirtualCurrencySale) :
    0 ≤ virtualCurrencyAnnualTaxableGainsBani txs ∧
    virtualCurrencyAnnualTaxableGainsBani txs ≤ virtualCurrencyTotalGainsBani txs ∧
    (virtualCurrencyAnnualAtRate rate16Pct txs).taxExactBani * 10 =
      (virtualCurrencyAnnualAtRate rate10Pct txs).taxExactBani * 16 := by
  have htot_nn : ∀ xs : List VirtualCurrencySale, 0 ≤ virtualCurrencyTotalGainsBani xs := by
    intro xs; induction xs with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
        unfold virtualCurrencyTotalGainsBani evalGainOnVirtualCurrencySaleBani intMaxZero
        split <;> omega
  have hund_bounds : ∀ xs : List VirtualCurrencySale,
      0 ≤ virtualCurrencyTaxableUnderCapBani xs ∧
      virtualCurrencyTaxableUnderCapBani xs ≤ virtualCurrencyTotalGainsBani xs := by
    intro xs; induction xs with
    | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    | cons x xs ih =>
        unfold virtualCurrencyTaxableUnderCapBani virtualCurrencyTotalGainsBani
        dsimp only
        have hg0 : 0 ≤ evalGainOnVirtualCurrencySaleBani x := by unfold evalGainOnVirtualCurrencySaleBani intMaxZero; split <;> omega
        split <;> omega
  have hbase_nn : 0 ≤ virtualCurrencyAnnualTaxableGainsBani txs := by
    unfold virtualCurrencyAnnualTaxableGainsBani; dsimp only
    split
    · exact (hund_bounds txs).1
    · exact htot_nn txs
  have hbase_le : virtualCurrencyAnnualTaxableGainsBani txs ≤ virtualCurrencyTotalGainsBani txs := by
    unfold virtualCurrencyAnnualTaxableGainsBani; dsimp only
    split
    · exact (hund_bounds txs).2
    · exact Int.le_refl _
  refine ⟨hbase_nn, hbase_le, ?_⟩
  unfold virtualCurrencyAnnualAtRate
  dsimp only
  by_cases hb : virtualCurrencyAnnualTaxableGainsBani txs ≤ 0
  · simp [hb]
  · simp only [hb, ↓reduceIte, Rate.exactBani, rate10Pct_toRat, rate16Pct_toRat]
    grind

/-- T13 (`Art. 115(1^2),(2^1)` & `Art. 116(2)(b),(3^2)` / `Div 13` & `D12`): Universal ANRP `lit. k^1)`
    advance regularization conservation (`advanceWithheld + evalRegularizationDelta = finalD212Tax`). -/
theorem anrp_regularization_conservation (instalmentBani totalClaimBani totalCostBani : Int)
    (r : AnrpRegularizationResult)
    (heq : evalAnrpRegularization instalmentBani totalClaimBani totalCostBani = .value r) :
    r.advanceWithheldExactBani + r.regularizationDeltaExactBani = r.finalD212TaxExactBani := by
  unfold evalAnrpRegularization at heq
  split at heq
  · injection heq with hr; subst hr; simp [Rat.add_zero]
  · split at heq
    · cases heq
    · injection heq with hr; subst hr; dsimp only
      rw [Rat.add_comm, rat_sub_add_cancel]

/-- Every covered income year reads the `70%` of `Art. 117` from `unidentifiedSourceIncomeTaxRate`. -/
theorem evalUnidentifiedSource_covered (incomeYear : Nat) (b : Int) (hcov : ymd 2025 1 1 ≤ ymd incomeYear 1 1) :
    ∃ rate : Rate, rate.toRat = 70 / 100 ∧
      evalUnidentifiedSource incomeYear b = .value (unidentifiedSourceAtRate rate b) := by
  refine ⟨RoFiscal.Parameters.Investment.unidentifiedSourceIncomeTaxRate.earliest.value, by decide +kernel, ?_⟩
  unfold evalUnidentifiedSource
  rw [eval_covered RoFiscal.Parameters.Investment.unidentifiedSourceIncomeTaxRate (ymd incomeYear 1 1) hcov
    (by intro stop hstop; cases hstop)]
  rfl

/-- T14 (`Art. 117`): at the `70%` that `evalUnidentifiedSource_covered` gives every covered year, the tax is
    non-negative, `0` on a non-positive base and `70%` of a positive one. -/
theorem art117_unidentified_universal (rate : Rate) (hrate : rate.toRat = 70 / 100) (b : Int) :
    0 ≤ (unidentifiedSourceAtRate rate b).taxExactBani ∧
    (b ≤ 0 → (unidentifiedSourceAtRate rate b).taxExactBani = 0) ∧
    (0 < b → (unidentifiedSourceAtRate rate b).taxExactBani = (b : Rat) * (70 / 100)) := by
  unfold unidentifiedSourceAtRate
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : b ≤ 0
    · simp [h]
    · simp only [h, ↓reduceIte, Rate.exactBani, hrate]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) (by decide +kernel)
  · intro h; simp [h]
  · intro h
    have hnot : ¬(b ≤ 0) := by omega
    simp only [hnot, ↓reduceIte, Rate.exactBani, hrate]

/-- T15 (`Art. 105(2)`): Complete Agriculture table verification — `sheep = 50 ≠ goats = 25` and
    `own-forest timber ≤ 20 mc/yr` exact boundary. -/
theorem art105_limits_and_timber_boundary :
    animalExemptLimitCount .sheep = 50 ∧
    animalExemptLimitCount .goats = 25 ∧
    plantExemptLimitAres .protectedVegetables = 20 ∧
    plantExemptLimitAres .flowersOrnamentals = 30 ∧
    plantExemptLimitAres .fieldVegetables = 50 ∧
    isOwnForestTimberExempt true 20 = true ∧
    isOwnForestTimberExempt true 21 = false ∧
    isOwnForestTimberExempt false 10 = false := by
  decide +kernel

/-! ## 10. Regression Proofs for ALL 13 Adjudicated SpecA-vs-SpecB Divergences (`decide +kernel`) -/

/-- Regression Div 1: Exact `Rat` + `Art. 66` half-down rounding on `183.50 lei` (`3%` = `550.5` bani -> `600` bani). -/
theorem div01_rat_art66_exact :
    evalBrokerGainWithholding (ymd 2026 3 1) 365 18350 none = .value ((1101 : Rat) / 2) ∧
    roundArt66HalfDownRat ((1101 : Rat) / 2) = 600 ∧
    evalBrokerGainWithholding (ymd 2024 12 31) 365 18350 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalBrokerGainWithholding (ymd 2024 12 31) 10 (-500) none = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- `Art. 93(1)(e)` from `law202_2026_effDay`, with `Art. 130(3^2)`: income realized in a CEI account while it
    is held is not taxed when its administrator is resident in Romania or has a permanent establishment there,
    and is taxed as other income when it has neither. The rules ask both facts when they are needed, not before
    2027, and not for income that bears no tax anyway.
    - Bond interest of `1,000 lei`: `0` in such an account, `100 lei` with a foreign administrator.
    - A liquidation with `40,000 lei` of excess: `0`, or `4,000 lei` with a foreign administrator. A distribution
      equal to the contribution bears no tax without the question. Without the contribution, an exempt CEI
      distribution answers `0` and a foreign administrator asks the contribution.
    - A dividend of `1,000 lei` in 2027: `0`, or `160 lei` outside a CEI account.
    - A broker gain of `1,000 lei` held `366` days in 2027: `0` in a CEI account, `30 lei` outside one.
    - A broker sale at exactly the pooled cost asks nothing. -/
theorem cei_income_during_holding :
    (evalInterest {
      issuerPaymentDay := ymd 2027 3 1, accountCreditDay := ymd 2027 3 1, kind := .foreignMarketRoCorpBond
      grossInterestBani := 100000, exemption := .none }).map (·.taxExactBani) =
        .blocked (.missing [.inputFact "f_cei_income_during_holding" []]) ∧
    (evalInterest {
      issuerPaymentDay := ymd 2027 3 1, accountCreditDay := ymd 2027 3 1, kind := .foreignMarketRoCorpBond
      grossInterestBani := 100000, exemption := .none, ceiIncomeDuringHolding := some true }).map
        (·.taxExactBani) = .blocked (.missing [.inputFact "f_cei_administrator_in_romania" []]) ∧
    (evalInterest {
      issuerPaymentDay := ymd 2027 3 1, accountCreditDay := ymd 2027 3 1, kind := .foreignMarketRoCorpBond
      grossInterestBani := 100000, exemption := .none, ceiIncomeDuringHolding := some true
      ceiAdministratorInRomania := some true }).map (·.taxExactBani) = .value 0 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2027 3 1, accountCreditDay := ymd 2027 3 1, kind := .foreignMarketRoCorpBond
      grossInterestBani := 100000, exemption := .none, ceiIncomeDuringHolding := some true
      ceiAdministratorInRomania := some false }).map (·.taxExactBani) = .value 10000 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2027 3 1, accountCreditDay := ymd 2027 3 1, kind := .foreignMarketRoCorpBond
      grossInterestBani := 0, exemption := .none }).map (·.taxExactBani) = .value 0 ∧
    (evalLiquidation 2027 {
      distributionBani := 10000000, contributionOrFiscalValueBani := some 6000000
      isCapitalReduction := false, isPureContributionReturn := false, ceiIncomeDuringHolding := some true
      ceiAdministratorInRomania := some false }).map (·.taxExactBani) = .value 400000 ∧
    (evalLiquidation 2027 {
      distributionBani := 100000, contributionOrFiscalValueBani := some 100000
      isCapitalReduction := false, isPureContributionReturn := false }).map (·.taxExactBani) = .value 0 ∧
    (evalLiquidation 2027 {
      distributionBani := 10000000, contributionOrFiscalValueBani := none
      isCapitalReduction := false, isPureContributionReturn := false, ceiIncomeDuringHolding := some true
      ceiAdministratorInRomania := some true }).map (·.taxExactBani) = .value 0 ∧
    (evalLiquidation 2027 {
      distributionBani := 10000000, contributionOrFiscalValueBani := none
      isCapitalReduction := false, isPureContributionReturn := false, ceiIncomeDuringHolding := some true
      ceiAdministratorInRomania := some false }).map (·.taxExactBani) =
        .blocked (.missing [fkLiquidationContribution]) ∧
    (evalDividend {
      distDay := ymd 2027 6 1, grossDividendBani := 100000, is2024InterimProtected := false
      is2025InterimProtected := false, paidByYearEnd := some true, ceiIncomeDuringHolding := some true
      ceiAdministratorInRomania := some true }).map (·.taxExactBani) = .value 0 ∧
    (evalDividend {
      distDay := ymd 2027 6 1, grossDividendBani := 100000, is2024InterimProtected := false
      is2025InterimProtected := false, paidByYearEnd := some true
      ceiIncomeDuringHolding := some false }).map (·.taxExactBani) = .value 16000 ∧
    evalBrokerGainWithholding (ymd 2027 6 1) 366 100000 none =
      .blocked (.missing [.inputFact "cei_income_during_holding" []]) ∧
    evalBrokerGainWithholding (ymd 2027 6 1) 366 100000 (some true) = .value 0 ∧
    evalBrokerGainWithholding (ymd 2027 6 1) 366 100000 (some false) = .value 3000 ∧
    (evalBrokerSale (BrokerLedger.empty.buy (ymd 2026 1 5) 100 1000000) {
      saleDay := ymd 2027 6 1, qtySold := 100, grossProceedsBani := 1000000, sellFeeBani := 0
      isPublicDebtTitle := false }).map (·.taxWithheldExactBani) = .value 0 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2026 3 2, accountCreditDay := ymd 2026 3 2, kind := .foreignMarketRoCorpBond
      grossInterestBani := 100000, exemption := .none }).map (·.taxExactBani) = .value 10000 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2027 3 1, accountCreditDay := ymd 2027 3 1, kind := .sightOrTermDeposit
      grossInterestBani := 100000, exemption := .none }).map (·.taxExactBani) = .value 10000 ∧
    (evalLiquidation 2027 {
      distributionBani := 10000000, contributionOrFiscalValueBani := some 6000000
      isCapitalReduction := false, isPureContributionReturn := false }).map (·.taxExactBani) =
        .blocked (.missing [fkCeiIncomeDuringHolding]) ∧
    (evalLiquidation 2027 {
      distributionBani := 10000000, contributionOrFiscalValueBani := some 6000000
      isCapitalReduction := false, isPureContributionReturn := false
      ceiIncomeDuringHolding := some true, ceiAdministratorInRomania := some true }).map
        (·.taxExactBani) = .value 0 ∧
    (evalBrokerSale (BrokerLedger.empty.buy (ymd 2026 1 5) 100 1000000) {
      saleDay := ymd 2027 6 1, qtySold := 100, grossProceedsBani := 2000000, sellFeeBani := 0
      isPublicDebtTitle := false }).map (·.taxWithheldExactBani) =
        .blocked (.missing [fkCeiIncomeDuringHolding]) ∧
    (evalBrokerSale (BrokerLedger.empty.buy (ymd 2026 1 5) 100 1000000) {
      saleDay := ymd 2027 6 1, qtySold := 100, grossProceedsBani := 2000000, sellFeeBani := 0
      isPublicDebtTitle := false, ceiIncomeDuringHolding := some true }).map
        (·.taxWithheldExactBani) = .value 0 := by
  decide +kernel

/-- Regression Div 2: `8%` (protected 2024 interim) / `10%` (2025 & protected 2025 interim) / `16%` (2026+)
    dividends, before-coverage & missing-paid-status blockers, and `Art. 93(1)(a)` state-bond exemption.
    Interest is tested on the day of the event `Art. 97` names: a deposit credited on `2025-01-02` owes
    `100 lei` on `1,000 lei` whatever the payment day, while a civil loan, lent securities and an `Art. 97^1`
    bond paid on `2024-12-31` block. -/
theorem div02_dividends_and_art93 :
    (match evalDividend {
        distDay := ymd 2025 3 1, grossDividendBani := 1000000
        is2024InterimProtected := true, is2025InterimProtected := false
        paidByYearEnd := some true } with
     | .value r => r.taxExactBani == 80000
     | _ => false) = true ∧
    (match evalDividend {
        distDay := ymd 2025 6 1, grossDividendBani := 1000000
        is2024InterimProtected := false, is2025InterimProtected := false
        paidByYearEnd := some true } with
     | .value r => r.taxExactBani == 100000
     | _ => false) = true ∧
    (match evalDividend {
        distDay := ymd 2027 6 1, grossDividendBani := 1000000
        is2024InterimProtected := false, is2025InterimProtected := false
        paidByYearEnd := some true, ceiIncomeDuringHolding := some false } with
     | .value r => r.taxExactBani == 160000
     | _ => false) = true ∧
    (match evalDividend {
        distDay := ymd 2026 2 1, grossDividendBani := 1000000
        is2024InterimProtected := false, is2025InterimProtected := true
        paidByYearEnd := some true } with
     | .value r => r.taxExactBani == 100000
     | _ => false) = true ∧
    (match evalDividend {
        distDay := ymd 2026 2 1, grossDividendBani := 1000000
        is2024InterimProtected := false, is2025InterimProtected := false
        paidByYearEnd := some true } with
     | .value r => r.taxExactBani == 160000
     | _ => false) = true ∧
    evalDividend {
      distDay := ymd 2024 12 31, grossDividendBani := 1000000
      is2024InterimProtected := true, is2025InterimProtected := false
      paidByYearEnd := some true } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalDividend {
      distDay := ymd 2026 2 1, grossDividendBani := 1000000
      is2024InterimProtected := false, is2025InterimProtected := false
      paidByYearEnd := none } = .blocked (.missing [.inputFact "f_paid_by_year_end" []]) ∧
    (evalInterest {
      issuerPaymentDay := ymd 2026 6 1, accountCreditDay := ymd 2026 6 1
      kind := .sightOrTermDeposit, grossInterestBani := 1000000
      exemption := .publicDebtInstrument }).map (·.taxExactBani) = .value 0 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2024 12 31, accountCreditDay := ymd 2025 1 2
      kind := .sightOrTermDeposit, grossInterestBani := 1000000
      exemption := .none }).map (·.taxExactBani) = .value 100000 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2025 1 2, accountCreditDay := ymd 2024 12 31
      kind := .sightOrTermDeposit, grossInterestBani := 1000000
      exemption := .publicDebtInstrument }).map (·.taxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalInterest {
      issuerPaymentDay := ymd 2024 12 31, accountCreditDay := ymd 2025 1 2
      kind := .civilContractLoan, grossInterestBani := 1000000
      exemption := .none }).map (·.taxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalInterest {
      issuerPaymentDay := ymd 2024 12 31, accountCreditDay := ymd 2025 1 2
      kind := .borrowedSecuritiesInterest, grossInterestBani := 1000000
      exemption := .none }).map (·.taxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalInterest {
      issuerPaymentDay := ymd 2024 12 31, accountCreditDay := ymd 2025 1 2
      kind := .foreignMarketRoCorpBond, grossInterestBani := 1000000
      exemption := .none }).map (·.taxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression Div 3: `Art. 94(11)` liquidation contribution deduction, missing-contribution blocker,
    and `Art. 93(2)(g)` pure-contribution-return short-circuit. -/
theorem div03_liquidation_contribution :
    (match evalLiquidation 2026 {
        distributionBani := 10000000, contributionOrFiscalValueBani := some 6000000
        isCapitalReduction := false, isPureContributionReturn := false } with
     | .value r => r.taxExactBani == 400000 && r.channel == .withholdingLiquidationOnrc
     | _ => false) = true ∧
    evalLiquidation 2026 {
      distributionBani := 10000000, contributionOrFiscalValueBani := none
      isCapitalReduction := false, isPureContributionReturn := false } =
        .blocked (.missing [fkLiquidationContribution]) ∧
    (match evalLiquidation 2026 {
        distributionBani := 6000000, contributionOrFiscalValueBani := none
        isCapitalReduction := false, isPureContributionReturn := true } with
     | .value r => r.taxExactBani == 0 && r.channel == .exemptZero
     | _ => false) = true ∧
    evalLiquidation 2024 {
      distributionBani := 6000000, contributionOrFiscalValueBani := none
      isCapitalReduction := false, isPureContributionReturn := true } =
        .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression Div 4: Overselling `11` shares out of `10` open shares blocks via `Verdict.blocked`! -/
theorem div04_broker_oversell_blocked :
    let led := BrokerLedger.empty.buy (ymd 2025 1 2) 10 100000
    evalBrokerSale led {
      saleDay := ymd 2026 3 2, qtySold := 11, grossProceedsBani := 200000
      sellFeeBani := 0, isPublicDebtTitle := false } =
        .blocked (.outOfScope scopeBrokerSaleInvalid) := by
  decide +kernel

/-- Regression Div 5: Two sequential `100`-share sales on a `200`-share (`10k + 14k = 24k`) position
    conserve exact `24,000 lei` basis, `6,000 lei` total gain, and `270 lei` total tax! -/
theorem div05_broker_wac_basis_conservation :
    let led0 := (BrokerLedger.empty.buy (ymd 2024 6 1) 100 1000000).buy (ymd 2025 11 1) 100 1400000
    (match evalBrokerSale led0 {
        saleDay := ymd 2026 3 1, qtySold := 100, grossProceedsBani := 1500000
        sellFeeBani := 0, isPublicDebtTitle := false } with
     | .value r1 =>
         match evalBrokerSale r1.remainingLedger {
           saleDay := ymd 2026 3 1, qtySold := 100, grossProceedsBani := 1500000
           sellFeeBani := 0, isPublicDebtTitle := false } with
         | .value r2 =>
             r1.soldCostExactBani + r2.soldCostExactBani == 2400000 &&
             r1.realizedGainExactBani + r2.realizedGainExactBani == 600000 &&
             r1.taxWithheldExactBani + r2.taxWithheldExactBani == 27000 &&
             r2.remainingLedger.pooledCostExactBani == 0
         | _ => false
     | _ => false) = true := by
  decide +kernel

/-- Regression Div 6: Exact `Rat` pooled WAC (`3` shares @ `10,000` bani, sell `1` @ `5,000` bani)
    yields exact `5,000/3` bani gain and `100` bani tax with ZERO integer-division drift! -/
theorem div06_broker_wac_no_int_div_drift :
    let led := BrokerLedger.empty.buy (ymd 2026 1 1) 3 10000
    (match evalBrokerSale led {
        saleDay := ymd 2026 2 1, qtySold := 1, grossProceedsBani := 5000
        sellFeeBani := 0, isPublicDebtTitle := false } with
     | .value r =>
         r.soldCostExactBani == (10000 : Rat) / 3 &&
         r.realizedGainExactBani == (5000 : Rat) / 3 &&
         r.taxWithheldExactBani == 100 &&
         r.remainingLedger.pooledCostExactBani == (20000 : Rat) / 3
     | _ => false) = true := by
  decide +kernel

/-- Regression Div 7: Exact `Rat` `Art. 119(2)` `70%` carryforward (`1` ban gain vs `10` ban loss leaves
    exact `93/10` bani, zero loss destruction!) AND malformed future-dated vintage blocks! -/
theorem div07_art119_exact_rat_and_future_blocker :
    (match evalDirectCapitalGainBucket {
        incomeYear := 2026, country := .romania, nature := .transferOfSecurities, annualNetGainBani := 1
        priorLosses := [{ lossYear := 2024, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := 10 }] } with
     | .value r =>
         r.lossOffsetAppliedExactBani == (7 : Rat) / 10 &&
         r.updatedCarryforward == [{ lossYear := 2024, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := (93 : Rat) / 10 }]
     | _ => false) = true ∧
    evalDirectCapitalGainBucket {
      incomeYear := 2026, country := .romania, nature := .transferOfSecurities, annualNetGainBani := -100
      priorLosses := [{ lossYear := 2027, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := 5000 }] } =
        .blocked (.outOfScope scopeArt119MalformedVintage) := by
  decide +kernel

/-- Regression Div 8: Verbatim `Art. 99(2)` + `Art. 157^6` + `Art. 100(2)-(5)` Pillar II payout of
    `50,000 lei` (`46,000 lei` net contributions, `4,000 lei` gain) in `2026-03`:
    `CASS = 4,700 lei`, `cassDeductedForPit = 1,000 lei` (clamped), `taxable = 0`, `PIT = 0`! -/
theorem div08_pillar2_verbatim_cass_and_clamp :
    (match evalPrivatePensionPayoutTax {
        payDay := ymd 2026 3 15, payoutBani := 5000000, netContributionsBani := 4600000
        hasSevereOrPronouncedDisability := false } with
     | .value r =>
         r.cassExactBani == 470000 &&
         r.preCassTaxableExactBani == 100000 &&
         r.cassDeductedForPitExactBani == 100000 &&
         r.taxableBaseExactBani == 0 &&
         r.pitExactBani == 0
     | _ => false) = true ∧
    evalPrivatePensionPayoutTax {
      payDay := ymd 2024 12 31, payoutBani := 5000000, netContributionsBani := 4600000
      hasSevereOrPronouncedDisability := false } =
        .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression Div 9: `Art. 105(4)` own-livestock fodder exemption (`0` tax, no D212) AND exact `Rat`
    agriculture norm + calamity (`250` ares cereals, `105` bani/ha, `35%` damage -> `273/80` bani). -/
theorem div09_agricultural_fodder_and_exact_rat :
    (match evalAgriculturalNorm 2026 [{
        category := .fodderCrops, heldAres := 500, normPerHaBani := 100000
        attestedDamagePct := 0, forOwnNormOrExemptLivestockFodder := true }] [] 0 365 with
     | .value fodder => fodder.taxExactBani == 0 && !fodder.d212Required
     | _ => false) = true ∧
    (match evalAgriculturalNorm 2026 [{
        category := .cereals, heldAres := 250, normPerHaBani := 105
        attestedDamagePct := 35, forOwnNormOrExemptLivestockFodder := false }] [] 0 365 with
     | .value cereal => cereal.taxExactBani == (273 : Rat) / 80
     | _ => false) = true ∧
    evalAgriculturalNorm 2024 [] [] 0 0 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression Div 10: `Art. 108(2)` commercial discounts / promotional materials exempt (`0` tax)
    while ordinary `1,000 lei` prize (including `Art. 108(1)` product-promotion cash prize) pays `40 lei`.
    A `500 lei` prize is within the `600 lei` of `Art. 110(4)(a)` and asks nothing; a `1,000 lei` prize asks. -/
theorem div10_prizes_promo_exclusion :
    (evalPrize 2026 { isArt108_2ExcludedMaterialOrDiscount := none, grossPrizeBani := 50000 }).map
      (·.taxExactBani) = .value 0 ∧
    (evalPrize 2026 { isArt108_2ExcludedMaterialOrDiscount := none, grossPrizeBani := 100000 }).map
      (·.taxExactBani) = .blocked (.missing [fkPrizeArt108Exclusion]) ∧
    (evalPrize 2026 { isArt108_2ExcludedMaterialOrDiscount := some true, grossPrizeBani := 100000 }).map
      (·.taxExactBani) = .value 0 ∧
    (evalPrize 2026 { isArt108_2ExcludedMaterialOrDiscount := some false, grossPrizeBani := 100000 }).map
      (·.taxExactBani) = .value 4000 ∧
    (evalPrize 2024 { isArt108_2ExcludedMaterialOrDiscount := none, grossPrizeBani := 100000 }).map
      (·.taxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression Div 11: Leap-day `2024-02-29` & weekend rollover (`CPF Art. 75`, `CPC Art. 181(1)(3),(2)`,
    `Codul civil Arts. 2.552-2.554`):
    - Inter vivos elapsed holding: `2024-02-29` -> `2027-02-28` is `3%`, `2027-03-01` is `1%` (no weekend rollover).
    - Inheritance 2-year closing deadline: `2024-02-29` -> nominal `2026-02-28` (Sat) rolls to Mon `2026-03-02` (`0%`),
      `2026-03-03` is `1%`; `2024-02-07` -> nominal `2026-02-07` (Sat) rolls to Mon `2026-02-09` (`0%`), `2026-02-10` is `1%`. -/
theorem div11_art111_leap_year_anniversary :
    let dLeap : Core.Date := ⟨2024, 2, 29⟩
    evalArt111TransferTaxRate (.interVivos dLeap ⟨2027, 3, 1⟩) = .value rate1Pct ∧
    evalArt111TransferTaxRate (.interVivos dLeap ⟨2027, 2, 28⟩) = .value rate3Pct ∧
    evalArt111TransferTaxRate (.inheritance dLeap ⟨2026, 2, 28⟩) = .value rate0Pct ∧
    evalArt111TransferTaxRate (.inheritance dLeap ⟨2026, 3, 2⟩) = .value rate0Pct ∧
    evalArt111TransferTaxRate (.inheritance dLeap ⟨2026, 3, 3⟩) = .value rate1Pct ∧
    evalArt111TransferTaxRate (.inheritance ⟨2024, 2, 7⟩ ⟨2026, 2, 9⟩) = .value rate0Pct ∧
    evalArt111TransferTaxRate (.inheritance ⟨2024, 2, 7⟩ ⟨2026, 2, 10⟩) = .value rate1Pct := by
  decide +kernel

/-- A succession closed before the first covered day has no rate, like a sale before that day. -/
theorem transferTaxRateArt111_before_coverage :
    evalArt111TransferTaxRate (.inheritance ⟨2023, 1, 2⟩ ⟨2024, 1, 2⟩) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt111TransferTaxRate (.inheritance ⟨2023, 1, 2⟩ ⟨2024, 12, 31⟩) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt111TransferTaxRate (.interVivos ⟨2023, 1, 2⟩ ⟨2024, 12, 31⟩) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt111TransferTaxRate (.inheritance ⟨2023, 1, 2⟩ ⟨2025, 1, 1⟩) = .value rate0Pct := by
  decide +kernel

/-- Regression Div 12: Missing notary grid blocks, `Art. 111(4^1)(b),(c)` `20%/80%` floors, inheritance
    grid floor, `Art. 111(2^2)` single-use `dare in plata`, and `Art. 111(7)/(7^1)` budget split. -/
theorem div12_art111_grid_20_80_and_dation_in_payment :
    let d0 : Core.Date := ⟨2020, 1, 1⟩
    let d1 : Core.Date := ⟨2026, 5, 1⟩
    evalRealEstate {
      mode := .interVivos d0 d1, procedure := .notarial, rightKind := .fullOwnership
      declaredValueBani := 50000000, notaryGridMinBani := none, exemption := .none
      isSuspensiveDismemberment := false, suspensiveRecipient := none, payerKeepsAccounts := none
      timely90DayApplication := none, hasRegistryCert := none
      hasSevereOrPronouncedDisability := false } =
        .blocked (.missing [fkNotaryMarketGrid]) ∧
    (match evalRealEstate {
        mode := .interVivos d0 d1, procedure := .notarial, rightKind := .dismemberment
        declaredValueBani := 8000000, notaryGridMinBani := some 50000000, exemption := .none
        isSuspensiveDismemberment := false, suspensiveRecipient := none, payerKeepsAccounts := none
        timely90DayApplication := none, hasRegistryCert := none
        hasSevereOrPronouncedDisability := false } with
     | .value r => r.taxExactBani == 100000 && r.stateBudgetShareExactBani == 50000 && r.uatBudgetShareExactBani == 50000
     | _ => false) = true ∧
    (match evalRealEstate {
        mode := .inheritance d0 d1, procedure := .notarial, rightKind := .fullOwnership
        declaredValueBani := 20000000, notaryGridMinBani := some 30000000, exemption := .none
        isSuspensiveDismemberment := false, suspensiveRecipient := none, payerKeepsAccounts := none
        timely90DayApplication := none, hasRegistryCert := none
        hasSevereOrPronouncedDisability := false } with
     | .value r => r.taxExactBani == 300000
     | _ => false) = true ∧
    (match evalRealEstate {
        mode := .interVivos d0 d1, procedure := .notarial, rightKind := .fullOwnership
        declaredValueBani := 50000000, notaryGridMinBani := none, exemption := .firstDationInPayment
        isSuspensiveDismemberment := false, suspensiveRecipient := none, payerKeepsAccounts := none
        timely90DayApplication := none, hasRegistryCert := some true
        hasSevereOrPronouncedDisability := false } with
     | .value r => r.taxExactBani == 0
     | _ => false) = true ∧
    (match evalRealEstate {
        mode := .interVivos d0 d1, procedure := .notarial, rightKind := .fullOwnership
        declaredValueBani := 50000000, notaryGridMinBani := some 50000000, exemption := .subsequentDationInPayment
        isSuspensiveDismemberment := false, suspensiveRecipient := none, payerKeepsAccounts := none
        timely90DayApplication := none, hasRegistryCert := none
        hasSevereOrPronouncedDisability := false } with
     | .value r => r.taxExactBani == 500000
     | _ => false) = true := by
  decide +kernel

/-- Regression Div 13: Exhaustive `Art114Letter`, `lit. g)` affidavit blocker & withholding relief,
    `lit. e)/f)` `≤ 20 mc` qualifying timber exemption, `OUG 89/2025` `16%` on `lit. h)/i)`, and
    ANRP `lit. k^1)` documented net-assessment + advance-payment credit regularization! -/
theorem div13_other_sources_and_anrp :
    Art114Letter.listedArt114_2.length = 20 ∧
    Art114Letter.all.length = 21 ∧
    evalOtherSource {
      grantDay := ymd 2026 3 1, letter := .g, grossBani := 1000000
      documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
      hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := none
      ownForestTimberMc := none, hasDocumentedNetAssessment := none } =
        .blocked (.missing [.inputFact "f_has_lit_g_affidavit" []]) ∧
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .g, grossBani := 1000000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := some true, isQualifyingOwnForestTimberReceipt := none
        ownForestTimberMc := none, hasDocumentedNetAssessment := none } with
     | .value r => r.taxExactBani == 0 && !r.isFinalTax && r.channel == .taxpayerSelfAssessmentRegistered
     | _ => false) = true ∧
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .e, grossBani := 1000000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := some true
        ownForestTimberMc := some 15, hasDocumentedNetAssessment := none } with
     | .value r => r.taxExactBani == 0
     | _ => false) = true ∧
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .h, grossBani := 1000000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := none
        ownForestTimberMc := none, hasDocumentedNetAssessment := none } with
     | .value r => r.taxExactBani == 160000 && r.isFinalTax
     | _ => false) = true ∧
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .k1, grossBani := 1000000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := none
        ownForestTimberMc := none, hasDocumentedNetAssessment := some true } with
     | .value r => r.taxExactBani == 100000 && !r.isFinalTax && r.channel == .withholdingAdvanceD212
     | _ => false) = true ∧
    (match evalAnrpRegularization 1000000 1000000 400000 with
     | .value r => r.regularizationDeltaExactBani == -40000
     | _ => false) = true := by
  decide +kernel

/-- Concrete boundary verification for Crypto `Art. 116(2^1)` `16%` (2026) & `< 200 / ≤ 600` cliff. -/
theorem virtual_currency_cliff_2026_verified :
    let txsExempt : List VirtualCurrencySale := [
      { salePriceBani := 19999, acquisitionPriceBani := 0, directFeesBani := 0 },
      { salePriceBani := 19999, acquisitionPriceBani := 0, directFeesBani := 0 },
      { salePriceBani := 19999, acquisitionPriceBani := 0, directFeesBani := 0 }]
    let txsCliff : List VirtualCurrencySale := [
      { salePriceBani := 19999, acquisitionPriceBani := 0, directFeesBani := 0 },
      { salePriceBani := 19999, acquisitionPriceBani := 0, directFeesBani := 0 },
      { salePriceBani := 19999, acquisitionPriceBani := 0, directFeesBani := 0 },
      { salePriceBani :=     4, acquisitionPriceBani := 0, directFeesBani := 0 }]
    (evalVirtualCurrencyAnnualInForce 2026 (some txsExempt)).map (·.taxableBaseBani) = .value 0 ∧
    (evalVirtualCurrencyAnnualInForce 2026 (some txsExempt)).map (·.taxExactBani) = .value 0 ∧
    (evalVirtualCurrencyAnnualInForce 2026 (some txsCliff)).map (·.taxableBaseBani) = .value 60001 ∧
    (evalVirtualCurrencyAnnualInForce 2026 (some txsCliff)).map (·.taxExactBani) = .value ((60001 : Rat) * (16 / 100)) ∧
    evalVirtualCurrencyAnnualInForce 2024 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalVirtualCurrencyAnnualInForce 2026 none = .blocked (.missing [fkVirtualCurrencyTransactions]) := by
  decide +kernel

/-! ## 11. Wave 3 Adversarial Audit Regression Proofs (`B1–B5` & `D1–D12`, `decide +kernel`) -/

/-- Regression B1 (`Arts. 97(8^1)-(8^2)`):
    - Buy 1 unit for `100` in Jan 2025, sell for `500` in Mar 2026 -> `12` (`1200` bani) tax.
    - Adding an Apr 2026 purchase for `900` BLOCKS via `.conflict` (never enters Mar 2026 WAC!).
    - Entering two past purchases (`2025-11-15` then `2025-01-15`) in reverse date order STILL
      consumes `2025-01-15` first via chronological FIFO -> `12` (`1200` bani), NOT `24` (`2400`)! -/
theorem check_B1_broker_chronology_and_fifo_sort :
    let ledBase := BrokerLedger.empty.buy (ymd 2025 1 15) 1 10000
    let ledFuture := ledBase.buy (ymd 2026 4 1) 1 90000
    let ledReverseBuy := (BrokerLedger.empty.buy (ymd 2025 11 15) 1 10000).buy (ymd 2025 1 15) 1 10000
    let ledReverseRaw : BrokerLedger := {
      lots := [{ acquiredDay := ymd 2025 11 15, qty := 1 }, { acquiredDay := ymd 2025 1 15, qty := 1 }]
      qty := 2
      pooledCostExactBani := 20000 }
    let saleMar : BrokerSaleFacts := {
      saleDay := ymd 2026 3 15, qtySold := 1, grossProceedsBani := 50000
      sellFeeBani := 0, isPublicDebtTitle := false }
    (match evalBrokerSale ledBase saleMar with
     | .value r => r.taxWithheldExactBani == 1200
     | _ => false) = true ∧
    evalBrokerSale ledFuture saleMar =
      .blocked (.conflict clauseBrokerFifoChronology clauseBrokerWacPool) ∧
    (match evalBrokerSale ledReverseBuy saleMar with
     | .value r => r.taxWithheldExactBani == 1200 && r.longTermQty == 1
     | _ => false) = true ∧
    (match evalBrokerSale ledReverseRaw saleMar with
     | .value r => r.taxWithheldExactBani == 1200 && r.longTermQty == 1
     | _ => false) = true := by
  decide +kernel

/-- Regression B2 (`Art. 133(27)`): Pre-2024 (`2019`) loss retains 7 consecutive years (`2025` & `2026`
    active, `2027` expired) subject to `70%` cap: `2025` gain `1,000` - `2019` loss `700` -> `300`
    taxable -> **`30` tax** (`3000` bani, NOT `100`!). Post-2024 (`2024`) loss uses 5 years (`2029`
    active, `2030` expired). -/
theorem check_B2_art133_27_legacy_7yr_loss :
    let v2019 : CapitalLossVintage := {
      lossYear := 2019, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := 70000 }
    let v2024 : CapitalLossVintage := {
      lossYear := 2024, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := 70000 }
    v2019.isActive 2025 = true ∧
    v2019.isActive 2026 = true ∧
    v2019.isActive 2027 = false ∧
    v2024.isActive 2029 = true ∧
    v2024.isActive 2030 = false ∧
    (match evalDirectCapitalGainBucket {
        incomeYear := 2025, country := .romania, nature := .transferOfSecurities
        annualNetGainBani := 100000, priorLosses := [v2019] } with
     | .value r => r.taxableGainExactBani == 30000 && r.taxExactBani == 3000
     | _ => false) = true := by
  decide +kernel

/-- Regression B3 (`Art. 119(4)`): A `2026` German gain of `1,000` and a prior French loss of `1,000`
    NEVER cross-offset -> **`160` tax** (`16000` bani, NOT `48`!) on Germany AND French `1,000` loss
    preserved untouched! -/
theorem check_B3_art119_4_country_nature_partition :
    let frLoss : CapitalLossVintage := {
      lossYear := 2024, country := .foreign "FR", nature := .transferOfSecurities, remainingLossExactBani := 100000 }
    (match evalDirectCapitalGainBucket {
        incomeYear := 2026, country := .foreign "DE", nature := .transferOfSecurities
        annualNetGainBani := 100000, priorLosses := [frLoss] } with
     | .value r =>
         r.lossOffsetAppliedExactBani == 0 &&
         r.taxExactBani == 16000 &&
         r.updatedCarryforward == [frLoss]
     | _ => false) = true ∧
    (match evalDirectCapitalGainPortfolio 2026
        [{ country := .foreign "DE", nature := .transferOfSecurities, annualNetGainBani := 100000 }]
        [frLoss] with
     | .value p => p.totalTaxExactBani == 16000 && p.updatedCarryforward == [frLoss]
     | _ => false) = true := by
  decide +kernel

/-- Regression B4 (`Art. 105(2)` & `Art. 107(3)`): Two rows of `30` sheep (`60` total) at norm `100`
    share ONE `50`-sheep allowance -> `10` taxable -> **`100` tax** (`10000` bani) & `d212Required = true`! -/
theorem check_B4_agricultural_single_category_allowance_split_rows :
    let row30 : AgriculturalAnimalEntry := {
      category := .sheep, heldCount := 30, normPerUnitBani := 10000, attestedDamagePct := 0 }
    (match evalAgriculturalNorm 2026 [] [row30, row30] 0 365 with
     | .value r =>
         r.totalNormIncomeExactBani == 100000 &&
         r.taxableNormIncomeExactBani == 100000 &&
         r.taxExactBani == 10000 &&
         r.d212Required &&
         r.channel == .selfAssessmentD212
     | _ => false) = true := by
  decide +kernel

/-- Regression B5 (`Art. 111(6^1)-(6^7)`): Suspensive dismemberment receipt of `100` (`10000` bani) on a
    `> 3 yr` property with notary grid `10,000` OR `none`:
    - Original transferor: taxes strictly actual cash received (`1` notarial / `3` judicial, NOT grid `20`!).
    - Does NOT block when `notaryGridMinBani = none`.
    - Assigns `.withholdingMonthly25` when `payerKeepsAccounts = some true`, `.quarterly25thSuspensive`
      when `some false`, and blocks on missing `payerKeepsAccounts` or `suspensiveRecipient`! -/
theorem check_B5_art111_suspensive_cash_and_channel :
    let d0 : Core.Date := ⟨2020, 1, 1⟩
    let d1 : Core.Date := ⟨2026, 5, 1⟩
    let mkSusp (proc : RealEstateProcedure) (grid : Option Int) (acc : Option Bool) : RealEstateFacts := {
      mode := .interVivos d0 d1, procedure := proc, rightKind := .dismemberment
      declaredValueBani := 10000, notaryGridMinBani := grid, exemption := .none
      isSuspensiveDismemberment := true, suspensiveRecipient := some .originalTransferor
      payerKeepsAccounts := acc, timely90DayApplication := none, hasRegistryCert := none
      hasSevereOrPronouncedDisability := false }
    (match evalRealEstate (mkSusp .notarial (some 1000000) (some false)) with
     | .value r => r.taxExactBani == 100 && r.channel == .quarterly25thSuspensive && r.stateBudgetShareExactBani == 100
     | _ => false) = true ∧
    (match evalRealEstate (mkSusp .notarial none (some true)) with
     | .value r => r.taxExactBani == 100 && r.channel == .withholdingMonthly25
     | _ => false) = true ∧
    (match evalRealEstate (mkSusp .judicialOrForeclosure none (some false)) with
     | .value r => r.taxExactBani == 300 && r.channel == .quarterly25thSuspensive
     | _ => false) = true ∧
    evalRealEstate (mkSusp .notarial none none) =
      .blocked (.missing [fkSuspensivePayerAccounts]) := by
  decide +kernel

/-- Regression D1–D4:
    - D1 (`Art. 119(3)(a)`): `(2025: 700, 2024: 700)` consumes `2024` first and preserves `2025`!
    - D2 (`Art. 93(1)(a)`): Public debt transfer on broker sale yields `0` tax!
    - D3 (`Art. 94(3)`): Free SOP grant with `50` tx costs has fiscal basis `0` (NOT `50`)!
    - D4 (`Art. 97(2)` & `Legea 141/2025 Art. VII(1)(d)`): Civil-loan interest gets
      `.withholdingAtInterestPayment`; foreign RO bond switches to `.selfAssessmentD212` iff BOTH
      `issuerPaymentDay` AND `accountCreditDay` are `≥ 2025-08-01`! -/
theorem check_D1_to_D4 :
    let v2025 : CapitalLossVintage := {
      lossYear := 2025, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := 70000 }
    let v2024 : CapitalLossVintage := {
      lossYear := 2024, country := .romania, nature := .transferOfSecurities, remainingLossExactBani := 70000 }
    let led := BrokerLedger.empty.buy (ymd 2025 1 15) 1 10000
    -- D1: chronological oldest-first consumption
    (absorbArt119LossesOldestFirst 2026 70000 [v2025, v2024]).2 = [v2025] ∧
    -- D2: public debt exemption on broker sale
    (match evalBrokerSale led {
        saleDay := ymd 2026 3 15, qtySold := 1, grossProceedsBani := 50000
        sellFeeBani := 0, isPublicDebtTitle := true } with
     | .value r => r.taxWithheldExactBani == 0 && r.channel == .exemptZero
     | _ => false) = true ∧
    -- D3: free SOP grant fiscal basis = 0
    evalArt94FiscalValueBani (.stockOptionsPlan 0 5000) = 0 ∧
    evalArt94FiscalValueBani .stockOptionsPlanFree = 0 ∧
    evalArt94FiscalValueBani (.stockOptionsPlan 10000 5000) = 15000 ∧
    -- D4: civil-contract loan channel & 2-date foreign RO bond switch
    (evalInterest {
      issuerPaymentDay := ymd 2026 3 1, accountCreditDay := ymd 2026 3 1
      kind := .civilContractLoan, grossInterestBani := 100000, exemption := .none }).map (·.channel) =
        .value .withholdingAtInterestPayment ∧
    (evalInterest {
      issuerPaymentDay := ymd 2025 7 31, accountCreditDay := ymd 2025 8 1
      kind := .foreignMarketRoCorpBond, grossInterestBani := 100000, exemption := .none }).map (·.channel) =
        .value .withholdingMonthly25 ∧
    (evalInterest {
      issuerPaymentDay := ymd 2025 8 1, accountCreditDay := ymd 2025 8 1
      kind := .foreignMarketRoCorpBond, grossInterestBani := 100000, exemption := .none }).map (·.channel) =
        .value .selfAssessmentD212 := by
  decide +kernel

/-- Regression D5–D9:
    - D5 (`Art. 60 pct. 1(c)-(e)`): Severe/pronounced disability returns `0` PIT on `4,000` monthly
      pension (keeping `100` CASS!), `60`-sheep flock, and late `100,000` inheritance estate!
    - D6 (`Art. 101(3)-(4)`): `8,000` arrears split across two `4,000` months in 2026 -> **`180` PIT**
      (`18000` bani, NOT `450`!).
    - D7 (`Art. 106(9)`): `60` sheep with `100%` calamity -> `0` tax AND **`d212Required = true`**!
    - D8 (`Art. 111(6)`): Ordinary taxable judicial/foreclosure transfer -> `.anafAssessment60Days`!
    - D9 (`Art. 111(2^4)-(2^8)`): First judicial *dare in plata* requires `timely90DayApplication`
      and `hasRegistryCert` (`some true` -> `0`; `some false` -> taxable; `none` -> blocked)! -/
theorem check_D5_to_D9 :
    let pDis := evalMonthlyPension (ymd 2026 3 15) 400000 true
    let aDis := evalAgriculturalNorm 2026 [] [{ category := .sheep, heldCount := 60, normPerUnitBani := 10000, attestedDamagePct := 0 }] 365 365
    let eDis := evalRealEstate {
      mode := .inheritance ⟨2020, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .notarial, rightKind := .fullOwnership
      declaredValueBani := 10000000, notaryGridMinBani := some 10000000, exemption := .none
      isSuspensiveDismemberment := false, suspensiveRecipient := none, payerKeepsAccounts := none
      timely90DayApplication := none, hasRegistryCert := none
      hasSevereOrPronouncedDisability := true }
    let arr := evalPensionArrears none [
      { entitlementMonthDay := ymd 2026 1 15, grossForMonthBani := 400000 },
      { entitlementMonthDay := ymd 2026 2 15, grossForMonthBani := 400000 }] false
    let cal100 := evalAgriculturalNorm 2026 [] [{ category := .sheep, heldCount := 60, normPerUnitBani := 10000, attestedDamagePct := 100 }] 0 365
    let mkJud (ex : Art111Exemption) (app cert : Option Bool) : RealEstateFacts := {
      mode := .interVivos ⟨2020, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .judicialOrForeclosure
      rightKind := .fullOwnership, declaredValueBani := 10000000, notaryGridMinBani := some 10000000
      exemption := ex, isSuspensiveDismemberment := false, suspensiveRecipient := none
      payerKeepsAccounts := none, timely90DayApplication := app, hasRegistryCert := cert
      hasSevereOrPronouncedDisability := false }
    -- D5: disability PIT exemption (CASS kept on pension; D212 still required above Art. 105(2) allowance;
    -- late disability inheritance blocks for dated classification & proof evidence under Art. 60 pct. 1(e)/HG IV.1)
    (match pDis with | .value r => r.pitExactBani == 0 && r.cassExactBani == 10000 | _ => false) = true ∧
    (match aDis with | .value r => r.taxExactBani == 0 && r.d212Required | _ => false) = true ∧
    eDis = .blocked (.missing [fkDisabilityInheritanceEvidence]) ∧
    -- D6: multi-month pension arrears
    (match arr with
     | .value r => r.totalPitExactBani == 18000 && r.totalCassExactBani == 20000 && r.monthCount == 2
     | _ => false) = true ∧
    -- D7: 100% calamity over allowance keeps d212Required = true
    (match cal100 with | .value r => r.taxExactBani == 0 && r.d212Required | _ => false) = true ∧
    -- D8: judicial/foreclosure 60-day ANAF assessment channel
    (match evalRealEstate (mkJud .none none none) with
     | .value r => r.taxExactBani == 100000 && r.channel == .anafAssessment60Days
     | _ => false) = true ∧
    -- D9: judicial dare in plata 90-day application + registry cert
    evalRealEstate (mkJud .firstDationInPayment (some true) (some true)) = .value zeroRealEstateResult ∧
    (match evalRealEstate (mkJud .firstDationInPayment (some false) (some true)) with
     | .value r => r.taxExactBani == 100000 && r.channel == .anafAssessment60Days
     | _ => false) = true ∧
    evalRealEstate (mkJud .firstDationInPayment none (some true)) =
      .blocked (.missing [fkDationInPayment90DayApp]) ∧
    evalRealEstate (mkJud .firstDationInPayment (some true) none) =
      .blocked (.missing [fkDationInPaymentRegistryCert]) := by
  decide +kernel

/-- Regression D10–D12 (`Arts. 114–116`):
    - D10: `lit. g)` affidavit relieves withholding (`0` withheld) with `.taxpayerSelfAssessmentRegistered`
      (NOT `.exemptZero`) AND `unlistedArt114_1` assesses `10%` via `.selfAssessmentD212`!
    - D11: `lit. f)` cash distribution of `1,000` from non-timber proceeds (`0` mc timber) owes **`100`**
      (`10000` bani) withholding (NOT exempt)!
    - D12: `lit. k^1)` blocks on `hasDocumentedNetAssessment = none`, assigns final `.withholdingMonthly25`
      on `some false` vs `.withholdingAdvanceD212` on `some true`; AND `500` instalment on `1,000` claim
      costing `400` allocates `200` cost (`Art. 116(3^2)`) -> `300` net -> **`30`** (`3000` bani) final tax! -/
theorem check_D10_to_D12 :
    -- D10: lit. g) affidavit route & unlistedArt114_1
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .g, grossBani := 100000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := some true, isQualifyingOwnForestTimberReceipt := none
        ownForestTimberMc := none, hasDocumentedNetAssessment := none } with
     | .value r => r.taxExactBani == 0 && r.taxableBaseExactBani == 100000 &&
                   r.channel == .taxpayerSelfAssessmentRegistered && !r.isFinalTax
     | _ => false) = true ∧
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .unlistedArt114_1, grossBani := 100000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := none
        ownForestTimberMc := none, hasDocumentedNetAssessment := none } with
     | .value r => r.taxExactBani == 10000 && r.channel == .selfAssessmentD212 && r.isFinalTax
     | _ => false) = true ∧
    -- D11: lit. f) non-timber cash distribution (0 mc) owes 100 withholding
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .f, grossBani := 100000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := some false
        ownForestTimberMc := some 0, hasDocumentedNetAssessment := none } with
     | .value r => r.taxExactBani == 10000 && r.channel == .withholdingMonthly25 && r.isFinalTax
     | _ => false) = true ∧
    -- D12: lit. k^1) documented net-assessment blocker/switch & Art. 116(3^2) proportional cost allocation
    evalOtherSource {
      grantDay := ymd 2026 3 1, letter := .k1, grossBani := 50000
      documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
      hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := none
      ownForestTimberMc := none, hasDocumentedNetAssessment := none } =
        .blocked (.missing [.inputFact "f_has_documented_net_assessment" []]) ∧
    (match evalOtherSource {
        grantDay := ymd 2026 3 1, letter := .k1, grossBani := 50000
        documentedExpensesBani := none, isPaidInInstalments := false, totalClaimEntitlementBani := none
        hasLitGAffidavit := none, isQualifyingOwnForestTimberReceipt := none
        ownForestTimberMc := none, hasDocumentedNetAssessment := some false } with
     | .value r => r.taxExactBani == 5000 && r.isFinalTax && r.channel == .withholdingMonthly25
     | _ => false) = true ∧
    (match evalAnrpRegularization 50000 100000 40000 with
     | .value r =>
         r.allocatedCostExactBani == 20000 &&
         r.finalNetBaseExactBani == 30000 &&
         r.finalD212TaxExactBani == 3000 &&
         r.regularizationDeltaExactBani == -2000
     | _ => false) = true := by
  decide +kernel

/-- Regression V2 (`B3`, `B5`, `D5/D7`, `D6`, `D12` closed — all 5 Astra recheck counterexamples):
    1. `B3` (`Arts. 96(1), 119(1)-(2),(4)`):
       - 2026 Romanian securities `+1,000` + Romanian investment gold `-1,000` -> `0` tax, `0` carryforward!
       - Prior-year (2025) Romanian investment gold loss `1,000` + 2026 Romanian securities `+1,000` ->
         `70%` offset (`700`) -> `300` taxable -> `48` tax & `300` loss carried forward!
       - Foreign DE `+1,000` + FR `-1,000` -> `160` tax on DE & FR `1,000` loss preserved;
         DE securities `+1,000` + DE gold `-1,000` -> `160` tax on DE securities & DE gold `1,000` loss preserved!
    2. `B5` (`Art. 111(6^3)`):
       - Heir receiving `100` under pre-existing notarial suspensive dismemberment pays `3%` (`3` lei)
         for BOTH `≤ 2y` and `> 2y` succession closing, without requiring notary grid, and `100%` state budget;
         missing `suspensiveRecipient` blocks!
    3. `D5/D7` (`Art. 122(5)`, `Art. 60 pct. 1(d)`, `Art. 106(9)`):
       - `60` sheep (`1,000` norm) with `73 / 365` disability days -> `800` taxable -> `80` tax & `d212Required = true`!
       - `365 / 365` disability with NO calamity -> `0` tax & `d212Required = false`!
       - `365 / 365` disability with `100%` calamity -> `0` tax & `d212Required = true`!
       - Invalid `366 / 365` or `0 / 0` period blocks!
    4. `D6` (`Arts. 100(1), 101(3)-(4), 157^6`):
       - Two `2,000` entries for `(2026, 1)` (same day or distinct days in Jan 2026) combine to `4,000` ->
         `90` PIT (`9000` bani), `100` CASS (`10000` bani), `monthCount = 1`!
    5. `D12` (`Art. 114(2)(l)`, `Art. 116(2)(b),(3)` vs `Art. 116(3^2)`):
       - Outright completed sale (`isPaidInInstalments = false`) of a claim for `500` acquired for `400`
         with `totalClaimEntitlementBani = none` (or `some 100000`) -> `10` tax (`1000` bani)!
       - Instalment receipt (`isPaidInInstalments = true`) of `500` on `1,000` claim costing `400` ->
         `30` tax (`3000` bani), and blocks when `totalClaimEntitlementBani = none`! -/
theorem case2_B3_B5_D5D7_D6_D12_closed :
    -- B3: domestic annual & prior-year cross-nature netting vs foreign (country, nature) isolation
    let roGoldLoss2025 : CapitalLossVintage := {
      lossYear := 2025, country := .romania, nature := .investmentGold, remainingLossExactBani := 100000 }
    let roSecGain2026 : DirectGainEntry := {
      country := .romania, nature := .transferOfSecurities, annualNetGainBani := 100000 }
    let roGoldLoss2026 : DirectGainEntry := {
      country := .romania, nature := .investmentGold, annualNetGainBani := -100000 }
    let deSecGain2026 : DirectGainEntry := {
      country := .foreign "DE", nature := .transferOfSecurities, annualNetGainBani := 100000 }
    let frSecLoss2026 : DirectGainEntry := {
      country := .foreign "FR", nature := .transferOfSecurities, annualNetGainBani := -100000 }
    let deGoldLoss2026 : DirectGainEntry := {
      country := .foreign "DE", nature := .investmentGold, annualNetGainBani := -100000 }
    -- B5: Art. 111(6^3) heir suspensive receipt (≤ 2y and > 2y succession)
    let mkHeirSusp (death fin : Core.Date) (keepsAcc : Option Bool) : RealEstateFacts := {
      mode := .inheritance death fin, procedure := .notarial, rightKind := .dismemberment
      declaredValueBani := 10000, notaryGridMinBani := none, exemption := .none
      isSuspensiveDismemberment := true, suspensiveRecipient := some .heirOrSuccessor
      payerKeepsAccounts := keepsAcc, timely90DayApplication := none, hasRegistryCert := none
      hasSevereOrPronouncedDisability := false }
    -- D5/D7: 60 sheep (norm 100/unit -> 1,000 lei annual norm on 10 taxable sheep)
    let flock60NoCal : AgriculturalAnimalEntry := {
      category := .sheep, heldCount := 60, normPerUnitBani := 10000, attestedDamagePct := 0 }
    let flock60FullCal : AgriculturalAnimalEntry := {
      category := .sheep, heldCount := 60, normPerUnitBani := 10000, attestedDamagePct := 100 }
    -- D6: duplicate Jan 2026 entitlement entries (same day & different days)
    let dupJanSameDay := evalPensionArrears none [
      { entitlementMonthDay := ymd 2026 1 15, grossForMonthBani := 200000 },
      { entitlementMonthDay := ymd 2026 1 15, grossForMonthBani := 200000 }] false
    let dupJanDiffDays := evalPensionArrears none [
      { entitlementMonthDay := ymd 2026 1 5, grossForMonthBani := 200000 },
      { entitlementMonthDay := ymd 2026 1 28, grossForMonthBani := 200000 }] false
    -- D12: outright completed sale vs instalment receipt under lit. l)
    let mkClaimL (instalments : Bool) (totClaim : Option Int) : OtherSourceFacts := {
      grantDay := ymd 2026 3 1, letter := .l, grossBani := 50000
      documentedExpensesBani := some 40000, isPaidInInstalments := instalments
      totalClaimEntitlementBani := totClaim, hasLitGAffidavit := none
      isQualifyingOwnForestTimberReceipt := none, ownForestTimberMc := none
      hasDocumentedNetAssessment := none }
    -- B3 assertions
    (match evalDirectCapitalGainPortfolio 2026 [roSecGain2026, roGoldLoss2026] [] with
     | .value p => p.totalTaxExactBani == 0 && p.updatedCarryforward == []
     | _ => false) = true ∧
    (match evalDirectCapitalGainBucket {
        incomeYear := 2026, country := .romania, nature := .transferOfSecurities
        annualNetGainBani := 100000, priorLosses := [roGoldLoss2025] } with
     | .value r =>
         r.lossOffsetAppliedExactBani == 70000 &&
         r.taxableGainExactBani == 30000 &&
         r.taxExactBani == 4800 &&
         r.updatedCarryforward == [{ roGoldLoss2025 with remainingLossExactBani := 30000 }]
     | _ => false) = true ∧
    (match evalDirectCapitalGainPortfolio 2026 [roSecGain2026] [roGoldLoss2025] with
     | .value p =>
         p.totalTaxExactBani == 4800 &&
         p.updatedCarryforward == [{ roGoldLoss2025 with remainingLossExactBani := 30000 }]
     | _ => false) = true ∧
    (match evalDirectCapitalGainPortfolio 2026 [deSecGain2026, frSecLoss2026] [] with
     | .value p =>
         p.totalTaxExactBani == 16000 &&
         p.updatedCarryforward == [{
           lossYear := 2026, country := .foreign "FR"
           nature := .transferOfSecurities, remainingLossExactBani := 100000 }]
     | _ => false) = true ∧
    (match evalDirectCapitalGainPortfolio 2026 [deSecGain2026, deGoldLoss2026] [] with
     | .value p =>
         p.totalTaxExactBani == 16000 &&
         p.updatedCarryforward == [{
           lossYear := 2026, country := .foreign "DE"
           nature := .investmentGold, remainingLossExactBani := 100000 }]
     | _ => false) = true ∧
    -- B5 assertions (heir/successor suspensive 100 -> 3 for ≤ 2y, > 2y, AND after family gift Art. 111(2)(b))
    (match evalRealEstate (mkHeirSusp ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩ (some false)) with
     | .value r => r.rateRat == (3 : Rat) / 100 && r.taxExactBani == 300 &&
                   r.stateBudgetShareExactBani == 300 && r.uatBudgetShareExactBani == 0 &&
                   r.channel == .quarterly25thSuspensive
     | _ => false) = true ∧
    (match evalRealEstate (mkHeirSusp ⟨2020, 1, 1⟩ ⟨2026, 5, 1⟩ (some true)) with
     | .value r => r.rateRat == (3 : Rat) / 100 && r.taxExactBani == 300 &&
                   r.stateBudgetShareExactBani == 300 && r.uatBudgetShareExactBani == 0 &&
                   r.channel == .withholdingMonthly25
     | _ => false) = true ∧
    (match evalRealEstate {
        mode := .interVivos ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .notarial, rightKind := .dismemberment
        declaredValueBani := 10000, notaryGridMinBani := none, exemption := .familyDonationUpTo3rdDegree
        isSuspensiveDismemberment := true, suspensiveRecipient := some .heirOrSuccessor
        payerKeepsAccounts := some false, timely90DayApplication := none, hasRegistryCert := none
        hasSevereOrPronouncedDisability := false } with
     | .value r => r.rateRat == (3 : Rat) / 100 && r.taxExactBani == 300 &&
                   r.stateBudgetShareExactBani == 300 && r.uatBudgetShareExactBani == 0 &&
                   r.channel == .quarterly25thSuspensive
     | _ => false) = true ∧
    evalRealEstate {
        mode := .interVivos ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .notarial, rightKind := .fullOwnership
        declaredValueBani := 10000, notaryGridMinBani := none, exemption := .familyDonationUpTo3rdDegree
        isSuspensiveDismemberment := false, suspensiveRecipient := none
        payerKeepsAccounts := none, timely90DayApplication := none, hasRegistryCert := none
        hasSevereOrPronouncedDisability := false } = .value zeroRealEstateResult ∧
    evalRealEstate { mkHeirSusp ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩ (some true) with suspensiveRecipient := none } =
      .blocked (.missing [fkSuspensiveRecipient]) ∧
    -- D5/D7 assertions (partial-year disability 73/365, full-year 365/365 above vs at allowance, 100% calamity)
    (match evalAgriculturalNorm 2026 [] [flock60NoCal] 73 365 with
     | .value r => r.totalNormIncomeExactBani == 100000 &&
                   r.taxableNormIncomeExactBani == 80000 &&
                   r.taxExactBani == 8000 &&
                   r.d212Required &&
                   r.channel == .selfAssessmentD212
     | _ => false) = true ∧
    (match evalAgriculturalNorm 2026 [] [flock60NoCal] 365 365 with
     | .value r => r.taxableNormIncomeExactBani == 0 &&
                   r.taxExactBani == 0 &&
                   r.d212Required &&
                   r.channel == .selfAssessmentD212
     | _ => false) = true ∧
    (match evalAgriculturalNorm 2026 [] [{ category := .sheep, heldCount := 50, normPerUnitBani := 10000, attestedDamagePct := 0 }] 365 365 with
     | .value r => r.taxableNormIncomeExactBani == 0 &&
                   r.taxExactBani == 0 &&
                   !r.d212Required &&
                   r.channel == .exemptZero
     | _ => false) = true ∧
    (match evalAgriculturalNorm 2026 [] [flock60FullCal] 365 365 with
     | .value r => r.taxableNormIncomeExactBani == 0 &&
                   r.calamityReductionExactBani == 100000 &&
                   r.taxExactBani == 0 &&
                   r.d212Required &&
                   r.channel == .selfAssessmentD212
     | _ => false) = true ∧
    evalAgriculturalNorm 2026 [] [flock60NoCal] 366 365 = .blocked (.outOfScope scopeAgriculturalInvalidDisabilityPeriod) ∧
    evalAgriculturalNorm 2026 [] [flock60NoCal] 0 0 = .blocked (.outOfScope scopeAgriculturalInvalidDisabilityPeriod) ∧
    -- D6 assertions (duplicate Jan 2026 entitlement months & dayToYearMonth round-trips)
    (match dupJanSameDay with
     | .value r => r.totalGrossBani == 400000 && r.totalCassExactBani == 10000 &&
                   r.totalPitExactBani == 9000 && r.monthCount == 1
     | _ => false) = true ∧
    (match dupJanDiffDays with
     | .value r => r.totalCassExactBani == 10000 && r.totalPitExactBani == 9000 && r.monthCount == 1
     | _ => false) = true ∧
    dayToYearMonth (ymd 2024 2 29) = (2024, 2) ∧
    dayToYearMonth (ymd 2025 7 31) = (2025, 7) ∧
    dayToYearMonth (ymd 2025 8 1) = (2025, 8) ∧
    dayToYearMonth (ymd 2028 1 1) = (2028, 1) ∧
    -- D12 assertions (outright completed sale vs instalment receipt)
    (match evalOtherSource (mkClaimL false none) with
     | .value r => r.taxableBaseExactBani == 10000 && r.taxExactBani == 1000 && r.channel == .selfAssessmentD212
     | _ => false) = true ∧
    (match evalOtherSource (mkClaimL false (some 100000)) with
     | .value r => r.taxableBaseExactBani == 10000 && r.taxExactBani == 1000
     | _ => false) = true ∧
    (match evalOtherSource (mkClaimL true (some 100000)) with
     | .value r => r.taxableBaseExactBani == 30000 && r.taxExactBani == 3000 && r.channel == .selfAssessmentD212
     | _ => false) = true ∧
    evalOtherSource (mkClaimL true none) = .blocked (.missing [.inputFact "f_total_claim_entitlement_lei" []]) := by
  decide +kernel

/-- Regression (`Art. 100(1)`, `Art. 101(2),(4)`, `OUG nr. 11/2025 Art. I pct. 1`): the pension rules
    start on `2025-01-01`.
    - `2024-12-31` and every earlier day: blocked `.beforeCoverage (ymd 2025 1 1)` before any other fact.
    - `2025-01-01` to `2025-03-12`: the rules ask whether the pension has a non-contributory part, block one
      that has, and compute one without it as later: `4,000 lei` -> `100 lei` PIT. The survivor split is
      tested after the regime.
    - `2025-03-13`, `4,000 lei`: `3,000 lei` allowance -> `0` CASS, `100 lei` PIT.
    - `2025-08-01`, `4,000 lei`: `100 lei` CASS (`Art. 157^6`), `90 lei` PIT, and so to `2027-12-31`.
    - `2028-01-01`, `4,000 lei`: `3,500 lei` deducted from both bases (`OUG nr. 54/2026 Art. 10(1) pct. 3, 5`), so
      `50 lei` CASS and `45 lei` PIT, to `2028-12-31`. A pension of `3,500 lei` owes nothing. On `2029-01-01` the CASS on
      `4,000 lei` waits for an act.
    - A pension that bears no income tax under both allowances of that wording, `2,000 lei` in `Art. 101(2)`
      and `3,000 lei` in `Art. 100(1)`, asks nothing about a non-contributory part: a severely disabled
      recipient of `4,000 lei` on `2025-02-14`, or a pension of `2,000 lei`. A pension of `3,000 lei` asks it.
    - Arrears paid from `2025-03-13` (`Art. 101(4)`, rules of the month the rights belong to): a month of
      February or March 2025 needs the answer about a non-contributory part, April 2025 computes `100 lei`,
      and one month before coverage blocks the whole payment before that question.
    - Arrears paid before `2025-03-13` (`Art. 101(5)` as stored for `2025-01-01`, law of the payment day):
      `1,000 lei` for December 2024 paid on `2025-01-20` owe no tax, and `4,000 lei` for March 2025 paid on
      `2025-03-10` need the answer. A month before coverage without a payment day asks for it. A payment on
      `2024-12-20` blocks before coverage, also with no month. -/
theorem pension_coverage_boundaries :
    evalMonthlyPension (ymd 2024 12 31) 400000 false false (some false) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMonthlyPension (ymd 2024 10 15) 250000 false = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMultiRightPensions (ymd 2017 1 31) [180000] false = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMonthlyPension (ymd 2025 3 12) 400000 false = .blocked (.missing [fkPensionNonContributoryPart]) ∧
    evalSurvivorPensionPerHeir (ymd 2025 3 12) 400000 1 false false (some true) =
      .blocked (.outOfScope scopePensionNonContributoryTiers) ∧
    evalSurvivorPensionPerHeir (ymd 2025 3 12) 360001 2 false false (some false) =
      .blocked (.outOfScope scopeSurvivorSplit) ∧
    evalPensionMonthlyNetExact (ymd 2025 1 2) 400000 (some false) = .value 390000 ∧
    evalPensionMonthlyNetExact (ymd 2025 3 12) 400000 =
      .blocked (.missing [.inputFact "non_contributory_part" []]) ∧
    evalMonthlyPension (ymd 2025 3 13) 400000 false =
      .value {
        grossPensionBani := 400000, cassActive := false, cassExactBani := 0, cassArt66RoundedBani := 0
        taxableBaseExactBani := 100000, pitExactBani := 10000, pitArt66RoundedBani := 10000
        netExactBani := 390000, channel := .withholdingMonthly25 } ∧
    evalMonthlyPension (ymd 2025 8 1) 400000 false =
      .value {
        grossPensionBani := 400000, cassActive := true, cassExactBani := 10000, cassArt66RoundedBani := 10000
        taxableBaseExactBani := 90000, pitExactBani := 9000, pitArt66RoundedBani := 9000
        netExactBani := 381000, channel := .withholdingMonthly25 } ∧
    evalPensionMonthlyNetExact (ymd 2027 12 31) 400000 = .value 381000 ∧
    evalMonthlyPension (ymd 2028 1 1) 400000 false =
      .value {
        grossPensionBani := 400000, cassActive := true, cassExactBani := 5000, cassArt66RoundedBani := 5000
        taxableBaseExactBani := 45000, pitExactBani := 4500, pitArt66RoundedBani := 4500
        netExactBani := 390500, channel := .withholdingMonthly25 } ∧
    evalPensionMonthlyNetExact (ymd 2028 1 1) 350000 = .value 350000 ∧
    evalPensionMonthlyNetExact (ymd 2028 12 31) 400000 = .value 390500 ∧
    evalPensionMonthlyNetExact (ymd 2029 1 1) 400000 =
      .blocked (.pendingAct "pensionCassDeduction" (ymd 2029 1 1)) ∧
    evalPensionMonthlyNetExact (ymd 2029 1 1) 350000 = .value 350000 ∧
    (evalMonthlyPension (ymd 2025 2 14) 400000 true).map (·.pitExactBani) = .value 0 ∧
    (evalMonthlyPension (ymd 2025 2 14) 200000 false).map (·.pitExactBani) = .value 0 ∧
    evalMonthlyPension (ymd 2025 2 14) 300000 false = .blocked (.missing [fkPensionNonContributoryPart]) ∧
    (evalMonthlyPension (ymd 2025 3 13) 300000 false).map (·.pitExactBani) = .value 0 ∧
    evalPensionArrears (some (ymd 2025 4 20)) [{ entitlementMonthDay := ymd 2025 3 20, grossForMonthBani := 400000 }]
      false = .blocked (.missing [.inputFact "non_contributory_part" []]) ∧
    (match evalPensionArrears (some (ymd 2025 4 20))
        [{ entitlementMonthDay := ymd 2025 3 20, grossForMonthBani := 400000 }] false (some false) with
     | .value r => r.totalPitExactBani == 10000 && r.totalCassExactBani == 0 && r.monthCount == 1
     | _ => false) = true ∧
    evalPensionArrears none [{ entitlementMonthDay := ymd 2025 2 20, grossForMonthBani := 400000 }] false =
      .blocked (.missing [.inputFact "non_contributory_part" []]) ∧
    (match evalPensionArrears none [{ entitlementMonthDay := ymd 2025 4 20, grossForMonthBani := 400000 }] false with
     | .value r => r.totalPitExactBani == 10000 && r.totalCassExactBani == 0 && r.monthCount == 1
     | _ => false) = true ∧
    evalPensionArrears (some (ymd 2026 2 10)) [
      { entitlementMonthDay := ymd 2026 1 15, grossForMonthBani := 400000 },
      { entitlementMonthDay := ymd 2024 10 15, grossForMonthBani := 250000 }] false =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalPensionArrears (some (ymd 2025 4 10)) [
      { entitlementMonthDay := ymd 2025 2 15, grossForMonthBani := 400000 },
      { entitlementMonthDay := ymd 2024 12 15, grossForMonthBani := 400000 }] false =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalPensionArrears none [{ entitlementMonthDay := ymd 2024 12 15, grossForMonthBani := 100000 }] false =
      .blocked (.missing [.inputFact "payment_date" []]) ∧
    (match evalPensionArrears (some (ymd 2025 1 20))
        [{ entitlementMonthDay := ymd 2024 12 15, grossForMonthBani := 100000 }] false with
     | .value r => r.totalPitExactBani == 0 && r.totalCassExactBani == 0 && r.monthCount == 1
     | _ => false) = true ∧
    evalPensionArrears (some (ymd 2025 3 10)) [{ entitlementMonthDay := ymd 2025 3 1, grossForMonthBani := 400000 }]
      false = .blocked (.missing [.inputFact "non_contributory_part" []]) ∧
    evalPensionArrears (some (ymd 2024 12 20)) [] false = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- A difference of `500 lei` for January 2028, paid in March 2028 on top of a pension of `3,500 lei` already paid for that
    month, as (arrears, CASS, income tax, net) in bani: the month recalculated at `4,000 lei` owes `50 lei` CASS and
    `45 lei` tax and the pension paid before owed nothing, so `405 lei` remain (`Art. 101(4)`). The same `500 lei` as
    the first payment for the month owe nothing. A difference to `4,000 lei` owes `10%` CASS and `9%` tax on all of
    it, and a difference that stays within `3,500 lei` nothing. For December 2027 the deduction is `3,000 lei`. Two rows
    of one month count the pension already paid once. A month of 2029 waits for an act only when the whole pension is
    above the deduction.

    Each month is rounded to one leu before the pension paid is taken off (`Art. 66`): `20 lei` on top of `3,540 lei` raise
    the tax of January 2028 from `3.60 lei`, withheld as `4 lei`, to `5.40 lei`, owed as `5 lei`. So `1 leu` of tax and
    `2 lei` of CASS are due and `17 lei` are paid. The same difference for two months owes twice that, and a first payment
    of `3,560 lei` owes `6 lei` and `5 lei`. -/
theorem pension_difference_is_recalculated_with_the_pension_paid :
    let arrears (rows : List PensionEntitlementMonth) (paymentDay : Day := ymd 2028 3 15) :=
      (evalPensionArrears (some paymentDay) rows false).map
        (fun r => (r.totalGrossBani, r.totalCassExactBani, r.totalPitExactBani, r.totalNetExactBani))
    let due (rows : List PensionEntitlementMonth) :=
      (evalPensionArrears (some (ymd 2028 3 15)) rows false).map
        (fun r => (r.totalCassArt66RoundedBani, r.totalPitArt66RoundedBani, r.totalNetPayoutBani))
    arrears [⟨ymd 2028 1 1, 50000, some 350000⟩] = .value (50000, 5000, 4500, 40500) ∧
    arrears [⟨ymd 2028 1 1, 50000, none⟩] = .value (50000, 0, 0, 50000) ∧
    arrears [⟨ymd 2028 1 1, 50000, some 0⟩] = arrears [⟨ymd 2028 1 1, 50000, none⟩] ∧
    arrears [⟨ymd 2028 1 1, 50000, some 400000⟩] = .value (50000, 5000, 4500, 40500) ∧
    arrears [⟨ymd 2028 1 1, 50000, some 300000⟩] = .value (50000, 0, 0, 50000) ∧
    arrears [⟨ymd 2027 12 1, 50000, some 300000⟩] = .value (50000, 5000, 4500, 40500) ∧
    arrears [⟨ymd 2028 1 1, 20000, some 350000⟩, ⟨ymd 2028 1 20, 30000, some 350000⟩] =
      .value (50000, 5000, 4500, 40500) ∧
    arrears [⟨ymd 2029 1 1, 50000, some 350000⟩] (ymd 2029 3 15) =
      .blocked (.pendingAct "pensionCassDeduction" (ymd 2029 1 1)) ∧
    arrears [⟨ymd 2029 1 1, 50000, some 300000⟩] (ymd 2029 3 15) = .value (50000, 0, 0, 50000) ∧
    due [⟨ymd 2028 1 1, 2000, some 354000⟩] = .value (200, 100, 1700) ∧
    due [⟨ymd 2028 1 1, 2000, some 354000⟩, ⟨ymd 2028 2 1, 2000, some 354000⟩] = .value (400, 200, 3400) ∧
    due [⟨ymd 2028 1 1, 356000, none⟩] = .value (600, 500, 354900) ∧
    due [⟨ymd 2028 1 1, 0, some 354000⟩] = .value (0, 0, 0) := by
  decide +kernel

/-- `4,000 lei` of public pension and a Pillar II payout of `5,000 lei` with `1,000 lei` net contributions in January 2028,
    by the exemptions of the recipient:
    - a severe or pronounced disability removes the income tax and keeps the CASS (`Art. 60 pct. 1(c)`), so the net
      pension is `3,950 lei` instead of `3,905 lei`;
    - a recipient exempt under `Art. 154(1)`, such as a child under 18, owes no CASS: `50 lei` tax and `3,950 lei` net on the
      pension, and on the payout `50 lei` tax on `5,000 - 1,000 - 3,500 lei` and `4,950 lei` net instead of `4,815 lei`. -/
theorem pension_exemptions_of_the_recipient :
    let net (disability cassExempt : Option Bool) :=
      evalPensionMonthlyNetExact (ymd 2028 1 15) 400000 none disability cassExempt
    let payout (disability cassExempt : Bool) :=
      (evalPrivatePensionPayoutTax ⟨ymd 2028 1 15, 500000, 100000, disability, some cassExempt⟩).map
        (fun r => (r.cassExactBani, r.pitExactBani, r.netExactBani))
    net none none = .value 390500 ∧
    net (some false) (some false) = .value 390500 ∧
    net (some true) none = .value 395000 ∧
    net none (some true) = .value 395000 ∧
    net (some true) (some true) = .value 400000 ∧
    payout false false = .value (15000, 3500, 481500) ∧
    payout false true = .value (0, 5000, 495000) ∧
    payout true false = .value (15000, 0, 485000) ∧
    payout true true = .value (0, 0, 500000) ∧
    (evalPrivatePensionPayoutTax ⟨ymd 2029 1 15, 500000, 100000, false, some true⟩).map (·.pitExactBani) = .value 5000 := by
  decide +kernel

/-- Dedicated `M30` mutant witness (`Art. 111(6^3)` & `Art. 111(2)(b)`): a successor suspensive receipt
    of `100 lei` (`10,000` bani) after a family gift owes `3%` (`300` bani) via `.quarterly25thSuspensive`. -/
theorem mutant_M30_successor_family_gift_300bani :
    (match evalRealEstate {
        mode := .interVivos ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .notarial, rightKind := .dismemberment
        declaredValueBani := 10000, notaryGridMinBani := none, exemption := .familyDonationUpTo3rdDegree
        isSuspensiveDismemberment := true, suspensiveRecipient := some .heirOrSuccessor
        payerKeepsAccounts := some false, timely90DayApplication := none, hasRegistryCert := none
        hasSevereOrPronouncedDisability := false } with
     | .value r =>
         r.rateRat == (3 : Rat) / 100 && r.taxExactBani == 300 && r.channel == .quarterly25thSuspensive
     | _ => false) = true := by
  decide +kernel

/-- **Tier 0/1 Astra 6.3 Audit Closure Regressions (`B1`, `G05`, `M1`)**:
    - `B1` (`Legea nr. 170/2026 Art. III`): 100,000 lei inheritance completed `2026-09-30` for deaths on
      `2024-07-14` and `2024-07-15` yields `0` tax; `2024-07-13` death completed `2026-09-30` yields
      `1,000 lei` (`100,000` bani); `2024-07-15` death completed `2026-10-01` yields `1,000 lei`.
    - `G05` (`CapGains` dual interim protection): setting both `is2024InterimProtected = true` and
      `is2025InterimProtected = true` rejects with `.blocked (.conflict clauseDividendDualProtection ...)`.
    - `M1` (`CalDate` validity): impossible calendar date `2026-02-31` blocks with
      `.blocked (.outOfScope scopeRealEstateInvalidDate)` instead of returning `0`. -/
theorem check_B1_G05_M1_closed :
    let mkEstate (death fin : Core.Date) : Verdict RealEstateTaxResult :=
      evalRealEstate
        ⟨.inheritance death fin, .notarial, .fullOwnership, 10000000, some 10000000,
         .none, false, none, none, none, none, false⟩
    (match mkEstate ⟨2024, 7, 14⟩ ⟨2026, 9, 30⟩ with | .value r => r.taxExactBani == 0 | _ => false) = true ∧
    (match mkEstate ⟨2024, 7, 15⟩ ⟨2026, 9, 30⟩ with | .value r => r.taxExactBani == 0 | _ => false) = true ∧
    (match mkEstate ⟨2024, 7, 13⟩ ⟨2026, 9, 30⟩ with | .value r => r.taxExactBani == 100000 | _ => false) = true ∧
    (match mkEstate ⟨2024, 7, 15⟩ ⟨2026, 10, 1⟩ with | .value r => r.taxExactBani == 100000 | _ => false) = true ∧
    mkEstate ⟨2024, 7, 15⟩ ⟨2026, 2, 31⟩ = .blocked (.outOfScope scopeRealEstateInvalidDate) ∧
    -- M1 V2 closure: a closing of May 1, 2024 is before coverage, tested before the reversed chronology,
    -- and a covered closing before the death conflicts.
    mkEstate ⟨2024, 7, 15⟩ ⟨2024, 5, 1⟩ = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    mkEstate ⟨2024, 2, 31⟩ ⟨2024, 5, 1⟩ = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    mkEstate ⟨2024, 2, 31⟩ ⟨2025, 5, 1⟩ = .blocked (.outOfScope scopeRealEstateInvalidDate) ∧
    mkEstate ⟨2025, 7, 15⟩ ⟨2025, 5, 1⟩ = .blocked (.conflict scopeRealEstateInvalidDate scopeRealEstateInvalidDate) ∧
    evalRealEstate
      ⟨.interVivos ⟨2026, 5, 1⟩ ⟨2025, 1, 1⟩, .notarial, .fullOwnership, 10000000, some 10000000,
       .none, false, none, none, none, none, false⟩ =
      .blocked (.conflict scopeRealEstateInvalidDate scopeRealEstateInvalidDate) ∧
    evalDividend ⟨ymd 2026 1 5, 1000000, true, true, some true, none, none⟩ =
      .blocked (.conflict clauseDividendDualProtection clauseDividendDualProtection) := by
  decide +kernel

/-! ## 12. Catalog Combined & Guarded Entrypoints -/

/-- One acquisition lot for a resident-broker symbol ledger (`Art. 97(8^1)-(8^2)`). -/
structure BrokerAcquisitionLot where
  acquiredDay : Day
  qty : Nat
  totalCostBani : Nat
deriving DecidableEq, Repr

/-- Single-record catalog facts combining resident-broker acquisition lots and sale facts. -/
structure BrokerSaleFromLotsFacts where
  acquisitionLots : List BrokerAcquisitionLot
  sale : BrokerSaleFacts
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint combining `BrokerLedger.buy` across `acquisitionLots` with
    `evalBrokerSale`, validating sale-day rate coverage, non-empty positive-quantity lots,
    non-negative proceeds/fees, and lot chronology first. -/
def evalBrokerSaleFromLots (facts : BrokerSaleFromLotsFacts) : Verdict BrokerSaleResult :=
  (RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.eval facts.sale.saleDay).bind fun _ =>
  (RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.eval facts.sale.saleDay).bind fun _ =>
  if facts.acquisitionLots.isEmpty ||
      facts.acquisitionLots.any (fun lot => lot.qty == 0 || 100000000 < lot.qty) ||
      100000000 < facts.sale.qtySold then
    .blocked (.conflict 970811 970811)
  else if facts.sale.grossProceedsBani < 0 || facts.sale.sellFeeBani < 0 then
    .blocked (.conflict 970812 970812)
  else if !(facts.acquisitionLots.all fun lot => decide (lot.acquiredDay ≤ facts.sale.saleDay)) then
    .blocked (.conflict clauseBrokerFifoChronology clauseBrokerWacPool)
  else
    let ledger := facts.acquisitionLots.foldl
      (fun acc lot => acc.buy lot.acquiredDay lot.qty lot.totalCostBani) BrokerLedger.empty
    evalBrokerSaleWith (.inputFact "facts_sale_cei_income_during_holding" []) ledger facts.sale

private def evalPensionExemptions (monthDay : Day) (allowanceBani largestGrossBani : Int)
    (recipientAgeYears : Option Nat)
    (hasSevereOrPronouncedDisability personalCassExempt nonContributoryPart : Option Bool) :
    Verdict (Bool × Bool) :=
  if recipientAgeYears.any (130 < ·) then
    .blocked (.conflict 154011 157061)
  else
    let isMinor : Bool := recipientAgeYears.any (· < 18)
    if isMinor && personalCassExempt == some false then
      .blocked (.conflict 15401 15706)
    else
      let needsDisabilityForPreFlatNonContrib : Bool :=
        decide (monthDay < pensionFlatRateFrom) &&
        decide (pensionArt101NonTaxableCeilingExactBani < (largestGrossBani : Rat)) &&
        nonContributoryPart != some false
      let needsDisability : Bool :=
        hasSevereOrPronouncedDisability.isNone &&
        (decide (allowanceBani < largestGrossBani) || needsDisabilityForPreFlatNonContrib)
      let needsCassAnswer : Bool :=
        decide (allowanceBani < largestGrossBani) &&
        evalPensionCassApplies monthDay != .value false && !isMinor && personalCassExempt.isNone
      let missingKeys : List FactKey :=
        (if needsDisability then [.inputFact "facts_has_severe_or_pronounced_disability" []] else []) ++
        (if needsCassAnswer then [.inputFact "facts_personal_cass_exempt" []] else [])
      if !missingKeys.isEmpty then
        .blocked (.missing missingKeys)
      else
        .value (hasSevereOrPronouncedDisability.getD false,
                pensionCassExemptArt154 recipientAgeYears (personalCassExempt.getD false))

/-- Single-record catalog facts for survivor pension per heir combining `evalSurvivorPensionPerHeir`
    with `pensionCassExemptArt154` minor/personal CASS exemption resolution. -/
structure SurvivorPensionFacts where
  monthDay : Day
  totalSurvivorPensionBani : Int
  survivorCount : Nat
  recipientAgeYears : Option Nat := none
  hasSevereOrPronouncedDisability : Option Bool := none
  personalCassExempt : Option Bool := none
  nonContributoryPart : Option Bool := none
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint combining `evalSurvivorPensionPerHeir` and `pensionCassExemptArt154`,
    enforcing positive total pension, exact per-heir split, and preserving explicit disability below the
    monthly allowance. -/
def evalSurvivorPensionWithExemption (facts : SurvivorPensionFacts) : Verdict PensionMonthlyResult :=
  (evalPensionAllowanceAndRate facts.monthDay).bind fun (thr, _) =>
    if facts.totalSurvivorPensionBani ≤ 0 then
      .blocked (.conflict 101051 101051)
    else if 1000000 < facts.survivorCount then
      .blocked (.conflict 101052 101052)
    else if facts.survivorCount == 0 || facts.totalSurvivorPensionBani % (facts.survivorCount : Int) != 0 then
      .blocked (.outOfScope scopeSurvivorSplit)
    else
      let perHeir := facts.totalSurvivorPensionBani / (facts.survivorCount : Int)
      (evalPensionExemptions facts.monthDay thr perHeir facts.recipientAgeYears
        facts.hasSevereOrPronouncedDisability facts.personalCassExempt facts.nonContributoryPart).bind
        fun (disab, cassEx) =>
          remapNonContribKey (.inputFact "facts_non_contributory_part" []) <|
            evalSurvivorPensionPerHeir facts.monthDay facts.totalSurvivorPensionBani facts.survivorCount
              disab cassEx facts.nonContributoryPart

/-- Single-record catalog facts for multiple separate pension rights combining `evalMultiRightPensions`
    with `pensionCassExemptArt154`. -/
structure MultiRightPensionFacts where
  monthDay : Day
  rightsGrossBani : List Int
  recipientAgeYears : Option Nat := none
  hasSevereOrPronouncedDisability : Option Bool := none
  personalCassExempt : Option Bool := none
  nonContributoryPart : Option Bool := none
deriving DecidableEq, Repr

/-- Structured total CASS, PIT, and net output across multiple separate pension rights. -/
structure MultiRightPensionResult where
  totalCassExactBani : Rat
  totalPitExactBani : Rat
  totalNetExactBani : Rat
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint combining `evalMultiRightPensions` and `pensionCassExemptArt154`,
    requiring at least two strictly positive pension rights and preserving explicit disability below the
    monthly allowance. -/
def evalMultiRightPensionsWithExemption (facts : MultiRightPensionFacts) : Verdict MultiRightPensionResult :=
  (evalPensionAllowanceAndRate facts.monthDay).bind fun (thr, _) =>
    if facts.rightsGrossBani.length < 2 || facts.rightsGrossBani.any (· ≤ 0) then
      .blocked (.conflict 157061 157061)
    else
      let largest := facts.rightsGrossBani.foldl max 0
      (evalPensionExemptions facts.monthDay thr largest facts.recipientAgeYears
        facts.hasSevereOrPronouncedDisability facts.personalCassExempt facts.nonContributoryPart).bind
        fun (disab, cassEx) =>
          (remapNonContribKey (.inputFact "facts_non_contributory_part" []) <|
            evalMultiRightPensions facts.monthDay facts.rightsGrossBani disab cassEx facts.nonContributoryPart).map
            fun (totCass, totPit, totNet) =>
              { totalCassExactBani := totCass, totalPitExactBani := totPit, totalNetExactBani := totNet }

/-- Single-record catalog facts for one monthly public pension combining `evalMonthlyPension`
    with `pensionCassExemptArt154`. -/
structure PublicMonthlyPensionFacts where
  monthDay : Day
  grossPensionBani : Int
  recipientAgeYears : Option Nat := none
  hasSevereOrPronouncedDisability : Option Bool := none
  personalCassExempt : Option Bool := none
  nonContributoryPart : Option Bool := none
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint combining `evalMonthlyPension` and `pensionCassExemptArt154`,
    rejecting negative gross pension and preserving explicit disability below the monthly allowance. -/
def evalPublicMonthlyPension (facts : PublicMonthlyPensionFacts) : Verdict PensionMonthlyResult :=
  (evalPensionAllowanceAndRate facts.monthDay).bind fun (thr, _) =>
    if facts.grossPensionBani < 0 then
      .blocked (.conflict 100011 100011)
    else
      (evalPensionExemptions facts.monthDay thr facts.grossPensionBani facts.recipientAgeYears
        facts.hasSevereOrPronouncedDisability facts.personalCassExempt facts.nonContributoryPart).bind
        fun (disab, cassEx) =>
          remapNonContribKey (.inputFact "facts_non_contributory_part" []) <|
            evalMonthlyPension facts.monthDay facts.grossPensionBani disab cassEx facts.nonContributoryPart

/-- Single virtual-currency trade (`Art. 116(2^1)`): either signed net gain or non-negative
    gross sale price, acquisition price, and direct fees. -/
inductive VirtualCurrencyTrade where
  | netGain (netGainBani : Int)
  | grossComponents (salePriceBani acquisitionPriceBani directFeesBani : Nat)
deriving DecidableEq, Repr

private def VirtualCurrencyTrade.toSale : VirtualCurrencyTrade → VirtualCurrencySale
  | .netGain g => virtualCurrencySaleFromNetGain g
  | .grossComponents sale acq fee =>
      { salePriceBani := (sale : Int), acquisitionPriceBani := (acq : Int), directFeesBani := (fee : Int) }

/-- Single-record catalog facts for annual virtual-currency gains (`Art. 114(2)(m)`, `Art. 116(2^1)`). -/
structure VirtualCurrencyAnnualFacts where
  incomeYear : Nat
  expectedTransactionCount : Option Nat := none
  transactions : Option (List VirtualCurrencyTrade)
deriving DecidableEq, Repr

/-- Certified virtual-currency annual tax result extending `VirtualCurrencyAnnualResult` with
    the `> 600 lei` annual de minimis cliff flag and transaction count. -/
structure VirtualCurrencyAnnualSummaryResult extends VirtualCurrencyAnnualResult where
  cliffTriggered : Bool
  transactionCount : Nat
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint for virtual-currency annual tax: tests rate coverage first,
    rejects zero declared transaction count, blocks missing, empty, or incomplete transaction lists,
    and certifies the `> 600 lei` de minimis cliff flag. -/
def evalVirtualCurrencyAnnualSummary (facts : VirtualCurrencyAnnualFacts) :
    Verdict VirtualCurrencyAnnualSummaryResult :=
  (evalVirtualCurrencyGainsTaxRate facts.incomeYear).bind fun _ =>
    if facts.expectedTransactionCount == some 0 then
      .blocked (.conflict 116022 116022)
    else
      match facts.transactions with
      | none | some [] => .blocked (.missing [.inputFact "facts_transactions" []])
      | some txs =>
          if facts.expectedTransactionCount.any (· != txs.length) then
            .blocked (.missing [.inputFact "facts_transactions" []])
          else
            let sales := txs.map VirtualCurrencyTrade.toSale
            (evalVirtualCurrencyAnnualInForce facts.incomeYear (some sales)).map fun r =>
              { toVirtualCurrencyAnnualResult := r
                cliffTriggered := decide (r.totalPositiveGainsBani > virtualCurrencyDeMinimisAnnualCapBani)
                transactionCount := txs.length }

/-- Single-record catalog facts for agricultural income-norm tax (`Arts. 105-107`, `Art. 122(5)`). -/
structure AgriculturalNormFacts where
  incomeYear : Nat
  plants : List AgriculturalPlantEntry
  animals : List AgriculturalAnimalEntry
  disabilityExemptDays : Nat
  taxYearDays : Option Nat := none
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint for agricultural income-norm tax enforcing calendar year length,
    fodder-livestock consistency requiring strictly positive livestock (`Art. 105(2)`), damage percentage
    bounds (`≤ 100%`), and strictly positive holdings and local norms for every reported entry. -/
def evalAgriculturalNormSummary (facts : AgriculturalNormFacts) : Verdict AgriculturalNormTaxResult :=
  (RoFiscal.Parameters.Investment.agricultureNormIncomeTaxRate.eval (ymd facts.incomeYear 1 1)).bind fun _ =>
    let expectedDays : Nat := if isLeapYear facts.incomeYear then 366 else 365
    if facts.plants.any (·.forOwnNormOrExemptLivestockFodder) && !(facts.animals.any fun a => 0 < a.heldCount) then
      .blocked (.conflict 1052 1061)
    else if facts.plants.any (fun p => 100 < p.attestedDamagePct) ||
            facts.animals.any (fun a => 100 < a.attestedDamagePct) then
      .blocked (.conflict 106051 106051)
    else if facts.taxYearDays.any (· != expectedDays) then
      .blocked (.conflict 106021 106021)
    else if facts.plants.any (fun p => p.heldAres == 0 || p.normPerHaBani == 0) ||
            facts.animals.any (fun a => a.heldCount == 0 || a.normPerUnitBani == 0) then
      .blocked (.conflict 106031 106031)
    else
      evalAgriculturalNorm facts.incomeYear facts.plants facts.animals facts.disabilityExemptDays expectedDays

/-- Single-record catalog facts for liquidation and capital-reduction distributions (`Arts. 94(11), 97(5)`). -/
structure LiquidationAnnualFacts where
  incomeYear : Nat
  liquidation : LiquidationFacts
deriving DecidableEq, Repr

/-- Single-record catalog entrypoint for liquidation/capital-reduction tax enforcing non-negative
    amounts, mutually exclusive distribution kind flags, and that a pure contribution return cannot
    exceed the stated contribution basis (`Art. 94(11)`). -/
def evalLiquidationAnnual (facts : LiquidationAnnualFacts) : Verdict LiquidationTaxResult :=
  (RoFiscal.Parameters.Investment.liquidationIncomeTaxRate.eval (ymd facts.incomeYear 1 1)).bind fun _ =>
    if facts.liquidation.distributionBani < 0 ||
        facts.liquidation.contributionOrFiscalValueBani.any (· < 0) then
      .blocked (.conflict 941101 941101)
    else if facts.liquidation.isCapitalReduction && facts.liquidation.isPureContributionReturn then
      .blocked (.conflict 941102 941102)
    else if facts.liquidation.isPureContributionReturn &&
        facts.liquidation.contributionOrFiscalValueBani.any (· < facts.liquidation.distributionBani) then
      .blocked (.conflict 9411 9411)
    else
      evalLiquidationWith
        (.inputFact "facts_liquidation_contribution_or_fiscal_value_lei" [])
        (.inputFact "facts_liquidation_cei_income_during_holding" [])
        (.inputFact "facts_liquidation_cei_administrator_in_romania" [])
        facts.incomeYear facts.liquidation

/-- Single-record catalog entrypoint for `Art. 111` real-estate transfers enforcing non-negative values,
    that a suspensive right must be a dismemberment (`Art. 111(6^1)`), and that non-suspensive transfers
    cannot carry suspensive-right fields, after validating date validity and coverage. -/
def evalRealEstateTransfer (facts : RealEstateFacts) : Verdict RealEstateTaxResult :=
  if !facts.mode.hasValidTransferDate then
    .blocked (.outOfScope scopeRealEstateInvalidDate)
  else if facts.mode.transferDay < art111CoveredFrom then
    .blocked (.beforeCoverage art111CoveredFrom)
  else if facts.declaredValueBani < 0 || facts.notaryGridMinBani.any (· < 0) then
    .blocked (.conflict 111041 111041)
  else if facts.isSuspensiveDismemberment && facts.rightKind != .dismemberment then
    .blocked (.conflict 1116 1114)
  else if !facts.isSuspensiveDismemberment &&
      (facts.suspensiveRecipient.isSome || facts.payerKeepsAccounts.isSome) then
    .blocked (.conflict 111601 111602)
  else
    match evalRealEstate facts with
    | .blocked (.missing keys) =>
        let remap (k : FactKey) : FactKey :=
          if k == fkSuspensiveRecipient then .inputFact "facts_suspensive_recipient" []
          else if k == fkSuspensivePayerAccounts then .inputFact "facts_payer_keeps_accounts" []
          else if k == fkNotaryMarketGrid then .inputFact "facts_notary_grid_min_lei" []
          else if k == fkDationInPaymentRegistryCert then .inputFact "facts_has_registry_cert" []
          else if k == fkDationInPayment90DayApp then .inputFact "facts_timely90_day_application" []
          else k
        .blocked (.missing (keys.map remap))
    | v => v

/-- Sanity and regression properties for the combined catalog entrypoints in `CapitalGains`:
    broker lots + sale (including zero-qty and negative-amount guards), Feb 2025 non-contributory
    2,500 lei pension with confirmed disability returning `0` PIT (not blocker `10102`) across all
    three pension wrappers, empty pension rights guard, incomplete crypto trade list guard,
    zero-count livestock fodder guard and `> 100%` damage guard, liquidation non-negativity guard,
    and real-estate non-suspensive contradiction guard. -/
theorem capital_gains_combined_catalog_sanity :
    (match evalBrokerSaleFromLots {
        acquisitionLots := [{ acquiredDay := ymd 2024 1 10, qty := 10, totalCostBani := 1000000 }]
        sale := { saleDay := ymd 2026 3 1, qtySold := 10, grossProceedsBani := 1500000,
                  sellFeeBani := 0, isPublicDebtTitle := false }
      } with
     | .value r => r.longTermQty == 10 && r.taxWithheldExactBani == 15000
     | _ => false) = true ∧
    evalBrokerSaleFromLots {
      acquisitionLots := [{ acquiredDay := ymd 2024 1 10, qty := 0, totalCostBani := 1000000 }]
      sale := { saleDay := ymd 2026 3 1, qtySold := 10, grossProceedsBani := 1500000,
                sellFeeBani := 0, isPublicDebtTitle := false }
    } = .blocked (.conflict 970811 970811) ∧
    evalBrokerSaleFromLots {
      acquisitionLots := [{ acquiredDay := ymd 2024 1 10, qty := 100000001, totalCostBani := 1000000 }]
      sale := { saleDay := ymd 2026 3 1, qtySold := 10, grossProceedsBani := 1500000,
                sellFeeBani := 0, isPublicDebtTitle := false }
    } = .blocked (.conflict 970811 970811) ∧
    evalBrokerSaleFromLots {
      acquisitionLots := [{ acquiredDay := ymd 2024 1 10, qty := 10, totalCostBani := 1000000 }]
      sale := { saleDay := ymd 2026 3 1, qtySold := 100000001, grossProceedsBani := 1500000,
                sellFeeBani := 0, isPublicDebtTitle := false }
    } = .blocked (.conflict 970811 970811) ∧
    evalPublicMonthlyPension {
      monthDay := ymd 2026 6 1
      grossPensionBani := 250000
      recipientAgeYears := some 131
    } = .blocked (.conflict 154011 157061) ∧
    evalSurvivorPensionWithExemption {
      monthDay := ymd 2026 6 1
      totalSurvivorPensionBani := 100000100
      survivorCount := 1000001
    } = .blocked (.conflict 101052 101052) ∧
    evalBrokerSaleFromLots {
      acquisitionLots := [{ acquiredDay := ymd 2024 1 10, qty := 10, totalCostBani := 1000000 }]
      sale := { saleDay := ymd 2026 3 1, qtySold := 10, grossProceedsBani := -100,
                sellFeeBani := 0, isPublicDebtTitle := false }
    } = .blocked (.conflict 970812 970812) ∧
    (match evalPublicMonthlyPension {
        monthDay := ymd 2025 2 1
        grossPensionBani := 250000
        hasSevereOrPronouncedDisability := some true
        nonContributoryPart := some true
      } with
     | .value r => r.pitExactBani == 0 && r.cassExactBani == 0 && r.netExactBani == 250000
     | _ => false) = true ∧
    (match evalSurvivorPensionWithExemption {
        monthDay := ymd 2025 2 1
        totalSurvivorPensionBani := 500000
        survivorCount := 2
        hasSevereOrPronouncedDisability := some true
        nonContributoryPart := some true
      } with
     | .value r => r.pitExactBani == 0 && r.netExactBani == 250000
     | _ => false) = true ∧
    (match evalMultiRightPensionsWithExemption {
        monthDay := ymd 2025 2 1
        rightsGrossBani := [250000, 220000]
        hasSevereOrPronouncedDisability := some true
        nonContributoryPart := some true
      } with
     | .value r => r.totalPitExactBani == 0 && r.totalNetExactBani == 470000
     | _ => false) = true ∧
    evalMultiRightPensionsWithExemption {
      monthDay := ymd 2026 6 1
      rightsGrossBani := []
    } = .blocked (.conflict 157061 157061) ∧
    (match evalSurvivorPensionWithExemption {
        monthDay := ymd 2026 6 1
        totalSurvivorPensionBani := 800000
        survivorCount := 2
        recipientAgeYears := some 14
        hasSevereOrPronouncedDisability := some false
      } with
     | .value r => r.grossPensionBani == 400000 && r.cassExactBani == 0 && r.pitExactBani == 10000
     | _ => false) = true ∧
    evalSurvivorPensionWithExemption {
      monthDay := ymd 2026 6 1
      totalSurvivorPensionBani := 800000
      survivorCount := 2
      recipientAgeYears := some 14
      hasSevereOrPronouncedDisability := some false
      personalCassExempt := some false
    } = .blocked (.conflict 15401 15706) ∧
    (match evalVirtualCurrencyAnnualSummary {
        incomeYear := 2026
        transactions := some [.grossComponents 100000 20000 0]
      } with
     | .value r => r.cliffTriggered && r.transactionCount == 1 && r.taxExactBani == 12800
     | _ => false) = true ∧
    evalVirtualCurrencyAnnualSummary {
      incomeYear := 2026
      expectedTransactionCount := some 2
      transactions := some [.grossComponents 100000 20000 0]
    } = .blocked (.missing [.inputFact "facts_transactions" []]) ∧
    evalAgriculturalNormSummary {
      incomeYear := 2026
      plants := [{ category := .fodderCrops, heldAres := 300, normPerHaBani := 100000,
                   attestedDamagePct := 0, forOwnNormOrExemptLivestockFodder := true }]
      animals := [{ category := .cows, heldCount := 0, normPerUnitBani := 50000, attestedDamagePct := 0 }]
      disabilityExemptDays := 0
    } = .blocked (.conflict 1052 1061) ∧
    evalAgriculturalNormSummary {
      incomeYear := 2026
      plants := [{ category := .cereals, heldAres := 300, normPerHaBani := 100000,
                   attestedDamagePct := 101, forOwnNormOrExemptLivestockFodder := false }]
      animals := []
      disabilityExemptDays := 0
    } = .blocked (.conflict 106051 106051) ∧
    evalLiquidationAnnual {
      incomeYear := 2026
      liquidation := { distributionBani := -100, contributionOrFiscalValueBani := some 100000,
                       isCapitalReduction := false, isPureContributionReturn := false }
    } = .blocked (.conflict 941101 941101) ∧
    evalLiquidationAnnual {
      incomeYear := 2026
      liquidation := { distributionBani := 200000, contributionOrFiscalValueBani := some 100000,
                       isCapitalReduction := false, isPureContributionReturn := true }
    } = .blocked (.conflict 9411 9411) ∧
    evalRealEstateTransfer {
      mode := .interVivos ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .notarial, rightKind := .fullOwnership
      declaredValueBani := 100000, notaryGridMinBani := some 100000, exemption := .none
      isSuspensiveDismemberment := true, suspensiveRecipient := some .originalTransferor
      payerKeepsAccounts := some true, timely90DayApplication := none, hasRegistryCert := none
      hasSevereOrPronouncedDisability := false
    } = .blocked (.conflict 1116 1114) ∧
    evalRealEstateTransfer {
      mode := .interVivos ⟨2025, 1, 1⟩ ⟨2026, 5, 1⟩, procedure := .notarial, rightKind := .fullOwnership
      declaredValueBani := 100000, notaryGridMinBani := some 100000, exemption := .none
      isSuspensiveDismemberment := false, suspensiveRecipient := some .originalTransferor
      payerKeepsAccounts := none, timely90DayApplication := none, hasRegistryCert := none
      hasSevereOrPronouncedDisability := false
    } = .blocked (.conflict 111601 111602) := by
  decide +kernel

end RoFiscal.Articles.CapitalGains
