-- ABOUTME: Authoritative Gold module for Tier 3 Lane L (CitResidual): Fiscal Code Arts. 8-12, 13-46 residual, 55-56.
-- ABOUTME: Adjudicates all 16 SpecA vs SpecB divergences against primary statutes with 181 kernel-fresh cites, zero defaults, and conservation proofs.

import RoFiscal.Core.Time
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.Profit
import RoFiscal.Articles.Art8
import RoFiscal.Articles.Art45
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T01
import RoFiscal.Corpus.CF.T02
import RoFiscal.Corpus.CF.T04
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Corpus.BatchCProvenance

namespace RoFiscal.Articles.CitResidual

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchAProvenance
open RoFiscal.Corpus.BatchCProvenance
open RoFiscal.Articles.Art8 (law213EffDate Art8SixMonthBoundaryCmp art8SixMonthBoundaryInfo compareArt8SixMonthBoundary anyElapsedSpanOverlap art8SpanDuplicate art8SpanOverlaps art8AnySpanPair)

/-!
## 0. Cryptographic Provenance Pins (`T01.tree`, `T02.tree`, `T04.tree`, `BatchA`, `BatchC`)

All **181** distinct active Fiscal Code nodes covering Lane L (`23` in `T01`, `144` in `T02` —
including `Art. 17` pinned in SpecB and `Art. 18` expressly cross-referenced by `Art. 15(3)` —
and `14` in `T04`), together with raw SHA-256 provenance pins for:
- `Legea 213/2026` (MO 945 / 12.11.2026): `Art. 8(5)(a)` BEPS Action 7 rewrite effective `2027-01-01`
- `OUG 8/2026` (MO 147 / 25.02.2026): `Art. 6`, `Art. 7` (FY2025 3% bonification), `Art. 10(2)` (FY2026 commencement)
- `OMF 987/2026` (MO 678 / 17.08.2026): FY2025 3% bonification procedure
- `OMF 540/2025` (MO 331 / 14.04.2025): FY2024 3% bonification procedure
- `OMF 5/2026` (MO 37 / 19.01.2026): `pct. 8^1` audit modification & conditional cancellation amendment.
-/

/-- Route a `Cite` to `T01`, `T02`, or `T04` and verify active status and `normalize_v1` SHA-256. -/
def verifyLaneLCite (c : Cite) : Bool :=
  if c.art ≤ 1200 then Corpus.citeFresh RoFiscal.Generated.CF.T01.tree c
  else if c.art ≤ 4600 then Corpus.citeFresh RoFiscal.Generated.CF.T02.tree c
  else Corpus.citeFresh RoFiscal.Generated.CF.T04.tree c

/-- Pairwise uniqueness checker for `(art, para)` citation keys. -/
def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- `Titlul I` pinned digests (`23` active nodes in `T01.tree`: `Arts. 8, 8^1, 9, 10, 12`). -/
def citResidual_cites_T01 : List Cite := [
  { art :=  800, para :=  100, textSha := 0x483469b6b742ff9abf8a5e5bf0a930bca0913e064e3e43c8af03ab15a5e98201 }, -- Art. 8(1)
  { art :=  800, para :=  200, textSha := 0xede271c06fedb1cee635c209e9aceff55fd412bc4523d70e5914634642fbf0f9 }, -- Art. 8(2)
  { art :=  800, para :=  300, textSha := 0x5ea554361a86ab9804702e7f40da7c4993203f4def13f23c84ad52509513fa3f }, -- Art. 8(3)
  { art :=  800, para :=  400, textSha := 0xa0d6a8c92760dac7d45276a23156ee996b29bd8e19eb84af31f7f0d0a1306cca }, -- Art. 8(4)
  { art :=  800, para :=  500, textSha := 0x16efb80bbbab73563eee150665a6ff5a3387a35d70d89291685599c2d1d66a55 }, -- Art. 8(5)
  { art :=  800, para :=  600, textSha := 0xc1322fbc0ee7a578d443223b7485b018ba3529daa24b8b2823330ad959b9ac3a }, -- Art. 8(6)
  { art :=  800, para :=  700, textSha := 0x0e262d4065e88a75d3a54e8e909a4d631de68e3088d5acabf533d87bd5e8ad18 }, -- Art. 8(7)
  { art :=  800, para :=  800, textSha := 0xa641c8d2dc3f528beb9a4c627155115c326c0d2e237ebd7bddb5404850f2ca35 }, -- Art. 8(8)
  { art :=  800, para :=  900, textSha := 0xacd50c9b8ade21f444d5456458d7b48b706be830cba2618ea342acfb301d98f3 }, -- Art. 8(9)
  { art :=  801, para :=  100, textSha := 0xc3fe275aa802c2bce6481ae284a3819dd91f989054fe79dd28eb3953daa00e0e }, -- Art. 8^1(1)
  { art :=  801, para :=  200, textSha := 0x2cf475626d1792df35af87ddd51a15951d7e3353a3d3c42b3d47d7a3b73bb3c1 }, -- Art. 8^1(2)
  { art :=  801, para :=  300, textSha := 0x66ac5228ebc2ecfe3f09b88112635ac1f7e69b417d0c0d5078d3e63fd3e41245 }, -- Art. 8^1(3)
  { art :=  801, para :=  400, textSha := 0x2ec07a6d88f0f846438b51ca859bfafecd65b0c44706bdff286c18c0de7ef993 }, -- Art. 8^1(4)
  { art :=  801, para :=  500, textSha := 0xf5f563e030597b14fc9b97ab446b377de5cb1f562025140277e2b87d332b383a }, -- Art. 8^1(5)
  { art :=  801, para :=  600, textSha := 0x5e6098b3c14ceedd271c47c8c93caf9d6950fe0023aecbebbe7a798b087466e7 }, -- Art. 8^1(6)
  { art :=  801, para :=  700, textSha := 0x7c331402fbc4cde512bd1ae29d8fed63bfaf1b76d570cfa7e53b5f3970e9b278 }, -- Art. 8^1(7)
  { art :=  900, para :=  100, textSha := 0x1d3e444733655192e685890c2c2624225075f96dba161df663fa6eb263932d79 }, -- Art. 9(1)
  { art :=  900, para :=  200, textSha := 0x845f91eb76e1da5d700262d7edfca5c79679250d4440f59e3f4784f248da3fbd }, -- Art. 9(2)
  { art :=  900, para :=  300, textSha := 0x59f71bff25d19992ce6d8c09541d0f529921cee76a544dd1fe16aba6966e776d }, -- Art. 9(3)
  { art :=  900, para :=  400, textSha := 0xa2505d0eddd5f9bf8f8d69b1779e10d0e1b5d84ed6b303a4273025895cc2d53a }, -- Art. 9(4)
  { art := 1000, para :=  100, textSha := 0xbbbc81b7e7f0908c9131f9167e2176783964c4cf3156f82fe2f14c3b30526f55 }, -- Art. 10(1)
  { art := 1000, para :=  200, textSha := 0x42ff05607c0c5626c311d191ebd673f5d8dc13e6956609eabd0bddc0d5a04333 }, -- Art. 10(2)
  { art := 1200, para :=    0, textSha := 0xe69c3416e9805e1aa0b171c3a8a7dc2ca2f5ee484f306df3df2d6bb8fc19b41d }  -- Art. 12
]

/-- `Titlul II` pinned digests (`144` active nodes in `T02.tree`: `Arts. 13, 15, 16, 17, 18, 19, 20, 20^1,
    21, 22^1, 23, 24, 29, 30, 31, 34, 40, 40^6, 40^7, 40^8, 41, 42, 43, 44, 45, 46`). -/
def citResidual_cites_T02 : List Cite := [
  { art := 1300, para :=  100, textSha := 0xc6ebddd618395e931f11b7dfe807630576fbb98ee6f11098a50be30a1b4d2475 }, -- Art. 13(1)
  { art := 1300, para :=  200, textSha := 0x7433f308c2424ebe0290debb5e4e483dea11866069432d58401f973967abeb63 }, -- Art. 13(2)
  { art := 1500, para :=  100, textSha := 0x21f1e0dd238efd626e821a981345f161960d9c3d534d23979828b2b75bc6267e }, -- Art. 15(1)
  { art := 1500, para :=  200, textSha := 0x169cd67b2292d532632e45e0334d02b6024b67c3a913c126736aa4fefb6bfd14 }, -- Art. 15(2)
  { art := 1500, para :=  300, textSha := 0x8b31e2bbadbb471bdbf4d533038ee3f39a37a0299f3e1e48bef56d62a8f1abee }, -- Art. 15(3)
  { art := 1500, para :=  400, textSha := 0x133f230b0cdf96c2361a4cd7d61ad8eb2f733964d56314fd377cd09525325788 }, -- Art. 15(4)
  { art := 1500, para :=  500, textSha := 0x32b066e091e29847a4e24eb12eb3e67b2e30e1b7b20f590fbae13a66e76a3917 }, -- Art. 15(5)
  { art := 1600, para :=  100, textSha := 0xc935edb40d003e920a36eb45d5116ce5b698ad2347adb1624c528daec2157bed }, -- Art. 16(1)
  { art := 1600, para :=  200, textSha := 0x3feb9b0db86b11fc8ebc5ff92c283e546c0f769ca0d7fb3797237282a530b241 }, -- Art. 16(2)
  { art := 1600, para :=  300, textSha := 0x324cc2432de62add43d2fe1cfbbfe1051b332bbbef787d02e4f5c0f76ede6f91 }, -- Art. 16(3)
  { art := 1600, para :=  400, textSha := 0x96af8a3d91e88677c6285430dbd6787fb97a46ac0aa7342eca5b9a82acf58e30 }, -- Art. 16(4)
  { art := 1600, para :=  500, textSha := 0xde0a9b0f2677036cc4b20e7f5590dfd82a7afa90f468d63dca2566e120ddb6e2 }, -- Art. 16(5)
  { art := 1600, para :=  501, textSha := 0x0951951374b90d4da1bdcc1e8ab7a4c2cddc06e0f7650aeb16e8433419df8885 }, -- Art. 16(5^1)
  { art := 1600, para :=  502, textSha := 0x929908b3000005ea9792b3bf4699e89d683f2d6458f61b887f89104fa5a900ea }, -- Art. 16(5^2)
  { art := 1600, para :=  600, textSha := 0x2e8f0caf3886f80fe0d122c339f94300c4eb5708e9f7c4e2f622353593a5e121 }, -- Art. 16(6)
  { art := 1600, para :=  700, textSha := 0x2f1bf1999aa0ee38bccc351db198f718235f553a071e89a27ea716c4f6eb7600 }, -- Art. 16(7)
  { art := 1700, para :=    0, textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b }, -- Art. 17 (16% CIT)
  { art := 1800, para :=    0, textSha := 0xfe00b4265afa6672d4a6fd716a51f9da8f760f2592523f1639a0910f866a6052 }, -- Art. 18 (5% special floor)
  { art := 1900, para :=  100, textSha := 0x7ab98f8d3d96ea9c681521a195bf4c365e93228d8c07215735cee88123c0911a }, -- Art. 19(1)
  { art := 1900, para :=  200, textSha := 0xc03e225a1ce6cdf36b1084bf373cca095b15312859ccaa300ccdcfc62772534a }, -- Art. 19(2)
  { art := 1900, para :=  300, textSha := 0x960fc8c229ea0211c596c57ee6abc19f38c522fb7bb773814f8b8bcefec05640 }, -- Art. 19(3)
  { art := 1900, para :=  400, textSha := 0x9fef0605d1bf7182f959d587ddcd86a6d0d53cb7ab32e7f2243f3b72d1aeaf08 }, -- Art. 19(4)
  { art := 1900, para :=  500, textSha := 0x9996b7f1f3654fec866d5b0aae7c888dee38bfc2328d389fb1dfb755f7d1bff8 }, -- Art. 19(5)
  { art := 1900, para :=  600, textSha := 0xb72dafcae8025f2c8554369385dfa0de6fe4a730c78545a9cb11ed34a5905f71 }, -- Art. 19(6)
  { art := 1900, para :=  700, textSha := 0x7399f9482187c6593ea87f7fe5f910cace8d9da1c1206dc3016749ea52bb661a }, -- Art. 19(7)
  { art := 1900, para :=  800, textSha := 0x40fd61738ea1ffc891e350b11b2fd6399a71fb8acb8c356c63e90b0a58dfe6af }, -- Art. 19(8)
  { art := 2000, para :=  100, textSha := 0x803967c695b10a32ab048a18b9c7a8f9c1ecd8898a461c8c9ec8a7db366d03c2 }, -- Art. 20(1)
  { art := 2000, para :=  200, textSha := 0xa845f6f6e250392247ac21c4a0b67d0d3085195502879acc0c4b15e5934cabcf }, -- Art. 20(2)
  { art := 2000, para :=  300, textSha := 0x028c43506e5d8e87a799d7cc92b49a037b880dfd05867c97a896eea8c38e9d90 }, -- Art. 20(3)
  { art := 2000, para :=  400, textSha := 0x0cc0151cc6647ff50676e46655f65d395aa24b5436269763d609264926c4c8c7 }, -- Art. 20(4)
  { art := 2000, para :=  500, textSha := 0x9fe87222c402b8e0ff40fc68aec66a0f6bc0372a48631724776ed4cca775bebd }, -- Art. 20(5)
  { art := 2000, para :=  600, textSha := 0xcbdde308178457bad5da2345bc8845eead72b44d930a75508afba66719aba74f }, -- Art. 20(6)
  { art := 2001, para :=  100, textSha := 0x8224b3bf9dcdb97fc7b26fc942dc8900b9fa220b73ccc20434c1e35bfce512c9 }, -- Art. 20^1(1)
  { art := 2001, para :=  200, textSha := 0x197488e8ab6f99c609b5e79bab20fb53f0d8dfa1d11cf42c80e6c56763795fe5 }, -- Art. 20^1(2)
  { art := 2001, para :=  300, textSha := 0x4022af505468e5a1b17f2801d0b330eb30e2fb2619c4998e844ce63d5f8b5d16 }, -- Art. 20^1(3)
  { art := 2001, para :=  400, textSha := 0x2392e456accebec23b292795090949bc45b0153fdaab1e5af84436595bb5b44b }, -- Art. 20^1(4)
  { art := 2001, para :=  500, textSha := 0x70ffa9acd332e208fc719f1357e40345325080783fe9820c88f5ad68a7e43538 }, -- Art. 20^1(5)
  { art := 2001, para :=  600, textSha := 0x9e812007a52564fa29b1334fde42a0a6dfe38f391013ebcd6a235cba4caecb18 }, -- Art. 20^1(6)
  { art := 2001, para :=  700, textSha := 0xdadfcd4a4388790f36fdea8d8ec08c45136d343771c74009e08ef49a729d16c6 }, -- Art. 20^1(7)
  { art := 2001, para :=  800, textSha := 0xc56d2238e5a44508a0a256389d1aeee7ebdd99a946ab18c6e24dad27f0cea447 }, -- Art. 20^1(8)
  { art := 2001, para :=  900, textSha := 0x9c19ffe2be37d43c7ebe5019b2707028d83e284b8b8e3b0bef9330e5641ad96a }, -- Art. 20^1(9)
  { art := 2001, para := 1000, textSha := 0xac151b671b7d8878d3fbe29b811c7049e3794ebfe1f113714798a76207c2e5c1 }, -- Art. 20^1(10)
  { art := 2001, para := 1100, textSha := 0x83a55bf1888e1731757e1d8cc3de37a7ab452e89794b59de94b4bbbdd83d468b }, -- Art. 20^1(11)
  { art := 2100, para :=    0, textSha := 0xf3822b0142de76f3ec043bd8d38f3d61c03d27f1c63c51fc31773d61766cba53 }, -- Art. 21
  { art := 2201, para :=    0, textSha := 0x5a6ae965027308d0c26823613d3b68455438072e8a2c7e67c83f9a234edae309 }, -- Art. 22^1
  { art := 2300, para :=    0, textSha := 0x1257cd8ccc33693b2ec29e8dd0a6ebfaf5eb1ac75432b09383eee243bd9b7eae }, -- Art. 23
  { art := 2400, para :=  100, textSha := 0x0ebfc7fe399c52449278c5ac5213020f14ae5f4d4d65fd042cb3d6949ca95e3b }, -- Art. 24(1)
  { art := 2400, para :=  200, textSha := 0xcedbac37d3cb03553df7cf27fcd3b075dc9c826312887e99dc913f064d17a53a }, -- Art. 24(2)
  { art := 2400, para :=  300, textSha := 0x8e68d85fdcc02715190f5f65c48487e87fd8c37644361c04c80bb14f71989f59 }, -- Art. 24(3)
  { art := 2400, para :=  400, textSha := 0x8caa297506217d83431bee8f38f6817611eb3874ccc8f409640af19f2faf9a63 }, -- Art. 24(4)
  { art := 2400, para :=  500, textSha := 0xf118cb9ace8e7894da15d795bea551df1e4b6978ad7ca16ac4b8d2c69cee74f4 }, -- Art. 24(5)
  { art := 2400, para :=  600, textSha := 0xa332edcc63fdec9c200a7a900917f03bb9bff05087f15b4595cb94fc0fd3e8c8 }, -- Art. 24(6)
  { art := 2400, para :=  700, textSha := 0x6d49356d4def1892a57b9c1e47b0c6044ea9b0d86ee41260294486b6dedc9e71 }, -- Art. 24(7)
  { art := 2900, para :=  100, textSha := 0xd733e64686ff19bc9fabfa77ca4dc1ed6b3a626c450d1f311f9fb05f78afe441 }, -- Art. 29(1)
  { art := 2900, para :=  200, textSha := 0xa12bc3b472dc087d2f7df1ec545cc5d0346618d1f6854c0bda6c0d79d845f590 }, -- Art. 29(2)
  { art := 2900, para :=  300, textSha := 0x3c1a9339601b1457ce82280ba9f28fb67f0c0fa0ab63f3dc59ae4ffd68971333 }, -- Art. 29(3)
  { art := 2900, para :=  400, textSha := 0xcf27964e8b03200c09ad4651b27cae98f0240f51f7bae14613444512b02e24e0 }, -- Art. 29(4)
  { art := 2900, para :=  500, textSha := 0xc6458a392f2f5aea55fe26ad004fef598a3b26689ac994cdea7d189d582cc577 }, -- Art. 29(5)
  { art := 3000, para :=  100, textSha := 0x3a09b11c79b9e4881e569e40e0950424054a83d175f50dabefb4d9315862e312 }, -- Art. 30(1)
  { art := 3000, para :=  200, textSha := 0x1c285739b848c81a08c8c2d1d3ef79fce93c8710ddc434fa8431a71983af4f3a }, -- Art. 30(2)
  { art := 3100, para :=  100, textSha := 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902 }, -- Art. 31(1)
  { art := 3100, para :=  200, textSha := 0xe51a8453d751c0246293c71295db0ca766b0cf573c8beb87e2f7c171384643ea }, -- Art. 31(2)
  { art := 3100, para :=  300, textSha := 0xc950bdbbeab6a422a5cc4bbe7549556d4b834699d36cbab9fd37363bc448ca74 }, -- Art. 31(3)
  { art := 3100, para :=  400, textSha := 0x41ff3fcac3598117d3af22da4a8678f829a88d7e3016550494b54b38ad585334 }, -- Art. 31(4)
  { art := 3100, para :=  500, textSha := 0xad016f892d55231a1820c6d3a1b55d9e356cfeaef125b1c161a8af93bbfb4f5b }, -- Art. 31(5)
  { art := 3100, para :=  600, textSha := 0x817e9776ad6c0fceed9b6a517c0d67040d968b5a7b058c3b0a8782a820800826 }, -- Art. 31(6)
  { art := 3100, para :=  700, textSha := 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53 }, -- Art. 31(7)
  { art := 3100, para :=  800, textSha := 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89 }, -- Art. 31(8)
  { art := 3400, para :=  100, textSha := 0x66a85b12a094745ef65abd5aa228501ab67078f517ad9fa3106b335dd96e0a84 }, -- Art. 34(1)
  { art := 3400, para :=  200, textSha := 0x7cea77861ab14169c4d8c478ab399ee8a60583e469be29fcc5f11f1044813b8d }, -- Art. 34(2)
  { art := 3400, para :=  300, textSha := 0x2063a1b1b8e1622e90a828b044da97eb88210930bc7677203a64c426f6a71d00 }, -- Art. 34(3)
  { art := 4000, para :=    0, textSha := 0xaaead05828e3095c7cc1825c672806156ebb3ce396d44512a942b1a1ff0aa8be }, -- Art. 40
  { art := 4006, para :=  100, textSha := 0xbc79d86de85c9f3dd7785515f6bd6496f0df235d31206211719c659e2def8727 }, -- Art. 40^6(1)
  { art := 4006, para :=  200, textSha := 0xf793ba30429f70fa9e7f33909543d1ee2c37caf001072fc01db4430d7cc0ff48 }, -- Art. 40^6(2)
  { art := 4006, para :=  300, textSha := 0x1aaa2136ae868693d14974a2c6ffc9f8fa2fc5c1be6eb07f8d786dd3fa211baf }, -- Art. 40^6(3)
  { art := 4006, para :=  400, textSha := 0x21e1d5bac0972a94168a78a25f5074039bf8990024ef7fab77f6f145c28e9ade }, -- Art. 40^6(4)
  { art := 4006, para :=  500, textSha := 0xa2cfd0dbf720abd5bf19529595e8f3650c34b0e9095219227e557eccedbe8e24 }, -- Art. 40^6(5)
  { art := 4006, para :=  600, textSha := 0x8ad3ae5af9a6510f8a6aae34afcfaa8247d506c062ad9ef286914d29104fc57e }, -- Art. 40^6(6)
  { art := 4006, para :=  700, textSha := 0x328805504189d52c0c38adbc954d53b23e88e6243a4a830fc43284dd32e78d03 }, -- Art. 40^6(7)
  { art := 4007, para :=  100, textSha := 0xc3781157b7b4916ce9e18a418ef6e3359a8a4c60ea25df32eb08be26b320deb9 }, -- Art. 40^7(1)
  { art := 4007, para :=  200, textSha := 0xa2b795179c98d9a53f69e6e07476b0a52e195455634313c5618159f2ab24291e }, -- Art. 40^7(2)
  { art := 4008, para :=    0, textSha := 0xeebde60c557454f9b9d84faf16c4e1c8e0f39ce098350683283162115a7f0a1a }, -- Art. 40^8
  { art := 4100, para :=  100, textSha := 0x8cd1be456d41777839286234cca67a2f4babc01db7759dcd3955592647aa6401 }, -- Art. 41(1)
  { art := 4100, para :=  200, textSha := 0xbda0e33e1d9f0677845c0313dcca9f0c05bc6b11a923073e4f1c7210cb2fdfcf }, -- Art. 41(2)
  { art := 4100, para :=  300, textSha := 0x9e5b02221e52d522fa6a07e7f2f605030c5181e82f166f0124b9d934366ef545 }, -- Art. 41(3)
  { art := 4100, para :=  400, textSha := 0x7e03cfb688b1df5c502e1a25c2ba439f242c928563ae35f8b0b73b64eec64fc1 }, -- Art. 41(4)
  { art := 4100, para :=  500, textSha := 0x91e988431e35a005936be14967932989cacfa0b0a729a0813c973fe99b0055fa }, -- Art. 41(5)
  { art := 4100, para :=  600, textSha := 0x0f9e903eb8cc997703159528e197c45676942be4390860b93b7ca70d64cf05ec }, -- Art. 41(6)
  { art := 4100, para :=  700, textSha := 0x5e43f17a7e42eae45210fe511e27e58b913abcb719f2901414537e1d9a6c74c4 }, -- Art. 41(7)
  { art := 4100, para :=  800, textSha := 0x416b2de678e9277d657b6c886c1b569671e7f159b02a6f0a57e8adfb89cd4feb }, -- Art. 41(8)
  { art := 4100, para :=  900, textSha := 0xdc7a69e78b56b35cddb61116b971deb9511eec5668daf1b4f1bf8d9b61da2447 }, -- Art. 41(9)
  { art := 4100, para := 1000, textSha := 0x807de0c1da0ee2a175c1b40ba88cb8d48d3b3d0ce3e00cd7d844bb2b7fcb9f1d }, -- Art. 41(10)
  { art := 4100, para := 1001, textSha := 0x2bce9674428e8332cb62b59a163607c5f3c08805fda333dc7e6e35c38e31e753 }, -- Art. 41(10^1)
  { art := 4100, para := 1100, textSha := 0x8c1b64fb3afd22573574562713d84b2a9248e6e47c76d4fc2191eea16b85f452 }, -- Art. 41(11)
  { art := 4100, para := 1200, textSha := 0x6c2d282b20f8d79b9f87d7e2d63c70b21669c7db7910ddcef51d69dfc7d6951b }, -- Art. 41(12)
  { art := 4100, para := 1300, textSha := 0x126505ddbcf05a9e9ea2814366b56adbdeb09eff8f1a3e002b7cde7df3502295 }, -- Art. 41(13)
  { art := 4100, para := 1400, textSha := 0x4e1c477bcd189929ea224c962d8ec343623151df702e5a9ebafaa3f433d90c53 }, -- Art. 41(14)
  { art := 4100, para := 1500, textSha := 0x9166d73ec6060d9e1fdd177b0c946b3183b613fb4ac12aad65212f2545484286 }, -- Art. 41(15)
  { art := 4100, para := 1600, textSha := 0x2ba6305e717102b0ccb21893353274d2d8da283c873345c8b65d2c56fb7e8102 }, -- Art. 41(16)
  { art := 4100, para := 1700, textSha := 0x6c4d75981adcc8fb9714d8be40e9a313b4967233db11aed6f552cd96eabd129c }, -- Art. 41(17)
  { art := 4100, para := 1701, textSha := 0x520b82d6bcbcbd65fa10ab0c9bddccc6e65dbc9745f30f86e8c3a9fff94e9e86 }, -- Art. 41(17^1)
  { art := 4100, para := 1800, textSha := 0x966c961714f8d75865da9e0778569fa29be4b08aa1da79d154f62194f8f75a31 }, -- Art. 41(18)
  { art := 4100, para := 1900, textSha := 0xbd09503acc2685db5e08ef527f1bdf7b86964003347648072f042b855b8a73a5 }, -- Art. 41(19)
  { art := 4100, para := 2000, textSha := 0xe067b898fef4d697c1acbe86dee739eb013e4b35b449b706ec0f8599f25a9948 }, -- Art. 41(20)
  { art := 4200, para :=  100, textSha := 0xf9a3c3f801b8aab08803ca7180f47b340b62b3076b027f79151325bd7ec989d5 }, -- Art. 42(1)
  { art := 4200, para :=  200, textSha := 0x385fa6369da1caa0e1a00c36ceb4ef9c53b8e2571138566bf3edfb915d2c24a0 }, -- Art. 42(2)
  { art := 4200, para :=  300, textSha := 0xa84e6a38ddc396f471a73ed6fcd2a3048e7266d09ba09705beff916cb9057bf0 }, -- Art. 42(3)
  { art := 4200, para :=  400, textSha := 0xe0927122b4728f2370b084e31c8e75f30a4a7eb95596f019fae4c31f7e9ed10e }, -- Art. 42(4)
  { art := 4200, para :=  401, textSha := 0x6f5ce09ed9894ca169b1aa47c585189eeb4fb5c748669700a841d85554ff6cb2 }, -- Art. 42(4^1)
  { art := 4200, para :=  500, textSha := 0x7fdc6b0065a24f27128017c128bd308ef31e906f850b122457307e5fc2b523b2 }, -- Art. 42(5)
  { art := 4300, para :=  100, textSha := 0x4571e6e12e4d04227d6462c05cefc56d1ce17b905c1af7b5c914a863d95c347a }, -- Art. 43(1)
  { art := 4300, para :=  200, textSha := 0xda563e1eb0de9403e1fef90f6a92f79e5b341916a32334ad0026761586b24af7 }, -- Art. 43(2)
  { art := 4300, para :=  300, textSha := 0x8a040302538837a252b43731856a24c5161e53ab742005ab427f4fada32e4789 }, -- Art. 43(3)
  { art := 4300, para :=  400, textSha := 0x1427a0ffe39ab21a82d1478f3d5f74a7fbf661c258654d57e4b7f296ee924147 }, -- Art. 43(4)
  { art := 4300, para :=  500, textSha := 0xb9fe37f33fcebeef320737b3c01911f00da848ece396ac177551219d1d953247 }, -- Art. 43(5)
  { art := 4400, para :=    0, textSha := 0x287c9580f377dfec49e460d5bb98136424ec93173396929a9b0a3887095ecd9e }, -- Art. 44
  { art := 4500, para :=  100, textSha := 0x3748d3462a2d35dfc45c3ab173cdd81250ff319da5373566ce6ba52864a26162 }, -- Art. 45(1)
  { art := 4500, para :=  200, textSha := 0xc708e0a285a2950554095df7dc4addfd452c4272fc92c0155635c25c06595b87 }, -- Art. 45(2)
  { art := 4500, para :=  300, textSha := 0x6fd0114a99d74cd735ac59f3a0442336dc9ffceb3a74d9b439b4b87004911386 }, -- Art. 45(3)
  { art := 4500, para :=  400, textSha := 0x9aa1e43111c11fcaa7d12ee5e5974d9b9355d02fe3a34c2a69019f2fe5450abd }, -- Art. 45(4)
  { art := 4500, para :=  500, textSha := 0xbb8c60569f778beabb160fdd696e81c50ccab2a317341c81fc73147e62f4adb5 }, -- Art. 45(5)
  { art := 4500, para :=  600, textSha := 0x44abd6c62c0e82dd1887d0ff84398a65f3b2eb812e47ab3fd0e950ed64513209 }, -- Art. 45(6)
  { art := 4500, para :=  700, textSha := 0xa13c039cfafe4cddbf5e383b37b1b1c36268b06580954ccf1afd83946d930e07 }, -- Art. 45(7)
  { art := 4500, para :=  800, textSha := 0xb8d647a0053c6b6be3e1ca73ba7bf088d467e5ed460fbde3340147f88d05d1f9 }, -- Art. 45(8)
  { art := 4500, para :=  900, textSha := 0x20e5fa0d22d13a620a8c103936ad90e722914fdc18b0d03a9ebcb12dd8e53c64 }, -- Art. 45(9)
  { art := 4500, para := 1000, textSha := 0x146fbfd9c3ee60ed47b418f22a13e8ef5c88dc80a81f91160e58b4244d0ec97e }, -- Art. 45(10)
  { art := 4500, para := 1100, textSha := 0xba0b8cb24e5c347a092f588aecb8febd1ed5da0694649ee83cd570b705610802 }, -- Art. 45(11)
  { art := 4500, para := 1200, textSha := 0xc4bdbc5df31ee5c3b1334398b96008dd556ed6dfc80e98997412bb1ea37dc4b3 }, -- Art. 45(12)
  { art := 4500, para := 1300, textSha := 0x0fc29b538d6cc334da97975a4987f99a391ad1e86ef53bb58df413e5e1aef07a }, -- Art. 45(13)
  { art := 4500, para := 1400, textSha := 0xbc2339149216950c69ab8beec8259995cbb738d056a57231bbe812ddf1b522d0 }, -- Art. 45(14)
  { art := 4500, para := 1500, textSha := 0x3e22a1229ab476365f3cb153b355c6dddb23594d2153ae1233787ced30c45bff }, -- Art. 45(15)
  { art := 4500, para := 1600, textSha := 0xd309885e15c41083fd31cd3a7364e4c6abd4428614d617f030aefecad0ca8d29 }, -- Art. 45(16)
  { art := 4500, para := 1700, textSha := 0xd756c5b30c4244f4bf4e4bc53d6f589e944ccff873f3c4cb4aa9e1fda8e3d4fb }, -- Art. 45(17)
  { art := 4500, para := 1800, textSha := 0x53a1ae350f766cd34eebf69277ef45d7d7a401b2385463b97458bd1fd3de0f24 }, -- Art. 45(18)
  { art := 4500, para := 1900, textSha := 0xd4210b353cf7dac047127116e954c17a1b930d7e9a560a4be343521994571794 }, -- Art. 45(19)
  { art := 4500, para := 2000, textSha := 0xdc3e0c6efb7c41930177c6e01b42649e21d6b361ce1c1efc893428d2b7bf2f1f }, -- Art. 45(20)
  { art := 4500, para := 2100, textSha := 0xb582e12b0400bf7262a4214b914e53ff6dddbd886687641c6103932ee62013e5 }, -- Art. 45(21)
  { art := 4500, para := 2101, textSha := 0x60147f466b220648e01d4949acd6d9abed4f6ca7f846a70280ef06fa1feb9d93 }, -- Art. 45(21^1)
  { art := 4500, para := 2102, textSha := 0xc0a3081979ddccf1e1c939febb800f0dcc11b52a8a65632575a0b1f3027c17c9 }, -- Art. 45(21^2)
  { art := 4500, para := 2103, textSha := 0x5f4b4f196d3e3a56d7c500700ecde5e29f121d7650178b2f57ebb63b98708a81 }, -- Art. 45(21^3)
  { art := 4500, para := 2104, textSha := 0xa791ffeff77a99fa4e15dd28cd01baa201a35b0183ff265d199e9055d8101f57 }, -- Art. 45(21^4)
  { art := 4500, para := 2200, textSha := 0x2685a1ec6abd104634e3575f1e05b4b66705d8eb481f12a53238aee148e2e2e9 }, -- Art. 45(22)
  { art := 4500, para := 2300, textSha := 0x70794ebe22ef6ecebb56acf8365ebf6fe347d3ae160a0987b22aed92b78a8590 }, -- Art. 45(23)
  { art := 4600, para :=    0, textSha := 0xa22e57bb1b2357964257e5c15bcc559a1913d0800f2aab4083d619940ca712f2 }  -- Art. 46
]

/-- `Titlul III` pinned digests (`14` active nodes in `T04.tree`: `Arts. 55, 56`). -/
def citResidual_cites_T04 : List Cite := [
  { art := 5500, para :=  100, textSha := 0xa03af4a1858e4c120bcef5b0851efad739069ef0ed1c44680ebc8d9bc7514e02 }, -- Art. 55(1)
  { art := 5500, para :=  200, textSha := 0xb39bec637481bd04975920f963cd9cb205c055c6ccbe57761610ecd90b3e19db }, -- Art. 55(2)
  { art := 5500, para :=  300, textSha := 0xc8ec5446773bc95257f0669b58d39d683bba4e3909484b88d98fc00874e1f2b3 }, -- Art. 55(3)
  { art := 5500, para :=  400, textSha := 0xf275917dc350a7e5b9bd4e6a0eea80eec0e4d718959968399b546663a66f51b7 }, -- Art. 55(4)
  { art := 5500, para :=  500, textSha := 0x42bacefb202616a36f2092bca2eb5d35dcf07373ea0957a6bc5b9a144f0c5bea }, -- Art. 55(5)
  { art := 5600, para :=  100, textSha := 0xd6d57e91d7d9cbd2cd02383bff472932c4c851cd42ba40571ce18c4a9f0de44b }, -- Art. 56(1)
  { art := 5600, para :=  103, textSha := 0x0882991afdc33877d7ab482584ee1e2c32318cd0adc96fe65d3190e20d3622c5 }, -- Art. 56(1^3)
  { art := 5600, para :=  200, textSha := 0x9a0fd5112f2cbe77b4769b73e7903aa1f9862d189d3d2d0740128d8872df7c70 }, -- Art. 56(2)
  { art := 5600, para :=  203, textSha := 0x71c8b5c04c54a5f5625898a4442184af163e90f56c2c1ff18c83b4689ace8165 }, -- Art. 56(2^3)
  { art := 5600, para :=  204, textSha := 0x5459ce333b0b82aa9876683f66734543d1a2f13015fcb0dbf4d6591e34635cd9 }, -- Art. 56(2^4)
  { art := 5600, para :=  205, textSha := 0x362d0fe102aca85bc7d6734a9b1b004f9cb71d56da2a3246c138693a24187dfa }, -- Art. 56(2^5)
  { art := 5600, para :=  300, textSha := 0x6b6a9ef1f98ad346d25f9773d97e4f8a95172ce293c4875071844e987fff230a }, -- Art. 56(3)
  { art := 5600, para :=  400, textSha := 0x16c77b02ec565489dbd16a703e5a833420b33a771d4f6285f6e47706bf5996a6 }, -- Art. 56(4)
  { art := 5600, para :=  500, textSha := 0x966c961714f8d75865da9e0778569fa29be4b08aa1da79d154f62194f8f75a31 }  -- Art. 56(5)
]

/-- Complete authoritative Lane L citation list: `181` distinct active nodes (`23 + 144 + 14`). -/
def citResidual_cites : List Cite :=
  citResidual_cites_T01 ++ citResidual_cites_T02 ++ citResidual_cites_T04

theorem citResidual_cites_counts :
    citResidual_cites_T01.length = 23 ∧
    citResidual_cites_T02.length = 144 ∧
    citResidual_cites_T04.length = 14 ∧
    citResidual_cites.length = 181 := by
  decide +kernel

theorem citResidual_cites_unique :
    uniqueCiteKeys (citResidual_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Legislative CI theorem: EVERY single one of the `181` active Fiscal Code nodes across `T01`,
    `T02`, and `T04` matches `legislatie.just.ro` byte-for-byte after `normalize_v1`. -/
theorem citResidual_cites_fresh :
    citResidual_cites_T01.all (Corpus.citeFresh RoFiscal.Generated.CF.T01.tree) = true ∧
    citResidual_cites_T02.all (Corpus.citeFresh RoFiscal.Generated.CF.T02.tree) = true ∧
    citResidual_cites_T04.all (Corpus.citeFresh RoFiscal.Generated.CF.T04.tree) = true ∧
    citResidual_cites.all verifyLaneLCite = true := by
  decide +kernel

/-- Exhaustive single-bit mutation test: flipping the least-significant bit of ANY of the `181`
    pinned SHA-256 digests immediately causes `verifyLaneLCite` to reject it! -/
theorem citResidual_cites_catches_mutation :
    citResidual_cites.all (fun c => !verifyLaneLCite { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-- Companion acts (`Corpus.BatchAProvenance` + `Corpus.BatchCProvenance`) and repealed/eliminated corpus sentinels. -/
theorem citResidual_companion_acts_and_sentinels :
    (findBatchCSuppActPin "legea_213_2026").map (·.rawSha256) =
      some 0x5b88a37c04613afb8726f021fd2c893443e3a75c9b278f7922b4a91cd870239f ∧
    (findBatchCSuppActPin "omf_987_2026").map (·.rawSha256) =
      some 0x93fe9a76847740b57dd7b02cde682d6a777daf6211006a7d95c6f0fd3f9fdf93 ∧
    (findBatchCSuppActPin "omf_540_2025").map (·.rawSha256) =
      some 0xbef67e7e418114d7e8ca30e0f50736487fbe79456d924a9efda4318b99dc82f2 ∧
    (findBatchCSuppActPin "omf_5_2026").map (·.rawSha256) =
      some 0xccbe521e259b6c3a809a640e77f58a00dd8525f9d00d63ed509c082328d3ec82 ∧
    (batchAActPins.find? (·.actId == "oug_8_2026")).map (·.rawSha256) =
      some 0x0bc0a3da81524f9edb91e645108b24ac475b46b4ac1a3b0ddedf7576a09d223e ∧
    (match RoFiscal.Generated.CF.T02.tree.find 4300 with
     | some a => match a.paras.find 600 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T02.tree.find 4500 with
     | some a => match a.paras.find 2400 with
       | some p => p.eliminated && p.eliminatedOn == some (ymd 2026 1 1)
       | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T04.tree.find 5600 with
     | some a =>
       (match a.paras.find 101 with | some p => p.repealed | none => false) &&
       (match a.paras.find 201 with | some p => p.repealed | none => false)
     | none => false) = true := by
  decide +kernel

/-!
## 1. Exact Rational & Verdict Helpers (Core Lean 4.36.0)
-/

/-- Minimum of two integers. -/
def minInt (a b : Int) : Int := if a ≤ b then a else b

/-- Standard CIT rate `16%` (`Art. 17`). -/
def citRate16 : Rat := 16 / 100

/-- Special nightclub / casino minimum revenue rate `5%` (`Art. 18`). -/
def specialRate5 : Rat := 5 / 100

/-- 3% compliance bonification rate (`OUG 8/2026 Art. 7(1)` / `OMF 540/2025`). -/
def bonusRate3Pct : Rat := 3 / 100

/-- Require a public input fact; `none` blocks with `.missing [.inputFact path []]`. -/
private def needInput {α : Type} (path : String) : Option α → Verdict α
  | some x => .value x
  | none => .blocked (.missing [.inputFact path []])

/-- Every verdict in a list is `true`; short-circuits on the first known `false`. -/
def vAll : List (Verdict Bool) → Verdict Bool
  | [] => .value true
  | v :: vs => Core.Verdict.bind v fun b => if b then vAll vs else .value false

/-- Exact uninterrupted 1-year holding period test (`Arts. 23, 24, 43`): validates both dates first,
    then bounds leap-day `29 Feb` ambiguity strictly to the 1-day seam (`28 Feb` vs `1 Mar`), so
    dates unambiguously past `1 Mar` return `.value true` and dates before `28 Feb` return `.value false`. -/
def heldOneYear (acquired ref : Core.Date) : Verdict Bool :=
  if !(CDate.valid) acquired || !(CDate.valid) ref then .blocked (.conflict 2300 0)
  else
    let bounds := CDate.addYearsBounds acquired 1
    if bounds.2.serial ≤ ref.serial then .value true
    else if ref.serial < bounds.1.serial then .value false
    else .blocked (.disputed 2301)

/-!
## 2. Title I General Rules (`Arts. 8, 8^1, 9, 10, 12` + `Legea 213/2026`)
-/

/-- `Art. 8(4) lit. a)-f)` preparatory/auxiliary excluded uses (with exact 1-month fair-sale check in `lit. d)`). -/
inductive ExcludedUseArt8 where
  | storageOrDisplayFacility                  -- lit. a)
  | stockForStorageOrDisplay                  -- lit. b)
  | stockForProcessingByOther                 -- lit. c)
  | fairSale (fairEnd sale : Core.Date)           -- lit. d): sold <= 1 month after fair end
  | purchasingOrInformation                   -- lit. e)
  | preparatoryOrAuxiliary                    -- lit. f)
deriving DecidableEq, Repr

/-- `Art. 8(4) lit. d)` check: `"daca produsele ori bunurile sunt vandute nu mai tarziu de o luna
    dupa incheierea targului sau a expozitiei"`, validating dates and bounding month-end ambiguity. -/
def ExcludedUseArt8.applies : ExcludedUseArt8 → Verdict Bool
  | .fairSale fairEnd sale =>
      if !(CDate.valid) fairEnd || !(CDate.valid) sale then .blocked (.conflict 800 400)
      else
        let bounds := CDate.addMonthsBounds fairEnd 1
        if sale.serial ≤ bounds.1.serial then .value true
        else if bounds.2.serial < sale.serial then .value false
        else .blocked (.disputed 80401)
  | _ => .value true

/-- How a fixed place (or construction activity) qualifies under `Art. 8(1)-(4)`. -/
inductive FixedPlaceMode where
  | noFixedPlace
  | businessPlace                                                  -- Art. 8(2)
  | onlyExcluded (use : ExcludedUseArt8)                           -- Art. 8(4)(a)-(f)
  | combination (uses : List ExcludedUseArt8) (wholePrepAux : Option Bool) -- Art. 8(4)(g)
deriving DecidableEq, Repr

/-- `Art. 8(3),(8)` construction, assembly, or supervision project with directly linked contracts
    and `Art. 8(4)` override flag (adjudication **D1**: verbatim `Art. 8(4)` overrides `alin. (1)-(3)`!). -/
structure ConstructionProject where
  main : DateSpan
  linked : List DateSpan
  excludedByArt8_4 : Bool -- D1: Art. 8(4) expressly says "Prin exceptie de la alin. (1)-(3)"
deriving DecidableEq, Repr

/-- The first day the stored profit tax law covers: the first stored profit tax rate. -/
def profitTaxCoveredFrom : Day := Parameters.Profit.standardProfitTaxRate.earliest.first

/-- Evaluate `Art. 8(3),(4),(8)` total construction-site duration with exact Gregorian dates,
    chronological & overlap/duplicate validation, and strict-inequality open-question boundary
    (**D1**, **D2**, **U8**): exact 6-month anniversary equality (or missing-day clamped month-end)
    blocks as `.disputed 80301`, while clamped + 1 strictly exceeds 6 months. -/
def evalConstructionPermanentEstablishment (c : ConstructionProject) : Verdict Bool :=
  if c.excludedByArt8_4 then .value false
  else if !c.main.ok || c.linked.any (fun s => !s.ok) then .blocked (.conflict 800 300)
  else if c.linked.any (fun s => decide (s.first.serial < c.main.first.serial)) then .blocked (.conflict 800 300)
  else
    let allSpans := c.main :: c.linked
    if art8AnySpanPair art8SpanDuplicate allSpans then .blocked (.conflict 800 300)
    else if art8AnySpanPair art8SpanOverlaps allSpans then .blocked (.disputed 80301)
    else
      let extra : Int := (c.linked.map DateSpan.days).foldl (· + ·) 0
      let effEnd : Int := c.main.last.serial + extra
      match compareArt8SixMonthBoundary c.main.first effEnd with
      | .exceedsSixMonths => .value true
      | .belowSixMonths => .value false
      | .atExactAnniversary | .atMissingTargetDayMonthEnd => .blocked (.disputed 80301)

/-- Evaluate `Art. 8(3),(4),(8)` construction-site PE as of `evalDate` using elapsed spans only (**U20**):
    checks invalid dates, pre-base links, and duplicate spans first, then not-yet-started (`evalDate < main.first`),
    then overlaps on nonempty elapsed spans only, and shares `compareArt8SixMonthBoundary` with `Art8`. -/
def evalConstructionPermanentEstablishmentAsOf (evalDate : Core.Date) (c : ConstructionProject) : Verdict Bool :=
  if evalDate.serial < profitTaxCoveredFrom then .blocked (.beforeCoverage profitTaxCoveredFrom)
  else if !(CDate.valid) evalDate then .blocked (.conflict 800 300)
  else if c.excludedByArt8_4 then .value false
  else if !c.main.ok || c.linked.any (fun s => !s.ok) then .blocked (.conflict 800 300)
  else if c.linked.any (fun s => decide (s.first.serial < c.main.first.serial)) then .blocked (.conflict 800 300)
  else
    let allSpans := c.main :: c.linked
    if art8AnySpanPair art8SpanDuplicate allSpans then .blocked (.conflict 800 300)
    else if evalDate.serial < c.main.first.serial then .value false
    else if anyElapsedSpanOverlap evalDate allSpans then .blocked (.disputed 80301)
    else
      let effMainLast : Int := minInt c.main.last.serial evalDate.serial
      let extra : Int := (c.linked.map (fun s => s.elapsedDaysAsOf evalDate)).foldl (· + ·) 0
      let effEnd : Int := effMainLast + extra
      match compareArt8SixMonthBoundary c.main.first effEnd with
      | .exceedsSixMonths => .value true
      | .belowSixMonths => .value false
      | .atExactAnniversary | .atMissingTargetDayMonthEnd => .blocked (.disputed 80301)

/-- `Art. 8(4)` evaluation for a fixed place. -/
def evalFixedPlacePermanentEstablishment : FixedPlaceMode → Verdict Bool
  | .noFixedPlace => .value false
  | .businessPlace => .value true
  | .onlyExcluded u => Core.Verdict.bind u.applies fun ok => .value (!ok)
  | .combination us whole =>
      Core.Verdict.bind (vAll (us.map ExcludedUseArt8.applies)) fun ok =>
        if !ok then .value true
        else Core.Verdict.bind (needInput "inp_fixed_place_combination_whole_prep_aux" whole) fun w => .value (!w)

/-- Contract category for `Art. 8(5)(a)` & `Legea 213/2026` (`(i)-(iii)`). -/
inductive AgentContractScope where
  | none
  | inNameOfNonResident          -- Art. 8(5)(a) pre-2027 & (i) from 2027
  | transferOrRightOfUseProperty -- (ii) from 2027
  | provisionOfServices          -- (iii) from 2027
deriving DecidableEq, Repr

/-- Dependent vs independent agent facts (`Art. 8(5)-(6)` + `Legea 213/2026`). -/
structure PermanentEstablishmentAgentFacts where
  actsInRomaniaForNonresident : Bool
  hasIndependentStatus : Option Bool                -- Art. 8(6) sentence 1 limb 1
  inOrdinaryCourseOfBusiness : Option Bool          -- Art. 8(6) sentence 1 limb 2 (U7)
  whollyOrAlmostWhollyForNonresident : Option Bool  -- Art. 8(6) sentence 2 limb 1
  nonArmsLengthConditions : Option Bool             -- Art. 8(6) sentence 2 limb 2
  concludesContracts : Bool                         -- Art. 8(5)(a) classic limb
  negotiatesAllElementsInRoSignedAbroad : Bool      -- Legea 213/2026 Art. I concluding-contracts definition (U7)
  principalRoleRoutineNoMod : Bool                  -- Legea 213/2026 BEPS Action 7 limb (>= 2027-01-01)
  contractScope : AgentContractScope
  limitedToArt8_4 : Bool                            -- Art. 8(5)(a) exception
  stockDeliveriesInRomania : Bool                   -- Art. 8(5)(b)
deriving DecidableEq, Repr

/-- `Art. 8(6)` independent agent status test (**U7**, **V08**):
    - Sentence 1 requires BOTH `hasIndependentStatus` AND `inOrdinaryCourseOfBusiness`;
    - Sentence 2 disqualifies immediately whenever BOTH `whollyOrAlmostWhollyForNonresident` AND
      `nonArmsLengthConditions` are established (even if `inOrdinaryCourseOfBusiness` is unknown!),
      while either `some false` symmetrically preserves independence once sentence 1 holds! -/
def evalAgentIndependent (a : PermanentEstablishmentAgentFacts) : Verdict Bool :=
  if a.hasIndependentStatus == some false || a.inOrdinaryCourseOfBusiness == some false then
    .value false
  else if a.whollyOrAlmostWhollyForNonresident == some true &&
      a.nonArmsLengthConditions == some true then
    .value false
  else match a.hasIndependentStatus, a.inOrdinaryCourseOfBusiness with
    | some true, some true =>
        match a.whollyOrAlmostWhollyForNonresident, a.nonArmsLengthConditions with
        | some false, _ | _, some false => .value true
        | _, _ =>
            let missing : List FactKey :=
              (if a.whollyOrAlmostWhollyForNonresident.isNone then [.inputFact "inp_agent_wholly_or_almost_wholly_for_nonresident" []] else []) ++
              (if a.nonArmsLengthConditions.isNone then [.inputFact "inp_agent_non_arms_length_conditions" []] else [])
            .blocked (.missing missing)
    | _, _ =>
        let missing : List FactKey :=
          (if a.hasIndependentStatus.isNone then [.inputFact "inp_agent_has_independent_status" []] else []) ++
          (if a.inOrdinaryCourseOfBusiness.isNone then [.inputFact "inp_agent_in_ordinary_course_of_business" []] else [])
        .blocked (.missing missing)

/-- `Art. 8(5)(a)` contract limb with `Legea 213/2026` `2027-01-01` temporal gate (**D3**, **U7**):
    - Strictly before `2027-01-01`: requires `concludesContracts` AND `inNameOfNonResident` AND `!limitedToArt8_4`.
    - On/after `2027-01-01`: includes full Romanian negotiation signed abroad (`negotiatesAllElementsInRoSignedAbroad`)
      in `"incheie contracte"`, plus `principalRoleRoutineNoMod`, for scopes `(i)-(iii)`. -/
def agentLitAMet (evalDate : Core.Date) (a : PermanentEstablishmentAgentFacts) : Bool :=
  if law213EffDate.serial ≤ evalDate.serial then
    (a.concludesContracts || a.negotiatesAllElementsInRoSignedAbroad || a.principalRoleRoutineNoMod) &&
      (a.contractScope != .none) && !a.limitedToArt8_4
  else
    a.concludesContracts && (a.contractScope == .inNameOfNonResident) && !a.limitedToArt8_4

/-- Resulting Permanent Establishment classification (`Art. 8(1)-(9)` + `Legea 213/2026`). -/
inductive PermanentEstablishmentStatus where
  | noPermanentEstablishment
  | fixedPlacePermanentEstablishment
  | fixedBaseIndividualPermanentEstablishment               -- Art. 8(9)
  | constructionSitePermanentEstablishment                  -- Art. 8(3),(8)
  | dependentAgentStockDeliveryPermanentEstablishment       -- Art. 8(5)(b)
  | dependentAgentAuthorityPermanentEstablishment           -- Art. 8(5)(a) classic & 2027 full-RO-negotiation
  | dependentAgentPrincipalRolePermanentEstablishment2027   -- Art. 8(5)(a) Legea 213/2026 (>= 2027-01-01)
deriving DecidableEq, Repr

/-- Evaluate `Art. 8(5)-(6)` dependent-agent PE, validating `evalDate` before applying the 2027 gate (**U8**). -/
def evalAgentPermanentEstablishment (evalDate : Core.Date) (a : PermanentEstablishmentAgentFacts) : Verdict PermanentEstablishmentStatus :=
  if evalDate.serial < profitTaxCoveredFrom then .blocked (.beforeCoverage profitTaxCoveredFrom)
  else if !(CDate.valid) evalDate then .blocked (.conflict 800 500)
  else if !a.actsInRomaniaForNonresident then .value .noPermanentEstablishment
  else
    let litA := agentLitAMet evalDate a
    if !(litA || a.stockDeliveriesInRomania) then .value .noPermanentEstablishment
    else
      Core.Verdict.bind (evalAgentIndependent a) fun ind =>
        if ind then .value .noPermanentEstablishment
        else if a.stockDeliveriesInRomania then .value .dependentAgentStockDeliveryPermanentEstablishment
        else if a.concludesContracts ||
            (decide (law213EffDate.serial ≤ evalDate.serial) && a.negotiatesAllElementsInRoSignedAbroad) then
          .value .dependentAgentAuthorityPermanentEstablishment
        else .value .dependentAgentPrincipalRolePermanentEstablishment2027

/-- Full input for `Art. 8(1)-(9)` Permanent Establishment evaluation. -/
structure PermanentEstablishmentFacts where
  evalDate : Core.Date
  isIndividual : Bool                   -- Art. 8(9): fixed base equivalence
  fixedPlace : FixedPlaceMode
  construction : Option ConstructionProject
  agent : Option PermanentEstablishmentAgentFacts
  controlRelationWithResident : Bool    -- Art. 8(7): never creates PE on its own
deriving DecidableEq, Repr

/-- True iff a `Verdict` is blocked specifically on a structural input `.conflict`. -/
def isConflictVerdict {α : Type} : Verdict α → Bool
  | .blocked (.conflict _ _) => true
  | _ => false

/-- Authoritative `Art. 8` Permanent Establishment evaluator (**D1**, **D2**, **D3**, **U8**, **U20**):
    - Validates `evalDate` and surfaces input conflicts first;
    - Evaluates construction sites strictly on elapsed spans as of `evalDate`;
    - An independently conclusive construction-site or dependent-agent PE is never masked by an
      unresolved fixed-place combination! -/
def evalPermanentEstablishmentStatus (inp : PermanentEstablishmentFacts) : Verdict PermanentEstablishmentStatus :=
  if inp.evalDate.serial < profitTaxCoveredFrom then .blocked (.beforeCoverage profitTaxCoveredFrom)
  else if !(CDate.valid) inp.evalDate then .blocked (.conflict 800 100)
  else
    let fpV : Verdict Bool := evalFixedPlacePermanentEstablishment inp.fixedPlace
    let siteV : Verdict Bool :=
      match inp.construction with
      | some c => evalConstructionPermanentEstablishmentAsOf inp.evalDate c
      | none => .value false
    let agV : Verdict PermanentEstablishmentStatus :=
      match inp.agent with
      | some a => evalAgentPermanentEstablishment inp.evalDate a
      | none => .value .noPermanentEstablishment
    if isConflictVerdict fpV then
      match fpV with | .blocked b => .blocked b | _ => .blocked (.conflict 800 400)
    else if isConflictVerdict siteV then
      match siteV with | .blocked b => .blocked b | _ => .blocked (.conflict 800 300)
    else if isConflictVerdict agV then
      agV
    else
      match fpV with
      | .value true => .value (if inp.isIndividual then .fixedBaseIndividualPermanentEstablishment else .fixedPlacePermanentEstablishment)
      | _ =>
          match siteV with
          | .value true => .value .constructionSitePermanentEstablishment
          | _ =>
              match agV with
              | .value .noPermanentEstablishment =>
                  match fpV with
                  | .blocked b => .blocked b
                  | .ask q y n => .ask q (Core.Verdict.bind y fun _ => .value .noPermanentEstablishment) (Core.Verdict.bind n fun _ => .value .noPermanentEstablishment)
                  | .value false =>
                      match siteV with
                      | .blocked b => .blocked b
                      | .ask q y n => .ask q (Core.Verdict.bind y fun _ => .value .noPermanentEstablishment) (Core.Verdict.bind n fun _ => .value .noPermanentEstablishment)
                      | .value false => .value .noPermanentEstablishment
                      | .value true => .value .constructionSitePermanentEstablishment
                  | .value true => .value (if inp.isIndividual then .fixedBaseIndividualPermanentEstablishment else .fixedPlacePermanentEstablishment)
              | .value o => .value o
              | .blocked b =>
                  match fpV with
                  | .blocked fb => .blocked fb
                  | _ => match siteV with | .blocked sb => .blocked sb | _ => .blocked b
              | .ask q y n => .ask q y n

/-- Separate `Art. 8` PE existence projection (`true` iff any PE channel conclusively fires). -/
def evalPermanentEstablishmentExists (inp : PermanentEstablishmentFacts) : Verdict Bool :=
  Core.Verdict.bind (evalPermanentEstablishmentStatus inp) fun o => .value (o != .noPermanentEstablishment)

/-- `Art. 8^1` Place of Effective Management (POEM) input. -/
structure PoemResidenceFacts where
  dualResidentUnderTreaty : Option Bool
  treatyTieBreakToRomania : Option Bool
  anafNotifiedResident : Option Bool
  notificationDate : Option Core.Date
  artificialArrangementFlag : Bool     -- Art. 8^1(7)
  txnId : Nat
deriving DecidableEq, Repr

/-- `Art. 8^1` POEM residency outcome. -/
structure PoemResidenceResult where
  residentInRomania : Bool
  subjectToTitleIICit : Bool
  registrationDeadline : Option Day    -- Art. 8^1(4)(a): affirmative RO ANAF notice date + 30 days
  shareholderChangeNoticeDays : Nat    -- Art. 8^1(2)(c): 45 calendar days
  minResidencyFiscalYears : Nat        -- Art. 8^1(4)(e): >= 1 fiscal year
deriving DecidableEq, Repr

/-- Helper resolving `Art. 8^1(1)-(4)` once anti-abuse is cleared (**U6**, **U8**):
    - Validates `notificationDate` if present;
    - Surfaces `.conflict 801 300` when DTT tie-break is RO but ANAF explicitly notified foreign residence;
    - Starts the 30-day registration clock ONLY upon affirmative Romanian ANAF notice (`some true`) and its date. -/
def evalPoemCore (inp : PoemResidenceFacts) : Verdict PoemResidenceResult :=
  match inp.notificationDate with
  | some d => if !(CDate.valid) d then .blocked (.conflict 801 400) else
      Core.Verdict.bind (needInput "inp_dual_resident_under_treaty" inp.dualResidentUnderTreaty) fun dual =>
        if dual then
          Core.Verdict.bind (needInput "inp_treaty_tie_break_to_romania" inp.treatyTieBreakToRomania) fun dttRo =>
            if !dttRo then
              .value
                { residentInRomania := false
                  subjectToTitleIICit := false
                  registrationDeadline := none
                  shareholderChangeNoticeDays := 45
                  minResidencyFiscalYears := 1 }
            else match inp.anafNotifiedResident with
              | some false => .blocked (.conflict 801 300)
              | none =>
                  .value
                    { residentInRomania := true
                      subjectToTitleIICit := true
                      registrationDeadline := none
                      shareholderChangeNoticeDays := 45
                      minResidencyFiscalYears := 1 }
              | some true =>
                  .value
                    { residentInRomania := true
                      subjectToTitleIICit := true
                      registrationDeadline := some (d.serial + 30)
                      shareholderChangeNoticeDays := 45
                      minResidencyFiscalYears := 1 }
        else
          Core.Verdict.bind (needInput "inp_anaf_notified_resident" inp.anafNotifiedResident) fun isRo =>
            .value
              { residentInRomania := isRo
                subjectToTitleIICit := isRo
                registrationDeadline := if isRo then some (d.serial + 30) else none
                shareholderChangeNoticeDays := 45
                minResidencyFiscalYears := 1 }
  | none =>
      Core.Verdict.bind (needInput "inp_dual_resident_under_treaty" inp.dualResidentUnderTreaty) fun dual =>
        if dual then
          Core.Verdict.bind (needInput "inp_treaty_tie_break_to_romania" inp.treatyTieBreakToRomania) fun dttRo =>
            if dttRo && inp.anafNotifiedResident == some false then
              .blocked (.conflict 801 300)
            else
              .value
                { residentInRomania := dttRo
                  subjectToTitleIICit := dttRo
                  registrationDeadline := none
                  shareholderChangeNoticeDays := 45
                  minResidencyFiscalYears := 1 }
        else
          Core.Verdict.bind (needInput "inp_anaf_notified_resident" inp.anafNotifiedResident) fun isRo =>
            .value
              { residentInRomania := isRo
                subjectToTitleIICit := isRo
                registrationDeadline := none
                shareholderChangeNoticeDays := 45
                minResidencyFiscalYears := 1 }

/-- Evaluate `Art. 8^1` POEM residency (fixes SpecA's registrationDeadline bug when `dttRo = false`). -/
def evalPoem (inp : PoemResidenceFacts) : Verdict PoemResidenceResult :=
  if inp.artificialArrangementFlag then
    .ask (.artificialTransaction inp.txnId)
      (.value
        { residentInRomania := false, subjectToTitleIICit := false
          registrationDeadline := none, shareholderChangeNoticeDays := 45
          minResidencyFiscalYears := 1 })
      (evalPoemCore inp)
  else
    evalPoemCore inp

/-- `Art. 9(3)-(4)` FX conversion mode. -/
inductive FxRateBasis where
  | foreignBooksAverageRate    -- Art. 9(3)(a)
  | transactionDateBnrRate     -- Art. 9(3)(b) & (4)
deriving DecidableEq, Repr

/-- `Art. 9(1)-(4)` exact foreign-currency conversion to RON (`amount * rate`). -/
def evalFxToRon (basis : FxRateBasis) (foreignAmount : Rat) (bnrRate : Option Rat) : Verdict Rat :=
  let _ := basis
  Core.Verdict.bind (needInput "bnr_rate" bnrRate) fun r =>
    if r ≤ 0 then .blocked (.conflict 900 400) else .value (foreignAmount * r)

/-- `Art. 10(1)-(2)` in-kind income valuation (`quantity * marketPrice`). -/
def evalInKind (quantity : Option Rat) (marketPrice : Option Rat) : Verdict Rat :=
  match quantity, marketPrice with
  | some q, some p =>
      if q < 0 || p < 0 then .blocked (.conflict 1000 200) else .value (q * p)
  | _, _ =>
      let missing : List FactKey :=
        (if quantity.isNone then [.inputFact "quantity" []] else []) ++
        (if marketPrice.isNone then [.inputFact "market_price_lei" []] else [])
      .blocked (.missing missing)

/-- `Art. 12` non-resident Romanian-source income catalogue (`lit. a)-s-comma)` plus `notListed`). -/
inductive Art12Income where
  | permanentEstablishmentAttributable                                          -- lit. a)
  | dependentActivityInRo                                   -- lit. b)
  | dividendFromResident                                    -- lit. c)
  | interest (fromResident permanentEstablishmentExpense : Bool)                -- lit. d), e)
  | royalty (fromResident permanentEstablishmentExpense : Bool)                 -- lit. f), g)
  | roImmovableOrNaturalResources                           -- lit. h), i)
  | sharesInResident                                        -- lit. h), i)
  | securitiesOfResidentsByIndividual                       -- lit. i)
  | pensionArt99                                            -- lit. j)
  | servicesInRo (isIntlTransportOrAncillary : Bool)        -- lit. k)
  | managementOrConsulting (fromResident permanentEstablishmentExpense : Bool)  -- lit. l)
  | boardRemuneration (ofResident : Bool)                   -- lit. m)
  | commission (fromResident permanentEstablishmentExpense : Bool)              -- lit. n), o)
  | sportOrEntertainmentInRo                                -- lit. p)
  | contestPrizeInRo                                        -- lit. q)
  | gamblingInRo                                            -- lit. r)
  | liquidationOfResident                                   -- lit. s)
  | fiducieTransferToNonresident                            -- lit. s-comma)
  | notListed
deriving DecidableEq, Repr

/-- Authoritative `Art. 12` Romanian-source predicate (**D4**):
    - `lit. k)` international transport & ancillary services is expressly carved out (`"exclusiv"` -> `.value false`);
    - `notListed` items remain open-ended (`"in special"` -> `.blocked (.disputed 1201)`). -/
def evalRomanianSource : Art12Income → Verdict Bool
  | .interest r pe | .royalty r pe | .commission r pe | .managementOrConsulting r pe =>
      if r || pe then .value true else .blocked (.disputed 1201)
  | .servicesInRo isIntlTransport => .value (!isIntlTransport)
  | .boardRemuneration ofRes => if ofRes then .value true else .blocked (.disputed 1201)
  | .notListed => .blocked (.disputed 1201)
  | _ => .value true

/-!
## 3. Title II Scope, NGO Cap, Fiscal Year, Fiscal Result, R&D, IFRS & Dividends
    (`Arts. 13, 15, 16, 17, 18, 19, 20, 20^1, 21, 22^1, 23, 24`)
-/

/-- `Art. 13(1)-(2)` entity kinds. -/
inductive CitEntity where
  | romanianLegalPerson                                    -- 13(1)(a)
  | foreignWithRomanianPermanentEstablishment                                  -- (b)
  | foreignResidentByPoem                                  -- (c)
  | foreignWithArt12hIncome                                -- (d)
  | europeanEntityRomanianSeat                             -- (e)
  | thirdStateHybridPermanentEstablishment                                     -- (f)
  | reverseHybridArt40s7                                   -- (g)
  | stateTreasury                                          -- 13(2)(a)
  | publicInstitution (economicActivity : Bool)            -- (b)
  | romanianAcademyOrFoundation (economicActivity : Bool)  -- (c)
  | nationalBank                                           -- (d)
  | guaranteeOrCompensationFund                            -- (e)-(g^1)
  | microEnterpriseTitleIII                                -- (h)
  | foundationFromLegacy                                   -- (i)
  | transparentEntityNotReverseHybrid                      -- (j)
  | homeownersAssociation (commonPropertyIncome : Bool)    -- (k)
  | localCultUnit (allIncomeUsedForCultPurposes : Option Bool) -- (l)
deriving DecidableEq, Repr

/-- `Art. 13(1)-(2)` Title II CIT taxpayer scope. -/
def evalCitTaxpayer : CitEntity → Verdict Bool
  | .romanianLegalPerson | .foreignWithRomanianPermanentEstablishment | .foreignResidentByPoem
  | .foreignWithArt12hIncome | .europeanEntityRomanianSeat | .thirdStateHybridPermanentEstablishment
  | .reverseHybridArt40s7 => .value true
  | .stateTreasury | .nationalBank | .guaranteeOrCompensationFund | .microEnterpriseTitleIII
  | .foundationFromLegacy | .transparentEntityNotReverseHybrid => .value false
  | .publicInstitution econ | .romanianAcademyOrFoundation econ => .value econ
  | .homeownersAssociation common => .value common
  | .localCultUnit used => Core.Verdict.bind (needInput "a_local_cult_unit_all_income_used_for_cult_purposes" used) fun u => .value (!u)

/-- `Art. 15(3)` & `Art. 18` NGO / trade-union / employers' organization input (in lei as exact `Rat`),
    splitting ordinary taxable other income (`Art. 17`) from `Art. 18` special-activity revenue (**B3**, **U21**). -/
structure NonprofitFacts where
  listedExemptIncome : Rat                   -- Art. 15(2) lit. a)-p)
  otherIncome : Rat                          -- total other economic revenues
  leiPerEur : Option Rat                     -- BNR EUR/RON rate
  taxableSpecialActivityRevenue : Rat        -- Art. 18 portion of taxable other income (bar/nightclub/casino)
  ordinaryTaxableProfit : Option Rat         -- profit attributable to ordinary taxable other income (Art. 17)
  specialActivityTaxableProfit : Option Rat  -- profit attributable to Art. 18 special-activity revenue
deriving DecidableEq, Repr

/-- `Art. 15(3)` & `Art. 18` NGO result (in lei as exact `Rat`). -/
structure NonprofitResult where
  eur15kCap : Rat
  tenPctExemptCap : Rat
  effectiveCap : Rat
  exemptOtherIncome : Rat
  taxableOtherIncome : Rat
  taxableOrdinaryIncome : Rat
  taxableSpecialActivityIncome : Rat
  citOrdinary : Rat
  citSpecial : Rat
  citDue : Rat
deriving DecidableEq, Repr

/-- Authoritative `Art. 15(3)` & `Art. 17`–`18` NGO cap and tax evaluator (**D5**, **B3**, **U21**):
    - Cap = `min(15,000 * leiPerEur, 10% * listedExemptIncome)`;
    - Splits taxable other income into ordinary (`Art. 17`: `16% * pos(ordinaryProfit)`) and
      special-activity (`Art. 18`: `max(16% * pos(specialProfit), 5% * specialRev)`);
    - When either taxable pool is zero, returns `0` immediately on `none` and rejects an inconsistent
      strictly positive attributable profit with `.conflict 1500 300` (**U21**). -/
def evalNonprofitArt15 (inp : NonprofitFacts) : Verdict NonprofitResult :=
  Core.Verdict.bind (needInput "inp_lei_per_eur" inp.leiPerEur) fun rate =>
    if rate ≤ 0 || inp.listedExemptIncome < 0 || inp.otherIncome < 0 ||
        inp.taxableSpecialActivityRevenue < 0 then
      .blocked (.conflict 1500 300)
    else
      let eurCap : Rat := 15000 * rate
      let tenCap : Rat := inp.listedExemptIncome / 10
      let cap : Rat := RatUtil.minRat eurCap tenCap
      let exOther : Rat := RatUtil.minRat inp.otherIncome cap
      let txOther : Rat := inp.otherIncome - exOther
      if txOther < inp.taxableSpecialActivityRevenue then
        .blocked (.conflict 1500 300)
      else
        let txOrd : Rat := txOther - inp.taxableSpecialActivityRevenue
        let txSpec : Rat := inp.taxableSpecialActivityRevenue
        let ordCitV : Verdict Rat :=
          if txOrd == 0 then
            match inp.ordinaryTaxableProfit with
            | some p => if 0 < p then .blocked (.conflict 1500 300) else .value 0
            | none => .value 0
          else
            Core.Verdict.bind (needInput "inp_ordinary_taxable_profit_lei" inp.ordinaryTaxableProfit) fun p =>
              .value (citRate16 * RatUtil.clampNonneg p)
        Core.Verdict.bind ordCitV fun citOrd =>
          let specCitV : Verdict Rat :=
            if txSpec == 0 then
              match inp.specialActivityTaxableProfit with
              | some p => if 0 < p then .blocked (.conflict 1500 300) else .value 0
              | none => .value 0
            else
              Core.Verdict.bind (needInput "inp_special_activity_taxable_profit_lei" inp.specialActivityTaxableProfit) fun p =>
                .value (RatUtil.maxRat (citRate16 * RatUtil.clampNonneg p) (specialRate5 * txSpec))
          Core.Verdict.bind specCitV fun citSpec =>
            .value
              { eur15kCap := eurCap
                tenPctExemptCap := tenCap
                effectiveCap := cap
                exemptOtherIncome := exOther
                taxableOtherIncome := txOther
                taxableOrdinaryIncome := txOrd
                taxableSpecialActivityIncome := txSpec
                citOrdinary := citOrd
                citSpecial := citSpec
                citDue := citOrd + citSpec }

/-- `Art. 16(4)(b)` liquidation taxable-period end: earlier of liquidation close and FS filing. -/
def evalLiquidationTaxPeriodEnd (closed filed : Core.Date) : Core.Date :=
  if closed.serial ≤ filed.serial then closed else filed

/-- `Art. 16(5)`, `CPF Art. 75`, `CPC Art. 181(1) pct. 2 & (2)`, and `Codul muncii Art. 139(1)`:
    15 clear days (`startOrReg.serial + 16`) rolled forward to the next working day on weekends or
    Romanian public holidays (`roHolidaysFullSpan`). Aligned with `Art16.evalArt16ModifiedFiscalYearOption`. -/
def evalModifiedFiscalYearOptionDeadline (startOrReg : Core.Date) : Verdict Day :=
  if !(CDate.valid) startOrReg then .blocked (.conflict 1600 500)
  else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (startOrReg.serial + 16) RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan

/-- `Art. 16(5^1)(a)` reversion to calendar year: annual return due `25 March` of the following year. -/
def revertToCalendarReturnDue (lastModEndYear : Nat) : Core.Date := ⟨(lastModEndYear + 1 : Nat), 3, 25⟩

/-- `Art. 16(5^1)` second sentence `lit. a)`, `CPF Art. 75`, `CPC Art. 181(2)`, and `Codul muncii Art. 139(1)`:
    25th of the 3rd month from `wouldHaveClosed`, rolled forward to the next working day when landing
    on a weekend or Romanian public holiday (`roHolidaysFullSpan`). Aligned with `Art16.evalArt16ModifiedFiscalYearChange`. -/
def evalRevertToCalendarNoticeDue (wouldHaveClosed : Core.Date) : Verdict Day :=
  if !(CDate.valid) wouldHaveClosed then .blocked (.conflict 1600 501)
  else
    let raw := (CDate.dayOfMonthAfter wouldHaveClosed.year wouldHaveClosed.month 3 25).serial
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict raw RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan

/-- `Art. 16(5^2)` modified-FY taxpayer entering micro: return due `25 March` of next year. -/
def preMicroReturnDueDate (calYear : Nat) : Core.Date := ⟨(calYear + 1 : Nat), 3, 25⟩

/-- `Art. 16(7)` modified fiscal-year 5-year prescription window (**D6**, **U8**):
    validates `fyLastDay`, starts on the 1st of the month FOLLOWING the month in which 6 months
    from FY close complete (`month + 7, day 1`), and runs for 5 years `[start, start + 5 years)`. -/
def evalModifiedFiscalYearPrescriptionWindow (fiscalYearLastDay : Core.Date) : Verdict (Core.Date × Core.Date) :=
  if !(CDate.valid) fiscalYearLastDay then .blocked (.conflict 1600 700)
  else
    let start := CDate.dayOfMonthAfter fiscalYearLastDay.year fiscalYearLastDay.month 7 1
    match CDate.addYearsExactOpt start 5 with
    | some stop => .value (start, stop)
    | none => .blocked (.disputed 160701)

/-- `Art. 19(1)` fiscal result parts (exact `Rat`). -/
structure Art19FiscalResultParts where
  revenues : Rat
  expenses : Rat
  nonTaxableIncome : Rat
  fiscalDeductions : Rat
  nonDeductibleExpenses : Rat
  similarToIncome : Rat
  similarToExpenses : Rat
  lossesRecovered : Rat
deriving DecidableEq, Repr

/-- `Art. 19(1)` exact fiscal result formula. -/
def evalArt19FiscalResult (p : Art19FiscalResultParts) : Rat :=
  p.revenues - p.expenses - p.nonTaxableIncome - p.fiscalDeductions + p.nonDeductibleExpenses +
    p.similarToIncome - p.similarToExpenses - p.lossesRecovered

/-- `Art. 19(3)` accounting-error correction target fiscal year. -/
def evalAccountingErrorCorrectionYear (throughRetainedEarnings : Bool) (errorYear correctionYear : Nat) : Nat :=
  if throughRetainedEarnings then errorYear else correctionYear

/-- `Art. 19(8)` IFRS FVOCI equity sale reserve recycling (zero if `Art. 23 lit. i)` exempt). -/
def evalIfrsFvociReserveRecycled (art23iExempt : Bool) (reserveNet : Rat) : Rat :=
  if art23iExempt then 0 else reserveNet

/-- `Art. 20(3)` R&D categories. -/
inductive RdProjectCategory where
  | fundamental
  | applied
  | experimentalDevelopment
deriving DecidableEq, Repr

/-- `Art. 20^1(1)` individual taxpayer R&D incentive election (mutually exclusive for one taxpayer, **V11**). -/
inductive RdChoice where
  | extraDeduction50PctArt20
  | taxCredit10PctArt20s1
  | bothArt20AndArt20s1
deriving DecidableEq, Repr

/-- `Art. 20^1(4)(a)` vs `(4)(b)` ordered reductions before applying the 10% R&D credit (**D7**). -/
inductive RdCreditTarget where
  | annualCit (annualCit foreignCredit art22Exempt law566Exempt sponsorship otherSpecial : Rat)
  | annualImca (annualImca foreignCredit sponsorship groupRd16Pct : Rat)
deriving DecidableEq, Repr

/-- One R&D project (`Art. 20(2)-(6)` & `Art. 20^1`, **D7**, **U2**). -/
structure RdProjectFacts where
  category : RdProjectCategory
  inRomaniaEuOrEea : Option Bool          -- Art. 20(2)
  stateAidCompliant : Option Bool         -- D7: mandatory Art. 20(2) state-aid compliance
  forExploitableResults : Option Bool     -- U2: Art. 20(2) exploitable research results purpose
  relevantToActivity : Option Bool        -- U2: Art. 20(3) relevant to taxpayer's activity
  objectivesAchieved : Bool               -- Art. 20(6): failure does NOT claw back
  eligibleExpenses : Rat
deriving DecidableEq, Repr

/-- Subtract a list of non-negative reductions in statutory order, never below zero. -/
def subtractInOrder (start : Rat) (xs : List Rat) : Rat :=
  xs.foldl (fun acc x => RatUtil.clampNonneg (acc - RatUtil.clampNonneg x)) (RatUtil.clampNonneg start)

/-- Available annual tax after ordered prior reductions (`Art. 20^1(4)(a)` or `(b)`). -/
def taxAvailableForRdCredit : RdCreditTarget → Rat
  | .annualCit cit fc a22 l566 sp oth => subtractInOrder cit [fc, a22, l566, sp, oth]
  | .annualImca imca fc sp grpRd => subtractInOrder imca [fc, sp, grpRd]

/-- Output of `Art. 20` / `Art. 20^1` R&D incentive evaluator. -/
structure RdResult where
  extraDeduction : Rat
  acceleratedDepreciationAllowed : Bool -- Art. 20(1)(b) & Art. 20^1(8)
  grossCredit : Rat
  creditUsed : Rat
  creditExcessRefundable : Rat          -- non-taxable per Art. 23 lit. r)
  carryforwardYears : Nat               -- 4 consecutive FYs (Art. 20^1(5)-(7))
  canOffsetPillar2OrWithholding : Bool          -- false per Art. 20^1(5)
deriving DecidableEq, Repr

/-- Per-project eligibility check (`Art. 20(2)-(4),(6)`): returns `(qualifies, eligibleBase)`,
    short-circuiting on any known `some false` and ignoring `objectivesAchieved` (**U2**). -/
def evalRdProjectEligibleBase (p : RdProjectFacts) : Verdict (Bool × Rat) :=
  if p.category == .fundamental then .value (false, 0)
  else
    match p.inRomaniaEuOrEea, p.stateAidCompliant, p.forExploitableResults, p.relevantToActivity with
    | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false =>
        .value (false, 0)
    | some true, some true, some true, some true =>
        .value (true, RatUtil.clampNonneg p.eligibleExpenses)
    | _, _, _, _ =>
        let missing : List FactKey :=
          (if p.inRomaniaEuOrEea.isNone then [.inputFact "p_in_romania_eu_or_eea" []] else []) ++
          (if p.stateAidCompliant.isNone then [.inputFact "p_state_aid_compliant" []] else []) ++
          (if p.forExploitableResults.isNone then [.inputFact "p_for_exploitable_results" []] else []) ++
          (if p.relevantToActivity.isNone then [.inputFact "p_relevant_to_activity" []] else [])
        .blocked (.missing missing)

/-- Aggregate project-level eligible bases across an annual portfolio (`Art. 20(4)`). -/
def aggregateRdProjects : List RdProjectFacts → Verdict (Bool × Rat)
  | [] => .value (false, 0)
  | p :: ps =>
      Core.Verdict.bind (evalRdProjectEligibleBase p) fun (q1, e1) =>
      Core.Verdict.bind (aggregateRdProjects ps) fun (q2, e2) =>
        .value (q1 || q2, e1 + e2)

/-- Authoritative annual `Art. 20` / `Art. 20^1` R&D portfolio & fiscal-group evaluator (**D7**, **U2**, **V11**):
    - Rejects a single taxpayer attempting to combine `Art. 20` and `Art. 20^1` on its own projects (`Art. 20^1(1)`);
    - Separates the responsible taxpayer's own election (`ownChoice` on `ownProjects`, `Art. 42^5(1)`) from
      `otherMemberCredits` communicated by OTHER fiscal-group members that elected `Art. 20^1` (`Art. 20^1(4)(b),(10)`),
      so mixed fiscal-group elections compute own 50% extra deduction AND settle member credits once against group tax;
    - Gates `Art. 20^1` 10% tax credit (own or other-member) strictly to `2026 ≤ fiscalYearStartYear` per `OUG 8/2026 Art. 10(2)`. -/
def evalRdAnnualPortfolio (fiscalYearStartYear : Nat) (ownChoice : RdChoice)
    (ownProjects : List RdProjectFacts) (otherMemberCredits : List Rat)
    (target : RdCreditTarget) : Verdict RdResult :=
  if ownChoice == .bothArt20AndArt20s1 then
    .blocked (.conflict 2001 100)
  else if (ownChoice == .taxCredit10PctArt20s1 || !otherMemberCredits.isEmpty) && fiscalYearStartYear < 2026 then -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 2, Art. 10(2) (Art. 20^1)
    .blocked (.outOfScope 2001)
  else if otherMemberCredits.any (fun c => decide (c < 0)) then
    .blocked (.conflict 2001 1000)
  else
    Core.Verdict.bind (aggregateRdProjects ownProjects) fun (anyQual, totalElig) =>
      let memberSum : Rat := otherMemberCredits.foldl (· + ·) 0
      let avail : Rat := taxAvailableForRdCredit target
      match ownChoice with
      | .extraDeduction50PctArt20 =>
          let used : Rat := RatUtil.minRat memberSum avail
          .value
            { extraDeduction := totalElig / 2
              acceleratedDepreciationAllowed := anyQual
              grossCredit := memberSum
              creditUsed := used
              creditExcessRefundable := memberSum - used
              carryforwardYears := if 0 < memberSum then 4 else 0
              canOffsetPillar2OrWithholding := false }
      | .taxCredit10PctArt20s1 =>
          let cred : Rat := totalElig / 10 + memberSum
          let used : Rat := RatUtil.minRat cred avail
          .value
            { extraDeduction := 0
              acceleratedDepreciationAllowed := anyQual
              grossCredit := cred
              creditUsed := used
              creditExcessRefundable := cred - used
              carryforwardYears := if anyQual || 0 < cred then 4 else 0
              canOffsetPillar2OrWithholding := false }
      | .bothArt20AndArt20s1 => .blocked (.conflict 2001 100)

/-- Convenience single-project `Art. 20` / `Art. 20^1` wrapper enforcing `fiscalYearStartYear` (**D7**, **U2**). -/
def evalRdProject (fiscalYearStartYear : Nat) (choice : RdChoice) (p : RdProjectFacts)
    (target : RdCreditTarget) : Verdict RdResult :=
  evalRdAnnualPortfolio fiscalYearStartYear choice [p] [] target

/-- `Art. 20^1(5)-(7)` 4-year special limitation window `[nextFyFirstDay, +4 years)` (**U8**). -/
def evalRdCreditPrescriptionWindow (nextFiscalYearFirstDay : Core.Date) : Verdict (Core.Date × Core.Date) :=
  if !(CDate.valid) nextFiscalYearFirstDay then .blocked (.conflict 2001 700)
  else
    match CDate.addYearsExactOpt nextFiscalYearFirstDay 4 with
    | some stop => .value (nextFiscalYearFirstDay, stop)
    | none => .blocked (.disputed 200107)

/-- `Art. 21` IFRS retained-earnings items (`lit. a)-c)`). -/
inductive IfrsItem where
  | inflationFixedAssetsKept
  | inflationFixedAssetsNotKeptPrevDeduction
  | inflationFixedAssetsNotKeptLaterDeduction
  | inflationOtherAssets
  | inflationLiabilities
  | reversalOfDeductedExpense
  | incomeNature (exemptArt23Or24 : Bool)
  | expenseNature (deductibleArt25Or26 : Option Bool)
  | reversalOfNonDeductedExpense
  | reversalOfNonTaxableIncome
  | reversalOfTaxableIncome
  | reversalOfNonDeductibleProvision
  | provisionSetUp
deriving DecidableEq, Repr

/-- `Art. 21` IFRS fiscal treatment. -/
inductive Art21IfrsTreatment where
  | reserveTaxedOnUseArt26_5
  | taxedConcomitantWithDeduction
  | similarToIncome
  | similarToExpenses
  | taxNeutral
deriving DecidableEq, Repr

/-- `Art. 21` IFRS retained-earnings classification. -/
def evalArt21Ifrs : IfrsItem → Verdict Art21IfrsTreatment
  | .inflationFixedAssetsKept | .inflationFixedAssetsNotKeptPrevDeduction => .value .reserveTaxedOnUseArt26_5
  | .inflationFixedAssetsNotKeptLaterDeduction => .value .taxedConcomitantWithDeduction
  | .inflationOtherAssets | .inflationLiabilities => .value .taxNeutral
  | .reversalOfDeductedExpense => .value .similarToIncome
  | .incomeNature ex => .value (if ex then .taxNeutral else .similarToIncome)
  | .expenseNature ded => Core.Verdict.bind (needInput "a_expense_nature_deductible_art25_or26" ded) fun d => .value (if d then .similarToExpenses else .taxNeutral)
  | .reversalOfNonDeductedExpense | .reversalOfNonTaxableIncome => .value .taxNeutral
  | .reversalOfTaxableIncome => .value .similarToExpenses
  | .reversalOfNonDeductibleProvision | .provisionSetUp => .value .taxNeutral

/-- `Art. 22^1` 10-year CIT exemption for exclusive innovation/R&D taxpayers (**U3**, **U8**):
    validates all dates and checks BOTH ends of `[activityStart, activityStart + 10 years)`. -/
def evalArt22s1Innovation (activityStart fiscalYearFirst fiscalYearLast : Core.Date) (exclusive stateAidOk : Option Bool) :
    Verdict Bool :=
  if !(CDate.valid) activityStart || !(CDate.valid) fiscalYearFirst || !(CDate.valid) fiscalYearLast || fiscalYearLast.serial < fiscalYearFirst.serial then
    .blocked (.conflict 2201 0)
  else
    match exclusive, stateAidOk with
    | some false, _ | _, some false => .value false
    | none, _ | _, none =>
        let missing : List FactKey :=
          (if exclusive.isNone then [.inputFact "exclusive" []] else []) ++
          (if stateAidOk.isNone then [.inputFact "state_aid_ok" []] else [])
        .blocked (.missing missing)
    | some true, some true =>
        if fiscalYearLast.serial < activityStart.serial then .value false
        else if fiscalYearFirst.serial < activityStart.serial then .blocked (.disputed 2201)
        else
          let tenth := CDate.addYearsBounds activityStart 10
          if fiscalYearLast.serial < tenth.1.serial then .value true
          else if tenth.2.serial ≤ fiscalYearFirst.serial then .value false
          else .blocked (.disputed 2201)

/-- Participation holding (`pct` in percent, e.g. `10` = 10%, held uninterrupted since `acquired`). -/
structure ParticipationHolding where
  pct : Rat
  acquired : Core.Date
deriving DecidableEq, Repr

/-- `Art. 23` / `24` / `43` `≥ 10%` for `≥ 1` uninterrupted year test at `ref` (validates dates first, **U8**). -/
def evalHoldingTest (h : ParticipationHolding) (ref : Core.Date) : Verdict Bool :=
  if !(CDate.valid) h.acquired || !(CDate.valid) ref then .blocked (.conflict 2300 0)
  else if h.pct < 10 then .value false
  else heldOneYear h.acquired ref

/-- `Art. 23 lit. i)` operation kind (distinguishing valuation/revaluation from sale/assignment, **U9**). -/
inductive Art23iEventKind where
  | valuationOrRevaluation
  | saleOrAssignment
deriving DecidableEq, Repr

/-- `Art. 23 lit. i)` issuer residence classification (**U9**). -/
inductive Art23iIssuer where
  | romanianLegalPerson
  | foreignWithTreaty
  | foreignWithoutTreaty
deriving DecidableEq, Repr

/-- `Art. 23` non-taxable income items (`lit. a)-s)`), preserving `lit. c)` disposal, `lit. f)` realization,
    and `lit. i)` Romanian-issuer disposal scoping (**D8**, **U9**). -/
inductive Art23IncomeCategory where
  | dividendFromRomanian                                            -- lit. a)
  | dividendFromThirdState (payerPaysCit hasTreaty : Bool) (h : ParticipationHolding) (registered : Core.Date) -- lit. b)
  | bonusShares (isDisposed : Bool) (art23ijMet : Bool)             -- lit. c) (D8!)
  | reversalOfNonDeducted                                           -- lit. d)
  | deferredTaxIncomeIfrs                                           -- lit. e)
  | fairValueInvestmentPropertyOrBio (realizedDepOrDisposal : Bool) -- lit. f) (D8!)
  | revaluationOffsettingDecrease                                   -- lit. g)
  | treatyExemptIncome                                              -- lit. h)
  | shareParticipationArt23i (eventKind : Art23iEventKind) (issuer : Art23iIssuer)
      (h : ParticipationHolding) (eventDate : Core.Date) (sellerNonTreatyForeign : Bool) -- lit. i) (U9!)
  | liquidationProceeds (issuerRoOrTreaty : Bool) (h : ParticipationHolding) (liquidationStart : Core.Date) -- lit. j)
  | wasteManagementFunding                                          -- lit. k)
  | restitutionTitles                                               -- lit. l)
  | echrCompensation                                                -- lit. m)
  | foreignPermanentEstablishmentIncome (treatyExemptionMethod : Bool)                  -- lit. n)
  | capitalReductionReturn                                          -- lit. o)
  | developmentBankReversal                                         -- lit. p)
  | rdCreditDifferenceArt20s1                                       -- lit. r)
  | fiscalComplianceBonus                                    -- lit. s)
deriving DecidableEq, Repr

/-- Authoritative `Art. 23` non-taxable income test (**D8**, **U9**):
    - `lit. i)` sentence 2 excludes ONLY `saleOrAssignment` of a `romanianLegalPerson` participation
      by a `sellerNonDttForeign` (NOT foreign DTT-state issuers and NOT valuation/revaluation!). -/
def evalArt23NonTaxable : Art23IncomeCategory → Verdict Bool
  | .dividendFromThirdState paysCit hasDtt h reg =>
      if !(CDate.valid) h.acquired || !(CDate.valid) reg then .blocked (.conflict 2300 0)
      else if !paysCit || !hasDtt then .value false
      else evalHoldingTest h reg
  | .bonusShares isDisposed ijMet => .value (!isDisposed || ijMet)
  | .fairValueInvestmentPropertyOrBio realized => .value (!realized)
  | .shareParticipationArt23i evKind issuer h ev sellerNonDtt =>
      if !(CDate.valid) h.acquired || !(CDate.valid) ev then .blocked (.conflict 2300 0)
      else match issuer with
        | .foreignWithoutTreaty => .value false
        | .romanianLegalPerson =>
            if evKind == .saleOrAssignment && sellerNonDtt then .value false
            else evalHoldingTest h ev
        | .foreignWithTreaty => evalHoldingTest h ev
  | .liquidationProceeds issuerOk h start =>
      if !(CDate.valid) h.acquired || !(CDate.valid) start then .blocked (.conflict 2300 0)
      else if !issuerOk then .value false
      else evalHoldingTest h start
  | .foreignPermanentEstablishmentIncome exMethod => .value exMethod
  | _ => .value true

/-- `Art. 24` EU Parent-Subsidiary Directive input (**U10**, **W02**, **X01**):
    carries explicit fiscal-period boundaries `[originalTaxedFiscalYearFirst, originalTaxedFiscalYearLast]` and optional
    `oneYearCompletionFiscalYear : Option (Core.Date × Core.Date)` so calendar, modified, and multi-year collapsed
    liquidation periods (`Art. 16(6)`) validate the exact `Art. 24(2)` 1-year anniversary against full
    fiscal-period dates (preserving leap-day `.disputed 2301` uncertainty when bounds straddle a boundary). -/
structure ParentSubsidiaryFacts where
  recipientQualifies : Option Bool
  subsidiaryQualifies : Option Bool
  holding : ParticipationHolding
  registered : Core.Date
  originalTaxedFiscalYearFirst : Core.Date             -- Art. 24(2) + Art. 16(6): first day of FY in which dividend is recognized
  originalTaxedFiscalYearLast : Core.Date              -- Art. 24(2) + Art. 16(6): last day of FY (supports multi-year liquidation)
  oneYearCompletionFiscalYear : Option (Core.Date × Core.Date) -- Art. 24(2): explicit (first, last) of FY in which 1-year holding completes
  liquidationDistribution : Option Bool    -- Art. 24(3)
  deductibleAtSubsidiary : Option Bool     -- Art. 24(4)
  nonGenuineArrangementFlag : Bool         -- Art. 24(6) GAAR
  txnId : Nat
deriving DecidableEq, Repr

/-- `Art. 24` EU Parent-Subsidiary dividend relief outcome (**U10**):
    - `noArt24Relief true` signals an EU liquidation excluded from `Art. 24(1)` by `Art. 24(3)`,
      which must be routed separately to `Art. 23 lit. j)` rather than declared taxable! -/
inductive ParentSubStatus where
  | exemptImmediate
  | taxedThenRetroExempt (originalTaxedFiscalYear completionFiscalYear : Nat) -- Art. 24(2)
  | noArt24Relief (routeToArt23jLiquidation : Bool)
deriving DecidableEq, Repr

/-- Authoritative `Art. 24(1)-(6)` EU Parent-Subsidiary evaluator (**U8**, **U10**, **V07**, **W02**):
    - Validates calendar dates and fiscal-period boundaries `[originalTaxedFiscalYearFirst, originalTaxedFiscalYearLast]`
      first (supporting normal, modified, and `Art. 16(6)` multi-year collapsed liquidation periods while
      rejecting acquisition after dividend registration and impossible fiscal periods);
    - Short-circuits on ANY known disqualifier (including known `< 10%` holding even if liquidation
      status is missing!) before blocking on missing facts;
    - Distinguishes `Art. 24(3)` liquidation non-applicability (`noArt24Relief true`, routed to
      `Art. 23(j)`) from non-qualifying dividends (`noArt24Relief false`). -/
def evalArt24ParentSub (inp : ParentSubsidiaryFacts) : Verdict ParentSubStatus :=
  if !(CDate.valid) inp.holding.acquired || !(CDate.valid) inp.registered ||
      !(CDate.valid) inp.originalTaxedFiscalYearFirst || !(CDate.valid) inp.originalTaxedFiscalYearLast ||
      inp.originalTaxedFiscalYearLast.serial < inp.originalTaxedFiscalYearFirst.serial ||
      inp.registered.serial < inp.holding.acquired.serial ||
      inp.registered.serial < inp.originalTaxedFiscalYearFirst.serial ||
      inp.originalTaxedFiscalYearLast.serial < inp.registered.serial then
    .blocked (.conflict 2400 100)
  else if inp.liquidationDistribution == some true then .value (.noArt24Relief true)
  else if inp.deductibleAtSubsidiary == some true then .value (.noArt24Relief false)
  else if inp.recipientQualifies == some false || inp.subsidiaryQualifies == some false then
    .value (.noArt24Relief false)
  else if inp.holding.pct < 10 then .value (.noArt24Relief false)
  else
    match inp.liquidationDistribution, inp.deductibleAtSubsidiary,
          inp.recipientQualifies, inp.subsidiaryQualifies with
    | some false, some false, some true, some true =>
        Core.Verdict.bind (heldOneYear inp.holding.acquired inp.registered) fun held =>
          let origStart := inp.originalTaxedFiscalYearFirst.year.toNat
          let baseV : Verdict ParentSubStatus :=
            if held then .value .exemptImmediate
            else match inp.oneYearCompletionFiscalYear with
              | none => .value (.noArt24Relief false)
              | some (compFirst, compLast) =>
                  let validCompDates : Bool :=
                    CDate.valid compFirst && CDate.valid compLast && decide (compFirst.serial ≤ compLast.serial)
                  let consistentWithOrig : Bool :=
                    (compFirst == inp.originalTaxedFiscalYearFirst && compLast == inp.originalTaxedFiscalYearLast) ||
                    decide (inp.originalTaxedFiscalYearLast.serial < compFirst.serial)
                  if !validCompDates || !consistentWithOrig then
                    .blocked (.conflict 2400 100)
                  else
                    let (loAnniv, hiAnniv) := CDate.addYearsBounds inp.holding.acquired 1
                    if hiAnniv.serial < compFirst.serial || compLast.serial < loAnniv.serial then
                      .blocked (.conflict 2400 100)
                    else if loAnniv.serial < compFirst.serial || compLast.serial < hiAnniv.serial then
                      .blocked (.disputed 2301)
                    else
                      .value (.taxedThenRetroExempt origStart compFirst.year.toNat)
          Core.Verdict.bind baseV fun base =>
            if inp.nonGenuineArrangementFlag then
              .ask (.artificialTransaction inp.txnId) (.value (.noArt24Relief false)) (.value base)
            else .value base
    | _, _, _, _ =>
        let missing : List FactKey :=
          (if inp.liquidationDistribution.isNone then [.inputFact "inp_liquidation_distribution" []] else []) ++
          (if inp.deductibleAtSubsidiary.isNone then [.inputFact "inp_deductible_at_subsidiary" []] else []) ++
          (if inp.recipientQualifies.isNone then [.inputFact "inp_recipient_qualifies" []] else []) ++
          (if inp.subsidiaryQualifies.isNone then [.inputFact "inp_subsidiary_qualifies" []] else [])
        if missing.isEmpty then .value (.noArt24Relief false)
        else .blocked (.missing missing)

theorem art25_shareholder_exclusion_fresh :
    verifyLaneLCite { art := 2500, para := 400, textSha :=
      0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead } = true := by
  decide

/-- The capacity in which the counterparty benefits from the expense. -/
inductive ShareholderRole where
  | ownerBenefit
  | remuneration
  | ordinarySupplier
  | unknown
deriving DecidableEq, Repr

structure ShareholderFacts where
  role : ShareholderRole
  goodsOrServicesReceived : Option Bool
  atMarketPrice : Option Bool
deriving DecidableEq, Repr

inductive ShareholderStatus where
  | ownerBenefitExcluded
  | marketPriceException
  | payrollRules
  | ordinaryExpenseRules
  | needsEvidence
deriving DecidableEq, Repr

/-- Art. 25(4)(d) and HG 1/2016 Title II point 17(4). The exception removes
    this exclusion only. Article 25(1)-(3) and other exclusions still apply. -/
def evalArt25Shareholder (f : ShareholderFacts) : Verdict ShareholderStatus :=
  match f.role with
  | .unknown => .value .needsEvidence
  | .remuneration => .value .payrollRules
  | .ordinarySupplier => .value .ordinaryExpenseRules
  | .ownerBenefit =>
    match f.goodsOrServicesReceived, f.atMarketPrice with
    | some false, _ | _, some false => .value .ownerBenefitExcluded
    | some true, some true => .value .marketPriceException
    | _, _ =>
      let missing : List FactKey :=
        (if f.goodsOrServicesReceived.isNone then [.inputFact "f_goods_or_services_received" []] else []) ++
        (if f.atMarketPrice.isNone then [.inputFact "f_at_market_price" []] else [])
      .blocked (.missing missing)

theorem art25_market_exception_iff (f : ShareholderFacts) :
    evalArt25Shareholder f = .value .marketPriceException ↔
      f.role = .ownerBenefit ∧ f.goodsOrServicesReceived = some true ∧
      f.atMarketPrice = some true := by
  unfold evalArt25Shareholder
  split <;> simp_all
  split <;> simp_all

/-!
## 4. Leasing, Fiducie, Tax Losses, Associations, Foreign PE Losses & ATAD2 Anti-Hybrid
    (`Arts. 29, 30, 31, 34, 40, 40^6, 40^7, 40^8`)
-/

/-- `Art. 45(5)` earliest possible effective date of `Art. 29(4)-(5)` IFRS leasing rules
    (Law 296/2020 3-day publication rule / consolidation metadata: `2020-12-24`). -/
def art45_5_LeasingEffDate : Core.Date := ⟨2020, 12, 24⟩

/-- `Art. 45(5)` unanimous effective date of `Art. 29(4)-(5)` IFRS leasing rules (`2021-01-01`).
    Contracts concluded during `2020-12-24 .. 2020-12-31` fall inside the open statutory question
    on unpinned `Legea nr. 296/2020 Art. VII` and return `.blocked (.disputed 4505)`. -/
def art45_5_LeasingUnanimousDate : Core.Date := ⟨2021, 1, 1⟩

/-- `Art. 29` lease kind (**U11**): gates `Art. 29(4)-(5)` on contract date (`Art. 45(5)`),
    qualifying `Art. 22(1)` underlying asset (`Art. 29(4)(d)`), and explicit IFRS 16 non-recognition
    election (`Art. 29(5)`). -/
inductive CitLeaseKind where
  | financialNonIfrs (underlyingQualifiesArt22_1 : Bool)
  | operatingNonIfrs
  | ifrsTransferOrPurchaseOption (contractDate : Core.Date) (underlyingQualifiesArt22_1 : Bool)
  | ifrsNonTransfer (contractDate : Core.Date) (amortOverLeaseTerm art28_4_NotC : Bool)
  | ifrsShortTermOrLowValue (contractDate : Core.Date) (electedNonRecognition : Bool)
      (fallbackAmortOverLeaseTerm fallbackArt28_4_NotC : Bool)
deriving DecidableEq, Repr

/-- `Art. 29` depreciation / deduction treatment. -/
inductive LeaseTreatment where
  | lesseeOwnerArt28AndInterest (art22Eligible : Bool)
  | lessorOwnerLesseeDeductsRent
  | ifrsRouOverLeaseTermAndInterest
  | ifrsRouOverUnderlyingArt28AndInterest (art22Eligible : Bool)
  | ifrsShortTermLowValueExpensed
deriving DecidableEq, Repr

/-- `Art. 29(1)-(5)` & `Art. 45(5)` leasing evaluator (**U8**, **U11**).
    Preserves the `Art. 45(5)` open statutory question on `2020-12-24 .. 2020-12-31` across all
    three IFRS branches (`.blocked (.disputed 4505)`). -/
def evalLeasing : CitLeaseKind → Verdict LeaseTreatment
  | .financialNonIfrs q22 => .value (.lesseeOwnerArt28AndInterest q22)
  | .operatingNonIfrs => .value .lessorOwnerLesseeDeductsRent
  | .ifrsTransferOrPurchaseOption dt q22 =>
      if !(CDate.valid) dt then .blocked (.conflict 2900 400)
      else if dt.serial < art45_5_LeasingEffDate.serial then .blocked (.outOfScope 4505)
      else if dt.serial < art45_5_LeasingUnanimousDate.serial then .blocked (.disputed 4505)
      else .value (.ifrsRouOverUnderlyingArt28AndInterest q22)
  | .ifrsNonTransfer dt amort art28_4 =>
      if !(CDate.valid) dt then .blocked (.conflict 2900 400)
      else if dt.serial < art45_5_LeasingEffDate.serial then .blocked (.outOfScope 4505)
      else if dt.serial < art45_5_LeasingUnanimousDate.serial then .blocked (.disputed 4505)
      else if amort || art28_4 then .value .ifrsRouOverLeaseTermAndInterest
      else .value (.ifrsRouOverUnderlyingArt28AndInterest false)
  | .ifrsShortTermOrLowValue dt electedNonRec fbAmort fbArt28_4 =>
      if !(CDate.valid) dt then .blocked (.conflict 2900 500)
      else if dt.serial < art45_5_LeasingEffDate.serial then .blocked (.outOfScope 4505)
      else if dt.serial < art45_5_LeasingUnanimousDate.serial then .blocked (.disputed 4505)
      else if electedNonRec then .value .ifrsShortTermLowValueExpensed
      else if fbAmort || fbArt28_4 then .value .ifrsRouOverLeaseTermAndInterest
      else .value (.ifrsRouOverUnderlyingArt28AndInterest false)

/-- `Art. 30(1)-(2)` fiducie beneficiary & outcome. -/
inductive CitFiducieTreatment where
  | taxNeutralCarryoverBasis
  | transferExpensesNonDeductible
deriving DecidableEq, Repr

def evalFiducie (settlorIsBeneficiary : Bool) : CitFiducieTreatment :=
  if settlorIsBeneficiary then .taxNeutralCarryoverBasis else .transferExpensesNonDeductible

/-- One fiscal year's unrecovered loss vintage. -/
structure LossVintage where
  year : Nat
  amount : Rat
deriving DecidableEq, Repr

/-- Vintages sorted oldest first. -/
def vintagesAscending : List LossVintage → Bool
  | a :: b :: rest => decide (a.year ≤ b.year) && vintagesAscending (b :: rest)
  | _ => true

/-- `Art. 31(1),(7)` domestic loss usability predicate (from `2024`: 5 yrs for `2024+`, 7 yrs for `< 2024`). -/
def art31LossUsable (v : LossVintage) (y : Nat) : Bool :=
  if 2024 ≤ v.year then decide (v.year < y ∧ y ≤ v.year + 5) -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1))
  else decide (2024 ≤ y ∧ v.year < y ∧ y ≤ v.year + 7) -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(7))

/-- Generic FIFO recovery with caller-supplied usability predicate `usable`. -/
def recoverFifoWith (usable : LossVintage → Bool) :
    Rat → List LossVintage → Rat × List LossVintage
  | _, [] => (0, [])
  | room, v :: vs =>
      if usable v then
        let take := RatUtil.minRat room (RatUtil.clampNonneg v.amount)
        let rest := recoverFifoWith usable (room - take) vs
        (take + rest.1, ⟨v.year, v.amount - take⟩ :: rest.2)
      else
        let rest := recoverFifoWith usable room vs
        (rest.1, v :: rest.2)

/-- `Art. 31(1),(6),(7)` recovery period: regular fiscal year vs collapsed post-opening liquidation
    period (`Art. 16(6)` & `Art. 31(6)`: counts as ONE single year starting at `openingFyStartYear + 1`, **U18**). -/
inductive Art31Period where
  | regularYear (fiscalYearStartYear : Nat)
  | liquidationCollapsed (openingFiscalYearStartYear closingYear : Nat)
deriving DecidableEq, Repr

/-- First recovery year whose `Art. 31` wording the corpus holds. An earlier recovery year is answered with
    `beforeCoverage`. The rules compare the year number, so a statement about every later year needs no
    calendar arithmetic. -/
def art31FirstCoveredYear : Nat := 2025

/-- The year whose law answers a period: its own year, or the closure year of a post-opening collapsed
    liquidation period, as `Art20_31.evalArt31FiscalLossRecoveryAndSpecialRegimes` does. For the loss
    horizon that period still counts as one year, the one after the opening year (`Art. 31(6)`). -/
private def Art31Period.coverageYear : Art31Period → Nat
  | .regularYear y => y
  | .liquidationCollapsed _ closeY => closeY

/-- `Art. 31(1),(6),(7),(8)` FIFO loss recovery under combined `70%` taxable-profit cap (**U18**):
    - A period whose `Art31Period.coverageYear` is before `art31FirstCoveredYear` is before coverage,
      whatever the other facts say;
    - Rejects unsorted vintages (`.conflict 3100 100`) and any negative loss amount (`.conflict 3101 3107`);
    - For a post-opening collapsed liquidation period, the entire period from `openingFyStartYear + 1`
      through closure counts as ONE fiscal year. -/
def evalArt31LossRecoveryInPeriod (period : Art31Period) (taxableProfit : Rat)
    (vs : List LossVintage) : Verdict (Rat × List LossVintage) :=
  if period.coverageYear < art31FirstCoveredYear then
    .blocked (.beforeCoverage (ymd art31FirstCoveredYear 1 1))
  else if !vintagesAscending vs then .blocked (.conflict 3100 100)
  else if vs.any (fun v => decide (v.amount < 0)) then .blocked (.conflict 3101 3107)
  else match period with
    | .regularYear y =>
        .value (recoverFifoWith (fun v => art31LossUsable v y) (7 / 10 * RatUtil.clampNonneg taxableProfit) vs)
    | .liquidationCollapsed openY closeY =>
        if closeY ≤ openY || vs.any (fun v => decide (openY < v.year)) then
          .blocked (.conflict 3100 600)
        else
          .value (recoverFifoWith (fun v => art31LossUsable v (openY + 1)) (7 / 10 * RatUtil.clampNonneg taxableProfit) vs)

/-- `Art. 31(1),(7),(8)` FIFO loss recovery for a regular fiscal year `y`. -/
def evalArt31LossRecovery (y : Nat) (taxableProfit : Rat) (vs : List LossVintage) :
    Verdict (Rat × List LossVintage) :=
  evalArt31LossRecoveryInPeriod (.regularYear y) taxableProfit vs

/-- `Art. 31(2)-(3)` proportional loss transfer in merger/division/spin-off. -/
def evalTransferredLossShare (totalLoss transferredAssets totalAssets : Rat) : Verdict Rat :=
  if totalAssets ≤ 0 || transferredAssets < 0 || totalAssets < transferredAssets then
    .blocked (.conflict 3100 200)
  else .value (RatUtil.clampNonneg totalLoss * (transferredAssets / totalAssets))

/-- `Art. 34(1)-(2)` association without legal personality pro-rata allocation (**U12**):
    requires at least 2 domestic members (`"doua sau mai multe persoane juridice romane"`),
    non-negative contractual proportions, and exact sum `= 1`. -/
def evalAssociationAllocation (total : Rat) (shares : List Rat) : Verdict (List Rat) :=
  if shares.isEmpty then .blocked (.missing [.inputFact "shares_pct" []])
  else if shares.length < 2 then .blocked (.conflict 3400 100)
  else if shares.any (fun s => decide (s < 0)) then .blocked (.conflict 3400 100)
  else if shares.foldl (· + ·) 0 != 1 then .blocked (.conflict 3400 100)
  else .value (shares.map (· * total))

/-- `Art. 40` foreign PE state characteristics. -/
structure ForeignPermanentEstablishmentFacts where
  euMember : Bool
  eftaMember : Bool
  hasTreaty : Bool
deriving DecidableEq, Repr

/-- `Art. 40` ring-fencing trigger: outside EU/EFTA OR no DTT with Romania. -/
def isForeignPermanentEstablishmentLossRingFenced (s : ForeignPermanentEstablishmentFacts) : Bool :=
  !(s.euMember || s.eftaMember) || !s.hasTreaty

/-- `Art. 40` strict 5-year carry-forward usability (`origin < y ∧ y ≤ origin + 5`). -/
def art40LossUsable (v : LossVintage) (y : Nat) : Bool :=
  decide (v.year < y ∧ y ≤ v.year + 5)

/-- `Art. 40` foreign PE loss outcome (**B5**):
    - `ringFenced`: in scope of `Art. 40` (outside EU/EFTA or no DTT), offsets ONLY same-PE income;
    - `notRingFencedUseArt31`: EU/EFTA state with DTT is OUTSIDE `Art. 40` ring-fencing; leaves
      the loss vintages completely untouched for routing to `Art. 31`! -/
inductive Art40Status where
  | ringFenced (offsetSamePermanentEstablishment offsetDomesticRo : Rat) (remaining : List LossVintage)
  | notRingFencedUseArt31 (untouchedVintages : List LossVintage)
deriving DecidableEq, Repr

/-- Authoritative `Art. 40` ring-fenced foreign PE loss recovery (**D9**, **B5**):
    - A recovery year before `art31FirstCoveredYear` is before coverage, whatever the other facts say;
    - Rejects unsorted vintages (`.conflict 4000 100`) and any negative loss amount (`.conflict 4000 101`);
    - When `isForeignPermanentEstablishmentLossRingFenced s = false` (EU/EFTA + DTT), leaves losses untouched and returns
      `.notRingFencedUseArt31 vs` instead of exhausting them;
    - When ring-fenced, forbids same-year (`origin = y`) and offsets ONLY same-PE same-source income
      (domestic RO offset is always `0`), up to 70% of it: HG nr. 1/2016, Titlul II pct. 40, recovers the loss
      "conform normelor prevăzute pentru aplicarea art. 31", and `Art. 31(1)` recovers "în limita a 70%". -/
def evalArt40RingFencedRecovery (s : ForeignPermanentEstablishmentFacts) (y : Nat) (sameSourcePermanentEstablishmentIncome : Rat)
    (vs : List LossVintage) : Verdict Art40Status :=
  if y < art31FirstCoveredYear then .blocked (.beforeCoverage (ymd art31FirstCoveredYear 1 1))
  else if !vintagesAscending vs then .blocked (.conflict 4000 100)
  else if vs.any (fun v => decide (v.amount < 0)) then .blocked (.conflict 4000 101)
  else if !isForeignPermanentEstablishmentLossRingFenced s then
    .value (.notRingFencedUseArt31 vs)
  else
    let recov := recoverFifoWith (fun v => art40LossUsable v y) (7 / 10 * RatUtil.clampNonneg sameSourcePermanentEstablishmentIncome) vs
    .value (.ringFenced recov.1 0 recov.2)

/-- Combined `Art. 40` / `Art. 31` foreign PE loss router (**B5**):
    - Ring-fenced PE (outside EU/EFTA or no DTT) -> `Art. 40` (same-PE only, 5 years, 70% cap);
    - EU/EFTA + DTT PE -> `Art. 31` (70% profit cap, preserving remaining 30%). -/
def evalForeignPermanentEstablishmentLoss (s : ForeignPermanentEstablishmentFacts) (y : Nat) (taxableProfit : Rat)
    (vs : List LossVintage) : Verdict (Bool × Rat × List LossVintage) :=
  if isForeignPermanentEstablishmentLossRingFenced s then
    Core.Verdict.bind (evalArt40RingFencedRecovery s y taxableProfit vs) fun out =>
      match out with
      | .ringFenced used _ rem => .value (true, used, rem)
      | .notRingFencedUseArt31 rem => .value (false, 0, rem)
  else
    Core.Verdict.bind (evalArt31LossRecovery y taxableProfit vs) fun (used, rem) =>
      .value (false, used, rem)

/-- `Art. 40^6(1)` ATAD2 double-deduction denial (`pos(dup - dualInclusion)` when other state deducts). -/
def evalArt40s6DoubleDeduction (otherJurisdictionDeducts : Option Bool) (duplicated dualInclusion : Rat) :
    Verdict (Rat × Rat) :=
  Core.Verdict.bind (needInput "other_jurisdiction_deducts" otherJurisdictionDeducts) fun otherDed =>
    if !otherDed then .value (0, RatUtil.clampNonneg duplicated)
    else
      let dup := RatUtil.clampNonneg duplicated
      let allowed := RatUtil.minRat dup (RatUtil.clampNonneg dualInclusion)
      .value (dup - allowed, allowed)

/-- `Art. 40^6(2)-(5)` ATAD2 deduction-without-inclusion & imported mismatch role. -/
inductive HybridDeductionWithoutInclusionRole where
  | payer
  | payee (originDeducted : Option Bool)
deriving DecidableEq, Repr

/-- `Art. 40^6(2)-(5)` DNI / imported-mismatch adjustment (`(disallowed, addedIncome)`, **U8**, **U13**):
    - Validates `paymentDate`;
    - Rejects `.payee _` with `isImportedMismatch = true` via `.conflict 4006 300` because
      `Art. 40^6(3)` denies a payer's financing payment, never a payee's receipt! -/
def evalArt40s6DeductionWithoutInclusion (role : HybridDeductionWithoutInclusionRole) (amount : Rat) (paymentDate : Core.Date)
    (excluded4a bankLossAbsorbing isImportedMismatch otherStateAdjusted : Bool) :
    Verdict (Rat × Rat) :=
  if paymentDate.serial < profitTaxCoveredFrom then .blocked (.beforeCoverage profitTaxCoveredFrom)
  else if !(CDate.valid) paymentDate then .blocked (.conflict 4006 500)
  else
    let amt := RatUtil.clampNonneg amount
    let bankExcluded := bankLossAbsorbing && decide (paymentDate.serial ≤ ymd 2022 12 31)
    if isImportedMismatch then
      match role with
      | .payee _ => .blocked (.conflict 4006 300)
      | .payer => if otherStateAdjusted then .value (0, 0) else .value (amt, 0)
    else if bankExcluded then .value (0, 0)
    else match role with
      | .payer => .value (amt, 0)
      | .payee origOpt =>
          if excluded4a then .value (0, 0)
          else Core.Verdict.bind (needInput "role_payee_origin_deducted" origOpt) fun origDed =>
            if origDed then .value (0, amt) else .value (0, 0)

/-- `Art. 40^6(6)` disregarded PE inclusion (0 if DTT exempts). -/
def evalArt40s6DisregardedPermanentEstablishment (exemptUnderTreaty : Bool) (permanentEstablishmentIncome : Rat) : Rat :=
  if exemptUnderTreaty then 0 else RatUtil.clampNonneg permanentEstablishmentIncome

/-- `Art. 40^6(7)` hybrid-transfer withholding relief proportional cap. -/
def evalArt40s6HybridTransferRelief (relief netTaxable payment : Rat) : Verdict Rat :=
  if payment ≤ 0 then .blocked (.conflict 4006 700)
  else .value (RatUtil.clampNonneg relief * RatUtil.minRat 1 (RatUtil.clampNonneg netTaxable / payment))

/-- `Art. 40^7(2)` cumulative collective-investment vehicle (CIV) exclusion criteria (**U14**):
    ALL THREE must hold (`widelyHeld && diversifiedPortfolio && investorProtectionRegulated`). -/
structure CivException where
  widelyHeld : Option Bool
  diversifiedPortfolio : Option Bool
  investorProtectionRegulated : Option Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 40^7(2)` cumulative CIV exclusion (short-circuits on any `some false`). -/
def evalCivException (c : CivException) : Verdict Bool :=
  match c.widelyHeld, c.diversifiedPortfolio, c.investorProtectionRegulated with
  | some false, _, _ | _, some false, _ | _, _, some false => .value false
  | some true, some true, some true => .value true
  | _, _, _ =>
      let missing : List FactKey :=
        (if c.widelyHeld.isNone then [.inputFact "civ_widely_held" []] else []) ++
        (if c.diversifiedPortfolio.isNone then [.inputFact "civ_diversified_portfolio" []] else []) ++
        (if c.investorProtectionRegulated.isNone then [.inputFact "civ_investor_protection_regulated" []] else [])
      .blocked (.missing missing)

/-- `Art. 40^7(1)-(2)` reverse-hybrid deemed Romanian CIT residency (`≥ 50%` associated, full CIV excluded, **U14**, **V09**):
    short-circuits immediately to `.value (false, 0)` on ANY known defeater (`pct < 50`, negative jurisdictional
    treatment `some false`, or satisfied CIV exclusion) without requiring unrelated unknown facts! -/
def evalArt40s7ReverseHybrid (associatedNonresPct : Option Rat)
    (jurisdictionTreatsAsTaxpayer : Option Bool) (civ : CivException)
    (entityIncome alreadyTaxedElsewhere : Rat) : Verdict (Bool × Rat) :=
  match associatedNonresPct with
  | some pct =>
      if pct < 50 then .value (false, 0)
      else match jurisdictionTreatsAsTaxpayer with
        | some false => .value (false, 0)
        | some true =>
            Core.Verdict.bind (evalCivException civ) fun isCiv =>
              if isCiv then .value (false, 0)
              else .value (true, RatUtil.clampNonneg (RatUtil.clampNonneg entityIncome - RatUtil.clampNonneg alreadyTaxedElsewhere))
        | none =>
            match evalCivException civ with
            | .value true => .value (false, 0)
            | _ => .blocked (.missing [.inputFact "jurisdiction_treats_as_taxpayer" []])
  | none =>
      match jurisdictionTreatsAsTaxpayer with
      | some false => .value (false, 0)
      | _ =>
          match evalCivException civ with
          | .value true => .value (false, 0)
          | _ =>
              let missing : List FactKey :=
                [.inputFact "associated_nonres_pct" []] ++
                (if jurisdictionTreatsAsTaxpayer.isNone then [.inputFact "jurisdiction_treats_as_taxpayer" []] else [])
              .blocked (.missing missing)

/-- Authoritative `Art. 40^8` dual-residence deduction denial (**D10**):
    Both Sentence 1 (other jurisdiction allows non-dual-inclusion offset) and Sentence 2 (EU DTT
    tie-breaker away from Romania) apply ONLY when the taxpayer is dual-resident AND the amount
    is deductible in BOTH jurisdictions (`"platile/cheltuielile/pierderile respective"`). -/
def evalArt40s8DualResidence (dualResidentRoAndOther deductibleInBoth : Bool)
    (otherIsEuMemberState : Bool) (treatyTieBreakAwayFromRo otherOffsetsNonDual : Option Bool)
    (deductionAmount : Rat) : Verdict Rat :=
  if !dualResidentRoAndOther || !deductibleInBoth then .value 0
  else
    let amt := RatUtil.clampNonneg deductionAmount
    if otherIsEuMemberState then
      match treatyTieBreakAwayFromRo, otherOffsetsNonDual with
      | some true, _ | _, some true => .value amt
      | some false, some false => .value 0
      | none, _ | _, none =>
          let missing : List FactKey :=
            (if treatyTieBreakAwayFromRo.isNone then [.inputFact "treaty_tie_break_away_from_ro" []] else []) ++
            (if otherOffsetsNonDual.isNone then [.inputFact "other_offsets_non_dual" []] else [])
          .blocked (.missing missing)
    else
      Core.Verdict.bind (needInput "other_offsets_non_dual" otherOffsetsNonDual) fun off =>
        .value (if off then amt else 0)

/-!
## 5. CIT Payment Regimes, D101 Deadlines, Domestic Dividend WHT, Exemption Losses,
    Transitional Rules & Bank IFRS (`Arts. 41, 42, 43, 44, 45, 46`)
-/

/-- `Art. 41(4)-(5)` payer class. -/
inductive Art41PayerClass where
  | ordinary
  | creditInstitution          -- Art. 41(4)
  | art15Body                  -- Art. 41(5)(a)
  | agricultureMajority        -- Art. 41(5)(b)
  | art13_1_dNonRes             -- Art. 41(5)(c)
deriving DecidableEq, Repr

/-- `Art. 41(6),(7),(11)` prior-year and formation profile (**U4**):
    - Separates `newlyIncorporatedCurrentYear` vs `newlyIncorporatedPriorYear` and `createdByReorganization`
      so banks (`Art. 41(7)`) test current/previous-year formation independently of the ordinary `(6)(a)`
      reorganization carve-out;
    - Requires explicit `priorExemptionEndedThisYear` under `Art. 41(11)` before lifting `(6)(b)`. -/
structure PriorYearFacts where
  newlyIncorporatedCurrentYear : Bool     -- Art. 41(7) credit institutions
  newlyIncorporatedPriorYear : Bool       -- Art. 41(6)(a) & (7)
  createdByReorganization : Bool          -- Art. 41(6)(a) carve-out (ordinary payers only)
  lossOrZeroAnnualCit : Bool              -- Art. 41(6)(b) & (7) & (10)
  noTaxBecauseExemptPriorYear : Bool      -- Art. 41(11) prerequisite 1
  priorExemptionEndedThisYear : Option Bool -- Art. 41(11) prerequisite 2 (U4)
  temporarilyInactive : Bool              -- Art. 41(6)(c)
  microPayer : Bool                       -- Art. 41(6)(d) & (7)
deriving DecidableEq, Repr

/-- `Art. 16(6)` & `Art. 41(16)` liquidation stage (**U18**):
    - `openingYear`: normal CIT declaration/payment system STILL applies during the FY liquidation opened;
    - `postOpeningCollapsedPeriod`: ONLY the period from 1st day of FY following opening through closure
      collapses into ONE single return (`liquidationD212`). -/
inductive LiquidationStage where
  | none
  | openingYear
  | postOpeningCollapsedPeriod
deriving DecidableEq, Repr

/-- `Art. 41(1)-(17)` determined declaration and payment system. -/
inductive Art41PaymentSystem where
  | quarterlyActual
  | annualWithAnticipated
  | annualWithAccountingProfitQ1ToQ3 -- Art. 41(7) banks & (10) year-2 lock-in after loss
  | annualOnlyNoQuarterly            -- Art. 41(5)(a),(b)
  | liquidationD212          -- Art. 41(16) (post-opening collapsed period only)
  | dissolutionNoLiqFinal            -- Art. 41(17)
deriving DecidableEq, Repr

/-- Determine `Art. 41` CIT declaration & payment system (**U4**, **U18**):
    - Enforces `Art. 41(3),(10)` mandatory year-2 lock-in (and Q1-Q3 accounting-profit advances after
      year-1 loss) regardless of `optedAnnual`;
    - Requires explicit `priorExemptionEndedThisYear = some true` for `Art. 41(11)`;
    - Checks banks' current/previous-year incorporation independently of `createdByReorganization`;
    - Selects `liquidationD212` ONLY in `.postOpeningCollapsedPeriod`, NOT in `.openingYear`! -/
def evalCitSystem (cls : Art41PayerClass) (optedAnnual secondMandatoryYear : Bool)
    (liqStage : LiquidationStage) (isDissolutionNoLiq : Bool) (p : PriorYearFacts) :
    Verdict Art41PaymentSystem :=
  if liqStage != .none && isDissolutionNoLiq then .blocked (.conflict 4100 1600)
  else if liqStage == .postOpeningCollapsedPeriod then .value .liquidationD212
  else if isDissolutionNoLiq then .value .dissolutionNoLiqFinal
  else match cls with
    | .creditInstitution =>
        if p.newlyIncorporatedCurrentYear || p.newlyIncorporatedPriorYear ||
            p.lossOrZeroAnnualCit || p.microPayer then
          .value .annualWithAccountingProfitQ1ToQ3
        else .value .annualWithAnticipated
    | .art15Body | .agricultureMajority => .value .annualOnlyNoQuarterly
    | .art13_1_dNonRes => .value .quarterlyActual
    | .ordinary =>
        if p.newlyIncorporatedCurrentYear then
          if secondMandatoryYear then .blocked (.conflict 4100 300)
          else .value .quarterlyActual
        else if secondMandatoryYear then
          if p.lossOrZeroAnnualCit then .value .annualWithAccountingProfitQ1ToQ3
          else .value .annualWithAnticipated
        else if !optedAnnual then .value .quarterlyActual
        else
          let disqualAcd : Bool :=
            (p.newlyIncorporatedPriorYear && !p.createdByReorganization) ||
              p.temporarilyInactive || p.microPayer
          if disqualAcd then .value .quarterlyActual
          else if p.lossOrZeroAnnualCit then
            if !p.noTaxBecauseExemptPriorYear then .value .quarterlyActual
            else Core.Verdict.bind (needInput "p_prior_exemption_ended_this_year" p.priorExemptionEndedThisYear) fun ended =>
              if ended then .value .annualWithAnticipated else .value .quarterlyActual
          else .value .annualWithAnticipated

/-- `Art. 41(3)` system-change notification deadline (`31 Jan` calendar / `+30 days` modified FY). -/
def evalCitSystemChangeNoticeDue (fiscalYearFirst : Core.Date) (modifiedFiscalYear : Bool) : Day :=
  if modifiedFiscalYear then fiscalYearFirst.serial + 30 else ymd fiscalYearFirst.year 1 31

/-- Input for `Art. 41(7),(8),(9),(10),(10^1),(11),(15)(b)` quarterly anticipated payment (**D11**, **B4**). -/
structure PrepaymentFacts where
  fiscalYearStartYear : Nat
  quarter : Nat                            -- 1..4
  system : Art41PaymentSystem
  appliesOug153_2020 : Bool                -- Art. 45(8): 2022..2026 Q1 accounting profit
  usesIfrsArt41_9 : Bool                   -- Art. 41(9): exclude Art. 21 impact
  priorYearAnnualCit : Option Rat          -- Art. 41(8) base
  priorYearArt21IfrsImpact : Rat           -- subtracted if usesIfrsArt41_9
  priorYearExpiredExemptCit : Rat          -- added back per Art. 41(11)
  cpiFactor : Option Rat                   -- e.g. 1.05 = 105/100 (Art. 41(8),(20))
  periodAccountingProfit : Option Rat      -- Art. 41(7),(10),(10^1)
  isFirstModFiscalYearStubQuarter : Bool           -- Art. 41(15)(b): m/12 * priorYearCit (applied BEFORE (10^1)!)
  stubMonths : Nat                         -- 1 or 2
deriving DecidableEq, Repr

/-- Authoritative `Art. 41` quarterly anticipated payment evaluator (**D11**, **B4**, **V02**):
    - Applies the specific `Art. 41(15)(b)` & `HG 1/2016 Title II pct. 41(5)(b)` first-modified-year stub rule
      (`stubMonths / 12 * priorYearCit`, strictly validating `stubMonths ∈ {1, 2}`) to BOTH annual advance
      subregimes (`.annualWithAnticipated` AND `.annualWithAccountingProfitQ1ToQ3`) BEFORE the accounting-profit
      and Q4 branches!
    - Gates `Art. 41(10^1)` Q1 accounting-profit rule strictly to `2026 ≤ fiscalYearStartYear` per
      `OUG 8/2026 Art. 10(2)` (or `appliesOug153_2020 && 2022 ≤ fiscalYearStartYear ≤ 2026` per `Art. 45(8)`). -/
def evalPrepayment (inp : PrepaymentFacts) : Verdict Rat :=
  let coveredFrom := Parameters.Profit.standardProfitTaxRate.earliest.first
  if ymd inp.fiscalYearStartYear 1 1 < coveredFrom then .blocked (.beforeCoverage coveredFrom)
  else if inp.quarter == 0 || 4 < inp.quarter then .blocked (.conflict 4100 800)
  else match inp.system with
    | .annualOnlyNoQuarterly | .liquidationD212 | .dissolutionNoLiqFinal => .value 0
    | .quarterlyActual => .blocked (.outOfScope 4101)
    | .annualWithAccountingProfitQ1ToQ3 =>
        if inp.isFirstModFiscalYearStubQuarter then
          if inp.stubMonths == 0 || 2 < inp.stubMonths then .blocked (.conflict 4100 1500)
          else Core.Verdict.bind (needInput "f_prepayment_prior_year_annual_cit_lei" inp.priorYearAnnualCit) fun base =>
            .value (RatUtil.clampNonneg base * (inp.stubMonths : Rat) / 12)
        else if inp.quarter == 4 then .value 0
        else Core.Verdict.bind (needInput "f_prepayment_period_accounting_profit_lei" inp.periodAccountingProfit) fun prof =>
          .value (citRate16 * RatUtil.clampNonneg prof)
    | .annualWithAnticipated =>
        if inp.isFirstModFiscalYearStubQuarter then
          if inp.stubMonths == 0 || 2 < inp.stubMonths then .blocked (.conflict 4100 1500)
          else Core.Verdict.bind (needInput "f_prepayment_prior_year_annual_cit_lei" inp.priorYearAnnualCit) fun base =>
            .value (RatUtil.clampNonneg base * (inp.stubMonths : Rat) / 12)
        else
          let q1AccProfit : Bool :=
            (inp.quarter == 1) &&
            (decide (2026 ≤ inp.fiscalYearStartYear) || -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 11, Art. 10(2) (Art. 41(10^1))
             (inp.appliesOug153_2020 && decide (2022 ≤ inp.fiscalYearStartYear ∧ inp.fiscalYearStartYear ≤ 2026))) -- statutory-date: OUG nr. 153/2020 Art. I, Codul fiscal Art. 45(8)
          if q1AccProfit then
            Core.Verdict.bind (needInput "f_prepayment_period_accounting_profit_lei" inp.periodAccountingProfit) fun prof =>
              .value (citRate16 * RatUtil.clampNonneg prof)
          else
            match inp.priorYearAnnualCit, inp.cpiFactor with
            | some raw, some cpi =>
                if cpi ≤ 0 then .blocked (.conflict 4100 2000)
                else
                  let adj := RatUtil.clampNonneg (raw + RatUtil.clampNonneg inp.priorYearExpiredExemptCit -
                    (if inp.usesIfrsArt41_9 then inp.priorYearArt21IfrsImpact else 0))
                  .value (adj / 4 * cpi)
            | _, _ =>
                let missing : List FactKey :=
                  (if inp.priorYearAnnualCit.isNone then [.inputFact "f_prepayment_prior_year_annual_cit_lei" []] else []) ++
                  (if inp.cpiFactor.isNone then [.inputFact "f_prepayment_cpi_factor" []] else [])
                .blocked (.missing missing)

/-- `Art. 41(15)(a)-(b)` first-modified-year stub-quarter due date (**B4**):
    when a modified FY begins in the 2nd or 3rd month of a calendar quarter (e.g. `1 Feb` or `1 Mar`),
    the preceding 1- or 2-month stub is due on the **25th of the month following that calendar quarter**
    (e.g. `25 April` for a Jan stub, `25 January` next year for an Oct stub)! -/
def evalFirstModFiscalYearStubDue (modFiscalYearStart : Core.Date) : Verdict Core.Date :=
  if !(CDate.valid) modFiscalYearStart then .blocked (.conflict 4100 1500)
  else
    let posInCalQ : Nat := (modFiscalYearStart.month - 1) % 3
    if posInCalQ == 0 then .blocked (.outOfScope 4115)
    else
      let calQEndMonth : Nat := ((modFiscalYearStart.month - 1) / 3 + 1) * 3
      .value (CDate.dayOfMonthAfter modFiscalYearStart.year calQEndMonth 1 25)

/-- `Art. 41(1),(7),(8),(10)` quarterly payment due date (**W03**):
    accepts the actual `Art41PaymentSystem` regime directly so `.annualWithAnticipated` schedules Q4 on the
    25th of the 12th month (`25 Dec` calendar / `25 Mar` for April start), while `.quarterlyActual` and
    `.annualWithAccountingProfitQ1ToQ3` return `none` for Q4 (Q1–Q3 only with annual finalization) and
    annual-only/final regimes return `none` for all quarters; validates `fyFirst`. -/
def evalQuarterPaymentDue (fiscalYearFirst : Core.Date) (q : Nat) (system : Art41PaymentSystem) : Option Core.Date :=
  if !(CDate.valid) fiscalYearFirst || q == 0 || 4 < q then none
  else match system with
    | .annualOnlyNoQuarterly | .liquidationD212 | .dissolutionNoLiqFinal => none
    | .quarterlyActual | .annualWithAccountingProfitQ1ToQ3 =>
        if q == 4 then none else some (CDate.dayOfMonthAfter fiscalYearFirst.year fiscalYearFirst.month (3 * q) 25)
    | .annualWithAnticipated =>
        if q == 4 then some (CDate.dayOfMonthAfter fiscalYearFirst.year fiscalYearFirst.month 11 25)
        else some (CDate.dayOfMonthAfter fiscalYearFirst.year fiscalYearFirst.month (3 * q) 25)

/-- `Art. 41(17^1)` separate quarterly exit-tax (`Art. 40^3`) declaration & payment deadline (**U19**):
    due on the **25th of the month following EVERY quarter (Q1–Q4)**, yielding **25 January** for calendar Q4! -/
def evalExitTaxQuarterDue (fiscalYearFirst : Core.Date) (q : Nat) : Verdict Core.Date :=
  if !(CDate.valid) fiscalYearFirst || q == 0 || 4 < q then .blocked (.conflict 4100 1701)
  else .value (CDate.dayOfMonthAfter fiscalYearFirst.year fiscalYearFirst.month (3 * q) 25)

/-- `Art. 16(5^1)(a),(5^2)` & `Art. 41(16),(17)` & `Art. 42` year-ending mode (**U5**). -/
inductive CitYearEnding where
  | continuing
  | revertToCalendarArt16_5s1_a           -- Art. 16(5^1)(a): last modified FY ending 31 Dec -> 25 March next yr
  | preMicroFromModifiedFiscalYearArt16_5s2      -- Art. 16(5^2): modified FY start..31 Dec before micro -> 25 March next yr
  | liquidation (fsFiled : Core.Date)        -- Art. 41(16)
  | dissolutionNoLiquidation (periodEnd : Core.Date) -- Art. 41(17)
deriving DecidableEq, Repr

/-- `Art. 42` annual D101 return outcome (**D12**). -/
inductive D101Status where
  | dueOnDate (d : Core.Date)
  | excludedExitTaxArt40s3                     -- Art. 42(5) & Art. 41(17^1) (see evalExitTaxQuarterDue)
deriving DecidableEq, Repr

/-- Authoritative `Art. 16(5^1)(a),(5^2)`, `Art. 42(1),(2),(5)` & `Art. 45(21^4)` annual D101 deadline (**D12**, **U5**, **U8**):
    - Validates `fyFirst` and `fyLast` (`fyFirst ≤ fyLast`);
    - `Art. 42(5)`: `Art. 40^3` exit tax is declared quarterly (`evalExitTaxQuarterDue`), not in D101;
    - `Art. 16(5^1)(a)` reversion & `Art. 16(5^2)` pre-micro modified-FY periods route explicitly to **25 March**;
    - Continuing `2026+` (or `2021..2025` OUG 153/2020): 25th of 6th month after FY close (`25 June` calendar);
    - Continuing pre-2026 non-OUG-153: 25th of 3rd month after FY close (`25 March` calendar). -/
private def d101Deadline (fiscalYearFirst fiscalYearLast : Core.Date) (appliesOug153 isExitTaxOnly : Bool)
    (ending : CitYearEnding) : Verdict D101Status :=
  if !(CDate.valid) fiscalYearFirst || !(CDate.valid) fiscalYearLast || fiscalYearLast.serial < fiscalYearFirst.serial then
    .blocked (.conflict 4200 100)
  else if isExitTaxOnly then .value .excludedExitTaxArt40s3
  else match ending with
    | .revertToCalendarArt16_5s1_a =>
        if fiscalYearLast.month != 12 || fiscalYearLast.day != 31 then .blocked (.conflict 1600 501)
        else .value (.dueOnDate (revertToCalendarReturnDue fiscalYearLast.year.toNat))
    | .preMicroFromModifiedFiscalYearArt16_5s2 =>
        if fiscalYearLast.month != 12 || fiscalYearLast.day != 31 then .blocked (.conflict 1600 502)
        else .value (.dueOnDate (preMicroReturnDueDate fiscalYearLast.year.toNat))
    | .liquidation filed =>
        if !(CDate.valid) filed || filed.serial < fiscalYearFirst.serial then .blocked (.conflict 4100 1600)
        else .value (.dueOnDate filed)
    | .dissolutionNoLiquidation stop =>
        if !(CDate.valid) stop || stop.serial < fiscalYearFirst.serial || fiscalYearLast.serial < stop.serial then
          .blocked (.conflict 4100 1600)
        else .value (.dueOnDate stop)
    | .continuing =>
        let sixMonthRule : Bool :=
          decide (2026 ≤ fiscalYearFirst.year) || -- statutory-date: OUG nr. 8/2026 Art. 6 pct. 12, Art. 10(2) (Art. 42(1)-(2))
          (appliesOug153 && decide (2021 ≤ fiscalYearFirst.year ∧ fiscalYearFirst.year ≤ 2025)) -- statutory-date: OUG nr. 153/2020 Art. I(13), Art. VI
        let offset : Nat := if sixMonthRule then 6 else 3
        .value (.dueOnDate (CDate.dayOfMonthAfter fiscalYearLast.year fiscalYearLast.month offset 25))

/-- The annual D101 deadline of `d101Deadline`, from the first day the stored profit tax law covers. A year whose
    return falls due before that day at the latest is before coverage, whatever the other facts say: the filing in
    liquidation (`Art. 41(16)`), the end of a dissolution without liquidation (`Art. 41(17)`), or otherwise the 25th of
    the sixth month after the year ends (`Art. 42`, `Art. 45(21^4)`). Covered dates roll under `CPF Art. 75` /
    `CPC Art. 181(2)` (weekend/holiday forward roll) and `CPF Art. 155(2)` (25 December pullback to 21 December). -/
def evalD101Deadline (fiscalYearFirst fiscalYearLast : Core.Date) (appliesOug153 isExitTaxOnly : Bool)
    (ending : CitYearEnding) : Verdict D101Status :=
  let coveredFrom := Parameters.Profit.standardProfitTaxRate.earliest.first
  let adjust := fun (nominal : Core.Date) =>
    Core.Verdict.bind (Procedure.CpfBridge.centralBudgetEffectiveDeadline nominal.serial) fun day =>
      .value (Core.Date.ofDay day)
  let latestDue : Core.Date :=
    match ending with
    | .liquidation filed => filed
    | .dissolutionNoLiquidation stop => stop
    | _ => CDate.dayOfMonthAfter fiscalYearLast.year fiscalYearLast.month 6 25
  if CDate.valid fiscalYearLast && CDate.valid latestDue && latestDue.serial < coveredFrom then .blocked (.beforeCoverage coveredFrom) else
  Core.Verdict.bind (d101Deadline fiscalYearFirst fiscalYearLast appliesOug153 isExitTaxOnly ending) fun outcome =>
    -- A return due before the first stored profit tax rate is before coverage. A 2024 year whose return is due
    -- in 2025 is covered.
    match outcome with
    | .dueOnDate d =>
        if d.serial < coveredFrom then .blocked (.beforeCoverage coveredFrom)
        else Core.Verdict.bind (adjust d) fun due => .value (.dueOnDate due)
    | _ => .value outcome

/-- `Art. 42(4^1)` & `Art. 56(2^3)` excess redirected sponsorship clawback. -/
def evalRedirectedSponsorshipExcess (redirected allowedAfterRectification : Rat) : Rat :=
  RatUtil.clampNonneg (redirected - RatUtil.clampNonneg allowedAfterRectification)

/-- `Art. 43(4)` qualifying corporate party traits. -/
structure CorporateDividendParty where
  listedRoForm : Bool
  paysCitNoOption : Bool
deriving DecidableEq, Repr

/-- `Art. 43(3)-(5)` point-in-time party & holding snapshot (preserved separately at close vs payment, **B1**). -/
structure DividendSnapshot where
  recipient : CorporateDividendParty
  payer : CorporateDividendParty
  recipientHolding : ParticipationHolding
  recipientIsPensionFund : Bool        -- Art. 43(5): subject to WHT
deriving DecidableEq, Repr

/-- `Art. 43` domestic corporate dividend distribution input (**B1**, **B2**):
    - Uses `approvalFiscalYearFirstDay` / `approvalFiscalYearLastDay` for the distribution fiscal year (`OUG 156/2024 LXV(2)`,
      `Legea 141/2025 VII(1)(a)`);
    - Uses explicit `interimReportingFiscalYearStartYear : Option Nat` for interim distributions (`OUG 156/2024 LXV(5)`,
      `Legea 141/2025 VII(2)`);
    - Preserves separate `atClose` vs `atPayment` party/holding snapshots for `Art. 43(3)-(4)`. -/
structure DividendFacts where
  gross : Rat
  approved : Core.Date
  approvalFiscalYearFirstDay : Core.Date
  approvalFiscalYearLastDay : Core.Date
  interimReportingFiscalYearStartYear : Option Nat -- some 2024 -> 8%; some 2025 -> 10% (B2)
  paid : Option Core.Date                      -- `none` = unpaid at end of approval FY
  atClose : Option DividendSnapshot    -- required when unpaid at close OR paid after close (B1)
  atPayment : Option DividendSnapshot  -- required when paid = some p (B1)
deriving DecidableEq, Repr

/-- Separate `Art. 43(4)` / CPF `Arts. 168, 170` payment-time relief determination when an unpaid
    year-end `Art. 43(3)` obligation was already locked in at FY close and payment occurs in a later FY (**V06**). -/
inductive DividendPostCloseRelief where
  | pendingPaymentSnapshot                                   -- atPayment missing; known Art. 43(3) due stands!
  | exemptAtPaymentRefundSubjectToPriorPaymentCpf168_170     -- Art. 43(4) met at payment; refund/offset requires proof of prior tax payment/overpayment under CPF Arts. 168 & 170
  | disputedHoldingSeamAtPayment                             -- leap-day seam at payment date; known Art. 43(3) due stands!
deriving DecidableEq, Repr

/-- `Art. 43` domestic corporate dividend WHT outcome (**D13**, **B1**, **V06**):
    - `taxDueAtCloseWithPaymentRelief`: decouples the known `Art. 43(3)` year-end obligation (`ratePct`,
      `tax`, `closeDeadline`) from the separate later `Art. 43(4)` / CPF `Arts. 168, 170` payment-time
      relief status (never hiding a known Jan 25 obligation behind a missing payment snapshot and never
      asserting unconditional refundability without proof of prior tax payment/overpayment!). -/
inductive DividendStatus where
  | exemptAtPayment                    -- Art. 43(4) satisfied at payment (and at close if paid after close)
  | noJan25TaxDeferredToPayment        -- D13: Art. 43(3) sentence 2 -> 0 tax due on 25 Jan; test at payment!
  | taxDue (ratePct : Nat) (tax : Rat) (deadline : Core.Date)
  | taxDueAtCloseWithPaymentRelief (ratePct : Nat) (tax : Rat) (closeDeadline : Core.Date)
      (paymentRelief : DividendPostCloseRelief)
deriving DecidableEq, Repr

/-- Domestic dividend WHT rate of `Art. 43(2)` in percent (**B2**):
    - The rate `companyDividendTaxRateByFiscalYear` on 1 January of `distributionFyStartYear`, the start year of
      the calendar OR modified fiscal year of distribution (`OUG 156/2024 LXV(2)` & `Legea 141/2025 VII(1)(a)`);
      a year before the stored rates is before coverage.
    - An interim dividend keeps the rate of the year of its interim statements `interimReportingFiscalYearStartYear`
      (`OUG nr. 156/2024 art. LXV alin. (5)`, `Legea nr. 141/2025 art. VII alin. (2)`).
    The payment day decides coverage; `evalDividendWithholding` tests it. -/
def evalDividendWithholdingRatePct (distributionFiscalYearStartYear : Nat)
    (interimReportingFiscalYearStartYear : Option Nat) : Verdict Nat :=
  let scheduledPct (y : Nat) : Verdict Nat :=
    (Parameters.Profit.companyDividendTaxRateByFiscalYear.eval (ymd y 1 1)).map fun r => r.num * 100 / r.den
  (scheduledPct distributionFiscalYearStartYear).bind fun pct =>
  match interimReportingFiscalYearStartYear with
  | none => .value pct
  | some iy =>
      if distributionFiscalYearStartYear < iy then .blocked (.outOfScope 4302)
      else scheduledPct iy

/-- `Art. 43(4)` exemption predicate for snapshot `snap` at reference date `ref`. -/
def evalDividendWithholdingExemptAt (snap : DividendSnapshot) (ref : Core.Date) : Verdict Bool :=
  if !(CDate.valid) snap.recipientHolding.acquired || !(CDate.valid) ref then .blocked (.conflict 4300 400)
  else if snap.recipientIsPensionFund then .value false
  else if !(snap.recipient.listedRoForm && snap.recipient.paysCitNoOption &&
      snap.payer.listedRoForm && snap.payer.paysCitNoOption) then .value false
  else evalHoldingTest snap.recipientHolding ref

/-- Authoritative `Art. 43(2)-(5)` domestic corporate dividend WHT evaluator (**D13**, **B1**, **B2**, **U8**):
    - Validates all dates and FY boundaries;
    - When paid AFTER `approvalFiscalYearLastDay`, evaluates unpaid year-end liability at `approvalFiscalYearLastDay` FIRST
      using `atClose`: non-exempt close locks in the 25th-of-first-month-after-close obligation (NOT moved
      to payment+1m and NOT erased by later compliance, surfacing `taxDueAtCloseWithPaymentRelief`
      when `atPayment` later satisfies `Art. 43(4)`!). -/
private def nominalDividendWithholding (inp : DividendFacts) : Verdict DividendStatus :=
  if inp.gross < 0 || !(CDate.valid) inp.approved || !(CDate.valid) inp.approvalFiscalYearFirstDay ||
      !(CDate.valid) inp.approvalFiscalYearLastDay || inp.approved.serial < inp.approvalFiscalYearFirstDay.serial ||
      inp.approvalFiscalYearLastDay.serial < inp.approved.serial then
    .blocked (.conflict 4300 200)
  else
    let badInterim : Bool :=
      match inp.interimReportingFiscalYearStartYear with
      | some iy => decide (inp.approvalFiscalYearFirstDay.year < (iy : Int))
      | none => false
    if badInterim then .blocked (.conflict 4300 200)
    else
      Core.Verdict.bind (evalDividendWithholdingRatePct inp.approvalFiscalYearFirstDay.year.toNat inp.interimReportingFiscalYearStartYear) fun pct =>
          let tax : Rat := inp.gross * (pct : Rat) / 100
          let closeDl : Core.Date := CDate.dayOfMonthAfter inp.approvalFiscalYearLastDay.year inp.approvalFiscalYearLastDay.month 1 25
          match inp.paid with
          | none =>
              Core.Verdict.bind (needInput "inp_at_close" inp.atClose) fun closeSnap =>
              Core.Verdict.bind (evalDividendWithholdingExemptAt closeSnap inp.approvalFiscalYearLastDay) fun exAtClose =>
                if exAtClose then .value .noJan25TaxDeferredToPayment
                else .value (.taxDue pct tax closeDl)
          | some p =>
              if !(CDate.valid) p || p.serial < inp.approved.serial then .blocked (.conflict 4300 200)
              else if p.serial ≤ inp.approvalFiscalYearLastDay.serial then
                Core.Verdict.bind (needInput "inp_at_payment" inp.atPayment) fun paySnap =>
                Core.Verdict.bind (evalDividendWithholdingExemptAt paySnap p) fun exAtPay =>
                  if exAtPay then .value .exemptAtPayment
                  else .value (.taxDue pct tax (CDate.dayOfMonthAfter p.year p.month 1 25))
              else
                -- Paid AFTER approval FY close: test unpaid year-end Art. 43(3) liability FIRST!
                Core.Verdict.bind (needInput "inp_at_close" inp.atClose) fun closeSnap =>
                Core.Verdict.bind (evalDividendWithholdingExemptAt closeSnap inp.approvalFiscalYearLastDay) fun exAtClose =>
                  if exAtClose then
                    -- Art. 43(3) sentence 2 deferred taxability to payment; require payment snapshot.
                    Core.Verdict.bind (needInput "inp_at_payment" inp.atPayment) fun paySnap =>
                    Core.Verdict.bind (evalDividendWithholdingExemptAt paySnap p) fun exAtPay =>
                      if exAtPay then .value .exemptAtPayment
                      else .value (.taxDue pct tax (CDate.dayOfMonthAfter p.year p.month 1 25))
                  else
                    -- Art. 43(3) close obligation (pct, tax, closeDl) is ALREADY locked in;
                    -- decouple the separate Art. 43(4) / CPF Arts. 168 & 170 payment-time status (V06)!
                    match inp.atPayment with
                    | none =>
                        .value (.taxDueAtCloseWithPaymentRelief pct tax closeDl .pendingPaymentSnapshot)
                    | some paySnap =>
                        match evalDividendWithholdingExemptAt paySnap p with
                        | .value true =>
                            .value (.taxDueAtCloseWithPaymentRelief pct tax closeDl
                              .exemptAtPaymentRefundSubjectToPriorPaymentCpf168_170)
                        | .value false =>
                            .value (.taxDue pct tax closeDl)
                        | .blocked (.disputed _) =>
                            .value (.taxDueAtCloseWithPaymentRelief pct tax closeDl
                              .disputedHoldingSeamAtPayment)
                        | .blocked b => .blocked b
                        | .ask q y n =>
                            .ask q
                              (Core.Verdict.bind y fun _ => .value (.taxDue pct tax closeDl))
                              (Core.Verdict.bind n fun _ => .value (.taxDue pct tax closeDl))

/-- CPF Arts. 75 and 155(2) govern the actual filing and payment deadline for both
    paid dividends and dividends remaining unpaid at the fiscal year end. A payment day (or, unpaid, the last
    day of the approval fiscal year) before the first stored rate of `companyDividendTaxRate` is before coverage,
    whatever the other facts say; a later payment from a fiscal year that began earlier is covered. -/
def evalDividendWithholding (inp : DividendFacts) : Verdict DividendStatus :=
  let coveredFrom := Parameters.Companies.companyDividendTaxRate.earliest.first
  let adjust := fun (nominal : Core.Date) =>
    Core.Verdict.bind (Procedure.CpfBridge.centralBudgetEffectiveDeadline nominal.serial) fun day =>
      .value (Core.Date.ofDay day)
  if (inp.paid.getD inp.approvalFiscalYearLastDay).serial < coveredFrom then .blocked (.beforeCoverage coveredFrom) else
  Core.Verdict.bind (nominalDividendWithholding inp) fun outcome =>
    match outcome with
    | .taxDue rate amount date =>
        Core.Verdict.bind (adjust date) fun due => .value (.taxDue rate amount due)
    | .taxDueAtCloseWithPaymentRelief rate amount date relief =>
        Core.Verdict.bind (adjust date) fun due => .value (.taxDueAtCloseWithPaymentRelief rate amount due relief)
    | _ => .value outcome

theorem dividendDeadline_usesCentralBudgetCalendar :
    let snap : DividendSnapshot := ⟨⟨true, true⟩, ⟨true, true⟩, ⟨5, ⟨2023, 1, 1⟩⟩, false⟩
    let pay := fun (year month : Nat) => evalDividendWithholding
      ⟨100000, ⟨(year : Int), month, 2⟩, ⟨(year : Int), 1, 1⟩, ⟨(year : Int), 12, 31⟩, none,
        some ⟨(year : Int), month, 9⟩, none, some snap⟩
    pay 2026 11 = .value (.taxDue 16 16000 ⟨2026, 12, 21⟩) ∧
    pay 2025 11 = .value (.taxDue 10 10000 ⟨2025, 12, 19⟩) ∧
    pay 2026 3 = .value (.taxDue 16 16000 ⟨2026, 4, 27⟩) := by
  decide +kernel

/-- `Art. 44` net fiscal loss from an exemption period (`max(0, totalLosses - totalProfits)`). -/
def evalExemptPeriodNetLoss (losses profits : List Rat) : Rat :=
  RatUtil.clampNonneg (losses.foldl (· + ·) 0 - profits.foldl (· + ·) 0)

/-- `Art. 45(1)` instalment-sale election cutoff (`30 April 2005` inclusive, **U15**). -/
def art45_1_ElectionCutoff : Core.Date := ⟨2005, 4, 30⟩

/-- `Art. 45(1)` pre-`2005-04-30` instalment-sale proportional deductible expense (**U8**, **U15**):
    requires an explicit valid `electionDate ≤ 2005-04-30`. -/
def evalArt45Para1InstalmentExpense (electionDate : Option Core.Date)
    (totalExpense instalment contractTotal : Rat) : Verdict Rat :=
  if contractTotal ≤ 0 then .blocked (.conflict 4500 100)
  else match electionDate with
    | none => .blocked (.missing [.inputFact "election_date" []])
    | some dt =>
        if !(CDate.valid) dt then .blocked (.conflict 4500 100)
        else if art45_1_ElectionCutoff.serial < dt.serial then .blocked (.outOfScope 4501)
        else .value (totalExpense * instalment / contractTotal)

/-- `Art. 45(8)` OUG 153/2020 Q1 accounting-profit window (`2022..2026`). -/
def isArt45Para8Oug153Active (fiscalYearStartYear : Nat) : Bool :=
  decide (2022 ≤ fiscalYearStartYear ∧ fiscalYearStartYear ≤ 2026) -- statutory-date: Codul fiscal Art. 45(8), OUG nr. 153/2020 Art. I

/-- `Art. 45(21^1)` IMCA/ICAS minimum asset retention period in exact months (**D14**):
    `min(economicLifeMonths / 2, 60)` (exact `Rat`, no floor truncation!). -/
def imcaAssetRetentionMonths (economicLifeMonths : Nat) : Rat :=
  RatUtil.minRat ((economicLifeMonths : Rat) / 2) 60

/-- `Art. 45(21^1)(a)-(d)` statutory recapture exceptions (**U15**):
    `lit. c)` requires taxpayer substantiation (`provenByTaxpayer`), and theft specifically requires
    proof documents issued by judicial bodies (`judicialProofDocs`). -/
inductive ImcaRetentionException where
  | none
  | reorganizationTransfer                                    -- lit. a)
  | liquidationOrBankruptcy                                   -- lit. b)
  | destroyedLostDefectiveReplaced (provenByTaxpayer : Bool)  -- lit. c) non-theft
  | stolenReplaced (judicialProofDocs : Bool)                 -- lit. c) theft: judicial docs mandatory!
  | statutoryLegalObligation                                  -- lit. d)
deriving DecidableEq, Repr

/-- `Art. 45(21^1)` recapture trigger (`heldMonths < min(life / 2, 60)` unless proven exception `(a)-(d)`, **U15**). -/
def isImcaRecaptureTriggered (economicLifeMonths : Nat) (heldMonths : Rat)
    (exc : ImcaRetentionException) : Bool :=
  match exc with
  | .reorganizationTransfer | .liquidationOrBankruptcy | .statutoryLegalObligation => false
  | .destroyedLostDefectiveReplaced true | .stolenReplaced true => false
  | .none | .destroyedLostDefectiveReplaced false | .stolenReplaced false =>
      decide (heldMonths < imcaAssetRetentionMonths economicLifeMonths)

/-- `Art. 45(21^3)` low-value fixed assets held at `2025-12-31` / modified FY close ending in `2026` (**D14**, **U15**):
    gates on `heldAtCutoff2025OrModFy2026` and closed interval `[2500, 5000]` lei. -/
def evalArt45Para21s3LowValueMonthly (heldAtCutoff2025OrModFiscalYear2026 : Option Bool)
    (entryValueLei remainingValue : Rat) (remainingMonths : Nat) : Verdict Rat :=
  if entryValueLei < 2500 || 5000 < entryValueLei then .blocked (.outOfScope 452103)
  else match heldAtCutoff2025OrModFiscalYear2026 with
    | some false => .blocked (.outOfScope 452103)
    | none => .blocked (.missing [.inputFact "held_at_cutoff2025_or_mod_fiscal_year2026" []])
    | some true =>
        if remainingMonths == 0 then .blocked (.conflict 4500 2103)
        else .value (RatUtil.clampNonneg remainingValue / (remainingMonths : Rat))

/-- `Art. 46` credit-institution IFRS specific-provision transition (`31.12.2011` vs `01.01.2012`). -/
inductive BankIfrsBalance where
  | creditBalance (amount : Rat) -- reserve taxed per Art. 26(5)
  | debitBalance (amount : Rat)  -- expense-like in 3 equal annual tranches
deriving DecidableEq, Repr

/-- `Art. 46` debit balance split into 3 exact equal annual tranches `[x/3, x/3, x/3]`. -/
def evalBankIfrsDebitTranches (debit : Rat) : List Rat :=
  let t := RatUtil.clampNonneg debit / 3
  [t, t, t]

/-!
## 6. Title III Micro Residual (`Arts. 55, 56`) & 3% Compliance Bonification
    (`OUG 8/2026 Art. 7`, `OMF 987/2026`, `OMF 540/2025`, `OMF 5/2026`)
-/

/-- `Art. 55(1)-(5)` & `OUG 8/2026 Art. 10(4)` microenterprise notification trigger (**U16**). -/
inductive MicroNoticeTrigger where
  | newlyIncorporatedOrArt52MidYearExit                -- Art. 55(1): Fiscal Procedure Code deadline
  | entryOption (applicationYear : Nat)                -- Art. 55(2): 31 March of applicationYear
  | midYearArt47_1_dOrEBreach (breachYear : Nat)        -- Art. 55(3): 31 March of breachYear + 1
  | year2023Art47_1_Transition                          -- Art. 55(4): 31 March 2023!
  | art47FailureOrOptOutExit (lastMicroYear : Nat)     -- Art. 55(5): 31 March of lastMicroYear + 1
  | early2026NoticeBeforeOug8 (filedDate : Core.Date)      -- OUG 8/2026 Art. 10(4): 2026-01-01..2026-02-25
deriving DecidableEq, Repr

/-- `Art. 55(1)-(5)` & `OUG 8/2026 Art. 10(4)` notification outcome (**U16**). -/
inductive MicroNoticeStatus where
  | fixedDate (d : Core.Date)
  | perFiscalProcedureCodeArt55_1
  | renotificationRequiredOug8Art10_4 (refileBy : Core.Date)
  | noRenotificationNeededOug8Art10_4
deriving DecidableEq, Repr

/-- Authoritative `Art. 55(1)-(5)` & `OUG 8/2026 Art. 10(4)` microenterprise notice deadline (**U8**, **U16**):
    distinguishes `Art. 55(4)` (`2023-03-31`) from `(3)/(5)` (`y+1-03-31`), `(1)` CPF, and `OUG 8/2026 Art. 10(4)`
    re-notification for notices filed between `2026-01-01` and `2026-02-25`! -/
def evalMicroNoticeDue (a : MicroNoticeTrigger) : Verdict MicroNoticeStatus :=
  let coveredFrom := Parameters.Companies.microEnterpriseRevenueCeiling.earliest.first
  -- A notice due before the first stored microenterprise text is before coverage.
  let dueOn (d : Core.Date) : Verdict MicroNoticeStatus :=
    if d.serial < coveredFrom then .blocked (.beforeCoverage coveredFrom) else .value (.fixedDate d)
  match a with
  | .newlyIncorporatedOrArt52MidYearExit => .value .perFiscalProcedureCodeArt55_1
  | .entryOption y => dueOn ⟨y, 3, 31⟩
  | .midYearArt47_1_dOrEBreach y => dueOn ⟨y + 1, 3, 31⟩
  | .year2023Art47_1_Transition => dueOn ⟨2023, 3, 31⟩
  | .art47FailureOrOptOutExit y => dueOn ⟨y + 1, 3, 31⟩
  | .early2026NoticeBeforeOug8 dt =>
      if !(CDate.valid) dt then .blocked (.conflict 5500 200)
      else if dt.serial < coveredFrom then .blocked (.beforeCoverage coveredFrom)
      else if ymd 2026 1 1 ≤ dt.serial && dt.serial ≤ ymd 2026 2 25 then
        .value (.renotificationRequiredOug8Art10_4 ⟨2026, 3, 31⟩)
      else .value .noRenotificationNeededOug8Art10_4

/-- `Art. 55(2)` microenterprise entry communication deadline (`31 March` of application year). -/
def evalMicroEntryNoticeDueDate (year : Nat) : Core.Date := ⟨(year : Int), 3, 31⟩

/-- `Art. 56(3)-(4)` microenterprise year-ending event carrying explicit opening/closing dates (**U17**). -/
inductive MicroEnding where
  | continuing
  | liquidation (openingYear : Nat) (closingDate fsFiled : Core.Date) -- Art. 56(3): same-year liquidation only!
  | dissolutionNoLiquidation (periodEnd : Core.Date)                  -- Art. 56(4): same-year dissolution only!
deriving DecidableEq, Repr

/-- Calendar quarter (`1..4`) containing Gregorian month `m ∈ 1..12`. -/
def calendarQuarterOfMonth (m : Nat) : Nat := (m - 1) / 3 + 1

/-- `Art. 56(1)-(4)` microenterprise quarterly & dissolution declaration/payment deadline (**U8**, **U17**, **V03**, **V10**):
    - Validates `q ∈ {1..4}` FIRST (rejecting `q = 0` even on liquidation!);
    - Validates calendar dates AND temporal consistency (liquidation closure and FS filing cannot
      precede opening year, and FS filing cannot precede closure date);
    - Aligns exceptional `Art. 56(3)/(4)` deadlines strictly to the quarter containing cessation:
      quarters strictly BEFORE cessation keep their normal quarterly deadlines, the cessation quarter
      takes the exceptional deadline (for same-year liquidation or same-year dissolution without
      liquidation), and quarters strictly AFTER cessation are rejected with `.conflict 5600 300`! -/
def evalMicroTaxDueDate (year q : Nat) (appliesOug153Q4 : Bool) (ending : MicroEnding) :
    Verdict Core.Date :=
  if q == 0 || 4 < q then .blocked (.conflict 5600 100)
  else
    let nominal : Core.Date :=
      if q == 4 && appliesOug153Q4 && decide (2021 ≤ year ∧ year ≤ 2025) then -- statutory-date: OUG nr. 153/2020 Art. I(13), Art. VI
        ⟨year + 1, 6, 25⟩
      else CDate.dayOfMonthAfter year 1 (3 * q) 25
    -- CPF Art. 75 and CPC Art. 181(2) roll the ordinary quarterly deadline.
    -- Art. 56(3)–(4) instead use the filing or closing event in the terminal quarter.
    let regularDue := (Procedure.CpfBridge.evalNextWorkingDayVerdict nominal.serial).map Core.Date.ofDay
    match ending with
    | .continuing => regularDue
    | .liquidation openYr closeDt filedDt =>
        if !(CDate.valid) closeDt || !(CDate.valid) filedDt || closeDt.year < (openYr : Int) ||
            filedDt.year < (openYr : Int) || filedDt.serial < closeDt.serial then
          .blocked (.conflict 5600 300)
        else if closeDt.year < (year : Int) then
          .blocked (.conflict 5600 300)
        else if closeDt.year == (year : Int) then
          let endQ := calendarQuarterOfMonth closeDt.month
          if q < endQ then regularDue
          else if endQ < q then .blocked (.conflict 5600 300)
          else if openYr == year then .value filedDt
          else regularDue
        else regularDue
    | .dissolutionNoLiquidation stop =>
        if !(CDate.valid) stop then .blocked (.conflict 5600 400)
        else if stop.year < (year : Int) then
          .blocked (.conflict 5600 300)
        else if stop.year == (year : Int) then
          let endQ := calendarQuarterOfMonth stop.month
          if q < endQ then regularDue
          else if endQ < q then .blocked (.conflict 5600 300)
          else .value stop
        else regularDue

/-- Weekend and calendar bounds apply to scheduled payments. The 2025 Q4 extension ends
    with that tax year and the liquidation filing event retains its own date. -/
example :
    evalMicroTaxDueDate 2026 1 false .continuing = .value ⟨2026, 4, 27⟩ ∧
    evalMicroTaxDueDate 2025 4 false .continuing = .value ⟨2026, 1, 26⟩ ∧
    evalMicroTaxDueDate 2025 4 true .continuing = .value ⟨2026, 6, 25⟩ ∧
    evalMicroTaxDueDate 2026 4 true .continuing = .value ⟨2027, 1, 25⟩ ∧
    evalMicroTaxDueDate 2024 1 false .continuing = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroTaxDueDate 2032 4 false .continuing = .blocked (.missing [.historicalText 139 1]) ∧
    evalMicroTaxDueDate 2026 2 false (.liquidation 2026 ⟨2026, 5, 15⟩ ⟨2026, 6, 13⟩) =
      .value ⟨2026, 6, 13⟩ := by
  decide +kernel

/-- `OUG 8/2026 Art. 7(1),(4),(9)` taxpayer bonification base profile (exact `Rat` in lei). -/
inductive BonusPayerProfile where
  | profitTaxOrImca (annualTax redirected : Rat)
  | micro (quarterlyTaxes : List Rat)
  | microSwitchedToCit (quarterlyMicro : List Rat) (annualTax redirected : Rat)
deriving DecidableEq, Repr

/-- `OUG 8/2026 Art. 7(4)` eligible base (redirected amounts excluded). -/
def eligibleBonusBase : BonusPayerProfile → Rat
  | .profitTaxOrImca t r => RatUtil.clampNonneg (t - RatUtil.clampNonneg r)
  | .micro qs => RatUtil.clampNonneg (qs.foldl (· + ·) 0)
  | .microSwitchedToCit qs t r => RatUtil.clampNonneg (qs.foldl (· + ·) 0) + RatUtil.clampNonneg (t - RatUtil.clampNonneg r)

/-- `OUG 8/2026 Art. 7(3)` & `OMF 987/2026 Annex 1 Arts. 1(4)(a), 2(3)(d), 2(4)(b)` cumulative compliance
    conditions (**V01**): tracks both actual fiscal-vector filings AND whether any omitted period had its
    tax liability established by a qualifying ANAF tax assessment decision (*decizie de impunere*). -/
structure BonusEligibilityConditions where
  allVectorReturnsFiled : Option Bool              -- lit. a): all vector returns actually filed
  omittedReturnsCoveredByAssessment : Option Bool  -- OMF 987/2026 Annex 1 Arts. 1(4)(a), 2(3)(d), 2(4)(b): ALL gaps (if any) covered by ANAF assessment
  paidInFullOnTime : Option Bool                   -- lit. b)
  noOtherArrearsAtDeadline : Option Bool           -- lit. c)
deriving DecidableEq, Repr

/-- `OMF 987/2026 Annex 1 Arts. 1(4)(a), 2(3)(d), 2(4)(b)` fiscal-vector filing condition evaluator (**V01**, **W01**):
    satisfied whenever all returns were filed (`some true`) OR every omitted period (if any) is covered
    by a qualifying ANAF assessment decision (`omittedReturnsCoveredByAssessment = some true`), resolving
    either affirmative limb first without blocking on the other. -/
def evalBonusVectorFiling (c : BonusEligibilityConditions) : Verdict Bool :=
  match c.allVectorReturnsFiled, c.omittedReturnsCoveredByAssessment with
  | some true, _ => .value true
  | _, some true => .value true
  | some false, some false => .value false
  | some false, none => .blocked (.missing [.inputFact "f_conditions_omitted_returns_covered_by_assessment" []])
  | none, _ => .blocked (.missing [.inputFact "f_conditions_all_vector_returns_filed" []])

/-- `OUG 8/2026 Art. 7(7)-(8)` settlement channel (offset under CPF Art. 167; refund under Art. 168 only at Art. 219 lapse). -/
inductive BonusSettlementMethod where
  | offsetAgainstLiabilitiesCpf167
  | refundAtPrescriptionLapseCpf168
deriving DecidableEq, Repr

def evalBonusSettlement (refundRightLapsingUnoffset : Bool) : BonusSettlementMethod :=
  if refundRightLapsingUnoffset then .refundAtPrescriptionLapseCpf168
  else .offsetAgainstLiabilitiesCpf167

/-- Authoritative 3% compliance bonification evaluator (**D15**, **V01**):
    - `fiscalYearStartYear = 2025` (`OUG 8/2026 Art. 7` + `OMF 987/2026 Annex 1`):
      * `paidInFullOnTime = some false` or `noOtherArrearsAtDeadline = some false` immediately short-circuits to `.value 0`;
      * `allVectorReturnsFiled = some true` satisfies lit. a) regardless of `omittedReturnsCoveredByAssessment`;
      * `allVectorReturnsFiled = some false` checks `omittedReturnsCoveredByAssessment`: `some true` satisfies
        lit. a), `some false` short-circuits to `.value 0`, and `none` blocks on missing `9872026` evidence;
    - `fiscalYearStartYear = 2024` (`OMF 540/2025 Annex 1 Art. 1 pct. 4(a)` / `OUG 107/2024 Art. XVII`): uses caller-supplied
      `fy2024ConditionsMet` (which likewise treats omitted periods covered by ANAF assessment as satisfied);
    - Exact unrounded `3% * eligibleBonusBase payer` (`Rat`); other years return `.outOfScope 70001`. -/
def evalBonus3Pct (fiscalYearStartYear : Nat) (payer : BonusPayerProfile)
    (c2025 : BonusEligibilityConditions) (fiscalYear2024ConditionsMet : Option Bool) : Verdict Rat :=
  if fiscalYearStartYear == 2025 then -- statutory-date: OUG nr. 8/2026 Art. 7, OMF nr. 987/2026
    if c2025.paidInFullOnTime == some false || c2025.noOtherArrearsAtDeadline == some false then
      .value 0
    else match evalBonusVectorFiling c2025 with
      | .value false => .value 0
      | .blocked b => .blocked b
      | .ask q y n => .ask q (Core.Verdict.bind y fun _ => .value 0) (Core.Verdict.bind n fun _ => .value 0)
      | .value true =>
          match c2025.paidInFullOnTime, c2025.noOtherArrearsAtDeadline with
          | some true, some true => .value (bonusRate3Pct * eligibleBonusBase payer)
          | _, _ =>
              let missing : List FactKey :=
                (if c2025.paidInFullOnTime.isNone then [.inputFact "f_conditions_paid_in_full_on_time" []] else []) ++
                (if c2025.noOtherArrearsAtDeadline.isNone then [.inputFact "f_conditions_no_other_arrears_at_deadline" []] else [])
              .blocked (.missing missing)
  else if fiscalYearStartYear == 2024 then -- statutory-date: OUG nr. 107/2024 Art. XVII, OMF nr. 540/2025 Art. 1
    match fiscalYear2024ConditionsMet with
    | some false => .value 0
    | some true => .value (bonusRate3Pct * eligibleBonusBase payer)
    | none =>
        let filingMissing : List FactKey :=
          match evalBonusVectorFiling c2025 with
          | .blocked (.missing ks) => ks
          | _ => []
        let payMissing : List FactKey :=
          (if c2025.paidInFullOnTime.isNone then [.inputFact "f_conditions_paid_in_full_on_time" []] else []) ++
          (if c2025.noOtherArrearsAtDeadline.isNone then [.inputFact "f_conditions_no_other_arrears_at_deadline" []] else [])
        let missing := filingMissing ++ payMissing
        if missing.isEmpty then .blocked (.missing [.transitionalAct 1072024])
        else .blocked (.missing missing)
  else .blocked (.outOfScope 70001)

/-- Post-decision revision instrument (`OUG 8/2026 Art. 7(6)` vs `OMF 5/2026 pct. 8^1`, **U1**). -/
inductive BonusRevisionInstrument where
  | rectifyingReturn     -- declaratie rectificativa
  | taxAuditAssessment   -- decizie de impunere urmare control fiscal
deriving DecidableEq, Repr

/-- Post-decision bonification revision input (**B6**, **U1**):
    - Separates gross CIT/micro obligations (used for decrease and `> 3%` upward-increase tests)
      from eligible bonification bases (`gross - redirected`, used for recomputing the 3% bonus);
    - Distinguishes `.rectifyingReturn` vs `.taxAuditAssessment`. -/
structure BonusRevisionFacts where
  fiscalYearStartYear : Nat
  instrument : BonusRevisionInstrument
  initialGrossObligation : Rat
  revisedGrossObligation : Rat
  initialEligibleBase : Rat
  revisedEligibleBase : Rat
  grantedBonus : Rat
  conditionsStillMet2024 : Option Bool -- OMF 5/2026 pct. 8^1(b) (audit-specific for FY2024)
deriving DecidableEq, Repr

/-- Post-decision rectifying return / fiscal inspection action (`OUG 8/2026 Art. 7(6)` & `OMF 5/2026 pct. 8^1`). -/
inductive BonusRevisionAction where
  | keepGranted (keptBonus : Rat)
  | modifyDownward (newBonus clawback : Rat) -- Annex 3
  | cancelCompletely (clawback : Rat)        -- Annex 4
deriving DecidableEq, Repr

/-- Authoritative post-decision bonification revision evaluator (**D15**, **D16**, **B6**, **U1**):
    - Compares **gross obligations** for decrease vs `> 3%` upward increase, and recomputes downward
      bonuses on **`revisedEligibleBase`** (`gross - redirected`);
    - `fiscalYearStartYear = 2025` (`OUG 8/2026 Art. 7(6)`): zero **rectifying return** cancels (`Art. 7(6)(b)`
      sentence 2); decrease (including audit decrease to `0`) modifies downward (`Art. 7(6)(a)`);
      upward gross increase strictly `> 3%` cancels (`Art. 7(6)(b)` sentence 1); `≤ 3%` keeps granted;
    - `fiscalYearStartYear = 2024`: audit assessment follows `OMF 5/2026 pct. 8^1(a)` (modifies downward including
      to `0`) and `pct. 8^1(b)` (conditional cancellation on upward increase); rectifying return cancels
      on `0`, modifies on decrease, and follows `OMF 540/2025 Annex 1 Art. 2 pct. 8(b)` on upward increase
      (keeps granted if `conditionsStillMet2024 = some true`, cancels if `some false`, blocks `5402025` if `none`, **V04**). -/
def evalBonusPostDecision (inp : BonusRevisionFacts) : Verdict BonusRevisionAction :=
  if inp.initialGrossObligation ≤ 0 || inp.revisedGrossObligation < 0 ||
      inp.initialEligibleBase < 0 || inp.revisedEligibleBase < 0 ||
      inp.initialGrossObligation < inp.initialEligibleBase ||
      inp.revisedGrossObligation < inp.revisedEligibleBase ||
      inp.grantedBonus < 0 then
    .blocked (.conflict 706 701)
  else if inp.fiscalYearStartYear == 2025 then -- statutory-date: OUG nr. 8/2026 Art. 7(6)
    if inp.revisedGrossObligation == 0 && inp.instrument == .rectifyingReturn then
      .value (.cancelCompletely inp.grantedBonus)
    else if inp.revisedGrossObligation < inp.initialGrossObligation then
      let newB := RatUtil.minRat inp.grantedBonus (bonusRate3Pct * inp.revisedEligibleBase)
      .value (.modifyDownward newB (inp.grantedBonus - newB))
    else if inp.initialGrossObligation < inp.revisedGrossObligation then
      if inp.initialGrossObligation * (103 / 100) < inp.revisedGrossObligation then
        .value (.cancelCompletely inp.grantedBonus)
      else .value (.keepGranted inp.grantedBonus)
    else if inp.revisedEligibleBase < inp.initialEligibleBase then
      let newB := RatUtil.minRat inp.grantedBonus (bonusRate3Pct * inp.revisedEligibleBase)
      .value (.modifyDownward newB (inp.grantedBonus - newB))
    else .value (.keepGranted inp.grantedBonus)
  else if inp.fiscalYearStartYear == 2024 then -- statutory-date: OUG nr. 107/2024 Art. XVII, OMF nr. 540/2025 Art. 1
    match inp.instrument with
    | .taxAuditAssessment =>
        if inp.revisedGrossObligation < inp.initialGrossObligation then
          let newB := RatUtil.minRat inp.grantedBonus (bonusRate3Pct * inp.revisedEligibleBase)
          .value (.modifyDownward newB (inp.grantedBonus - newB))
        else if inp.revisedGrossObligation == inp.initialGrossObligation then
          .value (.keepGranted inp.grantedBonus)
        else
          Core.Verdict.bind (needInput "inp_conditions_still_met2024" inp.conditionsStillMet2024) fun ok =>
            if ok then .value (.keepGranted inp.grantedBonus)
            else .value (.cancelCompletely inp.grantedBonus)
    | .rectifyingReturn =>
        if inp.revisedGrossObligation == 0 then
          .value (.cancelCompletely inp.grantedBonus)
        else if inp.revisedGrossObligation < inp.initialGrossObligation then
          let newB := RatUtil.minRat inp.grantedBonus (bonusRate3Pct * inp.revisedEligibleBase)
          .value (.modifyDownward newB (inp.grantedBonus - newB))
        else if inp.revisedGrossObligation == inp.initialGrossObligation then
          .value (.keepGranted inp.grantedBonus)
        else
          Core.Verdict.bind (needInput "inp_conditions_still_met2024" inp.conditionsStillMet2024) fun ok =>
            if ok then .value (.keepGranted inp.grantedBonus)
            else .value (.cancelCompletely inp.grantedBonus)
  else .blocked (.outOfScope 70001)

/-!
## 7. Universal Conservation, Monotonicity, Boundary & Adjudication Theorems
-/

/-- Universal `Art. 8(7)` irrelevance theorem: corporate control alone never alters `evalPermanentEstablishmentStatus`. -/
theorem art8s7_control_irrelevant (inp : PermanentEstablishmentFacts) (b : Bool) :
    evalPermanentEstablishmentStatus { inp with controlRelationWithResident := b } = evalPermanentEstablishmentStatus inp := rfl

/-- Universal `Art. 8(4)` override theorem (**D1**): a construction site covered by `Art. 8(4)`
    NEVER creates a construction-site PE regardless of duration! -/
theorem check_D1_art8s4_construction_excluded (main : DateSpan) (linked : List DateSpan) :
    evalConstructionPermanentEstablishment { main := main, linked := linked, excludedByArt8_4 := true } = .value false := rfl

/-- Universal `Legea 213/2026` temporal gate theorem (**D3**, **U7**, **U8**): for any valid covered date `d`,
    a dependent agent playing the principal role without formal signing authority creates NO PE
    before `2027-01-01` and ALWAYS creates `dependentAgentPrincipalRolePermanentEstablishment2027` from `2027-01-01` onward. -/
theorem check_D3_law213_temporal_gate (d : Core.Date) (hd : CDate.valid d = true)
    (hcov : profitTaxCoveredFrom ≤ d.serial) (sc : AgentContractScope) (hsc : sc ≠ .none) :
    let ag : PermanentEstablishmentAgentFacts :=
      { actsInRomaniaForNonresident := true
        hasIndependentStatus := some false
        inOrdinaryCourseOfBusiness := none
        whollyOrAlmostWhollyForNonresident := none
        nonArmsLengthConditions := none
        concludesContracts := false
        negotiatesAllElementsInRoSignedAbroad := false
        principalRoleRoutineNoMod := true
        contractScope := sc
        limitedToArt8_4 := false
        stockDeliveriesInRomania := false }
    (d.serial < law213EffDate.serial → evalAgentPermanentEstablishment d ag = .value .noPermanentEstablishment) ∧
    (law213EffDate.serial ≤ d.serial → evalAgentPermanentEstablishment d ag = .value .dependentAgentPrincipalRolePermanentEstablishment2027) := by
  dsimp only
  constructor
  · intro hlt
    have hnotle : ¬ (law213EffDate.serial ≤ d.serial) := Int.not_le.mpr hlt
    simp [evalAgentPermanentEstablishment, agentLitAMet, hd, hnotle, hcov]
  · intro hge
    cases sc with
    | none => contradiction
    | inNameOfNonResident =>
        simp [evalAgentPermanentEstablishment, agentLitAMet, evalAgentIndependent, Core.Verdict.bind, hd, hge, hcov]
    | transferOrRightOfUseProperty =>
        simp [evalAgentPermanentEstablishment, agentLitAMet, evalAgentIndependent, Core.Verdict.bind, hd, hge, hcov]
    | provisionOfServices =>
        simp [evalAgentPermanentEstablishment, agentLitAMet, evalAgentIndependent, Core.Verdict.bind, hd, hge, hcov]

/-- Universal `Art. 15(3)` & `Art. 17`–`18` conservation, pool-split, and floor theorem (**D5**, **B3**, **U21**):
    - `exemptOtherIncome + taxableOtherIncome = otherIncome`;
    - `taxableOrdinaryIncome + taxableSpecialActivityIncome = taxableOtherIncome`;
    - `effectiveCap` stays within both EUR 15,000 and 10% caps;
    - `Art. 18` 5% floor applies strictly to `taxableSpecialActivityIncome` (`citSpecial`), never over-flooring ordinary revenue;
    - `citDue = citOrdinary + citSpecial`;
    - Zero taxable other income always yields zero CIT due (`U21`). -/
theorem check_D5_art15s3_conservation_and_floor (inp : NonprofitFacts) (r : NonprofitResult)
    (h : evalNonprofitArt15 inp = .value r) :
    r.exemptOtherIncome + r.taxableOtherIncome = inp.otherIncome ∧
    r.taxableOrdinaryIncome + r.taxableSpecialActivityIncome = r.taxableOtherIncome ∧
    r.effectiveCap ≤ r.eur15kCap ∧
    r.effectiveCap ≤ r.tenPctExemptCap ∧
    specialRate5 * r.taxableSpecialActivityIncome ≤ r.citSpecial ∧
    r.citDue = r.citOrdinary + r.citSpecial ∧
    (r.taxableOtherIncome = 0 → r.citDue = 0) := by
  unfold evalNonprofitArt15 at h
  cases hr : inp.leiPerEur with
  | none => simp [hr, needInput, Core.Verdict.bind] at h
  | some rate =>
      simp only [hr, needInput, Core.Verdict.bind] at h
      split at h
      · simp at h
      · rename_i hneg
        split at h
        · simp at h
        · rename_i hspecLe
          have hspecNonneg : 0 ≤ inp.taxableSpecialActivityRevenue := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hneg
            grind
          -- Helper: analyze ordCitV and specCitV cleanly via `generalize`
          have hord :
              ∃ citOrd citSpec,
                r = { eur15kCap := 15000 * rate
                      tenPctExemptCap := inp.listedExemptIncome / 10
                      effectiveCap := RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)
                      exemptOtherIncome := RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10))
                      taxableOtherIncome := inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10))
                      taxableOrdinaryIncome := inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)) - inp.taxableSpecialActivityRevenue
                      taxableSpecialActivityIncome := inp.taxableSpecialActivityRevenue
                      citOrdinary := citOrd
                      citSpecial := citSpec
                      citDue := citOrd + citSpec } ∧
                specialRate5 * inp.taxableSpecialActivityRevenue ≤ citSpec ∧
                (inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)) - inp.taxableSpecialActivityRevenue = 0 → citOrd = 0) ∧
                (inp.taxableSpecialActivityRevenue = 0 → citSpec = 0) := by
            have hspecStep : ∀ (citOrd : Rat),
                Core.Verdict.bind (if inp.taxableSpecialActivityRevenue == 0 then
                    match inp.specialActivityTaxableProfit with
                    | some p => if 0 < p then Verdict.blocked (Blocker.conflict 1500 300) else Verdict.value (0 : Rat)
                    | none => Verdict.value (0 : Rat)
                  else Core.Verdict.bind (needInput "inp_special_activity_taxable_profit_lei" inp.specialActivityTaxableProfit) fun p =>
                    Verdict.value (RatUtil.maxRat (citRate16 * RatUtil.clampNonneg p) (specialRate5 * inp.taxableSpecialActivityRevenue)))
                  (fun citSpec => Verdict.value
                    { eur15kCap := 15000 * rate
                      tenPctExemptCap := inp.listedExemptIncome / 10
                      effectiveCap := RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)
                      exemptOtherIncome := RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10))
                      taxableOtherIncome := inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10))
                      taxableOrdinaryIncome := inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)) - inp.taxableSpecialActivityRevenue
                      taxableSpecialActivityIncome := inp.taxableSpecialActivityRevenue
                      citOrdinary := citOrd
                      citSpecial := citSpec
                      citDue := citOrd + citSpec }) = .value r →
                ∃ citSpec,
                  r = { eur15kCap := 15000 * rate
                        tenPctExemptCap := inp.listedExemptIncome / 10
                        effectiveCap := RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)
                        exemptOtherIncome := RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10))
                        taxableOtherIncome := inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10))
                        taxableOrdinaryIncome := inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)) - inp.taxableSpecialActivityRevenue
                        taxableSpecialActivityIncome := inp.taxableSpecialActivityRevenue
                        citOrdinary := citOrd
                        citSpecial := citSpec
                        citDue := citOrd + citSpec } ∧
                  specialRate5 * inp.taxableSpecialActivityRevenue ≤ citSpec ∧
                  (inp.taxableSpecialActivityRevenue = 0 → citSpec = 0) := by
              intro citOrd hs
              split at hs
              · rename_i hs0
                have hseq : inp.taxableSpecialActivityRevenue = 0 := by simpa [beq_iff_eq] using hs0
                cases hp : inp.specialActivityTaxableProfit with
                | none =>
                    simp only [hp, Core.Verdict.bind, Verdict.value.injEq] at hs
                    exact ⟨0, hs.symm, by simp [hseq], fun _ => rfl⟩
                | some p =>
                    simp only [hp] at hs
                    split at hs
                    · simp [Core.Verdict.bind] at hs
                    · simp only [Core.Verdict.bind, Verdict.value.injEq] at hs
                      exact ⟨0, hs.symm, by simp [hseq], fun _ => rfl⟩
              · rename_i hsne
                have hsne' : inp.taxableSpecialActivityRevenue ≠ 0 := by simpa [beq_iff_eq] using hsne
                cases hp : inp.specialActivityTaxableProfit with
                | none => simp [hp, needInput, Core.Verdict.bind] at hs
                | some p =>
                    simp only [hp, needInput, Core.Verdict.bind, Verdict.value.injEq] at hs
                    refine ⟨RatUtil.maxRat (citRate16 * RatUtil.clampNonneg p) (specialRate5 * inp.taxableSpecialActivityRevenue), hs.symm, ?_, fun hz => False.elim (hsne' hz)⟩
                    unfold RatUtil.maxRat; split <;> grind
            split at h
            · rename_i ho0
              cases hp : inp.ordinaryTaxableProfit with
              | none =>
                  simp only [hp, Core.Verdict.bind] at h
                  rcases hspecStep 0 h with ⟨citSpec, hrEq, hfl, hsz⟩
                  exact ⟨0, citSpec, hrEq, hfl, fun _ => rfl, hsz⟩
              | some p =>
                  simp only [hp] at h
                  split at h
                  · simp [Core.Verdict.bind] at h
                  · simp only [Core.Verdict.bind] at h
                    rcases hspecStep 0 h with ⟨citSpec, hrEq, hfl, hsz⟩
                    exact ⟨0, citSpec, hrEq, hfl, fun _ => rfl, hsz⟩
            · rename_i hone
              have hone' : inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)) - inp.taxableSpecialActivityRevenue ≠ 0 := by
                simpa [beq_iff_eq] using hone
              cases hp : inp.ordinaryTaxableProfit with
              | none => simp [hp, Core.Verdict.bind] at h
              | some p =>
                  simp only [hp, Core.Verdict.bind] at h
                  rcases hspecStep (citRate16 * RatUtil.clampNonneg p) h with ⟨citSpec, hrEq, hfl, hsz⟩
                  exact ⟨citRate16 * RatUtil.clampNonneg p, citSpec, hrEq, hfl, fun hz => False.elim (hone' hz), hsz⟩
          rcases hord with ⟨citOrd, citSpec, hrEq, hfl, hoz, hsz⟩
          subst hrEq
          refine ⟨by grind, by grind, ?_, ?_, hfl, rfl, ?_⟩
          · unfold RatUtil.minRat; split <;> grind
          · unfold RatUtil.minRat; split <;> grind
          · intro htx0
            dsimp only at htx0 ⊢
            have hs0 : inp.taxableSpecialActivityRevenue = 0 := by grind
            have ho0 : inp.otherIncome - RatUtil.minRat inp.otherIncome (RatUtil.minRat (15000 * rate) (inp.listedExemptIncome / 10)) - inp.taxableSpecialActivityRevenue = 0 := by grind
            rw [hoz ho0, hsz hs0]
            decide +kernel

/-- Universal `Art. 20(6)` & `Art. 20^1(3)-(5),(10)` R&D credit conservation & no-clawback theorem (**U2**):
    - `objectivesAchieved` never changes `evalRdProject`;
    - Across ANY multi-project & fiscal-group portfolio, `creditUsed + creditExcessRefundable = grossCredit`
      and `0 ≤ creditExcessRefundable`! -/
theorem art20s1_rd_credit_conservation (fy : Nat) (choice : RdChoice) (p : RdProjectFacts)
    (ps : List RdProjectFacts) (grp : List Rat) (target : RdCreditTarget) (b : Bool) :
    evalRdProject fy choice { p with objectivesAchieved := b } target =
      evalRdProject fy choice p target ∧
    (∀ r, evalRdAnnualPortfolio fy choice ps grp target = .value r →
      r.creditUsed + r.creditExcessRefundable = r.grossCredit ∧ 0 ≤ r.creditExcessRefundable) := by
  constructor
  · rfl
  · intro r hr
    unfold evalRdAnnualPortfolio at hr
    split at hr
    · simp at hr
    · split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · cases hagg : aggregateRdProjects ps with
          | blocked _ => simp [hagg, Core.Verdict.bind] at hr
          | ask _ _ _ => simp [hagg, Core.Verdict.bind] at hr
          | value qe =>
              simp only [hagg, Core.Verdict.bind] at hr
              cases choice with
              | extraDeduction50PctArt20 =>
                  simp only [Verdict.value.injEq] at hr; subst hr
                  dsimp only
                  constructor
                  · grind
                  · unfold RatUtil.minRat; split <;> grind
              | taxCredit10PctArt20s1 =>
                  simp only [Verdict.value.injEq] at hr; subst hr
                  dsimp only
                  constructor
                  · grind
                  · unfold RatUtil.minRat; split <;> grind
              | bothArt20AndArt20s1 => simp at hr

/-- Universal `recoverFifoWith` boundedness theorem: recovered loss is always in `[0, room]`. -/
theorem recoverFifoWith_bounded (usable : LossVintage → Bool) (vs : List LossVintage) :
    ∀ room : Rat, 0 ≤ room →
      0 ≤ (recoverFifoWith usable room vs).1 ∧ (recoverFifoWith usable room vs).1 ≤ room := by
  induction vs with
  | nil => intro room h; simp [recoverFifoWith]; exact h
  | cons v vs ih =>
      intro room h
      simp only [recoverFifoWith]
      split
      · have hp : 0 ≤ RatUtil.clampNonneg v.amount := by unfold RatUtil.clampNonneg; split <;> grind
        have ht : 0 ≤ RatUtil.minRat room (RatUtil.clampNonneg v.amount) ∧ RatUtil.minRat room (RatUtil.clampNonneg v.amount) ≤ room := by
          unfold RatUtil.minRat; split <;> grind
        have hrec := ih (room - RatUtil.minRat room (RatUtil.clampNonneg v.amount)) (by grind)
        constructor <;> grind
      · exact ih room h

/-- Universal `Art. 31(1),(6),(7),(8)` 70% cap theorem: recovered losses never exceed `70%` of taxable profit
    in either a regular fiscal year or a collapsed liquidation period (**U18**). -/
theorem art31_within_70pct (period : Art31Period) (prof : Rat) (vs : List LossVintage)
    (r : Rat × List LossVintage) (h : evalArt31LossRecoveryInPeriod period prof vs = .value r) :
    0 ≤ r.1 ∧ r.1 ≤ 7 / 10 * RatUtil.clampNonneg prof := by
  unfold evalArt31LossRecoveryInPeriod at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · cases period with
        | regularYear y =>
            simp only [Verdict.value.injEq] at h
            subst h
            have hp : 0 ≤ RatUtil.clampNonneg prof := by unfold RatUtil.clampNonneg; split <;> grind
            exact recoverFifoWith_bounded _ vs (7 / 10 * RatUtil.clampNonneg prof) (by grind)
        | liquidationCollapsed openY closeY =>
            simp only at h
            split at h
            · simp at h
            · simp only [Verdict.value.injEq] at h
              subst h
              have hp : 0 ≤ RatUtil.clampNonneg prof := by unfold RatUtil.clampNonneg; split <;> grind
              exact recoverFifoWith_bounded _ vs (7 / 10 * RatUtil.clampNonneg prof) (by grind)

/-- Universal `Art. 40` foreign PE ring-fencing & scope theorem (**D9**, **B5**):
    - In-scope ring-fenced results always have `isForeignPermanentEstablishmentLossRingFenced s = true`, domestic RO offset `0`,
      and `samePe ∈ [0, pos(inc)]`;
    - Out-of-scope EU/EFTA+DTT states leave loss vintages strictly untouched (`.notRingFencedUseArt31 vs`);
    - Same-year losses (`v.year = y`) are universally excluded (`art40LossUsable ⟨y, amt⟩ y = false`). -/
theorem check_D9_art40_ring_fenced_invariants (s : ForeignPermanentEstablishmentFacts) (y : Nat) (inc : Rat)
    (vs : List LossVintage) :
    (∀ samePe domRo rem,
      evalArt40RingFencedRecovery s y inc vs = .value (.ringFenced samePe domRo rem) →
      isForeignPermanentEstablishmentLossRingFenced s = true ∧ domRo = 0 ∧ 0 ≤ samePe ∧ samePe ≤ 7 / 10 * RatUtil.clampNonneg inc) ∧
    (art31FirstCoveredYear ≤ y → isForeignPermanentEstablishmentLossRingFenced s = false → vintagesAscending vs = true →
      vs.any (fun v => decide (v.amount < 0)) = false →
      evalArt40RingFencedRecovery s y inc vs = .value (.notRingFencedUseArt31 vs)) ∧
    (∀ amt, art40LossUsable ⟨y, amt⟩ y = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro samePe domRo rem h
    unfold evalArt40RingFencedRecovery at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hrf
            have hrfTrue : isForeignPermanentEstablishmentLossRingFenced s = true := by
              cases hfv : isForeignPermanentEstablishmentLossRingFenced s <;> simp [hfv] at hrf ⊢
            simp only [Verdict.value.injEq, Art40Status.ringFenced.injEq] at h
            rcases h with ⟨hsame, hdom, _⟩
            subst hsame; subst hdom
            have hi : 0 ≤ RatUtil.clampNonneg inc := by unfold RatUtil.clampNonneg; split <;> grind
            exact ⟨hrfTrue, rfl, recoverFifoWith_bounded _ vs (7 / 10 * RatUtil.clampNonneg inc) (by grind)⟩
  · intro hy hrf hasc hnonneg
    simp [evalArt40RingFencedRecovery, Nat.not_lt.mpr hy, hrf, hasc, hnonneg]
  · intro amt
    simp [art40LossUsable]

/-- Universal `Art. 40^6(1)` double-deduction conservation theorem: `disallowed + allowed = pos(duplicated)`. -/
theorem art40s6_double_deduction_conservation (otherDed : Bool) (dup dualInc : Rat) :
    ∃ dis all, evalArt40s6DoubleDeduction (some otherDed) dup dualInc = .value (dis, all) ∧
      dis + all = RatUtil.clampNonneg dup ∧ 0 ≤ dis := by
  cases otherDed with
  | false =>
      refine ⟨0, RatUtil.clampNonneg dup, rfl, by grind, by decide +kernel⟩
  | true =>
      refine ⟨RatUtil.clampNonneg dup - RatUtil.minRat (RatUtil.clampNonneg dup) (RatUtil.clampNonneg dualInc),
              RatUtil.minRat (RatUtil.clampNonneg dup) (RatUtil.clampNonneg dualInc), rfl, by grind, ?_⟩
      unfold RatUtil.minRat; split <;> grind

/-- Universal `Art. 40^8` dual-residence scope theorem (**D10**): if NOT deductible in both
    jurisdictions, Romania NEVER denies the deduction, even under an EU DTT tie-breaker! -/
theorem check_D10_art40s8_no_denial_without_double_deduction (dual eu : Bool)
    (tie off : Option Bool) (amt : Rat) :
    evalArt40s8DualResidence dual false eu tie off amt = .value 0 := by
  simp [evalArt40s8DualResidence]

/-- Universal `Art. 45(21^1)` retention cap theorem (**D14**): retention never exceeds 60 months (5 years). -/
theorem check_D14_art45s21s1_cap_60 (life : Nat) : imcaAssetRetentionMonths life ≤ 60 := by
  unfold imcaAssetRetentionMonths RatUtil.minRat
  split <;> grind

/-- Universal `Art. 46` bank IFRS 3-tranche conservation theorem: the 3 equal tranches sum to `pos(debit)`. -/
theorem art46_tranches_sum (debit : Rat) :
    (evalBankIfrsDebitTranches debit).foldl (· + ·) 0 = RatUtil.clampNonneg debit := by
  simp [evalBankIfrsDebitTranches]
  grind

/-- Universal `OUG 8/2026 Art. 7(3)` & `OMF 987/2026 Annex 1` disqualifier short-circuit and
    assessment-coverage theorem (**D15**, **V01**):
    - Uncovered omitted returns (`some false, some false`), unpaid on time (`some false`), or
      other arrears (`some false`) unconditionally short-circuit to `.value 0`;
    - Omitted returns covered by a qualifying ANAF tax assessment (`some false, some true`) satisfy
      lit. a) and grant the exact 3% bonification when timely payment and zero arrears hold! -/
theorem check_D15_bonus_disqualifier_short_circuits (p : BonusPayerProfile) (c1 c2 c3 : Option Bool) :
    evalBonus3Pct 2025 p ⟨some false, some false, c1, c2⟩ none = .value 0 ∧
    evalBonus3Pct 2025 p ⟨c1, c2, some false, c3⟩ none = .value 0 ∧
    evalBonus3Pct 2025 p ⟨c1, c2, c3, some false⟩ none = .value 0 ∧
    evalBonus3Pct 2025 p ⟨some false, some true, some true, some true⟩ none =
      .value (bonusRate3Pct * eligibleBonusBase p) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · cases c1 with
    | none =>
        cases c2 with
        | none => rfl
        | some b => cases b <;> rfl
    | some b1 =>
        cases b1 <;> (cases c2 with | none => rfl | some b2 => cases b2 <;> rfl)
  · rfl
  · cases c3 with
    | none => rfl
    | some b => cases b <;> rfl

/-- Universal `OUG 8/2026 Art. 7(6)(a)` & `OMF 5/2026 pct. 8^1(a)` downward revision conservation theorem (**B6**, **U1**):
    whenever downward modification fires, `newBonus + clawback = grantedBonus` and `0 ≤ clawback`! -/
theorem bonus_downward_revision_conservation (inp : BonusRevisionFacts) (newB claw : Rat)
    (h : evalBonusPostDecision inp = .value (.modifyDownward newB claw)) :
    newB + claw = inp.grantedBonus ∧ 0 ≤ claw := by
  unfold evalBonusPostDecision at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp only [Verdict.value.injEq, BonusRevisionAction.modifyDownward.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          constructor
          · grind
          · unfold RatUtil.minRat; split <;> grind
        · split at h
          · split at h <;> simp at h
          · split at h
            · simp only [Verdict.value.injEq, BonusRevisionAction.modifyDownward.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              constructor
              · grind
              · unfold RatUtil.minRat; split <;> grind
            · simp at h
    · split at h
      · cases hi : inp.instrument with
        | taxAuditAssessment =>
            simp only [hi] at h
            split at h
            · simp only [Verdict.value.injEq, BonusRevisionAction.modifyDownward.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              constructor
              · grind
              · unfold RatUtil.minRat; split <;> grind
            · split at h
              · simp at h
              · cases hc : inp.conditionsStillMet2024 with
                | none => simp [hc, needInput, Core.Verdict.bind] at h
                | some b => cases b <;> simp [hc, needInput, Core.Verdict.bind] at h
        | rectifyingReturn =>
            simp only [hi] at h
            split at h
            · simp at h
            · split at h
              · simp only [Verdict.value.injEq, BonusRevisionAction.modifyDownward.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                constructor
                · grind
                · unfold RatUtil.minRat; split <;> grind
              · split at h
                · simp at h
                · cases hc : inp.conditionsStillMet2024 with
                  | none => simp [hc, needInput, Core.Verdict.bind] at h
                  | some b => cases b <;> simp [hc, needInput, Core.Verdict.bind] at h
      · simp at h

/-!
## 8. Kernel-Checked Regression Suites (D1–D16 + Audit Closure B1–B6 & U1–U21)
-/

/-- Kernel-checked verification of adjudicated divergences `D1`–`D6` (Title I & Arts. 15–16). -/
theorem adjudications_D1_to_D6 :
    -- D1: Art. 8(4) overrides Art. 8(3) construction site
    evalConstructionPermanentEstablishment ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 7, 31⟩⟩, [], true⟩ = .value false ∧
    -- D2 + U8: Exact Gregorian linked-contract duration + bounded 31 Aug month-end seam
    evalConstructionPermanentEstablishment ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 6, 20⟩⟩, [⟨⟨2026, 7, 1⟩, ⟨2026, 7, 20⟩⟩], false⟩ = .value true ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2026, 8, 31⟩, ⟨2027, 6, 1⟩⟩, [], false⟩ = .value true ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2026, 8, 31⟩, ⟨2027, 2, 28⟩⟩, [], false⟩ = .blocked (.disputed 80301) ∧
    -- D3: Pre-2027 requires inNameOfNonResident; post-2027 contractScope = .none is .noPermanentEstablishment
    evalAgentPermanentEstablishment ⟨2026, 6, 1⟩ ⟨true, some false, none, none, none, true, false, false, .provisionOfServices, false, false⟩ = .value .noPermanentEstablishment ∧
    evalAgentPermanentEstablishment ⟨2027, 6, 1⟩ ⟨true, some false, none, none, none, true, false, false, .none, false, false⟩ = .value .noPermanentEstablishment ∧
    evalAgentPermanentEstablishment ⟨2027, 1, 1⟩ ⟨true, some false, none, none, none, false, false, true, .provisionOfServices, false, false⟩ =
      .value .dependentAgentPrincipalRolePermanentEstablishment2027 ∧
    -- D4: Art. 12 lit. k) international transport excluded (false); notListed disputed
    evalRomanianSource (.servicesInRo true) = .value false ∧
    evalRomanianSource .notListed = .blocked (.disputed 1201) ∧
    -- D5 + B3: Art. 15(3) NGO cap + Art. 18 5% floor strictly on special-activity pool
    evalNonprofitArt15 ⟨500000, 70000, some 5, 20000, none, some 1000⟩ =
      .value ⟨75000, 50000, 50000, 50000, 20000, 0, 20000, 0, 1000, 1000⟩ ∧
    -- D6: Art. 16(7) modified FY close 2027-03-31 -> prescription starts 2027-10-01 to 2032-10-01
    evalModifiedFiscalYearPrescriptionWindow ⟨2027, 3, 31⟩ = .value (⟨2027, 10, 1⟩, ⟨2032, 10, 1⟩) := by
  decide +kernel

/-- Kernel-checked verification of adjudicated divergences `D7`–`D12` (Arts. 20–42). -/
theorem adjudications_D7_to_D12 :
    -- D7 + U2: Art. 20(2) state-aid compliance enforced + Art. 20^1(4)(b) IMCA credit in FY2026
    (match evalRdProject 2026 .extraDeduction50PctArt20
        ⟨.applied, some true, some false, some true, some true, true, 400⟩
        (.annualImca 100 0 0 0) with
     | .value r => r.extraDeduction == 0
     | _ => false) = true ∧
    (match evalRdProject 2026 .taxCredit10PctArt20s1
        ⟨.experimentalDevelopment, some true, some true, some true, some true, false, 500⟩
        (.annualImca 100 20 50 0) with
     | .value r => r.grossCredit == 50 && r.creditUsed == 30 && r.creditExcessRefundable == 20
     | _ => false) = true ∧
    -- D8: Art. 23 lit. c) disposed bonus shares & lit. f) realized IFRS FV gain are taxable
    evalArt23NonTaxable (.bonusShares true false) = .value false ∧
    evalArt23NonTaxable (.fairValueInvestmentPropertyOrBio true) = .value false ∧
    -- D9 + B5: Art. 40 forbids same-year (2026->2026); a 2023 recovery is before coverage
    evalArt40RingFencedRecovery ⟨false, false, false⟩ 2026 100 [⟨2026, 100⟩] =
      .value (.ringFenced 0 0 [⟨2026, 100⟩]) ∧
    evalArt40RingFencedRecovery ⟨false, false, false⟩ 2023 100 [⟨2020, 100⟩] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- D10: Art. 40^8 does not deny when deductibleInBoth = false
    evalArt40s8DualResidence true false true (some true) (some false) 100 = .value 0 ∧
    -- D11: Art. 41(10^1) Q1 accounting profit gated to 2026+ (2025 uses 1/4 * prior * CPI = 105,000)
    evalPrepayment ⟨2025, 1, .annualWithAnticipated, false, false, some 400000, 0, 0, some (105 / 100), some 90000, false, 0⟩ =
      .value 105000 ∧
    evalPrepayment ⟨2026, 1, .annualWithAnticipated, false, false, some 400000, 0, 0, some (105 / 100), some 90000, false, 0⟩ =
      .value 14400 ∧
    -- D12: Art. 42(5) exit tax excluded + FY2025 25 Mar vs FY2026 25 Jun + FY2027 Sunday 25 Jun -> Monday 26 Jun (CPF Art. 75 / CPC Art. 181(2))
    evalD101Deadline ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ false false .continuing = .value (.dueOnDate ⟨2026, 3, 25⟩) ∧
    evalD101Deadline ⟨2024, 1, 1⟩ ⟨2024, 12, 31⟩ false false .continuing = .value (.dueOnDate ⟨2025, 3, 25⟩) ∧
    evalD101Deadline ⟨2023, 1, 1⟩ ⟨2023, 12, 31⟩ false false .continuing = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD101Deadline ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ false false .continuing = .value (.dueOnDate ⟨2027, 6, 25⟩) ∧
    evalD101Deadline ⟨2027, 1, 1⟩ ⟨2027, 12, 31⟩ false false .continuing = .value (.dueOnDate ⟨2028, 6, 26⟩) ∧
    evalD101Deadline ⟨2026, 7, 1⟩ ⟨2027, 6, 30⟩ false false .continuing = .value (.dueOnDate ⟨2027, 12, 21⟩) ∧
    evalD101Deadline ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ false true .continuing = .value .excludedExitTaxArt40s3 ∧
    -- Coverage comes first: an exit tax of 2023, an impossible year of 2023 and a dissolution ended in 2024.
    evalD101Deadline ⟨2023, 1, 1⟩ ⟨2023, 12, 31⟩ false true .continuing = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD101Deadline ⟨2023, 6, 1⟩ ⟨2023, 3, 31⟩ false false .continuing = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalD101Deadline ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ false false (.dissolutionNoLiquidation ⟨2024, 6, 30⟩) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Kernel-checked verification of adjudicated divergences `D13`–`D16` (Arts. 43, 45 & 3% Bonification). -/
theorem adjudications_D13_to_D16 :
    -- D13 + B2: Art. 43(3) unpaid exempt at year-end -> noJan25TaxDeferredToPayment + 2025 interim 10%
    evalDividendWithholding ⟨1000, ⟨2026, 4, 20⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, none,
        some ⟨⟨true, true⟩, ⟨true, true⟩, ⟨15, ⟨2020, 1, 1⟩⟩, false⟩, none⟩ =
      .value .noJan25TaxDeferredToPayment ∧
    evalDividendWithholdingRatePct 2026 (some 2025) = .value 10 ∧
    -- D14 + U15: Art. 45(21^3) 5,000 lei inclusive when held at cutoff + Art. 45(21^1) exact 15/2 = 7.5 months
    evalArt45Para21s3LowValueMonthly (some true) 5000 1200 24 = .value 50 ∧
    imcaAssetRetentionMonths 15 = 15 / 2 ∧
    -- D15 + B6: OUG 8/2026 Art. 7(3) short-circuit + 3% vs >3% gross cancellation boundary
    evalBonus3Pct 2025 (.profitTaxOrImca 100000 20000) ⟨none, none, some false, none⟩ none = .value 0 ∧
    evalBonusPostDecision ⟨2025, .rectifyingReturn, 80000, 82400, 80000, 82400, 2400, none⟩ =
      .value (.keepGranted 2400) ∧
    evalBonusPostDecision ⟨2025, .rectifyingReturn, 80000, 82401, 80000, 82401, 2400, none⟩ =
      .value (.cancelCompletely 2400) ∧
    -- D16 + U1: OMF 5/2026 pct. 8^1(b) FY2024 upward audit keeps bonus if conditionsStillMet = some true
    evalBonusPostDecision ⟨2024, .taxAuditAssessment, 100000, 101000, 100000, 101000, 3000, some true⟩ =
      .value (.keepGranted 3000) ∧
    evalBonusPostDecision ⟨2024, .taxAuditAssessment, 100000, 101000, 100000, 101000, 3000, some false⟩ =
      .value (.cancelCompletely 3000) := by
  decide +kernel

/-- Kernel-checked closure theorem proving ALL 6 blockers (`B1`–`B6`) and ALL 21 bugs (`U1`–`U21`)
    from `audit_lane_l_astra63.md` plus positive/negative controls! -/
theorem check_B1_to_B6_and_U1_to_U21_closed :
    let snap5 : DividendSnapshot := ⟨⟨true, true⟩, ⟨true, true⟩, ⟨5, ⟨2026, 2, 1⟩⟩, false⟩
    let snap10 : DividendSnapshot := ⟨⟨true, true⟩, ⟨true, true⟩, ⟨10, ⟨2026, 2, 1⟩⟩, false⟩
    let snap10Old : DividendSnapshot := ⟨⟨true, true⟩, ⟨true, true⟩, ⟨10, ⟨2025, 1, 1⟩⟩, false⟩
    let rdProj : RdProjectFacts := ⟨.applied, some true, some true, some true, some true, false, 1000⟩
    let h10 : ParticipationHolding := ⟨10, ⟨2024, 1, 1⟩⟩
    let futureSite : ConstructionProject := ⟨⟨⟨2027, 1, 1⟩, ⟨2027, 8, 1⟩⟩, [], false⟩
    -- B1: Art. 43(3)-(4) unpaid at close, paid after close (2027-03-10): 25 Jan 2027 liability stands!
    evalDividendWithholding ⟨1000, ⟨2026, 9, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, some ⟨2027, 3, 10⟩, some snap5, some snap5⟩ =
      .value (.taxDue 16 160 ⟨2027, 1, 25⟩) ∧
    evalDividendWithholding ⟨1000, ⟨2026, 9, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, some ⟨2027, 3, 10⟩, some snap10, some snap10⟩ =
      .value (.taxDueAtCloseWithPaymentRelief 16 160 ⟨2027, 1, 25⟩ .exemptAtPaymentRefundSubjectToPriorPaymentCpf168_170) ∧
    -- B1 control: exempt at close (acquired 2025-01-01) AND still exempt at Mar 10, 2027 payment -> exemptAtPayment;
    -- exempt at close but dropped to 5% before Mar 10, 2027 payment -> due 26 Apr 2027 (25 April is Sunday).
    evalDividendWithholding ⟨1000, ⟨2026, 9, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, some ⟨2027, 3, 10⟩, some snap10Old, some snap10Old⟩ =
      .value .exemptAtPayment ∧
    evalDividendWithholding ⟨1000, ⟨2026, 9, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, some ⟨2027, 3, 10⟩, some snap10Old, some snap5⟩ =
      .value (.taxDue 16 160 ⟨2027, 4, 26⟩) ∧
    -- B2: Modified FY 2025-04-01..2026-03-31 approved & paid Feb 2026 -> 10% (100, NOT 160!);
    -- 2025 interim paid/regularized in 2025 or 2026 -> 10% (NOT 8%!), 2024 interim -> 8%
    evalDividendWithholding ⟨1000, ⟨2026, 2, 2⟩, ⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩, none, some ⟨2026, 2, 5⟩, none, some snap5⟩ =
      .value (.taxDue 10 100 ⟨2026, 3, 25⟩) ∧
    evalDividendWithholdingRatePct 2025 (some 2025) = .value 10 ∧
    evalDividendWithholdingRatePct 2026 (some 2025) = .value 10 ∧
    evalDividendWithholdingRatePct 2025 (some 2024) = .value 8 ∧
    evalDividendWithholdingRatePct 2024 none = .value 8 ∧
    evalDividendWithholdingRatePct 2022 none = .blocked (.beforeCoverage (ymd 2023 1 1)) ∧
    -- A payment in 2024 is before coverage; one on 20 Feb 2025 from a modified FY that began on 1 Jul 2024 is
    -- covered and keeps 8% (OUG 156/2024 LXV(2), (5)), on interim statements of 2024 or otherwise.
    evalDividendWithholding ⟨1000, ⟨2024, 2, 2⟩, ⟨2024, 1, 1⟩, ⟨2024, 12, 31⟩, none, some ⟨2024, 2, 5⟩, none, some snap5⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalDividendWithholding ⟨100000, ⟨2025, 2, 10⟩, ⟨2024, 7, 1⟩, ⟨2025, 6, 30⟩, some 2024, some ⟨2025, 2, 20⟩, none,
        some snap5⟩ = .value (.taxDue 8 8000 ⟨2025, 3, 25⟩) ∧
    evalDividendWithholding ⟨100000, ⟨2025, 2, 10⟩, ⟨2024, 7, 1⟩, ⟨2025, 6, 30⟩, none, some ⟨2025, 2, 20⟩, none,
        some snap5⟩ = .value (.taxDue 8 8000 ⟨2025, 3, 25⟩) ∧
    -- B3: 20,000 casino (0 profit -> 1,000 floor) + 80,000 ordinary (10,000 profit -> 1,600) = 2,600 (NOT 5,000!)
    evalNonprofitArt15 ⟨0, 100000, some 5, 20000, some 10000, some 0⟩ =
      .value ⟨75000, 0, 0, 0, 100000, 80000, 20000, 1600, 1000, 2600⟩ ∧
    -- B4: First modified FY stub (1/12 = 1,000) precedes Art. 41(10^1) Q1 override; stubMonths=3 rejected;
    -- Jan stub (mod FY starting 2026-02-01) is due 25 April 2026 (NOT 25 May!)
    evalPrepayment ⟨2026, 1, .annualWithAnticipated, false, false, some 12000, 0, 0, some 1, some 1000, true, 1⟩ =
      .value 1000 ∧
    evalPrepayment ⟨2026, 1, .annualWithAnticipated, false, false, some 12000, 0, 0, some 1, some 1000, true, 3⟩ =
      .blocked (.conflict 4100 1500) ∧
    evalFirstModFiscalYearStubDue ⟨2026, 2, 1⟩ = .value ⟨2026, 4, 25⟩ ∧
    evalFirstModFiscalYearStubDue ⟨2026, 11, 1⟩ = .value ⟨2027, 1, 25⟩ ∧
    -- B5: EU + DTT PE is out of Art. 40 ring-fencing (losses untouched) and routes cleanly to Art. 31 (70 used, 30 left)
    evalArt40RingFencedRecovery ⟨true, false, true⟩ 2026 100 [⟨2025, 100⟩] =
      .value (.notRingFencedUseArt31 [⟨2025, 100⟩]) ∧
    evalForeignPermanentEstablishmentLoss ⟨true, false, true⟩ 2026 100 [⟨2025, 100⟩] =
      .value (false, 70, [⟨2025, 30⟩]) ∧
    -- B6: Gross 100,000 -> 102,900 (+2.9% <= 3%) with 10,000 redirection keeps 2,700;
    -- without redirection 90,000 -> 92,900 (+3.22% > 3%) cancels; decrease to 99,000 (net 89,000) -> 2,670 & 30 clawback!
    evalBonusPostDecision ⟨2025, .rectifyingReturn, 100000, 102900, 90000, 92900, 2700, none⟩ =
      .value (.keepGranted 2700) ∧
    evalBonusPostDecision ⟨2025, .rectifyingReturn, 90000, 92900, 90000, 92900, 2700, none⟩ =
      .value (.cancelCompletely 2700) ∧
    evalBonusPostDecision ⟨2025, .rectifyingReturn, 100000, 99000, 90000, 89000, 2700, none⟩ =
      .value (.modifyDownward 2670 30) ∧
    -- U1 + V04: Distinguish taxAuditAssessment vs rectifyingReturn (OMF 540/2025 Art. 2 pct. 8(b) resolves FY2024 upward rectification!)
    evalBonusPostDecision ⟨2024, .taxAuditAssessment, 1000, 0, 1000, 0, 30, none⟩ =
      .value (.modifyDownward 0 30) ∧
    evalBonusPostDecision ⟨2025, .taxAuditAssessment, 1000, 0, 1000, 0, 30, none⟩ =
      .value (.modifyDownward 0 30) ∧
    evalBonusPostDecision ⟨2025, .rectifyingReturn, 1000, 0, 1000, 0, 30, none⟩ =
      .value (.cancelCompletely 30) ∧
    evalBonusPostDecision ⟨2024, .rectifyingReturn, 100000, 101000, 100000, 101000, 3000, some true⟩ =
      .value (.keepGranted 3000) ∧
    evalBonusPostDecision ⟨2024, .rectifyingReturn, 100000, 101000, 100000, 101000, 3000, none⟩ =
      .blocked (.missing [.inputFact "inp_conditions_still_met2024" []]) ∧
    -- U2: R&D 10% credit FY>=2026 gate, purpose/relevance check, multi-project + group roll-up spending 120 once
    evalRdAnnualPortfolio 2025 .taxCredit10PctArt20s1 [rdProj] [] (.annualCit 120 0 0 0 0 0) =
      .blocked (.outOfScope 2001) ∧
    evalRdAnnualPortfolio 2026 .taxCredit10PctArt20s1 [rdProj, rdProj] [] (.annualCit 120 0 0 0 0 0) =
      .value ⟨0, true, 200, 120, 80, 4, false⟩ ∧
    evalRdAnnualPortfolio 2026 .taxCredit10PctArt20s1 [rdProj] [100] (.annualCit 120 0 0 0 0 0) =
      .value ⟨0, true, 200, 120, 80, 4, false⟩ ∧
    evalRdProject 2026 .taxCredit10PctArt20s1 { rdProj with relevantToActivity := some false } (.annualCit 120 0 0 0 0 0) =
      .value ⟨0, false, 0, 0, 0, 0, false⟩ ∧
    -- U3: Art. 22^1 checks BOTH ends of 10-year window (2028 start does NOT exempt 2026!)
    evalArt22s1Innovation ⟨2028, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ (some true) (some true) = .value false ∧
    evalArt22s1Innovation ⟨2020, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ (some true) (some true) = .value true ∧
    -- U4: Mandatory year-2 after loss enforced regardless of optedAnnual; Art. 41(11) needs priorExemptionEndedThisYear;
    -- new bank checks current/prior year independently of reorganization
    evalCitSystem .ordinary false true .none false ⟨false, false, false, true, false, none, false, false⟩ =
      .value .annualWithAccountingProfitQ1ToQ3 ∧
    evalCitSystem .ordinary true false .none false ⟨false, false, false, true, true, none, false, false⟩ =
      .blocked (.missing [.inputFact "p_prior_exemption_ended_this_year" []]) ∧
    evalCitSystem .ordinary true false .none false ⟨false, false, false, true, true, some true, false, false⟩ =
      .value .annualWithAnticipated ∧
    evalCitSystem .creditInstitution false false .none false ⟨true, false, true, false, false, none, false, false⟩ =
      .value .annualWithAccountingProfitQ1ToQ3 ∧
    -- U5: Art. 16(5^1)(a) reversion & Art. 16(5^2) pre-micro routed explicitly to 25 March inside evalD101Deadline
    evalD101Deadline ⟨2026, 4, 1⟩ ⟨2026, 12, 31⟩ false false .preMicroFromModifiedFiscalYearArt16_5s2 =
      .value (.dueOnDate ⟨2027, 3, 25⟩) ∧
    evalD101Deadline ⟨2026, 4, 1⟩ ⟨2026, 12, 31⟩ false false .revertToCalendarArt16_5s1_a =
      .value (.dueOnDate ⟨2027, 3, 25⟩) ∧
    -- U6: POEM conflicts on DTT=RO vs ANAF=foreign; requires affirmative ANAF=RO + date for 30-day clock
    evalPoem ⟨some true, some true, some false, some ⟨2026, 1, 1⟩, false, 1⟩ =
      .blocked (.conflict 801 300) ∧
    evalPoem ⟨some true, some true, none, some ⟨2026, 1, 1⟩, false, 1⟩ =
      .value ⟨true, true, none, 45, 1⟩ ∧
    evalPoem ⟨some true, some true, some true, some ⟨2026, 1, 1⟩, false, 1⟩ =
      .value ⟨true, true, some (ymd 2026 1 31), 45, 1⟩ ∧
    -- U7: Ordinary course checked; arm's-length (nonArmsLength = some false) short-circuits unknown exclusivity;
    -- Legea 213/2026 full RO negotiation signed abroad creates PE from 2027-01-01
    evalAgentIndependent ⟨true, some true, some true, none, some false, true, false, false, .inNameOfNonResident, false, false⟩ =
      .value true ∧
    evalAgentIndependent ⟨true, some true, some false, some false, some false, true, false, false, .inNameOfNonResident, false, false⟩ =
      .value false ∧
    evalAgentPermanentEstablishment ⟨2027, 1, 1⟩ ⟨true, some false, none, none, none, false, true, false, .inNameOfNonResident, false, false⟩ =
      .value .dependentAgentAuthorityPermanentEstablishment ∧
    evalAgentPermanentEstablishment ⟨2026, 12, 31⟩ ⟨true, some false, none, none, none, false, true, false, .inNameOfNonResident, false, false⟩ =
      .value .noPermanentEstablishment ∧
    -- U8: Reject invalid month 13 before 2027 gate; bound leap-day / month-end ambiguity to 1-day seam
    evalAgentPermanentEstablishment ⟨2026, 13, 1⟩ ⟨true, some false, none, none, none, false, false, true, .provisionOfServices, false, false⟩ =
      .blocked (.conflict 800 500) ∧
    heldOneYear ⟨2024, 2, 29⟩ ⟨2026, 5, 1⟩ = .value true ∧
    heldOneYear ⟨2024, 2, 29⟩ ⟨2025, 2, 28⟩ = .blocked (.disputed 2301) ∧
    heldOneYear ⟨2024, 2, 29⟩ ⟨2025, 2, 27⟩ = .value false ∧
    -- U9: Art. 23(i) non-DTT seller exclusion applies ONLY to sale/assignment of Romanian participations
    evalArt23NonTaxable (.shareParticipationArt23i .saleOrAssignment .romanianLegalPerson h10 ⟨2026, 1, 1⟩ true) =
      .value false ∧
    evalArt23NonTaxable (.shareParticipationArt23i .saleOrAssignment .foreignWithTreaty h10 ⟨2026, 1, 1⟩ true) =
      .value true ∧
    evalArt23NonTaxable (.shareParticipationArt23i .valuationOrRevaluation .romanianLegalPerson h10 ⟨2026, 1, 1⟩ true) =
      .value true ∧
    -- U10: Art. 24(3) liquidation -> noArt24Relief true (routed to Art. 23(j)); known 5% settles without liquidation fact;
    -- retroactive recomputation tracks originalTaxedFy and completionFy
    evalArt24ParentSub ⟨some true, some true, h10, ⟨2026, 1, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, some true, some false, false, 1⟩ =
      .value (.noArt24Relief true) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨5, ⟨2024, 1, 1⟩⟩, ⟨2026, 1, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, none, some false, false, 1⟩ =
      .value (.noArt24Relief false) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2025, 6, 1⟩⟩, ⟨2026, 1, 1⟩, ⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩, some (⟨2026, 4, 1⟩, ⟨2027, 3, 31⟩), some false, some false, false, 1⟩ =
      .value (.taxedThenRetroExempt 2025 2026) ∧
    -- U11: Art. 29(4)(d),(5) & Art. 45(5) gate contract date, Art. 22 asset eligibility, and non-recognition election
    evalLeasing (.ifrsTransferOrPurchaseOption ⟨2026, 1, 1⟩ false) =
      .value (.ifrsRouOverUnderlyingArt28AndInterest false) ∧
    evalLeasing (.ifrsTransferOrPurchaseOption ⟨2020, 1, 1⟩ true) =
      .blocked (.outOfScope 4505) ∧
    evalLeasing (.ifrsShortTermOrLowValue ⟨2026, 1, 1⟩ false true false) =
      .value .ifrsRouOverLeaseTermAndInterest ∧
    evalLeasing (.ifrsShortTermOrLowValue ⟨2026, 1, 1⟩ true true false) =
      .value .ifrsShortTermLowValueExpensed ∧
    -- U12: Art. 34(1) rejects negative shares and single-party "associations"
    evalAssociationAllocation 100 [-1, 2] = .blocked (.conflict 3400 100) ∧
    evalAssociationAllocation 100 [1] = .blocked (.conflict 3400 100) ∧
    evalAssociationAllocation 100 [1 / 2, 1 / 2] = .value [50, 50] ∧
    -- U13: Art. 40^6(3) rejects imported mismatch on payee role
    evalArt40s6DeductionWithoutInclusion (.payee (some true)) 100 ⟨2026, 1, 1⟩ false false true false =
      .blocked (.conflict 4006 300) ∧
    evalArt40s6DeductionWithoutInclusion .payer 100 ⟨2026, 1, 1⟩ false false true false = .value (100, 0) ∧
    -- U14: Art. 40^7(2) requires ALL 3 cumulative CIV criteria
    evalArt40s7ReverseHybrid (some 60) (some true) ⟨some true, some false, some false⟩ 100 0 =
      .value (true, 100) ∧
    evalArt40s7ReverseHybrid (some 60) (some true) ⟨some true, some true, some true⟩ 100 0 =
      .value (false, 0) ∧
    -- U15: Art. 45(21^1)(c) requires proof (judicial for theft); (21^3) requires cutoff presence; (1) requires <=2005-04-30
    isImcaRecaptureTriggered 60 2 (.stolenReplaced false) = true ∧
    isImcaRecaptureTriggered 60 2 (.stolenReplaced true) = false ∧
    evalArt45Para21s3LowValueMonthly (some false) 3000 1200 12 = .blocked (.outOfScope 452103) ∧
    evalArt45Para21s3LowValueMonthly (some true) 3000 1200 12 = .value 100 ∧
    evalArt45Para1InstalmentExpense (some ⟨2005, 5, 1⟩) 100 20 100 = .blocked (.outOfScope 4501) ∧
    evalArt45Para1InstalmentExpense (some ⟨2005, 4, 30⟩) 100 20 100 = .value 20 ∧
    -- U16: Art. 55(4) 2023 transition -> 2023-03-31; (1) CPF; OUG 8 Art. 10(4) early-2026 re-notification
    evalMicroNoticeDue .year2023Art47_1_Transition = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroNoticeDue (.midYearArt47_1_dOrEBreach 2024) = .value (.fixedDate ⟨2025, 3, 31⟩) ∧
    evalMicroNoticeDue (.entryOption 2024) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalMicroNoticeDue .newlyIncorporatedOrArt52MidYearExit = .value .perFiscalProcedureCodeArt55_1 ∧
    evalMicroNoticeDue (.early2026NoticeBeforeOug8 ⟨2026, 1, 20⟩) =
      .value (.renotificationRequiredOug8Art10_4 ⟨2026, 3, 31⟩) ∧
    evalMicroNoticeDue (.early2026NoticeBeforeOug8 ⟨2024, 1, 20⟩) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- U17 + V03: Art. 56(1)-(4) rejects Q0, preserves pre-cessation quarters, and applies final filing date to cessation quarter!
    evalMicroTaxDueDate 2026 0 false (.liquidation 2026 ⟨2027, 2, 1⟩ ⟨2027, 2, 1⟩) =
      .blocked (.conflict 5600 100) ∧
    evalMicroTaxDueDate 2026 1 false (.liquidation 2026 ⟨2027, 2, 1⟩ ⟨2027, 2, 1⟩) =
      .value ⟨2026, 4, 27⟩ ∧
    evalMicroTaxDueDate 2026 1 false (.liquidation 2026 ⟨2026, 5, 15⟩ ⟨2026, 6, 10⟩) =
      .value ⟨2026, 4, 27⟩ ∧
    evalMicroTaxDueDate 2026 2 false (.liquidation 2026 ⟨2026, 5, 15⟩ ⟨2026, 6, 10⟩) =
      .value ⟨2026, 6, 10⟩ ∧
    -- U18: Opening year keeps normal CIT system; post-opening collapsed period (2026 open -> 2031 close) counts as 1 yr (2027), keeping 2024 loss alive!
    evalCitSystem .ordinary true false .openingYear false ⟨false, false, false, false, false, none, false, false⟩ =
      .value .annualWithAnticipated ∧
    evalCitSystem .ordinary true false .postOpeningCollapsedPeriod false ⟨false, false, false, false, false, none, false, false⟩ =
      .value .liquidationD212 ∧
    evalArt31LossRecoveryInPeriod (.liquidationCollapsed 2026 2031) 100 [⟨2024, 100⟩] =
      .value (70, [⟨2024, 30⟩]) ∧
    -- U19: Art. 41(17^1) exit-tax Q4 schedule yields 25 January 2027
    evalExitTaxQuarterDue ⟨2026, 1, 1⟩ 4 = .value ⟨2027, 1, 25⟩ ∧
    -- U20: Future 2027 site is NO PE in 2026; independently conclusive site is NOT masked by unresolved fixed-place combo
    evalPermanentEstablishmentStatus ⟨⟨2026, 1, 1⟩, false, .noFixedPlace, some futureSite, none, false⟩ = .value .noPermanentEstablishment ∧
    evalPermanentEstablishmentStatus ⟨⟨2027, 8, 2⟩, false, .combination [.purchasingOrInformation, .preparatoryOrAuxiliary] none,
        some futureSite, none, false⟩ = .value .constructionSitePermanentEstablishment ∧
    evalPermanentEstablishmentExists ⟨⟨2027, 8, 2⟩, false, .combination [.purchasingOrInformation, .preparatoryOrAuxiliary] none,
        some futureSite, none, false⟩ = .value true ∧
    -- U21: Zero taxable other income returns 0 tax immediately on none, and rejects inconsistent positive profit!
    evalNonprofitArt15 ⟨100000, 1000, some 5, 0, none, none⟩ =
      .value ⟨75000, 10000, 10000, 1000, 0, 0, 0, 0, 0, 0⟩ ∧
    evalNonprofitArt15 ⟨100000, 1000, some 5, 0, some 100, none⟩ =
      .blocked (.conflict 1500 300) := by
  dsimp only
  repeat (first | apply And.intro | decide +kernel)

/-- Kernel-checked closure theorem proving ALL 3 blockers (`V01`–`V03`) and ALL 8 bugs (`V04`–`V11`)
    from `recheck_lane_l_astra63_v2.md` plus positive/negative controls! -/
theorem recheck_case01_to_case11_closed :
    let stubLoss : PrepaymentFacts :=
      ⟨2026, 1, .annualWithAccountingProfitQ1ToQ3, false, false, some 0, 0, 0, none, some 1000, true, 1⟩
    let newCo : PriorYearFacts := ⟨true, false, false, false, false, none, false, false⟩
    let block10 : DividendSnapshot := ⟨⟨true, true⟩, ⟨true, true⟩, ⟨10, ⟨2026, 2, 1⟩⟩, false⟩
    let latePay : DividendFacts :=
      ⟨1000, ⟨2026, 9, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, none, some ⟨2027, 3, 10⟩, some block10, none⟩
    let euBadAcq : ParentSubsidiaryFacts :=
      ⟨some true, some true, ⟨10, ⟨2027, 1, 1⟩⟩, ⟨2026, 1, 1⟩, ⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, some (⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩), some false, some false, false, 9⟩
    let intermediary : PermanentEstablishmentAgentFacts :=
      ⟨true, some true, none, some true, some true, true, false, false, .inNameOfNonResident, false, false⟩
    let rdProj : RdProjectFacts := ⟨.applied, some true, some true, some true, some true, true, 1000⟩
    -- V01: OMF 987/2026 Annex 1 assessment-covered omitted returns grant 300; uncovered give 0; none blocks; paid/arrears false short-circuits
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨some false, some true, some true, some true⟩ none = .value 300 ∧
    evalBonus3Pct 2025 (.micro [1000, 2000, 3000, 4000]) ⟨some false, some true, some true, some true⟩ none = .value 300 ∧
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨some false, some false, some true, some true⟩ none = .value 0 ∧
    evalBonus3Pct 2025 (.micro [1000, 2000, 3000, 4000]) ⟨some false, some false, some true, some true⟩ none = .value 0 ∧
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨some false, none, some true, some true⟩ none =
      .blocked (.missing [.inputFact "f_conditions_omitted_returns_covered_by_assessment" []]) ∧
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨some true, none, some true, some true⟩ none = .value 300 ∧
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨some false, none, some false, none⟩ none = .value 0 ∧
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨none, none, none, some false⟩ none = .value 0 ∧
    -- V02: Art. 41(15)(b) stub rule applies to BOTH annual advance subregimes before accounting-profit & Q4 branches!
    evalPrepayment stubLoss = .value 0 ∧
    evalPrepayment { stubLoss with stubMonths := 3 } = .blocked (.conflict 4100 1500) ∧
    evalPrepayment { stubLoss with priorYearAnnualCit := some 12000, quarter := 4, stubMonths := 2 } = .value 2000 ∧
    evalPrepayment { stubLoss with system := .annualWithAnticipated } = .value 0 ∧
    -- V03: Art. 56(1)-(4) preserves pre-cessation quarters, routes cessation quarter, rejects post-cessation quarters!
    evalMicroTaxDueDate 2026 1 false (.dissolutionNoLiquidation ⟨2026, 11, 30⟩) = .value ⟨2026, 4, 27⟩ ∧
    evalMicroTaxDueDate 2026 4 false (.dissolutionNoLiquidation ⟨2026, 11, 30⟩) = .value ⟨2026, 11, 30⟩ ∧
    evalMicroTaxDueDate 2026 1 false (.liquidation 2026 ⟨2026, 11, 30⟩ ⟨2026, 12, 15⟩) = .value ⟨2026, 4, 27⟩ ∧
    evalMicroTaxDueDate 2026 4 false (.liquidation 2026 ⟨2026, 11, 30⟩ ⟨2026, 12, 15⟩) = .value ⟨2026, 12, 15⟩ ∧
    evalMicroTaxDueDate 2026 4 false (.dissolutionNoLiquidation ⟨2026, 2, 1⟩) = .blocked (.conflict 5600 300) ∧
    evalMicroTaxDueDate 2026 1 false (.dissolutionNoLiquidation ⟨2026, 2, 1⟩) = .value ⟨2026, 2, 1⟩ ∧
    evalMicroTaxDueDate 2026 1 false (.liquidation 2026 ⟨2027, 1, 20⟩ ⟨2027, 2, 1⟩) = .value ⟨2026, 4, 27⟩ ∧
    evalMicroTaxDueDate 2026 1 false (.liquidation 2026 ⟨2026, 2, 14⟩ ⟨2026, 3, 2⟩) = .value ⟨2026, 3, 2⟩ ∧
    -- V04: OMF 540/2025 Annex 1 Art. 2 pct. 8(b) FY2024 upward rectification
    evalBonusPostDecision ⟨2024, .rectifyingReturn, 1000, 1001, 1000, 1001, 30, some true⟩ =
      .value (.keepGranted 30) ∧
    evalBonusPostDecision ⟨2024, .rectifyingReturn, 1000, 1001, 1000, 1001, 30, some false⟩ =
      .value (.cancelCompletely 30) ∧
    evalBonusPostDecision ⟨2024, .rectifyingReturn, 1000, 1001, 1000, 1001, 30, none⟩ =
      .blocked (.missing [.inputFact "inp_conditions_still_met2024" []]) ∧
    evalBonusPostDecision ⟨2024, .rectifyingReturn, 1000, 0, 1000, 0, 30, none⟩ =
      .value (.cancelCompletely 30) ∧
    -- V05: HG 1/2016 Title II pct. 41(1) newly formed ordinary company uses quarterly actuals; new bank control intact!
    evalCitSystem .ordinary true false .none false newCo = .value .quarterlyActual ∧
    evalCitSystem .creditInstitution false false .none false newCo = .value .annualWithAccountingProfitQ1ToQ3 ∧
    -- V06: Art. 43(3) close obligation preserved independently of missing/later Art. 43(4) payment snapshot!
    evalDividendWithholding latePay =
      .value (.taxDueAtCloseWithPaymentRelief 16 160 ⟨2027, 1, 25⟩ .pendingPaymentSnapshot) ∧
    evalDividendWithholding { latePay with atPayment := some block10 } =
      .value (.taxDueAtCloseWithPaymentRelief 16 160 ⟨2027, 1, 25⟩ .exemptAtPaymentRefundSubjectToPriorPaymentCpf168_170) ∧
    evalDividendWithholding { latePay with paid := none } = .value (.taxDue 16 160 ⟨2027, 1, 25⟩) ∧
    -- V07 + W02 + X01: Art. 24(1)-(2) & Art. 16(6) validate exact completion-FY boundaries against CDate.addYearsBounds acquired 1!
    evalArt24ParentSub euBadAcq = .blocked (.conflict 2400 100) ∧
    evalArt24ParentSub { euBadAcq with holding := ⟨10, ⟨2025, 9, 1⟩⟩, originalTaxedFiscalYearFirst := ⟨2030, 1, 1⟩, originalTaxedFiscalYearLast := ⟨2030, 12, 31⟩, oneYearCompletionFiscalYear := some (⟨2031, 1, 1⟩, ⟨2031, 12, 31⟩) } =
      .blocked (.conflict 2400 100) ∧
    evalArt24ParentSub { euBadAcq with holding := ⟨10, ⟨2025, 9, 1⟩⟩, originalTaxedFiscalYearFirst := ⟨2025, 4, 1⟩, originalTaxedFiscalYearLast := ⟨2026, 3, 31⟩, oneYearCompletionFiscalYear := some (⟨2026, 4, 1⟩, ⟨2027, 3, 31⟩) } =
      .value (.taxedThenRetroExempt 2025 2026) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2025, 9, 1⟩⟩, ⟨2029, 11, 1⟩, ⟨2027, 1, 1⟩, ⟨2029, 11, 30⟩, none, some false, some false, false, 11⟩ =
      .value .exemptImmediate ∧
    -- X01 Row 1: acq 2025-03-31 -> anniv 2026-03-31 inside FY 2025-04-01..2026-03-31 (2025 ok, 2026 conflict)
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2025, 3, 31⟩⟩, ⟨2025, 12, 10⟩, ⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩, some (⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩), some false, some false, false, 12⟩ =
      .value (.taxedThenRetroExempt 2025 2025) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2025, 3, 31⟩⟩, ⟨2025, 12, 10⟩, ⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩, some (⟨2026, 4, 1⟩, ⟨2027, 3, 31⟩), some false, some false, false, 12⟩ =
      .blocked (.conflict 2400 100) ∧
    -- X01 Row 2: acq 2025-04-01 -> anniv 2026-04-01 after close 2026-03-31 (2026 ok, 2025 conflict)
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2025, 4, 1⟩⟩, ⟨2025, 12, 10⟩, ⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩, some (⟨2026, 4, 1⟩, ⟨2027, 3, 31⟩), some false, some false, false, 13⟩ =
      .value (.taxedThenRetroExempt 2025 2026) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2025, 4, 1⟩⟩, ⟨2025, 12, 10⟩, ⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩, some (⟨2025, 4, 1⟩, ⟨2026, 3, 31⟩), some false, some false, false, 13⟩ =
      .blocked (.conflict 2400 100) ∧
    -- X01 Row 3: collapsed liquidation 2027-01-01..2029-11-30, acq & reg 2027-03-01 -> anniv inside 2027..2029 (same period ok, overlapping 2028 conflict)
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2027, 3, 1⟩⟩, ⟨2027, 3, 1⟩, ⟨2027, 1, 1⟩, ⟨2029, 11, 30⟩, some (⟨2027, 1, 1⟩, ⟨2029, 11, 30⟩), some false, some false, false, 14⟩ =
      .value (.taxedThenRetroExempt 2027 2027) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2027, 3, 1⟩⟩, ⟨2027, 3, 1⟩, ⟨2027, 1, 1⟩, ⟨2029, 11, 30⟩, some (⟨2028, 1, 1⟩, ⟨2028, 12, 31⟩), some false, some false, false, 14⟩ =
      .blocked (.conflict 2400 100) ∧
    -- X01 Row 4: leap-day straddle (acq 2024-02-29, bounds 2025-02-28..2025-03-01 across close 2025-02-28) -> .disputed 2301!
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2024, 2, 29⟩⟩, ⟨2024, 12, 10⟩, ⟨2024, 3, 1⟩, ⟨2025, 2, 28⟩, some (⟨2024, 3, 1⟩, ⟨2025, 2, 28⟩), some false, some false, false, 15⟩ =
      .blocked (.disputed 2301) ∧
    evalArt24ParentSub ⟨some true, some true, ⟨10, ⟨2024, 2, 29⟩⟩, ⟨2024, 12, 10⟩, ⟨2024, 3, 1⟩, ⟨2025, 2, 28⟩, some (⟨2025, 3, 1⟩, ⟨2026, 2, 28⟩), some false, some false, false, 15⟩ =
      .blocked (.disputed 2301) ∧
    -- W01: known assessment coverage resolves lit. a) even when allVectorReturnsFiled = none!
    evalBonus3Pct 2025 (.profitTaxOrImca 10000 0) ⟨none, some true, some true, some true⟩ none = .value 300 ∧
    -- W03: evalQuarterPaymentDue takes Art41PaymentSystem so Q4 is scheduled ONLY under .annualWithAnticipated!
    evalQuarterPaymentDue ⟨2026, 1, 1⟩ 4 .annualWithAnticipated = some ⟨2026, 12, 25⟩ ∧
    evalQuarterPaymentDue ⟨2026, 4, 1⟩ 4 .annualWithAnticipated = some ⟨2027, 3, 25⟩ ∧
    evalQuarterPaymentDue ⟨2026, 1, 1⟩ 4 .annualWithAccountingProfitQ1ToQ3 = none ∧
    evalQuarterPaymentDue ⟨2026, 4, 1⟩ 4 .annualWithAccountingProfitQ1ToQ3 = none ∧
    evalQuarterPaymentDue ⟨2026, 1, 1⟩ 4 .quarterlyActual = none ∧
    evalQuarterPaymentDue ⟨2026, 2, 1⟩ 1 .annualWithAccountingProfitQ1ToQ3 = some ⟨2026, 5, 25⟩ ∧
    -- V08: Art. 8(6) sentence 2 adverse conjunction short-circuits unknown inOrdinaryCourseOfBusiness!
    evalAgentIndependent intermediary = .value false ∧
    evalAgentPermanentEstablishment ⟨2027, 1, 1⟩ intermediary = .value .dependentAgentAuthorityPermanentEstablishment ∧
    -- V09: Art. 40^7(1)-(2) short-circuits on <50% OR negative jurisdictional treatment without unrelated facts!
    evalArt40s7ReverseHybrid (some 49) (some true) ⟨none, none, none⟩ 100 0 = .value (false, 0) ∧
    evalArt40s7ReverseHybrid none (some false) ⟨some false, none, none⟩ 100 0 = .value (false, 0) ∧
    -- V10: Arts. 16(4),(6), 41(16)-(17), 56(3) reject impossible final dates preceding the taxable period / closure!
    evalD101Deadline ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ false false (.liquidation ⟨2025, 3, 1⟩) =
      .blocked (.conflict 4100 1600) ∧
    evalD101Deadline ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ false false (.dissolutionNoLiquidation ⟨2025, 6, 30⟩) =
      .blocked (.conflict 4100 1600) ∧
    evalMicroTaxDueDate 2026 1 false (.liquidation 2026 ⟨2026, 2, 1⟩ ⟨2025, 12, 31⟩) =
      .blocked (.conflict 5600 300) ∧
    -- V11: Arts. 20^1(4)(b),(10), 42^5(1) mixed group R&D elections (own Art. 20 + other member Art. 20^1) work; same-taxpayer mix rejected!
    evalRdAnnualPortfolio 2026 .extraDeduction50PctArt20 [rdProj] [100] (.annualImca 150 0 0 80) =
      .value ⟨500, true, 100, 70, 30, 4, false⟩ ∧
    evalRdAnnualPortfolio 2026 .bothArt20AndArt20s1 [rdProj] [] (.annualImca 150 0 0 80) =
      .blocked (.conflict 2001 100) := by
  dsimp only
  repeat (first | apply And.intro | decide +kernel)

/-- **Full Merged-Estate Audit Closure (`BUG 2` & `BUG 3` — `Art. 31(1),(6)-(8)`)**:
    - `BUG 2`: `evalArt31LossRecovery` and `evalArt31LossRecoveryInPeriod` answer a recovery year before
      2025 with `beforeCoverage`, also when the vintages are unsorted (matching
      `CitIntlPillar2.recoverLosses`), and so does `evalArt40RingFencedRecovery`; a liquidation
      period is answered by the law of its closure year;
    - `BUG 3`: negative loss vintages block with `.blocked (.conflict 3101 3107)` in both period modes,
      while zero-amount vintages still succeed. -/
theorem merged_bug2_bug3_art31_closed :
    evalArt31LossRecovery 2023 1000 [⟨2022, 500⟩] = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt31LossRecoveryInPeriod (.liquidationCollapsed 2022 2023) 1000 [⟨2021, 500⟩] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt31LossRecoveryInPeriod (.liquidationCollapsed 2023 2025) 1000 [⟨2022, 500⟩] =
      .value (500, [⟨2022, 0⟩]) ∧
    evalArt31LossRecovery 2024 1000 [⟨2023, 500⟩, ⟨2022, 500⟩] = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt31LossRecovery 2025 1000 [⟨2022, 500⟩] = .value (500, [⟨2022, 0⟩]) ∧
    evalArt40RingFencedRecovery ⟨false, false, false⟩ 2023 100 [⟨2020, 100⟩] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt40RingFencedRecovery ⟨false, false, false⟩ 2025 100000 [⟨2024, 100000⟩] =
      .value (.ringFenced 70000 0 [⟨2024, 30000⟩]) ∧
    evalArt31LossRecovery 2026 1000 [⟨2025, -1⟩] = .blocked (.conflict 3101 3107) ∧
    evalArt31LossRecovery 2026 1000 [⟨2025, -1⟩, ⟨2025, 200⟩] = .blocked (.conflict 3101 3107) ∧
    evalArt31LossRecoveryInPeriod (.liquidationCollapsed 2026 2031) 100 [⟨2024, -1⟩] =
      .blocked (.conflict 3101 3107) ∧
    evalArt31LossRecovery 2026 1000 [⟨2025, 0⟩] = .value (0, [⟨2025, 0⟩]) := by
  repeat (first | constructor | decide +kernel)

/-- **Full Merged-Estate Audit V2 Closure (`t6b` V2 BUG — `Art. 40` negative loss validation)**:
    - Ring-fenced `evalArt40RingFencedRecovery` / `evalForeignPermanentEstablishmentLoss` reject negative loss vintages
      before FIFO with `.blocked (.conflict 4000 101)`;
    - Non-negative (including zero-amount) vintages recover cleanly under Art. 40's 5-year rule;
    - A 2023 recovery is before coverage. -/
theorem merged_case2_art40_negative_loss_closed :
    evalForeignPermanentEstablishmentLoss ⟨false, false, false⟩ 2026 1000 [⟨2024, -1⟩, ⟨2025, 200⟩] =
      .blocked (.conflict 4000 101) ∧
    evalArt40RingFencedRecovery ⟨false, false, false⟩ 2026 1000 [⟨2024, -1⟩, ⟨2025, 200⟩] =
      .blocked (.conflict 4000 101) ∧
    evalForeignPermanentEstablishmentLoss ⟨false, false, false⟩ 2026 1000 [⟨2024, 0⟩, ⟨2025, 200⟩] =
      .value (true, 200, [⟨2024, 0⟩, ⟨2025, 0⟩]) ∧
    evalForeignPermanentEstablishmentLoss ⟨false, false, false⟩ 2023 1000 [⟨2020, 300⟩, ⟨2022, 200⟩] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  repeat (first | constructor | decide +kernel)

/-- A permanent establishment as of a day in 2024, and a hybrid payment made in 2024, are before coverage,
    whatever the other facts say; a notice or a return due in 2025 for a 2024 event is covered. -/
theorem profit_tax_dates_before_coverage :
    evalAgentPermanentEstablishment ⟨2024, 6, 1⟩ ⟨true, some false, none, none, none, true, false, false, .provisionOfServices, false, false⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalPermanentEstablishmentStatus ⟨⟨2024, 6, 1⟩, false, .businessPlace, none, none, false⟩ = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt40s6DeductionWithoutInclusion .payer 100 ⟨2024, 12, 31⟩ false false true false = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt40s6DeductionWithoutInclusion .payer 100 ⟨2025, 1, 1⟩ false false true false = .value (100, 0) := by
  decide +kernel

/-- Cross-route consistency for `Art. 45(5)`: on every day in `2020-12-24 .. 2020-12-31`,
    all three IFRS branches of `CitResidual.evalLeasing` block with `.disputed 4505`
    and `Art45.evalArt45IfrsLeasingCutoff` returns `.disputedLaw296EffectiveDateWindow2020Dec24To31`. -/
theorem art45_5_cross_route_dispute_aligned (d : Nat) (hd1 : 24 ≤ d) (hd2 : d ≤ 31)
    (q22 b1 b2 b3 : Bool) :
    let dt : Core.Date := ⟨2020, 12, d⟩
    evalLeasing (.ifrsTransferOrPurchaseOption dt q22) = .blocked (.disputed 4505) ∧
    evalLeasing (.ifrsNonTransfer dt b1 b2) = .blocked (.disputed 4505) ∧
    evalLeasing (.ifrsShortTermOrLowValue dt b1 b2 b3) = .blocked (.disputed 4505) ∧
    (RoFiscal.Articles.Art45.evalArt45IfrsLeasingCutoff ⟨some true, dt.serial, none⟩).status =
      .disputedLaw296EffectiveDateWindow2020Dec24To31 := by
  have hcases : d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 30 ∨ d = 31 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases q22 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Cross-route parity between `Art8.evalArt8ConstructionSitePermanentEstablishment` and
    `CitResidual.evalConstructionPermanentEstablishment` / `evalConstructionPermanentEstablishmentAsOf` on 6-month anniversary,
    missing-target-day month-end +1, and elapsed vs future overlap cases. -/
theorem citResidual_art8_construction_parity :
    let mkC (s e : Core.Date) (links : List DateSpan) (asOf : Option Core.Date := none) :=
      RoFiscal.Articles.Art8.evalArt8ConstructionSitePermanentEstablishment {
        taxpayerKind := .legalEntity, activityKind := .constructionSite, excludedByArt8s4 := false,
        startDateEvidence := .contractStartDate, mainStartDate := some s, mainEndDate := some e,
        linkedContracts := links, asOfDate := asOf
      }
    -- Exact 6-month anniversary boundary disputed on both routes
    (mkC ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ []).status = .disputedSixMonthAnniversaryBoundary ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2026, 1, 15⟩, ⟨2026, 7, 15⟩⟩, [], false⟩ = .blocked (.disputed 80301) ∧
    evalConstructionPermanentEstablishmentAsOf ⟨2026, 7, 15⟩ ⟨⟨⟨2026, 1, 15⟩, ⟨2026, 7, 14⟩⟩, [⟨⟨2026, 7, 15⟩, ⟨2026, 7, 15⟩⟩], false⟩ = .blocked (.disputed 80301) ∧
    -- Missing-target-day anniversary +1 parity
    (mkC ⟨2025, 8, 31⟩ ⟨2026, 2, 27⟩ []).permanentEstablishmentExists = some false ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2025, 8, 31⟩, ⟨2026, 2, 27⟩⟩, [], false⟩ = .value false ∧
    (mkC ⟨2025, 8, 31⟩ ⟨2026, 2, 28⟩ []).status = .disputedMissingTargetDayMonthEndBoundary ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2025, 8, 31⟩, ⟨2026, 2, 28⟩⟩, [], false⟩ = .blocked (.disputed 80301) ∧
    (mkC ⟨2025, 8, 31⟩ ⟨2026, 3, 1⟩ []).permanentEstablishmentExists = some true ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2025, 8, 31⟩, ⟨2026, 3, 1⟩⟩, [], false⟩ = .value true ∧
    (mkC ⟨2027, 8, 31⟩ ⟨2028, 3, 1⟩ []).permanentEstablishmentExists = some true ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2027, 8, 31⟩, ⟨2028, 3, 1⟩⟩, [], false⟩ = .value true ∧
    (mkC ⟨2026, 3, 31⟩ ⟨2026, 10, 1⟩ []).permanentEstablishmentExists = some true ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2026, 3, 31⟩, ⟨2026, 10, 1⟩⟩, [], false⟩ = .value true ∧
    (mkC ⟨2025, 8, 31⟩ ⟨2026, 6, 17⟩ [] (some ⟨2026, 3, 1⟩)).permanentEstablishmentExists = some true ∧
    evalConstructionPermanentEstablishmentAsOf ⟨2026, 3, 1⟩ ⟨⟨⟨2025, 8, 31⟩, ⟨2026, 6, 17⟩⟩, [], false⟩ = .value true ∧
    (mkC ⟨2025, 8, 31⟩ ⟨2026, 2, 28⟩ [⟨⟨2026, 3, 1⟩, ⟨2026, 3, 1⟩⟩]).permanentEstablishmentExists = some true ∧
    evalConstructionPermanentEstablishment ⟨⟨⟨2025, 8, 31⟩, ⟨2026, 2, 28⟩⟩, [⟨⟨2026, 3, 1⟩, ⟨2026, 3, 1⟩⟩], false⟩ = .value true ∧
    -- Future-only vs elapsed overlap parity
    (mkC ⟨2026, 1, 1⟩ ⟨2026, 7, 2⟩ [⟨⟨2026, 8, 1⟩, ⟨2026, 8, 10⟩⟩, ⟨⟨2026, 8, 4⟩, ⟨2026, 8, 11⟩⟩] (some ⟨2026, 7, 2⟩)).permanentEstablishmentExists = some true ∧
    evalConstructionPermanentEstablishmentAsOf ⟨2026, 7, 2⟩ ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 7, 2⟩⟩, [⟨⟨2026, 8, 1⟩, ⟨2026, 8, 10⟩⟩, ⟨⟨2026, 8, 4⟩, ⟨2026, 8, 11⟩⟩], false⟩ = .value true ∧
    (mkC ⟨2026, 7, 1⟩ ⟨2027, 3, 30⟩ [⟨⟨2026, 7, 10⟩, ⟨2026, 7, 15⟩⟩] (some ⟨2026, 5, 1⟩)).status = .noPermanentEstablishmentNotYetStartedAsOfDate ∧
    evalConstructionPermanentEstablishmentAsOf ⟨2026, 5, 1⟩ ⟨⟨⟨2026, 7, 1⟩, ⟨2027, 3, 30⟩⟩, [⟨⟨2026, 7, 10⟩, ⟨2026, 7, 15⟩⟩], false⟩ = .value false ∧
    (mkC ⟨2026, 1, 1⟩ ⟨2026, 7, 2⟩ [⟨⟨2026, 7, 1⟩, ⟨2026, 7, 10⟩⟩] (some ⟨2026, 7, 2⟩)).status = .unresolvedOverlappingContractSpans ∧
    evalConstructionPermanentEstablishmentAsOf ⟨2026, 7, 2⟩ ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 7, 2⟩⟩, [⟨⟨2026, 7, 1⟩, ⟨2026, 7, 10⟩⟩], false⟩ = .blocked (.disputed 80301) := by
  decide +kernel

/-! ## 8. Combined Calculations (`Art. 41/42` Prepayment + D101 & `OUG 8/2026` 3% Bonus) -/

/-- Input record combining `Art. 41` quarterly prepayment and `Art. 42` annual D101 deadline (zero defaults). -/
structure CitPrepaymentAndD101Facts where
  prepayment : PrepaymentFacts
  fiscalYearFirst : Core.Date
  fiscalYearLast : Core.Date
  isExitTaxOnly : Bool
  yearEnding : CitYearEnding
deriving DecidableEq, Repr

/-- Certified output combining `Art. 41` quarterly prepayment due and `Art. 42` annual D101 deadline status,
    preserving an independently known D101 deadline (or prepayment) when the other limb is blocked. -/
structure CitPrepaymentAndD101Result where
  prepaymentDue : Option Rat
  prepaymentBlocker : Option Blocker
  d101Status : Option D101Status
  d101Blocker : Option Blocker
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Combined `Art. 41` quarterly prepayment and `Art. 42` annual D101 deadline calculation.
    OUG 153/2020 Art. I scope selects the Q1 base under Art. 45(8) and the annual deadline under
    Art. I(13)(a). Each component retains its own coverage. Equity relief amounts are outside this calculation. -/
def evalCitPrepaymentAndD101 (f : CitPrepaymentAndD101Facts) : Verdict CitPrepaymentAndD101Result :=
  if f.fiscalYearFirst.year != (f.prepayment.fiscalYearStartYear : Int) then
    .blocked (.conflict 4100 4200)
  else
    let prepV := evalPrepayment f.prepayment
    let d101V := evalD101Deadline f.fiscalYearFirst f.fiscalYearLast f.prepayment.appliesOug153_2020
      f.isExitTaxOnly f.yearEnding
    let blockerMissing : Blocker → List FactKey
      | .missing ks => ks
      | _ => []
    match prepV, d101V with
    | .value p, .value d =>
        .value { prepaymentDue := some p, prepaymentBlocker := none, d101Status := some d, d101Blocker := none, missingFacts := [] }
    | .blocked pb, .value d =>
        .value { prepaymentDue := none, prepaymentBlocker := some pb, d101Status := some d, d101Blocker := none, missingFacts := blockerMissing pb }
    | .value p, .blocked db =>
        .value { prepaymentDue := some p, prepaymentBlocker := none, d101Status := none, d101Blocker := some db, missingFacts := blockerMissing db }
    | .blocked pb, .blocked _ =>
        .blocked pb
    | _, _ =>
        Core.Verdict.bind prepV fun p =>
          Core.Verdict.bind d101V fun d =>
            .value { prepaymentDue := some p, prepaymentBlocker := none, d101Status := some d, d101Blocker := none, missingFacts := [] }

/-- Input record for the unified `3%` compliance bonus calculation (`OUG 8/2026 Art. 7` / `OUG 107/2024 Art. XVII`). -/
structure ComplianceBonus3PctFacts where
  fiscalYearStartYear : Nat
  payer : BonusPayerProfile
  conditions : BonusEligibilityConditions
deriving DecidableEq, Repr

/-- Tri-state conjunction of `BonusEligibilityConditions` for prior-year (`2024`) compliance evaluation. -/
private def priorYearComplianceMet (c : BonusEligibilityConditions) : Option Bool :=
  let filingOk : Option Bool :=
    match c.allVectorReturnsFiled, c.omittedReturnsCoveredByAssessment with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  if filingOk == some false || c.paidInFullOnTime == some false || c.noOtherArrearsAtDeadline == some false then
    some false
  else if filingOk == some true && c.paidInFullOnTime == some true && c.noOtherArrearsAtDeadline == some true then
    some true
  else
    none

/-- Single-record `3%` compliance bonus calculation deriving the tri-state `2024` compliance limb inside Lean
    before delegating to `evalBonus3Pct`. -/
def evalComplianceBonus3Pct (f : ComplianceBonus3PctFacts) : Verdict Rat :=
  evalBonus3Pct f.fiscalYearStartYear f.payer f.conditions (priorYearComplianceMet f.conditions)

theorem citResidual_combined_wrappers_sanity :
    evalCitPrepaymentAndD101 {
      prepayment := {
        fiscalYearStartYear := 2026, quarter := 2, system := .annualWithAnticipated,
        appliesOug153_2020 := false, usesIfrsArt41_9 := false,
        priorYearAnnualCit := some 40000, priorYearArt21IfrsImpact := 0,
        priorYearExpiredExemptCit := 0, cpiFactor := some (105 / 100),
        periodAccountingProfit := none, isFirstModFiscalYearStubQuarter := false, stubMonths := 0 }
      fiscalYearFirst := ⟨2026, 1, 1⟩
      fiscalYearLast := ⟨2026, 12, 31⟩
      isExitTaxOnly := false
      yearEnding := .continuing
    } = .value {
      prepaymentDue := some 10500, prepaymentBlocker := none,
      d101Status := some (.dueOnDate ⟨2027, 6, 25⟩), d101Blocker := none } ∧
    evalComplianceBonus3Pct {
      fiscalYearStartYear := 2025
      payer := .profitTaxOrImca 100000 0
      conditions := {
        allVectorReturnsFiled := some true, omittedReturnsCoveredByAssessment := none,
        paidInFullOnTime := some true, noOtherArrearsAtDeadline := some true }
    } = .value 3000 ∧
    evalComplianceBonus3Pct {
      fiscalYearStartYear := 2024
      payer := .profitTaxOrImca 100000 0
      conditions := {
        allVectorReturnsFiled := some true, omittedReturnsCoveredByAssessment := none,
        paidInFullOnTime := some true, noOtherArrearsAtDeadline := none }
    } = .blocked (.missing [.inputFact "f_conditions_no_other_arrears_at_deadline" []]) := by
  decide +kernel

/-- Regression (`Art. 41(8),(10^1)`, `Art. 42(1)`):
    - FY 2025 Q1 anticipated prepayment without prior-year CIT/CPI preserves D101 deadline `2026-03-25`;
    - FY 2024 preserves the independently known D101 deadline `2025-03-25` alongside `prepaymentBlocker = beforeCoverage`;
    - FY 2023 blocks both limbs with `beforeCoverage`;
    - OUG 153/2020 scope preserves the June deadline even without Q1 accounting profit evidence. -/
theorem citPrepaymentAndD101_preserves_independent_results :
    let fy2025Q1 : CitPrepaymentAndD101Facts := {
      prepayment := {
        fiscalYearStartYear := 2025, quarter := 1, system := .annualWithAnticipated,
        appliesOug153_2020 := false, usesIfrsArt41_9 := false,
        priorYearAnnualCit := none, priorYearArt21IfrsImpact := 0,
        priorYearExpiredExemptCit := 0, cpiFactor := none,
        periodAccountingProfit := some 100000, isFirstModFiscalYearStubQuarter := false, stubMonths := 0 }
      fiscalYearFirst := ⟨2025, 1, 1⟩
      fiscalYearLast := ⟨2025, 12, 31⟩
      isExitTaxOnly := false
      yearEnding := .continuing
    }
    let fy2024 : CitPrepaymentAndD101Facts := {
      fy2025Q1 with
      prepayment := { fy2025Q1.prepayment with fiscalYearStartYear := 2024 }
      fiscalYearFirst := ⟨2024, 1, 1⟩
      fiscalYearLast := ⟨2024, 12, 31⟩
    }
    let fy2023 : CitPrepaymentAndD101Facts := {
      fy2025Q1 with
      prepayment := { fy2025Q1.prepayment with fiscalYearStartYear := 2023 }
      fiscalYearFirst := ⟨2023, 1, 1⟩
      fiscalYearLast := ⟨2023, 12, 31⟩
    }
    evalCitPrepaymentAndD101 fy2025Q1 = .value {
      prepaymentDue := none
      prepaymentBlocker := some (.missing [.inputFact "f_prepayment_prior_year_annual_cit_lei" [], .inputFact "f_prepayment_cpi_factor" []])
      d101Status := some (.dueOnDate ⟨2026, 3, 25⟩)
      d101Blocker := none
      missingFacts := [.inputFact "f_prepayment_prior_year_annual_cit_lei" [], .inputFact "f_prepayment_cpi_factor" []] } ∧
    evalCitPrepaymentAndD101 fy2024 = .value {
      prepaymentDue := none
      prepaymentBlocker := some (.beforeCoverage (ymd 2025 1 1))
      d101Status := some (.dueOnDate ⟨2025, 3, 25⟩)
      d101Blocker := none
      missingFacts := [] } ∧
    evalCitPrepaymentAndD101 fy2023 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalCitPrepaymentAndD101 { fy2025Q1 with
      prepayment := { fy2025Q1.prepayment with appliesOug153_2020 := true } } =
      .value { prepaymentDue := some 16000, prepaymentBlocker := none,
               d101Status := some (.dueOnDate ⟨2026, 6, 25⟩), d101Blocker := none } ∧
    evalCitPrepaymentAndD101 { fy2025Q1 with
      prepayment := { fy2025Q1.prepayment with appliesOug153_2020 := true, periodAccountingProfit := none } } =
      .value { prepaymentDue := none,
               prepaymentBlocker := some (.missing [.inputFact "f_prepayment_period_accounting_profit_lei" []]),
               d101Status := some (.dueOnDate ⟨2026, 6, 25⟩), d101Blocker := none,
               missingFacts := [.inputFact "f_prepayment_period_accounting_profit_lei" []] } := by
  decide +kernel

theorem cit_residual_missing_facts_examples :
    evalFxToRon .transactionDateBnrRate 100 none =
      .blocked (.missing [.inputFact "bnr_rate" []]) ∧
    evalFxToRon .foreignBooksAverageRate 100 (some 5) = .value 500 ∧
    evalPoem ⟨none, none, none, none, false, 1⟩ =
      .blocked (.missing [.inputFact "inp_dual_resident_under_treaty" []]) ∧
    evalInKind none none =
      .blocked (.missing [.inputFact "quantity" [], .inputFact "market_price_lei" []]) ∧
    evalArt22s1Innovation ⟨2026, 1, 1⟩ ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ none none =
      .blocked (.missing [.inputFact "exclusive" [], .inputFact "state_aid_ok" []]) ∧
    evalArt25Shareholder ⟨.unknown, none, none⟩ =
      .value .needsEvidence ∧
    evalArt25Shareholder ⟨.ownerBenefit, none, some true⟩ =
      .blocked (.missing [.inputFact "f_goods_or_services_received" []]) ∧
    evalArt25Shareholder ⟨.ownerBenefit, none, none⟩ =
      .blocked (.missing [.inputFact "f_goods_or_services_received" [], .inputFact "f_at_market_price" []]) ∧
    evalArt40s7ReverseHybrid none none ⟨none, none, none⟩ 100 0 =
      .blocked (.missing [.inputFact "associated_nonres_pct" [], .inputFact "jurisdiction_treats_as_taxpayer" []]) ∧
    evalArt40s7ReverseHybrid (some 60) (some true) ⟨some true, none, none⟩ 100 0 =
      .blocked (.missing [.inputFact "civ_diversified_portfolio" [], .inputFact "civ_investor_protection_regulated" []]) ∧
    evalArt45Para1InstalmentExpense none 100 20 100 =
      .blocked (.missing [.inputFact "election_date" []]) ∧
    evalArt45Para21s3LowValueMonthly none 3000 1200 12 =
      .blocked (.missing [.inputFact "held_at_cutoff2025_or_mod_fiscal_year2026" []]) := by
  decide +kernel

end RoFiscal.Articles.CitResidual
