-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Tier 3 Lane L (Title I General Rules, Title II CIT Residual, Title III Micro Residual, and 3% Bonification).
-- ABOUTME: Covers Arts. 8-12, 13-46 residual, 55-56, Legea 213/2026, OUG 8/2026 Art. 7, and OMF 987/2026 / 540/2025 / 5/2026 in core Lean 4.36.0.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T01
import RoFiscal.Generated.CF.T02
import RoFiscal.Generated.CF.T03
import RoFiscal.Generated.CF.T04
import RoFiscal.BatchC.Provenance

namespace RoFiscal.L2.CitResidual_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests)

Every active Fiscal Code node across all 31 articles in Lane L is pinned below and
kernel-verified fresh against `T01.tree` (23 nodes, Titlul I), `T02.tree` (142 nodes, Titlul II), and
`T04.tree` (14 nodes, Titlul III; note `T03.tree` is Titlul II^1 Arts. 46^1-46^2) for a total of 179 active statutory nodes:
- Title I (`T01`): `Art. 8`, `Art. 8^1`, `Art. 9`, `Art. 10`, `Art. 12`
- Title II (`T02`): `Art. 13`, `Art. 15`, `Art. 16`, `Art. 19`, `Art. 20`, `Art. 20^1`,
  `Art. 21`, `Art. 22^1`, `Art. 23`, `Art. 24`, `Art. 29`, `Art. 30`, `Art. 31`, `Art. 34`,
  `Art. 40`, `Art. 40^6`, `Art. 40^7`, `Art. 40^8`, `Art. 41`, `Art. 42`, `Art. 43`,
  `Art. 44`, `Art. 45`, `Art. 46`
- Title III (`T04`): `Art. 55`, `Art. 56`

Companion acts verified via `RoFiscal.BatchC.Provenance`:
- `Legea 213/2026` (MO 945 / 12.11.2026): Art. 8(5)(a) dependent-agent rewrite effective `2027-01-01`
- `OMF 987/2026` (MO 678 / 17.08.2026): FY2025 3% compliance bonification procedure (`OUG 8/2026 Art. 7`)
- `OMF 540/2025` (MO 331 / 14.04.2025): FY2024 3% compliance bonification procedure (`OUG 107/2024 Art. XVII`)
- `OMF 5/2026` (MO 37 / 19.01.2026): audit modification & cancellation amendment (`pct. 8^1`) to `OMF 540/2025`
- `OUG 8/2026` (MO 147 / 25.02.2026): pinned raw PDF SHA-256 digest below (`Art. 6` & `Art. 7`).
-/

/-- Raw SHA-256 digest of `data/raw/batch_a/oug_8_2026.pdf` (OUG 8/2026, MO 147 / 25.02.2026). -/
def oug8_2026_pdf_sha256 : Nat :=
  0x0bc0a3da81524f9edb91e645108b24ac475b46b4ac1a3b0ddedf7576a09d223e

/-- Exact active statutory nodes for Lane L (179 nodes: 23 in T01 + 142 in T02 + 14 in T03). -/
def citResidual_specA_cites : List Cite := [
  -- Titlul I — Art. 8
  { art :=  800, para :=  100, textSha := 0x483469b6b742ff9abf8a5e5bf0a930bca0913e064e3e43c8af03ab15a5e98201 }, -- Art. 8(1)
  { art :=  800, para :=  200, textSha := 0xede271c06fedb1cee635c209e9aceff55fd412bc4523d70e5914634642fbf0f9 }, -- Art. 8(2)
  { art :=  800, para :=  300, textSha := 0x5ea554361a86ab9804702e7f40da7c4993203f4def13f23c84ad52509513fa3f }, -- Art. 8(3)
  { art :=  800, para :=  400, textSha := 0xa0d6a8c92760dac7d45276a23156ee996b29bd8e19eb84af31f7f0d0a1306cca }, -- Art. 8(4)
  { art :=  800, para :=  500, textSha := 0x16efb80bbbab73563eee150665a6ff5a3387a35d70d89291685599c2d1d66a55 }, -- Art. 8(5)
  { art :=  800, para :=  600, textSha := 0xc1322fbc0ee7a578d443223b7485b018ba3529daa24b8b2823330ad959b9ac3a }, -- Art. 8(6)
  { art :=  800, para :=  700, textSha := 0x0e262d4065e88a75d3a54e8e909a4d631de68e3088d5acabf533d87bd5e8ad18 }, -- Art. 8(7)
  { art :=  800, para :=  800, textSha := 0xa641c8d2dc3f528beb9a4c627155115c326c0d2e237ebd7bddb5404850f2ca35 }, -- Art. 8(8)
  { art :=  800, para :=  900, textSha := 0xacd50c9b8ade21f444d5456458d7b48b706be830cba2618ea342acfb301d98f3 }, -- Art. 8(9)
  -- Titlul I — Art. 8^1
  { art :=  801, para :=  100, textSha := 0xc3fe275aa802c2bce6481ae284a3819dd91f989054fe79dd28eb3953daa00e0e }, -- Art. 8^1(1)
  { art :=  801, para :=  200, textSha := 0x2cf475626d1792df35af87ddd51a15951d7e3353a3d3c42b3d47d7a3b73bb3c1 }, -- Art. 8^1(2)
  { art :=  801, para :=  300, textSha := 0x66ac5228ebc2ecfe3f09b88112635ac1f7e69b417d0c0d5078d3e63fd3e41245 }, -- Art. 8^1(3)
  { art :=  801, para :=  400, textSha := 0x2ec07a6d88f0f846438b51ca859bfafecd65b0c44706bdff286c18c0de7ef993 }, -- Art. 8^1(4)
  { art :=  801, para :=  500, textSha := 0xf5f563e030597b14fc9b97ab446b377de5cb1f562025140277e2b87d332b383a }, -- Art. 8^1(5)
  { art :=  801, para :=  600, textSha := 0x5e6098b3c14ceedd271c47c8c93caf9d6950fe0023aecbebbe7a798b087466e7 }, -- Art. 8^1(6)
  { art :=  801, para :=  700, textSha := 0x7c331402fbc4cde512bd1ae29d8fed63bfaf1b76d570cfa7e53b5f3970e9b278 }, -- Art. 8^1(7)
  -- Titlul I — Art. 9
  { art :=  900, para :=  100, textSha := 0x1d3e444733655192e685890c2c2624225075f96dba161df663fa6eb263932d79 }, -- Art. 9(1)
  { art :=  900, para :=  200, textSha := 0x845f91eb76e1da5d700262d7edfca5c79679250d4440f59e3f4784f248da3fbd }, -- Art. 9(2)
  { art :=  900, para :=  300, textSha := 0x59f71bff25d19992ce6d8c09541d0f529921cee76a544dd1fe16aba6966e776d }, -- Art. 9(3)
  { art :=  900, para :=  400, textSha := 0xa2505d0eddd5f9bf8f8d69b1779e10d0e1b5d84ed6b303a4273025895cc2d53a }, -- Art. 9(4)
  -- Titlul I — Art. 10
  { art := 1000, para :=  100, textSha := 0xbbbc81b7e7f0908c9131f9167e2176783964c4cf3156f82fe2f14c3b30526f55 }, -- Art. 10(1)
  { art := 1000, para :=  200, textSha := 0x42ff05607c0c5626c311d191ebd673f5d8dc13e6956609eabd0bddc0d5a04333 }, -- Art. 10(2)
  -- Titlul I — Art. 12
  { art := 1200, para :=    0, textSha := 0xe69c3416e9805e1aa0b171c3a8a7dc2ca2f5ee484f306df3df2d6bb8fc19b41d }, -- Art. 12
  -- Titlul II — Art. 13
  { art := 1300, para :=  100, textSha := 0xc6ebddd618395e931f11b7dfe807630576fbb98ee6f11098a50be30a1b4d2475 }, -- Art. 13(1)
  { art := 1300, para :=  200, textSha := 0x7433f308c2424ebe0290debb5e4e483dea11866069432d58401f973967abeb63 }, -- Art. 13(2)
  -- Titlul II — Art. 15
  { art := 1500, para :=  100, textSha := 0x21f1e0dd238efd626e821a981345f161960d9c3d534d23979828b2b75bc6267e }, -- Art. 15(1)
  { art := 1500, para :=  200, textSha := 0x169cd67b2292d532632e45e0334d02b6024b67c3a913c126736aa4fefb6bfd14 }, -- Art. 15(2)
  { art := 1500, para :=  300, textSha := 0x8b31e2bbadbb471bdbf4d533038ee3f39a37a0299f3e1e48bef56d62a8f1abee }, -- Art. 15(3)
  { art := 1500, para :=  400, textSha := 0x133f230b0cdf96c2361a4cd7d61ad8eb2f733964d56314fd377cd09525325788 }, -- Art. 15(4)
  { art := 1500, para :=  500, textSha := 0x32b066e091e29847a4e24eb12eb3e67b2e30e1b7b20f590fbae13a66e76a3917 }, -- Art. 15(5)
  -- Titlul II — Art. 16
  { art := 1600, para :=  100, textSha := 0xc935edb40d003e920a36eb45d5116ce5b698ad2347adb1624c528daec2157bed }, -- Art. 16(1)
  { art := 1600, para :=  200, textSha := 0x3feb9b0db86b11fc8ebc5ff92c283e546c0f769ca0d7fb3797237282a530b241 }, -- Art. 16(2)
  { art := 1600, para :=  300, textSha := 0x324cc2432de62add43d2fe1cfbbfe1051b332bbbef787d02e4f5c0f76ede6f91 }, -- Art. 16(3)
  { art := 1600, para :=  400, textSha := 0x96af8a3d91e88677c6285430dbd6787fb97a46ac0aa7342eca5b9a82acf58e30 }, -- Art. 16(4)
  { art := 1600, para :=  500, textSha := 0xde0a9b0f2677036cc4b20e7f5590dfd82a7afa90f468d63dca2566e120ddb6e2 }, -- Art. 16(5)
  { art := 1600, para :=  501, textSha := 0x0951951374b90d4da1bdcc1e8ab7a4c2cddc06e0f7650aeb16e8433419df8885 }, -- Art. 16(5^1)
  { art := 1600, para :=  502, textSha := 0x929908b3000005ea9792b3bf4699e89d683f2d6458f61b887f89104fa5a900ea }, -- Art. 16(5^2)
  { art := 1600, para :=  600, textSha := 0x2e8f0caf3886f80fe0d122c339f94300c4eb5708e9f7c4e2f622353593a5e121 }, -- Art. 16(6)
  { art := 1600, para :=  700, textSha := 0x2f1bf1999aa0ee38bccc351db198f718235f553a071e89a27ea716c4f6eb7600 }, -- Art. 16(7)
  -- Titlul II — Art. 19
  { art := 1900, para :=  100, textSha := 0x7ab98f8d3d96ea9c681521a195bf4c365e93228d8c07215735cee88123c0911a }, -- Art. 19(1)
  { art := 1900, para :=  200, textSha := 0xc03e225a1ce6cdf36b1084bf373cca095b15312859ccaa300ccdcfc62772534a }, -- Art. 19(2)
  { art := 1900, para :=  300, textSha := 0x960fc8c229ea0211c596c57ee6abc19f38c522fb7bb773814f8b8bcefec05640 }, -- Art. 19(3)
  { art := 1900, para :=  400, textSha := 0x9fef0605d1bf7182f959d587ddcd86a6d0d53cb7ab32e7f2243f3b72d1aeaf08 }, -- Art. 19(4)
  { art := 1900, para :=  500, textSha := 0x9996b7f1f3654fec866d5b0aae7c888dee38bfc2328d389fb1dfb755f7d1bff8 }, -- Art. 19(5)
  { art := 1900, para :=  600, textSha := 0xb72dafcae8025f2c8554369385dfa0de6fe4a730c78545a9cb11ed34a5905f71 }, -- Art. 19(6)
  { art := 1900, para :=  700, textSha := 0x7399f9482187c6593ea87f7fe5f910cace8d9da1c1206dc3016749ea52bb661a }, -- Art. 19(7)
  { art := 1900, para :=  800, textSha := 0x40fd61738ea1ffc891e350b11b2fd6399a71fb8acb8c356c63e90b0a58dfe6af }, -- Art. 19(8)
  -- Titlul II — Art. 20
  { art := 2000, para :=  100, textSha := 0x803967c695b10a32ab048a18b9c7a8f9c1ecd8898a461c8c9ec8a7db366d03c2 }, -- Art. 20(1)
  { art := 2000, para :=  200, textSha := 0xa845f6f6e250392247ac21c4a0b67d0d3085195502879acc0c4b15e5934cabcf }, -- Art. 20(2)
  { art := 2000, para :=  300, textSha := 0x028c43506e5d8e87a799d7cc92b49a037b880dfd05867c97a896eea8c38e9d90 }, -- Art. 20(3)
  { art := 2000, para :=  400, textSha := 0x0cc0151cc6647ff50676e46655f65d395aa24b5436269763d609264926c4c8c7 }, -- Art. 20(4)
  { art := 2000, para :=  500, textSha := 0x9fe87222c402b8e0ff40fc68aec66a0f6bc0372a48631724776ed4cca775bebd }, -- Art. 20(5)
  { art := 2000, para :=  600, textSha := 0xcbdde308178457bad5da2345bc8845eead72b44d930a75508afba66719aba74f }, -- Art. 20(6)
  -- Titlul II — Art. 20^1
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
  -- Titlul II — Art. 21
  { art := 2100, para :=    0, textSha := 0xf3822b0142de76f3ec043bd8d38f3d61c03d27f1c63c51fc31773d61766cba53 }, -- Art. 21
  -- Titlul II — Art. 22^1
  { art := 2201, para :=    0, textSha := 0x5a6ae965027308d0c26823613d3b68455438072e8a2c7e67c83f9a234edae309 }, -- Art. 22^1
  -- Titlul II — Art. 23
  { art := 2300, para :=    0, textSha := 0x1257cd8ccc33693b2ec29e8dd0a6ebfaf5eb1ac75432b09383eee243bd9b7eae }, -- Art. 23
  -- Titlul II — Art. 24
  { art := 2400, para :=  100, textSha := 0x0ebfc7fe399c52449278c5ac5213020f14ae5f4d4d65fd042cb3d6949ca95e3b }, -- Art. 24(1)
  { art := 2400, para :=  200, textSha := 0xcedbac37d3cb03553df7cf27fcd3b075dc9c826312887e99dc913f064d17a53a }, -- Art. 24(2)
  { art := 2400, para :=  300, textSha := 0x8e68d85fdcc02715190f5f65c48487e87fd8c37644361c04c80bb14f71989f59 }, -- Art. 24(3)
  { art := 2400, para :=  400, textSha := 0x8caa297506217d83431bee8f38f6817611eb3874ccc8f409640af19f2faf9a63 }, -- Art. 24(4)
  { art := 2400, para :=  500, textSha := 0xf118cb9ace8e7894da15d795bea551df1e4b6978ad7ca16ac4b8d2c69cee74f4 }, -- Art. 24(5)
  { art := 2400, para :=  600, textSha := 0xa332edcc63fdec9c200a7a900917f03bb9bff05087f15b4595cb94fc0fd3e8c8 }, -- Art. 24(6)
  { art := 2400, para :=  700, textSha := 0x6d49356d4def1892a57b9c1e47b0c6044ea9b0d86ee41260294486b6dedc9e71 }, -- Art. 24(7)
  -- Titlul II — Art. 29
  { art := 2900, para :=  100, textSha := 0xd733e64686ff19bc9fabfa77ca4dc1ed6b3a626c450d1f311f9fb05f78afe441 }, -- Art. 29(1)
  { art := 2900, para :=  200, textSha := 0xa12bc3b472dc087d2f7df1ec545cc5d0346618d1f6854c0bda6c0d79d845f590 }, -- Art. 29(2)
  { art := 2900, para :=  300, textSha := 0x3c1a9339601b1457ce82280ba9f28fb67f0c0fa0ab63f3dc59ae4ffd68971333 }, -- Art. 29(3)
  { art := 2900, para :=  400, textSha := 0xcf27964e8b03200c09ad4651b27cae98f0240f51f7bae14613444512b02e24e0 }, -- Art. 29(4)
  { art := 2900, para :=  500, textSha := 0xc6458a392f2f5aea55fe26ad004fef598a3b26689ac994cdea7d189d582cc577 }, -- Art. 29(5)
  -- Titlul II — Art. 30
  { art := 3000, para :=  100, textSha := 0x3a09b11c79b9e4881e569e40e0950424054a83d175f50dabefb4d9315862e312 }, -- Art. 30(1)
  { art := 3000, para :=  200, textSha := 0x1c285739b848c81a08c8c2d1d3ef79fce93c8710ddc434fa8431a71983af4f3a }, -- Art. 30(2)
  -- Titlul II — Art. 31
  { art := 3100, para :=  100, textSha := 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902 }, -- Art. 31(1)
  { art := 3100, para :=  200, textSha := 0xe51a8453d751c0246293c71295db0ca766b0cf573c8beb87e2f7c171384643ea }, -- Art. 31(2)
  { art := 3100, para :=  300, textSha := 0xc950bdbbeab6a422a5cc4bbe7549556d4b834699d36cbab9fd37363bc448ca74 }, -- Art. 31(3)
  { art := 3100, para :=  400, textSha := 0x41ff3fcac3598117d3af22da4a8678f829a88d7e3016550494b54b38ad585334 }, -- Art. 31(4)
  { art := 3100, para :=  500, textSha := 0xad016f892d55231a1820c6d3a1b55d9e356cfeaef125b1c161a8af93bbfb4f5b }, -- Art. 31(5)
  { art := 3100, para :=  600, textSha := 0x817e9776ad6c0fceed9b6a517c0d67040d968b5a7b058c3b0a8782a820800826 }, -- Art. 31(6)
  { art := 3100, para :=  700, textSha := 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53 }, -- Art. 31(7)
  { art := 3100, para :=  800, textSha := 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89 }, -- Art. 31(8)
  -- Titlul II — Art. 34
  { art := 3400, para :=  100, textSha := 0x66a85b12a094745ef65abd5aa228501ab67078f517ad9fa3106b335dd96e0a84 }, -- Art. 34(1)
  { art := 3400, para :=  200, textSha := 0x7cea77861ab14169c4d8c478ab399ee8a60583e469be29fcc5f11f1044813b8d }, -- Art. 34(2)
  { art := 3400, para :=  300, textSha := 0x2063a1b1b8e1622e90a828b044da97eb88210930bc7677203a64c426f6a71d00 }, -- Art. 34(3)
  -- Titlul II — Art. 40
  { art := 4000, para :=    0, textSha := 0xaaead05828e3095c7cc1825c672806156ebb3ce396d44512a942b1a1ff0aa8be }, -- Art. 40
  -- Titlul II — Art. 40^6
  { art := 4006, para :=  100, textSha := 0xbc79d86de85c9f3dd7785515f6bd6496f0df235d31206211719c659e2def8727 }, -- Art. 40^6(1)
  { art := 4006, para :=  200, textSha := 0xf793ba30429f70fa9e7f33909543d1ee2c37caf001072fc01db4430d7cc0ff48 }, -- Art. 40^6(2)
  { art := 4006, para :=  300, textSha := 0x1aaa2136ae868693d14974a2c6ffc9f8fa2fc5c1be6eb07f8d786dd3fa211baf }, -- Art. 40^6(3)
  { art := 4006, para :=  400, textSha := 0x21e1d5bac0972a94168a78a25f5074039bf8990024ef7fab77f6f145c28e9ade }, -- Art. 40^6(4)
  { art := 4006, para :=  500, textSha := 0xa2cfd0dbf720abd5bf19529595e8f3650c34b0e9095219227e557eccedbe8e24 }, -- Art. 40^6(5)
  { art := 4006, para :=  600, textSha := 0x8ad3ae5af9a6510f8a6aae34afcfaa8247d506c062ad9ef286914d29104fc57e }, -- Art. 40^6(6)
  { art := 4006, para :=  700, textSha := 0x328805504189d52c0c38adbc954d53b23e88e6243a4a830fc43284dd32e78d03 }, -- Art. 40^6(7)
  -- Titlul II — Art. 40^7
  { art := 4007, para :=  100, textSha := 0xc3781157b7b4916ce9e18a418ef6e3359a8a4c60ea25df32eb08be26b320deb9 }, -- Art. 40^7(1)
  { art := 4007, para :=  200, textSha := 0xa2b795179c98d9a53f69e6e07476b0a52e195455634313c5618159f2ab24291e }, -- Art. 40^7(2)
  -- Titlul II — Art. 40^8
  { art := 4008, para :=    0, textSha := 0xeebde60c557454f9b9d84faf16c4e1c8e0f39ce098350683283162115a7f0a1a }, -- Art. 40^8
  -- Titlul II — Art. 41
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
  -- Titlul II — Art. 42
  { art := 4200, para :=  100, textSha := 0xf9a3c3f801b8aab08803ca7180f47b340b62b3076b027f79151325bd7ec989d5 }, -- Art. 42(1)
  { art := 4200, para :=  200, textSha := 0x385fa6369da1caa0e1a00c36ceb4ef9c53b8e2571138566bf3edfb915d2c24a0 }, -- Art. 42(2)
  { art := 4200, para :=  300, textSha := 0xa84e6a38ddc396f471a73ed6fcd2a3048e7266d09ba09705beff916cb9057bf0 }, -- Art. 42(3)
  { art := 4200, para :=  400, textSha := 0xe0927122b4728f2370b084e31c8e75f30a4a7eb95596f019fae4c31f7e9ed10e }, -- Art. 42(4)
  { art := 4200, para :=  401, textSha := 0x6f5ce09ed9894ca169b1aa47c585189eeb4fb5c748669700a841d85554ff6cb2 }, -- Art. 42(4^1)
  { art := 4200, para :=  500, textSha := 0x7fdc6b0065a24f27128017c128bd308ef31e906f850b122457307e5fc2b523b2 }, -- Art. 42(5)
  -- Titlul II — Art. 43
  { art := 4300, para :=  100, textSha := 0x4571e6e12e4d04227d6462c05cefc56d1ce17b905c1af7b5c914a863d95c347a }, -- Art. 43(1)
  { art := 4300, para :=  200, textSha := 0xda563e1eb0de9403e1fef90f6a92f79e5b341916a32334ad0026761586b24af7 }, -- Art. 43(2)
  { art := 4300, para :=  300, textSha := 0x8a040302538837a252b43731856a24c5161e53ab742005ab427f4fada32e4789 }, -- Art. 43(3)
  { art := 4300, para :=  400, textSha := 0x1427a0ffe39ab21a82d1478f3d5f74a7fbf661c258654d57e4b7f296ee924147 }, -- Art. 43(4)
  { art := 4300, para :=  500, textSha := 0xb9fe37f33fcebeef320737b3c01911f00da848ece396ac177551219d1d953247 }, -- Art. 43(5)
  -- Titlul II — Art. 44
  { art := 4400, para :=    0, textSha := 0x287c9580f377dfec49e460d5bb98136424ec93173396929a9b0a3887095ecd9e }, -- Art. 44
  -- Titlul II — Art. 45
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
  -- Titlul II — Art. 46
  { art := 4600, para :=    0, textSha := 0xa22e57bb1b2357964257e5c15bcc559a1913d0800f2aab4083d619940ca712f2 }, -- Art. 46
  -- Titlul III — Art. 55
  { art := 5500, para :=  100, textSha := 0xa03af4a1858e4c120bcef5b0851efad739069ef0ed1c44680ebc8d9bc7514e02 }, -- Art. 55(1)
  { art := 5500, para :=  200, textSha := 0xb39bec637481bd04975920f963cd9cb205c055c6ccbe57761610ecd90b3e19db }, -- Art. 55(2)
  { art := 5500, para :=  300, textSha := 0xc8ec5446773bc95257f0669b58d39d683bba4e3909484b88d98fc00874e1f2b3 }, -- Art. 55(3)
  { art := 5500, para :=  400, textSha := 0xf275917dc350a7e5b9bd4e6a0eea80eec0e4d718959968399b546663a66f51b7 }, -- Art. 55(4)
  { art := 5500, para :=  500, textSha := 0x42bacefb202616a36f2092bca2eb5d35dcf07373ea0957a6bc5b9a144f0c5bea }, -- Art. 55(5)
  -- Titlul III — Art. 56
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

/-- Route a `Cite` to the corresponding title BST (`T01`, `T02`, `T03`, or `T04`) and verify active status + SHA-256. -/
def citeMatchesTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

def citeMatchesT0123 (c : Cite) : Bool :=
  if c.art ≤ 1200 then citeMatchesTree RoFiscal.Generated.CF.T01.tree c
  else if c.art ≤ 4600 then citeMatchesTree RoFiscal.Generated.CF.T02.tree c
  else if c.art ≤ 4699 then citeMatchesTree RoFiscal.Generated.CF.T03.tree c
  else citeMatchesTree RoFiscal.Generated.CF.T04.tree c

/-- Check pairwise uniqueness of `(art, para)` keys in a citation list. -/
def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

theorem citResidual_specA_cites_count : citResidual_specA_cites.length = 179 := by
  decide +kernel

theorem citResidual_specA_cites_unique :
    uniqueCiteKeys (citResidual_specA_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 179 active statutory nodes across T01, T02, and T03
    matches `legislatie.just.ro` byte-for-byte after `normalize_v1`. -/
theorem citResidual_specA_cites_fresh :
    citResidual_specA_cites.all citeMatchesT0123 = true := by
  decide +kernel

/-- Negative control: mutating a pinned SHA-256 digest in T01, T02, or T03 immediately fails verification. -/
theorem citResidual_specA_cites_catches_mutation :
    citeMatchesT0123 { art :=  800, para := 500, textSha := 11111 } = false ∧
    citeMatchesT0123 { art := 4100, para := 800, textSha := 22222 } = false ∧
    citeMatchesT0123 { art := 5600, para := 100, textSha := 33333 } = false := by
  decide +kernel

/-- Corpus & Batch C provenance sentinels verified inside the Lean kernel:
    - `Art. 43(6)` is repealed;
    - `Art. 45(24)` is eliminated effective `2026-01-01` (OUG 89/2025);
    - `Art. 56(1^1)` and `Art. 56(2^1)` are repealed;
    - `Legea 213/2026`, `OMF 987/2026`, `OMF 540/2025`, and `OMF 5/2026` match `batchCSuppActPins`. -/
theorem citResidual_corpus_and_batchC_sentinels :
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
     | none => false) = true ∧
    (findBatchCSuppActPin "legea_213_2026").map (·.rawSha256) =
      some 0x5b88a37c04613afb8726f021fd2c893443e3a75c9b278f7922b4a91cd870239f ∧
    (findBatchCSuppActPin "omf_987_2026").map (·.rawSha256) =
      some 0x93fe9a76847740b57dd7b02cde682d6a777daf6211006a7d95c6f0fd3f9fdf93 ∧
    (findBatchCSuppActPin "omf_540_2025").map (·.rawSha256) =
      some 0xbef67e7e418114d7e8ca30e0f50736487fbe79456d924a9efda4318b99dc82f2 ∧
    (findBatchCSuppActPin "omf_5_2026").map (·.rawSha256) =
      some 0xccbe521e259b6c3a809a640e77f58a00dd8525f9d00d63ed509c082328d3ec82 ∧
    0 < oug8_2026_pdf_sha256 := by
  decide +kernel

/-!
## 2. Title I General Rules (Arts. 8, 8^1, 9, 10, 12 + Legea 213/2026)
-/

/-- Effective date of `Legea 213/2026` Art. I (Art. II: 1 January of year following entry into force). -/
def legea213_2026_effDay : Day := ymd 2027 1 1

/-- Statutory CIT standard rate `16%` (`Art. 17`). -/
def citRate16 : Rate := { num := 16, den := 100, den_pos := by omega }

/-- Special nightclub / gambling minimum rate `5%` (`Art. 18`). -/
def citRate5 : Rate := { num := 5, den := 100, den_pos := by omega }

/-- Helper for whole-month + extra-day durations (strictly exceeding 6 months means `m > 6` or `m = 6 ∧ d > 0`). -/
structure MonthDaySpan where
  months : Nat
  extraDays : Nat
deriving DecidableEq, Repr

def MonthDaySpan.exceedsSixMonths (s : MonthDaySpan) : Bool :=
  decide (6 < s.months) || (decide (s.months == 6) && decide (0 < s.extraDays))

/-- Qualifying fixed place categories enumerated in `Art. 8(2)`. -/
inductive FixedPlaceKind where
  | none
  | placeOfManagement
  | branch
  | office
  | factory
  | shop
  | workshop
  | naturalResourceExtraction
  | art33ReorgContinuation
deriving DecidableEq, Repr

/-- Preparatory or auxiliary exclusions enumerated in `Art. 8(4)(a)-(g)`. -/
inductive PeExclusionKind where
  | none
  | storageOrDisplayFacility       -- lit. a)
  | storageOrDisplayStock          -- lit. b)
  | processingByThirdPartyStock    -- lit. c)
  | occasionalFairSaleWithin1Month -- lit. d)
  | purchasingOrInfoGathering      -- lit. e)
  | preparatoryOrAuxiliary         -- lit. f)
  | combinedPreparatoryAuxiliary   -- lit. g)
deriving DecidableEq, Repr

/-- Contract categories covered by `Legea 213/2026` Art. 8(5)(a)(i)-(iii) from `2027-01-01`. -/
inductive AgentContractKind where
  | none
  | inNameOfNonResident          -- (i)
  | transferOrRightOfUseProperty -- (ii)
  | provisionOfServices          -- (iii)
deriving DecidableEq, Repr

/-- Dependent vs independent agent facts for `Art. 8(5)-(6)` and `Legea 213/2026`. -/
structure PeAgentInput where
  actsInRomaniaOnBehalf : Option Bool
  isIndependentBrokerOrdinaryCourse : Option Bool
  actsAlmostExclusivelyNonArmsLength : Option Bool -- Art. 8(6) second sentence disqualifier
  authorizedAndExercisesContractConclusion : Option Bool -- Art. 8(5)(a) classic test
  habituallyPlaysPrincipalRoleRoutineNoMod : Option Bool -- Legea 213/2026 BEPS Action 7 test (>= 2027-01-01)
  contractKind : AgentContractKind
  activitiesLimitedToArt8s4 : Option Bool
  maintainsDeliveryStockInRo : Option Bool -- Art. 8(5)(b)
deriving DecidableEq, Repr

/-- Complete input for `Art. 8` Permanent Establishment evaluation. -/
structure PermanentEstablishmentInput where
  evalDay : Day
  isIndividual : Bool -- Art. 8(9): fixed base equivalence
  fixedPlace : FixedPlaceKind
  exclusion : PeExclusionKind
  hasConstructionProject : Bool
  baseProjectSpan : MonthDaySpan
  connectedContractsSpan : MonthDaySpan -- Art. 8(8): aggregated connected contracts
  agent : PeAgentInput
  onlyControlRelationship : Bool -- Art. 8(7): subsidiary control alone does not create PE
deriving DecidableEq, Repr

/-- Resulting PE classification under `Art. 8`. -/
inductive PeBasis where
  | noPe
  | fixedPlacePe
  | fixedBaseIndividualPe
  | constructionSitePe
  | dependentAgentAuthorityPe
  | dependentAgentPrincipalRolePe2027
  | dependentAgentStockDeliveryPe
deriving DecidableEq, Repr

/-- Add two `MonthDaySpan` values (exact month + extra-day sum; 30-day overflow folds only if explicit). -/
def addSpans (a b : MonthDaySpan) : MonthDaySpan :=
  { months := a.months + b.months, extraDays := a.extraDays + b.extraDays }

/-- Evaluate Permanent Establishment existence under `Art. 8(1)-(9)` and `Legea 213/2026` (strictly `≥ 2027-01-01`). -/
def evalPermanentEstablishment (inp : PermanentEstablishmentInput) : Verdict PeBasis :=
  -- Check Art. 8(4) exclusion override for fixed place & construction site
  let excludedByArt8s4 : Bool := inp.exclusion != .none
  -- Fixed place test (Art. 8(1)-(2), (4), (9))
  let hasFixedPlace : Bool := (inp.fixedPlace != .none) && !excludedByArt8s4
  if hasFixedPlace then
    if inp.isIndividual then .value .fixedBaseIndividualPe else .value .fixedPlacePe
  else
    -- Construction / assembly / supervision site test (Art. 8(3), (4), (8))
    let totalSpan := addSpans inp.baseProjectSpan inp.connectedContractsSpan
    if inp.hasConstructionProject && !excludedByArt8s4 && totalSpan.exceedsSixMonths then
      .value .constructionSitePe
    else
      -- Dependent agent test (Art. 8(5)-(6) + Legea 213/2026 gated to >= 2027-01-01)
      match inp.agent.actsInRomaniaOnBehalf with
      | none => .blocked (.missing [.historicalText 8 5])
      | some false => .value .noPe
      | some true =>
          match inp.agent.isIndependentBrokerOrdinaryCourse,
                inp.agent.actsAlmostExclusivelyNonArmsLength with
          | none, _ => .blocked (.missing [.historicalText 8 6])
          | some true, none => .blocked (.missing [.historicalText 8 6])
          | some true, some false =>
              -- True independent broker in ordinary course (Art. 8(6) sentence 1)
              .value .noPe
          | _, _ =>
              -- Either not an independent broker, or disqualified under Art. 8(6) sentence 2
              match inp.agent.maintainsDeliveryStockInRo with
              | none => .blocked (.missing [.historicalText 8 5])
              | some true => .value .dependentAgentStockDeliveryPe
              | some false =>
                  match inp.agent.activitiesLimitedToArt8s4,
                        inp.agent.authorizedAndExercisesContractConclusion with
                  | none, _ => .blocked (.missing [.historicalText 8 5])
                  | some true, _ => .value .noPe
                  | some false, none => .blocked (.missing [.historicalText 8 5])
                  | some false, some true =>
                      -- Classic Art. 8(5)(a) authority test: applies before and from 2027
                      if inp.evalDay < legea213_2026_effDay then
                        .value .dependentAgentAuthorityPe
                      else
                        match inp.agent.contractKind with
                        | .none => .blocked (.conflict 805 2132026)
                        | _ => .value .dependentAgentAuthorityPe
                  | some false, some false =>
                      -- Legea 213/2026 BEPS Action 7 principal-role test gated strictly to >= 2027-01-01
                      if inp.evalDay < legea213_2026_effDay then
                        .value .noPe
                      else
                        match inp.agent.habituallyPlaysPrincipalRoleRoutineNoMod with
                        | none => .blocked (.missing [.transitionalAct 2132026])
                        | some false => .value .noPe
                        | some true =>
                            match inp.agent.contractKind with
                            | .none => .value .noPe
                            | _ => .value .dependentAgentPrincipalRolePe2027

/-- Input for `Art. 8^1` Place of Effective Management (POEM) residency tie-break & obligations. -/
structure PoemInput where
  foreignEntityDualResidentDttState : Option Bool
  dttTieBreakAllocatesToRomania : Option Bool
  anafNotifiedPoemInRomania : Option Bool
  notificationDay : Option Day
  artificialArrangementFlag : Bool
  txnId : Nat
deriving DecidableEq, Repr

/-- Output for `Art. 8^1` POEM evaluation. -/
structure PoemOutcome where
  residentInRomania : Bool
  subjectToTitleIICit : Bool
  registrationDeadlineDay : Option Day -- Art. 8^1(4)(a): 30 days from notification
  shareholderChangeNoticeDays : Nat    -- Art. 8^1(2)(c): 45 calendar days
  minResidencyFiscalYears : Nat        -- Art. 8^1(4)(e): >= 1 fiscal year
deriving DecidableEq, Repr

/-- Evaluate `Art. 8^1` Place of Effective Management residency in Romania. -/
def evalPoemResidency (inp : PoemInput) : Verdict PoemOutcome :=
  if inp.artificialArrangementFlag then
    -- Art. 8^1(7): open-textured anti-abuse check
    .ask (.artificialTransaction inp.txnId)
      (.value { residentInRomania := false
                subjectToTitleIICit := false
                registrationDeadlineDay := none
                shareholderChangeNoticeDays := 45
                minResidencyFiscalYears := 1 })
      (match inp.foreignEntityDualResidentDttState with
       | none => .blocked (.missing [.historicalText 801 1])
       | some true =>
           match inp.dttTieBreakAllocatesToRomania with
           | none => .blocked (.missing [.historicalText 801 1])
           | some dttRo =>
               .value { residentInRomania := dttRo
                        subjectToTitleIICit := dttRo
                        registrationDeadlineDay := inp.notificationDay.map (· + 30)
                        shareholderChangeNoticeDays := 45
                        minResidencyFiscalYears := 1 }
       | some false =>
           match inp.anafNotifiedPoemInRomania with
           | none => .blocked (.missing [.historicalText 801 3])
           | some isRo =>
               .value { residentInRomania := isRo
                        subjectToTitleIICit := isRo
                        registrationDeadlineDay := if isRo then inp.notificationDay.map (· + 30) else none
                        shareholderChangeNoticeDays := 45
                        minResidencyFiscalYears := 1 })
  else
    match inp.foreignEntityDualResidentDttState with
    | none => .blocked (.missing [.historicalText 801 1])
    | some true =>
        -- Art. 8^1(1): DTT tie-breaker prevails over domestic criteria
        match inp.dttTieBreakAllocatesToRomania with
        | none => .blocked (.missing [.historicalText 801 1])
        | some dttRo =>
            .value { residentInRomania := dttRo
                     subjectToTitleIICit := dttRo
                     registrationDeadlineDay := if dttRo then inp.notificationDay.map (· + 30) else none
                     shareholderChangeNoticeDays := 45
                     minResidencyFiscalYears := 1 }
    | some false =>
        match inp.anafNotifiedPoemInRomania with
        | none => .blocked (.missing [.historicalText 801 3])
        | some isRo =>
            .value { residentInRomania := isRo
                     subjectToTitleIICit := isRo
                     registrationDeadlineDay := if isRo then inp.notificationDay.map (· + 30) else none
                     shareholderChangeNoticeDays := 45
                     minResidencyFiscalYears := 1 }

/-- `Art. 9(3)-(4)` FX conversion mode (foreign books average rate vs transaction-date BNR rate). -/
inductive FxConversionMode where
  | foreignActivityBooksAverageRate -- Art. 9(3)(a)
  | transactionOrStatutoryDateRate  -- Art. 9(3)(b)
deriving DecidableEq, Repr

/-- Input for `Art. 9` FX conversion to RON (exact rational bani). -/
structure FxConversionInput where
  mode : FxConversionMode
  foreignMinorAmount : Int -- e.g., euro-cents (100 minor = 1 unit of foreign currency)
  bnrRateRon4 : Option Nat -- BNR rate scaled x10000 (e.g., 53496 = 5.3496 RON/FX)
deriving DecidableEq, Repr

/-- Convert foreign minor units into exact RON bani using `Art. 9(3)-(4)` BNR rate. -/
def evalFxConversionRon (inp : FxConversionInput) : Verdict Rat :=
  match inp.bnrRateRon4 with
  | none => .blocked (.missing [.bnrFixingCloseFY])
  | some ron4 =>
      if ron4 == 0 then .blocked (.conflict 903 904)
      else .value (((inp.foreignMinorAmount * (ron4 : Int)) : Rat) / 10000)

/-- Input for `Art. 10` in-kind income valuation at market price. -/
structure InKindValuationInput where
  quantityUnits : Option Nat
  marketUnitPriceBani : Option Bani
deriving DecidableEq, Repr

/-- Evaluate `Art. 10(1)-(2)` in-kind taxable income (`quantity * marketPrice`). -/
def evalInKindValuation (inp : InKindValuationInput) : Verdict Bani :=
  match inp.quantityUnits, inp.marketUnitPriceBani with
  | none, _ => .blocked (.missing [.historicalText 10 2])
  | _, none => .blocked (.missing [.historicalText 10 2])
  | some qty, some price =>
      if price < 0 then .blocked (.conflict 1001 1002)
      else .value ((qty : Int) * price)

/-- Exhaustive `Art. 12` catalogue of Romanian-source income obtained by non-residents (`lit. a)–ș)`). -/
inductive Art12IncomeKind where
  | peAttributableIncome                       -- lit. a)
  | dependentActivitiesInRo                    -- lit. b)
  | dividendsFromResident                      -- lit. c)
  | interestFromResident                       -- lit. d)
  | interestFromNonResPeExpense (isPeExp : Bool) -- lit. e)
  | royaltiesFromResident                      -- lit. f)
  | royaltiesFromNonResPeExpense (isPeExp : Bool) -- lit. g)
  | foreignEntityRoRealEstateSharesNatRes      -- lit. h)
  | nonResIndividualRoRealEstateSharesSec      -- lit. i)
  | pensionsArt99                              -- lit. j)
  | servicesRenderedInRo (isIntlTransportOrAncillary : Bool) -- lit. k)
  | managementOrConsulting (fromResidentOrPeExp : Bool) -- lit. l)
  | directorFounderBoardRemuneration           -- lit. m)
  | commissionsFromResident                    -- lit. n)
  | commissionsFromNonResPeExpense (isPeExp : Bool) -- lit. o)
  | sportsOrEntertainmentInRo                  -- lit. p)
  | contestPrizesInRo                          -- lit. q)
  | gamblingInRo                               -- lit. r)
  | liquidationOfResident                      -- lit. s)
  | fiducieTransferToNonResBeneficiary         -- lit. ș)
deriving DecidableEq, Repr

/-- Exact `Art. 12` Romanian-source nexus predicate (note `lit. k)` international transport exclusion). -/
def isRomanianSourceIncome : Art12IncomeKind → Bool
  | .peAttributableIncome => true
  | .dependentActivitiesInRo => true
  | .dividendsFromResident => true
  | .interestFromResident => true
  | .interestFromNonResPeExpense isPeExp => isPeExp
  | .royaltiesFromResident => true
  | .royaltiesFromNonResPeExpense isPeExp => isPeExp
  | .foreignEntityRoRealEstateSharesNatRes => true
  | .nonResIndividualRoRealEstateSharesSec => true
  | .pensionsArt99 => true
  | .servicesRenderedInRo isIntlTransport => !isIntlTransport
  | .managementOrConsulting nexus => nexus
  | .directorFounderBoardRemuneration => true
  | .commissionsFromResident => true
  | .commissionsFromNonResPeExpense isPeExp => isPeExp
  | .sportsOrEntertainmentInRo => true
  | .contestPrizesInRo => true
  | .gamblingInRo => true
  | .liquidationOfResident => true
  | .fiducieTransferToNonResBeneficiary => true

/-!
## 3. Title II CIT Scope, Exemptions, Fiscal Year, R&D, IFRS & Dividends (Arts. 13, 15, 16, 19, 20, 20^1, 21, 22^1, 23, 24)
-/

/-- Entity categories for `Art. 13(1)-(2)` CIT scope & exemptions. -/
inductive CitEntityCategory where
  | roCompanyStandard                     -- Art. 13(1)(a)
  | foreignPeInRo                         -- Art. 13(1)(b)
  | foreignPoemResidentInRo               -- Art. 13(1)(c)
  | foreignArt12hEarner                   -- Art. 13(1)(d)
  | euLawEntityRoSeat                     -- Art. 13(1)(e)
  | thirdCountryHybridPe                  -- Art. 13(1)(f)
  | reverseHybridArt40s7                  -- Art. 13(1)(g)
  | stateTreasury                         -- Art. 13(2)(a)
  | publicInstitution (hasEconAct : Bool) -- Art. 13(2)(b)
  | romanianAcademy (hasEconAct : Bool)   -- Art. 13(2)(c)
  | bnr                                   -- Art. 13(2)(d)
  | statutoryGuaranteeFund                -- Art. 13(2)(e)-(g^1): FGDB, FCI, FGPP, FGA
  | microenterpriseTitleIII               -- Art. 13(2)(h)
  | legacyFoundation                      -- Art. 13(2)(i)
  | transparentEntityNonReverseHybrid     -- Art. 13(2)(j)
  | ownersAssociation (hasCommonPropIncome : Bool) -- Art. 13(2)(k)
  | localReligiousUnit (allIncomeUsedForCultPurposes : Bool) -- Art. 13(2)(l)
deriving DecidableEq, Repr

/-- Determine whether an entity falls inside Title II CIT scope under `Art. 13(1)-(2)`. -/
def isCitTaxpayerArt13 : CitEntityCategory → Bool
  | .roCompanyStandard => true
  | .foreignPeInRo => true
  | .foreignPoemResidentInRo => true
  | .foreignArt12hEarner => true
  | .euLawEntityRoSeat => true
  | .thirdCountryHybridPe => true
  | .reverseHybridArt40s7 => true
  | .stateTreasury => false
  | .publicInstitution hasEcon => hasEcon
  | .romanianAcademy hasEcon => hasEcon
  | .bnr => false
  | .statutoryGuaranteeFund => false
  | .microenterpriseTitleIII => false
  | .legacyFoundation => false
  | .transparentEntityNonReverseHybrid => false
  | .ownersAssociation hasCommon => hasCommon
  | .localReligiousUnit allUsed => !allUsed

/-- Input for `Art. 15(2)-(4)` NGO / trade union / employer association / forest associative exemption cap.
    Other income is non-taxable up to `min(EUR 15,000 in RON, 10% of Art. 15(2) exempt income)`. -/
structure Art15NgoInput where
  exemptIncomeArt15s2Bani : Nat
  otherIncomeBani : Nat
  otherRelatedExpensesBani : Nat
  bnrRateRon4 : Option Nat -- EUR/RON rate scaled x10000
  usesArt18SpecialRate : Bool -- false -> Art. 17 (16%), true -> Art. 18 (5%)
deriving DecidableEq, Repr

/-- Exact result of `Art. 15(3)` NGO cap & taxable other-income computation. -/
structure Art15NgoResult where
  eur15kCapBani : Rat
  tenPctExemptCapBani : Rat
  effectiveCapBani : Rat
  nonTaxableOtherIncomeBani : Rat
  taxableOtherIncomeBani : Rat
  citDueOnOtherIncomeBani : Rat
deriving DecidableEq, Repr

/-- Exact rational minimum helper. -/
def minRat (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum helper. -/
def maxRat (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Compute `Art. 15(3)` NGO additional non-taxable cap (`min(15,000 EUR, 10% of exempt income)`)
    and proportional CIT on excess other income. -/
def evalArt15NgoTax (inp : Art15NgoInput) : Verdict Art15NgoResult :=
  match inp.bnrRateRon4 with
  | none => .blocked (.missing [.bnrFixingCloseFY])
  | some ron4 =>
      if ron4 == 0 then .blocked (.conflict 1503 904)
      else
        -- 15,000 EUR in bani = 15,000 * (ron4 / 10000) * 100 = 150 * ron4 bani EXACTLY
        let eur15k : Rat := ((150 * ron4 : Nat) : Rat)
        let tenPct : Rat := ((inp.exemptIncomeArt15s2Bani : Nat) : Rat) / 10
        let cap : Rat := minRat eur15k tenPct
        let otherR : Rat := ((inp.otherIncomeBani : Nat) : Rat)
        let nonTaxOther : Rat := minRat otherR cap
        let taxOther : Rat := maxRat 0 (otherR - cap)
        let expR : Rat := ((inp.otherRelatedExpensesBani : Nat) : Rat)
        let taxableProfit : Rat :=
          if otherR == 0 then 0
          else
            -- Proportional expenses allocated to taxable other income
            let allocExp : Rat := expR * (taxOther / otherR)
            maxRat 0 (taxOther - allocExp)
        let rate : Rate := if inp.usesArt18SpecialRate then citRate5 else citRate16
        let citDue : Rat := taxableProfit * rate.toRat
        .value { eur15kCapBani := eur15k
                 tenPctExemptCapBani := tenPct
                 effectiveCapBani := cap
                 nonTaxableOtherIncomeBani := nonTaxOther
                 taxableOtherIncomeBani := taxOther
                 citDueOnOtherIncomeBani := citDue }

/-- `Art. 16` fiscal year transition scenarios. -/
inductive FiscalYearEventArt16 where
  | standardCalendar (year : Nat)                     -- Art. 16(1)
  | electModifiedFy (modStartDay : Day)               -- Art. 16(5): 15-day notice
  | revertModifiedToCalendar (oldCloseYear oldCloseMonth : Nat) -- Art. 16(5^1)(a): 25 Mar return, 25th of 3rd mo notice
  | changeModifiedFy (newStartDay : Day)              -- Art. 16(5^1)(b): 15-day notice
  | modifiedFyEnteringMicro (nextCalYear : Nat)       -- Art. 16(5^2): 25 Mar return
  | dissolutionWithLiquidation                        -- Art. 16(6): single FY until liquidation close
deriving DecidableEq, Repr

/-- Statutory notice and special return deadlines under `Art. 16(5)-(7)`. -/
structure Art16DeadlineInfo where
  noticeDeadlineDaysFromStart : Option Nat -- 15 days for Art. 16(5) / (5^1)(b)
  specialReturnDeadline : Option Day       -- 25 March for Art. 16(5^1)(a) & (5^2)
  prescriptionYears : Nat                  -- 5 years (Art. 16(7) after 6-month mark for modified FY)
  prescriptionOffsetMonthsAfterClose : Nat -- 6 months for modified FY (Art. 16(7))
  singleLiquidationFy : Bool               -- Art. 16(6)
deriving DecidableEq, Repr

def evalArt16FiscalYear : FiscalYearEventArt16 → Art16DeadlineInfo
  | .standardCalendar _ =>
      { noticeDeadlineDaysFromStart := none
        specialReturnDeadline := none
        prescriptionYears := 5
        prescriptionOffsetMonthsAfterClose := 0
        singleLiquidationFy := false }
  | .electModifiedFy _ =>
      { noticeDeadlineDaysFromStart := some 15
        specialReturnDeadline := none
        prescriptionYears := 5
        prescriptionOffsetMonthsAfterClose := 6
        singleLiquidationFy := false }
  | .revertModifiedToCalendar oldCloseYear _ =>
      { noticeDeadlineDaysFromStart := none -- 25th of 3rd month from old close
        specialReturnDeadline := some (ymd ((oldCloseYear + 1 : Nat) : Int) 3 25)
        prescriptionYears := 5
        prescriptionOffsetMonthsAfterClose := 6
        singleLiquidationFy := false }
  | .changeModifiedFy _ =>
      { noticeDeadlineDaysFromStart := some 15
        specialReturnDeadline := none
        prescriptionYears := 5
        prescriptionOffsetMonthsAfterClose := 6
        singleLiquidationFy := false }
  | .modifiedFyEnteringMicro nextCalYear =>
      { noticeDeadlineDaysFromStart := none
        specialReturnDeadline := some (ymd (nextCalYear : Int) 3 25)
        prescriptionYears := 5
        prescriptionOffsetMonthsAfterClose := 6
        singleLiquidationFy := false }
  | .dissolutionWithLiquidation =>
      { noticeDeadlineDaysFromStart := none
        specialReturnDeadline := none
        prescriptionYears := 5
        prescriptionOffsetMonthsAfterClose := 0
        singleLiquidationFy := true }

/-- `Art. 19(1)` fiscal result computation inputs (signed bani). -/
structure FiscalResultArt19Input where
  accountingRevenueBani : Bani
  accountingExpensesBani : Bani
  nonTaxableIncomeBani : Bani
  fiscalDeductionsBani : Bani
  nonDeductibleExpensesBani : Bani
  revenueLikeItemsBani : Bani
  expenseLikeItemsBani : Bani
  priorLossRecoveredBani : Bani
deriving DecidableEq, Repr

/-- `Art. 19(1)` exact fiscal result formula (positive = taxable profit, negative = fiscal loss). -/
def computeFiscalResultArt19 (inp : FiscalResultArt19Input) : Bani :=
  inp.accountingRevenueBani - inp.accountingExpensesBani
    - inp.nonTaxableIncomeBani - inp.fiscalDeductionsBani
    + inp.nonDeductibleExpensesBani
    + inp.revenueLikeItemsBani - inp.expenseLikeItemsBani
    - inp.priorLossRecoveredBani

/-- `Art. 19(3)` accounting error correction routing. -/
inductive AccountingErrorChannel where
  | retainedEarnings -- Art. 19(3)(a): adjust prior-year fiscal result via rectifying D101
  | profitAndLoss    -- Art. 19(3)(b): include in current-year fiscal result
deriving DecidableEq, Repr

inductive ErrorFiscalTreatment where
  | adjustPriorYearRectifyingReturn
  | includeInCurrentYearFiscalResult
deriving DecidableEq, Repr

def evalArt19ErrorCorrection : AccountingErrorChannel → ErrorFiscalTreatment
  | .retainedEarnings => .adjustPriorYearRectifyingReturn
  | .profitAndLoss => .includeInCurrentYearFiscalResult

/-- `Art. 19(8)` IFRS FVOCI equity sale reserve treatment: recycled as revenue/expense-like unless Art. 23(i) applies. -/
def evalArt19s8IfrsFvociReserve (art23iExempt : Bool) (reserveCreditMinusDebitBani : Bani) : Bani :=
  if art23iExempt then 0 else reserveCreditMinusDebitBani

/-- `Art. 20` vs `Art. 20^1` R&D fiscal incentive choice (`OUG 8/2026`). -/
inductive RdIncentiveChoice where
  | additionalDeduction50PctArt20  -- Art. 20(1)(a): 50% extra fiscal deduction
  | taxCredit10PctArt20s1          -- Art. 20^1(1)-(2): 10% refundable/compensable tax credit
deriving DecidableEq, Repr

/-- Tax base regime against which `Art. 20^1` R&D credit is applied (`Art. 20^1(4)(a)` vs `(b)`). -/
inductive RdCreditTargetTax where
  | annualCit
  | annualImca
deriving DecidableEq, Repr

/-- Input for `Art. 20` & `Art. 20^1` R&D incentive computation. -/
structure RdIncentiveInput where
  choice : RdIncentiveChoice
  performedInRoEuOrEea : Option Bool   -- Art. 20(2)
  appliedResearchOrExpDev : Option Bool -- Art. 20(3)
  stateAidCompliant : Option Bool       -- Art. 20(2)
  projectObjectivesAchieved : Bool      -- Art. 20(6): failure does NOT claw back incentive!
  eligibleRdExpensesBani : Nat
  targetTax : RdCreditTargetTax
  taxAfterPriorCreditsBani : Nat        -- CIT/IMCA after ordered prior credits of Art. 20^1(4)(a)/(b)
deriving DecidableEq, Repr

/-- Output of `Art. 20` / `Art. 20^1` R&D incentive evaluator. -/
structure RdIncentiveResult where
  additionalDeductionBani : Rat         -- 50% under Art. 20(1)(a), 0 under Art. 20^1
  acceleratedDepreciationAllowed : Bool -- Art. 20(1)(b) & Art. 20^1(8): true under BOTH!
  grossTaxCreditBani : Rat              -- 10% under Art. 20^1(2), 0 under Art. 20
  creditUsedAgainstCurrentTaxBani : Rat -- Art. 20^1(3)
  excessRefundableReceivableBani : Rat  -- Art. 20^1(3)-(5), non-taxable under Art. 23 lit. r)
  carryForwardPrescriptionYears : Nat   -- 4 consecutive FYs (Art. 20^1(5)-(7))
  canOffsetPillar2OrWht : Bool          -- false per Art. 20^1(5)
deriving DecidableEq, Repr

/-- Evaluate `Art. 20` (50% additional deduction) vs `Art. 20^1` (10% tax credit) R&D incentives. -/
def evalRdIncentive (inp : RdIncentiveInput) : Verdict RdIncentiveResult :=
  match inp.performedInRoEuOrEea, inp.appliedResearchOrExpDev, inp.stateAidCompliant with
  | some false, _, _ =>
      .value { additionalDeductionBani := 0, acceleratedDepreciationAllowed := false
               grossTaxCreditBani := 0, creditUsedAgainstCurrentTaxBani := 0
               excessRefundableReceivableBani := 0, carryForwardPrescriptionYears := 0
               canOffsetPillar2OrWht := false }
  | _, some false, _ =>
      .value { additionalDeductionBani := 0, acceleratedDepreciationAllowed := false
               grossTaxCreditBani := 0, creditUsedAgainstCurrentTaxBani := 0
               excessRefundableReceivableBani := 0, carryForwardPrescriptionYears := 0
               canOffsetPillar2OrWht := false }
  | _, _, some false =>
      .value { additionalDeductionBani := 0, acceleratedDepreciationAllowed := false
               grossTaxCreditBani := 0, creditUsedAgainstCurrentTaxBani := 0
               excessRefundableReceivableBani := 0, carryForwardPrescriptionYears := 0
               canOffsetPillar2OrWht := false }
  | none, _, _ => .blocked (.missing [.historicalText 20 2])
  | _, none, _ => .blocked (.missing [.historicalText 20 3])
  | _, _, none => .blocked (.missing [.historicalText 20 2])
  | some true, some true, some true =>
      -- Note: inp.projectObjectivesAchieved does NOT reduce or recalculate the incentive (Art. 20(6))
      match inp.choice with
      | .additionalDeduction50PctArt20 =>
          let addDed : Rat := ((inp.eligibleRdExpensesBani : Nat) : Rat) / 2
          .value { additionalDeductionBani := addDed
                   acceleratedDepreciationAllowed := true
                   grossTaxCreditBani := 0
                   creditUsedAgainstCurrentTaxBani := 0
                   excessRefundableReceivableBani := 0
                   carryForwardPrescriptionYears := 0
                   canOffsetPillar2OrWht := false }
      | .taxCredit10PctArt20s1 =>
          let credit : Rat := ((inp.eligibleRdExpensesBani : Nat) : Rat) / 10
          let availTax : Rat := ((inp.taxAfterPriorCreditsBani : Nat) : Rat)
          let used : Rat := minRat credit availTax
          let excess : Rat := maxRat 0 (credit - availTax)
          .value { additionalDeductionBani := 0
                   acceleratedDepreciationAllowed := true -- Art. 20^1(8)
                   grossTaxCreditBani := credit
                   creditUsedAgainstCurrentTaxBani := used
                   excessRefundableReceivableBani := excess
                   carryForwardPrescriptionYears := 4     -- Art. 20^1(5)-(7)
                   canOffsetPillar2OrWht := false }       -- Art. 20^1(5)

/-- `Art. 21` IFRS retained-earnings adjustment categories. -/
inductive IfrsRetainedEarningsKind where
  | inflationFixedAssetsMaintainedDistinct       -- lit. a) pct. 1 -> reserve taxed per Art. 26(5)
  | inflationFixedAssetsNotMaintainedPrevDed     -- lit. a) pct. 2(i) -> taxed on use per Art. 26(5)
  | inflationFixedAssetsNotMaintainedLaterDed    -- lit. a) pct. 2(ii) -> taxed concomitantly with dep/disposal
  | inflationOtherAssetsCredit                   -- lit. a) pct. 3 -> neutral
  | inflationOtherLiabilitiesDebit               -- lit. a) pct. 4 -> neutral
  | otherAdjCancelDeductedExpense                -- lit. b) pct. 1 -> revenue-like
  | otherAdjRevenueItem (exemptArt23Or24 : Bool) -- lit. b) pct. 2 -> revenue-like unless Art. 23/24
  | otherAdjExpenseItem (dedArt25Or26 : Bool)    -- lit. b) pct. 3 -> expense-like only if Art. 25/26
  | otherAdjCancelNonDeductedExpense             -- lit. b) pct. 4 -> neutral
  | otherAdjCancelNonTaxableRevenue              -- lit. b) pct. 5 -> neutral
  | otherAdjCancelTaxableRevenue                 -- lit. b) pct. 6 -> expense-like
  | provisionRestatementCancelNonDed             -- lit. c) -> neutral
  | provisionRestatementCreateIfrs               -- lit. c) -> neutral (not expense-like)
deriving DecidableEq, Repr

/-- Fiscal timing / classification under `Art. 21`. -/
inductive IfrsTaxTiming where
  | reserveTaxedOnUseArt26s5
  | taxedConcomitantWithDepOrDisposal
  | immediateRevenueLikeItem
  | immediateExpenseLikeItem
  | taxNeutral
deriving DecidableEq, Repr

/-- Exact `Art. 21` IFRS retained-earnings fiscal timing classification (`lit. a)–c)`). -/
def evalArt21IfrsRetainedEarnings : IfrsRetainedEarningsKind → IfrsTaxTiming
  | .inflationFixedAssetsMaintainedDistinct => .reserveTaxedOnUseArt26s5
  | .inflationFixedAssetsNotMaintainedPrevDed => .reserveTaxedOnUseArt26s5
  | .inflationFixedAssetsNotMaintainedLaterDed => .taxedConcomitantWithDepOrDisposal
  | .inflationOtherAssetsCredit => .taxNeutral
  | .inflationOtherLiabilitiesDebit => .taxNeutral
  | .otherAdjCancelDeductedExpense => .immediateRevenueLikeItem
  | .otherAdjRevenueItem true => .taxNeutral
  | .otherAdjRevenueItem false => .immediateRevenueLikeItem
  | .otherAdjExpenseItem true => .immediateExpenseLikeItem
  | .otherAdjExpenseItem false => .taxNeutral
  | .otherAdjCancelNonDeductedExpense => .taxNeutral
  | .otherAdjCancelNonTaxableRevenue => .taxNeutral
  | .otherAdjCancelTaxableRevenue => .immediateExpenseLikeItem -- lit. b) pct. 6
  | .provisionRestatementCancelNonDed => .taxNeutral
  | .provisionRestatementCreateIfrs => .taxNeutral

/-- `Art. 22^1`: 10-year CIT exemption for exclusive R&D / innovation taxpayers (OG 57/2002). -/
structure Art22s1RdExemptionInput where
  exclusiveRdInnovationAndAncillary : Option Bool
  activityYearNumber : Option Nat -- 1-indexed year of activity (exempt if 1 <= y <= 10)
  stateAidCompliant : Option Bool
deriving DecidableEq, Repr

def evalArt22s1RdExemption (inp : Art22s1RdExemptionInput) : Verdict Bool :=
  match inp.exclusiveRdInnovationAndAncillary, inp.stateAidCompliant with
  | some false, _ => .value false
  | _, some false => .value false
  | none, _ => .blocked (.missing [.historicalText 2201 0])
  | _, none => .blocked (.missing [.historicalText 2201 0])
  | some true, some true =>
      match inp.activityYearNumber with
      | none => .blocked (.missing [.historicalText 2201 0])
      | some yr =>
          if yr == 0 then .blocked (.conflict 2201 1601)
          else .value (decide (yr ≤ 10))

/-- `Art. 23` non-taxable income categories (`lit. a)–s)`). -/
inductive Art23IncomeItem where
  | domesticDividend                                   -- lit. a)
  | thirdCountryDttDividend (hasDtt : Bool) (foreignPaysCit : Bool)
      (holdingBps : Nat) (uninterruptedOneYear : Bool) -- lit. b)
  | bonusSharesCapitalIncrease (isDisposed : Bool) (art23ijMet : Bool) -- lit. c)
  | reversalNonDeductibleExpenseOrProvision            -- lit. d)
  | ifrsDeferredTaxIncome                              -- lit. e)
  | ifrsInvPropertyBioFvGain (realizedDepOrDisposal : Bool) -- lit. f)
  | revaluationGainOffsettingPriorDecrease             -- lit. g)
  | statutoryTreatyExemptIncome                        -- lit. h)
  | participationCapitalGain (targetRoOrDtt : Bool) (sellerNonDttForeign : Bool)
      (holdingBps : Nat) (uninterruptedOneYear : Bool) -- lit. i)
  | participationLiquidationGain (targetRoOrDtt : Bool)
      (holdingBps : Nat) (uninterruptedOneYear : Bool) -- lit. j)
  | wasteManagementCollectedSums                       -- lit. k)
  | restitutionPaymentTitles                           -- lit. l)
  | echrDamages                                        -- lit. m)
  | foreignPeIncomeDttExemptionMethod                  -- lit. n)
  | shareCapitalReductionContributionReturn            -- lit. o)
  | devBankUnpaidCapitalReversal                       -- lit. p)
  | rdExcessTaxCreditArt20s1                           -- lit. r)
  | fiscalComplianceBonification                       -- lit. s)
deriving DecidableEq, Repr

/-- Determine if an income item is non-taxable under `Art. 23`. -/
def isNonTaxableArt23 : Art23IncomeItem → Bool
  | .domesticDividend => true
  | .thirdCountryDttDividend hasDtt paysCit bps oneYr =>
      hasDtt && paysCit && decide (1000 ≤ bps) && oneYr
  | .bonusSharesCapitalIncrease isDisposed ijMet => !isDisposed || ijMet
  | .reversalNonDeductibleExpenseOrProvision => true
  | .ifrsDeferredTaxIncome => true
  | .ifrsInvPropertyBioFvGain realized => !realized
  | .revaluationGainOffsettingPriorDecrease => true
  | .statutoryTreatyExemptIncome => true
  | .participationCapitalGain targetOk sellerNonDtt bps oneYr =>
      targetOk && !sellerNonDtt && decide (1000 ≤ bps) && oneYr
  | .participationLiquidationGain targetOk bps oneYr =>
      targetOk && decide (1000 ≤ bps) && oneYr
  | .wasteManagementCollectedSums => true
  | .restitutionPaymentTitles => true
  | .echrDamages => true
  | .foreignPeIncomeDttExemptionMethod => true
  | .shareCapitalReductionContributionReturn => true
  | .devBankUnpaidCapitalReversal => true
  | .rdExcessTaxCreditArt20s1 => true
  | .fiscalComplianceBonification => true

/-- Input for `Art. 24` EU Parent-Subsidiary Directive (2011/96/EU) dividend exemption. -/
structure Art24EuDividendInput where
  subsidiaryInEuMemberState : Option Bool
  subsidiaryAnnex1FormAndResidency : Option Bool -- Art. 24(5)(b)(1)-(2)
  subsidiaryAnnex2CitNoOption : Option Bool      -- Art. 24(5)(b)(3)
  parentQualifyingFormAndCit : Option Bool       -- Art. 24(1)(a)(1)-(2) or (b)(1)-(3)
  holdingBps : Option Nat                        -- minimum 10% = 1000 bps
  uninterruptedOneYearAtRecording : Option Bool  -- Art. 24(1)(a)(4) / (b)(5)
  oneYearCompletedLater : Bool                   -- Art. 24(2) retroactive rectifying return
  isLiquidationDistribution : Option Bool        -- Art. 24(3) exclusion
  isDeductibleAtSubsidiary : Option Bool         -- Art. 24(4) anti-hybrid exclusion
  nonGenuineArrangementFlag : Bool               -- Art. 24(6) GAAR
  txnId : Nat
deriving DecidableEq, Repr

/-- Outcome for `Art. 24` EU Parent-Subsidiary dividend treatment. -/
inductive Art24DividendOutcome where
  | exemptImmediate            -- Art. 24(1)
  | taxableThenRetroExempt     -- Art. 24(2): taxable now, rectifying D101 once 1 yr met
  | taxable
deriving DecidableEq, Repr

/-- Evaluate `Art. 24` EU Parent-Subsidiary dividend exemption (with GAAR `ask` and Art. 24(2) deferral). -/
def evalArt24EuParentSub (inp : Art24EuDividendInput) : Verdict Art24DividendOutcome :=
  -- Hard disqualifiers short-circuit before checking remaining facts
  match inp.isLiquidationDistribution, inp.isDeductibleAtSubsidiary with
  | some true, _ => .value .taxable -- Art. 24(3)
  | _, some true => .value .taxable -- Art. 24(4)
  | none, _ => .blocked (.missing [.historicalText 24 3])
  | _, none => .blocked (.missing [.historicalText 24 4])
  | some false, some false =>
      match inp.subsidiaryInEuMemberState, inp.subsidiaryAnnex1FormAndResidency,
            inp.subsidiaryAnnex2CitNoOption, inp.parentQualifyingFormAndCit,
            inp.holdingBps, inp.uninterruptedOneYearAtRecording with
      | some false, _, _, _, _, _ => .value .taxable
      | _, some false, _, _, _, _ => .value .taxable
      | _, _, some false, _, _, _ => .value .taxable
      | _, _, _, some false, _, _ => .value .taxable
      | _, _, _, _, some bps, _ =>
          if bps < 1000 then .value .taxable
          else
            match inp.subsidiaryInEuMemberState, inp.subsidiaryAnnex1FormAndResidency,
                  inp.subsidiaryAnnex2CitNoOption, inp.parentQualifyingFormAndCit,
                  inp.uninterruptedOneYearAtRecording with
            | some true, some true, some true, some true, some oneYr =>
                let baseOutcome : Art24DividendOutcome :=
                  if oneYr then .exemptImmediate
                  else if inp.oneYearCompletedLater then .taxableThenRetroExempt
                  else .taxable
                if inp.nonGenuineArrangementFlag then
                  .ask (.artificialTransaction inp.txnId) (.value .taxable) (.value baseOutcome)
                else .value baseOutcome
            | _, _, _, _, _ => .blocked (.missing [.historicalText 24 1])
      | _, _, _, _, none, _ => .blocked (.missing [.historicalText 24 1])

/-!
## 4. Leasing, Fiducie, Tax Losses, Associations, Foreign PE Losses & ATAD2 Anti-Hybrid (Arts. 29, 30, 31, 34, 40, 40^6–40^8)
-/

/-- Lease accounting regime & contract kind (`Art. 29`). -/
inductive LeaseKindArt29 where
  | financialNonIfrs                                              -- Art. 29(1)-(3)
  | operatingNonIfrs                                              -- Art. 29(1)-(3)
  | ifrsTransferOrPurchaseOption                                  -- Art. 29(4)(a)
  | ifrsNonTransfer (amortOverLeaseTerm : Bool) (isArt28s4NonC : Bool) -- Art. 29(4)(b)
  | ifrsShortTermOrLowValueExempt                                 -- Art. 29(5)
deriving DecidableEq, Repr

/-- Fiscal owner for depreciation purposes under `Art. 29`. -/
inductive LeaseFiscalOwner where
  | lesseeUser
  | lessor
  | noneExpensedDirectly
deriving DecidableEq, Repr

/-- Depreciation duration & deduction rule under `Art. 29`. -/
inductive LeaseDeductionRule where
  | depArt28AndInterest (subjectToArt40s2 : Bool)
  | leaseRentDeductible
  | rouDepOverLeaseTermAndInterestArt40s2
  | rouDepOverUnderlyingArt28AndInterestArt40s2
  | shortTermLowValueDirectlyDeductible
deriving DecidableEq, Repr

structure LeaseOutcomeArt29 where
  economicOwner : LeaseFiscalOwner
  deductionRule : LeaseDeductionRule
  art22ReinvestedProfitEligible : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 29` financial vs operating leasing and IFRS 16 ROU tax treatment. -/
def evalLeasingArt29 : LeaseKindArt29 → LeaseOutcomeArt29
  | .financialNonIfrs =>
      { economicOwner := .lesseeUser
        deductionRule := .depArt28AndInterest false
        art22ReinvestedProfitEligible := true }
  | .operatingNonIfrs =>
      { economicOwner := .lessor
        deductionRule := .leaseRentDeductible
        art22ReinvestedProfitEligible := false }
  | .ifrsTransferOrPurchaseOption =>
      { economicOwner := .lesseeUser
        deductionRule := .rouDepOverUnderlyingArt28AndInterestArt40s2
        art22ReinvestedProfitEligible := true } -- Art. 29(4)(d)
  | .ifrsNonTransfer amortOverLease isArt28s4NonC =>
      let rule :=
        if amortOverLease || isArt28s4NonC then .rouDepOverLeaseTermAndInterestArt40s2
        else .rouDepOverUnderlyingArt28AndInterestArt40s2
      { economicOwner := .lesseeUser
        deductionRule := rule
        art22ReinvestedProfitEligible := false }
  | .ifrsShortTermOrLowValueExempt =>
      { economicOwner := .noneExpensedDirectly
        deductionRule := .shortTermLowValueDirectlyDeductible
        art22ReinvestedProfitEligible := false }

/-- Beneficiary identity in a Romanian Civil Code fiducie contract (`Art. 30`). -/
inductive FiducieBeneficiary where
  | settlorConstituitor -- Art. 30(1): tax-neutral transfer + basis carryover
  | trusteeFiduciar     -- Art. 30(2): transfer expenses non-deductible
  | thirdParty          -- Art. 30(2): transfer expenses non-deductible
deriving DecidableEq, Repr

/-- Fiscal outcome of a fiducie transfer (`Art. 30(1)-(2)`). -/
structure FiducieOutcomeArt30 where
  transferTaxNeutral : Bool
  carryoverFiscalBasisBani : Option Bani
  transferExpensesDeductible : Bool
  quarterlyPassThroughToSettlor : Bool
deriving DecidableEq, Repr

def evalFiducieArt30 (beneficiary : FiducieBeneficiary) (settlorAssetTaxBasisBani : Bani) :
    FiducieOutcomeArt30 :=
  match beneficiary with
  | .settlorConstituitor =>
      { transferTaxNeutral := true
        carryoverFiscalBasisBani := some settlorAssetTaxBasisBani
        transferExpensesDeductible := true
        quarterlyPassThroughToSettlor := true }
  | .trusteeFiduciar | .thirdParty =>
      { transferTaxNeutral := false
        carryoverFiscalBasisBani := none
        transferExpensesDeductible := false
        quarterlyPassThroughToSettlor := false }

/-- `Art. 31(1), (7), (8)` tax-loss carry-forward bucket (pre-2024 7-yr vs 2024+ 5-yr, both subject to 70% cap). -/
structure TaxLossRecoveryInput where
  currentYearTaxableProfitBani : Bani -- pre-loss taxable profit
  pre2024UnexpiredLossBani : Nat      -- remaining unexpired losses from years < 2024 (7-yr window, Art. 31(7))
  post2024UnexpiredLossBani : Nat     -- remaining unexpired losses from years >= 2024 (5-yr window, Art. 31(1))
deriving DecidableEq, Repr

structure TaxLossRecoveryResult where
  seventyPctCapBani : Rat
  pre2024RecoveredBani : Rat          -- FIFO: older pre-2024 losses recovered first
  post2024RecoveredBani : Rat
  totalRecoveredBani : Rat
  remainingTaxableProfitBani : Rat
deriving DecidableEq, Repr

/-- Compute FIFO 70%-capped cumulative loss recovery under `Art. 31(1), (7), (8)`. -/
def evalTaxLossCarryForward (inp : TaxLossRecoveryInput) : TaxLossRecoveryResult :=
  if inp.currentYearTaxableProfitBani ≤ 0 then
    { seventyPctCapBani := 0
      pre2024RecoveredBani := 0
      post2024RecoveredBani := 0
      totalRecoveredBani := 0
      remainingTaxableProfitBani := (inp.currentYearTaxableProfitBani : Rat) }
  else
    let prof : Rat := (inp.currentYearTaxableProfitBani : Rat)
    let cap : Rat := prof * (70 : Rat) / 100
    let preAvail : Rat := (inp.pre2024UnexpiredLossBani : Rat)
    let postAvail : Rat := (inp.post2024UnexpiredLossBani : Rat)
    let preRec : Rat := minRat preAvail cap
    let capLeft : Rat := maxRat 0 (cap - preRec)
    let postRec : Rat := minRat postAvail capLeft
    let totalRec : Rat := preRec + postRec
    { seventyPctCapBani := cap
      pre2024RecoveredBani := preRec
      post2024RecoveredBani := postRec
      totalRecoveredBani := totalRec
      remainingTaxableProfitBani := prof - totalRec }

/-- `Art. 31(1)` vs `(7)` carry-forward horizon in consecutive fiscal years (5 years for 2024+, 7 years for pre-2024). -/
def lossCarryForwardWindowYears (lossOriginYear : Nat) : Nat :=
  if lossOriginYear < 2024 then 7 else 5

/-- `Art. 31(2)-(3)` proportional loss transfer in merger/division/spin-off (exact rational bani). -/
def evalReorgLossShare (totalLossBani : Nat) (transferredAssetsBani : Nat) (totalAssetsBani : Nat) :
    Verdict Rat :=
  if totalAssetsBani == 0 then .blocked (.conflict 3102 3103)
  else if totalAssetsBani < transferredAssetsBani then .blocked (.conflict 3102 3103)
  else .value (((totalLossBani : Rat) * (transferredAssetsBani : Rat)) / (totalAssetsBani : Rat))

/-- `Art. 34(1)-(2)` association without legal personality member contract share (in basis points, 10000 = 100%). -/
structure AssociationMemberShare where
  memberId : Nat
  shareBps : Nat
deriving DecidableEq, Repr

structure AssociationMemberAllocation where
  memberId : Nat
  allocatedRevenueBani : Rat
  allocatedExpenseBani : Rat
  allocatedNetBani : Rat
deriving DecidableEq, Repr

/-- Allocate association revenue and expenses pro-rata per member (`Art. 34(1)-(2)`). -/
def allocateAssociationMember (revBani expBani : Bani) (m : AssociationMemberShare) :
    AssociationMemberAllocation :=
  let factor : Rat := (m.shareBps : Rat) / 10000
  let allocRev : Rat := (revBani : Rat) * factor
  let allocExp : Rat := (expBani : Rat) * factor
  { memberId := m.memberId
    allocatedRevenueBani := allocRev
    allocatedExpenseBani := allocExp
    allocatedNetBani := allocRev - allocExp }

/-- Sum of `shareBps` across association members. -/
def totalShareBps : List AssociationMemberShare → Nat
  | [] => 0
  | m :: ms => m.shareBps + totalShareBps ms

/-- Evaluate `Art. 34` allocation for all members, blocking if contract shares do not sum to 100% (`10000` bps). -/
def evalAssociationArt34 (revBani expBani : Bani) (members : List AssociationMemberShare) :
    Verdict (List AssociationMemberAllocation) :=
  if members.isEmpty then .blocked (.missing [.historicalText 34 1])
  else if totalShareBps members != 10000 then .blocked (.conflict 3401 3402)
  else .value (members.map (allocateAssociationMember revBani expBani))

/-- `Art. 40` foreign PE loss ring-fencing input.
    Applies to a PE in a state that is NOT EU, NOT EFTA, OR has NO DTT with Romania. -/
structure ForeignPeLossArt40Input where
  peInEuMemberState : Option Bool
  peInEftaState : Option Bool
  hasDttWithRomania : Option Bool
  peLossOriginYear : Nat
  currentYear : Nat
  peLossBani : Nat
  samePeSameSourceProfitBani : Nat
  domesticRoProfitBani : Nat
deriving DecidableEq, Repr

structure ForeignPeLossArt40Result where
  isRingFencedArt40 : Bool
  withinFiveYearWindow : Bool
  offsetAgainstSamePeBani : Nat
  offsetAgainstDomesticRoBani : Nat
  carryForwardRemainingBani : Nat
deriving DecidableEq, Repr

/-- Evaluate `Art. 40` foreign PE loss ring-fencing (5 consecutive FY carry-forward, same PE & source only). -/
def evalForeignPeLossArt40 (inp : ForeignPeLossArt40Input) : Verdict ForeignPeLossArt40Result :=
  if inp.currentYear < inp.peLossOriginYear then
    .blocked (.conflict 4000 1601)
  else
    match inp.peInEuMemberState, inp.peInEftaState, inp.hasDttWithRomania with
    | none, _, _ => .blocked (.missing [.historicalText 40 0])
    | _, none, _ => .blocked (.missing [.historicalText 40 0])
    | _, _, none => .blocked (.missing [.historicalText 40 0])
    | some isEu, some isEfta, some hasDtt =>
        let ringFenced : Bool := (!isEu && !isEfta) || !hasDtt
        let elapsed : Nat := inp.currentYear - inp.peLossOriginYear
        let inWindow : Bool := decide (elapsed ≤ 5)
        if ringFenced then
          let offsetSame : Nat :=
            if inWindow then Nat.min inp.peLossBani inp.samePeSameSourceProfitBani else 0
          .value { isRingFencedArt40 := true
                   withinFiveYearWindow := inWindow
                   offsetAgainstSamePeBani := offsetSame
                   offsetAgainstDomesticRoBani := 0 -- NEVER offsets domestic RO profit!
                   carryForwardRemainingBani := inp.peLossBani - offsetSame }
        else
          -- Not ring-fenced under Art. 40 (EU/EFTA + DTT credit-method PE loss)
          let offsetSame : Nat := Nat.min inp.peLossBani inp.samePeSameSourceProfitBani
          let remAfterPe : Nat := inp.peLossBani - offsetSame
          let offsetDom : Nat := Nat.min remAfterPe inp.domesticRoProfitBani
          .value { isRingFencedArt40 := false
                   withinFiveYearWindow := inWindow
                   offsetAgainstSamePeBani := offsetSame
                   offsetAgainstDomesticRoBani := offsetDom
                   carryForwardRemainingBani := remAfterPe - offsetDom }

/-- `Art. 40^6(1)` ATAD2 double-deduction hybrid mismatch input. -/
structure HybridDoubleDedInput where
  roIsInvestorJurisdiction : Bool -- true -> Art. 40^6(1)(a), false -> Art. 40^6(1)(b)
  otherJurisdictionAllowedDeduction : Option Bool
  duplicatedAmountBani : Nat
  dualInclusionIncomeBani : Nat -- Art. 40^6(1)(c) offset
deriving DecidableEq, Repr

structure HybridAdjustmentResult where
  disallowedDeductionBani : Nat
  addedTaxableIncomeBani : Nat
  allowedNetDeductionBani : Nat
deriving DecidableEq, Repr

/-- Evaluate `Art. 40^6(1)` ATAD2 double-deduction mismatch (primary investor denial, secondary payer denial, dual-inclusion offset). -/
def evalHybridDoubleDeduction (inp : HybridDoubleDedInput) : Verdict HybridAdjustmentResult :=
  match inp.otherJurisdictionAllowedDeduction with
  | none => .blocked (.missing [.historicalText 4006 1])
  | some false =>
      .value { disallowedDeductionBani := 0
               addedTaxableIncomeBani := 0
               allowedNetDeductionBani := inp.duplicatedAmountBani }
  | some true =>
      -- Both (a) investor and (b) payer/hybrid disallow duplicated amount exceeding dual-inclusion income (c)
      let allowed : Nat := Nat.min inp.duplicatedAmountBani inp.dualInclusionIncomeBani
      let disallowed : Nat := inp.duplicatedAmountBani - allowed
      .value { disallowedDeductionBani := disallowed
               addedTaxableIncomeBani := 0
               allowedNetDeductionBani := allowed }

/-- `Art. 40^6(2)-(5)` ATAD2 deduction-without-inclusion & imported mismatch input. -/
structure HybridDniInput where
  evalDay : Day
  roIsPayer : Bool                       -- true -> Art. 40^6(2)(a), false -> Art. 40^6(2)(b)
  mismatchPaymentBani : Nat
  payerJurisdictionDeducted : Option Bool
  isExcludedArt40s6s4a : Bool            -- Art. 40^6(4)(a) exclusion for secondary rule (2)(b)
  isBankingLossAbsorbInstrument : Bool   -- Art. 40^6(4)(b) exclusion valid ONLY <= 2022-12-31 per (5)!
  isImportedMismatch : Bool              -- Art. 40^6(3)
  otherStateEquivalentAdjustment : Bool  -- Art. 40^6(3) exception
deriving DecidableEq, Repr

/-- Evaluate `Art. 40^6(2)-(5)` ATAD2 deduction-without-inclusion and imported-mismatch rules. -/
def evalHybridDniArt40s6 (inp : HybridDniInput) : Verdict HybridAdjustmentResult :=
  let bankExclusionActive : Bool :=
    inp.isBankingLossAbsorbInstrument && decide (inp.evalDay ≤ ymd 2022 12 31)
  if inp.isImportedMismatch then
    if inp.otherStateEquivalentAdjustment then
      .value { disallowedDeductionBani := 0, addedTaxableIncomeBani := 0
               allowedNetDeductionBani := inp.mismatchPaymentBani }
    else
      .value { disallowedDeductionBani := inp.mismatchPaymentBani, addedTaxableIncomeBani := 0
               allowedNetDeductionBani := 0 }
  else if bankExclusionActive then
    .value { disallowedDeductionBani := 0, addedTaxableIncomeBani := 0
             allowedNetDeductionBani := inp.mismatchPaymentBani }
  else if inp.roIsPayer then
    -- Primary rule Art. 40^6(2)(a): deny payer deduction
    .value { disallowedDeductionBani := inp.mismatchPaymentBani, addedTaxableIncomeBani := 0
             allowedNetDeductionBani := 0 }
  else
    -- Secondary rule Art. 40^6(2)(b): include in payee taxable income unless excluded by (4)(a)
    if inp.isExcludedArt40s6s4a then
      .value { disallowedDeductionBani := 0, addedTaxableIncomeBani := 0
               allowedNetDeductionBani := 0 }
    else
      match inp.payerJurisdictionDeducted with
      | none => .blocked (.missing [.historicalText 4006 2])
      | some false =>
          .value { disallowedDeductionBani := 0, addedTaxableIncomeBani := 0
                   allowedNetDeductionBani := 0 }
      | some true =>
          .value { disallowedDeductionBani := 0, addedTaxableIncomeBani := inp.mismatchPaymentBani
                   allowedNetDeductionBani := 0 }

/-- `Art. 40^6(6)` disregarded PE inclusion (included in RO base unless DTT exempts). -/
def evalDisregardedPeInclusionArt40s6s6 (exemptUnderDtt : Bool) (disregardedPeIncomeBani : Nat) : Nat :=
  if exemptUnderDtt then 0 else disregardedPeIncomeBani

/-- `Art. 40^7` ATAD2 reverse hybrid entity input (`≥ 50%` non-resident associated ownership). -/
structure ReverseHybridArt40s7Input where
  nonResAssociatedHoldingBps : Option Nat       -- >= 5000 bps (50%) voting/capital/profit
  investorJurisdictionTreatsAsTaxpayer : Option Bool
  isWidelyHeldDiversifiedCiv : Option Bool      -- Art. 40^7(2) CIV carve-out
  entityIncomeBani : Nat
  alreadyTaxedElsewhereBani : Nat
deriving DecidableEq, Repr

structure ReverseHybridArt40s7Result where
  deemedRoCitResident : Bool
  roTaxableIncomeBani : Nat
deriving DecidableEq, Repr

/-- Evaluate `Art. 40^7(1)-(2)` reverse hybrid entity deemed CIT residency in Romania. -/
def evalReverseHybridArt40s7 (inp : ReverseHybridArt40s7Input) : Verdict ReverseHybridArt40s7Result :=
  match inp.isWidelyHeldDiversifiedCiv with
  | some true => .value { deemedRoCitResident := false, roTaxableIncomeBani := 0 } -- Art. 40^7(2)
  | none => .blocked (.missing [.historicalText 4007 2])
  | some false =>
      match inp.nonResAssociatedHoldingBps, inp.investorJurisdictionTreatsAsTaxpayer with
      | some bps, _ =>
          if bps < 5000 then
            .value { deemedRoCitResident := false, roTaxableIncomeBani := 0 }
          else
            match inp.investorJurisdictionTreatsAsTaxpayer with
            | none => .blocked (.missing [.historicalText 4007 1])
            | some false => .value { deemedRoCitResident := false, roTaxableIncomeBani := 0 }
            | some true =>
                let untaxed : Nat := inp.entityIncomeBani - Nat.min inp.entityIncomeBani inp.alreadyTaxedElsewhereBani
                .value { deemedRoCitResident := true, roTaxableIncomeBani := untaxed }
      | none, some false => .value { deemedRoCitResident := false, roTaxableIncomeBani := 0 }
      | none, _ => .blocked (.missing [.historicalText 4007 1])

/-- `Art. 40^8` ATAD2 dual tax-residence deduction mismatch input. -/
structure DualResidenceArt40s8Input where
  dualResidentRoAndOther : Bool
  otherJurisdictionIsEuMemberState : Bool
  dttTieBreakAllocatesAwayFromRo : Option Bool
  otherAllowsNonDualInclusionOffset : Option Bool
  deductionAmountBani : Nat
deriving DecidableEq, Repr

/-- Evaluate `Art. 40^8` dual-residence deduction denial in Romania. -/
def evalDualResidenceMismatchArt40s8 (inp : DualResidenceArt40s8Input) : Verdict Nat :=
  if !inp.dualResidentRoAndOther then .value 0
  else if inp.otherJurisdictionIsEuMemberState then
    match inp.dttTieBreakAllocatesAwayFromRo, inp.otherAllowsNonDualInclusionOffset with
    | some true, _ => .value inp.deductionAmountBani -- EU DTT tie-break away from RO -> deny full deduction
    | _, some true => .value inp.deductionAmountBani
    | some false, some false => .value 0
    | none, _ => .blocked (.missing [.historicalText 4008 0])
    | _, none => .blocked (.missing [.historicalText 4008 0])
  else
    match inp.otherAllowsNonDualInclusionOffset with
    | none => .blocked (.missing [.historicalText 4008 0])
    | some true => .value inp.deductionAmountBani
    | some false => .value 0

/-!
## 5. CIT Payment Regimes, D101 Deadlines, Domestic Dividend WHT, Exemption Losses, Transitional & Bank IFRS (Arts. 41–46)
-/

/-- Quarter selector (`1..4`). -/
inductive FiscalQuarter where
  | q1 | q2 | q3 | q4
deriving DecidableEq, Repr

/-- CIT declaration & payment system determined under `Art. 41(1)-(17)`. -/
inductive CitPaymentRegime where
  | quarterlyActual                           -- Art. 41(1), (5)(c), (6)
  | annualWithQuarterlyAnticipated            -- Art. 41(2), (4), (8)
  | annualWithAccountingProfitQ1ToQ3          -- Art. 41(7) banks/new/loss, (10) yr-2 after loss
  | annualOnlyNoQuarterly                     -- Art. 41(5)(a) Art. 15 entities, (5)(b) agriculture
  | liquidationSingleReturn                   -- Art. 41(16)
  | dissolutionWithoutLiquidationFinal        -- Art. 41(17)
deriving DecidableEq, Repr

/-- Input for determining the applicable `Art. 41` CIT declaration & payment regime. -/
structure CitRegimeInput where
  isLiquidationPeriod : Bool                     -- Art. 41(16) & (1) final sentence
  isDissolutionWithoutLiquidation : Bool         -- Art. 41(17)
  isCreditInstitutionOrRoBranch : Bool           -- Art. 41(4)
  isArt15Entity : Bool                           -- Art. 41(5)(a)
  isMajorityAgricultureCropsOrchardsVine : Bool  -- Art. 41(5)(b)
  isArt13s1dNonResRealEstateShares : Bool        -- Art. 41(5)(c)
  electedAnnualAnticipated : Bool                -- Art. 41(2)-(3)
  inSecondYearOfMandatoryLockIn : Bool           -- Art. 41(10)
  priorYearNewlyIncorporatedNonReorg : Bool      -- Art. 41(6)(a)
  priorYearLossOrZeroCit : Bool                  -- Art. 41(6)(b), (7), (10)
  priorYearExemptNowTaxableArt41s11 : Bool       -- Art. 41(11) exception to (6)(b)
  priorYearTemporarilyInactive : Bool            -- Art. 41(6)(c)
  priorYearMicroenterprise : Bool                -- Art. 41(6)(d), (7)
deriving DecidableEq, Repr

/-- Determine the statutory `Art. 41` CIT payment regime (with conflict detection on mutually exclusive statuses). -/
def evalCitPaymentRegime (inp : CitRegimeInput) : Verdict CitPaymentRegime :=
  if inp.isLiquidationPeriod && inp.isDissolutionWithoutLiquidation then
    .blocked (.conflict 4116 4117)
  else if inp.isLiquidationPeriod then .value .liquidationSingleReturn
  else if inp.isDissolutionWithoutLiquidation then .value .dissolutionWithoutLiquidationFinal
  else if inp.isCreditInstitutionOrRoBranch then
    -- Art. 41(4) mandatory annual + anticipated; Art. 41(7) accounting-profit fallback for Q1-Q3
    let bankFallback :=
      inp.priorYearNewlyIncorporatedNonReorg || inp.priorYearLossOrZeroCit || inp.priorYearMicroenterprise
    if bankFallback then .value .annualWithAccountingProfitQ1ToQ3
    else .value .annualWithQuarterlyAnticipated
  else if inp.isArt15Entity || inp.isMajorityAgricultureCropsOrchardsVine then
    .value .annualOnlyNoQuarterly
  else if inp.isArt13s1dNonResRealEstateShares then
    .value .quarterlyActual
  else if inp.electedAnnualAnticipated then
    if inp.inSecondYearOfMandatoryLockIn && inp.priorYearLossOrZeroCit then
      .value .annualWithAccountingProfitQ1ToQ3 -- Art. 41(10)
    else
      let disqualifiedByArt41s6 :=
        inp.priorYearNewlyIncorporatedNonReorg ||
        (inp.priorYearLossOrZeroCit && !inp.priorYearExemptNowTaxableArt41s11) ||
        inp.priorYearTemporarilyInactive ||
        inp.priorYearMicroenterprise
      if disqualifiedByArt41s6 then .value .quarterlyActual
      else .value .annualWithQuarterlyAnticipated
  else
    .value .quarterlyActual

/-- Input for exact quarterly anticipated CIT payment (`Art. 41(7)-(11), (10^1), (15)(b)` & `Art. 45(8)`). -/
structure AnticipatedPaymentInput where
  fyStartYear : Nat
  quarter : FiscalQuarter
  regime : CitPaymentRegime
  appliesOug153_2020 : Bool               -- Art. 45(8): 2022..2026 Q1 accounting profit rule
  usesIfrsArt41s9 : Bool                  -- Art. 41(9): exclude Art. 21 impact from prior-year CIT
  priorYearAnnualCitBani : Option Nat     -- Art. 41(8) base
  priorYearArt21IfrsImpactBani : Int      -- subtracted from base if usesIfrsArt41s9
  priorYearExpiredExemptionCitBani : Nat  -- added back under Art. 41(11)
  insCpiBps : Option Nat                  -- INS CPI scaled x10000 (e.g., 10440 = 104.40%)
  periodAccountingProfitBani : Option Bani -- needed for Q1 >= 2026 (Art. 41(10^1)) & Art. 41(7)/(10)
  isFirstModFyStubQuarter : Bool          -- Art. 41(15)(b): 1 or 2 months stub = m/12 * prior-year CIT
  stubMonths : Nat                        -- 1 or 2 when isFirstModFyStubQuarter = true
deriving DecidableEq, Repr

/-- Exact quarterly anticipated CIT payment in bani (`Rat`) under `Art. 41`. -/
def evalAnticipatedPaymentArt41 (inp : AnticipatedPaymentInput) : Verdict Rat :=
  match inp.regime with
  | .annualOnlyNoQuarterly | .liquidationSingleReturn | .dissolutionWithoutLiquidationFinal =>
      .value 0
  | .quarterlyActual =>
      .blocked (.outOfScope 4101) -- quarterly actual uses cumulative fiscal result, not anticipated formula
  | .annualWithAccountingProfitQ1ToQ3 =>
      -- Art. 41(7) & (10): Q1-Q3 = 16% * accounting profit; Q4 finalized in annual D101
      match inp.quarter with
      | .q4 => .value 0
      | .q1 | .q2 | .q3 =>
          match inp.periodAccountingProfitBani with
          | none => .blocked (.missing [.historicalText 41 7])
          | some prof =>
              if prof ≤ 0 then .value 0 else .value (citRate16.exactBani prof)
  | .annualWithQuarterlyAnticipated =>
      let q1UsesAccountingProfit : Bool :=
        (inp.quarter == .q1) &&
        (decide (2026 ≤ inp.fyStartYear) ||
         (inp.appliesOug153_2020 && decide (2022 ≤ inp.fyStartYear && inp.fyStartYear ≤ 2026)))
      if q1UsesAccountingProfit then
        -- Art. 41(10^1) (OUG 8/2026, >= 2026) or Art. 45(8) (OUG 153/2020, 2022..2026)
        match inp.periodAccountingProfitBani with
        | none => .blocked (.missing [.historicalText 41 1001])
        | some prof =>
            if prof ≤ 0 then .value 0 else .value (citRate16.exactBani prof)
      else if inp.isFirstModFyStubQuarter then
        -- Art. 41(15)(b): 1/12 * prior-year CIT * stubMonths (1 or 2)
        if inp.stubMonths == 0 || 2 < inp.stubMonths then .blocked (.conflict 4115 1605)
        else
          match inp.priorYearAnnualCitBani with
          | none => .blocked (.missing [.historicalText 41 15])
          | some baseCit =>
              .value (((baseCit : Rat) * (inp.stubMonths : Rat)) / 12)
      else
        -- Standard Art. 41(8): (1/4) * adjustedPriorYearCit * (INS CPI / 10000)
        match inp.priorYearAnnualCitBani, inp.insCpiBps with
        | none, _ => .blocked (.missing [.historicalText 41 8])
        | _, none => .blocked (.missing [.historicalText 41 8])
        | some rawCit, some cpi =>
            if cpi == 0 then .blocked (.conflict 4108 4120)
            else
              let baseInt : Int :=
                (rawCit : Int) + (inp.priorYearExpiredExemptionCitBani : Int)
                - (if inp.usesIfrsArt41s9 then inp.priorYearArt21IfrsImpactBani else 0)
              let adjBase : Rat := maxRat 0 (baseInt : Rat)
              .value ((adjBase * (cpi : Rat)) / 40000)

/-- Statutory payment deadline for calendar-year quarterly/anticipated CIT (`Art. 41(1), (8), (10^1)`). -/
def calendarCitQuarterDeadline (year : Nat) (q : FiscalQuarter) (isAnticipated : Bool) : Option Day :=
  match q with
  | .q1 => some (ymd (year : Int) 4 25)
  | .q2 => some (ymd (year : Int) 7 25)
  | .q3 => some (ymd (year : Int) 10 25)
  | .q4 => if isAnticipated then some (ymd (year : Int) 12 25) else none -- Q4 actual -> Art. 42 D101!

/-- Helper to add `offsetMonths` to a `(year, month)` pair and take day `dayOfMonth`. -/
def addMonthsDay (y : Nat) (m : Nat) (offsetMonths : Nat) (dayOfMonth : Nat) : Day :=
  let zeroIdx := (m - 1) + offsetMonths
  let y' := y + zeroIdx / 12
  let m' := (zeroIdx % 12) + 1
  ymd (y' : Int) m' dayOfMonth

/-- Input for `Art. 42(1)-(2), (5)` & `Art. 45(21^4)` annual D101 filing deadline. -/
structure D101DeadlineInput where
  fyStartYear : Nat
  isModifiedFy : Bool
  modifiedFyCloseYear : Nat    -- used when isModifiedFy = true
  modifiedFyCloseMonth : Nat   -- 1..12, used when isModifiedFy = true
  appliesOug153_2020 : Bool    -- relevant for pre-2026 FYs (2021..2025)
  isLiquidationArt41s16 : Bool
  isDissolutionNoLiqArt41s17 : Bool
  isExitTaxArt40s3Only : Bool  -- Art. 42(5): excluded from D101 (declared quarterly per Art. 41(17^1))
deriving DecidableEq, Repr

/-- D101 filing obligation outcome under `Art. 42`. -/
inductive D101DeadlineOutcome where
  | dueOnDay (d : Day)
  | dueByFinancialStatementsSubmission -- Art. 41(16)
  | dueByTaxablePeriodClose            -- Art. 41(17)
  | notDeclaredInD101QuarterlyExitTax  -- Art. 42(5) & Art. 41(17^1)
deriving DecidableEq, Repr

/-- Compute the statutory D101 annual return deadline under `Art. 42(1)-(2), (5)` and `Art. 45(21^4)`.
    Starting FY 2026 (`OUG 8/2026`): 25 June (calendar) / 25th of 6th month after modified FY close. -/
def evalD101DeadlineArt42 (inp : D101DeadlineInput) : Verdict D101DeadlineOutcome :=
  if inp.isExitTaxArt40s3Only then .value .notDeclaredInD101QuarterlyExitTax
  else if inp.isLiquidationArt41s16 && inp.isDissolutionNoLiqArt41s17 then
    .blocked (.conflict 4116 4117)
  else if inp.isLiquidationArt41s16 then .value .dueByFinancialStatementsSubmission
  else if inp.isDissolutionNoLiqArt41s17 then .value .dueByTaxablePeriodClose
  else
    let sixMonthRule : Bool :=
      decide (2026 ≤ inp.fyStartYear) ||
      (inp.appliesOug153_2020 && decide (2021 ≤ inp.fyStartYear && inp.fyStartYear ≤ 2025))
    if inp.isModifiedFy then
      if inp.modifiedFyCloseMonth == 0 || 12 < inp.modifiedFyCloseMonth then
        .blocked (.conflict 4202 1605)
      else
        let offset := if sixMonthRule then 6 else 3
        .value (.dueOnDay (addMonthsDay inp.modifiedFyCloseYear inp.modifiedFyCloseMonth offset 25))
    else
      let targetMonth := if sixMonthRule then 6 else 3
      .value (.dueOnDay (ymd ((inp.fyStartYear + 1 : Nat) : Int) targetMonth 25))

/-- `Art. 42(4^1)` & `Art. 56(2^3)` over-redirected sponsorship clawback upon downward tax rectification. -/
def evalRedirectionClawback (alreadyRedirectedBani revisedMaxEligibleBani : Nat) : Nat :=
  if revisedMaxEligibleBani < alreadyRedirectedBani then
    alreadyRedirectedBani - revisedMaxEligibleBani
  else 0

/-- Input for `Art. 43` domestic corporate-to-corporate dividend WHT (`8%` / `10%` / `16%` + `≥ 10%` / `≥ 1 yr` exemption). -/
structure DomesticDividendWhtInput where
  distributionFyStartYear : Nat         -- governing distribution year (per Legea 141/2025 Art. VII & OUG 156/2024)
  isInterimFromPriorYear : Bool         -- true for 2025 interim paid in 2026 (10%) or 2024 interim paid in 2025 (8%)
  grossDividendBani : Nat
  isPaidWithinDistYear : Option Bool    -- Art. 43(2) vs Art. 43(3) unpaid-by-year-end rule
  paymentYear : Option Nat
  paymentMonth : Option Nat             -- 1..12 when paid
  isModifiedFyPayer : Bool
  nextModFyFirstYear : Nat
  nextModFyFirstMonth : Nat             -- 1..12 for Art. 43(3) modified-FY unpaid deadline
  beneficiaryIsPensionFund : Bool       -- Art. 43(5): subject to (2)-(3) WHT
  beneficiaryHoldingBps : Option Nat    -- Art. 43(4)(a)(i): >= 1000 bps (10%)
  oneYearCompletedAtTestDate : Option Bool -- payment date if paid, or last day of FY if unpaid (Art. 43(3))
  bothQualifyingRoCitEntities : Option Bool -- Art. 43(4)(a)(ii)-(iii) & (b)(i)-(ii)
deriving DecidableEq, Repr

structure DomesticDividendWhtResult where
  exemptArt43s4 : Bool
  ratePct : Nat
  whtExactBani : Rat
  paymentDeadlineDay : Option Day
deriving DecidableEq, Repr

/-- Statutory domestic dividend WHT rate by distribution year (`OG 16/2022`: 8%; `OUG 156/2024`: 10%; `Legea 141/2025`: 16%). -/
def domesticDividendWhtRatePct (distFyStartYear : Nat) (isInterimPriorYr : Bool) : Option Nat :=
  let effectiveYear :=
    if isInterimPriorYr && 0 < distFyStartYear then distFyStartYear - 1 else distFyStartYear
  if effectiveYear < 2023 then none
  else if effectiveYear ≤ 2024 then some 8
  else if effectiveYear == 2025 then some 10
  else some 16

/-- Evaluate `Art. 43` domestic corporate dividend withholding tax, exemption, and payment deadline. -/
def evalDomesticDividendWhtArt43 (inp : DomesticDividendWhtInput) : Verdict DomesticDividendWhtResult :=
  match inp.isPaidWithinDistYear with
  | none => .blocked (.missing [.dividendPaidStatus])
  | some isPaid =>
      -- Check Art. 43(4) domestic participation exemption (not applicable to pension funds under Art. 43(5))
      let exemptionCheck : Verdict Bool :=
        if inp.beneficiaryIsPensionFund then .value false
        else
          match inp.beneficiaryHoldingBps, inp.oneYearCompletedAtTestDate, inp.bothQualifyingRoCitEntities with
          | some bps, _, _ =>
              if bps < 1000 then .value false
              else
                match inp.oneYearCompletedAtTestDate, inp.bothQualifyingRoCitEntities with
                | some false, _ => .value false
                | _, some false => .value false
                | some true, some true => .value true
                | none, _ => .blocked (.missing [.historicalText 43 4])
                | _, none => .blocked (.missing [.historicalText 43 4])
          | _, some false, _ => .value false
          | _, _, some false => .value false
          | none, _, _ => .blocked (.missing [.historicalText 43 4])
      match exemptionCheck with
      | .blocked b => .blocked b
      | .ask q _ _ => .ask q (.blocked (.outOfScope 4304)) (.blocked (.outOfScope 4304))
      | .value true =>
          .value { exemptArt43s4 := true
                   ratePct := 0
                   whtExactBani := 0
                   paymentDeadlineDay := none }
      | .value false =>
          match domesticDividendWhtRatePct inp.distributionFyStartYear inp.isInterimFromPriorYear with
          | none => .blocked (.missing [.historicalText 43 2])
          | some pct =>
              let wht : Rat := ((inp.grossDividendBani : Rat) * (pct : Rat)) / 100
              if isPaid then
                match inp.paymentYear, inp.paymentMonth with
                | some py, some pm =>
                    if pm == 0 || 12 < pm then .blocked (.conflict 4302 1601)
                    else
                      .value { exemptArt43s4 := false
                               ratePct := pct
                               whtExactBani := wht
                               paymentDeadlineDay := some (addMonthsDay py pm 1 25) }
                | _, _ => .blocked (.missing [.dividendPaidStatus])
              else
                -- Art. 43(3): unpaid by year-end -> 25 Jan next year (or 25th of 1st month of next modified FY)
                let dl : Day :=
                  if inp.isModifiedFyPayer then
                    ymd (inp.nextModFyFirstYear : Int) inp.nextModFyFirstMonth 25
                  else
                    ymd ((inp.distributionFyStartYear + 1 : Nat) : Int) 1 25
                .value { exemptArt43s4 := false
                         ratePct := pct
                         whtExactBani := wht
                         paymentDeadlineDay := some dl }

/-- `Art. 44`: Net fiscal loss from CIT exemption period (`max(0, totalLosses - totalProfits)`), recoverable per Art. 31. -/
def evalExemptionPeriodNetLossArt44 (totalExemptionLossesBani totalExemptionProfitsBani : Nat) : Nat :=
  if totalExemptionProfitsBani < totalExemptionLossesBani then
    totalExemptionLossesBani - totalExemptionProfitsBani
  else 0

/-- `Art. 45(21^1)` IMCA/ICAS asset minimum retention period in months: `min(halfEconomicLifeMonths, 60)` (5 years max). -/
def art45s21s1RetentionMonths (economicLifeMonths : Nat) : Nat :=
  Nat.min (economicLifeMonths / 2) 60

/-- `Art. 45(21^1)(a)-(d)` statutory exceptions that avoid IMCA/ICAS recapture on early asset disposal. -/
inductive Art45RetentionException where
  | none
  | reorganizationTransfer       -- lit. a)
  | liquidationOrBankruptcySale  -- lit. b)
  | destroyedLostStolenReplaced  -- lit. c)
  | statutoryLegalObligation     -- lit. d)
deriving DecidableEq, Repr

/-- Determine whether early asset disposal triggers IMCA/ICAS recapture under `Art. 45(21^1)`. -/
def triggersImcaRecaptureArt45s21s1 (economicLifeMonths heldMonths : Nat)
    (exc : Art45RetentionException) : Bool :=
  match exc with
  | .none => decide (heldMonths < art45s21s1RetentionMonths economicLifeMonths)
  | _ => false

/-- `Art. 45(21^3)`: Existing fixed assets with entry value in `[2500, 5000)` lei at 31.12.2025 continue
    depreciating remaining unamortized tax value over remaining useful life. -/
def isArt45s21s3TransitionalAsset (entryValueLei : Nat) (existingAtClose2025 : Bool) : Bool :=
  existingAtClose2025 && decide (2500 ≤ entryValueLei && entryValueLei < 5000)

/-- `Art. 46`: Credit institution IFRS specific-provision retained-earnings transition (31.12.2011 vs 01.01.2012). -/
inductive BankIfrsProvisionBalance where
  | creditBalance (amountBani : Nat) -- treated as reserve taxed per Art. 26(5)
  | debitBalance (amountBani : Nat)  -- expense-like item in 3 equal annual tranches
deriving DecidableEq, Repr

structure BankIfrsProvisionOutcome where
  reserveTaxedPerArt26s5Bani : Nat
  annualExpenseTrancheBani : Rat
  trancheCountYears : Nat
deriving DecidableEq, Repr

def evalBankIfrsProvisionsArt46 : BankIfrsProvisionBalance → BankIfrsProvisionOutcome
  | .creditBalance amt =>
      { reserveTaxedPerArt26s5Bani := amt
        annualExpenseTrancheBani := 0
        trancheCountYears := 0 }
  | .debitBalance amt =>
      { reserveTaxedPerArt26s5Bani := 0
        annualExpenseTrancheBani := (amt : Rat) / 3
        trancheCountYears := 3 }

/-!
## 6. Title III Micro Residual & 3% Compliance Bonification (Arts. 55, 56 + OUG 8/2026 Art. 7 + OMF 987/2026 / 540/2025 / 5/2026)
-/

/-- `Art. 55(2)-(5)` microenterprise entry/exit notification deadline: 31 March inclusive. -/
def microNotificationDeadlineArt55 (targetYear : Nat) : Day :=
  ymd (targetYear : Int) 3 31

/-- `Art. 56(1)-(4)` microenterprise quarterly & dissolution filing deadlines. -/
inductive MicroFilingEvent where
  | quarterlyReturn (year : Nat) (q : FiscalQuarter) (appliesOug153Q4Extension : Bool)
  | dissolutionWithLiquidationSameYear -- Art. 56(3): by financial statements submission
  | dissolutionWithoutLiquidation      -- Art. 56(4): by taxable period close
deriving DecidableEq, Repr

inductive MicroDeadlineOutcome where
  | dueOnDay (d : Day)
  | dueByFinancialStatementsSubmission
  | dueByTaxablePeriodClose
deriving DecidableEq, Repr

def evalMicroFilingDeadlineArt56 : MicroFilingEvent → MicroDeadlineOutcome
  | .quarterlyReturn y .q1 _ => .dueOnDay (ymd (y : Int) 4 25)
  | .quarterlyReturn y .q2 _ => .dueOnDay (ymd (y : Int) 7 25)
  | .quarterlyReturn y .q3 _ => .dueOnDay (ymd (y : Int) 10 25)
  | .quarterlyReturn y .q4 oug153 =>
      if oug153 && decide (2021 ≤ y && y ≤ 2025) then
        .dueOnDay (ymd ((y + 1 : Nat) : Int) 6 25)
      else
        .dueOnDay (ymd ((y + 1 : Nat) : Int) 1 25)
  | .dissolutionWithLiquidationSameYear => .dueByFinancialStatementsSubmission
  | .dissolutionWithoutLiquidation => .dueByTaxablePeriodClose

/-- Statutory regime for the 3% corporate compliance bonification:
    - FY 2024: `OUG 107/2024 Art. XVII` + `OMF 540/2025` + `OMF 5/2026`
    - FY 2025: `OUG 8/2026 Art. 7` + `OMF 987/2026` -/
inductive BonificationRegimeYear where
  | fy2024_Oug107_Omf540_Omf5
  | fy2025_Oug8_Omf987
deriving DecidableEq, Repr

/-- Taxpayer regime profile for `OUG 8/2026 Art. 7(1), (4), (9)` bonification base calculation. -/
inductive BonificationTaxpayerKind where
  | citOrImcaAnnual (annualTaxBani : Nat) (redirectedCitBani : Nat) -- Art. 7(1), (4)(a), (9)
  | microAnnual (q1Bani q2Bani q3Bani q4Bani : Nat)                 -- Art. 7(4)(b)
  | microSwitchedToCit (microSumBani annualCitBani redirectedCitBani : Nat) -- Art. 7(4)(c)
deriving DecidableEq, Repr

/-- Input for 3% compliance bonification eligibility and computation (`OUG 8/2026 Art. 7(1)-(4), (9)`). -/
structure Bonification3PctInput where
  regime : BonificationRegimeYear
  taxpayer : BonificationTaxpayerKind
  allVectorReturnsFiled : Option Bool      -- Art. 7(3)(a)
  taxPaidFullAndOnTime : Option Bool       -- Art. 7(3)(b)
  noOtherArrearsAtDeadline : Option Bool   -- Art. 7(3)(c)
deriving DecidableEq, Repr

/-- Output of 3% compliance bonification evaluation (`OUG 8/2026 Art. 7` & `OMF 987/2026` Annex 2). -/
structure Bonification3PctResult where
  eligible : Bool
  bonificationBaseBani : Nat
  bonusExactBani : Rat           -- exact `3% * bonificationBaseBani`
  bonusRoundedWholeLeuBani : Bani -- whole-leu rounding (`OMF 987/2026` Annex 2 table col. 4 = col. 3 * 3%)
  compensationOnlyUntilPrescr : Bool -- Art. 7(7)-(8): CPF Art. 167 compensation, Art. 168 refund only at Art. 219 expiry
deriving DecidableEq, Repr

/-- Compute the eligible base for the 3% bonification (`OUG 8/2026 Art. 7(4)`).
    Redirected CIT sums are strictly excluded from the bonification base (`Art. 7(4)(a)`). -/
def bonificationBaseBani : BonificationTaxpayerKind → Nat
  | .citOrImcaAnnual annualCit redir =>
      if redir < annualCit then annualCit - redir else 0
  | .microAnnual q1 q2 q3 q4 => q1 + q2 + q3 + q4
  | .microSwitchedToCit microSum annualCit redir =>
      microSum + (if redir < annualCit then annualCit - redir else 0)

/-- Statutory 3% bonification rate (`OUG 8/2026 Art. 7(1)`). -/
def bonificationRate3Pct : Rate := { num := 3, den := 100, den_pos := by omega }

/-- Evaluate 3% compliance bonification with independent-disqualifier short-circuiting. -/
def evalBonification3Pct (inp : Bonification3PctInput) : Verdict Bonification3PctResult :=
  -- Any `some false` immediately short-circuits to ineligible even if other conditions are `none`!
  match inp.allVectorReturnsFiled, inp.taxPaidFullAndOnTime, inp.noOtherArrearsAtDeadline with
  | some false, _, _ =>
      .value { eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
               bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true }
  | _, some false, _ =>
      .value { eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
               bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true }
  | _, _, some false =>
      .value { eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
               bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true }
  | none, _, _ => .blocked (.missing [.transitionalAct 82026])
  | _, none, _ => .blocked (.missing [.transitionalAct 82026])
  | _, _, none => .blocked (.missing [.transitionalAct 82026])
  | some true, some true, some true =>
      let base : Nat := bonificationBaseBani inp.taxpayer
      if base == 0 then
        .value { eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
                 bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true }
      else
        let exactBonus : Rat := bonificationRate3Pct.exactBani (base : Int)
        let roundedBonus : Bani := roundHalfUpRat exactBonus
        .value { eligible := true
                 bonificationBaseBani := base
                 bonusExactBani := exactBonus
                 bonusRoundedWholeLeuBani := roundedBonus
                 compensationOnlyUntilPrescr := true }

/-- Post-decision rectifying return / fiscal inspection action (`OUG 8/2026 Art. 7(6)` vs `OMF 5/2026 pct. 8^1`). -/
inductive BonificationPostDecisionAction where
  | keepInitial (keptBonusBani : Rat)
  | modifyDownward (newBonusBani : Rat) (clawbackBani : Rat) -- Annex 3 decision
  | cancelCompletely (clawbackBani : Rat)                    -- Annex 4 decision
deriving DecidableEq, Repr

/-- Evaluate post-decision rectifying return or tax audit adjustment on an already granted 3% bonification:
    - Downward revision to `0`: cancel completely (`OUG 8/2026 Art. 7(6)(b)` sentence 2).
    - Downward revision `0 < revised < initial`: modify downward to `3% * revised`, clawing back difference (`Art. 7(6)(a)` / `OMF 5/2026 pct. 8^1(a)`).
    - Upward revision (`revised > initial`):
      - FY 2025 (`OUG 8/2026 Art. 7(6)(b)`): cancel ONLY if increase is strictly `> 3%` of initial tax; `≤ 3%` keeps initial bonus!
      - FY 2024 (`OMF 540/2025` + `OMF 5/2026 pct. 8^1(b)`): cancel on any upward assessment failing Art. 1 pct. 4! -/
def evalBonificationPostDecision (regime : BonificationRegimeYear)
    (initialTaxBani revisedTaxBani : Nat) : Verdict BonificationPostDecisionAction :=
  if initialTaxBani == 0 then .blocked (.conflict 706 701)
  else
    let initialBonus : Rat := bonificationRate3Pct.exactBani (initialTaxBani : Int)
    if revisedTaxBani == 0 then
      .value (.cancelCompletely initialBonus)
    else if revisedTaxBani < initialTaxBani then
      let newBonus : Rat := bonificationRate3Pct.exactBani (revisedTaxBani : Int)
      .value (.modifyDownward newBonus (initialBonus - newBonus))
    else if revisedTaxBani == initialTaxBani then
      .value (.keepInitial initialBonus)
    else
      -- revisedTaxBani > initialTaxBani (upward rectification / tax audit assessment)
      match regime with
      | .fy2025_Oug8_Omf987 =>
          let diff : Nat := revisedTaxBani - initialTaxBani
          -- Strictly greater than 3%: diff / initial > 3 / 100  <=>  diff * 100 > initial * 3
          if initialTaxBani * 3 < diff * 100 then
            .value (.cancelCompletely initialBonus)
          else
            .value (.keepInitial initialBonus)
      | .fy2024_Oug107_Omf540_Omf5 =>
          .value (.cancelCompletely initialBonus)

/-!
## 7. Universal Conservation, Monotonicity & Boundary Theorems + Concrete Regression Proofs
-/

/-- Universal boundary theorem (`Art. 8(3)`): exactly 6 months (`months = 6, extraDays = 0`) never triggers
    the `> 6 months` construction PE threshold, whereas 6 months + 1 day (`extraDays ≥ 1`) ALWAYS does. -/
theorem art8_construction_six_month_boundary (d : Nat) (hd : 0 < d) :
    (MonthDaySpan.mk 6 0).exceedsSixMonths = false ∧
    (MonthDaySpan.mk 6 d).exceedsSixMonths = true := by
  simp only [MonthDaySpan.exceedsSixMonths]
  constructor
  · decide +kernel
  · simp [hd]

/-- Universal temporal gate theorem (`Legea 213/2026` Art. I & II): for ANY day `d`, a dependent agent who
    lacks formal contract-signing authority but habitually plays the principal role in routine contracts
    creates NO PE strictly before `2027-01-01`, and ALWAYS creates a PE on/after `2027-01-01`. -/
theorem art8_legea213_temporal_gate (d : Day) (ck : AgentContractKind) (hck : ck ≠ .none) :
    let inp : PermanentEstablishmentInput :=
      { evalDay := d
        isIndividual := false
        fixedPlace := .none
        exclusion := .none
        hasConstructionProject := false
        baseProjectSpan := { months := 0, extraDays := 0 }
        connectedContractsSpan := { months := 0, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some true
            isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some true
            contractKind := ck
            activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false }
    (d < legea213_2026_effDay → evalPermanentEstablishment inp = .value .noPe) ∧
    (legea213_2026_effDay ≤ d → evalPermanentEstablishment inp = .value .dependentAgentPrincipalRolePe2027) := by
  dsimp only
  constructor
  · intro hlt
    simp [evalPermanentEstablishment, addSpans, MonthDaySpan.exceedsSixMonths, hlt]
  · intro hge
    have hnotlt : ¬(d < legea213_2026_effDay) := Int.not_lt.mpr hge
    cases ck with
    | none => contradiction
    | inNameOfNonResident =>
        simp [evalPermanentEstablishment, addSpans, MonthDaySpan.exceedsSixMonths, hnotlt]
    | transferOrRightOfUseProperty =>
        simp [evalPermanentEstablishment, addSpans, MonthDaySpan.exceedsSixMonths, hnotlt]
    | provisionOfServices =>
        simp [evalPermanentEstablishment, addSpans, MonthDaySpan.exceedsSixMonths, hnotlt]

/-- Helper lemma: `minRat a b ≤ a` and `minRat a b ≤ b` for all `a b : Rat`. -/
theorem minRat_le_both (a b : Rat) : minRat a b ≤ a ∧ minRat a b ≤ b := by
  unfold minRat
  split
  · rename_i h
    exact ⟨Rat.le_refl, h⟩
  · rename_i h
    have hba : b ≤ a := by
      rcases @Rat.le_total b a with h1 | h2
      · exact h1
      · exact False.elim (h h2)
    exact ⟨hba, Rat.le_refl⟩

/-- Universal cap theorem (`Art. 15(3)`): for ANY positive BNR rate and ANY exempt/other income,
    the NGO additional exemption cap is ALWAYS `≤ EUR 15,000` (in RON) AND `≤ 10%` of exempt income. -/
theorem art15_ngo_cap_le_both (exemptBani otherBani expBani ron4 : Nat) (hron : 0 < ron4)
    (useArt18 : Bool) :
    let inp : Art15NgoInput :=
      { exemptIncomeArt15s2Bani := exemptBani
        otherIncomeBani := otherBani
        otherRelatedExpensesBani := expBani
        bnrRateRon4 := some ron4
        usesArt18SpecialRate := useArt18 }
    ∃ res : Art15NgoResult,
      evalArt15NgoTax inp = .value res ∧
      res.effectiveCapBani ≤ res.eur15kCapBani ∧
      res.effectiveCapBani ≤ res.tenPctExemptCapBani := by
  dsimp only
  have hne : (ron4 == 0) = false := by
    have : ron4 ≠ 0 := by omega
    simp [this]
  simp only [evalArt15NgoTax, hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  exact minRat_le_both _ _

/-- Universal conservation lemma for `Art. 34` two-member association: when `bps1 + bps2 = 10000`,
    the sum of allocated member net results equals exact total association net result `(rev - exp)`. -/
theorem art34_two_member_conservation (rev exp : Bani) (bps1 bps2 : Nat) (hsum : bps1 + bps2 = 10000) :
    let a1 := allocateAssociationMember rev exp { memberId := 1, shareBps := bps1 }
    let a2 := allocateAssociationMember rev exp { memberId := 2, shareBps := bps2 }
    a1.allocatedNetBani + a2.allocatedNetBani = (rev : Rat) - (exp : Rat) := by
  dsimp only [allocateAssociationMember]
  have hf : ((bps1 : Rat) / 10000) + ((bps2 : Rat) / 10000) = 1 := by
    have hnat : ((bps1 + bps2 : Nat) : Rat) = (10000 : Rat) := by simp [hsum]
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, hnat]
    have h10k : (10000 : Rat) ≠ 0 := by decide +kernel
    exact Rat.mul_inv_cancel 10000 h10k
  have hrev : (rev : Rat) * ((bps1 : Rat) / 10000) + (rev : Rat) * ((bps2 : Rat) / 10000) = (rev : Rat) := by
    rw [← Rat.mul_add, hf, Rat.mul_one]
  have hexp : (exp : Rat) * ((bps1 : Rat) / 10000) + (exp : Rat) * ((bps2 : Rat) / 10000) = (exp : Rat) := by
    rw [← Rat.mul_add, hf, Rat.mul_one]
  -- Algebraic rearrangement: (r1 - e1) + (r2 - e2) = (r1 + r2) - (e1 + e2)
  have hrearr : ∀ r1 e1 r2 e2 : Rat, (r1 - e1) + (r2 - e2) = (r1 + r2) - (e1 + e2) := by
    intro r1 e1 r2 e2
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc r1 (-e1), ← Rat.add_assoc (-e1) r2 (-e2), Rat.add_comm (-e1) r2,
        Rat.add_assoc r2 (-e1) (-e2), ← Rat.add_assoc r1 r2 (-e1 + -e2)]
  rw [hrearr, hrev, hexp]

/-- Universal ring-fencing theorem (`Art. 40`): ANY loss from a foreign PE in a non-EU, non-EFTA state
    (or any state without a DTT with Romania) NEVER offsets domestic Romanian profit (`offsetAgainstDomesticRoBani = 0`). -/
theorem art40_foreign_pe_loss_never_offsets_domestic
    (isEu isEfta hasDtt : Bool) (hring : ((!isEu && !isEfta) || !hasDtt) = true)
    (origYr curYr loss samePeProf domProf : Nat) (hyr : origYr ≤ curYr) :
    let inp : ForeignPeLossArt40Input :=
      { peInEuMemberState := some isEu
        peInEftaState := some isEfta
        hasDttWithRomania := some hasDtt
        peLossOriginYear := origYr
        currentYear := curYr
        peLossBani := loss
        samePeSameSourceProfitBani := samePeProf
        domesticRoProfitBani := domProf }
    ∃ res : ForeignPeLossArt40Result,
      evalForeignPeLossArt40 inp = .value res ∧
      res.isRingFencedArt40 = true ∧
      res.offsetAgainstDomesticRoBani = 0 ∧
      res.offsetAgainstSamePeBani + res.carryForwardRemainingBani = loss := by
  dsimp only
  have hnotlt : ¬(curYr < origYr) := by omega
  simp only [evalForeignPeLossArt40, hnotlt, ↓reduceIte, hring]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  dsimp only
  split
  · simp only [Nat.min_def]
    split <;> omega
  · omega

/-- Universal conservation theorem (`Art. 40^6(1)`): in ATAD2 double-deduction adjustment,
    `disallowedDeduction + allowedNetDeduction = duplicatedAmount`. -/
theorem art40s6_double_deduction_conservation
    (roIsInvestor : Bool) (otherDed : Bool) (dupAmt dualInc : Nat) :
    let inp : HybridDoubleDedInput :=
      { roIsInvestorJurisdiction := roIsInvestor
        otherJurisdictionAllowedDeduction := some otherDed
        duplicatedAmountBani := dupAmt
        dualInclusionIncomeBani := dualInc }
    ∃ res : HybridAdjustmentResult,
      evalHybridDoubleDeduction inp = .value res ∧
      res.disallowedDeductionBani + res.allowedNetDeductionBani = dupAmt := by
  dsimp only
  cases otherDed with
  | false =>
      simp only [evalHybridDoubleDeduction]
      exact ⟨_, rfl, by dsimp only; omega⟩
  | true =>
      simp only [evalHybridDoubleDeduction]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      simp only [Nat.min_def]
      split <;> omega

/-- Universal exemption theorem (`Art. 43(4)`): satisfying the `≥ 10%` holding, `≥ 1 year` duration,
    and qualifying Romanian CIT forms yields exact `0` WHT for ALL gross dividends and ALL distribution years. -/
theorem art43_domestic_participation_exemption_zero_wht
    (distYr gross bps : Nat) (isInterim isPaid isMod : Bool)
    (payY payM nextModY nextModM : Nat) (hbps : 1000 ≤ bps) :
    let inp : DomesticDividendWhtInput :=
      { distributionFyStartYear := distYr
        isInterimFromPriorYear := isInterim
        grossDividendBani := gross
        isPaidWithinDistYear := some isPaid
        paymentYear := some payY
        paymentMonth := some payM
        isModifiedFyPayer := isMod
        nextModFyFirstYear := nextModY
        nextModFyFirstMonth := nextModM
        beneficiaryIsPensionFund := false
        beneficiaryHoldingBps := some bps
        oneYearCompletedAtTestDate := some true
        bothQualifyingRoCitEntities := some true }
    evalDomesticDividendWhtArt43 inp =
      .value { exemptArt43s4 := true, ratePct := 0, whtExactBani := 0, paymentDeadlineDay := none } := by
  dsimp only
  have hnotlt : ¬(bps < 1000) := by omega
  simp [evalDomesticDividendWhtArt43, hnotlt]

/-- Universal bound theorem (`Art. 44`): net exemption-period loss is always `≤ totalExemptionLosses`. -/
theorem art44_exemption_net_loss_bounded (losses profits : Nat) :
    evalExemptionPeriodNetLossArt44 losses profits ≤ losses := by
  unfold evalExemptionPeriodNetLossArt44
  split <;> omega

/-- Universal cap theorem (`Art. 45(21^1)`): IMCA/ICAS asset retention period never exceeds 60 months (5 years). -/
theorem art45s21s1_retention_le_five_years (lifeMonths : Nat) :
    art45s21s1RetentionMonths lifeMonths ≤ 60 := by
  unfold art45s21s1RetentionMonths
  simp only [Nat.min_def]
  split <;> omega

/-- Universal conservation theorem (`Art. 46`): the 3 equal annual IFRS specific-provision debit tranches
    sum EXACTLY to the original debit balance. -/
theorem art46_bank_ifrs_three_tranches_conserved (debitBani : Nat) :
    let out := evalBankIfrsProvisionsArt46 (.debitBalance debitBani)
    out.trancheCountYears = 3 ∧
    out.annualExpenseTrancheBani + out.annualExpenseTrancheBani + out.annualExpenseTrancheBani = (debitBani : Rat) := by
  dsimp only [evalBankIfrsProvisionsArt46]
  refine ⟨rfl, ?_⟩
  rw [Rat.div_def, ← Rat.add_mul, ← Rat.add_mul]
  have h3 : (debitBani : Rat) + (debitBani : Rat) + (debitBani : Rat) = (debitBani : Rat) * 3 := by
    have h2 : (debitBani : Rat) + (debitBani : Rat) = (debitBani : Rat) * 2 := by
      have h1 : (debitBani : Rat) * 1 + (debitBani : Rat) * 1 = (debitBani : Rat) * (1 + 1) := by
        rw [← Rat.mul_add]
      have h11 : (1 : Rat) + 1 = 2 := by decide +kernel
      rw [Rat.mul_one, h11] at h1
      exact h1
    have h12 : (debitBani : Rat) * 2 + (debitBani : Rat) * 1 = (debitBani : Rat) * (2 + 1) := by
      rw [← Rat.mul_add]
    have h21 : (2 : Rat) + 1 = 3 := by decide +kernel
    rw [Rat.mul_one, h21] at h12
    rw [h2]
    exact h12
  rw [h3, Rat.mul_assoc]
  have h3ne : (3 : Rat) ≠ 0 := by decide +kernel
  rw [Rat.mul_inv_cancel 3 h3ne, Rat.mul_one]

/-- Universal short-circuit theorem (`OUG 8/2026 Art. 7(3)`): failing ANY single compliance condition
    immediately yields `eligible = false` even when the remaining conditions are unknown (`none`)! -/
theorem bonification_3pct_disqualifier_short_circuits
    (reg : BonificationRegimeYear) (tp : BonificationTaxpayerKind)
    (c2 c3 : Option Bool) :
    evalBonification3Pct
      { regime := reg, taxpayer := tp
        allVectorReturnsFiled := some false
        taxPaidFullAndOnTime := c2
        noOtherArrearsAtDeadline := c3 } =
      .value { eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
               bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true } := by
  rfl

/-- Universal boundary theorem (`OUG 8/2026 Art. 7(6)(b)`): for FY 2025, an upward tax revision of
    AT MOST `3%` preserves the initial bonification, while any revision STRICTLY `> 3%` cancels it. -/
theorem bonification_fy2025_three_pct_threshold (initTax revTax : Nat)
    (hinit : 0 < initTax) (hgt : initTax < revTax) :
    let initBonus := bonificationRate3Pct.exactBani (initTax : Int)
    ((revTax - initTax) * 100 ≤ initTax * 3 →
      evalBonificationPostDecision .fy2025_Oug8_Omf987 initTax revTax = .value (.keepInitial initBonus)) ∧
    (initTax * 3 < (revTax - initTax) * 100 →
      evalBonificationPostDecision .fy2025_Oug8_Omf987 initTax revTax = .value (.cancelCompletely initBonus)) := by
  dsimp only
  have hne0 : (initTax == 0) = false := by
    have : initTax ≠ 0 := by omega
    simp [this]
  have hrevne0 : (revTax == 0) = false := by
    have : revTax ≠ 0 := by omega
    simp [this]
  have hnotlt : ¬(revTax < initTax) := by omega
  have hneq : (revTax == initTax) = false := by
    have : revTax ≠ initTax := by omega
    simp [this]
  constructor
  · intro hle
    have hnotgt : ¬(initTax * 3 < (revTax - initTax) * 100) := by omega
    simp [evalBonificationPostDecision, hne0, hrevne0, hnotlt, hneq, hnotgt]
  · intro hstrict
    simp [evalBonificationPostDecision, hne0, hrevne0, hnotlt, hneq, hstrict]

/-- Universal conservation theorem (`OUG 8/2026 Art. 7(6)(a)` & `OMF 5/2026 pct. 8^1(a)`):
    upon downward revision (`0 < revised < initial`), `newBonus + clawback = initialBonus`. -/
theorem bonification_downward_revision_conservation (reg : BonificationRegimeYear)
    (initTax revTax : Nat) (hrev : 0 < revTax) (hlt : revTax < initTax) :
    ∃ newB clawB : Rat,
      evalBonificationPostDecision reg initTax revTax = .value (.modifyDownward newB clawB) ∧
      newB + clawB = bonificationRate3Pct.exactBani (initTax : Int) := by
  have hne0 : (initTax == 0) = false := by
    have : initTax ≠ 0 := by omega
    simp [this]
  have hrevne0 : (revTax == 0) = false := by
    have : revTax ≠ 0 := by omega
    simp [this]
  simp only [evalBonificationPostDecision, hne0, hrevne0, hlt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, rfl, ?_⟩
  rw [Rat.sub_eq_add_neg, Rat.add_comm (bonificationRate3Pct.exactBani (initTax : Int)),
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

/-!
### Concrete `decide +kernel` Regression Tests (All 31 Articles + Companion Acts)
-/

/-- Title I regressions (`Arts. 8, 8^1, 9, 10, 12` + `Legea 213/2026`). -/
theorem regression_titleI_general_rules :
    -- Art. 8(3) & (8): 4 mo base + 3 mo connected contract = 7 mo > 6 mo -> construction PE
    evalPermanentEstablishment
      { evalDay := ymd 2026 6 1
        isIndividual := false
        fixedPlace := .none
        exclusion := .none
        hasConstructionProject := true
        baseProjectSpan := { months := 4, extraDays := 0 }
        connectedContractsSpan := { months := 3, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some false
            isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some false
            contractKind := .none
            activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false } = .value .constructionSitePe ∧
    -- Art. 8(4)(a): storage-only fixed facility is excluded from PE
    evalPermanentEstablishment
      { evalDay := ymd 2026 6 1
        isIndividual := false
        fixedPlace := .office
        exclusion := .storageOrDisplayFacility
        hasConstructionProject := false
        baseProjectSpan := { months := 0, extraDays := 0 }
        connectedContractsSpan := { months := 0, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some false
            isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some false
            contractKind := .none
            activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false } = .value .noPe ∧
    -- Art. 8(5)(a) + Legea 213/2026: principal role NO PE on 2026-12-31, PE on 2027-01-01
    evalPermanentEstablishment
      { evalDay := ymd 2026 12 31
        isIndividual := false
        fixedPlace := .none
        exclusion := .none
        hasConstructionProject := false
        baseProjectSpan := { months := 0, extraDays := 0 }
        connectedContractsSpan := { months := 0, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some true
            isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some true
            contractKind := .provisionOfServices
            activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false } = .value .noPe ∧
    evalPermanentEstablishment
      { evalDay := ymd 2027 1 1
        isIndividual := false
        fixedPlace := .none
        exclusion := .none
        hasConstructionProject := false
        baseProjectSpan := { months := 0, extraDays := 0 }
        connectedContractsSpan := { months := 0, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some true
            isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some true
            contractKind := .provisionOfServices
            activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false } = .value .dependentAgentPrincipalRolePe2027 ∧
    -- Art. 8^1(1) & (4): DTT tie-break overrides domestic POEM; notification + 30 days registration deadline
    evalPoemResidency
      { foreignEntityDualResidentDttState := some true
        dttTieBreakAllocatesToRomania := some true
        anafNotifiedPoemInRomania := some true
        notificationDay := some (ymd 2026 3 1)
        artificialArrangementFlag := false
        txnId := 1 } =
      .value { residentInRomania := true, subjectToTitleIICit := true
               registrationDeadlineDay := some (ymd 2026 3 31)
               shareholderChangeNoticeDays := 45, minResidencyFiscalYears := 1 } ∧
    -- Art. 9(3)-(4): EUR 1,000.00 (100000 cents) at BNR 5.3496 = 534,960 bani (5,349.60 RON)
    evalFxConversionRon { mode := .transactionOrStatutoryDateRate, foreignMinorAmount := 100000, bnrRateRon4 := some 53496 } =
      .value (534960 : Rat) ∧
    evalFxConversionRon { mode := .transactionOrStatutoryDateRate, foreignMinorAmount := 100000, bnrRateRon4 := none } =
      .blocked (.missing [.bnrFixingCloseFY]) ∧
    -- Art. 10(2): 50 units * 250.00 RON (25000 bani) = 1,250,000 bani
    evalInKindValuation { quantityUnits := some 50, marketUnitPriceBani := some 25000 } = .value 1250000 ∧
    -- Art. 12: international transport excluded from lit. k), Romanian dividends included in lit. c)
    isRomanianSourceIncome (.servicesRenderedInRo true) = false ∧
    isRomanianSourceIncome (.servicesRenderedInRo false) = true ∧
    isRomanianSourceIncome .dividendsFromResident = true := by
  decide +kernel

/-- Title II scope, NGO cap, R&D incentives, IFRS, Art. 22^1, Art. 23, Art. 24 regressions. -/
theorem regression_titleII_exemptions_rd_dividends :
    -- Art. 13(2): BNR & micro exempt, public institution with economic activity taxed
    isCitTaxpayerArt13 .bnr = false ∧
    isCitTaxpayerArt13 .microenterpriseTitleIII = false ∧
    isCitTaxpayerArt13 (.publicInstitution true) = true ∧
    isCitTaxpayerArt13 (.publicInstitution false) = false ∧
    -- Art. 15(3): Exempt income = 500,000 RON -> 10% = 50,000 RON < 15,000 EUR * 5.0 = 75,000 RON -> cap is 50,000 RON!
    -- Other income = 70,000 RON (expenses 0) -> taxable other income = 20,000 RON -> 16% CIT = 3,200 RON (320,000 bani)
    evalArt15NgoTax
      { exemptIncomeArt15s2Bani := 50000000
        otherIncomeBani := 7000000
        otherRelatedExpensesBani := 0
        bnrRateRon4 := some 50000
        usesArt18SpecialRate := false } =
      .value { eur15kCapBani := 7500000, tenPctExemptCapBani := 5000000
               effectiveCapBani := 5000000, nonTaxableOtherIncomeBani := 5000000
               taxableOtherIncomeBani := 2000000, citDueOnOtherIncomeBani := 320000 } ∧
    -- Art. 20 vs Art. 20^1: 1,000,000 RON R&D expenses -> 10% credit = 100,000 RON; CIT after prior credits = 60,000 RON
    -- -> 60,000 used + 40,000 refundable/compensable over 4 FYs + accelerated dep STILL allowed!
    evalRdIncentive
      { choice := .taxCredit10PctArt20s1
        performedInRoEuOrEea := some true
        appliedResearchOrExpDev := some true
        stateAidCompliant := some true
        projectObjectivesAchieved := false -- Art. 20(6) no clawback!
        eligibleRdExpensesBani := 100000000
        targetTax := .annualCit
        taxAfterPriorCreditsBani := 6000000 } =
      .value { additionalDeductionBani := 0, acceleratedDepreciationAllowed := true
               grossTaxCreditBani := 10000000, creditUsedAgainstCurrentTaxBani := 6000000
               excessRefundableReceivableBani := 4000000, carryForwardPrescriptionYears := 4
               canOffsetPillar2OrWht := false } ∧
    -- Art. 21: cancellation of previously taxable revenue -> immediateExpenseLikeItem
    evalArt21IfrsRetainedEarnings .otherAdjCancelTaxableRevenue = .immediateExpenseLikeItem ∧
    -- Art. 22^1: year 10 exempt, year 11 taxable
    evalArt22s1RdExemption { exclusiveRdInnovationAndAncillary := some true, activityYearNumber := some 10, stateAidCompliant := some true } = .value true ∧
    evalArt22s1RdExemption { exclusiveRdInnovationAndAncillary := some true, activityYearNumber := some 11, stateAidCompliant := some true } = .value false ∧
    -- Art. 23: domestic dividends, 3% bonification (lit. s), Art. 20^1 credit (lit. r) non-taxable
    isNonTaxableArt23 .domesticDividend = true ∧
    isNonTaxableArt23 .rdExcessTaxCreditArt20s1 = true ∧
    isNonTaxableArt23 .fiscalComplianceBonification = true ∧
    -- Art. 24: 10% + 1 year EU parent-sub exempt; deductible at subsidiary -> taxable; < 1 year completed later -> taxableThenRetroExempt
    evalArt24EuParentSub
      { subsidiaryInEuMemberState := some true, subsidiaryAnnex1FormAndResidency := some true
        subsidiaryAnnex2CitNoOption := some true, parentQualifyingFormAndCit := some true
        holdingBps := some 1000, uninterruptedOneYearAtRecording := some true
        oneYearCompletedLater := false, isLiquidationDistribution := some false
        isDeductibleAtSubsidiary := some false, nonGenuineArrangementFlag := false, txnId := 1 } = .value .exemptImmediate ∧
    evalArt24EuParentSub
      { subsidiaryInEuMemberState := some true, subsidiaryAnnex1FormAndResidency := some true
        subsidiaryAnnex2CitNoOption := some true, parentQualifyingFormAndCit := some true
        holdingBps := some 1000, uninterruptedOneYearAtRecording := some false
        oneYearCompletedLater := true, isLiquidationDistribution := some false
        isDeductibleAtSubsidiary := some false, nonGenuineArrangementFlag := false, txnId := 2 } = .value .taxableThenRetroExempt ∧
    evalArt24EuParentSub
      { subsidiaryInEuMemberState := some true, subsidiaryAnnex1FormAndResidency := some true
        subsidiaryAnnex2CitNoOption := some true, parentQualifyingFormAndCit := some true
        holdingBps := some 2500, uninterruptedOneYearAtRecording := some true
        oneYearCompletedLater := false, isLiquidationDistribution := some false
        isDeductibleAtSubsidiary := some true, nonGenuineArrangementFlag := false, txnId := 3 } = .value .taxable := by
  decide +kernel

/-- Leasing, Fiducie, Losses, Associations, Foreign PE Losses & ATAD2 Anti-Hybrid regressions (`Arts. 29–40^8`). -/
theorem regression_titleII_leasing_losses_atad2 :
    -- Art. 29: financial lease -> user is owner; operating lease -> lessor is owner
    (evalLeasingArt29 .financialNonIfrs).economicOwner = .lesseeUser ∧
    (evalLeasingArt29 .operatingNonIfrs).economicOwner = .lessor ∧
    -- Art. 30: settlor=beneficiary neutral with basis carryover; third-party beneficiary non-deductible
    (evalFiducieArt30 .settlorConstituitor 500000).transferTaxNeutral = true ∧
    (evalFiducieArt30 .thirdParty 500000).transferExpensesDeductible = false ∧
    -- Art. 31(1),(7),(8): 1,000,000 profit -> 70% cap = 700,000; 500,000 pre-2024 + 400,000 post-2024 -> 500k + 200k = 700k
    evalTaxLossCarryForward
      { currentYearTaxableProfitBani := 1000000, pre2024UnexpiredLossBani := 500000, post2024UnexpiredLossBani := 400000 } =
      { seventyPctCapBani := 700000, pre2024RecoveredBani := 500000, post2024RecoveredBani := 200000
        totalRecoveredBani := 700000, remainingTaxableProfitBani := 300000 } ∧
    lossCarryForwardWindowYears 2023 = 7 ∧
    lossCarryForwardWindowYears 2024 = 5 ∧
    -- Art. 34: invalid share sum (9000 != 10000) returns conflict
    evalAssociationArt34 100000 40000 [{ memberId := 1, shareBps := 5000 }, { memberId := 2, shareBps := 4000 }] =
      .blocked (.conflict 3401 3402) ∧
    -- Art. 40: Non-EU/Non-EFTA/Non-DTT PE loss ring-fenced (0 domestic offset), expires after year 5
    evalForeignPeLossArt40
      { peInEuMemberState := some false, peInEftaState := some false, hasDttWithRomania := some false
        peLossOriginYear := 2020, currentYear := 2026, peLossBani := 100000
        samePeSameSourceProfitBani := 80000, domesticRoProfitBani := 500000 } =
      .value { isRingFencedArt40 := true, withinFiveYearWindow := false
               offsetAgainstSamePeBani := 0, offsetAgainstDomesticRoBani := 0
               carryForwardRemainingBani := 100000 } ∧
    -- Art. 40^6(5): banking bail-in instrument exclusion works in 2022, expired in 2023!
    evalHybridDniArt40s6
      { evalDay := ymd 2022 12 31, roIsPayer := true, mismatchPaymentBani := 100000
        payerJurisdictionDeducted := some true, isExcludedArt40s6s4a := false
        isBankingLossAbsorbInstrument := true, isImportedMismatch := false
        otherStateEquivalentAdjustment := false } =
      .value { disallowedDeductionBani := 0, addedTaxableIncomeBani := 0, allowedNetDeductionBani := 100000 } ∧
    evalHybridDniArt40s6
      { evalDay := ymd 2023 1 1, roIsPayer := true, mismatchPaymentBani := 100000
        payerJurisdictionDeducted := some true, isExcludedArt40s6s4a := false
        isBankingLossAbsorbInstrument := true, isImportedMismatch := false
        otherStateEquivalentAdjustment := false } =
      .value { disallowedDeductionBani := 100000, addedTaxableIncomeBani := 0, allowedNetDeductionBani := 0 } ∧
    -- Art. 40^7: 50% associated non-resident holding -> deemed RO CIT resident on untaxed income; CIV excluded
    evalReverseHybridArt40s7
      { nonResAssociatedHoldingBps := some 5000, investorJurisdictionTreatsAsTaxpayer := some true
        isWidelyHeldDiversifiedCiv := some false, entityIncomeBani := 200000, alreadyTaxedElsewhereBani := 50000 } =
      .value { deemedRoCitResident := true, roTaxableIncomeBani := 150000 } ∧
    evalReverseHybridArt40s7
      { nonResAssociatedHoldingBps := some 8000, investorJurisdictionTreatsAsTaxpayer := some true
        isWidelyHeldDiversifiedCiv := some true, entityIncomeBani := 200000, alreadyTaxedElsewhereBani := 0 } =
      .value { deemedRoCitResident := false, roTaxableIncomeBani := 0 } ∧
    -- Art. 40^8: EU dual resident with DTT tie-break away from RO -> full deduction denied
    evalDualResidenceMismatchArt40s8
      { dualResidentRoAndOther := true, otherJurisdictionIsEuMemberState := true
        dttTieBreakAllocatesAwayFromRo := some true, otherAllowsNonDualInclusionOffset := some false
        deductionAmountBani := 75000 } = .value 75000 := by
  decide +kernel

/-- CIT Payment Regimes, D101 Deadlines, Domestic Dividend WHT, Transitional, Micro & 3% Bonification regressions. -/
theorem regression_payments_d101_dividends_bonification :
    -- Art. 41(8) vs (10^1): FY 2026 Q1 uses 16% * accounting profit; Q2 uses 1/4 * prior CIT * INS CPI (105%)
    evalAnticipatedPaymentArt41
      { fyStartYear := 2026, quarter := .q1, regime := .annualWithQuarterlyAnticipated
        appliesOug153_2020 := false, usesIfrsArt41s9 := false
        priorYearAnnualCitBani := some 4000000, priorYearArt21IfrsImpactBani := 0
        priorYearExpiredExemptionCitBani := 0, insCpiBps := some 10500
        periodAccountingProfitBani := some 5000000, isFirstModFyStubQuarter := false, stubMonths := 0 } =
      .value (800000 : Rat) ∧
    evalAnticipatedPaymentArt41
      { fyStartYear := 2026, quarter := .q2, regime := .annualWithQuarterlyAnticipated
        appliesOug153_2020 := false, usesIfrsArt41s9 := false
        priorYearAnnualCitBani := some 4000000, priorYearArt21IfrsImpactBani := 0
        priorYearExpiredExemptionCitBani := 0, insCpiBps := some 10500
        periodAccountingProfitBani := none, isFirstModFyStubQuarter := false, stubMonths := 0 } =
      .value (1050000 : Rat) ∧
    -- Art. 41(8) Q4 anticipated deadline is 25 December!
    calendarCitQuarterDeadline 2026 .q4 true = some (ymd 2026 12 25) ∧
    -- Art. 42(1)-(2) & Art. 45(21^4): FY 2026 calendar D101 due 25 June 2027; modified FY closing Sep 2027 due 25 March 2028
    evalD101DeadlineArt42
      { fyStartYear := 2026, isModifiedFy := false, modifiedFyCloseYear := 0, modifiedFyCloseMonth := 0
        appliesOug153_2020 := false, isLiquidationArt41s16 := false, isDissolutionNoLiqArt41s17 := false
        isExitTaxArt40s3Only := false } = .value (.dueOnDay (ymd 2027 6 25)) ∧
    evalD101DeadlineArt42
      { fyStartYear := 2026, isModifiedFy := true, modifiedFyCloseYear := 2027, modifiedFyCloseMonth := 9
        appliesOug153_2020 := false, isLiquidationArt41s16 := false, isDissolutionNoLiqArt41s17 := false
        isExitTaxArt40s3Only := false } = .value (.dueOnDay (ymd 2028 3 25)) ∧
    -- Art. 43: 8% (2024), 10% (2025 & 2025 interim), 16% (2026); unpaid 2026 dividend due 25 Jan 2027!
    domesticDividendWhtRatePct 2024 false = some 8 ∧
    domesticDividendWhtRatePct 2025 false = some 10 ∧
    domesticDividendWhtRatePct 2026 true = some 10 ∧
    domesticDividendWhtRatePct 2026 false = some 16 ∧
    evalDomesticDividendWhtArt43
      { distributionFyStartYear := 2026, isInterimFromPriorYear := false, grossDividendBani := 1000000
        isPaidWithinDistYear := some false, paymentYear := none, paymentMonth := none
        isModifiedFyPayer := false, nextModFyFirstYear := 0, nextModFyFirstMonth := 0
        beneficiaryIsPensionFund := false, beneficiaryHoldingBps := some 500
        oneYearCompletedAtTestDate := some true, bothQualifyingRoCitEntities := some true } =
      .value { exemptArt43s4 := false, ratePct := 16, whtExactBani := 160000
               paymentDeadlineDay := some (ymd 2027 1 25) } ∧
    -- Art. 55 & 56: Micro notification 31 March; Q4 2026 return due 25 Jan 2027
    microNotificationDeadlineArt55 2026 = ymd 2026 3 31 ∧
    evalMicroFilingDeadlineArt56 (.quarterlyReturn 2026 .q4 false) = .dueOnDay (ymd 2027 1 25) ∧
    -- OUG 8/2026 Art. 7 + OMF 987/2026: CIT 100,000 RON minus 20,000 RON redirected = 80,000 RON base -> 3% = 2,400 RON!
    evalBonification3Pct
      { regime := .fy2025_Oug8_Omf987
        taxpayer := .citOrImcaAnnual 10000000 2000000
        allVectorReturnsFiled := some true
        taxPaidFullAndOnTime := some true
        noOtherArrearsAtDeadline := some true } =
      .value { eligible := true, bonificationBaseBani := 8000000
               bonusExactBani := 240000, bonusRoundedWholeLeuBani := 240000
               compensationOnlyUntilPrescr := true } ∧
    -- OUG 8/2026 Art. 7(6)(b): +3% exact increase (100,000 -> 103,000) keeps bonus; +3.01% (103,010) cancels!
    evalBonificationPostDecision .fy2025_Oug8_Omf987 10000000 10300000 = .value (.keepInitial 300000) ∧
    evalBonificationPostDecision .fy2025_Oug8_Omf987 10000000 10301000 = .value (.cancelCompletely 300000) ∧
    -- OMF 5/2026 (FY 2024): any audit upward adjustment (even +1%) cancels!
    evalBonificationPostDecision .fy2024_Oug107_Omf540_Omf5 10000000 10100000 = .value (.cancelCompletely 300000) := by
  decide +kernel

end RoFiscal.L2.CitResidual_SpecA
