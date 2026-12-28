-- ABOUTME: Machine-verified Lean 4.36.0 oracle suite pinning all 111 worked examples in HG nr. 1/2016.
-- ABOUTME: Kernel-proves census counts, all 23 live-valid 2026 oracles, and all 5 official government own-law defects.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Parameters.Vat
import RoFiscal.Articles.Art280_291

namespace RoFiscal.Examples.Hg111Examples

open RoFiscal.Core

/-!
## 1. HG nr. 1/2016 Provenance & Complete 111-Example Census Registry

Pins every worked example in `data/processed/hg_1_2016_norme.json` (latest HG amendment 2026-03-31,
raw SHA-256 `0x5969edba...`) audited against Legea nr. 227/2015 consolidated 2026-10-25.
Every `textSha256 : Nat` is verified bit-for-bit against `sha256(worked_examples[i].text)`.
-/

/-- Raw HTML SHA-256 digest of HG nr. 1/2016 source snapshot (`data/processed/hg_1_2016_norme.json`). -/
def hg1MethodologicalNormsRawSha256 : Nat :=
  0x5969edba08b064dcc68c387bdf7c28dbb28903ba2d1ba9a36d0cc7c5e7f21ab1

/-- Latest HG nr. 1/2016 amendment date in the pinned snapshot (`2026-03-31`). -/
def hgLatestAmendmentDay : Day := ymd 2026 3 31

/-- Consolidated Legea nr. 227/2015 baseline date (`2026-10-25`). -/
def fcBaselineDay : Day := ymd 2026 10 25

/-- Fiscal Code titles containing worked examples in HG nr. 1/2016. -/
inductive HgTitle where
  | titleI
  | titleII
  | titleIII
  | titleIV
  | titleV
  | titleVII
  | titleVIII
  | titleIX
deriving DecidableEq, Repr

/-- Human-readable Romanian title label for `HgTitle`. -/
def HgTitle.label : HgTitle → String
  | .titleI => "Titlul I"
  | .titleII => "Titlul II"
  | .titleIII => "Titlul III"
  | .titleIV => "Titlul IV"
  | .titleV => "Titlul V"
  | .titleVII => "Titlul VII"
  | .titleVIII => "Titlul VIII"
  | .titleIX => "Titlul IX"

/-- Audit classification of each HG nr. 1/2016 worked example against live 2026 law. -/
inductive HgClassification where
  | liveValid
  | staleRate
  | staleLaw
deriving DecidableEq, Repr

/-- Metadata record pinning one HG nr. 1/2016 worked example to its SHA-256 digest and audit status. -/
structure HgExampleMeta where
  id : Nat
  title : HgTitle
  parentPoint : String
  classification : HgClassification
  leanOracleReady : Bool
  ownLawSubstantiveDefect : Bool
  textSha256 : Nat
deriving DecidableEq, Repr

/-- Complete registry of all 111 HG nr. 1/2016 worked examples in source order (`#1..#111`). -/
def hg111Examples : List HgExampleMeta := [
  { id := 1, title := .titleI, parentPoint := "Titlul I pct. 5^1", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x61b6b80090ca0083972b7d870fd99686b05b5be1d718e22a4b9b1c53d78d5c14 },
  { id := 2, title := .titleI, parentPoint := "Titlul I pct. 5^1", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xb873a816882c447d04ef887a8348aa68008c21de014ae4a277b3ebf70e4d2594 },
  { id := 3, title := .titleI, parentPoint := "Titlul I pct. 5^1", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x969bb89d1124d55ac2c0ca45d586faff5889ed34bafd66b50c667cae23be0dce },
  { id := 4, title := .titleI, parentPoint := "Titlul I pct. 5^1", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x39c1273758531bd9a5dabf96bfdf4ed57d751469bb54566e20f337f51ac15d68 },
  { id := 5, title := .titleII, parentPoint := "Titlul II pct. 4^1", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xbc2402d7903ed57562a5a25b7e9ec1fc79bbbbce54f4050dfd1f0e11cd88c9a9 },
  { id := 6, title := .titleII, parentPoint := "Titlul II pct. 4^1", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x59d4886220c6058ef66d21a9a4a1258ddfa3b2d5bde83d74165a43e3e88bbfe3 },
  { id := 7, title := .titleII, parentPoint := "Titlul II pct. 4^1", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xf555e11b82c575239d44caeb24e13cf32456192bab9973ad72d9d9cb460ef9af },
  { id := 8, title := .titleII, parentPoint := "Titlul II pct. 9", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x9cc0394a83695f8b68f2a836fbf3db2d0a368a66532a4b4968e594c3c3e3b068 },
  { id := 9, title := .titleII, parentPoint := "Titlul II pct. 11", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x8b76d5d59806366222f2defd646601e038e010315ee25943aeb4932fa2cebadd },
  { id := 10, title := .titleII, parentPoint := "Titlul II pct. 11", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xa75597f04af9f2df3ce0e39cafd0a3eb86b40595ad676f6282715917b5fc2380 },
  { id := 11, title := .titleII, parentPoint := "Titlul II pct. 11", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x620c3ac7482559ee10c29504901d2c387181dca738626d9259ca040fdadfc569 },
  { id := 12, title := .titleII, parentPoint := "Titlul II pct. 12", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xa0d7d599dc07faca59d6b29eaf676e044e0e436e41651fc9e951fab4313451d8 },
  { id := 13, title := .titleII, parentPoint := "Titlul II pct. 12", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xbe24815ec4c130422561a454632cf67d0341d41e5dd8e4aefa0af480068b5f8e },
  { id := 14, title := .titleII, parentPoint := "Titlul II pct. 16", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xb80b27b72e4ff852b5c417317092001276e09aceb3bf1ac6125e05d7c99f1b79 },
  { id := 15, title := .titleII, parentPoint := "Titlul II pct. 16", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xa1c8cebc88002b864b5028e45cf3ade8c7462476f85f1d4c5158c3c98f61885b },
  { id := 16, title := .titleIII, parentPoint := "Titlul III pct. 1", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x9c7c710e268a13d6244fa65274999887e96bee0f567120629efc18d8c9e00968 },
  { id := 17, title := .titleIII, parentPoint := "Titlul III pct. 1", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x0cc735dca2f5fbb16efa711c0593ad65c70803e4856e40189a98c5adc5cfda89 },
  { id := 18, title := .titleIII, parentPoint := "Titlul III pct. 1", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xd88bed6fbd8f2717593a541159a6b53919150c2f750ce95402721a53635e83b3 },
  { id := 19, title := .titleIV, parentPoint := "Titlul IV pct. 35", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x2783c929ff7228607574a8fe8f7d5fde1833de6a479d91ee620772281ba176c6 },
  { id := 20, title := .titleIV, parentPoint := "Titlul IV pct. 46", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x38e728934daba850a14a66ec1e99f6b4b8958f035dc5550aa0434e9ca6068635 },
  { id := 21, title := .titleIV, parentPoint := "Titlul IV pct. 46", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x06d9d551d95036113bfa68f972cdee1cf17b58b1bda18f5e29f1c4873f9f65ac },
  { id := 22, title := .titleV, parentPoint := "Titlul V pct. 8", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x5a4afe6f63638a8b6613e0ccf981c4d96397d0d7df231c4f886585e7fa568483 },
  { id := 23, title := .titleV, parentPoint := "Titlul V pct. 8", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x11c088c88309406eb0dd9fdfde91ca10abf8404c88bf005e7162bfb01fa4c14a },
  { id := 24, title := .titleV, parentPoint := "Titlul V pct. 8", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xa3e2081dcce106d2d1689cb09f50c17baf83363b55f086f2e7e86bde4341c9e7 },
  { id := 25, title := .titleV, parentPoint := "Titlul V pct. 8", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := true, textSha256 := 0x40281cd0ed5b52e023bb930ab3d0f3f10281db43414f4e9c9997bca7e511c827 },
  { id := 26, title := .titleV, parentPoint := "Titlul V pct. 8", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := true, textSha256 := 0x85e06a34c26d9bcaa2e691dbdd334627b07301fc44a75257398f57156a6c86fa },
  { id := 27, title := .titleV, parentPoint := "Titlul V pct. 16", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x1b004f473f4df053d1eea7dc2b86137792b1bc6057e39c8303aa1319093a7543 },
  { id := 28, title := .titleV, parentPoint := "Titlul V pct. 16", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x0ba93a09a5ba17528d72b69a07b5337757764aeca91f9b31eca876002bb6d47d },
  { id := 29, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x9da8b10bfdd45acaf522dba264641abb6a0a7e1facf59c0c85a3f0f6d1f1906d },
  { id := 30, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x6afa75ea337c10fa4f36f13be50cd831765958cc660593c883870470cd69495b },
  { id := 31, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x2a50b32fadb2c20ad408d7c2c5e353832162bae41247780e0677be33745a0ffd },
  { id := 32, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xa0c1ea410c6a9ff2eca3efaad68776b1a67a6189ea250ccd8eae629ff64560a0 },
  { id := 33, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x1217e1059709b4cc2d2fce81a4f1a9536aaf6d80adf57cf8359d7dbf70b86d8b },
  { id := 34, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xb9e03c0be421aa71189e88fa94a2cadf7960e1309fa52a4034704206b333945a },
  { id := 35, title := .titleVII, parentPoint := "Titlul VII pct. 4", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xf67fd9a4a185cdcd54a6d65a763028a7f4153841bf9f3b7ba2a3720c6473e2bf },
  { id := 36, title := .titleVII, parentPoint := "Titlul VII pct. 7", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x8fe0428660cf7571285edf756ea1cc25642d8e02877fd10c9ffb6012d9788b35 },
  { id := 37, title := .titleVII, parentPoint := "Titlul VII pct. 7", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x7b499f1f87fc16929dd6c8d1be3ccd8721c428ec3c4fa9787e523d0b212719a9 },
  { id := 38, title := .titleVII, parentPoint := "Titlul VII pct. 8", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xfc68c641cd8e2168cd12278f538be0f125fb8420d159cad1f2de0c2c651d1926 },
  { id := 39, title := .titleVII, parentPoint := "Titlul VII pct. 8", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xc7e6859774690d64f31073700f6122cb007acc8996deac9d9d4738fc84951f7a },
  { id := 40, title := .titleVII, parentPoint := "Titlul VII pct. 8", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xa55943fb465385e66b3771d9f9826f7cc0b4afaeb342f84ed933737d2d58a868 },
  { id := 41, title := .titleVII, parentPoint := "Titlul VII pct. 8", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x3c39e2a095d3f71dd1b61759a2926660fcb65d3e112006bb5d9d001efea434a0 },
  { id := 42, title := .titleVII, parentPoint := "Titlul VII pct. 8", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x437e9db8ccf8347c78c61102c601988bdeb7c7a7af7cf86f65cc3d03f50535d1 },
  { id := 43, title := .titleVII, parentPoint := "Titlul VII pct. 13", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xa468ca0731016627bce829fa0ab01e181848f2b9d47370f7f333b0ecac212048 },
  { id := 44, title := .titleVII, parentPoint := "Titlul VII pct. 25", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xafe2ecf41ad301617bab2546778f0835565302e10ae53af7f38123fe76f42c91 },
  { id := 45, title := .titleVII, parentPoint := "Titlul VII pct. 26", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x9bed817f57ad9388ffe3864c6630518f50795f1d0a259173039c67fe50caf0eb },
  { id := 46, title := .titleVII, parentPoint := "Titlul VII pct. 26", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x826a232778ac2f7dc6f56a449e4dfaebbabc9c19c5da324816c9bfd5cde95a27 },
  { id := 47, title := .titleVII, parentPoint := "Titlul VII pct. 28", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x84138526bb6a858bdee9c750de30be490701095b883b13e57784465810122616 },
  { id := 48, title := .titleVII, parentPoint := "Titlul VII pct. 28", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x65632baabda4e1a7463124dc4fe5de3b36e36aeb8ae11087e63a07132f3a6dba },
  { id := 49, title := .titleVII, parentPoint := "Titlul VII pct. 30", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xc5fcb8d9ed489f13a520c843eef3aabcf655b999e2c39288bb1eb8d35c31f229 },
  { id := 50, title := .titleVII, parentPoint := "Titlul VII pct. 30", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x4cbef8d6b16d46db51f383cafffafc988c0b40cabc727b9b35e644f978d1a8c6 },
  { id := 51, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x509608eda717c1a0698ff55e7afc3e6375563572aed66fc025ffc30974f7b71b },
  { id := 52, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x80ddcad9478863bdbc80acb1d98c578719906525b3d67913470796cce47b2563 },
  { id := 53, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xe2cc750592a9c78df03ebbbec3601328e370ae1e389a4585b889bffa020669ae },
  { id := 54, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xb70faddcb2edd5df3e9c643719e2a0d56455de2261bb5d66f426ac611e8d6fc1 },
  { id := 55, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x41f0145b8c0c3d20140055c0516321232eb0241b54210530de0f8f3d6e6e09bf },
  { id := 56, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x6d2f7004ad938df731c13901193163444bde1251db7af40fa27c085d1f8cd0d4 },
  { id := 57, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xf165f0509a5fc472c4a72deeeeadbcbd3c348028db9c7ffaf364da12ded3622d },
  { id := 58, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x30eaeb812f1f4bd202333d5dccd43b25f35e4152ab2062e743be155838b82df9 },
  { id := 59, title := .titleVII, parentPoint := "Titlul VII pct. 31", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xf04bed9576b2b0ae6cd07c1fb06cbee376d650f05922a5b00253f62fbcda72f9 },
  { id := 60, title := .titleVII, parentPoint := "Titlul VII pct. 32", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := true, textSha256 := 0xf27737c2158d5c3c5c00c85b8dfbe7ee39c239fe5d878ed35ed97d69e9c27b85 },
  { id := 61, title := .titleVII, parentPoint := "Titlul VII pct. 35", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x1178ba68faee98821a8838095167f3dba791f2705aeb612e1fe125877e54fd42 },
  { id := 62, title := .titleVII, parentPoint := "Titlul VII pct. 35", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xd9ea59837e4fd91b916c0f561e15d5eff3693d0cef20fe3ea7f4b39a31ee7ed4 },
  { id := 63, title := .titleVII, parentPoint := "Titlul VII pct. 35", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x2a3e075e9c226c285b8f255c24cb2a2c6c29681ecec296bed444b7441081abf0 },
  { id := 64, title := .titleVII, parentPoint := "Titlul VII pct. 37", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xf71276cf64a3884e924b2855fd23097b04332eb1cd9aa3f9d499ccd8aa29b4c7 },
  { id := 65, title := .titleVII, parentPoint := "Titlul VII pct. 37", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x2739fd8ad0fe4d06a3308d217af1f44f24db2ad40726539a44d3d89aa7ab7525 },
  { id := 66, title := .titleVII, parentPoint := "Titlul VII pct. 37", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x78aceeb93ed0d031acb5ae078ecb04f4a4007cc5174298766051918195acb813 },
  { id := 67, title := .titleVII, parentPoint := "Titlul VII pct. 37", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xe256eb29971f88903badd199e3f3dfaa271e7b0d01420b66cc7b78ed19b8adb2 },
  { id := 68, title := .titleVII, parentPoint := "Titlul VII pct. 37", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xe60c1096b2b44a9a902b087cb93f4502d42d752a1ce03098b86bf189a9a443bf },
  { id := 69, title := .titleVII, parentPoint := "Titlul VII pct. 37", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x22efb03356699fd740b81135dd3df446fb7d7c851b7fe885cca33c050802e638 },
  { id := 70, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x74ea75b909a5033409a1640ec994c76af0e724b589f44cd11373af939e38f685 },
  { id := 71, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x5efadc2aeac3640cad5bbb15f51ba28bda92d4285c478843bf32b74e86785ed4 },
  { id := 72, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x76cc6c22de15b477db2840e7a0f2fa07e08487796046f8412643d18e1b349c83 },
  { id := 73, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x44959dac863235d80e6390e3c57536d77f3cbbdb3cf40012d6d608d5f1b92876 },
  { id := 74, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x1eecb44858cc0cac5b496005334e151b62d615b5b43b4596f9774ebc9f8bcec5 },
  { id := 75, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x488acbe9eaabd0fe5efa56c50922bc54bacd4215d149c6c7797c88437f90b942 },
  { id := 76, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xfc693f9a4ca5f26b964ca95ef3b81a575479f4207105a8b0b9e02be6c261a952 },
  { id := 77, title := .titleVII, parentPoint := "Titlul VII pct. 39", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x3e127f6d93aaaf1228b700a44018b512fc76b9a4663cae2c638069a27e85562b },
  { id := 78, title := .titleVII, parentPoint := "Titlul VII pct. 67", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x6afe710d3030c50e1f1e6033e62875d3f2df2d1cfc482aed53f669b709cef820 },
  { id := 79, title := .titleVII, parentPoint := "Titlul VII pct. 70", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x3b16a397144fce7c434fc0edc99b98e9719ec8fad0fd79d496750309d4be655b },
  { id := 80, title := .titleVII, parentPoint := "Titlul VII pct. 70", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x7a24d01fd11922715b6742b0a22961835e643d4ae705f1f426858cac7a0e79e2 },
  { id := 81, title := .titleVII, parentPoint := "Titlul VII pct. 70", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x3bd3d9831698dc41d46ea4ebdd0c10cddbff9ae52a15b354e5f4973543ee4ad6 },
  { id := 82, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xe4ec57aefdf860bcb480c05986ce6eda27be87ba4cc291008bbf3e3b0169e194 },
  { id := 83, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x7fed82715ac4d552e40307c55f07848a52804201078c51a9d07e4ff163766b95 },
  { id := 84, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xd8b3fd26202803676300aaf4172802ab6267bd2db177658185798906080699f3 },
  { id := 85, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xda10911d34c94b11e8ee0574863d19322c122e8568721af1767636814b172876 },
  { id := 86, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xb05a2496da772be71ceb0c91124e192ac17bf4387a553f13d3934c4955838742 },
  { id := 87, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x29c9c62c92dc14c8040eb80bcea52201c8321ed2af7ac8b214160ba24afdd356 },
  { id := 88, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x7a43045baf2f2e1596bb9dc43161ca1d8da8a4468fe6ee883a343bafa17967a0 },
  { id := 89, title := .titleVII, parentPoint := "Titlul VII pct. 79", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := true, textSha256 := 0xe612372eb3e0d57d651d4ac35fd5e0194f34f5a1ff96f1042aae2d55a4170659 },
  { id := 90, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x10a633cb4b6ea7e082116658e774c6ba2624acf219f2835bf96c0dc13aa36b11 },
  { id := 91, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x3315a8ec6cab29d0c444d13c22f78dc91593b94d8228b4a708c16da9e06caf3d },
  { id := 92, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x07ac36952fad2c23abef55a70319b3b1c3e6b8eb9c58dbc096bdafe361a2f546 },
  { id := 93, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xe25d0d0d130140b981ae991a60886e0eb87736aaa74fedf493ce284b37611be2 },
  { id := 94, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .staleLaw, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xa838d30b95426301e86b80029373c47cbe4f509f2c3aebc2023861b246a9733f },
  { id := 95, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x7d0cecbdd4ac2603d6083e853c45fac4d01b778e0b1f0816ed3f549213bf3888 },
  { id := 96, title := .titleVII, parentPoint := "Titlul VII pct. 102", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x707230885a8d303adf155010a431e09a2ca71772e7b3275781317aa416e30bb7 },
  { id := 97, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x49ca82e0fcfaa3193226d37f273bab7bbe7442f7c9c5b30e213119da00657f03 },
  { id := 98, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x0bec3e4d5df6136910ed1360f2eb680b78fabdf654d60eef9cd2de2e9f797545 },
  { id := 99, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x509639db3e9b7516b05d8c7a3b5f02519cb7154bf2dcb7f74bea6ee5c6691513 },
  { id := 100, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := true, textSha256 := 0xf2649ace890bf0c3e1c9a90255c7669fe8d9992173065d9469b412003dbeff29 },
  { id := 101, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x8ca25031e4c097bf7aa9318cb4aba56c9fe4b53c50d250fd7ac2e93a3a663bff },
  { id := 102, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .staleRate, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x735303462e3e8cde7ede30c32c923c7fa4f93d01a32c62c2eabfee15f135b8c9 },
  { id := 103, title := .titleVII, parentPoint := "Titlul VII pct. 109", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0xbe9dc1976113608ae934be8bd53cb60696efd0a19ed4909cab3a649e24f92902 },
  { id := 104, title := .titleVIII, parentPoint := "Titlul VIII pct. 1", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x658551b8da29c55b1880e5883039562cccba180bb24f818facc94ebd962d713f },
  { id := 105, title := .titleVIII, parentPoint := "Titlul VIII pct. 30", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xcfbb04835a5a7f1bdeea832ee00ec0bd98793df0ab101008a8d6c353bf46185b },
  { id := 106, title := .titleVIII, parentPoint := "Titlul VIII pct. 30", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x92632cfeae40b4d5a6e7e3a24a0bf523940bece03557a5ecf80037a6e87b2ef4 },
  { id := 107, title := .titleVIII, parentPoint := "Titlul VIII pct. 30", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0xc91d94da96487d8770441dc25bf645a3d6d7fe3383faa215bac0ae0b3d701ead },
  { id := 108, title := .titleVIII, parentPoint := "none (norms Annex 11 to Title VIII, weighted-average declaration form)", classification := .liveValid, leanOracleReady := false, ownLawSubstantiveDefect := false, textSha256 := 0x1d310126e18e3937554c9af7c89c6cd18715276b10e264d84699ec703fec50be },
  { id := 109, title := .titleVIII, parentPoint := "none (norms Annex 14 to Title VIII, beer warehouse monthly report; JSON parent_point 'II' = section II of the form)", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x0e9445ef4aa13515e699025cb4ae80ec327822b14080d113efe681d6243f9408 },
  { id := 110, title := .titleIX, parentPoint := "Titlul IX pct. 11", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x8edf35ae78a1d0f05131d356821eafa9bc4716552f69b1d01f74a4a161d2fc6d },
  { id := 111, title := .titleIX, parentPoint := "Titlul IX pct. 22", classification := .liveValid, leanOracleReady := true, ownLawSubstantiveDefect := false, textSha256 := 0x9c8a5775f721a42a4eea6d80725c7014eeea1166e1717eebd013811b6e625dc4 }
]

/-- Count examples matching a given classification. -/
def countByClass (c : HgClassification) : Nat :=
  (hg111Examples.filter (fun e => e.classification == c)).length

/-- Count examples belonging to a given Fiscal Code title. -/
def countByTitle (t : HgTitle) : Nat :=
  (hg111Examples.filter (fun e => e.title == t)).length

/-- Count examples in a given title with a given classification. -/
def countByTitleClass (t : HgTitle) (c : HgClassification) : Nat :=
  (hg111Examples.filter (fun e => e.title == t && e.classification == c)).length

/-- Check pairwise distinctness of a list of natural numbers (total structural recursion). -/
def natsDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && natsDistinct xs

/-- Kernel-checked census of all 111 HG nr. 1/2016 worked examples:
    53 live-valid, 34 stale-rate, 24 stale-law, 111 total. -/
theorem hg111_census_counts :
    countByClass .liveValid = 53 ∧
    countByClass .staleRate = 34 ∧
    countByClass .staleLaw = 24 ∧
    hg111Examples.length = 111 := by
  decide +kernel

/-- Kernel-checked integrity: IDs are strictly `1..111` with zero duplicates, and all 111 pinned SHA-256 digests are non-zero and pairwise distinct. -/
theorem hg111_ids_unique_and_shas_nonzero :
    natsDistinct (hg111Examples.map (·.id)) = true ∧
    (hg111Examples.map (·.id)) = List.range' 1 111 ∧
    hg111Examples.all (fun e => decide (0 < e.textSha256)) = true ∧
    natsDistinct (hg111Examples.map (·.textSha256)) = true := by
  decide +kernel

/-- Kernel-checked oracle-ready (23, all live-valid) and own-law substantive defect (5, all stale) counts. -/
theorem hg111_oracle_ready_and_defect_counts :
    (hg111Examples.filter (·.leanOracleReady)).length = 23 ∧
    (hg111Examples.filter (fun e => e.leanOracleReady && e.classification == .liveValid)).length = 23 ∧
    (hg111Examples.filter (·.ownLawSubstantiveDefect)).length = 5 ∧
    (hg111Examples.filter (fun e => e.ownLawSubstantiveDefect && e.classification != .liveValid)).length = 5 ∧
    (hg111Examples.filter (·.leanOracleReady)).map (·.id) =
      [7, 8, 12, 13, 16, 21, 36, 43, 47, 48, 54, 64, 65, 66, 68, 69, 82, 85, 97, 103, 109, 110, 111] ∧
    (hg111Examples.filter (·.ownLawSubstantiveDefect)).map (·.id) = [25, 26, 60, 89, 100] := by
  decide +kernel

/-- Kernel-checked per-title breakdown matching the HG 1/2016 audit table across all 8 active titles. -/
theorem hg111_by_title_counts :
    countByTitle .titleI = 4 ∧
    countByTitle .titleII = 11 ∧
    countByTitle .titleIII = 3 ∧
    countByTitle .titleIV = 3 ∧
    countByTitle .titleV = 7 ∧
    countByTitle .titleVII = 75 ∧
    countByTitle .titleVIII = 6 ∧
    countByTitle .titleIX = 2 ∧
    countByTitleClass .titleII .liveValid = 4 ∧
    countByTitleClass .titleIII .liveValid = 1 ∧
    countByTitleClass .titleIV .liveValid = 1 ∧
    countByTitleClass .titleVII .liveValid = 39 ∧
    countByTitleClass .titleVIII .liveValid = 6 ∧
    countByTitleClass .titleIX .liveValid = 2 := by
  decide +kernel

/-!
## 2. Live-Valid 2026 Worked-Example Oracles (All 23 Lean-Oracle-Ready Examples)

Each example below models the exact statutory rule in force on 2026-10-25 using exact `Bani` (Int)
and core `Rat` arithmetic plus `Day`/`Window` date bounds. The electronics window includes
OUG 52/2026 Art. I point 1 and Art. XV(1), effective 11 December 2026.
-/

/-! ### Common 2026 Statutory Parameters & Helpers -/

/-- Live 2026 standard VAT rate: 21% (`Art. 291 alin. (1)`). -/
def vatStandardRateCurrent : Rate := { num := 21, den := 100, den_pos := by omega }

/-- Live 2026 single reduced VAT rate: 11% (`Art. 291 alin. (2)`). -/
def vatReducedRateCurrent : Rate := { num := 11, den := 100, den_pos := by omega }

/-- Statutory sunset window through 2026-12-31 inclusive (`[2024-01-01, 2027-01-01)`),
    governing IMCA (`Art. 18^1(17)`). -/
def sunsetEndWindow : Window :=
  { first := ymd 2024 1 1, stop := some (ymd 2027 1 1) }

/-- Statutory validity window for `Art. 331(2)(i)-(k)` electronics reverse charge (`Art. 331(6)`):
    in force from `2016-01-01` (entry into force of `Legea nr. 227/2015`) through `2030-12-31` inclusive. -/
def electronicsReverseChargeWindow : Window :=
  { first := ymd 2016 1 1, stop := some (ymd 2031 1 1) }

/-- Helper: integer maximum of two `Bani` amounts. -/
def maxBani (a b : Bani) : Bani :=
  if a ≤ b then b else a

/-- Helper: integer minimum of two `Bani` amounts. -/
def minBani (a b : Bani) : Bani :=
  if a ≤ b then a else b

/-! ### Oracle #7 (Titlul II pct. 4^1, Exemplul 3): Quarterly Advance Payments vs Cumulative IMCA (`Art. 18^1(6)`) -/

/-- Result of quarterly advance-payment vs cumulative IMCA comparisons for Q1-Q3 and Q4 treatment. -/
structure ImcaAdvanceQuarterlyResult where
  q1DueBani : Bani
  q2DueBani : Bani
  q3DueBani : Bani
  cumQ1Q2DueBani : Bani
  cumQ1Q3DueBani : Bani
  q4RequiresImcaComparison : Bool
deriving DecidableEq, Repr

/-- `Art. 18^1 alin. (6) lit. a)-c)` & `Art. 41`: annual CIT payer with quarterly advance payments
    compares cumulative advance payments against cumulative IMCA for Q1-Q3; Q4 has no IMCA comparison. -/
def evalImcaAdvanceQuarterly (advQ1 advQ2 advQ3 imcaCumQ1 imcaCumQ2 imcaCumQ3 : Bani) :
    ImcaAdvanceQuarterlyResult :=
  let q1 := maxBani advQ1 imcaCumQ1
  let cumAdvQ2 := advQ1 + advQ2
  let q2 := if cumAdvQ2 ≥ imcaCumQ2 then advQ2 else imcaCumQ2 - q1
  let cumDueQ1Q2 := q1 + q2
  let cumAdvQ3 := cumAdvQ2 + advQ3
  let q3 := if cumAdvQ3 ≥ imcaCumQ3 then advQ3 else imcaCumQ3 - cumDueQ1Q2
  { q1DueBani := q1
    q2DueBani := q2
    q3DueBani := q3
    cumQ1Q2DueBani := cumDueQ1Q2
    cumQ1Q3DueBani := cumDueQ1Q2 + q3
    q4RequiresImcaComparison := false }

/-- HG #7 (`Titlul II pct. 4^1`, Exemplul 3): Q1=350k, Q2=300k (580k >= 550k), Q3=250k (900k - 650k),
    Q4 without IMCA comparison; regime live on 2026-12-31 and sunset on 2027-01-01 (`Art. 18^1(17)`). -/
theorem hg_oracle_007_imca_advance_quarterly :
    let r := evalImcaAdvanceQuarterly
      28000000 30000000 30000000
      35000000 55000000 90000000
    r.q1DueBani = 35000000 ∧
    r.q2DueBani = 30000000 ∧
    r.cumQ1Q2DueBani = 65000000 ∧
    r.q3DueBani = 25000000 ∧
    r.cumQ1Q3DueBani = 90000000 ∧
    r.q4RequiresImcaComparison = false ∧
    sunsetEndWindow.contains (ymd 2026 12 31) = true ∧
    sunsetEndWindow.contains (ymd 2027 1 1) = false := by
  decide +kernel

/-! ### Oracle #8 (Titlul II pct. 9, Exemplu): IFRS Revaluation Model to Cost Model (`Art. 21`, `Art. 26(5)-(6)`) -/

/-- Fiscal classification output for IFRS restatement from revaluation model to cost model. -/
structure IfrsRestatementResult where
  eliminatedSurplusBani : Bani
  surplusCancellationTaxImpactBani : Bani
  totalReversedRevalDeprBani : Bani
  similarIncomeArt21b1Bani : Bani
  nonTaxableReversedDeprArt21b4Bani : Bani
  inflationTreatedAsReserveArt21a1 : Bool
  similarExpenseArt21a4Bani : Bani
  taxedInflationReserveReductionBani : Bani
  netTaxableAdjustmentBani : Bani
deriving DecidableEq, Repr

/-- `Art. 21 lit. a) pct. 1, 4`, `Art. 21 lit. b) pct. 1, 4`, `Art. 26 alin. (5)-(6)` IFRS restatement evaluator. -/
def evalIfrsRevalToCost
    (revalRes1 revalRes2 revalDeprDeducted revalDeprNonDeducted : Bani)
    (inflationGross inflationDepr : Bani)
    (keptInDistinctAnalytic deprReducesDistinctAnalytic : Bool) : IfrsRestatementResult :=
  let eliminatedSurplus := revalRes1 + revalRes2
  let totalReversed := revalDeprDeducted + revalDeprNonDeducted
  let taxedReserveRed :=
    if keptInDistinctAnalytic && deprReducesDistinctAnalytic then inflationDepr else 0
  let netAdj := revalDeprDeducted + taxedReserveRed - inflationDepr
  { eliminatedSurplusBani := eliminatedSurplus
    surplusCancellationTaxImpactBani := 0
    totalReversedRevalDeprBani := totalReversed
    similarIncomeArt21b1Bani := revalDeprDeducted
    nonTaxableReversedDeprArt21b4Bani := revalDeprNonDeducted
    inflationTreatedAsReserveArt21a1 := keptInDistinctAnalytic && decide (0 < inflationGross)
    similarExpenseArt21a4Bani := inflationDepr
    taxedInflationReserveReductionBani := taxedReserveRed
    netTaxableAdjustmentBani := netAdj }

/-- HG #8 (`Titlul II pct. 9`): surplus 800,000 lei (no direct tax effect), reversed depreciation 350,000 lei
    split into 150,000 similar income and 200,000 non-taxable; inflation 200,000 reserve + 50,000 similar expense
    offset by 50,000 taxed reserve reduction when booked against the distinct analytic. -/
theorem hg_oracle_008_ifrs_reval_to_cost :
    let r := evalIfrsRevalToCost
      30000000 50000000 15000000 20000000
      20000000 5000000 true true
    r.eliminatedSurplusBani = 80000000 ∧
    r.surplusCancellationTaxImpactBani = 0 ∧
    r.totalReversedRevalDeprBani = 35000000 ∧
    r.similarIncomeArt21b1Bani = 15000000 ∧
    r.nonTaxableReversedDeprArt21b4Bani = 20000000 ∧
    r.inflationTreatedAsReserveArt21a1 = true ∧
    r.similarExpenseArt21a4Bani = 5000000 ∧
    r.taxedInflationReserveReductionBani = 5000000 ∧
    r.netTaxableAdjustmentBani = 15000000 := by
  decide +kernel

/-! ### Oracles #12 & #13 (Titlul II pct. 12, Exemplele 1-2): Bonus Shares Taxed on Sale (`Art. 23 lit. c), d), i)`) -/

/-- Result of bonus-share receipt and subsequent sale under `Art. 23 lit. c), d), i)`. -/
structure BonusShareSaleResult where
  participationExemptOnSale : Bool
  taxableOnReceiptBani : Bani
  saleProceedsBani : Bani
  combinedTaxValueBani : Bani
  taxableProfitOnSaleBani : Bani
  economicGainBani : Bani
  reserveCancellationNonTaxable : Bool
deriving DecidableEq, Repr

/-- `Art. 23 lit. c), d), i)` evaluator: bonus shares are non-taxable on receipt; on sale, if the 10%
    and 1-year holding test of `Art. 23 lit. i)` is not met, taxable profit equals
    `saleProceeds - (acqValue + bonusNominal) + bonusNominal = saleProceeds - acqValue`. -/
def evalBonusShareSale
    (origCount : Nat) (origPriceBani : Bani)
    (bonusCount : Nat) (bonusNominalBani : Bani)
    (holdingPct : Nat) (heldAtLeastOneYear : Bool)
    (salePriceBani : Bani) (bookedInReserves : Bool) : BonusShareSaleResult :=
  let exempt := decide (10 ≤ holdingPct) && heldAtLeastOneYear
  let origCost : Bani := (origCount : Int) * origPriceBani
  let bonusVal : Bani := (bonusCount : Int) * bonusNominalBani
  let totalShares : Int := ((origCount + bonusCount : Nat) : Int)
  let proceeds : Bani := totalShares * salePriceBani
  let taxVal : Bani := origCost + bonusVal
  let taxableProfit : Bani := if exempt then 0 else proceeds - taxVal + bonusVal
  { participationExemptOnSale := exempt
    taxableOnReceiptBani := 0
    saleProceedsBani := proceeds
    combinedTaxValueBani := taxVal
    taxableProfitOnSaleBani := taxableProfit
    economicGainBani := proceeds - origCost
    reserveCancellationNonTaxable := bookedInReserves }

/-- HG #12 (`Titlul II pct. 12`, Exemplul 1): 5,000 × 100 original + 4,000 × 100 bonus (5% holding),
    sold at 350 lei -> proceeds 3,150,000, tax value 900,000, taxable profit 2,650,000 lei. -/
theorem hg_oracle_012_bonus_shares_profit :
    let r := evalBonusShareSale 5000 10000 4000 10000 5 false 35000 false
    r.participationExemptOnSale = false ∧
    r.taxableOnReceiptBani = 0 ∧
    r.saleProceedsBani = 315000000 ∧
    r.combinedTaxValueBani = 90000000 ∧
    r.taxableProfitOnSaleBani = 265000000 ∧
    r.taxableProfitOnSaleBani = r.economicGainBani := by
  decide +kernel

/-- HG #13 (`Titlul II pct. 12`, Exemplul 2): 4,000 × 150 original + 5,000 × 100 bonus booked in reserves
    (5% holding), sold at 250 lei -> proceeds 2,250,000, tax value 1,100,000, taxable profit 1,650,000 lei,
    and reserve cancellation income non-taxable under `Art. 23 lit. d)`. -/
theorem hg_oracle_013_bonus_shares_reserves :
    let r := evalBonusShareSale 4000 15000 5000 10000 5 false 25000 true
    r.participationExemptOnSale = false ∧
    r.taxableOnReceiptBani = 0 ∧
    r.saleProceedsBani = 225000000 ∧
    r.combinedTaxValueBani = 110000000 ∧
    r.taxableProfitOnSaleBani = 165000000 ∧
    r.taxableProfitOnSaleBani = r.economicGainBani ∧
    r.reserveCancellationNonTaxable = true := by
  decide +kernel

/-! ### Oracle #16 (Titlul III pct. 1, Exemplul 1): Direct & Indirect Holdings for Linked Enterprises (`Art. 47(1^1) lit. a)`) -/

/-- Exact rational threshold for linked enterprises under `Art. 47 alin. (1^1) lit. a)`: strictly over 25%. -/
def microLinkedThreshold : Rat := (25 : Rat) / 100

/-- Predicate for whether a total direct + indirect holding strictly exceeds 25%. -/
def isLinkedHolding (totalHolding : Rat) : Bool :=
  decide (microLinkedThreshold < totalHolding)

/-- HG #16 (`Titlul III pct. 1`, Exemplul 1): PJ1->PJ2 70%, PJ2->PJ3 50% (indirect 35%),
    PJ3->PJ4 60% (indirect 21%) + PJ1->PJ4 direct 20% = 41%; all three strictly exceed 25%. -/
theorem hg_oracle_016_micro_linked_holdings :
    let h12 : Rat := (70 : Rat) / 100
    let h23 : Rat := (50 : Rat) / 100
    let h34 : Rat := (60 : Rat) / 100
    let h14Direct : Rat := (20 : Rat) / 100
    let h13Indirect : Rat := h12 * h23
    let h14Indirect : Rat := h12 * h23 * h34
    let h14Total : Rat := h14Direct + h14Indirect
    h13Indirect = (35 : Rat) / 100 ∧
    h14Indirect = (21 : Rat) / 100 ∧
    h14Total = (41 : Rat) / 100 ∧
    isLinkedHolding h12 = true ∧
    isLinkedHolding h13Indirect = true ∧
    isLinkedHolding h14Total = true := by
  decide +kernel

/-! ### Oracle #21 (Titlul IV pct. 46, Exemplul 2): Foreign Tax Credit on Maltese Interest (`Art. 131`, `Art. 97(2)`) -/

/-- Result of foreign tax credit computation for foreign-source interest under `Art. 131` and `Art. 97(2)`. -/
structure ForeignInterestCreditResult where
  foreignTaxEur : Rat
  grossIncomeExactBani : Rat
  grossIncomeRoundedBani : Bani
  roTaxExactBani : Rat
  roTaxRoundedBani : Bani
  foreignTaxExactBani : Rat
  foreignTaxRoundedBani : Bani
  creditAllowedBani : Bani
  roTaxPayableBani : Bani
deriving DecidableEq, Repr

/-- Evaluates foreign interest tax credit using exact `Rat` conversion at the BNR annual average rate
    (`Art. 131 alin. (6)`) and `Art. 66` whole-leu rounding. -/
def evalForeignInterestCredit
    (interestEur : Nat) (treatyRate roRate : Rate) (bnrAvg : BnrRate) : ForeignInterestCreditResult :=
  let fTaxEur : Rat := (interestEur : Rat) * treatyRate.toRat
  let ronPerEurExactBani : Rat := (bnrAvg.ron4 : Rat) / 100
  let grossExact : Rat := (interestEur : Rat) * ronPerEurExactBani
  let grossRounded : Bani := roundArt66HalfDownRat grossExact
  let roTaxExact : Rat := grossExact * roRate.toRat
  let roTaxRounded : Bani := roundArt66HalfDownRat roTaxExact
  let fTaxExact : Rat := fTaxEur * ronPerEurExactBani
  let fTaxRounded : Bani := roundArt66HalfDownRat fTaxExact
  let credit : Bani := minBani fTaxRounded roTaxRounded
  { foreignTaxEur := fTaxEur
    grossIncomeExactBani := grossExact
    grossIncomeRoundedBani := grossRounded
    roTaxExactBani := roTaxExact
    roTaxRoundedBani := roTaxRounded
    foreignTaxExactBani := fTaxExact
    foreignTaxRoundedBani := fTaxRounded
    creditAllowedBani := credit
    roTaxPayableBani := roTaxRounded - credit }

/-- HG #21 (`Titlul IV pct. 46`, Exemplul 2): 3,000 EUR interest from Malta at 5% DTT (150 EUR foreign tax),
    BNR rate 4.5682 -> income 13,704.60 -> 13,705 lei, RO tax 10% = 1,370.46 -> 1,370 lei
    (also matches `roundArt66HalfDownRat` on rounded 13,705 × 10% = 1,370.50 -> 1,370),
    foreign tax 685.23 -> 685 lei, credit 685 lei, difference payable in Romania 685 lei. -/
theorem hg_oracle_021_foreign_tax_credit_malta :
    let dtt5 : Rate := { num := 5, den := 100, den_pos := by omega }
    let ro10 : Rate := { num := 10, den := 100, den_pos := by omega }
    let bnr : BnrRate := { ron4 := 45682, pos := by omega }
    let r := evalForeignInterestCredit 3000 dtt5 ro10 bnr
    r.foreignTaxEur = (150 : Rat) ∧
    r.grossIncomeExactBani = (1370460 : Rat) ∧
    r.grossIncomeRoundedBani = 1370500 ∧
    r.roTaxExactBani = (137046 : Rat) ∧
    r.roTaxRoundedBani = 137000 ∧
    Verdict.collapse
      (.ask .roundingScopeArt66
        (.value (roundArt66HalfDownRat r.roTaxExactBani))
        (.value (roundHalfUpRat r.roTaxExactBani))) = .value 137000 ∧
    Verdict.collapse
      (.ask .roundingScopeArt66
        (.value (roundArt66HalfDownRat (ro10.exactBani r.grossIncomeRoundedBani)))
        (.value (roundHalfUpRat (ro10.exactBani r.grossIncomeRoundedBani)))) =
      .ask .roundingScopeArt66 (.value 137000) (.value 137100) ∧
    r.foreignTaxExactBani = (68523 : Rat) ∧
    r.foreignTaxRoundedBani = 68500 ∧
    r.creditAllowedBani = 68500 ∧
    r.roTaxPayableBani = 68500 := by
  decide +kernel

/-! ### Oracle #36 (Titlul VII pct. 7, Exemplu): Agricultural Produce Distributed to Associates (`Art. 270(5)`) -/

/-- VAT qualification of free distribution of produced goods to associates (`Art. 270 alin. (5)`). -/
inductive DistributionVatStatus where
  | assimilatedSupplyCollectVat
  | outsideVatScope
deriving DecidableEq, Repr

/-- `Art. 270 alin. (5)`: free distribution to associates is assimilated to a supply for consideration
    requiring output VAT collection if and only if input VAT on acquisitions was deducted. -/
def evalDistributionToAssociates (vatRegistered inputVatDeducted : Bool) : DistributionVatStatus :=
  if vatRegistered && inputVatDeducted then .assimilatedSupplyCollectVat else .outsideVatScope

/-- HG #36 (`Titlul VII pct. 7`): VAT-registered agricultural company that deducted input VAT on seeds,
    fertilizers, and field services must collect output VAT when distributing produce to associates. -/
theorem hg_oracle_036_agricultural_distribution_associates :
    evalDistributionToAssociates true true = .assimilatedSupplyCollectVat ∧
    evalDistributionToAssociates true false = .outsideVatScope := by
  decide +kernel

/-! ### Oracle #43 (Titlul VII pct. 13, Exemplu): Intra-EU Acquisition Safety-Net Place of Supply (`Art. 276(1)-(3)`) -/

/-- EU Member States occurring in HG nr. 1/2016 cross-border VAT examples. -/
inductive MemberCountry where
  | RO
  | FR
  | HU
deriving DecidableEq, Repr

/-- Place-of-acquisition and refund verdict under `Art. 276 alin. (1)-(3)`. -/
structure IcAcquisitionPlaceResult where
  primaryPlaceArt276_1 : MemberCountry
  safetyNetInRomaniaArt276_2 : Bool
  roRefundAvailableAfterArrivalTaxPaidArt276_3 : Bool
deriving DecidableEq, Repr

/-- `Art. 276 alin. (1)-(3)`: primary place is arrival state; quoting a Romanian VAT ID triggers
    safety-net taxation in Romania whenever arrival state != RO, refundable once arrival VAT is paid. -/
def evalIcAcquisitionPlace
    (arrivalState quotedVatIdState : MemberCountry) (taxPaidInArrivalState : Bool) :
    IcAcquisitionPlaceResult :=
  let safetyNetRo := (quotedVatIdState == .RO) && (arrivalState != .RO)
  { primaryPlaceArt276_1 := arrivalState
    safetyNetInRomaniaArt276_2 := safetyNetRo
    roRefundAvailableAfterArrivalTaxPaidArt276_3 := safetyNetRo && taxPaidInArrivalState }

/-- HG #43 (`Titlul VII pct. 13`): FR -> HU goods with quoted RO VAT ID trigger IC acquisition in HU
    (`Art. 276(1)`) and safety-net IC acquisition in RO (`Art. 276(2)`); RO tax is refundable after HU payment. -/
theorem hg_oracle_043_ic_acquisition_safety_net :
    let beforeHu := evalIcAcquisitionPlace .HU .RO false
    let afterHu := evalIcAcquisitionPlace .HU .RO true
    beforeHu.primaryPlaceArt276_1 = .HU ∧
    beforeHu.safetyNetInRomaniaArt276_2 = true ∧
    beforeHu.roRefundAvailableAfterArrivalTaxPaidArt276_3 = false ∧
    afterHu.primaryPlaceArt276_1 = .HU ∧
    afterHu.safetyNetInRomaniaArt276_2 = true ∧
    afterHu.roRefundAvailableAfterArrivalTaxPaidArt276_3 = true := by
  decide +kernel

/-! ### Oracles #47 & #48 (Titlul VII pct. 28, Exemplele 1-2): IC Supply/Acquisition Chargeability (`Art. 283(1)`, `Art. 284(2)`) -/

/-- 15th day of the month following `d` (statutory fallback chargeability date under `Art. 283(1)` / `Art. 284(2)`). -/
def fifteenthOfNextMonth (d : Core.Date) : Core.Date :=
  if d.month == 12 then { year := d.year + 1, month := 1, day := 15 }
  else { year := d.year, month := d.month + 1, day := 15 }

/-- `reportYear` and `reportMonth` identify when VAT becomes chargeable. An Art. 323 D300 period
    also depends on the taxpayer's filing frequency and any Art. 322(7) switch. -/
structure IcChargeabilityResult where
  taxableEventDay : Day
  chargeabilityDay : Day
  reportYear : Nat
  reportMonth : Nat
deriving DecidableEq, Repr

/-- `Art. 283 alin. (1)` & `Art. 284 alin. (2)`: taxable event is delivery date; chargeability arises on
    invoice date if issued on or before the 15th of the month following delivery, else on that 15th day.
    Delegates chargeability calculation to `Art280_291.icsChargeabilityArt283` and enforces the same
    `2025-01-01` coverage floor (`beforeCoverage`) as `Art280_291`. -/
def evalIcChargeability (delivery invoice : Core.Date) : Verdict IcChargeabilityResult :=
  let firstCoveredDay : Day := RoFiscal.Parameters.Vat.standardVatRate.earliest.first
  let deliveryDay := delivery.serial
  let invoiceDay := invoice.serial
  if deliveryDay < firstCoveredDay || invoiceDay < firstCoveredDay then
    .blocked (.beforeCoverage firstCoveredDay)
  else
    let (chDay, _) := RoFiscal.Articles.Art280_291.icsChargeabilityArt283 deliveryDay (some invoiceDay) none
    let (ry, rm, _) := Core.dayToYmd chDay
    .value { taxableEventDay := deliveryDay
             chargeabilityDay := chDay
             reportYear := ry.toNat
             reportMonth := rm }

/-- Art. 284(2) assumes no qualifying invoice or Art. 319(9) self-invoice was issued by the 15th
    of the month after delivery. The date passed below is the statutory cutoff, not evidence of issue.
    Art. 320(1) separately addresses a supplier invoice the buyer has not received. -/
def evalUninvoicedIcChargeability (delivery : Core.Date) : Verdict IcChargeabilityResult :=
  evalIcChargeability delivery (fifteenthOfNextMonth delivery)

theorem icChargeability_invoice_before_cutoff :
    evalUninvoicedIcChargeability ⟨2025, 11, 28⟩ =
      .value { taxableEventDay := ymd 2025 11 28
               chargeabilityDay := ymd 2025 12 15
               reportYear := 2025
               reportMonth := 12 } ∧
    evalIcChargeability ⟨2025, 11, 28⟩ ⟨2025, 11, 30⟩ =
      .value { taxableEventDay := ymd 2025 11 28
               chargeabilityDay := ymd 2025 11 30
               reportYear := 2025
               reportMonth := 11 } ∧
    evalIcChargeability ⟨2025, 11, 28⟩ ⟨2025, 12, 16⟩ =
      evalUninvoicedIcChargeability ⟨2025, 11, 28⟩ := by
  decide +kernel

theorem uninvoicedIcChargeability_december :
    evalUninvoicedIcChargeability ⟨2025, 12, 12⟩ =
      .value { taxableEventDay := ymd 2025 12 12
               chargeabilityDay := ymd 2026 1 15
               reportYear := 2026
               reportMonth := 1 } ∧
    evalUninvoicedIcChargeability ⟨2024, 12, 12⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- HG #47 (`Titlul VII pct. 28`, Exemplul nr. 1): pre-2025 dates block with `beforeCoverage`, while covered
    dates (delivery 25.01.2026, invoice 12.02.2026, before 15.02.2026) report in February 2026 on both sides. -/
theorem hg_oracle_047_ic_chargeability_next_month :
    evalIcChargeability { year := 2016, month := 1, day := 25 }
                        { year := 2016, month := 2, day := 12 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalIcChargeability { year := 2024, month := 11, day := 30 }
                        { year := 2024, month := 12, day := 10 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalIcChargeability { year := 2026, month := 1, day := 25 }
                        { year := 2026, month := 2, day := 12 } =
      .value { taxableEventDay := ymd 2026 1 25
               chargeabilityDay := ymd 2026 2 12
               reportYear := 2026
               reportMonth := 2 } := by
  decide +kernel

/-- HG #48 (`Titlul VII pct. 28`, Exemplul nr. 2): pre-2025 dates block with `beforeCoverage`, while covered
    dates (delivery 25.01.2026, invoice 29.01.2026, same month) report in January 2026 on both sides. -/
theorem hg_oracle_048_ic_chargeability_same_month :
    evalIcChargeability { year := 2016, month := 1, day := 25 }
                        { year := 2016, month := 1, day := 29 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalIcChargeability { year := 2026, month := 1, day := 25 }
                        { year := 2026, month := 1, day := 29 } =
      .value { taxableEventDay := ymd 2026 1 25
               chargeabilityDay := ymd 2026 1 29
               reportYear := 2026
               reportMonth := 1 } := by
  decide +kernel

/-! ### Oracle #54 (Titlul VII pct. 31, Exemplul nr. 1): Commissionaire Freight Re-Invoicing (`Art. 271(2)`, `Art. 278(2)`) -/

/-- Intermediary role under HG pct. 31 commissionaire cost-recovery rules. -/
inductive CommissionaireRole where
  | costReinvoicer
  | buyerReseller
deriving DecidableEq, Repr

/-- Two-leg B2B freight commissionaire VAT verdict (`Art. 271(2)`, `Art. 278(2)`). -/
structure FreightCommissionaireResult where
  leg1Place : MemberCountry
  leg1TaxableInRo : Bool
  leg2Place : MemberCountry
  leg2TaxableInRo : Bool
  intermediaryRole : CommissionaireRole
deriving DecidableEq, Repr

/-- Under `Art. 278 alin. (2)`, B2B freight place of supply is the beneficiary's Member State;
    re-invoicing at exact cost (`reinvoiceBani == carrierCostBani`) classifies A as `.costReinvoicer`. -/
def evalFreightCommissionaire
    (intermediaryState finalBuyerState : MemberCountry)
    (carrierCostBani reinvoiceBani : Bani) : FreightCommissionaireResult :=
  { leg1Place := intermediaryState
    leg1TaxableInRo := intermediaryState == .RO
    leg2Place := finalBuyerState
    leg2TaxableInRo := finalBuyerState == .RO
    intermediaryRole := if reinvoiceBani == carrierCostBani then .costReinvoicer else .buyerReseller }

/-- HG #54 (`Titlul VII pct. 31`, Exemplul nr. 1): carrier C invoices A (RO) with RO VAT (place RO);
    A re-invoices exact freight cost to B (HU) without RO VAT (place HU) as a `.costReinvoicer`. -/
theorem hg_oracle_054_commissionaire_freight :
    let r := evalFreightCommissionaire .RO .HU 100000 100000
    r.leg1Place = .RO ∧
    r.leg1TaxableInRo = true ∧
    r.leg2Place = .HU ∧
    r.leg2TaxableInRo = false ∧
    r.intermediaryRole = .costReinvoicer := by
  decide +kernel

/-! ### Oracles #64, #65, #66, #68, #69 (Titlul VII pct. 37): Live 2026 VAT Rates (11% Reduced / 21% Standard) -/

/-- Goods/services categories for live 2026 VAT rate classification (`Art. 291(1), (2), (7)`). -/
inductive VatSupplyCategory where
  | apricotsCn08091000
  | naturalHoneyCn04090000
  | soybeanOilCn1507Import
  | cookerWithFreeSpaghettiPromo
  | sportEventPackageWithCatering
deriving DecidableEq, Repr

/-- Live 2026 statutory VAT rate in percentage points for each HG pct. 37 supply category,
    independent of downstream use for NC-listed food goods (`Art. 291(2)(b)`, `Art. 291(7)`)
    and governed by the principal supply for complex packages (`HG pct. 37 alin. (21)`). -/
def liveVatRatePct : VatSupplyCategory → Nat
  | .apricotsCn08091000 => vatReducedRateCurrent.num
  | .naturalHoneyCn04090000 => vatReducedRateCurrent.num
  | .soybeanOilCn1507Import => vatReducedRateCurrent.num
  | .cookerWithFreeSpaghettiPromo => vatStandardRateCurrent.num
  | .sportEventPackageWithCatering => vatStandardRateCurrent.num

/-- HG #64 (`Titlul VII pct. 37`, Exemplul nr. 1): apricots NC 0809 10 00 take 11% at every stage
    (producer -> trader -> downstream food/jam/compote/alcohol use). -/
theorem hg_oracle_064_apricots_reduced_11pct :
    liveVatRatePct .apricotsCn08091000 = 11 ∧
    vatReducedRateCurrent.toRat = (11 : Rat) / 100 := by
  decide +kernel

/-- HG #65 (`Titlul VII pct. 37`, Exemplul nr. 2): natural honey NC 0409 00 00 takes 11% regardless
    of customer (retail, cosmetics factory, or mead producer; no added sugar). -/
theorem hg_oracle_065_honey_reduced_11pct :
    liveVatRatePct .naturalHoneyCn04090000 = 11 := by
  decide +kernel

/-- HG #66 (`Titlul VII pct. 37`, Exemplul nr. 3): import of soybean oil NC 1507 for biodiesel
    takes the domestic 11% reduced food rate under `Art. 291(2)(b)` and `Art. 291(7)`. -/
theorem hg_oracle_066_soybean_oil_import_11pct :
    liveVatRatePct .soybeanOilCn1507Import = 11 := by
  decide +kernel

/-- HG #68 (`Titlul VII pct. 37`, Exemplul 2): cooker sold with free promotional spaghetti takes 21%
    standard VAT under `Art. 291(1)` and `HG pct. 7 alin. (10) lit. a)`. -/
theorem hg_oracle_068_cooker_promo_21pct :
    liveVatRatePct .cookerWithFreeSpaghettiPromo = 21 ∧
    vatStandardRateCurrent.toRat = (21 : Rat) / 100 := by
  decide +kernel

/-- HG #69 (`Titlul VII pct. 37`, Exemplu): single complex sport-event package with catering/food/parking
    takes 21% standard VAT of the principal supply (`Art. 291(1)`, `HG pct. 37 alin. (21)`). -/
theorem hg_oracle_069_sport_event_package_21pct :
    liveVatRatePct .sportEventPackageWithCatering = 21 := by
  decide +kernel

/-! ### Oracles #82 & #85 (Titlul VII pct. 79): Capital-Goods VAT Adjustments (`Art. 305`) -/

/-- One-off capital-goods negative VAT adjustment on exempt supply (`Art. 305 alin. (5) lit. a)`):
    remaining years include the event year (`startYear + periodYears - eventYear`). -/
structure OneOffCapGoodAdjResult where
  remainingYears : Nat
  negativeAdjustmentExactBani : Rat
deriving DecidableEq, Repr

def evalCapGoodExemptSupplyAdj
    (deductedVatBani : Bani) (startYear periodYears eventYear : Nat) : OneOffCapGoodAdjResult :=
  let rem := (startYear + periodYears) - eventYear
  let adj : Rat := (deductedVatBani : Rat) * (rem : Rat) / (periodYears : Rat)
  { remainingYears := rem, negativeAdjustmentExactBani := adj }

/-- HG #82 (`Titlul VII pct. 79`, Exemplul nr. 1): building bought 2010 (5,000,000 lei VAT deducted,
    20-year period 2010..2029), supplied exempt in May 2016 -> 14 remaining years,
    one-off negative adjustment = 5,000,000 × 14 / 20 = 3,500,000 lei exact. -/
theorem hg_oracle_082_capgood_exempt_supply_14_20 :
    let r := evalCapGoodExemptSupplyAdj 500000000 2010 20 2016
    r.remainingYears = 14 ∧
    r.negativeAdjustmentExactBani = (350000000 : Rat) := by
  decide +kernel

/-- Yearly 1/20 capital-goods negative VAT adjustment for split exempt rental (`Art. 305(4)(a),(5)(a)`). -/
structure YearlyCapGoodAdjResult where
  remainingYears : Nat
  vatSubjectToAdjExactBani : Rat
  yearlyNegativeAdjExactBani : Rat
  totalRemainingAdjIfUnchangedExactBani : Rat
deriving DecidableEq, Repr

def evalCapGoodYearlyExemptRentalAdj
    (deductedVatBani : Bani) (exemptShare : Rate) (startYear periodYears eventYear : Nat) :
    YearlyCapGoodAdjResult :=
  let rem := (startYear + periodYears) - eventYear
  let vatSubject : Rat := exemptShare.exactBani deductedVatBani
  let yearly : Rat := vatSubject / (periodYears : Rat)
  { remainingYears := rem
    vatSubjectToAdjExactBani := vatSubject
    yearlyNegativeAdjExactBani := yearly
    totalRemainingAdjIfUnchangedExactBani := yearly * (rem : Rat) }

/-- HG #85 (`Titlul VII pct. 79`, Exemplul nr. 4): building built 2009 (6,000,000 lei VAT deducted,
    20-year period 2009..2028), 40% (incl. garages/parking) let exempt from Apr 2017 ->
    12 remaining years, 2,400,000 lei VAT subject to adjustment, yearly negative adjustment 120,000 lei exact. -/
theorem hg_oracle_085_capgood_yearly_exempt_rental :
    let share40 : Rate := { num := 40, den := 100, den_pos := by omega }
    let r := evalCapGoodYearlyExemptRentalAdj 600000000 share40 2009 20 2017
    r.remainingYears = 12 ∧
    r.vatSubjectToAdjExactBani = (240000000 : Rat) ∧
    r.yearlyNegativeAdjExactBani = (12000000 : Rat) ∧
    r.totalRemainingAdjIfUnchangedExactBani = (144000000 : Rat) := by
  decide +kernel

/-! ### Oracles #97 & #103 (Titlul VII pct. 109): Electronics Reverse Charge (`Art. 331(2)(i)-(k),(6),(7)`) -/

/-- Statutory per-invoice threshold for `Art. 331 alin. (2) lit. i)-k)`: 22,500 lei (`2,250,000 bani`). -/
def reverseChargeThresholdBani : Bani := 2250000

/-- Item classification for `Art. 331 alin. (2) lit. i)-k)` reverse charge. -/
inductive ElectronicsItemKind where
  | mobilePhoneLitI
  | unincorporatedIcLitJ
  | gameConsoleLitK
  | laptopLitK
  | tabletLitK
  | otherNormal
  | desktopComputerNormal
  | printerNormal
  | videoCameraNormal
deriving DecidableEq, Repr

/-- Whether an item falls within `Art. 331 alin. (2) lit. i)-k)`. -/
def ElectronicsItemKind.isQualifying331ijk : ElectronicsItemKind → Bool
  | .mobilePhoneLitI => true
  | .unincorporatedIcLitJ => true
  | .gameConsoleLitK | .laptopLitK | .tabletLitK => true
  | .otherNormal => false
  | .desktopComputerNormal => false
  | .printerNormal => false
  | .videoCameraNormal => false

/-- Invoice line item for electronics reverse-charge evaluation. -/
structure InvoiceLine where
  kind : ElectronicsItemKind
  netBani : Bani
deriving DecidableEq, Repr

/-- Invoice-level reverse-charge summary under `Art. 331(1),(2)(i)-(k),(6),(7)`. -/
structure ReverseChargeInvoiceResult where
  qualifyingSubtotalBani : Bani
  normalSubtotalBani : Bani
  reverseChargeTriggered : Bool
  reverseChargeBaseBani : Bani
  normalTaxBaseBani : Bani
deriving DecidableEq, Repr

/-- Evaluates an invoice between two Art. 316 VAT-registered parties on `invoiceDay` against
    `Art. 331(6)` (sunset 2030-12-31 inclusive) and `Art. 331(7)` (combined >= 22,500 lei threshold). -/
def evalReverseChargeInvoice
    (bothVatRegistered : Bool) (invoiceDay : Day) (lines : List InvoiceLine) :
    ReverseChargeInvoiceResult :=
  let qual := (lines.filter (fun l => l.kind.isQualifying331ijk)).foldl (fun acc l => acc + l.netBani) 0
  let norm := (lines.filter (fun l => !l.kind.isQualifying331ijk)).foldl (fun acc l => acc + l.netBani) 0
  let inWindow := electronicsReverseChargeWindow.contains invoiceDay
  let triggered := bothVatRegistered && inWindow && decide (reverseChargeThresholdBani ≤ qual)
  { qualifyingSubtotalBani := qual
    normalSubtotalBani := norm
    reverseChargeTriggered := triggered
    reverseChargeBaseBani := if triggered then qual else 0
    normalTaxBaseBani := if triggered then norm else qual + norm }

/-- HG #97 (`Titlul VII pct. 109`, Exemplu): A->B unincorporated microprocessors (55,000 lei) and
    B->C unincorporated microprocessors (35,000 lei) are reverse charged regardless of downstream use;
    B->D desktop computers with incorporated chips (48,000 lei) are normally taxed; regime sunsets 2031-01-01. -/
theorem hg_oracle_097_microprocessors_reverse_charge :
    let d2026 := ymd 2026 6 1
    let d2031 := ymd 2031 1 1
    let ab := evalReverseChargeInvoice true d2026 [{ kind := .unincorporatedIcLitJ, netBani := 5500000 }]
    let bc := evalReverseChargeInvoice true d2026 [{ kind := .unincorporatedIcLitJ, netBani := 3500000 }]
    let bd := evalReverseChargeInvoice true d2026 [{ kind := .desktopComputerNormal, netBani := 4800000 }]
    let abAfterSunset := evalReverseChargeInvoice true d2031 [{ kind := .unincorporatedIcLitJ, netBani := 5500000 }]
    ab.reverseChargeTriggered = true ∧ ab.reverseChargeBaseBani = 5500000 ∧
    bc.reverseChargeTriggered = true ∧ bc.reverseChargeBaseBani = 3500000 ∧
    bd.reverseChargeTriggered = false ∧ bd.normalTaxBaseBani = 4800000 ∧
    abAfterSunset.reverseChargeTriggered = false := by
  decide +kernel

/-- HG #103 (`Titlul VII pct. 109`, Exemplu): summary invoice combining phones (7,900) + consoles (9,000) +
    IC devices (5,800) = 22,700 lei >= 22,500 -> reverse charge on 22,700 lei;
    printers (5,000) + video cameras (8,200) = 13,200 lei stay under normal taxation. -/
theorem hg_oracle_103_summary_invoice_reverse_charge :
    let lines : List InvoiceLine := [
      { kind := .mobilePhoneLitI, netBani := 790000 },
      { kind := .gameConsoleLitK, netBani := 900000 },
      { kind := .unincorporatedIcLitJ, netBani := 580000 },
      { kind := .printerNormal, netBani := 500000 },
      { kind := .videoCameraNormal, netBani := 820000 }
    ]
    let r2016 := evalReverseChargeInvoice true (ymd 2016 2 29) lines
    let r2026 := evalReverseChargeInvoice true (ymd 2026 12 31) lines
    let r2027 := evalReverseChargeInvoice true (ymd 2027 1 1) lines
    let r2030 := evalReverseChargeInvoice true (ymd 2030 12 31) lines
    let r2031 := evalReverseChargeInvoice true (ymd 2031 1 1) lines
    r2016.reverseChargeTriggered = true ∧
    r2016.reverseChargeBaseBani = 2270000 ∧
    r2016.normalTaxBaseBani = 1320000 ∧
    r2026.qualifyingSubtotalBani = 2270000 ∧
    r2026.normalSubtotalBani = 1320000 ∧
    r2026.reverseChargeTriggered = true ∧
    r2026.reverseChargeBaseBani = 2270000 ∧
    r2026.normalTaxBaseBani = 1320000 ∧
    r2027.reverseChargeTriggered = true ∧
    r2030.reverseChargeTriggered = true ∧
    r2031.reverseChargeTriggered = false := by
  decide +kernel

theorem laptop_tablet_invoice_threshold :
    let lines : List InvoiceLine := [
      ⟨.laptopLitK, 2000000⟩, ⟨.tabletLitK, 250000⟩, ⟨.otherNormal, 15000⟩]
    let last := evalReverseChargeInvoice true (ymd 2030 12 31) lines
    let later := evalReverseChargeInvoice true (ymd 2031 1 1) lines
    last.reverseChargeBaseBani = 2250000 ∧ last.normalTaxBaseBani = 15000 ∧
    later.reverseChargeBaseBani = 0 ∧ later.normalTaxBaseBani = 2265000 := by
  decide +kernel

/-! ### Oracle #109 (Titlul VIII Anexa 14, Exemplu): Weighted-Average Degrees Plato of Beer (`Art. 336 pct. 11`, `Art. 349(1)`) -/

/-- One beer release batch with volume in hectolitres and strength in whole degrees Plato. -/
structure BeerBatch where
  hectolitres : Nat
  degreesPlato : Nat
deriving DecidableEq, Repr

/-- Exact weighted-average degrees Plato (`Rat`) across beer batches. -/
def weightedAvgPlatoExact (batches : List BeerBatch) : Rat :=
  let num : Nat := batches.foldl (fun acc b => acc + b.hectolitres * b.degreesPlato) 0
  let den : Nat := batches.foldl (fun acc b => acc + b.hectolitres) 0
  (num : Rat) / (den : Rat)

/-- Volumes and strengths in hundredths. The common volume scale cancels in the ratio. -/
structure MeasuredBeerBatch where
  hundredthsHl : Nat
  hundredthsPlato : Nat
deriving DecidableEq, Repr

def evalWeightedPlatoForReleases (batches : List MeasuredBeerBatch) : Rat :=
  weightedAvgPlatoExact (batches.map (fun b => ⟨b.hundredthsHl, b.hundredthsPlato⟩)) / 100

theorem weightedPlato_decimal_batches :
    evalWeightedPlatoForReleases [⟨125, 1125⟩, ⟨375, 1225⟩] = 12 := by
  decide +kernel

/-- Weighted-average degrees Plato rounded half-up to 2 decimal places (returned in hundredths of °P). -/
def weightedAvgPlatoHundredths (batches : List BeerBatch) : Nat :=
  let num : Nat := batches.foldl (fun acc b => acc + b.hectolitres * b.degreesPlato) 0
  let den : Nat := batches.foldl (fun acc b => acc + b.hectolitres) 0
  if den == 0 then 0 else (num * 100 + den / 2) / den

/-- HG #109 (`Titlul VIII Anexa 14`): 1,000 hl @ 12 °P + 2,000 hl @ 13 °P + 3,000 hl @ 14 °P
    -> exact weighted mean 80,000 / 6,000 = 40/3 °P -> 13.33 °P (1,333 hundredths). -/
theorem hg_oracle_109_beer_weighted_plato :
    let batches : List BeerBatch := [
      { hectolitres := 1000, degreesPlato := 12 },
      { hectolitres := 2000, degreesPlato := 13 },
      { hectolitres := 3000, degreesPlato := 14 }
    ]
    weightedAvgPlatoExact batches = (40 : Rat) / 3 ∧
    weightedAvgPlatoHundredths batches = 1333 := by
  decide +kernel

/-! ### Oracle #110 (Titlul IX pct. 11, Exemplu): Local Building Tax Rounding, Instalments & Capped Bonus (`Art. 489`, `Art. 462`) -/

/-- Local building tax schedule under `Art. 489(1)-(2)`, `Art. 462(1)-(3)`, and `HG pct. 11 lit. n)`. -/
structure LocalTaxRoundingResult where
  increasedExactBani : Rat
  increasedTwoDecBani : Bani
  roundedTaxBani : Bani
  twoInstalmentsAllowed : Bool
  instalment1Bani : Bani
  instalment2Bani : Bani
  bonusExactBani : Rat
  bonusFlooredBani : Bani
  finalPayableWithBonusBani : Bani
  accessoriesRoundedBani : Bani
deriving DecidableEq, Repr

/-- Standard half-up rounding of a `Rat` bani amount to the nearest single ban (2 decimals of leu). -/
def roundHalfUpToBan (q : Rat) : Bani :=
  Core.roundHalfUpBan q

/-- Floor of a non-negative `Rat` bani amount down to a whole leu (multiple of 100 bani),
    enforcing the `Art. 462(2)` rule that the early-payment bonus cannot exceed the statutory cap. -/
def floorWholeLeuBani (q : Rat) : Bani :=
  let scale : Int := 100 * (q.den : Int)
  (q.num / scale) * 100

/-- Evaluates local building tax increase, whole-leu rounding, instalment split (`> 50 lei` -> 2 terms),
    downward-rounded early-payment bonus, and whole-leu late-payment accessories. -/
def evalLocalBuildingTaxRounding
    (baseTaxBani : Bani) (councilIncreasePct bonusPct : Nat) (accessoriesBani : Bani) :
    LocalTaxRoundingResult :=
  let incExact : Rat := (baseTaxBani : Rat) * ((100 + councilIncreasePct : Nat) : Rat) / 100
  let incTwoDec : Bani := roundHalfUpToBan incExact
  let roundedTax : Bani := roundHalfUpRat incExact
  let twoInst := decide (5000 < roundedTax)
  let totalLei : Int := roundedTax / 100
  let inst2Lei : Int := totalLei / 2
  let inst1Lei : Int := totalLei - inst2Lei
  let bonusExact : Rat := (roundedTax : Rat) * (bonusPct : Rat) / 100
  let bonusFloored : Bani := floorWholeLeuBani bonusExact
  let accRounded : Bani := roundHalfUpRat (accessoriesBani : Rat)
  { increasedExactBani := incExact
    increasedTwoDecBani := incTwoDec
    roundedTaxBani := roundedTax
    twoInstalmentsAllowed := twoInst
    instalment1Bani := if twoInst then inst1Lei * 100 else roundedTax
    instalment2Bani := if twoInst then inst2Lei * 100 else 0
    bonusExactBani := bonusExact
    bonusFlooredBani := bonusFloored
    finalPayableWithBonusBani := roundedTax - bonusFloored
    accessoriesRoundedBani := accRounded }

/-- HG #110 (`Titlul IX pct. 11`): 55.14 lei + 21% = 66.7194 -> 66.72 -> 67 lei;
    instalments 34 + 33 lei; 10% bonus = 6.70 -> floored to 6 lei (since 7/67 > 10%);
    final payment 61 lei; accessories 3.23 -> 3 lei. -/
theorem hg_oracle_110_local_tax_rounding :
    let r := evalLocalBuildingTaxRounding 5514 21 10 323
    r.increasedExactBani = (667194 : Rat) / 100 ∧
    r.increasedTwoDecBani = 6672 ∧
    r.roundedTaxBani = 6700 ∧
    r.twoInstalmentsAllowed = true ∧
    r.instalment1Bani = 3400 ∧
    r.instalment2Bani = 3300 ∧
    r.instalment1Bani + r.instalment2Bani = r.roundedTaxBani ∧
    r.bonusExactBani = (670 : Rat) ∧
    r.bonusFlooredBani = 600 ∧
    (6 : Rat) / 67 ≤ (10 : Rat) / 100 ∧
    (10 : Rat) / 100 < (7 : Rat) / 67 ∧
    r.finalPayableWithBonusBani = 6100 ∧
    r.accessoriesRoundedBani = 300 := by
  decide +kernel

/-! ### Oracle #111 (Titlul IX pct. 22, Exemplu): ANL State/UAT Dwelling Exemption (`Art. 456(1) lit. a)`) -/

/-- Exemption verdict for state/UAT domain buildings under `Art. 456 alin. (1) lit. a)`. -/
structure StateBuildingTaxResult where
  buildingTaxDue : Bool
  buildingFeeDue : Bool
deriving DecidableEq, Repr

/-- `Art. 456 alin. (1) lit. a)`: state/UAT public or private domain buildings are exempt from both
    building tax and building fee, except spaces used for economic or leisure activities other than
    in relation with public-law legal persons. -/
def evalStateDomainBuildingTax
    (inStateOrUatDomain usedForEconomicOrLeisure withPublicLawEntity : Bool) :
    StateBuildingTaxResult :=
  -- For a qualifying grant of use to a private entity, the fee replaces the tax (Art. 455(2),(5)).
  let fee := inStateOrUatDomain && usedForEconomicOrLeisure && !withPublicLawEntity
  { buildingTaxDue := !inStateOrUatDomain, buildingFeeDue := fee }

/-- HG #111 (`Titlul IX pct. 22`): ANL apartment in state/UAT domain used for residential dwelling
    owes neither building tax nor building fee; private commercial use under a grant owes only the fee. -/
theorem hg_oracle_111_anl_dwelling_exempt :
    let residential := evalStateDomainBuildingTax true false false
    let commercialPrivate := evalStateDomainBuildingTax true true false
    residential.buildingTaxDue = false ∧
    residential.buildingFeeDue = false ∧
    commercialPrivate.buildingTaxDue = false ∧
    commercialPrivate.buildingFeeDue = true := by
  decide +kernel

/-!
## 3. Kernel-Proved Official Government Own-Law Defects (5 Substantive Defects)

Every defect below is an internal contradiction under the example's **own historical law** in force
at the time written into HG nr. 1/2016 (identified in the Opus 5.5 audit of all 111 examples).
-/

/-- Official Government Defect #1 (`HG #100`, `Titlul VII pct. 109`, Exemplul nr. 3):
    On 8,000,000 lei of 2015 construction instalments regularized at the March 2016 chargeable event
    (20% VAT rate), exact recalculated VAT is `8,000,000 × 20% = 1,600,000 lei`, whereas the official
    HG text states `+1,620,000 lei` — overstated by `20,000 lei` (an implied rate of `20.25% ≠ 20%`). -/
theorem hg_official_defect_100_vat_recalc_overstated :
    let instalments2015Bani : Bani := 800000000
    let rate2015 : Rate := { num := 24, den := 100, den_pos := by omega }
    let rate2016 : Rate := { num := 20, den := 100, den_pos := by omega }
    let stornoVatExact : Rat := rate2015.exactBani instalments2015Bani
    let recalcVatExact : Rat := rate2016.exactBani instalments2015Bani
    let statedRecalcVat : Rat := (162000000 : Rat)
    stornoVatExact = (192000000 : Rat) ∧
    recalcVatExact = (160000000 : Rat) ∧
    statedRecalcVat ≠ recalcVatExact ∧
    statedRecalcVat - recalcVatExact = (2000000 : Rat) ∧
    statedRecalcVat / (instalments2015Bani : Rat) = (81 : Rat) / 400 ∧
    (81 : Rat) / 400 ≠ rate2016.toRat := by
  decide +kernel

/-- Official Government Defect #2 (`HG #89`, `Titlul VII pct. 79`, Exemplu):
    For the January 2017 machine instalment, the official HG text writes `"62.000 lei (din care TVA 12.000 lei)"`.
    At the 20% VAT rate, 12,000 lei VAT implies a 60,000 lei net base and a **72,000 lei** gross instalment
    (matching the contract total `144,000 + 72,000 + 72,000 = 288,000 lei`), whereas `62,000 lei` is
    understated by `10,000 lei` and yields only `10,333.33... lei` VAT (leaving the contract `10,000 lei` short). -/
theorem hg_official_defect_89_instalment_sum_mismatch :
    let vatInstalmentBani : Bani := 1200000
    let netFromVatBani : Bani := 6000000
    let correctGrossBani : Bani := netFromVatBani + vatInstalmentBani
    let statedGrossBani : Bani := 6200000
    let vatInStatedGross : Rat := (statedGrossBani : Rat) * (20 : Rat) / 120
    let firstPaymentBani : Bani := 14400000
    let thirdPaymentBani : Bani := 7200000
    let contractGrossBani : Bani := 28800000
    correctGrossBani = 7200000 ∧
    statedGrossBani ≠ correctGrossBani ∧
    correctGrossBani - statedGrossBani = 1000000 ∧
    vatInStatedGross ≠ (vatInstalmentBani : Rat) ∧
    firstPaymentBani + correctGrossBani + thirdPaymentBani = contractGrossBani ∧
    firstPaymentBani + statedGrossBani + thirdPaymentBani ≠ contractGrossBani := by
  decide +kernel

/-- Official Government Defect #3 (`HG #25`, `Titlul V pct. 8`, Exemplul 4):
    Only Tranche 1 (`25,000 lei` gross) was paid before early termination on 31 Aug 2018 (Tranche 2 of
    `50,000 lei` was due 15 Jan 2019). With 40% IP forfait expense (60% net), actual 2018 realised net
    income is `25,000 × 60% = 15,000 lei`, strictly below the 8-month pro-rated 2018 CAS threshold
    `22,800 × 8 / 12 = 15,200 lei`, so **no CAS was due**. The official text erroneously copies
    `28,800 lei` (`6,000 × 8 × 60%`) from Example 3 (`#24`), flipping the threshold test and fabricating
    a `5,700 - 1,900 = 3,800 lei` balance. -/
theorem hg_official_defect_25_copied_net_income :
    let netFactor60 : Rate := { num := 60, den := 100, den_pos := by omega }
    let tranche1GrossBani : Bani := 2500000
    let actualRealisedNet : Rat := netFactor60.exactBani tranche1GrossBani
    let ex3MonthlyGrossBani : Bani := 600000
    let copiedEx3Net : Rat := netFactor60.exactBani (ex3MonthlyGrossBani * 8)
    let proratedThreshold8m : Rat := (2280000 : Rat) * 8 / 12
    let statedCasTotalBani : Bani := 570000
    let withheldTranche1Bani : Bani := 190000
    actualRealisedNet = (1500000 : Rat) ∧
    copiedEx3Net = (2880000 : Rat) ∧
    proratedThreshold8m = (1520000 : Rat) ∧
    actualRealisedNet < proratedThreshold8m ∧
    proratedThreshold8m < copiedEx3Net ∧
    copiedEx3Net ≠ actualRealisedNet ∧
    copiedEx3Net - actualRealisedNet = (1380000 : Rat) ∧
    statedCasTotalBani - withheldTranche1Bani = 380000 := by
  decide +kernel

/-- Official Government Defect #4 (`HG #26`, `Titlul V pct. 8`, Exemplul 5):
    Inherits HG #25's unsupported `5,700 lei` CAS / `3,800 lei` remaining balance (derived from #25's
    copied `28,800 lei` realised net). On #25's actual pre-cession facts (`15,000 < 15,200`), pre-cession
    CAS balance is `0 ≠ 3,800 lei`; and adding the subsequent `50,000 lei` IP cession (`30,000 lei` net)
    gives cumulative realised net `45,000 lei`, not `58,800 lei` (`28,800 + 30,000`). -/
theorem hg_official_defect_26_inherited_cas_balance :
    let netFactor60 : Rate := { num := 60, den := 100, den_pos := by omega }
    let ex25ActualNet : Rat := netFactor60.exactBani 2500000
    let ex25CopiedNet : Rat := (2880000 : Rat)
    let ex25Threshold : Rat := (2280000 : Rat) * 8 / 12
    let preCessionBalanceActualBani : Bani :=
      if ex25ActualNet < ex25Threshold then 0 else 570000 - 190000
    let inheritedStatedBalanceBani : Bani := 380000
    let cessionNet : Rat := netFactor60.exactBani 5000000
    preCessionBalanceActualBani = 0 ∧
    inheritedStatedBalanceBani ≠ preCessionBalanceActualBani ∧
    ex25ActualNet + cessionNet = (4500000 : Rat) ∧
    ex25CopiedNet + cessionNet = (5880000 : Rat) ∧
    ex25ActualNet + cessionNet ≠ ex25CopiedNet + cessionNet := by
  decide +kernel

/-- Official Government Defect #5 (`HG #60`, `Titlul VII pct. 32`, Exemplu):
    For an invoice dated 10 Jan 2016 and a 10% price reduction granted on 25 Apr 2016 under Legea 227/2015
    (enacted 8 Sep 2015, effective 1 Jan 2016), the official HG text instructs Supplier A to reduce
    non-chargeable VAT `"în luna noiembrie 2014"` — a date strictly predating the 2015 Fiscal Code
    enactment, its 2016 effective date, the invoice, and the price reduction by 512 days. -/
theorem hg_official_defect_60_predates_fiscal_code :
    let statedNov2014End : Day := ymd 2014 11 30
    let fcEnactedDay : Day := ymd 2015 9 8
    let fcEffectiveDay : Day := ymd 2016 1 1
    let invoiceDay : Day := ymd 2016 1 10
    let reductionDay : Day := ymd 2016 4 25
    statedNov2014End < fcEnactedDay ∧
    statedNov2014End < fcEffectiveDay ∧
    statedNov2014End < invoiceDay ∧
    statedNov2014End < reductionDay ∧
    reductionDay - statedNov2014End = 512 ∧
    ((2014 : Nat), (11 : Nat)) ≠ ((2016 : Nat), (4 : Nat)) := by
  decide +kernel

end RoFiscal.Examples.Hg111Examples
