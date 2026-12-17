-- ABOUTME: Blind Formalizer SpecA for Lane I: Title IX complete exemptions, reductions, sanctions, surcharges, budget rules, and transitional rules.
-- ABOUTME: Formalizes Arts. 456, 464, 469, 476, 485, 489, 489^1, 493-495^2, OUG 9/2026, OUG 26/2026, ICCJ HP 67/2026 & HP 94/2026 in Lean 4 core.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T10
import RoFiscal.BatchC.Provenance
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.TitleIX_Exemptions_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests pinned against `T10.tree` & `BatchC.Provenance`)

Every active Title IX statutory node formalized in Lane I (`Arts. 456, 464, 469, 476, 485, 493, 494, 495`)
plus directly supporting Title IX nodes (`Arts. 457(6^1)–(6^2)`, `463(1),(3)`, `466(1)–(3),(6)–(9),(11)–(12)`,
`489(1)–(8)`, `489^1(1)–(4)`, `495^1(1)–(2)`, `495^2`) is pinned below and kernel-verified fresh against
`RoFiscal.Generated.CF.T10.tree` (2026-12-10 consolidated Fiscal Code) and `RoFiscal.BatchC.Provenance`.
-/

/-- All 79 active Title IX statutory citations pinned fresh against `T10.tree`. -/
def titleIX_exemptions_cites : List Cite := [
  -- Art. 456: Building tax exemptions & reductions (10 active paragraphs)
  { art := 45600, para :=  100, textSha := 0x2b5201a3ae53bec00feda680293540e226a27a6036ba11f2bd30a0b8be861a45 }, -- Art. 456(1)
  { art := 45600, para :=  200, textSha := 0x712478191f7a0c4286afe23c1ac965b461814f731874853e278bdafd88bec4a3 }, -- Art. 456(2)
  { art := 45600, para :=  204, textSha := 0x0f4074e2f32c2a886ef66d0bfde53220ba6daa52ea550972592d2d61e7521a96 }, -- Art. 456(2^4)
  { art := 45600, para :=  205, textSha := 0x50dafbfd04601823c68798bd5be225fef4994dcf93f902259d8d7d250a0a09e0 }, -- Art. 456(2^5)
  { art := 45600, para :=  206, textSha := 0x2872669d8b09a096a4edf165e833250ec3872daf418369606c4acfe18d651d49 }, -- Art. 456(2^6)
  { art := 45600, para :=  207, textSha := 0x78b906da1865acf577810f3e7f147ac096a14b1ba787c64ae1e03213e861233b }, -- Art. 456(2^7)
  { art := 45600, para :=  208, textSha := 0xe232915b3b3a7bc202397388d1ad4ca6e5ec6a0502511f27f4eb640c7ad99b22 }, -- Art. 456(2^8)
  { art := 45600, para :=  300, textSha := 0x6b1aa61a5a31f07cb3c557e407a868c453df0b1ac323373446b65617e2a6c79e }, -- Art. 456(3)
  { art := 45600, para :=  400, textSha := 0x8de3955db1babbc842e0e8180f7ff9791f27ac976a99d45870db88b048a9ffc8 }, -- Art. 456(4)
  { art := 45600, para :=  500, textSha := 0x0deb3bb259644267eb19e56b1d58a1c0704472ded48bb433a77f73e4bb91b758 }, -- Art. 456(5)
  -- Art. 457(6^1)-(6^2): Old-building reductions & major renovation restored by OUG 9/2026 Art. VII pct. 3 (2 nodes)
  { art := 45700, para :=  601, textSha := 0x78cd2e450a4ec535099851312f8d2a4b4d14a3d8966cabebec65c5458b64c607 }, -- Art. 457(6^1)
  { art := 45700, para :=  602, textSha := 0xa7993e7ee8c1d6235a5e0fa469f93d4ce10dc34d107bc11c37798dd9dca06f62 }, -- Art. 457(6^2)
  -- Art. 463 & Art. 466: Land tax liability & declaration nodes interpreted by ICCJ HP 94/2026 (11 nodes)
  { art := 46300, para :=  100, textSha := 0xfca12b3a48585683688c7d80cd803fa29b7dd1d7cd310bbe0fca37e8cf3bd9d0 }, -- Art. 463(1)
  { art := 46300, para :=  300, textSha := 0xc3b4bfa147892dcd263ba0a3ae0e62a3ada26622ee540c4ddcd6344c0bbe3862 }, -- Art. 463(3)
  { art := 46600, para :=  100, textSha := 0xd00e990cb3f964700214c0bee1c88c17ef3bb82d0c8fd6fb72db1487ce69426a }, -- Art. 466(1)
  { art := 46600, para :=  200, textSha := 0x765702c357258ac6aefc838b109ef2c6dd2b0fc75f6c9e101c1f5e4158703142 }, -- Art. 466(2)
  { art := 46600, para :=  300, textSha := 0x6f69f3d67705b9dcaf0dc85d818d38e2478669191e989a5c594550720a915bc5 }, -- Art. 466(3)
  { art := 46600, para :=  600, textSha := 0x0ed8dff39a4582185511b3aa7a79655275bfcbb066903d122f100eb3e597a140 }, -- Art. 466(6)
  { art := 46600, para :=  700, textSha := 0x8c2e9dfd728ae36c4c3b007205c8a0a4a844fc46c229010adc06965a88d11988 }, -- Art. 466(7)
  { art := 46600, para :=  800, textSha := 0x51494736b7dfe44e0451009df8ade92b731543c99e920f6cdf2759969e29033b }, -- Art. 466(8)
  { art := 46600, para :=  900, textSha := 0x2b8d874c1d600226cf35d73f7a8321880b14f1b27ca53f96f88c9bb7aea8a6f4 }, -- Art. 466(9)
  { art := 46600, para := 1100, textSha := 0x5d7ec3adbbc8826fd4457dfc87c12281bb2ab4554488271c81cb8060de0b5076 }, -- Art. 466(11)
  { art := 46600, para := 1200, textSha := 0x594dfc62ead20234a3b689a40a4d4d12116e5d9d3e1bbea2cc3fc527c45a0803 }, -- Art. 466(12)
  -- Art. 464: Land tax exemptions & reductions (9 active paragraphs)
  { art := 46400, para :=  100, textSha := 0xeefbcade40567f2cbf38c1eacef8fabb9a0747cdbcf51f20aa2a4f77e52cb8a8 }, -- Art. 464(1)
  { art := 46400, para :=  200, textSha := 0xb07440b179d25113be380baf98bacb9e37f2953719bbf5a77d127c35e2f10591 }, -- Art. 464(2)
  { art := 46400, para :=  204, textSha := 0xac9335d2594ffe597284ad18a7abb2faa395be9a860e94aca3a4e78a2013e9b5 }, -- Art. 464(2^4)
  { art := 46400, para :=  205, textSha := 0x2e2231c8841bd977de4aaee963169fed97e546de7b0fd384f7e3872770124c18 }, -- Art. 464(2^5)
  { art := 46400, para :=  206, textSha := 0x8a9ece87f15e616b4b992e2f86490e525335081d2dd2659a357cb807c0d57659 }, -- Art. 464(2^6)
  { art := 46400, para :=  207, textSha := 0x8268bbfb104a646f516af60974a05ff03484a8c6bdc458116bf1c2c139902e28 }, -- Art. 464(2^7)
  { art := 46400, para :=  208, textSha := 0x1307893b640971b680d5eac64568a04d5547783b04c16284096da1a304b97946 }, -- Art. 464(2^8)
  { art := 46400, para :=  300, textSha := 0xcc888fc49a336e83053b1bb14f64f8ba254539dfb137be988155933ea56a84f9 }, -- Art. 464(3)
  { art := 46400, para :=  500, textSha := 0xc4eab1c433e679634048f5151ecb1aef1b85db431625c5e9d18531fd51f8c96c }, -- Art. 464(5)
  -- Art. 469: Vehicle tax exemptions & reductions (7 active paragraphs)
  { art := 46900, para :=  100, textSha := 0x014ea364b5eb37780e49bcae2a26a5415989b4ad8c0d31af4f386349a31cfb0f }, -- Art. 469(1)
  { art := 46900, para :=  200, textSha := 0x9811ac964d01eb605b5e7e66e893b60253011d87f258a2beeea908bace8b284c }, -- Art. 469(2)
  { art := 46900, para :=  201, textSha := 0x13f93b5956c0fa1c933de9db1fd5316b1ee4ae38850c98077042e333392a315a }, -- Art. 469(2^1)
  { art := 46900, para :=  202, textSha := 0x0d91420579763c0e681e8503f3c128ddef6c65d50f1ad27484fe98d9b5adccd6 }, -- Art. 469(2^2)
  { art := 46900, para :=  203, textSha := 0x2c1758cc940a0e83482d10ad4a93082858e66940025da511fde05c30343c1dc8 }, -- Art. 469(2^3)
  { art := 46900, para :=  300, textSha := 0x087d6a0b468e2ec8db62a01fd143978a4f144eab2746b29f3ff268381667f965 }, -- Art. 469(3)
  { art := 46900, para :=  800, textSha := 0xc6e5814007f50d933e43dfb696a265a5b5218cc66c774baf28375e83cabbbaa9 }, -- Art. 469(8)
  -- Art. 476: Permit, certificate & authorization exemptions (2 active paragraphs)
  { art := 47600, para :=  100, textSha := 0x9198ab2254d5e929ecd53a30928588fe587af4269ca7e97f5fac498e40801460 }, -- Art. 476(1)
  { art := 47600, para :=  200, textSha := 0x0d0767e3f2b9e99f3d11b0a1ef7586dd75b77b485d6d942c9ca993670f52ebc6 }, -- Art. 476(2)
  -- Art. 485: Special local tax exemptions & reductions (2 active paragraphs)
  { art := 48500, para :=  100, textSha := 0x9576191c3144153b682427388d07592b3aff643b8ddba1a67eac9a33153e8387 }, -- Art. 485(1)
  { art := 48500, para :=  200, textSha := 0xc383f610880a42f682415b37d40831112bbaa80388459b3bce3e00ed103e39db }, -- Art. 485(2)
  -- Art. 489 & Art. 489^1: Local surcharges (+100% / +500%) & local relief caps (12 active paragraphs)
  { art := 48900, para :=  100, textSha := 0xc98f787b6e2fd5acf26b96a27af5a96539a07288c5b82ce4d232f8ee40ed8ed9 }, -- Art. 489(1)
  { art := 48900, para :=  200, textSha := 0xe0b5277cf343c796d52669d7b264b364042b7116569ed52b12512f3cddd9b96e }, -- Art. 489(2)
  { art := 48900, para :=  300, textSha := 0x3987120feaac9aae715eed6cec827f98a82189400ef374be6c21ab196374f4d1 }, -- Art. 489(3)
  { art := 48900, para :=  400, textSha := 0x1ad98d25a4a77d180425a492dba8b8df23f752972c378e927f673a69ac2361a5 }, -- Art. 489(4)
  { art := 48900, para :=  500, textSha := 0x481467406ab724f433de38f159813cff82a7574c617af2e6c85baefc251ada80 }, -- Art. 489(5)
  { art := 48900, para :=  600, textSha := 0x779e2ac0dba2796064c8dd05a960becb8b43c344714a3f80d3575ca8c23a8342 }, -- Art. 489(6)
  { art := 48900, para :=  700, textSha := 0x20e94685dc214c228b7fb5cee7ee4a0f72245abeeb4a361506739f3d26f5038a }, -- Art. 489(7)
  { art := 48900, para :=  800, textSha := 0xaaeb1c2eda9188cdc60a5d7b4a55b0825bbb1a9f5b65904d64d4e6b02a52be23 }, -- Art. 489(8)
  { art := 48901, para :=  100, textSha := 0xfda7253d3b43f511c6d0621b29c838e9d324d91b702e4129716384e435e15eca }, -- Art. 489^1(1)
  { art := 48901, para :=  200, textSha := 0x8abc93ba4a6b9285d51940541f7fe714ced3edb58e71696c15c59230f7113bee }, -- Art. 489^1(2)
  { art := 48901, para :=  300, textSha := 0x10f5e5db281a264e1f0a32dde08fea844324336e02572875a7daabddf9b663f0 }, -- Art. 489^1(3)
  { art := 48901, para :=  400, textSha := 0x8c42bf488af87a0654fe23dccd29b25a381ee64fd4b341af89e9f6a34abef527 }, -- Art. 489^1(4)
  -- Art. 493: Local tax contraventional sanctions (9 active paragraphs)
  { art := 49300, para :=  100, textSha := 0x8cb9583af0b0acce13b236fcd9918c201c1cb07343a642f357c17c250edef5ed }, -- Art. 493(1)
  { art := 49300, para :=  200, textSha := 0xe0d30bb9d88e85bbda60ed74088a67bcde5f0e1375ef6a717a1556c41e61e5f1 }, -- Art. 493(2)
  { art := 49300, para :=  300, textSha := 0xcfdfa78ebed6d15fdd54758408a3b96e75757e65ab543e9f40a160968f96faa0 }, -- Art. 493(3)
  { art := 49300, para :=  400, textSha := 0xd6d95b7f41f03db104f34c942f4294010ccf7829c55505650a319973bf2e891a }, -- Art. 493(4)
  { art := 49300, para :=  401, textSha := 0xe94ed550d3fb6c874cd6edd8196ab6a74c7d9da6cab01b5676230790a98995a1 }, -- Art. 493(4^1)
  { art := 49300, para :=  500, textSha := 0x44d830edecdb71a28b67cb319a7dcb12f075093ec64afac4d6a5b1eb7877960e }, -- Art. 493(5)
  { art := 49300, para :=  600, textSha := 0xbee43782639e22110cae969ef6b0c6f56a6c9b0b797e811342c2439bc3f44378 }, -- Art. 493(6)
  { art := 49300, para :=  700, textSha := 0xb3c4a8d2edf1f32ab943d13ba336b65e41a9b7435fd22a46a0ed5760d5bd661c }, -- Art. 493(7)
  { art := 49300, para :=  800, textSha := 0x2d6a9ef5203a134da4c713428cf54b9cb0290fe3524d835247236054ceb65b3d }, -- Art. 493(8)
  -- Art. 494: Budgetary implications & 15-working-day information duty (11 active paragraphs)
  { art := 49400, para :=  100, textSha := 0x90d995eee60bbdc139043a6f2deaa72493a7613b073a4d796e4b67124e45220e }, -- Art. 494(1)
  { art := 49400, para :=  200, textSha := 0x926e1eb9c70f2dea5917f77c5b618ce6266b77eef886de756b4ca41e1cde330e }, -- Art. 494(2)
  { art := 49400, para :=  300, textSha := 0x750b44ef3ed36b88ef9781227cbab1487b5af7712d3cccd2543eace7fb20706b }, -- Art. 494(3)
  { art := 49400, para :=  400, textSha := 0xb6d946e1732db4f3f1ec5f224277562aea3cf4c02ef3e0f6132e0b75105d4cf8 }, -- Art. 494(4)
  { art := 49400, para :=  500, textSha := 0xc05ea01ad7dc9491ca6a7cdcae3735455734d66b8739a553a4ab8d47a0363a6f }, -- Art. 494(5)
  { art := 49400, para :=  600, textSha := 0x6e2afd9f552f3d989725d8d01ee352e1efc4b263384fadd56afd2cbf47fc4df6 }, -- Art. 494(6)
  { art := 49400, para :=  700, textSha := 0xc5b6e34a9122bee0e8d1205937f5153f4bfacee21af8e69de2d22e33bfdecda7 }, -- Art. 494(7)
  { art := 49400, para :=  800, textSha := 0x7a264ddc4c673dcc4c06d36754bf7effab6dad1756269e2abff211c3621d6cbf }, -- Art. 494(8)
  { art := 49400, para :=  900, textSha := 0x31db9d0df60db51c1f72d23ad20ffb03afa96486b90b1ee5fa71c6a99e93c5f7 }, -- Art. 494(9)
  { art := 49400, para := 1000, textSha := 0x8eccec13a0581e487150e3cff5a9c9aed885933684d9e7990ea23ff1606a34ca }, -- Art. 494(10)
  { art := 49400, para := 1200, textSha := 0x2949c2bab37c291750a65884be306d162cbc27178703005e9b7ee11b180814a7 }, -- Art. 494(12)
  -- Arts. 495, 495^1, 495^2: Transitional rules (4 active nodes)
  { art := 49500, para :=    0, textSha := 0x749b9f86efd30139b801008c23b32b9cbb863508a73dcb48371e01d5e207218c }, -- Art. 495
  { art := 49501, para :=  100, textSha := 0x15529268ee6c705dda5b72f2b82c149f203fe138918d0906fb301d3997b110a2 }, -- Art. 495^1(1)
  { art := 49501, para :=  200, textSha := 0x197d2951163af1cf4e3aad69f55b96881a66f9e7068dd08c8409d35adfb198c6 }, -- Art. 495^1(2)
  { art := 49502, para :=    0, textSha := 0xe737ea30add0be5ebc13a2d317030c23384a6b0c296853e9e2e5cf04529c8f03 }  -- Art. 495^2
]

/-- Check that a pinned `Cite` exists, is active (not repealed/eliminated), and matches `T10.tree`. -/
def citeMatchesT10 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T10.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Check that `(art, para)` is marked repealed in `T10.tree`. -/
def paraRepealedInT10 (art para : Desig) : Bool :=
  match RoFiscal.Generated.CF.T10.tree.find art with
  | none => false
  | some a =>
      match a.paras.find para with
      | none => false
      | some p => p.repealed

/-- Check pairwise uniqueness of `(art, para)` pairs in a citation list. -/
def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | k :: ks => !(ks.contains k) && uniqueCiteKeys ks

theorem titleIX_exemptions_cites_count : titleIX_exemptions_cites.length = 79 := by
  decide +kernel

/-- Legislative CI theorem: all 79 pinned Title IX nodes are live and byte-identical to `T10.tree`. -/
theorem titleIX_exemptions_cites_fresh :
    titleIX_exemptions_cites.all citeMatchesT10 = true := by
  decide +kernel

/-- All 79 pinned `(art, para)` citation keys are pairwise distinct. -/
theorem titleIX_exemptions_cites_unique :
    uniqueCiteKeys (titleIX_exemptions_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: mutating any cited SHA-256 digest immediately fails `citeMatchesT10`. -/
theorem titleIX_exemptions_cites_catches_mutation :
    citeMatchesT10 { art := 45600, para := 100, textSha := 12345 } = false ∧
    citeMatchesT10 { art := 46400, para := 205, textSha := 67890 } = false ∧
    citeMatchesT10 { art := 49300, para := 500, textSha := 11111 } = false := by
  decide +kernel

/-- All 17 repealed paragraphs across Lane I (`Arts. 456, 464, 469, 494`) are confirmed repealed in `T10.tree`. -/
theorem titleIX_exemptions_repealed_sentinels :
    paraRepealedInT10 45600 201 = true ∧
    paraRepealedInT10 45600 202 = true ∧
    paraRepealedInT10 45600 203 = true ∧
    paraRepealedInT10 45600 301 = true ∧
    paraRepealedInT10 45600 600 = true ∧
    paraRepealedInT10 45600 601 = true ∧
    paraRepealedInT10 46400 201 = true ∧
    paraRepealedInT10 46400 202 = true ∧
    paraRepealedInT10 46400 203 = true ∧
    paraRepealedInT10 46400 400 = true ∧
    paraRepealedInT10 46400 600 = true ∧
    paraRepealedInT10 46400 700 = true ∧
    paraRepealedInT10 46900 400 = true ∧
    paraRepealedInT10 46900 500 = true ∧
    paraRepealedInT10 46900 600 = true ∧
    paraRepealedInT10 46900 700 = true ∧
    paraRepealedInT10 49400 1100 = true := by
  decide +kernel

/-- External 2026 supplemental acts & binding ICCJ decisions are pinned in `BatchC.Provenance`. -/
theorem titleIX_batchC_supplemental_pins_verified :
    (findBatchCSuppActPin "oug_9_2026").map (·.rawSha256) =
      some 0x2c7bb638a138061f9f47433d67012d79321fa8655b5dbee2c86177cfb96c0f96 ∧
    (findBatchCSuppActPin "oug_17_2026").map (·.rawSha256) =
      some 0x8c2ee1ff9a01c7d31b15fedd747129c184e54a005d77f513fc953be706b010ab ∧
    (findBatchCSuppActPin "oug_26_2026").map (·.rawSha256) =
      some 0xe7f030b0c2c253dff432c8f44740914c2cc9f870938efffa7a30d876c04f4739 ∧
    (findBatchCSuppActPin "iccj_hp_67_2026").map (·.rawSha256) =
      some 0x9e536b5e666ab9a5232a3f132868a68d711121cd0c26315dbaf209544c2ef981 ∧
    (findBatchCSuppActPin "iccj_hp_94_2026").map (·.rawSha256) =
      some 0x46dd7c600f9f1413681bc7ec56e9e9c0c6518e2835cb0c308d2e73b47c649a59 := by
  decide +kernel

/-!
## 2. Shared Verdict Helpers & Statutory Relief Primitives (Zero Fact-Asserting Struct Defaults)
-/

/-- Explicit monadic bind for `Verdict`, propagating blockers and decision trees cleanly. -/
def bindV (v : Verdict α) (next : α → Verdict β) : Verdict β :=
  match v with
  | .blocked b => .blocked b
  | .value a   => next a
  | .ask q y n => .ask q (bindV y next) (bindV n next)

/-- Disability grade recognized by `OUG 9/2026 Art. VII` (`Arts. 456(2^5)-(2^6)`, `464(2^5)-(2^6)`, `469(2^1)-(2^2)`). -/
inductive DisabilityGrade where
  | severe       -- handicap grav -> 50% reduction
  | accentuated  -- handicap accentuat -> 25% reduction
deriving DecidableEq, Repr

/-- Statutory reduction fraction for severe (`50%`) and accentuated (`25%`) disability (`OUG 9/2026`). -/
def disabilityReductionRate : DisabilityGrade → Rat
  | .severe      => 1 / 2
  | .accentuated => 1 / 4

/-- Supporting-document timing for 2026 disability reductions (`Arts. 456(2^8), 464(2^8), 469(2^3)`,
    `OUG 9/2026 Art. XIII` as amended by `OUG 17/2026 Art. XVII`). -/
inductive DisabilityDocTiming where
  /-- Documents valid on Dec 31 of the prior fiscal year (full 12 months; for 2026 entire FY 2026). -/
  | validOnPriorDec31
  /-- Did not benefit in prior year; filed in `filingMonth ∈ [1, 12]`, valid through `validThruMonth ∈ [1, 12]`.
      Applies starting with the month following `filingMonth`, for the validity duration. -/
  | filedInYear (filingMonth : Nat) (validThruMonth : Nat)
  /-- No valid supporting documents presented. -/
  | missingDocs
deriving DecidableEq, Repr

/-- Eligible months (out of 12) for disability reduction under `Arts. 456(2^8), 464(2^8), 469(2^3)` & `OUG 9/2026 Art. XIII`. -/
def evalDisabilityEligibleMonths : DisabilityDocTiming → Verdict Nat
  | .validOnPriorDec31 => .value 12
  | .missingDocs       => .value 0
  | .filedInYear fm vm =>
      if fm == 0 || fm > 12 || vm == 0 || vm > 12 then
        .blocked (.conflict 45628 45628)
      else if vm ≤ fm then
        .value 0
      else
        .value (vm - fm)

/-- Co-ownership partition for domicile exemptions/reductions (`Arts. 456(2^7), 456(5), 464(2^7), 464(5)`).
    All three shares must be nonnegative and sum to `1`. No default values are permitted. -/
structure CoOwnershipShares where
  qualifyingPersonShare : Rat
  spouseShare           : Rat
  thirdPartyShare       : Rat
deriving DecidableEq, Repr

/-- Validate co-ownership shares (`≥ 0`, sum = `1`) and return the qualifying share (`own + spouse`).
    Third-party shares (`thirdPartyShare`) are strictly excluded from exemption/reduction. -/
def evalQualifyingCoOwnershipShare (s : CoOwnershipShares) : Verdict Rat :=
  if s.qualifyingPersonShare < 0 || s.spouseShare < 0 || s.thirdPartyShare < 0 then
    .blocked (.conflict 45627 4565)
  else if s.qualifyingPersonShare + s.spouseShare + s.thirdPartyShare != 1 then
    .blocked (.conflict 45627 4565)
  else
    .value (s.qualifyingPersonShare + s.spouseShare)

/-- Partial economic-activity / non-exempt area split (`totalArea > 0`, `0 ≤ excludedArea ≤ totalArea`).
    No default values are permitted. -/
structure AreaCarveOut where
  totalArea    : Rat
  excludedArea : Rat
deriving DecidableEq, Repr

/-- Compute the non-exempt (taxable) fraction `excludedArea / totalArea ∈ [0, 1]` for exemptions with
    "cu excepția încăperilor/suprafețelor folosite pentru activități economice". -/
def evalCarveOutTaxableFraction (a : AreaCarveOut) : Verdict Rat :=
  if a.totalArea ≤ 0 || a.excludedArea < 0 || a.totalArea < a.excludedArea then
    .blocked (.conflict 4561 4641)
  else
    .value (a.excludedArea / a.totalArea)

/-- Compute the exempt (qualifying) fraction `(totalArea - excludedArea) / totalArea ∈ [0, 1]`. -/
def evalCarveOutExemptFraction (a : AreaCarveOut) : Verdict Rat :=
  bindV (evalCarveOutTaxableFraction a) fun taxFrac => .value (1 - taxFrac)

/-- Local-council discretionary relief prerequisites (`Arts. 456(4), 464(3), 469(3), 489^1(1)-(4)`).
    No default values are permitted. -/
structure LocalCouncilGrant where
  hclAdopted               : Bool
  hclAdoptionYear          : Nat
  taxYear                  : Nat
  reductionRate            : Rat   -- 1 = full exemption (100%), e.g. 1/2 = 50% reduction
  docsFiledWithinDeadline  : Bool
  paidPriorYearTaxOnTime   : Bool
  costBenefitAnalysisDone  : Bool  -- Art. 489^1(1)
  grantDurationYears       : Nat   -- Art. 489^1(1): ≤ 2 fiscal years
  withinFivePctBudgetCap   : Bool  -- Art. 489^1(3): ≤ 5% of prior-year local tax revenue
  isApuseniOrDanubeDeltaUat : Bool -- Art. 489^1(4): exempt from the 5% cap
deriving DecidableEq, Repr

/-- Evaluate whether a discretionary local-council exemption/reduction (`Arts. 456(2), 464(2), 469(2)`)
    is legally active and valid, returning the reduction rate `∈ [0, maxRate]`. -/
def evalLocalCouncilReduction (maxRate : Rat) (g : LocalCouncilGrant) : Verdict Rat :=
  if g.reductionRate < 0 || maxRate < g.reductionRate then
    .blocked (.conflict 4564 4891)
  else if !g.hclAdopted then
    .value 0
  else if !g.costBenefitAnalysisDone || g.grantDurationYears == 0 || g.grantDurationYears > 2 then
    .blocked (.conflict 4891 4891)
  else if !g.isApuseniOrDanubeDeltaUat && !g.withinFivePctBudgetCap then
    .blocked (.conflict 4891 48913)
  else if g.taxYear ≤ g.hclAdoptionYear then
    -- Effective starting Jan 1 of the fiscal year following HCL adoption
    .value 0
  else if !g.docsFiledWithinDeadline || !g.paidPriorYearTaxOnTime then
    .value 0
  else
    .value g.reductionRate

/-- Check the 2-year window starting Jan 1 of the year following `triggerYear`
    (`triggerYear + 1 ≤ fy ≤ triggerYear + 2`), used by `Arts. 456(1)(h), 456(2)(g),(l),(r),(s),(ș), 464(1)(o), 464(2)(f),(i)`. -/
def inTwoYearWindowAfter (triggerYear fy : Nat) : Bool :=
  decide (triggerYear + 1 ≤ fy ∧ fy ≤ triggerYear + 2)

/-- Special geographic area under `HG 323/1996` (Apuseni) or `HG 395/1996` (Tulcea / Danube Delta). -/
inductive SpecialGeoZone where
  | apuseniHG323
  | danubeDeltaTulceaHG395
deriving DecidableEq, Repr

/-!
## 3. `Art. 456` — Complete Building Tax Exemptions & Reductions, `Art. 457(6^1)–(6^2)` Old-Building Reductions, and `ÎCCJ HP 67/2026`
-/

/-- Every active mandatory building-tax exemption letter in `Art. 456(1)` (`a`–`r`, 18 active grounds in 2026,
    incorporating `Legea 239/2025` and `OUG 26/2026 Art. II pct. 1`). -/
inductive BuildingMandatory456_1 where
  /-- `a)` State/UAT public or private domain; excludes economic/leisure rooms NOT in relation with public-law legal persons. -/
  | a_stateOrUatDomain (nonPublicEconOrLeisureArea : AreaCarveOut)
  /-- `b)` State private-domain buildings used by state-budget public institutions for own activity. -/
  | b_statePrivatePublicInstitution (usedForOwnActivity : Bool)
  /-- `c)` Officially recognized religious places of worship & parish houses; excludes economic-activity rooms. -/
  | c_religiousWorshipOrParish (officiallyRecognized : Bool) (econArea : AreaCarveOut)
  /-- `d)` Funeral buildings in cemeteries and crematoria. -/
  | d_cemeteryOrCrematorium
  /-- `e)` Education units (state/confessional/private, authorized/accredited) & nurseries (`creșe`);
      excludes rooms generating economic revenues other than tuition, student/pupil meals & accommodation. -/
  | e_educationOrNursery (authorizedOrAccredited : Bool) (nonExemptEconArea : AreaCarveOut)
  /-- `f)` Public healthcare units (excl. econ rooms) & family medicine cabinets (excl. non-family-medicine rooms). -/
  | f_publicHealthOrFamilyMedicine (isPublicHealthOrFamilyMed : Bool) (nonQualifyingArea : AreaCarveOut)
  /-- `g)` Industrial parks, science & technology parks, business incubators (state-aid compliant). -/
  | g_industrialTechParkOrIncubator (stateAidCompliant : Bool)
  /-- `h)` New buildings in manufacturing/warehousing/logistics investment projects: 2 years from Jan 1 after reception (state-aid). -/
  | h_newManufacturingLogistics (finalReceptionProtocol : Bool) (receptionYear fy : Nat) (stateAidCompliant : Bool)
  /-- `i)` Hydrotechnical, hydrometric, hydrometeorological, oceanographic, land-reclamation, flood-defense, port/canal buildings. -/
  | i_hydrotechnicalPortCanal (econArea : AreaCarveOut)
  /-- `j)` Buildings integral to bridges, viaducts, aqueducts, dikes, dams, tunnels used to operate them. -/
  | j_bridgeDamTunnelIntegral (otherEconArea : AreaCarveOut)
  /-- `k)` Public railway or metro infrastructure buildings. -/
  | k_railwayOrMetroInfra (econArea : AreaCarveOut)
  /-- `l)` Romanian Academy & sole-founder Academy foundation buildings. -/
  | l_romanianAcademy (econArea : AreaCarveOut)
  /-- `m)` Defense-sector production capacity buildings (state-aid compliant). -/
  | m_defenseProduction (stateAidCompliant : Bool)
  /-- `n)` Apostille/superlegalization, archive storage/administration, and CNARNN buildings. -/
  | n_apostilleArchiveCnarnn
  /-- `o)` Domicile building of `DL 118/1990 Art. 1` / `OG 105/1999 Art. 1` persons (`Art. 456(5)` co-ownership rule). -/
  | o_persecutedDL118_OG105 (usedAsDomicile : Bool) (shares : CoOwnershipShares)
  /-- `p)` Domicile building of war veterans / war widows / non-remarried war-veteran widows (`Art. 456(5)` co-ownership). -/
  | p_warVeteransWidows (usedAsDomicile : Bool) (shares : CoOwnershipShares)
  /-- `q)` (`OUG 26/2026`) Buildings received in free use by NGOs & social enterprises for social services. -/
  | q_ngoSocialServicesFreeUse (receivedInFreeUse : Bool) (isAccreditedSocialProvider : Bool)
  /-- `r)` (`OUG 26/2026`) Public-utility national-minority organizations (owned or leased/used from public authority). -/
  | r_nationalMinorityPublicUtility (hasPublicUtilityStatus : Bool) (econArea : AreaCarveOut)
deriving DecidableEq, Repr

/-- Evaluate `Art. 456(1)` mandatory building-tax exemption, returning the **taxable multiplier** `∈ [0, 1]`
    (`0` = 100% exempt, `1` = fully taxable, intermediate fraction = fractional carve-out or third-party co-ownership). -/
def evalBuildingMandatory456_1 : BuildingMandatory456_1 → Verdict Rat
  | .a_stateOrUatDomain a => evalCarveOutTaxableFraction a
  | .b_statePrivatePublicInstitution ok => .value (if ok then 0 else 1)
  | .c_religiousWorshipOrParish rec a =>
      if !rec then .value 1 else evalCarveOutTaxableFraction a
  | .d_cemeteryOrCrematorium => .value 0
  | .e_educationOrNursery auth a =>
      if !auth then .value 1 else evalCarveOutTaxableFraction a
  | .f_publicHealthOrFamilyMedicine ok a =>
      if !ok then .value 1 else evalCarveOutTaxableFraction a
  | .g_industrialTechParkOrIncubator aid => .value (if aid then 0 else 1)
  | .h_newManufacturingLogistics proto recYr fy aid =>
      .value (if proto && aid && inTwoYearWindowAfter recYr fy then 0 else 1)
  | .i_hydrotechnicalPortCanal a => evalCarveOutTaxableFraction a
  | .j_bridgeDamTunnelIntegral a => evalCarveOutTaxableFraction a
  | .k_railwayOrMetroInfra a => evalCarveOutTaxableFraction a
  | .l_romanianAcademy a => evalCarveOutTaxableFraction a
  | .m_defenseProduction aid => .value (if aid then 0 else 1)
  | .n_apostilleArchiveCnarnn => .value 0
  | .o_persecutedDL118_OG105 dom s =>
      if !dom then .value 1
      else bindV (evalQualifyingCoOwnershipShare s) fun q => .value (1 - q)
  | .p_warVeteransWidows dom s =>
      if !dom then .value 1
      else bindV (evalQualifyingCoOwnershipShare s) fun q => .value (1 - q)
  | .q_ngoSocialServicesFreeUse freeUse prov =>
      .value (if freeUse && prov then 0 else 1)
  | .r_nationalMinorityPublicUtility pubUtil a =>
      if !pubUtil then .value 1 else evalCarveOutTaxableFraction a

/-- Every active discretionary local-council building-tax exemption/reduction letter in `Art. 456(2)`
    (16 active letters in 2026: `a, c, d, e, f, g, h, j, k, l, m, n, o, r, s, ș`; letters `b, i, p` are repealed). -/
inductive BuildingDiscretionary456_2 where
  | a_museumOrMemorialHouse
  | c_nonprofitExclusive (ownedOrFreeUse : Bool) (exclusiveNonprofitUse : Bool)
  | d_restitutedL10_2001 (maintainsPublicInterest : Bool)
  | e_retrocededOUG94_2000 (maintainsPublicInterest : Bool)
  | f_restitutedOUG83_1999 (maintainsPublicInterest : Bool)
  | g_naturalCalamityResidential (isResidential : Bool) (eventYear : Nat)
  | h_energyPerfOrPvOrEcoWater (isResidential : Bool) (ownerExpenseAndCertified : Bool)
  | j_intercomunitaryDevAssoc
  | k_sportsActivitiesByOwner (usedByOwnerForSports : Bool) (stateAidCompliant : Bool) -- OUG 9/2026 Art. VII pct. 1
  | l_firstLandBookRegistration (ownerExpense : Bool) (registrationYear : Nat)
  | m_testamentaryFoundation
  | n_privateHealthcareUnit (stateAidCompliant : Bool) (nonHealthEconArea : AreaCarveOut) -- Legea 239/2025
  | o_militaryPersonnelL168_2020 (usedAsDomicile : Bool)
  | r_historicalMonumentUnrenovated (duringWorks : Bool) (completionYear : Option Nat) (stateAidCompliant : Bool)
  | s_historicalMonumentRenovated (completionYear : Nat) (econArea : AreaCarveOut)
  | sh_protectedZoneBuilding (completionYear : Nat) (otherEconArea : AreaCarveOut)
deriving DecidableEq, Repr

/-- Evaluate `Art. 456(2)` discretionary building-tax exemption/reduction with `Art. 456(4)` & `Art. 489^1` prerequisites,
    returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalBuildingDiscretionary456_2 (g : LocalCouncilGrant) (ground : BuildingDiscretionary456_2) : Verdict Rat :=
  bindV (evalLocalCouncilReduction 1 g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_museumOrMemorialHouse => .value (1 - red)
      | .c_nonprofitExclusive ok excl => .value (if ok && excl then 1 - red else 1)
      | .d_restitutedL10_2001 pub => .value (if pub then 1 - red else 1)
      | .e_retrocededOUG94_2000 pub => .value (if pub then 1 - red else 1)
      | .f_restitutedOUG83_1999 pub => .value (if pub then 1 - red else 1)
      | .g_naturalCalamityResidential isRes evYr =>
          .value (if isRes && inTwoYearWindowAfter evYr g.taxYear then 1 - red else 1)
      | .h_energyPerfOrPvOrEcoWater isRes cert =>
          .value (if isRes && cert then 1 - red else 1)
      | .j_intercomunitaryDevAssoc => .value (1 - red)
      | .k_sportsActivitiesByOwner sp aid =>
          .value (if sp && aid then 1 - red else 1)
      | .l_firstLandBookRegistration exp regYr =>
          .value (if exp && inTwoYearWindowAfter regYr g.taxYear then 1 - red else 1)
      | .m_testamentaryFoundation => .value (1 - red)
      | .n_privateHealthcareUnit aid a =>
          if !aid then .value 1
          else bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * red)
      | .o_militaryPersonnelL168_2020 dom =>
          .value (if dom then 1 - red else 1)
      | .r_historicalMonumentUnrenovated during optComp aid =>
          let eligible := aid && (during || match optComp with
            | none => false
            | some cy => inTwoYearWindowAfter cy g.taxYear)
          .value (if eligible then 1 - red else 1)
      | .s_historicalMonumentRenovated cy a =>
          if !inTwoYearWindowAfter cy g.taxYear then .value 1
          else bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * red)
      | .sh_protectedZoneBuilding cy a =>
          if !inTwoYearWindowAfter cy g.taxYear then .value 1
          else bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * red)

/-- Mandatory building-tax statutory reductions under `Art. 456(2^4)–(2^8)` and `Art. 456(3)`. -/
inductive BuildingStatutoryReduction456 where
  /-- `Art. 456(2^4)`: 50% reduction on domicile building in Apuseni (`HG 323/1996`) or Tulcea/Danube Delta (`HG 395/1996`),
      excluding rooms used for economic activities. -/
  | apuseniOrDanubeDelta (zone : SpecialGeoZone) (usedAsDomicile : Bool)
      (actuallyResidesInLocality : Bool) (econArea : AreaCarveOut)
  /-- `Art. 456(2^5)–(2^8)` (`OUG 9/2026 Art. VII pct. 2`): 50% (severe) / 25% (accentuated) disability reduction
      on domicile building, spouse-common full coverage, third-party share excluded, Dec 31 / next-month effective rule. -/
  | disabilityDomicile (grade : DisabilityGrade) (usedAsDomicile : Bool)
      (isPersonOrActiveLegalRep : Bool) (shares : CoOwnershipShares) (docTiming : DisabilityDocTiming)
  /-- `Art. 456(3)`: Greenhouses, solariums, seedbeds, mushroom farms, forage/grain silos/cribs (excl. other econ rooms):
      Exempt in 2026–27, 50% reduction starting 2028 under Art. 456(3^1). -/
  | greenhouseSilo (taxYear : Nat) (otherEconArea : AreaCarveOut)
deriving DecidableEq, Repr

/-- Evaluate `Art. 456(2^4)–(2^8), (3)` mandatory statutory building-tax reductions, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalBuildingStatutoryReduction456 : BuildingStatutoryReduction456 → Verdict Rat
  | .apuseniOrDanubeDelta _ dom resides a =>
      if !dom || !resides then .value 1
      else bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * (1 / 2))
  | .disabilityDomicile grade dom qualifies shares timing =>
      if !dom || !qualifies then .value 1
      else
        bindV (evalQualifyingCoOwnershipShare shares) fun qShare =>
          bindV (evalDisabilityEligibleMonths timing) fun months =>
            let timeFrac : Rat := (months : Rat) / 12
            let red := disabilityReductionRate grade
            .value (1 - qShare * timeFrac * red)
  | .greenhouseSilo fy a =>
      if fy < 2026 then .blocked (.outOfScope fy)
      else
        let red : Rat := if fy ≤ 2027 then 1 else 1 / 2
        bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * red)

/-- `Art. 457(6^2)` major renovation input (restored by `OUG 9/2026 Art. VII pct. 3`). No defaults. -/
structure MajorRenovation457 where
  originalCompletionYear   : Nat
  hasStructuralWorks       : Bool
  renovationReceptionYear  : Nat
  valueBeforeWorks         : Rat
  valueAfterWorks          : Rat
deriving DecidableEq, Repr

/-- `Art. 457(6^2)`: updates fiscal completion year iff structural renovation increased building value by `≥ 50%`. -/
def evalEffectiveCompletionYear457 (r : MajorRenovation457) : Verdict Nat :=
  if r.originalCompletionYear == 0 || r.valueBeforeWorks < 0 || r.valueAfterWorks < 0 then
    .blocked (.conflict 45762 45762)
  else if !r.hasStructuralWorks then
    .value r.originalCompletionYear
  else if r.renovationReceptionYear < r.originalCompletionYear then
    .blocked (.conflict 45762 45762)
  else if r.valueBeforeWorks == 0 then
    .blocked (.disputed 45762)
  else
    .value (if r.valueBeforeWorks * 3 ≤ r.valueAfterWorks * 2 then
      r.renovationReceptionYear else r.originalCompletionYear)

/-- `Art. 457(6^1)` building-age reduction multiplier restored for 2026 by `OUG 9/2026 Art. VII pct. 3`:
    - `age > 100` -> 25% reduction (`3/4`)
    - `50 ≤ age ≤ 100` -> 15% reduction (`85/100`)
    - `age < 50` -> 0% reduction (`1`). -/
def evalOldBuildingMultiplier457 (refYear effectiveCompletionYear : Nat) : Verdict Rat :=
  if effectiveCompletionYear == 0 || effectiveCompletionYear > refYear then
    .blocked (.conflict 45761 45761)
  else
    let age := refYear - effectiveCompletionYear
    if age > 100 then .value (3 / 4)
    else if age ≥ 50 then .value (85 / 100)
    else .value 1

/-- `ÎCCJ HP 67/2026` (MO 580 / 15.07.2026) & `Legea 239/2025` temporal regime for private healthcare buildings:
    - Under `OUG 168/2022`..`2025-12-31` (historical `Art. 456(1)(h)`): medical services provided to the population
      are NOT excluded "activități economice" -> mandatory exemption applies to medical rooms (only non-medical
      economic rooms are taxed).
    - Starting `2026-01-01` (`Legea 239/2025`): mandatory `Art. 456(1)(f)` covers ONLY public healthcare units
      and family medicine cabinets; private healthcare units moved to discretionary `Art. 456(2)(n)`. -/
structure PrivateHealthcareBuildingCase where
  taxYear                  : Nat
  isFamilyMedicineCabinet  : Bool
  nonMedicalEconArea       : AreaCarveOut
  stateAidCompliant        : Bool
  councilGrant2026         : Option LocalCouncilGrant
deriving DecidableEq, Repr

/-- Evaluate taxable multiplier `∈ [0, 1]` for a private healthcare building under `ÎCCJ HP 67/2026` (2023–2025)
    vs `Legea 239/2025` `Art. 456(1)(f)` & `Art. 456(2)(n)` (2026+). -/
def evalPrivateHealthcareBuildingHP67 (c : PrivateHealthcareBuildingCase) : Verdict Rat :=
  if c.taxYear < 2023 then .blocked (.outOfScope c.taxYear)
  else if c.taxYear ≤ 2025 then
    -- Binding ICCJ HP 67/2026: medical services are NOT excluded economic activity under pre-2026 Art. 456(1)(h)
    evalCarveOutTaxableFraction c.nonMedicalEconArea
  else if c.isFamilyMedicineCabinet then
    -- Post-2026 Art. 456(1)(f): family medicine cabinets retain mandatory exemption (excl. non-family-med rooms)
    evalCarveOutTaxableFraction c.nonMedicalEconArea
  else
    -- Post-2026 Art. 456(2)(n): private healthcare units require discretionary HCL grant + state-aid compliance
    match c.councilGrant2026 with
    | none => .value 1
    | some g => evalBuildingDiscretionary456_2 g (.n_privateHealthcareUnit c.stateAidCompliant c.nonMedicalEconArea)

/-!
## 4. `Art. 464` — Complete Land Tax Exemptions & Reductions and `ÎCCJ HP 94/2026` (De Facto Possessor)
-/

/-- Every active mandatory land-tax exemption letter in `Art. 464(1)` (`a`–`s`, 19 active grounds in 2026,
    incorporating `Legea 239/2025` and `OUG 26/2026 Art. II pct. 3`). -/
inductive LandMandatory464_1 where
  | a_stateOrUatDomain (econOrLeisureArea : AreaCarveOut)
  | b_statePrivatePublicInstitution (usedForOwnActivity : Bool)
  | c_religiousCults (officiallyRecognized : Bool) (econArea : AreaCarveOut)
  | d_cemeteriesOrCrematoria
  | e_educationOrNursery (authorizedOrAccredited : Bool) (nonExemptEconArea : AreaCarveOut)
  | f_publicHealthcareUnits (econArea : AreaCarveOut)
  | g_hydrotechnicalPortCanalLandReclamation (hasOcpiCategoryOpinion : Bool)
  | h_floodWaterProtectionOrSubsoil (hasHclSubsoilClassificationIfNeeded : Bool) (doesNotAffectSurfaceUse : Bool)
  | i_motorwaysNationalRoadsOrRunways
  | j_publicRailwayOrMetroInfra
  | k_industrialTechParkOrIncubator (stateAidCompliant : Bool)
  | l_defenseProduction (stateAidCompliant : Bool)
  | m_romanianAcademy (econArea : AreaCarveOut)
  | n_apostilleArchiveCnarnn
  | o_newManufacturingLogisticsLand (finalBuildingReceptionProtocol : Bool) (receptionYear fy : Nat) (stateAidCompliant : Bool)
  | p_persecutedDL118_OG105DomicileLand (appurtenantToDomicile : Bool) (shares : CoOwnershipShares)
  | q_warVeteransWidowsDomicileLand (appurtenantToDomicile : Bool) (shares : CoOwnershipShares)
  | r_ngoSocialServicesFreeUseLand (receivedInFreeUse : Bool) (isAccreditedSocialProvider : Bool) -- OUG 26/2026
  | s_nationalMinorityPublicUtilityLand (hasPublicUtilityStatus : Bool) (econArea : AreaCarveOut)  -- OUG 26/2026
deriving DecidableEq, Repr

/-- Evaluate `Art. 464(1)` mandatory land-tax exemption, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalLandMandatory464_1 : LandMandatory464_1 → Verdict Rat
  | .a_stateOrUatDomain a => evalCarveOutTaxableFraction a
  | .b_statePrivatePublicInstitution ok => .value (if ok then 0 else 1)
  | .c_religiousCults rec a =>
      if !rec then .value 1 else evalCarveOutTaxableFraction a
  | .d_cemeteriesOrCrematoria => .value 0
  | .e_educationOrNursery auth a =>
      if !auth then .value 1 else evalCarveOutTaxableFraction a
  | .f_publicHealthcareUnits a => evalCarveOutTaxableFraction a
  | .g_hydrotechnicalPortCanalLandReclamation ocpi => .value (if ocpi then 0 else 1)
  | .h_floodWaterProtectionOrSubsoil hcl surfOk => .value (if hcl && surfOk then 0 else 1)
  | .i_motorwaysNationalRoadsOrRunways => .value 0
  | .j_publicRailwayOrMetroInfra => .value 0
  | .k_industrialTechParkOrIncubator aid => .value (if aid then 0 else 1)
  | .l_defenseProduction aid => .value (if aid then 0 else 1)
  | .m_romanianAcademy a => evalCarveOutTaxableFraction a
  | .n_apostilleArchiveCnarnn => .value 0
  | .o_newManufacturingLogisticsLand proto recYr fy aid =>
      .value (if proto && aid && inTwoYearWindowAfter recYr fy then 0 else 1)
  | .p_persecutedDL118_OG105DomicileLand dom s =>
      if !dom then .value 1
      else bindV (evalQualifyingCoOwnershipShare s) fun q => .value (1 - q)
  | .q_warVeteransWidowsDomicileLand dom s =>
      if !dom then .value 1
      else bindV (evalQualifyingCoOwnershipShare s) fun q => .value (1 - q)
  | .r_ngoSocialServicesFreeUseLand freeUse prov =>
      .value (if freeUse && prov then 0 else 1)
  | .s_nationalMinorityPublicUtilityLand pubUtil a =>
      if !pubUtil then .value 1 else evalCarveOutTaxableFraction a

/-- Every active discretionary local-council land-tax exemption/reduction letter in `Art. 464(2)`
    (10 active letters in 2026: `a, b, c, e, f, g, i, j, k, m`; letters `d, h, l` are repealed). -/
inductive LandDiscretionary464_2 where
  | a_restitutedL10_2001Land (maintainsPublicInterest : Bool)
  | b_retrocededOUG94_2000Land (maintainsPublicInterest : Bool)
  | c_restitutedOUG83_1999Land (maintainsPublicInterest : Bool)
  | e_nonprofitExclusiveLand (ownedOrFreeUse : Bool) (exclusiveNonprofitUse : Bool)
  | f_naturalCalamityLand (eventYear : Nat)
  | g_economicOperatorStateAidDeMinimis (underApprovedScheme : Bool)
  | i_firstLandBookRegistrationLand (ownerExpense : Bool) (registrationYear : Nat)
  | j_testamentaryFoundationLand
  | k_militaryPersonnelL168_2020Land (appurtenantToDomicile : Bool) -- Art. 2 lit. c), f) and j)
  | m_historicalMonumentBuiltArea (econArea : AreaCarveOut)
deriving DecidableEq, Repr

/-- Evaluate `Art. 464(2)` discretionary land-tax exemption/reduction with `Art. 464(3)` & `Art. 489^1` prerequisites,
    returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalLandDiscretionary464_2 (g : LocalCouncilGrant) (ground : LandDiscretionary464_2) : Verdict Rat :=
  bindV (evalLocalCouncilReduction 1 g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_restitutedL10_2001Land pub => .value (if pub then 1 - red else 1)
      | .b_retrocededOUG94_2000Land pub => .value (if pub then 1 - red else 1)
      | .c_restitutedOUG83_1999Land pub => .value (if pub then 1 - red else 1)
      | .e_nonprofitExclusiveLand ok excl => .value (if ok && excl then 1 - red else 1)
      | .f_naturalCalamityLand evYr =>
          .value (if inTwoYearWindowAfter evYr g.taxYear then 1 - red else 1)
      | .g_economicOperatorStateAidDeMinimis scheme =>
          .value (if scheme then 1 - red else 1)
      | .i_firstLandBookRegistrationLand exp regYr =>
          .value (if exp && inTwoYearWindowAfter regYr g.taxYear then 1 - red else 1)
      | .j_testamentaryFoundationLand => .value (1 - red)
      | .k_militaryPersonnelL168_2020Land dom => .value (if dom then 1 - red else 1)
      | .m_historicalMonumentBuiltArea a =>
          bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * red)

/-- Mandatory land-tax statutory reductions under `Art. 464(2^4)–(2^8)`. -/
inductive LandStatutoryReduction464 where
  /-- `Art. 464(2^4)`: 50% reduction on land appurtenant to domicile building in Apuseni (`HG 323/1996`)
      or Tulcea/Danube Delta (`HG 395/1996`). -/
  | apuseniOrDanubeDeltaLand (zone : SpecialGeoZone) (appurtenantToDomicile : Bool)
      (domiciledAndActuallyResides : Bool)
  /-- `Art. 464(2^5)–(2^8)` (`OUG 9/2026 Art. VII pct. 4`): 50% (severe) / 25% (accentuated) disability reduction
      on land appurtenant to domicile building, spouse-common full coverage, third-party share excluded. -/
  | disabilityDomicileLand (grade : DisabilityGrade) (appurtenantToDomicile : Bool)
      (isPersonOrActiveLegalRep : Bool) (shares : CoOwnershipShares) (docTiming : DisabilityDocTiming)
deriving DecidableEq, Repr

/-- Evaluate `Art. 464(2^4)–(2^8)` mandatory statutory land-tax reductions, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalLandStatutoryReduction464 : LandStatutoryReduction464 → Verdict Rat
  | .apuseniOrDanubeDeltaLand _ dom resides =>
      .value (if dom && resides then 1 / 2 else 1)
  | .disabilityDomicileLand grade dom qualifies shares timing =>
      if !dom || !qualifies then .value 1
      else
        bindV (evalQualifyingCoOwnershipShare shares) fun qShare =>
          bindV (evalDisabilityEligibleMonths timing) fun months =>
            let timeFrac : Rat := (months : Rat) / 12
            let red := disabilityReductionRate grade
            .value (1 - qShare * timeFrac * red)

/-- Prior titleholder category listed in binding `ÎCCJ HP 94/2026` (MO 967 / 20.11.2026). -/
inductive PriorLandDeclarantHP94 where
  | legalOwner
  | financialLeaseParty
  | leaseAdminUseOrConcessionHolder
deriving DecidableEq, Repr

/-- Input for `ÎCCJ HP 94/2026` (`Arts. 463(1),(3)` & `466(1)–(3),(6)–(9),(11)–(12)`):
    local fiscal organ duty to register a de facto possessor's own-name land-tax declaration. No defaults. -/
structure DeFactoPossessorLandInputHP94 where
  provesDeFactoPossession     : Bool
  landAlreadyInLandBook       : Bool
  priorTitleholderDeclaration : Option PriorLandDeclarantHP94
  priorFiscalClaimCollected   : Bool
deriving DecidableEq, Repr

/-- Binding outcome under `ÎCCJ HP 94/2026`. -/
inductive PossessorDeclarationOutcomeHP94 where
  | mustAcceptPossessorDeclaration
  | rejectUnprovenPossession
  | rejectAlreadyRegisteredInLandBook
  | rejectPriorTitleholderClaimCollected
deriving DecidableEq, Repr

/-- Evaluate `ÎCCJ HP 94/2026`: the local fiscal organ MUST take into account the land-tax declaration filed
    in their own name by a de facto possessor who proves possession iff the land is NOT already in the Land Book
    and no prior declaration by a legal owner / financial-lease party / concession-lease-admin-use holder is
    already collecting the corresponding fiscal claim. -/
def evalDeFactoPossessorLandDeclarationHP94 (i : DeFactoPossessorLandInputHP94) :
    PossessorDeclarationOutcomeHP94 :=
  if !i.provesDeFactoPossession then
    .rejectUnprovenPossession
  else if i.landAlreadyInLandBook then
    .rejectAlreadyRegisteredInLandBook
  else if i.priorTitleholderDeclaration.isSome && i.priorFiscalClaimCollected then
    .rejectPriorTitleholderClaimCollected
  else
    .mustAcceptPossessorDeclaration

/-!
## 5. `Art. 469` — Complete Vehicle Tax Exemptions & Reductions (incl. `OUG 9/2026` `< 2000 cmc`)
-/

/-- Statutory engine-capacity ceiling for 2026 disability vehicle reductions (`Art. 469(2^1)-(2^2)`):
    strictly less than `2000 cmc` (`engineCmc < 2000`). -/
def vehicleDisabilityMaxCmcStrict : Nat := 2000

/-- Every active mandatory vehicle-tax exemption letter in `Art. 469(1)` (`a`–`f`, 6 active grounds). -/
inductive VehicleMandatory469_1 where
  | a_publicInstitution
  | b_publicPassengerTransportPJ (isLegalPerson : Bool) (publicTransportTariff : Bool)
  | c_historicVehicle
  | d_secondHandDealerInventory (registeredAsInventory : Bool) (notUsedForOwnBenefit : Bool)
  | e_persecutedDL118_OG105 (isChosenSingleVehicle : Bool)
  | f_warVeteransWidows (isSingleExemptVehicle : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 469(1)` mandatory vehicle-tax exemption, returning the **taxable multiplier** (`0` or `1`). -/
def evalVehicleMandatory469_1 : VehicleMandatory469_1 → Rat
  | .a_publicInstitution => 0
  | .b_publicPassengerTransportPJ isPJ tariff => if isPJ && tariff then 0 else 1
  | .c_historicVehicle => 0
  | .d_secondHandDealerInventory inv notOwn => if inv && notOwn then 0 else 1
  | .e_persecutedDL118_OG105 single => if single then 0 else 1
  | .f_warVeteransWidows single => if single then 0 else 1

/-- Every active discretionary local-council vehicle-tax exemption/reduction letter in `Art. 469(2)`
    (4 active letters: `a, b, c, d`; letter `e` is repealed). -/
inductive VehicleDiscretionary469_2 where
  | a_agriculturalVehicle (effectivelyUsedInAgri : Bool) (isLegalPerson : Bool) (stateAidCompliant : Bool)
  | b_danubeDeltaOrInsulaRiverVessel (domiciledInEligibleDeltaOrInsula : Bool) -- capped at ≤ 50% reduction!
  | c_testamentaryFoundationVehicle
  | d_soleActivitySocialServicesOrgVehicle (soleActivityFreeSocialServices : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 469(2)` discretionary vehicle-tax exemption/reduction with `Art. 469(3)` & `Art. 489^1` prerequisites.
    Enforces the verbatim `Art. 469(2)(b)` statutory `≤ 50%` reduction ceiling for Delta/Insula river vessels. -/
def evalVehicleDiscretionary469_2 (g : LocalCouncilGrant) (ground : VehicleDiscretionary469_2) : Verdict Rat :=
  let cap : Rat := match ground with
    | .b_danubeDeltaOrInsulaRiverVessel _ => 1 / 2
    | _ => 1
  bindV (evalLocalCouncilReduction cap g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_agriculturalVehicle eff isPJ aid =>
          .value (if eff && (!isPJ || aid) then 1 - red else 1)
      | .b_danubeDeltaOrInsulaRiverVessel dom =>
          .value (if dom then 1 - red else 1)
      | .c_testamentaryFoundationVehicle => .value (1 - red)
      | .d_soleActivitySocialServicesOrgVehicle sole =>
          .value (if sole then 1 - red else 1)

/-- Mandatory vehicle-tax statutory reductions under `Art. 469(2^1)–(2^3)` (`OUG 9/2026 Art. VII pct. 5`)
    and `Art. 469(8)` (Apuseni / Tulcea & Danube Delta). -/
inductive VehicleStatutoryReduction469 where
  /-- `Art. 469(2^1)–(2^3)`: strictly `< 2000 cmc`, single chosen vehicle, 50% (severe) / 25% (accentuated),
      Dec 31 prior-year or month-following-filing proration. -/
  | disabilityVehicle (grade : DisabilityGrade) (engineCmc : Nat) (isChosenSingleVehicle : Bool)
      (isPersonOrActiveLegalRep : Bool) (docTiming : DisabilityDocTiming)
  /-- `Art. 469(8)`: 50% reduction for one chosen vehicle of persons domiciled and actually residing in
      `HG 323/1996` (Apuseni) or `HG 395/1996` (Tulcea / Danube Delta). -/
  | apuseniOrDanubeDeltaVehicle (zone : SpecialGeoZone) (domiciledAndActuallyResides : Bool)
      (isChosenSingleVehicle : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 469(2^1)–(2^3), (8)` mandatory statutory vehicle-tax reductions, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalVehicleStatutoryReduction469 : VehicleStatutoryReduction469 → Verdict Rat
  | .disabilityVehicle grade cmc single qualifies timing =>
      if !(cmc < vehicleDisabilityMaxCmcStrict) || !single || !qualifies then
        .value 1
      else
        bindV (evalDisabilityEligibleMonths timing) fun months =>
          let timeFrac : Rat := (months : Rat) / 12
          let red := disabilityReductionRate grade
          .value (1 - timeFrac * red)
  | .apuseniOrDanubeDeltaVehicle _ resides single =>
      .value (if resides && single then 1 / 2 else 1)

/-!
## 6. `Art. 476` (Permit & Authorization Exemptions) & `Art. 485` (Special Local Tax Exemptions & Reductions)
-/

/-- Document type covered by `Art. 476(1)` mandatory permit/certificate exemptions. -/
inductive PermitDocKind476 where
  | urbanismCertificate
  | buildingPermit
  | otherCertificateOpinionOrAuth
deriving DecidableEq, Repr

/-- Every active mandatory permit/certificate exemption ground in `Art. 476(1)` (`a`–`k`, 11 grounds). -/
inductive PermitMandatory476_1 where
  | a_warVeteransWidows
  | b_persecutedDL118_OG105
  | c_religiousWorshipOrAnnex
  | d_statePublicDomainTransportInfra
  | e_publicInterestWorks
  | f_publicInstitutionBeneficiary
  | g_concessionMotorwayOrRailway       -- verbatim: autorizațiile de construire ONLY!
  | h_educationOrYouthSportsInstitution
  | i_testamentaryFoundation
  | j_soleActivitySocialServicesOrg
  | k_naturalCalamity
deriving DecidableEq, Repr

/-- Evaluate `Art. 476(1)` mandatory exemption (`0` = exempt, `1` = taxable), matching exact statutory document scope. -/
def evalPermitMandatory476_1 (doc : PermitDocKind476) (ground : PermitMandatory476_1) : Rat :=
  match ground with
  | .a_warVeteransWidows | .b_persecutedDL118_OG105 => 0
  | .g_concessionMotorwayOrRailway =>
      match doc with
      | .buildingPermit => 0
      | _ => 1
  | .c_religiousWorshipOrAnnex | .d_statePublicDomainTransportInfra | .e_publicInterestWorks
  | .f_publicInstitutionBeneficiary | .h_educationOrYouthSportsInstitution
  | .i_testamentaryFoundation | .j_soleActivitySocialServicesOrg | .k_naturalCalamity =>
      match doc with
      | .urbanismCertificate | .buildingPermit => 0
      | .otherCertificateOpinionOrAuth => 1

/-- Every active discretionary local-council permit-fee exemption/reduction ground in `Art. 476(2)` (`a`–`d`, 4 grounds). -/
inductive PermitDiscretionary476_2 where
  | a_historicalMonumentByPF (isNaturalPersonOwner : Bool) (atOwnExpense : Bool)
  | b_historicalMonumentProtectionZone (fundedByOwner : Bool) (compliantWithUrbanismDocs : Bool)
  | c_seismicRiskReductionOG20_1994
  | d_urbanRegenerationZoneL350_2001 (duringLocalCoordOperations : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 476(2)` discretionary permit/certificate exemption or reduction (`∈ [0, 1]`). -/
def evalPermitDiscretionary476_2 (hclAdopted : Bool) (reductionRate : Rat)
    (ground : PermitDiscretionary476_2) : Verdict Rat :=
  if reductionRate < 0 || 1 < reductionRate then .blocked (.conflict 4762 4762)
  else if !hclAdopted then .value 1
  else
    let eligible := match ground with
      | .a_historicalMonumentByPF pf exp => pf && exp
      | .b_historicalMonumentProtectionZone fund urb => fund && urb
      | .c_seismicRiskReductionOG20_1994 => true
      | .d_urbanRegenerationZoneL350_2001 during => during
    .value (if eligible then 1 - reductionRate else 1)

/-- Every active discretionary `Art. 484` special-tax exemption/reduction ground in `Art. 485(1)` (`a`–`f`, 6 grounds). -/
inductive SpecialTaxDiscretionary485_1 where
  | a_warVeteransWidows
  | b_persecutedDL118_OG105
  | c_educationOrYouthSportsInstitution (econArea : AreaCarveOut)
  | d_testamentaryFoundation
  | e_soleActivitySocialServicesOrg (soleActivityFreeSocialServices : Bool)
  | f_disabilityOrGradeIInvalidity (isQualifiedOrMinorLegalRep : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 485(1)` discretionary special-tax exemption/reduction, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalSpecialTaxDiscretionary485_1 (hclAdopted : Bool) (reductionRate : Rat)
    (ground : SpecialTaxDiscretionary485_1) : Verdict Rat :=
  if reductionRate < 0 || 1 < reductionRate then .blocked (.conflict 4851 4851)
  else if !hclAdopted then .value 1
  else
    match ground with
    | .a_warVeteransWidows | .b_persecutedDL118_OG105 | .d_testamentaryFoundation =>
        .value (1 - reductionRate)
    | .c_educationOrYouthSportsInstitution a =>
        bindV (evalCarveOutExemptFraction a) fun exFrac => .value (1 - exFrac * reductionRate)
    | .e_soleActivitySocialServicesOrg sole =>
        .value (if sole then 1 - reductionRate else 1)
    | .f_disabilityOrGradeIInvalidity ok =>
        .value (if ok then 1 - reductionRate else 1)

/-- Evaluate `Art. 485(2)` mandatory 50% reduction on `Art. 484` special taxes for natural persons
    domiciled in `HG 323/1996` (Apuseni) or `HG 395/1996` (Tulcea / Danube Delta). -/
def evalSpecialTaxMandatory485_2 (_zone : SpecialGeoZone) (isNaturalPerson : Bool)
    (domiciledInZone : Bool) : Rat :=
  if isNaturalPerson && domiciledInZone then 1 / 2 else 1

/-!
## 7. `Arts. 489`, `489^1`, `493`, `494`, `495` (`495^1`, `495^2`) — Surcharges, Sanctions, Budget Allocation & Transitional Rules
-/

/-- Statutory ceilings in `Art. 489` & `Art. 489^1`. -/
def maxAdditionalRate489_2 : Rat := 1         -- +100% max additional rate (`Art. 489(2)`)
def maxNeglectedSurcharge489 : Rat := 5       -- +500% max surcharge (`Art. 489(4)-(5)`)
def minUnworkedAgriYears489_4 : Nat := 2      -- 2 consecutive unworked years -> surcharge starts 3rd year
def maxLocalReliefBudgetCap489_1 : Rat := 5 / 100 -- 5% of prior-year local tax revenues (`Art. 489^1(3)`)

/-- Neglected-property surcharge trigger (`Art. 489(4)` unworked agricultural land vs `Art. 489(5)-(8)` derelict intravilan property). -/
inductive NeglectedPropertyTrigger489 where
  /-- `Art. 489(4)`: agricultural land unworked for `≥ 2` consecutive years, surcharge starting with the 3rd year. -/
  | unworkedAgriLand (consecutiveUnworkedYears : Nat) (hclAdopted : Bool)
  /-- `Art. 489(5)–(8)`: neglected building or land located in intravilan, HCL criteria + individual street-nomenclature HCL. -/
  | derelictIntravilanProperty (isIntravilan : Bool) (hclCriteriaAdopted : Bool) (individualHclAdopted : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 489(1)–(2), (4)–(8)` surcharges on `baseTax ≥ 0`:
    - Judicial stamp duties (`Art. 494(10)(b)`) are excluded from `Art. 489(1)-(2)` additional rates.
    - Additional rate `∈ [0, 1]` (`≤ 100%`).
    - Neglected-property surcharge `∈ [0, 5]` (`≤ 500%`) applies only when statutory trigger conditions hold. -/
def evalArt489SurchargedTax (baseTax : Rat) (isJudicialStampDuty : Bool)
    (additionalRate : Rat) (trigger : Option NeglectedPropertyTrigger489)
    (neglectedSurchargeRate : Rat) : Verdict Rat :=
  if baseTax < 0 then .blocked (.conflict 489 489)
  else if additionalRate < 0 || maxAdditionalRate489_2 < additionalRate then
    .blocked (.conflict 4892 4892)
  else if isJudicialStampDuty && additionalRate > 0 then
    .blocked (.conflict 4891 49410)
  else if neglectedSurchargeRate < 0 || maxNeglectedSurcharge489 < neglectedSurchargeRate then
    .blocked (.conflict 4894 4895)
  else
    let effNeglected : Rat :=
      match trigger with
      | none => 0
      | some (.unworkedAgriLand yrs hcl) =>
          if yrs ≥ minUnworkedAgriYears489_4 && hcl then neglectedSurchargeRate else 0
      | some (.derelictIntravilanProperty intra crit indiv) =>
          if intra && crit && indiv then neglectedSurchargeRate else 0
    .value (baseTax * (1 + additionalRate) * (1 + effNeglected))

/-- Evaluate `Art. 489^1(3)-(4)` 5% prior-year revenue ceiling on total discretionary local-council reliefs. -/
def evalArt489_1BudgetCapOk (priorYearCollectedRev totalPlannedRelief : Rat)
    (isApuseniOrDanubeDeltaUat : Bool) : Verdict Bool :=
  if priorYearCollectedRev < 0 || totalPlannedRelief < 0 then
    .blocked (.conflict 48913 48913)
  else if isApuseniOrDanubeDeltaUat then
    .value true
  else
    .value (decide (totalPlannedRelief ≤ priorYearCollectedRev * maxLocalReliefBudgetCap489_1))

/-- Taxpayer legal form for `Art. 493(5)` contraventional fine scaling. -/
inductive OffenderKind493 where
  | naturalPerson  -- PF: statutory base limits
  | legalPerson    -- PJ: +300% (4x) on alin. (3) and alin. (4) ONLY!
deriving DecidableEq, Repr

/-- Every contraventional offense defined in `Art. 493(2), (4), (4^1)`. -/
inductive Contravention493 where
  /-- `Art. 493(2)(a)` & `(3)`: Late filing of local tax declarations (`Arts. 461, 466, 471, 474, 478, 483`). -/
  | lateDeclarationFiling
  /-- `Art. 493(2)(b)` & `(3)`: Failure to file local tax declarations. -/
  | nonFilingDeclaration
  /-- `Art. 493(4)`: Breach of technical rules on printing/registration/sale/management of show tickets/subscriptions. -/
  | showTicketTechnicalBreach
  /-- `Art. 493(4^1)`: Failure to supply requested fiscal info/docs within 15 working days (`Art. 494(12)`). -/
  | nonCommunicationInfo15WorkDays
deriving DecidableEq, Repr

/-- Statutory fine band `[minLei, maxLei]` (exact base unindexed lei per `Art. 493(3)-(5)`). No defaults. -/
structure FineBandLei where
  minLei : Nat
  maxLei : Nat
deriving DecidableEq, Repr

/-- Exact `Art. 493(3), (4), (4^1), (5)` statutory contraventional fine band in lei:
    - `Art. 493(5)` increases min & max limits by **`+300%` (`× 4`)** for legal persons (`PJ`) strictly for
      **`alin. (3)` and `alin. (4)`** (late filing, non-filing, show-ticket breach).
    - `Art. 493(4^1)` (15-working-day information duty) is NOT listed in `Art. 493(5)` and remains `[500, 2500]` lei! -/
def evalContraventionFineBand493 (offense : Contravention493) (kind : OffenderKind493) : FineBandLei :=
  let base : FineBandLei := match offense with
    | .lateDeclarationFiling          => { minLei :=  70, maxLei :=  279 }
    | .nonFilingDeclaration           => { minLei := 279, maxLei :=  696 }
    | .showTicketTechnicalBreach      => { minLei := 325, maxLei := 1578 }
    | .nonCommunicationInfo15WorkDays => { minLei := 500, maxLei := 2500 }
  match offense, kind with
  | .nonCommunicationInfo15WorkDays, _ => base
  | _, .naturalPerson => base
  | _, .legalPerson => { minLei := base.minLei * 4, maxLei := base.maxLei * 4 }

/-- Statutory deadline in working days for mandatory free-of-charge fiscal information supply (`Art. 494(12)` & `Art. 493(4^1)`). -/
def infoSupplyDeadlineWorkingDays494 : Nat := 15

/-- Budgetary revenue split between local UAT / Bucharest sector and county / Bucharest municipality (`Art. 494`). No defaults. -/
structure BudgetSplit494 where
  localUatOrSectorLei   : Rat
  countyOrBucharestLei  : Rat
  earmarkedForRoadsOnly : Bool
deriving DecidableEq, Repr

/-- Revenue categories with distinct `Art. 494` budgetary allocation rules. -/
inductive LocalTaxRevenueKind494 where
  | standardLocalTaxOrFine         -- Art. 494(1)-(4), (7)-(10): 100% local UAT
  | heavyVehicleArt470_5_6         -- Art. 494(5): 60% local/sector, 40% county/Bucharest, roads-only
  | countyPresidentIssuedPermit    -- Art. 494(6): 50% commune, 50% county
deriving DecidableEq, Repr

/-- Evaluate `Art. 494` exact revenue allocation for a collected amount `amountLei ≥ 0`. -/
def evalBudgetAllocation494 (kind : LocalTaxRevenueKind494) (amountLei : Rat) : Verdict BudgetSplit494 :=
  if amountLei < 0 then .blocked (.conflict 494 494)
  else
    match kind with
    | .standardLocalTaxOrFine =>
        .value { localUatOrSectorLei := amountLei, countyOrBucharestLei := 0, earmarkedForRoadsOnly := false }
    | .heavyVehicleArt470_5_6 =>
        .value { localUatOrSectorLei := amountLei * (60 / 100)
                 countyOrBucharestLei := amountLei * (40 / 100)
                 earmarkedForRoadsOnly := true }
    | .countyPresidentIssuedPermit =>
        .value { localUatOrSectorLei := amountLei * (50 / 100)
                 countyOrBucharestLei := amountLei * (50 / 100)
                 earmarkedForRoadsOnly := false }

/-- Statutory transitional deadlines in `Arts. 495, 495^1, 495^2`, `OUG 9/2026 Art. VIII, IX, XIII`, and `OUG 26/2026 Art. III, IV`. -/
def art495_2016DeclDeadline          : Day := ymd 2016 5 31   -- Art. 495(a),(b),(c)
def art495_2016ExemptionDocDeadline  : Day := ymd 2016 3 31   -- Art. 495(d)
def art495_1_2016FirstPaymentProrog  : Day := ymd 2016 6 30   -- Art. 495^1(1)-(2)
def art495_2_2021MixedUseDeclDeadline : Day := ymd 2021 3 15  -- Art. 495^2(a)
def oug9_2026PublicationDay          : Day := ymd 2026 2 27   -- MO 157 / 27.02.2026
def oug9_2026AddRateRevisionDeadline : Day :=
  RoFiscal.L3.CPFBridge.nextWorkingDay (oug9_2026PublicationDay + 16)
    RoFiscal.L3.CPFBridge.roHolidays2025_2032 -- Art. VIII: 15 free days (CPF Art. 75 / CPC Art. 181(1) pct. 2 & (2)) -> Mon 2026-03-16
def oug26_2026PublicationDay         : Day := ymd 2026 4 16   -- MO 305 / 16.04.2026

/-- Regularization result for 2026 local tax overpayments caused by retroactive `OUG 9/2026 Art. IX`
    or `OUG 26/2026 Art. III` reliefs (`excess = max(0, alreadyPaid - recalculatedDue)`). No defaults. -/
structure Regularization2026Result where
  overpaymentLei     : Rat
  offsetToArrearsLei : Rat
  refundOrCreditLei  : Rat
deriving DecidableEq, Repr

/-- Evaluate `OUG 9/2026 Art. IX` / `OUG 26/2026 Art. III` 2026 tax regularization:
    overpaid tax is first offset against fiscal arrears (if any), and the balance is credited to future
    liabilities or refunded. -/
def evalRegularization2026 (alreadyPaid recalculatedDue arrears : Rat) : Verdict Regularization2026Result :=
  if alreadyPaid < 0 || recalculatedDue < 0 || arrears < 0 then
    .blocked (.conflict 9 26)
  else if alreadyPaid ≤ recalculatedDue then
    .value { overpaymentLei := 0, offsetToArrearsLei := 0, refundOrCreditLei := 0 }
  else
    let excess := alreadyPaid - recalculatedDue
    let offset := if arrears ≤ excess then arrears else excess
    .value { overpaymentLei := excess, offsetToArrearsLei := offset, refundOrCreditLei := excess - offset }

/-!
## 8. Universal Invariant Theorems & `decide +kernel` Golden Verification Tests
-/

/-- Universal invariant: severe disability (`50%`) strictly exceeds accentuated disability (`25%`),
    and both lie strictly inside `(0, 1)`. -/
theorem disabilityReductionRate_bounds (g : DisabilityGrade) :
    0 < disabilityReductionRate g ∧ disabilityReductionRate g ≤ 1 / 2 ∧
    disabilityReductionRate .accentuated < disabilityReductionRate .severe := by
  cases g <;> decide +kernel

/-- Universal invariant: disability eligible months from `evalDisabilityEligibleMonths` are always `≤ 12`. -/
theorem disabilityEligibleMonths_le_12 (t : DisabilityDocTiming) (m : Nat)
    (h : evalDisabilityEligibleMonths t = .value m) : m ≤ 12 := by
  cases t with
  | validOnPriorDec31 =>
      simp [evalDisabilityEligibleMonths] at h; omega
  | missingDocs =>
      simp [evalDisabilityEligibleMonths] at h; omega
  | filedInYear fm vm =>
      simp only [evalDisabilityEligibleMonths] at h
      split at h
      · cases h
      · rename_i hok
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
        split at h
        · injection h with hm; omega
        · injection h with hm; omega

/-- Universal invariant: `Art. 456(2^7)` & `Art. 464(2^7)` co-ownership with spouse (`thirdPartyShare = 0`)
    yields full qualifying share `1` (identical to sole ownership). -/
theorem spouse_coownership_full_coverage (own sp : Rat) (hown : 0 ≤ own) (hsp : 0 ≤ sp)
    (hsum : own + sp = 1) :
    evalQualifyingCoOwnershipShare { qualifyingPersonShare := own, spouseShare := sp, thirdPartyShare := 0 } =
      .value 1 := by
  unfold evalQualifyingCoOwnershipShare
  have h1 : ¬(own < 0) := by grind
  have h2 : ¬(sp < 0) := by grind
  have h3 : ¬((0 : Rat) < 0) := by decide +kernel
  have hzero : (1 : Rat) + 0 = 1 := by decide +kernel
  simp [h1, h2, h3, hsum, hzero]

/-- Art. 456(3), (3^1), OUG 52/2026 Art. I pt. 3. No excluded economic rooms.
    Taxable multiplier zero in 2026–27, then one half from 2028. -/
theorem greenhouse_silo_2026_vs_2027 (fy : Nat) (total : Rat) (ht : 0 < total) :
    evalBuildingStatutoryReduction456 (.greenhouseSilo fy { totalArea := total, excludedArea := 0 }) =
      if fy < 2026 then .blocked (.outOfScope fy)
      else if fy ≤ 2027 then .value 0
      else .value (1 / 2) := by
  simp only [evalBuildingStatutoryReduction456]
  split
  · rfl
  · have hnotle : ¬(total ≤ 0) := by grind
    have hnotneg : ¬((0 : Rat) < 0) := by decide +kernel
    have hnotlt : ¬(total < 0) := by grind
    have hdiv : (0 : Rat) / total = 0 := by
      rw [Rat.div_def, Rat.zero_mul]
    simp only [evalCarveOutExemptFraction, evalCarveOutTaxableFraction, hnotle, hnotneg, hnotlt,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdiv, bindV]
    split <;> decide +kernel

/-- Universal invariant: `Art. 457(6^1)` building-age multiplier always satisfies `3/4 ≤ m ≤ 1`. -/
theorem oldBuildingMultiplier457_bounds (refYear effYear : Nat) (m : Rat)
    (h : evalOldBuildingMultiplier457 refYear effYear = .value m) :
    (3 / 4 : Rat) ≤ m ∧ m ≤ 1 := by
  unfold evalOldBuildingMultiplier457 at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with hm; subst hm; decide +kernel
    · split at h
      · injection h with hm; subst hm; decide +kernel
      · injection h with hm; subst hm; decide +kernel

/-- Universal invariant: `Art. 469(2^1)–(2^2)` strict `< 2000 cmc` threshold rejects EVERY vehicle with `cmc ≥ 2000`. -/
theorem vehicle_disability_ge_2000_rejected (g : DisabilityGrade) (cmc : Nat)
    (hcmc : 2000 ≤ cmc) (single qual : Bool) (t : DisabilityDocTiming) :
    evalVehicleStatutoryReduction469 (.disabilityVehicle g cmc single qual t) = .value 1 := by
  unfold evalVehicleStatutoryReduction469 vehicleDisabilityMaxCmcStrict
  have hnot : ¬(cmc < 2000) := by omega
  simp [hnot]

/-- Universal invariant: `ÎCCJ HP 94/2026` accepts a de facto possessor's declaration IF AND ONLY IF
    possession is proved, land is not already in the Land Book, and no prior titleholder claim is being collected. -/
theorem iccj_hp94_accept_iff (i : DeFactoPossessorLandInputHP94) :
    evalDeFactoPossessorLandDeclarationHP94 i = .mustAcceptPossessorDeclaration ↔
      (i.provesDeFactoPossession = true ∧
       i.landAlreadyInLandBook = false ∧
       !(i.priorTitleholderDeclaration.isSome && i.priorFiscalClaimCollected) = true) := by
  unfold evalDeFactoPossessorLandDeclarationHP94
  cases h1 : i.provesDeFactoPossession <;>
  cases h2 : i.landAlreadyInLandBook <;>
  cases h3 : i.priorTitleholderDeclaration <;>
  cases h4 : i.priorFiscalClaimCollected <;> simp

/-- Universal invariant: `Art. 493(5)` legal-person fines are strictly `4×` natural-person fines for
    `alin. (3) & (4)`, and unchanged (`1×`) for `alin. (4^1)`, with `minLei ≤ maxLei` in ALL cases. -/
theorem art493_fine_scaling_and_order (o : Contravention493) (k : OffenderKind493) :
    (evalContraventionFineBand493 o k).minLei ≤ (evalContraventionFineBand493 o k).maxLei ∧
    (o ≠ .nonCommunicationInfo15WorkDays →
      (evalContraventionFineBand493 o .legalPerson).minLei =
        4 * (evalContraventionFineBand493 o .naturalPerson).minLei ∧
      (evalContraventionFineBand493 o .legalPerson).maxLei =
        4 * (evalContraventionFineBand493 o .naturalPerson).maxLei) ∧
    evalContraventionFineBand493 .nonCommunicationInfo15WorkDays .legalPerson =
      evalContraventionFineBand493 .nonCommunicationInfo15WorkDays .naturalPerson := by
  cases o <;> cases k <;> decide +kernel

/-- Universal invariant: `Art. 494` budgetary splits strictly conserve total collected revenue
    (`localUatOrSectorLei + countyOrBucharestLei = amountLei`). -/
theorem art494_budget_conservation (kind : LocalTaxRevenueKind494) (amt : Rat) (s : BudgetSplit494)
    (h : evalBudgetAllocation494 kind amt = .value s) :
    s.localUatOrSectorLei + s.countyOrBucharestLei = amt := by
  unfold evalBudgetAllocation494 at h
  split at h
  · cases h
  · cases kind <;> simp at h <;> subst h
    · exact Rat.add_zero amt
    · have h1 : amt * (60 / 100) + amt * (40 / 100) = amt * ((60 / 100 : Rat) + 40 / 100) := by
        rw [Rat.mul_add]
      rw [h1]
      have h2 : (60 / 100 : Rat) + 40 / 100 = 1 := by decide +kernel
      rw [h2, Rat.mul_one]
    · have h1 : amt * (50 / 100) + amt * (50 / 100) = amt * ((50 / 100 : Rat) + 50 / 100) := by
        rw [Rat.mul_add]
      rw [h1]
      have h2 : (50 / 100 : Rat) + 50 / 100 = 1 := by decide +kernel
      rw [h2, Rat.mul_one]

/-- Universal invariant: `OUG 9/2026 Art. IX` & `OUG 26/2026 Art. III` regularization conserves every ban
    of overpaid tax (`offsetToArrearsLei + refundOrCreditLei = overpaymentLei`). -/
theorem regularization2026_conservation (paid due arr : Rat) (r : Regularization2026Result)
    (h : evalRegularization2026 paid due arr = .value r) :
    r.offsetToArrearsLei + r.refundOrCreditLei = r.overpaymentLei := by
  unfold evalRegularization2026 at h
  split at h
  · cases h
  · split at h
    · injection h with hr; subst hr; decide +kernel
    · injection h with hr; subst hr
      dsimp only
      split <;> grind

/-- Universal invariant: `Art. 489^1(4)` exempts Apuseni (`HG 323/1996`) and Danube Delta (`HG 395/1996`) UATs
    from the `5%` prior-year revenue cap regardless of relief ratio (for nonnegative amounts). -/
theorem art489_1_apuseni_danube_exempt_from_5pct_cap (rev relief : Rat)
    (hrev : 0 ≤ rev) (hrel : 0 ≤ relief) :
    evalArt489_1BudgetCapOk rev relief true = .value true := by
  unfold evalArt489_1BudgetCapOk
  have h1 : ¬(rev < 0) := by grind
  have h2 : ¬(relief < 0) := by grind
  simp [h1, h2]

/-!
### Golden Kernel-Verified Test Vectors (`decide +kernel`)
-/

/-- Test 1: `Art. 456(2^5)–(2^8)` (`OUG 9/2026`) severe (50%) & accentuated (25%) disability building reductions,
    spouse co-ownership full coverage, third-party share exclusion, and mid-year filing proration. -/
theorem test_art456_disability_coownership_and_proration :
    -- Severe disability, sole owner, docs valid Dec 31 prior year -> 50% taxable
    evalBuildingStatutoryReduction456
      (.disabilityDomicile .severe true true
        { qualifyingPersonShare := 1, spouseShare := 0, thirdPartyShare := 0 } .validOnPriorDec31) =
      .value (1 / 2) ∧
    -- Accentuated disability, 50/50 with spouse, docs valid Dec 31 -> entire domicile gets 25% off (3/4 taxable)
    evalBuildingStatutoryReduction456
      (.disabilityDomicile .accentuated true true
        { qualifyingPersonShare := 1 / 2, spouseShare := 1 / 2, thirdPartyShare := 0 } .validOnPriorDec31) =
      .value (3 / 4) ∧
    -- Severe disability, 50% owner + 50% third party -> reduction applies ONLY to own 50%: 1 - 1/2 * 1/2 = 3/4 taxable
    evalBuildingStatutoryReduction456
      (.disabilityDomicile .severe true true
        { qualifyingPersonShare := 1 / 2, spouseShare := 0, thirdPartyShare := 1 / 2 } .validOnPriorDec31) =
      .value (3 / 4) ∧
    -- First-time severe disability docs filed in March (month 3), valid through Dec (month 12) -> 9/12 months * 50% = 3/8 off -> 5/8 taxable
    evalBuildingStatutoryReduction456
      (.disabilityDomicile .severe true true
        { qualifyingPersonShare := 1, spouseShare := 0, thirdPartyShare := 0 } (.filedInYear 3 12)) =
      .value (5 / 8) := by
  decide +kernel

/-- Test 2: `Art. 456(1)(q),(r)` (`OUG 26/2026`) mandatory exemptions & `Art. 456(1)(h)` 2-year manufacturing/logistics window. -/
theorem test_art456_1_mandatory_2026_rules :
    -- OUG 26/2026 lit. q): NGO social services building received in free use -> 0 (exempt)
    evalBuildingMandatory456_1 (.q_ngoSocialServicesFreeUse true true) = .value 0 ∧
    -- OUG 26/2026 lit. r): public-utility national minority org, 200 sqm total, 50 sqm econ -> 1/4 taxable
    evalBuildingMandatory456_1 (.r_nationalMinorityPublicUtility true { totalArea := 200, excludedArea := 50 }) =
      .value (1 / 4) ∧
    -- Art. 456(1)(h): new logistics building received in 2025 -> exempt in 2026 & 2027, taxable in 2028
    evalBuildingMandatory456_1 (.h_newManufacturingLogistics true 2025 2026 true) = .value 0 ∧
    evalBuildingMandatory456_1 (.h_newManufacturingLogistics true 2025 2027 true) = .value 0 ∧
    evalBuildingMandatory456_1 (.h_newManufacturingLogistics true 2025 2028 true) = .value 1 := by
  decide +kernel

/-- Test 3: `ÎCCJ HP 67/2026` pre-2026 mandatory exemption for private dental clinic vs post-2026 `Legea 239/2025` discretionary `Art. 456(2)(n)`. -/
theorem test_iccj_hp67_private_healthcare_transition :
    -- 2024 dental clinic (100% medical rooms, 0 non-medical econ rooms): mandatorily exempt (0) per ICCJ HP 67/2026
    evalPrivateHealthcareBuildingHP67
      { taxYear := 2024, isFamilyMedicineCabinet := false
        nonMedicalEconArea := { totalArea := 120, excludedArea := 0 }
        stateAidCompliant := true, councilGrant2026 := none } = .value 0 ∧
    -- 2024 dental clinic with 30/120 sqm non-medical retail room: 1/4 taxable per ICCJ HP 67/2026
    evalPrivateHealthcareBuildingHP67
      { taxYear := 2024, isFamilyMedicineCabinet := false
        nonMedicalEconArea := { totalArea := 120, excludedArea := 30 }
        stateAidCompliant := true, councilGrant2026 := none } = .value (1 / 4) ∧
    -- 2026 dental clinic without HCL grant: fully taxable (1) under Legea 239/2025
    evalPrivateHealthcareBuildingHP67
      { taxYear := 2026, isFamilyMedicineCabinet := false
        nonMedicalEconArea := { totalArea := 120, excludedArea := 0 }
        stateAidCompliant := true, councilGrant2026 := none } = .value 1 ∧
    -- 2026 family medicine cabinet: retains mandatory Art. 456(1)(f) exemption (0)
    evalPrivateHealthcareBuildingHP67
      { taxYear := 2026, isFamilyMedicineCabinet := true
        nonMedicalEconArea := { totalArea := 120, excludedArea := 0 }
        stateAidCompliant := true, councilGrant2026 := none } = .value 0 := by
  decide +kernel

/-- Test 4: `Art. 457(6^1)–(6^2)` old-building age reductions (15% at 50–100 yrs, 25% over 100 yrs) & major renovation reset. -/
theorem test_art457_old_building_and_renovation :
    evalOldBuildingMultiplier457 2026 1977 = .value 1 ∧         -- age 49 -> 0%
    evalOldBuildingMultiplier457 2026 1976 = .value (85 / 100) ∧ -- age 50 -> 15%
    evalOldBuildingMultiplier457 2026 1926 = .value (85 / 100) ∧ -- age 100 -> 15%
    evalOldBuildingMultiplier457 2026 1925 = .value (3 / 4) ∧    -- age 101 -> 25%
    evalEffectiveCompletionYear457
      { originalCompletionYear := 1920, hasStructuralWorks := true
        renovationReceptionYear := 2022, valueBeforeWorks := 200000, valueAfterWorks := 300000 } =
      .value 2022 ∧
    evalEffectiveCompletionYear457
      { originalCompletionYear := 1920, hasStructuralWorks := true
        renovationReceptionYear := 2022, valueBeforeWorks := 200000, valueAfterWorks := 299999 } =
      .value 1920 := by
  decide +kernel

/-- Test 5: `Art. 464` land exemptions, `OUG 9/2026` disability land reductions, `OUG 26/2026` NGO/minority land, & `ÎCCJ HP 94/2026`. -/
theorem test_art464_and_iccj_hp94 :
    -- Art. 464(2^5): severe disability domicile land, spouse common -> 1/2 taxable
    evalLandStatutoryReduction464
      (.disabilityDomicileLand .severe true true
        { qualifyingPersonShare := 1 / 2, spouseShare := 1 / 2, thirdPartyShare := 0 } .validOnPriorDec31) =
      .value (1 / 2) ∧
    -- Art. 464(1)(r) (OUG 26/2026): NGO free-use social services land -> exempt (0)
    evalLandMandatory464_1 (.r_ngoSocialServicesFreeUseLand true true) = .value 0 ∧
    -- ICCJ HP 94/2026: proven possession, not in Land Book, no prior declarant -> MUST accept
    evalDeFactoPossessorLandDeclarationHP94
      { provesDeFactoPossession := true, landAlreadyInLandBook := false
        priorTitleholderDeclaration := none, priorFiscalClaimCollected := false } =
      .mustAcceptPossessorDeclaration ∧
    -- ICCJ HP 94/2026: land already in Land Book -> reject
    evalDeFactoPossessorLandDeclarationHP94
      { provesDeFactoPossession := true, landAlreadyInLandBook := true
        priorTitleholderDeclaration := none, priorFiscalClaimCollected := false } =
      .rejectAlreadyRegisteredInLandBook ∧
    -- ICCJ HP 94/2026: prior legal owner already paying -> reject
    evalDeFactoPossessorLandDeclarationHP94
      { provesDeFactoPossession := true, landAlreadyInLandBook := false
        priorTitleholderDeclaration := some .legalOwner, priorFiscalClaimCollected := true } =
      .rejectPriorTitleholderClaimCollected := by
  decide +kernel

/-- Test 6: `Art. 469` vehicle exemptions & `OUG 9/2026` strictly `< 2000 cmc` boundary + `Art. 469(2)(b)` 50% Delta cap. -/
theorem test_art469_vehicle_rules :
    -- 1999 cmc severe disability -> 50% reduction (1/2 taxable)
    evalVehicleStatutoryReduction469 (.disabilityVehicle .severe 1999 true true .validOnPriorDec31) =
      .value (1 / 2) ∧
    -- 2000 cmc severe disability -> NOT strictly < 2000 -> full tax (1)
    evalVehicleStatutoryReduction469 (.disabilityVehicle .severe 2000 true true .validOnPriorDec31) =
      .value 1 ∧
    -- 1598 cmc accentuated disability -> 25% reduction (3/4 taxable)
    evalVehicleStatutoryReduction469 (.disabilityVehicle .accentuated 1598 true true .validOnPriorDec31) =
      .value (3 / 4) ∧
    -- Art. 469(8): Apuseni resident single vehicle -> 50% reduction
    evalVehicleStatutoryReduction469 (.apuseniOrDanubeDeltaVehicle .apuseniHG323 true true) =
      .value (1 / 2) ∧
    -- Art. 469(2)(b): Delta river vessel 60% reduction exceeds statutory 50% cap -> blocked conflict
    evalVehicleDiscretionary469_2
      { hclAdopted := true, hclAdoptionYear := 2025, taxYear := 2026, reductionRate := 60 / 100
        docsFiledWithinDeadline := true, paidPriorYearTaxOnTime := true
        costBenefitAnalysisDone := true, grantDurationYears := 2
        withinFivePctBudgetCap := true, isApuseniOrDanubeDeltaUat := true }
      (.b_danubeDeltaOrInsulaRiverVessel true) = .blocked (.conflict 4564 4891) := by
  decide +kernel

/-- Test 7: `Art. 476` permit exemptions (including `lit. g` building-permit-only scope) & `Art. 485` special tax rules. -/
theorem test_art476_and_art485 :
    evalPermitMandatory476_1 .urbanismCertificate .a_warVeteransWidows = 0 ∧
    evalPermitMandatory476_1 .buildingPermit .g_concessionMotorwayOrRailway = 0 ∧
    evalPermitMandatory476_1 .urbanismCertificate .g_concessionMotorwayOrRailway = 1 ∧
    evalSpecialTaxMandatory485_2 .danubeDeltaTulceaHG395 true true = 1 / 2 ∧
    evalSpecialTaxMandatory485_2 .danubeDeltaTulceaHG395 false true = 1 := by
  decide +kernel

/-- Test 8: `Art. 489` `+500%` unworked-land & derelict-intravilan surcharges, `Art. 493` PF vs PJ `4×` fines,
    and `Art. 494` 60/40 heavy-vehicle & 50/50 county-permit splits. -/
theorem test_art489_493_494_sanctions_surcharges :
    -- Art. 489(4): 2 consecutive unworked agri years + +500% HCL -> 6x base tax
    evalArt489SurchargedTax 1000 false 0 (some (.unworkedAgriLand 2 true)) 5 = .value 6000 ∧
    -- Art. 489(4): only 1 unworked year -> surcharge does NOT apply yet (1x base tax)
    evalArt489SurchargedTax 1000 false 0 (some (.unworkedAgriLand 1 true)) 5 = .value 1000 ∧
    -- Art. 489(5): derelict extravilan building -> surcharge does NOT apply (intravilan only)
    evalArt489SurchargedTax 1000 false 0 (some (.derelictIntravilanProperty false true true)) 5 = .value 1000 ∧
    -- Art. 489(1): judicial stamp duty cannot receive Art. 489(1)-(2) additional rate
    evalArt489SurchargedTax 100 true (10 / 100) none 0 = .blocked (.conflict 4891 49410) ∧
    -- Art. 493(3)-(5): exact PF vs PJ (+300% = 4x) bands, and Art. 493(4^1) unchanged
    evalContraventionFineBand493 .lateDeclarationFiling .naturalPerson = { minLei := 70, maxLei := 279 } ∧
    evalContraventionFineBand493 .lateDeclarationFiling .legalPerson = { minLei := 280, maxLei := 1116 } ∧
    evalContraventionFineBand493 .nonFilingDeclaration .legalPerson = { minLei := 1116, maxLei := 2784 } ∧
    evalContraventionFineBand493 .showTicketTechnicalBreach .legalPerson = { minLei := 1300, maxLei := 6312 } ∧
    evalContraventionFineBand493 .nonCommunicationInfo15WorkDays .legalPerson = { minLei := 500, maxLei := 2500 } ∧
    -- Art. 494(5): 1000 lei heavy-vehicle tax -> 600 local/sector + 400 county/Bucharest (roads-only)
    evalBudgetAllocation494 .heavyVehicleArt470_5_6 1000 =
      .value { localUatOrSectorLei := 600, countyOrBucharestLei := 400, earmarkedForRoadsOnly := true } ∧
    -- OUG 9/2026 Art. IX regularization: paid 1000, new due 500, arrears 200 -> 200 offset + 300 refund/credit
    evalRegularization2026 1000 500 200 =
      .value { overpaymentLei := 500, offsetToArrearsLei := 200, refundOrCreditLei := 300 } := by
  decide +kernel

end RoFiscal.L2.TitleIX_Exemptions_SpecA
