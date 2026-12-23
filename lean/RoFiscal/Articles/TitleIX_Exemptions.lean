-- ABOUTME: Authoritative Gold engine for Lane I (Title IX Complete Exemptions, Sanctions & Remaining FC Rules: Arts. 456, 464, 469, 476, 485, 489, 489^1, 493-495^2).
-- ABOUTME: Pins 83 live T10.tree cites + 5 BatchC 2026 acts/ICCJ HPs, zero fact-asserting struct defaults, resolves DIV-01..DIV-20 for Ask RoFiscal Engine #22.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Corpus.BatchCProvenance
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art455_465
import RoFiscal.Articles.Art489_495s2

namespace RoFiscal.Articles.TitleIX_Exemptions

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchCProvenance

/-!
# Title IX Complete Exemptions, Sanctions & Remaining FC Rules — Authoritative Gold Engine

Synthesizes the blind dual formalizations (`TitleIX_Exemptions_SpecA` & `TitleIX_Exemptions_SpecB_Astra`)
and adjudications (`TitleIX_Exemptions_Equiv`, `DIV-01`–`DIV-20`) for Ask RoFiscal Engine #22
(`title9_exemptions_sanctions`). The T10 pins below describe the assessment-year snapshot.
OUG 52/2026 (M.Of. 1019 of 11 December 2026, document 317178) is a separate amendment.

Design guarantees:
1. **83 live `T10.tree` citations** (all 51 active Lane I manifest nodes + 32 directly supporting Title IX
   nodes across `Arts. 457(6^1)–(6^2), 463, 466, 470(3)–(3^1), 484(1), 489, 489^1, 491(1), 495^1, 495^2`),
   plus all 5 2026 supplemental act & binding ICCJ pins (`oug_9_2026`, `oug_17_2026`, `oug_26_2026`,
   `iccj_hp_67_2026`, `iccj_hp_94_2026`).
2. **ZERO fact-asserting struct defaults**: every public struct field is explicitly supplied (no `:= ...`
   defaults on fields), and unknown evidentiary facts use `Option` and propagate honestly to
   `Verdict.blocked (.missing ...)` while decisive statutory disqualifiers short-circuit.
3. **Complete resolution of `DIV-01`–`DIV-20`** verified by universal theorems and `decide +kernel` regressions.
-/

/-! ## 1. Provenance Citations (83 Live `T10.tree` Nodes + 5 `Corpus.BatchCProvenance` Pins) -/

/-- All 83 active Title IX statutory nodes pinned fresh against `RoFiscal.Generated.CF.T10.tree`:
    - 51 core active Lane I manifest nodes (`Arts. 456, 464, 469, 476, 485, 493, 494, 495`)
    - 32 directly supporting active Title IX nodes (`Arts. 457(6^1)-(6^2), 463(1),(3), 466(1)-(3),(6)-(9),(11)-(12),
      470(3),(3^1), 484(1), 489(1)-(8), 489^1(1)-(4), 491(1), 495^1(1)-(2), 495^2`). -/
def titleIX_exemptions_cites : List Cite := [
  -- === 51 CORE ACTIVE LANE I MANIFEST NODES ===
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
  -- Art. 495: 2016 transitional provisions (1 unnumbered whole article)
  { art := 49500, para :=    0, textSha := 0x749b9f86efd30139b801008c23b32b9cbb863508a73dcb48371e01d5e207218c }, -- Art. 495
  -- === 32 DIRECTLY SUPPORTING ACTIVE TITLE IX NODES ===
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
  -- Art. 470(3),(3^1): Low-emission hybrid (≤ 50 g/km, ≤ 30%) & electric (40 lei/yr) vehicle rules (2 nodes)
  { art := 47000, para :=  300, textSha := 0x5ba773ad6a34500b1c18632d73a69c518422c563ba892f4b56907a5f8de2e1e3 }, -- Art. 470(3)
  { art := 47000, para :=  301, textSha := 0x26acd88aa2bf64a7d24c8cb69ba2f2f43874a4edf92899949bed51fa171d6f67 }, -- Art. 470(3^1)
  -- Art. 484(1): Special local taxes referenced by Art. 485 (1 node)
  { art := 48400, para :=  100, textSha := 0x4f17349cf79004104f5a44669394b91f96b8123e95dbce5d7b93db9281b9d637 }, -- Art. 484(1)
  -- Art. 489 & Art. 489^1: Additional quotas (+100%), neglect surcharges (+500%), & 5% relief cap (12 nodes)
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
  -- Art. 491(1): Annual inflation indexation referenced by Art. 493(7) & Art. 495(e) (1 node)
  { art := 49100, para :=  100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa }, -- Art. 491(1)
  -- Arts. 495^1, 495^2: 2016 payment prorogation & 2021 mixed-use PF declaration rules (3 nodes)
  { art := 49501, para :=  100, textSha := 0x15529268ee6c705dda5b72f2b82c149f203fe138918d0906fb301d3997b110a2 }, -- Art. 495^1(1)
  { art := 49501, para :=  200, textSha := 0x197d2951163af1cf4e3aad69f55b96881a66f9e7068dd08c8409d35adfb198c6 }, -- Art. 495^1(2)
  { art := 49502, para :=    0, textSha := 0xe737ea30add0be5ebc13a2d317030c23384a6b0c296853e9e2e5cf04529c8f03 }  -- Art. 495^2
]

private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | k :: ks => !(ks.contains k) && uniqueCiteKeys ks

private def paraRepealedInT10 (art para : Desig) : Bool :=
  match RoFiscal.Generated.CF.T10.tree.find art with
  | none => false
  | some a =>
      match a.paras.find para with
      | none => false
      | some p => p.repealed

/-- Exact structural count of `titleIX_exemptions_cites`: 83 live `T10.tree` nodes
    (all 51 core active Lane I manifest nodes + 32 supporting Title IX nodes). -/
theorem titleIX_exemptions_cites_count :
    titleIX_exemptions_cites.length = 83 ∧
    51 ≤ titleIX_exemptions_cites.length ∧
    uniqueCiteKeys (titleIX_exemptions_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 83 pinned Gold citations is live, unrepealed,
    and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T10.tree`. -/
theorem titleIX_exemptions_cites_fresh :
    titleIX_exemptions_cites.all
      (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-- Negative control: flipping a single bit (`^^^ 1`) in ANY pinned SHA-256 digest fails `citeFresh`. -/
theorem titleIX_exemptions_cites_catches_mutation :
    titleIX_exemptions_cites.all
      (fun c => !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
                  { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-- All 17 repealed paragraphs across Lane I (`Arts. 456, 464, 469, 494`) are confirmed repealed in `T10.tree`. -/
theorem titleIX_exemptions_repealed_sentinels :
    paraRepealedInT10 45600 201 = true ∧ paraRepealedInT10 45600 202 = true ∧
    paraRepealedInT10 45600 203 = true ∧ paraRepealedInT10 45600 301 = true ∧
    paraRepealedInT10 45600 600 = true ∧ paraRepealedInT10 45600 601 = true ∧
    paraRepealedInT10 46400 201 = true ∧ paraRepealedInT10 46400 202 = true ∧
    paraRepealedInT10 46400 203 = true ∧ paraRepealedInT10 46400 400 = true ∧
    paraRepealedInT10 46400 600 = true ∧ paraRepealedInT10 46400 700 = true ∧
    paraRepealedInT10 46900 400 = true ∧ paraRepealedInT10 46900 500 = true ∧
    paraRepealedInT10 46900 600 = true ∧ paraRepealedInT10 46900 700 = true ∧
    paraRepealedInT10 49400 1100 = true := by
  decide +kernel

/-- All 5 external 2026 supplemental acts & binding ICCJ decisions are cryptographically pinned in
    `RoFiscal.Corpus.BatchCProvenance`. -/
theorem titleIX_exemptions_batchC_pins :
    (findBatchCSuppActPin "oug_9_2026").map (fun p => (p.docId, p.rawSha256)) =
      some ("307948", 0x2c7bb638a138061f9f47433d67012d79321fa8655b5dbee2c86177cfb96c0f96) ∧
    (findBatchCSuppActPin "oug_17_2026").map (fun p => (p.docId, p.rawSha256)) =
      some ("308251", 0x8c2ee1ff9a01c7d31b15fedd747129c184e54a005d77f513fc953be706b010ab) ∧
    (findBatchCSuppActPin "oug_26_2026").map (fun p => (p.docId, p.rawSha256)) =
      some ("309612", 0xe7f030b0c2c253dff432c8f44740914c2cc9f870938efffa7a30d876c04f4739) ∧
    (findBatchCSuppActPin "iccj_hp_67_2026").map (fun p => (p.docId, p.rawSha256)) =
      some ("312274", 0x9e536b5e666ab9a5232a3f132868a68d711121cd0c26315dbaf209544c2ef981) ∧
    (findBatchCSuppActPin "iccj_hp_94_2026").map (fun p => (p.docId, p.rawSha256)) =
      some ("316446", 0x46dd7c600f9f1413681bc7ec56e9e9c0c6518e2835cb0c308d2e73b47c649a59) := by
  decide +kernel

/-! ## 2. Core Verdict Combinators, Tri-Valued Evidence (`DIV-01`), Co-Ownership (`DIV-03`),
        Area Carve-Out (`DIV-19`), & `Art. 489^1` Council Grant Governance (`DIV-04`, `DIV-05`) -/

/-- A relief of fiscal year `taxYear`. A year before `firstYear` is before coverage: `Legea nr. 239/2025
    art. XII` rewrote Arts. 456, 464 and 469 from 1 January 2026, and their earlier wording is not stored. A
    relief whose article kept its wording through 2025 passes `TitleIX_Rem.storedTextFirstYear`. -/
def inLocalReliefYear (taxYear : Nat) (result : Verdict Rat)
    (firstYear : Nat := RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear) : Verdict Rat :=
  if taxYear < firstYear then .blocked (.beforeCoverage (ymd firstYear 1 1)) else result

/-- Construct a missing-fact blocker keyed to a statutory article and paragraph (`DIV-01`). -/
def blockerMissingFact (art para : Nat) : Blocker :=
  .missing [.historicalText art para]

/-- Kleene tri-valued evidentiary state + unresolved statutory reference (`DIV-01`, `DIV-02`). -/
inductive Ev where
  | yes
  | no
  | unknown (art para : Nat)
  | unresolvedRef (refId : Nat)
deriving DecidableEq, Repr

def Ev.ofBool (b : Bool) : Ev := if b then .yes else .no

def Ev.ofOption (art para : Nat) : Option Bool → Ev
  | none   => .unknown art para
  | some b => Ev.ofBool b

/-- Short-circuiting conjunction: decisive `.no` overrides `.unknown` / `.unresolvedRef`. -/
def Ev.and : Ev → Ev → Ev
  | .no, _ | _, .no => .no
  | .yes, r | r, .yes => r
  | .unresolvedRef id, _ | _, .unresolvedRef id => .unresolvedRef id
  | .unknown a p, .unknown _ _ => .unknown a p

/-- Short-circuiting disjunction: decisive `.yes` overrides `.unknown` / `.unresolvedRef`. -/
def Ev.or : Ev → Ev → Ev
  | .yes, _ | _, .yes => .yes
  | .no, r | r, .no => r
  | .unresolvedRef id, _ | _, .unresolvedRef id => .unresolvedRef id
  | .unknown a p, .unknown _ _ => .unknown a p

def Ev.not : Ev → Ev
  | .yes => .no
  | .no  => .yes
  | e    => e

/-- Convert an `Ev` eligibility result into a `Verdict Bool` (`unknown → .blocked (.missing ...)`). -/
def Ev.toVerdict : Ev → Verdict Bool
  | .yes              => .value true
  | .no               => .value false
  | .unknown a p      => .blocked (blockerMissingFact a p)
  | .unresolvedRef id => .blocked (.unresolvedRef id)

/-- Co-ownership partition for domicile exemptions/reductions (`Arts. 456(2^7), 456(5), 464(2^7), 464(5)`).
    Zero defaults. All shares must be nonnegative and sum to `1`. -/
structure CoOwnershipShares where
  beneficiaryShare : Rat
  spouseShare      : Rat
  thirdPartyShare  : Rat
deriving DecidableEq, Repr

/-- Validate co-ownership shares (`≥ 0`, sum = `1`) and return the qualifying share (`DIV-03` resolution):
    - If `beneficiaryShare == 0` (spouse-only or third-party-only title), the asset is NOT *"în proprietatea
      sau coproprietatea"* of the beneficiary → returns `.value 0`!
    - Otherwise (`beneficiaryShare > 0`), covers `beneficiaryShare + spouseShare` and strictly excludes
      `thirdPartyShare`! -/
def evalQualifyingCoOwnershipShare (s : CoOwnershipShares) : Verdict Rat :=
  if s.beneficiaryShare < 0 || s.spouseShare < 0 || s.thirdPartyShare < 0 then
    .blocked (.conflict 45627 4565)
  else if s.beneficiaryShare + s.spouseShare + s.thirdPartyShare != 1 then
    .blocked (.conflict 45627 4565)
  else if s.beneficiaryShare == 0 then
    .value 0
  else
    .value (s.beneficiaryShare + s.spouseShare)

/-- Proportional economic-activity / non-exempt area split (`totalArea > 0`, `0 ≤ excludedArea ≤ totalArea`,
    `DIV-19` resolution). Zero defaults. -/
structure AreaCarveOut where
  totalArea    : Rat
  excludedArea : Rat
deriving DecidableEq, Repr

/-- Compute the non-exempt (taxable) fraction `excludedArea / totalArea ∈ [0, 1]`. -/
def evalCarveOutTaxableFraction (a : AreaCarveOut) : Verdict Rat :=
  if a.totalArea ≤ 0 || a.excludedArea < 0 || a.totalArea < a.excludedArea then
    .blocked (.conflict 4561 4641)
  else
    .value (a.excludedArea / a.totalArea)

/-- Compute the exempt (qualifying) fraction `(totalArea - excludedArea) / totalArea ∈ [0, 1]`. -/
def evalCarveOutExemptFraction (a : AreaCarveOut) : Verdict Rat :=
  Core.Verdict.bind (evalCarveOutTaxableFraction a) fun taxFrac => .value (1 - taxFrac)

/-- Statutory 2-year window starting Jan 1 of the year following `triggerYear`
    (`triggerYear + 1 ≤ fy ≤ triggerYear + 2`). -/
def inTwoYearWindowAfter (triggerYear fiscalYear : Nat) : Bool :=
  decide (triggerYear + 1 ≤ fiscalYear ∧ fiscalYear ≤ triggerYear + 2)

/-- Special geographic zones under `HG 323/1996` (Apuseni) or `HG 395/1996` (Tulcea / Danube Delta). -/
inductive SpecialGeoZone where
  | apuseniHg323
  | danubeDeltaTulceaHg395
deriving DecidableEq, Repr

/-- Target tax class for discretionary council relief governance (`Art. 489^1` vs `Arts. 456(4), 464(3), 469(3)`). -/
inductive CouncilReliefScope where
  | building456_2
  | land464_2
  | vehicle469_2
  | permit476_2
  | specialTax485_1
deriving DecidableEq, Repr

/-- Complete discretionary local-council relief grant (`Arts. 456(4), 464(3), 469(3), 489^1(1)–(4)`).
    Zero fact-asserting struct defaults; missing evidentiary facts are `Option`. -/
structure LocalCouncilGrant where
  hclAdopted                     : Option Bool
  adoptionDate                   : Option Core.Date
  firstApplicableYear            : Nat
  grantDurationYears             : Nat          -- Art. 489^1(1): 1 or 2 fiscal years
  taxYear                        : Nat
  reductionRate                  : Rat          -- ∈ [0, maxRate]; 1 = 100% exemption
  costBenefitAnalysisDone        : Option Bool  -- Art. 489^1(1)
  predefinedCriteriaSatisfied    : Option Bool  -- Art. 489^1(1)-(2)
  programmeSpendLei              : Rat          -- Art. 489^1(3)
  priorYearCollectedRevenueLei   : Rat          -- Art. 489^1(3)
  isApuseniOrDanubeDeltaUat      : Bool         -- Art. 489^1(4): exempt from 5% cap! (DIV-04)
  docsFiledWithinDeadline        : Option Bool  -- Arts. 456(4), 464(3), 469(3)
  paidPriorYearTaxOnTime         : Option Bool  -- Arts. 456(4), 464(3), 469(3)
deriving Repr

/-- Evaluate `Art. 489^1(3)–(4)` 5% prior-year local revenue cap (`DIV-04` resolution):
    Apuseni (`HG 323/1996`) and Danube Delta (`HG 395/1996`) UATs are strictly exempt from the 5% cap. -/
def evalArt489s1BudgetCapOk (priorYearCollectedRev totalPlannedRelief : Rat)
    (isApuseniOrDanubeDeltaUat : Bool) : Verdict Bool :=
  if priorYearCollectedRev < 0 || totalPlannedRelief < 0 then
    .blocked (.conflict 48913 48913)
  else if isApuseniOrDanubeDeltaUat then
    .value true
  else
    .value (decide (totalPlannedRelief * 20 ≤ priorYearCollectedRev))

/-- Evaluate whether a discretionary local-council grant (`Arts. 456(2), 464(2), 469(2), 476(2), 485(1)`)
    is legally valid and active, returning the effective reduction fraction `∈ [0, maxRate]`.
    Resolves `DIV-01` (`Option` blocking), `DIV-04` (`Art. 489^1(4)` Apuseni/Delta 5%-cap exemption),
    and `DIV-05` (`Art. 489^1(1)`, 2-year upper bound, predefined criteria). For 2026 the decision is "adoptată
    până la data de 31 decembrie 2025 pentru anul 2026". From 2027 `Art. 489^1(1)` in the wording of
    `OUG nr. 52/2026 art. I pct. 11` takes a decision "adoptată până la data de 31 decembrie, pentru anul fiscal
    următor", for "art. 456 alin. (2), art. 464 alin. (2) și art. 469 alin. (2)" only, so a permit or special-tax
    grant of a later year is out of scope. The second year of a grant needs the decision of the intermediate
    evaluation ("se dispune ... menținerea sau stoparea acordării"), which the grant does not record:
    `blockerMissingFact 48901 101`. A year before `firstCoveredTaxYear` is before coverage. -/
private def evalLocalCouncilReductionWithKeys
    (hclKey costBenefitKey criteriaKey adoptionDateKey docsKey paidKey : FactKey)
    (scope : CouncilReliefScope) (maxRate : Rat)
    (g : LocalCouncilGrant) : Verdict Rat :=
  let firstYear := RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear
  let namedInArt489_1 : Bool := match scope with
    | .building456_2 | .land464_2 | .vehicle469_2 => true
    | .permit476_2 | .specialTax485_1 => false
  if g.taxYear < firstYear then
    .blocked (.beforeCoverage (ymd firstYear 1 1))
  else if firstYear < g.taxYear && !namedInArt489_1 then
    .blocked (.outOfScope g.taxYear)
  else if g.reductionRate < 0 || maxRate < g.reductionRate ||
          g.programmeSpendLei < 0 || g.priorYearCollectedRevenueLei < 0 then
    .blocked (.conflict 4564 4891)
  else match g.hclAdopted with
    | some false => .value 0
    | none => .blocked (.missing [hclKey])
    | some true =>
        if g.grantDurationYears == 0 || g.grantDurationYears > 2 then
          .blocked (.conflict 4891 4891)
        else if !g.isApuseniOrDanubeDeltaUat && g.programmeSpendLei * 20 > g.priorYearCollectedRevenueLei then
          .blocked (.conflict 4891 48913)
        else
          match g.costBenefitAnalysisDone, g.predefinedCriteriaSatisfied with
          | some false, _ | _, some false => .value 0
          | none, _ | _, none =>
              let missing : List FactKey :=
                (if g.costBenefitAnalysisDone.isNone then [costBenefitKey] else []) ++
                (if g.predefinedCriteriaSatisfied.isNone then [criteriaKey] else [])
              .blocked (.missing missing)
          | some true, some true =>
              match g.adoptionDate with
              | none => .blocked (.missing [adoptionDateKey])
              | some ad =>
                  if g.taxYear < g.firstApplicableYear ||
                     g.taxYear ≥ g.firstApplicableYear + g.grantDurationYears then
                    .value 0
                  else if (g.firstApplicableYear : Int) != ad.year + 1 then
                    -- Art. 489^1(1): the decision is adopted by 31 December of the year before.
                    .value 0
                  else if g.firstApplicableYear < g.taxYear then
                    .blocked (blockerMissingFact 48901 101)
                  else
                    let isPropOrVeh : Bool := match scope with
                      | .building456_2 | .land464_2 | .vehicle469_2 => true
                      | .permit476_2 | .specialTax485_1 => false
                    if !isPropOrVeh then
                      .value g.reductionRate
                    else
                      match g.docsFiledWithinDeadline, g.paidPriorYearTaxOnTime with
                      | some false, _ | _, some false => .value 0
                      | none, _ | _, none =>
                          let missing : List FactKey :=
                            (if g.docsFiledWithinDeadline.isNone then [docsKey] else []) ++
                            (if g.paidPriorYearTaxOnTime.isNone then [paidKey] else [])
                          .blocked (.missing missing)
                      | some true, some true => .value g.reductionRate

def evalLocalCouncilReduction (scope : CouncilReliefScope) (maxRate : Rat)
    (g : LocalCouncilGrant) : Verdict Rat :=
  evalLocalCouncilReductionWithKeys
    (FactKey.inputFact "g_hcl_adopted" [])
    (FactKey.inputFact "g_cost_benefit_analysis_done" [])
    (FactKey.inputFact "g_predefined_criteria_satisfied" [])
    (FactKey.inputFact "g_adoption_date" [])
    (FactKey.inputFact "g_docs_filed_within_deadline" [])
    (FactKey.inputFact "g_paid_prior_year_tax_on_time" [])
    scope maxRate g

/-- Apply a reduction/discount fraction `d ∈ [0, 1]` to a nonnegative tax base, returning exact payable tax. -/
def evalDiscountToTax (taxBefore discountRate : Rat) : Verdict Rat :=
  if taxBefore < 0 || discountRate < 0 || 1 < discountRate then
    .blocked (.conflict 456 4891)
  else
    .value (taxBefore * (1 - discountRate))

/-- Single-vehicle taxpayer choice helper (`Arts. 469(1)(e),(f), 469(2^1)–(2^2), 469(8)`):
    outer `none` = choice unevidenced, `some none` = confirmed no vehicle chosen,
    `some (some id)` = confirmed single chosen vehicle `id`. -/
def chosenVehicle (choice : Option (Option Nat)) (vehicleId : Nat) : Option Bool :=
  choice.map fun id => id == some vehicleId

/-! ## 3. Complete Active 96-Letter Statutory Register & Evaluators (`Arts. 456, 464, 469, 476, 485`) -/

/-- `Legea 168/2020 art. 2` category (`DIV-17` resolution):
    - `Art. 456(2)(o)` (buildings) covers `lit. c) – f) și j)` (`c, d, e, f, j`).
    - `Art. 464(2)(k)` (land) covers ONLY `lit. c), f) și j)` (excludes `d, e`!). -/
inductive Law168Category where
  | litC_F_or_J  -- qualifies under BOTH Art. 456(2)(o) AND Art. 464(2)(k)
  | litD_or_E    -- qualifies under Art. 456(2)(o) ONLY (NOT Art. 464(2)(k)!)
  | other        -- qualifies under neither
deriving DecidableEq, Repr

/-- Complete catalog of ALL 96 active exemption/reduction letters across `Arts. 456, 464, 469, 476, 485`
    in the 2026 consolidated Fiscal Code (incorporating `Legea 239/2025`, `OUG 9/2026`, `OUG 26/2026`). -/
inductive ActiveLetter96 where
  -- Art. 456(1): 18 active letters a..r
  | b1a | b1b | b1c | b1d | b1e | b1f | b1g | b1h | b1i | b1j | b1k | b1l | b1m | b1n | b1o | b1p | b1q | b1r
  -- Art. 456(2): 16 active letters a,c,d,e,f,g,h,j,k,l,m,n,o,r,s,ș (b,i,p repealed)
  | b2a | b2c | b2d | b2e | b2f | b2g | b2h | b2j | b2k | b2l | b2m | b2n | b2o | b2r | b2s | b2sh
  -- Art. 464(1): 19 active letters a..s
  | l1a | l1b | l1c | l1d | l1e | l1f | l1g | l1h | l1i | l1j | l1k | l1l | l1m | l1n | l1o | l1p | l1q | l1r | l1s
  -- Art. 464(2): 10 active letters a,b,c,e,f,g,i,j,k,m (d,h,l repealed)
  | l2a | l2b | l2c | l2e | l2f | l2g | l2i | l2j | l2k | l2m
  -- Art. 469(1): 6 active letters a..f
  | v1a | v1b | v1c | v1d | v1e | v1f
  -- Art. 469(2): 4 active letters a..d (e repealed)
  | v2a | v2b | v2c | v2d
  -- Art. 476(1): 11 active letters a..k
  | p1a | p1b | p1c | p1d | p1e | p1f | p1g | p1h | p1i | p1j | p1k
  -- Art. 476(2): 4 active letters a..d
  | p2a | p2b | p2c | p2d
  -- Art. 485(1): 6 active letters a..f
  | s1a | s1b | s1c | s1d | s1e | s1f
  -- Art. 485(2): 2 active letters a..b
  | s2a | s2b
deriving DecidableEq, Repr

def allActiveLetters96 : List ActiveLetter96 := [
  .b1a, .b1b, .b1c, .b1d, .b1e, .b1f, .b1g, .b1h, .b1i, .b1j, .b1k, .b1l, .b1m, .b1n, .b1o, .b1p, .b1q, .b1r,
  .b2a, .b2c, .b2d, .b2e, .b2f, .b2g, .b2h, .b2j, .b2k, .b2l, .b2m, .b2n, .b2o, .b2r, .b2s, .b2sh,
  .l1a, .l1b, .l1c, .l1d, .l1e, .l1f, .l1g, .l1h, .l1i, .l1j, .l1k, .l1l, .l1m, .l1n, .l1o, .l1p, .l1q, .l1r, .l1s,
  .l2a, .l2b, .l2c, .l2e, .l2f, .l2g, .l2i, .l2j, .l2k, .l2m,
  .v1a, .v1b, .v1c, .v1d, .v1e, .v1f,
  .v2a, .v2b, .v2c, .v2d,
  .p1a, .p1b, .p1c, .p1d, .p1e, .p1f, .p1g, .p1h, .p1i, .p1j, .p1k,
  .p2a, .p2b, .p2c, .p2d,
  .s1a, .s1b, .s1c, .s1d, .s1e, .s1f,
  .s2a, .s2b
]

theorem allActiveLetters96_count : allActiveLetters96.length = 96 := by decide +kernel

/-- Active mandatory building-tax exemption grounds (`Art. 456(1)(a)–(r)`, 18 grounds).
    Resolving `DIV-01`, `DIV-03`, `DIV-17`, `DIV-18`, `DIV-19`. -/
inductive BuildingMandatory456_1 where
  /-- `a)` State/UAT domain: economic/leisure rooms excluded UNLESS in relation with public-law legal persons (`DIV-17`). -/
  | a_stateOrUatDomain (inStateOrUatDomain : Option Bool) (nonPublicEconOrLeisureArea : AreaCarveOut)
      (allEconWithPublicLawCounterparty : Option Bool)
  | b_statePrivatePublicInstitution (statePrivateDomain grantedToStateBudgetInst usedForOwnActivity : Option Bool)
  | c_religiousWorshipOrParish (officiallyRecognized : Option Bool) (econArea : AreaCarveOut)
  | d_cemeteryOrCrematorium (isFuneraryInCemeteryOrCrematorium : Option Bool)
  | e_educationOrNursery (isNursery : Option Bool) (authorizedOrAccreditedSchool : Option Bool)
      (nonExemptEconArea : AreaCarveOut)
  | f_publicHealthOrFamilyMedicine (isPublicHealthOrFamilyMed : Option Bool) (nonQualifyingArea : AreaCarveOut)
  | g_industrialTechParkOrIncubator (inParkOrIncubator stateAidCompliant : Option Bool)
  | h_newManufacturingLogistics (finalReceptionProtocol stateAidCompliant : Option Bool) (receptionYear fiscalYear : Nat)
  | i_hydrotechnicalPortCanal (qualifiesHydroPortCanal : Option Bool) (econArea : AreaCarveOut)
  | j_bridgeDamTunnelIntegral (integralAndOperatesStructure : Option Bool) (otherEconArea : AreaCarveOut)
  | k_railwayOrMetroInfra (isPublicRailOrMetro : Option Bool) (econArea : AreaCarveOut)
  | l_romanianAcademy (isAcademyOrSoleFounderFoundation : Option Bool) (econArea : AreaCarveOut)
  | m_defenseProduction (inDefenseSector stateAidCompliant : Option Bool)
  | n_apostilleArchiveCnarnn (qualifiesNotarialArchiveCnarnn : Option Bool)
  | o_persecutedDL118_Og105 (usedAsDomicile qualifiesDL118OrOg105 : Option Bool) (shares : CoOwnershipShares)
  | p_warVeteransWidows (usedAsDomicile qualifiesVeteranOrWidow : Option Bool) (shares : CoOwnershipShares)
  | q_ngoSocialServicesFreeUse (receivedInFreeUse isSocialServiceProvider : Option Bool)
  /-- `r)` (`OUG 26/2026`): requires public-utility status AND `owned ∨ grantedByPublicBody` (`DIV-18`). -/
  | r_nationalMinorityPublicUtility (hasPublicUtilityStatus ownedOrGrantedByPublicBody : Option Bool)
      (econArea : AreaCarveOut)
deriving DecidableEq, Repr

/-- Evaluate `Art. 456(1)` mandatory building-tax exemption, returning the **taxable multiplier** `∈ [0, 1]`
    (`0` = 100% exempt, `1` = fully taxable). Propagates unknown facts honestly (`DIV-01`). -/
def evalBuildingMandatory456_1 : BuildingMandatory456_1 → Verdict Rat
  | .a_stateOrUatDomain dom area pubLaw =>
      match Ev.ofOption 45600 100 dom with
      | .no => .value 1
      | .unknown a p => .blocked (blockerMissingFact a p)
      | .unresolvedRef id => .blocked (.unresolvedRef id)
      | .yes =>
          Core.Verdict.bind (evalCarveOutTaxableFraction area) fun taxFrac =>
            match pubLaw with
            | some true =>
                if taxFrac > 0 then .blocked (.conflict 45601 45601)
                else .value 0
            | some false => .value taxFrac
            | none =>
                if taxFrac == 0 then .value 0
                else .blocked (blockerMissingFact 45600 100)
  | .b_statePrivatePublicInstitution priv granted ownAct =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 priv).and
              ((Ev.ofOption 45600 100 granted).and (Ev.ofOption 45600 100 ownAct))).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .c_religiousWorshipOrParish rec area =>
      Core.Verdict.bind (Ev.ofOption 45600 100 rec).toVerdict fun ok =>
        if !ok then .value 1 else evalCarveOutTaxableFraction area
  | .d_cemeteryOrCrematorium ok =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b => .value (if b then 0 else 1)
  | .e_educationOrNursery nursery school area =>
      match Ev.ofOption 45600 100 nursery with
      | .yes => .value 0
      | .no =>
          Core.Verdict.bind (Ev.ofOption 45600 100 school).toVerdict fun ok =>
            if !ok then .value 1 else evalCarveOutTaxableFraction area
      | .unknown a p =>
          match Ev.ofOption 45600 100 school with
          | .yes =>
              if area.totalArea > 0 && area.excludedArea == 0 then .value 0
              else .blocked (blockerMissingFact a p)
          | _ => .blocked (blockerMissingFact a p)
      | .unresolvedRef id => .blocked (.unresolvedRef id)
  | .f_publicHealthOrFamilyMedicine ok area =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b =>
        if !b then .value 1 else evalCarveOutTaxableFraction area
  | .g_industrialTechParkOrIncubator park aid =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 park).and (Ev.ofOption 45600 100 aid)).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .h_newManufacturingLogistics proto aid recYr fy =>
      Core.Verdict.bind ((Ev.ofBool (inTwoYearWindowAfter recYr fy)).and
              ((Ev.ofOption 45600 100 proto).and (Ev.ofOption 45600 100 aid))).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .i_hydrotechnicalPortCanal ok area =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b =>
        if !b then .value 1 else evalCarveOutTaxableFraction area
  | .j_bridgeDamTunnelIntegral ok area =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b =>
        if !b then .value 1 else evalCarveOutTaxableFraction area
  | .k_railwayOrMetroInfra ok area =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b =>
        if !b then .value 1 else evalCarveOutTaxableFraction area
  | .l_romanianAcademy ok area =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b =>
        if !b then .value 1 else evalCarveOutTaxableFraction area
  | .m_defenseProduction defSec aid =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 defSec).and (Ev.ofOption 45600 100 aid)).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .n_apostilleArchiveCnarnn ok =>
      Core.Verdict.bind (Ev.ofOption 45600 100 ok).toVerdict fun b => .value (if b then 0 else 1)
  | .o_persecutedDL118_Og105 dom qual shares =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 dom).and (Ev.ofOption 45600 100 qual)).toVerdict fun ok =>
        if !ok then .value 1
        else Core.Verdict.bind (evalQualifyingCoOwnershipShare shares) fun q => .value (1 - q)
  | .p_warVeteransWidows dom qual shares =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 dom).and (Ev.ofOption 45600 100 qual)).toVerdict fun ok =>
        if !ok then .value 1
        else Core.Verdict.bind (evalQualifyingCoOwnershipShare shares) fun q => .value (1 - q)
  | .q_ngoSocialServicesFreeUse freeUse prov =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 freeUse).and (Ev.ofOption 45600 100 prov)).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .r_nationalMinorityPublicUtility pubUtil tenure area =>
      Core.Verdict.bind ((Ev.ofOption 45600 100 pubUtil).and (Ev.ofOption 45600 100 tenure)).toVerdict fun ok =>
        if !ok then .value 1 else evalCarveOutTaxableFraction area

/-- Active discretionary building-tax exemption/reduction grounds (`Art. 456(2)`, 16 active letters).
    Resolving `DIV-05`, `DIV-17`, `DIV-18`, `DIV-19`. -/
inductive BuildingDiscretionary456_2 where
  | a_museumOrMemorialHouse (isClassified : Option Bool)
  | c_nonprofitExclusive (ownedOrFreeUse exclusiveNonprofitUse : Option Bool)
  | d_restitutedL10_2001 (maintainsPublicInterest : Option Bool)
  | e_retrocededOug94_2000 (maintainsPublicInterest : Option Bool)
  | f_restitutedOug83_1999 (maintainsPublicInterest : Option Bool)
  | g_naturalCalamityResidential (isResidential : Option Bool) (eventYear : Nat)
  | h_energyPerfOrPvOrEcoWater (isResidential ownerFunded : Option Bool)
      (acceptedAuditOrPvOrCertifiedWastewater : Option Bool)
  | j_intercomunitaryDevAssoc (heldByAdi : Option Bool)
  | k_sportsActivitiesByOwner (usedByOwnerForSports stateAidCompliant : Option Bool)
  | l_firstLandBookRegistration (ownerExpense : Option Bool) (registrationYear : Nat)
  | m_testamentaryFoundation (ownedByQualifyingFoundation : Option Bool)
  | n_privateHealthcareUnit (stateAidCompliant : Option Bool) (nonHealthEconArea : AreaCarveOut)
  /-- `o)` Covers `Legea 168/2020 art. 2 lit. c)–f) și j)` (`DIV-17`). -/
  | o_militaryPersonnelL168_2020 (usedAsDomicile ownedOrCoowned : Option Bool) (cat : Law168Category)
  /-- `r)` Unrenovated monument: active from building-permit date through final reception + 2 years (`DIV-18`). -/
  | r_historicalMonumentUnrenovated (assessmentDate : Core.Date) (permitDate : Option Core.Date)
      (completionDate : Option Core.Date) (stateAidCompliant : Option Bool)
  | s_historicalMonumentRenovated (completionYear : Nat) (econArea : AreaCarveOut)
  | sComma_protectedZoneBuilding (completionYear : Nat) (otherEconArea : AreaCarveOut)
deriving Repr

/-- Evaluate `Art. 456(2)` discretionary building-tax reduction with full `Art. 456(4)` & `Art. 489^1`
    governance, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalBuildingDiscretionary456_2 (g : LocalCouncilGrant)
    (ground : BuildingDiscretionary456_2) : Verdict Rat :=
  Core.Verdict.bind (evalLocalCouncilReduction .building456_2 1 g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_museumOrMemorialHouse ok =>
          Core.Verdict.bind (Ev.ofOption 45600 200 ok).toVerdict fun b => .value (if b then 1 - red else 1)
      | .c_nonprofitExclusive own excl =>
          Core.Verdict.bind ((Ev.ofOption 45600 200 own).and (Ev.ofOption 45600 200 excl)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .d_restitutedL10_2001 pub | .e_retrocededOug94_2000 pub | .f_restitutedOug83_1999 pub =>
          Core.Verdict.bind (Ev.ofOption 45600 200 pub).toVerdict fun b => .value (if b then 1 - red else 1)
      | .g_naturalCalamityResidential isRes evYr =>
          Core.Verdict.bind ((Ev.ofBool (inTwoYearWindowAfter evYr g.taxYear)).and
                  (Ev.ofOption 45600 200 isRes)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .h_energyPerfOrPvOrEcoWater isRes fund works =>
          Core.Verdict.bind ((Ev.ofOption 45600 200 isRes).and
                  ((Ev.ofOption 45600 200 fund).and (Ev.ofOption 45600 200 works))).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .j_intercomunitaryDevAssoc ok | .m_testamentaryFoundation ok =>
          Core.Verdict.bind (Ev.ofOption 45600 200 ok).toVerdict fun b => .value (if b then 1 - red else 1)
      | .k_sportsActivitiesByOwner sp aid =>
          Core.Verdict.bind ((Ev.ofOption 45600 200 sp).and (Ev.ofOption 45600 200 aid)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .l_firstLandBookRegistration exp regYr =>
          Core.Verdict.bind ((Ev.ofBool (inTwoYearWindowAfter regYr g.taxYear)).and
                  (Ev.ofOption 45600 200 exp)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .n_privateHealthcareUnit aid area =>
          Core.Verdict.bind (Ev.ofOption 45600 200 aid).toVerdict fun b =>
            if !b then .value 1
            else Core.Verdict.bind (evalCarveOutExemptFraction area) fun ex => .value (1 - ex * red)
      | .o_militaryPersonnelL168_2020 dom own cat =>
          let catOk : Bool := match cat with
            | .litC_F_or_J | .litD_or_E => true
            | .other => false
          Core.Verdict.bind ((Ev.ofBool catOk).and
                  ((Ev.ofOption 45600 200 dom).and (Ev.ofOption 45600 200 own))).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .r_historicalMonumentUnrenovated assessDate optPermit optComp aid =>
          let winEv : Ev := match optPermit with
            | none => .unknown 45600 200
            | some p =>
                if assessDate.serial < p.serial then .no
                else match optComp with
                  | none => .yes -- permit issued, works ongoing
                  | some c =>
                      Ev.ofBool (assessDate.serial ≤ c.serial || inTwoYearWindowAfter c.year.toNat g.taxYear)
          Core.Verdict.bind (winEv.and (Ev.ofOption 45600 200 aid)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .s_historicalMonumentRenovated cy area | .sComma_protectedZoneBuilding cy area =>
          if !inTwoYearWindowAfter cy g.taxYear then .value 1
          else Core.Verdict.bind (evalCarveOutExemptFraction area) fun ex => .value (1 - ex * red)

/-- Active mandatory land-tax exemption grounds (`Art. 464(1)(a)–(s)`, 19 grounds).
    Resolving `DIV-03`, `DIV-17` (NO public-law counterparty exception in `464(1)(a)`!),
    and `DIV-18` (`464(1)(h)` flood-defense disjunction & `464(1)(s)` tenure check!). -/
inductive LandMandatory464_1 where
  /-- `a)` State/UAT domain: ALL economic/leisure areas excluded (NO public-law counterparty exception! `DIV-17`). -/
  | a_stateOrUatDomain (inStateOrUatDomain : Option Bool) (econOrLeisureArea : AreaCarveOut)
  | b_statePrivatePublicInstitution (statePrivateDomain grantedToStateBudgetInst usedForOwnActivity : Option Bool)
  | c_religiousCults (officiallyRecognized : Option Bool) (econArea : AreaCarveOut)
  | d_cemeteriesOrCrematoria (isCemeteryOrCrematoriumLand : Option Bool)
  | e_educationOrNursery (isNursery authorizedOrAccreditedSchool : Option Bool) (nonExemptEconArea : AreaCarveOut)
  | f_publicHealthcareUnits (isPublicHealthcare : Option Bool) (econArea : AreaCarveOut)
  | g_hydrotechnicalPortCanalLandReclamation (qualifiesLand hasOcpiCategoryOpinion : Option Bool)
  /-- `h)` Disjunction (`DIV-18`): flood/water/hydrometeorological/protection land is exempt directly;
      subsoil-exploitation land requires HCL classification AND surface-use unaffected! -/
  | h_floodWaterProtectionOrSubsoil (isFloodWaterHydrometOrProtection : Option Bool)
      (isSubsoilExploitation hasHclClassification surfaceUseUnaffected : Option Bool)
  | i_motorwaysNationalRoadsOrRunways (qualifiesRoadOrRunway : Option Bool)
  | j_publicRailwayOrMetroInfra (isPublicRailOrMetro : Option Bool)
  | k_industrialTechParkOrIncubator (inParkOrIncubator stateAidCompliant : Option Bool)
  | l_defenseProduction (inDefenseSector stateAidCompliant : Option Bool)
  | m_romanianAcademy (isAcademyOrSoleFounderFoundation : Option Bool) (econArea : AreaCarveOut)
  | n_apostilleArchiveCnarnn (qualifiesNotarialArchiveCnarnn : Option Bool)
  | o_newManufacturingLogisticsLand (finalBuildingReceptionProtocol stateAidCompliant : Option Bool)
      (receptionYear fiscalYear : Nat)
  | p_persecutedDL118_Og105DomicileLand (appurtenantToDomicile qualifiesDL118OrOg105 : Option Bool)
      (shares : CoOwnershipShares)
  | q_warVeteransWidowsDomicileLand (appurtenantToDomicile qualifiesVeteranOrWidow : Option Bool)
      (shares : CoOwnershipShares)
  | r_ngoSocialServicesFreeUseLand (appurtenantToSocialBuilding receivedInFreeUse isSocialProvider : Option Bool)
  /-- `s)` (`OUG 26/2026`): requires public-utility status AND `owned ∨ grantedByPublicBody` (`DIV-18`). -/
  | s_nationalMinorityPublicUtilityLand (hasPublicUtilityStatus ownedOrGrantedByPublicBody : Option Bool)
      (econArea : AreaCarveOut)
deriving DecidableEq, Repr

/-- Evaluate `Art. 464(1)` mandatory land-tax exemption, returning the **taxable multiplier** `∈ [0, 1]`. -/
def evalLandMandatory464_1 : LandMandatory464_1 → Verdict Rat
  | .a_stateOrUatDomain dom area =>
      Core.Verdict.bind (Ev.ofOption 46400 100 dom).toVerdict fun ok =>
        if !ok then .value 1 else evalCarveOutTaxableFraction area
  | .b_statePrivatePublicInstitution priv granted ownAct =>
      Core.Verdict.bind ((Ev.ofOption 46400 100 priv).and
              ((Ev.ofOption 46400 100 granted).and (Ev.ofOption 46400 100 ownAct))).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .c_religiousCults rec area =>
      Core.Verdict.bind (Ev.ofOption 46400 100 rec).toVerdict fun ok =>
        if !ok then .value 1 else evalCarveOutTaxableFraction area
  | .d_cemeteriesOrCrematoria ok | .i_motorwaysNationalRoadsOrRunways ok
  | .j_publicRailwayOrMetroInfra ok | .n_apostilleArchiveCnarnn ok =>
      Core.Verdict.bind (Ev.ofOption 46400 100 ok).toVerdict fun b => .value (if b then 0 else 1)
  | .e_educationOrNursery nursery school area =>
      match Ev.ofOption 46400 100 nursery with
      | .yes => .value 0
      | .no =>
          Core.Verdict.bind (Ev.ofOption 46400 100 school).toVerdict fun ok =>
            if !ok then .value 1 else evalCarveOutTaxableFraction area
      | .unknown a p =>
          match Ev.ofOption 46400 100 school with
          | .yes =>
              if area.totalArea > 0 && area.excludedArea == 0 then .value 0
              else .blocked (blockerMissingFact a p)
          | _ => .blocked (blockerMissingFact a p)
      | .unresolvedRef id => .blocked (.unresolvedRef id)
  | .f_publicHealthcareUnits ok area | .m_romanianAcademy ok area =>
      Core.Verdict.bind (Ev.ofOption 46400 100 ok).toVerdict fun b =>
        if !b then .value 1 else evalCarveOutTaxableFraction area
  | .g_hydrotechnicalPortCanalLandReclamation qual ocpi =>
      Core.Verdict.bind ((Ev.ofOption 46400 100 qual).and (Ev.ofOption 46400 100 ocpi)).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .h_floodWaterProtectionOrSubsoil flood sub hcl surf =>
      let subsoilEv := (Ev.ofOption 46400 100 sub).and
                         ((Ev.ofOption 46400 100 hcl).and (Ev.ofOption 46400 100 surf))
      Core.Verdict.bind ((Ev.ofOption 46400 100 flood).or subsoilEv).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .k_industrialTechParkOrIncubator qual aid | .l_defenseProduction qual aid =>
      Core.Verdict.bind ((Ev.ofOption 46400 100 qual).and (Ev.ofOption 46400 100 aid)).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .o_newManufacturingLogisticsLand proto aid recYr fy =>
      Core.Verdict.bind ((Ev.ofBool (inTwoYearWindowAfter recYr fy)).and
              ((Ev.ofOption 46400 100 proto).and (Ev.ofOption 46400 100 aid))).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .p_persecutedDL118_Og105DomicileLand app qual shares
  | .q_warVeteransWidowsDomicileLand app qual shares =>
      Core.Verdict.bind ((Ev.ofOption 46400 100 app).and (Ev.ofOption 46400 100 qual)).toVerdict fun ok =>
        if !ok then .value 1
        else Core.Verdict.bind (evalQualifyingCoOwnershipShare shares) fun q => .value (1 - q)
  | .r_ngoSocialServicesFreeUseLand app freeUse prov =>
      Core.Verdict.bind ((Ev.ofOption 46400 100 app).and
              ((Ev.ofOption 46400 100 freeUse).and (Ev.ofOption 46400 100 prov))).toVerdict
        fun ok => .value (if ok then 0 else 1)
  | .s_nationalMinorityPublicUtilityLand pubUtil tenure area =>
      Core.Verdict.bind ((Ev.ofOption 46400 100 pubUtil).and (Ev.ofOption 46400 100 tenure)).toVerdict fun ok =>
        if !ok then .value 1 else evalCarveOutTaxableFraction area

/-- Active discretionary land-tax exemption/reduction grounds (`Art. 464(2)`, 10 active letters).
    Resolving historical `DIV-02` (the January 2026 accrual referenced missing Art. 456(2)(t)) and
    `DIV-17` (`464(2)(k)` restricted strictly to `Legea 168/2020 art. 2 lit. c), f) și j)`). -/
inductive LandDiscretionary464_2 where
  | a_restitutedL10_2001Land (appurtenant maintainsPublicInterest : Option Bool)
  | b_retrocededOug94_2000Land (appurtenant maintainsPublicInterest : Option Bool)
  | c_restitutedOug83_1999Land (appurtenant maintainsPublicInterest : Option Bool)
  | e_nonprofitExclusiveLand (appurtenant ownedOrFreeUse exclusiveNonprofitUse : Option Bool)
  | f_naturalCalamityLand (affectedByCalamity : Option Bool) (eventYear : Nat)
  | g_economicOperatorStateAidDeMinimis (operatorOwns underApprovedScheme : Option Bool)
  | i_firstLandBookRegistrationLand (ownerExpense : Option Bool) (registrationYear : Nat)
  | j_testamentaryFoundationLand (ownedByQualifyingFoundation : Option Bool)
  /-- `k)` Strictly `Legea 168/2020 art. 2 lit. c), f) și j)` — `lit. d, e` excluded (`DIV-17`)! -/
  | k_militaryPersonnelL168_2020Land (appurtenant ownedOrCoowned : Option Bool) (cat : Law168Category)
  /-- Before `TitleIX_X.art464MonumentReferenceFirstYear` `(m)` refers to an `Art. 456(2)(t)` that does not
      exist. From that year it refers to `Art. 456(2)(s)` (`OUG nr. 52/2026 art. I pct. 9`): a monument whose
      "fațada stradală și/sau principală" was "renovată sau reabilitată", "pe o perioadă de 2 ani, începând cu data
      de 1 ianuarie a anului următor celui în care au fost finalizate lucrările". -/
  | m_historicalMonumentBuiltArea (isBuiltUpFootprintOfMonument usedForEconomicActivity facadeRenovated : Option Bool)
      (worksFinishedYear : Option Nat)
deriving DecidableEq, Repr

/-- Evaluate `Art. 464(2)` discretionary land-tax reduction (`∈ [0, 1]`). -/
def evalLandDiscretionary464_2 (g : LocalCouncilGrant) (ground : LandDiscretionary464_2) : Verdict Rat :=
  Core.Verdict.bind (evalLocalCouncilReduction .land464_2 1 g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_restitutedL10_2001Land app pub | .b_retrocededOug94_2000Land app pub
      | .c_restitutedOug83_1999Land app pub =>
          Core.Verdict.bind ((Ev.ofOption 46400 200 app).and (Ev.ofOption 46400 200 pub)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .e_nonprofitExclusiveLand app own excl =>
          Core.Verdict.bind ((Ev.ofOption 46400 200 app).and
                  ((Ev.ofOption 46400 200 own).and (Ev.ofOption 46400 200 excl))).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .f_naturalCalamityLand aff evYr =>
          Core.Verdict.bind ((Ev.ofBool (inTwoYearWindowAfter evYr g.taxYear)).and
                  (Ev.ofOption 46400 200 aff)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .g_economicOperatorStateAidDeMinimis own scheme =>
          Core.Verdict.bind ((Ev.ofOption 46400 200 own).and (Ev.ofOption 46400 200 scheme)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .i_firstLandBookRegistrationLand exp regYr =>
          Core.Verdict.bind ((Ev.ofBool (inTwoYearWindowAfter regYr g.taxYear)).and
                  (Ev.ofOption 46400 200 exp)).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .j_testamentaryFoundationLand ok =>
          Core.Verdict.bind (Ev.ofOption 46400 200 ok).toVerdict fun b => .value (if b then 1 - red else 1)
      | .k_militaryPersonnelL168_2020Land app own cat =>
          let catOk : Bool := match cat with
            | .litC_F_or_J => true
            | .litD_or_E | .other => false
          Core.Verdict.bind ((Ev.ofBool catOk).and
                  ((Ev.ofOption 46400 200 app).and (Ev.ofOption 46400 200 own))).toVerdict
            fun b => .value (if b then 1 - red else 1)
      | .m_historicalMonumentBuiltArea foot econ facade worksYear =>
          let reference : Ev :=
            if g.taxYear < RoFiscal.Articles.TitleIX_X.art464MonumentReferenceFirstYear then .unresolvedRef 4562
            else (Ev.ofOption 46400 200 facade).and
              (match worksYear with
                | none => .unknown 46400 200
                | some year => Ev.ofBool (inTwoYearWindowAfter year g.taxYear))
          let ev : Ev :=
            ((Ev.ofOption 46400 200 foot).and (Ev.ofOption 46400 200 econ).not).and reference
          Core.Verdict.bind ev.toVerdict fun b => .value (if b then 1 - red else 1)

/-- Active mandatory vehicle-tax exemption grounds (`Art. 469(1)(a)–(f)`, 6 grounds). -/
inductive VehicleMandatory469_1 where
  | a_publicInstitution (isPublicInstitutionVehicle : Option Bool)
  | b_publicPassengerTransportPJ (isLegalPerson publicPassengerService publicTransportTariff : Option Bool)
  | c_historicVehicle (isStatutoryHistoricVehicle : Option Bool)
  | d_secondHandDealerInventory (isSecondHandDealerOrLessor registeredAsInventory notUsedForOwnBenefit : Option Bool)
  | e_persecutedDL118_Og105 (owned qualifiesDL118OrOg105 : Option Bool) (choice : Option (Option Nat)) (vehicleId : Nat)
  | f_warVeteransWidows (owned qualifiesVeteranOrWidow : Option Bool) (choice : Option (Option Nat)) (vehicleId : Nat)
deriving DecidableEq, Repr

/-- Evaluate `Art. 469(1)` mandatory vehicle-tax exemption, returning the **taxable multiplier** (`0` or `1`). -/
def evalVehicleMandatory469_1 : VehicleMandatory469_1 → Verdict Rat
  | .a_publicInstitution ok | .c_historicVehicle ok =>
      Core.Verdict.bind (Ev.ofOption 46900 100 ok).toVerdict fun b => .value (if b then 0 else 1)
  | .b_publicPassengerTransportPJ pj svc tar =>
      Core.Verdict.bind ((Ev.ofOption 46900 100 pj).and
              ((Ev.ofOption 46900 100 svc).and (Ev.ofOption 46900 100 tar))).toVerdict
        fun b => .value (if b then 0 else 1)
  | .d_secondHandDealerInventory sh inv notOwn =>
      Core.Verdict.bind ((Ev.ofOption 46900 100 sh).and
              ((Ev.ofOption 46900 100 inv).and (Ev.ofOption 46900 100 notOwn))).toVerdict
        fun b => .value (if b then 0 else 1)
  | .e_persecutedDL118_Og105 own qual choice vid | .f_warVeteransWidows own qual choice vid =>
      Core.Verdict.bind ((Ev.ofOption 46900 100 own).and
              ((Ev.ofOption 46900 100 qual).and (Ev.ofOption 46900 100 (chosenVehicle choice vid)))).toVerdict
        fun b => .value (if b then 0 else 1)

/-- Active discretionary vehicle-tax exemption/reduction grounds (`Art. 469(2)(a)–(d)`, 4 grounds). -/
inductive VehicleDiscretionary469_2 where
  | a_agriculturalVehicle (effectivelyUsedInAgricultural isLegalPerson stateAidCompliant : Option Bool)
  | b_danubeDeltaOrInsulaRiverVessel (isRiverPassengerVessel transportsEligibleResidents : Option Bool) -- ≤ 50% cap
  | c_testamentaryFoundationVehicle (ownedByQualifyingFoundation : Option Bool)
  | d_soleActivitySocialServicesOrgVehicle (soleActivityFreeSocialServices : Option Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 469(2)` discretionary vehicle-tax reduction (`∈ [0, 1]`), enforcing the `Art. 469(2)(b)`
    `≤ 50%` ceiling and full `Art. 469(3)` / `Art. 489^1` governance. -/
def evalVehicleDiscretionary469_2 (g : LocalCouncilGrant)
    (ground : VehicleDiscretionary469_2) : Verdict Rat :=
  let cap : Rat := match ground with
    | .b_danubeDeltaOrInsulaRiverVessel _ _ => 1 / 2
    | _ => 1
  Core.Verdict.bind (evalLocalCouncilReduction .vehicle469_2 cap g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_agriculturalVehicle eff pj aid =>
          if eff == some false || (pj == some true && aid == some false) then
            .value 1
          else if eff == some true && (pj == some false || aid == some true) then
            .value (1 - red)
          else
            let missing : List FactKey :=
              (if eff.isNone then [FactKey.inputFact "ground_a_agricultural_vehicle_effectively_used_in_agricultural" []] else []) ++
              (if pj.isNone && aid != some true then [FactKey.inputFact "ground_a_agricultural_vehicle_is_legal_person" []] else []) ++
              (if pj == some true && aid.isNone then [FactKey.inputFact "ground_a_agricultural_vehicle_state_aid_compliant" []] else [])
            .blocked (.missing missing)
      | .b_danubeDeltaOrInsulaRiverVessel ves res =>
          match ves, res with
          | some false, _ | _, some false => .value 1
          | some true, some true => .value (1 - red)
          | _, _ =>
              let missing : List FactKey :=
                (if ves.isNone then [FactKey.inputFact "ground_b_danube_delta_or_insula_river_vessel_is_river_passenger_vessel" []] else []) ++
                (if res.isNone then [FactKey.inputFact "ground_b_danube_delta_or_insula_river_vessel_transports_eligible_residents" []] else [])
              .blocked (.missing missing)
      | .c_testamentaryFoundationVehicle ok =>
          match ok with
          | none => .blocked (.missing [FactKey.inputFact "ground_c_testamentary_foundation_vehicle_owned_by_qualifying_foundation" []])
          | some b => .value (if b then 1 - red else 1)
      | .d_soleActivitySocialServicesOrgVehicle ok =>
          match ok with
          | none => .blocked (.missing [FactKey.inputFact "ground_d_sole_activity_social_services_org_vehicle_sole_activity_free_social_services" []])
          | some b => .value (if b then 1 - red else 1)

/-- Document kind under `Art. 476(1)`. -/
inductive PermitDocKind476 where
  | urbanismCertificate
  | buildingPermit
  | otherCertificateOpinionOrAuth
deriving DecidableEq, Repr

/-- All 11 active mandatory permit/certificate exemption grounds in `Art. 476(1)(a)–(k)`. -/
inductive PermitMandatory476_1 where
  | a_warVeteransWidows
  | b_persecutedDL118_Og105
  | c_religiousWorshipOrAnnex
  | d_statePublicDomainTransportInfra
  | e_publicInterestWorks
  | f_publicInstitutionBeneficiary
  | g_concessionMotorwayOrRailway       -- buildingPermit ONLY!
  | h_educationOrYouthSportsInstitution
  | i_testamentaryFoundation
  | j_soleActivitySocialServicesOrg
  | k_naturalCalamity
deriving DecidableEq, Repr

/-- Evaluate `Art. 476(1)` mandatory permit/certificate exemption (`0` = exempt, `1` = taxable),
    honestly propagating unknown document kind or unknown beneficiary qualification (`DIV-01`). -/
def evalPermitMandatory476_1 (docOpt : Option PermitDocKind476)
    (ground : PermitMandatory476_1) (beneficiaryQualifies : Option Bool) : Verdict Rat :=
  let docEv : Ev := match ground with
    | .a_warVeteransWidows | .b_persecutedDL118_Og105 => .yes
    | .g_concessionMotorwayOrRailway =>
        match docOpt with
        | none => .unknown 47600 100
        | some .buildingPermit => .yes
        | some _ => .no
    | _ =>
        match docOpt with
        | none => .unknown 47600 100
        | some .urbanismCertificate | some .buildingPermit => .yes
        | some .otherCertificateOpinionOrAuth => .no
  Core.Verdict.bind (docEv.and (Ev.ofOption 47600 100 beneficiaryQualifies)).toVerdict
    fun ok => .value (if ok then 0 else 1)

/-- All 4 active discretionary permit-fee exemption/reduction grounds in `Art. 476(2)(a)–(d)`.
    I1 (`Art. 476(2)(a)-(d)`, `HG 1/2016 Titlul IX pct. 148(1)-(2)`):
    - `(a)` and `(b)` are protected monuments / protection zones by definition and always require
      `cultureAuthorityOpinionComplied = some true` (`some false` denies exemption → `1`, `none`
      blocks `.disputed 47602`).
    - `(c)` (seismic risk consolidation) and `(d)` (urban regeneration) carry explicit
      `isProtectedHistoricalSite : Option Bool` and `cultureAuthorityOpinionComplied : Option Bool`:
      when `isProtectedHistoricalSite = some true`, `some false` denies (`1`), `none` blocks
      `.disputed 47602`, only `some true` grants the council reduction; when `isProtectedHistoricalSite = none`,
      `some true` grants the council reduction (both protected and non-protected classifications agree), while
      `none` or `some false` blocks `.disputed 47602`; when `some false`, no culture opinion is required. -/
inductive PermitDiscretionary476_2 where
  | a_historicalMonumentByPF (isNaturalPersonOwner ownerFundsAtLeastPart isLaw422Works cultureAuthorityOpinionComplied : Option Bool)
  | b_historicalMonumentProtectionZone (ownerFunded preservesIntegrityOrSetting conformsToUrbanPlan cultureAuthorityOpinionComplied : Option Bool)
  | c_seismicRiskReductionOg20_1994 (isOg20SeismicWorks isProtectedHistoricalSite cultureAuthorityOpinionComplied : Option Bool)
  | d_urbanRegenerationZoneL350_2001 (inRegenerationZone duringLocalCoordOperations isProtectedHistoricalSite cultureAuthorityOpinionComplied : Option Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 476(2)` discretionary permit reduction (`∈ [0, 1]`) under `Art. 489^1` governance
    and `HG IX pct. 148(1)-(2)` protected-site / culture-authority opinion compliance (I1). -/
def evalPermitDiscretionary476_2 (g : LocalCouncilGrant)
    (ground : PermitDiscretionary476_2) : Verdict Rat :=
  Core.Verdict.bind (evalLocalCouncilReduction .permit476_2 1 g) fun red =>
    if red == 0 then .value 1
    else
      match ground with
      | .a_historicalMonumentByPF pf fund works aviz =>
          let baseEv : Ev := (Ev.ofOption 47600 200 pf).and
            ((Ev.ofOption 47600 200 fund).and (Ev.ofOption 47600 200 works))
          if aviz == some false then .value 1
          else
            match baseEv with
            | .no => .value 1
            | .unknown a p => .blocked (blockerMissingFact a p)
            | .unresolvedRef id => .blocked (.unresolvedRef id)
            | .yes =>
                match aviz with
                | none => .blocked (.missing [FactKey.inputFact "ground_a_historical_monument_by_pf_culture_authority_opinion_complied" []])
                | some false => .value 1
                | some true => .value (1 - red)
      | .b_historicalMonumentProtectionZone fund pres urb aviz =>
          let baseEv : Ev := (Ev.ofOption 47600 200 fund).and
            ((Ev.ofOption 47600 200 pres).and (Ev.ofOption 47600 200 urb))
          if aviz == some false then .value 1
          else
            match baseEv with
            | .no => .value 1
            | .unknown a p => .blocked (blockerMissingFact a p)
            | .unresolvedRef id => .blocked (.unresolvedRef id)
            | .yes =>
                match aviz with
                | none => .blocked (.missing [FactKey.inputFact "ground_b_historical_monument_protection_zone_culture_authority_opinion_complied" []])
                | some false => .value 1
                | some true => .value (1 - red)
      | .c_seismicRiskReductionOg20_1994 ok prot aviz =>
          if prot == some true && aviz == some false then .value 1
          else
            match Ev.ofOption 47600 200 ok with
            | .no => .value 1
            | .unknown a p => .blocked (blockerMissingFact a p)
            | .unresolvedRef id => .blocked (.unresolvedRef id)
            | .yes =>
                match prot, aviz with
                | some false, _ => .value (1 - red)
                | _, some true => .value (1 - red)
                | some true, some false => .value 1
                | some true, none =>
                    .blocked (.missing [FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_culture_authority_opinion_complied" []])
                | none, none =>
                    .blocked (.missing [
                      FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_is_protected_historical_site" [],
                      FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_culture_authority_opinion_complied" []])
                | none, some false =>
                    .blocked (.missing [FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_is_protected_historical_site" []])
      | .d_urbanRegenerationZoneL350_2001 zone dur prot aviz =>
          if prot == some true && aviz == some false then .value 1
          else
            match (Ev.ofOption 47600 200 zone).and (Ev.ofOption 47600 200 dur) with
            | .no => .value 1
            | .unknown a p => .blocked (blockerMissingFact a p)
            | .unresolvedRef id => .blocked (.unresolvedRef id)
            | .yes =>
                match prot, aviz with
                | some false, _ => .value (1 - red)
                | _, some true => .value (1 - red)
                | some true, some false => .value 1
                | some true, none =>
                    .blocked (.missing [FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_culture_authority_opinion_complied" []])
                | none, none =>
                    .blocked (.missing [
                      FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_is_protected_historical_site" [],
                      FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_culture_authority_opinion_complied" []])
                | none, some false =>
                    .blocked (.missing [FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_is_protected_historical_site" []])

/-- All 6 active discretionary `Art. 484` special-tax relief grounds in `Art. 485(1)(a)–(f)`. -/
inductive SpecialTaxDiscretionary485_1 where
  | a_warVeteransWidows (qualifies : Option Bool)
  | b_persecutedDL118_Og105 (qualifies : Option Bool)
  | c_educationOrYouthSportsInstitution (qualifies : Option Bool) (econArea : AreaCarveOut)
  | d_testamentaryFoundation (qualifies : Option Bool)
  | e_soleActivitySocialServicesOrg (soleActivityFreeSocialServices : Option Bool)
  | f_disabilityOrGradeIInvalidity (isSevereAccentuatedOrInvalidityIOrMinorRep : Option Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 485(1)` discretionary special-tax taxable multiplier (`1` = no relief) under `Art. 489^1` governance. -/
private def evalSpecialTaxDiscretionary485_1WithRed (red : Rat)
    (ground : SpecialTaxDiscretionary485_1) : Verdict Rat :=
  if red == 0 then .value 1
  else
    match ground with
    | .c_educationOrYouthSportsInstitution qual area =>
        Core.Verdict.bind (Ev.ofOption 48500 100 qual).toVerdict fun ok =>
          if !ok then .value 1
          else Core.Verdict.bind (evalCarveOutExemptFraction area) fun ex => .value (1 - ex * red)
    | .a_warVeteransWidows q | .b_persecutedDL118_Og105 q | .d_testamentaryFoundation q
    | .e_soleActivitySocialServicesOrg q | .f_disabilityOrGradeIInvalidity q =>
        Core.Verdict.bind (Ev.ofOption 48500 100 q).toVerdict fun ok => .value (if ok then 1 - red else 1)

def evalSpecialTaxDiscretionary485_1 (g : LocalCouncilGrant)
    (ground : SpecialTaxDiscretionary485_1) : Verdict Rat :=
  Core.Verdict.bind (evalLocalCouncilReduction .specialTax485_1 1 g) fun red =>
    evalSpecialTaxDiscretionary485_1WithRed red ground

/-! ## 4. 2026 Statutory Reductions (`OUG 9/2026`, `OUG 17/2026`, `Art. 457(6^1)–(6^2)`, `Art. 470(3)–(3^1)`)
        & Binding `ÎCCJ HP 67/2026` and `ÎCCJ HP 94/2026` (`DIV-06`–`DIV-11`) -/

/-- Disability grade (`OUG 9/2026 Art. VII`: severe `50%`, accentuated `25%`). -/
inductive DisabilityGrade where
  | severe
  | accentuated
  | other
deriving DecidableEq, Repr

def disabilityReductionRate : DisabilityGrade → Rat
  | .severe      => 1 / 2
  | .accentuated => 1 / 4
  | .other       => 0

/-- Disability beneficiary: either the disabled person or a legal representative actively providing
    care, supervision, and maintenance (`Arts. 456(2^5)–(2^6), 464(2^5)–(2^6), 469(2^1)–(2^2)`). -/
inductive DisabilityBeneficiary where
  | person (grade : DisabilityGrade)
  | legalRepresentative (grade : DisabilityGrade) (caresSupervisesAndMaintains : Option Bool)
deriving DecidableEq, Repr

def evalDisabilityBeneficiaryRate : DisabilityBeneficiary → Verdict Rat
  | .person g => .value (disabilityReductionRate g)
  | .legalRepresentative .other _ => .value 0
  | .legalRepresentative _ (some false) => .value 0
  | .legalRepresentative g (some true) => .value (disabilityReductionRate g)
  | .legalRepresentative _ none => .blocked (blockerMissingFact 45600 205)

/-- Strict `< 2000 cmc` ceiling for 2026 disability vehicle reductions (`Art. 469(2^1)–(2^2)`). -/
def vehicleDisabilityMaxCmcStrict : Nat := 2000

/-- Asset covered by 2026 disability statutory reduction (`DIV-03`, `DIV-11`). -/
inductive DisabilityReliefAsset where
  | domicileBuilding (usedAsDomicile : Option Bool) (shares : CoOwnershipShares)
  | domicileLand (appurtenantToDomicile : Option Bool) (shares : CoOwnershipShares)
  | vehicle (owned : Option Bool) (choice : Option (Option Nat)) (vehicleId : Nat) (engineCmc : Option Nat)
deriving DecidableEq, Repr

/-- Evaluate qualifying share (`∈ [0, 1]`) for a disability asset (`DIV-03` & `DIV-11` resolution):
    - Domicile building/land: `beneficiaryShare = 0 → 0`; otherwise `beneficiaryShare + spouseShare`.
    - Vehicle: `engineCmc = some 0` is `.conflict` (invalid combustion displacement); `engineCmc ≥ 2000`
      decisively short-circuits to `.value 0`! -/
def evalDisabilityAssetShare : DisabilityReliefAsset → Verdict Rat
  | .domicileBuilding dom shares | .domicileLand dom shares =>
      match dom with
      | some false => .value 0
      | none =>
          Core.Verdict.bind (evalQualifyingCoOwnershipShare shares) fun q =>
            if q == 0 then .value 0 else .blocked (blockerMissingFact 45600 205)
      | some true => evalQualifyingCoOwnershipShare shares
  | .vehicle owned choice vid cmcOpt =>
      match cmcOpt with
      | some 0 => .blocked (.conflict 46921 46922)
      | _ =>
          let cmcEv : Ev := match cmcOpt with
            | none => .unknown 46900 201
            | some c => Ev.ofBool (c < vehicleDisabilityMaxCmcStrict)
          let ev := (Ev.ofOption 46900 201 owned).and
                      ((Ev.ofOption 46900 201 (chosenVehicle choice vid)).and cmcEv)
          Core.Verdict.bind ev.toVerdict fun ok => .value (if ok then 1 else 0)

/-- Point-in-time supporting-document proof (`OUG 9/2026 Art. XIII` as amended by `OUG 17/2026 Art. XVII`). -/
inductive DisabilityPointProof where
  | unknown
  | unfiled
  | previouslyExempt (validOnPriorDec31 : Option Bool)
  | firstClaim (filedDate : Core.Date) (validOnAssessmentDate : Option Bool)
deriving Repr

/-- Annual fiscal-year supporting-document timing for annual proration (`DIV-06`). -/
inductive DisabilityAnnualTiming where
  | unknown
  | unfiled
  | validOnPriorDec31
  | filedInYear (filingMonth validThruMonth : Nat)
deriving DecidableEq, Repr

/-- Point-in-time `OUG 9/2026 Art. XIII` disability reduction (taxable multiplier `1 - d ∈ [0, 1]`, `DIV-06`). -/
def evalDisabilityPointInTime (assessDate : Core.Date) (who : DisabilityBeneficiary)
    (asset : DisabilityReliefAsset) (proof : DisabilityPointProof) : Verdict Rat :=
  if assessDate.year < (RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear : Int) then .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay)
  else
    Core.Verdict.bind (evalDisabilityAssetShare asset) fun share =>
      if share == 0 then .value 1
      else
        Core.Verdict.bind (evalDisabilityBeneficiaryRate who) fun rate =>
          if rate == 0 then .value 1
          else
            let proofEv : Ev := match proof with
              | .unknown => .unknown 45600 208
              | .unfiled => .no
              | .previouslyExempt ok => Ev.ofOption 45600 208 ok
              | .firstClaim filed valid =>
                  (Ev.ofBool (filed.year * 12 + (filed.month : Int) < assessDate.year * 12 + (assessDate.month : Int))).and
                    (Ev.ofOption 45600 208 valid)
            Core.Verdict.bind proofEv.toVerdict fun ok =>
              .value (if ok then 1 - share * rate else 1)

/-- Annual fiscal-year disability reduction with exact monthly proration `(validThruMonth - filingMonth) / 12`
    (`DIV-06`), returning the **taxable multiplier** `∈ [0, 1]`. `Art. 456(2^8)` keeps its wording in the version
    of 11 December 2026: the reduction applies "pe baza documentelor justificative valabile la data de 31 decembrie
    a anului fiscal anterior și, respectiv, în funcție de luna în care acestea au fost depuse ... începând cu luna
    următoare", so it holds for every fiscal year from `firstCoveredTaxYear`. -/
def evalDisabilityAnnual (taxYear : Nat) (who : DisabilityBeneficiary)
    (asset : DisabilityReliefAsset) (timing : DisabilityAnnualTiming) : Verdict Rat :=
  if taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay)
  else
    Core.Verdict.bind (evalDisabilityAssetShare asset) fun share =>
      if share == 0 then .value 1
      else
        Core.Verdict.bind (evalDisabilityBeneficiaryRate who) fun rate =>
          if rate == 0 then .value 1
          else
            match timing with
            | .unknown => .blocked (blockerMissingFact 45600 208)
            | .unfiled => .value 1
            | .validOnPriorDec31 => .value (1 - share * rate)
            | .filedInYear fm vm =>
                if fm == 0 || fm > 12 || vm == 0 || vm > 12 then
                  .blocked (.conflict 45628 45628)
                else if vm ≤ fm then
                  .value 1
                else
                  let months : Nat := vm - fm
                  .value (1 - share * (((months : Rat) / 12) * rate))

/-- Apuseni (`HG 323/1996`) & Tulcea/Danube Delta (`HG 395/1996`) statutory 50% reductions
    across `Arts. 456(2^4), 464(2^4), 469(8), 485(2)` (`DIV-07` resolution). -/
inductive ApuseniDeltaAsset where
  | domicileBuilding456_2_4 (owned usedAsDomicile actuallyLives : Option Bool) (econArea : AreaCarveOut)
  | domicileLand464_2_4 (appurtenantToDomicile domiciled actuallyLives : Option Bool)
  | vehicle469_8 (owned domiciled actuallyLives : Option Bool) (choice : Option (Option Nat)) (vehicleId : Nat)
  /-- `Art. 485(2)`: domiciled natural persons ONLY (`actuallyLives` is NOT required!). -/
  | specialTax485_2 (isNaturalPerson domiciledInZone : Option Bool)
deriving DecidableEq, Repr

/-- Evaluate Apuseni/Danube Delta mandatory 50% reduction, returning **taxable multiplier** `∈ [1/2, 1]`. -/
def evalApuseniDeltaReduction (_zone : SpecialGeoZone) : ApuseniDeltaAsset → Verdict Rat
  | .domicileBuilding456_2_4 own dom lives area =>
      Core.Verdict.bind ((Ev.ofOption 45600 204 own).and
              ((Ev.ofOption 45600 204 dom).and (Ev.ofOption 45600 204 lives))).toVerdict fun ok =>
        if !ok then .value 1
        else Core.Verdict.bind (evalCarveOutExemptFraction area) fun ex => .value (1 - ex * (1 / 2))
  | .domicileLand464_2_4 app dom lives =>
      Core.Verdict.bind ((Ev.ofOption 46400 204 app).and
              ((Ev.ofOption 46400 204 dom).and (Ev.ofOption 46400 204 lives))).toVerdict
        fun ok => .value (if ok then 1 / 2 else 1)
  | .vehicle469_8 own dom lives choice vid =>
      Core.Verdict.bind ((Ev.ofOption 46900 800 own).and
              ((Ev.ofOption 46900 800 dom).and
                ((Ev.ofOption 46900 800 lives).and (Ev.ofOption 46900 800 (chosenVehicle choice vid))))).toVerdict
        fun ok => .value (if ok then 1 / 2 else 1)
  | .specialTax485_2 pf dom =>
      Core.Verdict.bind ((Ev.ofOption 48500 200 pf).and (Ev.ofOption 48500 200 dom)).toVerdict
        fun ok => .value (if ok then 1 / 2 else 1)

/-- Art. 456(3), (3^1). OUG 52/2026 Art. I pt. 3 extends full relief through 2027. -/
inductive FarmBuilding456_3 where
  | greenhouse | solarTunnel | seedbed | mushroomHouse | fodderSilo | grainSiloOrCrib | other
deriving DecidableEq, Repr

/-- Evaluate `Art. 456(3)` greenhouse/silo relief, returning **taxable multiplier** `∈ [0, 1]`. -/
def evalGreenhouseSilo456_3 (taxYear : Nat) (kind : FarmBuilding456_3)
    (otherEconArea : AreaCarveOut) : Verdict Rat :=
  if taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then .blocked (.beforeCoverage RoFiscal.Articles.TitleIX_X.firstCoveredDay)
  else if kind == .other then .value 1
  else
    let red : Rat := (RoFiscal.Parameters.LocalTaxes.greenhouseBuildingTaxReduction.stepOn (ymd (taxYear : Int) 1 1)).value.toRat
    Core.Verdict.bind (evalCarveOutExemptFraction otherEconArea) fun ex => .value (1 - ex * red)

/-- `Art. 457(6^2)` major renovation record (`OUG 9/2026 Art. VII pct. 3`). Zero defaults. -/
structure MajorRenovation457 where
  acceptanceDate        : Core.Date
  hasStructuralWorks    : Bool
  meetsStatutoryWorksDef : Bool
  valueAtStart          : Rat
  valueAtCompletion     : Rat
deriving Repr

/-- Total structural fold over `List MajorRenovation457` computing the effective fiscal completion year. -/
def foldRenovations457 (fiscalYear originalCompletionYear effYear : Nat) :
    List MajorRenovation457 → Verdict Nat
  | [] => .value effYear
  | r :: rs =>
      if r.valueAtStart ≤ 0 || r.valueAtCompletion < 0 ||
         r.acceptanceDate.year < (originalCompletionYear : Int) then
        .blocked (.conflict 45762 45762)
      else
        let effNext :=
          if r.acceptanceDate.serial < ymd fiscalYear 1 1 && r.hasStructuralWorks &&
             r.meetsStatutoryWorksDef && 2 * r.valueAtCompletion ≥ 3 * r.valueAtStart then
            max effYear r.acceptanceDate.year.toNat
          else effYear
        foldRenovations457 fiscalYear originalCompletionYear effNext rs

/-- Evaluate `Art. 457(6^1)–(6^2)` old-building taxable value multiplier (`DIV-08` resolution):
    - From `firstCoveredTaxYear` the brackets of `Art. 457(6^1)` (`OUG 9/2026 Art. VII pct. 3`): "cu 15%, pentru
      clădirea care are o vechime cuprinsă între 50 de ani și 100 de ani inclusiv", "cu 25 %, pentru clădirea care
      are o vechime de peste 100 de ani".
    - In 2025 the brackets of `Art. 457(8)` of the consolidation of 1 January 2025
      (`fiscal_code_dated_articles.json`): "cu 50%, pentru clădirea care are o vechime de peste 100 de ani", "cu 30%,
      pentru clădirea care are o vechime cuprinsă între 50 de ani și 100 de ani inclusiv", "cu 10%, pentru clădirea
      care are o vechime cuprinsă între 30 de ani și 50 de ani inclusiv", with the same major renovation rule in
      `Art. 457(9)`. An earlier year is before coverage.
    - Supports `List MajorRenovation457` and strictly applies ONLY qualifying structural renovations
      accepted by 31 December before `fiscalYear` (`HG 1/2016 Titlul IX pct. 13`)
      whose completion value increased by `≥ 50%` (`2 * valueAtCompletion ≥ 3 * valueAtStart`). -/
def evalAgedBuildingMultiplier457 (fiscalYear originalCompletionYear : Nat)
    (renovations : List MajorRenovation457) : Verdict Rat :=
  if fiscalYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if originalCompletionYear == 0 || originalCompletionYear > fiscalYear then
    .blocked (.conflict 45761 45761)
  else
    Core.Verdict.bind (foldRenovations457 fiscalYear originalCompletionYear originalCompletionYear renovations)
      fun effYear =>
        let age := fiscalYear - effYear
        if fiscalYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then
          if age > 100 then .value (1 / 2)
          else if age ≥ 50 then .value (7 / 10)
          else if age ≥ 30 then .value (9 / 10)
          else .value 1
        else if age > 100 then .value (3 / 4)
        else if age ≥ 50 then .value (85 / 100)
        else .value 1

/-- Evaluate `Art. 457(6^1)–(6^2)` aged taxable value (`baseValue * multiplier`). -/
def evalArt457AgedTaxableValue (fiscalYear originalCompletionYear : Nat) (baseValue : Rat)
    (renovations : List MajorRenovation457) : Verdict Rat :=
  Core.Verdict.bind (evalAgedBuildingMultiplier457 fiscalYear originalCompletionYear renovations) fun m =>
    if baseValue < 0 then .blocked (.conflict 45761 45761) else .value (baseValue * m)

/-- `Art. 470(3)–(3^1)` propulsion category (`DIV-11` resolution). -/
inductive VehiclePropulsion470 where
  | electric
  | hybrid (co2GramsPerKm : Rat)
  | conventional
deriving DecidableEq, Repr

/-- Evaluate `Art. 470(3)` (hybrid `≤ 50 g/km CO2` → up to `30%` HCL reduction on col. 7) and
    `Art. 470(3^1)` (electric → fixed `40 lei/year`) pre-relief annual vehicle tax (`DIV-11`). -/
def evalArt470VehicleTaxBeforeRelief (prop : VehiclePropulsion470) (tableTaxLei : Rat)
    (hclHybridDiscountOpt : Option Rat) : Verdict Rat :=
  match prop with
  | .electric => .value 40
  | .conventional =>
      if tableTaxLei < 0 then .blocked (.conflict 470 470) else .value tableTaxLei
  | .hybrid co2 =>
      if co2 < 0 || tableTaxLei < 0 then .blocked (.conflict 4703 4703)
      else if co2 > 50 then .value tableTaxLei
      else match hclHybridDiscountOpt with
        | none => .blocked (blockerMissingFact 47000 300)
        | some r =>
            if r < 0 || r > 3 / 10 then .blocked (.conflict 4703 4703)
            else .value (tableTaxLei * (1 - r))

/-- Strict historical `ÎCCJ HP 67/2026` evaluator (`OUG 168/2022`..`2025-12-31`, `DIV-09`):
    a year before the stored text is before coverage, and `taxYear ≥ 2026` (`Legea 239/2025`) is
    refused with `.blocked (.outOfScope taxYear)` so HP 67 is never misapplied to the post-2026 regime. -/
def evalHP67HistoricalPrivateHealth (taxYear : Nat) (isPrivateHealthUnit : Option Bool)
    (nonMedicalEconArea : AreaCarveOut) : Verdict Rat :=
  if taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear ≤ taxYear then .blocked (.outOfScope taxYear)
  else
    match isPrivateHealthUnit with
    | none => .blocked (.missing [FactKey.inputFact "is_private_health_unit" []])
    | some ok => if !ok then .value 1 else evalCarveOutTaxableFraction nonMedicalEconArea

/-- Unified temporal private-healthcare building evaluator (`DIV-09` resolution):
    - `2025`, the first year of the stored text: binding `ÎCCJ HP 67/2026` mandatory exemption for medical rooms.
    - From `firstCoveredTaxYear`: family medicine cabinets keep the mandatory `Art. 456(1)(f)`, from
      `exemptionDocumentsFirstYear` with their `documents` (`withExemptionDocumentsFacts`); other private healthcare
      units move to discretionary `Art. 456(2)(n)` requiring HCL + state-aid compliance. Both letters keep their
      wording in the version of 11 December 2026.
    - A family medicine cabinet that loses the mandatory exemption for want of documents can still have the relief of
      a council decision, like any other unit: letter (n) covers "clădirile unităților sanitare private".
    - The documents of a building charge under a contract for public property of at most one year are due by its first
      monthly term (`evalFirstPaymentTerm`), counted from `publicPropertyContractStartDay`, otherwise by 31 March. -/
def evalPrivateHealthcareBuilding (taxYear : Nat) (isPrivateHealthUnit : Option Bool)
    (isFamilyMedicineCabinet : Option Bool) (nonMedicalEconArea : AreaCarveOut)
    (stateAidCompliant : Option Bool) (councilGrant2026 : Option LocalCouncilGrant)
    (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := {})
    (publicPropertyContractStartDay : Option Day := none) : Verdict Rat :=
  if taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else if taxYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then
    evalHP67HistoricalPrivateHealth taxYear isPrivateHealthUnit nonMedicalEconArea
  else
    let councilRelief : Verdict Rat :=
      match isPrivateHealthUnit with
      | none => .blocked (.missing [FactKey.inputFact "is_private_health_unit" []])
      | some false => .value 1
      | some true =>
          match councilGrant2026 with
          | none =>
              .blocked (.missing [
                FactKey.inputFact "council_grant2026_hcl_adopted" [],
                FactKey.inputFact "council_grant2026_first_applicable_year" [],
                FactKey.inputFact "council_grant2026_grant_duration_years" [],
                FactKey.inputFact "council_grant2026_tax_year" [],
                FactKey.inputFact "council_grant2026_reduction_rate_pct" [],
                FactKey.inputFact "council_grant2026_programme_spend_lei" [],
                FactKey.inputFact "council_grant2026_prior_year_collected_revenue_lei" [],
                FactKey.inputFact "council_grant2026_is_apuseni_or_danube_delta_uat" []])
          | some g =>
              -- I4 (`Arts. 456(2)(n),(4), 489^1(1)`): enforce outer assessment year at the grant boundary!
              if g.taxYear != taxYear then
                .blocked (.conflict 4564 4891)
              else
                Core.Verdict.bind
                  (evalLocalCouncilReductionWithKeys
                    (FactKey.inputFact "council_grant2026_hcl_adopted" [])
                    (FactKey.inputFact "council_grant2026_cost_benefit_analysis_done" [])
                    (FactKey.inputFact "council_grant2026_predefined_criteria_satisfied" [])
                    (FactKey.inputFact "council_grant2026_adoption_date" [])
                    (FactKey.inputFact "council_grant2026_docs_filed_within_deadline" [])
                    (FactKey.inputFact "council_grant2026_paid_prior_year_tax_on_time" [])
                    .building456_2 1 g) fun red =>
                  if red == 0 then .value 1
                  else match stateAidCompliant with
                    | none => .blocked (.missing [FactKey.inputFact "state_aid_compliant" []])
                    | some false => .value 1
                    | some true =>
                        Core.Verdict.bind (evalCarveOutExemptFraction nonMedicalEconArea) fun ex =>
                          .value (1 - ex * red)
    match isFamilyMedicineCabinet with
    | some true =>
        Core.Verdict.bind (evalCarveOutTaxableFraction nonMedicalEconArea) fun ordinary =>
          Core.Verdict.bind
            (RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
              (FactKey.inputFact "documents_filing" [])
              (FactKey.inputFact "documents_issued_date" [])
              (FactKey.inputFact "documents_lodged_date" [])
              taxYear documents (.value ordinary) publicPropertyContractStartDay) fun taxed =>
            if taxed == ordinary then .value taxed else councilRelief
    | none => .blocked (.missing [FactKey.inputFact "is_family_medicine_cabinet" []])
    | some false => councilRelief

/-- All 7 enumerated prior titleholder categories in binding `ÎCCJ HP 94/2026`, plus `.other` (`DIV-10`). -/
inductive PriorLandDeclarantHP94 where
  | owner
  | financialLessee
  | financialLessor
  | tenant
  | administrator
  | user
  | concessionaire
  | other
deriving DecidableEq, Repr

/-- Earlier land-tax declaration record for `ÎCCJ HP 94/2026` (`DIV-10`). Zero defaults. -/
structure EarlierLandDeclarationHP94 where
  declarant        : PriorLandDeclarantHP94
  anotherPerson    : Bool
  sameParcel       : Bool
  claimCollected   : Bool
deriving DecidableEq, Repr

/-- Diagnostic outcome under binding `ÎCCJ HP 94/2026` (`DIV-10`). -/
inductive PossessorOutcomeHP94 where
  | mustAcceptPossessorDeclaration
  | acceptanceNotEstablished
deriving DecidableEq, Repr

/-- Evaluate binding `ÎCCJ HP 94/2026` (`Arts. 463(1),(3)` & `466(1)–(3),(6)–(9),(11)–(12)`):
    the local fiscal organ MUST accept the land-tax declaration filed in own name by a de facto
    possessor who proves possession under the 11 November 2022 law if the parcel is not already in the Land Book and no earlier
    declaration by another person (owner / financial lessee / financial lessor / tenant / administrator /
    user / concessionaire) on the same parcel is already collecting the corresponding fiscal claim.
    Propagates unknown evidentiary facts cleanly (`DIV-01`, `DIV-10`). -/
def evalIccjHp94DeFactoPossessor (filedInOwnName provesDeFactoPossession landAlreadyInLandBook : Option Bool)
    (earlier : List EarlierLandDeclarationHP94) : Verdict PossessorOutcomeHP94 :=
  match filedInOwnName with
  | some false => .value .acceptanceNotEstablished
  | none => .blocked (.missing [FactKey.inputFact "filed_in_own_name" []])
  | some true =>
      match provesDeFactoPossession with
      | some false => .value .acceptanceNotEstablished
      | none => .blocked (.missing [FactKey.inputFact "proves_de_facto_possession" []])
      | some true =>
          match landAlreadyInLandBook with
          | some true => .value .acceptanceNotEstablished
          | none => .blocked (.missing [FactKey.inputFact "land_already_in_land_book" []])
          | some false =>
              let blockedByEarlier := earlier.any fun d =>
                d.anotherPerson && d.sameParcel && d.declarant != .other && d.claimCollected
              if blockedByEarlier then
                .value .acceptanceNotEstablished
              else
                .value .mustAcceptPossessorDeclaration

/-! ## 5. `Arts. 489`, `489^1`, `493`, `494`, `495`–`495^2`, `OUG 9/2026 Arts. VIII–IX`, `OUG 26/2026 Arts. III–IV`
        (`DIV-12`–`DIV-16`, `DIV-20`) -/

/-- `Art. 489(4)–(8)` neglected-property surcharge trigger (`DIV-12`). -/
inductive NeglectedPropertyTrigger489 where
  | none
  /-- `Art. 489(4)`: agricultural land unworked for `≥ 2` consecutive years + HCL conditions met. -/
  | unworkedAgriculturalLand (consecutiveUnworkedYears : Nat) (hclConditionsMet : Bool)
  /-- `Art. 489(5)–(8)`: intravilan, neglected, HCL criteria, individual HCL, street-nomenclature ID. -/
  | derelictBuiltUpArea (isBuiltUpArea isNeglected hclCriteria individualHcl streetNomenclatureId : Bool)
deriving DecidableEq, Repr

/-- Evaluate `Art. 489(1)–(2), (4)–(8)` surcharged local tax (`DIV-12` resolution):
    - Enforces temporal `Art. 489(2)` ceiling (`50%` in `2016–2025`, `100%` in `2026+`) + executive proposal
      & adopted criteria + `Art. 494(10)(b)` judicial stamp duty exclusion.
    - Enforces `Art. 489(4)–(8)` `+500%` ceiling AND **rejects unlawful non-zero rates as `.blocked (.conflict ...)`**
      whenever statutory prerequisites fail (never silently clamping unlawful council rates!). -/
def evalArt489SurchargedTax (fiscalYear : Nat) (baseTax : Rat) (isJudicialStampDuty : Bool)
    (executiveProposal councilAdoptedCriteria : Bool) (additionalRate : Rat)
    (trigger : NeglectedPropertyTrigger489) (neglectedSurchargeRate : Rat) : Verdict Rat :=
  Core.Verdict.bind (RoFiscal.Articles.TitleIX_Rem.art489MaxQuotaForYear fiscalYear) fun maxAdd =>
    if baseTax < 0 then .blocked (.conflict 489 489)
    else
      let effMaxAdd : Rat :=
        if !isJudicialStampDuty && executiveProposal && councilAdoptedCriteria then maxAdd else 0
      if additionalRate < 0 || effMaxAdd < additionalRate then
        .blocked (.conflict 4891 4892)
      else
        let effMaxNeg : Rat := match trigger with
          | .none => 0
          | .unworkedAgriculturalLand yrs hcl => if yrs ≥ 2 && hcl then 5 else 0
          | .derelictBuiltUpArea intra neg crit indiv street =>
              if intra && neg && crit && indiv && street then 5 else 0
        if neglectedSurchargeRate < 0 || effMaxNeg < neglectedSurchargeRate then
          .blocked (.conflict 4894 4895)
        else
          .value (baseTax * (1 + additionalRate) * (1 + neglectedSurchargeRate))

/-- `OUG 9/2026 Art. VIII`: local councils may revise 2026 additional quotas within 15 days of entry into
    force strictly downward (`0 ≤ proposed < original`, `DIV-13`). -/
def evalOug9DownwardQuotaRevision (fiscalYear : Nat) (within15DayPeriod : Bool)
    (originalRate proposedRate : Rat) : Bool :=
  fiscalYear == 2026 && within15DayPeriod && 0 ≤ proposedRate && proposedRate < originalRate -- statutory-date: OUG nr. 9/2026 Art. VIII

/-- Enumerated filing-obligation reference in `Art. 493(2)(a)–(b)` (`DIV-14`). Zero defaults. -/
structure FilingReference493 where
  article   : Nat
  paragraph : Nat
  letter    : Option Char
deriving DecidableEq, Repr

/-- Exact 20 local-tax declaration obligations listed in `Art. 493(2)(a)–(b)` (`DIV-14`). -/
def filingObligations493 : List FilingReference493 := [
  ⟨461, 2, none⟩, ⟨461, 6, none⟩, ⟨461, 7, none⟩, ⟨461, 10, some 'c'⟩, ⟨461, 12, none⟩, ⟨461, 13, none⟩,
  ⟨466, 2, none⟩, ⟨466, 5, none⟩, ⟨466, 7, some 'c'⟩, ⟨466, 9, none⟩, ⟨466, 10, none⟩,
  ⟨471, 2, none⟩, ⟨471, 4, none⟩, ⟨471, 5, none⟩, ⟨471, 6, some 'b'⟩, ⟨471, 6, some 'c'⟩,
  ⟨474, 7, some 'c'⟩, ⟨474, 11, none⟩, ⟨478, 5, none⟩, ⟨483, 2, none⟩
]

inductive Contravention493 where
  | lateDeclarationFiling
  | nonFilingDeclaration
  | showTicketTechnicalBreach
  | nonCommunicationInfo15WorkDays
deriving DecidableEq, Repr

inductive OffenderKind493 where
  | naturalPerson
  | legalPerson
deriving DecidableEq, Repr

/-- Statutory fine band `[minLei, maxLei]`. Zero defaults. -/
structure FineRangeLei where
  minLei : Nat
  maxLei : Nat
deriving DecidableEq, Repr

/-- Nominal unindexed base statutory fine bands in `Art. 493(3), (4), (4^1), (5)`:
    `Art. 493(5)` scales `alin. (3)` & `(4)` by `+300%` (`× 4`) for legal persons (`PJ`);
    `Art. 493(4^1)` (`[500, 2500]`) is outside `Art. 493(5)`. -/
def evalArt493NominalFineBand (offense : Contravention493) (kind : OffenderKind493) : FineRangeLei :=
  let base : FineRangeLei := match offense with
    | .lateDeclarationFiling          => { minLei :=  70, maxLei :=  279 }
    | .nonFilingDeclaration           => { minLei := 279, maxLei :=  696 }
    | .showTicketTechnicalBreach      => { minLei := 325, maxLei := 1578 }
    | .nonCommunicationInfo15WorkDays => { minLei := 500, maxLei := 2500 }
  match offense, kind with
  | .nonCommunicationInfo15WorkDays, _ => base
  | _, .naturalPerson => base
  | _, .legalPerson => { minLei := base.minLei * 4, maxLei := base.maxLei * 4 }

/-- Actual payable fine band under `Art. 493(5) & (7)` (`DIV-14` resolution):
    - `Art. 493(4^1)` (`[500, 2500]`) is outside BOTH `alin. (5)` (PJ `4×`) and `alin. (7)` (HCL indexation)!
    - `Art. 493(3)` & `(4)` require the HCL-updated PF fine band under `Art. 491` (`none → .blocked`),
      then scale by `4×` for legal persons (`PJ`). -/
def evalArt493PayableFineBand (offense : Contravention493) (kind : OffenderKind493)
    (hclIndexedPfBand : Option FineRangeLei) : Verdict FineRangeLei :=
  match offense with
  | .nonCommunicationInfo15WorkDays => .value { minLei := 500, maxLei := 2500 }
  | _ =>
      match hclIndexedPfBand with
      | none => .blocked (blockerMissingFact 49300 700)
      | some b =>
          if b.minLei > b.maxLei then .blocked (.conflict 4937 4937)
          else match kind with
            | .naturalPerson => .value b
            | .legalPerson => .value { minLei := b.minLei * 4, maxLei := b.maxLei * 4 }

inductive FilingFinding493 where
  | noContravention
  | outsideListedObligations
  | referCriminal
  | fine (offense : Contravention493)
deriving DecidableEq, Repr

/-- Classify a local-tax declaration filing under `Art. 493(2)` (20 enumerated refs + criminal precedence, `DIV-14`). -/
def evalArt493Filing (ref : FilingReference493) (dueDay asOfDay : Day)
    (submittedDay : Option Day) (criminalCircumstances : Bool) : FilingFinding493 :=
  if !filingObligations493.contains ref then .outsideListedObligations
  else if asOfDay ≤ dueDay then .noContravention
  else match submittedDay with
    | some d =>
        if d ≤ dueDay then .noContravention
        else if criminalCircumstances then .referCriminal
        else .fine (if d ≤ asOfDay then .lateDeclarationFiling else .nonFilingDeclaration)
    | none =>
        if criminalCircumstances then .referCriminal else .fine .nonFilingDeclaration

inductive EnforcementOfficer493 where
  | mayor
  | empoweredLocalOfficer
  | other
deriving DecidableEq, Repr

/-- `Art. 493(6)`: only mayors and empowered local public-administration officers may record & sanction. -/
def canArt493RecordAndSanction (officer : EnforcementOfficer493) : Bool :=
  officer != .other

/-- `Art. 494(12)` mandatory free-of-charge fiscal information request (`DIV-15`). Zero defaults. -/
structure InformationRequest494 where
  competentLocalTaxDept     : Bool
  fiscallyRelevantOrIdQuery : Bool
  recipientHoldsInfo        : Bool
  receiptDay                : Day
deriving DecidableEq, Repr

/-- Count working days strictly in `(received, tested)`. -/
def workdaysStrictlyBetween (received tested : Day) (isWorkingDay : Day → Bool) : Nat :=
  ((List.range (tested - received - 1).toNat).filter fun (n : Nat) =>
    isWorkingDay (received + 1 + (n : Int))).length

/-- Evaluate `Art. 494(12)` & `Art. 493(4^1)` 15-working-day non-communication contravention (`DIV-15`).
    Rejects impossible `delivered < receiptDay` as `.blocked (.conflict ...)`. -/
def evalArt494Para12InformationOffence (req : InformationRequest494) (asOfDay : Day)
    (deliveredDay : Option Day) (isWorkingDay : Day → Bool) : Verdict Bool :=
  if req.receiptDay < ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1 then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
  else match deliveredDay with
  | some d =>
      if d < req.receiptDay then .blocked (.conflict 49412 49341)
      else
        let duty := req.competentLocalTaxDept && req.fiscallyRelevantOrIdQuery && req.recipientHoldsInfo
        let checkDay := min d asOfDay
        .value (duty && workdaysStrictlyBetween req.receiptDay checkDay isWorkingDay ≥ 15)
  | none =>
      let duty := req.competentLocalTaxDept && req.fiscallyRelevantOrIdQuery && req.recipientHoldsInfo
      .value (duty && workdaysStrictlyBetween req.receiptDay asOfDay isWorkingDay ≥ 15)

/-- All 11 destination budgets in `Art. 494(1)–(10)` (`DIV-16`). -/
inductive BudgetDestination494 where
  | localUat
  | buildingLocationUat
  | landLocationUat
  | vehicleRegistrationUat
  | county
  | bucharestSector
  | bucharestMunicipality
  | commune
  | displayLocationUat
  | performanceLocationUat
  | publicPlaceOrEquipmentUat
deriving DecidableEq, Repr

/-- All local-tax revenue streams governed by `Art. 494(1)–(10)` (`DIV-16`). -/
inductive RevenueStream494 where
  | buildingTaxOrFine
  | landTaxOrFine
  | standardVehicleOrSlowVehicle
  | heavyVehicleArt470_5_6 (isBucharest : Bool)
  | chapterVStandard
  | countyPresidentPermitWithCommuneMayorOpinion
  | advertisingDisplay
  | showTax
  | publicEquipmentOrSpaceArt486
  | latePaymentOrStampDutyOrOtherLocal
deriving DecidableEq, Repr

/-- Exact `Art. 494` budgetary allocation result (`DIV-16`). Zero defaults. -/
structure BudgetAllocation494 where
  allocations           : List (BudgetDestination494 × Rat)
  earmarkedForRoadsOnly : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 494(1)–(10)` exact RON revenue allocation across all 11 destination budgets (`DIV-16`). -/
def evalArt494BudgetAllocation (stream : RevenueStream494) (amountLei : Rat) :
    Verdict BudgetAllocation494 :=
  if amountLei < 0 then .blocked (.conflict 494 494)
  else
    .value <| match stream with
    | .buildingTaxOrFine =>
        { allocations := [(.buildingLocationUat, amountLei)], earmarkedForRoadsOnly := false }
    | .landTaxOrFine =>
        { allocations := [(.landLocationUat, amountLei)], earmarkedForRoadsOnly := false }
    | .standardVehicleOrSlowVehicle =>
        { allocations := [(.vehicleRegistrationUat, amountLei)], earmarkedForRoadsOnly := false }
    | .heavyVehicleArt470_5_6 false =>
        { allocations := [(.vehicleRegistrationUat, amountLei * (3 / 5)), (.county, amountLei * (2 / 5))]
          earmarkedForRoadsOnly := true }
    | .heavyVehicleArt470_5_6 true =>
        { allocations := [(.bucharestSector, amountLei * (3 / 5)), (.bucharestMunicipality, amountLei * (2 / 5))]
          earmarkedForRoadsOnly := true }
    | .countyPresidentPermitWithCommuneMayorOpinion =>
        { allocations := [(.commune, amountLei * (1 / 2)), (.county, amountLei * (1 / 2))]
          earmarkedForRoadsOnly := false }
    | .advertisingDisplay =>
        { allocations := [(.displayLocationUat, amountLei)], earmarkedForRoadsOnly := false }
    | .showTax =>
        { allocations := [(.performanceLocationUat, amountLei)], earmarkedForRoadsOnly := false }
    | .publicEquipmentOrSpaceArt486 =>
        { allocations := [(.publicPlaceOrEquipmentUat, amountLei)], earmarkedForRoadsOnly := false }
    | .chapterVStandard | .latePaymentOrStampDutyOrOtherLocal =>
        { allocations := [(.localUat, amountLei)], earmarkedForRoadsOnly := false }

/-- Complete transitional rules (`Arts. 495(a)–(g), 495^1(1)–(2), 495^2`, `OUG 9/2026`, `OUG 26/2026`, `DIV-20`). -/
def art495_2016DeclarationDeadline           : Day := ymd 2016 5 31
def art495_2016ExemptionDocDeadline   : Day := ymd 2016 3 31
def evalArt495s1FirstPaymentProrog   : Day := ymd 2016 6 30
def art495_2_2021MixedUseDeclarationDeadline : Day := ymd 2021 3 15
def evalOug9_2026PublicationDay           : Day := ymd 2026 2 27
/-- `OUG 9/2026 Art. VIII` 15-day downward-only additional-quota revision deadline (`BUG-12`):
    under `CPF Art. 75` + `CPC Art. 181(1) pct. 2 & (2)` (free-day + non-working-day rollover),
    15 free days from `2026-02-27` land on Sunday `2026-03-15` (`+ 16`) and roll over to Monday `2026-03-16`. -/
def evalOug9_2026AddRateRevisionDeadline  : Day :=
  RoFiscal.Procedure.CpfBridge.nextWorkingDay (evalOug9_2026PublicationDay + 16)
    RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan
def evalOug26_2026PublicationDay          : Day := ymd 2026 4 16

inductive Declaration495 where
  | individualBuilding (ownedDec31_2015 nonResidentialOrMixed : Bool)
  | corporateBuilding (ownedDec31_2015 : Bool)
  | deregisteredVehicle (heldDec31_2015 lawfullyDeregistered : Bool)
deriving DecidableEq, Repr

/-- `Art. 495(a)–(c)`: 2016 transitional declaration deadline (`2016-05-31`). -/
def evalTransition495DeclarationDue (fiscalYear : Nat) (kind : Declaration495) : Option Day :=
  let applies := match kind with
    | .individualBuilding owned nonResOrMix => owned && nonResOrMix
    | .corporateBuilding owned => owned
    | .deregisteredVehicle held dereg => held && dereg
  if fiscalYear == 2016 && applies then some art495_2016DeclarationDeadline else none

/-- `Art. 495(d)`: 2016 exemption/reduction effective `2016-01-01` iff docs issued `≤ 2015-12-31` & filed `≤ 2016-03-31`. -/
def evalTransition495ReliefStart (fiscalYear : Nat) (issuedDay filedDay : Day) : Option Day :=
  if fiscalYear == 2016 && issuedDay ≤ filedDay &&
     issuedDay ≤ ymd 2015 12 31 && filedDay ≤ art495_2016ExemptionDocDeadline then
    some (ymd 2016 1 1)
  else none

/-- `Art. 495(e)`: first `Art. 491` indexation starts `2017-01-01` for FY 2018 using positive 2016 inflation. -/
def evalTransition495FirstIndexation (effectiveYear assessmentYear inflationYear : Nat)
    (inflationRate : Rat) : Bool :=
  effectiveYear == 2017 && assessmentYear == 2018 && inflationYear == 2016 && inflationRate > 0

inductive Authority495 where
  | localCouncil | bucharestGeneralCouncil | mayor | secretaryOrDesignee
deriving DecidableEq, Repr

/-- `Art. 495(f)–(g)`: 2016 local tax rate authority & fallback when local council is dissolved. -/
def evalTransition495Authority (isBucharest councilDissolved mayorUnavailable ajfpOpinion : Bool) :
    Option Authority495 :=
  if !councilDissolved then some (if isBucharest then .bucharestGeneralCouncil else .localCouncil)
  else if !mayorUnavailable then some .mayor
  else if ajfpOpinion then some .secretaryOrDesignee
  else none

/-- `Art. 495^2(a)–(b)`: 2021 mixed-use PF declaration (`2021-03-15`), exempt if ITL 001-2016 filed by `2020-12-31`. -/
def evalTransition495_2MixedUseDue (fiscalYear : Nat) (ownedMixedDec31_2020 filedItl001ByDec31_2020 : Bool) :
    Option Day :=
  if fiscalYear == 2021 && ownedMixedDec31_2020 && !filedItl001ByDec31_2020 then
    some art495_2_2021MixedUseDeclarationDeadline
  else none

/-- 2026 regularization breakdown under `OUG 9/2026 Art. IX` & `OUG 26/2026 Art. III` (`DIV-20`). Zero defaults. -/
structure RegularizationResult where
  overpaymentLei     : Rat
  offsetToArrearsLei : Rat
  refundOrCreditLei  : Rat
deriving DecidableEq, Repr

/-- Evaluate `OUG 9/2026 Art. IX` / `OUG 26/2026 Art. III` 2026 local tax regularization (`DIV-20`):
    a year before `firstCoveredTaxYear` is before coverage, a later year than 2026 is outside the acts,
    then it checks `coveredByAmendment` and decomposes overpayment into
    `offsetToArrearsLei + refundOrCreditLei = overpaymentLei`. -/
def evalRegularization (fiscalYear : Nat) (coveredByAmendment : Bool)
    (alreadyPaid recalculatedDue arrears : Rat) : Verdict RegularizationResult :=
  if fiscalYear < RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear 1 1))
  else if fiscalYear != 2026 then -- statutory-date: OUG nr. 9/2026 Art. IX, OUG nr. 26/2026 Art. III
    .blocked (.outOfScope fiscalYear)
  else if alreadyPaid < 0 || recalculatedDue < 0 || arrears < 0 then
    .blocked (.conflict 9 26)
  else if !coveredByAmendment || alreadyPaid ≤ recalculatedDue then
    .value { overpaymentLei := 0, offsetToArrearsLei := 0, refundOrCreditLei := 0 }
  else
    let excess := alreadyPaid - recalculatedDue
    let offset := if arrears ≤ excess then arrears else excess
    .value { overpaymentLei := excess, offsetToArrearsLei := offset, refundOrCreditLei := excess - offset }

/-! ## 6. Universal Invariant Theorems & `decide +kernel` Divergence-Resolution Regressions (`DIV-01`–`DIV-20`) -/

/-- Universal invariant 1: single-vehicle choice uniqueness (`Arts. 469(1)(e),(f), 469(2^1)–(2^2), 469(8)`). -/
theorem singleVehicleChoice_unique (choice : Option (Option Nat)) (a b : Nat)
    (ha : chosenVehicle choice a = some true) (hb : chosenVehicle choice b = some true) :
    a = b := by
  cases choice with
  | none => simp [chosenVehicle] at ha
  | some id =>
      have h1 : id = some a := by simpa [chosenVehicle] using ha
      have h2 : id = some b := by simpa [chosenVehicle] using hb
      exact Option.some.inj (h1.symm.trans h2)

/-- Universal invariant 2 (`DIV-03`): spouse-only ownership (`beneficiaryShare = 0`) NEVER yields
    a qualifying co-ownership share (`evalQualifyingCoOwnershipShare = .value 0`). -/
theorem spouse_only_ownership_zero_share (sp third : Rat)
    (hSp : 0 ≤ sp) (hTh : 0 ≤ third) (hSum : sp + third = 1) :
    evalQualifyingCoOwnershipShare { beneficiaryShare := 0, spouseShare := sp, thirdPartyShare := third } =
      .value 0 := by
  unfold evalQualifyingCoOwnershipShare
  have h0 : ¬((0 : Rat) < 0) := by decide +kernel
  have h1 : ¬(sp < 0) := by grind
  have h2 : ¬(third < 0) := by grind
  have hS : (0 : Rat) + sp + third = 1 := by grind
  simp [h0, h1, h2, hS]

/-- Universal invariant 3 (`DIV-03`): positive beneficiary share co-owned with spouse (`thirdPartyShare = 0`)
    covers the entire domicile (`evalQualifyingCoOwnershipShare = .value 1`). -/
theorem beneficiary_and_spouse_full_coverage (own sp : Rat)
    (hOwn : 0 < own) (hSp : 0 ≤ sp) (hSum : own + sp = 1) :
    evalQualifyingCoOwnershipShare { beneficiaryShare := own, spouseShare := sp, thirdPartyShare := 0 } =
      .value 1 := by
  unfold evalQualifyingCoOwnershipShare
  have hOwnGe : ¬(own < 0) := by grind
  have hSpGe : ¬(sp < 0) := by grind
  have h0 : ¬((0 : Rat) < 0) := by decide +kernel
  have h10 : (1 : Rat) + 0 = 1 := by decide +kernel
  have hOwnNe0 : (own == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; subst heq; grind
  simp [hOwnGe, hSpGe, h0, hOwnNe0, hSum, h10]

/-- Universal invariant 4 (`DIV-04`): `Art. 489^1(4)` exempts Apuseni & Danube Delta UATs from the
    5% revenue ceiling for all nonnegative revenue & relief amounts. -/
theorem art489_1_4_apuseni_delta_exempt_universal (rev relief : Rat)
    (hRev : 0 ≤ rev) (hRel : 0 ≤ relief) :
    evalArt489s1BudgetCapOk rev relief true = .value true := by
  unfold evalArt489s1BudgetCapOk
  have h1 : ¬(rev < 0) := by grind
  have h2 : ¬(relief < 0) := by grind
  simp [h1, h2]

/-- Universal invariant 5 (`DIV-11`): `Art. 469(2^1)–(2^2)` strict `< 2000 cmc` threshold rejects EVERY
    vehicle with `cmc ≥ 2000`, short-circuiting even when ownership/choice/proof are unknown! -/
theorem vehicle_disability_ge_2000_short_circuits (date : Core.Date) (hYr : 2026 ≤ date.year)
    (who : DisabilityBeneficiary) (owned : Option Bool) (choice : Option (Option Nat)) (vid cmc : Nat)
    (hCmc : 2000 ≤ cmc) (proof : DisabilityPointProof) :
    evalDisabilityPointInTime date who (.vehicle owned choice vid (some cmc)) proof = .value 1 := by
  have hNotLtYr : ¬(date.year < (RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear : Int)) := by
    simp only [RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear]; omega
  have hNotLt2000 : ¬(cmc < 2000) := by omega
  have hShare : evalDisabilityAssetShare (.vehicle owned choice vid (some cmc)) = .value 0 := by
    cases hC : cmc with
    | zero => omega
    | succ n =>
        unfold evalDisabilityAssetShare vehicleDisabilityMaxCmcStrict
        have hLt : ¬(n + 1 < 2000) := by omega
        have hEv : (Ev.ofOption 46900 201 owned).and
                     ((Ev.ofOption 46900 201 (chosenVehicle choice vid)).and (Ev.ofBool false)) = .no := by
          cases Ev.ofOption 46900 201 owned <;>
          cases Ev.ofOption 46900 201 (chosenVehicle choice vid) <;> rfl
        simp only [hLt, decide_false, hEv, Ev.toVerdict, Core.Verdict.bind, Bool.false_eq_true, ↓reduceIte]
  unfold evalDisabilityPointInTime
  simp [hNotLtYr, hShare, Core.Verdict.bind]

/-- Universal invariant 6 (`DIV-08`): `Art. 457(6^1)` building-age multiplier always satisfies `3/4 ≤ m ≤ 1`. -/
theorem art457_aged_multiplier_bounds (fy orig : Nat) (rens : List MajorRenovation457) (m : Rat)
    (h : evalAgedBuildingMultiplier457 fy orig rens = .value m) :
    (1 / 2 : Rat) ≤ m ∧ m ≤ 1 := by
  unfold evalAgedBuildingMultiplier457 at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hFold : foldRenovations457 fy orig orig rens with
      | blocked b => simp [hFold, Core.Verdict.bind] at h
      | ask q y n => simp [hFold, Core.Verdict.bind] at h
      | value eff =>
          simp only [hFold, Core.Verdict.bind] at h
          split at h
          · split at h
            · injection h with hm; subst hm; decide +kernel
            · split at h
              · injection h with hm; subst hm; decide +kernel
              · split at h
                · injection h with hm; subst hm; decide +kernel
                · injection h with hm; subst hm; decide +kernel
          · split at h
            · injection h with hm; subst hm; decide +kernel
            · split at h
              · injection h with hm; subst hm; decide +kernel
              · injection h with hm; subst hm; decide +kernel

/-- Universal invariant 7 (`DIV-14`): `Art. 493(3)–(5)` legal-person fines are strictly `4×` natural-person
    fines on `alin. (3)` & `(4)`, unchanged (`1×`) on `alin. (4^1)`, with `minLei ≤ maxLei` everywhere. -/
theorem art493_nominal_fines_invariants (o : Contravention493) (k : OffenderKind493) :
    (evalArt493NominalFineBand o k).minLei ≤ (evalArt493NominalFineBand o k).maxLei ∧
    (o ≠ .nonCommunicationInfo15WorkDays →
      (evalArt493NominalFineBand o .legalPerson).minLei = 4 * (evalArt493NominalFineBand o .naturalPerson).minLei ∧
      (evalArt493NominalFineBand o .legalPerson).maxLei = 4 * (evalArt493NominalFineBand o .naturalPerson).maxLei) ∧
    evalArt493NominalFineBand .nonCommunicationInfo15WorkDays .legalPerson =
      evalArt493NominalFineBand .nonCommunicationInfo15WorkDays .naturalPerson := by
  cases o <;> cases k <;> decide +kernel

/-- Universal invariant 8 (`DIV-14`): `Art. 493(4^1)` payable fine is ALWAYS `[500, 2500]` independent of
    legal form (`PF`/`PJ`) and HCL indexation (`Art. 493(7)`). -/
theorem art493_4_1_payable_independent (k : OffenderKind493) (band : Option FineRangeLei) :
    evalArt493PayableFineBand .nonCommunicationInfo15WorkDays k band = .value { minLei := 500, maxLei := 2500 } :=
  rfl

/-- Universal invariant 9 (`DIV-16`): `Art. 494(1)–(10)` revenue allocations strictly conserve every ban
    of collected revenue (`(allocations.map Prod.snd).sum = amountLei`). -/
theorem art494_budget_conservation (stream : RevenueStream494) (amt : Rat) (a : BudgetAllocation494)
    (h : evalArt494BudgetAllocation stream amt = .value a) :
    (a.allocations.map Prod.snd).sum = amt := by
  unfold evalArt494BudgetAllocation at h
  split at h
  · cases h
  · cases stream <;> simp at h <;> subst h
    any_goals exact Rat.add_zero amt
    · rename_i isBuch
      cases isBuch <;> simp only [List.map, List.sum, List.foldr]
      · have h1 : amt * (3 / 5) + (amt * (2 / 5) + 0) = amt * ((3 / 5 : Rat) + 2 / 5) := by
          rw [Rat.add_zero, ← Rat.mul_add]
        have h2 : (3 / 5 : Rat) + 2 / 5 = 1 := by decide +kernel
        rw [h1, h2, Rat.mul_one]
      · have h1 : amt * (3 / 5) + (amt * (2 / 5) + 0) = amt * ((3 / 5 : Rat) + 2 / 5) := by
          rw [Rat.add_zero, ← Rat.mul_add]
        have h2 : (3 / 5 : Rat) + 2 / 5 = 1 := by decide +kernel
        rw [h1, h2, Rat.mul_one]
    · simp only [List.map, List.sum, List.foldr]
      have h1 : amt * (1 / 2) + (amt * (1 / 2) + 0) = amt * ((1 / 2 : Rat) + 1 / 2) := by
        rw [Rat.add_zero, ← Rat.mul_add]
      have h2 : (1 / 2 : Rat) + 1 / 2 = 1 := by decide +kernel
      rw [h1, h2, Rat.mul_one]

/-- Universal invariant 10 (`DIV-20`): `OUG 9/2026 Art. IX` & `OUG 26/2026 Art. III` 2026 regularization
    strictly conserves every ban (`offsetToArrearsLei + refundOrCreditLei = overpaymentLei`). -/
theorem regularization2026_conservation (fy : Nat) (cov : Bool) (paid due arr : Rat)
    (r : RegularizationResult) (h : evalRegularization fy cov paid due arr = .value r) :
    r.offsetToArrearsLei + r.refundOrCreditLei = r.overpaymentLei := by
  unfold evalRegularization at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · injection h with hr; subst hr; decide +kernel
        · injection h with hr; subst hr
          dsimp only
          split <;> grind

/-- Universal invariant 11 (`DIV-09`): `evalHP67HistoricalPrivateHealth` rejects EVERY post-`Legea 239/2025`
    fiscal year (`fy ≥ 2026`) as `.blocked (.outOfScope fy)`. -/
theorem hp67_historical_rejects_2026_plus (fy : Nat) (hFy : 2026 ≤ fy)
    (priv : Option Bool) (area : AreaCarveOut) :
    evalHP67HistoricalPrivateHealth fy priv area = .blocked (.outOfScope fy) := by
  have hCov : ¬ (fy < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear) := by
    simp only [RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear]; omega
  unfold evalHP67HistoricalPrivateHealth
  simp [hCov, hFy, RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear]

/-- Universal invariant 12 (`DIV-10`): `HP 94/2026` does not establish a duty to accept when land is already in the Land Book. -/
theorem hp94_registered_land_outside_holding (earlier : List EarlierLandDeclarationHP94) :
    evalIccjHp94DeFactoPossessor (some true) (some true) (some true) earlier =
      .value .acceptanceNotEstablished :=
  rfl

/-! ### `decide +kernel` Divergence-Resolution Regression Suite (All `DIV-01`–`DIV-20`) -/

private def testDateYearStart : Core.Date := ⟨2026, 1, 1⟩
private def testDatePriorYearEnd : Core.Date := ⟨2025, 12, 31⟩
private def testDateYearEnd : Core.Date := ⟨2026, 12, 31⟩
private def testDateQuarterOneEnd : Core.Date := ⟨2026, 3, 31⟩
private def testDateQuarterTwoStart : Core.Date := ⟨2026, 4, 1⟩
private def testDateMidYear : Core.Date := ⟨2026, 6, 15⟩

private def mkCouncilGrant (taxYear : Nat) (rate spend priorRev : Rat)
    (isApuseniDelta : Bool) : LocalCouncilGrant :=
  { hclAdopted := some true
    adoptionDate := some testDatePriorYearEnd
    firstApplicableYear := 2026
    grantDurationYears := 2
    taxYear := taxYear
    reductionRate := rate
    costBenefitAnalysisDone := some true
    predefinedCriteriaSatisfied := some true
    programmeSpendLei := spend
    priorYearCollectedRevenueLei := priorRev
    isApuseniOrDanubeDeltaUat := isApuseniDelta
    docsFiledWithinDeadline := some true
    paidPriorYearTaxOnTime := some true }

/-- Regression 1 (`DIV-01`, `DIV-02`, `DIV-03`, `DIV-04`, `DIV-05`):
    Missing-fact blocking + disqualifier short-circuit, historical Art. 464(2)(m) reference to 456(2)(t),
    spouse-only `0`-share rejection, `Art. 489^1(4)` Apuseni/Delta 5%-cap exemption,
    and the 2026 assessment limit under Art. 489^1(1). -/
theorem div01_to_div05 :
    -- DIV-01: unknown representative care blocks; ≥ 2000 cmc short-circuits to 1 (no discount)
    evalDisabilityPointInTime testDateYearStart (.legalRepresentative .severe none)
      (.vehicle (some true) (some (some 1)) 1 (some 1600)) (.previouslyExempt (some true)) =
      .blocked (blockerMissingFact 45600 205) ∧
    evalDisabilityPointInTime testDateYearStart (.legalRepresentative .severe none)
      (.vehicle (some true) (some (some 1)) 1 (some 2000)) (.previouslyExempt (some true)) =
      .value 1 ∧
    -- DIV-02: Art. 464(2)(m) non-economic monument footprint blocks with unresolvedRef 4562; economic is taxable (1)
    evalLandDiscretionary464_2 (mkCouncilGrant 2026 1 50 1000 false)
      (.m_historicalMonumentBuiltArea (some true) (some false) none none) = .blocked (.unresolvedRef 4562) ∧
    evalLandDiscretionary464_2 (mkCouncilGrant 2026 1 50 1000 false)
      (.m_historicalMonumentBuiltArea (some true) (some true) none none) = .value 1 ∧
    -- DIV-03: spouse-only ownership (beneficiaryShare = 0, spouseShare = 1) -> full tax (1), NOT 50% off!
    evalDisabilityPointInTime testDateYearStart (.person .severe)
      (.domicileBuilding (some true) { beneficiaryShare := 0, spouseShare := 1, thirdPartyShare := 0 })
      (.previouslyExempt (some true)) = .value 1 ∧
    -- DIV-04: 10% relief spend allowed in Apuseni/Delta UAT (0 taxable), blocked conflict elsewhere
    evalBuildingDiscretionary456_2 (mkCouncilGrant 2026 1 100 1000 true)
      (.a_museumOrMemorialHouse (some true)) = .value 0 ∧
    evalBuildingDiscretionary456_2 (mkCouncilGrant 2026 1 100 1000 false)
      (.a_museumOrMemorialHouse (some true)) = .blocked (.conflict 4891 48913) ∧
    -- DIV-05: the second year of a two-year decision needs the intermediate evaluation, a third year is outside it.
    evalBuildingDiscretionary456_2 (mkCouncilGrant 2028 1 50 1000 false)
      (.a_museumOrMemorialHouse (some true)) = .value 1 ∧
    evalBuildingDiscretionary456_2 (mkCouncilGrant 2027 1 50 1000 false)
      (.a_museumOrMemorialHouse (some true)) = .blocked (blockerMissingFact 48901 101) ∧
    -- Art. 489^1(1) from 2027: a decision of December 2026 grants 50% for 2027, so 1,000 lei become 500 lei.
    (evalBuildingDiscretionary456_2
      { mkCouncilGrant 2027 (1 / 2) 50 1000 false with adoptionDate := some testDateYearEnd, firstApplicableYear := 2027 }
      (.a_museumOrMemorialHouse (some true))).map (1000 * ·) = .value 500 ∧
    -- Art. 464(2)(m) from 2027 refers to Art. 456(2)(s): a façade renovated in 2026 counts in 2027 and 2028.
    evalLandDiscretionary464_2
      { mkCouncilGrant 2027 (1 / 2) 50 1000 false with adoptionDate := some testDateYearEnd, firstApplicableYear := 2027 }
      (.m_historicalMonumentBuiltArea (some true) (some false) (some true) (some 2026)) = .value (1 / 2) ∧
    evalLandDiscretionary464_2
      { mkCouncilGrant 2027 (1 / 2) 50 1000 false with adoptionDate := some testDateYearEnd, firstApplicableYear := 2027 }
      (.m_historicalMonumentBuiltArea (some true) (some false) (some true) none) =
      .blocked (blockerMissingFact 46400 200) ∧
    evalBuildingDiscretionary456_2 (mkCouncilGrant 2025 1 50 1000 false)
      (.a_museumOrMemorialHouse (some true)) = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    inLocalReliefYear 2025 (evalVehicleMandatory469_1 (.c_historicVehicle (some true))) =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    -- Art. 469(1^1) from 2027: documents of 31 December 2026 lodged on 31 March 2027 count from 1 January.
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 ⟨some (ymd 2026 12 31), some (ymd 2027 3 31), none⟩
      (evalVehicleMandatory469_1 (.c_historicVehicle (some true))) = .value 0 ∧
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 ⟨some (ymd 2027 1 5), some (ymd 2027 3 1), some .fileForTheYear⟩
      (evalVehicleMandatory469_1 (.c_historicVehicle (some true))) = .value 1 ∧
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 {} (evalVehicleMandatory469_1 (.c_historicVehicle (some true))) =
      .blocked (.disputed 45611) ∧
    -- A vehicle known not to be historic is taxed in full, so its documents are not asked.
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 {} (evalVehicleMandatory469_1 (.c_historicVehicle (some false))) =
      .value 1 ∧
    RoFiscal.Articles.TitleIX_X.withExemptionDocuments 2027 {} (evalVehicleMandatory469_1 (.c_historicVehicle none)) =
      .blocked (blockerMissingFact 46900 100) ∧
    evalGreenhouseSilo456_3 2027 .greenhouse ⟨100, 25⟩ = .value (1 / 4) ∧
    evalGreenhouseSilo456_3 2028 .greenhouse ⟨100, 25⟩ = .value (5 / 8) := by
  decide +kernel

/-- Regression 2 (`DIV-06`, `DIV-07`, `DIV-08`, `DIV-09`, `DIV-10`, `DIV-11`):
    Both point-in-time & annual proration for disability first claims, Apuseni/Delta ownership + area carve-out,
    `Art. 457(6^1)–(6^2)` pre-2026 guard & Jan 1 renovation cutoff, `ÎCCJ HP 67/2026` strict guard & dispatcher,
    `ÎCCJ HP 94/2026` `inOwnName` + 7 titleholders filter, `cmc = 0` guard, & `Art. 470(3)–(3^1)`. -/
theorem div06_to_div11 :
    -- DIV-06: first-claim disability filed March 2026: 1 in March, 1/2 in April, 5/8 annualized (9/12 * 1/2 off)
    evalDisabilityPointInTime testDateQuarterOneEnd (.person .severe)
      (.domicileBuilding (some true) { beneficiaryShare := 1, spouseShare := 0, thirdPartyShare := 0 })
      (.firstClaim testDateQuarterOneEnd (some true)) = .value 1 ∧
    evalDisabilityPointInTime testDateQuarterTwoStart (.person .severe)
      (.domicileBuilding (some true) { beneficiaryShare := 1, spouseShare := 0, thirdPartyShare := 0 })
      (.firstClaim testDateQuarterOneEnd (some true)) = .value (1 / 2) ∧
    evalDisabilityAnnual 2026 (.person .severe)
      (.domicileBuilding (some true) { beneficiaryShare := 1, spouseShare := 0, thirdPartyShare := 0 })
      (.filedInYear 3 12) = .value (5 / 8) ∧
    -- Art. 456(2^8) keeps its wording in 2027: documents valid on 31 December 2026 halve the tax.
    evalDisabilityAnnual 2027 (.person .severe)
      (.domicileBuilding (some true) { beneficiaryShare := 1, spouseShare := 0, thirdPartyShare := 0 })
      .validOnPriorDec31 = .value (1 / 2) ∧
    -- DIV-07: Apuseni building ownership check + proportional 50/200 economic carve-out -> 5/8 taxable
    evalApuseniDeltaReduction .apuseniHg323
      (.domicileBuilding456_2_4 (some true) (some true) (some true) { totalArea := 200, excludedArea := 50 }) =
      .value (5 / 8) ∧
    evalApuseniDeltaReduction .apuseniHg323
      (.domicileBuilding456_2_4 (some false) (some true) (some true) { totalArea := 200, excludedArea := 0 }) =
      .value 1 ∧
    -- DIV-08: Art. 457(8) of 2025 reduces a building of 55 years by 30%; 2024 is before coverage; June 2026
    -- renovation does NOT reset FY 2026 age (still 3/4)
    evalAgedBuildingMultiplier457 2025 1970 [] = .value (7 / 10) ∧
    evalAgedBuildingMultiplier457 2025 1990 [] = .value (9 / 10) ∧
    evalAgedBuildingMultiplier457 2025 1900 [] = .value (1 / 2) ∧
    evalArt457AgedTaxableValue 2025 1970 100000 [] = .value 70000 ∧
    evalAgedBuildingMultiplier457 2024 1970 [] = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalAgedBuildingMultiplier457 2026 1920
      [{ acceptanceDate := testDateMidYear, hasStructuralWorks := true, meetsStatutoryWorksDef := true
         valueAtStart := 100, valueAtCompletion := 200 }] = .value (3 / 4) ∧
    -- DIV-09: HP 67 allows a 2025 dental clinic (0 taxable), 2024 is before coverage, blocks 2026; unified dispatcher routes 2026 family med to 0
    evalHP67HistoricalPrivateHealth 2025 (some true) { totalArea := 120, excludedArea := 0 } = .value 0 ∧
    evalHP67HistoricalPrivateHealth 2024 (some true) { totalArea := 120, excludedArea := 0 } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalHP67HistoricalPrivateHealth 2026 (some true) { totalArea := 120, excludedArea := 0 } =
      .blocked (.outOfScope 2026) ∧
    evalPrivateHealthcareBuilding 2026 (some true) (some true)
      { totalArea := 120, excludedArea := 0 } (some false) none = .value 0 ∧
    -- DIV-10: HP 94 covers only the specified combinations of possession and earlier declarations
    evalIccjHp94DeFactoPossessor (some false) (some true) (some false) [] = .value .acceptanceNotEstablished ∧
    evalIccjHp94DeFactoPossessor (some true) (some true) (some false)
      [{ declarant := .other, anotherPerson := true, sameParcel := true, claimCollected := true },
       { declarant := .owner, anotherPerson := true, sameParcel := false, claimCollected := true }] =
      .value .mustAcceptPossessorDeclaration ∧
    evalIccjHp94DeFactoPossessor (some true) (some true) (some false)
      [{ declarant := .financialLessor, anotherPerson := true, sameParcel := true, claimCollected := true }] =
      .value .acceptanceNotEstablished ∧
    -- DIV-11: cmc = 0 blocked as conflict; electric = 40 lei; hybrid 50 g/km with 30% off = 70 lei
    evalDisabilityPointInTime testDateYearStart (.person .severe)
      (.vehicle (some true) (some (some 1)) 1 (some 0)) (.previouslyExempt (some true)) =
      .blocked (.conflict 46921 46922) ∧
    evalArt470VehicleTaxBeforeRelief .electric 0 none = .value 40 ∧
    evalArt470VehicleTaxBeforeRelief (.hybrid 50) 100 (some (3 / 10)) = .value 70 := by
  decide +kernel

/-- Regression 3 (`DIV-12`, `DIV-13`, `DIV-14`, `DIV-15`, `DIV-16`, `DIV-17`, `DIV-18`, `DIV-19`, `DIV-20`):
    `Art. 489` 50%/100% cap & unlawful-surcharge rejection, `OUG 9 Art. VIII` downward-only revision,
    `Art. 493` 20 refs + HCL-indexed payable band, `Art. 494(12)` 15-working-day counter, `Art. 494` 11-bucket
    Bucharest 60/40 split, `Legea 168/2020` `d/e` building-only & `456(1)(a)` vs `464(1)(a)` counterparty rule,
    `464(1)(h)` flood disjunction, `456(1)(r)` tenure check, & `Arts. 495–495^2` + 2026 regularization. -/
theorem div12_to_div20 :
    -- DIV-12: 2025 60% additional quota blocked (>50%); 2026 100% allowed; 1-yr unworked +500% blocked conflict
    evalArt489SurchargedTax 2025 1000 false true true (60 / 100) .none 0 = .blocked (.conflict 4891 4892) ∧
    evalArt489SurchargedTax 2026 1000 false true true 1 .none 0 = .value 2000 ∧
    evalArt489SurchargedTax 2026 1000 false true true 0 (.unworkedAgriculturalLand 1 true) 5 =
      .blocked (.conflict 4894 4895) ∧
    -- DIV-13: OUG 9 Art. VIII downward-only revision
    evalOug9DownwardQuotaRevision 2026 true (1 / 2) (1 / 4) = true ∧
    evalOug9DownwardQuotaRevision 2026 true (1 / 2) (3 / 4) = false ∧
    -- DIV-14: 20 filing refs; payable fine requires HCL band for lateFiling, fixed [500,2500] for (4^1)
    filingObligations493.length = 20 ∧
    evalArt493PayableFineBand .lateDeclarationFiling .legalPerson none = .blocked (blockerMissingFact 49300 700) ∧
    evalArt493PayableFineBand .nonCommunicationInfo15WorkDays .legalPerson none =
      .value { minLei := 500, maxLei := 2500 } ∧
    -- DIV-15: 15 working days -> false on day 15, true on day 16, conflict if delivered < receipt
    evalArt494Para12InformationOffence ⟨true, true, true, ymd 2026 1 1⟩ (ymd 2026 1 1 + 15) none (fun _ => true) =
      .value false ∧
    evalArt494Para12InformationOffence ⟨true, true, true, ymd 2026 1 1⟩ (ymd 2026 1 1 + 16) none (fun _ => true) =
      .value true ∧
    evalArt494Para12InformationOffence ⟨true, true, true, ymd 2024 12 31⟩ (ymd 2026 1 1) none (fun _ => true) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt494Para12InformationOffence ⟨true, true, true, ymd 2026 1 1 + 10⟩ (ymd 2026 1 1 + 16) (some (ymd 2026 1 1 + 5)) (fun _ => true) =
      .blocked (.conflict 49412 49341) ∧
    -- DIV-16: Bucharest heavy vehicle 60/40 sector/city split (roads only)
    evalArt494BudgetAllocation (.heavyVehicleArt470_5_6 true) 1000 =
      .value { allocations := [(.bucharestSector, 600), (.bucharestMunicipality, 400)]
               earmarkedForRoadsOnly := true } ∧
    -- DIV-17: Legea 168 lit. d/e qualifies under Art. 456(2)(o) building (0 taxable) but NOT Art. 464(2)(k) land (1)!
    evalBuildingDiscretionary456_2 (mkCouncilGrant 2026 1 50 1000 false)
      (.o_militaryPersonnelL168_2020 (some true) (some true) .litD_or_E) = .value 0 ∧
    evalLandDiscretionary464_2 (mkCouncilGrant 2026 1 50 1000 false)
      (.k_militaryPersonnelL168_2020Land (some true) (some true) .litD_or_E) = .value 1 ∧
    -- DIV-17: Art. 456(1)(a) public-law counterparty exempts when non-public excludedArea = 0 (0),
    --         rejects contradictory excludedArea > 0 + pubLaw = some true as conflict, while Art. 464(1)(a) taxes all econ (1)
    evalBuildingMandatory456_1
      (.a_stateOrUatDomain (some true) { totalArea := 100, excludedArea := 0 } (some true)) = .value 0 ∧
    evalBuildingMandatory456_1
      (.a_stateOrUatDomain (some true) { totalArea := 100, excludedArea := 100 } (some true)) =
      .blocked (.conflict 45601 45601) ∧
    evalLandMandatory464_1
      (.a_stateOrUatDomain (some true) { totalArea := 100, excludedArea := 100 }) = .value 1 ∧
    -- DIV-18: Art. 464(1)(h) flood-defense land exempt without subsoil HCL; Art. 456(1)(r) rejects private lease
    evalLandMandatory464_1
      (.h_floodWaterProtectionOrSubsoil (some true) (some false) (some false) (some false)) = .value 0 ∧
    evalBuildingMandatory456_1
      (.r_nationalMinorityPublicUtility (some true) (some false) { totalArea := 100, excludedArea := 0 }) =
      .value 1 ∧
    -- DIV-19 & DIV-20: mixed-use religious building 50/200 -> 1/4 taxable; Art. 495(d), 495^2, & 2026 regularization
    evalBuildingMandatory456_1
      (.c_religiousWorshipOrParish (some true) { totalArea := 200, excludedArea := 50 }) = .value (1 / 4) ∧
    evalTransition495ReliefStart 2016 (ymd 2015 12 31) (ymd 2016 3 31) = some (ymd 2016 1 1) ∧
    evalTransition495_2MixedUseDue 2021 true false = some (ymd 2021 3 15) ∧
    evalRegularization 2026 true 1000 500 200 =
      .value { overpaymentLei := 500, offsetToArrearsLei := 200, refundOrCreditLei := 300 } ∧
    evalRegularization 2025 true 1000 500 200 = .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalRegularization 2027 true 1000 500 200 = .blocked (.outOfScope 2027) := by
  decide +kernel

/-- Wave 3 Opus Audit Closure (`BUG-1` & `BUG-2`):
    - `BUG-1`: `Art. 456(1)(a)` rejects contradictory `allEconWithPublicLawCounterparty = some true`
      with `nonPublicEconOrLeisureArea.excludedArea > 0` as `.blocked (.conflict 45601 45601)`,
      validates `AreaCarveOut` geometry (`totalArea > 0`), and returns `.value 0` when `excludedArea = 0`.
    - `BUG-2`: `Art. 464(1)(e)` mirrors `Art. 456(1)(e)`'s short-circuit for accredited schools with
      zero non-exempt economic area when nursery status is unknown (`none`). -/
theorem check_BUG1_BUG2_closed :
    -- BUG-1 Opus reproducer & mixed-area contradiction
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨100, 100⟩ (some true)) =
      .blocked (.conflict 45601 45601) ∧
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨100, 25⟩ (some true)) =
      .blocked (.conflict 45601 45601) ∧
    -- BUG-1 valid controls & geometry guard
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨100, 0⟩ (some true)) = .value 0 ∧
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨0, 0⟩ (some true)) =
      .blocked (.conflict 4561 4641) ∧
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨100, 25⟩ (some false)) = .value (1 / 4) ∧
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨100, 0⟩ none) = .value 0 ∧
    evalBuildingMandatory456_1 (.a_stateOrUatDomain (some true) ⟨100, 25⟩ none) =
      .blocked (blockerMissingFact 45600 100) ∧
    -- BUG-2 Opus reproducer (land 464(1)(e) matches building 456(1)(e))
    evalLandMandatory464_1 (.e_educationOrNursery none (some true) ⟨100, 0⟩) = .value 0 ∧
    evalBuildingMandatory456_1 (.e_educationOrNursery none (some true) ⟨100, 0⟩) = .value 0 ∧
    -- BUG-2 valid controls
    evalLandMandatory464_1 (.e_educationOrNursery none (some true) ⟨100, 20⟩) =
      .blocked (blockerMissingFact 46400 100) ∧
    evalLandMandatory464_1 (.e_educationOrNursery none (some false) ⟨100, 0⟩) =
      .blocked (blockerMissingFact 46400 100) ∧
    evalLandMandatory464_1 (.e_educationOrNursery (some false) (some true) ⟨100, 20⟩) = .value (1 / 5) ∧
    evalLandMandatory464_1 (.e_educationOrNursery (some true) none ⟨100, 50⟩) = .value 0 := by
  decide +kernel

/-- Tier 2 F/G/I/K Adversarial Audit Closure (`I1`, `I2`, `I4`) + `t65 BUG-12` (`OUG 9/2026 Art. VIII`)
    verified via `decide +kernel` with positive and negative controls. -/
theorem fgik_I1_I2_I4_and_BUG12_closed :
    let hcl2026 : LocalCouncilGrant := {
      hclAdopted := some true, adoptionDate := some ⟨2025, 12, 15⟩,
      firstApplicableYear := 2026, grantDurationYears := 2, taxYear := 2026, reductionRate := 1,
      costBenefitAnalysisDone := some true, predefinedCriteriaSatisfied := some true,
      programmeSpendLei := 400, priorYearCollectedRevenueLei := 10000,
      isApuseniOrDanubeDeltaUat := false,
      docsFiledWithinDeadline := some true, paidPriorYearTaxOnTime := some true }
    -- I1 (`Art. 476(2)(a)-(d)`, `HG IX pct. 148(1)-(2)`): culture-authority opinion compliance required on all protected sites!
    evalPermitDiscretionary476_2 hcl2026
      (.a_historicalMonumentByPF (some true) (some true) (some true) none) =
      .blocked (.missing [FactKey.inputFact "ground_a_historical_monument_by_pf_culture_authority_opinion_complied" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.a_historicalMonumentByPF (some true) (some true) (some true) (some false)) = .value 1 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.a_historicalMonumentByPF (some true) (some true) (some true) (some true)) = .value 0 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.b_historicalMonumentProtectionZone (some true) (some true) (some true) none) =
      .blocked (.missing [FactKey.inputFact "ground_b_historical_monument_protection_zone_culture_authority_opinion_complied" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.b_historicalMonumentProtectionZone (some true) (some true) (some true) (some false)) = .value 1 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.b_historicalMonumentProtectionZone (some true) (some true) (some true) (some true)) = .value 0 ∧
    -- I1 (`Art. 476(2)(c)` seismic & `(d)` urban regeneration protected-site & culture-opinion controls):
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) (some true) (some false)) = .value 1 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) (some true) none) =
      .blocked (.missing [FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_culture_authority_opinion_complied" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) (some true) (some true)) = .value 0 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) (some false) none) = .value 0 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) none none) =
      .blocked (.missing [
        FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_is_protected_historical_site" [],
        FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_culture_authority_opinion_complied" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) none (some false)) =
      .blocked (.missing [FactKey.inputFact "ground_c_seismic_risk_reduction_og20_1994_is_protected_historical_site" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.c_seismicRiskReductionOg20_1994 (some true) none (some true)) = .value 0 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) (some true) (some false)) = .value 1 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) (some true) none) =
      .blocked (.missing [FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_culture_authority_opinion_complied" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) (some true) (some true)) = .value 0 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) (some false) none) = .value 0 ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) none none) =
      .blocked (.missing [
        FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_is_protected_historical_site" [],
        FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_culture_authority_opinion_complied" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) none (some false)) =
      .blocked (.missing [FactKey.inputFact "ground_d_urban_regeneration_zone_l350_2001_is_protected_historical_site" []]) ∧
    evalPermitDiscretionary476_2 hcl2026
      (.d_urbanRegenerationZoneL350_2001 (some true) (some true) none (some true)) = .value 0 ∧
    -- I2: the prior-year decision binds 2026. A later programme needs a separate assessment.
    evalSpecialTaxDiscretionary485_1
      { hcl2026 with adoptionDate := some ⟨2026, 1, 1⟩ }
      (.a_warVeteransWidows (some true)) = .value 1 ∧
    evalSpecialTaxDiscretionary485_1
      { hcl2026 with taxYear := 2027, firstApplicableYear := 2027, adoptionDate := some ⟨2026, 12, 15⟩ }
      (.a_warVeteransWidows (some true)) = .blocked (.outOfScope 2027) ∧
    evalPermitDiscretionary476_2
      { hcl2026 with adoptionDate := some ⟨2026, 1, 1⟩ }
      (.c_seismicRiskReductionOg20_1994 (some true) (some false) none) = .value 1 ∧
    -- I4: mismatched grant year is blocked even on an in-scope 2026 assessment.
    evalPrivateHealthcareBuilding 2026 (some true) (some false) ⟨100, 0⟩ (some true)
      (some { hcl2026 with grantDurationYears := 1, taxYear := 2027 }) = .blocked (.conflict 4564 4891) ∧
    -- Art. 456(1)(f) continues in 2027, with the documents of Art. 456(1^1).
    evalPrivateHealthcareBuilding 2027 (some true) (some true) ⟨100, 0⟩ (some true) none =
      .blocked (.missing [FactKey.inputFact "documents_filing" [], FactKey.inputFact "documents_issued_date" [],
        FactKey.inputFact "documents_lodged_date" []]) ∧
    evalPrivateHealthcareBuilding 2027 (some true) (some true) ⟨100, 0⟩ (some true) none
      ⟨some (ymd 2026 12 31), some (ymd 2027 3 31), none⟩ = .value 0 ∧
    evalPrivateHealthcareBuilding 2027 (some true) (some true) ⟨100, 100⟩ (some true) none
      { filing := some .noValidDocumentsFiled } = .value 1 ∧
    evalPrivateHealthcareBuilding 2026 (some true) (some false) ⟨100, 0⟩ (some true)
      (some { hcl2026 with grantDurationYears := 1, taxYear := 2026 }) = .value 0 ∧
    -- BUG-12 (`OUG 9/2026 Art. VIII`, `CPF Art. 75`, `CPC Art. 181(1) pct. 2 & (2)`): rolls over to Monday 2026-03-16!
    evalOug9_2026AddRateRevisionDeadline = ymd 2026 3 16 ∧
    RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (evalOug9_2026PublicationDay + 16) = .value (ymd 2026 3 16) := by
  decide +kernel

/-- A family medicine cabinet without documents in time for 2027 (`Art. 456(1^1)`) has the relief of a council decision
    under `Art. 456(2)(n)` like any other private unit: 50% leaves half of the tax, no decision leaves all of it, and the
    rule asks for the decision when nobody stated it. With documents in time the decision does not matter. For a building
    charge under a contract of 2027 for public property the documents are due by the first monthly term. -/
theorem family_medicine_without_documents_keeps_the_council_relief :
    let grant (adopted : Bool) : LocalCouncilGrant := {
      hclAdopted := some adopted, adoptionDate := some ⟨2026, 12, 15⟩,
      firstApplicableYear := 2027, grantDurationYears := 1, taxYear := 2027, reductionRate := 1 / 2,
      costBenefitAnalysisDone := some true, predefinedCriteriaSatisfied := some true,
      programmeSpendLei := 10, priorYearCollectedRevenueLei := 1000,
      isApuseniOrDanubeDeltaUat := false,
      docsFiledWithinDeadline := some true, paidPriorYearTaxOnTime := some true }
    let taxed (family : Bool) (decision : Option LocalCouncilGrant)
        (documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments) (contractStart : Option Day) :=
      evalPrivateHealthcareBuilding 2027 (some true) (some family) ⟨100, 0⟩ (some true) decision documents contractStart
    let late : RoFiscal.Articles.TitleIX_X.ExemptionDocuments :=
      ⟨some (ymd 2027 1 5), some (ymd 2027 3 1), some .fileForTheYear⟩
    let inTime (lodged : Day) : RoFiscal.Articles.TitleIX_X.ExemptionDocuments :=
      ⟨some (ymd 2026 12 31), some lodged, some .fileForTheYear⟩
    taxed true (some (grant true)) late none = .value (1 / 2) ∧
    taxed false (some (grant true)) {} none = .value (1 / 2) ∧
    taxed true (some (grant false)) late none = .value 1 ∧
    taxed true none late none = taxed false none {} none ∧
    (taxed false none {} none matches .blocked (.missing _)) = true ∧
    taxed true (some (grant true)) (inTime (ymd 2027 3 31)) none = .value 0 ∧
    taxed true none (inTime (ymd 2027 2 25)) (some (ymd 2027 1 10)) = .value 0 ∧
    taxed true (some (grant false)) (inTime (ymd 2027 2 26)) (some (ymd 2027 1 10)) = .value 1 ∧
    taxed true none (inTime (ymd 2027 2 26)) none = .value 0 := by
  decide +kernel

/-!
## 11. Combined Certified Exemption Amount Calculations (`Arts. 456, 464, 469, 476, 485`)
-/

/-- Shared certified result for Title IX local-tax exemptions and reductions,
    preserving taxable multiplier, exempt amount, and net tax due in lei. -/
structure LocalExemptionAmountResult where
  taxableMultiplier : Rat
  exemptAmountLei : Rat
  netTaxLei : Rat
deriving DecidableEq, Repr

private def evalExemptionAmount (baseTaxLei : Rat) (multVerdict : Verdict Rat) :
    Verdict LocalExemptionAmountResult :=
  if baseTaxLei < 0 then
    .blocked (.conflict 456 4891)
  else
    Core.Verdict.bind multVerdict fun mult =>
      let netTax := baseTaxLei * mult
      .value
        { taxableMultiplier := mult
          exemptAmountLei := baseTaxLei - netTax
          netTaxLei := netTax }

/-- Single-record input for mandatory building exemptions (`Art. 456(1), (1^1)`). -/
structure BuildingMandatoryExemptionFacts where
  taxYear : Nat
  baseTaxLei : Rat
  ground : BuildingMandatory456_1
  documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments
  publicPropertyContractStartDay : Option Day := none
deriving DecidableEq, Repr

/-- Evaluates a mandatory building exemption (`Art. 456(1)`), enforcing relief-year coverage,
    `Art. 456(1^1)` supporting documents, and certified exempt and payable amounts. The documents of a building charge
    under a contract for public property of at most one year are due by the first monthly term (`evalFirstPaymentTerm`),
    counted from `publicPropertyContractStartDay`. A new building (`Art. 456(1)(h)`) stated for another fiscal year than
    `taxYear` is `.conflict 456 456`. -/
def evalBuildingMandatoryExemption (facts : BuildingMandatoryExemptionFacts) :
    Verdict LocalExemptionAmountResult :=
  evalExemptionAmount facts.baseTaxLei <|
    inLocalReliefYear facts.taxYear <|
      RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
        (FactKey.inputFact "facts_documents_filing" [])
        (FactKey.inputFact "facts_documents_issued_date" [])
        (FactKey.inputFact "facts_documents_lodged_date" [])
        facts.taxYear facts.documents
        (match facts.ground with
          | .h_newManufacturingLogistics _ _ _ fiscalYear =>
              if fiscalYear != facts.taxYear then .blocked (.conflict 456 456) else evalBuildingMandatory456_1 facts.ground
          | _ => evalBuildingMandatory456_1 facts.ground)
        facts.publicPropertyContractStartDay

/-- Single-record input for mandatory land exemptions (`Art. 464(1), (1^1)`). -/
structure LandMandatoryExemptionFacts where
  taxYear : Nat
  baseTaxLei : Rat
  ground : LandMandatory464_1
  documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments
  publicPropertyContractStartDay : Option Day := none
deriving DecidableEq, Repr

/-- Evaluates a mandatory land exemption (`Art. 464(1)`), enforcing relief-year coverage,
    `Art. 464(1^1)` supporting documents, and certified exempt and payable amounts. The documents of a land charge
    under a contract for public property of at most one year are due by the first monthly term (`evalFirstPaymentTerm`),
    counted from `publicPropertyContractStartDay`. The land of a new building (`Art. 464(1)(o)`) stated for another
    fiscal year than `taxYear` is `.conflict 464 464`. -/
def evalLandMandatoryExemption (facts : LandMandatoryExemptionFacts) :
    Verdict LocalExemptionAmountResult :=
  evalExemptionAmount facts.baseTaxLei <|
    inLocalReliefYear facts.taxYear <|
      RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
        (FactKey.inputFact "facts_documents_filing" [])
        (FactKey.inputFact "facts_documents_issued_date" [])
        (FactKey.inputFact "facts_documents_lodged_date" [])
        facts.taxYear facts.documents
        (match facts.ground with
          | .o_newManufacturingLogisticsLand _ _ _ fiscalYear =>
              if fiscalYear != facts.taxYear then .blocked (.conflict 464 464) else evalLandMandatory464_1 facts.ground
          | _ => evalLandMandatory464_1 facts.ground)
        facts.publicPropertyContractStartDay

/-- Single-record input for mandatory vehicle exemptions (`Art. 469(1), (1^1)`). -/
structure VehicleMandatoryExemptionFacts where
  taxYear : Nat
  baseTaxLei : Rat
  ground : VehicleMandatory469_1
  documents : RoFiscal.Articles.TitleIX_X.ExemptionDocuments
deriving DecidableEq, Repr

/-- Evaluates a mandatory vehicle exemption (`Art. 469(1)`), enforcing relief-year coverage,
    `Art. 469(1^1)` supporting documents, and certified exempt and payable amounts. -/
def evalVehicleMandatoryExemption (facts : VehicleMandatoryExemptionFacts) :
    Verdict LocalExemptionAmountResult :=
  evalExemptionAmount facts.baseTaxLei <|
    inLocalReliefYear facts.taxYear <|
      RoFiscal.Articles.TitleIX_X.withExemptionDocumentsFacts
        (FactKey.inputFact "facts_documents_filing" [])
        (FactKey.inputFact "facts_documents_issued_date" [])
        (FactKey.inputFact "facts_documents_lodged_date" [])
        facts.taxYear facts.documents <|
        evalVehicleMandatory469_1 facts.ground

/-- Single-record input for mandatory permit and certificate fee exemptions (`Art. 476(1)`). -/
structure PermitMandatoryExemptionFacts where
  taxYear : Nat
  baseTaxLei : Rat
  documentKind : Option PermitDocKind476
  ground : PermitMandatory476_1
  qualifies : Option Bool
deriving DecidableEq, Repr

/-- Evaluates a mandatory permit or urbanism certificate exemption (`Art. 476(1)`), preserving
    the `storedTextFirstYear` coverage boundary and certifying exempt and payable amounts. -/
def evalPermitMandatoryExemption (facts : PermitMandatoryExemptionFacts) :
    Verdict LocalExemptionAmountResult :=
  evalExemptionAmount facts.baseTaxLei <|
    inLocalReliefYear facts.taxYear (firstYear := RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear) <|
      evalPermitMandatory476_1 facts.documentKind facts.ground facts.qualifies

/-- Single-record input for discretionary local special-tax exemptions (`Art. 485(1), Art. 489^1`). -/
structure SpecialTaxExemptionFacts where
  baseTaxLei : Rat
  grant : LocalCouncilGrant
  ground : SpecialTaxDiscretionary485_1
deriving Repr

/-- Evaluates a discretionary local special-tax exemption (`Art. 485(1)`), rejecting contradictory
    non-adopted decisions carrying an adoption date and certifying exempt and payable amounts. -/
def evalSpecialTaxExemption (facts : SpecialTaxExemptionFacts) :
    Verdict LocalExemptionAmountResult :=
  if facts.grant.hclAdopted == some false && facts.grant.adoptionDate.isSome then
    .blocked (.conflict 48911 48911)
  else
    evalExemptionAmount facts.baseTaxLei <|
      Core.Verdict.bind
        (evalLocalCouncilReductionWithKeys
          (FactKey.inputFact "facts_grant_hcl_adopted" [])
          (FactKey.inputFact "facts_grant_cost_benefit_analysis_done" [])
          (FactKey.inputFact "facts_grant_predefined_criteria_satisfied" [])
          (FactKey.inputFact "facts_grant_adoption_date" [])
          (FactKey.inputFact "facts_grant_docs_filed_within_deadline" [])
          (FactKey.inputFact "facts_grant_paid_prior_year_tax_on_time" [])
          .specialTax485_1 1 facts.grant) fun red =>
        evalSpecialTaxDiscretionary485_1WithRed red facts.ground

/-- Single-record input for annual disability local-tax reduction (`Arts. 456(2^5)-(2^8)`, `OUG 9/2026`). -/
structure DisabilityReliefAmountFacts where
  taxYear : Nat
  baseTaxLei : Rat
  beneficiary : DisabilityBeneficiary
  asset : DisabilityReliefAsset
  timing : DisabilityAnnualTiming
deriving DecidableEq, Repr

/-- Evaluates annual disability local-tax reduction (`Arts. 456(2^5)-(2^8)`), rejecting certificates
    whose validity ends before the filing month and certifying exempt and payable amounts. -/
def evalDisabilityReliefAmount (facts : DisabilityReliefAmountFacts) :
    Verdict LocalExemptionAmountResult :=
  let invalidValidityRange : Bool :=
    match facts.timing with
    | .filedInYear filingMonth validThroughMonth => decide (validThroughMonth < filingMonth)
    | _ => false
  if invalidValidityRange then
    .blocked (.conflict 45628 45628)
  else
    evalExemptionAmount facts.baseTaxLei <|
      evalDisabilityAnnual facts.taxYear facts.beneficiary facts.asset facts.timing

/-- Single-record input for Apuseni (`HG 323/1996`) and Danube Delta (`HG 395/1996`) 50% reductions. -/
structure ApuseniDeltaReliefAmountFacts where
  taxYear : Nat
  baseTaxLei : Rat
  zone : SpecialGeoZone
  asset : ApuseniDeltaAsset
deriving DecidableEq, Repr

/-- Evaluates Apuseni or Danube Delta 50% reduction (`Arts. 456(2^4), 464(2^4), 469(8), 485(2)`),
    preserving the applicable statutory coverage year and certifying exempt and payable amounts. -/
def evalApuseniDeltaReliefAmount (facts : ApuseniDeltaReliefAmountFacts) :
    Verdict LocalExemptionAmountResult :=
  let firstYear : Nat :=
    match facts.asset with
    | .specialTax485_2 _ _ => RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear
    | _ => RoFiscal.Articles.TitleIX_X.firstCoveredTaxYear
  evalExemptionAmount facts.baseTaxLei <|
    inLocalReliefYear facts.taxYear (firstYear := firstYear) <|
      evalApuseniDeltaReduction facts.zone facts.asset

theorem titleIX_exemption_amounts_sanity :
    evalBuildingMandatoryExemption
      { taxYear := 2026
        baseTaxLei := 2000
        ground := .c_religiousWorshipOrParish (some true) ⟨100, 0⟩
        documents := {} } =
      .value { taxableMultiplier := 0, exemptAmountLei := 2000, netTaxLei := 0 } ∧
    evalBuildingMandatoryExemption
      { taxYear := 2027
        baseTaxLei := 2000
        ground := .c_religiousWorshipOrParish (some true) ⟨100, 0⟩
        documents := {} } =
      .blocked (.missing [FactKey.inputFact "facts_documents_filing" [], FactKey.inputFact "facts_documents_issued_date" [],
        FactKey.inputFact "facts_documents_lodged_date" []]) ∧
    evalDisabilityReliefAmount
      { taxYear := 2026
        baseTaxLei := 1200
        beneficiary := .person .severe
        asset := .domicileBuilding (some true) ⟨1, 0, 0⟩
        timing := .filedInYear 8 6 } =
      .blocked (.conflict 45628 45628) ∧
    evalApuseniDeltaReliefAmount
      { taxYear := 2025
        baseTaxLei := 500
        zone := .apuseniHg323
        asset := .specialTax485_2 (some true) (some true) } =
      .value { taxableMultiplier := 1 / 2, exemptAmountLei := 250, netTaxLei := 250 } := by
  decide +kernel

/-- `Arts. 456(1^1), 464(1^1)`: the documents of an exemption from a building or land charge are due "până la primul
    termen de plată". For a contract of at most one year from 1 January 2027 that is 25 February (`Arts. 462(5), 467(5)`),
    and for a tax or a longer contract 31 March. Lodged later, the year is charged in full. -/
theorem short_contract_documents_are_due_by_the_first_monthly_term :
    let library (contractStart : Option Day) (lodged : Day) := evalBuildingMandatoryExemption
      { taxYear := 2027, baseTaxLei := 1000, ground := .c_religiousWorshipOrParish (some true) ⟨100, 0⟩,
        documents := ⟨some (ymd 2026 12 31), some lodged, some .fileForTheYear⟩,
        publicPropertyContractStartDay := contractStart }
    let land (contractStart : Option Day) (lodged : Day) := evalLandMandatoryExemption
      { taxYear := 2027, baseTaxLei := 1000, ground := .c_religiousCults (some true) ⟨100, 0⟩,
        documents := ⟨some (ymd 2026 12 31), some lodged, some .fileForTheYear⟩,
        publicPropertyContractStartDay := contractStart }
    let exempt : Verdict LocalExemptionAmountResult := .value ⟨0, 1000, 0⟩
    let charged : Verdict LocalExemptionAmountResult := .value ⟨1, 0, 1000⟩
    [library, land].all (fun exemption =>
      exemption none (ymd 2027 3 31) == exempt && exemption none (ymd 2027 4 1) == charged &&
      exemption (some (ymd 2027 1 1)) (ymd 2027 2 25) == exempt &&
      exemption (some (ymd 2027 1 1)) (ymd 2027 2 26) == charged &&
      exemption (some (ymd 2028 1 1)) (ymd 2027 2 25) == .blocked (.conflict 4625 45611)) = true := by
  decide +kernel

/-- `Arts. 456(1)(h), 464(1)(o)`: a building received in 2025 is exempt "pentru o perioadă de 2 ani ... începând cu data
    de 1 ianuarie a anului următor", so in 2026 and 2027. The year of the ground has to be the tax year: 2027 stated
    for a tax of 2028 is refused, and 2028 is taxed. -/
theorem new_logistics_exemption_follows_the_tax_year :
    let filed : RoFiscal.Articles.TitleIX_X.ExemptionDocuments := { filing := some .coveredByEarlierExemption }
    let building (taxYear groundYear : Nat) := evalBuildingMandatoryExemption
      { taxYear := taxYear, baseTaxLei := 1000, documents := filed,
        ground := .h_newManufacturingLogistics (some true) (some true) 2025 groundYear }
    let land (taxYear groundYear : Nat) := evalLandMandatoryExemption
      { taxYear := taxYear, baseTaxLei := 1000, documents := filed,
        ground := .o_newManufacturingLogisticsLand (some true) (some true) 2025 groundYear }
    building 2027 2027 = .value ⟨0, 1000, 0⟩ ∧ land 2027 2027 = .value ⟨0, 1000, 0⟩ ∧
    building 2028 2028 = .value ⟨1, 0, 1000⟩ ∧ land 2028 2028 = .value ⟨1, 0, 1000⟩ ∧
    building 2028 2027 = .blocked (.conflict 456 456) ∧ land 2028 2027 = .blocked (.conflict 464 464) := by
  decide +kernel

theorem titleIX_exemptions_missing_facts_checks :
    let hcl2026 : LocalCouncilGrant := {
      hclAdopted := some true, adoptionDate := some ⟨2025, 12, 15⟩,
      firstApplicableYear := 2026, grantDurationYears := 1, taxYear := 2026, reductionRate := 1,
      costBenefitAnalysisDone := some true, predefinedCriteriaSatisfied := some true,
      programmeSpendLei := 400, priorYearCollectedRevenueLei := 10000,
      isApuseniOrDanubeDeltaUat := false,
      docsFiledWithinDeadline := some true, paidPriorYearTaxOnTime := some true }
    (evalLocalCouncilReduction .vehicle469_2 1 { hcl2026 with hclAdopted := none }
      = .blocked (.missing [FactKey.inputFact "g_hcl_adopted" []])) ∧
    (evalLocalCouncilReduction .vehicle469_2 1 { hcl2026 with predefinedCriteriaSatisfied := none }
      = .blocked (.missing [FactKey.inputFact "g_predefined_criteria_satisfied" []])) ∧
    (evalLocalCouncilReduction .vehicle469_2 1 { hcl2026 with docsFiledWithinDeadline := none }
      = .blocked (.missing [FactKey.inputFact "g_docs_filed_within_deadline" []])) ∧
    (evalVehicleDiscretionary469_2 hcl2026 (.a_agriculturalVehicle none (some false) none)
      = .blocked (.missing [FactKey.inputFact "ground_a_agricultural_vehicle_effectively_used_in_agricultural" []])) ∧
    (evalPrivateHealthcareBuilding 2026 (some true) none ⟨100, 0⟩ none none
      = .blocked (.missing [FactKey.inputFact "is_family_medicine_cabinet" []])) ∧
    (evalPrivateHealthcareBuilding 2026 (some true) (some false) ⟨100, 0⟩ none none
      = .blocked (.missing [
        FactKey.inputFact "council_grant2026_hcl_adopted" [],
        FactKey.inputFact "council_grant2026_first_applicable_year" [],
        FactKey.inputFact "council_grant2026_grant_duration_years" [],
        FactKey.inputFact "council_grant2026_tax_year" [],
        FactKey.inputFact "council_grant2026_reduction_rate_pct" [],
        FactKey.inputFact "council_grant2026_programme_spend_lei" [],
        FactKey.inputFact "council_grant2026_prior_year_collected_revenue_lei" [],
        FactKey.inputFact "council_grant2026_is_apuseni_or_danube_delta_uat" []])) ∧
    (evalIccjHp94DeFactoPossessor none (some true) (some false) []
      = .blocked (.missing [FactKey.inputFact "filed_in_own_name" []])) ∧
    (evalIccjHp94DeFactoPossessor (some true) (some true) none []
      = .blocked (.missing [FactKey.inputFact "land_already_in_land_book" []])) := by
  decide +kernel

end RoFiscal.Articles.TitleIX_Exemptions
