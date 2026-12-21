-- ABOUTME: Canonical Gold engine for Lane G: Title II CIT Remaining (Fiscal Group Arts. 42^1-42^11, PE & FTC Arts. 36-39, Reinvested Profit Art. 22, TP Art. 11(4)).
-- ABOUTME: Also formalizes consolidated Pillar 2 Global Minimum Tax (Legea nr. 431/2023 incl. OG nr. 21/2025) with 84 kernel-fresh T01/T02 cites, zero struct defaults, and conservation proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Dated
import RoFiscal.Parameters.Profit
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.BatchCProvenance
import RoFiscal.Corpus.CF.T01
import RoFiscal.Corpus.CF.T02

namespace RoFiscal.Articles.CitIntlPillar2

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Corpus.BatchCProvenance

/-!
## 0. Cryptographic Provenance Pins (`T01.tree`, `T02.tree`, `Corpus.BatchCProvenance`)

All 78 active Fiscal Code statutory nodes of Lane G (`13` in `T01`: `Art. 11(1)-(13)`;
`65` in `T02`: `Art. 22(1),(1^1),(2)-(10)`, `Arts. 36–39`, `Arts. 42^1–42^11`) plus the `6`
direct supporting Fiscal Code cross-references (`1` in `T01`: `Art. 7`; `5` in `T02`: `Art. 17`,
`Art. 26(1)`, `Art. 31(1),(7),(8)`) = **84 pinned `Cite` nodes**, together with the consolidated
`Legea nr. 431/2023` (doc `277951`, incl. `OG nr. 21/2025`) SHA-256 provenance pin from
`RoFiscal.Corpus.BatchCProvenance`.
-/

/-- Pairwise uniqueness checker for `(art, para)` citation keys. -/
def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Pinned `normalize_v1` `Cite` digests in `Titlul I` (`RoFiscal.Generated.CF.T01`):
    13 Lane G nodes (`Art. 11(1)-(13)`) + 1 supporting node (`Art. 7`) = 14 nodes. -/
def citIntlPillar2_cites_T01 : List Cite := [
  { art :=  700, para :=    0, textSha := 0x4c3296bf69028f4277f9e13da00dafd2a8732c0f2eb1dc568e1f049d8e34c5ad }, -- Art. 7 (pct. 26 affiliated persons)
  { art := 1100, para :=  100, textSha := 0xaa479bb6bb44401409f963294afce3264c49299eb314093cea35916603d884f5 }, -- Art. 11(1)
  { art := 1100, para :=  200, textSha := 0x392adac0d8d7d272df937615f773560589c43609f35faf5210d7fb78699d1869 }, -- Art. 11(2)
  { art := 1100, para :=  300, textSha := 0xd3c1a7a1aff119f74fb01d99074f3432500d44095b7dae54d96de830c89ca7d5 }, -- Art. 11(3)
  { art := 1100, para :=  400, textSha := 0x55edb4666e980632c5bb3dd9040d1f8dee1a383cadc262f3eda4938c0f2aa36c }, -- Art. 11(4)
  { art := 1100, para :=  500, textSha := 0x95c482ade175433ca601cc6739a09cebde22400a957ef857567146d8e7381a0d }, -- Art. 11(5)
  { art := 1100, para :=  600, textSha := 0xc7916f5c4fe507bcadea8f78c1e999e6dc159c783c3f3566bff40b695b930dcc }, -- Art. 11(6)
  { art := 1100, para :=  700, textSha := 0xad25f0fa3c980856a6498db3547d9aff695ce2f9e821ac1c200b6170c79f5f1c }, -- Art. 11(7)
  { art := 1100, para :=  800, textSha := 0x6de86c7419bf6820646ffb6ff01903af7381f8250abf3ba9f307aca5c63620d2 }, -- Art. 11(8)
  { art := 1100, para :=  900, textSha := 0xa45528b8f0eaa21d5ae390446711d3ff6e400d81af8bc5f37c4739ff4a277e43 }, -- Art. 11(9)
  { art := 1100, para := 1000, textSha := 0x445911e3f2ddd9efdffd04a6bac66418479605563a7089c03be55c78dac2e0df }, -- Art. 11(10)
  { art := 1100, para := 1100, textSha := 0x3c200047886dd2ede939b3c7cff8d58826eaac1e74e1c3f3115015bae4052606 }, -- Art. 11(11)
  { art := 1100, para := 1200, textSha := 0x2d9d3c40befef53b596c7e64554d9679137ff536abb410d766ec8633859336a6 }, -- Art. 11(12)
  { art := 1100, para := 1300, textSha := 0x7c74b02c588671b786e65d3c6a4e634e1cba7b777d2f08ef80b9d2c03c5bf047 }  -- Art. 11(13)
]

/-- Pinned `normalize_v1` `Cite` digests in `Titlul II` (`RoFiscal.Generated.CF.T02`):
    65 Lane G nodes (`Art. 22`, `Arts. 36–39`, `Arts. 42^1–42^11`) + 5 supporting nodes
    (`Art. 17`, `Art. 26(1)`, `Art. 31(1),(7),(8)`) = 70 nodes. -/
def citIntlPillar2_cites_T02 : List Cite := [
  { art := 1700, para :=    0, textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b }, -- Art. 17 (16% CIT)
  { art := 2200, para :=  100, textSha := 0xf16cf565818e42c3dd5a9b2a6b1f2ff0d240864e590e6df1d6b45043a256fcbf }, -- Art. 22(1)
  { art := 2200, para :=  101, textSha := 0x66b1e56956785b30aa47fcd356c5bd6888cf0d8afcadb18afbfecff6fa11fc88 }, -- Art. 22(1^1)
  { art := 2200, para :=  200, textSha := 0xe5e959481c2374a23a026fbb707dfb5228cdad71a938e4f8167bb4c18fe0d380 }, -- Art. 22(2)
  { art := 2200, para :=  300, textSha := 0x8927d4cb4f0794cbb65f1cf0f470991c7e8816e3b1317ac6ec15358028ca133e }, -- Art. 22(3)
  { art := 2200, para :=  400, textSha := 0xde50678b42efb75a81bece288e00abf931e8f5c078d7114550671349307388b7 }, -- Art. 22(4)
  { art := 2200, para :=  500, textSha := 0x48c583d21bf204562e114df44942406a0da2d7df63967a030267e66f087bb335 }, -- Art. 22(5)
  { art := 2200, para :=  600, textSha := 0x6a3514814884ef277a3251d5aa0bc7d711513220157898e28cd8846f959219b4 }, -- Art. 22(6)
  { art := 2200, para :=  700, textSha := 0x51836972ac425bc337d2ee691150553480cfe38e9de851516fc8c966f41114b3 }, -- Art. 22(7)
  { art := 2200, para :=  800, textSha := 0xa59105c30877ce3e8459a6effbe79d4fbfad55bb8d58533cae54cf67e3c43d06 }, -- Art. 22(8)
  { art := 2200, para :=  900, textSha := 0x67a7bba81bc129f159b3266ee5a1dc30fc0892a4b8d56bbc3291050a03a7041e }, -- Art. 22(9)
  { art := 2200, para := 1000, textSha := 0xc9672f25c0ee572f297f1e14616719c06492409bc589da94741521b466e7f524 }, -- Art. 22(10)
  { art := 2600, para :=  100, textSha := 0x9464e2597291482116029d1abb277cfc1e9e40ac4bf166c812be31dd94c94cab }, -- Art. 26(1) (5% legal reserve)
  { art := 3100, para :=  100, textSha := 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902 }, -- Art. 31(1) (5yr/70% loss)
  { art := 3100, para :=  700, textSha := 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53 }, -- Art. 31(7) (pre-2024 7yr)
  { art := 3100, para :=  800, textSha := 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89 }, -- Art. 31(8) (combined 70%)
  { art := 3600, para :=  100, textSha := 0x901c456caaf78d5a2902dd32ca5db9af16b4c8e089008d858236908d55058370 }, -- Art. 36(1)
  { art := 3600, para :=  200, textSha := 0x6c04f03d736669c2d1fc8c06d54c37f0ad3889e84fd5faf7b6bc1f3179cd48ea }, -- Art. 36(2)
  { art := 3600, para :=  300, textSha := 0xd2aed0499fb7ff9c7d1bc77a6d69be2d43e4bb97f93cbc7ad368b4bc91a07cf8 }, -- Art. 36(3)
  { art := 3600, para :=  400, textSha := 0xac5c4a15aaceef98ad403b9f31724c8de6b4fc177dc1198ecd2f972152841fca }, -- Art. 36(4)
  { art := 3600, para :=  500, textSha := 0x8471116ad237f01c44229586caf39f75a9b2d0617c8881b990e4a186903fdf13 }, -- Art. 36(5)
  { art := 3700, para :=  100, textSha := 0x34b22cf24e9a0d14395a0e86b689f7c985333e0c359ec4dcbd431d0905c53110 }, -- Art. 37(1)
  { art := 3700, para :=  200, textSha := 0xb1c896fc59e8dafd65a58a87fa3274b28ce6953b73c700aade01c32d0c51f1f9 }, -- Art. 37(2)
  { art := 3700, para :=  300, textSha := 0xbf9f029eba79df145fecd41a5f350c32d049d6494924b92eb7a2bc9d18fb824d }, -- Art. 37(3)
  { art := 3700, para :=  400, textSha := 0xca1b0ecb3f5be635a72bb831ce1038211e4478466c9fbf2ee6d631121a799049 }, -- Art. 37(4)
  { art := 3700, para :=  500, textSha := 0xd816084cf21d5842701c5f5a6fc746ef33258280baece6de85f225b00db70c79 }, -- Art. 37(5)
  { art := 3800, para :=  100, textSha := 0x7f6eb79089533ede60bfeeee0393031cefd791b645faf2af503841dec02a10e0 }, -- Art. 38(1)
  { art := 3800, para :=  200, textSha := 0xb5e5f404d8ae81a4e9ace003ae5e2f6fb6cf37496e8e3470be7ff5cc7b601062 }, -- Art. 38(2)
  { art := 3900, para :=  100, textSha := 0xb5ed4c1b98d3516dcc4e14bb7f18508bd41c156c1af04c486fbf4fe679932d55 }, -- Art. 39(1)
  { art := 3900, para :=  200, textSha := 0xa268aaee9b23e29dbf75fe10a74af3017723e282acc554a5613a962904e0f6dd }, -- Art. 39(2)
  { art := 3900, para :=  300, textSha := 0x90ac3e7b74315861db38b0c14a5dc79902c3e3a5536054c31ad0241bb5fc6e55 }, -- Art. 39(3)
  { art := 3900, para :=  400, textSha := 0x6b17da3acfda044663d4ccef5070040d6afdec8efb0ab8167ed5877a992ba3bd }, -- Art. 39(4)
  { art := 3900, para :=  500, textSha := 0x7555420c63bea0ab95b1cb838d268b40b3ac6c1bfb5fd15736928014c3df9fd3 }, -- Art. 39(5)
  { art := 3900, para :=  600, textSha := 0x7c3f563c5714bc4be316fc9710d1602dfe75c16c5ef4d334e9edac8c2bdd0325 }, -- Art. 39(6)
  { art := 3900, para :=  700, textSha := 0xe3dc9590d0c64b4ea0902ba261953baa8a880becf55be39df464d68d086302e7 }, -- Art. 39(7)
  { art := 4201, para :=    0, textSha := 0x377317a4d385ee0b0e99d3b6621b011dfd06297d9f9f6648dde5be442d7c1833 }, -- Art. 42^1
  { art := 4202, para :=    0, textSha := 0xbeb59d0cd9bb7ae04593202811da58091ee2bdc3d2e741e1380c6d2b7e5bf5a7 }, -- Art. 42^2
  { art := 4203, para :=  100, textSha := 0x1be95559fe043c05d1333d371411bde8b3c09fda49335506abaf5184370dbd8f }, -- Art. 42^3(1)
  { art := 4203, para :=  200, textSha := 0xe4df32fc9ef6f2778d85203bfd61e29e13aad990ab50d99752609be3e3c4ccd3 }, -- Art. 42^3(2)
  { art := 4203, para :=  300, textSha := 0xc853b25f90da075a5c9e62a4eb9bb8c1fd348f13d2d439c4b8eb0aec31319d38 }, -- Art. 42^3(3)
  { art := 4203, para :=  500, textSha := 0x49fa4cd26e3f02b14239e299137405074dea3defb33aefcf4f657bb21b688bd3 }, -- Art. 42^3(5)
  { art := 4203, para :=  600, textSha := 0x4aaae2ab5ab363faf062b72531dc18120a17c051b0d3d4104c4f43cd53819a71 }, -- Art. 42^3(6)
  { art := 4204, para :=  100, textSha := 0xff3cb1238c2d8545742a58ad51814a873abf84327f4dbee91391844389857e72 }, -- Art. 42^4(1)
  { art := 4204, para :=  200, textSha := 0xfd163db605513f40d7eda58a13b9c790c83986c73f44ad8dfb8712e4b9daddef }, -- Art. 42^4(2)
  { art := 4204, para :=  300, textSha := 0x4a0dd54776a250e33a80cf21ba179c0b78d0c96ccdb2f58c7be9682ed75c7439 }, -- Art. 42^4(3)
  { art := 4204, para :=  400, textSha := 0xf8dc320d5d4f78e8e84804c338b114e009e82c687941fb4ebfa1fe8df739e260 }, -- Art. 42^4(4)
  { art := 4205, para :=  100, textSha := 0xeffcbd171b4956fdfc7963965cea9c534c0695a52e449a8662d345970a27e321 }, -- Art. 42^5(1)
  { art := 4205, para :=  200, textSha := 0x654b6b4345b48f8e02008e050eaea66ad03f09ab50c1f991826672b6c496aa46 }, -- Art. 42^5(2)
  { art := 4205, para :=  300, textSha := 0x39dafcd0cef7dd92b47038e50ac73f910c2277555eeea7399da965ea1f533215 }, -- Art. 42^5(3)
  { art := 4205, para :=  400, textSha := 0xca56e4addf75f480fb9579e8e233a18f31b3b0bb5c434bda567430db9cdc1873 }, -- Art. 42^5(4)
  { art := 4205, para :=  401, textSha := 0xe38ffed09aaccfc7ed9fd14ad263dd890aedbf29ba0a75509b6b21b54c993ad7 }, -- Art. 42^5(4^1)
  { art := 4205, para :=  402, textSha := 0xe11ae2851cf89f6ba80d008667168308aa80377036ca6ffe3f03040e49fe9d69 }, -- Art. 42^5(4^2)
  { art := 4205, para :=  500, textSha := 0x24386f642f19953d41a8a0a4cf780badd1c59f8710c10ae41646981391d52b92 }, -- Art. 42^5(5)
  { art := 4206, para :=    0, textSha := 0xba9622684df493f337188e73940601e50a8d22e60c112c7be393951375bcbc2f }, -- Art. 42^6
  { art := 4207, para :=  100, textSha := 0xd204f52e1bed1ab3729b6f836c95ae7c9dfe5567bfd5bc35696fd60d714fccbd }, -- Art. 42^7(1)
  { art := 4207, para :=  200, textSha := 0x307a50ccf4c458848184143d96b6cd577b8aefbafc28f24292f9301deea99849 }, -- Art. 42^7(2)
  { art := 4207, para :=  201, textSha := 0xad441afa3d01b3e78075a53022c06ad464ca05c2db5cf398d046109608c8a683 }, -- Art. 42^7(2^1)
  { art := 4207, para :=  300, textSha := 0x070e3687996f6765a92c04f6958724cf8fd77f0bc3a35e4a77c582b0f5812b7d }, -- Art. 42^7(3)
  { art := 4208, para :=  100, textSha := 0xa34bb1b7a1913367a0041b60d27abbb2f185e74e88bd3b1d6097e377068563c5 }, -- Art. 42^8(1)
  { art := 4208, para :=  200, textSha := 0x545888f6f98cd61d2381abeee2d6b2c448db317a846aaac590e3def2439b327f }, -- Art. 42^8(2)
  { art := 4208, para :=  300, textSha := 0xba80e4c8033082332bd8da4e4156215e045d6984aa64eb3fc204868009987573 }, -- Art. 42^8(3)
  { art := 4208, para :=  400, textSha := 0x4abc4066d8d10838db00fb88200c3e8770f55c573d5463a38a7ee79fa9f46abb }, -- Art. 42^8(4)
  { art := 4208, para :=  500, textSha := 0x1d85dccf92d31996ddbd9b51ee67952d9fc155fc4fdaeefee4a13e32d8ab8115 }, -- Art. 42^8(5)
  { art := 4209, para :=  100, textSha := 0x11a82142c2c1800df9e18ddde12c045eeba12cb2254068e6f5ad0684246bbdcd }, -- Art. 42^9(1)
  { art := 4209, para :=  200, textSha := 0x1c64dc2da0ffab370d30985df8fab8a95ea8e1d64c9cf08884580017e17882c0 }, -- Art. 42^9(2)
  { art := 4209, para :=  300, textSha := 0x99d9c29359544dd77a29b46f54351a94f191c97e131b0ad46e77560d42ed792b }, -- Art. 42^9(3)
  { art := 4209, para :=  400, textSha := 0xe308a9d169f988cc2c76c490c9718594e13d274c911cd5e8b11b78626955afc7 }, -- Art. 42^9(4)
  { art := 4209, para :=  500, textSha := 0xc35e981a8662d42fdc3d1f22be427d50c737d6fcee514622aa0e95ef8d391396 }, -- Art. 42^9(5)
  { art := 4210, para :=    0, textSha := 0x7b997d2d306a3475443fef94936a9878a9a996f7798c62d0863926218d5621cc }, -- Art. 42^10
  { art := 4211, para :=    0, textSha := 0x07b84ae43b5444f458bf33a09ba5624a52d63fe49ccd6f0bff2902c730ce30bb }  -- Art. 42^11
]

/-- Canonical Gold citation registry for Lane G (`14 T01 + 70 T02 = 84` active Fiscal Code nodes). -/
def citIntlPillar2_cites : List Cite :=
  citIntlPillar2_cites_T01 ++ citIntlPillar2_cites_T02

/-- Pinned provenance digests for consolidated `Legea nr. 431/2023` (doc `277951`, incl. `OG nr. 21/2025`). -/
def pillar2LawRawSha256 : Nat :=
  0x8785f7ed40a2fa3408febbcec7b5b865fe9551abf16711b257ea1a1ed061dac6

def pillar2LawKeyExtractSha256 : Nat :=
  0x6832f471649d420026331639eeac81682ec03458b08776a313bd12aae7512793

theorem citIntlPillar2_cites_count :
    citIntlPillar2_cites.length = 84 ∧
    citIntlPillar2_cites_T01.length = 14 ∧
    citIntlPillar2_cites_T02.length = 70 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem citIntlPillar2_cites_fresh :
    citIntlPillar2_cites_T01.all (Corpus.citeFresh RoFiscal.Generated.CF.T01.tree) = true ∧
    citIntlPillar2_cites_T02.all (Corpus.citeFresh RoFiscal.Generated.CF.T02.tree) = true ∧
    uniqueCiteKeys (citIntlPillar2_cites.map (fun c => (c.art, c.para))) = true ∧
    uniqueNats (citIntlPillar2_cites.map (·.textSha)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem citIntlPillar2_cites_rejects_single_bit_mutation :
    citIntlPillar2_cites_T01.all
      (fun c => !Corpus.citeFresh RoFiscal.Generated.CF.T01.tree { c with textSha := c.textSha ^^^ 1 }) = true ∧
    citIntlPillar2_cites_T02.all
      (fun c => !Corpus.citeFresh RoFiscal.Generated.CF.T02.tree { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

theorem citIntlPillar2_pillar2_provenance_verified :
    (findBatchCLawPin "legea_431_2023_pillar2").map (fun p => (p.docId, p.rawSha256, p.keyExtractSha256)) =
      some ("277951", pillar2LawRawSha256, pillar2LawKeyExtractSha256) ∧
    pillar2ThresholdEur = 750000000 ∧
    pillar2MinEtrPct = 15 ∧
    pillar2DeMinimisRevEur = 10000000 ∧
    pillar2DeMinimisProfitEur = 1000000 := by
  decide +kernel

/-!
## 1. Common Exact-Arithmetic, Calendar & Verdict Primitives
-/

/-- Require an `Option α` input fact or block with its public `FactKey.inputFact`. -/
private def requireInputFact (path : String) (rowIndices : List Nat := []) : Option α → Verdict α
  | none => .blocked (.missing [.inputFact path rowIndices])
  | some x => .value x

/-- Standard Romanian corporate income tax rate (`Art. 17` Legea 227/2015): `16%`. -/
def citRate16Rat : Rat := (16 : Rat) / 100

/-- Statutory CIT (`Art. 17`) on taxable profit: `16% * max(0, profit)`. -/
def cit16 (profit : Rat) : Rat := RatUtil.clampNonneg profit * citRate16Rat

/-- Whether a `Core.Date` is a valid Gregorian calendar date (`year > 0`). -/
def validCivilDate (d : Core.Date) : Bool :=
  decide (0 < d.year) && d.isValid

/-- Add `months` calendar months to a `Core.Date`, clamping day-of-month to target month length. -/
def monthsLater (d : Core.Date) (months : Nat) : Core.Date :=
  let n : Int := 12 * d.year + ((d.month - 1 : Nat) : Int) + (months : Int)
  let ty : Int := n / 12
  let tm : Nat := (n % 12).toNat + 1
  { year := ty, month := tm, day := Nat.min d.day (daysInMonth ty tm) }

/-!
## 2. CIT Fiscal Group Consolidation (`Arts. 42^1–42^11` + `Art. 31(1),(7),(8)` + `Art. 17`)

Resolves **Div 1** (4-route topology, anchor exemption, alternative capital/votes `≥ 75%`, PE barred
as responsible person), **Div 2** (exact 12-month calendar continuity, joint signature, missing holding
blocking), **Div 3** (multi-vintage FIFO loss ledger in exact `Rat`), and **Div 4** (reassessment scope,
`≥ 75%` no-exit vs `< 25%` safe-harbour, `Art. 42^8(4)` tax inspection, `Art. 42^4(3)` mid-year reorg,
and signed `correctiveDifference`).
-/

/-- The four statutory fiscal-group ownership routes (`Art. 42^2 pct. 1 (i)-(iv)`). -/
inductive GroupRoute where
  | domesticParent             -- (i) RO/SE-in-RO parent + ≥ 75% RO/SE-in-RO subsidiaries
  | romanianIndividual         -- (ii) ≥ 2 RO entities held ≥ 75% by RO individual
  | foreignCommonOwner         -- (iii) ≥ 2 RO entities held ≥ 75% by DTT/EoI foreign owner
  | foreignCompanyWithPermanentEstablishment       -- (iv) ≥ 1 RO subsidiary (≥ 75%) + RO PE of DTT/EoI foreign company
deriving DecidableEq, Repr

/-- Role of a member inside the fiscal group (`Art. 42^2 pct. 1–2`). -/
inductive GroupMemberRole where
  | parent
  | subsidiary
  | designatedPermanentEstablishment
deriving DecidableEq, Repr

/-- CIT declaration & payment system (`Art. 41`, required identical across all members per `Art. 42^3(2)(b)`). -/
inductive CitPaymentSystem where
  | quarterly
  | annualWithQuarterlyPrepayments
deriving DecidableEq, Repr

/-- Documented ownership parcel along a direct or indirect chain (`Art. 42^2 pct. 1`). -/
structure OwnershipParcel where
  parcelId : Nat
  edgeFractions : List Rat
deriving DecidableEq, Repr

/-- Multiply chain fractions along one ownership path. -/
def chainShare (edgeFractions : List Rat) : Rat :=
  edgeFractions.foldl (· * ·) 1

/-- Compute total direct + indirect ownership percentage (`0..100`) across disjoint parcels. -/
def indirectHoldingPct (parcels : List OwnershipParcel) : Verdict Rat :=
  if !(parcels.map (·.parcelId)).Nodup ||
      parcels.any (fun p => p.edgeFractions.isEmpty || p.edgeFractions.any (fun v => v < 0 || v > 1)) then
    .blocked (.conflict 4202 1)
  else
    let pct : Rat := 100 * (parcels.map (fun p => chainShare p.edgeFractions)).sum
    if pct > 100 then .blocked (.conflict 4202 1) else .value pct

/-- Documented continuous holding evidence for a subsidiary (`Art. 42^2 pct. 1`, `Art. 42^3(2)(a)`). -/
structure HoldingEvidence where
  ownerId : Nat
  participationPct : Rat
  votesPct : Rat
  continuousFrom : Core.Date
deriving DecidableEq, Repr

/-- Build verified `HoldingEvidence` from separate capital and voting-rights parcels. -/
def evalDocumentedHolding (ownerId : Nat) (since : Core.Date)
    (capitalParcels voteParcels : List OwnershipParcel) : Verdict HoldingEvidence :=
  Core.Verdict.bind (indirectHoldingPct capitalParcels) fun capPct =>
  Core.Verdict.bind (indirectHoldingPct voteParcels) fun votePct =>
    if !validCivilDate since then .blocked (.conflict 4202 1)
    else .value { ownerId := ownerId, participationPct := capPct, votesPct := votePct, continuousFrom := since }

/-- Per-member eligibility record for CIT Fiscal Group formation (`Art. 42^2`, `Art. 42^3(2)`). -/
structure FiscalGroupMember where
  memberId : Nat
  role : GroupMemberRole
  art42_2LegalFormAndResidence : Bool
  holding : Option HoldingEvidence
  isCitPayerArt13abe : Bool
  paymentSystem : CitPaymentSystem
  fiscalYear : FiscalYear
  inAnotherFiscalGroup : Bool
  isMicroEnterprisePayer : Bool
  underArt18SpecialTax : Bool
  inDissolutionOrLiquidation : Bool
deriving DecidableEq, Repr

/-- Joint application to establish a 5-year CIT Fiscal Group (`Arts. 42^2, 42^3, 42^11`). -/
structure FiscalGroupElection where
  route : GroupRoute
  controllingOwnerId : Nat
  controllingOwnerJurisdictionQualifies : Bool
  responsibleMemberId : Nat
  signedJointApplication : Bool
  fraudOrEvasionPurpose : Bool
  filedDate : Core.Date
  fiscalYearAtFiling : FiscalYear
  nextFiscalYearStart : Core.Date
  members : List FiscalGroupMember
deriving DecidableEq, Repr

private def subsidiaryHoldingEligible (e : FiscalGroupElection) (idx : Nat) (m : FiscalGroupMember) : Verdict Bool :=
  if m.role != .subsidiary then .value true
  else
    match m.holding with
    | none =>
        .blocked (.missing [
          .inputFact "e_members_holding_owner_id" [idx],
          .inputFact "e_members_holding_participation_pct" [idx],
          .inputFact "e_members_holding_votes_pct" [idx],
          .inputFact "e_members_holding_continuous_from_date" [idx]
        ])
    | some h =>
        if !validCivilDate h.continuousFrom || h.participationPct < 0 || h.participationPct > 100 ||
            h.votesPct < 0 || h.votesPct > 100 then
          .blocked (.conflict 4202 4203)
        else
          .value (h.ownerId == e.controllingOwnerId &&
            decide (max h.participationPct h.votesPct ≥ 75) &&
            decide (h.continuousFrom.serial ≤ e.filedDate.serial) &&
            decide ((monthsLater h.continuousFrom 12).serial ≤ e.nextFiscalYearStart.serial))

private def combineHoldingVerdicts (xs : List (Verdict Bool)) (missingAcc : List FactKey := []) : Verdict Bool :=
  match xs with
  | [] =>
      if missingAcc.isEmpty then .value true
      else .blocked (.missing missingAcc)
  | .value true :: rest => combineHoldingVerdicts rest missingAcc
  | .value false :: _ => .value false
  | .blocked (.missing ks) :: rest => combineHoldingVerdicts rest (missingAcc ++ ks)
  | .blocked b :: _ => .blocked b
  | .ask q y n :: _ => .ask q y n

private def evalHoldingVerdicts (e : FiscalGroupElection) (idx : Nat) : List FiscalGroupMember → List (Verdict Bool)
  | [] => []
  | m :: ms => subsidiaryHoldingEligible e idx m :: evalHoldingVerdicts e (idx + 1) ms

private def allHoldingVerdictsTrue (e : FiscalGroupElection) : Verdict Bool :=
  let vs := evalHoldingVerdicts e 0 e.members
  if vs.contains (.value false) then .value false
  else combineHoldingVerdicts vs []

/-- G5 (`Art. 16`): Validates internal `FiscalYear` consistency and half-open membership
    `fy.startDay ≤ day < fy.endDayExcl`, requiring `fiscalYear.startDay` to fall in `fiscalYear.startYear`. -/
def fiscalYearWellFormedAt (fiscalYear : FiscalYear) (day : Day) : Bool :=
  decide (fiscalYear.startDay < fiscalYear.endDayExcl) &&
  decide (fiscalYear.startDay ≤ day) &&
  decide (day < fiscalYear.endDayExcl) &&
  decide (ymd (fiscalYear.startYear : Int) 1 1 ≤ fiscalYear.startDay) &&
  decide (fiscalYear.startDay < ymd ((fiscalYear.startYear + 1 : Nat) : Int) 1 1)

/-- Evaluate CIT Fiscal Group formation eligibility (`Arts. 42^2, 42^3, 42^11`):
    - Exact 4 statutory topologies (`(i)-(iv)`), `≥ 2` members, distinct IDs
    - Responsible legal person MUST be a member and CANNOT be a `.designatedPermanentEstablishment` (`Art. 42^2 pct. 2`)
    - Joint application signed by all members, filed `≥ 60` days before next FY start (`Art. 42^3(1)`)
    - G5 (`Arts. 16, 42^3(1),(2)(c)`): every member's `FiscalYear` is validated as well-formed relative
      to `filedDate` AND aligned with `fiscalYearAtFiling` / `nextFiscalYearStart`
    - Identical `Art. 41` payment system & `Art. 16` fiscal year; no micro, Art. 18, other group, liquidation, or fraud
    - Subsidiaries satisfy `max(participationPct, votesPct) ≥ 75%` for 1 full calendar year (`monthsLater 12`),
      blocking honestly if a subsidiary's `holding` evidence is `none`. -/
def evalFiscalGroupEligibility (e : FiscalGroupElection) : Verdict Bool :=
  if !validCivilDate e.filedDate || !validCivilDate e.nextFiscalYearStart || !(e.members.map (·.memberId)).Nodup ||
      !fiscalYearWellFormedAt e.fiscalYearAtFiling e.filedDate.serial ||
      e.fiscalYearAtFiling.endDayExcl != e.nextFiscalYearStart.serial ||
      e.members.any (fun m => !fiscalYearWellFormedAt m.fiscalYear e.filedDate.serial) then
    .blocked (.conflict 4202 4203)
  else
    let ids := e.members.map (·.memberId)
    let parents := e.members.filter (·.role == .parent)
    let pes := e.members.filter (·.role == .designatedPermanentEstablishment)
    let topologyOk : Bool := match e.route with
      | .domesticParent => parents.map (·.memberId) == [e.controllingOwnerId] && pes.isEmpty
      | .foreignCompanyWithPermanentEstablishment => parents.isEmpty && pes.length == 1
      | .romanianIndividual | .foreignCommonOwner => parents.isEmpty && pes.isEmpty
    let sameRegime (m : FiscalGroupMember) : Bool :=
      m.fiscalYear == e.fiscalYearAtFiling &&
      m.fiscalYear.endDayExcl == e.nextFiscalYearStart.serial &&
      e.members.all (fun n => n.paymentSystem == m.paymentSystem && n.fiscalYear == m.fiscalYear)
    let ownerJurisdictionOk : Bool := match e.route with
      | .domesticParent | .romanianIndividual => true
      | .foreignCommonOwner | .foreignCompanyWithPermanentEstablishment => e.controllingOwnerJurisdictionQualifies
    if e.members.length < 2 ||
        !ids.contains e.responsibleMemberId ||
        e.members.any (fun m => m.memberId == e.responsibleMemberId && m.role == .designatedPermanentEstablishment) ||
        !topologyOk || !ownerJurisdictionOk || e.fraudOrEvasionPurpose ||
        !e.signedJointApplication ||
        e.filedDate.serial + 60 > e.nextFiscalYearStart.serial ||
        !(e.members.all fun m =>
            m.art42_2LegalFormAndResidence && m.isCitPayerArt13abe && sameRegime m &&
            !m.inAnotherFiscalGroup && !m.isMicroEnterprisePayer &&
            !m.underArt18SpecialTax && !m.inDissolutionOrLiquidation) then
      .value false
    else
      allHoldingVerdictsTrue e

/-- Loss carryforward vintage (`Art. 31(1),(7),(8)` & `Art. 42^7`). -/
structure LossVintage where
  originYear : Nat
  amount : Rat
deriving DecidableEq, Repr

/-- Output of FIFO loss recovery under `Art. 31` (`70%` cap). -/
structure LossRecovery where
  used : Rat
  closing : List LossVintage
deriving DecidableEq, Repr

/-- Statutory loss carryforward horizon (`Art. 31(1),(7)`): `7` years for pre-2024, `5` years for `2024+`. -/
def art31LossWindowYears (originYear : Nat) : Nat :=
  if originYear < 2024 then 7 else 5 -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 15 (Art. 31(1),(7))

private def insertVintageAsc (v : LossVintage) : List LossVintage → List LossVintage
  | [] => [v]
  | x :: xs => if v.originYear ≤ x.originYear then v :: x :: xs else x :: insertVintageAsc v xs

private def drawLossesFifo (cap : Rat) : List LossVintage → LossRecovery
  | [] => { used := 0, closing := [] }
  | l :: ls =>
      let take : Rat := min cap l.amount
      let rest := drawLossesFifo (cap - take) ls
      { used := take + rest.used
        closing := if take < l.amount then { l with amount := l.amount - take } :: rest.closing
                   else rest.closing }

/-- First recovery year whose `Art. 31` wording the corpus holds. An earlier recovery year is answered with
    `beforeCoverage`. -/
def lossRecoveryFirstCoveredYear : Nat := 2025

/-- Recover prior tax losses in chronological FIFO order (`Art. 31(1),(7),(8)`),
    capped at exact `70%` of positive taxable profit. A recovery year before
    `lossRecoveryFirstCoveredYear` is before coverage. -/
def recoverLosses (currentYear : Nat) (profit : Rat) (opening : List LossVintage) : Verdict LossRecovery :=
  if currentYear < lossRecoveryFirstCoveredYear then
    .blocked (.beforeCoverage (ymd lossRecoveryFirstCoveredYear 1 1))
  else if opening.any (fun l => l.amount < 0 || l.originYear ≥ currentYear) then
    .blocked (.conflict 3101 3107)
  else
    let live := opening.filter (fun l => currentYear ≤ l.originYear + art31LossWindowYears l.originYear)
    .value (drawLossesFifo (RatUtil.clampNonneg profit * 7 / 10) (live.foldr insertVintageAsc []))

/-- Individual member fiscal period inputs before group consolidation (`Art. 42^5(1)`, `Art. 42^7(1)`). -/
structure MemberPeriodFacts where
  memberId : Nat
  fiscalResult : Rat
  openingPreGroupLosses : List LossVintage
  communicatedCreditsAndExemptions : Rat
deriving DecidableEq, Repr

/-- Individual member ring-fenced closing state after applying pre-group losses (`Art. 42^7(1)`). -/
structure MemberPeriodClose where
  memberId : Nat
  postRingFenceResult : Rat
  preGroupRecovery : LossRecovery
deriving DecidableEq, Repr

/-- Output of ordinary CIT Fiscal Group consolidation (`Arts. 42^5 & 42^7`) **BEFORE** the
    `Art. 18^1` IMCA minimum turnover tax floor (G2). For final payable group tax when prior-year
    aggregate turnover may exceed `EUR 50,000,000`, settle through `evalFiscalGroupWithImcaFloor`. -/
structure ConsolidatedCitResult where
  members : List MemberPeriodClose
  algebraicConsolidatedResult : Rat
  groupLossRecovery : LossRecovery
  newAnnualGroupLoss : Rat
  grossConsolidatedCit : Rat
  creditsApplied : Rat
  /-- Ordinary consolidated CIT due under `Art. 42^5` BEFORE `Art. 18^1` IMCA minimum tax floor. -/
  netConsolidatedCitDue : Rat
deriving DecidableEq, Repr

/-- Compute **ordinary** consolidated CIT fiscal result BEFORE `Art. 18^1` IMCA minimum tax floor:
    ring-fenced pre-group loss recovery (`Art. 42^7(1)`), group-level loss recovery (`Art. 42^7(2^1)`),
    16% CIT (`Art. 17`), and communicated credits (`Art. 42^5(4)`). Pass through
    `evalFiscalGroupWithImcaFloor` to obtain final tax due under `Arts. 18^1 & 42^5` (G2). -/
def evalFiscalGroupConsolidation
    (groupFirstYear currentYear : Nat) (isAnnualFinal : Bool)
    (rows : List MemberPeriodFacts) (groupOpeningLosses : List LossVintage) :
    Verdict ConsolidatedCitResult :=
  if rows.length < 2 || !(rows.map (·.memberId)).Nodup || groupFirstYear > currentYear ||
      rows.any (fun m => m.communicatedCreditsAndExemptions < 0 ||
        m.openingPreGroupLosses.any (·.originYear ≥ groupFirstYear)) ||
      groupOpeningLosses.any (·.originYear < groupFirstYear) then
    .blocked (.conflict 4205 4207)
  else
    let closesV : Verdict (List MemberPeriodClose) :=
      rows.foldr (fun m acc =>
        Core.Verdict.bind (recoverLosses currentYear m.fiscalResult m.openingPreGroupLosses) fun recov =>
        Core.Verdict.bind acc fun tail =>
          .value ({ memberId := m.memberId
                    postRingFenceResult := m.fiscalResult - recov.used
                    preGroupRecovery := recov } :: tail))
        (.value [])
    Core.Verdict.bind closesV fun closes =>
      let algebraic : Rat := (closes.map (·.postRingFenceResult)).sum
      Core.Verdict.bind (recoverLosses currentYear algebraic groupOpeningLosses) fun gRecov =>
        let grossCit : Rat := cit16 (algebraic - gRecov.used)
        let totalCredits : Rat := (rows.map (·.communicatedCreditsAndExemptions)).sum
        let applied : Rat := min totalCredits grossCit
        .value {
          members := closes
          algebraicConsolidatedResult := algebraic
          groupLossRecovery := gRecov
          newAnnualGroupLoss := if isAnnualFinal then RatUtil.clampNonneg (-algebraic) else 0
          grossConsolidatedCit := grossCit
          creditsApplied := applied
          netConsolidatedCitDue := grossCit - applied }

/-- Assess ordinary consolidated CIT (before `Art. 18^1` IMCA floor) for an unchanged roster within an
    active 5-year election or renewal (`Arts. 42^3 & 42^5`). Settle through `evalFiscalGroupWithImcaFloor`
    for final payable tax (G2). -/
def evalElectedFiscalGroup (e : FiscalGroupElection) (originalStartYear currentYear : Nat)
    (continuouslyEligible isAnnualFinal : Bool)
    (periods : List MemberPeriodFacts) (groupOpeningLosses : List LossVintage) :
    Verdict ConsolidatedCitResult :=
  Core.Verdict.bind (evalFiscalGroupEligibility e) fun eligible =>
    let cycleStart := e.nextFiscalYearStart.year.toNat
    if !eligible || !continuouslyEligible || currentYear < cycleStart || currentYear ≥ cycleStart + 5 then
      .blocked (.outOfScope 4203)
    else if originalStartYear > cycleStart || (cycleStart - originalStartYear) % 5 != 0 ||
        periods.length != e.members.length ||
        !(e.members.all (fun m => periods.any (·.memberId == m.memberId))) then
      .blocked (.conflict 4203 4205)
    else
      evalFiscalGroupConsolidation originalStartYear currentYear isAnnualFinal periods groupOpeningLosses

/-- G2 (`Arts. 18^1(5),(8)(d),(9)-(11^1), 42^5(4)`): Explicit `Art. 18^1` comparison and
    post-comparison settlement parameters for an in-scope (`> EUR 50M`) CIT fiscal group
    (zero struct defaults, mirroring `TitleII_III.evalProfitTaxDue`):
    - `imcaFloorExactBani`: gross `Art. 18^1(8)(d)` group IMCA floor (`≥ 0`);
    - `eligibleSponsorshipExactBani`: eligible sponsorship credit (`Art. 18^1(5),(10)-(11)`,
      `HG 1393/2024 pct. 4^1(1)(b)`), deducted from `grossConsolidatedCit` for the `Art. 18^1(5)`
      comparison AND deducted from `imcaFloorExactBani` when IMCA binds;
    - `otherArt18_1_5DeductionsExactBani`: other special-law deductions subtracted in the `Art. 18^1(5)`
      comparison and disallowed under binding IMCA (`Art. 18^1(9)`);
    - `imcaAdditionalCreditsExactBani`: additional post-floor credits deductible under binding IMCA
      (`Art. 18^1(11^1)` 16% R&D deduction, `Art. 39` foreign tax credit, `Art. 20^1` 10% R&D credit). -/
structure GroupImcaSettlementFacts where
  imcaFloorExactBani : Rat
  eligibleSponsorshipExactBani : Rat
  otherArt18_1_5DeductionsExactBani : Rat
  imcaAdditionalCreditsExactBani : Rat
deriving DecidableEq, Repr

/-- G2 (`Arts. 18^1(1),(3),(5),(8)(d),(9)-(11^1),(16), 42^5`): Explicit `Art. 18^1` IMCA minimum
    turnover tax floor status for a CIT fiscal group. Callers MUST explicitly resolve IMCA
    applicability and settlement inputs (computed via `TitleII_III.evalProfitTaxDue`);
    `.unknown` blocks honestly so a EUR >50M loss-making group can NEVER settle at `0`! -/
inductive GroupImcaFloorFacts where
  | notApplicable                              -- Prior-year aggregate group turnover ≤ EUR 50M
  | applicable (s : GroupImcaSettlementFacts)  -- Art. 18^1(5),(8)(d),(9)-(11^1) group IMCA settlement
  | unknown                                    -- Art. 18^1 applicability / floor unresolved -> blocks
deriving DecidableEq, Repr

/-- G2 (`Arts. 18^1, 42^5`): Final CIT fiscal group settlement combining ordinary consolidated CIT
    (`Art. 42^5`) with `Art. 18^1(5)` comparison and post-comparison credits (`Art. 22`, `Law 566`,
    `Art. 39`, `Art. 20^1` on the ordinary branch; `Art. 18^1(10)-(11^1)`, `Art. 39`, `Art. 20^1`
    on the binding IMCA branch). -/
structure FiscalGroupFinalTaxResult where
  ordinaryOutcome : ConsolidatedCitResult
  comparisonCit : Rat
  imcaApplied : Bool
  imcaFloorDue : Rat
  imcaCreditsApplied : Rat
  finalTaxDue : Rat
deriving DecidableEq, Repr

/-- G2 (`Arts. 18^1(5),(8)(d),(9)-(11^1), 42^5(4)`): Settle final CIT fiscal group tax due with
    explicit `Art. 18^1` comparison and post-comparison reductions (matching `TitleII_III`):
    - `.unknown` -> `.blocked (.missing [.historicalText 1801 1])` (never silently returns `0`!);
    - `.applicable s` with any negative field or with pre-comparison deductions exceeding
      communicated ordinary credits (`min (sponsorship + other) grossCit > ord.creditsApplied`)
      -> `.blocked (.conflict 1801 4205)`;
    - Compares `comparisonCit = max(0, grossConsolidatedCit - eligibleSponsorship - otherArt18_1_5)`
      (BEFORE `Art. 22`, `Law 566`, `Art. 39`, `Art. 20^1` post-comparison credits!) against `imcaFloorExactBani`:
      - If consolidated fiscal loss (`algebraicConsolidatedResult < 0`) OR `comparisonCit < imcaFloorExactBani`,
        IMCA binds (`imcaApplied = true`) and settles at
        `max(0, imcaFloorExactBani - eligibleSponsorship - imcaAdditionalCredits)`;
      - Otherwise ordinary CIT applies (`imcaApplied = false`) and settles at `ord.netConsolidatedCitDue`
        (after `Art. 22` and other post-comparison ordinary credits)!
    - `.notApplicable` -> `imcaApplied = false`, `finalTaxDue = ord.netConsolidatedCitDue`. -/
def evalFiscalGroupWithImcaFloor (ordinaryV : Verdict ConsolidatedCitResult)
    (imca : GroupImcaFloorFacts) : Verdict FiscalGroupFinalTaxResult :=
  Core.Verdict.bind ordinaryV fun ord =>
    match imca with
    | .unknown => .blocked (.missing [.inputFact "imca" []])
    | .notApplicable =>
        .value { ordinaryOutcome := ord
                 comparisonCit := ord.grossConsolidatedCit
                 imcaApplied := false
                 imcaFloorDue := 0
                 imcaCreditsApplied := 0
                 finalTaxDue := ord.netConsolidatedCitDue }
    | .applicable s =>
        let preComparisonDed : Rat := s.eligibleSponsorshipExactBani + s.otherArt18_1_5DeductionsExactBani
        if s.imcaFloorExactBani < 0 || s.eligibleSponsorshipExactBani < 0 ||
            s.otherArt18_1_5DeductionsExactBani < 0 || s.imcaAdditionalCreditsExactBani < 0 ||
            min preComparisonDed ord.grossConsolidatedCit > ord.creditsApplied then
          .blocked (.conflict 1801 4205)
        else
          let cmpCit : Rat := RatUtil.clampNonneg (ord.grossConsolidatedCit - preComparisonDed)
          let imcaBinds : Bool :=
            decide (ord.algebraicConsolidatedResult < 0) || decide (cmpCit < s.imcaFloorExactBani)
          if imcaBinds then
            let imcaCreds : Rat :=
              min (s.eligibleSponsorshipExactBani + s.imcaAdditionalCreditsExactBani) s.imcaFloorExactBani
            .value { ordinaryOutcome := ord
                     comparisonCit := cmpCit
                     imcaApplied := true
                     imcaFloorDue := s.imcaFloorExactBani
                     imcaCreditsApplied := imcaCreds
                     finalTaxDue := s.imcaFloorExactBani - imcaCreds }
          else
            .value { ordinaryOutcome := ord
                     comparisonCit := cmpCit
                     imcaApplied := false
                     imcaFloorDue := s.imcaFloorExactBani
                     imcaCreditsApplied := 0
                     finalTaxDue := ord.netConsolidatedCitDue }

/-- Settle the group floor using the consolidation of the stated member periods and group losses. -/
def evalConsolidatedGroupTax (groupFirstYear currentYear : Nat) (isAnnualFinal : Bool)
    (rows : List MemberPeriodFacts) (groupOpeningLosses : List LossVintage)
    (imca : GroupImcaFloorFacts) : Verdict FiscalGroupFinalTaxResult :=
  evalFiscalGroupWithImcaFloor
    (evalFiscalGroupConsolidation groupFirstYear currentYear isAnnualFinal rows groupOpeningLosses) imca

/-- Universal G2 (`Art. 18^1(5),(8)(d),(10)-(11^1)`) settlement invariant:
    - When IMCA binds (`imcaApplied = true`), `imcaCreditsApplied + finalTaxDue = imcaFloorExactBani` and
      `finalTaxDue = max(0, imcaFloorExactBani - eligibleSponsorshipExactBani - imcaAdditionalCreditsExactBani)`;
    - When ordinary CIT applies (`imcaApplied = false`), `imcaFloorExactBani ≤ comparisonCit`,
      `0 ≤ ord.algebraicConsolidatedResult`, and `finalTaxDue = ord.netConsolidatedCitDue`. -/
theorem evalFiscalGroupWithImcaFloor_settlement_invariant (ordinaryV : Verdict ConsolidatedCitResult)
    (s : GroupImcaSettlementFacts) (out : FiscalGroupFinalTaxResult)
    (h : evalFiscalGroupWithImcaFloor ordinaryV (.applicable s) = .value out) :
    (out.imcaApplied = true →
      out.imcaCreditsApplied + out.finalTaxDue = s.imcaFloorExactBani ∧
      out.finalTaxDue = RatUtil.clampNonneg (s.imcaFloorExactBani - s.eligibleSponsorshipExactBani - s.imcaAdditionalCreditsExactBani)) ∧
    (out.imcaApplied = false →
      s.imcaFloorExactBani ≤ out.comparisonCit ∧
      0 ≤ out.ordinaryOutcome.algebraicConsolidatedResult ∧
      out.finalTaxDue = out.ordinaryOutcome.netConsolidatedCitDue) := by
  unfold evalFiscalGroupWithImcaFloor at h
  cases ordinaryV with
  | blocked _ => simp [Core.Verdict.bind] at h
  | ask _ _ _ => simp [Core.Verdict.bind] at h
  | value ord =>
      simp only [Core.Verdict.bind] at h
      split at h
      · contradiction
      · rename_i hok
        split at h
        · rename_i hbind
          injection h with heq
          rw [← heq]
          dsimp only
          constructor
          · intro _
            constructor
            · grind
            · unfold RatUtil.clampNonneg; grind
          · intro hfalse; cases hfalse
        · rename_i hnobind
          injection h with heq
          rw [← heq]
          dsimp only
          constructor
          · intro htrue; cases htrue
          · intro _
            have hnotloss : ¬ (ord.algebraicConsolidatedResult < 0) := by
              intro hlt; exact hnobind (by simp [hlt])
            have hnotlt : ¬ (RatUtil.clampNonneg (ord.grossConsolidatedCit - (s.eligibleSponsorshipExactBani + s.otherArt18_1_5DeductionsExactBani)) < s.imcaFloorExactBani) := by
              intro hlt; exact hnobind (by simp [hlt])
            refine ⟨by grind, by grind, rfl⟩

/-- Pro-rata allocation of group-deducted `Art. 22` reinvested profit CIT relief back to members
    for their `Art. 22(5)` reserve transfer (`Art. 42^5(4^2)(b)`). -/
def evalAllocateGroupArt22Relief (memberClaims : List Rat) (groupDeducted : Rat) : Verdict (List Rat) :=
  if memberClaims.any (· < 0) || groupDeducted < 0 || memberClaims.sum < groupDeducted then
    .blocked (.conflict 4205 22)
  else if memberClaims.sum == 0 then
    .value (memberClaims.map (fun _ => 0))
  else
    .value (memberClaims.map (fun x => groupDeducted * x / memberClaims.sum))

/-- Cause of member exit or group dissolution (`Art. 42^8`). -/
inductive GroupExitCause where
  | conditionBreach
  | shareSale (retainedSharePct : Rat)
  | statutoryDissolution
  | reorganizationArt32Or33
  | voluntaryDissolution
deriving DecidableEq, Repr

/-- Scope of retroactive reassessment from inception (`Art. 42^8(1),(2),(5)`). -/
inductive ReassessmentScope where
  | none
  | departingAndResponsible
  | allMembersAndResponsible
deriving DecidableEq, Repr

/-- Effective timing of group exit or dissolution (`Art. 42^4(2)-(3)`, `Art. 42^8(1),(5)`). -/
inductive GroupExitTiming where
  | noExit
  | nextQuarter
  | nextFiscalYear
  | inCourseOfFiscalYear
  | endOf5YearPeriod
deriving DecidableEq, Repr

/-- Procedural and substantive consequences of member exit / group dissolution (`Art. 42^4`, `Art. 42^8`). -/
structure GroupExitResult where
  reassessmentScope : ReassessmentScope
  effectiveTiming : GroupExitTiming
  requiresCpfAccessories : Bool
  requiresRectifyingReturn : Bool
  requiresTaxInspection : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 42^8` exit/dissolution consequences (synthesizing `Art. 42^8(1)-(5)` & `Art. 42^4(2)-(3)`):
    - `shareSale p` with `p ≥ 75%`: holding still met -> `.noExit`, no clawback.
    - `shareSale p` with `p < 25%` (`Art. 42^8(3)(a)`), `statutoryDissolution` (`lit. b)`),
      `reorganizationArt32Or33` (`lit. c)`): NO clawback, BUT `requiresTaxInspection := true` (`Art. 42^8(4)`)!
    - `completedFYs ≥ 5`: NO retroactive clawback; voluntary dissolution takes effect next FY / end of 5yr period.
    - `completedFYs < 5` breach or `25% ≤ p < 75%` sale: reassessment from inception
      (`.departingAndResponsible` if `remainingMembers ≥ 2` per `(1)`, else `.allMembersAndResponsible` per `(2)`). -/
def evalFiscalGroupExit (completedFYs remainingMembers : Nat) (cause : GroupExitCause) :
    Verdict GroupExitResult :=
  match cause with
  | .shareSale p =>
      if p < 0 || p > 100 then .blocked (.conflict 4208 3)
      else if p ≥ 75 then
        .value { reassessmentScope := .none, effectiveTiming := .noExit,
                 requiresCpfAccessories := false, requiresRectifyingReturn := false,
                 requiresTaxInspection := false }
      else if p < 25 then
        .value { reassessmentScope := .none, effectiveTiming := .nextQuarter,
                 requiresCpfAccessories := false, requiresRectifyingReturn := false,
                 requiresTaxInspection := true }
      else if completedFYs ≥ 5 then
        .value { reassessmentScope := .none, effectiveTiming := .endOf5YearPeriod,
                 requiresCpfAccessories := false, requiresRectifyingReturn := false,
                 requiresTaxInspection := false }
      else
        .value { reassessmentScope := if remainingMembers ≥ 2 then .departingAndResponsible
                                      else .allMembersAndResponsible,
                 effectiveTiming := .nextQuarter,
                 requiresCpfAccessories := true, requiresRectifyingReturn := true,
                 requiresTaxInspection := false }
  | .statutoryDissolution =>
      .value { reassessmentScope := .none, effectiveTiming := .nextQuarter,
               requiresCpfAccessories := false, requiresRectifyingReturn := false,
               requiresTaxInspection := true }
  | .reorganizationArt32Or33 =>
      .value { reassessmentScope := .none, effectiveTiming := .inCourseOfFiscalYear,
               requiresCpfAccessories := false, requiresRectifyingReturn := false,
               requiresTaxInspection := true }
  | .voluntaryDissolution =>
      if completedFYs ≥ 5 then
        .value { reassessmentScope := .none, effectiveTiming := .nextFiscalYear,
                 requiresCpfAccessories := false, requiresRectifyingReturn := false,
                 requiresTaxInspection := false }
      else
        .value { reassessmentScope := .allMembersAndResponsible, effectiveTiming := .nextFiscalYear,
                 requiresCpfAccessories := true, requiresRectifyingReturn := true,
                 requiresTaxInspection := false }
  | .conditionBreach =>
      if completedFYs ≥ 5 then
        .value { reassessmentScope := .none, effectiveTiming := .endOf5YearPeriod,
                 requiresCpfAccessories := false, requiresRectifyingReturn := false,
                 requiresTaxInspection := false }
      else
        .value { reassessmentScope := if remainingMembers ≥ 2 then .departingAndResponsible
                                      else .allMembersAndResponsible,
                 effectiveTiming := .nextQuarter,
                 requiresCpfAccessories := true, requiresRectifyingReturn := true,
                 requiresTaxInspection := false }

/-- Signed corrective tax difference (`recomputed - originallyDeclared`), allowing both additional
    assessments (`> 0`) and corrective decreases (`< 0`) under `Art. 42^8`. -/
def correctiveDifference (recomputed originallyDeclared : Rat) : Rat :=
  recomputed - originallyDeclared

/-- Member record for retroactive `Art. 42^8` period recalculation. -/
structure ReopenedGroupMember where
  period : MemberPeriodFacts
  standaloneOpeningLosses : List LossVintage
  isExiting : Bool
  originalStandaloneCit : Rat
deriving DecidableEq, Repr

/-- Output of `Art. 42^8` retroactive recalculation for one comparison period. -/
structure GroupRecalculationResult where
  exitingStandaloneDifferences : List (Nat × Rat)
  responsibleGroupDifference : Rat
deriving DecidableEq, Repr

/-- Recompute retroactive standalone and surviving-group CIT differences for one period (`Art. 42^8`). -/
def evalRecalculateExitPeriod (groupFirstYear currentYear : Nat)
    (members : List ReopenedGroupMember)
    (reconstructedSurvivingGroupLosses : List LossVintage)
    (originalGroupCit : Rat) : Verdict GroupRecalculationResult :=
  let exiting := members.filter (·.isExiting)
  let survivors := members.filter (fun m => !m.isExiting)
  if currentYear < groupFirstYear || members.length < 2 ||
      !(members.map (fun m => m.period.memberId)).Nodup ||
      members.any (fun m => m.originalStandaloneCit < 0 || m.period.communicatedCreditsAndExemptions < 0) ||
      exiting.isEmpty || survivors.length == 1 || originalGroupCit < 0 then
    .blocked (.conflict 4208 4205)
  else
    let revisionsV : Verdict (List (Nat × Rat)) :=
      exiting.foldr (fun m acc =>
        Core.Verdict.bind (recoverLosses currentYear m.period.fiscalResult m.standaloneOpeningLosses) fun recov =>
        Core.Verdict.bind acc fun tail =>
          let newTax := RatUtil.clampNonneg (cit16 (m.period.fiscalResult - recov.used) - m.period.communicatedCreditsAndExemptions)
          .value ((m.period.memberId, correctiveDifference newTax m.originalStandaloneCit) :: tail))
        (.value [])
    Core.Verdict.bind revisionsV fun revs =>
      let survivingGroupCitV : Verdict Rat :=
        if survivors.isEmpty then .value 0
        else Core.Verdict.bind
          (evalFiscalGroupConsolidation groupFirstYear currentYear false
            (survivors.map (·.period)) reconstructedSurvivingGroupLosses)
          (fun g => .value g.netConsolidatedCitDue)
      Core.Verdict.bind survivingGroupCitV fun newGroupCit =>
        .value { exitingStandaloneDifferences := revs
                 responsibleGroupDifference := correctiveDifference newGroupCit originalGroupCit }

/-- Ordinary dissolution after 5 completed FYs (`Art. 42^7(3)`): responsible legal person inherits
    the unexpired consolidated loss ledger with original vintages preserved. -/
def evalOrdinaryDissolutionLossTransfer (completedFYs responsibleMemberId : Nat)
    (groupClosingLosses : List LossVintage) : Verdict (Nat × List LossVintage) :=
  if completedFYs < 5 then .blocked (.outOfScope 4208)
  else .value (responsibleMemberId, groupClosingLosses)

/-!
## 3. Foreign PE, Romanian PE & Foreign Tax Credit (`Arts. 36–39`)

Resolves **Div 5** (`Art. 38(1)(b)` missing treaty taxing right blocking), **Div 6** (`Art. 39`
missing payment proof blocking, `paidFiscalYear == year`, EU/EEA RO PE conditions, non-negative exempt PE
profit & clean tax separation), and **Div 7** (`Art. 37` owner/designated/`Nodup` validation +
3-way `Art. 36(4)` pending-at-year-end deferral).
-/

/-- Statutory default PE duration threshold (`Art. 36(4)`): `6` months when no DTT provides another period. -/
def permanentEstablishmentDefaultDurationMonths : Nat := 6

/-- Effective PE duration threshold in months (`Art. 36(4)`): DTT threshold if present, else `6` months. -/
def permanentEstablishmentEffectiveThresholdMonths (treatyMonths : Option Nat) : Nat :=
  match treatyMonths with
  | some m => m
  | none => permanentEstablishmentDefaultDurationMonths

/-- Whether non-resident activity strictly exceeds the PE duration threshold (`Art. 36(4)`). -/
def isPermanentEstablishmentDurationExceeded (activityMonths : Nat) (treatyMonths : Option Nat) : Bool :=
  decide (permanentEstablishmentEffectiveThresholdMonths treatyMonths < activityMonths)

/-- Attributable income, expense and arm's-length transfer adjustment for a Romanian PE (`Arts. 36–37`). -/
structure PermanentEstablishmentSiteFacts where
  ownerId : Nat
  establishmentId : Nat
  attributableRevenue : Rat
  deductibleAttributedExpense : Rat
  armLengthAdjustment : Rat
deriving DecidableEq, Repr

/-- Fiscal result attributable to one Romanian PE (`Art. 36(2)-(3)`). -/
def permanentEstablishmentSiteFiscalResult (p : PermanentEstablishmentSiteFacts) : Rat :=
  p.attributableRevenue - p.deductibleAttributedExpense + p.armLengthAdjustment

/-- Net CIT due at the designated Romanian PE across all Romanian PEs of one foreign legal person
    (`Art. 37(1)-(4)` + `Art. 36(4)` pre-registration Title VI WHT deduction). -/
def evalDesignatedRomanianPermanentEstablishment (ownerId designatedPermanentEstablishmentId : Nat) (sites : List PermanentEstablishmentSiteFacts)
    (preRegistrationTitleVIWithholding : Rat) : Verdict Rat :=
  if !(sites.map (·.establishmentId)).Nodup ||
      !sites.any (·.establishmentId == designatedPermanentEstablishmentId) ||
      preRegistrationTitleVIWithholding < 0 ||
      sites.any (fun p => p.ownerId != ownerId ||
        p.attributableRevenue < 0 || p.deductibleAttributedExpense < 0) then
    .blocked (.conflict 3602 3701)
  else
    .value (RatUtil.clampNonneg (cit16 ((sites.map permanentEstablishmentSiteFiscalResult).sum) - preRegistrationTitleVIWithholding))

/-- `Art. 36(4)` year-end PE duration status. -/
inductive PermanentEstablishmentDurationStatus where
  | pendingAtYearEnd
  | durationNotExceeded
  | exceeded
deriving DecidableEq, Repr

/-- `Art. 36(4)` disposition of non-resident Romanian activity. -/
inductive PermanentEstablishmentDeferralDisposition where
  | awaitNextYear
  | outsidePermanentEstablishmentScope
  | assessFromStart (netCitDue : Rat)
deriving DecidableEq, Repr

/-- Evaluate `Art. 36(4)` deferred PE determination across year-end. -/
def evalDelayedRomanianPermanentEstablishment (status : PermanentEstablishmentDurationStatus) (ownerId designatedPermanentEstablishmentId : Nat)
    (fromStartSites : List PermanentEstablishmentSiteFacts) (priorTitleVIWithholding : Rat) : Verdict PermanentEstablishmentDeferralDisposition :=
  match status with
  | .pendingAtYearEnd => .value .awaitNextYear
  | .durationNotExceeded => .value .outsidePermanentEstablishmentScope
  | .exceeded =>
      Core.Verdict.bind (evalDesignatedRomanianPermanentEstablishment ownerId designatedPermanentEstablishmentId fromStartSites priorTitleVIWithholding)
        fun due => .value (.assessFromStart due)

/-- Romanian-source income categories for a foreign legal person without a Romanian PE (`Art. 38(1)`). -/
inductive Art38SourceKind where
  | roRealEstateOrRights
  | roNaturalResources
  | roShareSale
      (art23iSatisfied : Bool)
      (treatyResidenceProved : Bool)
      (applicableTreaty : Bool)
      (romaniaMayTaxUnderTreaty : Option Bool)
deriving DecidableEq, Repr

/-- Evaluate whether a foreign legal person's Romanian-source gain is subject to 16% Romanian CIT (`Art. 38(1)`),
    blocking honestly if a DTT applies but `romaniaMayTaxUnderDtt` is `none`. -/
def evalArt38TaxableInRomania : Art38SourceKind → Verdict Bool
  | .roRealEstateOrRights | .roNaturalResources => .value true
  | .roShareSale true _ _ _ => .value false
  | .roShareSale false true true roRight => requireInputFact "a_ro_share_sale_romania_may_tax_under_treaty" [] roRight
  | .roShareSale false _ _ _ => .value true

/-- Double-taxation relief route under `Art. 39`. -/
inductive ForeignReliefRoute where
  | treatyCredit
  | exemptTreatyPermanentEstablishment
  | noApplicableTreaty
  | romanianPEofEEA
      (bothEEASourceAndResidence : Bool)
      (doubleTaxed : Bool)
      (exchangeInstrumentIfNeeded : Bool)
deriving DecidableEq, Repr

/-- Per-country (or per-source under treaty) foreign income and foreign tax paid bucket (`Art. 39`). -/
structure ForeignTaxBucket where
  countryId : Nat
  sourceId : Nat
  route : ForeignReliefRoute
  domesticTaxableBase : Rat
  foreignTaxPaid : Rat
  paidFiscalYear : Nat
  paymentDocument : Option Bool
deriving DecidableEq, Repr

/-- Output of `Art. 39` double-taxation relief evaluation (with zero carryforward and zero refund). -/
structure ForeignCreditResult where
  allowedCredit : Rat
  creditEligibleForeignTaxUnused : Rat
  nonCreditableForeignTaxPaid : Rat
  exemptPermanentEstablishmentForeignTax : Rat
  exemptPermanentEstablishmentProfit : Rat
  excessCarryforward : Rat
  excessRefund : Rat
deriving DecidableEq, Repr

/-- Ordinary per-country foreign tax credit ceiling (`Art. 39(6)`): `min(pos(paid), 16% * pos(base))`. -/
def evalOrdinaryCreditCap (domesticTaxableBase foreignTaxPaid : Rat) : Rat :=
  min (RatUtil.clampNonneg foreignTaxPaid) (cit16 domesticTaxableBase)

/-- Whether a `ForeignReliefRoute` is eligible for `Art. 39` foreign tax credit (subject to `Art. 39(6)` proof). -/
def ForeignReliefRoute.isCreditEligible : ForeignReliefRoute → Bool
  | .treatyCredit => true
  | .romanianPEofEEA a c d => a && c && d
  | .exemptTreatyPermanentEstablishment | .noApplicableTreaty => false

/-- Whether a foreign tax bucket qualifies for `Art. 39` foreign tax credit: eligible relief route
    (`treatyCredit` or qualifying `romanianPEofEEA`) with confirmed payment documentation (`Art. 39(6)`). -/
def ForeignTaxBucket.qualifiesForCredit (b : ForeignTaxBucket) : Bool :=
  b.route.isCreditEligible && (b.paymentDocument == some true)

private def ftcGrossCreditFold (buckets : List ForeignTaxBucket) : Verdict Rat :=
  buckets.foldr (fun b acc =>
    if !b.route.isCreditEligible || b.foreignTaxPaid == 0 then acc
    else
      Core.Verdict.bind (requireInputFact "payment_document" [] b.paymentDocument) fun hasDoc =>
        if !hasDoc then acc
        else Core.Verdict.bind acc fun prior =>
          .value (prior + evalOrdinaryCreditCap b.domesticTaxableBase b.foreignTaxPaid))
    (.value (0 : Rat))

/-- Evaluate `Art. 39` country-by-country foreign tax credit and `Art. 39(7)` foreign PE exemption:
    - Rejects duplicate `(country, source)` buckets, negative tax, or `paidFiscalYear ≠ currentYear` (`Art. 39(6)`).
    - Blocks honestly (`.missing [.historicalText 39 6]`) when payment documentation is unknown (`none`)
      for an otherwise eligible non-zero foreign tax payment.
    - Floors `exemptPermanentEstablishmentProfit` at `max 0 base` (`Art. 39(7)`) and partitions foreign tax paid strictly into:
      (1) credit-eligible buckets (`allowedCredit + creditEligibleForeignTaxUnused`),
      (2) non-creditable buckets (`nonCreditableForeignTaxPaid`: `.noApplicableTreaty`, failing `romanianPEofEEA`,
          or undocumented payments), and
      (3) exempt-PE buckets (`exemptPermanentEstablishmentForeignTax`); `excessCarryforward = 0` and `excessRefund = 0`. -/
def evalForeignTaxCredits (currentYear : Nat) (domesticCitBeforeCredit : Rat)
    (buckets : List ForeignTaxBucket) (separateSourcesUnderTreaty : Bool) :
    Verdict ForeignCreditResult :=
  let keys := buckets.map (fun b => (b.countryId, if separateSourcesUnderTreaty then b.sourceId else 0))
  if !keys.Nodup || domesticCitBeforeCredit < 0 ||
      buckets.any (fun b => b.foreignTaxPaid < 0 || b.paidFiscalYear != currentYear) then
    .blocked (.conflict 39 6)
  else
    Core.Verdict.bind (ftcGrossCreditFold buckets) fun grossCredit =>
      let allowed : Rat := min domesticCitBeforeCredit grossCredit
      let creditEligiblePaid : Rat :=
        ((buckets.filter ForeignTaxBucket.qualifiesForCredit).map (·.foreignTaxPaid)).sum
      let nonCreditablePaid : Rat :=
        ((buckets.filter (fun b => b.route != .exemptTreatyPermanentEstablishment && !b.qualifiesForCredit)).map (·.foreignTaxPaid)).sum
      let exemptPaid : Rat :=
        ((buckets.filter (fun b => b.route == .exemptTreatyPermanentEstablishment)).map (·.foreignTaxPaid)).sum
      let exemptProfit : Rat :=
        ((buckets.filter (fun b => b.route == .exemptTreatyPermanentEstablishment)).map (fun b => RatUtil.clampNonneg b.domesticTaxableBase)).sum
      .value {
        allowedCredit := allowed
        creditEligibleForeignTaxUnused := creditEligiblePaid - allowed
        nonCreditableForeignTaxPaid := nonCreditablePaid
        exemptPermanentEstablishmentForeignTax := exemptPaid
        exemptPermanentEstablishmentProfit := exemptProfit
        excessCarryforward := 0
        excessRefund := 0 }

/-- Romanian residual CIT on an outward foreign PE of a Romanian company (`Art. 39(2),(7)`). -/
def evalOutwardForeignPermanentEstablishmentTax (currentYear countryId : Nat) (treatyMethod : Option ForeignReliefRoute)
    (permanentEstablishmentProfit foreignTaxPaid : Rat) (paymentDocument : Option Bool) : Verdict Rat :=
  Core.Verdict.bind (requireInputFact "treaty_method" [] treatyMethod) fun route =>
    match route with
    | .exemptTreatyPermanentEstablishment => .value 0
    | .romanianPEofEEA .. => .blocked (.conflict 39 3)
    | .treatyCredit | .noApplicableTreaty =>
        Core.Verdict.bind
          (evalForeignTaxCredits currentYear (cit16 permanentEstablishmentProfit)
            [{ countryId := countryId, sourceId := 0, route := route,
               domesticTaxableBase := permanentEstablishmentProfit, foreignTaxPaid := foreignTaxPaid,
               paidFiscalYear := currentYear, paymentDocument := paymentDocument }] false)
          fun res => .value (cit16 permanentEstablishmentProfit - res.allowedCredit)

/-!
## 4. Reinvested Profit CIT Exemption (`Art. 22` + `Art. 26(1)(a)`)

Resolves **Div 8** (separation of `Art. 22(1)` asset track vs `Art. 22(1^1)` dual vocational education,
`priorExemptionUsed` deduction, `Art. 22(9)` enforcement incl. `lit. a)-b)` 2026 modified-FY rules) and
**Div 9** (exact `Rat` `qualifyingBase = exemptTax / 0.16`, `Art. 26(1)(a)` legal reserve ceiling on
`bookProfit + CIT`, exact `Rat` `min(lifeMonths/2, 60)` retention, and `Art. 22(8)` procedural flags).
-/

/-- Verbatim `Art. 22(1)` asset categories (excluding `Art. 22(1^1)` dual education which has its own track). -/
inductive ReinvestedAssetCategory where
  | techEquipmentSubgroup21
  | computersPeripheralsClass229
  | cashControlBillingClass229
  | productionProcessingOmf
  | retoolingOmf
  | softwareProgram
  | softwareUsageRight
  | generalPatent
  | nonSoftwareLicence
  | otherIneligible
deriving DecidableEq, Repr

/-- Whether an asset category qualifies under verbatim `Art. 22(1)` (patents & non-software licenses excluded). -/
def ReinvestedAssetCategory.qualifies : ReinvestedAssetCategory → Bool
  | .generalPatent | .nonSoftwareLicence | .otherIneligible => false
  | _ => true

/-- Tax depreciation method chosen for the asset (`Art. 22(9)` interaction with `Art. 28`). -/
inductive DepreciationMethodArt22 where
  | straightLineOrDeclining
  | acceleratedArt28_5b
  | superAcceleratedArt28_8_1
deriving DecidableEq, Repr

/-- 2026 fiscal-year window classification for the `Art. 22(9)` accelerated depreciation exception
    (covering calendar FY 2026, modified FY starting in 2026, and `lit. a)-b)` transition stubs). -/
inductive FiscalYearAcceleratedWindow where
  | notEligibleYear
  | calendarFiscalYear2026
  | modifiedFiscalYearStartingIn2026
  | litA_preModifiedCalendarStub2026  -- Art. 22(9) lit. a): Jan 1 .. day before first modified FY in 2026 -> EXCLUDED!
  | litB_revertedToCalendar2026       -- Art. 22(9) lit. b): Jan 1 .. Dec 31 2026 -> INCLUDED!
deriving DecidableEq, Repr

/-- Whether `Art. 22(9)` permits accelerated depreciation (`Art. 28(5)(b)`) alongside `Art. 22(1)`. -/
def art22AcceleratedDepEligible (cat : ReinvestedAssetCategory) (win : FiscalYearAcceleratedWindow) : Bool :=
  let assetOk : Bool := cat == .techEquipmentSubgroup21 || cat == .computersPeripheralsClass229
  let windowOk : Bool := match win with
    | .calendarFiscalYear2026 | .modifiedFiscalYearStartingIn2026 | .litB_revertedToCalendar2026 => true
    | .notEligibleYear | .litA_preModifiedCalendarStub2026 => false
  assetOk && windowOk

/-- Inputs for `Art. 22(1)` reinvested profit CIT exemption (zero struct defaults!). -/
structure ReinvestedProfitFacts where
  asset : ReinvestedAssetCategory
  isNewAsset : Bool
  isPutIntoOperation : Bool
  usedInEconomicActivity : Bool
  eligibleCostCommissioned : Rat
  cumulativeGrossBookProfit : Rat
  priorBookProfitRelieved : Rat
  ytdCitBeforeExemption : Rat
  priorExemptionUsed : Rat
  depreciation : DepreciationMethodArt22
  fiscalYear2026Window : FiscalYearAcceleratedWindow
deriving DecidableEq, Repr

/-- Output of `Art. 22(1)` reinvested profit CIT exemption computation. -/
structure ReinvestedProfitResult where
  qualifyingRelievedProfitBase : Rat
  exemptCit : Rat
  remainingCitDue : Rat
deriving DecidableEq, Repr

/-- Evaluate `Art. 22(1),(2),(3),(7),(9)` reinvested profit CIT exemption in exact `Rat`. -/
def evalArt22ReinvestedProfit (i : ReinvestedProfitFacts) : Verdict ReinvestedProfitResult :=
  if i.eligibleCostCommissioned < 0 || i.priorBookProfitRelieved < 0 ||
      i.ytdCitBeforeExemption < 0 || i.priorExemptionUsed < 0 then
    .blocked (.conflict 22 3)
  else
    let availableCit : Rat := RatUtil.clampNonneg (i.ytdCitBeforeExemption - i.priorExemptionUsed)
    let assetOk : Bool := i.asset.qualifies && i.isNewAsset && i.isPutIntoOperation && i.usedInEconomicActivity
    if !assetOk then
      .value { qualifyingRelievedProfitBase := 0, exemptCit := 0, remainingCitDue := availableCit }
    else if i.depreciation == .superAcceleratedArt28_8_1 ||
        (i.depreciation == .acceleratedArt28_5b && !art22AcceleratedDepEligible i.asset i.fiscalYear2026Window) then
      .blocked (.conflict 22 9)
    else
      let investable : Rat :=
        min i.eligibleCostCommissioned (RatUtil.clampNonneg (i.cumulativeGrossBookProfit - i.priorBookProfitRelieved))
      let exemptTax : Rat := min availableCit (cit16 investable)
      .value {
        qualifyingRelievedProfitBase := exemptTax / citRate16Rat
        exemptCit := exemptTax
        remainingCitDue := availableCit - exemptTax }

/-- Inputs for `Art. 22(1^1)` dual vocational education (`învățământ profesional-dual`) reinvested profit exemption. -/
structure DualEducationProfitFacts where
  qualifyingDualEducationOutlay : Rat
  cumulativeGrossBookProfit : Rat
  priorBookProfitRelieved : Rat
  ytdCitBeforeExemption : Rat
  priorExemptionUsed : Rat
deriving DecidableEq, Repr

/-- Evaluate `Art. 22(1^1)` dual vocational education CIT exemption (separate track from `Art. 22(1)` assets). -/
def evalArt22DualEducation (i : DualEducationProfitFacts) : Verdict ReinvestedProfitResult :=
  if i.qualifyingDualEducationOutlay < 0 || i.priorBookProfitRelieved < 0 ||
      i.ytdCitBeforeExemption < 0 || i.priorExemptionUsed < 0 then
    .blocked (.conflict 22 101)
  else
    let availableCit : Rat := RatUtil.clampNonneg (i.ytdCitBeforeExemption - i.priorExemptionUsed)
    let investable : Rat :=
      min i.qualifyingDualEducationOutlay (RatUtil.clampNonneg (i.cumulativeGrossBookProfit - i.priorBookProfitRelieved))
    let exemptTax : Rat := min availableCit (cit16 investable)
    .value {
      qualifyingRelievedProfitBase := exemptTax / citRate16Rat
      exemptCit := exemptTax
      remainingCitDue := availableCit - exemptTax }

/-- Deductible legal reserve ceiling (`Art. 26(1)(a)`): `min(5% * pos(bookProfit + CIT), pos(capital/5 - existing))`. -/
def evalLegalReserveCeiling (bookProfitPlusCit paidInCapital existingLegalReserve : Rat) : Rat :=
  min (RatUtil.clampNonneg bookProfitPlusCit * 5 / 100) (RatUtil.clampNonneg (paidInCapital / 5 - existingLegalReserve))

/-- Mandatory year-end reserve allocation under `Art. 22(5)`:
    `min(relievedProfit - legalReservePortion, pos(yearEndBookProfit))`; zero (with NO clawback) on year-end loss. -/
def evalArt22YearEndReserve (relievedProfit legalReservePortion yearEndBookProfit : Rat) : Verdict Rat :=
  if relievedProfit < 0 || legalReservePortion < 0 || legalReservePortion > relievedProfit then
    .blocked (.conflict 22 5)
  else
    .value (min (relievedProfit - legalReservePortion) (RatUtil.clampNonneg yearEndBookProfit))

/-- Disposal cause for `Art. 22(8)` retention test (`lit. a)-d)` statutory exceptions). -/
inductive Art22DisposalCause where
  | ordinaryDisposal
  | lawfulReorganization          -- lit. a)
  | liquidationOrBankruptcy       -- lit. b)
  | documentedDestructionOrLoss   -- lit. c)
  | theftWithJudicialEvidence     -- lit. c)
  | defectiveReplacedWithEvidence -- lit. c)
  | statutoryObligationRemoval    -- lit. d)
deriving DecidableEq, Repr

/-- Output of `Art. 22(8)` asset retention recapture evaluation. -/
structure Art22RecaptureResult where
  requiredRetentionMonths : Rat
  triggersRecapture : Bool
  recapturedCit : Rat
  requiresCpfAccessories : Bool
  requiresRectifyingReturn : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 22(8)` retention obligation (`min(usefulLifeMonths / 2, 60)` in exact `Rat`)
    and early-disposal recapture with all 4 statutory exceptions (`lit. a)-d)`). -/
def evalArt22RetentionRecapture (usefulLifeMonths heldMonths taxPreviouslyExempt : Rat)
    (cause : Art22DisposalCause) : Verdict Art22RecaptureResult :=
  if usefulLifeMonths ≤ 0 || heldMonths < 0 || taxPreviouslyExempt < 0 then
    .blocked (.conflict 22 8)
  else
    let reqMonths : Rat := min (usefulLifeMonths / 2) 60
    if cause == .ordinaryDisposal && heldMonths < reqMonths then
      .value { requiredRetentionMonths := reqMonths, triggersRecapture := true,
               recapturedCit := taxPreviouslyExempt,
               requiresCpfAccessories := true, requiresRectifyingReturn := true }
    else
      .value { requiredRetentionMonths := reqMonths, triggersRecapture := false,
               recapturedCit := 0,
               requiresCpfAccessories := false, requiresRectifyingReturn := false }

/-!
## 5. Transfer Pricing & Anti-Abuse (`Art. 11(1)-(4)` + `Art. 7 pct. 26`)

Resolves **Div 10** (separate capital/voting `%` with `0..100` validation, `Option IqrBenchmark`
blocking, both seller-income & buyer-expense adjustment sides, 6 statutory methods `lit. a)-f)`,
`Option Rat` corresponding counterparty adjustment, `economicDoubleTaxationRisk`, and
`Art. 11(1)-(3)` `Verdict.ask (.artificialTransaction txnId)`).
-/

/-- Participation, voting rights, and effective control profile (`Art. 7 pct. 26 lit. b)-d)`). -/
structure AffiliationInterest where
  participationPct : Rat
  votesPct : Rat
  effectiveControl : Bool
deriving DecidableEq, Repr

def AffiliationInterest.valid (i : AffiliationInterest) : Bool :=
  decide (0 ≤ i.participationPct) && decide (i.participationPct ≤ 100) &&
  decide (0 ≤ i.votesPct) && decide (i.votesPct ≤ 100)

def AffiliationInterest.controls (i : AffiliationInterest) : Bool :=
  i.effectiveControl || decide (max i.participationPct i.votesPct ≥ 25)

/-- Full affiliation fact pattern (`Art. 7 pct. 26 lit. a)-d)`). -/
structure AffiliationFacts where
  spousesOrRelativesToThirdDegree : Bool
  directOrIndirectBetweenParties : AffiliationInterest
  commonOwnerInFirst : AffiliationInterest
  commonOwnerInSecond : AffiliationInterest
deriving DecidableEq, Repr

/-- Evaluate affiliation under `Art. 7 pct. 26`, rejecting invalid percentages outside `[0, 100]`. -/
def evalAffiliatedArt7Pct26 (a : AffiliationFacts) : Verdict Bool :=
  if ![a.directOrIndirectBetweenParties, a.commonOwnerInFirst, a.commonOwnerInSecond].all
      AffiliationInterest.valid then
    .blocked (.conflict 7 26)
  else
    .value (a.spousesOrRelativesToThirdDegree ||
      a.directOrIndirectBetweenParties.controls ||
      (a.commonOwnerInFirst.controls && a.commonOwnerInSecond.controls))

/-- Statutory transfer pricing methods (`Art. 11(4) lit. a)-f)`). -/
inductive TpMethod where
  | cup
  | costPlus
  | resalePrice
  | tnmm
  | profitSplit
  | otherOecdMethod
deriving DecidableEq, Repr

/-- Tested party orientation (`Art. 11(4)`: income/seller vs expense/buyer). -/
inductive TpSide where
  | sellerIncome
  | buyerExpense
deriving DecidableEq, Repr

/-- Interquartile comparability range (`Q1 ≤ Median ≤ Q3`). -/
structure IqrBenchmark where
  lowerQuartile : Rat
  median : Rat
  upperQuartile : Rat
deriving DecidableEq, Repr

/-- Administrative action mode (`Art. 11(4)`). -/
inductive TpAdjustmentMode where
  | noAdjustment
  | adjustOutsideIqr
  | estimateMissingDocumentation
deriving DecidableEq, Repr

/-- Transfer pricing evaluation input (zero struct defaults!). -/
structure TpFacts where
  affiliation : AffiliationFacts
  method : TpMethod
  testedSide : TpSide
  observedPrice : Rat
  mode : TpAdjustmentMode
  benchmark : Option IqrBenchmark
  domesticOrTreatyCorrespondingApplies : Bool
deriving DecidableEq, Repr

/-- Output of `Art. 11(4)` transfer pricing evaluation. -/
structure TpResult where
  primaryTaxBaseDelta : Rat
  counterpartyCorrespondingDelta : Option Rat
  economicDoubleTaxationRisk : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 11(4)` transfer pricing primary & corresponding adjustment:
    - Seller income side: `primaryDelta = median - observed` (positive when underpriced).
    - Buyer expense side: `primaryDelta = observed - median` (positive when overpriced).
    - Blocks honestly (`.missing [.historicalText 11 4]`) when adjustment/estimation is invoked without a benchmark.
    - Returns `some (-primaryDelta)` if domestic corresponding decision or DTT MAP applies, else `none`
      with `economicDoubleTaxationRisk = (primaryDelta ≠ 0)`. -/
def evalTransferPricing (inp : TpFacts) : Verdict TpResult :=
  Core.Verdict.bind (evalAffiliatedArt7Pct26 inp.affiliation) fun linked =>
    if !linked || inp.mode == .noAdjustment then
      .value { primaryTaxBaseDelta := 0, counterpartyCorrespondingDelta := some 0,
               economicDoubleTaxationRisk := false }
    else
      match inp.benchmark with
      | none =>
          .blocked (.missing [
            .inputFact "inp_benchmark_lower_quartile_lei" [],
            .inputFact "inp_benchmark_median_lei" [],
            .inputFact "inp_benchmark_upper_quartile_lei" []
          ])
      | some b =>
          if b.median < b.lowerQuartile || b.upperQuartile < b.median then
            .blocked (.conflict 11 4)
          else
            let needsAdj : Bool :=
              inp.mode == .estimateMissingDocumentation ||
              decide (inp.observedPrice < b.lowerQuartile) ||
              decide (b.upperQuartile < inp.observedPrice)
            let primaryDelta : Rat :=
              if !needsAdj then 0
              else match inp.testedSide with
                | .sellerIncome => b.median - inp.observedPrice
                | .buyerExpense => inp.observedPrice - b.median
            if inp.domesticOrTreatyCorrespondingApplies then
              .value { primaryTaxBaseDelta := primaryDelta,
                       counterpartyCorrespondingDelta := some (-primaryDelta),
                       economicDoubleTaxationRisk := false }
            else
              .value { primaryTaxBaseDelta := primaryDelta,
                       counterpartyCorrespondingDelta := none,
                       economicDoubleTaxationRisk := decide (primaryDelta ≠ 0) }

/-- `Art. 11(1)-(3)` cross-border artificial transaction DTT exclusion: never silently collapses
    the open-textured `artificialTransaction` judgment to a Boolean. -/
def evalCrossBorderTreatyArtificiality (txnId : Nat) (isCrossBorder treatyNormallyApplies : Bool) :
    Verdict Bool :=
  if !treatyNormallyApplies then .value false
  else if !isCrossBorder then .value true
  else .ask (.artificialTransaction txnId) (.value false) (.value true)

/-!
## 6. Pillar 2 Global Minimum Tax (`Legea nr. 431/2023` incl. `OG nr. 21/2025`)

Resolves **Div 11** (`Art. 2(2)` 12-month leap FY + 4-decimal rounding before multiplication,
`Art. 2(3)` December ECB average FX rate, `Art. 2(4)-(5)` 95%/85% elect-in), **Div 12** (`Art. 52`
Dec-31 drafting ambiguity + `Art. 32(6)` opening/closing average), **Div 13** (`Option Rat` ETR),
**Div 14** (separate QDMTT pool, `Art. 17(5)` `Art. 33` exception, `Art. 17(6)` 4-year reversal),
**Div 15** (`Arts. 8–16` IIR/UTPR, `Art. 16(3)` UPE-IIR zeroing, `Art. 57(2)` UTPR start date,
`Art. 16(8)-(9)` multi-jurisdiction UTPR allocation, `Art. 36(24)` UTPR safe harbour, `Art. 53` initial phase),
**Div 16** (`Art. 34(2)` absent vs unknown prior years, `Art. 36(10),(11)` CbCR lower bound & SBIE disclosure),
and **Div 17** (`Arts. 48(7)-(10), 53(5), 55` filing deadlines).
-/

/-- Pillar 2 effective start dates (`Art. 57(1)-(2)`). -/
def pillar2IirQdmttStartDay : Day := ymd 2023 12 31
def pillar2UtprStartDay : Day := ymd 2024 12 31

/-- Pillar 2 global minimum effective tax rate (`Art. 6 pct. 1`, `Art. 31(1)`): `15%`. -/
def pillar2MinEtrRat : Rat := (pillar2MinEtrPct : Rat) / 100

/-- One of the 4 preceding fiscal years tested under `Art. 2(1)-(2)`. -/
structure PriorFiscalYearScopeRecord where
  isTwelveMonths : Bool
  days : Nat
  consolidatedRevenueEur : Rat
deriving DecidableEq, Repr

/-- Validate consistency between `isTwelveMonths` and `days` (`Art. 2(2)`):
    a 12-month FY must have `365` or `366` days; a non-12-month FY must have `days > 0`
    and `days ∉ {365, 366}`. -/
def PriorFiscalYearScopeRecord.daysConsistent (r : PriorFiscalYearScopeRecord) : Bool :=
  if r.isTwelveMonths then r.days == 365 || r.days == 366
  else r.days > 0 && r.days != 365 && r.days != 366

/-- `Art. 2(2)` proportional revenue threshold in EUR:
    - A 12-month FY (including a 366-day leap year!) keeps the exact `750,000,000 EUR` threshold.
    - A non-12-month FY multiplies `750,000,000` by `days / 365` **rounded half-up to 4 decimal places**. -/
def pillar2ScopeThresholdEur (y : PriorFiscalYearScopeRecord) : Rat :=
  let factor : Rat :=
    if y.isTwelveMonths then 1
    else (((2 * y.days * 10000 + 365) / (2 * 365) : Nat) : Rat) / 10000
  (pillar2ThresholdEur : Rat) * factor

/-- `Art. 2(3)` EUR-to-RON conversion using the December prior-year ECB average FX rate,
    blocking honestly if missing (`none`) or non-positive. -/
def evalPillar2ThresholdInRon (thresholdEur : Rat) (priorDecemberEcbAvgFx : Option Rat) : Verdict Rat :=
  Core.Verdict.bind (requireInputFact "prior_december_ecb_avg_fx" [] priorDecemberEcbAvgFx) fun fx =>
    if fx ≤ 0 then .blocked (.conflict 2 3) else .value (thresholdEur * fx)

/-- `Art. 2(4)` excluded entity categories (`lit. a)` mandatory; `lit. b)-c)` waivable via 5-year election `Art. 2(5)`). -/
inductive ExcludedEntityCategory where
  | ordinary
  | governmentIntlNonprofitOrPension
  | ultimateFundOrRealEstateVehicle
  | owned95ActivityTest (ownershipPct : Rat) (qualifyingActivity : Bool)
  | owned85IncomeTest (ownershipPct : Rat) (qualifyingIncome : Bool)
deriving DecidableEq, Repr

private def excludedCategoryValid : ExcludedEntityCategory → Bool
  | .owned95ActivityTest p _ | .owned85IncomeTest p _ => decide (0 ≤ p) && decide (p ≤ 100)
  | _ => true

/-- Whether an entity is excluded under `Art. 2(4)-(5)` (5-year `electIn` waives ONLY `lit. b)` and `lit. c)`). -/
def isPillar2ExcludedEntity (cat : ExcludedEntityCategory) (electIn5Yr : Bool) : Bool :=
  match cat with
  | .ordinary => false
  | .governmentIntlNonprofitOrPension | .ultimateFundOrRealEstateVehicle => true
  | .owned95ActivityTest pct act => !electIn5Yr && decide (pct ≥ 95) && act
  | .owned85IncomeTest pct inc => !electIn5Yr && decide (pct ≥ 85) && inc

/-- Evaluate Pillar 2 scope (`Art. 2(1)-(5)`): Romanian CE in an MNE or large domestic group,
    not excluded, with `≥ 2` of the `4` preceding FYs meeting `pillar2ScopeThresholdEur`. -/
def evalPillar2Scope (isRomanianConstituent isMneOrLargeDomestic : Bool)
    (cat : ExcludedEntityCategory) (electIn5Yr : Bool)
    (preceding4FYs : List PriorFiscalYearScopeRecord) : Verdict Bool :=
  if !isRomanianConstituent || !isMneOrLargeDomestic then .value false
  else if !excludedCategoryValid cat then .blocked (.conflict 2 4)
  else if isPillar2ExcludedEntity cat electIn5Yr then .value false
  else if preceding4FYs.length != 4 then .blocked (.missing [.inputFact "preceding4_f_ys" []])
  else if preceding4FYs.any (fun y => !y.daysConsistent || y.consolidatedRevenueEur < 0) then
    .blocked (.conflict 2 2)
  else
    .value (decide (2 ≤ (preceding4FYs.filter (fun y => decide (y.consolidatedRevenueEur ≥ pillar2ScopeThresholdEur y))).length))

/-- The SBIE rates of `Art. 52(1)-(2)` and `Art. 32(4)-(5)` as one schedule of `(payroll, tangible assets)` rates.
    The two tables have the same rows (`sbie_tables_share_their_rows`). -/
private def sbieRates : Schedule (Rate × Rate) :=
  let payroll := Parameters.Profit.sbiePayrollCarveOutRate
  let tangible := Parameters.Profit.sbieTangibleAssetCarveOutRate
  let pair (p t : Step Rate) : Step (Rate × Rate) := { first := p.first, value := (p.value, t.value), source := p.source }
  { name := payroll.name, earliest := pair payroll.earliest tangible.earliest
    later := List.zipWith pair payroll.later tangible.later }

theorem sbie_tables_share_their_rows :
    Parameters.Profit.sbiePayrollCarveOutRate.steps.map (·.first) =
      Parameters.Profit.sbieTangibleAssetCarveOutRate.steps.map (·.first) := by
  decide +kernel

/-- A rate in basis points. -/
private def rateBps (r : Rate) : Nat := r.num * 10000 / r.den

/-- SBIE rates in basis points `(payrollBps, tangibleAssetsBps)` of the fiscal year that begins on 31 December of
    `year`: the row of that year in `Art. 52(1)-(2)` for 2023 to 2032, and the 5% of `Art. 32(4)-(5)` after. A year
    before the first row is before coverage: the law applies to fiscal years "care încep de la data de 31
    decembrie 2023" (`Art. 57`). -/
def sbieTransitionalRatesBps (year : Nat) : Verdict (Nat × Nat) :=
  (sbieRates.eval (ymd year 12 31)).map fun rates => (rateBps rates.1, rateBps rates.2)

/-- Explicit statutory reading selector for `Art. 52(1)-(2)`'s `"care începe la data de 31 decembrie"`
    wording on non-Dec-31 FY starts in `2024..2033`:
    - `literalDecember31`: literal wording — only FYs starting on 31 Dec of `2023..2032` receive the
      transitional schedule; non-Dec-31 starts default to the permanent `5% / 5%` (`500 / 500` bps).
    - `anchoredDec31OnOrAfter`: Directive (EU) 2022/2523 Art. 48 & `Art. 57(1)` anchored reading
      (`"care încep de la data de 31 decembrie"`): row `Y` covers FYs starting on or after `31 Dec Y`
      and before `31 Dec (Y + 1)`, so a non-Dec-31 start in `Y ∈ 2024..2033` takes row `Y - 1`
      (`2024-01-01 -> (1000, 800)`, `2025-01-01 -> (980, 780)`, `2033-01-01 -> (580, 540)`).
    - `annualRowByStartYear`: OECD Model Rules Art. 9.2.1 reading (`row = Y`, hence `(500, 500)` in `2033`);
      not supported by the literal Romanian text or Directive 2022/2523 Art. 48, included only as an explicit
      OECD-aligned selector. -/
inductive Art52DateReading where
  | literalDecember31
  | anchoredDec31OnOrAfter
  | annualRowByStartYear
deriving DecidableEq, Repr

/-- Resolve SBIE carve-out rates `(payrollBps, tangibleAssetsBps)` for a FY start date:
    - All readings agree on Dec 31 starts (`2023..2032` transitional rows, `≥ 2033-12-31` permanent `500/500`)
      and on `2034-01-01+` (`500/500`).
    - Blocks `.disputed 5201` on every non-Dec-31 start where readings differ (`2024-01-01..2033-12-30`)
      when no explicit reading is supplied. -/
def evalSbieRates (fiscalYearStart : Core.Date) (reading : Option Art52DateReading) : Verdict (Nat × Nat) :=
  if !validCivilDate fiscalYearStart || fiscalYearStart.serial < pillar2IirQdmttStartDay then
    .blocked (.outOfScope 5701)
  else if (fiscalYearStart.month == 12 && fiscalYearStart.day == 31) || fiscalYearStart.year > 2033 then -- statutory-date: Legea nr. 431/2023 Art. 52(1)-(2), Art. 32(4)-(5)
    sbieTransitionalRatesBps fiscalYearStart.year.toNat
  else match reading with
    | none => .blocked (.disputed 5201)
    | some .literalDecember31 => .value (500, 500)
    | some .anchoredDec31OnOrAfter => sbieTransitionalRatesBps (fiscalYearStart.year.toNat - 1)
    | some .annualRowByStartYear => sbieTransitionalRatesBps fiscalYearStart.year.toNat

/-- Eligible payroll and opening/closing tangible assets carrying values (`Art. 32(4)-(6)`). -/
structure SubstanceFacts where
  eligiblePayroll : Rat
  eligibleOpeningTangibleAssets : Rat
  eligibleClosingTangibleAssets : Rat
deriving DecidableEq, Repr

/-- Compute Substance-Based Income Exclusion (`Art. 32` + `Art. 52`, incl. `OG 21/2025` `Art. 32(2)` opt-out
    and `Art. 32(6)` opening/closing average carrying value). -/
def evalSbieExclusion (fiscalYearStart : Core.Date) (reading : Option Art52DateReading)
    (electOutOfSbie : Bool) (s : SubstanceFacts) : Verdict Rat :=
  if s.eligiblePayroll < 0 || s.eligibleOpeningTangibleAssets < 0 || s.eligibleClosingTangibleAssets < 0 then
    .blocked (.conflict 32 5)
  else if !validCivilDate fiscalYearStart || fiscalYearStart.serial < pillar2IirQdmttStartDay then
    .blocked (.outOfScope 5701)
  else if electOutOfSbie then .value 0
  else
    Core.Verdict.bind (evalSbieRates fiscalYearStart reading) fun (payBps, assetBps) =>
      let avgAssets : Rat := (s.eligibleOpeningTangibleAssets + s.eligibleClosingTangibleAssets) / 2
      .value ((s.eligiblePayroll * (payBps : Rat) + avgAssets * (assetBps : Rat)) / 10000)

/-- Constituent-entity figures entering jurisdictional pooling (`Art. 30(1)-(4)`). -/
structure ConstituentEntityFigures where
  entityId : Nat
  adjustedCoveredTaxes : Rat
  qualifiedIncomeOrLoss : Rat
  isInvestmentEntity : Bool
  isStateless : Bool
deriving DecidableEq, Repr

/-- Aggregated jurisdictional Pillar 2 pool (`Arts. 30–33`). -/
structure JurisdictionPool where
  adjustedCoveredTaxes : Rat
  netQualifiedIncome : Rat
  sbieAmount : Rat
  additionalCurrentTopUpArt33 : Rat
deriving DecidableEq, Repr

/-- Build an ordinary `Art. 30` jurisdictional pool (excluding investment entities per `Art. 30(3)`
    and enforcing separate stateless entity pooling per `Art. 30(4)`). -/
def evalBuildOrdinaryJurisdictionPool (entities : List ConstituentEntityFigures)
    (sbieAmount additionalTopUpArt33 : Rat) : Verdict JurisdictionPool :=
  let eligible := entities.filter (fun e => !e.isInvestmentEntity)
  if !(entities.map (·.entityId)).Nodup || sbieAmount < 0 || additionalTopUpArt33 < 0 then
    .blocked (.conflict 30 31)
  else if eligible.any (·.isStateless) && eligible.length > 1 then
    .blocked (.conflict 30 4)
  else
    .value {
      adjustedCoveredTaxes := (eligible.map (·.adjustedCoveredTaxes)).sum
      netQualifiedIncome := (eligible.map (·.qualifiedIncomeOrLoss)).sum
      sbieAmount := sbieAmount
      additionalCurrentTopUpArt33 := additionalTopUpArt33 }

/-- Jurisdictional Effective Tax Rate (`Art. 30(1)`): `none` when `netQualifiedIncome ≤ 0`. -/
def effectiveTaxRate (pool : JurisdictionPool) : Option Rat :=
  if pool.netQualifiedIncome > 0 then some (pool.adjustedCoveredTaxes / pool.netQualifiedIncome)
  else none

/-- Top-up tax percentage (`Art. 31(2)`): `max(0, 15% - ETR)`. -/
def topUpTaxPct (etr : Rat) : Rat :=
  RatUtil.clampNonneg (pillar2MinEtrRat - etr)

/-- Excess profit (`Art. 31(4)`): `max(0, netQualifiedIncome - SBIE)`. -/
def excessProfit (netQualifiedIncome sbie : Rat) : Rat :=
  RatUtil.clampNonneg (netQualifiedIncome - sbie)

/-- Gross jurisdictional top-up tax before QDMTT deduction (`Art. 31(3)`). -/
def grossJurisdictionalTopUp (pool : JurisdictionPool) : Rat :=
  let baseCharge : Rat := match effectiveTaxRate pool with
    | some etr => topUpTaxPct etr * excessProfit pool.netQualifiedIncome pool.sbieAmount
    | none => 0
  RatUtil.clampNonneg (baseCharge + pool.additionalCurrentTopUpArt33)

/-- Net jurisdictional top-up tax after subtracting qualified domestic minimum top-up tax (`Art. 31(3),(8)`). -/
def evalJurisdictionalTopUp (pool : JurisdictionPool) (qualifiedDomesticTopUp : Rat) : Verdict Rat :=
  if pool.sbieAmount < 0 || pool.additionalCurrentTopUpArt33 < 0 || qualifiedDomesticTopUp < 0 then
    .blocked (.conflict 31 3)
  else
    .value (RatUtil.clampNonneg (grossJurisdictionalTopUp pool - qualifiedDomesticTopUp))

/-- Accounting basis for Romanian QDMTT (`Art. 17(3)`). -/
inductive QdmttAccountingBasis where
  | romanianLocalStandards
  | groupConsolidatedStandardArt19
deriving DecidableEq, Repr

/-- Determine QDMTT accounting basis (`Art. 17(3)`): local standards only if ALL Romanian CEs use the
    same Romanian accounting standard AND share the group's fiscal year. -/
def evalQdmttAccountingBasis (allSameLocalStandard sameFiscalYearAsGroup : Bool) : QdmttAccountingBasis :=
  if allSameLocalStandard && sameFiscalYearAsGroup then .romanianLocalStandards
  else .groupConsolidatedStandardArt19

/-- Romanian QDMTT (`Art. 18(2),(5),(7)`): 100% of domestic pool top-up regardless of UPE ownership %,
    zero for transparent or investment entities (`Art. 18(2)`). -/
def evalRomanianQdmtt (isArt18TransparentOrInvestment : Bool) (domesticPool : JurisdictionPool) :
    Verdict Rat :=
  if isArt18TransparentOrInvestment then .value 0
  else evalJurisdictionalTopUp domesticPool 0

/-- `Art. 17(6)` unpaid QDMTT add-back after 4 following FYs (MNE groups ONLY, NOT large domestic groups). -/
def evalUnpaidQdmttReversal (unpaidQdmtt : Rat) (completedFollowingFYs : Nat)
    (isPurelyDomesticGroup : Bool) : Verdict Rat :=
  if unpaidQdmtt < 0 then .blocked (.conflict 17 6)
  else .value (if !isPurelyDomesticGroup && completedFollowingFYs ≥ 4 then unpaidQdmtt else 0)

/-- Single-year jurisdictional GloBE revenue and qualifying income (`Art. 34`). -/
structure GlobeYearFigures where
  revenueEur : Rat
  incomeOrLossEur : Rat
deriving DecidableEq, Repr

/-- Prior-year presence status for `Art. 34(2)` de minimis averaging (`absent` excluded from denominator;
    `unknown` blocks honestly). -/
inductive PriorYearPresence where
  | absent
  | known (figures : GlobeYearFigures)
  | unknown
deriving DecidableEq, Repr

/-- Evaluate `Art. 34` annual jurisdictional de minimis exclusion (`avgRev < 10M EUR` AND `avgIncome < 1M EUR`),
    excluding stateless & investment entities (`Art. 34(6)`). -/
def evalPillar2DeMinimis (elected ordinaryNonInvestmentNonStateless : Bool)
    (current : GlobeYearFigures) (prior1 prior2 : PriorYearPresence) : Verdict Bool :=
  if !elected || !ordinaryNonInvestmentNonStateless then .value false
  else if prior1 == .unknown || prior2 == .unknown then
    let missing : List FactKey :=
      (if prior1 == .unknown then [.inputFact "prior1" []] else []) ++
      (if prior2 == .unknown then [.inputFact "prior2" []] else [])
    .blocked (.missing missing)
  else
    let activeYears : List GlobeYearFigures :=
      current :: ([prior1, prior2].filterMap fun
        | .known g => some g
        | .absent | .unknown => none)
    let n : Rat := (activeYears.length : Rat)
    .value (decide ((activeYears.map (·.revenueEur)).sum < (pillar2DeMinimisRevEur : Rat) * n) &&
      decide ((activeYears.map (·.incomeOrLossEur)).sum < (pillar2DeMinimisProfitEur : Rat) * n))

/-- `Art. 36(9)` Transitional CbCR Safe Harbour simplified ETR hurdle of a fiscal year that begins in
    `fiscalYearStartYear`, read from `cbcrSafeHarbourEffectiveTaxRate`. A year before its first row is before coverage. -/
def cbcrSimplifiedEtrHurdle (fiscalYearStartYear : Nat) : Verdict Rat :=
  (Parameters.Profit.cbcrSafeHarbourEffectiveTaxRate.eval (ymd fiscalYearStartYear 12 31)).map (·.toRat)

/-- Inputs for `Art. 36(1)-(13),(20)` Transitional CbCR Safe Harbour (zero struct defaults!). -/
structure CbcrSafeHarbourFacts where
  fiscalYearStart : Core.Date
  fiscalYearEndInclusive : Core.Date
  elected : Bool
  hasQualifiedCbcrOrDomesticFinancials : Bool
  excludedUnderArt36_13 : Bool
  /-- G7 (`Art. 36(20)`, `Art. 42(1)-(2)`): whether this is the jurisdiction of a transparent UPE
      with a non-qualifying owner (bars CbCR safe harbour if `some true`; blocks `.missing` if `none`;
      only `some false` permits relief). -/
  isTransparentUpeWithNonQualifyingOwnerArt36_20 : Option Bool
  failedOnceOutAlwaysOut : Bool
  totalRevenueEur : Rat
  adjustedPbtEur : Rat
  simplifiedCoveredTaxesEur : Rat
  sbieWithDisclosuresArt36_10 : Option Rat
deriving DecidableEq, Repr

/-- Evaluate `Art. 36(1)-(13),(20)` Transitional CbCR Safe Harbour:
    - Window: `2023-12-31 ≤ start ≤ 2026-12-31` and `start ≤ stop ≤ 2028-06-30`.
    - G7 (`Art. 36(20)`): checks `isTransparentUpeWithNonQualifyingOwnerArt36_20` BEFORE short-circuiting
      on de minimis or simplified ETR (`some true` -> `.value false`, `none` -> `.blocked (.missing [36, 20])`).
    - Short-circuits to `.value true` if de minimis (`< 10M & < 1M`) or simplified ETR (`15/16/17%`) passes;
      blocks `.missing [.historicalText 36 10]` ONLY when routine-profits test needs missing SBIE disclosures. -/
def evalTransitionalCbcrSafeHarbour (f : CbcrSafeHarbourFacts) : Verdict Bool :=
  if !validCivilDate f.fiscalYearStart || !validCivilDate f.fiscalYearEndInclusive || f.fiscalYearEndInclusive.serial < f.fiscalYearStart.serial then
    .blocked (.conflict 36 11)
  else if !f.elected || !f.hasQualifiedCbcrOrDomesticFinancials ||
      f.excludedUnderArt36_13 || f.failedOnceOutAlwaysOut ||
      f.isTransparentUpeWithNonQualifyingOwnerArt36_20 == some true ||
      f.fiscalYearStart.serial < pillar2IirQdmttStartDay ||
      f.fiscalYearStart.serial > ymd 2026 12 31 ||
      f.fiscalYearEndInclusive.serial > ymd 2028 6 30 then
    .value false
  else
    Core.Verdict.bind (requireInputFact "f_is_transparent_upe_with_non_qualifying_owner_art36_20" [] f.isTransparentUpeWithNonQualifyingOwnerArt36_20) fun barredArt36_20 =>
      if barredArt36_20 then .value false
      else
        Core.Verdict.bind (cbcrSimplifiedEtrHurdle f.fiscalYearStart.year.toNat) fun hurdle =>
        if (f.totalRevenueEur < (pillar2DeMinimisRevEur : Rat) &&
            f.adjustedPbtEur < (pillar2DeMinimisProfitEur : Rat)) ||
            (f.adjustedPbtEur > 0 && f.simplifiedCoveredTaxesEur ≥ f.adjustedPbtEur * hurdle) then
          .value true
        else
          Core.Verdict.bind (requireInputFact "f_sbie_with_disclosures_art36_10_eur" [] f.sbieWithDisclosuresArt36_10) fun sbie =>
            if sbie < 0 then .blocked (.conflict 36 10)
            else .value (decide (f.adjustedPbtEur ≤ sbie))

/-- G4 (`Art. 36(24)`): Transitional UTPR Safe Harbour for UPE jurisdiction (`CIT rate ≥ 20%`,
    actual FY duration `≤ 12` months verified directly from `fiscalYearStart` and `fyEnd` via
    `fyEnd < fiscalYearStart.monthsLater 12`, starting `2024-12-31 ≤ fiscalYearStart ≤ 2025-12-31` and
    ending strictly `< 2026-12-31`). No redundant manual month-count argument! -/
def evalTransitionalUtprSafeHarbour (upeNominalCitRatePct : Rat)
    (fiscalYearStart fiscalYearEnd : Core.Date) : Verdict Bool :=
  if !validCivilDate fiscalYearStart || !validCivilDate fiscalYearEnd || fiscalYearEnd.serial < fiscalYearStart.serial || upeNominalCitRatePct < 0 then
    .blocked (.conflict 36 24)
  else
    .value (decide (20 ≤ upeNominalCitRatePct) &&
      decide (fiscalYearEnd.serial < (monthsLater fiscalYearStart 12).serial) &&
      decide (fiscalYearStart.serial ≥ pillar2UtprStartDay) &&
      decide (fiscalYearStart.serial ≤ ymd 2025 12 31) &&
      decide (fiscalYearEnd.serial < ymd 2026 12 31))

/-- G3 (`Legea 431/2023 Arts. 8, 10, 16, 53(1)-(2)`): Charge kind tested against the `Art. 53`
    initial-phase exclusion:
    - `.domesticArt8_2Or10_2OrQdmtt`: Romanian domestic top-up tax / QDMTT (`Art. 8(2)` RO UPE or
      `Art. 10(2)` RO intermediate of excluded UPE for Romanian low-tax entities) -> eligible under `Art. 53(1)`!
    - `.foreignIirArt8_1Or10_1`: Romanian parent IIR on a foreign or stateless low-tax constituent
      entity (`Art. 8(1)` / `Art. 10(1)`) -> NEVER excluded by `Art. 53`!
    - `.utprThirdCountryUpeArt16_2`: Romanian UTPR (`Art. 16(2)`) for an MNE with third-country UPE
      -> eligible under `Art. 53(2)` (MNE only, NOT large domestic group)! -/
inductive InitialPhaseChargeKind where
  | domesticArt8_2Or10_2OrQdmtt
  | foreignIirArt8_1Or10_1
  | utprThirdCountryUpeArt16_2
deriving DecidableEq, Repr

/-- G3 (`Art. 53(1)-(4)`, `OG 21/2025 Art. 53(3^1)`): Charge-scoped Initial Phase of International
    Activity / Large Domestic Group Exclusion (first 5 years, `≤ 6` jurisdictions for MNEs,
    `≤ EUR 50,000,000` tangible assets outside reference jurisdiction).
    Strictly enforces statutory scope:
    - `.foreignIirArt8_1Or10_1` (`Art. 8(1)` / `Art. 10(1)` foreign subsidiary IIR) ALWAYS returns `.value false`;
    - `.utprThirdCountryUpeArt16_2` (`Art. 53(2)`) applies ONLY to MNEs (`!isLargeDomesticGroup`);
    - `.domesticArt8_2Or10_2OrQdmtt` (`Art. 53(1)(a)-(b)`) covers Romanian domestic charges (`Art. 8(2)`,
      `Art. 10(2)`, and Romanian QDMTT). -/
def evalInitialPhaseExclusion (charge : InitialPhaseChargeKind) (isLargeDomesticGroup : Bool)
    (yearIndexInScope jurisdictionCount : Nat) (nonReferenceTangibleAssetsEur : Rat) : Verdict Bool :=
  if nonReferenceTangibleAssetsEur < 0 then .blocked (.conflict 53 3)
  else
    match charge with
    | .foreignIirArt8_1Or10_1 => .value false
    | .utprThirdCountryUpeArt16_2 =>
        .value (!isLargeDomesticGroup &&
          decide (1 ≤ yearIndexInScope) && decide (yearIndexInScope ≤ 5) &&
          decide (jurisdictionCount ≤ 6) && decide (nonReferenceTangibleAssetsEur ≤ 50000000))
    | .domesticArt8_2Or10_2OrQdmtt =>
        let jurisOk : Bool := isLargeDomesticGroup || decide (jurisdictionCount ≤ 6)
        .value (decide (1 ≤ yearIndexInScope) && decide (yearIndexInScope ≤ 5) &&
          jurisOk && decide (nonReferenceTangibleAssetsEur ≤ 50000000))

/-- Romanian parent tier under `Arts. 8–11`. -/
inductive RomanianParentTier where
  | ultimateParent
  | intermediateThirdCountry (upeHasQualifiedIir controllingThirdCountryIntermediateHasIir : Bool)
  | intermediateExcludedUpe (controllingIntermediateHasQualifiedIir : Bool)
  | partlyOwnedParent (whollyOwnedByHigherQualifiedPope : Bool)
deriving DecidableEq, Repr

/-- Whether IIR applies to the Romanian parent (`Arts. 8–11`). -/
def iirAppliesToParent : RomanianParentTier → Bool
  | .ultimateParent => true
  | .intermediateThirdCountry upe inter => !upe && !inter
  | .intermediateExcludedUpe inter => !inter
  | .partlyOwnedParent higher => !higher

/-- Compute Romanian parent IIR charge (`Arts. 8–13`) using the `Art. 12(2)` profit-based inclusion ratio,
    `Art. 12(3)(a)` 100% inclusion for parent's own low-tax liability, and `Art. 13` lower-tier offset. -/
def evalParentIir (tier : RomanianParentTier) (isParentOwnTax : Bool)
    (entityTopUp qualifiedProfit profitOfOtherOwners lowerTierOffset : Rat) : Verdict Rat :=
  if !iirAppliesToParent tier then .value 0
  else if entityTopUp < 0 || lowerTierOffset < 0 then .blocked (.conflict 12 13)
  else if isParentOwnTax then
    if lowerTierOffset != 0 then .blocked (.conflict 12 13) else .value entityTopUp
  else if qualifiedProfit ≤ 0 || profitOfOtherOwners < 0 || profitOfOtherOwners > qualifiedProfit then
    .blocked (.disputed 1202)
  else
    let grossShare : Rat := entityTopUp * (qualifiedProfit - profitOfOtherOwners) / qualifiedProfit
    if lowerTierOffset > grossShare then .blocked (.conflict 12 13)
    else .value (grossShare - lowerTierOffset)

/-- Whether Romanian UTPR applies to a constituent entity (`Arts. 14–15` + `Art. 57(2)` start gate `2024-12-31`). -/
def evalUtprApplicable (fiscalYearStart : Core.Date) (isMne isInvestmentEntity thirdCountryUpe
    excludedUpe qualifiedUpeIir lowTaxUpe iirCoversUpeAndLocal : Bool) : Bool :=
  validCivilDate fiscalYearStart && decide (fiscalYearStart.serial ≥ pillar2UtprStartDay) && isMne && !isInvestmentEntity &&
    (excludedUpe || (thirdCountryUpe && (!qualifiedUpeIir || (lowTaxUpe && !iirCoversUpeAndLocal))))

/-- Exact Pillar 2 charging order outcome (`QDMTT -> IIR -> UTPR -> Unallocated`). -/
structure ChargeWaterfall where
  qdmtt : Rat
  iir : Rat
  utprPool : Rat
  unallocated : Rat
deriving DecidableEq, Repr

/-- Settle residual top-up tax across IIR, UTPR, and explicit unallocated share (`Arts. 12–16`). -/
def settleChargeWaterfall (qdmtt residual netIirRatio : Rat) (applyUtpr : Bool) : ChargeWaterfall :=
  let iirAmt : Rat := residual * netIirRatio
  let afterIir : Rat := residual - iirAmt
  let utprAmt : Rat := if applyUtpr then afterIir else 0
  { qdmtt := qdmtt, iir := iirAmt, utprPool := utprAmt, unallocated := afterIir - utprAmt }

/-- Evaluate Pillar 2 QDMTT -> IIR -> UTPR charging order (`Arts. 12–18, 31, 33, 57(2)`):
    - Under `qdmttSafeHarbour = true`, preserves `uncollectedAdditionalArt33` per `Art. 17(5)`!
    - Under `allUpeInterestUnderQualifiedIir = true`, zeroes UTPR per `Art. 16(3)`!
    - Gates UTPR on `fiscalYearStart ≥ 2024-12-31` per `Art. 57(2)`! -/
def evalPillar2ChargeOrder (fiscalYearStart : Core.Date) (ordinaryPool : JurisdictionPool)
    (qualifiedDomesticTopUp : Rat) (qdmttSafeHarbour : Bool)
    (uncollectedAdditionalArt33 netIirRatio : Rat)
    (allUpeInterestUnderQualifiedIir utprAppliesToGroup : Bool) : Verdict ChargeWaterfall :=
  if !validCivilDate fiscalYearStart || fiscalYearStart.serial < pillar2IirQdmttStartDay then
    .blocked (.outOfScope 5701)
  else if netIirRatio < 0 || netIirRatio > 1 || uncollectedAdditionalArt33 < 0 ||
      uncollectedAdditionalArt33 > ordinaryPool.additionalCurrentTopUpArt33 then
    .blocked (.conflict 12 17)
  else
    Core.Verdict.bind (evalJurisdictionalTopUp ordinaryPool qualifiedDomesticTopUp) fun postQdmtt =>
      let residual : Rat := if qdmttSafeHarbour then uncollectedAdditionalArt33 else postQdmtt
      let utprOn : Bool :=
        utprAppliesToGroup && !allUpeInterestUnderQualifiedIir &&
        decide (fiscalYearStart.serial ≥ pillar2UtprStartDay)
      .value (settleChargeWaterfall qualifiedDomesticTopUp residual netIirRatio utprOn)

/-- Qualified UTPR jurisdiction input (`Art. 16(5)-(9)`). -/
structure UtprJurisdictionFacts where
  jurisdictionId : Nat
  fullTimeEquivalentEmployees : Rat
  netTangibleAssets : Rat
  suspendedUnderArt16_8 : Bool
deriving DecidableEq, Repr

/-- `Art. 16(5)` 50/50 UTPR weight formula (`(emp/totalEmp + assets/totalAssets) / 2`). -/
def utprWeight5050 (emp totalEmp assets totalAssets : Rat) : Rat :=
  (emp / totalEmp + assets / totalAssets) / 2

/-- Allocate total UTPR residual across all qualified UTPR jurisdictions (`Art. 16(5)-(9)`):
    - Excludes `Art. 16(8)` suspended jurisdictions from both shares and denominators;
    - Restores ALL jurisdictions if all are suspended (`Art. 16(9)`);
    - Blocks `.disputed 1605` if active employee or asset denominator is `0`. -/
def evalAllocateUtpr (utprResidual : Rat) (jurisdictions : List UtprJurisdictionFacts) :
    Verdict (List (Nat × Rat)) :=
  if utprResidual < 0 || !(jurisdictions.map (·.jurisdictionId)).Nodup ||
      jurisdictions.any (fun j => j.fullTimeEquivalentEmployees < 0 || j.netTangibleAssets < 0) then
    .blocked (.conflict 16 5)
  else if utprResidual == 0 then
    .value (jurisdictions.map (fun j => (j.jurisdictionId, 0)))
  else
    let allSuspended : Bool := jurisdictions.all (·.suspendedUnderArt16_8)
    let active := jurisdictions.filter (fun j => allSuspended || !j.suspendedUnderArt16_8)
    let totalEmp : Rat := (active.map (·.fullTimeEquivalentEmployees)).sum
    let totalAssets : Rat := (active.map (·.netTangibleAssets)).sum
    if totalEmp == 0 || totalAssets == 0 then .blocked (.disputed 1605)
    else
      .value (jurisdictions.map fun j =>
        (j.jurisdictionId,
          if allSuspended || !j.suspendedUnderArt16_8 then
            utprResidual * utprWeight5050 j.fullTimeEquivalentEmployees totalEmp
              j.netTangibleAssets totalAssets
          else 0))

/-- G8 (`Legea 431/2023 Arts. 17(2),(4)-(5), 18(5)`): Explicit Romanian QDMTT pool presence.
    Distinguishes confirmed absence of Romanian constituent entities/liability (`.noDomesticEntities`)
    from missing domestic pool data (`.unknown`, which blocks honestly rather than returning `0`!). -/
inductive DomesticPoolPresence where
  | noDomesticEntities
  | present (pool : JurisdictionPool)
  | unknown
deriving DecidableEq, Repr

/-- Full end-to-end Pillar 2 jurisdictional assessment input (zero struct defaults!).
    Wires ALL statutory safe harbours & charge-scoped exclusions directly into settlement:
    - `deMinimisVerdict` (`Art. 34`)
    - `cbcrSafeHarbourVerdict` (`Art. 36(1)-(13),(20)` — G7)
    - `permanentSimplifiedSafeHarbourVerdict` (`Art. 36(1),(9)(c),(14)-(18^1)` — G9)
    - `domesticInitialExclusionVerdict` (`Arts. 8(2), 10(2), 53(1)(a)-(b),(3^1),(4)` — G3: applies ONLY
      when `domesticQdmttPool = .present _`, NEVER to foreign subsidiary IIR under `Art. 8(1)`!)
    - `utprInitialExclusionVerdict` (`Arts. 16(2), 53(2),(3),(4)` — G3: applies ONLY to `utprPool`,
      NEVER clearing `iir`!)
    - `utprSafeHarbourVerdict` (`Art. 36(24)` UPE jurisdiction UTPR safe harbour — G6)
    - `domesticQdmttPool : DomesticPoolPresence` (`Arts. 17(2),(4)-(5), 18(5)` — G8). -/
structure Pillar2FullAssessmentFacts where
  fiscalYearStart : Core.Date
  scopeVerdict : Verdict Bool
  deMinimisVerdict : Verdict Bool
  cbcrSafeHarbourVerdict : Verdict Bool
  permanentSimplifiedSafeHarbourVerdict : Verdict Bool
  domesticInitialExclusionVerdict : Verdict Bool
  utprInitialExclusionVerdict : Verdict Bool
  utprSafeHarbourVerdict : Verdict Bool
  ordinaryPool : JurisdictionPool
  domesticQdmttPool : DomesticPoolPresence
  isArt18TransparentOrInvestment : Bool
  qdmttSafeHarbour : Bool
  uncollectedAdditionalArt33 : Rat
  netIirRatio : Rat
  allUpeInterestUnderQualifiedIir : Bool
  utprAppliesToGroup : Bool
deriving DecidableEq, Repr

/-- End-to-end Pillar 2 jurisdictional settlement (`Arts. 2, 8–18, 30–36, 53, 57`):
    - Short-circuits to zero when any full-jurisdiction safe harbour (`Art. 34` de minimis, `Art. 36`
      transitional CbCR safe harbour, or `Art. 36(14)-(18^1)` permanent simplified safe harbour) holds.
    - Applies `domesticInitialExclusionVerdict` (`Art. 53(1)`) STRICTLY when `domesticQdmttPool = .present _`
      (domestic Romanian top-up / QDMTT under `Art. 8(2)` / `Art. 10(2)`), NEVER clearing foreign
      subsidiary IIR under `Art. 8(1)` / `Art. 10(1)` (G3)!
    - Applies `utprSafeHarbourVerdict` (`Art. 36(24)`) and `utprInitialExclusionVerdict` (`Art. 53(2)`)
      STRICTLY to `utprPool` when UTPR applies, leaving `iir` completely intact (G3, G6). -/
def evalPillar2FullAssessment (f : Pillar2FullAssessmentFacts) : Verdict ChargeWaterfall :=
  if !validCivilDate f.fiscalYearStart || f.fiscalYearStart.serial < pillar2IirQdmttStartDay then
    .blocked (.outOfScope 5701)
  else
    Core.Verdict.bind f.scopeVerdict fun inScope =>
      if !inScope then .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 }
      else if f.deMinimisVerdict == .value true ||
              f.cbcrSafeHarbourVerdict == .value true ||
              f.permanentSimplifiedSafeHarbourVerdict == .value true then
        .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 }
      else
        Core.Verdict.bind f.deMinimisVerdict fun dmExempt =>
          if dmExempt then .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 }
          else Core.Verdict.bind f.cbcrSafeHarbourVerdict fun cbcrExempt =>
            if cbcrExempt then .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 }
            else Core.Verdict.bind f.permanentSimplifiedSafeHarbourVerdict fun permExempt =>
              if permExempt then .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 }
              else
                let settleWithQdmtt (qdmttAmt : Rat) : Verdict ChargeWaterfall :=
                  let utprWouldApply : Bool :=
                    f.utprAppliesToGroup && !f.allUpeInterestUnderQualifiedIir &&
                    decide (f.fiscalYearStart.serial ≥ pillar2UtprStartDay)
                  if !utprWouldApply then
                    evalPillar2ChargeOrder f.fiscalYearStart f.ordinaryPool qdmttAmt
                      f.qdmttSafeHarbour f.uncollectedAdditionalArt33 f.netIirRatio
                      f.allUpeInterestUnderQualifiedIir f.utprAppliesToGroup
                  else
                    let utprZeroV : Verdict Bool :=
                      if f.utprSafeHarbourVerdict == .value true ||
                          f.utprInitialExclusionVerdict == .value true then
                        .value true
                      else
                        Core.Verdict.bind f.utprSafeHarbourVerdict fun utprSh =>
                          if utprSh then .value true
                          else f.utprInitialExclusionVerdict
                    Core.Verdict.bind utprZeroV fun utprZero =>
                      Core.Verdict.bind
                        (evalPillar2ChargeOrder f.fiscalYearStart f.ordinaryPool qdmttAmt
                          f.qdmttSafeHarbour f.uncollectedAdditionalArt33 f.netIirRatio
                          f.allUpeInterestUnderQualifiedIir f.utprAppliesToGroup)
                        fun w =>
                          if utprZero then
                            -- G3 (`Art. 53(2)`) & G6 (`Art. 36(24)`): zeroes UTPR pool only, preserving `w.iir`!
                            .value { w with utprPool := 0 }
                          else
                            .value w
                match f.domesticQdmttPool with
                | .unknown => .blocked (.missing [.inputFact "f_domestic_qdmtt_pool" []])
                | .noDomesticEntities =>
                    -- Foreign jurisdiction assessment: `Art. 53(1)` domestic exclusion NEVER clears foreign IIR (`Art. 8(1)`)!
                    settleWithQdmtt 0
                | .present dPool =>
                    Core.Verdict.bind f.domesticInitialExclusionVerdict fun domInitExempt =>
                      if domInitExempt then
                        .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 }
                      else
                        Core.Verdict.bind (evalRomanianQdmtt f.isArt18TransparentOrInvestment dPool)
                          settleWithQdmtt

/-- Pillar 2 return & notification filing tracks (`Arts. 48(7)-(10) & 55`). -/
inductive Pillar2FilingKind where
  | globeInfoReturnAndIirUtpr       -- Art. 48(7)-(8) & Art. 55: 15m (18m in Art. 51 transition year)
  | qdmttReturnAndArt49Notif        -- Art. 48(9): 15m (18m in first year of application)
  | singleDomesticFilerNotification -- Art. 48(10): 6m (12m in first year of application)
deriving DecidableEq, Repr

/-- Compute nominal Pillar 2 filing & payment deadline from the last day of the reporting FY (`Arts. 48 & 55`). -/
def evalPillar2FilingDeadline (fiscalYearEndInclusive : Core.Date) (kind : Pillar2FilingKind)
    (isArt51TransitionYear isFirstApplicationYear : Bool) : Verdict Core.Date :=
  if !validCivilDate fiscalYearEndInclusive then .blocked (.conflict 48 55)
  else
    let addMonths : Nat := match kind with
      | .globeInfoReturnAndIirUtpr => if isArt51TransitionYear then 18 else 15
      | .qdmttReturnAndArt49Notif => if isFirstApplicationYear then 18 else 15
      | .singleDomesticFilerNotification => if isFirstApplicationYear then 12 else 6
    .value (monthsLater fiscalYearEndInclusive addMonths)

/-- Compute `Art. 53(5)` initial-phase international activity notification deadline:
    `10 months` from the **start** of the reporting fiscal year! -/
def evalInitialPhaseNotificationDeadline (fiscalYearStart : Core.Date) : Verdict Core.Date :=
  if !validCivilDate fiscalYearStart then .blocked (.conflict 53 5)
  else .value (monthsLater fiscalYearStart 10)

/-!
## 7. Universal Conservation, Monotonicity & Safety Theorems (Standard Axioms Only)
-/

private theorem drawLossesFifo_bounds (cap : Rat) (hcap : 0 ≤ cap) :
    ∀ ls : List LossVintage, (∀ l ∈ ls, 0 ≤ l.amount) →
      0 ≤ (drawLossesFifo cap ls).used ∧ (drawLossesFifo cap ls).used ≤ cap
  | [], _ => ⟨by simp [drawLossesFifo], hcap⟩
  | l :: ls, hall => by
      have hl : 0 ≤ l.amount := hall l (by simp)
      have hls : ∀ x ∈ ls, 0 ≤ x.amount := fun x hx => hall x (by simp [hx])
      have htake0 : 0 ≤ min cap l.amount := by grind
      have htakeCap : min cap l.amount ≤ cap := by grind
      have hremCap : 0 ≤ cap - min cap l.amount := by grind
      have ih := drawLossesFifo_bounds (cap - min cap l.amount) hremCap ls hls
      unfold drawLossesFifo
      dsimp only
      constructor <;> grind

private theorem insertVintageAsc_nonneg (v : LossVintage) (hv : 0 ≤ v.amount) :
    ∀ xs : List LossVintage, (∀ x ∈ xs, 0 ≤ x.amount) →
      ∀ y ∈ insertVintageAsc v xs, 0 ≤ y.amount
  | [], _, y, hy => by
      simp [insertVintageAsc] at hy
      subst hy; exact hv
  | x :: xs, hxs, y, hy => by
      unfold insertVintageAsc at hy
      split at hy
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hmem
        · exact hv
        · exact hxs y (by simp)
        · exact hxs y (by simp [hmem])
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · exact hxs y (by simp)
        · exact insertVintageAsc_nonneg v hv xs (fun z hz => hxs z (by simp [hz])) y hmem

private theorem foldr_insertVintageAsc_nonneg :
    ∀ xs : List LossVintage, (∀ x ∈ xs, 0 ≤ x.amount) →
      ∀ y ∈ xs.foldr insertVintageAsc [], 0 ≤ y.amount
  | [], _, y, hy => by simp at hy
  | x :: xs, hxs, y, hy => by
      simp only [List.foldr_cons] at hy
      exact insertVintageAsc_nonneg x (hxs x (by simp)) (xs.foldr insertVintageAsc [])
        (foldr_insertVintageAsc_nonneg xs (fun z hz => hxs z (by simp [hz]))) y hy

/-- Universal `Art. 31` 70% cap & non-negativity theorem: any accepted `recoverLosses` output
    satisfies `0 ≤ recov.used ≤ RatUtil.clampNonneg profit * 7 / 10`. -/
theorem recoverLosses_cap70_and_nonneg (year : Nat) (profit : Rat) (opening : List LossVintage)
    (recov : LossRecovery) (h : recoverLosses year profit opening = .value recov) :
    0 ≤ recov.used ∧ recov.used ≤ RatUtil.clampNonneg profit * 7 / 10 := by
  unfold recoverLosses at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hnotYear hnotBad
      injection h with heq
      rw [← heq]
      have hcap : 0 ≤ RatUtil.clampNonneg profit * 7 / 10 := by
        unfold RatUtil.clampNonneg; grind
      have hallOpen : ∀ l ∈ opening, 0 ≤ l.amount := by
        intro l hl
        by_cases hlt : l.amount < 0
        · exfalso
          have hany : opening.any (fun l => l.amount < 0 || l.originYear ≥ year) = true := by
            rw [List.any_eq_true]
            exact ⟨l, hl, by simp [hlt]⟩
          exact hnotBad hany
        · grind
      have hallLive : ∀ l ∈ opening.filter (fun l => year ≤ l.originYear + art31LossWindowYears l.originYear),
          0 ≤ l.amount := by
        intro l hl
        exact hallOpen l (List.mem_filter.mp hl).1
      exact drawLossesFifo_bounds (RatUtil.clampNonneg profit * 7 / 10) hcap _
        (foldr_insertVintageAsc_nonneg _ hallLive)

/-- Universal conservation of signed corrective differences (`Art. 42^8`): `diff + original = recomputed`. -/
theorem correctiveDifference_reconciles (recomputed original : Rat) :
    correctiveDifference recomputed original + original = recomputed :=
  Rat.sub_add_cancel

private theorem list_sum_map_scale (c : Rat) :
    ∀ xs : List Rat, (xs.map (fun x => c * x)).sum = c * xs.sum
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_scale c xs]
      grind

private theorem list_sum_map_div (d : Rat) :
    ∀ xs : List Rat, (xs.map (fun x => x / d)).sum = xs.sum / d
  | [] => by simp [Rat.div_def]
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_div d xs]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem map_zero_sum {α : Type} : ∀ xs : List α, (xs.map (fun _ => (0 : Rat))).sum = 0
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, map_zero_sum xs, Rat.zero_add]

/-- Universal conservation of `Art. 42^5(4^2)(b)` group `Art. 22` relief pro-rata allocation:
    allocated member shares sum EXACTLY to `groupDeducted`! -/
theorem allocateGroupArt22Relief_conserves_sum (claims : List Rat) (deducted : Rat) (shares : List Rat)
    (h : evalAllocateGroupArt22Relief claims deducted = .value shares) :
    shares.sum = deducted := by
  unfold evalAllocateGroupArt22Relief at h
  split at h
  · contradiction
  · split at h
    · rename_i hnotBad hsum0
      injection h with heq
      rw [← heq]
      have h0 : claims.sum = 0 := beq_iff_eq.mp hsum0
      have hdedNonneg : 0 ≤ deducted := by
        by_cases hlt : deducted < 0
        · exfalso; exact hnotBad (by simp [hlt])
        · grind
      have hdedLe : deducted ≤ claims.sum := by
        by_cases hlt : claims.sum < deducted
        · exfalso; exact hnotBad (by simp [hlt])
        · grind
      have hded0 : deducted = 0 := by grind
      rw [map_zero_sum, hded0]
    · rename_i _ hsumNe0
      injection h with heq
      rw [← heq]
      have hne : claims.sum ≠ 0 := by
        intro heq0
        exact hsumNe0 (beq_iff_eq.mpr heq0)
      have hmap : (claims.map (fun x => deducted * x / claims.sum)).sum =
          (deducted * claims.sum) / claims.sum := by
        have h1 : (claims.map (fun x => deducted * x / claims.sum)) =
            (claims.map (fun x => deducted * x)).map (fun y => y / claims.sum) := by
          simp [List.map_map]
        rw [h1, list_sum_map_div, list_sum_map_scale]
      rw [hmap, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel claims.sum hne, Rat.mul_one]

/-- Universal ordinary FTC ceiling bounds (`Art. 39(6)`): `0 ≤ credit ≤ pos(paid)` and `credit ≤ 16% * pos(base)`. -/
theorem ordinaryCreditCap_bounds (base paid : Rat) :
    0 ≤ evalOrdinaryCreditCap base paid ∧
    evalOrdinaryCreditCap base paid ≤ RatUtil.clampNonneg paid ∧
    evalOrdinaryCreditCap base paid ≤ cit16 base := by
  unfold evalOrdinaryCreditCap cit16 citRate16Rat RatUtil.clampNonneg
  grind

private theorem foreignTaxBuckets_partition_sum :
    ∀ bs : List ForeignTaxBucket,
      ((bs.filter ForeignTaxBucket.qualifiesForCredit).map (·.foreignTaxPaid)).sum +
      ((bs.filter (fun b => b.route != .exemptTreatyPermanentEstablishment && !b.qualifiesForCredit)).map (·.foreignTaxPaid)).sum +
      ((bs.filter (fun b => b.route == .exemptTreatyPermanentEstablishment)).map (·.foreignTaxPaid)).sum =
      (bs.map (·.foreignTaxPaid)).sum
  | [] => by simp [Rat.zero_add]
  | b :: bs => by
      have ih := foreignTaxBuckets_partition_sum bs
      cases hroute : b.route with
      | exemptTreatyPermanentEstablishment =>
          have hq : b.qualifiesForCredit = false := by
            simp [ForeignTaxBucket.qualifiesForCredit, ForeignReliefRoute.isCreditEligible, hroute]
          have hEx : (b.route == .exemptTreatyPermanentEstablishment) = true := by simp [hroute]
          have hneEx : (b.route != .exemptTreatyPermanentEstablishment) = false := by simp [hroute]
          simp only [List.filter_cons, hq, hEx, hneEx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                     List.map_cons, List.sum_cons]
          grind
      | treatyCredit | noApplicableTreaty | romanianPEofEEA _ _ _ =>
          have hnotEx : (b.route == .exemptTreatyPermanentEstablishment) = false := by simp [hroute]
          have hneEx : (b.route != .exemptTreatyPermanentEstablishment) = true := by simp [hroute]
          cases hq : b.qualifiesForCredit with
          | true =>
              simp only [List.filter_cons, hq, hnotEx, hneEx, Bool.not_true, Bool.and_false,
                         Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              grind
          | false =>
              simp only [List.filter_cons, hq, hnotEx, hneEx, Bool.not_false, Bool.and_true,
                         Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              grind

private theorem ftcGrossCreditFold_bounds :
    ∀ (bs : List ForeignTaxBucket) (gross : Rat),
      (∀ b ∈ bs, 0 ≤ b.foreignTaxPaid) →
      ftcGrossCreditFold bs = .value gross →
      0 ≤ gross ∧ gross ≤ ((bs.filter ForeignTaxBucket.qualifiesForCredit).map (·.foreignTaxPaid)).sum
  | [], gross, _, h => by
      simp only [ftcGrossCreditFold, List.foldr_nil] at h
      injection h with heq
      rw [← heq]
      simp
  | b :: bs, gross, hall, h => by
      have hb : 0 ≤ b.foreignTaxPaid := hall b (by simp)
      have hbs : ∀ x ∈ bs, 0 ≤ x.foreignTaxPaid := fun x hx => hall x (by simp [hx])
      have hfilter_le :
          ((bs.filter ForeignTaxBucket.qualifiesForCredit).map (·.foreignTaxPaid)).sum ≤
          (((b :: bs).filter ForeignTaxBucket.qualifiesForCredit).map (·.foreignTaxPaid)).sum := by
        cases hq : b.qualifiesForCredit <;> simp [hq]
        grind
      unfold ftcGrossCreditFold at h
      simp only [List.foldr_cons] at h
      change (if !b.route.isCreditEligible || b.foreignTaxPaid == 0 then ftcGrossCreditFold bs
              else
                Core.Verdict.bind (requireInputFact "payment_document" [] b.paymentDocument) fun hasDoc =>
                  if !hasDoc then ftcGrossCreditFold bs
                  else Core.Verdict.bind (ftcGrossCreditFold bs) fun prior =>
                    .value (prior + evalOrdinaryCreditCap b.domesticTaxableBase b.foreignTaxPaid)) = .value gross at h
      split at h
      · have ⟨h0, hle⟩ := ftcGrossCreditFold_bounds bs gross hbs h
        exact ⟨h0, Rat.le_trans hle hfilter_le⟩
      · rename_i hnotSkip
        have helig : b.route.isCreditEligible = true := by
          cases hce : b.route.isCreditEligible
          · exfalso; exact hnotSkip (by simp [hce])
          · rfl
        cases hdoc : b.paymentDocument with
        | none =>
            simp [hdoc, requireInputFact, Core.Verdict.bind] at h
        | some hasDoc =>
            cases hasDoc with
            | false =>
                simp only [hdoc, requireInputFact, Core.Verdict.bind, Bool.not_false, ↓reduceIte] at h
                have ⟨h0, hle⟩ := ftcGrossCreditFold_bounds bs gross hbs h
                exact ⟨h0, Rat.le_trans hle hfilter_le⟩
            | true =>
                simp only [hdoc, requireInputFact, Core.Verdict.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                generalize htail : ftcGrossCreditFold bs = v at h
                cases v with
                | blocked _ => simp [Core.Verdict.bind] at h
                | ask _ _ _ => simp [Core.Verdict.bind] at h
                | value prior =>
                    simp only [Core.Verdict.bind] at h
                    injection h with heq
                    rw [← heq]
                    have ⟨h0, hle⟩ := ftcGrossCreditFold_bounds bs prior hbs htail
                    have ⟨hcap0, hcapPaid, _⟩ := ordinaryCreditCap_bounds b.domesticTaxableBase b.foreignTaxPaid
                    have hpos : RatUtil.clampNonneg b.foreignTaxPaid = b.foreignTaxPaid := by
                      unfold RatUtil.clampNonneg; grind
                    have hq : b.qualifiesForCredit = true := by
                      unfold ForeignTaxBucket.qualifiesForCredit
                      simp [helig, hdoc]
                    simp only [List.filter_cons, hq, ↓reduceIte, List.map_cons, List.sum_cons]
                    grind

/-- Universal `Art. 39` foreign tax credit conservation:
    - `allowedCredit + creditEligibleForeignTaxUnused` equals total **credit-eligible** foreign tax paid
      (excluding `.noApplicableTreaty`, ineligible EEA PEs, unproven payments, and `.exemptTreatyPermanentEstablishment`);
    - `creditEligibleForeignTaxUnused ≥ 0`;
    - `allowedCredit + creditEligibleForeignTaxUnused + nonCreditableForeignTaxPaid + exemptPermanentEstablishmentForeignTax`
      equals total foreign tax paid across all buckets;
    - `excessCarryforward = 0` and `excessRefund = 0`. -/
theorem evalForeignTaxCredits_conservation (yr : Nat) (domCit : Rat) (bs : List ForeignTaxBucket)
    (sep : Bool) (out : ForeignCreditResult)
    (h : evalForeignTaxCredits yr domCit bs sep = .value out) :
    out.allowedCredit + out.creditEligibleForeignTaxUnused =
      ((bs.filter ForeignTaxBucket.qualifiesForCredit).map (·.foreignTaxPaid)).sum ∧
    0 ≤ out.creditEligibleForeignTaxUnused ∧
    out.allowedCredit + out.creditEligibleForeignTaxUnused +
      out.nonCreditableForeignTaxPaid + out.exemptPermanentEstablishmentForeignTax =
      (bs.map (·.foreignTaxPaid)).sum ∧
    out.excessCarryforward = 0 ∧
    out.excessRefund = 0 := by
  unfold evalForeignTaxCredits at h
  dsimp only at h
  by_cases hbad :
      (!(bs.map (fun b => (b.countryId, if sep then b.sourceId else 0))).Nodup ||
       domCit < 0 ||
       bs.any (fun b => b.foreignTaxPaid < 0 || b.paidFiscalYear != yr)) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    have hallNonneg : ∀ b ∈ bs, 0 ≤ b.foreignTaxPaid := by
      intro b hb
      by_cases hlt : b.foreignTaxPaid < 0
      · exfalso
        have hany : bs.any (fun b => b.foreignTaxPaid < 0 || b.paidFiscalYear != yr) = true := by
          rw [List.any_eq_true]
          exact ⟨b, hb, by simp [hlt]⟩
        exact hbad (by simp [hany])
      · grind
    generalize hfold : ftcGrossCreditFold bs = v at h
    cases v with
    | blocked _ => simp [Core.Verdict.bind] at h
    | ask _ _ _ => simp [Core.Verdict.bind] at h
    | value gross =>
        simp only [Core.Verdict.bind] at h
        injection h with heq
        rw [← heq]
        have ⟨_, hgrossLe⟩ := ftcGrossCreditFold_bounds bs gross hallNonneg hfold
        have hpart := foreignTaxBuckets_partition_sum bs
        refine ⟨by grind, by grind, by grind, rfl, rfl⟩

/-- Universal `Art. 22` reinvested profit CIT conservation: `exemptCit + remainingCitDue = availableCit`
    and `0 ≤ exemptCit ≤ availableCit`. -/
theorem evalArt22ReinvestedProfit_conservation (i : ReinvestedProfitFacts) (out : ReinvestedProfitResult)
    (h : evalArt22ReinvestedProfit i = .value out) :
    out.exemptCit + out.remainingCitDue = RatUtil.clampNonneg (i.ytdCitBeforeExemption - i.priorExemptionUsed) ∧
    0 ≤ out.exemptCit ∧
    out.exemptCit ≤ RatUtil.clampNonneg (i.ytdCitBeforeExemption - i.priorExemptionUsed) := by
  unfold evalArt22ReinvestedProfit at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · injection h with heq
      rw [← heq]
      unfold RatUtil.clampNonneg
      refine ⟨by grind, by simp, by grind⟩
    · split at h
      · contradiction
      · injection h with heq
        rw [← heq]
        unfold cit16 citRate16Rat RatUtil.clampNonneg
        refine ⟨by grind, by grind, by grind⟩

/-- Universal `Art. 22(8)` statutory disposal exceptions theorem: all 6 non-ordinary statutory exception
    constructors (`lit. a)-d)`) yield zero recapture regardless of holding period. -/
theorem evalArt22RetentionRecapture_zero_on_exceptions (life held tax : Rat)
    (hlife : 0 < life) (hheld : 0 ≤ held) (htax : 0 ≤ tax)
    (c : Art22DisposalCause) (hc : c ≠ .ordinaryDisposal) :
    ∃ req, evalArt22RetentionRecapture life held tax c =
      .value { requiredRetentionMonths := req, triggersRecapture := false,
               recapturedCit := 0, requiresCpfAccessories := false,
               requiresRectifyingReturn := false } := by
  have h1 : ¬ (life ≤ 0) := Rat.not_le.mpr hlife
  have h2 : ¬ (held < 0) := Rat.not_lt.mpr hheld
  have h3 : ¬ (tax < 0) := Rat.not_lt.mpr htax
  refine ⟨min (life / 2) 60, ?_⟩
  cases c with
  | ordinaryDisposal => exact absurd rfl hc
  | lawfulReorganization | liquidationOrBankruptcy | documentedDestructionOrLoss
  | theftWithJudicialEvidence | defectiveReplacedWithEvidence | statutoryObligationRemoval =>
      simp [evalArt22RetentionRecapture, h1, h2, h3]

/-- Universal `Art. 11(4)` transfer pricing corresponding adjustment conservation:
    when domestic/DTT corresponding adjustment applies, `primary + counterparty = 0` and
    `economicDoubleTaxationRisk = false`. -/
theorem evalTransferPricing_corresponding_zero_sum (inp : TpFacts) (out : TpResult)
    (hcorr : inp.domesticOrTreatyCorrespondingApplies = true)
    (h : evalTransferPricing inp = .value out) :
    out.counterpartyCorrespondingDelta = some (-out.primaryTaxBaseDelta) ∧
    out.economicDoubleTaxationRisk = false := by
  unfold evalTransferPricing at h
  generalize haff : evalAffiliatedArt7Pct26 inp.affiliation = vaff at h
  cases vaff with
  | blocked _ => simp [Core.Verdict.bind] at h
  | ask _ _ _ => simp [Core.Verdict.bind] at h
  | value linked =>
      simp only [Core.Verdict.bind] at h
      split at h
      · injection h with heq
        rw [← heq]
        simp
      · cases hb : inp.benchmark with
        | none => simp [hb] at h
        | some b =>
            simp only [hb] at h
            split at h
            · contradiction
            · injection h with heq
              rw [← heq]
              exact ⟨rfl, rfl⟩

/-- Universal Pillar 2 SBIE schedule floor & ordering (`Art. 52` & `Art. 32(4)-(5)`):
    for ALL years `y : Nat` with rates, both rates are `≥ 500` bps (`5.0%`) and `tangibleBps ≤ payrollBps`. -/
theorem pillar2_sbie_ge_500bps_and_ordered (y : Nat) (bps : Nat × Nat)
    (h : sbieTransitionalRatesBps y = .value bps) :
    500 ≤ bps.1 ∧ 500 ≤ bps.2 ∧ bps.2 ≤ bps.1 := by
  have hrows : sbieRates.steps.all (fun step =>
      decide (500 ≤ rateBps step.value.1 ∧ 500 ≤ rateBps step.value.2 ∧ rateBps step.value.2 ≤ rateBps step.value.1)) =
      true := by
    decide +kernel
  have hstep := List.all_eq_true.mp hrows _ (Schedule.stepOn_mem sbieRates (ymd y 12 31))
  have hopen : sbieRates.publishedBefore = none := by decide +kernel
  unfold sbieTransitionalRatesBps Schedule.eval Schedule.on at h
  by_cases hbefore : ymd y 12 31 < sbieRates.earliest.first
  · simp [hbefore, Core.Verdict.map] at h
  · simp only [hbefore, hopen, Option.any_none, ↓reduceIte, Bool.false_eq_true, Core.Verdict.map] at h
    injection h with h
    subst h
    simpa using hstep

/-- A fiscal year that begins before 31 December 2023 has no SBIE row and no CbCR hurdle: both answer before
    coverage instead of reading the first row. The first rows are those of 2023. -/
theorem pillar2_tables_answer_before_coverage :
    sbieTransitionalRatesBps 2022 = .blocked (.beforeCoverage (ymd 2023 12 31)) ∧
    cbcrSimplifiedEtrHurdle 2022 = .blocked (.beforeCoverage (ymd 2023 12 31)) ∧
    sbieTransitionalRatesBps 2023 = .value (1000, 800) ∧
    cbcrSimplifiedEtrHurdle 2023 = .value (15 / 100) := by
  decide +kernel

/-- Universal Pillar 2 monotonicity: higher SBIE never increases excess profit (`Art. 31(4)`). -/
theorem pillar2_more_sbie_less_excess (net sbie1 sbie2 : Rat) (h : sbie1 ≤ sbie2) :
    excessProfit net sbie2 ≤ excessProfit net sbie1 := by
  unfold excessProfit RatUtil.clampNonneg
  grind

/-- Universal Pillar 2 monotonicity: higher ETR never increases top-up tax percentage (`Art. 31(2)`). -/
theorem pillar2_higher_etr_lower_topup_pct (etr1 etr2 : Rat) (h : etr1 ≤ etr2) :
    topUpTaxPct etr2 ≤ topUpTaxPct etr1 := by
  unfold topUpTaxPct RatUtil.clampNonneg
  grind

/-- Universal Pillar 2 charging-order conservation (`Arts. 12–16`): `iir + utprPool + unallocated = residual`. -/
theorem pillar2_settleChargeWaterfall_conservation (qdmtt residual ratio : Rat) (applyUtpr : Bool) :
    let w := settleChargeWaterfall qdmtt residual ratio applyUtpr
    w.iir + w.utprPool + w.unallocated = residual := by
  dsimp only [settleChargeWaterfall]
  grind

private theorem list_sum_map_utpr_active (res totalEmp totalAssets : Rat)
    (hemp : totalEmp ≠ 0) (hassets : totalAssets ≠ 0) (allSusp : Bool) :
    ∀ js : List UtprJurisdictionFacts,
      ((js.map fun j =>
          if allSusp || !j.suspendedUnderArt16_8 then
            res * utprWeight5050 j.fullTimeEquivalentEmployees totalEmp j.netTangibleAssets totalAssets
          else 0)).sum =
      res * ((((js.filter fun j => allSusp || !j.suspendedUnderArt16_8).map (·.fullTimeEquivalentEmployees)).sum / totalEmp +
              ((js.filter fun j => allSusp || !j.suspendedUnderArt16_8).map (·.netTangibleAssets)).sum / totalAssets) / 2)
  | [] => by
      simp only [List.map_nil, List.filter_nil, List.sum_nil, Rat.div_def]
      grind
  | j :: js => by
      have ih := list_sum_map_utpr_active res totalEmp totalAssets hemp hassets allSusp js
      by_cases hact : (allSusp || !j.suspendedUnderArt16_8) = true
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, hact, ↓reduceIte]
        rw [ih]
        unfold utprWeight5050
        simp only [Rat.div_def]
        grind
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, hact, Bool.false_eq_true, ↓reduceIte,
                   Rat.zero_add, ih]

private theorem map_snd_zero_sum :
    ∀ js : List UtprJurisdictionFacts,
      ((js.map (fun j => (j.jurisdictionId, (0 : Rat)))).map (·.2)).sum = 0
  | [] => rfl
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, map_snd_zero_sum rest, Rat.zero_add]

/-- Universal UTPR allocation conservation (`Art. 16(5)-(9)`): whenever `evalAllocateUtpr` succeeds,
    the jurisdictional UTPR shares sum EXACTLY to `utprResidual`! -/
theorem evalAllocateUtpr_conserves_residual (utprResidual : Rat)
    (js : List UtprJurisdictionFacts) (alloc : List (Nat × Rat))
    (h : evalAllocateUtpr utprResidual js = .value alloc) :
    (alloc.map (·.2)).sum = utprResidual := by
  unfold evalAllocateUtpr at h
  split at h
  · contradiction
  · split at h
    · rename_i _ hres0
      injection h with heq
      rw [← heq]
      have hz : utprResidual = 0 := beq_iff_eq.mp hres0
      rw [map_snd_zero_sum, hz]
    · dsimp only at h
      split at h
      · contradiction
      · rename_i _ _ hdenOk
        injection h with heq
        rw [← heq]
        have hempNe : ((js.filter fun j => js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8).map
            (·.fullTimeEquivalentEmployees)).sum ≠ 0 := by
          intro h0
          exact hdenOk (by simp [h0])
        have hassNe : ((js.filter fun j => js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8).map
            (·.netTangibleAssets)).sum ≠ 0 := by
          intro h0
          exact hdenOk (by simp [h0])
        have hproj : ((js.map fun j => (j.jurisdictionId,
            if js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8 then
              utprResidual * utprWeight5050 j.fullTimeEquivalentEmployees
                ((js.filter fun j => js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8).map (·.fullTimeEquivalentEmployees)).sum
                j.netTangibleAssets
                ((js.filter fun j => js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8).map (·.netTangibleAssets)).sum
            else 0)).map (·.2)) =
            (js.map fun j =>
              if js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8 then
                utprResidual * utprWeight5050 j.fullTimeEquivalentEmployees
                  ((js.filter fun j => js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8).map (·.fullTimeEquivalentEmployees)).sum
                  j.netTangibleAssets
                  ((js.filter fun j => js.all (·.suspendedUnderArt16_8) || !j.suspendedUnderArt16_8).map (·.netTangibleAssets)).sum
              else 0) := by
          simp [List.map_map]
        rw [hproj, list_sum_map_utpr_active utprResidual _ _ hempNe hassNe (js.all (·.suspendedUnderArt16_8)) js]
        have h1 : ∀ x : Rat, x ≠ 0 → x / x = 1 := fun x hx => by
          rw [Rat.div_def, Rat.mul_inv_cancel x hx]
        rw [h1 _ hempNe, h1 _ hassNe]
        have hhalf : ((1 : Rat) + 1) / 2 = 1 := by decide +kernel
        rw [hhalf, Rat.mul_one]

/-- Universal Pillar 2 full-jurisdiction safe-harbour short-circuit theorem (G9): a confirmed
    `Art. 34` de minimis, `Art. 36` CbCR safe harbour, OR `Art. 36(14)-(18^1)` permanent simplified
    safe harbour zeroes the entire `ChargeWaterfall` even if the other verdicts are blocked! -/
theorem evalPillar2FullAssessment_safeharbour_shortcircuits (f : Pillar2FullAssessmentFacts)
    (hvalid : validCivilDate f.fiscalYearStart = true) (hstart : pillar2IirQdmttStartDay ≤ f.fiscalYearStart.serial)
    (hscope : f.scopeVerdict = .value true)
    (hexempt : f.deMinimisVerdict = .value true ∨
               f.cbcrSafeHarbourVerdict = .value true ∨
               f.permanentSimplifiedSafeHarbourVerdict = .value true) :
    evalPillar2FullAssessment f = .value { qdmtt := 0, iir := 0, utprPool := 0, unallocated := 0 } := by
  have hnotLt : ¬ (f.fiscalYearStart.serial < pillar2IirQdmttStartDay) := Int.not_lt.mpr hstart
  unfold evalPillar2FullAssessment
  simp only [hvalid, Bool.not_true, hnotLt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             hscope, Core.Verdict.bind]
  rcases hexempt with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · simp [h3]

/-- Universal G3 (`Legea 431/2023 Arts. 8(1), 53(1)-(2)`) foreign IIR protection theorem:
    `evalInitialPhaseExclusion` NEVER grants initial-phase exclusion for `.foreignIirArt8_1Or10_1`,
    and `evalPillar2FullAssessment` on a foreign jurisdiction (`domesticQdmttPool = .noDomesticEntities`)
    with `utprAppliesToGroup = false` is completely invariant to `domesticInitialExclusionVerdict` and
    `utprInitialExclusionVerdict`. -/
theorem evalPillar2FullAssessment_foreignIir_invariant_to_initialPhase
    (f : Pillar2FullAssessmentFacts) (d1 d2 u1 u2 : Verdict Bool)
    (hdom : f.domesticQdmttPool = .noDomesticEntities)
    (hnoUtpr : f.utprAppliesToGroup = false) :
    evalPillar2FullAssessment { f with domesticInitialExclusionVerdict := d1, utprInitialExclusionVerdict := u1 } =
    evalPillar2FullAssessment { f with domesticInitialExclusionVerdict := d2, utprInitialExclusionVerdict := u2 } := by
  unfold evalPillar2FullAssessment
  simp only [hdom, hnoUtpr, Bool.false_and, Bool.not_false, ↓reduceIte]

/-!
## 8. Kernel-Verified Divergence-Resolution Regressions (`Div 1..17`, `decide +kernel`)
-/

/-- Regression `Div 1–4` (CIT Fiscal Group): PE barred as responsible person, leap-year 1-year continuity,
    missing holding blocking, multi-vintage FIFO 70% recovery, `≥ 75%` no-exit vs `< 25%` safe harbour +
    `Art. 42^8(4)` tax inspection, `Art. 42^4(3)` mid-year reorg, and signed corrective difference. -/
theorem div01_to_div04_fiscal_group :
    let fy24 := mkCalendarFiscalYear 2024
    let fy25 := mkCalendarFiscalYear 2025
    let parentM : FiscalGroupMember :=
      ⟨1, .parent, true, none, true, .quarterly, fy24, false, false, false, false⟩
    let subLeapFail : FiscalGroupMember :=
      ⟨2, .subsidiary, true, some ⟨1, 80, 80, ⟨2024, 1, 2⟩⟩, true, .quarterly, fy24, false, false, false, false⟩
    let subLeapPass : FiscalGroupMember :=
      ⟨2, .subsidiary, true, some ⟨1, 20, 75, ⟨2024, 1, 1⟩⟩, true, .quarterly, fy24, false, false, false, false⟩
    let subMissing : FiscalGroupMember :=
      { subLeapPass with holding := none }
    let subPeRoute : FiscalGroupMember :=
      ⟨1, .subsidiary, true, some ⟨99, 100, 100, ⟨2025, 1, 1⟩⟩, true, .quarterly, fy25, false, false, false, false⟩
    let peMember : FiscalGroupMember :=
      ⟨2, .designatedPermanentEstablishment, true, none, true, .quarterly, fy25, false, false, false, false⟩
    -- Div 1: PE cannot be responsible legal person; RO sub can; 20% cap / 75% votes qualifies!
    evalFiscalGroupEligibility ⟨.foreignCompanyWithPermanentEstablishment, 99, true, 2, true, false, ⟨2025, 10, 28⟩, fy25, ⟨2026, 1, 1⟩, [subPeRoute, peMember]⟩ = .value false ∧
    evalFiscalGroupEligibility ⟨.foreignCompanyWithPermanentEstablishment, 99, true, 1, true, false, ⟨2025, 10, 28⟩, fy25, ⟨2026, 1, 1⟩, [subPeRoute, peMember]⟩ = .value true ∧
    -- Div 2: Leap-year 2024-01-02..2025-01-01 fails 12-month test; 2024-01-01 passes; missing holding blocks!
    evalFiscalGroupEligibility ⟨.domesticParent, 1, true, 1, true, false, ⟨2024, 10, 28⟩, fy24, ⟨2025, 1, 1⟩, [parentM, subLeapFail]⟩ = .value false ∧
    evalFiscalGroupEligibility ⟨.domesticParent, 1, true, 1, true, false, ⟨2024, 10, 28⟩, fy24, ⟨2025, 1, 1⟩, [parentM, subLeapPass]⟩ = .value true ∧
    evalFiscalGroupEligibility ⟨.domesticParent, 1, true, 1, true, false, ⟨2024, 10, 28⟩, fy24, ⟨2025, 1, 1⟩, [parentM, subMissing]⟩ =
      .blocked (.missing [
        .inputFact "e_members_holding_owner_id" [1],
        .inputFact "e_members_holding_participation_pct" [1],
        .inputFact "e_members_holding_votes_pct" [1],
        .inputFact "e_members_holding_continuous_from_date" [1]
      ]) ∧
    -- Div 3: Exact Rat FIFO recovery across pre-2024 (7yr) & 2024+ (5yr) vintages:
    recoverLosses 2026 105 [⟨2024, 50⟩, ⟨2021, 40⟩] = .value ⟨(147 : Rat) / 2, [⟨2024, (33 : Rat) / 2⟩]⟩ ∧
    -- Div 4: >= 75% no exit, < 25% safe harbour + inspection, reorg mid-year + inspection, < 2 remaining -> allMembersAndResponsible, signed diff!
    evalFiscalGroupExit 3 2 (.shareSale 80) = .value ⟨.none, .noExit, false, false, false⟩ ∧
    evalFiscalGroupExit 3 2 (.shareSale 20) = .value ⟨.none, .nextQuarter, false, false, true⟩ ∧
    evalFiscalGroupExit 3 1 (.shareSale 50) = .value ⟨.allMembersAndResponsible, .nextQuarter, true, true, false⟩ ∧
    evalFiscalGroupExit 3 2 .reorganizationArt32Or33 = .value ⟨.none, .inCourseOfFiscalYear, false, false, true⟩ ∧
    correctiveDifference 300 500 = -200 := by
  decide +kernel

/-- Regression `Div 5–7` (Foreign PE & FTC): `Art. 38(1)(b)` missing treaty taxing right blocks,
    `Art. 39` missing payment proof blocks, exempt PE loss floored at `0` & separate tax accounting,
    `Art. 37` cross-owner PE blocked, and `Art. 36(4)` 3-way deferral. -/
theorem div05_to_div07_permanent_establishment_and_ftc :
    let pe1 : PermanentEstablishmentSiteFacts := ⟨10, 1, 1000, 200, 0⟩
    let peWrongOwner : PermanentEstablishmentSiteFacts := ⟨20, 2, 1000, 200, 0⟩
    let bMissing : ForeignTaxBucket := ⟨1, 1, .treatyCredit, 1000, 100, 2026, none⟩
    let bExemptLoss : ForeignTaxBucket := ⟨2, 1, .exemptTreatyPermanentEstablishment, -500, 100, 2026, some true⟩
    let bDE : ForeignTaxBucket := ⟨3, 1, .treatyCredit, 1000, 250, 2026, some true⟩
    let bBG : ForeignTaxBucket := ⟨4, 1, .treatyCredit, 1000, 100, 2026, some true⟩
    -- Div 5:
    evalArt38TaxableInRomania (.roShareSale false true true none) = .blocked (.missing [.inputFact "a_ro_share_sale_romania_may_tax_under_treaty" []]) ∧
    evalArt38TaxableInRomania (.roShareSale true false false none) = .value false ∧
    -- Div 6:
    evalForeignTaxCredits 2026 500 [bMissing] false = .blocked (.missing [.inputFact "payment_document" []]) ∧
    evalForeignTaxCredits 2026 500 [bExemptLoss] false = .value ⟨0, 0, 0, 100, 0, 0, 0⟩ ∧
    evalForeignTaxCredits 2026 500 [bDE, bBG] false = .value ⟨260, 90, 0, 0, 0, 0, 0⟩ ∧
    -- Div 7:
    evalDesignatedRomanianPermanentEstablishment 10 1 [pe1, peWrongOwner] 0 = .blocked (.conflict 3602 3701) ∧
    evalDelayedRomanianPermanentEstablishment .pendingAtYearEnd 10 1 [pe1] 0 = .value .awaitNextYear ∧
    evalDelayedRomanianPermanentEstablishment .exceeded 10 1 [pe1] 28 = .value (.assessFromStart 100) := by
  decide +kernel

/-- Regression `Div 8–10` (Reinvested Profit & Transfer Pricing): `Art. 22(9)` conflict + `lit. a)-b)`
    2026 modified-FY transition, `Art. 22(1^1)` dual education, exact `Rat` base & `15/2 = 7.5` retention,
    `Art. 7 pct. 26` separate votes `≥ 25%`, missing TP benchmark blocking, buyer-side adjustment,
    and `Art. 11(1)-(3)` `Verdict.ask`. -/
theorem div08_to_div10_art22_and_tp :
    let invBase : ReinvestedProfitFacts :=
      ⟨.techEquipmentSubgroup21, true, true, true, 10000, 20000, 0, 1200, 200, .acceleratedArt28_5b, .calendarFiscalYear2026⟩
    let invStubA : ReinvestedProfitFacts := { invBase with fiscalYear2026Window := .litA_preModifiedCalendarStub2026 }
    let invSuper : ReinvestedProfitFacts := { invBase with depreciation := .superAcceleratedArt28_8_1 }
    let affVotes : AffiliationFacts := ⟨false, ⟨10, 30, false⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩
    let tpMissing : TpFacts := ⟨affVotes, .cup, .buyerExpense, 160, .adjustOutsideIqr, none, false⟩
    let tpBuyer : TpFacts := ⟨affVotes, .cup, .buyerExpense, 160, .adjustOutsideIqr, some ⟨100, 120, 140⟩, false⟩
    let tpBuyerCorr : TpFacts := { tpBuyer with domesticOrTreatyCorrespondingApplies := true }
    -- Div 8:
    evalArt22ReinvestedProfit invBase = .value ⟨6250, 1000, 0⟩ ∧
    evalArt22ReinvestedProfit invStubA = .blocked (.conflict 22 9) ∧
    evalArt22ReinvestedProfit invSuper = .blocked (.conflict 22 9) ∧
    evalArt22DualEducation ⟨5000, 10000, 0, 2000, 0⟩ = .value ⟨5000, 800, 1200⟩ ∧
    -- Div 9:
    evalArt22RetentionRecapture 15 7 100 .ordinaryDisposal = .value ⟨(15 : Rat) / 2, true, 100, true, true⟩ ∧
    evalLegalReserveCeiling 100 100 19 = 1 ∧
    evalArt22YearEndReserve ((125 : Rat) / 2) 1 (-10) = .value 0 ∧
    -- Div 10:
    evalAffiliatedArt7Pct26 affVotes = .value true ∧
    evalTransferPricing tpMissing =
      .blocked (.missing [
        .inputFact "inp_benchmark_lower_quartile_lei" [],
        .inputFact "inp_benchmark_median_lei" [],
        .inputFact "inp_benchmark_upper_quartile_lei" []
      ]) ∧
    evalTransferPricing tpBuyer = .value ⟨40, none, true⟩ ∧
    evalTransferPricing tpBuyerCorr = .value ⟨40, some (-40), false⟩ ∧
    evalCrossBorderTreatyArtificiality 42 true true = .ask (.artificialTransaction 42) (.value false) (.value true) := by
  decide +kernel

/-- Regression `Div 11–17` (Pillar 2 `Legea 431/2023` incl. `OG 21/2025`): leap-year 750M & 4-decimal
    pro-rata rounding, `Art. 52` Dec-31 ambiguity blocking, `Option Rat` ETR on loss, `Art. 17(5)` QDMTT
    safe harbour preserving `Art. 33` residual, `Art. 16(3)` UPE-IIR zeroing UTPR & `Art. 57(2)` start gate,
    `Art. 16(9)` all-suspended restoration, `Art. 36(24)` UTPR safe harbour & `Art. 53` initial phase,
    `Art. 34(2)` unknown prior year blocking, `Art. 36(10)-(11)` CbCR lower bound & SBIE disclosure, and
    `Arts. 48(7)-(10), 53(5), 55` filing deadlines! -/
theorem div11_to_div17_pillar2 :
    let leapFY : PriorFiscalYearScopeRecord := ⟨true, 366, 750000000⟩
    let shortFY : PriorFiscalYearScopeRecord := ⟨false, 182, 373950000⟩
    let smallFY : PriorFiscalYearScopeRecord := ⟨true, 365, 0⟩
    let poolArt33 : JurisdictionPool := ⟨100, 1000, 0, 250⟩
    -- Div 11:
    pillar2ScopeThresholdEur leapFY = 750000000 ∧
    pillar2ScopeThresholdEur shortFY = 373950000 ∧
    evalPillar2Scope true true .ordinary false [leapFY, smallFY, shortFY, smallFY] = .value true ∧
    evalPillar2ThresholdInRon 750000000 none = .blocked (.missing [.inputFact "prior_december_ecb_avg_fx" []]) ∧
    -- Div 12:
    evalSbieExclusion ⟨2026, 1, 1⟩ none false ⟨100, 50, 150⟩ = .blocked (.disputed 5201) ∧
    evalSbieExclusion ⟨2026, 1, 1⟩ (some .annualRowByStartYear) false ⟨100, 50, 150⟩ = .value ((168 : Rat) / 10) ∧
    evalSbieExclusion ⟨2026, 12, 31⟩ none false ⟨100, 50, 150⟩ = .value ((168 : Rat) / 10) ∧
    -- Div 13:
    effectiveTaxRate ⟨100, -500, 0, 0⟩ = none ∧
    -- Div 14:
    evalPillar2ChargeOrder ⟨2026, 1, 1⟩ poolArt33 50 true 250 1 false true = .value ⟨50, 250, 0, 0⟩ ∧
    evalUnpaidQdmttReversal 100 4 false = .value 100 ∧
    evalUnpaidQdmttReversal 100 4 true = .value 0 ∧
    -- Div 15:
    evalPillar2ChargeOrder ⟨2026, 1, 1⟩ ⟨100, 1000, 0, 0⟩ 0 false 0 ((3 : Rat) / 4) true true =
      .value ⟨0, (75 : Rat) / 2, 0, (25 : Rat) / 2⟩ ∧
    evalPillar2ChargeOrder ⟨2024, 1, 1⟩ ⟨100, 1000, 0, 0⟩ 0 false 0 ((3 : Rat) / 4) false true =
      .value ⟨0, (75 : Rat) / 2, 0, (25 : Rat) / 2⟩ ∧
    evalAllocateUtpr 40 [⟨1, 1, 3, true⟩, ⟨2, 3, 1, true⟩] = .value [(1, 20), (2, 20)] ∧
    evalTransitionalUtprSafeHarbour 20 ⟨2025, 1, 1⟩ ⟨2025, 12, 30⟩ = .value true ∧
    evalInitialPhaseExclusion .domesticArt8_2Or10_2OrQdmtt false 1 6 50000000 = .value true ∧
    evalInitialPhaseExclusion .foreignIirArt8_1Or10_1 false 1 2 0 = .value false ∧
    -- Div 16:
    evalPillar2DeMinimis true true ⟨5000000, 500000⟩ .unknown .absent = .blocked (.missing [.inputFact "prior1" []]) ∧
    evalTransitionalCbcrSafeHarbour ⟨⟨2023, 1, 1⟩, ⟨2023, 12, 31⟩, true, true, false, some false, false, 5000000, 500000, 100000, some 0⟩ = .value false ∧
    evalTransitionalCbcrSafeHarbour ⟨⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, true, true, false, some false, false, 20000000, 5000000, 500000, none⟩ = .blocked (.missing [.inputFact "f_sbie_with_disclosures_art36_10_eur" []]) ∧
    -- Div 17:
    evalPillar2FilingDeadline ⟨2025, 6, 15⟩ .globeInfoReturnAndIirUtpr false false = .value ⟨2026, 9, 15⟩ ∧
    evalPillar2FilingDeadline ⟨2025, 12, 31⟩ .qdmttReturnAndArt49Notif false true = .value ⟨2027, 6, 30⟩ ∧
    evalPillar2FilingDeadline ⟨2025, 12, 31⟩ .singleDomesticFilerNotification false true = .value ⟨2026, 12, 31⟩ ∧
    evalInitialPhaseNotificationDeadline ⟨2026, 1, 1⟩ = .value ⟨2026, 11, 1⟩ := by
  decide +kernel

/-- Regression closing all 3 Opus third-model audit findings (`audit_lane_g_opus.md`):
    - **Bug 1 (`Legea 431/2023 Art. 52`)**: adds `.anchoredDec31OnOrAfter` (Directive 2022/2523 Art. 48 &
      `Art. 57(1)` row `Y - 1` on non-Dec-31 starts in `2024..2033`), keeps `.annualRowByStartYear`
      (OECD Model Rules 9.2.1), blocks `.disputed 5201` on `2033-01-01..2033-12-30` when `reading = none`,
      and preserves unanimous agreement on Dec 31 starts (`2023..2033`) and `2034-01-01+`.
    - **Bug 2 (`Art. 39`)**: separates `nonCreditableForeignTaxPaid` (`.noApplicableTreaty`, failing
      `romanianPEofEEA`, unproven payments) from `creditEligibleForeignTaxUnused` and `exemptPermanentEstablishmentForeignTax`.
    - **Bug 3 (`Legea 431/2023 Art. 2(2)`)**: validates `isTwelveMonths` vs `days` consistency across all
      4 preceding FYs, blocking `.conflict 2 2` on contradictions (`⟨true, 200, _⟩`, `⟨false, 365, _⟩`,
      `⟨false, 366, _⟩`, `⟨false, 0, _⟩`). -/
theorem check_Bug1_Bug2_Bug3_closed :
    -- Bug 1 (Art. 52 SBIE reading menu & 2033 non-Dec-31 dispute block):
    evalSbieRates ⟨2024, 1, 1⟩ (some .anchoredDec31OnOrAfter) = .value (1000, 800) ∧
    evalSbieRates ⟨2024, 1, 1⟩ (some .annualRowByStartYear) = .value (980, 780) ∧
    evalSbieRates ⟨2024, 1, 1⟩ (some .literalDecember31) = .value (500, 500) ∧
    evalSbieRates ⟨2024, 1, 1⟩ none = .blocked (.disputed 5201) ∧
    evalSbieRates ⟨2025, 1, 1⟩ (some .anchoredDec31OnOrAfter) = .value (980, 780) ∧
    evalSbieRates ⟨2025, 1, 1⟩ (some .annualRowByStartYear) = .value (960, 760) ∧
    evalSbieRates ⟨2032, 6, 1⟩ none = .blocked (.disputed 5201) ∧
    evalSbieRates ⟨2033, 1, 1⟩ none = .blocked (.disputed 5201) ∧
    evalSbieRates ⟨2033, 1, 1⟩ (some .anchoredDec31OnOrAfter) = .value (580, 540) ∧
    evalSbieRates ⟨2033, 1, 1⟩ (some .annualRowByStartYear) = .value (500, 500) ∧
    evalSbieRates ⟨2033, 12, 30⟩ none = .blocked (.disputed 5201) ∧
    evalSbieRates ⟨2033, 12, 30⟩ (some .anchoredDec31OnOrAfter) = .value (580, 540) ∧
    evalSbieRates ⟨2033, 12, 31⟩ none = .value (500, 500) ∧
    evalSbieRates ⟨2034, 1, 1⟩ none = .value (500, 500) ∧
    evalSbieRates ⟨2023, 12, 31⟩ none = .value (1000, 800) ∧
    evalSbieRates ⟨2032, 12, 31⟩ none = .value (580, 540) ∧
    -- Bug 2 (Art. 39 Opus exact reproducer & ineligible/unproven/exempt controls):
    evalForeignTaxCredits 2026 1000
      [⟨1, 0, .treatyCredit, 1000, 250, 2026, some true⟩,
       ⟨2, 0, .treatyCredit, 1000, 50, 2026, some true⟩,
       ⟨3, 0, .noApplicableTreaty, 1000, 90, 2026, some true⟩] false =
      .value ⟨210, 90, 90, 0, 0, 0, 0⟩ ∧
    evalForeignTaxCredits 2026 1000
      [⟨1, 0, .treatyCredit, 1000, 70, 2026, some false⟩,
       ⟨2, 0, .romanianPEofEEA true false true, 1000, 60, 2026, some true⟩,
       ⟨3, 0, .romanianPEofEEA true true true, 1000, 200, 2026, some true⟩,
       ⟨4, 0, .exemptTreatyPermanentEstablishment, 500, 80, 2026, some true⟩] false =
      .value ⟨160, 40, 130, 80, 500, 0, 0⟩ ∧
    -- Bug 3 (Art. 2(2) isTwelveMonths vs days consistency reproducers & controls):
    evalPillar2Scope true true .ordinary false
      [⟨true, 200, 0⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 0⟩] =
      .blocked (.conflict 2 2) ∧
    evalPillar2Scope true true .ordinary false
      [⟨false, 365, 0⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 0⟩] =
      .blocked (.conflict 2 2) ∧
    evalPillar2Scope true true .ordinary false
      [⟨false, 366, 0⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 0⟩] =
      .blocked (.conflict 2 2) ∧
    evalPillar2Scope true true .ordinary false
      [⟨false, 0, 0⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 800000000⟩, ⟨true, 365, 0⟩] =
      .blocked (.conflict 2 2) ∧
    evalPillar2Scope true true .ordinary false
      [⟨true, 365, 750000000⟩, ⟨true, 366, 750000000⟩, ⟨false, 183, 376050000⟩, ⟨false, 400, 0⟩] =
      .value true := by
  decide +kernel

/-- Regression closing ALL Tier 2 Lane-G findings (`G2`–`G9`, including V2 recheck controls `G2` & `G3`)
    via `decide +kernel` (plus positive & negative controls). -/
theorem fgik_G2_to_G9_closed :
    -- G2 (`Arts. 18^1(5),(8)(d),(9)-(11^1), 42^5`): loss group, binding IMCA + sponsorship, & Art. 22 ordinary branch!
    let lossRows : List MemberPeriodFacts := [⟨1, -1000, [], 0⟩, ⟨2, -1000, [], 0⟩]
    let ordZero := evalFiscalGroupConsolidation 2026 2026 true lossRows []
    let sponsorRows : List MemberPeriodFacts := [⟨1, 2500000, [], 50000⟩, ⟨2, 2500000, [], 50000⟩]
    let sponsorOrd := evalFiscalGroupConsolidation 2026 2026 true sponsorRows []
    let art22Rows : List MemberPeriodFacts := [⟨1, 3500000, [], 200000⟩, ⟨2, 3500000, [], 0⟩]
    let art22Ord := evalFiscalGroupConsolidation 2026 2026 true art22Rows []
    let imcaNoCreds : GroupImcaSettlementFacts := ⟨1000000, 0, 0, 0⟩
    let imcaWithSponsor : GroupImcaSettlementFacts := ⟨1000000, 100000, 0, 0⟩
    -- G5 (`Arts. 16, 42^3(1),(2)(c)`): member FY must be well-formed at filing AND aligned with next FY start
    let elected (fy : FiscalYear) : FiscalGroupElection :=
      ⟨.domesticParent, 1, true, 1, true, false, ⟨2025, 10, 1⟩, mkCalendarFiscalYear 2025, ⟨2026, 1, 1⟩,
        [⟨1, .parent, true, none, true, .quarterly, fy, false, false, false, false⟩,
         ⟨2, .subsidiary, true, some ⟨1, 75, 0, ⟨2024, 1, 1⟩⟩, true, .quarterly, fy, false, false, false, false⟩]⟩
    let alignedModFy := mkModifiedFiscalYear 2025 7 1 2026 7 1
    let electedAlignedMod : FiscalGroupElection :=
      ⟨.domesticParent, 1, true, 1, true, false, ⟨2026, 4, 1⟩, alignedModFy, ⟨2026, 7, 1⟩,
        [⟨1, .parent, true, none, true, .quarterly, alignedModFy, false, false, false, false⟩,
         ⟨2, .subsidiary, true, some ⟨1, 75, 0, ⟨2025, 1, 1⟩⟩, true, .quarterly, alignedModFy, false, false, false, false⟩]⟩
    -- G3, G6, G7, G8, G9 Pillar 2 fixtures
    let pool1000 : JurisdictionPool := ⟨0, 1000, 0, 0⟩
    let fullBase (dom : DomesticPoolPresence) (qdmttSh : Bool) : Pillar2FullAssessmentFacts :=
      ⟨⟨2026, 1, 1⟩, .value true, .value false, .value false, .value false, .value false, .value false, .value false,
       pool1000, dom, false, qdmttSh, 0, 1, true, false⟩
    let cbcrBase (art36_20 : Option Bool) : CbcrSafeHarbourFacts :=
      ⟨⟨2026, 1, 1⟩, ⟨2026, 12, 31⟩, true, true, false, art36_20, false, 9000000, 500000, 0, none⟩
    let pool2m : JurisdictionPool := ⟨280000, 2000000, 0, 0⟩
    -- G2 assertions:
    -- Loss group over EUR 50m: binding 1,000,000 IMCA (0 sponsorship -> 1,000,000; 100,000 sponsorship -> 900,000)
    (Core.Verdict.bind (evalFiscalGroupWithImcaFloor ordZero (.applicable imcaNoCreds))
      (fun r => .value (r.imcaApplied, r.finalTaxDue))) = .value (true, 1000000) ∧
    (Core.Verdict.bind (evalFiscalGroupWithImcaFloor ordZero (.applicable imcaWithSponsor))
      (fun r => .value (r.imcaApplied, r.finalTaxDue))) = .value (true, 900000) ∧
    -- Two-member group (profit 5,000,000, 100,000 eligible sponsorship) with binding 1,000,000 IMCA -> 900,000!
    (Core.Verdict.bind (evalFiscalGroupWithImcaFloor sponsorOrd (.applicable imcaWithSponsor))
      (fun r => .value (r.comparisonCit, r.imcaApplied, r.finalTaxDue))) = .value (700000, true, 900000) ∧
    -- Art. 22 reinvested profit exemption: comparisonCit = 1,120,000 > 1,000,000 IMCA -> ordinary settles at 920,000!
    (Core.Verdict.bind (evalFiscalGroupWithImcaFloor art22Ord (.applicable imcaNoCreds))
      (fun r => .value (r.comparisonCit, r.imcaApplied, r.finalTaxDue))) = .value (1120000, false, 920000) ∧
    -- Unknown floor blocks, negative floor conflicts, notApplicable stays on ordinary branch:
    evalFiscalGroupWithImcaFloor ordZero .unknown = .blocked (.missing [.inputFact "imca" []]) ∧
    evalFiscalGroupWithImcaFloor ordZero (.applicable ⟨-1, 0, 0, 0⟩) = .blocked (.conflict 1801 4205) ∧
    (Core.Verdict.bind (evalFiscalGroupWithImcaFloor ordZero .notApplicable)
      (fun r => .value (r.imcaApplied, r.finalTaxDue))) = .value (false, 0) ∧
    -- G3 assertions (`Legea 431/2023 Arts. 8(1)-(2), 10(2), 16(2), 53(1)-(4)`):
    -- Domestic large group years 1 & 5 clear domestic top-up to 0; year 6 charges 150:
    evalPillar2FullAssessment { fullBase (.present pool1000) false with
      domesticInitialExclusionVerdict := evalInitialPhaseExclusion .domesticArt8_2Or10_2OrQdmtt true 1 1 0 } =
      .value ⟨0, 0, 0, 0⟩ ∧
    evalPillar2FullAssessment { fullBase (.present pool1000) false with
      domesticInitialExclusionVerdict := evalInitialPhaseExclusion .domesticArt8_2Or10_2OrQdmtt true 5 1 0 } =
      .value ⟨0, 0, 0, 0⟩ ∧
    evalPillar2FullAssessment { fullBase (.present pool1000) false with
      domesticInitialExclusionVerdict := evalInitialPhaseExclusion .domesticArt8_2Or10_2OrQdmtt true 6 1 0 } =
      .value ⟨150, 0, 0, 0⟩ ∧
    -- Foreign subsidiary IIR (`Art. 8(1)`): RO UPE + wholly owned foreign sub, yr 1, 2 jurisdictions, 0 assets -> 150 IIR charged!
    evalInitialPhaseExclusion .foreignIirArt8_1Or10_1 false 1 2 0 = .value false ∧
    evalPillar2FullAssessment { fullBase .noDomesticEntities false with
      domesticInitialExclusionVerdict := evalInitialPhaseExclusion .domesticArt8_2Or10_2OrQdmtt false 1 2 0,
      utprInitialExclusionVerdict := evalInitialPhaseExclusion .utprThirdCountryUpeArt16_2 false 1 2 0 } =
      .value ⟨0, 150, 0, 0⟩ ∧
    -- Third-country UPE UTPR (`Art. 53(2)`): yr 1 clears UTPR to 0, yr 6 charges 150 UTPR; never clears large domestic group!
    evalInitialPhaseExclusion .utprThirdCountryUpeArt16_2 true 1 1 0 = .value false ∧
    evalPillar2FullAssessment { fullBase .noDomesticEntities false with
      netIirRatio := 0, allUpeInterestUnderQualifiedIir := false, utprAppliesToGroup := true,
      utprInitialExclusionVerdict := evalInitialPhaseExclusion .utprThirdCountryUpeArt16_2 false 1 2 0 } =
      .value ⟨0, 0, 0, 0⟩ ∧
    evalPillar2FullAssessment { fullBase .noDomesticEntities false with
      netIirRatio := 0, allUpeInterestUnderQualifiedIir := false, utprAppliesToGroup := true,
      utprInitialExclusionVerdict := evalInitialPhaseExclusion .utprThirdCountryUpeArt16_2 false 6 2 0 } =
      .value ⟨0, 0, 150, 0⟩ ∧
    evalPillar2FullAssessment (fullBase (.present pool1000) false) =
      .value ⟨150, 0, 0, 0⟩ ∧
    -- G4 assertions (`Art. 36(24)`): 13-month FY rejected directly from dates; 12-month accepted!
    evalTransitionalUtprSafeHarbour 20 ⟨2025, 1, 1⟩ ⟨2026, 1, 31⟩ = .value false ∧
    evalTransitionalUtprSafeHarbour 20 ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ = .value true ∧
    -- G5 assertions (`Arts. 16, 42^3`): FY 2030 filed 2025-10-01 conflicts; July-June misaligned fails; aligned passes!
    evalFiscalGroupEligibility (elected (mkCalendarFiscalYear 2030)) = .blocked (.conflict 4202 4203) ∧
    evalFiscalGroupEligibility (elected (mkModifiedFiscalYear 2025 7 1 2026 7 1)) = .value false ∧
    evalFiscalGroupEligibility (elected (mkCalendarFiscalYear 2025)) = .value true ∧
    evalFiscalGroupEligibility electedAlignedMod = .value true ∧
    -- G6 assertions (`Art. 36(24)`): UTPR safe harbour zeroes UPE jurisdiction UTPR pool (0 vs 150)!
    evalPillar2FullAssessment { fullBase .noDomesticEntities false with
      fiscalYearStart := ⟨2025, 1, 1⟩, netIirRatio := 0,
      allUpeInterestUnderQualifiedIir := false, utprAppliesToGroup := true,
      utprSafeHarbourVerdict := evalTransitionalUtprSafeHarbour 20 ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ } =
      .value ⟨0, 0, 0, 0⟩ ∧
    evalPillar2FullAssessment { fullBase .noDomesticEntities false with
      fiscalYearStart := ⟨2025, 1, 1⟩, netIirRatio := 0,
      allUpeInterestUnderQualifiedIir := false, utprAppliesToGroup := true,
      utprSafeHarbourVerdict := .value false } =
      .value ⟨0, 0, 150, 0⟩ ∧
    -- G7 assertions (`Art. 36(20)`): transparent UPE w/ non-qualifying owner bars relief; none blocks; false permits!
    evalTransitionalCbcrSafeHarbour (cbcrBase (some true)) = .value false ∧
    evalTransitionalCbcrSafeHarbour (cbcrBase none) = .blocked (.missing [.inputFact "f_is_transparent_upe_with_non_qualifying_owner_art36_20" []]) ∧
    evalTransitionalCbcrSafeHarbour (cbcrBase (some false)) = .value true ∧
    -- G8 assertions (`Arts. 17(2),(4)-(5)`): `.unknown` domestic pool blocks; `.present` keeps QDMTT due; `.noDomesticEntities` = 0!
    evalPillar2FullAssessment (fullBase .unknown true) = .blocked (.missing [.inputFact "f_domestic_qdmtt_pool" []]) ∧
    evalPillar2FullAssessment (fullBase (.present pool1000) true) = .value ⟨150, 0, 0, 0⟩ ∧
    evalPillar2FullAssessment (fullBase .noDomesticEntities true) = .value ⟨0, 0, 0, 0⟩ ∧
    -- G9 assertions (`Art. 36(14)-(18^1)`): permanent simplified safe harbour zeroes top-up even when 2026 transitional 17% fails!
    evalPillar2FullAssessment { fullBase (.present pool2m) false with
      ordinaryPool := pool2m, cbcrSafeHarbourVerdict := .value false,
      permanentSimplifiedSafeHarbourVerdict := .value true } = .value ⟨0, 0, 0, 0⟩ ∧
    evalPillar2FullAssessment { fullBase (.present pool2m) false with
      ordinaryPool := pool2m, cbcrSafeHarbourVerdict := .value false,
      permanentSimplifiedSafeHarbourVerdict := .value false } = .value ⟨20000, 0, 0, 0⟩ := by
  dsimp only
  repeat' (first | (apply And.intro) | decide +kernel)

/-! ## 8. Single-Record Pillar 2 Charge-Order Wrapper (`Legea nr. 431/2023`) -/

/-- Input record for the narrow Pillar 2 QDMTT -> IIR -> UTPR charge-order calculation (`Arts. 12-18, 31, 33, 57(2)`). -/
structure Pillar2ChargeWaterfallFacts where
  fiscalYearStart : Core.Date
  ordinaryPool : JurisdictionPool
  qualifiedDomesticTopUp : Rat
  qdmttSafeHarbour : Bool
  uncollectedAdditionalArt33 : Option Rat
  netIirRatio : Rat
  allUpeInterestUnderQualifiedIir : Bool
  utprAppliesToGroup : Bool
deriving DecidableEq, Repr

/-- Single-record Pillar 2 charging-order calculation enforcing full-IIR-vs-zero-ratio consistency
    and mandatory `uncollectedAdditionalArt33` disclosure under the QDMTT safe harbour (`Art. 17(5)`). -/
def evalPillar2ChargeWaterfall (f : Pillar2ChargeWaterfallFacts) : Verdict ChargeWaterfall :=
  if !validCivilDate f.fiscalYearStart || f.fiscalYearStart.serial < pillar2IirQdmttStartDay then
    .blocked (.outOfScope 5701)
  else if f.allUpeInterestUnderQualifiedIir && f.netIirRatio == 0 then
    .blocked (.conflict 12 16)
  else if f.qdmttSafeHarbour && decide (0 < f.ordinaryPool.additionalCurrentTopUpArt33) &&
      f.uncollectedAdditionalArt33.isNone then
    .blocked (.missing [.inputFact "f_uncollected_additional_art33_lei" []])
  else
    evalPillar2ChargeOrder f.fiscalYearStart f.ordinaryPool f.qualifiedDomesticTopUp f.qdmttSafeHarbour
      (f.uncollectedAdditionalArt33.getD 0) f.netIirRatio f.allUpeInterestUnderQualifiedIir f.utprAppliesToGroup

theorem pillar2ChargeWaterfall_guards_sanity :
    let pool : JurisdictionPool := {
      adjustedCoveredTaxes := 100, netQualifiedIncome := 1000, sbieAmount := 0, additionalCurrentTopUpArt33 := 20 }
    evalPillar2ChargeWaterfall {
      fiscalYearStart := ⟨2025, 1, 1⟩, ordinaryPool := pool, qualifiedDomesticTopUp := 0,
      qdmttSafeHarbour := false, uncollectedAdditionalArt33 := none,
      netIirRatio := 0, allUpeInterestUnderQualifiedIir := true, utprAppliesToGroup := true
    } = .blocked (.conflict 12 16) ∧
    evalPillar2ChargeWaterfall {
      fiscalYearStart := ⟨2025, 1, 1⟩, ordinaryPool := pool, qualifiedDomesticTopUp := 50,
      qdmttSafeHarbour := true, uncollectedAdditionalArt33 := none,
      netIirRatio := 1, allUpeInterestUnderQualifiedIir := true, utprAppliesToGroup := true
    } = .blocked (.missing [.inputFact "f_uncollected_additional_art33_lei" []]) ∧
    evalPillar2ChargeWaterfall {
      fiscalYearStart := ⟨2025, 1, 1⟩, ordinaryPool := pool, qualifiedDomesticTopUp := 50,
      qdmttSafeHarbour := true, uncollectedAdditionalArt33 := some 10,
      netIirRatio := 1, allUpeInterestUnderQualifiedIir := true, utprAppliesToGroup := true
    } = .value { qdmtt := 50, iir := 10, utprPool := 0, unallocated := 0 } := by
  decide +kernel

theorem cit_intl_pillar2_missing_facts_examples :
    evalOutwardForeignPermanentEstablishmentTax 2026 1 none 1000 100 none =
      .blocked (.missing [.inputFact "treaty_method" []]) ∧
    evalOutwardForeignPermanentEstablishmentTax 2026 1 (some .treatyCredit) 1000 100 none =
      .blocked (.missing [.inputFact "payment_document" []]) ∧
    evalPillar2Scope true true .ordinary false [] =
      .blocked (.missing [.inputFact "preceding4_f_ys" []]) ∧
    evalPillar2DeMinimis true true ⟨5000000, 500000⟩ .unknown .unknown =
      .blocked (.missing [.inputFact "prior1" [], .inputFact "prior2" []]) := by
  decide +kernel

end RoFiscal.Articles.CitIntlPillar2
