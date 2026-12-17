-- ABOUTME: Blind SpecA formalization for Lane G: Title II CIT remaining (Fiscal Group Arts. 42^1-42^11, PE & Foreign Tax Credit Arts. 36-39, Reinvested Profit Art. 22, Transfer Pricing Art. 11(4)).
-- ABOUTME: Also formalizes consolidated Pillar 2 Global Minimum Tax (Legea nr. 431/2023 incl. OG nr. 21/2025) with pinned normalize_v1 Cite digests and kernel-verified invariants.

import RoFiscal.Core.Money
import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.BatchC.Provenance
import RoFiscal.Generated.CF.T01
import RoFiscal.Generated.CF.T02

namespace RoFiscal.L2.CitIntlPillar2_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

/-!
## 0. Statutory Constants & Cryptographic Provenance Pins (`T01`, `T02`, `BatchC.Provenance`)
-/

/-- Standard Romanian corporate income tax rate (`Art. 17` Legea 227/2015): `16%`. -/
def citRate16 : Rate :=
  { num := 16, den := 100, den_pos := by omega }

/-- Statutory legal reserve allocation rate (`Art. 26(1)(a)` Legea 227/2015): `5%`. -/
def legalReserveRate5 : Rate :=
  { num := 5, den := 100, den_pos := by omega }

/-- Statutory loss carryforward cap (`Art. 31(1)`, `Art. 31(7)`, `Art. 42^7(2^1)`): `70%`. -/
def lossCarryforwardCapPct : Nat := 70

/-- Verify a `Cite` against an `ATree` (`T01.tree` or `T02.tree`): article active, and either
    whole-article (`para = 0`) digest matches or paragraph active (`!repealed && !eliminated`)
    and paragraph digest matches. -/
def verifyCite (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Pairwise uniqueness checker for `(art, para)` citation keys. -/
def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- Pinned `normalize_v1` `Cite` digests in `Titlul I` (`RoFiscal.Generated.CF.T01`):
    `Art. 7` (pct. 26 affiliated persons) and `Art. 11(1)-(13)` (14 nodes). -/
def citesT01 : List Cite := [
  { art := 700, para := 0, textSha := 0x4c3296bf69028f4277f9e13da00dafd2a8732c0f2eb1dc568e1f049d8e34c5ad },
  { art := 1100, para := 100, textSha := 0xaa479bb6bb44401409f963294afce3264c49299eb314093cea35916603d884f5 },
  { art := 1100, para := 200, textSha := 0x392adac0d8d7d272df937615f773560589c43609f35faf5210d7fb78699d1869 },
  { art := 1100, para := 300, textSha := 0xd3c1a7a1aff119f74fb01d99074f3432500d44095b7dae54d96de830c89ca7d5 },
  { art := 1100, para := 400, textSha := 0x55edb4666e980632c5bb3dd9040d1f8dee1a383cadc262f3eda4938c0f2aa36c },
  { art := 1100, para := 500, textSha := 0x95c482ade175433ca601cc6739a09cebde22400a957ef857567146d8e7381a0d },
  { art := 1100, para := 600, textSha := 0xc7916f5c4fe507bcadea8f78c1e999e6dc159c783c3f3566bff40b695b930dcc },
  { art := 1100, para := 700, textSha := 0xad25f0fa3c980856a6498db3547d9aff695ce2f9e821ac1c200b6170c79f5f1c },
  { art := 1100, para := 800, textSha := 0x6de86c7419bf6820646ffb6ff01903af7381f8250abf3ba9f307aca5c63620d2 },
  { art := 1100, para := 900, textSha := 0xa45528b8f0eaa21d5ae390446711d3ff6e400d81af8bc5f37c4739ff4a277e43 },
  { art := 1100, para := 1000, textSha := 0x445911e3f2ddd9efdffd04a6bac66418479605563a7089c03be55c78dac2e0df },
  { art := 1100, para := 1100, textSha := 0x3c200047886dd2ede939b3c7cff8d58826eaac1e74e1c3f3115015bae4052606 },
  { art := 1100, para := 1200, textSha := 0x2d9d3c40befef53b596c7e64554d9679137ff536abb410d766ec8633859336a6 },
  { art := 1100, para := 1300, textSha := 0x7c74b02c588671b786e65d3c6a4e634e1cba7b777d2f08ef80b9d2c03c5bf047 }
]

/-- Pinned `normalize_v1` `Cite` digests in `Titlul II` (`RoFiscal.Generated.CF.T02`):
    `Art. 17`, `Art. 22(1)-(10)`, `Art. 26(1)`, `Art. 31(1),(7),(8)`, `Arts. 36-39`,
    and `Arts. 42^1-42^11` (70 nodes). -/
def citesT02 : List Cite := [
  { art := 1700, para := 0, textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b },
  { art := 2200, para := 100, textSha := 0xf16cf565818e42c3dd5a9b2a6b1f2ff0d240864e590e6df1d6b45043a256fcbf },
  { art := 2200, para := 101, textSha := 0x66b1e56956785b30aa47fcd356c5bd6888cf0d8afcadb18afbfecff6fa11fc88 },
  { art := 2200, para := 200, textSha := 0xe5e959481c2374a23a026fbb707dfb5228cdad71a938e4f8167bb4c18fe0d380 },
  { art := 2200, para := 300, textSha := 0x8927d4cb4f0794cbb65f1cf0f470991c7e8816e3b1317ac6ec15358028ca133e },
  { art := 2200, para := 400, textSha := 0xde50678b42efb75a81bece288e00abf931e8f5c078d7114550671349307388b7 },
  { art := 2200, para := 500, textSha := 0x48c583d21bf204562e114df44942406a0da2d7df63967a030267e66f087bb335 },
  { art := 2200, para := 600, textSha := 0x6a3514814884ef277a3251d5aa0bc7d711513220157898e28cd8846f959219b4 },
  { art := 2200, para := 700, textSha := 0x51836972ac425bc337d2ee691150553480cfe38e9de851516fc8c966f41114b3 },
  { art := 2200, para := 800, textSha := 0xa59105c30877ce3e8459a6effbe79d4fbfad55bb8d58533cae54cf67e3c43d06 },
  { art := 2200, para := 900, textSha := 0x67a7bba81bc129f159b3266ee5a1dc30fc0892a4b8d56bbc3291050a03a7041e },
  { art := 2200, para := 1000, textSha := 0xc9672f25c0ee572f297f1e14616719c06492409bc589da94741521b466e7f524 },
  { art := 2600, para := 100, textSha := 0x9464e2597291482116029d1abb277cfc1e9e40ac4bf166c812be31dd94c94cab },
  { art := 3100, para := 100, textSha := 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902 },
  { art := 3100, para := 700, textSha := 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53 },
  { art := 3100, para := 800, textSha := 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89 },
  { art := 3600, para := 100, textSha := 0x901c456caaf78d5a2902dd32ca5db9af16b4c8e089008d858236908d55058370 },
  { art := 3600, para := 200, textSha := 0x6c04f03d736669c2d1fc8c06d54c37f0ad3889e84fd5faf7b6bc1f3179cd48ea },
  { art := 3600, para := 300, textSha := 0xd2aed0499fb7ff9c7d1bc77a6d69be2d43e4bb97f93cbc7ad368b4bc91a07cf8 },
  { art := 3600, para := 400, textSha := 0xac5c4a15aaceef98ad403b9f31724c8de6b4fc177dc1198ecd2f972152841fca },
  { art := 3600, para := 500, textSha := 0x8471116ad237f01c44229586caf39f75a9b2d0617c8881b990e4a186903fdf13 },
  { art := 3700, para := 100, textSha := 0x34b22cf24e9a0d14395a0e86b689f7c985333e0c359ec4dcbd431d0905c53110 },
  { art := 3700, para := 200, textSha := 0xb1c896fc59e8dafd65a58a87fa3274b28ce6953b73c700aade01c32d0c51f1f9 },
  { art := 3700, para := 300, textSha := 0xbf9f029eba79df145fecd41a5f350c32d049d6494924b92eb7a2bc9d18fb824d },
  { art := 3700, para := 400, textSha := 0xca1b0ecb3f5be635a72bb831ce1038211e4478466c9fbf2ee6d631121a799049 },
  { art := 3700, para := 500, textSha := 0xd816084cf21d5842701c5f5a6fc746ef33258280baece6de85f225b00db70c79 },
  { art := 3800, para := 100, textSha := 0x7f6eb79089533ede60bfeeee0393031cefd791b645faf2af503841dec02a10e0 },
  { art := 3800, para := 200, textSha := 0xb5e5f404d8ae81a4e9ace003ae5e2f6fb6cf37496e8e3470be7ff5cc7b601062 },
  { art := 3900, para := 100, textSha := 0xb5ed4c1b98d3516dcc4e14bb7f18508bd41c156c1af04c486fbf4fe679932d55 },
  { art := 3900, para := 200, textSha := 0xa268aaee9b23e29dbf75fe10a74af3017723e282acc554a5613a962904e0f6dd },
  { art := 3900, para := 300, textSha := 0x90ac3e7b74315861db38b0c14a5dc79902c3e3a5536054c31ad0241bb5fc6e55 },
  { art := 3900, para := 400, textSha := 0x6b17da3acfda044663d4ccef5070040d6afdec8efb0ab8167ed5877a992ba3bd },
  { art := 3900, para := 500, textSha := 0x7555420c63bea0ab95b1cb838d268b40b3ac6c1bfb5fd15736928014c3df9fd3 },
  { art := 3900, para := 600, textSha := 0x7c3f563c5714bc4be316fc9710d1602dfe75c16c5ef4d334e9edac8c2bdd0325 },
  { art := 3900, para := 700, textSha := 0xe3dc9590d0c64b4ea0902ba261953baa8a880becf55be39df464d68d086302e7 },
  { art := 4201, para := 0, textSha := 0x377317a4d385ee0b0e99d3b6621b011dfd06297d9f9f6648dde5be442d7c1833 },
  { art := 4202, para := 0, textSha := 0xbeb59d0cd9bb7ae04593202811da58091ee2bdc3d2e741e1380c6d2b7e5bf5a7 },
  { art := 4203, para := 100, textSha := 0x1be95559fe043c05d1333d371411bde8b3c09fda49335506abaf5184370dbd8f },
  { art := 4203, para := 200, textSha := 0xe4df32fc9ef6f2778d85203bfd61e29e13aad990ab50d99752609be3e3c4ccd3 },
  { art := 4203, para := 300, textSha := 0xc853b25f90da075a5c9e62a4eb9bb8c1fd348f13d2d439c4b8eb0aec31319d38 },
  { art := 4203, para := 500, textSha := 0x49fa4cd26e3f02b14239e299137405074dea3defb33aefcf4f657bb21b688bd3 },
  { art := 4203, para := 600, textSha := 0x4aaae2ab5ab363faf062b72531dc18120a17c051b0d3d4104c4f43cd53819a71 },
  { art := 4204, para := 100, textSha := 0xff3cb1238c2d8545742a58ad51814a873abf84327f4dbee91391844389857e72 },
  { art := 4204, para := 200, textSha := 0xfd163db605513f40d7eda58a13b9c790c83986c73f44ad8dfb8712e4b9daddef },
  { art := 4204, para := 300, textSha := 0x4a0dd54776a250e33a80cf21ba179c0b78d0c96ccdb2f58c7be9682ed75c7439 },
  { art := 4204, para := 400, textSha := 0xf8dc320d5d4f78e8e84804c338b114e009e82c687941fb4ebfa1fe8df739e260 },
  { art := 4205, para := 100, textSha := 0xeffcbd171b4956fdfc7963965cea9c534c0695a52e449a8662d345970a27e321 },
  { art := 4205, para := 200, textSha := 0x654b6b4345b48f8e02008e050eaea66ad03f09ab50c1f991826672b6c496aa46 },
  { art := 4205, para := 300, textSha := 0x39dafcd0cef7dd92b47038e50ac73f910c2277555eeea7399da965ea1f533215 },
  { art := 4205, para := 400, textSha := 0xca56e4addf75f480fb9579e8e233a18f31b3b0bb5c434bda567430db9cdc1873 },
  { art := 4205, para := 401, textSha := 0xe38ffed09aaccfc7ed9fd14ad263dd890aedbf29ba0a75509b6b21b54c993ad7 },
  { art := 4205, para := 402, textSha := 0xe11ae2851cf89f6ba80d008667168308aa80377036ca6ffe3f03040e49fe9d69 },
  { art := 4205, para := 500, textSha := 0x24386f642f19953d41a8a0a4cf780badd1c59f8710c10ae41646981391d52b92 },
  { art := 4206, para := 0, textSha := 0xba9622684df493f337188e73940601e50a8d22e60c112c7be393951375bcbc2f },
  { art := 4207, para := 100, textSha := 0xd204f52e1bed1ab3729b6f836c95ae7c9dfe5567bfd5bc35696fd60d714fccbd },
  { art := 4207, para := 200, textSha := 0x307a50ccf4c458848184143d96b6cd577b8aefbafc28f24292f9301deea99849 },
  { art := 4207, para := 201, textSha := 0xad441afa3d01b3e78075a53022c06ad464ca05c2db5cf398d046109608c8a683 },
  { art := 4207, para := 300, textSha := 0x070e3687996f6765a92c04f6958724cf8fd77f0bc3a35e4a77c582b0f5812b7d },
  { art := 4208, para := 100, textSha := 0xa34bb1b7a1913367a0041b60d27abbb2f185e74e88bd3b1d6097e377068563c5 },
  { art := 4208, para := 200, textSha := 0x545888f6f98cd61d2381abeee2d6b2c448db317a846aaac590e3def2439b327f },
  { art := 4208, para := 300, textSha := 0xba80e4c8033082332bd8da4e4156215e045d6984aa64eb3fc204868009987573 },
  { art := 4208, para := 400, textSha := 0x4abc4066d8d10838db00fb88200c3e8770f55c573d5463a38a7ee79fa9f46abb },
  { art := 4208, para := 500, textSha := 0x1d85dccf92d31996ddbd9b51ee67952d9fc155fc4fdaeefee4a13e32d8ab8115 },
  { art := 4209, para := 100, textSha := 0x11a82142c2c1800df9e18ddde12c045eeba12cb2254068e6f5ad0684246bbdcd },
  { art := 4209, para := 200, textSha := 0x1c64dc2da0ffab370d30985df8fab8a95ea8e1d64c9cf08884580017e17882c0 },
  { art := 4209, para := 300, textSha := 0x99d9c29359544dd77a29b46f54351a94f191c97e131b0ad46e77560d42ed792b },
  { art := 4209, para := 400, textSha := 0xe308a9d169f988cc2c76c490c9718594e13d274c911cd5e8b11b78626955afc7 },
  { art := 4209, para := 500, textSha := 0xc35e981a8662d42fdc3d1f22be427d50c737d6fcee514622aa0e95ef8d391396 },
  { art := 4210, para := 0, textSha := 0x7b997d2d306a3475443fef94936a9878a9a996f7798c62d0863926218d5621cc },
  { art := 4211, para := 0, textSha := 0x07b84ae43b5444f458bf33a09ba5624a52d63fe49ccd6f0bff2902c730ce30bb }
]

/-- All 84 Fiscal Code `Cite` digests pinned by Lane G SpecA. -/
def allCites : List Cite := citesT01 ++ citesT02

/-- Pinned provenance anchor for consolidated `Legea nr. 431/2023` (doc `277951`, incl. `OG nr. 21/2025`). -/
def pillar2LawRawSha256 : Nat :=
  0x8785f7ed40a2fa3408febbcec7b5b865fe9551abf16711b257ea1a1ed061dac6

def pillar2LawKeyExtractSha256 : Nat :=
  0x6832f471649d420026331639eeac81682ec03458b08776a313bd12aae7512793

theorem citesT01_verified :
    citesT01.length = 14 ∧
    citesT01.all (verifyCite RoFiscal.Generated.CF.T01.tree) = true := by
  decide +kernel

theorem citesT02_verified :
    citesT02.length = 70 ∧
    citesT02.all (verifyCite RoFiscal.Generated.CF.T02.tree) = true := by
  decide +kernel

theorem allCites_count_and_unique :
    allCites.length = 84 ∧
    uniqueCiteKeys (allCites.map (fun c => (c.art, c.para))) = true ∧
    uniqueNats (allCites.map (·.textSha)) = true := by
  decide +kernel

theorem pillar2_provenance_verified :
    (findBatchCLawPin "legea_431_2023_pillar2").map (fun p => (p.docId, p.rawSha256, p.keyExtractSha256)) =
      some ("277951", pillar2LawRawSha256, pillar2LawKeyExtractSha256) ∧
    pillar2ThresholdEur = 750000000 ∧
    pillar2MinEtrPct = 15 ∧
    pillar2DeMinimisRevEur = 10000000 ∧
    pillar2DeMinimisProfitEur = 1000000 := by
  decide +kernel

/-!
## 1. CIT Fiscal Group Consolidation (`Arts. 42^1-42^11` + `Art. 31` + `Art. 17`)
-/

/-- The four statutory fiscal-group ownership constellations (`Art. 42^2 pct. 1 (i)-(iv)`). -/
inductive FiscalGroupFormationKind where
  | roParentAndSubs                -- (i) RO/EU-seated-in-RO parent + >= 75% RO subs
  | roIndividualCommonOwner        -- (ii) >= 2 RO entities held >= 75% by RO individual
  | treatyForeignCommonOwner       -- (iii) >= 2 RO entities held >= 75% by DTT/EoI foreign owner
  | foreignParentSubAndRoPE        -- (iv) >= 1 RO sub (>= 75%) + RO PE of DTT/EoI foreign parent
deriving DecidableEq, Repr

/-- CIT declaration & payment system (`Art. 41`, required identical per `Art. 42^3(2)(b)`). -/
inductive CitPaymentSystem where
  | quarterly
  | annualWithQuarterlyPrepayments
deriving DecidableEq, Repr

/-- Statutory thresholds for CIT Fiscal Group (`Arts. 42^2-42^4`). -/
def fiscalGroupMinMembers : Nat := 2
def fiscalGroupPeriodYears : Nat := 5
def fiscalGroupMinHoldingBps : Nat := 7500          -- 75.00%
def fiscalGroupMinPriorHoldingDays : Nat := 365     -- 1 continuous year prior (`Art. 42^3(2)(a)`)
def fiscalGroupApplicationNoticeDays : Nat := 60    -- >= 60 days prior (`Art. 42^3(1)`, `Art. 42^4(4)(a)`)
def fiscalGroupExitNoticeMaxDays : Nat := 15        -- <= 15 days from event (`Art. 42^4(4)(b)`)
def fiscalGroupSafeSaleBelowBps : Nat := 2500       -- < 25% post-sale (`Art. 42^8(3)(a)`)

/-- Per-member eligibility facts for CIT Fiscal Group formation/continuation (`Art. 42^2`, `Art. 42^3(2)`). -/
structure GroupMemberEligibility where
  memberId : Nat
  ownershipBps : Nat
  continuousHoldingDaysBeforeStart : Nat
  isCitPayerArt13 : Bool
  paymentSystem : CitPaymentSystem
  fiscalYear : FiscalYear
  inAnotherFiscalGroup : Bool
  isMicroenterprisePayer : Bool
  underArt18SpecialTax : Bool
  inDissolutionOrLiquidation : Bool
  isResponsibleLegalPerson : Bool
deriving DecidableEq, Repr

/-- Application facts for establishing a CIT Fiscal Group (`Art. 42^2`, `Art. 42^3`, `Art. 42^11`). -/
structure FiscalGroupApplication where
  formationKind : FiscalGroupFormationKind
  hasTreatyOrEoiIfForeignOwner : Bool
  daysBeforePeriodStart : Nat
  periodYears : Nat
  antiAbuseFraudOrEvasionPurpose : Bool
  members : List GroupMemberEligibility
deriving DecidableEq, Repr

/-- Formation-time member eligibility (`Art. 42^2 pct. 1`, `Art. 42^3(2)(a)-(g)`). -/
def memberEligibleForFormation (m : GroupMemberEligibility) : Bool :=
  decide (fiscalGroupMinHoldingBps ≤ m.ownershipBps) &&
  decide (fiscalGroupMinPriorHoldingDays ≤ m.continuousHoldingDaysBeforeStart) &&
  m.isCitPayerArt13 &&
  !m.inAnotherFiscalGroup &&
  !m.isMicroenterprisePayer &&
  !m.underArt18SpecialTax &&
  !m.inDissolutionOrLiquidation

/-- Ongoing member eligibility during consolidation (`Art. 42^3(3)`). -/
def memberEligibleOngoing (m : GroupMemberEligibility) : Bool :=
  decide (fiscalGroupMinHoldingBps ≤ m.ownershipBps) &&
  m.isCitPayerArt13 &&
  !m.inAnotherFiscalGroup &&
  !m.isMicroenterprisePayer &&
  !m.underArt18SpecialTax &&
  !m.inDissolutionOrLiquidation

/-- Foreign-owner treaty/EoI requirement for `Art. 42^2 pct. 1 (iii)-(iv)`. -/
def formationKindTreatyOk (kind : FiscalGroupFormationKind) (hasTreatyOrEoi : Bool) : Bool :=
  match kind with
  | .roParentAndSubs => true
  | .roIndividualCommonOwner => true
  | .treatyForeignCommonOwner => hasTreatyOrEoi
  | .foreignParentSubAndRoPE => hasTreatyOrEoi

/-- Full eligibility check for establishing a 5-year CIT Fiscal Group (`Arts. 42^2, 42^3, 42^11`). -/
def fiscalGroupEligible (app : FiscalGroupApplication) : Bool :=
  match app.members with
  | [] => false
  | m0 :: rest =>
      decide (fiscalGroupMinMembers ≤ app.members.length) &&
      decide (app.periodYears == fiscalGroupPeriodYears) &&
      decide (fiscalGroupApplicationNoticeDays ≤ app.daysBeforePeriodStart) &&
      !app.antiAbuseFraudOrEvasionPurpose &&
      formationKindTreatyOk app.formationKind app.hasTreatyOrEoiIfForeignOwner &&
      decide ((app.members.filter (·.isResponsibleLegalPerson)).length == 1) &&
      app.members.all memberEligibleForFormation &&
      rest.all (fun m => m.paymentSystem == m0.paymentSystem && m.fiscalYear == m0.fiscalYear)

/-- `Art. 31(1)` (2024+: 5 years) & `Art. 31(7)` (pre-2024: 7 years) statutory loss recovery horizon. -/
def art31LossWindowYears (originYear : Nat) : Nat :=
  if originYear < 2024 then 7 else 5

/-- Whether a tax loss recorded in `originYear` is still within its `Art. 31` carryforward window in `currentYear`. -/
def lossStillRecoverable (originYear currentYear : Nat) : Bool :=
  decide (originYear < currentYear ∧ currentYear - originYear ≤ art31LossWindowYears originYear)

/-- Apply `Art. 31(1)/(7)` 70% cap to recover prior losses against positive fiscal result (in `Bani`).
    Returns `(netResultAfterLossBani, lossUtilizedBani)`. -/
def applyArt31LossOffset (grossResultBani : Int) (eligiblePriorLossBani : Nat) : Int × Nat :=
  if grossResultBani ≤ 0 then
    (grossResultBani, 0)
  else
    let profitNat : Nat := grossResultBani.toNat
    let maxOffset : Nat := (profitNat * lossCarryforwardCapPct) / 100
    let used : Nat := Nat.min eligiblePriorLossBani maxOffset
    (grossResultBani - (used : Int), used)

/-- Individual fiscal result of a group member before consolidation (`Art. 42^5(1)`, `Art. 42^7(1)`). -/
structure GroupMemberResult where
  memberId : Nat
  preLossFiscalResultBani : Int
  preGroupEligibleLossBani : Nat
  creditAndExemptionsBani : Nat
  art22ExemptedCitBani : Nat
deriving DecidableEq, Repr

/-- Ring-fenced member fiscal result contributed to the group (`Art. 42^7(1)`):
    pre-group losses are recovered ONLY against the member's own positive fiscal result (up to 70%). -/
def memberPostRingFenceResult (m : GroupMemberResult) : Int :=
  (applyArt31LossOffset m.preLossFiscalResultBani m.preGroupEligibleLossBani).1

/-- Sum of `Int` list (core Lean structural recursion). -/
def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

/-- Sum of `Nat` list (core Lean structural recursion). -/
def sumNats : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNats xs

/-- Positive part of an `Int` as `Nat`. -/
def posPartNat (x : Int) : Nat :=
  if x ≤ 0 then 0 else x.toNat

/-- Sum of standalone positive taxable profits of members (no consolidation offset). -/
def standalonePositiveProfitSum (ms : List GroupMemberResult) : Nat :=
  sumNats (ms.map (fun m => posPartNat (memberPostRingFenceResult m)))

/-- Output of CIT Fiscal Group consolidation (`Arts. 42^5 & 42^7`). -/
structure ConsolidatedCitResult where
  algebraicResultBani : Int
  groupPriorLossUsedBani : Nat
  netConsolidatedTaxableProfitBani : Nat
  grossConsolidatedCitBani : Nat
  creditsAppliedBani : Nat
  netConsolidatedCitDueBani : Nat
deriving DecidableEq, Repr

/-- Compute consolidated fiscal result and CIT due for the fiscal group (`Art. 42^5(2),(4)`, `Art. 42^7(1),(2),(2^1)`). -/
def computeConsolidatedCit (ms : List GroupMemberResult) (priorGroupLossBani : Nat) : ConsolidatedCitResult :=
  let algebraic : Int := sumInts (ms.map memberPostRingFenceResult)
  let (afterGroupLoss, usedGroupLoss) := applyArt31LossOffset algebraic priorGroupLossBani
  let netProfit : Nat := posPartNat afterGroupLoss
  let grossCit : Nat := (netProfit * 16) / 100
  let totalCredits : Nat := sumNats (ms.map (·.creditAndExemptionsBani))
  let appliedCredits : Nat := Nat.min totalCredits grossCit
  { algebraicResultBani := algebraic
    groupPriorLossUsedBani := usedGroupLoss
    netConsolidatedTaxableProfitBani := netProfit
    grossConsolidatedCitBani := grossCit
    creditsAppliedBani := appliedCredits
    netConsolidatedCitDueBani := grossCit - appliedCredits }

/-- Exact `Rat` allocation of `Art. 22(5)` reserve amount to a group member (`Art. 42^5(4^2)(b)`):
    `groupDeductedArt22 * (memberArt22 / totalMembersArt22)`. -/
def allocateGroupArt22ShareRat (groupDeductedArt22Bani memberArt22Bani totalMembersArt22Bani : Nat) : Rat :=
  if totalMembersArt22Bani == 0 then 0
  else ((groupDeductedArt22Bani : Rat) * (memberArt22Bani : Rat)) / (totalMembersArt22Bani : Rat)

/-- Statutory exit or dissolution cause (`Art. 42^8`). -/
inductive GroupExitReason where
  | conditionBreachBefore5Years
  | voluntaryDissolutionBefore5Years
  | shareSaleBelow25Pct (remainingHoldingBps : Nat)
  | legalDissolutionOfMember
  | reorganizationArt32Or33
  | naturalExpiryAfter5Years
deriving DecidableEq, Repr

/-- Effective timing of group exit or dissolution (`Art. 42^4(2)-(3)`, `Art. 42^8(1),(5)`). -/
inductive GroupExitTiming where
  | nextQuarter
  | nextFiscalYear
  | inCourseOfFiscalYear
  | endOf5YearPeriod
deriving DecidableEq, Repr

/-- Evaluation result for member exit or group dissolution (`Art. 42^8`). -/
structure GroupExitVerdict where
  triggersClawback : Bool
  requiresCpfAccessories : Bool
  requiresRectifyingReturn : Bool
  requiresTaxInspection : Bool
  effectiveTiming : GroupExitTiming
  clawbackCitDiffBani : Nat
deriving DecidableEq, Repr

/-- Evaluate `Art. 42^8` exit/dissolution clawback and procedural consequences. -/
def evaluateFiscalGroupExit
    (completedFiscalYears : Nat)
    (reason : GroupExitReason)
    (recalculatedStandaloneCitBani : Nat)
    (groupCitPreviouslyPaidBani : Nat) : GroupExitVerdict :=
  let clawbackAmt : Nat := recalculatedStandaloneCitBani - groupCitPreviouslyPaidBani
  if fiscalGroupPeriodYears ≤ completedFiscalYears then
    { triggersClawback := false
      requiresCpfAccessories := false
      requiresRectifyingReturn := false
      requiresTaxInspection := false
      effectiveTiming := .endOf5YearPeriod
      clawbackCitDiffBani := 0 }
  else
    match reason with
    | .conditionBreachBefore5Years =>
        { triggersClawback := true
          requiresCpfAccessories := true
          requiresRectifyingReturn := true
          requiresTaxInspection := false
          effectiveTiming := .nextQuarter
          clawbackCitDiffBani := clawbackAmt }
    | .voluntaryDissolutionBefore5Years =>
        { triggersClawback := true
          requiresCpfAccessories := true
          requiresRectifyingReturn := true
          requiresTaxInspection := false
          effectiveTiming := .nextFiscalYear
          clawbackCitDiffBani := clawbackAmt }
    | .shareSaleBelow25Pct remBps =>
        if remBps < fiscalGroupSafeSaleBelowBps then
          { triggersClawback := false
            requiresCpfAccessories := false
            requiresRectifyingReturn := false
            requiresTaxInspection := true
            effectiveTiming := .nextQuarter
            clawbackCitDiffBani := 0 }
        else
          { triggersClawback := true
            requiresCpfAccessories := true
            requiresRectifyingReturn := true
            requiresTaxInspection := false
            effectiveTiming := .nextQuarter
            clawbackCitDiffBani := clawbackAmt }
    | .legalDissolutionOfMember =>
        { triggersClawback := false
          requiresCpfAccessories := false
          requiresRectifyingReturn := false
          requiresTaxInspection := true
          effectiveTiming := .nextQuarter
          clawbackCitDiffBani := 0 }
    | .reorganizationArt32Or33 =>
        { triggersClawback := false
          requiresCpfAccessories := false
          requiresRectifyingReturn := false
          requiresTaxInspection := true
          effectiveTiming := .inCourseOfFiscalYear
          clawbackCitDiffBani := 0 }
    | .naturalExpiryAfter5Years =>
        { triggersClawback := false
          requiresCpfAccessories := false
          requiresRectifyingReturn := false
          requiresTaxInspection := false
          effectiveTiming := .endOf5YearPeriod
          clawbackCitDiffBani := 0 }

-- Universal invariants for Section 1 (CIT Fiscal Group)

theorem applyArt31LossOffset_nonpos (g : Int) (l : Nat) (hg : g ≤ 0) :
    applyArt31LossOffset g l = (g, 0) := by
  simp [applyArt31LossOffset, hg]

theorem applyArt31LossOffset_cap70 (g : Int) (l : Nat) (hg : 0 < g) :
    let (_, used) := applyArt31LossOffset g l
    used ≤ l ∧ 100 * used ≤ 70 * g.toNat := by
  have hnot : ¬ (g ≤ 0) := by omega
  simp only [applyArt31LossOffset, hnot, ↓reduceIte, lossCarryforwardCapPct]
  constructor
  · exact Nat.min_le_left _ _
  · have h1 : Nat.min l (g.toNat * 70 / 100) ≤ g.toNat * 70 / 100 := Nat.min_le_right _ _
    omega

theorem preGroupLoss_ringFenced_noCrossOffset (m : GroupMemberResult) (hloss : m.preLossFiscalResultBani ≤ 0) :
    memberPostRingFenceResult m = m.preLossFiscalResultBani := by
  simp [memberPostRingFenceResult, applyArt31LossOffset, hloss]

theorem sumInts_le_sumPosParts (xs : List Int) :
    sumInts xs ≤ (sumNats (xs.map posPartNat) : Int) := by
  induction xs with
  | nil => simp [sumInts, sumNats]
  | cons x rest ih =>
      simp only [sumInts, List.map_cons, sumNats, posPartNat]
      split <;> omega

private theorem posPartNat_le_of_le (x : Int) (n : Nat) (h : x ≤ (n : Int)) :
    posPartNat x ≤ n := by
  unfold posPartNat
  split <;> omega

theorem consolidation_le_standalone_positive_sum (ms : List GroupMemberResult) (priorGroupLossBani : Nat) :
    (computeConsolidatedCit ms priorGroupLossBani).netConsolidatedTaxableProfitBani ≤
      standalonePositiveProfitSum ms := by
  dsimp only [computeConsolidatedCit, standalonePositiveProfitSum]
  have hsum : sumInts (ms.map memberPostRingFenceResult) ≤
      (sumNats ((ms.map memberPostRingFenceResult).map posPartNat) : Int) :=
    sumInts_le_sumPosParts (ms.map memberPostRingFenceResult)
  have hmap : (ms.map memberPostRingFenceResult).map posPartNat =
      ms.map (fun m => posPartNat (memberPostRingFenceResult m)) := by
    simp [List.map_map]
  rw [hmap] at hsum
  apply posPartNat_le_of_le
  dsimp only [applyArt31LossOffset]
  split <;> omega

theorem consolidatedCit_bounds (ms : List GroupMemberResult) (priorGroupLossBani : Nat) :
    let r := computeConsolidatedCit ms priorGroupLossBani
    r.creditsAppliedBani ≤ r.grossConsolidatedCitBani ∧
    r.netConsolidatedCitDueBani + r.creditsAppliedBani = r.grossConsolidatedCitBani := by
  simp only [computeConsolidatedCit]
  have hmin : Nat.min (sumNats (ms.map (·.creditAndExemptionsBani)))
      (posPartNat (applyArt31LossOffset (sumInts (ms.map memberPostRingFenceResult)) priorGroupLossBani).1 * 16 / 100) ≤
      posPartNat (applyArt31LossOffset (sumInts (ms.map memberPostRingFenceResult)) priorGroupLossBani).1 * 16 / 100 :=
    Nat.min_le_right _ _
  omega

theorem art42_8_3_safe_sale_no_clawback
    (yrs remBps sCit gCit : Nat) (hrem : remBps < fiscalGroupSafeSaleBelowBps) :
    (evaluateFiscalGroupExit yrs (.shareSaleBelow25Pct remBps) sCit gCit).triggersClawback = false ∧
    (evaluateFiscalGroupExit yrs (.shareSaleBelow25Pct remBps) sCit gCit).clawbackCitDiffBani = 0 := by
  unfold evaluateFiscalGroupExit
  split
  · simp
  · simp [hrem]

theorem art42_8_3_dissolution_reorg_no_clawback (yrs sCit gCit : Nat) :
    (evaluateFiscalGroupExit yrs .legalDissolutionOfMember sCit gCit).triggersClawback = false ∧
    (evaluateFiscalGroupExit yrs .reorganizationArt32Or33 sCit gCit).triggersClawback = false := by
  unfold evaluateFiscalGroupExit
  split <;> simp

theorem art42_8_completed_5yr_no_clawback
    (yrs sCit gCit : Nat) (reason : GroupExitReason) (h5 : fiscalGroupPeriodYears ≤ yrs) :
    (evaluateFiscalGroupExit yrs reason sCit gCit).triggersClawback = false ∧
    (evaluateFiscalGroupExit yrs reason sCit gCit).clawbackCitDiffBani = 0 := by
  simp [evaluateFiscalGroupExit, h5]

/-!
## 2. Foreign PE, Romanian PE & Foreign Tax Credit (`Arts. 36-39`)
-/

/-- Statutory minimum duration (months) for non-resident activity to trigger PE under `Art. 36(4)`
    absent a shorter/longer DTT threshold. -/
def peDefaultDurationMonths : Nat := 6

/-- Attributable income/expense facts for a Romanian permanent establishment (`Arts. 36 & 37`). -/
structure RoPeInput where
  peId : Nat
  attributableRevenueBani : Int
  attributableExpensesBani : Int
  armLengthTransferAdjBani : Int
  preRegistrationWhtPaidBani : Nat
  activityMonthsInRo : Nat
  dttPeThresholdMonths : Option Nat
deriving DecidableEq, Repr

/-- Effective PE duration threshold in months (`Art. 36(4)`): DTT threshold if present, else 6 months. -/
def peEffectiveThresholdMonths (dttMonths : Option Nat) : Nat :=
  match dttMonths with
  | some m => m
  | none => peDefaultDurationMonths

/-- Whether the PE duration threshold is exceeded (`Art. 36(4)`). -/
def peDurationExceeded (pe : RoPeInput) : Bool :=
  decide (peEffectiveThresholdMonths pe.dttPeThresholdMonths < pe.activityMonthsInRo)

/-- Fiscal result attributable to a single Romanian PE (`Art. 36(2)-(3)`). -/
def singlePeFiscalResultBani (pe : RoPeInput) : Int :=
  pe.attributableRevenueBani - pe.attributableExpensesBani + pe.armLengthTransferAdjBani

/-- Net CIT due for a single Romanian PE after deducting pre-registration Title VI WHT (`Art. 36(1),(4)`). -/
def singlePeNetCitDueBani (pe : RoPeInput) : Nat :=
  let grossCit : Nat := (posPartNat (singlePeFiscalResultBani pe) * 16) / 100
  grossCit - Nat.min pe.preRegistrationWhtPaidBani grossCit

/-- Aggregated fiscal result at the designated Romanian PE when a foreign legal person operates
    multiple Romanian PEs (`Art. 37(1)-(4)`). -/
def designatedPeAggregatedResultBani (pes : List RoPeInput) : Int :=
  sumInts (pes.map singlePeFiscalResultBani)

/-- Net CIT due at the designated Romanian PE across all PEs of the same foreign legal person (`Art. 37(4)`). -/
def designatedPeNetCitDueBani (pes : List RoPeInput) : Nat :=
  let grossCit : Nat := (posPartNat (designatedPeAggregatedResultBani pes) * 16) / 100
  let totalWht : Nat := sumNats (pes.map (·.preRegistrationWhtPaidBani))
  grossCit - Nat.min totalWht grossCit

/-- `Art. 38(1)` Romanian-source income categories of a foreign legal person without a Romanian PE. -/
inductive Art38IncomeKind where
  | roRealEstateTransferOrRental
  | roShareSale (holdingPctAtLeast10For1Yr : Bool) (hasDttProof : Bool) (dttGrantsRoTaxingRight : Bool)
  | roNaturalResourcesExploitation
deriving DecidableEq, Repr

/-- Whether `Art. 38(1)` subjects the foreign legal person's Romanian-source gain to 16% RO CIT
    (incorporating `Art. 23 lit. i)` participation exemption and `Art. 38(1)(b)(1)-(3)`). -/
def art38TaxableInRomania : Art38IncomeKind → Bool
  | .roRealEstateTransferOrRental => true
  | .roNaturalResourcesExploitation => true
  | .roShareSale held10For1Yr hasDttProof dttRoTaxes =>
      if held10For1Yr && hasDttProof then false
      else (!hasDttProof) || dttRoTaxes

/-- DTT double-taxation relief method (`Art. 39(1),(2),(7)`). -/
inductive DttReliefMethod where
  | creditMethod
  | exemptionMethod
  | noDtt
deriving DecidableEq, Repr

/-- Per-country foreign income and foreign tax paid record (`Art. 39`). -/
structure ForeignCountryIncome where
  countryCode : String
  isForeignPe : Bool
  dttMethod : DttReliefMethod
  isEuEeaRoPeScenario : Bool
  hasEeaInfoExchange : Bool
  hasForeignPaymentProof : Bool
  foreignTaxableProfitBani : Int
  foreignTaxPaidBani : Nat
deriving DecidableEq, Repr

/-- Result of applying `Art. 39` double-taxation relief to a single foreign country basket. -/
structure CountryTaxCreditResult where
  exemptForeignPeProfitBani : Nat
  ordinaryCreditCapBani : Nat
  allowedCreditBani : Nat
  excessUnrelievedTaxBani : Nat
  excessCarryforwardBani : Nat
  excessRefundBani : Nat
deriving DecidableEq, Repr

/-- Exact `Rat` ordinary credit cap for a foreign country (`Art. 39(6)`): `16% * max(0, foreignTaxableProfit)`. -/
def foreignCreditCapExactRat (foreignTaxableProfitBani : Int) : Rat :=
  if foreignTaxableProfitBani ≤ 0 then 0
  else citRate16.exactBani foreignTaxableProfitBani

/-- Compute country-by-country foreign tax credit or exemption (`Art. 39(1)-(7)`):
    - `Art. 39(7)`: foreign PE under DTT exemption method -> profit exempt in RO, credit = 0.
    - `Art. 39(2)-(6)`: ordinary credit capped at `16% * foreignTaxableProfitBani`, country-by-country,
      requiring foreign payment proof; excess foreign tax has ZERO carryforward and ZERO refund. -/
def computeCountryForeignTaxCredit (c : ForeignCountryIncome) : CountryTaxCreditResult :=
  if c.isForeignPe && c.dttMethod == .exemptionMethod then
    { exemptForeignPeProfitBani := posPartNat c.foreignTaxableProfitBani
      ordinaryCreditCapBani := 0
      allowedCreditBani := 0
      excessUnrelievedTaxBani := 0
      excessCarryforwardBani := 0
      excessRefundBani := 0 }
  else
    let eligible : Bool :=
      c.hasForeignPaymentProof &&
      (c.dttMethod == .creditMethod || (c.isEuEeaRoPeScenario && c.hasEeaInfoExchange))
    if !eligible || c.foreignTaxableProfitBani ≤ 0 then
      { exemptForeignPeProfitBani := 0
        ordinaryCreditCapBani := 0
        allowedCreditBani := 0
        excessUnrelievedTaxBani := c.foreignTaxPaidBani
        excessCarryforwardBani := 0
        excessRefundBani := 0 }
    else
      let cap : Nat := (c.foreignTaxableProfitBani.toNat * 16) / 100
      let allowed : Nat := Nat.min c.foreignTaxPaidBani cap
      { exemptForeignPeProfitBani := 0
        ordinaryCreditCapBani := cap
        allowedCreditBani := allowed
        excessUnrelievedTaxBani := c.foreignTaxPaidBani - allowed
        excessCarryforwardBani := 0
        excessRefundBani := 0 }

/-- Total country-by-country foreign tax credit across multiple countries, capped at worldwide RO CIT due. -/
def computeTotalForeignTaxCredit (countries : List ForeignCountryIncome) (worldwideRoCitDueBani : Nat) : Nat :=
  let sumCountryCredits : Nat := sumNats (countries.map (fun c => (computeCountryForeignTaxCredit c).allowedCreditBani))
  Nat.min sumCountryCredits worldwideRoCitDueBani

-- Universal invariants for Section 2 (Foreign PE & Foreign Tax Credit)

theorem foreignCredit_le_cap_and_paid (c : ForeignCountryIncome) :
    let r := computeCountryForeignTaxCredit c
    r.allowedCreditBani ≤ r.ordinaryCreditCapBani ∧
    r.allowedCreditBani ≤ c.foreignTaxPaidBani ∧
    r.excessCarryforwardBani = 0 ∧
    r.excessRefundBani = 0 := by
  unfold computeCountryForeignTaxCredit
  split
  · simp
  · dsimp only
    split
    · simp
    · simp [Nat.min_le_left, Nat.min_le_right]

theorem foreignCredit_zero_of_nonpos_profit (c : ForeignCountryIncome) (hp : c.foreignTaxableProfitBani ≤ 0) :
    (computeCountryForeignTaxCredit c).allowedCreditBani = 0 := by
  unfold computeCountryForeignTaxCredit
  split
  · rfl
  · simp [hp]

theorem foreignCredit_zero_without_proof (c : ForeignCountryIncome) (hnp : c.hasForeignPaymentProof = false) :
    (computeCountryForeignTaxCredit c).allowedCreditBani = 0 := by
  unfold computeCountryForeignTaxCredit
  split
  · rfl
  · simp [hnp]

theorem foreignCredit_exemption_method_excludes_pe (c : ForeignCountryIncome)
    (hpe : c.isForeignPe = true) (hex : c.dttMethod = .exemptionMethod) :
    (computeCountryForeignTaxCredit c).exemptForeignPeProfitBani = posPartNat c.foreignTaxableProfitBani ∧
    (computeCountryForeignTaxCredit c).allowedCreditBani = 0 := by
  simp [computeCountryForeignTaxCredit, hpe, hex]

theorem foreignCredit_total_le_worldwide_cit (cs : List ForeignCountryIncome) (wwCit : Nat) :
    computeTotalForeignTaxCredit cs wwCit ≤ wwCit :=
  Nat.min_le_right _ _

theorem singlePeNetCit_le_gross (pe : RoPeInput) :
    singlePeNetCitDueBani pe ≤ (posPartNat (singlePeFiscalResultBani pe) * 16) / 100 := by
  unfold singlePeNetCitDueBani
  exact Nat.sub_le _ _

/-!
## 3. Reinvested Profit CIT Exemption (`Art. 22` + `Art. 26(1)(a)`)
-/

/-- Verbatim asset categories under `Art. 22(1)` and `Art. 22(1^1)` Legea 227/2015,
    plus explicit ineligible categories (e.g. non-software patents/licenses). -/
inductive ReinvestedAssetKind where
  | techEquipmentSubgroup21              -- subgrupa 2.1 Catalog
  | productionProcessingAssetOMF         -- OMF active productie si procesare
  | retoolingAssetOMF                    -- OMF retehnologizare
  | computersPeripheralsClass229         -- clasa 2.2.9 calculatoare & periferice
  | cashControlBillingMachinesClass229   -- clasa 2.2.9 masini de casa, control si facturare
  | softwareProgram                      -- programe informatice
  | softwareUsageLicense                 -- dreptul de utilizare a programelor informatice
  | dualVocationalEducation              -- Art. 22(1^1) invatamant profesional-dual
  | generalPatentOrNonSoftwareLicense    -- NOT eligible under verbatim Art. 22(1)
  | otherIneligibleAsset
deriving DecidableEq, Repr

/-- Verbatim eligibility of an asset category under `Art. 22(1)` and `Art. 22(1^1)`. -/
def isEligibleAssetKindArt22 : ReinvestedAssetKind → Bool
  | .techEquipmentSubgroup21 => true
  | .productionProcessingAssetOMF => true
  | .retoolingAssetOMF => true
  | .computersPeripheralsClass229 => true
  | .cashControlBillingMachinesClass229 => true
  | .softwareProgram => true
  | .softwareUsageLicense => true
  | .dualVocationalEducation => true
  | .generalPatentOrNonSoftwareLicense => false
  | .otherIneligibleAsset => false

/-- Inputs for `Art. 22` Reinvested Profit CIT exemption and `Art. 22(5)` reserve allocation. -/
structure ReinvestedProfitInput where
  assetKind : ReinvestedAssetKind
  isNewAsset : Bool
  isPutIntoOperation : Bool
  usedForEconomicActivity : Bool
  assetValueBani : Nat
  cumulativeGrossAccountingProfitBani : Int
  priorQuarterExemptedProfitBani : Nat
  cumulativeCitDueBeforeExemptionBani : Nat
  yearEndAccountingProfitBani : Int
  paidInShareCapitalBani : Nat
  existingLegalReserveBani : Nat
  fiscalYearStart : Nat
deriving DecidableEq, Repr

/-- Output of `Art. 22` reinvested profit CIT exemption calculation. -/
structure ReinvestedProfitResult where
  eligibleAsset : Bool
  availableAccountingProfitBani : Nat
  eligibleReinvestedProfitBani : Nat
  citExemptionBani : Nat
  netCitDueAfterExemptionBani : Nat
  legalReservePortionBani : Nat
  taxExemptReserveTransferBani : Nat
  yearEndLossNoClawback : Bool
deriving DecidableEq, Repr

/-- Compute `Art. 22` reinvested profit CIT exemption, `Art. 26(1)(a)` 5% legal reserve portion,
    and `Art. 22(5)` mandatory reserve allocation. -/
def computeArt22Exemption (inp : ReinvestedProfitInput) : ReinvestedProfitResult :=
  let eligible : Bool :=
    isEligibleAssetKindArt22 inp.assetKind &&
    inp.isNewAsset &&
    inp.isPutIntoOperation &&
    inp.usedForEconomicActivity
  let availProfit : Nat :=
    posPartNat (inp.cumulativeGrossAccountingProfitBani - (inp.priorQuarterExemptedProfitBani : Int))
  let eligReinv : Nat := if eligible then Nat.min inp.assetValueBani availProfit else 0
  let rawExemptionCit : Nat := (eligReinv * 16) / 100
  let citExemption : Nat := Nat.min rawExemptionCit inp.cumulativeCitDueBeforeExemptionBani
  let exemptedProfitBase : Nat :=
    if rawExemptionCit == 0 then 0
    else if citExemption == rawExemptionCit then eligReinv
    else Nat.min eligReinv ((citExemption * 100) / 16)
  let legalReserveCeiling : Nat := inp.paidInShareCapitalBani / 5
  let legalReserveRoom : Nat := legalReserveCeiling - inp.existingLegalReserveBani
  let legalReserve5Pct : Nat := (exemptedProfitBase * 5) / 100
  let legalPortion : Nat := Nat.min legalReserve5Pct legalReserveRoom
  let yearEndLoss : Bool := decide (inp.yearEndAccountingProfitBani ≤ 0)
  let reserveTransfer : Nat :=
    if yearEndLoss then 0
    else Nat.min (exemptedProfitBase - legalPortion) inp.yearEndAccountingProfitBani.toNat
  { eligibleAsset := eligible
    availableAccountingProfitBani := availProfit
    eligibleReinvestedProfitBani := eligReinv
    citExemptionBani := citExemption
    netCitDueAfterExemptionBani := inp.cumulativeCitDueBeforeExemptionBani - citExemption
    legalReservePortionBani := legalPortion
    taxExemptReserveTransferBani := reserveTransfer
    yearEndLossNoClawback := yearEndLoss }

/-- Statutory mandatory retention period in months (`Art. 22(8)`):
    at least half of economic useful life, capped at 5 years (`60` months). -/
def requiredRetentionMonthsArt22 (usefulLifeMonths : Nat) : Nat :=
  Nat.min (usefulLifeMonths / 2) 60

/-- Exact `Rat` mandatory retention period in years (`Art. 22(8)`): `min(usefulLifeYears / 2, 5)`. -/
def requiredRetentionYearsArt22Rat (usefulLifeYears : Nat) : Rat :=
  let half : Rat := (usefulLifeYears : Rat) / 2
  if half ≤ 5 then half else 5

/-- Four statutory disposal exceptions exempt from `Art. 22(8)` clawback (`lit. a)-d)`). -/
inductive DisposalExceptionArt22_8 where
  | none
  | reorganizationTransfer               -- lit. a)
  | liquidationOrBankruptcy              -- lit. b)
  | destroyedLostStolenOrReplaced        -- lit. c)
  | legalObligationRemoval               -- lit. d)
deriving DecidableEq, Repr

/-- Output of `Art. 22(8)` asset retention clawback evaluation. -/
structure Art22ClawbackVerdict where
  requiredMonths : Nat
  triggersClawback : Bool
  clawbackCitBani : Nat
  requiresCpfAccessories : Bool
  requiresRectifyingReturn : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 22(8)` retention obligation & early-disposal clawback. -/
def evaluateArt22RetentionClawback
    (usefulLifeMonths heldMonths : Nat)
    (exc : DisposalExceptionArt22_8)
    (exemptedCitBani : Nat) : Art22ClawbackVerdict :=
  let req := requiredRetentionMonthsArt22 usefulLifeMonths
  if req ≤ heldMonths || exc != .none then
    { requiredMonths := req
      triggersClawback := false
      clawbackCitBani := 0
      requiresCpfAccessories := false
      requiresRectifyingReturn := false }
  else
    { requiredMonths := req
      triggersClawback := true
      clawbackCitBani := exemptedCitBani
      requiresCpfAccessories := true
      requiresRectifyingReturn := true }

/-- `Art. 22(9)` interaction with accelerated depreciation (`Art. 28(5)(b)`):
    generally prohibited, EXCEPT for FY 2026 (or modified FY starting in 2026) on subgroup 2.1
    technological equipment and computers/peripherals. Super-accelerated (`Art. 28(8^1)`) remains barred. -/
def art22AcceleratedDepAllowed (kind : ReinvestedAssetKind) (fyStartYear : Nat) : Bool :=
  decide (fyStartYear == 2026) &&
  (kind == .techEquipmentSubgroup21 || kind == .computersPeripheralsClass229)

-- Universal invariants for Section 3 (Art. 22 Reinvested Profit)

theorem art22_exemption_le_citDue_and_16pct_profit (inp : ReinvestedProfitInput) :
    let r := computeArt22Exemption inp
    r.citExemptionBani ≤ inp.cumulativeCitDueBeforeExemptionBani ∧
    r.citExemptionBani ≤ (r.availableAccountingProfitBani * 16) / 100 ∧
    r.netCitDueAfterExemptionBani + r.citExemptionBani = inp.cumulativeCitDueBeforeExemptionBani := by
  dsimp only [computeArt22Exemption]
  have hminR : ∀ a b : Nat, Nat.min a b ≤ b := Nat.min_le_right
  have hminL : ∀ a b : Nat, Nat.min a b ≤ a := Nat.min_le_left
  refine ⟨hminR _ _, ?_, ?_⟩
  · refine Nat.le_trans (hminL _ _) ?_
    split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right 16 (hminR _ _))
    · exact Nat.zero_le _
  · have h := hminR
      ((if (isEligibleAssetKindArt22 inp.assetKind && inp.isNewAsset &&
            inp.isPutIntoOperation && inp.usedForEconomicActivity) = true
        then Nat.min inp.assetValueBani
          (posPartNat (inp.cumulativeGrossAccountingProfitBani - (inp.priorQuarterExemptedProfitBani : Int)))
        else 0) * 16 / 100)
      inp.cumulativeCitDueBeforeExemptionBani
    omega

theorem art22_used_asset_zero_exemption (inp : ReinvestedProfitInput) (hused : inp.isNewAsset = false) :
    (computeArt22Exemption inp).citExemptionBani = 0 := by
  simp [computeArt22Exemption, hused]

theorem art22_yearEndLoss_zero_reserve_no_clawback
    (inp : ReinvestedProfitInput) (hloss : inp.yearEndAccountingProfitBani ≤ 0) :
    (computeArt22Exemption inp).taxExemptReserveTransferBani = 0 ∧
    (computeArt22Exemption inp).yearEndLossNoClawback = true := by
  simp [computeArt22Exemption, hloss]

theorem art22_retention_le_60_months (usefulLifeMonths : Nat) :
    requiredRetentionMonthsArt22 usefulLifeMonths ≤ 60 :=
  Nat.min_le_right _ _

theorem art22_disposal_exception_no_clawback
    (useful held cit : Nat) (exc : DisposalExceptionArt22_8) (hexc : exc ≠ .none) :
    (evaluateArt22RetentionClawback useful held exc cit).triggersClawback = false ∧
    (evaluateArt22RetentionClawback useful held exc cit).clawbackCitBani = 0 := by
  have hne : (exc != DisposalExceptionArt22_8.none) = true := by
    cases exc with
    | none => exact absurd rfl hexc
    | reorganizationTransfer => rfl
    | liquidationOrBankruptcy => rfl
    | destroyedLostStolenOrReplaced => rfl
    | legalObligationRemoval => rfl
  simp [evaluateArt22RetentionClawback, hne]

/-!
## 4. Transfer Pricing Arm's-Length Adjustment (`Art. 11(4)` + `Art. 7 pct. 26`)
-/

/-- Statutory minimum shareholding/voting-rights affiliation threshold (`Art. 7 pct. 26`): `25%` (`2500` bps). -/
def affiliationMinBps : Nat := 2500

/-- Statutory affiliation relationship categories (`Art. 7 pct. 26 lit. a)-d)`). -/
inductive AffiliationRelation where
  | individuals (isSpouse : Bool) (kinshipDegree : Nat)
  | individualAndLegalEntity (directAndIndirectBps : Nat) (effectiveControl : Bool)
  | legalEntityAndLegalEntity (directAndIndirectBps : Nat) (effectiveControl : Bool)
  | commonOwnerTwoLegalEntities
      (ownerBpsA ownerBpsB : Nat) (effectiveControlA effectiveControlB : Bool)
deriving DecidableEq, Repr

/-- Affiliation predicate under `Art. 7 pct. 26 lit. a)-d)`. -/
def isAffiliatedArt7Pct26 : AffiliationRelation → Bool
  | .individuals isSpouse deg => isSpouse || (decide (1 ≤ deg) && decide (deg ≤ 3))
  | .individualAndLegalEntity bps ctrl => decide (affiliationMinBps ≤ bps) || ctrl
  | .legalEntityAndLegalEntity bps ctrl => decide (affiliationMinBps ≤ bps) || ctrl
  | .commonOwnerTwoLegalEntities bpsA bpsB ctrlA ctrlB =>
      (decide (affiliationMinBps ≤ bpsA) || ctrlA) &&
      (decide (affiliationMinBps ≤ bpsB) || ctrlB)

/-- Statutory transfer pricing methods (`Art. 11(4) lit. a)-f)`). -/
inductive TpMethod where
  | cup
  | costPlus
  | resalePrice
  | tnmm
  | profitSplit
  | otherOecdMethod
deriving DecidableEq, Repr

/-- Interquartile range (IQR) comparability benchmark (`Q1 <= Median <= Q3`, in `Bani`). -/
structure IqrBenchmark where
  q1Bani : Int
  medianBani : Int
  q3Bani : Int
  ordered : q1Bani ≤ medianBani ∧ medianBani ≤ q3Bani
deriving Repr

/-- Inputs for `Art. 11(4)` arm's-length adjustment / estimation & corresponding adjustment. -/
structure TpAdjustmentInput where
  relation : AffiliationRelation
  method : TpMethod
  testedPriceBani : Int
  benchmark : IqrBenchmark
  taxpayerProvidedTpFile : Bool
  isSellerSide : Bool
  counterpartyIsRoResident : Bool
  hasDttCorrespondingAdj : Bool
deriving Repr

/-- Action taken by tax authority under `Art. 11(4)`. -/
inductive TpActionKind where
  | notAffiliated
  | compliantInIqr
  | adjustedToMedian
  | estimatedToMedianMissingFile
deriving DecidableEq, Repr

/-- Result of `Art. 11(4)` transfer pricing evaluation. -/
structure TpAdjustmentResult where
  action : TpActionKind
  adjustedPriceBani : Int
  primaryTaxBaseAdjBani : Int
  correspondingCounterpartyAdjBani : Int
  economicDoubleTaxationRisk : Bool
deriving DecidableEq, Repr

/-- Compute `Art. 11(4)` transfer pricing adjustment to IQR central tendency (median)
    and counterparty corresponding adjustment. -/
def computeTransferPricingAdjustment (inp : TpAdjustmentInput) : TpAdjustmentResult :=
  if !isAffiliatedArt7Pct26 inp.relation then
    { action := .notAffiliated
      adjustedPriceBani := inp.testedPriceBani
      primaryTaxBaseAdjBani := 0
      correspondingCounterpartyAdjBani := 0
      economicDoubleTaxationRisk := false }
  else
    let inIqr : Bool :=
      decide (inp.benchmark.q1Bani ≤ inp.testedPriceBani) &&
      decide (inp.testedPriceBani ≤ inp.benchmark.q3Bani)
    if inp.taxpayerProvidedTpFile && inIqr then
      { action := .compliantInIqr
        adjustedPriceBani := inp.testedPriceBani
        primaryTaxBaseAdjBani := 0
        correspondingCounterpartyAdjBani := 0
        economicDoubleTaxationRisk := false }
    else
      let act : TpActionKind :=
        if inp.taxpayerProvidedTpFile then .adjustedToMedian else .estimatedToMedianMissingFile
      let primaryAdj : Int :=
        if inp.isSellerSide then inp.benchmark.medianBani - inp.testedPriceBani
        else inp.testedPriceBani - inp.benchmark.medianBani
      let allowCorresponding : Bool := inp.counterpartyIsRoResident || inp.hasDttCorrespondingAdj
      let corrAdj : Int := if allowCorresponding then -primaryAdj else 0
      { action := act
        adjustedPriceBani := inp.benchmark.medianBani
        primaryTaxBaseAdjBani := primaryAdj
        correspondingCounterpartyAdjBani := corrAdj
        economicDoubleTaxationRisk := !allowCorresponding && decide (primaryAdj ≠ 0) }

/-- `Art. 11(1)-(3)` cross-border artificial transaction verdict: never silently collapses
    the open-textured `artificialTransaction` judgment to a Boolean. -/
def crossBorderDttEligibilityVerdict (txnId : Nat) (isCrossBorder : Bool) (dttNormallyApplies : Bool) :
    Verdict Bool :=
  if !dttNormallyApplies then .value false
  else if !isCrossBorder then .value true
  else .ask (.artificialTransaction txnId) (.value false) (.value true)

-- Universal invariants for Section 4 (Transfer Pricing)

theorem tp_unaffiliated_zero_adj (inp : TpAdjustmentInput) (hna : isAffiliatedArt7Pct26 inp.relation = false) :
    (computeTransferPricingAdjustment inp).action = .notAffiliated ∧
    (computeTransferPricingAdjustment inp).primaryTaxBaseAdjBani = 0 ∧
    (computeTransferPricingAdjustment inp).correspondingCounterpartyAdjBani = 0 := by
  simp [computeTransferPricingAdjustment, hna]

theorem tp_inside_iqr_zero_adj (inp : TpAdjustmentInput)
    (haff : isAffiliatedArt7Pct26 inp.relation = true)
    (hfile : inp.taxpayerProvidedTpFile = true)
    (hlo : inp.benchmark.q1Bani ≤ inp.testedPriceBani)
    (hhi : inp.testedPriceBani ≤ inp.benchmark.q3Bani) :
    (computeTransferPricingAdjustment inp).action = .compliantInIqr ∧
    (computeTransferPricingAdjustment inp).primaryTaxBaseAdjBani = 0 := by
  simp [computeTransferPricingAdjustment, haff, hfile, hlo, hhi]

theorem tp_seller_below_q1_positive_adj (inp : TpAdjustmentInput)
    (haff : isAffiliatedArt7Pct26 inp.relation = true)
    (hseller : inp.isSellerSide = true)
    (hlt : inp.testedPriceBani < inp.benchmark.q1Bani) :
    0 < (computeTransferPricingAdjustment inp).primaryTaxBaseAdjBani := by
  have hord := inp.benchmark.ordered
  have hnotlo : ¬ (inp.benchmark.q1Bani ≤ inp.testedPriceBani) := by omega
  simp [computeTransferPricingAdjustment, haff, hseller, hnotlo]
  omega

theorem tp_buyer_above_q3_positive_adj (inp : TpAdjustmentInput)
    (haff : isAffiliatedArt7Pct26 inp.relation = true)
    (hbuyer : inp.isSellerSide = false)
    (hgt : inp.benchmark.q3Bani < inp.testedPriceBani) :
    0 < (computeTransferPricingAdjustment inp).primaryTaxBaseAdjBani := by
  have hord := inp.benchmark.ordered
  have hnothi : ¬ (inp.testedPriceBani ≤ inp.benchmark.q3Bani) := by omega
  simp [computeTransferPricingAdjustment, haff, hbuyer, hnothi]
  omega

theorem tp_primary_plus_corresponding_zero (inp : TpAdjustmentInput)
    (hcorr : inp.counterpartyIsRoResident = true ∨ inp.hasDttCorrespondingAdj = true) :
    (computeTransferPricingAdjustment inp).primaryTaxBaseAdjBani +
    (computeTransferPricingAdjustment inp).correspondingCounterpartyAdjBani = 0 := by
  unfold computeTransferPricingAdjustment
  split
  · simp
  · dsimp only
    split
    · simp
    · rcases hcorr with h1 | h2
      · simp only [h1, Bool.true_or, ↓reduceIte]
        omega
      · simp only [h2, Bool.or_true, ↓reduceIte]
        omega

/-!
## 5. Pillar 2 Global Minimum Tax (`Legea nr. 431/2023` incl. `OG nr. 21/2025`)
-/

/-- Exact `Rat` maximum helper (core Lean). -/
def maxRat (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Pillar 2 effective start dates (`Legea 431/2023`, `Art. 57(1)-(2)`). -/
def pillar2IirQdmttStartDay : Day := ymd 2023 12 31
def pillar2UtprStartDay : Day := ymd 2024 12 31

/-- Pillar 2 global minimum effective tax rate (`Art. 6 pct. 1`, `Art. 31(1)`): `15%`. -/
def pillar2MinEtrRat : Rat := (15 : Rat) / 100

/-- Consolidated revenue record for one of the 4 preceding fiscal years (`Art. 2(1)-(2)`). -/
structure PriorFyRevenueEur where
  fiscalYear : Nat
  consolidatedRevenueEur : Nat
  fyDays : Nat
  fyDaysPos : 0 < fyDays
deriving Repr

/-- Exact `Rat` adjusted revenue threshold for a short or long fiscal year (`Art. 2(2)`):
    `750,000,000 * (fyDays / 365)`. -/
def adjustedPillar2ThresholdEurRat (fyDays : Nat) : Rat :=
  (pillar2ThresholdEur : Rat) * ((fyDays : Rat) / 365)

/-- Whether one prior fiscal year meets or exceeds the `Art. 2(1)-(2)` EUR 750M threshold. -/
def priorFyMeetsPillar2Threshold (r : PriorFyRevenueEur) : Bool :=
  decide (adjustedPillar2ThresholdEurRat r.fyDays ≤ (r.consolidatedRevenueEur : Rat))

/-- `Art. 2(1),(4)` Pillar 2 scope test: not an excluded entity, 4 preceding FYs tested,
    and at least 2 of the 4 preceding FYs meet the (proportionally adjusted) EUR 750M threshold. -/
def inPillar2Scope (prior4FYs : List PriorFyRevenueEur) (isExcludedEntity : Bool) : Bool :=
  !isExcludedEntity &&
  decide (prior4FYs.length == 4) &&
  decide (2 ≤ (prior4FYs.filter priorFyMeetsPillar2Threshold).length)

/-- Verbatim `Art. 52(1)` & `Art. 32(4)` SBIE payroll carve-out rate in permille (`1/1000`, e.g., `94` = `9.4%`).
    Keyed by the calendar year of Dec 31 on which the FY starts (`2023..2032`, permanent `5.0%` from `2033+`). -/
def sbiePayrollPermille (fyStartDec31Year : Nat) : Nat :=
  match fyStartDec31Year with
  | 2023 => 100  -- 10.0%
  | 2024 => 98   -- 9.8%
  | 2025 => 96   -- 9.6%
  | 2026 => 94   -- 9.4%
  | 2027 => 92   -- 9.2%
  | 2028 => 90   -- 9.0%
  | 2029 => 82   -- 8.2%
  | 2030 => 74   -- 7.4%
  | 2031 => 66   -- 6.6%
  | 2032 => 58   -- 5.8%
  | _ => 50      -- 5.0% permanent (`Art. 32(4)`)

/-- Verbatim `Art. 52(2)` & `Art. 32(5)` SBIE tangible-assets carve-out rate in permille (`1/1000`). -/
def sbieTangiblePermille (fyStartDec31Year : Nat) : Nat :=
  match fyStartDec31Year with
  | 2023 => 80   -- 8.0%
  | 2024 => 78   -- 7.8%
  | 2025 => 76   -- 7.6%
  | 2026 => 74   -- 7.4%
  | 2027 => 72   -- 7.2%
  | 2028 => 70   -- 7.0%
  | 2029 => 66   -- 6.6%
  | 2030 => 62   -- 6.2%
  | 2031 => 58   -- 5.8%
  | 2032 => 54   -- 5.4%
  | _ => 50      -- 5.0% permanent (`Art. 32(5)`)

/-- Substance-Based Income Exclusion (`Art. 32` + `Art. 52`, incl. `OG 21/2025` opt-out `Art. 32(2)`). -/
def computeSbieEur
    (fyStartDec31Year : Nat)
    (electOutOfSbie : Bool)
    (eligiblePayrollEur eligibleTangibleAssetsEur : Nat) : Rat :=
  if electOutOfSbie then 0
  else
    ((eligiblePayrollEur : Rat) * (sbiePayrollPermille fyStartDec31Year : Rat) +
     (eligibleTangibleAssetsEur : Rat) * (sbieTangiblePermille fyStartDec31Year : Rat)) / 1000

/-- Jurisdictional Effective Tax Rate (`Art. 30(1)`): `AdjustedCoveredTaxes / NetQualifyingIncome`
    when `NetQualifyingIncome > 0`, else `0`. -/
def jurisdictionalEtr (adjustedCoveredTaxesEur netQualifyingIncomeEur : Rat) : Rat :=
  if netQualifyingIncomeEur ≤ 0 then 0
  else adjustedCoveredTaxesEur / netQualifyingIncomeEur

/-- Top-up tax percentage (`Art. 31(2)`): `max(0, 15% - ETR)`. -/
def pillar2TopUpPct (etr : Rat) : Rat :=
  if etr < pillar2MinEtrRat then pillar2MinEtrRat - etr else 0

/-- Excess profit (`Art. 31(4)`): `max(0, NetQualifyingIncome - SBIE)`. -/
def pillar2ExcessProfit (netQualifyingIncomeEur sbieEur : Rat) : Rat :=
  if sbieEur < netQualifyingIncomeEur then netQualifyingIncomeEur - sbieEur else 0

/-- Jurisdictional de minimis exclusion inputs (`Art. 34`). -/
structure Pillar2DeMinimisInput where
  electDeMinimis : Bool
  isStatelessOrInvestmentEntity : Bool
  activeYearsCount : Nat
  sumQualifyingRevenueEur : Nat
  sumQualifyingIncomeOrLossEur : Int
deriving DecidableEq, Repr

/-- `Art. 34(1)-(2),(6)` de minimis exclusion:
    3-year (or active-years) average revenue `< EUR 10,000,000` AND average qualifying income `< EUR 1,000,000`
    (or loss), using exact cross-multiplied integer comparisons (zero rounding drift). -/
def qualifiesPillar2DeMinimis (d : Pillar2DeMinimisInput) : Bool :=
  d.electDeMinimis &&
  !d.isStatelessOrInvestmentEntity &&
  decide (0 < d.activeYearsCount) &&
  decide (d.sumQualifyingRevenueEur < pillar2DeMinimisRevEur * d.activeYearsCount) &&
  decide (d.sumQualifyingIncomeOrLossEur < (pillar2DeMinimisProfitEur : Int) * (d.activeYearsCount : Int))

/-- Transitional CbCR safe harbour simplified ETR rate (`Art. 36(9)`):
    `15%` (`< 2025`), `16%` (`2025`), `17%` (`>= 2026`). -/
def cbcrTransitionalRate (fyStartYear : Nat) : Rat :=
  if fyStartYear < 2025 then (15 : Rat) / 100
  else if fyStartYear == 2025 then (16 : Rat) / 100
  else (17 : Rat) / 100

/-- Inputs for `Art. 36` Transitional CbCR Safe Harbour evaluation. -/
structure TransitionalCbcrInput where
  electCbcrSafeHarbour : Bool
  hasQualifiedCbcrReport : Bool
  fyStartDay : Day
  fyEndDay : Day
  fyStartYear : Nat
  sbieScheduleYear : Nat
  failedOnceOutAlwaysOut : Bool
  isExcludedFromCbcr : Bool
  cbcrTotalRevenueEur : Nat
  cbcrProfitBeforeTaxEur : Int
  simplifiedCoveredTaxesEur : Rat
  eligiblePayrollEur : Nat
  eligibleTangibleAssetsEur : Nat
deriving Repr

/-- `Art. 36(11)` transition window: FY begins on/before `2026-12-31` and ends on/before `2028-06-30`. -/
def inCbcrTransitionWindow (fyStartDay fyEndDay : Day) : Bool :=
  decide (fyStartDay ≤ ymd 2026 12 31) && decide (fyEndDay ≤ ymd 2028 6 30)

/-- `Art. 36(8)(a)` CbCR de minimis test: total revenue `< EUR 10M` and profit before tax `< EUR 1M`. -/
def passesCbcrDeMinimisTest (inp : TransitionalCbcrInput) : Bool :=
  decide (inp.cbcrTotalRevenueEur < pillar2DeMinimisRevEur) &&
  decide (inp.cbcrProfitBeforeTaxEur < (pillar2DeMinimisProfitEur : Int))

/-- `Art. 36(8)(b)` CbCR simplified ETR test: `simplifiedCoveredTaxes / profitBeforeTax >= transitionalRate`. -/
def passesCbcrSimplifiedEtrTest (inp : TransitionalCbcrInput) : Bool :=
  if inp.cbcrProfitBeforeTaxEur ≤ 0 then false
  else decide (cbcrTransitionalRate inp.fyStartYear ≤
    inp.simplifiedCoveredTaxesEur / (inp.cbcrProfitBeforeTaxEur : Rat))

/-- `Art. 36(8)(c)` CbCR routine profits test: `profitBeforeTax <= transitional SBIE (Art. 52)`. -/
def passesCbcrRoutineProfitsTest (inp : TransitionalCbcrInput) : Bool :=
  decide ((inp.cbcrProfitBeforeTaxEur : Rat) ≤
    computeSbieEur inp.sbieScheduleYear false inp.eligiblePayrollEur inp.eligibleTangibleAssetsEur)

/-- Overall `Art. 36` Transitional CbCR Safe Harbour qualification (any of the 3 tests passes). -/
def qualifiesTransitionalCbcrSafeHarbour (inp : TransitionalCbcrInput) : Bool :=
  inp.electCbcrSafeHarbour &&
  inp.hasQualifiedCbcrReport &&
  inCbcrTransitionWindow inp.fyStartDay inp.fyEndDay &&
  !inp.failedOnceOutAlwaysOut &&
  !inp.isExcludedFromCbcr &&
  (passesCbcrDeMinimisTest inp || passesCbcrSimplifiedEtrTest inp || passesCbcrRoutineProfitsTest inp)

/-- `Art. 36(24)` Transitional UTPR Safe Harbour for UPE jurisdiction (nominal CIT rate `>= 20%`,
    FY `<= 12` months starting on/before `2025-12-31` and ending before `2026-12-31`). -/
def qualifiesTransitionalUtprSafeHarbour
    (upeNominalCitRatePct : Nat) (fyMonths : Nat) (fyStartDay fyEndDay : Day) : Bool :=
  decide (20 ≤ upeNominalCitRatePct) &&
  decide (fyMonths ≤ 12) &&
  decide (fyStartDay ≤ ymd 2025 12 31) &&
  decide (fyEndDay < ymd 2026 12 31)

/-- `Art. 16(5)` UTPR jurisdictional allocation percentage (`50%` employees + `50%` tangible assets).
    Returns `0` when `art16_8PriorUnpaidZeroed` is true (unless all jurisdictions are zeroed per `Art. 16(9)`). -/
def utprAllocationPct
    (roEmployees totalUtprEmployees : Nat)
    (roTangibleAssetsEur totalUtprTangibleAssetsEur : Nat)
    (art16_8Zeroed : Bool) : Rat :=
  if art16_8Zeroed then 0
  else
    let empShare : Rat :=
      if totalUtprEmployees == 0 then 0
      else (roEmployees : Rat) / (totalUtprEmployees : Rat)
    let assetShare : Rat :=
      if totalUtprTangibleAssetsEur == 0 then 0
      else (roTangibleAssetsEur : Rat) / (totalUtprTangibleAssetsEur : Rat)
    (empShare + assetShare) / 2

/-- Full inputs for Pillar 2 jurisdictional top-up tax & QDMTT -> IIR -> UTPR charging waterfall
    (`Arts. 8-18, 30-36, 52`). -/
structure Pillar2JurisdictionInput where
  sbieScheduleYear : Nat
  electOutOfSbie : Bool
  netQualifyingIncomeEur : Rat
  adjustedCoveredTaxesEur : Rat
  eligiblePayrollEur : Nat
  eligibleTangibleAssetsEur : Nat
  additionalTopUpArt33Eur : Rat
  deMinimis : Pillar2DeMinimisInput
  cbcrSafeHarbour : TransitionalCbcrInput
  jurisdictionHasQdmtt : Bool
  qdmttSafeHarbourApplies : Bool
  parentAppliesQualifiedIir : Bool
  parentInclusionRatio : Rat
  intermediateParentIirOffsetEur : Rat
  roUtprEmployees : Nat
  totalUtprEmployees : Nat
  roUtprTangibleAssetsEur : Nat
  totalUtprTangibleAssetsEur : Nat
  utprArt16_8Zeroed : Bool
deriving Repr

/-- Output of Pillar 2 jurisdictional computation and QDMTT -> IIR -> UTPR charging order. -/
structure Pillar2WaterfallResult where
  exemptBySafeHarbourOrDeMinimis : Bool
  etr : Rat
  topUpPctVal : Rat
  sbieEur : Rat
  excessProfitEur : Rat
  grossTopUpEur : Rat
  qdmttDueEur : Rat
  residualAfterQdmttEur : Rat
  iirDueEur : Rat
  residualForUtprEur : Rat
  roUtprAllocationPct : Rat
  roUtprDueEur : Rat
deriving Repr

/-- Compute Pillar 2 ETR, SBIE, Jurisdictional Top-Up Tax, and strict QDMTT -> IIR -> UTPR waterfall. -/
def computePillar2Waterfall (inp : Pillar2JurisdictionInput) : Pillar2WaterfallResult :=
  let sbie := computeSbieEur inp.sbieScheduleYear inp.electOutOfSbie
                inp.eligiblePayrollEur inp.eligibleTangibleAssetsEur
  let etr := jurisdictionalEtr inp.adjustedCoveredTaxesEur inp.netQualifyingIncomeEur
  let tuPct := pillar2TopUpPct etr
  let excess := pillar2ExcessProfit inp.netQualifyingIncomeEur sbie
  if qualifiesPillar2DeMinimis inp.deMinimis || qualifiesTransitionalCbcrSafeHarbour inp.cbcrSafeHarbour then
    { exemptBySafeHarbourOrDeMinimis := true
      etr := etr
      topUpPctVal := tuPct
      sbieEur := sbie
      excessProfitEur := excess
      grossTopUpEur := 0
      qdmttDueEur := 0
      residualAfterQdmttEur := 0
      iirDueEur := 0
      residualForUtprEur := 0
      roUtprAllocationPct := 0
      roUtprDueEur := 0 }
  else
    let grossTopUp := maxRat 0 (tuPct * excess + inp.additionalTopUpArt33Eur)
    -- Priority 1: QDMTT (`Arts. 17-18`, 100% collected locally regardless of UPE ownership %)
    let qdmtt := if inp.jurisdictionHasQdmtt then grossTopUp else 0
    let afterQdmtt :=
      if inp.jurisdictionHasQdmtt && inp.qdmttSafeHarbourApplies then 0
      else maxRat 0 (grossTopUp - qdmtt)
    -- Priority 2: IIR (`Arts. 8-13`, allocated by inclusion ratio minus intermediate IIR offset)
    let rawIir := if inp.parentAppliesQualifiedIir then afterQdmtt * inp.parentInclusionRatio else 0
    let iir := maxRat 0 (rawIir - inp.intermediateParentIirOffsetEur)
    -- Priority 3: UTPR (`Arts. 14-16`, residual after QDMTT and IIR, 50% employees + 50% tangible assets)
    let totalIirCollected := if inp.parentAppliesQualifiedIir then rawIir else 0
    let residualUtpr := maxRat 0 (afterQdmtt - totalIirCollected)
    let utprPct := utprAllocationPct
                     inp.roUtprEmployees inp.totalUtprEmployees
                     inp.roUtprTangibleAssetsEur inp.totalUtprTangibleAssetsEur
                     inp.utprArt16_8Zeroed
    let roUtpr := residualUtpr * utprPct
    { exemptBySafeHarbourOrDeMinimis := false
      etr := etr
      topUpPctVal := tuPct
      sbieEur := sbie
      excessProfitEur := excess
      grossTopUpEur := grossTopUp
      qdmttDueEur := qdmtt
      residualAfterQdmttEur := afterQdmtt
      iirDueEur := iir
      residualForUtprEur := residualUtpr
      roUtprAllocationPct := utprPct
      roUtprDueEur := roUtpr }

/-- Filing & payment deadlines (`Legea 431/2023`, `Arts. 48 & 55`). -/
def pillar2StandardDeadlineMonths : Nat := 15             -- `Art. 48(7),(8),(9)`
def pillar2TransitionDeadlineMonths : Nat := 18           -- `Art. 55` & `Art. 48(9)` first year
def pillar2QdmttDesignateNotifStandardMonths : Nat := 6   -- `Art. 48(10)`
def pillar2QdmttDesignateNotifFirstYearMonths : Nat := 12 -- `Art. 48(10)`
def pillar2InitialPhaseNotifMonths : Nat := 10            -- `Art. 53(5)`
def pillar2InitialPhaseMaxJurisdictions : Nat := 6        -- `Art. 53(3)(a)`
def pillar2InitialPhaseMaxTangibleEur : Nat := 50000000   -- `Art. 53(3)(b)`

/-- Pillar 2 return & payment deadline in months from the last day of the reporting FY (`Arts. 48 & 55`). -/
def pillar2FilingDeadlineMonths (isTransitionYear : Bool) : Nat :=
  if isTransitionYear then pillar2TransitionDeadlineMonths else pillar2StandardDeadlineMonths

/-- End-of-month calendar day after adding `addMonths` to a FY closing date `(endYear, endMonth)`. -/
def pillar2DeadlineDay (fyEndYear : Int) (fyEndMonth : Nat) (isTransitionYear : Bool) : Day :=
  let totalMonths : Nat := (fyEndMonth - 1) + pillar2FilingDeadlineMonths isTransitionYear
  let targetYear : Int := fyEndYear + (totalMonths / 12 : Nat)
  let targetMonth : Nat := (totalMonths % 12) + 1
  ymd targetYear targetMonth (daysInMonth targetYear targetMonth)

/-- `Art. 53(3)` initial phase of international activity test (`<= 6` jurisdictions and
    `<= EUR 50,000,000` tangible assets outside reference jurisdiction, within first 5 years). -/
def qualifiesPillar2InitialPhaseExclusion
    (yearIndexInScope : Nat) (jurisdictionCount : Nat) (nonRefTangibleAssetsEur : Nat) : Bool :=
  decide (1 ≤ yearIndexInScope) &&
  decide (yearIndexInScope ≤ 5) &&
  decide (jurisdictionCount ≤ pillar2InitialPhaseMaxJurisdictions) &&
  decide (nonRefTangibleAssetsEur ≤ pillar2InitialPhaseMaxTangibleEur)

-- Universal invariants for Section 5 (Pillar 2)

theorem pillar2_sbie_schedule_monotone_and_floor :
    sbiePayrollPermille 2023 > sbiePayrollPermille 2024 ∧
    sbiePayrollPermille 2024 > sbiePayrollPermille 2025 ∧
    sbiePayrollPermille 2025 > sbiePayrollPermille 2026 ∧
    sbiePayrollPermille 2026 > sbiePayrollPermille 2027 ∧
    sbiePayrollPermille 2027 > sbiePayrollPermille 2028 ∧
    sbiePayrollPermille 2028 > sbiePayrollPermille 2029 ∧
    sbiePayrollPermille 2029 > sbiePayrollPermille 2030 ∧
    sbiePayrollPermille 2030 > sbiePayrollPermille 2031 ∧
    sbiePayrollPermille 2031 > sbiePayrollPermille 2032 ∧
    sbiePayrollPermille 2032 > sbiePayrollPermille 2033 ∧
    sbieTangiblePermille 2023 > sbieTangiblePermille 2024 ∧
    sbieTangiblePermille 2024 > sbieTangiblePermille 2025 ∧
    sbieTangiblePermille 2025 > sbieTangiblePermille 2026 ∧
    sbieTangiblePermille 2026 > sbieTangiblePermille 2027 ∧
    sbieTangiblePermille 2027 > sbieTangiblePermille 2028 ∧
    sbieTangiblePermille 2028 > sbieTangiblePermille 2029 ∧
    sbieTangiblePermille 2029 > sbieTangiblePermille 2030 ∧
    sbieTangiblePermille 2030 > sbieTangiblePermille 2031 ∧
    sbieTangiblePermille 2031 > sbieTangiblePermille 2032 ∧
    sbieTangiblePermille 2032 > sbieTangiblePermille 2033 := by
  decide +kernel

theorem pillar2_sbie_ge_permanent_5pct (y : Nat) :
    50 ≤ sbiePayrollPermille y ∧ 50 ≤ sbieTangiblePermille y ∧
    sbieTangiblePermille y ≤ sbiePayrollPermille y := by
  unfold sbiePayrollPermille sbieTangiblePermille
  split <;> omega

theorem pillar2_etr_ge_15_zero_topup (etr : Rat) (h : pillar2MinEtrRat ≤ etr) :
    pillar2TopUpPct etr = 0 := by
  have hnot : ¬ (etr < pillar2MinEtrRat) := Rat.not_lt.mpr h
  simp [pillar2TopUpPct, hnot]

theorem pillar2_sbie_ge_income_zero_excess (inc sbie : Rat) (h : inc ≤ sbie) :
    pillar2ExcessProfit inc sbie = 0 := by
  have hnot : ¬ (sbie < inc) := Rat.not_lt.mpr h
  simp [pillar2ExcessProfit, hnot]

theorem pillar2_deminimis_zero_topup (inp : Pillar2JurisdictionInput)
    (hdm : qualifiesPillar2DeMinimis inp.deMinimis = true) :
    let r := computePillar2Waterfall inp
    r.exemptBySafeHarbourOrDeMinimis = true ∧
    r.grossTopUpEur = 0 ∧ r.qdmttDueEur = 0 ∧ r.iirDueEur = 0 ∧ r.roUtprDueEur = 0 := by
  simp [computePillar2Waterfall, hdm]

theorem pillar2_cbcr_safeharbour_zero_topup (inp : Pillar2JurisdictionInput)
    (hcbcr : qualifiesTransitionalCbcrSafeHarbour inp.cbcrSafeHarbour = true) :
    let r := computePillar2Waterfall inp
    r.exemptBySafeHarbourOrDeMinimis = true ∧
    r.grossTopUpEur = 0 ∧ r.qdmttDueEur = 0 ∧ r.iirDueEur = 0 ∧ r.roUtprDueEur = 0 := by
  simp [computePillar2Waterfall, hcbcr]

private theorem maxRat_zero_of_nonpos (x : Rat) (hx : x ≤ 0) : maxRat 0 x = 0 := by
  unfold maxRat
  by_cases h0 : (0 : Rat) ≤ x
  · simp only [h0, ↓reduceIte]
    exact Rat.le_antisymm hx h0
  · simp [h0]

theorem pillar2_qdmtt_safeharbour_zeroes_iir_utpr (inp : Pillar2JurisdictionInput)
    (hq : inp.jurisdictionHasQdmtt = true) (hsh : inp.qdmttSafeHarbourApplies = true)
    (hio : 0 ≤ inp.intermediateParentIirOffsetEur) :
    let r := computePillar2Waterfall inp
    r.residualAfterQdmttEur = 0 ∧ r.iirDueEur = 0 ∧ r.roUtprDueEur = 0 := by
  unfold computePillar2Waterfall
  dsimp only
  split
  · simp
  · have hneg : (0 : Rat) - inp.intermediateParentIirOffsetEur ≤ 0 := by
      rw [Rat.sub_eq_add_neg, Rat.zero_add]
      have := Rat.neg_le_neg hio
      simpa using this
    have hmax0 : maxRat 0 ((0 : Rat) - inp.intermediateParentIirOffsetEur) = 0 :=
      maxRat_zero_of_nonpos _ hneg
    have hmax00 : maxRat 0 ((0 : Rat) - 0) = 0 := by decide +kernel
    cases inp.parentAppliesQualifiedIir <;>
      simp [hq, hsh, hmax0, hmax00]

theorem pillar2_excluded_entity_out_of_scope (fys : List PriorFyRevenueEur) :
    inPillar2Scope fys true = false := by
  rfl

theorem pillar2_utpr_zeroed_art16_8 (re te ra ta : Nat) :
    utprAllocationPct re te ra ta true = 0 := by
  rfl

theorem pillar2_utpr_zero_ro (te ta : Nat) :
    utprAllocationPct 0 te 0 ta false = 0 := by
  unfold utprAllocationPct
  have hz : ∀ n : Nat, ((0 : Nat) : Rat) / (n : Rat) = 0 := fun n => by
    change (0 : Rat) / (n : Rat) = 0
    rw [Rat.div_def, Rat.zero_mul]
  simp only [Bool.false_eq_true, ↓reduceIte, hz]
  split <;> split <;> decide +kernel

theorem pillar2_deadlines_ordered :
    pillar2StandardDeadlineMonths < pillar2TransitionDeadlineMonths ∧
    pillar2StandardDeadlineMonths = 15 ∧
    pillar2TransitionDeadlineMonths = 18 ∧
    pillar2QdmttDesignateNotifStandardMonths = 6 ∧
    pillar2QdmttDesignateNotifFirstYearMonths = 12 := by
  decide +kernel

/-!
## 6. Kernel-Verified Concrete End-to-End Tests (`decide +kernel`)
-/

/-- Test 1 (CIT Fiscal Group `Arts. 42^2-42^7`): valid 3-member group, pre-group loss ring-fenced on loss member,
    algebraic consolidation offsets profitable member against current-year loss member, 16% CIT net of credits. -/
theorem test_fiscal_group_eligibility_and_consolidation :
    let fy2026 := calendarFY 2026
    let m1 : GroupMemberEligibility := {
      memberId := 1, ownershipBps := 10000, continuousHoldingDaysBeforeStart := 400,
      isCitPayerArt13 := true, paymentSystem := .quarterly, fiscalYear := fy2026,
      inAnotherFiscalGroup := false, isMicroenterprisePayer := false,
      underArt18SpecialTax := false, inDissolutionOrLiquidation := false,
      isResponsibleLegalPerson := true }
    let m2 : GroupMemberEligibility := {
      memberId := 2, ownershipBps := 7500, continuousHoldingDaysBeforeStart := 365,
      isCitPayerArt13 := true, paymentSystem := .quarterly, fiscalYear := fy2026,
      inAnotherFiscalGroup := false, isMicroenterprisePayer := false,
      underArt18SpecialTax := false, inDissolutionOrLiquidation := false,
      isResponsibleLegalPerson := false }
    let mMicro : GroupMemberEligibility := {
      memberId := 3, ownershipBps := 8000, continuousHoldingDaysBeforeStart := 500,
      isCitPayerArt13 := false, paymentSystem := .quarterly, fiscalYear := fy2026,
      inAnotherFiscalGroup := false, isMicroenterprisePayer := true,
      underArt18SpecialTax := false, inDissolutionOrLiquidation := false,
      isResponsibleLegalPerson := false }
    let validApp : FiscalGroupApplication := {
      formationKind := .roParentAndSubs, hasTreatyOrEoiIfForeignOwner := false,
      daysBeforePeriodStart := 60, periodYears := 5,
      antiAbuseFraudOrEvasionPurpose := false, members := [m1, m2] }
    let invalidMicroApp : FiscalGroupApplication := {
      formationKind := .roParentAndSubs, hasTreatyOrEoiIfForeignOwner := false,
      daysBeforePeriodStart := 60, periodYears := 5,
      antiAbuseFraudOrEvasionPurpose := false, members := [m1, m2, mMicro] }
    let r1 : GroupMemberResult := {
      memberId := 1, preLossFiscalResultBani := 10000000,
      preGroupEligibleLossBani := 8000000, creditAndExemptionsBani := 50000, art22ExemptedCitBani := 50000 }
    let r2 : GroupMemberResult := {
      memberId := 2, preLossFiscalResultBani := -1000000,
      preGroupEligibleLossBani := 5000000, creditAndExemptionsBani := 0, art22ExemptedCitBani := 0 }
    -- m1: 10M profit - 70% cap (7M pre-group loss) = 3M; m2: -1M (its 5M pre-group loss is ring-fenced!)
    -- algebraic consolidated = 3M - 1M = 2M -> 16% CIT = 320,000 - 50,000 credit = 270,000 bani
    let cons := computeConsolidatedCit [r1, r2] 0
    fiscalGroupEligible validApp = true ∧
    fiscalGroupEligible invalidMicroApp = false ∧
    cons.algebraicResultBani = 2000000 ∧
    cons.grossConsolidatedCitBani = 320000 ∧
    cons.netConsolidatedCitDueBani = 270000 ∧
    lossStillRecoverable 2024 2029 = true ∧
    lossStillRecoverable 2024 2030 = false ∧
    lossStillRecoverable 2023 2030 = true := by
  decide +kernel

/-- Test 2 (CIT Fiscal Group `Art. 42^8` early exit clawback vs safe-harbour sale `< 25%`). -/
theorem test_fiscal_group_clawback_and_safe_harbour :
    let vBreach := evaluateFiscalGroupExit 3 .conditionBreachBefore5Years 500000 320000
    let vVoluntary := evaluateFiscalGroupExit 2 .voluntaryDissolutionBefore5Years 500000 320000
    let vSafeSale := evaluateFiscalGroupExit 3 (.shareSaleBelow25Pct 2000) 500000 320000
    let vNonSafeSale := evaluateFiscalGroupExit 3 (.shareSaleBelow25Pct 2500) 500000 320000
    vBreach.triggersClawback = true ∧ vBreach.clawbackCitDiffBani = 180000 ∧ vBreach.effectiveTiming = .nextQuarter ∧
    vVoluntary.triggersClawback = true ∧ vVoluntary.effectiveTiming = .nextFiscalYear ∧
    vSafeSale.triggersClawback = false ∧ vSafeSale.requiresTaxInspection = true ∧
    vNonSafeSale.triggersClawback = true ∧ vNonSafeSale.clawbackCitDiffBani = 180000 := by
  decide +kernel

/-- Test 3 (Foreign Tax Credit `Art. 39` country-by-country cap preventing cross-crediting + `Art. 36-38` PE). -/
theorem test_foreign_tax_credit_and_ro_pe :
    let countryHighTax : ForeignCountryIncome := {
      countryCode := "DE", isForeignPe := true, dttMethod := .creditMethod,
      isEuEeaRoPeScenario := false, hasEeaInfoExchange := false,
      hasForeignPaymentProof := true, foreignTaxableProfitBani := 10000000,
      foreignTaxPaidBani := 2500000 }  -- 25% paid, capped at 16% = 1,600,000; 900,000 lost (no carryforward!)
    let countryLowTax : ForeignCountryIncome := {
      countryCode := "BG", isForeignPe := true, dttMethod := .creditMethod,
      isEuEeaRoPeScenario := false, hasEeaInfoExchange := false,
      hasForeignPaymentProof := true, foreignTaxableProfitBani := 10000000,
      foreignTaxPaidBani := 1000000 }  -- 10% paid, full 1,000,000 credited; DE excess cannot offset BG headroom!
    let countryExemptPe : ForeignCountryIncome := {
      countryCode := "FR", isForeignPe := true, dttMethod := .exemptionMethod,
      isEuEeaRoPeScenario := false, hasEeaInfoExchange := false,
      hasForeignPaymentProof := true, foreignTaxableProfitBani := 5000000,
      foreignTaxPaidBani := 1250000 }
    let rDE := computeCountryForeignTaxCredit countryHighTax
    let rBG := computeCountryForeignTaxCredit countryLowTax
    let rFR := computeCountryForeignTaxCredit countryExemptPe
    let pe1 : RoPeInput := {
      peId := 1, attributableRevenueBani := 12000000, attributableExpensesBani := 7000000,
      armLengthTransferAdjBani := 1000000, preRegistrationWhtPaidBani := 100000,
      activityMonthsInRo := 8, dttPeThresholdMonths := none }
    rDE.ordinaryCreditCapBani = 1600000 ∧ rDE.allowedCreditBani = 1600000 ∧
    rDE.excessUnrelievedTaxBani = 900000 ∧ rDE.excessCarryforwardBani = 0 ∧
    rBG.allowedCreditBani = 1000000 ∧
    computeTotalForeignTaxCredit [countryHighTax, countryLowTax] 5000000 = 2600000 ∧
    rFR.exemptForeignPeProfitBani = 5000000 ∧ rFR.allowedCreditBani = 0 ∧
    peDurationExceeded pe1 = true ∧
    singlePeFiscalResultBani pe1 = 6000000 ∧
    singlePeNetCitDueBani pe1 = 860000 ∧
    art38TaxableInRomania .roRealEstateTransferOrRental = true ∧
    art38TaxableInRomania (.roShareSale true true true) = false ∧
    art38TaxableInRomania (.roShareSale false true true) = true := by
  decide +kernel

/-- Test 4 (`Art. 22` Reinvested Profit CIT exemption, 5% legal reserve deduction, retention & 2026 accel dep). -/
theorem test_art22_reinvested_profit_and_retention :
    let inp : ReinvestedProfitInput := {
      assetKind := .techEquipmentSubgroup21, isNewAsset := true,
      isPutIntoOperation := true, usedForEconomicActivity := true,
      assetValueBani := 10000000, cumulativeGrossAccountingProfitBani := 20000000,
      priorQuarterExemptedProfitBani := 0, cumulativeCitDueBeforeExemptionBani := 3000000,
      yearEndAccountingProfitBani := 18000000, paidInShareCapitalBani := 100000000,
      existingLegalReserveBani := 0, fiscalYearStart := 2026 }
    let r := computeArt22Exemption inp
    let clawEarly := evaluateArt22RetentionClawback 144 48 .none 1600000  -- 12yr life -> cap 60mo, held 48mo -> clawback!
    let clawOk := evaluateArt22RetentionClawback 144 60 .none 1600000     -- held 60mo -> no clawback!
    let clawShort := evaluateArt22RetentionClawback 48 24 .none 1600000   -- 4yr life -> half = 24mo -> no clawback!
    r.eligibleAsset = true ∧
    r.eligibleReinvestedProfitBani = 10000000 ∧
    r.citExemptionBani = 1600000 ∧
    r.netCitDueAfterExemptionBani = 1400000 ∧
    r.legalReservePortionBani = 500000 ∧
    r.taxExemptReserveTransferBani = 9500000 ∧
    isEligibleAssetKindArt22 .softwareUsageLicense = true ∧
    isEligibleAssetKindArt22 .generalPatentOrNonSoftwareLicense = false ∧
    art22AcceleratedDepAllowed .techEquipmentSubgroup21 2026 = true ∧
    art22AcceleratedDepAllowed .techEquipmentSubgroup21 2025 = false ∧
    clawEarly.requiredMonths = 60 ∧ clawEarly.triggersClawback = true ∧ clawEarly.clawbackCitBani = 1600000 ∧
    clawOk.triggersClawback = false ∧ clawShort.requiredMonths = 24 ∧ clawShort.triggersClawback = false := by
  decide +kernel

/-- Test 5 (`Art. 11(4)` Transfer Pricing affiliation, IQR median adjustment & corresponding adjustment). -/
theorem test_transfer_pricing_iqr_and_corresponding :
    let bench : IqrBenchmark := {
      q1Bani := 100000, medianBani := 120000, q3Bani := 140000,
      ordered := by omega }
    let sellerUnder : TpAdjustmentInput := {
      relation := .legalEntityAndLegalEntity 2500 false, method := .cup,
      testedPriceBani := 80000, benchmark := bench,
      taxpayerProvidedTpFile := true, isSellerSide := true,
      counterpartyIsRoResident := true, hasDttCorrespondingAdj := false }
    let buyerInRange : TpAdjustmentInput := {
      relation := .commonOwnerTwoLegalEntities 3000 5000 false false, method := .tnmm,
      testedPriceBani := 130000, benchmark := bench,
      taxpayerProvidedTpFile := true, isSellerSide := false,
      counterpartyIsRoResident := true, hasDttCorrespondingAdj := false }
    let nonAffil : TpAdjustmentInput := {
      relation := .legalEntityAndLegalEntity 2499 false, method := .cup,
      testedPriceBani := 50000, benchmark := bench,
      taxpayerProvidedTpFile := true, isSellerSide := true,
      counterpartyIsRoResident := true, hasDttCorrespondingAdj := false }
    let r1 := computeTransferPricingAdjustment sellerUnder
    let r2 := computeTransferPricingAdjustment buyerInRange
    let r3 := computeTransferPricingAdjustment nonAffil
    r1.action = .adjustedToMedian ∧ r1.adjustedPriceBani = 120000 ∧
    r1.primaryTaxBaseAdjBani = 40000 ∧ r1.correspondingCounterpartyAdjBani = -40000 ∧
    r1.economicDoubleTaxationRisk = false ∧
    r2.action = .compliantInIqr ∧ r2.primaryTaxBaseAdjBani = 0 ∧
    r3.action = .notAffiliated ∧ r3.primaryTaxBaseAdjBani = 0 ∧
    isAffiliatedArt7Pct26 (.individuals false 3) = true ∧
    isAffiliatedArt7Pct26 (.individuals false 4) = false := by
  decide +kernel

/-- Test 6 (Pillar 2 `Legea 431/2023` Scope, SBIE 2026 transitional 9.4%/7.4%, 15% ETR,
    QDMTT -> IIR -> UTPR 50/50 allocation, CbCR Safe Harbour 15/16/17%, and 15/18-month deadlines). -/
theorem test_pillar2_scope_sbie_waterfall_and_deadlines :
    let prior4 : List PriorFyRevenueEur := [
      { fiscalYear := 2022, consolidatedRevenueEur := 760000000, fyDays := 365, fyDaysPos := by omega },
      { fiscalYear := 2023, consolidatedRevenueEur := 710000000, fyDays := 365, fyDaysPos := by omega },
      { fiscalYear := 2024, consolidatedRevenueEur := 750000000, fyDays := 365, fyDaysPos := by omega },
      { fiscalYear := 2025, consolidatedRevenueEur := 690000000, fyDays := 365, fyDaysPos := by omega }
    ]
    let prior4Fail : List PriorFyRevenueEur := [
      { fiscalYear := 2022, consolidatedRevenueEur := 760000000, fyDays := 365, fyDaysPos := by omega },
      { fiscalYear := 2023, consolidatedRevenueEur := 710000000, fyDays := 365, fyDaysPos := by omega },
      { fiscalYear := 2024, consolidatedRevenueEur := 749999999, fyDays := 365, fyDaysPos := by omega },
      { fiscalYear := 2025, consolidatedRevenueEur := 690000000, fyDays := 365, fyDaysPos := by omega }
    ]
    let noDm : Pillar2DeMinimisInput := {
      electDeMinimis := false, isStatelessOrInvestmentEntity := false,
      activeYearsCount := 3, sumQualifyingRevenueEur := 90000000,
      sumQualifyingIncomeOrLossEur := 30000000 }
    let noCbcr : TransitionalCbcrInput := {
      electCbcrSafeHarbour := false, hasQualifiedCbcrReport := false,
      fyStartDay := ymd 2026 1 1, fyEndDay := ymd 2026 12 31,
      fyStartYear := 2026, sbieScheduleYear := 2026,
      failedOnceOutAlwaysOut := false, isExcludedFromCbcr := false,
      cbcrTotalRevenueEur := 30000000, cbcrProfitBeforeTaxEur := 10000000,
      simplifiedCoveredTaxesEur := 1000000, eligiblePayrollEur := 10000000,
      eligibleTangibleAssetsEur := 20000000 }
    -- FY 2026: income 10M, taxes 1M (ETR = 10%, top-up = 5%), payroll 10M (@9.4%=940k), assets 20M (@7.4%=1.48M)
    -- SBIE = 2,420,000 -> excessProfit = 7,580,000 -> grossTopUp = 5% * 7,580,000 = 379,000 EUR
    -- Case A: No QDMTT, parent IIR inclusion 60% -> IIR = 227,400, UTPR residual = 151,600
    -- RO has 25% of UTPR employees (100/400) & 50% of UTPR assets (50M/100M) -> UTPR pct = 37.5% -> RO UTPR = 56,850
    let p2NoQdmtt : Pillar2JurisdictionInput := {
      sbieScheduleYear := 2026, electOutOfSbie := false,
      netQualifyingIncomeEur := 10000000, adjustedCoveredTaxesEur := 1000000,
      eligiblePayrollEur := 10000000, eligibleTangibleAssetsEur := 20000000,
      additionalTopUpArt33Eur := 0, deMinimis := noDm, cbcrSafeHarbour := noCbcr,
      jurisdictionHasQdmtt := false, qdmttSafeHarbourApplies := false,
      parentAppliesQualifiedIir := true, parentInclusionRatio := (6 : Rat) / 10,
      intermediateParentIirOffsetEur := 0,
      roUtprEmployees := 100, totalUtprEmployees := 400,
      roUtprTangibleAssetsEur := 50000000, totalUtprTangibleAssetsEur := 100000000,
      utprArt16_8Zeroed := false }
    let wA := computePillar2Waterfall p2NoQdmtt
    -- Case B: CbCR Safe Harbour 2025 (16% simplified ETR passes!)
    let cbcr2025Pass : TransitionalCbcrInput := {
      electCbcrSafeHarbour := true, hasQualifiedCbcrReport := true,
      fyStartDay := ymd 2025 1 1, fyEndDay := ymd 2025 12 31,
      fyStartYear := 2025, sbieScheduleYear := 2025,
      failedOnceOutAlwaysOut := false, isExcludedFromCbcr := false,
      cbcrTotalRevenueEur := 30000000, cbcrProfitBeforeTaxEur := 10000000,
      simplifiedCoveredTaxesEur := 1600000, eligiblePayrollEur := 1000000,
      eligibleTangibleAssetsEur := 1000000 }
    inPillar2Scope prior4 false = true ∧
    inPillar2Scope prior4Fail false = false ∧
    wA.etr = (1 : Rat) / 10 ∧
    wA.topUpPctVal = (5 : Rat) / 100 ∧
    wA.sbieEur = 2420000 ∧
    wA.excessProfitEur = 7580000 ∧
    wA.grossTopUpEur = 379000 ∧
    wA.iirDueEur = 227400 ∧
    wA.residualForUtprEur = 151600 ∧
    wA.roUtprAllocationPct = (3 : Rat) / 8 ∧
    wA.roUtprDueEur = 56850 ∧
    qualifiesTransitionalCbcrSafeHarbour cbcr2025Pass = true ∧
    cbcrTransitionalRate 2024 = (15 : Rat) / 100 ∧
    cbcrTransitionalRate 2025 = (16 : Rat) / 100 ∧
    cbcrTransitionalRate 2026 = (17 : Rat) / 100 ∧
    pillar2DeadlineDay 2024 12 true = ymd 2026 6 30 ∧
    pillar2DeadlineDay 2025 12 false = ymd 2027 3 31 ∧
    qualifiesPillar2InitialPhaseExclusion 1 6 50000000 = true ∧
    qualifiesPillar2InitialPhaseExclusion 1 7 50000000 = false := by
  decide +kernel

end RoFiscal.L2.CitIntlPillar2_SpecA
