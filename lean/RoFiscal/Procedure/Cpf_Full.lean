-- ABOUTME: Canonical Gold engine for Legea nr. 207/2015 (Codul de procedura fiscala, consolidated 2026-08-08) in Core Lean 4.36.0.
-- ABOUTME: Synthesizes CPF_Full_SpecA and CPF_Full_SpecB_Opus resolving all 16 adjudicated divergences with zero struct defaults and 71 SHA-256 article pins.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.BatchCProvenance
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Procedure.Cpf_Full

open RoFiscal.Core
open RoFiscal.Corpus.BatchCProvenance
open RoFiscal.Procedure.CpfBridge

/-!
# Canonical Gold Engine — Lane J (`Cpf_Full`, Ask RoFiscal Engine #23 `cpf_full_procedure`)

Unifies the verified strengths of `CPF_Full_SpecA` and `CPF_Full_SpecB_Opus` while adopting the
verbatim-statute-faithful resolution on ALL 16 adjudicated divergences from `CPF_Full_Equiv`:

1.  **Div 1 (`Art. 92(1), (1^1), (1^2)`)**: 3-way `Art92EntityForm` excluding natural persons + `Legea 239/2025 Art. VII(1)`
    `2026-01-01` start date for `Art. 92(1^2)`, while applying `Art. 92(1^1)`'s insolvency carve-out strictly to `alin. (1)` grounds.
2.  **Div 2 (`Art. 92(7), (8)`)**: Insolvency/bankruptcy/dissolution reactivation requires BOTH taxpayer request
    (`"la cererea acestora"`) and actual filing compliance (`Art. 92(7)` applies exclusively to `alin. (5) lit. a)`).
3.  **Div 3 (`Art. 92(4^1)–(4^3)` & `Legea 239/2025 Art. VII`)**: 1-year dissolution validates the declaration date, checks timely reactivation
    (`reactivatedOn ≤ cutoff`), respects `(4^3)` Trade Register temporary-inactivity expiry + activity resumption, exempts `(4^2)` criminal referrals, and models all legacy pre-`2025-12-18` transitional cohorts (`30d` / `90d` / `1y`).
4.  **Div 4 (`Art. 122(2)` — SpecA off-by-one fixed)**: Advance notice (`30/15` free days) requires
    `evalNextWorkingDayVerdict (noticeCommDay + n + 1) ≤ startDay`, accepting `2026-03-18` for a `2026-03-02` notice.
5.  **Div 5 (`Art. 126(2)` & `Arts. 121^1, 127(5), 130, 131, 133`)**: Rejects inverted inspection dates (`evalDay < startDay`)
    explicitly via `Option` while exporting all inspection lifecycle rules (`121^1, 122, 126, 127, 130, 131, 133, 148–149`).
6.  **Div 6 (`Art. 186(4)` exact 50% gap)**: Blocks with `.blocked (.disputed 1864050)` when an insufficient guarantee
    equals *exactly* `50%` of overdue debt (`2 * guaranteeBani = overdueBani`).
7.  **Div 7 (`Art. 193(13)` month 49 gap & `Art. 193(15)-(16)`)**: Blocks with `.blocked (.disputed 1931349)` for
    49-month asset guarantees, includes prior encumbrances `encumbranceBani`, preserves `.mixedWithAssets` & `Art. 206`.
8.  **Div 8 (`Art. 184(8)` & `Art. 209^1(1)`)**: Rejects `requestedMonths = 0` (`none`), and caps `1 ≤ requestedMonths`
    to `some (min cap requestedMonths)`.
9.  **Div 9 (`Art. 199(3)-(4)` & `Art. 209^9(3)-(4)` — SpecA over-exemption fixed)**: Revocation `5%` penalty carves out
    strictly the `art181PrincipalBani` slice (`max 0 (remainingBani - min remainingBani art181PrincipalBani)`).
10. **Div 10 (`Art. 200(1)` & `Art. 209^10(1)-(2)`)**: Structured loss causes covering verbatim `Art. 194(1)`,
    `Art. 195(10)`, `Art. 200(2)`, `Art. 209^4(1)` AND `Art. 209^10(2)`, plus full date-aware `OUG 20/2023`,
    `Legea 239/2025`, and `Legea 170/2026` regime transitions.
11. **Div 11 (`Art. 209^1(7^1)` — SpecA all-or-nothing bug fixed)**: Debt exceeding simplified ceiling (`100k/400k lei`)
    is granted *"în limita acestor sume"* (`min overdueBani certifiedPublicReceivablesBani`) when backed by certified
    undisputed public receivables.
12. **Div 12 (`Art. 209^1(2)` & `(8)(f)` — SpecA association omission fixed)**: 12-month incorporation seniority is enforced
    via exact calendar dates on BOTH legal persons AND unincorporated associations.
13. **Div 13 (`Art. 165(1)–(8)`)**: Complete 7-context extinguishment waterfall (`standardCentral`, `localPropertyOwner`,
    `reschedulingBeneficiary`, `deferralBeneficiary`, `insolvency`, `preventiveRestructuring`, `subsidyPeriodPriority`)
    + `stateAidRecovery` super-priority + `Art. 165(2)` fee exemption + `Art. 165(1),(8)` taxpayer choice + `futureDue` on request.
14. **Div 14 (`Art. 230^1` & `Arts. 220, 227, 236, 238, 258, 261`)**: Full `Art. 230^1` mediation state machine +
    `Art. 220(1)` pending-refund block, `Art. 227(1)` 150% cap, `Art. 236(2)/(10)/(14)`, `Art. 238(7)`, `Art. 258(1)`, `Art. 261(1)`.
15. **Div 15 (`Art. 235(1),(9)`)**: Requires strictly positive contested unpaid debt (`0 < contestedUnpaidBani`) AND
    exact 6-month calendar validity (`issuedOn.isValid ∧ addMonthsClamped issuedOn 6 ≤ validUntil`).
16. **Div 16 (`Art. 270(1),(4)` & `Art. 278(2),(5)` — SpecB invalid-date & pre-comm bugs fixed)**: Rejects invalid civil
    dates and pre-communication appeal filings, guards all holiday-dependent deadlines in `Verdict`, exposes exact `Rat`
    `Art. 278(2)` deposits, full `Art. 278(5)` lapse, and `Arts. 276, 277, 279, 281`.

**Zero fact-asserting defaults**: NO input structure carries `:=` default field values.
-/

/-! ## 0. Cryptographic Provenance (71 Pinned CPF Articles) & Statutory Calendar Primitives -/

/-- Exact raw HTML SHA-256 of `Legea nr. 207/2015` pinned in `RoFiscal.Corpus.BatchCProvenance`. -/
def cpfBatchCRawSha256 : Nat :=
  0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff

/-- Exact key-extract SHA-256 of `Legea nr. 207/2015` pinned in `RoFiscal.Corpus.BatchCProvenance`. -/
def cpfBatchCKeyExtractSha256 : Nat :=
  0xa21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d

/-- Latest consolidated amendment date of `Legea nr. 207/2015` (`Legea nr. 170/2026`, MO 648/05.08.2026): `2026-08-08`. -/
def cpfConsolidatedDay : Day := ymd 2026 8 8

/-- Effective date of `OG nr. 31/2022` (MO 857/31.08.2022): `Art. 209^1(6)(g)` authorization-maintenance bar. -/
def og31_2022_effDay : Day := ymd 2022 9 3

/-- Effective date of `OUG nr. 20/2023` (MO 290/06.04.2023). -/
def oug20_2023_effDay : Day := ymd 2023 4 6

/-- Effective date of `Legea nr. 239/2025` Art. I pts. 3-6, 12-13 (MO 1160/15.12.2025). -/
def law239_2025_effDay : Day := ymd 2025 12 18

/-- Start date for `Art. 92(1^2)` inactivity declarations per `Legea nr. 239/2025 Art. VII(1)`: `2026-01-01`. -/
def law239_2025_art92_1_2_effDay : Day := ymd 2026 1 1

/-- Effective date of `Legea nr. 239/2025` simplified-rescheduling ceilings, `Art. 209^1(6^1)`, & 60-day payment window. -/
def law239_2025_simplifiedEffDay : Day := ymd 2026 1 14

/-- Effective date of `Legea nr. 170/2026` (MO 648/05.08.2026): `Art. 209^1(8)(g)` insolvency-prevention bar. -/
def law170_2026_effDay : Day := ymd 2026 8 8

/-- First day of `Art. 92(1) lit. h), (3^1)` and of `Art. 92(6)` with `lit. h)` in it: publication of `OUG nr. 54/2026`
    (`art. 12 pct. 3-5`; `art. 69 alin. (5)` postpones only `pct. 1 and 2`). -/
def noEInvoiceSentGroundFirstDay : Day := ymd 2026 12 19

/-- Provenance record pinning a consolidated CPF article (`batch_c_laws.json`, 2026-08-08). -/
structure CpfArticlePin where
  art : String
  domId : String
  textSha : Nat
deriving DecidableEq, Repr

/-- Exact SHA-256 provenance pins for all 72 CPF articles formalized across `Cpf_Full`. -/
def cpfArticlePins : List CpfArticlePin := [
  { art := "75", domId := "id_artA769", textSha := 0xefae75c3e0f3dfff614bcad839e7b4c28efd751f798795e8891363aab2ce4325 },
  { art := "92", domId := "id_artA910", textSha := 0x7bb4a00feb3d7b0d7858e4dec9d31b6e7d704708e0a7c904b00a7cd17a77e731 },
  { art := "107", domId := "id_artA1081", textSha := 0x6a9f707ae781de6cac8b55192e16254c605bee3a720907ab88e19ae76591d79f },
  { art := "117", domId := "id_artA1182", textSha := 0x07c2b72b4cbc364d6de68b14f1734ffbd798bdf395dee1e51794d4de15f486c6 },
  { art := "118", domId := "id_artA1187", textSha := 0xb5af330dd810f45a926f7b458adcbcb7739d5501e1d66768ca5425fa689dd568 },
  { art := "121^1", domId := "id_artA4634545", textSha := 0x35ff4c704f31452b77d4f899b3d793772c253afa9a4ec7abed364e30914bd8d1 },
  { art := "122", domId := "id_artA1216", textSha := 0x754a528296200fa0d577cd3b2abaddda63065c2cc6b68ff20493ab510b2d9f5d },
  { art := "123", domId := "id_artA1237", textSha := 0x17b4ad2641efb53f946d6ed4c64f310d3f5ce94a35e88657a6abecc2e9ee93f5 },
  { art := "126", domId := "id_artA1256", textSha := 0xf034a169ed14f51e39b296eb150c7df7663ceffe69147093552fe2f1c0d58304 },
  { art := "127", domId := "id_artA1265", textSha := 0x58fb3d5b3b3844f6b4722d6ae2c2c1f0e35aaa0132e283938b19a840de008a9e },
  { art := "128", domId := "id_artA1285", textSha := 0xce96b4f685e573622477b0424775da9a32f8efd150a84c04fa4c7d73c54070ec },
  { art := "129", domId := "id_artA1292", textSha := 0x60a3acb72f22472e135730cbfd99162236681b92e4581f48a6e15aa105ae3d11 },
  { art := "130", domId := "id_artA1299", textSha := 0x84d99ac637bd28572535d06b91225249eb50c1161b64f6440ca63892d7488be0 },
  { art := "131", domId := "id_artA1307", textSha := 0x3668881696e9e2c9ee4b79d9d4d1afff5969d427064fcf464c267fa47ccbef98 },
  { art := "133", domId := "id_artA1325", textSha := 0xb09c4f6ad928cc47b5bef17a82e7fc6541df3a740054e5814e0d9cc47e05a95f },
  { art := "148", domId := "id_artA1469", textSha := 0x2e3ddaa6a104442b8a6d24bed0c039fefe48c404260d22fce804be63f1a6f8b3 },
  { art := "148^1", domId := "id_artA8941580", textSha := 0xd5973e9dfe5d6059e8bc3f6eac962aca477dd7c380086a2c8cea6c1f3d5747fe },
  { art := "149", domId := "id_artA1474", textSha := 0xa9f38db23c34613745f6010921e83a9409b928e7c76594e4d1da9f97ce584132 },
  { art := "163", domId := "id_artA1604", textSha := 0x1d33062a388279f2385d3f546869e06382e3e5cbecaccdac1885b31b1d8d1911 },
  { art := "165", domId := "id_artA1640", textSha := 0x79111e436cb6ec9158537357b6fa26631b8cea5b275f16ae5e53db782c64da75 },
  { art := "174", domId := "id_artA1766", textSha := 0x3a43086572b32763b07765a54682c01c0a1c49b283094b5d5bcfc428fa1641af },
  { art := "184", domId := "id_artA1846", textSha := 0x8a42119bd212aa599a9ec1691b80c946bbe61b945c39aa13d7725e2bb6176d8a },
  { art := "186", domId := "id_artA1879", textSha := 0x86fedf3f054aa5e4b80c0a891e4ec5a9b43c88f0bee73419609614f81875f727 },
  { art := "187", domId := "id_artA1891", textSha := 0x4f48e8513b67272894fb3a59aa311708dbfb65b89b1e5830c2a24091ea4755f0 },
  { art := "191", domId := "id_artA1913", textSha := 0xffc07b07958b3a8b8a44c0c813b593fe9718bd2fd60f8f332515f5b9a067fc35 },
  { art := "192", domId := "id_artA1922", textSha := 0xf1739d127a46b6aff68b9ee172dead4f5f5e192f442d0829dfd1bf4b55577fa1 },
  { art := "193", domId := "id_artA1934", textSha := 0xcfc50d5acdfb83f3f96b80aa0b524c7b57e0ad9870891937dc287618ef56b1e2 },
  { art := "193^1", domId := "id_artA99998181", textSha := 0x49dbced035c9d5d77c8770505addf3da69e00c45d2e0e467768a6ac6dae8f7d2 },
  { art := "194", domId := "id_artA1974", textSha := 0xa09a4b011849b7ce8f7dfa0141fc949351442f7dcda4a74451e884c9a7e770e5 },
  { art := "195", domId := "id_artA1996", textSha := 0x813e39394f32282d8f52a2eb9d348eb23a0e8e2b4849331267a3de0460582d83 },
  { art := "197", domId := "id_artA2026", textSha := 0x8be4bc1b1e075088a926117debc1daf2500138f8313eb6acf93c3c973ddb65ec },
  { art := "198", domId := "id_artA2034", textSha := 0x89e89a7427aa4f36e489e8458922a326613b59facbc1c8ad21eb32ff92176b0a },
  { art := "199", domId := "id_artA2042", textSha := 0x5bbbfb52589c37330de61c0fdd2f827b125ce97aed1d8974d11a8c58008b63ad },
  { art := "200", domId := "id_artA99998215", textSha := 0xa120f08dfb3047e0d0791c8e41f7b6f6b22eb9e681172208bfc6c043427b55c9 },
  { art := "201", domId := "id_artA2053", textSha := 0xf7c1aa73a2e2f945ed936bf1cb5d18c2e76ec451bf999d409aacaa1e5f16de8f },
  { art := "205", domId := "id_artA2080", textSha := 0xdddb8e5667ed9c0811e7fedadc0cc2c251571478f1f19175aa9580b465a5dcac },
  { art := "206", domId := "id_artA2085", textSha := 0x5b77ba1e072adec685cb880bc9f29367a9590433a0cc7d767f1244fbaf3d51ad },
  { art := "208", domId := "id_artA2113", textSha := 0xb5226685bc2112a8c63b85a80871bb9e71b045224b3880db3cf6bbf21247bac8 },
  { art := "209^1", domId := "id_artA77121395", textSha := 0x067e3274fe36f250960ac0ec18873d8790860b3535f1ed35fca3f0ca5b494c47 },
  { art := "209^3", domId := "id_artA41143337", textSha := 0xf143d947eaa615301e4b13832951d71b3d724533c250270c85d68cdb5c995a73 },
  { art := "209^4", domId := "id_artA36155660", textSha := 0x64d800035dbb329caf19b325d63c0d1dbd24ab82f24f6704c5e4ff2e6b46cbde },
  { art := "209^5", domId := "id_artA97952106", textSha := 0x7088e6374846e7c8067dd32f115d803befd4d1856ed74c61d047b232c3be849a },
  { art := "209^7", domId := "id_artA7574979", textSha := 0xe3307ca329d24b0e164af5e1d5a63594375db283e0a251bed59b413aa243b573 },
  { art := "209^8", domId := "id_artA21711814", textSha := 0x10cf9852336342dce97d09d7fb60396dbf0aea20d38b8648c8378fe900a5bca9 },
  { art := "209^9", domId := "id_artA56337549", textSha := 0x83972df29e143f17749a372eab8f45673615020a12c6a94de344de224239c599 },
  { art := "209^10", domId := "id_artA96457201", textSha := 0x002cce81bd09b2e76d25bba1afe3c1d31b330fe374b7f7436eb82f2b123419fe },
  { art := "209^11", domId := "id_artA50311920", textSha := 0x10fba083b96956029a4e6b96767a77ecc6f63438d425b511a4f56cdaa503c2d7 },
  { art := "220", domId := "id_artA2220", textSha := 0x446deb5a713e0e3078526cb79d8aa1456887aff713a0c4ad6d87a4f66e95685d },
  { art := "226", domId := "id_artA2295", textSha := 0x63384eea85297bd86703a36f46e2bedd72c1accd65c62a6c9a3db1addf56d16a },
  { art := "227", domId := "id_artA2311", textSha := 0xb81365f67214e83e7948cadcf93418b0e55e00b7432b31fa8c009da16cf0fae6 },
  { art := "230", domId := "id_artA2337", textSha := 0xf4f7e0adebbfab3d6d5c28555faa2e7efa1102517e5f2dfa3b8cd4f9a5410daf },
  { art := "230^1", domId := "id_artA2454462", textSha := 0xf2cfaa05ad34a66600443939e584b5cc6303900f05a490ee15cfdcc8aa494c01 },
  { art := "233", domId := "id_artA2357", textSha := 0x95997fe5a2916663e3a837d5d33ca57d61a2ee82da8028bfb22ee5b022920681 },
  { art := "234", domId := "id_artA2377", textSha := 0x2387d60326e4cb943722e8488029a8dfe74847cff8da4ae24fb9f46b0a306226 },
  { art := "235", domId := "id_artA2388", textSha := 0xea530d092f9c4aa924c240f28f4c8b8321cdc809d28b1056b5948bdaaad6b655 },
  { art := "236", domId := "id_artA2409", textSha := 0xb614d37959f0e9d9c5cfc71aca9fedbe3c58fb4c84ea2a0e862b4c7cc9adb503 },
  { art := "238", domId := "id_artA2446", textSha := 0x91bc8f94b81ffbe39b9a06674f421d91dad79020d69f981b08f2f3c68ec82488 },
  { art := "242", domId := "id_artA2504", textSha := 0x15ec78c79445cc7c7744ce306de856b2e6bbcb44a10d271cfea901ab89230696 },
  { art := "258", domId := "id_artA2717", textSha := 0x74c5c855c2d4b609d6eda7ff60c0348ea710b6f18ee5ff4f9b8119bc53dbe11d },
  { art := "260", domId := "id_artA2745", textSha := 0x6ccb23f7f5cb04116501b52f4fbd8d1a9980d1573ed5ed10f0f82db5b8e189fc },
  { art := "261", domId := "id_artA2752", textSha := 0xf636820784e50e7234c0d35860c9cb1e3f5bbdf54c8ff8c07c4c992c52d91fa7 },
  { art := "268", domId := "id_artA2842", textSha := 0x1defef89e4a040e9f9fb84ee8a854852ead01204234d17de1114031f6f1db40d },
  { art := "269", domId := "id_artA2851", textSha := 0xaaa120489ce1edfa8e015ba3514bc8e1de9cec0fa6878c22e7317d659fcd58db },
  { art := "270", domId := "id_artA2863", textSha := 0xc393d844f9a4f20a7406f3e025b3cc9dba5ba9f7b8fd848aa0076e9f242c8706 },
  { art := "272", domId := "id_artA47784533", textSha := 0x90365210d5c39ff12f1f7cd4f3f5c4952ea368b1ae557437c4405bb4eba0c36a },
  { art := "276", domId := "id_artA2946", textSha := 0xb626b7e3a53dd27fc3e05ec3b52aab83cc266fcebff013fb9b1f8be6141d9332 },
  { art := "277", domId := "id_artA2958", textSha := 0xa5015669b2029885053b00a98639e6ffe05fb36aec2e42c5797d59c9d31bbb3c },
  { art := "278", domId := "id_artA2967", textSha := 0x89ea526b38ca9f261deac84cf4237789fce3923a80641c372473b519b316dcd1 },
  { art := "279", domId := "id_artA2982", textSha := 0x0f7bfac753f7839ec20d0efc0204989d43acb6048610628e2c47a63ec35a83e1 },
  { art := "280", domId := "id_artA2992", textSha := 0x340b2e29e186010278202ea7fafaa61440e9a1668c3d2cac5345a3dc6273dcd2 },
  { art := "281", domId := "id_artA2997", textSha := 0xf814d59a8f7d7c109ac8585c3d72bfedb0f34ec792429d57111c5c4e49ce1a87 },
  { art := "281^1", domId := "id_artA46252788", textSha := 0x2f3e2957d6b9c4bfaa47699d7172363b6ef2bde2078bdd94648cf5d81c8adaab }
]

/-- Look up a pinned CPF article SHA-256 by designation string (e.g., `"92"`, `"209^1"`). -/
def findCpfArticleSha (art : String) : Option Nat :=
  (cpfArticlePins.find? (fun p => p.art == art)).map (·.textSha)

/-- Explicit statutory gap blocker (`Art. 186(4)`): lit. b) covers `< 50%` and lit. c) covers `> 50%`,
    leaving an insufficient guarantee equal to exactly `50%` of overdue obligations unlisted. -/
def gapArt186_4ExactlyHalf : Blocker := .disputed 1864050

/-- Explicit statutory gap blocker (`Art. 193(13)`): lit. c) covers `37–48` months and lit. d) covers
    `> 49` months, leaving a 49-month asset-backed rescheduling with no listed surcharge tier. -/
def gapArt193_13Month49 : Blocker := .disputed 1931349

/-- Out-of-scope blocker for invalid civil calendar dates (e.g., `2026-02-30`). -/
def blockerInvalidCivilDate : Blocker := .outOfScope 75001

/-- Out-of-scope blocker for inverted chronological intervals (`evalDay < startDay`). -/
def blockerInvertedInterval : Blocker := .outOfScope 126001

/-- Missing-fact blocker (`Legea 239/2025 Art. VII(3)-(6)`): pre-`2025-12-18` inactive entities require
    both unpaid fiscal obligations and other enforceable budget claims status to select the legacy cohort. -/
def blockerMissingArt92TransitionalDebtStatus : Blocker := .missing [.transitionalAct 23907]

/-- Missing-fact blocker (`Art. 92(4^1)` / `Legea 239/2025 Arts. VII(3)-(4),(6), VIII`):
    companies governed by `Legea nr. 31/1990` follow the ONRC registrar list route (`Art. VIII`) rather than
    an ANAF direct dissolution petition; omitting company status blocks once dissolution is triggered. -/
def blockerMissingArt92CompanyRoute : Blocker := .missing [.transitionalAct 23908]

/-- Missing-fact blocker (`Art. 92(4^3)` / `Legea 239/2025 Art. VII(5)`): past ONRC temporary-inactivity expiry,
    dissolution depends on whether the taxpayer resumed activity by the evaluation/filing day. -/
def blockerMissingArt92ResumptionStatus : Blocker := .missing [.transitionalAct 92043]

/-- Statutory gap blocker (`Legea 239/2025 Art. VII`): debt-free entities declared inactive `< 1` year before
    `2025-12-18` are omitted from Art. VII(2) (post-entry), (3) (>3y), (4) (1-3y), and (6) (with unpaid debt). -/
def gapLaw239ArtVII_Under1YrNoDebt : Blocker := .disputed 2390701

/-- Statutory gap blocker (`Legea 239/2025 Art. VII(2),(6)`): `Art. VII(2)` covers declarations strictly after
    `2025-12-18` and `Art. VII(6)` covers declarations strictly before `2025-12-18`, leaving exact entry day
    `2025-12-18` unassigned by the transitional text. -/
def gapLaw239ArtVII_EntryDayBoundary : Blocker := .disputed 2390702

/-- Missing-fact blocker (`Art. 149(2)`): timely documents that do not confirm differences require explicit
    completeness/accuracy evidence before clearing an assessment or compliance measure. -/
def blockerMissingArt149DocCompleteness : Blocker := .missing [.historicalText 149 2]

/-- Conflict blocker (`Art. 165(1),(3)`): two or more eligible obligations share identical priority tier and age
    with insufficient budget to extinguish all of them and no taxpayer designation resolving the tie. -/
def blockerAmbiguousArt165EqualAgeTie : Blocker := .conflict 16501 16503

/-- Out-of-scope blocker (`Art. 165(8)`): individual obligation-ID choice is restricted to existing
    tax-inspection assessments and fines (`Art. 165(8)`), rejecting self-declared or absent IDs (**R03 & S05**). -/
def blockerInvalidArt165_8Designation : Blocker := .outOfScope 16508

/-- Out-of-scope blocker (`Art. 165(1)`): taxpayer tax-type designation (`byTaxTypeArt165_1`) names a tax type
    not present among the eligible obligations (**S05**). -/
def blockerUnknownArt165DesignationTarget : Blocker := .outOfScope 16509

/-- Out-of-scope blocker (`Art. 163(3)-(6)`): single-account proportional distribution yields fractional bani
    whose rounding methodology is delegated by `Art. 163(6)` to an ANAF President Order (**S03**). -/
def blockerArt163ProportionalRounding : Blocker := .outOfScope 16306

/-- Out-of-scope blocker (`Art. 163(3)-(5)`): an undivided single-account payment distributes proportionally by law
    and cannot carry an ordinary `Art. 165(1)` single-tax-type designation (**S03**). -/
def blockerInvalidSingleAccountDesignation : Blocker := .outOfScope 16305

/-- Missing-fact blocker (`Art. 163(7)`): a separate-account payment over a multi-tax-type ledger must identify
    which tax-type account (via `byTaxTypeArt165_1` or `byInspectionOrFineIdArt165_8`) received the payment (**T04**). -/
def blockerMissingArt163SeparateAccountTaxType : Blocker := .missing [.historicalText 163 7]

/-- Missing-fact blocker (`Art. 230^1(4)-(6)`): timely mediation notification whose completion date is unknown
    cannot permit forced execution once the minimum post-notice window passes, as the 15-day stay runs strictly
    from actual mediation completion. -/
def blockerMissingArt230_1MediationEnd : Blocker := .missing [.historicalText 2301 5]

/-- Out-of-scope blocker (`Art. 209^7(1)`): EU-funds claim-title interest is governed by
    `OUG nr. 66/2011` rather than the CPF `0.02%/0.015%` schedule. -/
def blockerExternalRegimeOug66_2011 : Blocker := .outOfScope 662011

/-- Out-of-scope blocker (`Arts. 197(5), 209^7(5)`): non-EU budget claims established by other authorities
    and transmitted for recovery under a specific statutory interest regime follow that specific legislation. -/
def blockerSpecialInterestRegimeArt197_5 : Blocker := .outOfScope 19705

/-- Out-of-scope blocker (`Art. 165`): input ledger contains duplicate `obligationId` values,
    making individual-claim lookup and allocation accounting ill-defined (**U04**). -/
def blockerDuplicateArt165ObligationId : Blocker := .outOfScope 16510

/-- Missing-fact blocker (`Art. 193(3)-(4)`): a qualifying `Art. 193(3)` public entity must disclose
    whether it owns eligible assets and their value before guarantee exemption or cap can be determined (**U05**). -/
def blockerMissingArt193_4PublicEntityAssets : Blocker := .missing [.historicalText 193 4]

/-- Out-of-scope blocker (`Art. 209^7(6)`): for debtors in insolvency observation or judicial reorganization,
    accessories follow `Legea nr. 85/2014` rather than the `Art. 209^7(1)` simplified-rescheduling rate (**U06**). -/
def blockerInsolvencyInterestRegimeArt209_7_6 : Blocker := .outOfScope 209706

/-! ### Statutory Calendar & Verdict Helpers (CPF Art. 75 + CPC Art. 181 + CPF Art. 205) -/

/-- Civil calendar date of `Legea nr. 239/2025` entry into force (`2025-12-18`). -/
def law239_2025_effCivilDate : Core.Date := ⟨2025, 12, 18⟩

def vmap (f : α → β) : Verdict α → Verdict β := Core.Verdict.map f

/-- `CPC Art. 181(1) pct. 3`: adds signed `k` months to a civil date, clamping to `daysInMonth y' m'`. -/
def addMonthsClamped (c : Core.Date) (k : Int) : Day :=
  let idx : Int := c.year * 12 + ((c.month : Int) - 1) + k
  let y' : Int := idx / 12
  let m' : Nat := (idx % 12).toNat + 1
  let maxD := daysInMonth y' m'
  ymd y' m' (if c.day ≤ maxD then c.day else maxD)

/-- `CPF Art. 75` + `CPC Art. 181(1) pct. 2 & (2)`: free-day deadline (`commDay + freeDays + 1`),
    rolled forward past weekends & Romanian statutory public holidays. -/
def cpcFreeDaysDeadline (commDay : Day) (freeDays : Nat) (holidays : List Day) : Day :=
  nextWorkingDay (commDay + (freeDays : Int) + 1) holidays

-- Holiday-table-guarded `Verdict` variant of `cpcFreeDaysDeadline` (`[2025-01-01, 2032-12-31]`),
-- owned by `RoFiscal.Procedure.CpfBridge`.
export RoFiscal.Procedure.CpfBridge (cpcFreeDaysDeadlineVerdict)

/-- Holiday-table-guarded `Verdict` month-based deadline (`CPC Art. 181(1) pct. 3 & (2)`),
    rejecting invalid civil dates explicitly with `blockerInvalidCivilDate`. -/
def cpcMonthsDeadlineVerdict (comm : Core.Date) (months : Nat) : Verdict Day :=
  if !comm.isValid then .blocked blockerInvalidCivilDate
  else if comm.serial < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else evalNextWorkingDayVerdict (addMonthsClamped comm (months : Int))

/-- `CPF Art. 205(1)-(2)` calendar-day deadline (special rule for Title VII Ch. IV & IV^1 rescheduling):
    expires at 24:00 of `startDay + days`, rolled forward past non-working days. -/
def cpfArt205CalendarDeadline (startDay : Day) (days : Nat) (holidays : List Day) : Day :=
  nextWorkingDay (startDay + (days : Int)) holidays

/-- Holiday-table-guarded `Verdict` variant of `cpfArt205CalendarDeadline`. A start day before `2025-01-01` answers
    `beforeCoverage 2025-01-01` even when the deadline falls later. -/
def evalCpfArt205CalendarDeadlineVerdict (startDay : Day) (days : Nat) : Verdict Day :=
  if startDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else evalNextWorkingDayVerdict (startDay + (days : Int))

-- Working-day stepper owned by `RoFiscal.Procedure.CpfBridge`.
export RoFiscal.Procedure.CpfBridge (addWorkingDays)

/-- Holiday-table-guarded `Verdict` variant of `addWorkingDays` (`[2025-01-01, 2032-12-31]`): a start before
    `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def addWorkingDaysVerdict (d : Day) (workingDays : Nat) : Verdict Day :=
  Procedure.CpfBridge.addWorkingDaysVerdict d workingDays

/-! ## 1. Art. 92 — Fiscal Inactivity, Reactivation & 1-Year Dissolution (Resolves Div 1, 2, 3) -/

/-- Entity legal form for `Art. 92` scope (`Art. 92(1)` PJ + unincorporated entities; `Art. 92(1^2)` PJ only;
    natural persons are outside Art. 92). -/
inductive Art92EntityForm where
  | legalPerson
  | unincorporatedEntity
  | naturalPerson
deriving DecidableEq, Repr

/-- Insolvency / dissolution carve-out status under `Art. 92(1^1)` and `Art. 92(8)`. -/
inductive Art92InsolvencyStatus where
  | activeOrdinary
  | simplifiedInsolvency
  | bankruptcy
  | dissolutionDecided
deriving DecidableEq, Repr

/-- Complete catalog of statutory inactivity grounds (`Art. 92(1) lit. a)-h)` & `Art. 92(1^2) lit. a)-b)`).
    `lit. h)` (`OUG nr. 54/2026 art. 12 pct. 3`): the taxable person issued invoices that it must send through RO
    e-Factura "și nu a transmis nicio factură emisă în/prin sistem în ultimele 3 luni consecutive". -/
inductive InactivityGround where
  | noFilingInSemester            -- Art. 92(1) lit. a)
  | evadesControlFakeDomicile     -- Art. 92(1) lit. b)
  | notOperatingAtDomicile        -- Art. 92(1) lit. c)
  | tradeRegTempInactivity        -- Art. 92(1) lit. d)
  | expiredCompanyDuration        -- Art. 92(1) lit. e)
  | noStatutoryOrgans             -- Art. 92(1) lit. f)
  | expiredRegisteredOfficeTitle  -- Art. 92(1) lit. g)
  | noRoOrTreasuryPaymentAccount  -- Art. 92(1^2) lit. a) (Legea 239/2025)
  | annualFinStatementsOverdue5m  -- Art. 92(1^2) lit. b) (Legea 239/2025)
  | noEInvoiceSentFor3Months      -- Art. 92(1) lit. h) (OUG 54/2026)
deriving DecidableEq, Repr

def InactivityGround.isArt92_1_2 : InactivityGround → Bool
  | .noRoOrTreasuryPaymentAccount => true
  | .annualFinStatementsOverdue5m => true
  | _ => false

/-- Whether a taxpayer can be declared inactive on this ground on `day`: `Art. 92(1^2)` from `2026-01-01`
    (`Legea 239/2025 Art. VII(1)`), `Art. 92(1) lit. h)` from `2026-12-19` (`OUG nr. 54/2026 art. 12 pct. 3`). -/
def InactivityGround.isInForceOn (ground : InactivityGround) (day : Day) : Bool :=
  if ground.isArt92_1_2 then decide (law239_2025_art92_1_2_effDay ≤ day)
  else if ground == .noEInvoiceSentFor3Months then decide (noEInvoiceSentGroundFirstDay ≤ day)
  else true

/-- Statutory pre-declaration cure window in free days: `15` (`lit. a)`), `30` (`lit. f), g)`), `5` (`lit. h)`,
    `Art. 92(3^1)`), `0` otherwise. -/
def inactivityNoticeCureDays : InactivityGround → Nat
  | .noFilingInSemester => 15
  | .noStatutoryOrgans => 30
  | .expiredRegisteredOfficeTitle => 30
  | .noEInvoiceSentFor3Months => 5
  | _ => 0

/-- Whether a declaration of inactivity on this ground is possible on `day` at all: the ground is in force, and for
    `lit. h)` the free days of a notice communicated on the first day of the ground have passed (`Art. 92(3^1)`). -/
def InactivityGround.canBeDeclaredOn (ground : InactivityGround) (day : Day) : Bool :=
  ground.isInForceOn day &&
    (ground != .noEInvoiceSentFor3Months ||
      match cpcFreeDaysDeadlineVerdict noEInvoiceSentGroundFirstDay (inactivityNoticeCureDays ground) with
      | .value lastNoticeDay => decide (lastNoticeDay < day)
      | _ => false)

/-- Fact record for evaluating an `Art. 92` inactivity declaration (zero defaults). -/
structure InactivityDeclarationFacts where
  entityForm : Art92EntityForm
  insolvencyStatus : Art92InsolvencyStatus
  ground : InactivityGround
  groundPresent : Bool
  declarationDay : Day
  noticeCommDay : Option Day
  curedWithinNoticeWindow : Bool
deriving DecidableEq, Repr

/-- Whether the stated ground can lead to a declaration of inactivity at all, before any notice (`Art. 92(1)-(1^2)`).
    Resolves **Div 1 & J01**: excludes natural persons (`Art. 92(1)`), enforces the first possible day of a declaration
    on each ground (`InactivityGround.canBeDeclaredOn`), and applies `Art. 92(1^1)`'s insolvency carve-out strictly to `alin. (1)`. -/
def InactivityDeclarationFacts.hasApplicableGround (f : InactivityDeclarationFacts) : Bool :=
  let formEligible :=
    match f.entityForm with
    | .naturalPerson => false
    | .unincorporatedEntity => !f.ground.isArt92_1_2
    | .legalPerson => true
  let insolvencyCarveOutOk :=
    if f.ground.isArt92_1_2 then true -- Art. 92(1^1) derogates literally from alin. (1) only
    else
      match f.insolvencyStatus with
      | .activeOrdinary => true
      | .simplifiedInsolvency | .bankruptcy | .dissolutionDecided =>
          f.ground == .noFilingInSemester
  f.groundPresent && formEligible && f.ground.canBeDeclaredOn f.declarationDay && insolvencyCarveOutOk

/-- Evaluates whether ANAF may lawfully declare a taxpayer fiscally inactive under consolidated `Art. 92(1)-(3^1)`:
    on an applicable ground (`hasApplicableGround`), after the days of its notice. A notice "referitoare la situația
    respectivă" communicated before the ground was in force starts no days. -/
def canDeclareInactiveVerdict (f : InactivityDeclarationFacts) : Verdict Bool :=
  if !f.hasApplicableGround then .value false
  else
      let cureDays := inactivityNoticeCureDays f.ground
      if cureDays == 0 then .value true
      else
        match f.noticeCommDay with
        | none => .value false
        | some commDay =>
            if f.curedWithinNoticeWindow || !f.ground.isInForceOn commDay then .value false
            else Core.Verdict.map (fun last => decide (last < f.declarationDay))
              (cpcFreeDaysDeadlineVerdict commDay cureDays)

/-- Fact record for evaluating `Art. 92(5)-(8)` fiscal reactivation. `noOtherLitDToGGround` and `noLitHGround` say that
    the taxpayer is in no other situation of `Art. 92(1) lit. d)-g)` and not in that of `lit. h)`. The day of the
    reactivation and `lit. h)` matter only to `Art. 92(6)`; `none` is a fact nobody stated. -/
structure ReactivationFacts where
  insolvencyStatus : Art92InsolvencyStatus
  originalGround : InactivityGround
  requestedByTaxpayer : Bool
  allFilingsFulfilled : Bool
  obligationsAssessedByAnaf : Bool
  overdueTaxBani : Bani
  anafVerifiedDomicileOperation : Bool
  triggeringGroundCured : Bool
  noOtherLitDToGGround : Bool
  reactivationDay : Option Day := none
  noLitHGround : Option Bool := none
deriving DecidableEq, Repr

/-- Evaluates whether a fiscally inactive taxpayer qualifies for reactivation under `Art. 92(5)-(8)`.
    Resolves **Div 2**: `Art. 92(8)` insolvency/bankruptcy/dissolution reactivation requires BOTH
    `requestedByTaxpayer` (`"la cererea acestora"`) and `allFilingsFulfilled` (as `Art. 92(7)` applies
    solely to `alin. (5) lit. a)`).
    `Art. 92(6)` (`OUG nr. 54/2026 art. 12 pct. 5`): a taxpayer inactive under `lit. d)-g)` or `h)` must have left that
    situation and be "în nicio altă situație din cele prevăzute la alin. (1) lit. d)-g) și h)". Before `2026-12-19`
    the paragraph names `lit. d)-g)` only, so for `lit. d)-g)` the rule asks for the day and for `lit. h)` when they
    decide the answer. A declaration on `lit. h)` itself is always later, so there only `lit. h)` is asked.
    `Art. 92(7^1)` still names `lit. d)-g)` only for the grounds of `Art. 92(1^2)`. A reactivation on a day before a
    declaration on the original ground was possible (`InactivityGround.canBeDeclaredOn`) is `.conflict 9201 9206`. -/
def evalCanReactivate (f : ReactivationFacts) : Verdict Bool :=
  if f.reactivationDay.any (!f.originalGround.canBeDeclaredOn ·) then .blocked (.conflict 9201 9206)
  else match f.insolvencyStatus with
  | .simplifiedInsolvency | .bankruptcy | .dissolutionDecided =>
      .value (f.requestedByTaxpayer && f.allFilingsFulfilled)
  | .activeOrdinary =>
      let base5 := (f.allFilingsFulfilled || f.obligationsAssessedByAnaf) && decide (f.overdueTaxBani ≤ 0)
      let base6 := base5 && f.triggeringGroundCured && f.noOtherLitDToGGround
      match f.originalGround with
      | .noFilingInSemester => .value base5
      | .evadesControlFakeDomicile | .notOperatingAtDomicile =>
          .value (base5 && f.anafVerifiedDomicileOperation)
      | .noRoOrTreasuryPaymentAccount | .annualFinStatementsOverdue5m => .value base6
      | .noEInvoiceSentFor3Months =>
          if !base6 then .value false
          else match f.noLitHGround with
            | some noLitH => .value noLitH
            | none => .blocked (.missing [FactKey.inputFact "f_no_lit_h_ground" []])
      | .tradeRegTempInactivity | .expiredCompanyDuration
      | .noStatutoryOrgans | .expiredRegisteredOfficeTitle =>
          if !base6 || f.noLitHGround == some true ||
              f.reactivationDay.any (· < noEInvoiceSentGroundFirstDay) then .value base6
          else if f.noLitHGround == some false && f.reactivationDay.isSome then .value false
          else .blocked (.missing (
            (if f.reactivationDay.isNone then [FactKey.inputFact "f_reactivation_date" []] else []) ++
            (if f.noLitHGround.isNone then [FactKey.inputFact "f_no_lit_h_ground" []] else [])))

/-- `Art. 92(12)`: latest lawful day for ANAF to enter the decision in the public registry (`5` free days). -/
def evalArt92RegisterEntryDeadlineVerdict (decisionCommDay : Day) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict decisionCommDay 5

/-- `Art. 92(13)`: third-party effect day = day immediately following public registry entry.
    An entry before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalArt92ThirdPartyEffectDay (registryEntryDay : Day) : Verdict Day :=
  if registryEntryDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else .value (registryEntryDay + 1)

/-- Activity-resumption status for `Art. 92(4^3)` / `Legea 239/2025 Art. VII(5)` ONRC temporary inactivity
    (**J08 & R08**): resuming activity on or before `evalDay` (even after expiry, prior to filing) prevents dissolution. -/
inductive TempInactivityResumptionStatus where
  | unknown
  | notResumed
  | resumedOn (day : Day)
deriving DecidableEq, Repr

/-- Statutory dissolution route under `Art. 92(4^1)-(4^3)` & `Legea 239/2025 Arts. VII, VIII` (**R02**):
    non-companies trigger an ANAF direct dissolution petition; `Legea nr. 31/1990` companies are transmitted
    on the periodic ANAF list to ONRC for `Art. VIII` publication and registrar dissolution. -/
inductive Art92DissolutionRoute where
  | none
  | anafDirectPetition
  | onrcRegistrarListArtVIII
deriving DecidableEq, Repr

/-- Fact record for `Art. 92(4^1)–(4^3)` and `Legea 239/2025 Arts. VII(2)-(7), VIII` dissolution duty (zero defaults). -/
structure Art92DissolutionFacts where
  declaredInactiveOn : Core.Date
  evalDay : Day
  reactivatedOn : Option Day
  hasCriminalReferral : Bool
  tradeRegTempInactivityExpiry : Option Day
  resumptionStatus : TempInactivityResumptionStatus
  hasUnpaidFiscalObligations : Option Bool
  hasOtherEnforceableBudgetClaims : Option Bool
  isCompanyLaw31 : Option Bool
deriving DecidableEq, Repr

/-- Evaluates the `Art. 92(4^3)` / `Legea 239/2025 Art. VII(5)` temporary-inactivity exception (**J08 & R08**):
    dissolution is triggered strictly after `expDay` only if neither timely reactivated nor activity resumed
    on or before `evalDay`. -/
private def evalTempInactivityDissolution (expDay evalDay : Day)
    (reactivatedOn : Option Day) (resumptionStatus : TempInactivityResumptionStatus) : Verdict Bool :=
  let notTimelyReactivated : Bool :=
    match reactivatedOn with
    | none => true
    | some r => decide (expDay < r)
  if !notTimelyReactivated || evalDay ≤ expDay then .value false
  else
    match resumptionStatus with
    | .resumedOn d => .value (decide (evalDay < d))
    | .notResumed => .value true
    | .unknown => .blocked (.missing [FactKey.inputFact "f_resumption_status" []])

/-- Evaluates whether dissolution is triggered under consolidated `Art. 92(4^1)-(4^3)` and `Legea 239/2025 Art. VII`,
    and routes triggered cases between ANAF direct petition (non-`Legea 31/1990`) vs ONRC registrar list (`Art. VIII`).
    Resolves **Div 3, J02, J08, R01, R02, R06, R07 & R08**:
    - validates `declaredInactiveOn` and short-circuits `evalDay < 2025-12-18` or criminal referral to `.none`;
    - exact entry-day declarations (`declaredInactiveOn == 2025-12-18`) block with `gapLaw239ArtVII_EntryDayBoundary` (**R06**);
    - post-entry declarations (`2025-12-18 < declDay`, `Art. VII(2)`): 1-year cutoff or `(4^3)` ONRC temporary-inactivity
      expiry checking dated `resumptionStatus` (**R08**);
    - legacy pre-entry declarations (`declDay < 2025-12-18`, `Art. VII(3)-(6)`): tests BOTH `hasUnpaidFiscalObligations`
      AND `hasOtherEnforceableBudgetClaims` (**R07**), routing qualifying debtors to ANAF's 1-year filing deadline
      inclusive (`2026-12-18 ≤ evalDay`, **R01**), debt/claim-free `> 3y` to `30` days (`Art. VII(3)`),
      `1–3y` to `90` days (`Art. VII(4)`) or ONRC expiry (`Art. VII(5)`), and `< 1y` to `gapLaw239ArtVII_Under1YrNoDebt`;
    - distinguishes `Legea nr. 31/1990` companies (`.onrcRegistrarListArtVIII`) from non-companies
      (`.anafDirectPetition`), blocking on missing `isCompanyLaw31` once dissolution is triggered (**R02**). -/
def evalArt92DissolutionRouteVerdict (f : Art92DissolutionFacts) : Verdict Art92DissolutionRoute :=
  if f.evalDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else if !f.declaredInactiveOn.isValid then .blocked blockerInvalidCivilDate
  else if f.evalDay < f.declaredInactiveOn.serial || f.evalDay < law239_2025_effDay || f.hasCriminalReferral then
    .value .none
  else
    let declDay : Day := f.declaredInactiveOn.serial
    let evalAfterGraceCutoff (cutoff : Day) : Bool :=
      let notTimelyReactivated : Bool :=
        match f.reactivatedOn with
        | none => true
        | some r => decide (cutoff < r)
      notTimelyReactivated && decide (cutoff < f.evalDay)
    let evalByFilingDeadline (deadline : Day) : Bool :=
      let notTimelyReactivated : Bool :=
        match f.reactivatedOn with
        | none => true
        | some r => decide (deadline < r)
      notTimelyReactivated && decide (deadline ≤ f.evalDay)
    let triggeredVerdict : Verdict Bool :=
      if declDay == law239_2025_effDay then
        .blocked gapLaw239ArtVII_EntryDayBoundary
      else if law239_2025_effDay < declDay then
        match f.tradeRegTempInactivityExpiry with
        | some expDay =>
            evalTempInactivityDissolution expDay f.evalDay f.reactivatedOn f.resumptionStatus
        | none =>
            Core.Verdict.map evalAfterGraceCutoff (cpcMonthsDeadlineVerdict f.declaredInactiveOn 12)
      else
        -- Legacy pre-2025-12-18 cohort (Legea 239/2025 Art. VII(3)-(6))
        let alreadyReactivatedPreEntry : Bool :=
          match f.reactivatedOn with
          | some r => decide (r ≤ law239_2025_effDay)
          | none => false
        if alreadyReactivatedPreEntry then .value false
        else
          let hasQualifyingDebtOrClaim : Option Bool :=
            match f.hasUnpaidFiscalObligations, f.hasOtherEnforceableBudgetClaims with
            | some true, _ => some true
            | _, some true => some true
            | some false, some false => some false
            | _, _ => none
          match hasQualifyingDebtOrClaim with
          | none =>
              let missing : List FactKey :=
                (if f.hasUnpaidFiscalObligations.isNone then [FactKey.inputFact "f_has_unpaid_fiscal_obligations" []] else []) ++
                (if f.hasOtherEnforceableBudgetClaims.isNone then [FactKey.inputFact "f_has_other_enforceable_budget_claims" []] else [])
              .blocked (.missing missing)
          | some true =>
              Core.Verdict.map evalByFilingDeadline (cpcMonthsDeadlineVerdict law239_2025_effCivilDate 12)
          | some false =>
              let threeYearsAgo : Day := addMonthsClamped law239_2025_effCivilDate (-36)
              let oneYearAgo : Day := addMonthsClamped law239_2025_effCivilDate (-12)
              if declDay < threeYearsAgo then
                Core.Verdict.map evalAfterGraceCutoff (cpcFreeDaysDeadlineVerdict law239_2025_effDay 30)
              else if declDay ≤ oneYearAgo then
                match f.tradeRegTempInactivityExpiry with
                | some expDay =>
                    evalTempInactivityDissolution expDay f.evalDay f.reactivatedOn f.resumptionStatus
                | none =>
                    Core.Verdict.map evalAfterGraceCutoff (cpcFreeDaysDeadlineVerdict law239_2025_effDay 90)
              else
                .blocked gapLaw239ArtVII_Under1YrNoDebt
    Core.Verdict.bind triggeredVerdict fun triggered =>
      if !triggered then .value .none
      else
        match f.isCompanyLaw31 with
        | some true => .value .onrcRegistrarListArtVIII
        | some false => .value .anafDirectPetition
        | none => .blocked (.missing [FactKey.inputFact "f_is_company_law31" []])

/-- Evaluates whether ANAF itself must file a direct dissolution petition under `Art. 92(4^1)-(4^3)` and
    `Legea 239/2025 Art. VII` (**R02**: returns `.value false` for `Legea nr. 31/1990` companies routed to ONRC
    under `Art. VIII`, `.value true` for qualifying non-companies, and blocks when `isCompanyLaw31 = none`). -/
def evalArt92AnafMustRequestDissolutionVerdict (f : Art92DissolutionFacts) : Verdict Bool :=
  Core.Verdict.map (fun route => route == .anafDirectPetition) (evalArt92DissolutionRouteVerdict f)

/-! ## 2. Arts. 113–133 Tax Inspection & Arts. 148–149 Documentary Check (Resolves Div 4, 5) -/

inductive TaxpayerSize where
  | large
  | medium
  | other
deriving DecidableEq, Repr

/-- Taxpayer profile capturing all `Art. 126(1)` duration criteria (zero defaults). -/
structure TaxpayerInspectionProfile where
  size : TaxpayerSize
  hasSecondaryEstablishments : Bool
  isNonResident : Bool
deriving DecidableEq, Repr

/-- `Art. 121^1(2)`: 30-day compliance-notice stand-down before tax-inspection selection.
    A selection day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalArt121s1SelectionAllowedVerdict (complianceNoticeCommDay : Option Day) (today : Day) : Verdict Bool :=
  if today < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay) else
  match complianceNoticeCommDay with
  | none => .value true
  | some c => Core.Verdict.map (fun last => decide (last < today)) (cpcFreeDaysDeadlineVerdict c 30)

/-- `Art. 122(2)`: mandatory advance notice period in free days (`30` large; `15` others). -/
def inspectionAdvanceNoticeDays : TaxpayerSize → Nat
  | .large => 30
  | .medium => 15
  | .other => 15

/-- `Art. 122(4) lit. a)-e)`: statutory exceptions permitting notice communication AT inspection start. -/
inductive ImmediateNoticeException where
  | insolvency
  | postUnannouncedControl
  | extensionToOtherPeriodsOrClaims
  | remakeAfterAppealDecision
  | taxpayerRequestRequiringInspection
deriving DecidableEq, Repr

/-- `Art. 122(2)-(4)` earliest compliant start day (holiday-guarded).
    Resolves **Div 4**: fixes SpecA's off-by-one bug! Between `noticeCommDay` and `noticeCommDay + n + 1`
    lie `n` complete free days (`CPC Art. 181(1) pct. 2`), rolled forward past weekends/holidays. -/
def inspectionEarliestStartVerdict (size : TaxpayerSize) (noticeCommDay : Day)
    (taxpayerWaived : Bool) (immediateException : Option ImmediateNoticeException) : Verdict Day :=
  if taxpayerWaived || immediateException.isSome then .value noticeCommDay
  else cpcFreeDaysDeadlineVerdict noticeCommDay (inspectionAdvanceNoticeDays size)

/-- `Art. 122(2)-(4)` notice compliance check (resolving **Div 4 & J09**):
    - under `Art. 122(4)` (`immediateException.isSome`), notice must be communicated strictly **at commencement**
      (`noticeCommDay == startDay`);
    - under `Art. 122(3)` (`taxpayerWaived`), notice may be communicated on or before commencement (`noticeCommDay ≤ startDay`);
    - under `Art. 122(2)`, `earliestStart ≤ startDay` after `30`/`15` free days. -/
def evalInspectionNoticeCompliantVerdict (size : TaxpayerSize) (noticeCommDay startDay : Day)
    (taxpayerWaived : Bool) (immediateException : Option ImmediateNoticeException) : Verdict Bool :=
  if noticeCommDay < holidayTableMinDay || startDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else if immediateException.isSome then
    .value (decide (noticeCommDay == startDay))
  else if taxpayerWaived then
    .value (decide (noticeCommDay ≤ startDay))
  else
    Core.Verdict.map (fun earliest => decide (earliest ≤ startDay))
      (inspectionEarliestStartVerdict size noticeCommDay false none)

/-- `Art. 126(1)`: maximum tax inspection duration in calendar days (`180 / 90 / 45`). -/
def inspectionMaxDurationDays (p : TaxpayerInspectionProfile) : Nat :=
  if p.size == .large || p.hasSecondaryEstablishments || p.isNonResident then 180
  else if p.size == .medium then 90
  else 45

/-- `Art. 126(2)`: double-duration statutory termination threshold (`360 / 180 / 90` days). -/
def inspectionDoubleDurationLimit (p : TaxpayerInspectionProfile) : Nat :=
  2 * inspectionMaxDurationDays p

/-- `Art. 127(1),(3),(4)`: statutory inspection suspension categories. -/
inductive InspectionSuspensionKind where
  | authorityStandardArt127_1
  | authorityJudicialOrSeizureArt127_1_i1
  | authorityApaArt127_1_i2
  | taxpayerRequestedArt127_3
  | pendingPriorAppealOrCourtArt127_4
deriving DecidableEq, Repr

/-- `Art. 127(2)-(4)`: maximum suspension cap in months (`6` standard / `3` taxpayer / `none` uncapped). -/
def evalInspectionSuspensionMaxMonths : InspectionSuspensionKind → Option Nat
  | .authorityStandardArt127_1 => some 6
  | .taxpayerRequestedArt127_3 => some 3
  | .authorityJudicialOrSeizureArt127_1_i1 => none
  | .authorityApaArt127_1_i2 => none
  | .pendingPriorAppealOrCourtArt127_4 => none

/-- `Art. 127(5)`: effective start day of suspension (`dateInDecision` if given, else communication day).
    A day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalInspectionSuspensionStartDay (dateInDecision : Option Day) (decisionCommDay : Day) : Verdict Day :=
  let start := dateInDecision.getD decisionCommDay
  if start < holidayTableMinDay || decisionCommDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else .value start

/-- Clips half-open excluded intervals `[s, e)` to `[startDay, evalDay)` and computes their exact
    set-theoretic union length via `CpfBridge.unionLength`. -/
def clippedSuspensionDays (startDay evalDay : Day) (excludedIntervals : List (Day × Day)) : Nat :=
  let clipped := excludedIntervals.map (fun iv => (max iv.1 startDay, min iv.2 evalDay))
  (unionLength clipped).toNat

/-- Net effective inspection days in `[startDay, evalDay)` excluding BOTH legal suspensions (`Art. 126(2)`, `Art. 127(7)`)
    AND `Art. 9(3)(b)` hearing periods (`Art. 130(2)` sentence 3, resolving **J10**). -/
def effectiveInspectionDays (startDay evalDay : Day)
    (suspensions art9HearingIntervals : List (Day × Day)) : Nat :=
  if evalDay ≤ startDay then 0
  else (evalDay - startDay).toNat - clippedSuspensionDays startDay evalDay (suspensions ++ art9HearingIntervals)

inductive InspectionDurationStatus where
  | withinPrimaryLimit
  | exceededPrimaryBeforeDouble
  | terminatedDoubleDuration
deriving DecidableEq, Repr

/-- Evaluates tax inspection duration status under `Art. 126(1)-(2)` & `Art. 130(2)`. -/
def evalInspectionDuration (p : TaxpayerInspectionProfile)
    (startDay evalDay : Day) (suspensions art9HearingIntervals : List (Day × Day)) : InspectionDurationStatus :=
  let eff := effectiveInspectionDays startDay evalDay suspensions art9HearingIntervals
  if eff ≤ inspectionMaxDurationDays p then .withinPrimaryLimit
  else if eff ≤ inspectionDoubleDurationLimit p then .exceededPrimaryBeforeDouble
  else .terminatedDoubleDuration

/-- Checked `Verdict` variant of `evalInspectionDuration` resolving **Div 5 & J10**:
    explicitly blocks inverted intervals (`evalDay < startDay`) with `blockerInvertedInterval`
    and excludes both `Art. 127` suspensions and `Art. 130(2)` Art. 9 hearing intervals. -/
def evalInspectionDurationVerdict (p : TaxpayerInspectionProfile)
    (startDay evalDay : Day) (suspensions art9HearingIntervals : List (Day × Day)) : Verdict InspectionDurationStatus :=
  if evalDay < startDay then .blocked blockerInvertedInterval
  else .value (evalInspectionDuration p startDay evalDay suspensions art9HearingIntervals)

/-- `Art. 126(2)`: inspection may issue RIF / assessment / non-modification decision iff not ceased. -/
def isInspectionMayIssueDecision (status : InspectionDurationStatus) : Bool :=
  status != .terminatedDoubleDuration

/-- `Art. 126(3)`: `Art. 111(2)(b)` prescription suspension survives iff inspection did not cease under `(2)`. -/
def isArt111Para2LitBSuspensionPreservedByInspection (status : InspectionDurationStatus) : Bool :=
  status != .terminatedDoubleDuration

/-- `Art. 126(2)` sentence 2: terminated inspection may be resumed at most once, with superior approval,
    within `Art. 117(1)` prescription. -/
def canResumeTerminatedInspection (priorResumptions : Nat)
    (hasSuperiorApproval withinPrescriptionArt117 : Bool) : Bool :=
  priorResumptions == 0 && hasSuperiorApproval && withinPrescriptionArt117

/-- `Art. 130(2)`: minimum working-day notice before final discussion (`5` large / `3` others). -/
def evalFinalDiscussionMinWorkingDays : TaxpayerSize → Nat
  | .large => 5
  | .medium => 3
  | .other => 3

/-- `Art. 130(5)`: written taxpayer observations deadline in working days (`7` large / `5` others). -/
def evalWrittenObservationsMaxWorkingDays : TaxpayerSize → Nat
  | .large => 7
  | .medium => 5
  | .other => 5

/-- `Art. 131(5)` & `Art. 149(6)`: maximum working days to emit the assessment decision (`25`). -/
def assessmentDecisionEmissionMaxWorkingDays : Nat := 25

/-- `Art. 133(2)`: maximum working days to emit provisional assessment decision (`10` large / `5` others). -/
def evalProvisionalDecisionMaxWorkingDays : TaxpayerSize → Nat
  | .large => 10
  | .medium => 5
  | .other => 5

/-- `Art. 133(1^1)`: eligibility to request provisional assessment decision after half of `Art. 126(1)` duration. -/
def canArt133Para1s1RequestProvisionalDecision (p : TaxpayerInspectionProfile)
    (notifiedOfPeriodCompletion : Bool) (elapsedDays : Nat) : Bool :=
  notifiedOfPeriodCompletion || decide (inspectionMaxDurationDays p ≤ 2 * elapsedDays)

/-! ### Arts. 148–149 — Documentary Check (*Verificarea documentară*) -/

/-- Fact record for evaluating `Art. 149(2)` documentary-check procedural stage (zero defaults). -/
structure DocumentaryCheckFacts where
  noticeCommDay : Day
  approvedExtensionDays : Nat
  documentsPresentedOn : Option Day
  documentsConfirmDifferences : Bool
  documentsCompleteAndCorrect : Option Bool
deriving DecidableEq, Repr

inductive DocumentaryCheckStep where
  | awaitingTaxpayer
  | assessmentOrComplianceMeasure
  | noAdjustment
deriving DecidableEq, Repr

/-- `Art. 149(2)`: holiday-guarded document submission deadline (`30` free days + approved extension). -/
def docCheckDocumentDeadlineVerdict (noticeCommDay : Day) (approvedExtensionDays : Nat) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict noticeCommDay (30 + approvedExtensionDays)

/-- `Art. 149(2)`: evaluates current procedural step of a documentary check on `evalDay`.
    Resolves **J03, J11 & R09**:
    - rejects inverted chronology (`evalDay < noticeCommDay` or `presentedOn < noticeCommDay`);
    - treats documents first presented strictly after `evalDay` (`evalDay < presentedOn`) as not yet presented on `evalDay`;
    - preserves the verbatim statutory alternative `.assessmentOrComplianceMeasure` (*"emiterea unei decizii de impunere
      sau dispune măsurile necesare respectării prevederilor legale, după caz"*) across ALL three triggers:
      non-presentation past deadline, documents confirming differences, AND incomplete/incorrect documents;
    - requires explicit `documentsCompleteAndCorrect = some true` for `.noAdjustment`, blocking if `none`. -/
def evalDocCheckStepVerdict (f : DocumentaryCheckFacts) (evalDay : Day) : Verdict DocumentaryCheckStep :=
  if evalDay < holidayTableMinDay || f.noticeCommDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else if evalDay < f.noticeCommDay then .blocked blockerInvertedInterval
  else
    Core.Verdict.bind (docCheckDocumentDeadlineVerdict f.noticeCommDay f.approvedExtensionDays) fun last =>
      match f.documentsPresentedOn with
      | some p =>
          if p < f.noticeCommDay then .blocked blockerInvertedInterval
          else if evalDay < p then
            .value (if last < evalDay then .assessmentOrComplianceMeasure else .awaitingTaxpayer)
          else if p ≤ last then
            if f.documentsConfirmDifferences then .value .assessmentOrComplianceMeasure
            else
              match f.documentsCompleteAndCorrect with
              | some true => .value .noAdjustment
              | some false => .value .assessmentOrComplianceMeasure
              | none => .blocked (.missing [FactKey.inputFact "f_documents_complete_and_correct" []])
          else
            .value .assessmentOrComplianceMeasure
      | none =>
          .value (if last < evalDay then .assessmentOrComplianceMeasure else .awaitingTaxpayer)

/-- `Art. 149(4)`: decision issued without taxpayer hearing is **NULL** unless waived in writing. -/
def isArt149Para4DocCheckDecisionNotNull (hearingHeld writtenHearingWaiver : Bool) : Bool :=
  hearingHeld || writtenHearingWaiver

/-- `Art. 149(5)`: taxpayer written observations deadline (`5 + min ext 5` working days from hearing). -/
def evalDocCheckObservationsDeadlineVerdict (hearingDay : Day) (extensionWorkingDays : Nat) : Verdict Day :=
  addWorkingDaysVerdict hearingDay (5 + min extensionWorkingDays 5)

/-- `Art. 149(6)`: maximum deadline to emit documentary-check assessment decision (`25` working days). -/
def evalDocCheckDecisionEmissionDeadlineVerdict (hearingDay : Day) : Verdict Day :=
  addWorkingDaysVerdict hearingDay assessmentDecisionEmissionMaxWorkingDays

/-! ## 3. Arts. 184–209 Classic Rescheduling & Arts. 209^1–209^14 Simplified Rescheduling (Resolves Div 6–12) -/

inductive ReschedulingDebtorKind where
  | naturalPerson             -- PF: min 500 lei; simplified max 100,000 lei
  | unincorporatedAssociation -- Asocieri fara PJ: min 2,000 lei; simplified max 100,000 lei
  | legalPerson               -- PJ: min 5,000 lei; simplified max 400,000 lei
deriving DecidableEq, Repr

/-- `Art. 184(7)` & `Art. 209^1(7)`: minimum total debt threshold in bani (`500 / 2,000 / 5,000 lei`). -/
def reschedulingMinDebtBani : ReschedulingDebtorKind → Bani
  | .naturalPerson => 50000
  | .unincorporatedAssociation => 200000
  | .legalPerson => 500000

/-- Guarantee coverage position under `Art. 184(1)`, `Art. 186(4)`, `Art. 193(3)`, and `Art. 206`.
    Resolves **Div 6**: quantitative `.insufficient guaranteeBani overdueBani` surfaces the exact-50% gap. -/
inductive ClassicGuaranteePosition where
  | fullRequired
  | publicEntityExempt
  | noAssets
  | insufficient (guaranteeBani overdueBani : Nat)
  | lowFiscalRiskArt206
deriving DecidableEq, Repr

/-- Guarantee instrument class under `Art. 193(6)` & `Art. 197(1)`. -/
inductive ClassicGuaranteeForm where
  | treasuryCash
  | bankLetterOrInsurance
  | debtorAssetSeizure
  | thirdPartyMortgageOrPledge
  | mixedWithAssets
deriving DecidableEq, Repr

def ClassicGuaranteeForm.isAllLiquidOrBank : ClassicGuaranteeForm → Bool
  | .treasuryCash => true
  | .bankLetterOrInsurance => true
  | .debtorAssetSeizure => false
  | .thirdPartyMortgageOrPledge => false
  | .mixedWithAssets => false

/-- Maximum classic rescheduling duration in months (`Art. 184(1)`, `Art. 186(4)`, `Art. 206(1)`).
    Resolves **Div 6**: returns `.blocked gapArt186_4ExactlyHalf` when `2 * g = o` on `.insufficient g o`. -/
def classicMaxMonthsVerdict : ClassicGuaranteePosition → Verdict Nat
  | .fullRequired | .publicEntityExempt => .value 60
  | .noAssets => .value 6
  | .lowFiscalRiskArt206 => .value 12
  | .insufficient g o =>
      if 2 * g < o then .value 6
      else if o < 2 * g then .value 60
      else .blocked gapArt186_4ExactlyHalf

/-- Whether classic rescheduling defers `Art. 176` late-payment penalties (`Art. 208(1)` vs `Art. 186(4)`).
    Resolves **J13**: propagates `gapArt186_4ExactlyHalf` when an insufficient guarantee equals exactly `50%`
    of overdue debt, consistently with `classicMaxMonthsVerdict`. -/
def classicDefersLatePenaltiesVerdict : ClassicGuaranteePosition → Verdict Bool
  | .fullRequired | .publicEntityExempt | .lowFiscalRiskArt206 => .value true
  | .noAssets => .value false
  | .insufficient g o =>
      if 2 * g == o then .blocked gapArt186_4ExactlyHalf
      else .value false

/-- `Art. 193(13)` surcharge percentage for asset-backed guarantees (`0 / 4 / 8 / 12 / 16%`).
    Resolves **Div 7**: returns `.blocked gapArt193_13Month49` for `months = 49`. -/
def art193AssetSurchargePctVerdict (months : Nat) : Verdict Nat :=
  if months ≤ 12 then .value 0
  else if months ≤ 24 then .value 4
  else if months ≤ 36 then .value 8
  else if months ≤ 48 then .value 12
  else if months == 49 then .blocked gapArt193_13Month49
  else .value 16

/-- Exact required guarantee value in bani (`Rat`) under `Art. 193(13)-(16)` & `Art. 208(2)`.
    Resolves **Div 7**: preserves `0%` surcharge for pure cash/bank/insurance (`(14)`), surfaces
    `gapArt193_13Month49` for 49-month asset guarantees (`(13)`), and includes `encumbranceBani` (`(15)-(16)`). -/
def classicRequiredGuaranteeBaniRatVerdict
    (rescheduledBani interestBani deferredPenaltiesBani encumbranceBani : Nat)
    (form : ClassicGuaranteeForm) (months : Nat) : Verdict Rat :=
  let base : Rat := (rescheduledBani : Rat) + (interestBani : Rat) + (deferredPenaltiesBani : Rat)
  if form.isAllLiquidOrBank then
    .value base
  else
    Core.Verdict.map (fun (pct : Nat) => base + (encumbranceBani : Rat) + (rescheduledBani : Rat) * ((pct : Rat) / 100))
      (art193AssetSurchargePctVerdict months)

/-- `Art. 193(17)`: bank guarantee letter / insurance policy must remain valid at least `3` months
    past the last scheduled instalment date. A day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalArt193LetterValidityOk (lastInstalment : Core.Date) (validUntil : Day) : Verdict Bool :=
  if !lastInstalment.isValid then .blocked blockerInvalidCivilDate
  else if lastInstalment.serial < holidayTableMinDay || validUntil < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else .value (decide (addMonthsClamped lastInstalment 3 ≤ validUntil))

/-- Date-aware `Art. 193(2)-(4)` guarantee exemption verdict (**U05**):
    - `Art. 193(3)-(4)`: a qualifying public entity is exempt ONLY when it owns zero eligible assets
      (`some 0`) or `debtBani ≤ 0`; missing asset info (`none`) blocks with `blockerMissingArt193_4PublicEntityAssets`;
      with positive assets (`some a`, `a > 0`) and `debtBani > 0`, returns `.value false` because `Art. 193(4)`
      requires security up to `min(required, a)`;
    - `asOf` before `2025-01-01` answers `beforeCoverage 2025-01-01` before any other fact;
    - `OUG 20/2023` repealed `Art. 193(2)` small-debt exemption on `2023-04-06`. -/
def evalClassicGuaranteeExemptVerdict (asOf : Day) (isPublicEntityArt193_3 : Bool)
    (publicEntityEligibleAssetsBani : Option Nat)
    (kind : ReschedulingDebtorKind) (debtBani : Bani) : Verdict Bool :=
  if asOf < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else if isPublicEntityArt193_3 then
    match publicEntityEligibleAssetsBani with
    | none => .blocked (.missing [FactKey.inputFact "public_entity_eligible_assets_lei" []])
    | some assetsBani => .value (decide (assetsBani == 0 || debtBani ≤ 0))
  else if oug20_2023_effDay ≤ asOf then
    .value false
  else
    match kind with
    | .naturalPerson => .value (decide (debtBani < 500000))
    | .unincorporatedAssociation => .value (decide (debtBani < 1000000))
    | .legalPerson => .value (decide (debtBani < 2000000))

/-- Exact required guarantee value in bani (`Verdict Rat`) under `Art. 193(3)-(4),(13)-(16)` & `Art. 208(2)` (**U05**):
    for `Art. 193(3)` public entities, blocks on missing `publicEntityEligibleAssetsBani = none`, returns `0` when
    assets are `0`, and otherwise caps the `Art. 193(13)-(16)` requirement at `min(required, availableAssets)`
    per verbatim `Art. 193(4)(a)-(b)`. -/
def evalClassicRequiredGuaranteeBaniVerdict
    (rescheduledBani interestBani deferredPenaltiesBani encumbranceBani : Nat)
    (form : ClassicGuaranteeForm) (months : Nat)
    (isPublicEntityArt193_3 : Bool) (publicEntityEligibleAssetsBani : Option Nat) : Verdict Rat :=
  if isPublicEntityArt193_3 then
    match publicEntityEligibleAssetsBani with
    | none => .blocked (.missing [FactKey.inputFact "public_entity_eligible_assets_lei" []])
    | some 0 => .value 0
    | some assetsBani =>
        Core.Verdict.bind (classicRequiredGuaranteeBaniRatVerdict rescheduledBani interestBani deferredPenaltiesBani encumbranceBani form months)
          fun req =>
            if req ≤ 0 then .value 0
            else if (assetsBani : Rat) ≤ req then .value (assetsBani : Rat)
            else .value req
  else
    classicRequiredGuaranteeBaniRatVerdict rescheduledBani interestBani deferredPenaltiesBani encumbranceBani form months

/-- `Art. 197(1)` sentence 1: standard daily interest rate = `0.02%/day` (`2 / 10000`). -/
def classicStandardDailyRate : Rate :=
  { num := 2, den := 10000, den_pos := by omega }

/-- `Art. 197(1)` sentence 2: preferential daily interest rate = `0.015%/day` (`15 / 100000`). -/
def classicPreferentialDailyRate : Rate :=
  { num := 15, den := 100000, den_pos := by omega }

/-- Selects the exact `Art. 197(1)` daily interest rate based on guarantee instrument class. -/
def classicDailyInterestRate (form : ClassicGuaranteeForm) : Rate :=
  if form.isAllLiquidOrBank then classicPreferentialDailyRate else classicStandardDailyRate

/-- Obligation class governing interest accrual under `Arts. 173(2), 184(5), 197(1),(5), 209^1(5), 209^7(1),(5)`.
    Resolves **J18 & R13**: contraventional fines and other `Art. 173(2)` sums NEVER accrue interest (`0`),
    EU-funds claim titles follow `OUG nr. 66/2011` (`blockerExternalRegimeOug66_2011`), and other-authority
    transmitted claims with specific statutory interest legislation block onto `blockerSpecialInterestRegimeArt197_5`. -/
inductive ObligationInterestClass where
  | ordinaryFiscalPrincipal
  | contraventionalFine
  | nonInterestExemptArt173_2
  | euFundsTitle
  | otherAuthoritySpecialRegime
deriving DecidableEq, Repr

/-- Exact classic rescheduling daily interest (`Verdict Rat` bani) over `days` (`Arts. 173(2), 197(1),(5)`).
    Resolves **J18 & R13**: returns `.value 0` for fines and `Art. 173(2)` exempt sums, blocks EU-funds titles
    with `blockerExternalRegimeOug66_2011`, and blocks other-authority special-regime claims with
    `blockerSpecialInterestRegimeArt197_5`. -/
def evalClassicInterestDueRat (oblClass : ObligationInterestClass) (principalBani : Bani)
    (days : Nat) (form : ClassicGuaranteeForm) : Verdict Rat :=
  match oblClass with
  | .contraventionalFine | .nonInterestExemptArt173_2 => .value 0
  | .euFundsTitle => .blocked blockerExternalRegimeOug66_2011
  | .otherAuthoritySpecialRegime => .blocked blockerSpecialInterestRegimeArt197_5
  | .ordinaryFiscalPrincipal =>
      if principalBani ≤ 0 then .value 0
      else .value ((principalBani : Rat) * (days : Rat) * (classicDailyInterestRate form).toRat)

/-- `Art. 198(2)`, `Art. 199(3)`, `Art. 209^8(2)`, `Art. 209^9(3)`: statutory `5%` penalty rate. -/
def reschedulingFivePctPenaltyRate : Rate :=
  { num := 5, den := 100, den_pos := by omega }

/-- `Art. 194(1)(d)` / `Art. 209^4(1)(d)`: instalment payment timeliness outcome. -/
inductive InstalmentStatus where
  | onTime
  | lateWithPenalty
  | validityLost
deriving DecidableEq, Repr

/-- Evaluates an instalment paid on `paidOn` against its due date `dueDay` and next scheduled due date `nextDueDay`.
    A due or payment day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalInstalmentOutcome (dueDay nextDueDay paidOn : Day) : Verdict InstalmentStatus :=
  if dueDay < holidayTableMinDay || paidOn < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else .value <| if paidOn ≤ dueDay then .onTime
  else if paidOn ≤ nextDueDay then .lateWithPenalty
  else .validityLost

/-- `Art. 198(2)` / `Art. 209^8(2)`: exact `5%` late-instalment penalty (`Rat` bani). -/
def evalLateInstalmentPenaltyRat (unpaidOfInstalmentBani : Bani) : Rat :=
  if unpaidOfInstalmentBani ≤ 0 then 0
  else (unpaidOfInstalmentBani : Rat) * reschedulingFivePctPenaltyRate.toRat

/-- `Art. 199(3)-(4)` / `Art. 209^9(3)-(4)`: exact `5%` revocation penalty (`Rat` bani).
    Resolves **Div 9**: carves out strictly the `art181PrincipalBani` portion rather than zeroing the entire balance. -/
def evalRevocationPenaltyRat (remainingBani art181PrincipalBani : Nat) : Rat :=
  let taxable : Nat := remainingBani - min remainingBani art181PrincipalBani
  (taxable : Rat) * reschedulingFivePctPenaltyRate.toRat

inductive DeferredPenaltyStatus where
  | includedInScheduleNotDeferred
  | cancelledOnCompletion
  | dueAndEnforcedOnRevocation
  | currentlyDeferred
deriving DecidableEq, Repr

inductive ReschedulingLifecycle where
  | active
  | completed
  | revoked
deriving DecidableEq, Repr

/-- Resolves the fate of deferred `Art. 176` penalties (`Art. 208(1),(3)-(5)` + `Art. 186(4)`).
    Resolves **J13**: propagates `.blocked gapArt186_4ExactlyHalf` at exact `50%` security consistently
    with `classicMaxMonthsVerdict`. -/
def evalClassicLatePenaltyOutcome (pos : ClassicGuaranteePosition)
    (lifecycle : ReschedulingLifecycle) : Verdict DeferredPenaltyStatus :=
  Core.Verdict.map
    (fun defers =>
      if !defers then .includedInScheduleNotDeferred
      else
        match lifecycle with
        | .active => .currentlyDeferred
        | .completed => .cancelledOnCompletion
        | .revoked => .dueAndEnforcedOnRevocation)
    (classicDefersLatePenaltiesVerdict pos)

/-- Fact record for classic rescheduling eligibility (`Arts. 184, 186, 192, 193^1`, zero defaults, **U07**). -/
structure ClassicEligibilityFacts where
  debtorKind : ReschedulingDebtorKind
  debtBani : Bani
  requestedMonths : Nat
  guaranteePosition : ClassicGuaranteePosition
  inInsolvency : Bool
  inInsolvencyPrevention : Bool
  inDissolution : Bool
  allReturnsFiledOrAssessed : Bool
  hasFinancialDifficultyAndCapacity : Bool
  hasSuretyshipOrExemptArt193_1 : Bool
  hasUnpaidStateAidRecovery : Bool
  hasExcludedExciseOrPriorRevoked : Bool
  missingRequiredSupportingDocsArt192_3_c : Bool
  priorRejectionUnchangedConditionsArt192_3_d : Bool
deriving DecidableEq, Repr

/-- Maximum grantable classic rescheduling months (`none` if ineligible, `some m` with `1 ≤ m ≤ 60`).
    Resolves **Div 6, Div 8, J12 & U07**: rejects `requestedMonths = 0` (`none`), caps `1 ≤ req` to `min cap req`,
    expressly waives `Art. 186(1)(a)` financial difficulty for `.lowFiscalRiskArt206` per `Art. 206(2)(b)`,
    refuses missing supporting documents (`Art. 192(3)(c)`) and unchanged resubmissions after rejection (`Art. 192(3)(d)`),
    and propagates `.blocked gapArt186_4ExactlyHalf` on exact-50% insufficient guarantees. -/
def classicMaxGrantableMonthsVerdict (f : ClassicEligibilityFacts) : Verdict (Option Nat) :=
  let financialConditionOk : Bool :=
    match f.guaranteePosition with
    | .lowFiscalRiskArt206 => true
    | _ => f.hasFinancialDifficultyAndCapacity
  if f.requestedMonths == 0 ||
     f.debtBani < reschedulingMinDebtBani f.debtorKind ||
     f.inInsolvency || f.inInsolvencyPrevention || f.inDissolution ||
     !f.allReturnsFiledOrAssessed || !financialConditionOk ||
     !f.hasSuretyshipOrExemptArt193_1 || f.hasUnpaidStateAidRecovery ||
     f.hasExcludedExciseOrPriorRevoked ||
     f.missingRequiredSupportingDocsArt192_3_c ||
     f.priorRejectionUnchangedConditionsArt192_3_d then
    .value none
  else
    Core.Verdict.map (fun cap => some (min cap f.requestedMonths))
      (classicMaxMonthsVerdict f.guaranteePosition)

/-- Date-aware annual cap on classic maintenance (`Art. 200(1)`) & modification (`Art. 195(2)`):
    `2x/yr` pre-`OUG 20/2023`, `1x/yr` live from `2023-04-06`. -/
def classicMaxMaintenancePerYear (asOf : Day) : Nat :=
  if asOf < oug20_2023_effDay then 2 else 1

/-- Structured statutory cause of classic rescheduling validity loss (`Art. 199(1)`, `Art. 200(1)`). -/
inductive ClassicLossCause where
  | art194 (letter : Char) -- lit. k) and p)-s) are non-maintainable per Art. 200(1)
  | art195_10              -- non-maintainable per Art. 200(1)
  | art200_2               -- maintainable per Art. 200(1)
deriving DecidableEq, Repr

/-- Fact record for `Art. 200(1)` classic rescheduling maintenance (zero defaults). -/
structure ClassicMaintenanceFacts where
  asOf : Day
  cause : ClassicLossCause
  maintenancesThisCalendarYear : Nat
  hasUnpaidStateAid : Bool
  beforeGuaranteeExecutionOrFullPayment : Bool
  hasSuretyshipOrExemptArt193_1 : Bool
  retainsArt186Or192Conditions : Bool
deriving DecidableEq, Repr

/-- Evaluates whether a revoked classic rescheduling may be maintained under `Art. 200(1)`.
    Resolves **Div 10 & J14**: enforces exact `Art. 194(1) lit. k), p)-s)` and `Art. 195(10)` exclusions,
    reassessment of `Art. 186(1),(4)` / `Art. 192(3)` conditions (`retainsArt186Or192Conditions`), AND
    date-aware `OUG 20/2023` `2x -> 1x/yr` annual cap. An `asOf` before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def canMaintainClassicRescheduling (f : ClassicMaintenanceFacts) : Verdict Bool :=
  if f.asOf < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay) else
  let causeOk :=
    match f.cause with
    | .art194 c => !(c == 'k' || c == 'p' || c == 'q' || c == 'r' || c == 's')
    | .art200_2 => true
    | .art195_10 => false
  .value <| causeOk &&
  decide (f.maintenancesThisCalendarYear < classicMaxMaintenancePerYear f.asOf) &&
  !f.hasUnpaidStateAid &&
  f.beforeGuaranteeExecutionOrFullPayment &&
  f.hasSuretyshipOrExemptArt193_1 &&
  f.retainsArt186Or192Conditions

/-! ### Arts. 209^1–209^14 — Simplified Rescheduling (*Eșalonare în formă simplificată*) -/

def evalSimplifiedMaxMonths : Nat := 12
def evalSimplifiedMaxMaintenanceCount : Nat := 1
def simplifiedProcessingWorkingDays : Nat := 5

/-- `Art. 209^1(7)` live ceilings (`Legea 239/2025`, effective `2026-01-14`):
    PF `100,000 lei`, unincorporated association `100,000 lei`, PJ `400,000 lei`. -/
def simplifiedMaxDebtBani : ReschedulingDebtorKind → Bani
  | .naturalPerson => 10000000
  | .unincorporatedAssociation => 10000000
  | .legalPerson => 40000000

/-- Law 239/2025 IX(10) applies the 60-day window to maintenance approvals after 14 January.
    An `asOf` before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalSimplifiedMaintenancePaymentDays (asOf : Day) : Verdict Nat :=
  if asOf < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else .value (if law239_2025_simplifiedEffDay < asOf then 60 else 90)

/-- Date-aware `Art. 209^7(1)` simplified rescheduling daily interest rate (`0.02%/day` live from `2023-04-06`; `0.01%/day` prior). -/
def simplifiedDailyInterestRate (asOf : Day) : Rate :=
  if oug20_2023_effDay ≤ asOf then
    { num := 2, den := 10000, den_pos := by omega }
  else
    { num := 1, den := 10000, den_pos := by omega }

/-- Exact simplified rescheduling daily interest (`Verdict Rat` bani, `Arts. 173(2), 209^7(1),(5),(6)`).
    Resolves **J18, R13 & U06**: blocks debtors in insolvency observation or judicial reorganization onto
    `blockerInsolvencyInterestRegimeArt209_7_6` (`Art. 209^7(6)`, `Legea nr. 85/2014`), returns `.value 0` for fines
    and `Art. 173(2)` exempt sums, blocks EU-funds titles with `blockerExternalRegimeOug66_2011` (`OUG nr. 66/2011`),
    and blocks other-authority special-regime claims with `blockerSpecialInterestRegimeArt197_5`. -/
def evalSimplifiedInterestDueRat (asOf : Day) (oblClass : ObligationInterestClass)
    (principalBani : Bani) (days : Nat) (inInsolvencyObservationOrReorganization : Bool) : Verdict Rat :=
  if asOf < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else if inInsolvencyObservationOrReorganization then
    .blocked blockerInsolvencyInterestRegimeArt209_7_6
  else
    match oblClass with
    | .contraventionalFine | .nonInterestExemptArt173_2 => .value 0
    | .euFundsTitle => .blocked blockerExternalRegimeOug66_2011
    | .otherAuthoritySpecialRegime => .blocked blockerSpecialInterestRegimeArt197_5
    | .ordinaryFiscalPrincipal =>
        if principalBani ≤ 0 then .value 0
        else .value ((principalBani : Rat) * (days : Rat) * (simplifiedDailyInterestRate asOf).toRat)

/-- `Art. 209^3(1)`: holiday-guarded 5-working-day processing deadline for simplified rescheduling. -/
def evalSimplifiedProcessingDeadlineVerdict (registeredDay : Day) : Verdict Day :=
  addWorkingDaysVerdict registeredDay simplifiedProcessingWorkingDays

/-- Itemised fiscal/budgetary obligation line for `Art. 209^1(6)` simplified rescheduling (zero defaults, **T01**).
    Itemising each obligation guarantees a single debt triggering multiple exclusion grounds
    (e.g. insolvency estate `(6)(e)` and withholding tax `(6)(i)`) is excluded at most once. -/
structure SimplifiedDebtLine where
  amountBani : Nat
  isPriorRevoked_a : Bool
  isOtherBtoE : Bool
  isStateAid_f : Bool
  isExcise_h : Bool
  isWithholding_i : Bool
  isGambling_j : Bool
deriving DecidableEq, Repr

/-- Whether an itemised debt line is excluded from simplified rescheduling on `filedOn` (`Art. 209^1(6)(a)–(f),(h)–(j)`).
    Letters `(a)–(f)` apply from inception; `(h)–(j)` apply strictly after `2023-04-06` (`OUG 20/2023 Art. III(1)`). -/
def SimplifiedDebtLine.isExcludedOn (l : SimplifiedDebtLine) (filedOn : Day) : Bool :=
  let alwaysExcl := l.isPriorRevoked_a || l.isOtherBtoE || l.isStateAid_f
  let hijExcl :=
    (decide (oug20_2023_effDay < filedOn)) &&
    (l.isExcise_h || l.isWithholding_i || l.isGambling_j)
  alwaysExcl || hijExcl

/-- Total overdue balance across all itemised debt lines (`Art. 209^1`). -/
def totalDebtLinesBani (ls : List SimplifiedDebtLine) : Nat :=
  ls.foldl (fun acc l => acc + l.amountBani) 0

/-- Eligible overdue balance after excluding each `Art. 209^1(6)` excluded line at most once (**T01**). -/
def eligibleDebtLinesBani (filedOn : Day) (ls : List SimplifiedDebtLine) : Nat :=
  (ls.filter (fun l => !(l.isExcludedOn filedOn))).foldl (fun acc l => acc + l.amountBani) 0

/-- Fact record for simplified rescheduling grant (`Arts. 209^1, 209^3(4)`, zero defaults, **U07**). -/
structure SimplifiedApplicationFacts where
  filedOn : Core.Date
  resolutionDay : Day
  debtorKind : ReschedulingDebtorKind
  debtLines : List SimplifiedDebtLine
  oldestOverdueDueDay : Day
  certifiedUndisputedPublicReceivablesBani : Nat
  requestedMonths : Nat
  inBankruptcy : Bool
  inDissolution : Bool
  inInsolvencyPrevention : Bool
  hasOpenSolidarityOrInsolvencyLiability : Bool
  incorporatedOn : Option Core.Date
  allReturnsFiledOrAssessed : Bool
  excludedObligationsPaidArt209_1_6_1 : Bool
  mustPayInTermToKeepAuthorizationArt209_1_6_g : Bool
  priorRejectionUnchangedConditionsArt209_3_4_c : Bool
deriving DecidableEq, Repr

/-- Evaluates `Art. 209^1(2),(8)(f)` 12-month incorporation seniority (applies to PJ and associations from `2026-01-14`). -/
def simplifiedSeniorityVerdict (f : SimplifiedApplicationFacts) : Verdict Bool :=
  if !(decide (law239_2025_simplifiedEffDay ≤ f.filedOn.serial)) then .value true
  else
    match f.debtorKind, f.incorporatedOn with
    | .naturalPerson, _ => .value true
    | _, none => .value false
    | _, some inc =>
        if !inc.isValid then .blocked blockerInvalidCivilDate
        else .value (decide (inc.serial ≤ addMonthsClamped f.filedOn (-12)))

/-- Evaluates simplified rescheduling grant `(grantedBani, grantedMonths)` under consolidated `Art. 209^1`.
    Resolves **Div 8, 10, 11, 12, J04, J05, J15, R10, R11, S01 & T01**:
    - validates `filedOn` (and `incorporatedOn` when present) and rejects inverted `resolutionDay < filedOn`;
    - rejects `requestedMonths = 0` (`none`), caps `1 ≤ req` at `min 12 req` (Div 8);
    - grants capped `min eligibleBani certifiedPublicReceivablesBani` above ceiling per verbatim `Art. 209^1(7^1)` (Div 11);
    - enforces exact 12-month incorporation seniority on BOTH PJ and unincorporated associations per `Art. 209^1(2)` (Div 12);
    - itemises obligations in `debtLines` so each line triggering one or more `Art. 209^1(6)(a)–(f),(h)–(j)` grounds
      is excluded at most once (`(a)–(f)` always; `(h)–(j)` strictly after `2023-04-06`, **J05, R10, S01 & T01**);
    - enforces `Art. 209^1(6)(g)` authorization-maintenance bar (`OG 31/2022`, `≥ 2022-09-03`);
    - gates `Art. 209^1(6^1)` whole-application prepayment bar strictly to filings strictly after `2026-01-14`
      per `Legea 239/2025 Art. IX(5)` (**J15 & R11**), checking both the prepayment flag and zero unpaid `(6)(a)/(f)` lines;
    - extends `Art. 209^1(8)(g)` insolvency-prevention bar to requests still pending on/after `2026-08-08`
      (`law170_2026_effDay ≤ resolutionDay`) per `Legea 170/2026 Art. VI(2)` (J04). -/
def simplifiedGrantVerdict (f : SimplifiedApplicationFacts) : Verdict (Option (Nat × Nat)) :=
  if !f.filedOn.isValid then .blocked blockerInvalidCivilDate
  else if f.resolutionDay < f.filedOn.serial then .blocked blockerInvertedInterval
  else
    let asOf : Day := f.filedOn.serial
    let ageOk : Bool := decide (addMonthsClamped f.filedOn (-12) ≤ f.oldestOverdueDueDay ∧
      f.oldestOverdueDueDay < asOf)
    let insPrevOk : Bool :=
      if law170_2026_effDay ≤ f.resolutionDay then !f.inInsolvencyPrevention else true
    let authBarOk : Bool :=
      if og31_2022_effDay ≤ f.resolutionDay then !f.mustPayInTermToKeepAuthorizationArt209_1_6_g else true
    let art209_1_6_1Ok : Bool :=
      if law239_2025_simplifiedEffDay < asOf then
        f.excludedObligationsPaidArt209_1_6_1 &&
        !(f.debtLines.any (fun l => l.amountBani > 0 && (l.isPriorRevoked_a || l.isStateAid_f)))
      else true
    let eligibleBani : Nat := eligibleDebtLinesBani asOf f.debtLines
    Core.Verdict.bind (simplifiedSeniorityVerdict f) fun seniorityOk =>
      if f.requestedMonths == 0 || !ageOk || !seniorityOk ||
         f.inBankruptcy || f.inDissolution || !insPrevOk ||
         !authBarOk || f.hasOpenSolidarityOrInsolvencyLiability ||
         !f.allReturnsFiledOrAssessed || !art209_1_6_1Ok ||
         f.priorRejectionUnchangedConditionsArt209_3_4_c then
        .value none
      else
        let lo : Nat := (reschedulingMinDebtBani f.debtorKind).toNat
        let hi : Nat := (simplifiedMaxDebtBani f.debtorKind).toNat
        if eligibleBani < lo then .value none
        -- Law 239/2025 IX(6) applies the new ceilings only to requests filed after entry into force.
        else if !(law239_2025_simplifiedEffDay < asOf) || eligibleBani ≤ hi then
          .value (some (eligibleBani, min evalSimplifiedMaxMonths f.requestedMonths))
        else if f.certifiedUndisputedPublicReceivablesBani == 0 then
          .value none
        else
          .value (some (min eligibleBani f.certifiedUndisputedPublicReceivablesBani,
                        min evalSimplifiedMaxMonths f.requestedMonths))

/-- Structured statutory cause of simplified rescheduling validity loss (`Art. 209^10(1)`). -/
inductive SimplifiedLossCause where
  | art209_4 (letter : Char) -- lit. a)-j) and l) are maintainable per Art. 209^10(1)
  | art209_10_2              -- maintainable per verbatim Art. 209^10(1) ("prevazute la alin. (2)")
  | art209_5_7               -- non-maintainable
deriving DecidableEq, Repr

/-- Evaluates whether a revoked simplified rescheduling can be maintained (`Art. 209^10(1)`, resolving **Div 10**). -/
def canMaintainSimplifiedRescheduling (cause : SimplifiedLossCause)
    (priorMaintenances : Nat) (beforeFullExtinguishment : Bool) : Bool :=
  let causeOk :=
    match cause with
    | .art209_4 c => (decide ('a' ≤ c) && decide (c ≤ 'j')) || c == 'l'
    | .art209_10_2 => true
    | .art209_5_7 => false
  causeOk && priorMaintenances == 0 && beforeFullExtinguishment

/-! ## 4. Art. 165 Order of Extinguishment & Arts. 220–265 Forced Execution (Resolves Div 13, 14, 15) -/

inductive ObligationKind where
  | stateAidRecovery                    -- Art. 165(1^1): absolute super-priority
  | localContraventionalFine            -- Art. 165(2): local property owner priority (exempt for Art. 1 pct. 36 fees)
  | reschedulingInstalmentOrMaintenance -- Art. 165(4)(a)
  | reschedulingFutureInstalment        -- Art. 165(4)(b)
  | nonDeferredObligation               -- Art. 165(5)(a)
  | deferredObligation                  -- Art. 165(5)(b)
  | insolvencyOutsideCreditorClaims        -- Art. 165(6)(a)
  | insolvencyReorganizationPlan                 -- Art. 165(6)(b)
  | insolvencyCreditorClaimsBankruptcy     -- Art. 165(6)(c)
  | preventiveOutsideRestructuring      -- Art. 165(6^1)(a)
  | preventiveRestructuringPlan         -- Art. 165(6^1)(b)
  | subsidyPeriodObligation             -- Art. 165(7)
  | withholdingPrincipalDue             -- Art. 163(4)(a): withholding tax/social contribution principal
  | principalDue                        -- Art. 165(1)(a) part 1 / Art. 163(4)(b)
  | accessoryDue                        -- Art. 165(1)(a) part 2 / Art. 163(4)(c)
  | futureDue                           -- Art. 165(1)(b)
  | feeArt1Pct36                        -- Art. 165(2) sentence 2 (Art. 1 pct. 36 fee)
deriving DecidableEq, Repr

/-- Payment account channel governing `Art. 163(2)-(7),(10)` vs `Art. 165(1)` (**S03, T02, T03 & T04**):
    - `.separateAccount`: payment into a dedicated tax-type account (`Art. 163(7)` / `Art. 165(1),(8)`); excess above
      the designated tax type's obligations stays in `unallocatedBani` (never transferred to other tax types);
    - `.singleAccountArt163`: undivided payment into the single Treasury account (`Art. 163(2)-(5)`);
      in `.standardCentral` and `.localPropertyOwner` splits proportionally across distinct `budgetId` budgets/funds
      first (`Art. 163(3)`), then across `Art. 163(4)` tiers and tax types within each budget/fund (`Art. 163(4)-(5)`),
      before applying `Art. 165(1)(a)` age order within each tax type. -/
inductive PaymentAccountMode where
  | separateAccount
  | singleAccountArt163
deriving DecidableEq, Repr

inductive ExtinguishmentContext where
  | standardCentral
  | localPropertyOwner
  | reschedulingBeneficiary
  | deferralBeneficiary
  | insolvency                 -- Art. 165(6)
  | preventiveRestructuring    -- Art. 165(6^1) (Legea 170/2026)
  | subsidyPeriodPriority      -- Art. 165(7)
deriving DecidableEq, Repr

/-- Statutory origin of a fiscal obligation for `Art. 165(1)` vs `Art. 165(8)` designation scope (**R03**). -/
inductive ObligationOrigin where
  | selfDeclaredOrOrdinary           -- Art. 165(1): tax-type designation only; oldest first within tax type
  | inspectionAssessedOrFineArt165_8 -- Art. 165(8): individual obligation or fine selectable by ID
deriving DecidableEq, Repr

/-- Taxpayer payment designation under `Art. 165(1)` (tax type) and `Art. 165(8)` (individual
    tax-inspection obligation or fine). Resolves **J06, R03 & R04**. -/
inductive Art165TaxpayerChoice where
  | none
  | byTaxTypeArt165_1 (taxTypeId : Nat)
  | byInspectionOrFineIdArt165_8 (obligationId : Nat)
deriving DecidableEq, Repr

/-- Single fiscal obligation for `Art. 163` / `Art. 165` payment allocation (zero defaults, **T02**).
    `budgetId` identifies the destination budget or fund for Stage 1 single-account distribution (`Art. 163(3)`). -/
structure FiscalObligation where
  id : Nat
  budgetId : Nat
  taxTypeId : Nat
  origin : ObligationOrigin
  kind : ObligationKind
  ageDay : Day
  amountBani : Nat
deriving DecidableEq, Repr

/-- Statutory priority tier under `Art. 165(1)-(7)` (resolves **Div 13 & J16**).
    When `isArt1Pct36FeePayment = true`, `Art. 165(2)` sentence 2 exempts fee payments from fine diversion. -/
def extinguishmentTier (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (k : ObligationKind) : Nat :=
  match k with
  | .stateAidRecovery => 0
  | _ =>
      match ctx with
      | .standardCentral =>
          match k with
          | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 1
          | .accessoryDue => 2
          | .futureDue => 3
          | _ => 4
      | .localPropertyOwner =>
          if isArt1Pct36FeePayment then
            match k with
            | .feeArt1Pct36 => 1
            | .withholdingPrincipalDue | .principalDue => 2
            | .accessoryDue => 3
            | .futureDue => 4
            | .localContraventionalFine => 5
            | _ => 6
          else
            match k with
            | .localContraventionalFine => 1
            | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 2
            | .accessoryDue => 3
            | .futureDue => 4
            | _ => 5
      | .reschedulingBeneficiary =>
          match k with
          | .reschedulingInstalmentOrMaintenance => 1
          | .reschedulingFutureInstalment => 2
          | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 3
          | .accessoryDue => 4
          | .futureDue => 5
          | _ => 6
      | .deferralBeneficiary =>
          match k with
          | .nonDeferredObligation => 1
          | .deferredObligation => 2
          | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 3
          | .accessoryDue => 4
          | .futureDue => 5
          | _ => 6
      | .insolvency =>
          match k with
          | .insolvencyOutsideCreditorClaims => 1
          | .insolvencyReorganizationPlan => 2
          | .insolvencyCreditorClaimsBankruptcy => 3
          | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 4
          | .accessoryDue => 5
          | .futureDue => 6
          | _ => 7
      | .preventiveRestructuring =>
          match k with
          | .preventiveOutsideRestructuring => 1
          | .preventiveRestructuringPlan => 2
          | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 3
          | .accessoryDue => 4
          | .futureDue => 5
          | _ => 6
      | .subsidyPeriodPriority =>
          match k with
          | .subsidyPeriodObligation => 1
          | .withholdingPrincipalDue | .principalDue | .feeArt1Pct36 => 2
          | .accessoryDue => 3
          | .futureDue => 4
          | _ => 5

/-- Effective `(primaryTier, secondaryRank)` priority key incorporating `Art. 165(1),(8)` taxpayer choice
    while preserving EVERY mandatory statutory priority (**Div 13, J06, J16, R03, R04 & S02**):
    - `Art. 165(1^1)` state aid recovery is always `(0, 0)`;
    - in `.standardCentral`, `.byInspectionOrFineIdArt165_8` promotes the selected inspection/fine obligation
      (`origin = .inspectionAssessedOrFineArt165_8`), while `.byTaxTypeArt165_1` groups by `taxTypeId`
      preserving statutory principal-before-accessory and oldest-first ordering within the chosen tax type;
    - in `.localPropertyOwner` with `!isArt1Pct36FeePayment`, `Art. 165(2)` fines strictly outrank non-fines
      even if the debtor designates another tax type; with `isArt1Pct36FeePayment = true`, fee payments are exempt;
    - in `.insolvency` `(6)(a),(c)` and `.preventiveRestructuring` `(6^1)(a)`, statutory mandatory age order
      strictly ignores BOTH `.byTaxTypeArt165_1` AND `.byInspectionOrFineIdArt165_8` (**S02 & T05**);
    - in `.reschedulingBeneficiary` `(4)`, `.deferralBeneficiary` `(5)`, `.insolvency` `(6)`,
      `.preventiveRestructuring` `(6^1)`, and `.subsidyPeriodPriority` `(7)`, mandatory statutory tiers are
      strictly primary and can NEVER be displaced by taxpayer choice (**R04**). -/
def effectiveExtinguishmentKey (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (choice : Art165TaxpayerChoice) (o : FiscalObligation) : Nat × Nat :=
  match o.kind with
  | .stateAidRecovery => (0, 0)
  | _ =>
      match ctx with
      | .standardCentral =>
          match choice with
          | .none =>
              (extinguishmentTier ctx isArt1Pct36FeePayment o.kind + 1, 0)
          | .byInspectionOrFineIdArt165_8 selId =>
              if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then (1, 0)
              else (extinguishmentTier ctx isArt1Pct36FeePayment o.kind + 1, 1)
          | .byTaxTypeArt165_1 tid =>
              if o.taxTypeId == tid then
                (1, extinguishmentTier ctx isArt1Pct36FeePayment o.kind)
              else
                (2, extinguishmentTier ctx isArt1Pct36FeePayment o.kind)
      | .localPropertyOwner =>
          if !isArt1Pct36FeePayment then
            if o.kind == .localContraventionalFine then
              let fineRank :=
                match choice with
                | .byInspectionOrFineIdArt165_8 selId =>
                    if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then 0 else 1
                | _ => 1
              (1, fineRank)
            else
              match choice with
              | .none =>
                  (extinguishmentTier ctx false o.kind + 1, 0)
              | .byInspectionOrFineIdArt165_8 selId =>
                  if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then (2, 0)
                  else (extinguishmentTier ctx false o.kind + 2, 0)
              | .byTaxTypeArt165_1 tid =>
                  if o.taxTypeId == tid then (2, extinguishmentTier ctx false o.kind)
                  else (3, extinguishmentTier ctx false o.kind)
          else
            let baseTier := extinguishmentTier ctx true o.kind + 1
            let subRank :=
              match choice with
              | .none => 0
              | .byTaxTypeArt165_1 tid => if o.taxTypeId == tid then 0 else 1
              | .byInspectionOrFineIdArt165_8 selId =>
                  if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then 0 else 1
            (baseTier, subRank)
      | .insolvency | .preventiveRestructuring =>
          let baseTier := extinguishmentTier ctx isArt1Pct36FeePayment o.kind + 1
          let mandatoryAgeCategory : Bool :=
            o.kind == .insolvencyOutsideCreditorClaims ||
            o.kind == .insolvencyCreditorClaimsBankruptcy ||
            o.kind == .preventiveOutsideRestructuring
          let subRank :=
            match choice with
            | .none => 0
            | .byTaxTypeArt165_1 tid =>
                if mandatoryAgeCategory then 0
                else if o.taxTypeId == tid then 0 else 1
            | .byInspectionOrFineIdArt165_8 selId =>
                if mandatoryAgeCategory then 0
                else if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then 0 else 1
          (baseTier, subRank)
      | .subsidyPeriodPriority =>
          if o.kind == .subsidyPeriodObligation then
            let subRank :=
              match choice with
              | .byInspectionOrFineIdArt165_8 selId =>
                  if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then 0 else 1
              | _ => 1
            (1, subRank)
          else
            match choice with
            | .none =>
                (extinguishmentTier ctx isArt1Pct36FeePayment o.kind + 1, 0)
            | .byInspectionOrFineIdArt165_8 selId =>
                if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then (2, 0)
                else (extinguishmentTier ctx isArt1Pct36FeePayment o.kind + 2, 0)
            | .byTaxTypeArt165_1 tid =>
                if o.taxTypeId == tid then (2, extinguishmentTier ctx isArt1Pct36FeePayment o.kind)
                else (3, extinguishmentTier ctx isArt1Pct36FeePayment o.kind)
      | .reschedulingBeneficiary | .deferralBeneficiary =>
          let baseTier := extinguishmentTier ctx isArt1Pct36FeePayment o.kind + 1
          let subRank :=
            match choice with
            | .none => 0
            | .byTaxTypeArt165_1 tid => if o.taxTypeId == tid then 0 else 1
            | .byInspectionOrFineIdArt165_8 selId =>
                if o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8 then 0 else 1
          (baseTier, subRank)

/-- Total deterministic ordering on `(primaryTier, secondaryRank, ageDay, id)` — private helper (**R12**). -/
private def obligationLe (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (choice : Art165TaxpayerChoice) (a b : FiscalObligation) : Bool :=
  let (pa, sa) := effectiveExtinguishmentKey ctx isArt1Pct36FeePayment choice a
  let (pb, sb) := effectiveExtinguishmentKey ctx isArt1Pct36FeePayment choice b
  if pa != pb then decide (pa < pb)
  else if sa != sb then decide (sa < sb)
  else if a.ageDay != b.ageDay then decide (a.ageDay < b.ageDay)
  else decide (a.id ≤ b.id)

private def insertObligation (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (choice : Art165TaxpayerChoice) (x : FiscalObligation) :
    List FiscalObligation → List FiscalObligation
  | [] => [x]
  | y :: ys =>
      if obligationLe ctx isArt1Pct36FeePayment choice x y then x :: y :: ys
      else y :: insertObligation ctx isArt1Pct36FeePayment choice x ys

private def sortObligationsArt165 (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (choice : Art165TaxpayerChoice) :
    List FiscalObligation → List FiscalObligation
  | [] => []
  | x :: xs =>
      insertObligation ctx isArt1Pct36FeePayment choice x
        (sortObligationsArt165 ctx isArt1Pct36FeePayment choice xs)

structure AllocationEntry where
  obligationId : Nat
  paidBani : Nat
  remainingBani : Nat
deriving DecidableEq, Repr

structure AllocationResult where
  entries : List AllocationEntry
  unallocatedBani : Nat
deriving DecidableEq, Repr

private def allocateSortedAux (budget : Nat) : List FiscalObligation → List AllocationEntry × Nat
  | [] => ([], budget)
  | ob :: rest =>
      let paid := min budget ob.amountBani
      let entry : AllocationEntry :=
        { obligationId := ob.id, paidBani := paid, remainingBani := ob.amountBani - paid }
      let (entriesRest, remBudget) := allocateSortedAux (budget - paid) rest
      (entry :: entriesRest, remBudget)

/-- Structurally recursive check for an un-disambiguated equal-`(primaryTier, secondaryRank, ageDay)` tie
    where remaining budget is strictly positive but insufficient to extinguish every tied obligation. -/
private def hasAmbiguousTieAux (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (choice : Art165TaxpayerChoice) (budget : Nat)
    (curKey : Option ((Nat × Nat) × Day)) (curCount curSum : Nat) : List FiscalObligation → Bool
  | [] => decide (0 < budget && budget < curSum && 2 ≤ curCount)
  | ob :: rest =>
      if ob.amountBani == 0 then
        hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice budget curKey curCount curSum rest
      else
        let k := (effectiveExtinguishmentKey ctx isArt1Pct36FeePayment choice ob, ob.ageDay)
        match curKey with
        | none =>
            hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice budget (some k) 1 ob.amountBani rest
        | some k0 =>
            if k == k0 then
              hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice budget curKey
                (curCount + 1) (curSum + ob.amountBani) rest
            else
              if budget == 0 then false
              else if budget < curSum then decide (2 ≤ curCount)
              else
                hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice (budget - curSum)
                  (some k) 1 ob.amountBani rest

/-- Zero-paid entries for obligations outside the targeted separate account (`Art. 163(7)`). -/
private def zeroEntries (obs : List FiscalObligation) : List AllocationEntry :=
  obs.map (fun o => { obligationId := o.id, paidBani := 0, remainingBani := o.amountBani })

/-- `Art. 163(4)` single-account priority tier (`0` state aid -> `1` withholding -> `2` other principal ->
    `3` accessory -> `4` future -> `5` other). -/
private def singleAccountTier : ObligationKind → Nat
  | .stateAidRecovery => 0
  | .withholdingPrincipalDue => 1
  | .principalDue | .feeArt1Pct36 => 2
  | .accessoryDue => 3
  | .futureDue => 4
  | _ => 5

private def ageLe (a b : FiscalObligation) : Bool :=
  if a.ageDay != b.ageDay then decide (a.ageDay < b.ageDay)
  else decide (a.id ≤ b.id)

private def insertByAge (x : FiscalObligation) : List FiscalObligation → List FiscalObligation
  | [] => [x]
  | y :: ys => if ageLe x y then x :: y :: ys else y :: insertByAge x ys

private def sortByAge : List FiscalObligation → List FiscalObligation
  | [] => []
  | x :: xs => insertByAge x (sortByAge xs)

private def hasAmbiguousAgeTieAux (budget : Nat) (curAge : Option Day) (curCount curSum : Nat) :
    List FiscalObligation → Bool
  | [] => decide (0 < budget && budget < curSum && 2 ≤ curCount)
  | ob :: rest =>
      if ob.amountBani == 0 then
        hasAmbiguousAgeTieAux budget curAge curCount curSum rest
      else
        match curAge with
        | none => hasAmbiguousAgeTieAux budget (some ob.ageDay) 1 ob.amountBani rest
        | some a0 =>
            if ob.ageDay == a0 then
              hasAmbiguousAgeTieAux budget curAge (curCount + 1) (curSum + ob.amountBani) rest
            else
              if budget == 0 then false
              else if budget < curSum then decide (2 ≤ curCount)
              else hasAmbiguousAgeTieAux (budget - curSum) (some ob.ageDay) 1 ob.amountBani rest

private def insertGroupByTaxType (ob : FiscalObligation) :
    List (Nat × List FiscalObligation) → List (Nat × List FiscalObligation)
  | [] => [(ob.taxTypeId, [ob])]
  | (tid, xs) :: rest =>
      if ob.taxTypeId == tid then (tid, ob :: xs) :: rest
      else if ob.taxTypeId < tid then (ob.taxTypeId, [ob]) :: (tid, xs) :: rest
      else (tid, xs) :: insertGroupByTaxType ob rest

private def groupByTaxType : List FiscalObligation → List (Nat × List FiscalObligation)
  | [] => []
  | x :: xs => insertGroupByTaxType x (groupByTaxType xs)

def totalAllocatedBani (entries : List AllocationEntry) : Nat :=
  entries.foldl (fun acc e => acc + e.paidBani) 0

def totalObligationsBani (obs : List FiscalObligation) : Nat :=
  obs.foldl (fun acc o => acc + o.amountBani) 0

private def allocateProportionalGroups (budget tierSum : Nat) :
    List (Nat × List FiscalObligation) → Verdict (List AllocationEntry × Nat)
  | [] => .value ([], 0)
  | (_, gObs) :: rest =>
      let gSum := totalObligationsBani gObs
      if (budget * gSum) % tierSum != 0 then
        .blocked blockerArt163ProportionalRounding
      else
        let share := (budget * gSum) / tierSum
        let sortedG := sortByAge gObs
        if hasAmbiguousAgeTieAux share none 0 0 sortedG then
          .blocked blockerAmbiguousArt165EqualAgeTie
        else
          let (eG, remG) := allocateSortedAux share sortedG
          Core.Verdict.bind (allocateProportionalGroups budget tierSum rest) fun (eRest, remRest) =>
            .value (eG ++ eRest, remG + remRest)

private def allocateSingleAccountTier (budget : Nat) (tierObs : List FiscalObligation) :
    Verdict (List AllocationEntry × Nat) :=
  let sorted := sortByAge tierObs
  let tierSum := totalObligationsBani sorted
  if budget == 0 || tierSum ≤ budget then
    .value (allocateSortedAux budget sorted)
  else
    let gs := groupByTaxType tierObs
    if gs.length ≤ 1 then
      if hasAmbiguousAgeTieAux budget none 0 0 sorted then
        .blocked blockerAmbiguousArt165EqualAgeTie
      else
        .value (allocateSortedAux budget sorted)
    else
      let totalShares := gs.foldl (fun acc g => acc + (budget * totalObligationsBani g.2) / tierSum) 0
      if totalShares != budget then
        .blocked blockerArt163ProportionalRounding
      else
        allocateProportionalGroups budget tierSum gs

private def allocateSingleAccountTiers (budget : Nat) :
    List (List FiscalObligation) → Verdict (List AllocationEntry × Nat)
  | [] => .value ([], budget)
  | t :: ts =>
      Core.Verdict.bind (allocateSingleAccountTier budget t) fun (eT, remT) =>
        Core.Verdict.bind (allocateSingleAccountTiers remT ts) fun (eRest, remFinal) =>
          .value (eT ++ eRest, remFinal)

private def insertGroupByBudget (ob : FiscalObligation) :
    List (Nat × List FiscalObligation) → List (Nat × List FiscalObligation)
  | [] => [(ob.budgetId, [ob])]
  | (bid, xs) :: rest =>
      if ob.budgetId == bid then (bid, ob :: xs) :: rest
      else if ob.budgetId < bid then (ob.budgetId, [ob]) :: (bid, xs) :: rest
      else (bid, xs) :: insertGroupByBudget ob rest

private def groupByBudget : List FiscalObligation → List (Nat × List FiscalObligation)
  | [] => []
  | x :: xs => insertGroupByBudget x (groupByBudget xs)

private def singleBudgetTiers (bObs : List FiscalObligation) : List (List FiscalObligation) :=
  [ bObs.filter (fun o => singleAccountTier o.kind == 0),
    bObs.filter (fun o => singleAccountTier o.kind == 1),
    bObs.filter (fun o => singleAccountTier o.kind == 2),
    bObs.filter (fun o => singleAccountTier o.kind == 3),
    bObs.filter (fun o => singleAccountTier o.kind == 4),
    bObs.filter (fun o => singleAccountTier o.kind == 5) ]

private def allocateSingleBudget (budget : Nat) (bObs : List FiscalObligation) :
    Verdict (List AllocationEntry × Nat) :=
  allocateSingleAccountTiers budget (singleBudgetTiers bObs)

private def allocateProportionalBudgets (budget grandSum : Nat) :
    List (Nat × List FiscalObligation) → Verdict (List AllocationEntry × Nat)
  | [] => .value ([], 0)
  | (_, bObs) :: rest =>
      let bSum := totalObligationsBani bObs
      if (budget * bSum) % grandSum != 0 then
        .blocked blockerArt163ProportionalRounding
      else
        let share := (budget * bSum) / grandSum
        Core.Verdict.bind (allocateSingleBudget share bObs) fun (eB, remB) =>
          Core.Verdict.bind (allocateProportionalBudgets budget grandSum rest) fun (eRest, remRest) =>
            .value (eB ++ eRest, remB + remRest)

/-- Single-phase `Art. 163(3)-(5)` budget/fund proportional distribution (**T02, T03 & U01**):
    Stage 1 splits proportionally across distinct `budgetId` budgets/funds;
    Stage 2 distributes within each budget/fund by `Art. 163(4)` tiers and proportionally across tax types. -/
private def allocateSingleAccountByBudgetPhase (budget : Nat) (obs : List FiscalObligation) :
    Verdict (List AllocationEntry × Nat) :=
  let grandSum := totalObligationsBani obs
  if budget == 0 || grandSum ≤ budget then
    .value (allocateSortedAux budget (sortByAge obs))
  else
    let bgs := groupByBudget obs
    if bgs.length ≤ 1 then
      allocateSingleBudget budget obs
    else
      let totalShares := bgs.foldl (fun acc g => acc + (budget * totalObligationsBani g.2) / grandSum) 0
      if totalShares != budget then
        .blocked blockerArt163ProportionalRounding
      else
        allocateProportionalBudgets budget grandSum bgs

/-- Two-phase `Art. 163(3)-(5)` & `Art. 165(1)(a)-(b)` single-account distribution (**T02, T03 & U01**):
    Phase 1 distributes across all currently-due obligations (`o.kind != .futureDue`) across budgets/funds;
    Phase 2 routes ONLY residual surplus remaining after every currently-due obligation is 100% paid
    into `.futureDue` obligations. -/
private def allocateSingleAccountByBudget (budget : Nat) (obs : List FiscalObligation) :
    Verdict (List AllocationEntry × Nat) :=
  let dueObs := obs.filter (fun o => o.kind != .futureDue)
  let futureObs := obs.filter (fun o => o.kind == .futureDue)
  Core.Verdict.bind (allocateSingleAccountByBudgetPhase budget dueObs) fun (eDue, remAfterDue) =>
    Core.Verdict.bind (allocateSingleAccountByBudgetPhase remAfterDue futureObs) fun (eFut, remFinal) =>
      .value (eDue ++ eFut, remFinal)

private def singleAccountHasCtxPriority (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool) : Bool :=
  (ctx == .localPropertyOwner && !isArt1Pct36FeePayment) || ctx == .subsidyPeriodPriority

private def singleAccountIsCtxPriority (ctx : ExtinguishmentContext) (o : FiscalObligation) : Bool :=
  match ctx with
  | .localPropertyOwner => o.kind == .localContraventionalFine
  | .subsidyPeriodPriority => o.kind == .subsidyPeriodObligation
  | _ => false

/-- Single-account allocator for `.standardCentral`, `.localPropertyOwner`, and `.subsidyPeriodPriority`
    (**T02, T03, U01 & U03**):
    peels off `Art. 165(1^1)` state aid, context mandatory priority (`Art. 165(2)` local fines when `!isFee`,
    or `Art. 165(7)` subsidy-period obligations), and any `Art. 165(8)` selected inspection/fine claim before
    running the two-phase `Art. 163(3)-(5)` split (currently-due before `.futureDue`). -/
private def allocateSingleAccountMode (ctx : ExtinguishmentContext) (isArt1Pct36FeePayment : Bool)
    (choice : Art165TaxpayerChoice) (paymentBani : Nat)
    (eligible : List FiscalObligation) : Verdict AllocationResult :=
  let aidObs := sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery))
  let afterAid := eligible.filter (fun o => o.kind != .stateAidRecovery)
  if hasAmbiguousAgeTieAux paymentBani none 0 0 aidObs then
    .blocked blockerAmbiguousArt165EqualAgeTie
  else
    let (eAid, remAfterAid) := allocateSortedAux paymentBani aidObs
    let takeCtxPrio : Bool := singleAccountHasCtxPriority ctx isArt1Pct36FeePayment
    let prioObs :=
      if takeCtxPrio then
        sortObligationsArt165 ctx false choice (afterAid.filter (singleAccountIsCtxPriority ctx))
      else []
    let afterPrio :=
      if takeCtxPrio then
        afterAid.filter (fun o => !(singleAccountIsCtxPriority ctx o))
      else afterAid
    if takeCtxPrio && hasAmbiguousTieAux ctx false choice remAfterAid none 0 0 prioObs then
      .blocked blockerAmbiguousArt165EqualAgeTie
    else
      let (ePrio, remAfterPrio) :=
        if takeCtxPrio then allocateSortedAux remAfterAid prioObs else ([], remAfterAid)
      match choice with
      | .byInspectionOrFineIdArt165_8 selId =>
          let selObs := sortByAge (afterPrio.filter (fun o => o.id == selId))
          let pool := afterPrio.filter (fun o => o.id != selId)
          if hasAmbiguousAgeTieAux remAfterPrio none 0 0 selObs then
            .blocked blockerAmbiguousArt165EqualAgeTie
          else
            let (eSel, remAfterSel) := allocateSortedAux remAfterPrio selObs
            Core.Verdict.map (fun (ePool, remFinal) =>
              { entries := eAid ++ ePrio ++ eSel ++ ePool, unallocatedBani := remFinal })
              (allocateSingleAccountByBudget remAfterSel pool)
      | _ =>
          Core.Verdict.map (fun (ePool, remFinal) =>
            { entries := eAid ++ ePrio ++ ePool, unallocatedBani := remFinal })
            (allocateSingleAccountByBudget remAfterPrio afterPrio)

/-- Sole public `Art. 163(2)-(7),(10)` & `Art. 165(1)-(8)` statutory payment allocator
    (resolves **Div 13, J06, J16, R03, R04, R12, S02, S03, S05, T02–T05 & U01–U04**):
    - rejects any ledger containing duplicate `obligationId` values with `.blocked blockerDuplicateArt165ObligationId` (**U04**);
    - rejects `Art. 165(8)` individual-ID choice targeting a `.selfDeclaredOrOrdinary` or absent ID
      with `.blocked blockerInvalidArt165_8Designation` (**R03 & S05**);
    - rejects `Art. 165(1)` tax-type choice targeting an absent tax type with
      `.blocked blockerUnknownArt165DesignationTarget` (**S05**);
    - under `.separateAccount` (`Art. 163(7)`), restricts separate-account payments in `.standardCentral`,
      `.localPropertyOwner`, and `.subsidyPeriodPriority` strictly to the designated tax-type account (or the
      `Art. 165(8)` selected claim's tax-type account), plus mandatory `Art. 165(1^1)` state aid, `Art. 165(2)`
      local fines ONLY when `!isFee` (**U02**), and `Art. 165(7)` subsidy-period obligations (**U03**), leaving
      excess in `unallocatedBani` without spilling across tax types (**S03, T04, U02 & U03**);
    - under `.singleAccountArt163` (`Art. 163(2)-(5)`) for `.standardCentral`, `.localPropertyOwner`, and
      `.subsidyPeriodPriority`, splits currently-due obligations proportionally across `budgetId` budgets/funds
      first (`Art. 163(3)`), then across `Art. 163(4)` tiers and tax types (`Art. 163(4)-(5)`), routing ONLY
      residual surplus into `.futureDue` claims (**T02, T03, U01 & U03**);
    - preserves mandatory statutory priority across all 7 contexts (`(1^1), (2), (4), (5), (6), (6^1), (7)`)
      and mandatory age order inside `(6)(a),(c)` and `(6^1)(a)` against BOTH `(1)` and `(8)` choices (**R04, S02 & T05**);
    - returns `.blocked blockerAmbiguousArt165EqualAgeTie` whenever two or more positive obligations share
      the same priority key and age with insufficient remaining budget (**J06 & R12**). -/
def evalAllocatePaymentArt165Verdict (ctx : ExtinguishmentContext) (paymentAccountMode : PaymentAccountMode)
    (isArt1Pct36FeePayment : Bool) (allowFutureOnDebtorRequest : Bool)
    (choice : Art165TaxpayerChoice) (paymentBani : Nat)
    (obs : List FiscalObligation) : Verdict AllocationResult :=
  if !(uniqueNats (obs.map (·.id))) then
    .blocked blockerDuplicateArt165ObligationId
  else
    let eligible :=
      if allowFutureOnDebtorRequest then obs
      else obs.filter (fun o => o.kind != .futureDue)
    let badArt165_8 : Bool :=
      match choice with
      | .byInspectionOrFineIdArt165_8 selId =>
          obs.any (fun o => o.id == selId && o.origin != .inspectionAssessedOrFineArt165_8) ||
          !(eligible.any (fun o => o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8))
      | _ => false
    let badTaxType : Bool :=
      match choice with
      | .byTaxTypeArt165_1 tid => !(eligible.any (fun o => o.taxTypeId == tid))
      | _ => false
    if badArt165_8 then
      .blocked blockerInvalidArt165_8Designation
    else if badTaxType then
      .blocked blockerUnknownArt165DesignationTarget
    else
      match paymentAccountMode, ctx, choice with
      | .singleAccountArt163, .standardCentral, .byTaxTypeArt165_1 _
      | .singleAccountArt163, .localPropertyOwner, .byTaxTypeArt165_1 _
      | .singleAccountArt163, .subsidyPeriodPriority, .byTaxTypeArt165_1 _ =>
          .blocked blockerInvalidSingleAccountDesignation
      | .singleAccountArt163, .standardCentral, _
      | .singleAccountArt163, .localPropertyOwner, _
      | .singleAccountArt163, .subsidyPeriodPriority, _ =>
          allocateSingleAccountMode ctx isArt1Pct36FeePayment choice paymentBani eligible
      | .separateAccount, .standardCentral, .byTaxTypeArt165_1 tid
      | .separateAccount, .localPropertyOwner, .byTaxTypeArt165_1 tid
      | .separateAccount, .subsidyPeriodPriority, .byTaxTypeArt165_1 tid =>
          let allowPred (o : FiscalObligation) : Bool :=
            o.kind == .stateAidRecovery ||
            (ctx == .localPropertyOwner && !isArt1Pct36FeePayment && o.kind == .localContraventionalFine) ||
            (ctx == .subsidyPeriodPriority && o.kind == .subsidyPeriodObligation) ||
            o.taxTypeId == tid
          let payable := eligible.filter allowPred
          let untouched := eligible.filter (fun o => !(allowPred o))
          let sortedPayable := sortObligationsArt165 ctx isArt1Pct36FeePayment choice payable
          let sortedUntouched := sortObligationsArt165 ctx isArt1Pct36FeePayment choice untouched
          if hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice paymentBani none 0 0 sortedPayable then
            .blocked blockerAmbiguousArt165EqualAgeTie
          else
            let (entriesPay, rem) := allocateSortedAux paymentBani sortedPayable
            .value { entries := entriesPay ++ zeroEntries sortedUntouched, unallocatedBani := rem }
      | .separateAccount, .standardCentral, .byInspectionOrFineIdArt165_8 selId
      | .separateAccount, .localPropertyOwner, .byInspectionOrFineIdArt165_8 selId
      | .separateAccount, .subsidyPeriodPriority, .byInspectionOrFineIdArt165_8 selId =>
          match eligible.find? (fun o => o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8) with
          | none => .blocked blockerInvalidArt165_8Designation
          | some targetOb =>
              let tid := targetOb.taxTypeId
              let allowPred (o : FiscalObligation) : Bool :=
                o.kind == .stateAidRecovery ||
                (ctx == .localPropertyOwner && !isArt1Pct36FeePayment && o.kind == .localContraventionalFine) ||
                (ctx == .subsidyPeriodPriority && o.kind == .subsidyPeriodObligation) ||
                o.taxTypeId == tid
              let payable := eligible.filter allowPred
              let untouched := eligible.filter (fun o => !(allowPred o))
              let sortedPayable := sortObligationsArt165 ctx isArt1Pct36FeePayment choice payable
              let sortedUntouched := sortObligationsArt165 ctx isArt1Pct36FeePayment choice untouched
              if hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice paymentBani none 0 0 sortedPayable then
                .blocked blockerAmbiguousArt165EqualAgeTie
              else
                let (entriesPay, rem) := allocateSortedAux paymentBani sortedPayable
                .value { entries := entriesPay ++ zeroEntries sortedUntouched, unallocatedBani := rem }
      | .separateAccount, .standardCentral, .none
      | .separateAccount, .localPropertyOwner, .none
      | .separateAccount, .subsidyPeriodPriority, .none =>
          let nonSpecial :=
            eligible.filter (fun o =>
              o.kind != .stateAidRecovery &&
              !(ctx == .localPropertyOwner && !isArt1Pct36FeePayment && o.kind == .localContraventionalFine) &&
              !(ctx == .subsidyPeriodPriority && o.kind == .subsidyPeriodObligation))
          if (groupByTaxType nonSpecial).length ≥ 2 then
            .blocked blockerMissingArt163SeparateAccountTaxType
          else
            let sorted := sortObligationsArt165 ctx isArt1Pct36FeePayment choice eligible
            if hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice paymentBani none 0 0 sorted then
              .blocked blockerAmbiguousArt165EqualAgeTie
            else
              let (entries, rem) := allocateSortedAux paymentBani sorted
              .value { entries := entries, unallocatedBani := rem }
      | _, _, _ =>
          let sorted := sortObligationsArt165 ctx isArt1Pct36FeePayment choice eligible
          if hasAmbiguousTieAux ctx isArt1Pct36FeePayment choice paymentBani none 0 0 sorted then
            .blocked blockerAmbiguousArt165EqualAgeTie
          else
            let (entries, rem) := allocateSortedAux paymentBani sorted
            .value { entries := entries, unallocatedBani := rem }

/-! ### Arts. 220–265 — Forced Execution (*Executarea silită*) -/

/-- `Art. 226(4)`: tax title becomes enforceable once its due date / payment term is reached.
    A due or evaluation day before `2025-01-01` answers `beforeCoverage 2025-01-01`. -/
def evalTitleEnforceable (dueDay evalDay : Day) : Verdict Bool :=
  if dueDay < holidayTableMinDay || evalDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else .value (decide (dueDay ≤ evalDay))

/-- `Art. 230(1)`: statutory 15-free-day summons grace deadline (holiday-guarded). -/
def summonsGraceEndDayVerdict (summonsCommDay : Day) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict summonsCommDay 15

/-- Completion status of a timely `Art. 230^1` mediation proceeding (**J07 & R05**):
    `Art. 230^1(2)` governs organizing the meeting within 10 days, while `Art. 230^1(5)` starts the 15-day
    post-mediation stay strictly from actual completion (`proces-verbal`, alin. (4)) and `(6)` stays execution
    from notification. Therefore an open or unknown-completion proceeding NEVER prematurely permits execution. -/
inductive MediationCompletionStatus where
  | stillOpen
  | unknownCompletion
  | endedOn (day : Day)
deriving DecidableEq, Repr

/-- Fact record for forced execution continuation combining `Arts. 220(1), 226, 230, 230^1, 233, 235` (zero defaults). -/
structure ForcedExecutionFacts where
  hasCommunicatedTitlePastDue : Bool
  summonsCommDay : Day
  evalDay : Day
  debtExtinguished : Bool
  mediationNoticeOn : Option Day
  mediationStatus : MediationCompletionStatus
  facilityRequestedOn : Option Day
  pendingRefundGeDebtArt220_1 : Bool
  suspendedArt233Or235 : Bool
deriving DecidableEq, Repr

/-- Evaluates whether forced execution measures (garnishment / seizure) may lawfully proceed on `evalDay`.
    Resolves **Div 14, J07 & R05**:
    - enforces BOTH bounds on the `Art. 230^1(1)` 15-day summons window (`summonsCommDay ≤ n ≤ last1`);
    - when a timely mediation notice is `.stillOpen`, execution stays paused (`.value false`);
    - when a timely mediation notice has `.unknownCompletion`, returns `.value false` while `evalDay ≤ n + 15 free days`
      and blocks with `blockerMissingArt230_1MediationEnd` strictly thereafter (NEVER returning `.value true` prematurely!);
    - when `.endedOn endDay`, enforces BOTH bounds on the `Art. 230^1(5)` 15-day post-mediation facility-request window
      (`endDay ≤ reqDay ≤ last2`), rejecting late requests such as `Apr 30` after a `Mar 12` mediation end;
    - enforces `Art. 220(1)` refund block and `Art. 233/235` suspension. -/
def canContinueForcedExecutionVerdict (f : ForcedExecutionFacts) : Verdict Bool :=
  if !f.hasCommunicatedTitlePastDue || f.debtExtinguished ||
     f.pendingRefundGeDebtArt220_1 || f.suspendedArt233Or235 then
    .value false
  else
    Core.Verdict.bind (summonsGraceEndDayVerdict f.summonsCommDay) fun last1 =>
      match f.mediationNoticeOn with
      | some n =>
          if f.summonsCommDay ≤ n && n ≤ last1 then
            match f.mediationStatus with
            | .stillOpen => .value false
            | .unknownCompletion =>
                Core.Verdict.bind (cpcFreeDaysDeadlineVerdict n 15) fun earliestLast2 =>
                  if f.evalDay ≤ earliestLast2 then .value false
                  else .blocked blockerMissingArt230_1MediationEnd
            | .endedOn endDay =>
                if endDay < n then .blocked blockerInvertedInterval
                else
                  Core.Verdict.map
                    (fun last2 =>
                      if f.evalDay ≤ last2 then false
                      else
                        match f.facilityRequestedOn with
                        | some reqDay => !(decide (endDay ≤ reqDay && reqDay ≤ last2))
                        | none => true)
                    (cpcFreeDaysDeadlineVerdict endDay 15)
          else .value (decide (last1 < f.evalDay))
      | none => .value (decide (last1 < f.evalDay))

/-- `Art. 227(1)`: general upper ceiling on seized debtor assets = `150%` of claims + enforcement costs. -/
def seizureAssetCapRat (claimsPlusCostsBani : Bani) : Rat :=
  if claimsPlusCostsBani ≤ 0 then 0
  else (claimsPlusCostsBani : Rat) * ((150 : Rat) / 100)

/-- `Art. 235(1),(9)`: validity check for bank letter / guarantee insurance / Treasury deposit suspending execution.
    Resolves **Div 15**: requires strictly positive contested debt (`0 < contestedUnpaidBani`), full coverage,
    valid issue date, AND exact 6-month calendar validity (`addMonthsClamped issuedOn 6 ≤ validUntil`). -/
def evalArt235SuspensionGuaranteeValidVerdict (contestedUnpaidBani guaranteeBani : Nat)
    (issuedOn : Core.Date) (validUntil : Day) : Verdict Bool :=
  if !issuedOn.isValid then .blocked blockerInvalidCivilDate
  else if issuedOn.serial < holidayTableMinDay || validUntil < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay)
  else
    .value (decide (0 < contestedUnpaidBani) &&
            decide (contestedUnpaidBani ≤ guaranteeBani) &&
            decide (addMonthsClamped issuedOn 6 ≤ validUntil))

inductive GarnishmentSource where
  | bankAccountFundsRonOrFx
  | thirdPartyCommercialReceivable
  | nonReimbursableGrantProjectFunds
  | employeeSalaryOrPension
deriving DecidableEq, Repr

/-- `Art. 236(1)-(4)`: non-reimbursable grant/project funds are exempt from fiscal garnishment. -/
def isGarnishableArt236 : GarnishmentSource → Bool
  | .nonReimbursableGrantProjectFunds => false
  | _ => true

/-- `Art. 236(9)(a)` & `(13)`: 3-working-day transfer deadline for garnished third party or bank. -/
def evalGarnishmentTransferDeadlineVerdict (freezeOrMaturityDay : Day) : Verdict Day :=
  addWorkingDaysVerdict freezeOrMaturityDay 3

/-- `Art. 236(10)`: 5-free-day deadline for a garnishee owing nothing to notify the organ. -/
def evalGarnisheeNilReplyDeadlineVerdict (receivedDay : Day) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict receivedDay 5

inductive FrozenBankPaymentPurpose where
  | ordinaryThirdPartyPayment
  | salariesAndPayrollTaxesNoOtherFunds
  | exciseByAuthorizedWarehousekeeper
  | exciseByEnergyProductBuyer
  | reschedulingMaintenanceObligation
deriving DecidableEq, Repr

def isBankFreezePaymentAllowed : FrozenBankPaymentPurpose → Bool
  | .ordinaryThirdPartyPayment => false
  | _ => true

/-- `Art. 238(7)`: seizure exemption for low-value assets (`≤ enforcementCosts` or `< 1%` of debt `> 500,000 lei`). -/
def isArt238Para7AssetExemptFromSeizure (assetValueBani enforcementCostsBani totalDebtBani : Bani) : Bool :=
  decide (assetValueBani ≤ enforcementCostsBani) ||
  (decide (50000000 < totalDebtBani) && decide (assetValueBani * 100 < totalDebtBani))

inductive DistributionCreditorRank where
  | enforcementCosts       -- Art. 258(1) lit. a)
  | funeralExpenses        -- lit. b)
  | salariesPensionsInjury -- lit. c)
  | alimonyMaintenance     -- lit. d)
  | fiscalClaims           -- lit. e)
  | stateLoans             -- lit. f)
  | publicPropertyDamages  -- lit. g)
  | bankCommercialRent     -- lit. h)
  | otherClaims            -- lit. i)
deriving DecidableEq, Repr

def DistributionCreditorRank.orderNum : DistributionCreditorRank → Nat
  | .enforcementCosts => 0
  | .funeralExpenses => 1
  | .salariesPensionsInjury => 2
  | .alimonyMaintenance => 3
  | .fiscalClaims => 4
  | .stateLoans => 5
  | .publicPropertyDamages => 6
  | .bankCommercialRent => 7
  | .otherClaims => 8

/-- `Art. 261(1)`: 15-free-day deadline (under forfeiture) to file judicial enforcement challenge. -/
def evalEnforcementChallengeDeadlineVerdict (knowledgeDay : Day) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict knowledgeDay 15

/-! ## 5. Arts. 268–281^1 — Administrative Appeals (Resolves Div 16) -/

def appealStandardDays : Nat := 45
def appealFallbackMonths : Nat := 3

/-- `Art. 270(1)/(4)` administrative appeal deadline (`45` free days or `3` months fallback),
    holiday-guarded and rejecting invalid civil dates with `blockerInvalidCivilDate` (resolves **Div 16**). -/
def appealDeadlineVerdict (commDate : Core.Date) (hasArt46AppealInstructions : Bool) : Verdict Day :=
  if !commDate.isValid then .blocked blockerInvalidCivilDate
  else if hasArt46AppealInstructions then
    cpcFreeDaysDeadlineVerdict commDate.serial appealStandardDays
  else
    cpcMonthsDeadlineVerdict commDate appealFallbackMonths

/-- Evaluates whether an administrative appeal filed on `filingDay` is timely under `Art. 270(1)/(4)`.
    Resolves **Div 16**: rejects invalid dates AND pre-communication filings (`filingDay < commDate.serial`). -/
def isAppealTimelyVerdict (commDate : Core.Date) (hasArt46AppealInstructions : Bool)
    (filingDay : Day) : Verdict Bool :=
  Core.Verdict.map (fun dl => decide (commDate.serial ≤ filingDay && filingDay ≤ dl))
    (appealDeadlineVerdict commDate hasArt46AppealInstructions)

inductive IssuingTaxAuthority where
  | centralTaxAuthorityAnaf
  | localTaxAuthority
  | otherPublicTaxAuthority
deriving DecidableEq, Repr

inductive AppealCompetentOrgan where
  | ministryOfFinanceSpecializedStructure
  | issuingLocalTaxAuthority
  | issuingOtherPublicAuthority
deriving DecidableEq, Repr

/-- `Art. 272(1),(4),(5)`: exact statutory competence mapping for resolving administrative appeals. -/
def appealCompetentOrgan : IssuingTaxAuthority → AppealCompetentOrgan
  | .centralTaxAuthorityAnaf => .ministryOfFinanceSpecializedStructure
  | .localTaxAuthority => .issuingLocalTaxAuthority
  | .otherPublicTaxAuthority => .issuingOtherPublicAuthority

/-- `Art. 276(3)`: *non reformatio in peius* — resolution cannot worsen appellant's tax burden. -/
def isNonReformatioInPeiusRespected (challengedTaxBani resolvedTaxBani : Bani) : Bool :=
  decide (resolvedTaxBani ≤ challengedTaxBani)

/-- `Art. 276(5)`: 30-free-day deadline to request oral hearing (under forfeiture). -/
def evalAppealOralHearingDeadlineVerdict (registrationDay : Day) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict registrationDay 30

/-- `Art. 277(2)`: taxpayer-requested appeal suspension (max `6` months, once). -/
def canSuspendAppealOnRequest (priorSuspensions requestedMonths : Nat) : Bool :=
  priorSuspensions == 0 && decide (1 ≤ requestedMonths && requestedMonths ≤ 6)

/-- `Art. 278(1)`: filing an administrative appeal NEVER automatically suspends enforcement. -/
def isAppealAutoSuspendsEnforcement : Bool := false

inductive Art278SuspensionSubject where
  | pecuniary (contestedValueBani : Bani)
  | nonPecuniary
deriving DecidableEq, Repr

/-- `Art. 278(2)` exact 4-bracket progressive judicial security deposit (`cauțiune`) in `Rat` bani:
    `10%` (`≤ 10k lei`), `1k + 5%` (`≤ 100k`), `5.5k + 1%` (`≤ 1M`), `14.5k + 0.1%` (`> 1M`),
    or flat `1,000 lei` (`100,000` bani) for non-pecuniary acts. -/
def art278GuaranteeBaniRat (subj : Art278SuspensionSubject) : Rat :=
  match subj with
  | .nonPecuniary => 100000
  | .pecuniary v =>
      if v ≤ 0 then 0
      else if v ≤ 1000000 then
        (v : Rat) * ((10 : Rat) / 100)
      else if v ≤ 10000000 then
        (100000 : Rat) + ((v - 1000000 : Int) : Rat) * ((5 : Rat) / 100)
      else if v ≤ 100000000 then
        (550000 : Rat) + ((v - 10000000 : Int) : Rat) * ((1 : Rat) / 100)
      else
        (1450000 : Rat) + ((v - 100000000 : Int) : Rat) * ((1 : Rat) / 1000)

/-- `Art. 278(4)`: during court suspension (`Legea 554/2004`), central `Art. 176` & `Art. 181` penalties do not accrue. -/
def isCentralPenaltiesAccrueDuringArt278Suspension : Bool := false

/-- `Art. 278(4)`: net central-budget penalty accrual days excluding court-suspended days. -/
def evalArt278PenaltyAccrualDays (delayDays courtSuspendedDays : Nat) : Nat :=
  delayDays - courtSuspendedDays

/-- `Art. 278(5)`: 60-free-day deadline to file annulment action before `Art. 14` (`Legea 554/2004`) suspension lapses. -/
def art278_5LawsuitDeadlineVerdict (appealDecisionCommDay : Day) : Verdict Day :=
  cpcFreeDaysDeadlineVerdict appealDecisionCommDay 60

/-- `Art. 278(5)`: full statutory lapse evaluation on `evalDay` given optional `annulmentFiledOn`. -/
def evalArt278Para5SuspensionLapsedVerdict (appealDecisionCommDay : Day)
    (annulmentFiledOn : Option Day) (evalDay : Day) : Verdict Bool :=
  if evalDay < holidayTableMinDay then .blocked (.beforeCoverage holidayTableMinDay) else
  Core.Verdict.map
    (fun last =>
      match annulmentFiledOn with
      | some f => decide (last < f) && decide (last < evalDay)
      | none => decide (last < evalDay))
    (art278_5LawsuitDeadlineVerdict appealDecisionCommDay)

/-- `Art. 279(3)`: annulment-for-reexamination (*desființare*) may be ordered at most once. -/
def canOrderSettingAside (priorDesfiintari : Nat) : Bool :=
  priorDesfiintari == 0

/-- `Art. 279(4)-(4^1)`: maximum days to execute a *desființare* decision (`60/60/30`, or `240` personal verification). -/
def evalSettingAsideExecutionMaxDays (size : TaxpayerSize) (isPersonalFiscalVerification : Bool) : Nat :=
  if isPersonalFiscalVerification then 240
  else
    match size with
    | .large | .medium => 60
    | .other => 30

/-- `Art. 281(5)` + `Art. 75` (`CPC Art. 181(1) pct. 3 & (2)`): direct court access if appeal remains
    unresolved past `6` months (+ excluded `Art. 77(2)`/`Art. 277` suspension days), rolling weekends/holidays
    forward via `cpcMonthsDeadlineVerdict` / `evalNextWorkingDayVerdict` (resolves **J17**). -/
def canBypassAppealAfter6MonthsVerdict (filingDate : Core.Date)
    (excludedSuspensionDays : Nat) (evalDay : Day) : Verdict Bool :=
  if evalDay < holidayTableMinDay || (filingDate.isValid && filingDate.serial < holidayTableMinDay) then .blocked (.beforeCoverage holidayTableMinDay)
  else if excludedSuspensionDays == 0 then
    Core.Verdict.map (fun deadline => decide (deadline < evalDay)) (cpcMonthsDeadlineVerdict filingDate 6)
  else if !filingDate.isValid then .blocked blockerInvalidCivilDate
  else
    let rawEnd := addMonthsClamped filingDate 6 + (excludedSuspensionDays : Int)
    Core.Verdict.map (fun deadline => decide (deadline < evalDay)) (evalNextWorkingDayVerdict rawEnd)

/-! ## 6. Universal Theorems (Provenance, Calendar, Procedure, Arithmetic, Conservation, Monotonicity) -/

/-- Provenance theorem: pins `Legea nr. 207/2015` against `RoFiscal.Corpus.BatchCProvenance`, `CpfBridge`,
    and verifies all 72 article SHA-256 digests are non-zero, pairwise unique, and match `CpfBridge` on Arts. 75 & 174. -/
theorem cpf_provenance_verified :
    (findBatchCLawPin "legea_207_2015_cpf").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (cpfBatchCRawSha256, cpfBatchCKeyExtractSha256) ∧
    cpfLatestAmendmentDay = cpfConsolidatedDay ∧
    cpfRawSha256 = 0x9f414d06315940faf30c1058bf45f482327b1f7108188d9b6a58c47679ab9ab0 ∧
    cpfArticlePins.length = 72 ∧
    cpfArticlePins.all (fun p => decide (0 < p.textSha)) = true ∧
    uniqueStrings (cpfArticlePins.map (·.art)) = true ∧
    uniqueStrings (cpfArticlePins.map (·.domId)) = true ∧
    uniqueNats (cpfArticlePins.map (·.textSha)) = true ∧
    (cpfCites.find? (fun c => c.art == 75)).map (·.textSha) = findCpfArticleSha "75" ∧
    (cpfCites.find? (fun c => c.art == 174)).map (·.textSha) = findCpfArticleSha "174" := by
  decide +kernel

theorem cpcFreeDaysDeadline_ge (commDay : Day) (freeDays : Nat) (holidays : List Day) :
    commDay + (freeDays : Int) + 1 ≤ cpcFreeDaysDeadline commDay freeDays holidays :=
  nextWorkingDay_ge (commDay + (freeDays : Int) + 1) holidays

theorem cpfArt205CalendarDeadline_ge (startDay : Day) (days : Nat) (holidays : List Day) :
    startDay + (days : Int) ≤ cpfArt205CalendarDeadline startDay days holidays :=
  nextWorkingDay_ge (startDay + (days : Int)) holidays

theorem addWorkingDays_ge (workingDays : Nat) (d : Day) (holidays : List Day) :
    d + (workingDays : Int) ≤ addWorkingDays d workingDays holidays :=
  Procedure.CpfBridge.addWorkingDays_ge workingDays d holidays

/-- Universal theorem (`Art. 92(1)/(1^2)`): a natural person can NEVER be declared fiscally inactive under Art. 92. -/
theorem art92_natural_person_never_inactive (f : InactivityDeclarationFacts)
    (h : f.entityForm = .naturalPerson) :
    canDeclareInactiveVerdict f = .value false := by
  simp [canDeclareInactiveVerdict, InactivityDeclarationFacts.hasApplicableGround, h]

/-- Universal theorem (`Art. 92(1^1)`): an entity in simplified insolvency, bankruptcy, or dissolution
    cannot be declared inactive on any `Art. 92(1)` ground other than `lit. a)`. -/
theorem art92_insolvency_only_lit_a_for_para1 (f : InactivityDeclarationFacts)
    (hIns : f.insolvencyStatus = .simplifiedInsolvency ∨
            f.insolvencyStatus = .bankruptcy ∨
            f.insolvencyStatus = .dissolutionDecided)
    (hAlin1 : f.ground.isArt92_1_2 = false)
    (hNotA : f.ground ≠ .noFilingInSemester) :
    canDeclareInactiveVerdict f = .value false := by
  have hbeq : (f.ground == .noFilingInSemester) = false := beq_false_of_ne hNotA
  rcases hIns with h | h | h <;>
    simp [canDeclareInactiveVerdict, InactivityDeclarationFacts.hasApplicableGround, h, hAlin1, hbeq]

/-- Universal theorem (`Art. 92(8)`): insolvency/bankruptcy/dissolution reactivation succeeds
    iff the taxpayer requested it AND fulfilled all declarative obligations, on a day its ground was in force. -/
theorem art92_8_requires_request_and_filings (f : ReactivationFacts)
    (hIns : f.insolvencyStatus = .simplifiedInsolvency ∨
            f.insolvencyStatus = .bankruptcy ∨
            f.insolvencyStatus = .dissolutionDecided)
    (hDay : f.reactivationDay.any (!f.originalGround.canBeDeclaredOn ·) = false) :
    evalCanReactivate f = .value (f.requestedByTaxpayer && f.allFilingsFulfilled) := by
  unfold evalCanReactivate
  rw [hDay]
  rcases hIns with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · simp [h3]

/-- Universal theorem (`Art. 92(5^1)`): ordinary reactivation after `lit. b)` or `lit. c)` ALWAYS fails
    unless ANAF verifies operation at the declared fiscal domicile. -/
theorem art92_lit_bc_requires_domicile_check (f : ReactivationFacts)
    (hOrd : f.insolvencyStatus = .activeOrdinary)
    (hbc : f.originalGround = .evadesControlFakeDomicile ∨ f.originalGround = .notOperatingAtDomicile)
    (hno : f.anafVerifiedDomicileOperation = false) :
    evalCanReactivate f = .value false := by
  have hOther : ∀ day, f.originalGround.canBeDeclaredOn day = true := by
    intro day
    rcases hbc with h | h <;> rw [h] <;> rfl
  have hDay : f.reactivationDay.any (!f.originalGround.canBeDeclaredOn ·) = false := by simp [hOther]
  unfold evalCanReactivate
  rw [hDay]
  rcases hbc with h1 | h2
  · simp [hOrd, h1, hno]
  · simp [hOrd, h2, hno]

/-- Provenance alignment (`Art. 126(1)-(2)`): `180/90/45` primary & `360/180/90` double limits match `Corpus.BatchCProvenance`. -/
theorem art126_limits_match_provenance :
    inspectionMaxDurationDays { size := .large, hasSecondaryEstablishments := false, isNonResident := false } =
      cpfInspectionMaxDaysLarge ∧
    inspectionMaxDurationDays { size := .medium, hasSecondaryEstablishments := false, isNonResident := false } =
      cpfInspectionMaxDaysMedium ∧
    inspectionMaxDurationDays { size := .other, hasSecondaryEstablishments := false, isNonResident := false } =
      cpfInspectionMaxDaysOther ∧
    inspectionDoubleDurationLimit { size := .large, hasSecondaryEstablishments := false, isNonResident := false } = 360 ∧
    inspectionDoubleDurationLimit { size := .medium, hasSecondaryEstablishments := false, isNonResident := false } = 180 ∧
    inspectionDoubleDurationLimit { size := .other, hasSecondaryEstablishments := false, isNonResident := false } = 90 ∧
    appealStandardDays = cpfAppealDays := by
  decide +kernel

/-- Universal theorem (`Art. 126(1)(a)`): secondary establishments OR non-resident status promotes
    ANY taxpayer to `180` days primary / `360` days double duration. -/
theorem art126_secondary_or_nonresident_gives_180_360 (p : TaxpayerInspectionProfile)
    (h : p.hasSecondaryEstablishments = true ∨ p.isNonResident = true) :
    inspectionMaxDurationDays p = 180 ∧ inspectionDoubleDurationLimit p = 360 := by
  unfold inspectionDoubleDurationLimit inspectionMaxDurationDays
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Universal theorem (`Art. 127(7)` & `Art. 130(2)`): legal suspensions and `Art. 9(3)(b)` hearing periods
    never increase effective inspection duration. -/
theorem art127_suspension_le_gross (startDay evalDay : Day)
    (suspensions art9HearingIntervals : List (Day × Day)) :
    effectiveInspectionDays startDay evalDay suspensions art9HearingIntervals ≤
      effectiveInspectionDays startDay evalDay [] [] := by
  unfold effectiveInspectionDays
  split
  · exact Nat.le_refl 0
  · simp [clippedSuspensionDays, unionLength, mergeIntervals, sortIntervalsByStart, intervalsTotalLength]

/-- Universal theorem (`Art. 126(2)-(3)`): strictly past `2 * maxDuration`, tax inspection terminates
    without decision AND loses `Art. 111(2)(b)` prescription suspension. -/
theorem art126_2_double_duration_terminates (p : TaxpayerInspectionProfile)
    (startDay evalDay : Day) (suspensions art9HearingIntervals : List (Day × Day))
    (h : inspectionDoubleDurationLimit p < effectiveInspectionDays startDay evalDay suspensions art9HearingIntervals) :
    let st := evalInspectionDuration p startDay evalDay suspensions art9HearingIntervals
    st = .terminatedDoubleDuration ∧
    isInspectionMayIssueDecision st = false ∧
    isArt111Para2LitBSuspensionPreservedByInspection st = false := by
  unfold evalInspectionDuration inspectionDoubleDurationLimit at *
  have h1 : ¬(effectiveInspectionDays startDay evalDay suspensions art9HearingIntervals ≤ inspectionMaxDurationDays p) := by omega
  have h2 : ¬(effectiveInspectionDays startDay evalDay suspensions art9HearingIntervals ≤ 2 * inspectionMaxDurationDays p) := by omega
  simp [h1, h2, isInspectionMayIssueDecision, isArt111Para2LitBSuspensionPreservedByInspection]

/-- Universal theorem (`Art. 126(2)`): a second resumption (`priorResumptions ≥ 1`) is ALWAYS barred. -/
theorem art126_2_max_one_resumption (prior : Nat) (hSup hPres : Bool) (h : 1 ≤ prior) :
    canResumeTerminatedInspection prior hSup hPres = false := by
  unfold canResumeTerminatedInspection
  cases prior with
  | zero => omega
  | succ _ => rfl

/-- Universal theorem (`Art. 149(4)`): documentary-check decision without hearing or written waiver is NULL. -/
theorem art149_4_null_without_hearing_or_waiver :
    isArt149Para4DocCheckDecisionNotNull false false = false := rfl

/-- Universal theorem (`Art. 197(1)`): for ordinary fiscal principal, full Treasury-cash or bank/insurance
    guarantee yields exact `0.015%/day` (`3/4` of standard `0.02%/day`), strictly cheaper for every positive
    principal and day count. -/
theorem art197_preferential_rate_is_three_quarters_and_strictly_cheaper
    (principalBani : Bani) (days : Nat) (hp : 0 < principalBani) (hd : 0 < days) :
    ∃ (pref std : Rat),
      evalClassicInterestDueRat .ordinaryFiscalPrincipal principalBani days .bankLetterOrInsurance = .value pref ∧
      evalClassicInterestDueRat .ordinaryFiscalPrincipal principalBani days .debtorAssetSeizure = .value std ∧
      pref = std * ((3 : Rat) / 4) ∧
      pref < std := by
  have hnotle : ¬(principalBani ≤ 0) := by grind
  refine ⟨(principalBani : Rat) * (days : Rat) * classicPreferentialDailyRate.toRat,
          (principalBani : Rat) * (days : Rat) * classicStandardDailyRate.toRat, ?_, ?_, ?_, ?_⟩
  · unfold evalClassicInterestDueRat classicDailyInterestRate ClassicGuaranteeForm.isAllLiquidOrBank
    simp [hnotle]
  · unfold evalClassicInterestDueRat classicDailyInterestRate ClassicGuaranteeForm.isAllLiquidOrBank
    simp [hnotle]
  · unfold classicPreferentialDailyRate classicStandardDailyRate Rate.toRat
    have hr : ((15 : Nat) : Rat) / ((100000 : Nat) : Rat) =
        (((2 : Nat) : Rat) / ((10000 : Nat) : Rat)) * ((3 : Rat) / 4) := by decide +kernel
    rw [hr, ← Rat.mul_assoc]
  · unfold classicPreferentialDailyRate classicStandardDailyRate Rate.toRat
    have hlt : ((15 : Nat) : Rat) / ((100000 : Nat) : Rat) <
        ((2 : Nat) : Rat) / ((10000 : Nat) : Rat) := by decide +kernel
    have hpRat : (0 : Rat) < (principalBani : Rat) := Rat.intCast_lt_intCast.mpr hp
    have hdRat : (0 : Rat) < (days : Rat) := Rat.natCast_lt_natCast.mpr hd
    exact Rat.mul_lt_mul_of_pos_left hlt (Rat.mul_pos hpRat hdRat)

/-- Universal theorem (`Arts. 173(2), 197(1),(5), 209^7(1),(5),(6)` — **J18, R13 & U06**): contraventional fines and
    `Art. 173(2)` exempt sums ALWAYS accrue `0` interest under both classic and ordinary simplified rescheduling,
    EU-funds claim titles ALWAYS block onto `OUG nr. 66/2011`, other-authority special-regime claims ALWAYS block onto
    `blockerSpecialInterestRegimeArt197_5`, and debtors in insolvency observation/reorganization ALWAYS block onto
    `blockerInsolvencyInterestRegimeArt209_7_6`. -/
theorem art173_2_fines_zero_interest_and_eu_funds_blocked
    (asOf : Day) (principalBani : Bani) (days : Nat) (form : ClassicGuaranteeForm)
    (oblClass : ObligationInterestClass) (hasOf : ymd 2025 1 1 ≤ asOf) :
    evalClassicInterestDueRat .contraventionalFine principalBani days form = .value 0 ∧
    evalClassicInterestDueRat .nonInterestExemptArt173_2 principalBani days form = .value 0 ∧
    evalSimplifiedInterestDueRat asOf .contraventionalFine principalBani days false = .value 0 ∧
    evalSimplifiedInterestDueRat asOf .nonInterestExemptArt173_2 principalBani days false = .value 0 ∧
    evalClassicInterestDueRat .euFundsTitle principalBani days form = .blocked blockerExternalRegimeOug66_2011 ∧
    evalSimplifiedInterestDueRat asOf .euFundsTitle principalBani days false = .blocked blockerExternalRegimeOug66_2011 ∧
    evalClassicInterestDueRat .otherAuthoritySpecialRegime principalBani days form =
      .blocked blockerSpecialInterestRegimeArt197_5 ∧
    evalSimplifiedInterestDueRat asOf .otherAuthoritySpecialRegime principalBani days false =
      .blocked blockerSpecialInterestRegimeArt197_5 ∧
    evalSimplifiedInterestDueRat asOf oblClass principalBani days true =
      .blocked blockerInsolvencyInterestRegimeArt209_7_6 := by
  have h : ¬ asOf < holidayTableMinDay := Int.not_lt.mpr hasOf
  refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, rfl, ?_, ?_⟩ <;> simp [evalSimplifiedInterestDueRat, h]

/-- Universal theorem (`Art. 193(13)-(14)`): cash/bank/insurance guarantees incur `0%` surcharge and
    never exceed asset-backed guarantee requirements for any non-49 duration. -/
theorem art193_cash_never_exceeds_asset_guarantee
    (r i dp enc months : Nat) (g : Rat)
    (hAsset : classicRequiredGuaranteeBaniRatVerdict r i dp enc .debtorAssetSeizure months = .value g) :
    classicRequiredGuaranteeBaniRatVerdict r i dp enc .treasuryCash months =
      .value ((r : Rat) + (i : Rat) + (dp : Rat)) ∧
    (r : Rat) + (i : Rat) + (dp : Rat) ≤ g := by
  refine ⟨rfl, ?_⟩
  simp only [classicRequiredGuaranteeBaniRatVerdict, ClassicGuaranteeForm.isAllLiquidOrBank,
    Bool.false_eq_true, ↓reduceIte, art193AssetSurchargePctVerdict] at hAsset
  repeat' split at hAsset
  all_goals simp only [Core.Verdict.map, Verdict.value.injEq, reduceCtorEq] at hAsset
  all_goals
    subst hAsset
    have hr : (0 : Rat) ≤ (r : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le r)
    have he : (0 : Rat) ≤ (enc : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le enc)
    grind

/-- Universal theorem (`Art. 184(1),(8)`): any granted classic rescheduling duration satisfies `1 ≤ m ≤ req ∧ m ≤ 60`. -/
theorem art184_classic_grant_bounded (f : ClassicEligibilityFacts) (m : Nat)
    (h : classicMaxGrantableMonthsVerdict f = .value (some m)) :
    1 ≤ m ∧ m ≤ f.requestedMonths ∧ m ≤ 60 := by
  unfold classicMaxGrantableMonthsVerdict at h
  dsimp only at h
  generalize (match f.guaranteePosition with
    | .lowFiscalRiskArt206 => true
    | _ => f.hasFinancialDifficultyAndCapacity) = finOk at h
  split at h
  · cases h
  · next hcond =>
      have hreqPos : 1 ≤ f.requestedMonths := by
        cases hr : f.requestedMonths with
        | zero => simp [hr] at hcond
        | succ _ => omega
      unfold classicMaxMonthsVerdict at h
      split at h
      all_goals first
        | (simp only [Core.Verdict.map, Verdict.value.injEq, Option.some.injEq] at h; omega)
        | (split at h
           all_goals first
             | (simp only [Core.Verdict.map, Verdict.value.injEq, Option.some.injEq] at h; omega)
             | (split at h
                all_goals simp only [Core.Verdict.map, Verdict.value.injEq, Option.some.injEq, reduceCtorEq] at h
                all_goals omega))

private theorem totalDebtLines_cons (l : SimplifiedDebtLine) (ls : List SimplifiedDebtLine) :
    totalDebtLinesBani (l :: ls) = l.amountBani + totalDebtLinesBani ls := by
  unfold totalDebtLinesBani
  simp only [List.foldl]
  suffices ∀ (xs : List SimplifiedDebtLine) (acc : Nat),
      xs.foldl (fun a x => a + x.amountBani) acc = acc + xs.foldl (fun a x => a + x.amountBani) 0 by
    rw [this ls (0 + l.amountBani)]; omega
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons y ys ih =>
      intro acc
      simp only [List.foldl]
      rw [ih (acc + y.amountBani), ih (0 + y.amountBani)]
      omega

private theorem eligibleDebtLinesBani_le_total (filedOn : Day) (ls : List SimplifiedDebtLine) :
    eligibleDebtLinesBani filedOn ls ≤ totalDebtLinesBani ls := by
  unfold eligibleDebtLinesBani
  induction ls with
  | nil => simp [totalDebtLinesBani]
  | cons l rest ih =>
      simp only [List.filter_cons]
      rw [totalDebtLines_cons]
      split
      · change totalDebtLinesBani (l :: rest.filter (fun x => !x.isExcludedOn filedOn)) ≤ _
        rw [totalDebtLines_cons]
        change l.amountBani + (rest.filter (fun x => !x.isExcludedOn filedOn)).foldl (fun acc x => acc + x.amountBani) 0 ≤ _
        omega
      · omega

/-- Universal theorem (`Art. 209^1(1),(6),(7^1)`): any granted simplified rescheduling satisfies
    `1 ≤ m ≤ 12`, `m ≤ requestedMonths`, and `amt ≤ totalDebtLinesBani f.debtLines`. -/
theorem art209_1_simplified_grant_bounded (f : SimplifiedApplicationFacts) (amt m : Nat)
    (h : simplifiedGrantVerdict f = .value (some (amt, m))) :
    1 ≤ m ∧ m ≤ 12 ∧ m ≤ f.requestedMonths ∧ amt ≤ totalDebtLinesBani f.debtLines := by
  have heligLe : eligibleDebtLinesBani f.filedOn.serial f.debtLines ≤ totalDebtLinesBani f.debtLines :=
    eligibleDebtLinesBani_le_total f.filedOn.serial f.debtLines
  unfold simplifiedGrantVerdict at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      cases hsen : simplifiedSeniorityVerdict f with
      | blocked _ => simp [hsen, Core.Verdict.bind] at h
      | ask _ _ _ => simp [hsen, Core.Verdict.bind] at h
      | value senOk =>
          simp only [hsen, Core.Verdict.bind] at h
          have hreqPos : 1 ≤ f.requestedMonths := by
            cases hr : f.requestedMonths with
            | zero => simp [hr] at h
            | succ _ => omega
          generalize (if law170_2026_effDay ≤ f.resolutionDay then !f.inInsolvencyPrevention else true) = insPrevOk at h
          generalize (if og31_2022_effDay ≤ f.resolutionDay then !f.mustPayInTermToKeepAuthorizationArt209_1_6_g else true) = authBarOk at h
          generalize (if law239_2025_simplifiedEffDay < f.filedOn.serial then
              f.excludedObligationsPaidArt209_1_6_1 &&
              !(f.debtLines.any (fun l => l.amountBani > 0 && (l.isPriorRevoked_a || l.isStateAid_f)))
            else true) = art61Ok at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · simp only [Verdict.value.injEq, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                unfold evalSimplifiedMaxMonths
                omega
              · split at h
                · cases h
                · simp only [Verdict.value.injEq, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  unfold evalSimplifiedMaxMonths
                  omega

/-- Universal theorem (`Art. 209^7(1)` & `Art. 209^10(1)`): under live law (`≥ 2023-04-06`), simplified
    daily interest equals `CpfBridge.evalArt174DailyRate` (`0.02%/day`) and a second maintenance is always barred. -/
theorem art209_live_rate_and_single_maintenance (asOf : Day) (hLive : oug20_2023_effDay ≤ asOf)
    (cause : SimplifiedLossCause) (prior : Nat) (hPrior : 1 ≤ prior) (b : Bool) :
    (simplifiedDailyInterestRate asOf).toRat = evalArt174DailyRate.toRat ∧
    canMaintainSimplifiedRescheduling cause prior b = false := by
  constructor
  · unfold simplifiedDailyInterestRate evalArt174DailyRate Rate.toRat
    simp [hLive]
  · unfold canMaintainSimplifiedRescheduling
    cases prior with
    | zero => omega
    | succ _ => simp

private theorem totalAllocated_cons (e : AllocationEntry) (es : List AllocationEntry) :
    totalAllocatedBani (e :: es) = e.paidBani + totalAllocatedBani es := by
  unfold totalAllocatedBani
  simp only [List.foldl]
  suffices ∀ (xs : List AllocationEntry) (acc : Nat),
      xs.foldl (fun a x => a + x.paidBani) acc = acc + xs.foldl (fun a x => a + x.paidBani) 0 by
    rw [this es (0 + e.paidBani)]; omega
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons y ys ih =>
      intro acc
      simp only [List.foldl]
      rw [ih (acc + y.paidBani), ih (0 + y.paidBani)]
      omega

private theorem totalObligations_cons (o : FiscalObligation) (os : List FiscalObligation) :
    totalObligationsBani (o :: os) = o.amountBani + totalObligationsBani os := by
  unfold totalObligationsBani
  simp only [List.foldl]
  suffices ∀ (xs : List FiscalObligation) (acc : Nat),
      xs.foldl (fun a x => a + x.amountBani) acc = acc + xs.foldl (fun a x => a + x.amountBani) 0 by
    rw [this os (0 + o.amountBani)]; omega
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons y ys ih =>
      intro acc
      simp only [List.foldl]
      rw [ih (acc + y.amountBani), ih (0 + y.amountBani)]
      omega

private theorem allocateSortedAux_conserves_and_bounds :
    ∀ (obs : List FiscalObligation) (budget : Nat),
      let r := allocateSortedAux budget obs
      totalAllocatedBani r.1 + r.2 = budget ∧
      totalAllocatedBani r.1 ≤ totalObligationsBani obs
  | [], budget => by simp [allocateSortedAux, totalAllocatedBani, totalObligationsBani]
  | ob :: rest, budget => by
      simp only [allocateSortedAux]
      have ih := allocateSortedAux_conserves_and_bounds rest (budget - min budget ob.amountBani)
      dsimp only at ih ⊢
      rw [totalAllocated_cons, totalObligations_cons]
      simp only
      omega

private theorem insertObligation_sum (ctx : ExtinguishmentContext) (isFee : Bool)
    (choice : Art165TaxpayerChoice) (x : FiscalObligation) (xs : List FiscalObligation) :
    totalObligationsBani (insertObligation ctx isFee choice x xs) = x.amountBani + totalObligationsBani xs := by
  induction xs with
  | nil => simp [insertObligation, totalObligationsBani]
  | cons y ys ih =>
      unfold insertObligation
      split
      · rw [totalObligations_cons, totalObligations_cons]
      · rw [totalObligations_cons, totalObligations_cons, ih]; omega

private theorem sortObligations_sum (ctx : ExtinguishmentContext) (isFee : Bool)
    (choice : Art165TaxpayerChoice) (xs : List FiscalObligation) :
    totalObligationsBani (sortObligationsArt165 ctx isFee choice xs) = totalObligationsBani xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold sortObligationsArt165
      rw [insertObligation_sum, ih, totalObligations_cons]

private theorem filter_sum_le (p : FiscalObligation → Bool) (xs : List FiscalObligation) :
    totalObligationsBani (xs.filter p) ≤ totalObligationsBani xs := by
  induction xs with
  | nil => simp [totalObligationsBani]
  | cons y ys ih =>
      simp only [List.filter_cons]
      rw [totalObligations_cons]
      split
      · rw [totalObligations_cons]; omega
      · omega

private theorem totalAllocated_append (xs ys : List AllocationEntry) :
    totalAllocatedBani (xs ++ ys) = totalAllocatedBani xs + totalAllocatedBani ys := by
  induction xs with
  | nil => simp [totalAllocatedBani]
  | cons e es ih =>
      simp only [List.cons_append]
      rw [totalAllocated_cons, totalAllocated_cons, ih]
      omega

private theorem totalAllocated_zeroEntries (obs : List FiscalObligation) :
    totalAllocatedBani (zeroEntries obs) = 0 := by
  induction obs with
  | nil => simp [zeroEntries, totalAllocatedBani]
  | cons o os ih =>
      simp only [zeroEntries, List.map_cons] at ih ⊢
      rw [totalAllocated_cons]
      exact Nat.zero_add _ ▸ ih

private theorem insertByAge_sum (x : FiscalObligation) (xs : List FiscalObligation) :
    totalObligationsBani (insertByAge x xs) = x.amountBani + totalObligationsBani xs := by
  induction xs with
  | nil => simp [insertByAge, totalObligationsBani]
  | cons y ys ih =>
      unfold insertByAge
      split
      · rw [totalObligations_cons, totalObligations_cons]
      · rw [totalObligations_cons, totalObligations_cons, ih]; omega

private theorem sortByAge_sum (xs : List FiscalObligation) :
    totalObligationsBani (sortByAge xs) = totalObligationsBani xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold sortByAge
      rw [insertByAge_sum, ih, totalObligations_cons]

private def sumGroups : List (Nat × List FiscalObligation) → Nat
  | [] => 0
  | (_, gObs) :: rest => totalObligationsBani gObs + sumGroups rest

private theorem insertGroupByTaxType_sum (ob : FiscalObligation)
    (gs : List (Nat × List FiscalObligation)) :
    sumGroups (insertGroupByTaxType ob gs) = ob.amountBani + sumGroups gs := by
  induction gs with
  | nil =>
      simp [insertGroupByTaxType, sumGroups, totalObligationsBani]
  | cons g rest ih =>
      rcases g with ⟨tid, xs⟩
      unfold insertGroupByTaxType
      split
      · simp only [sumGroups]; rw [totalObligations_cons]; omega
      · split
        · simp only [sumGroups, totalObligationsBani, List.foldl]; omega
        · simp only [sumGroups, ih]; omega

private theorem groupByTaxType_sum (xs : List FiscalObligation) :
    sumGroups (groupByTaxType xs) = totalObligationsBani xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold groupByTaxType
      rw [insertGroupByTaxType_sum, ih, totalObligations_cons]

private theorem foldl_shares_add (budget tierSum : Nat) :
    ∀ (gs : List (Nat × List FiscalObligation)) (acc : Nat),
      gs.foldl (fun a g => a + (budget * totalObligationsBani g.2) / tierSum) acc =
      acc + gs.foldl (fun a g => a + (budget * totalObligationsBani g.2) / tierSum) 0
  | [], acc => by simp
  | g :: rest, acc => by
      simp only [List.foldl]
      rw [foldl_shares_add budget tierSum rest (acc + (budget * totalObligationsBani g.2) / tierSum),
          foldl_shares_add budget tierSum rest (0 + (budget * totalObligationsBani g.2) / tierSum)]
      omega

private theorem allocateProportionalGroups_conserves_and_bounds (budget tierSum : Nat) :
    ∀ (gs : List (Nat × List FiscalObligation)) (es : List AllocationEntry) (rem : Nat),
      allocateProportionalGroups budget tierSum gs = .value (es, rem) →
      totalAllocatedBani es + rem =
        gs.foldl (fun a g => a + (budget * totalObligationsBani g.2) / tierSum) 0 ∧
      totalAllocatedBani es ≤ sumGroups gs
  | [], es, rem, h => by
      simp only [allocateProportionalGroups, Verdict.value.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [totalAllocatedBani, sumGroups]
  | (tid, gObs) :: rest, es, rem, h => by
      unfold allocateProportionalGroups at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hrec : allocateProportionalGroups budget tierSum rest with
          | blocked _ => simp [hrec, Core.Verdict.bind] at h
          | ask _ _ _ => simp [hrec, Core.Verdict.bind] at h
          | value pair =>
              rcases pair with ⟨eRest, remRest⟩
              simp only [hrec, Core.Verdict.bind, Verdict.value.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have ih := allocateProportionalGroups_conserves_and_bounds budget tierSum rest eRest remRest hrec
              have hg := allocateSortedAux_conserves_and_bounds (sortByAge gObs)
                ((budget * totalObligationsBani gObs) / tierSum)
              dsimp only at hg
              rw [sortByAge_sum] at hg
              rw [totalAllocated_append]
              simp only [List.foldl, sumGroups]
              rw [foldl_shares_add budget tierSum rest (0 + (budget * totalObligationsBani gObs) / tierSum)]
              omega

private theorem allocateSingleAccountTier_conserves_and_bounds (budget : Nat)
    (tierObs : List FiscalObligation) (es : List AllocationEntry) (rem : Nat)
    (h : allocateSingleAccountTier budget tierObs = .value (es, rem)) :
    totalAllocatedBani es + rem = budget ∧
    totalAllocatedBani es ≤ totalObligationsBani tierObs := by
  unfold allocateSingleAccountTier at h
  dsimp only at h
  split at h
  · simp only [Verdict.value.injEq] at h
    have hc := allocateSortedAux_conserves_and_bounds (sortByAge tierObs) budget
    dsimp only at hc
    rw [h, sortByAge_sum] at hc
    exact hc
  · split at h
    · split at h
      · cases h
      · simp only [Verdict.value.injEq] at h
        have hc := allocateSortedAux_conserves_and_bounds (sortByAge tierObs) budget
        dsimp only at hc
        rw [h, sortByAge_sum] at hc
        exact hc
    · split at h
      · cases h
      · next htot =>
          have htotEq :
              (groupByTaxType tierObs).foldl
                (fun acc g => acc + (budget * totalObligationsBani g.2) / totalObligationsBani (sortByAge tierObs)) 0 =
              budget := by
            simpa using htot
          have hp := allocateProportionalGroups_conserves_and_bounds budget
            (totalObligationsBani (sortByAge tierObs)) (groupByTaxType tierObs) es rem h
          rw [htotEq, groupByTaxType_sum] at hp
          exact hp

private def sumTiers : List (List FiscalObligation) → Nat
  | [] => 0
  | t :: ts => totalObligationsBani t + sumTiers ts

private theorem allocateSingleAccountTiers_conserves_and_bounds :
    ∀ (tiers : List (List FiscalObligation)) (budget : Nat) (es : List AllocationEntry) (rem : Nat),
      allocateSingleAccountTiers budget tiers = .value (es, rem) →
      totalAllocatedBani es + rem = budget ∧
      totalAllocatedBani es ≤ sumTiers tiers
  | [], budget, es, rem, h => by
      simp only [allocateSingleAccountTiers, Verdict.value.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [totalAllocatedBani, sumTiers]
  | t :: ts, budget, es, rem, h => by
      unfold allocateSingleAccountTiers at h
      cases ht : allocateSingleAccountTier budget t with
      | blocked _ => simp [ht, Core.Verdict.bind] at h
      | ask _ _ _ => simp [ht, Core.Verdict.bind] at h
      | value p1 =>
          rcases p1 with ⟨eT, remT⟩
          simp only [ht, Core.Verdict.bind] at h
          cases hts : allocateSingleAccountTiers remT ts with
          | blocked _ => simp [hts, Core.Verdict.bind] at h
          | ask _ _ _ => simp [hts, Core.Verdict.bind] at h
          | value p2 =>
              rcases p2 with ⟨eRest, remFinal⟩
              simp only [hts, Core.Verdict.bind, Verdict.value.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := allocateSingleAccountTier_conserves_and_bounds budget t eT remT ht
              have h2 := allocateSingleAccountTiers_conserves_and_bounds ts remT eRest remFinal hts
              rw [totalAllocated_append]
              simp only [sumTiers]
              omega

private theorem singleAccountTiers_sum (xs : List FiscalObligation) :
    sumTiers
      [ xs.filter (fun o => singleAccountTier o.kind == 0),
        xs.filter (fun o => singleAccountTier o.kind == 1),
        xs.filter (fun o => singleAccountTier o.kind == 2),
        xs.filter (fun o => singleAccountTier o.kind == 3),
        xs.filter (fun o => singleAccountTier o.kind == 4),
        xs.filter (fun o => singleAccountTier o.kind == 5) ] =
    totalObligationsBani xs := by
  induction xs with
  | nil => simp [sumTiers, totalObligationsBani]
  | cons o os ih =>
      simp only [List.filter_cons]
      rw [totalObligations_cons]
      cases o.kind <;>
        simp [singleAccountTier, sumTiers, totalObligations_cons] at ih ⊢ <;>
        omega

private theorem filter_partition_sum (p : FiscalObligation → Bool) (xs : List FiscalObligation) :
    totalObligationsBani (xs.filter p) + totalObligationsBani (xs.filter (fun o => !(p o))) =
    totalObligationsBani xs := by
  induction xs with
  | nil => simp [totalObligationsBani]
  | cons o os ih =>
      simp only [List.filter_cons]
      rw [totalObligations_cons]
      cases p o <;> simp [totalObligations_cons] <;> omega

private theorem insertGroupByBudget_sum (ob : FiscalObligation) (gs : List (Nat × List FiscalObligation)) :
    sumGroups (insertGroupByBudget ob gs) = ob.amountBani + sumGroups gs := by
  induction gs with
  | nil =>
      simp [insertGroupByBudget, sumGroups, totalObligationsBani]
  | cons g rest ih =>
      rcases g with ⟨bid, xs⟩
      unfold insertGroupByBudget
      split
      · simp only [sumGroups]; rw [totalObligations_cons]; omega
      · split
        · simp only [sumGroups, totalObligationsBani, List.foldl]; omega
        · simp only [sumGroups, ih]; omega

private theorem groupByBudget_sum (xs : List FiscalObligation) :
    sumGroups (groupByBudget xs) = totalObligationsBani xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      unfold groupByBudget
      rw [insertGroupByBudget_sum, ih, totalObligations_cons]

private theorem allocateSingleBudget_conserves_and_bounds (budget : Nat)
    (bObs : List FiscalObligation) (es : List AllocationEntry) (rem : Nat)
    (h : allocateSingleBudget budget bObs = .value (es, rem)) :
    totalAllocatedBani es + rem = budget ∧
    totalAllocatedBani es ≤ totalObligationsBani bObs := by
  unfold allocateSingleBudget singleBudgetTiers at h
  have hc := allocateSingleAccountTiers_conserves_and_bounds _ budget es rem h
  rw [singleAccountTiers_sum] at hc
  exact hc

private theorem allocateProportionalBudgets_conserves_and_bounds (budget grandSum : Nat) :
    ∀ (bgs : List (Nat × List FiscalObligation)) (es : List AllocationEntry) (rem : Nat),
      allocateProportionalBudgets budget grandSum bgs = .value (es, rem) →
      totalAllocatedBani es + rem =
        bgs.foldl (fun a g => a + (budget * totalObligationsBani g.2) / grandSum) 0 ∧
      totalAllocatedBani es ≤ sumGroups bgs
  | [], es, rem, h => by
      simp only [allocateProportionalBudgets, Verdict.value.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [totalAllocatedBani, sumGroups]
  | (bid, bObs) :: rest, es, rem, h => by
      unfold allocateProportionalBudgets at h
      dsimp only at h
      split at h
      · cases h
      · cases hb : allocateSingleBudget ((budget * totalObligationsBani bObs) / grandSum) bObs with
        | blocked _ => simp [hb, Core.Verdict.bind] at h
        | ask _ _ _ => simp [hb, Core.Verdict.bind] at h
        | value p1 =>
            rcases p1 with ⟨eB, remB⟩
            simp only [hb, Core.Verdict.bind] at h
            cases hr : allocateProportionalBudgets budget grandSum rest with
            | blocked _ => simp [hr, Core.Verdict.bind] at h
            | ask _ _ _ => simp [hr, Core.Verdict.bind] at h
            | value p2 =>
                rcases p2 with ⟨eRest, remRest⟩
                simp only [hr, Core.Verdict.bind, Verdict.value.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have h1 := allocateSingleBudget_conserves_and_bounds _ bObs eB remB hb
                have h2 := allocateProportionalBudgets_conserves_and_bounds budget grandSum rest eRest remRest hr
                rw [totalAllocated_append]
                simp only [List.foldl, sumGroups]
                rw [foldl_shares_add budget grandSum rest (0 + (budget * totalObligationsBani bObs) / grandSum)]
                omega

private theorem allocateSingleAccountByBudgetPhase_conserves_and_bounds (budget : Nat)
    (obs : List FiscalObligation) (es : List AllocationEntry) (rem : Nat)
    (h : allocateSingleAccountByBudgetPhase budget obs = .value (es, rem)) :
    totalAllocatedBani es + rem = budget ∧
    totalAllocatedBani es ≤ totalObligationsBani obs := by
  unfold allocateSingleAccountByBudgetPhase at h
  dsimp only at h
  split at h
  · simp only [Verdict.value.injEq] at h
    have hc := allocateSortedAux_conserves_and_bounds (sortByAge obs) budget
    dsimp only at hc
    rw [h, sortByAge_sum] at hc
    exact hc
  · split at h
    · exact allocateSingleBudget_conserves_and_bounds budget obs es rem h
    · split at h
      · cases h
      · next htot =>
          have htotEq :
              (groupByBudget obs).foldl
                (fun acc g => acc + (budget * totalObligationsBani g.2) / totalObligationsBani obs) 0 =
              budget := by
            simpa using htot
          have hp := allocateProportionalBudgets_conserves_and_bounds budget
            (totalObligationsBani obs) (groupByBudget obs) es rem h
          rw [htotEq, groupByBudget_sum] at hp
          exact hp

private theorem allocateSingleAccountByBudget_conserves_and_bounds (budget : Nat)
    (obs : List FiscalObligation) (es : List AllocationEntry) (rem : Nat)
    (h : allocateSingleAccountByBudget budget obs = .value (es, rem)) :
    totalAllocatedBani es + rem = budget ∧
    totalAllocatedBani es ≤ totalObligationsBani obs := by
  unfold allocateSingleAccountByBudget at h
  dsimp only at h
  cases h1 : allocateSingleAccountByBudgetPhase budget (obs.filter (fun o => o.kind != .futureDue)) with
  | blocked _ => simp [h1, Core.Verdict.bind] at h
  | ask _ _ _ => simp [h1, Core.Verdict.bind] at h
  | value p1 =>
      rcases p1 with ⟨eDue, remAfterDue⟩
      simp only [h1, Core.Verdict.bind] at h
      cases h2 : allocateSingleAccountByBudgetPhase remAfterDue (obs.filter (fun o => o.kind == .futureDue)) with
      | blocked _ => simp [h2, Core.Verdict.bind] at h
      | ask _ _ _ => simp [h2, Core.Verdict.bind] at h
      | value p2 =>
          rcases p2 with ⟨eFut, remFinal⟩
          simp only [h2, Core.Verdict.bind, Verdict.value.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hc1 := allocateSingleAccountByBudgetPhase_conserves_and_bounds budget _ eDue remAfterDue h1
          have hc2 := allocateSingleAccountByBudgetPhase_conserves_and_bounds remAfterDue _ eFut remFinal h2
          have hPart :
              totalObligationsBani (obs.filter (fun o => o.kind == .futureDue)) +
              totalObligationsBani (obs.filter (fun o => o.kind != .futureDue)) =
              totalObligationsBani obs := by
            have hp := filter_partition_sum (fun o => o.kind == .futureDue) obs
            simpa [bne] using hp
          rw [totalAllocated_append]
          omega

private theorem allocateSingleAccountTail_conserves_and_bounds
    (choice : Art165TaxpayerChoice) (paymentBani totalElig : Nat)
    (prefixEntries : List AllocationEntry) (remBudget : Nat) (remObs : List FiscalObligation)
    (res : AllocationResult)
    (hPreCons : totalAllocatedBani prefixEntries + remBudget = paymentBani)
    (hPreBound : totalAllocatedBani prefixEntries + totalObligationsBani remObs ≤ totalElig)
    (hMatch :
      (match choice with
        | .byInspectionOrFineIdArt165_8 selId =>
            if hasAmbiguousAgeTieAux remBudget none 0 0 (sortByAge (remObs.filter (fun o => o.id == selId))) = true then
              Verdict.blocked blockerAmbiguousArt165EqualAgeTie
            else
              Core.Verdict.map (fun x =>
                { entries := prefixEntries ++
                    (allocateSortedAux remBudget (sortByAge (remObs.filter (fun o => o.id == selId)))).1 ++ x.1,
                  unallocatedBani := x.2 })
                (allocateSingleAccountByBudget
                  (allocateSortedAux remBudget (sortByAge (remObs.filter (fun o => o.id == selId)))).2
                  (remObs.filter (fun o => o.id != selId)))
        | _ =>
            Core.Verdict.map (fun x =>
              { entries := prefixEntries ++ x.1, unallocatedBani := x.2 })
              (allocateSingleAccountByBudget remBudget remObs)) = Verdict.value res) :
    totalAllocatedBani res.entries + res.unallocatedBani = paymentBani ∧
    totalAllocatedBani res.entries ≤ totalElig := by
  cases choice with
  | byInspectionOrFineIdArt165_8 selId =>
      dsimp only at hMatch
      split at hMatch
      · cases hMatch
      · have hSel := allocateSortedAux_conserves_and_bounds
          (sortByAge (remObs.filter (fun o => o.id == selId))) remBudget
        dsimp only at hSel
        rw [sortByAge_sum] at hSel
        have hPartSel :
            totalObligationsBani (remObs.filter (fun o => o.id == selId)) +
            totalObligationsBani (remObs.filter (fun o => o.id != selId)) =
            totalObligationsBani remObs := by
          have hp := filter_partition_sum (fun o => o.id == selId) remObs
          simpa [bne] using hp
        cases hp : allocateSingleAccountByBudget
            (allocateSortedAux remBudget (sortByAge (remObs.filter (fun o => o.id == selId)))).2
            (remObs.filter (fun o => o.id != selId)) with
        | blocked _ => simp [hp, Core.Verdict.map] at hMatch
        | ask _ _ _ => simp [hp, Core.Verdict.map] at hMatch
        | value p =>
            rcases p with ⟨ePool, remFinal⟩
            simp only [hp, Core.Verdict.map, Verdict.value.injEq] at hMatch
            subst hMatch
            have hc := allocateSingleAccountByBudget_conserves_and_bounds _ _ ePool remFinal hp
            simp only [totalAllocated_append]
            omega
  | none | byTaxTypeArt165_1 _ =>
      dsimp only at hMatch
      cases hp : allocateSingleAccountByBudget remBudget remObs with
      | blocked _ => simp [hp, Core.Verdict.map] at hMatch
      | ask _ _ _ => simp [hp, Core.Verdict.map] at hMatch
      | value p =>
          rcases p with ⟨ePool, remFinal⟩
          simp only [hp, Core.Verdict.map, Verdict.value.injEq] at hMatch
          subst hMatch
          have hc := allocateSingleAccountByBudget_conserves_and_bounds _ _ ePool remFinal hp
          simp only [totalAllocated_append]
          omega

private theorem allocateSingleAccountMode_conserves_and_bounds
    (ctx : ExtinguishmentContext) (isFee : Bool) (choice : Art165TaxpayerChoice)
    (paymentBani : Nat) (eligible : List FiscalObligation) (res : AllocationResult)
    (h : allocateSingleAccountMode ctx isFee choice paymentBani eligible = .value res) :
    totalAllocatedBani res.entries + res.unallocatedBani = paymentBani ∧
    totalAllocatedBani res.entries ≤ totalObligationsBani eligible := by
  unfold allocateSingleAccountMode at h
  dsimp only at h
  split at h
  · cases h
  · have hAid := allocateSortedAux_conserves_and_bounds
      (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery))) paymentBani
    dsimp only at hAid
    rw [sortByAge_sum] at hAid
    have hPartAid :
        totalObligationsBani (eligible.filter (fun o => o.kind == .stateAidRecovery)) +
        totalObligationsBani (eligible.filter (fun o => o.kind != .stateAidRecovery)) =
        totalObligationsBani eligible := by
      have hp := filter_partition_sum (fun o => o.kind == .stateAidRecovery) eligible
      simpa [bne] using hp
    generalize singleAccountHasCtxPriority ctx isFee = takeCtxPrio at h
    cases takeCtxPrio with
    | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        refine allocateSingleAccountTail_conserves_and_bounds choice paymentBani (totalObligationsBani eligible)
          ((allocateSortedAux paymentBani (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery)))).1 ++ [])
          (allocateSortedAux paymentBani (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery)))).2
          (eligible.filter (fun o => o.kind != .stateAidRecovery)) res ?_ ?_ h
        · simp only [List.append_nil]; exact hAid.1
        · simp only [List.append_nil]; omega
    | true =>
        simp only [Bool.true_and, ↓reduceIte] at h
        split at h
        · cases h
        · have hPrio := allocateSortedAux_conserves_and_bounds
            (sortObligationsArt165 ctx false choice
              ((eligible.filter (fun o => o.kind != .stateAidRecovery)).filter (singleAccountIsCtxPriority ctx)))
            (allocateSortedAux paymentBani (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery)))).2
          dsimp only at hPrio
          rw [sortObligations_sum] at hPrio
          have hPartPrio :
              totalObligationsBani ((eligible.filter (fun o => o.kind != .stateAidRecovery)).filter (singleAccountIsCtxPriority ctx)) +
              totalObligationsBani ((eligible.filter (fun o => o.kind != .stateAidRecovery)).filter (fun o => !(singleAccountIsCtxPriority ctx o))) =
              totalObligationsBani (eligible.filter (fun o => o.kind != .stateAidRecovery)) :=
            filter_partition_sum (singleAccountIsCtxPriority ctx)
              (eligible.filter (fun o => o.kind != .stateAidRecovery))
          refine allocateSingleAccountTail_conserves_and_bounds choice paymentBani (totalObligationsBani eligible)
            ((allocateSortedAux paymentBani (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery)))).1 ++
             (allocateSortedAux
                (allocateSortedAux paymentBani (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery)))).2
                (sortObligationsArt165 ctx false choice
                  ((eligible.filter (fun o => o.kind != .stateAidRecovery)).filter (singleAccountIsCtxPriority ctx)))).1)
            (allocateSortedAux
              (allocateSortedAux paymentBani (sortByAge (eligible.filter (fun o => o.kind == .stateAidRecovery)))).2
              (sortObligationsArt165 ctx false choice
                ((eligible.filter (fun o => o.kind != .stateAidRecovery)).filter (singleAccountIsCtxPriority ctx)))).2
            ((eligible.filter (fun o => o.kind != .stateAidRecovery)).filter (fun o => !(singleAccountIsCtxPriority ctx o)))
            res ?_ ?_ h
          · rw [totalAllocated_append]; omega
          · rw [totalAllocated_append]; omega

/-- Universal conservation & no-overpayment theorem (`Arts. 163, 165` — **R12, S03, T02–T05 & U01–U04**):
    whenever `evalAllocatePaymentArt165Verdict` produces `.value res` (under EITHER `.separateAccount` OR
    `.singleAccountArt163`, across ALL 7 contexts and multi-budget / multi-tier / due-vs-future splits), every ban
    of `paymentBani` is accounted for (`allocated + unallocated = paymentBani`) and total allocated payment
    NEVER exceeds total debt! -/
theorem art165_allocation_conserves_and_never_overpays
    (ctx : ExtinguishmentContext) (mode : PaymentAccountMode)
    (isFee allowFuture : Bool) (choice : Art165TaxpayerChoice)
    (paymentBani : Nat) (obs : List FiscalObligation) (res : AllocationResult)
    (h : evalAllocatePaymentArt165Verdict ctx mode isFee allowFuture choice paymentBani obs = .value res) :
    totalAllocatedBani res.entries + res.unallocatedBani = paymentBani ∧
    totalAllocatedBani res.entries ≤ totalObligationsBani obs := by
  have heligLe :
      totalObligationsBani
        (if allowFuture = true then obs else obs.filter (fun o => o.kind != .futureDue)) ≤
      totalObligationsBani obs := by
    cases allowFuture with
    | true => simp
    | false => simpa using filter_sum_le (fun o => o.kind != .futureDue) obs
  unfold evalAllocatePaymentArt165Verdict at h
  dsimp only at h
  split at h
  · cases h
  · generalize (if allowFuture = true then obs else obs.filter (fun o => o.kind != .futureDue)) = eligible at h heligLe
    generalize (match choice with
      | .byInspectionOrFineIdArt165_8 selId =>
          obs.any (fun o => o.id == selId && o.origin != ObligationOrigin.inspectionAssessedOrFineArt165_8) ||
          !(eligible.any (fun o => o.id == selId && o.origin == ObligationOrigin.inspectionAssessedOrFineArt165_8))
      | _ => false) = invalid8 at h
    cases invalid8 with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      generalize (match choice with
        | .byTaxTypeArt165_1 tid => !(eligible.any (fun o => o.taxTypeId == tid))
        | _ => false) = unknown1 at h
      cases unknown1 with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hdefault : ∀ (c : ExtinguishmentContext) (ch : Art165TaxpayerChoice),
            (if hasAmbiguousTieAux c isFee ch paymentBani none 0 0
                (sortObligationsArt165 c isFee ch eligible) = true then
              Verdict.blocked blockerAmbiguousArt165EqualAgeTie
            else
              Verdict.value
                { entries := (allocateSortedAux paymentBani (sortObligationsArt165 c isFee ch eligible)).1
                  unallocatedBani := (allocateSortedAux paymentBani (sortObligationsArt165 c isFee ch eligible)).2 }) =
              Verdict.value res →
            totalAllocatedBani res.entries + res.unallocatedBani = paymentBani ∧
            totalAllocatedBani res.entries ≤ totalObligationsBani obs := by
          intro c ch hd
          split at hd
          · cases hd
          · simp only [Verdict.value.injEq] at hd
            subst hd
            have hc := allocateSortedAux_conserves_and_bounds (sortObligationsArt165 c isFee ch eligible) paymentBani
            dsimp only at hc ⊢
            rw [sortObligations_sum] at hc
            exact ⟨hc.1, Nat.le_trans hc.2 heligLe⟩
        have hsepRestricted : ∀ (c : ExtinguishmentContext) (ch : Art165TaxpayerChoice) (p : FiscalObligation → Bool),
            (if hasAmbiguousTieAux c isFee ch paymentBani none 0 0
                (sortObligationsArt165 c isFee ch (eligible.filter p)) = true then
              Verdict.blocked blockerAmbiguousArt165EqualAgeTie
            else
              Verdict.value
                { entries :=
                    (allocateSortedAux paymentBani (sortObligationsArt165 c isFee ch (eligible.filter p))).1 ++
                    zeroEntries (sortObligationsArt165 c isFee ch (eligible.filter (fun o => !(p o))))
                  unallocatedBani :=
                    (allocateSortedAux paymentBani (sortObligationsArt165 c isFee ch (eligible.filter p))).2 }) =
              Verdict.value res →
            totalAllocatedBani res.entries + res.unallocatedBani = paymentBani ∧
            totalAllocatedBani res.entries ≤ totalObligationsBani obs := by
          intro c ch p hs
          split at hs
          · cases hs
          · simp only [Verdict.value.injEq] at hs
            subst hs
            have hc := allocateSortedAux_conserves_and_bounds (sortObligationsArt165 c isFee ch (eligible.filter p)) paymentBani
            dsimp only at hc ⊢
            rw [totalAllocated_append, totalAllocated_zeroEntries, Nat.add_zero]
            rw [sortObligations_sum] at hc
            exact ⟨hc.1, Nat.le_trans hc.2 (Nat.le_trans (filter_sum_le p eligible) heligLe)⟩
        cases mode with
        | singleAccountArt163 =>
            cases ctx with
            | standardCentral | localPropertyOwner | subsidyPeriodPriority =>
                cases choice with
                | byTaxTypeArt165_1 _ => cases h
                | none | byInspectionOrFineIdArt165_8 _ =>
                    have hc := allocateSingleAccountMode_conserves_and_bounds _ isFee _ paymentBani eligible res h
                    exact ⟨hc.1, Nat.le_trans hc.2 heligLe⟩
            | reschedulingBeneficiary | deferralBeneficiary
            | insolvency | preventiveRestructuring =>
                exact hdefault _ choice h
        | separateAccount =>
            cases ctx with
            | standardCentral | localPropertyOwner | subsidyPeriodPriority =>
                cases choice with
                | byTaxTypeArt165_1 tid =>
                    exact hsepRestricted _ (.byTaxTypeArt165_1 tid) _ h
                | byInspectionOrFineIdArt165_8 selId =>
                    dsimp only at h
                    cases hf : eligible.find? (fun o => o.id == selId && o.origin == .inspectionAssessedOrFineArt165_8) with
                    | none => simp [hf] at h
                    | some targetOb =>
                        simp only [hf] at h
                        exact hsepRestricted _ (.byInspectionOrFineIdArt165_8 selId) _ h
                | none =>
                    dsimp only at h
                    split at h
                    · cases h
                    · exact hdefault _ .none h
            | reschedulingBeneficiary | deferralBeneficiary
            | insolvency | preventiveRestructuring =>
                exact hdefault _ choice h

/-- Universal hierarchy theorem (`Art. 165(1^1), (1)(a), (2), (4), (5), (6), (6^1), (7)`): statutory priority ordering. -/
theorem art165_priority_hierarchy (ctx : ExtinguishmentContext) (isFee : Bool) :
    extinguishmentTier ctx isFee .stateAidRecovery < extinguishmentTier ctx isFee .principalDue ∧
    extinguishmentTier ctx isFee .stateAidRecovery < extinguishmentTier ctx isFee .accessoryDue ∧
    extinguishmentTier .standardCentral false .principalDue < extinguishmentTier .standardCentral false .accessoryDue ∧
    extinguishmentTier .localPropertyOwner false .localContraventionalFine <
      extinguishmentTier .localPropertyOwner false .principalDue ∧
    extinguishmentTier .localPropertyOwner true .feeArt1Pct36 <
      extinguishmentTier .localPropertyOwner true .localContraventionalFine ∧
    extinguishmentTier .reschedulingBeneficiary false .reschedulingInstalmentOrMaintenance <
      extinguishmentTier .reschedulingBeneficiary false .reschedulingFutureInstalment ∧
    extinguishmentTier .deferralBeneficiary false .nonDeferredObligation <
      extinguishmentTier .deferralBeneficiary false .deferredObligation ∧
    extinguishmentTier .insolvency false .insolvencyOutsideCreditorClaims <
      extinguishmentTier .insolvency false .insolvencyReorganizationPlan ∧
    extinguishmentTier .insolvency false .insolvencyReorganizationPlan <
      extinguishmentTier .insolvency false .insolvencyCreditorClaimsBankruptcy ∧
    extinguishmentTier .preventiveRestructuring false .preventiveOutsideRestructuring <
      extinguishmentTier .preventiveRestructuring false .preventiveRestructuringPlan ∧
    extinguishmentTier .subsidyPeriodPriority false .subsidyPeriodObligation <
      extinguishmentTier .subsidyPeriodPriority false .principalDue := by
  cases ctx <;> cases isFee <;> decide +kernel

/-- Universal theorem (`Art. 270(1)`): standard 45-day appeal deadline is ALWAYS at least `commDay + 46`. -/
theorem art270_1_standard_deadline_ge_comm_plus_46 (commDay : Day) (holidays : List Day) :
    commDay + 46 ≤ cpcFreeDaysDeadline commDay appealStandardDays holidays := by
  unfold appealStandardDays
  have h := cpcFreeDaysDeadline_ge commDay 45 holidays
  grind

/-- Universal theorem (`Arts. 272, 278, 279`): structural appeal & *desființare* invariants. -/
theorem art272_278_279_structural_invariants (n : Nat) (hn : 1 ≤ n) (d s : Nat) :
    appealCompetentOrgan .centralTaxAuthorityAnaf = .ministryOfFinanceSpecializedStructure ∧
    isAppealAutoSuspendsEnforcement = false ∧
    isCentralPenaltiesAccrueDuringArt278Suspension = false ∧
    canOrderSettingAside n = false ∧
    evalArt278PenaltyAccrualDays d s ≤ d := by
  refine ⟨rfl, rfl, rfl, ?_, by unfold evalArt278PenaltyAccrualDays; omega⟩
  unfold canOrderSettingAside
  cases n with
  | zero => omega
  | succ _ => rfl

/-- Universal continuity theorem (`Art. 278(2)`): exact continuity at all 3 tier boundaries + non-pecuniary flat `1,000 lei`. -/
theorem art278_2_tier_boundary_continuity :
    art278GuaranteeBaniRat (.pecuniary 1000000) = 100000 ∧
    art278GuaranteeBaniRat (.pecuniary 10000000) = 550000 ∧
    art278GuaranteeBaniRat (.pecuniary 100000000) = 1450000 ∧
    art278GuaranteeBaniRat .nonPecuniary = 100000 := by
  decide +kernel

/-- Universal non-negativity theorem (`Art. 278(2)`): judicial suspension deposit is ALWAYS `≥ 0`. -/
theorem art278_2_guarantee_nonneg (subj : Art278SuspensionSubject) :
    0 ≤ art278GuaranteeBaniRat subj := by
  cases subj with
  | nonPecuniary => decide +kernel
  | pecuniary v =>
      unfold art278GuaranteeBaniRat
      dsimp only
      split
      · exact Rat.le_refl
      · next h0 =>
          have hv0 : 0 ≤ v := by grind
          split
          · exact Rat.mul_nonneg (Rat.intCast_le_intCast.mpr hv0) (by decide +kernel)
          · next h1 =>
              split
              · exact Rat.add_nonneg (by decide +kernel)
                  (Rat.mul_nonneg (Rat.intCast_le_intCast.mpr (by grind)) (by decide +kernel))
              · next h2 =>
                  split
                  · exact Rat.add_nonneg (by decide +kernel)
                      (Rat.mul_nonneg (Rat.intCast_le_intCast.mpr (by grind)) (by decide +kernel))
                  · exact Rat.add_nonneg (by decide +kernel)
                      (Rat.mul_nonneg (Rat.intCast_le_intCast.mpr (by grind)) (by decide +kernel))

private theorem art278_bracket1_le_100k {v : Bani} (h2 : v ≤ 1000000) :
    (v : Rat) * ((10 : Rat) / 100) ≤ (100000 : Rat) := by
  have hv : (v : Rat) ≤ ((1000000 : Int) : Rat) := Rat.intCast_le_intCast.mpr h2
  have hm := Rat.mul_le_mul_of_nonneg_right hv (by decide +kernel : (0 : Rat) ≤ (10 : Rat) / 100)
  have hc : ((1000000 : Int) : Rat) * ((10 : Rat) / 100) = (100000 : Rat) := by decide +kernel
  rw [hc] at hm; exact hm

private theorem art278_bracket2_bounds {v : Bani} (hlo : ¬(v ≤ 1000000)) (hhi : v ≤ 10000000) :
    (100000 : Rat) ≤ (100000 : Rat) + ((v - 1000000 : Int) : Rat) * ((5 : Rat) / 100) ∧
    (100000 : Rat) + ((v - 1000000 : Int) : Rat) * ((5 : Rat) / 100) ≤ (550000 : Rat) := by
  have hr : (0 : Rat) ≤ (5 : Rat) / 100 := by decide +kernel
  constructor
  · have hm := Rat.mul_nonneg (Rat.intCast_le_intCast.mpr (by grind : 0 ≤ v - 1000000)) hr
    have hadd := Rat.add_le_add_left (c := (100000 : Rat)).mpr hm
    rw [Rat.add_zero] at hadd; exact hadd
  · have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr (by grind : v - 1000000 ≤ 9000000)) hr
    have hadd := Rat.add_le_add_left (c := (100000 : Rat)).mpr hm
    have hc : (100000 : Rat) + ((9000000 : Int) : Rat) * ((5 : Rat) / 100) = (550000 : Rat) := by
      decide +kernel
    rw [hc] at hadd; exact hadd

private theorem art278_bracket3_bounds {v : Bani} (hlo : ¬(v ≤ 10000000)) (hhi : v ≤ 100000000) :
    (550000 : Rat) ≤ (550000 : Rat) + ((v - 10000000 : Int) : Rat) * ((1 : Rat) / 100) ∧
    (550000 : Rat) + ((v - 10000000 : Int) : Rat) * ((1 : Rat) / 100) ≤ (1450000 : Rat) := by
  have hr : (0 : Rat) ≤ (1 : Rat) / 100 := by decide +kernel
  constructor
  · have hm := Rat.mul_nonneg (Rat.intCast_le_intCast.mpr (by grind : 0 ≤ v - 10000000)) hr
    have hadd := Rat.add_le_add_left (c := (550000 : Rat)).mpr hm
    rw [Rat.add_zero] at hadd; exact hadd
  · have hm := Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr (by grind : v - 10000000 ≤ 90000000)) hr
    have hadd := Rat.add_le_add_left (c := (550000 : Rat)).mpr hm
    have hc : (550000 : Rat) + ((90000000 : Int) : Rat) * ((1 : Rat) / 100) = (1450000 : Rat) := by
      decide +kernel
    rw [hc] at hadd; exact hadd

private theorem art278_bracket4_lower {v : Bani} (hlo : ¬(v ≤ 100000000)) :
    (1450000 : Rat) ≤ (1450000 : Rat) + ((v - 100000000 : Int) : Rat) * ((1 : Rat) / 1000) := by
  have hm := Rat.mul_nonneg (Rat.intCast_le_intCast.mpr (by grind : 0 ≤ v - 100000000))
    (by decide +kernel : (0 : Rat) ≤ (1 : Rat) / 1000)
  have hadd := Rat.add_le_add_left (c := (1450000 : Rat)).mpr hm
  rw [Rat.add_zero] at hadd; exact hadd

/-- Universal monotonicity theorem (`Art. 278(2)`): for ALL `v1 ≤ v2`, the progressive judicial
    suspension deposit is monotonically non-decreasing across all 4 tiers. -/
theorem art278_2_guarantee_monotone (v1 v2 : Bani) (hle : v1 ≤ v2) :
    art278GuaranteeBaniRat (.pecuniary v1) ≤ art278GuaranteeBaniRat (.pecuniary v2) := by
  have hnn2 := art278_2_guarantee_nonneg (.pecuniary v2)
  unfold art278GuaranteeBaniRat at *
  dsimp only at *
  split
  · exact hnn2
  · next h1_0 =>
      have h2_0 : ¬(v2 ≤ 0) := by grind
      simp only [h2_0, ↓reduceIte]
      split
      · next h1_1 =>
          split
          · exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hle) (by decide +kernel)
          · next h2_1 =>
              have hA := art278_bracket1_le_100k h1_1
              split
              · next h2_2 => exact Rat.le_trans hA (art278_bracket2_bounds h2_1 h2_2).1
              · next h2_2 =>
                  split
                  · next h2_3 =>
                      exact Rat.le_trans hA (Rat.le_trans (by decide +kernel) (art278_bracket3_bounds h2_2 h2_3).1)
                  · next h2_3 =>
                      exact Rat.le_trans hA (Rat.le_trans (by decide +kernel) (art278_bracket4_lower h2_3))
      · next h1_1 =>
          have h2_1 : ¬(v2 ≤ 1000000) := by grind
          simp only [h2_1, ↓reduceIte]
          split
          · next h1_2 =>
              split
              · exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right
                  (Rat.intCast_le_intCast.mpr (by grind)) (by decide +kernel))
              · next h2_2 =>
                  have hA := (art278_bracket2_bounds h1_1 h1_2).2
                  split
                  · next h2_3 => exact Rat.le_trans hA (art278_bracket3_bounds h2_2 h2_3).1
                  · next h2_3 => exact Rat.le_trans hA (Rat.le_trans (by decide +kernel) (art278_bracket4_lower h2_3))
          · next h1_2 =>
              have h2_2 : ¬(v2 ≤ 10000000) := by grind
              simp only [h2_2, ↓reduceIte]
              split
              · next h1_3 =>
                  split
                  · exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right
                      (Rat.intCast_le_intCast.mpr (by grind)) (by decide +kernel))
                  · next h2_3 => exact Rat.le_trans (art278_bracket3_bounds h1_2 h1_3).2 (art278_bracket4_lower h2_3)
              · next h1_3 =>
                  have h2_3 : ¬(v2 ≤ 100000000) := by grind
                  simp only [h2_3, ↓reduceIte]
                  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right
                    (Rat.intCast_le_intCast.mpr (by grind)) (by decide +kernel))

/-- Universal ceiling theorem (`Art. 278(2)`): the pecuniary deposit NEVER exceeds `10%` of contested value. -/
theorem art278_2_guarantee_le_10pct (v : Bani) (hv : 0 ≤ v) :
    art278GuaranteeBaniRat (.pecuniary v) ≤ (v : Rat) * ((10 : Rat) / 100) := by
  unfold art278GuaranteeBaniRat
  dsimp only
  split
  · exact Rat.mul_nonneg (Rat.intCast_le_intCast.mpr hv) (by decide +kernel)
  · next h0 =>
      split
      · exact Rat.le_refl
      · next h1 =>
          split
          · have hlt : ((1000000 : Int) : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (by grind)
            rw [Rat.intCast_sub]; grind
          · next h2 =>
              split
              · have hlt : ((10000000 : Int) : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (by grind)
                rw [Rat.intCast_sub]; grind
              · next h3 =>
                  have hlt : ((100000000 : Int) : Rat) ≤ (v : Rat) := Rat.intCast_le_intCast.mpr (by grind)
                  rw [Rat.intCast_sub]; grind

/-! ## 7. Kernel-Verified Divergence-Resolution Regressions (`decide +kernel`) -/

/-- Regression 1 (`Div 1, 2, 3` — `Art. 92`): natural person excluded, `Art. 92(1^1)` strictly scoped to
    `alin. (1)`, `Art. 92(8)` requires request & actual filings, and `Art. 92(4^1)-(4^3)` handles late
    reactivation, criminal referral, and Trade Register temporary inactivity. -/
theorem div01_02_03_art92 :
    -- Div 1: natural person always false; bankrupt PJ on Art. 92(1^2)(a) is true (verbatim alin. (1) scope)
    canDeclareInactiveVerdict
      { entityForm := .naturalPerson, insolvencyStatus := .activeOrdinary,
        ground := .noFilingInSemester, groundPresent := true, declarationDay := ymd 2026 3 20,
        noticeCommDay := some (ymd 2026 3 1), curedWithinNoticeWindow := false } = .value false ∧
    canDeclareInactiveVerdict
      { entityForm := .legalPerson, insolvencyStatus := .bankruptcy,
        ground := .noRoOrTreasuryPaymentAccount, groundPresent := true, declarationDay := ymd 2026 3 1,
        noticeCommDay := none, curedWithinNoticeWindow := false } = .value true ∧
    canDeclareInactiveVerdict
      { entityForm := .legalPerson, insolvencyStatus := .bankruptcy,
        ground := .notOperatingAtDomicile, groundPresent := true, declarationDay := ymd 2026 3 1,
        noticeCommDay := none, curedWithinNoticeWindow := false } = .value false ∧
    -- Div 2: Art. 92(8) requires request AND actual filings (not Art. 92(7) ANAF assessment)
    evalCanReactivate
      { insolvencyStatus := .bankruptcy, originalGround := .noFilingInSemester,
        requestedByTaxpayer := true, allFilingsFulfilled := false, obligationsAssessedByAnaf := true,
        overdueTaxBani := 100000, anafVerifiedDomicileOperation := false,
        triggeringGroundCured := false, noOtherLitDToGGround := false } = .value false ∧
    evalCanReactivate
      { insolvencyStatus := .bankruptcy, originalGround := .noFilingInSemester,
        requestedByTaxpayer := false, allFilingsFulfilled := true, obligationsAssessedByAnaf := false,
        overdueTaxBani := 100000, anafVerifiedDomicileOperation := false,
        triggeringGroundCured := false, noOtherLitDToGGround := false } = .value false ∧
    evalCanReactivate
      { insolvencyStatus := .bankruptcy, originalGround := .noFilingInSemester,
        requestedByTaxpayer := true, allFilingsFulfilled := true, obligationsAssessedByAnaf := false,
        overdueTaxBani := 100000, anafVerifiedDomicileOperation := false,
        triggeringGroundCured := false, noOtherLitDToGGround := false } = .value true ∧
    -- Div 3: Art. 92(4^1)-(4^3) dissolution (post-2025-12-18 non-company declarations)
    evalArt92AnafMustRequestDissolutionVerdict
      { declaredInactiveOn := ⟨2026, 1, 10⟩, evalDay := ymd 2027 1 20,
        reactivatedOn := some (ymd 2027 1 15), hasCriminalReferral := false,
        tradeRegTempInactivityExpiry := none, resumptionStatus := .unknown,
        hasUnpaidFiscalObligations := none, hasOtherEnforceableBudgetClaims := none,
        isCompanyLaw31 := some false } = .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict
      { declaredInactiveOn := ⟨2026, 1, 10⟩, evalDay := ymd 2027 1 20,
        reactivatedOn := none, hasCriminalReferral := true,
        tradeRegTempInactivityExpiry := none, resumptionStatus := .unknown,
        hasUnpaidFiscalObligations := none, hasOtherEnforceableBudgetClaims := none,
        isCompanyLaw31 := some false } = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict
      { declaredInactiveOn := ⟨2026, 1, 10⟩, evalDay := ymd 2027 1 20,
        reactivatedOn := none, hasCriminalReferral := false,
        tradeRegTempInactivityExpiry := some (ymd 2027 7 1), resumptionStatus := .unknown,
        hasUnpaidFiscalObligations := none, hasOtherEnforceableBudgetClaims := none,
        isCompanyLaw31 := some false } = .value false := by
  decide +kernel

/-- `Art. 92(6)`: a taxpayer inactive because its registered office title expired, who meets every other condition.
    Up to 18 December 2026 the missing e-invoices do not matter, from 19 December 2026 they prevent the
    reactivation, and the rule asks for the day and for `lit. h)` when nobody stated them. A taxpayer inactive under
    `lit. h)` must have left that situation and not be in it again, which the rule asks. The first notice under `lit. h)`
    is of 19 December 2026 and its five free days end on Monday 28 December, so nobody was inactive under it before
    29 December 2026. `Art. 92(7^1)` does not name `lit. h)`. -/
theorem art92_6_reactivation_respects_missing_e_invoices :
    let reactivate (ground : InactivityGround) (cured : Bool) (day : Option Day) (noLitH : Option Bool) :=
      evalCanReactivate
        { insolvencyStatus := .activeOrdinary, originalGround := ground, requestedByTaxpayer := true
          allFilingsFulfilled := true, obligationsAssessedByAnaf := false, overdueTaxBani := 0
          anafVerifiedDomicileOperation := false, triggeringGroundCured := cured, noOtherLitDToGGround := true
          reactivationDay := day, noLitHGround := noLitH }
    reactivate .expiredRegisteredOfficeTitle true (some (ymd 2026 12 18)) (some false) = .value true ∧
    reactivate .expiredRegisteredOfficeTitle true (some (ymd 2026 12 19)) (some false) = .value false ∧
    reactivate .expiredRegisteredOfficeTitle true (some (ymd 2026 12 19)) (some true) = .value true ∧
    reactivate .expiredRegisteredOfficeTitle true (some (ymd 2026 12 19)) none =
      .blocked (.missing [FactKey.inputFact "f_no_lit_h_ground" []]) ∧
    reactivate .expiredRegisteredOfficeTitle true none none =
      .blocked (.missing [FactKey.inputFact "f_reactivation_date" [], FactKey.inputFact "f_no_lit_h_ground" []]) ∧
    reactivate .expiredRegisteredOfficeTitle false none none = .value false ∧
    reactivate .noEInvoiceSentFor3Months true none none =
      .blocked (.missing [FactKey.inputFact "f_no_lit_h_ground" []]) ∧
    reactivate .noEInvoiceSentFor3Months true none (some true) = .value true ∧
    reactivate .noEInvoiceSentFor3Months false none none = .value false ∧
    reactivate .noEInvoiceSentFor3Months true (some (ymd 2027 3 1)) (some false) = .value false ∧
    reactivate .noEInvoiceSentFor3Months true (some (ymd 2027 3 1)) (some true) = .value true ∧
    [ymd 2026 12 18, ymd 2026 12 19, ymd 2026 12 28].all (fun day =>
      reactivate .noEInvoiceSentFor3Months true (some day) (some true) == .blocked (.conflict 9201 9206)) = true ∧
    reactivate .noEInvoiceSentFor3Months true (some (ymd 2026 12 29)) (some true) = .value true ∧
    reactivate .noRoOrTreasuryPaymentAccount true (some (ymd 2025 12 31)) none = .blocked (.conflict 9201 9206) ∧
    reactivate .noRoOrTreasuryPaymentAccount true (some (ymd 2026 12 19)) (some false) = .value true := by
  decide +kernel

/-- Regression 2 (`Div 4, 5` — `Arts. 121^1, 122, 126, 149`): fixed 15-free-day notice (`2026-03-02 -> 2026-03-18`),
    inverted-date blocker, double-duration termination (`360/180/90`), and documentary check workflow. -/
theorem div04_05_inspection_and_doccheck :
    -- Div 4: 2026-03-02 + 15 free days -> earliest start 2026-03-18 (NOT 2026-03-19!)
    inspectionEarliestStartVerdict .medium (ymd 2026 3 2) false none = .value (ymd 2026 3 18) ∧
    evalInspectionNoticeCompliantVerdict .medium (ymd 2026 3 2) (ymd 2026 3 17) false none = .value false ∧
    evalInspectionNoticeCompliantVerdict .medium (ymd 2026 3 2) (ymd 2026 3 18) false none = .value true ∧
    -- Div 5: inverted dates explicitly blocked
    evalInspectionDurationVerdict
      { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
      (ymd 2026 5 10) (ymd 2026 5 1) [] [] = .blocked blockerInvertedInterval ∧
    -- Double-duration termination with overlapping suspensions
    evalInspectionDurationVerdict
      { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
      (ymd 2026 1 5) (ymd 2026 5 5)
      [(ymd 2026 2 1, ymd 2026 3 18), (ymd 2026 3 8, ymd 2026 3 28)] [] = .value .exceededPrimaryBeforeDouble ∧
    evalInspectionDurationVerdict
      { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
      (ymd 2026 1 5) (ymd 2026 5 5) [] [] = .value .terminatedDoubleDuration ∧
    -- Art. 149(2),(6) documentary check
    evalDocCheckStepVerdict
      { noticeCommDay := ymd 2026 2 2, approvedExtensionDays := 0,
        documentsPresentedOn := none, documentsConfirmDifferences := false,
        documentsCompleteAndCorrect := none } (ymd 2026 3 5) =
      .value .awaitingTaxpayer ∧
    evalDocCheckStepVerdict
      { noticeCommDay := ymd 2026 2 2, approvedExtensionDays := 0,
        documentsPresentedOn := none, documentsConfirmDifferences := false,
        documentsCompleteAndCorrect := none } (ymd 2026 3 6) =
      .value .assessmentOrComplianceMeasure := by
  decide +kernel

/-- Regression 3 (`Div 6, 7, 8, 9, 10` — Classic Rescheduling): exact-50% gap, month-49 gap, prior encumbrances,
    `0` rejected vs `> 60` capped, sliced Art. 181 revocation carve-out, and verbatim maintenance rules. -/
theorem div06_07_08_09_10_classic_rescheduling :
    -- Div 6: exact 50% insufficient guarantee blocks
    classicMaxMonthsVerdict (.insufficient 500000 1000000) = .blocked gapArt186_4ExactlyHalf ∧
    classicMaxMonthsVerdict (.insufficient 499999 1000000) = .value 6 ∧
    classicMaxMonthsVerdict (.insufficient 500001 1000000) = .value 60 ∧
    -- Div 7: month 49 blocks on asset guarantee, 0% on bank letter; prior encumbrances included
    classicRequiredGuaranteeBaniRatVerdict 10000000 900000 0 0 .debtorAssetSeizure 49 =
      .blocked gapArt193_13Month49 ∧
    classicRequiredGuaranteeBaniRatVerdict 10000000 900000 0 0 .bankLetterOrInsurance 49 =
      .value 10900000 ∧
    classicRequiredGuaranteeBaniRatVerdict 1000000 50000 0 200000 .debtorAssetSeizure 24 =
      .value 1290000 ∧
    -- Div 8: requestedMonths = 0 -> none; requestedMonths = 72 -> capped at some 60
    classicMaxGrantableMonthsVerdict
      { debtorKind := .legalPerson, debtBani := 1000000, requestedMonths := 0,
        guaranteePosition := .fullRequired, inInsolvency := false, inInsolvencyPrevention := false,
        inDissolution := false, allReturnsFiledOrAssessed := true,
        hasFinancialDifficultyAndCapacity := true, hasSuretyshipOrExemptArt193_1 := true,
        hasUnpaidStateAidRecovery := false, hasExcludedExciseOrPriorRevoked := false,
        missingRequiredSupportingDocsArt192_3_c := false,
        priorRejectionUnchangedConditionsArt192_3_d := false } = .value none ∧
    classicMaxGrantableMonthsVerdict
      { debtorKind := .legalPerson, debtBani := 1000000, requestedMonths := 72,
        guaranteePosition := .fullRequired, inInsolvency := false, inInsolvencyPrevention := false,
        inDissolution := false, allReturnsFiledOrAssessed := true,
        hasFinancialDifficultyAndCapacity := true, hasSuretyshipOrExemptArt193_1 := true,
        hasUnpaidStateAidRecovery := false, hasExcludedExciseOrPriorRevoked := false,
        missingRequiredSupportingDocsArt192_3_c := false,
        priorRejectionUnchangedConditionsArt192_3_d := false } = .value (some 60) ∧
    -- Div 9: sliced Art. 181 carve-out -> 5% * (50,000 - 10,000) = 2,000 lei (200,000 bani)
    evalRevocationPenaltyRat 5000000 1000000 = 200000 ∧
    -- Div 10: Art. 195(10) excluded, OUG 20/2023 2x -> 1x/yr, Art. 209^10(2) maintainable
    canMaintainClassicRescheduling
      { asOf := ymd 2026 8 8, cause := .art195_10, maintenancesThisCalendarYear := 0,
        hasUnpaidStateAid := false, beforeGuaranteeExecutionOrFullPayment := true,
        hasSuretyshipOrExemptArt193_1 := true, retainsArt186Or192Conditions := true } = .value false ∧
    canMaintainClassicRescheduling
      { asOf := ymd 2023 4 5, cause := .art194 'd', maintenancesThisCalendarYear := 1,
        hasUnpaidStateAid := false, beforeGuaranteeExecutionOrFullPayment := true,
        hasSuretyshipOrExemptArt193_1 := true, retainsArt186Or192Conditions := true } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    canMaintainClassicRescheduling
      { asOf := ymd 2026 8 8, cause := .art194 'd', maintenancesThisCalendarYear := 1,
        hasUnpaidStateAid := false, beforeGuaranteeExecutionOrFullPayment := true,
        hasSuretyshipOrExemptArt193_1 := true, retainsArt186Or192Conditions := true } = .value false ∧
    canMaintainSimplifiedRescheduling .art209_10_2 0 true = true ∧
    canMaintainSimplifiedRescheduling (.art209_4 'k') 0 true = false := by
  decide +kernel

/-- Regression 4 (`Div 8, 11, 12` — Simplified Rescheduling): capped certified public receivables grant,
    association 12-month seniority enforcement, `requestedMonths = 0` rejection & `> 12` cap, and `Legea 170/2026`. -/
theorem div11_12_simplified_rescheduling :
    let cleanLine (amt : Nat) : SimplifiedDebtLine :=
      ⟨amt, false, false, false, false, false, false⟩
    let base : SimplifiedApplicationFacts :=
      { filedOn := ⟨2026, 8, 15⟩, resolutionDay := ymd 2026 8 15,
        debtorKind := .legalPerson, debtLines := [cleanLine 8000000],
        oldestOverdueDueDay := ymd 2025 9 25, certifiedUndisputedPublicReceivablesBani := 0,
        requestedMonths := 18, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasOpenSolidarityOrInsolvencyLiability := false,
        incorporatedOn := some ⟨2024, 1, 10⟩, allReturnsFiledOrAssessed := true,
        excludedObligationsPaidArt209_1_6_1 := true,
        mustPayInTermToKeepAuthorizationArt209_1_6_g := false,
        priorRejectionUnchangedConditionsArt209_3_4_c := false }
    -- Capped at 12 months when 18 requested; 0 rejected
    simplifiedGrantVerdict base = .value (some (8000000, 12)) ∧
    simplifiedGrantVerdict { base with requestedMonths := 0 } = .value none ∧
    -- Div 11: 500k debt with 300k certified public receivables -> granted 300k ("in limita acestor sume")
    simplifiedGrantVerdict
      { base with debtLines := [cleanLine 50000000], certifiedUndisputedPublicReceivablesBani := 30000000 } =
      .value (some (30000000, 12)) ∧
    -- Div 12: association < 12 months old rejected per Art. 209^1(2) & (8)(f)
    simplifiedGrantVerdict
      { base with debtorKind := .unincorporatedAssociation, debtLines := [cleanLine 5000000], incorporatedOn := some ⟨2026, 1, 15⟩ } =
      .value none ∧
    -- Legea 170/2026 (2026-08-08) insolvency-prevention bar
    simplifiedGrantVerdict { base with inInsolvencyPrevention := true } = .value none ∧
    simplifiedGrantVerdict
      { base with filedOn := ⟨2026, 8, 7⟩, resolutionDay := ymd 2026 8 7, inInsolvencyPrevention := true } =
      .value (some (8000000, 12)) := by
  decide +kernel

/-- Regression 5 (`Div 13, 14, 15, 16` — `Art. 165`, Forced Execution & Appeals): multi-context waterfall,
    `Art. 230^1` mediation lifecycle, `Art. 235(1)` zero-debt + 6-month calendar check, and `Art. 270` invalid-date
    & pre-communication rejection + `Art. 278(2),(5)`. -/
theorem div13_14_15_16_execution_and_appeals :
    -- Div 13: Art. 165 local property owner fine outranks principal
    vmap (·.entries) (evalAllocatePaymentArt165Verdict .localPropertyOwner .separateAccount false false .none 50000 [
      { id := 1, budgetId := 1, taxTypeId := 10, origin := .selfDeclaredOrOrdinary, kind := .principalDue,
        ageDay := ymd 2024 1 1, amountBani := 60000 },
      { id := 2, budgetId := 1, taxTypeId := 20, origin := .inspectionAssessedOrFineArt165_8, kind := .localContraventionalFine,
        ageDay := ymd 2026 1 1, amountBani := 40000 }
    ]) = .value [
      { obligationId := 2, paidBani := 40000, remainingBani := 0 },
      { obligationId := 1, paidBani := 10000, remainingBani := 50000 }
    ] ∧
    -- Div 14: Art. 230^1 mediation lifecycle + Art. 220(1) refund block
    canContinueForcedExecutionVerdict
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 4 6, evalDay := ymd 2026 5 20,
        debtExtinguished := false, mediationNoticeOn := some (ymd 2026 4 20),
        mediationStatus := .endedOn (ymd 2026 5 4), facilityRequestedOn := none,
        pendingRefundGeDebtArt220_1 := false, suspendedArt233Or235 := false } = .value false ∧
    canContinueForcedExecutionVerdict
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 4 6, evalDay := ymd 2026 5 21,
        debtExtinguished := false, mediationNoticeOn := some (ymd 2026 4 20),
        mediationStatus := .endedOn (ymd 2026 5 4), facilityRequestedOn := none,
        pendingRefundGeDebtArt220_1 := false, suspendedArt233Or235 := false } = .value true ∧
    canContinueForcedExecutionVerdict
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 4 6, evalDay := ymd 2026 5 21,
        debtExtinguished := false, mediationNoticeOn := some (ymd 2026 4 20),
        mediationStatus := .endedOn (ymd 2026 5 4), facilityRequestedOn := none,
        pendingRefundGeDebtArt220_1 := true, suspendedArt233Or235 := false } = .value false ∧
    -- Div 15: Art. 235(1) rejects zero debt AND checks exact 6-month calendar validity
    evalArt235SuspensionGuaranteeValidVerdict 0 0 ⟨2026, 1, 15⟩ (ymd 2026 7 15) = .value false ∧
    evalArt235SuspensionGuaranteeValidVerdict 500000 500000 ⟨2026, 1, 31⟩ (ymd 2026 7 31) = .value true ∧
    evalArt235SuspensionGuaranteeValidVerdict 500000 500000 ⟨2026, 1, 31⟩ (ymd 2026 7 30) = .value false ∧
    -- Div 16: Art. 270 rejects invalid civil date 2026-02-30 & pre-communication filing 2026-03-20
    appealDeadlineVerdict ⟨2026, 2, 30⟩ false = .blocked blockerInvalidCivilDate ∧
    isAppealTimelyVerdict ⟨2026, 3, 25⟩ true (ymd 2026 3 20) = .value false ∧
    isAppealTimelyVerdict ⟨2026, 3, 25⟩ true (ymd 2026 5 11) = .value true ∧
    isAppealTimelyVerdict ⟨2026, 3, 25⟩ true (ymd 2026 5 12) = .value false ∧
    appealDeadlineVerdict ⟨2025, 11, 30⟩ false = .value (ymd 2026 3 2) ∧
    appealDeadlineVerdict ⟨2032, 12, 1⟩ true = .blocked (.missing [.historicalText 139 1]) ∧
    -- Art. 278(2) progressive tiers & Art. 278(5) lapse
    art278GuaranteeBaniRat (.pecuniary 250000000) = 1600000 ∧
    evalArt278Para5SuspensionLapsedVerdict (ymd 2026 3 2) none (ymd 2026 5 4) = .value false ∧
    evalArt278Para5SuspensionLapsedVerdict (ymd 2026 3 2) none (ymd 2026 5 5) = .value true := by
  decide +kernel

/-- Comprehensive Wave 3 V1 audit-closure theorem proving EVERY SINGLE ONE of findings `J01–J18`
    from `discussion/audit_lane_j_astra.md` yields its exact statutory outcome (`decide +kernel`). -/
theorem check_J01_to_J18_closed :
    let mkInact (d : Day) : InactivityDeclarationFacts :=
      ⟨.legalPerson, .activeOrdinary, .noRoOrTreasuryPaymentAccount, true, d, none, false⟩
    let small : TaxpayerInspectionProfile := ⟨.other, false, false⟩
    let cleanLine (amt : Nat) : SimplifiedDebtLine :=
      ⟨amt, false, false, false, false, false, false⟩
    let mkSimp (filed : Core.Date) (resDay : Day) : SimplifiedApplicationFacts :=
      { filedOn := filed, resolutionDay := resDay,
        debtorKind := .legalPerson, debtLines := [cleanLine 1000000],
        oldestOverdueDueDay := ymd 2025 12 1, certifiedUndisputedPublicReceivablesBani := 0,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasOpenSolidarityOrInsolvencyLiability := false,
        incorporatedOn := some ⟨2023, 1, 1⟩, allReturnsFiledOrAssessed := true,
        excludedObligationsPaidArt209_1_6_1 := true,
        mustPayInTermToKeepAuthorizationArt209_1_6_g := false,
        priorRejectionUnchangedConditionsArt209_3_4_c := false }
    let obA : FiscalObligation := ⟨1, 1, 100, .inspectionAssessedOrFineArt165_8, .principalDue, 10, 100⟩
    let obB : FiscalObligation := ⟨2, 1, 100, .inspectionAssessedOrFineArt165_8, .principalDue, 20, 100⟩
    let paidIds (r : AllocationResult) : List Nat :=
      (r.entries.filter (fun e => e.paidBani > 0)).map (·.obligationId)
    let forceBase : ForcedExecutionFacts :=
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 3 2,
        evalDay := ymd 2026 5 1, debtExtinguished := false,
        mediationNoticeOn := some (ymd 2026 3 10), mediationStatus := .endedOn (ymd 2026 3 12),
        facilityRequestedOn := none, pendingRefundGeDebtArt220_1 := false,
        suspendedArt233Or235 := false }
    -- J01 (Art. 92(1^2), Legea 239/2025 Art. VII(1)): starts 2026-01-01, NOT 2025-12-18/31
    canDeclareInactiveVerdict (mkInact (ymd 2025 12 18)) = .value false ∧
    canDeclareInactiveVerdict (mkInact (ymd 2025 12 31)) = .value false ∧
    canDeclareInactiveVerdict (mkInact (ymd 2026 1 1)) = .value true ∧
    -- J02 (Art. 92(4^1)-(4^3), Legea 239/2025 Arts. VII(2)-(7)): legacy cohorts & missing debt status
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2023, 12, 1⟩, ymd 2025 12 19, none, false, none, .unknown, some false, some false, some false⟩ = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2023, 12, 1⟩, ymd 2026 3 19, none, false, none, .unknown, some false, some false, some false⟩ = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2023, 12, 1⟩, ymd 2026 3 20, none, false, none, .unknown, some false, some false, some false⟩ = .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2022, 1, 10⟩, ymd 2026 1 19, none, false, none, .unknown, some false, some false, some false⟩ = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2022, 1, 10⟩, ymd 2026 1 20, none, false, none, .unknown, some false, some false, some false⟩ = .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2023, 12, 1⟩, ymd 2026 3 20, none, false, none, .unknown, some true, some false, some false⟩ = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2023, 12, 1⟩, ymd 2026 12 19, none, false, none, .unknown, some true, some false, some false⟩ = .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2023, 12, 1⟩, ymd 2025 12 19, none, false, none, .unknown, none, none, some false⟩ =
      .blocked (.missing [FactKey.inputFact "f_has_unpaid_fiscal_obligations" [], FactKey.inputFact "f_has_other_enforceable_budget_claims" []]) ∧
    -- J03 (Art. 149(2)): timely incomplete/incorrect docs require assessment/compliance measure; missing blocks
    evalDocCheckStepVerdict ⟨ymd 2026 3 2, 0, some (ymd 2026 3 12), false, some false⟩ (ymd 2026 4 15) =
      .value .assessmentOrComplianceMeasure ∧
    evalDocCheckStepVerdict ⟨ymd 2026 3 2, 0, some (ymd 2026 3 12), false, none⟩ (ymd 2026 4 15) =
      .blocked (.missing [FactKey.inputFact "f_documents_complete_and_correct" []]) ∧
    evalDocCheckStepVerdict ⟨ymd 2026 3 2, 0, some (ymd 2026 3 12), false, some true⟩ (ymd 2026 4 15) =
      .value .noAdjustment ∧
    -- J04 (Art. 209^1(8)(g), Legea 170/2026 Art. VI(2)): filed 7 Aug & pending on 8 Aug is BARRED; resolved 7 Aug passes
    simplifiedGrantVerdict {(mkSimp ⟨2026, 8, 7⟩ (ymd 2026 8 8)) with inInsolvencyPrevention := true} =
      .value none ∧
    simplifiedGrantVerdict {(mkSimp ⟨2026, 8, 7⟩ (ymd 2026 8 7)) with inInsolvencyPrevention := true} =
      .value (some (1000000, 12)) ∧
    -- J05 (Art. 209^1(6)(g)-(j)): withholding-only debt rejected; authorization-maintenance bar rejected
    simplifiedGrantVerdict
      {(mkSimp ⟨2026, 9, 1⟩ (ymd 2026 9 1)) with debtLines := [⟨1000000, false, false, false, false, true, false⟩]} =
      .value none ∧
    simplifiedGrantVerdict
      {(mkSimp ⟨2026, 9, 1⟩ (ymd 2026 9 1)) with mustPayInTermToKeepAuthorizationArt209_1_6_g := true} =
      .value none ∧
    -- J06 (Art. 165(1),(8)): inspection-debt selection pays debt 2 first; equal-date tie blocked in both orders
    vmap paidIds (evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false
        (.byInspectionOrFineIdArt165_8 2) 100 [obB, obA]) = .value [2] ∧
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false .none 100 [obA, {obB with ageDay := 10}] =
      .blocked blockerAmbiguousArt165EqualAgeTie ∧
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false .none 100 [{obB with ageDay := 10}, obA] =
      .blocked blockerAmbiguousArt165EqualAgeTie ∧
    -- J07 (Arts. 230(1), 230^1(1),(5)): pre-summons notice and late Apr 30 request allow execution; Mar 25 stays it
    canContinueForcedExecutionVerdict
      { forceBase with mediationNoticeOn := some (ymd 2026 3 1), mediationStatus := .unknownCompletion } = .value true ∧
    canContinueForcedExecutionVerdict
      { forceBase with facilityRequestedOn := some (ymd 2026 4 30) } = .value true ∧
    canContinueForcedExecutionVerdict
      { forceBase with facilityRequestedOn := some (ymd 2026 3 25) } = .value false ∧
    -- J08 (Art. 92(4^3)): resumed activity before ONRC temp-inactivity expiry prevents dissolution
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2026, 1, 5⟩, ymd 2027 7 2, none, false, some (ymd 2027 7 1), .resumedOn (ymd 2027 6 30), none, none, some false⟩ =
      .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2026, 1, 5⟩, ymd 2027 7 2, none, false, some (ymd 2027 7 1), .notResumed, none, none, some false⟩ =
      .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2026, 1, 5⟩, ymd 2027 7 2, none, false, some (ymd 2027 7 1), .unknown, none, none, some false⟩ =
      .blocked (.missing [FactKey.inputFact "f_resumption_status" []]) ∧
    -- J09 (Art. 122(4)): insolvency exception requires communication AT commencement (commDay == startDay)
    evalInspectionNoticeCompliantVerdict .other (ymd 2026 3 2) (ymd 2026 3 5) false (some .insolvency) =
      .value false ∧
    evalInspectionNoticeCompliantVerdict .other (ymd 2026 3 5) (ymd 2026 3 5) false (some .insolvency) =
      .value true ∧
    -- J10 (Arts. 126(2), 130(2)): 10-day Art. 9 hearing excluded -> 96 - 10 = 86 <= 90 (not terminated)
    evalInspectionDurationVerdict small 0 96 [] [(80, 90)] = .value .exceededPrimaryBeforeDouble ∧
    evalInspectionDurationVerdict small 0 96 [] [] = .value .terminatedDoubleDuration ∧
    -- J11 (Art. 149(1)-(2)): on Mar 3, docs first presented Mar 12 are not yet presented -> awaitingTaxpayer
    evalDocCheckStepVerdict ⟨ymd 2026 3 2, 0, some (ymd 2026 3 12), true, some true⟩ (ymd 2026 3 3) =
      .value .awaitingTaxpayer ∧
    -- J12 (Art. 206(2)(b)): low-fiscal-risk route waives Art. 186(1)(a) financial difficulty
    classicMaxGrantableMonthsVerdict
      ⟨.legalPerson, 1000000, 12, .lowFiscalRiskArt206, false, false, false, true, false, true, false, false, false, false⟩ =
      .value (some 12) ∧
    -- J13 (Arts. 186(4), 208(1)): exact 50% security blocks in evalClassicLatePenaltyOutcome too
    evalClassicLatePenaltyOutcome (.insufficient 5000 10000) .active = .blocked gapArt186_4ExactlyHalf ∧
    evalClassicLatePenaltyOutcome (.insufficient 4999 10000) .active = .value .includedInScheduleNotDeferred ∧
    -- J14 (Art. 200(1)): lost Art. 186/192 financial capacity bars classic maintenance
    canMaintainClassicRescheduling ⟨ymd 2026 9 1, .art194 'd', 0, false, true, true, false⟩ = .value false ∧
    canMaintainClassicRescheduling ⟨ymd 2026 9 1, .art194 'd', 0, false, true, true, true⟩ = .value true ∧
    -- J15 (Art. 209^1(6^1), Legea 239/2025 Art. IX(5)): prepayment bar gated strictly to filings after 2026-01-14
    simplifiedGrantVerdict
      {(mkSimp ⟨2025, 12, 16⟩ (ymd 2025 12 16)) with excludedObligationsPaidArt209_1_6_1 := false} =
      .value (some (1000000, 12)) ∧
    simplifiedGrantVerdict
      {(mkSimp ⟨2026, 1, 15⟩ (ymd 2026 1 15)) with excludedObligationsPaidArt209_1_6_1 := false} =
      .value none ∧
    -- J16 (Art. 165(2),(6)-(7)): Art. 1 pct. 36 fee exempt from fine diversion + insolvency/preventive/subsidy contexts
    vmap paidIds (evalAllocatePaymentArt165Verdict .localPropertyOwner .separateAccount true false (.byTaxTypeArt165_1 10) 100
        [⟨2, 1, 10, .selfDeclaredOrOrdinary, .feeArt1Pct36, 20, 100⟩,
         ⟨1, 1, 20, .inspectionAssessedOrFineArt165_8, .localContraventionalFine, 10, 100⟩]) = .value [2] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .insolvency .separateAccount false false .none 100
        [⟨1, 1, 10, .selfDeclaredOrOrdinary, .insolvencyCreditorClaimsBankruptcy, 10, 100⟩,
         ⟨2, 1, 10, .selfDeclaredOrOrdinary, .insolvencyOutsideCreditorClaims, 20, 100⟩]) = .value [2] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .preventiveRestructuring .separateAccount false false .none 100
        [⟨1, 1, 10, .selfDeclaredOrOrdinary, .preventiveRestructuringPlan, 10, 100⟩,
         ⟨2, 1, 10, .selfDeclaredOrOrdinary, .preventiveOutsideRestructuring, 20, 100⟩]) = .value [2] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .subsidyPeriodPriority .separateAccount false false .none 100
        [⟨1, 1, 10, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩,
         ⟨2, 1, 10, .selfDeclaredOrOrdinary, .subsidyPeriodObligation, 20, 100⟩]) = .value [2] ∧
    -- J17 (Arts. 75, 281(5)): Sat 2026-09-12 rolls to Mon 2026-09-14 -> Sun 13 Sep is false, Tue 15 Sep is true
    canBypassAppealAfter6MonthsVerdict ⟨2026, 3, 12⟩ 0 (ymd 2026 9 13) = .value false ∧
    canBypassAppealAfter6MonthsVerdict ⟨2026, 3, 12⟩ 0 (ymd 2026 9 14) = .value false ∧
    canBypassAppealAfter6MonthsVerdict ⟨2026, 3, 12⟩ 0 (ymd 2026 9 15) = .value true ∧
    -- J18 (Arts. 173(2), 197(1), 209^7(1)): fines accrue 0 interest; EU-fund titles block on OUG 66/2011
    evalClassicInterestDueRat .contraventionalFine 1000000 1 .debtorAssetSeizure = .value 0 ∧
    evalSimplifiedInterestDueRat (ymd 2026 1 1) .contraventionalFine 1000000 1 false = .value 0 ∧
    evalClassicInterestDueRat .ordinaryFiscalPrincipal 1000000 1 .debtorAssetSeizure = .value 200 ∧
    evalSimplifiedInterestDueRat (ymd 2026 1 1) .ordinaryFiscalPrincipal 1000000 1 false = .value 200 ∧
    evalClassicInterestDueRat .euFundsTitle 1000000 1 .debtorAssetSeizure =
      .blocked blockerExternalRegimeOug66_2011 ∧
    evalSimplifiedInterestDueRat (ymd 2026 1 1) .euFundsTitle 1000000 1 false =
      .blocked blockerExternalRegimeOug66_2011 := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Comprehensive Wave 3 V2 recheck-closure theorem proving EVERY SINGLE ONE of findings `R01–R13`
    from `discussion/recheck_lane_j_astra.md` now yields its exact statutory outcome (`decide +kernel`). -/
theorem check_R01_to_R13_closed :
    let legacyNonCo (evalD : Day) (taxDebt otherClaim : Option Bool) : Art92DissolutionFacts :=
      ⟨⟨2023, 12, 1⟩, evalD, none, false, none, .unknown, taxDebt, otherClaim, some false⟩
    let cleanLine (amt : Nat) : SimplifiedDebtLine :=
      ⟨amt, false, false, false, false, false, false⟩
    let mkSimp (filed : Core.Date) : SimplifiedApplicationFacts :=
      { filedOn := filed, resolutionDay := filed.serial,
        debtorKind := .legalPerson, debtLines := [cleanLine 1000000],
        oldestOverdueDueDay := if filed.year < 2025 then filed.serial - 30 else ymd 2025 12 1,
        certifiedUndisputedPublicReceivablesBani := 0,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasOpenSolidarityOrInsolvencyLiability := false,
        incorporatedOn := some ⟨2023, 1, 1⟩, allReturnsFiledOrAssessed := true,
        excludedObligationsPaidArt209_1_6_1 := true,
        mustPayInTermToKeepAuthorizationArt209_1_6_g := false,
        priorRejectionUnchangedConditionsArt209_3_4_c := false }
    let paidIds (r : AllocationResult) : List Nat :=
      (r.entries.filter (fun e => e.paidBani > 0)).map (·.obligationId)
    let vatOld : FiscalObligation := ⟨1, 1, 100, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let vatNew : FiscalObligation := ⟨2, 1, 100, .selfDeclaredOrOrdinary, .principalDue, 20, 100⟩
    let citOld : FiscalObligation := ⟨3, 1, 200, .selfDeclaredOrOrdinary, .principalDue, 5, 100⟩
    let forceOpen : ForcedExecutionFacts :=
      { hasCommunicatedTitlePastDue := true, summonsCommDay := ymd 2026 3 2,
        evalDay := ymd 2026 5 1, debtExtinguished := false,
        mediationNoticeOn := some (ymd 2026 3 10), mediationStatus := .stillOpen,
        facilityRequestedOn := none, pendingRefundGeDebtArt220_1 := false,
        suspendedArt233Or235 := false }
    -- R01 (Legea 239/2025 Art. VII(6)): 1-year deadline is 2026-12-18 inclusive (true on 18 Dec, false on 17 Dec)
    evalArt92AnafMustRequestDissolutionVerdict (legacyNonCo (ymd 2026 12 17) (some true) (some false)) = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict (legacyNonCo (ymd 2026 12 18) (some true) (some false)) = .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict (legacyNonCo (ymd 2026 12 19) (some true) (some false)) = .value true ∧
    -- R02 (Legea 239/2025 Arts. VII(4), VIII(1-2,15)): Legea 31/1990 SRL routed to ONRC, NOT ANAF direct petition; none blocks
    evalArt92DissolutionRouteVerdict {(legacyNonCo (ymd 2026 3 25) (some false) (some false)) with isCompanyLaw31 := some true} =
      .value .onrcRegistrarListArtVIII ∧
    evalArt92AnafMustRequestDissolutionVerdict {(legacyNonCo (ymd 2026 3 25) (some false) (some false)) with isCompanyLaw31 := some true} =
      .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict {(legacyNonCo (ymd 2026 3 25) (some false) (some false)) with isCompanyLaw31 := none} =
      .blocked (.missing [FactKey.inputFact "f_is_company_law31" []]) ∧
    -- R03 (Art. 165(1),(8)): tax-type designation pays older VAT first (even over older CIT); Art. 165(8) ID choice blocked on ordinary VAT
    vmap paidIds (evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byTaxTypeArt165_1 100) 100
        [citOld, vatNew, vatOld]) = .value [1] ∧
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byInspectionOrFineIdArt165_8 2) 100
        [citOld, vatNew, vatOld] = .blocked blockerInvalidArt165_8Designation ∧
    -- R04 (Art. 165(5)-(7)): statutory priority strictly dominates taxpayer tax-type designation
    vmap paidIds (evalAllocatePaymentArt165Verdict .subsidyPeriodPriority .separateAccount false false (.byTaxTypeArt165_1 200) 100
        [⟨1, 1, 100, .selfDeclaredOrOrdinary, .subsidyPeriodObligation, 20, 100⟩,
         ⟨2, 1, 200, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩]) = .value [1] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .deferralBeneficiary .separateAccount false false (.byTaxTypeArt165_1 200) 100
        [⟨1, 1, 100, .selfDeclaredOrOrdinary, .nonDeferredObligation, 20, 100⟩,
         ⟨2, 1, 200, .selfDeclaredOrOrdinary, .deferredObligation, 10, 100⟩]) = .value [1] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .insolvency .separateAccount false false (.byTaxTypeArt165_1 200) 100
        [⟨1, 1, 100, .selfDeclaredOrOrdinary, .insolvencyOutsideCreditorClaims, 20, 100⟩,
         ⟨2, 1, 200, .selfDeclaredOrOrdinary, .insolvencyReorganizationPlan, 10, 100⟩]) = .value [1] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .preventiveRestructuring .separateAccount false false (.byTaxTypeArt165_1 200) 100
        [⟨1, 1, 100, .selfDeclaredOrOrdinary, .preventiveOutsideRestructuring, 20, 100⟩,
         ⟨2, 1, 200, .selfDeclaredOrOrdinary, .preventiveRestructuringPlan, 10, 100⟩]) = .value [1] ∧
    -- R05 (Art. 230^1(2),(4)-(6)): open mediation stays execution on May 1; unknown completion blocks (never premature true)
    canContinueForcedExecutionVerdict forceOpen = .value false ∧
    canContinueForcedExecutionVerdict { forceOpen with mediationStatus := .unknownCompletion } =
      .blocked blockerMissingArt230_1MediationEnd ∧
    canContinueForcedExecutionVerdict { forceOpen with mediationStatus := .endedOn (ymd 2026 4 30) } = .value false ∧
    -- R06 (Legea 239/2025 Art. VII(2),(6)): exact entry-day declaration 2025-12-18 blocks on statutory boundary gap
    evalArt92AnafMustRequestDissolutionVerdict
      {(legacyNonCo (ymd 2026 12 19) none none) with declaredInactiveOn := ⟨2025, 12, 18⟩} =
      .blocked gapLaw239ArtVII_EntryDayBoundary ∧
    -- R07 (Legea 239/2025 Art. VII(3)-(4),(6)): zero tax debt + enforceable non-tax budget claim avoids 90-day debt-free route; missing blocks
    evalArt92AnafMustRequestDissolutionVerdict (legacyNonCo (ymd 2026 3 25) (some false) (some true)) = .value false ∧
    evalArt92AnafMustRequestDissolutionVerdict (legacyNonCo (ymd 2026 12 18) (some false) (some true)) = .value true ∧
    evalArt92AnafMustRequestDissolutionVerdict (legacyNonCo (ymd 2026 3 25) (some false) none) =
      .blocked (.missing [FactKey.inputFact "f_has_other_enforceable_budget_claims" []]) ∧
    -- R08 (Art. 92(4^3)): resuming activity on Jul 2 (after Jul 1 expiry, before Jul 3 filing) prevents dissolution
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2026, 1, 5⟩, ymd 2027 7 3, none, false, some (ymd 2027 7 1), .resumedOn (ymd 2027 7 2), none, none, some false⟩ =
      .value false ∧
    -- R09 (Art. 149(2)): ALL three triggers preserve statutory alternative .assessmentOrComplianceMeasure
    evalDocCheckStepVerdict ⟨ymd 2026 3 2, 0, none, false, some false⟩ (ymd 2026 4 15) =
      .value .assessmentOrComplianceMeasure ∧
    evalDocCheckStepVerdict ⟨ymd 2026 3 2, 0, some (ymd 2026 3 12), true, some true⟩ (ymd 2026 4 15) =
      .value .assessmentOrComplianceMeasure ∧
    -- R10 (OUG 20/2023 Art. III(1), Art. 209^1(6)(h)-(j)): strictly after 2023-04-06 (Apr 6 grants, Apr 7 excluded)
    simplifiedGrantVerdict {(mkSimp ⟨2023, 4, 6⟩) with debtLines := [⟨1000000, false, false, false, false, true, false⟩]} =
      .value (some (1000000, 12)) ∧
    simplifiedGrantVerdict {(mkSimp ⟨2023, 4, 7⟩) with debtLines := [⟨1000000, false, false, false, false, true, false⟩]} =
      .value none ∧
    -- R11 (Legea 239/2025 Art. IX(5), Art. 209^1(6^1)): strictly after 2026-01-14 (Jan 14 grants, Jan 15 barred)
    simplifiedGrantVerdict {(mkSimp ⟨2026, 1, 14⟩) with excludedObligationsPaidArt209_1_6_1 := false} =
      .value (some (1000000, 12)) ∧
    simplifiedGrantVerdict {(mkSimp ⟨2026, 1, 15⟩) with excludedObligationsPaidArt209_1_6_1 := false} =
      .value none ∧
    -- R12 (Art. 165(1),(8)): sole public allocator blocks underfunded equal-age ties in both list orders
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false .none 100
      [vatOld, {vatNew with ageDay := 10}] = .blocked blockerAmbiguousArt165EqualAgeTie ∧
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false .none 100
      [{vatNew with ageDay := 10}, vatOld] = .blocked blockerAmbiguousArt165EqualAgeTie ∧
    -- R13 (Arts. 197(5), 209^7(5)): non-EU special-regime claims block onto dedicated blockerSpecialInterestRegimeArt197_5
    evalClassicInterestDueRat .otherAuthoritySpecialRegime 1000000 1 .treasuryCash =
      .blocked blockerSpecialInterestRegimeArt197_5 ∧
    evalSimplifiedInterestDueRat (ymd 2026 1 1) .otherAuthoritySpecialRegime 1000000 1 false =
      .blocked blockerSpecialInterestRegimeArt197_5 ∧
    blockerSpecialInterestRegimeArt197_5 ≠ blockerExternalRegimeOug66_2011 := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Comprehensive Wave 3 V3 recheck-closure theorem proving EVERY SINGLE ONE of findings `S01–S05`
    from `discussion/recheck_lane_j_astra_v3.md` now yields its exact statutory outcome (`decide +kernel`). -/
theorem check_S01_to_S05_closed :
    let jan14 (ordinary recovery : Nat) : SimplifiedApplicationFacts :=
      { filedOn := ⟨2026, 1, 14⟩, resolutionDay := ymd 2026 1 14,
        debtorKind := .legalPerson,
        debtLines := [⟨ordinary, false, false, false, false, false, false⟩,
                      ⟨recovery, false, false, true, false, false, false⟩],
        oldestOverdueDueDay := ymd 2025 12 1, certifiedUndisputedPublicReceivablesBani := 0,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasOpenSolidarityOrInsolvencyLiability := false,
        incorporatedOn := some ⟨2023, 1, 1⟩, allReturnsFiledOrAssessed := true,
        excludedObligationsPaidArt209_1_6_1 := (recovery == 0),
        mustPayInTermToKeepAuthorizationArt209_1_6_g := false,
        priorRejectionUnchangedConditionsArt209_3_4_c := false }
    let paidIds (r : AllocationResult) : List Nat :=
      (r.entries.filter (fun e => e.paidBani > 0)).map (·.obligationId)
    let obA : FiscalObligation := ⟨1, 1, 7, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let obB : FiscalObligation := ⟨2, 1, 8, .selfDeclaredOrOrdinary, .principalDue, 20, 100⟩
    -- S01 (Art. 209^1(6)(f)): state-aid recovery deducted unconditionally on 14 Jan 2026 (6k eligible; 10k all recovery -> none)
    simplifiedGrantVerdict (jan14 600000 400000) = .value (some (600000, 12)) ∧
    simplifiedGrantVerdict (jan14 0 1000000) = .value none ∧
    simplifiedGrantVerdict (jan14 50000000 0) = .value (some (50000000, 12)) ∧
    simplifiedGrantVerdict { (jan14 50000000 0) with filedOn := ⟨2026, 1, 15⟩, resolutionDay := ymd 2026 1 15 } = .value none ∧
    simplifiedGrantVerdict { (jan14 1000000 0) with oldestOverdueDueDay := ymd 2026 1 25 } = .value none ∧
    simplifiedGrantVerdict {(jan14 600000 400000) with filedOn := ⟨2026, 1, 15⟩, resolutionDay := ymd 2026 1 15} =
      .value none ∧
    -- S02 (Art. 165(6)(a),(c), (6^1)(a)): mandatory age order ignores byTaxTypeArt165_1 in insolvency & preventive restructuring
    vmap paidIds (evalAllocatePaymentArt165Verdict .insolvency .separateAccount false false (.byTaxTypeArt165_1 8) 100
      [⟨2, 1, 8, .selfDeclaredOrOrdinary, .insolvencyOutsideCreditorClaims, 20, 100⟩,
       ⟨1, 1, 7, .selfDeclaredOrOrdinary, .insolvencyOutsideCreditorClaims, 10, 100⟩]) = .value [1] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .insolvency .separateAccount false false (.byTaxTypeArt165_1 8) 100
      [⟨2, 1, 8, .selfDeclaredOrOrdinary, .insolvencyCreditorClaimsBankruptcy, 20, 100⟩,
       ⟨1, 1, 7, .selfDeclaredOrOrdinary, .insolvencyCreditorClaimsBankruptcy, 10, 100⟩]) = .value [1] ∧
    vmap paidIds (evalAllocatePaymentArt165Verdict .preventiveRestructuring .separateAccount false false (.byTaxTypeArt165_1 8) 100
      [⟨2, 1, 8, .selfDeclaredOrOrdinary, .preventiveOutsideRestructuring, 20, 100⟩,
       ⟨1, 1, 7, .selfDeclaredOrOrdinary, .preventiveOutsideRestructuring, 10, 100⟩]) = .value [1] ∧
    -- S03 (Arts. 163(3-5),(7), 165(1)): separate-account excess stays unallocated (100/0 + 50); single-account distributes 50/50
    vmap (fun r => (r.entries.map (fun e => (e.obligationId, e.paidBani)), r.unallocatedBani))
      (evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byTaxTypeArt165_1 7) 150 [obB, obA]) =
      .value ([(1, 100), (2, 0)], 50) ∧
    vmap (fun r => (r.entries.map (fun e => (e.obligationId, e.paidBani)), r.unallocatedBani))
      (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 100 [obB, obA]) =
      .value ([(1, 50), (2, 50)], 0) ∧
    vmap (fun r => (r.entries.map (fun e => (e.obligationId, e.paidBani)), r.unallocatedBani))
      (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 100
        [obB, ⟨11, 1, 7, .selfDeclaredOrOrdinary, .principalDue, 10, 40⟩,
              ⟨12, 1, 7, .selfDeclaredOrOrdinary, .principalDue, 20, 60⟩]) =
      .value ([(11, 40), (12, 10), (2, 50)], 0) ∧
    evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 100
      [obA, obB, ⟨3, 1, 9, .selfDeclaredOrOrdinary, .principalDue, 30, 100⟩] =
      .blocked blockerArt163ProportionalRounding ∧
    -- S04 (Art. 92(4^1)-(4^3)): evalDay before declaredInactiveOn returns .none / false even with earlier temp expiry
    evalArt92DissolutionRouteVerdict
      ⟨⟨2026, 1, 15⟩, ymd 2026 1 10, none, false, some (ymd 2026 1 5), .notResumed, none, none, some false⟩ =
      .value .none ∧
    evalArt92AnafMustRequestDissolutionVerdict
      ⟨⟨2026, 1, 15⟩, ymd 2026 1 10, none, false, some (ymd 2026 1 5), .notResumed, none, none, some false⟩ =
      .value false ∧
    -- S05 (Art. 165(1),(8)): absent inspection ID or absent tax type blocks rather than silently paying obligation 1
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byInspectionOrFineIdArt165_8 99) 100
      [{ obA with origin := .inspectionAssessedOrFineArt165_8 }, { obB with origin := .inspectionAssessedOrFineArt165_8 }] =
      .blocked blockerInvalidArt165_8Designation ∧
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byTaxTypeArt165_1 99) 100
      [obA, obB] = .blocked blockerUnknownArt165DesignationTarget := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Comprehensive Wave 3 V4 recheck-closure theorem proving EVERY SINGLE ONE of findings `T01–T05`
    from `discussion/recheck_lane_j_astra_v4.md` now yields its exact statutory outcome (`decide +kernel`). -/
theorem check_T01_to_T05_closed :
    let mkSimpLines (filed : Core.Date) (ls : List SimplifiedDebtLine) : SimplifiedApplicationFacts :=
      { filedOn := filed, resolutionDay := filed.serial,
        debtorKind := .legalPerson, debtLines := ls,
        oldestOverdueDueDay := ymd 2025 12 1, certifiedUndisputedPublicReceivablesBani := 0,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasOpenSolidarityOrInsolvencyLiability := false,
        incorporatedOn := some ⟨2023, 1, 1⟩, allReturnsFiledOrAssessed := true,
        excludedObligationsPaidArt209_1_6_1 := true,
        mustPayInTermToKeepAuthorizationArt209_1_6_g := false,
        priorRejectionUnchangedConditionsArt209_3_4_c := false }
    let t01Overlapping := mkSimpLines ⟨2026, 6, 1⟩
      [⟨600000, false, false, false, false, false, false⟩,
       ⟨400000, false, true, false, false, true, false⟩]
    let t01Disjoint := mkSimpLines ⟨2026, 6, 1⟩
      [⟨200000, false, false, false, false, false, false⟩,
       ⟨400000, false, true, false, false, false, false⟩,
       ⟨400000, false, false, false, false, true, false⟩]
    let t01SingleExcl := mkSimpLines ⟨2026, 6, 1⟩
      [⟨600000, false, false, false, false, false, false⟩,
       ⟨400000, false, true, false, false, false, false⟩]
    let summary (r : AllocationResult) : List (Nat × Nat) × Nat :=
      (r.entries.map (fun e => (e.obligationId, e.paidBani)), r.unallocatedBani)
    let wB1 : FiscalObligation := ⟨1, 1, 7, .selfDeclaredOrOrdinary, .withholdingPrincipalDue, 20, 100⟩
    let pB2 : FiscalObligation := ⟨2, 2, 8, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let pB1 : FiscalObligation := ⟨2, 1, 8, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let locA : FiscalObligation := ⟨1, 1, 7, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let locB : FiscalObligation := ⟨2, 1, 8, .selfDeclaredOrOrdinary, .principalDue, 20, 100⟩
    let locFine : FiscalObligation := ⟨3, 1, 9, .inspectionAssessedOrFineArt165_8, .localContraventionalFine, 30, 40⟩
    let inspA : FiscalObligation := ⟨1, 1, 7, .inspectionAssessedOrFineArt165_8, .principalDue, 10, 100⟩
    let ordB : FiscalObligation := ⟨2, 1, 8, .selfDeclaredOrOrdinary, .principalDue, 20, 100⟩
    let sameTypeA2 : FiscalObligation := ⟨3, 1, 7, .selfDeclaredOrOrdinary, .principalDue, 5, 40⟩
    let insOut1 : FiscalObligation := ⟨1, 1, 7, .inspectionAssessedOrFineArt165_8, .insolvencyOutsideCreditorClaims, 10, 100⟩
    let insOut2 : FiscalObligation := ⟨2, 1, 8, .inspectionAssessedOrFineArt165_8, .insolvencyOutsideCreditorClaims, 20, 100⟩
    let insBk1 : FiscalObligation := ⟨1, 1, 7, .inspectionAssessedOrFineArt165_8, .insolvencyCreditorClaimsBankruptcy, 10, 100⟩
    let insBk2 : FiscalObligation := ⟨2, 1, 8, .inspectionAssessedOrFineArt165_8, .insolvencyCreditorClaimsBankruptcy, 20, 100⟩
    let prev1 : FiscalObligation := ⟨1, 1, 7, .inspectionAssessedOrFineArt165_8, .preventiveOutsideRestructuring, 10, 100⟩
    let prev2 : FiscalObligation := ⟨2, 1, 8, .inspectionAssessedOrFineArt165_8, .preventiveOutsideRestructuring, 20, 100⟩
    -- T01 (Art. 209^1(6)(e),(i), (7)(c), (8)(b)): overlapping exclusion deducted ONCE (6k granted); disjoint 2k denied
    t01Overlapping ≠ t01Disjoint ∧
    simplifiedGrantVerdict t01Overlapping = .value (some (600000, 12)) ∧
    simplifiedGrantVerdict t01Disjoint = .value none ∧
    simplifiedGrantVerdict t01SingleExcl = .value (some (600000, 12)) ∧
    -- T02 (Art. 163(3-5)): distinct budget/fund Stage 1 proportional split 50/50 vs same-budget withholding priority 100/0
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 100 [wB1, pB2]) =
      .value ([(1, 50), (2, 50)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 100 [wB1, pB1]) =
      .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 200
      [wB1, pB1, ⟨3, 2, 9, .selfDeclaredOrOrdinary, .principalDue, 10, 200⟩]) =
      .value ([(1, 100), (2, 0), (3, 100)], 0) ∧
    evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false false .none 100
      [wB1, ⟨2, 2, 8, .selfDeclaredOrOrdinary, .principalDue, 10, 200⟩] =
      .blocked blockerArt163ProportionalRounding ∧
    -- T03 (Arts. 163(2-5), 165(2)): local single-account proportional split 50/50; mandatory fine priority before split unless isFee
    vmap summary (evalAllocatePaymentArt165Verdict .localPropertyOwner .singleAccountArt163 false false .none 100 [locA, locB]) =
      .value ([(1, 50), (2, 50)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .localPropertyOwner .singleAccountArt163 false false .none 100 [locFine, locA, locB]) =
      .value ([(3, 40), (1, 30), (2, 30)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .localPropertyOwner .singleAccountArt163 true false .none 100 [locFine, locA, locB]) =
      .value ([(1, 50), (2, 50), (3, 0)], 0) ∧
    -- T04 (Arts. 163(7), 165(8)): separate-account Art. 165(8) selection NEVER spills excess onto another tax type
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byInspectionOrFineIdArt165_8 1) 150
      [inspA, ordB]) = .value ([(1, 100), (2, 0)], 50) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .localPropertyOwner .separateAccount false false (.byInspectionOrFineIdArt165_8 1) 150
      [inspA, ordB]) = .value ([(1, 100), (2, 0)], 50) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byInspectionOrFineIdArt165_8 1) 150
      [inspA, ordB, sameTypeA2]) = .value ([(1, 100), (3, 40), (2, 0)], 10) ∧
    -- T05 (Arts. 163(10), 165(6)(a),(c), (6^1)(a), (8)): mandatory age order overrides Art. 165(8) AND Art. 165(1) in BOTH modes
    vmap summary (evalAllocatePaymentArt165Verdict .insolvency .singleAccountArt163 false false (.byInspectionOrFineIdArt165_8 2) 100
      [insOut1, insOut2]) = .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .insolvency .separateAccount false false (.byInspectionOrFineIdArt165_8 2) 100
      [insOut1, insOut2]) = .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .insolvency .singleAccountArt163 false false (.byInspectionOrFineIdArt165_8 2) 100
      [insBk1, insBk2]) = .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .insolvency .separateAccount false false (.byInspectionOrFineIdArt165_8 2) 100
      [insBk1, insBk2]) = .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .preventiveRestructuring .singleAccountArt163 false false (.byInspectionOrFineIdArt165_8 2) 100
      [prev1, prev2]) = .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .preventiveRestructuring .separateAccount false false (.byInspectionOrFineIdArt165_8 2) 100
      [prev1, prev2]) = .value ([(1, 100), (2, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .insolvency .singleAccountArt163 false false (.byTaxTypeArt165_1 8) 100
      [insOut1, insOut2]) = .value ([(1, 100), (2, 0)], 0) := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Comprehensive Wave 3 V5 recheck-closure theorem proving EVERY SINGLE ONE of findings `U01–U07`
    plus the `Art. 163` provenance pin from `discussion/recheck_lane_j_astra63_v5.md` (`decide +kernel`). -/
theorem check_U01_to_U07_closed :
    let summary (r : AllocationResult) : List (Nat × Nat) × Nat :=
      (r.entries.map (fun e => (e.obligationId, e.paidBani)), r.unallocatedBani)
    let aDue : FiscalObligation := ⟨1, 1, 7, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let bDue : FiscalObligation := ⟨2, 2, 8, .selfDeclaredOrOrdinary, .principalDue, 10, 100⟩
    let bFut : FiscalObligation := ⟨3, 2, 8, .selfDeclaredOrOrdinary, .futureDue, 30, 200⟩
    let aFut : FiscalObligation := ⟨4, 1, 7, .selfDeclaredOrOrdinary, .futureDue, 30, 200⟩
    let locFee : FiscalObligation := ⟨1, 1, 10, .selfDeclaredOrOrdinary, .feeArt1Pct36, 10, 100⟩
    let locFine : FiscalObligation := ⟨2, 1, 20, .inspectionAssessedOrFineArt165_8, .localContraventionalFine, 5, 100⟩
    let subPrio : FiscalObligation := ⟨1, 1, 9, .selfDeclaredOrOrdinary, .subsidyPeriodObligation, 20, 40⟩
    let subOrdA : FiscalObligation := ⟨2, 1, 7, .inspectionAssessedOrFineArt165_8, .principalDue, 10, 100⟩
    let subOrdB : FiscalObligation := ⟨3, 1, 8, .selfDeclaredOrOrdinary, .principalDue, 15, 100⟩
    let dup1 : FiscalObligation := ⟨1, 1, 7, .inspectionAssessedOrFineArt165_8, .principalDue, 10, 100⟩
    let dup2 : FiscalObligation := ⟨1, 1, 8, .inspectionAssessedOrFineArt165_8, .principalDue, 20, 30⟩
    let classicOk : ClassicEligibilityFacts :=
      { debtorKind := .legalPerson, debtBani := 1000000, requestedMonths := 12,
        guaranteePosition := .fullRequired, inInsolvency := false, inInsolvencyPrevention := false,
        inDissolution := false, allReturnsFiledOrAssessed := true,
        hasFinancialDifficultyAndCapacity := true, hasSuretyshipOrExemptArt193_1 := true,
        hasUnpaidStateAidRecovery := false, hasExcludedExciseOrPriorRevoked := false,
        missingRequiredSupportingDocsArt192_3_c := false,
        priorRejectionUnchangedConditionsArt192_3_d := false }
    let simpOk : SimplifiedApplicationFacts :=
      { filedOn := ⟨2026, 6, 1⟩, resolutionDay := ymd 2026 6 1,
        debtorKind := .legalPerson,
        debtLines := [⟨1000000, false, false, false, false, false, false⟩],
        oldestOverdueDueDay := ymd 2025 12 1, certifiedUndisputedPublicReceivablesBani := 0,
        requestedMonths := 12, inBankruptcy := false, inDissolution := false,
        inInsolvencyPrevention := false, hasOpenSolidarityOrInsolvencyLiability := false,
        incorporatedOn := some ⟨2023, 1, 1⟩, allReturnsFiledOrAssessed := true,
        excludedObligationsPaidArt209_1_6_1 := true,
        mustPayInTermToKeepAuthorizationArt209_1_6_g := false,
        priorRejectionUnchangedConditionsArt209_3_4_c := false }
    -- U01 (Arts. 163(3-5), 165(1)(a-b)): Stage 1 budget split separates due from future; only surplus reaches future
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false true .none 100
      [aDue, bDue, bFut]) = .value ([(1, 50), (2, 50), (3, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false true .none 200
      [aDue, bDue, bFut]) = .value ([(1, 100), (2, 100), (3, 0)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .standardCentral .singleAccountArt163 false true .none 300
      [aDue, bDue, aFut, bFut]) = .value ([(1, 100), (2, 100), (4, 50), (3, 50)], 0) ∧
    -- U02 (Arts. 163(7), 165(2)): local separate-account fee payment blocks undesignated multi-type & never spills to fine
    evalAllocatePaymentArt165Verdict .localPropertyOwner .separateAccount true false .none 150
      [locFee, locFine] = .blocked blockerMissingArt163SeparateAccountTaxType ∧
    vmap summary (evalAllocatePaymentArt165Verdict .localPropertyOwner .separateAccount true false (.byTaxTypeArt165_1 10) 150
      [locFee, locFine]) = .value ([(1, 100), (2, 0)], 50) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .localPropertyOwner .separateAccount false false (.byTaxTypeArt165_1 10) 150
      [locFee, locFine]) = .value ([(2, 100), (1, 50)], 0) ∧
    -- U03 (Arts. 163(3-5),(7),(10), 165(7)): subsidy priority peeled off first, then normal account mode rules apply
    vmap summary (evalAllocatePaymentArt165Verdict .subsidyPeriodPriority .singleAccountArt163 false false .none 140
      [subPrio, subOrdA, subOrdB]) = .value ([(1, 40), (2, 50), (3, 50)], 0) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .subsidyPeriodPriority .separateAccount false false (.byTaxTypeArt165_1 7) 190
      [subPrio, subOrdA, subOrdB]) = .value ([(1, 40), (2, 100), (3, 0)], 50) ∧
    vmap summary (evalAllocatePaymentArt165Verdict .subsidyPeriodPriority .separateAccount false false (.byInspectionOrFineIdArt165_8 2) 190
      [subPrio, subOrdA, subOrdB]) = .value ([(1, 40), (2, 100), (3, 0)], 50) ∧
    evalAllocatePaymentArt165Verdict .subsidyPeriodPriority .separateAccount false false .none 140
      [subPrio, subOrdA, subOrdB] = .blocked blockerMissingArt163SeparateAccountTaxType ∧
    -- U04 (Art. 165): duplicate obligationId values blocked regardless of list order
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byInspectionOrFineIdArt165_8 1) 100
      [dup1, dup2] = .blocked blockerDuplicateArt165ObligationId ∧
    evalAllocatePaymentArt165Verdict .standardCentral .separateAccount false false (.byInspectionOrFineIdArt165_8 1) 100
      [dup2, dup1] = .blocked blockerDuplicateArt165ObligationId ∧
    -- U05 (Art. 193(3)-(4)): public entity with 60k assets & 101k req must furnish 60k; 0 assets exempt; none blocks
    evalClassicGuaranteeExemptVerdict (ymd 2026 8 8) true (some 6000000) .legalPerson 10000000 = .value false ∧
    evalClassicGuaranteeExemptVerdict (ymd 2026 8 8) true (some 0) .legalPerson 10000000 = .value true ∧
    evalClassicGuaranteeExemptVerdict (ymd 2026 8 8) true none .legalPerson 10000000 =
      .blocked (.missing [FactKey.inputFact "public_entity_eligible_assets_lei" []]) ∧
    evalClassicRequiredGuaranteeBaniVerdict 10000000 100000 0 0 .debtorAssetSeizure 12 true (some 6000000) =
      .value 6000000 ∧
    evalClassicRequiredGuaranteeBaniVerdict 10000000 100000 0 0 .debtorAssetSeizure 12 true (some 15000000) =
      .value 10100000 ∧
    evalClassicRequiredGuaranteeBaniVerdict 10000000 100000 0 0 .debtorAssetSeizure 12 true (some 0) = .value 0 ∧
    evalClassicRequiredGuaranteeBaniVerdict 10000000 100000 0 0 .debtorAssetSeizure 12 true none =
      .blocked (.missing [FactKey.inputFact "public_entity_eligible_assets_lei" []]) ∧
    -- U06 (Art. 209^7(6)): insolvency observation/reorganization blocks simplified interest; ordinary debtor gets 0.02%/day
    evalSimplifiedInterestDueRat (ymd 2026 6 1) .ordinaryFiscalPrincipal 600000 1 true =
      .blocked blockerInsolvencyInterestRegimeArt209_7_6 ∧
    evalSimplifiedInterestDueRat (ymd 2026 6 1) .ordinaryFiscalPrincipal 600000 1 false = .value 120 ∧
    -- U07 (Arts. 192(3)(c-d), 209^3(4)(c)): missing docs & unchanged prior-rejected resubmission refused
    classicMaxGrantableMonthsVerdict classicOk = .value (some 12) ∧
    classicMaxGrantableMonthsVerdict { classicOk with missingRequiredSupportingDocsArt192_3_c := true } = .value none ∧
    classicMaxGrantableMonthsVerdict { classicOk with priorRejectionUnchangedConditionsArt192_3_d := true } = .value none ∧
    simplifiedGrantVerdict simpOk = .value (some (1000000, 12)) ∧
    simplifiedGrantVerdict { simpOk with priorRejectionUnchangedConditionsArt209_3_4_c := true } = .value none ∧
    -- Art. 163 individual provenance pin verified (72 unique pins)
    findCpfArticleSha "163" = some 0x1d33062a388279f2385d3f546869e06382e3e5cbecaccdac1885b31b1d8d1911 := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

/-- Art. 276(5) measures the oral-hearing period "de la data înregistrării contestației": a registration on
    15 December 2024 is before coverage although its deadline would fall in 2025. -/
theorem deadline_governed_by_its_starting_event :
    evalAppealOralHearingDeadlineVerdict (ymd 2024 12 15) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalAppealOralHearingDeadlineVerdict (ymd 2025 1 2) = .value (ymd 2025 2 3) ∧
    evalCpfArt205CalendarDeadlineVerdict (ymd 2024 12 20) 30 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    cpcMonthsDeadlineVerdict ⟨2024, 12, 15⟩ 1 = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-! ## 12. Combined Certified Calculations (Inspection, Rescheduling, Forced Execution, Appeal, Inactivity) -/

/-- Single-record input for tax inspection duration limits and termination status (`CPF Arts. 113-133`). -/
structure TaxInspectionDurationFacts where
  profile : TaxpayerInspectionProfile
  startDay : Day
  evalDay : Day
  suspensionIntervals : List (Day × Day)
  art9HearingIntervals : List (Day × Day)
deriving DecidableEq, Repr

/-- Certified tax inspection duration limits, status, and decision-issuance authority (`CPF Art. 126`). -/
structure TaxInspectionDurationResult where
  primaryLimitDays : Nat
  doubleTerminationDays : Nat
  status : InspectionDurationStatus
  mayIssueDecision : Bool
deriving DecidableEq, Repr

/-- Evaluates tax inspection duration (`CPF Arts. 126, 130`), enforcing coverage bounds, chronological
    ordering of the inspection and all dated suspension/hearing intervals, and certifying primary/double
    limits, status, and decision authority without fabricating overlapping dates. -/
def evalTaxInspectionDuration (facts : TaxInspectionDurationFacts) : Verdict TaxInspectionDurationResult :=
  if facts.startDay < holidayTableMinDay || facts.evalDay < holidayTableMinDay then
    .blocked (.beforeCoverage holidayTableMinDay)
  else if facts.evalDay < facts.startDay then
    .blocked blockerInvertedInterval
  else if facts.suspensionIntervals.any (fun iv => iv.2 < iv.1) ||
          facts.art9HearingIntervals.any (fun iv => iv.2 < iv.1) then
    .blocked blockerInvertedInterval
  else
    Core.Verdict.bind
      (evalInspectionDurationVerdict facts.profile facts.startDay facts.evalDay
        facts.suspensionIntervals facts.art9HearingIntervals)
      fun st =>
        .value
          { primaryLimitDays := inspectionMaxDurationDays facts.profile
            doubleTerminationDays := inspectionDoubleDurationLimit facts.profile
            status := st
            mayIssueDecision := isInspectionMayIssueDecision st }

/-- Single-record input for classic payment rescheduling (`CPF Arts. 184-206`). -/
structure ClassicReschedulingFacts where
  debtorKind : ReschedulingDebtorKind
  debtLines : List SimplifiedDebtLine
  requestedMonths : Nat
  guaranteePosition : ClassicGuaranteePosition
  inInsolvency : Bool
  inInsolvencyPrevention : Bool
  inDissolution : Bool
  allReturnsFiledOrAssessed : Bool
  hasFinancialDifficulty : Bool
  hasRepaymentCapacity : Bool
  hasSuretyshipOrExemptArt193s1 : Bool
  hasExcludedExciseOrPriorRevoked : Bool
  missingRequiredSupportingDocs : Bool
  priorRejectionUnchangedConditions : Bool
deriving DecidableEq, Repr

/-- Certified classic payment rescheduling result including total, ordinary, and excluded debt totals. -/
structure ClassicReschedulingResult where
  eligible : Bool
  grantedMonths : Option Nat
  totalDebtBani : Nat
  ordinaryDebtBani : Nat
  excludedDebtBani : Nat
deriving DecidableEq, Repr

/-- Evaluates classic payment rescheduling (`CPF Arts. 184-206`) rejecting simplified-only debt exclusions
    (`withholding`/`gambling`) and certifying total, ordinary, and excluded debt amounts alongside grant months. -/
def evalClassicRescheduling (facts : ClassicReschedulingFacts) : Verdict ClassicReschedulingResult :=
  if facts.debtLines.any (fun l => l.isWithholding_i || l.isGambling_j) then
    .blocked (.outOfScope 18406)
  else
    let totalDebt : Nat := totalDebtLinesBani facts.debtLines
    let ordinaryDebt : Nat :=
      totalDebtLinesBani (facts.debtLines.filter fun l =>
        !(l.isPriorRevoked_a || l.isOtherBtoE || l.isStateAid_f || l.isExcise_h))
    let excludedDebt : Nat := totalDebt - ordinaryDebt
    let eligibilityFacts : ClassicEligibilityFacts :=
      { debtorKind := facts.debtorKind
        debtBani := (ordinaryDebt : Bani)
        requestedMonths := facts.requestedMonths
        guaranteePosition := facts.guaranteePosition
        inInsolvency := facts.inInsolvency
        inInsolvencyPrevention := facts.inInsolvencyPrevention
        inDissolution := facts.inDissolution
        allReturnsFiledOrAssessed := facts.allReturnsFiledOrAssessed
        hasFinancialDifficultyAndCapacity := facts.hasFinancialDifficulty && facts.hasRepaymentCapacity
        hasSuretyshipOrExemptArt193_1 := facts.hasSuretyshipOrExemptArt193s1
        hasUnpaidStateAidRecovery := facts.debtLines.any (·.isStateAid_f)
        hasExcludedExciseOrPriorRevoked := facts.hasExcludedExciseOrPriorRevoked
        missingRequiredSupportingDocsArt192_3_c := facts.missingRequiredSupportingDocs
        priorRejectionUnchangedConditionsArt192_3_d := facts.priorRejectionUnchangedConditions }
    Core.Verdict.bind (classicMaxGrantableMonthsVerdict eligibilityFacts) fun granted =>
      .value
        { eligible := granted.isSome
          grantedMonths := granted
          totalDebtBani := totalDebt
          ordinaryDebtBani := ordinaryDebt
          excludedDebtBani := excludedDebt }

/-- Single-record input for simplified payment rescheduling (`CPF Arts. 209^1-209^14`). -/
structure SimplifiedReschedulingFacts where
  application : SimplifiedApplicationFacts
  inInsolvencyOrDissolution : Option Bool
deriving DecidableEq, Repr

/-- Certified simplified payment rescheduling result including granted amount, granted months, and debt pool totals. -/
structure SimplifiedReschedulingResult where
  eligible : Bool
  grantedAmountBani : Option Nat
  grantedMonths : Option Nat
  totalDebtBani : Nat
  ordinaryDebtBani : Nat
  excludedDebtBani : Nat
deriving DecidableEq, Repr

/-- Evaluates simplified payment rescheduling (`CPF Arts. 209^1-209^14`) enforcing coverage bounds,
    consistency of excluded-obligations prepayment and insolvency/dissolution flags, and requiring
    incorporation evidence for legal persons and associations when `Art. 209^1(2)` seniority applies. -/
def evalSimplifiedRescheduling (facts : SimplifiedReschedulingFacts) : Verdict SimplifiedReschedulingResult :=
  let app := facts.application
  if !app.filedOn.isValid then
    .blocked blockerInvalidCivilDate
  else if app.filedOn.serial < holidayTableMinDay || app.resolutionDay < holidayTableMinDay then
    .blocked (.beforeCoverage holidayTableMinDay)
  else if app.resolutionDay < app.filedOn.serial then
    .blocked blockerInvertedInterval
  else if app.excludedObligationsPaidArt209_1_6_1 &&
     app.debtLines.any (fun l => 0 < l.amountBani && (l.isPriorRevoked_a || l.isStateAid_f)) then
    .blocked (.conflict 20901 20901)
  else if (app.inBankruptcy || app.inDissolution) && facts.inInsolvencyOrDissolution == some false then
    .blocked (.conflict 20901 20901)
  else if law239_2025_simplifiedEffDay ≤ app.filedOn.serial &&
          app.debtorKind != .naturalPerson && app.incorporatedOn.isNone then
    .blocked (.missing [FactKey.inputFact "facts_application_incorporated_on_date" []])
  else
    let totalDebt : Nat := totalDebtLinesBani app.debtLines
    let ordinaryDebt : Nat := eligibleDebtLinesBani app.filedOn.serial app.debtLines
    let excludedDebt : Nat := totalDebt - ordinaryDebt
    Core.Verdict.bind (simplifiedGrantVerdict app) fun grantOpt =>
      .value
        { eligible := grantOpt.isSome
          grantedAmountBani := grantOpt.map Prod.fst
          grantedMonths := grantOpt.map Prod.snd
          totalDebtBani := totalDebt
          ordinaryDebtBani := ordinaryDebt
          excludedDebtBani := excludedDebt }

/-- Single-record input for forced execution continuation and `Art. 227(1)` 150% seizure ceiling (`CPF Arts. 220-235`). -/
structure ForcedExecutionAndSeizureFacts where
  hasCommunicatedTitlePastDue : Bool
  summonsCommDay : Day
  evalDay : Day
  claimsPlusCostsBani : Bani
  mediationNoticeOn : Option Day
  mediationStatus : Option MediationCompletionStatus
  facilityRequestedOn : Option Day
  pendingRefundGeDebt : Bool
  suspendedArt233Or235 : Bool
deriving DecidableEq, Repr

/-- Certified forced execution continuation verdict combined with the `Art. 227(1)` ordinary seizure ceiling. -/
structure ForcedExecutionAndSeizureResult where
  canContinueForcedExecution : Bool
  ordinarySeizureCapExactBani : Rat
deriving DecidableEq, Repr

/-- Evaluates forced execution continuation (`CPF Arts. 220-235`) and the `Art. 227(1)` 150% seizure ceiling
    while rejecting mediation status provided without a prior mediation notification date. -/
def evalForcedExecutionAndSeizure (facts : ForcedExecutionAndSeizureFacts) :
    Verdict ForcedExecutionAndSeizureResult :=
  if facts.claimsPlusCostsBani < 0 then
    .blocked (.conflict 227 227)
  else if facts.mediationNoticeOn.isNone && facts.mediationStatus.isSome then
    .blocked (.conflict 2301 2301)
  else
    let execFacts : ForcedExecutionFacts :=
      { hasCommunicatedTitlePastDue := facts.hasCommunicatedTitlePastDue
        summonsCommDay := facts.summonsCommDay
        evalDay := facts.evalDay
        debtExtinguished := facts.claimsPlusCostsBani == 0
        mediationNoticeOn := facts.mediationNoticeOn
        mediationStatus := facts.mediationStatus.getD .unknownCompletion
        facilityRequestedOn := facts.facilityRequestedOn
        pendingRefundGeDebtArt220_1 := facts.pendingRefundGeDebt
        suspendedArt233Or235 := facts.suspendedArt233Or235 }
    let execVerdict :=
      match canContinueForcedExecutionVerdict execFacts with
      | .blocked b =>
          if b == blockerMissingArt230_1MediationEnd then
            .blocked (.missing [FactKey.inputFact "facts_mediation_status" []])
          else .blocked b
      | v => v
    Core.Verdict.bind execVerdict fun canContinue =>
      .value
        { canContinueForcedExecution := canContinue
          ordinarySeizureCapExactBani := seizureAssetCapRat facts.claimsPlusCostsBani }

/-- Single-record input for administrative appeal timeliness, competent organ, and `Art. 278` bail (`CPF Arts. 268-281`). -/
structure AdministrativeAppealFacts where
  issuingAuthority : IssuingTaxAuthority
  actCommunicationDate : Core.Date
  appealFilingDay : Day
  hasArt46AppealInstructions : Bool
  suspensionSubject : Art278SuspensionSubject
deriving DecidableEq, Repr

/-- Certified administrative appeal deadline, timeliness, competent organ, and judicial suspension bail. -/
structure AdministrativeAppealResult where
  appealDeadline : Day
  timelyFiled : Bool
  competentOrgan : AppealCompetentOrgan
  suspensionGuaranteeExactBani : Rat
deriving DecidableEq, Repr

/-- Evaluates administrative appeal deadline, timeliness, competent resolution organ, and `Art. 278(2)` bail together. -/
def evalAdministrativeAppeal (facts : AdministrativeAppealFacts) : Verdict AdministrativeAppealResult :=
  Core.Verdict.bind (appealDeadlineVerdict facts.actCommunicationDate facts.hasArt46AppealInstructions) fun dl =>
    Core.Verdict.bind
      (isAppealTimelyVerdict facts.actCommunicationDate facts.hasArt46AppealInstructions facts.appealFilingDay)
      fun timely =>
        .value
          { appealDeadline := dl
            timelyFiled := timely
            competentOrgan := appealCompetentOrgan facts.issuingAuthority
            suspensionGuaranteeExactBani := art278GuaranteeBaniRat facts.suspensionSubject }

/-- Single-record input for fiscal inactivity declaration (`CPF Art. 92`). -/
structure FiscalInactivityFacts where
  inactivity : InactivityDeclarationFacts
  noticeCommunicated : Option Bool
deriving DecidableEq, Repr

/-- Certified fiscal inactivity declaration result (`CPF Art. 92`). -/
structure FiscalInactivityResult where
  canDeclareInactive : Bool
  ground : InactivityGround
deriving DecidableEq, Repr

/-- Evaluates whether ANAF may declare a taxpayer fiscally inactive (`CPF Art. 92`), enforcing coverage,
    rejecting a notice communication date when marked not communicated, and blocking as missing fact
    when a mandatory pre-declaration notice is communicated without its date (or unconfirmed). The notice is asked only
    when the ground can lead to a declaration at all (`hasApplicableGround`). -/
def evalFiscalInactivity (facts : FiscalInactivityFacts) : Verdict FiscalInactivityResult :=
  if facts.inactivity.declarationDay < holidayTableMinDay then
    .blocked (.beforeCoverage holidayTableMinDay)
  else if facts.noticeCommunicated == some false && facts.inactivity.noticeCommDay.isSome then
    .blocked (.conflict 9203 9203)
  else if facts.inactivity.hasApplicableGround && 0 < inactivityNoticeCureDays facts.inactivity.ground &&
          facts.inactivity.noticeCommDay.isNone && facts.noticeCommunicated != some false then
    let missing : List FactKey :=
      (if facts.noticeCommunicated.isNone then [FactKey.inputFact "facts_notice_communicated" []] else []) ++
      [FactKey.inputFact "facts_inactivity_notice_comm_date" []]
    .blocked (.missing missing)
  else
    Core.Verdict.bind (canDeclareInactiveVerdict facts.inactivity) fun canDeclare =>
      .value { canDeclareInactive := canDeclare, ground := facts.inactivity.ground }

theorem cpf_full_combined_calculations_sanity :
    -- 105 elapsed days, 10 suspension days, 10 disjoint hearing days -> 85 effective <= 90 (may issue decision)
    evalTaxInspectionDuration
      { profile := { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
        startDay := ymd 2026 3 1
        evalDay := ymd 2026 3 1 + 105
        suspensionIntervals := [(ymd 2026 3 20, ymd 2026 3 30)]
        art9HearingIntervals := [(ymd 2026 3 1, ymd 2026 3 11)] } =
      .value
        { primaryLimitDays := 45
          doubleTerminationDays := 90
          status := .exceededPrimaryBeforeDouble
          mayIssueDecision := true } ∧
    -- Inverted suspension interval blocks cleanly
    evalTaxInspectionDuration
      { profile := { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
        startDay := ymd 2026 3 1
        evalDay := ymd 2026 4 1
        suspensionIntervals := [(ymd 2026 3 20, ymd 2026 3 10)]
        art9HearingIntervals := [] } =
      .blocked blockerInvertedInterval ∧
    -- Pre-2025 inspection blocks as beforeCoverage
    evalTaxInspectionDuration
      { profile := { size := .other, hasSecondaryEstablishments := false, isNonResident := false }
        startDay := ymd 2024 6 1
        evalDay := ymd 2024 9 1
        suspensionIntervals := []
        art9HearingIntervals := [] } =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- Missing incorporation evidence for simplified rescheduling blocks as missing fact (not denial)
    evalSimplifiedRescheduling
      { application :=
          { debtorKind := .legalPerson
            filedOn := ⟨2026, 3, 1⟩
            resolutionDay := ymd 2026 3 10
            oldestOverdueDueDay := ymd 2026 1 25
            debtLines :=
              [ { amountBani := 1000000
                  isPriorRevoked_a := false
                  isOtherBtoE := false
                  isStateAid_f := false
                  isExcise_h := false
                  isWithholding_i := false
                  isGambling_j := false } ]
            certifiedUndisputedPublicReceivablesBani := 0
            requestedMonths := 12
            inBankruptcy := false
            inDissolution := false
            inInsolvencyPrevention := false
            hasOpenSolidarityOrInsolvencyLiability := false
            incorporatedOn := none
            allReturnsFiledOrAssessed := true
            excludedObligationsPaidArt209_1_6_1 := true
            mustPayInTermToKeepAuthorizationArt209_1_6_g := false
            priorRejectionUnchangedConditionsArt209_3_4_c := false }
        inInsolvencyOrDissolution := some false } =
      .blocked (.missing [FactKey.inputFact "facts_application_incorporated_on_date" []]) ∧
    evalForcedExecutionAndSeizure
      { hasCommunicatedTitlePastDue := true
        summonsCommDay := ymd 2026 3 2
        evalDay := ymd 2026 3 25
        claimsPlusCostsBani := 1000000
        mediationNoticeOn := none
        mediationStatus := none
        facilityRequestedOn := none
        pendingRefundGeDebt := false
        suspendedArt233Or235 := false } =
      .value { canContinueForcedExecution := true, ordinarySeizureCapExactBani := 1500000 } ∧
    evalForcedExecutionAndSeizure
      { hasCommunicatedTitlePastDue := true
        summonsCommDay := ymd 2026 3 2
        evalDay := ymd 2026 3 25
        claimsPlusCostsBani := 1000000
        mediationNoticeOn := none
        mediationStatus := some .stillOpen
        facilityRequestedOn := none
        pendingRefundGeDebt := false
        suspendedArt233Or235 := false } =
      .blocked (.conflict 2301 2301) ∧
    evalAdministrativeAppeal
      { issuingAuthority := .centralTaxAuthorityAnaf
        actCommunicationDate := ⟨2026, 3, 2⟩
        appealFilingDay := ymd 2026 4 10
        hasArt46AppealInstructions := true
        suspensionSubject := .pecuniary 1000000 } =
      .value
        { appealDeadline := ymd 2026 4 17
          timelyFiled := true
          competentOrgan := .ministryOfFinanceSpecializedStructure
          suspensionGuaranteeExactBani := 100000 } ∧
    evalFiscalInactivity
      { inactivity :=
          { entityForm := .legalPerson
            insolvencyStatus := .activeOrdinary
            ground := .noFilingInSemester
            groundPresent := true
            declarationDay := ymd 2026 4 1
            noticeCommDay := some (ymd 2026 3 1)
            curedWithinNoticeWindow := false }
        noticeCommunicated := some false } =
      .blocked (.conflict 9203 9203) ∧
    -- Communicated inactivity notice lacking its date blocks as missing fact (not denial)
    evalFiscalInactivity
      { inactivity :=
          { entityForm := .legalPerson
            insolvencyStatus := .activeOrdinary
            ground := .noFilingInSemester
            groundPresent := true
            declarationDay := ymd 2026 4 1
            noticeCommDay := none
            curedWithinNoticeWindow := false }
        noticeCommunicated := some true } =
      .blocked (.missing [FactKey.inputFact "facts_inactivity_notice_comm_date" []]) ∧
    -- Confirmed not communicated notice yields genuine negative decision
    evalFiscalInactivity
      { inactivity :=
          { entityForm := .legalPerson
            insolvencyStatus := .activeOrdinary
            ground := .noFilingInSemester
            groundPresent := true
            declarationDay := ymd 2026 4 1
            noticeCommDay := none
            curedWithinNoticeWindow := false }
        noticeCommunicated := some false } =
      .value { canDeclareInactive := false, ground := .noFilingInSemester } := by
  decide +kernel

/-- `Art. 92(1) lit. h), (3^1)` from `2026-12-19`: a company that sent none of its invoices through RO e-Factura for
    three months can be declared inactive only after the 5 days from the notice (communicated on 4 January 2027,
    they end on Monday 11 January). Without the notice the rule asks for it from 29 December 2026, the first day on which
    any notice can have run out. For a company in bankruptcy (`Art. 92(1^1)`) the ground does not apply. -/
theorem art92_1_h_declaration_needs_a_notice_under_the_ground :
    let declare (day : Day) (notice : Option Day) (insolvency : Art92InsolvencyStatus) (cured : Bool) :=
      (evalFiscalInactivity
        { inactivity :=
            { entityForm := .legalPerson, insolvencyStatus := insolvency, ground := .noEInvoiceSentFor3Months
              groundPresent := true, declarationDay := day, noticeCommDay := notice
              curedWithinNoticeWindow := cured }
          noticeCommunicated := none }).map (·.canDeclareInactive)
    declare (ymd 2026 12 18) (some (ymd 2026 12 7)) .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 18) none .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 19) none .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 28) none .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 28) (some (ymd 2026 12 19)) .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 29) (some (ymd 2026 12 19)) .activeOrdinary false = .value true ∧
    declare (ymd 2026 12 29) none .activeOrdinary false =
      .blocked (.missing [FactKey.inputFact "facts_notice_communicated" [],
        FactKey.inputFact "facts_inactivity_notice_comm_date" []]) ∧
    declare (ymd 2027 1 11) (some (ymd 2027 1 4)) .activeOrdinary false = .value false ∧
    declare (ymd 2027 1 12) (some (ymd 2027 1 4)) .activeOrdinary false = .value true ∧
    declare (ymd 2027 1 12) (some (ymd 2027 1 4)) .activeOrdinary true = .value false ∧
    -- a notice of 18 December 2026 precedes the ground, one of 21 December starts the 5 free days (to Monday 28 December)
    declare (ymd 2027 1 12) (some (ymd 2026 12 18)) .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 28) (some (ymd 2026 12 21)) .activeOrdinary false = .value false ∧
    declare (ymd 2026 12 29) (some (ymd 2026 12 21)) .activeOrdinary false = .value true ∧
    -- Art. 92(1^1): in bankruptcy the notice cannot change the answer, so it is not asked
    declare (ymd 2027 1 12) (some (ymd 2027 1 4)) .bankruptcy false = .value false ∧
    declare (ymd 2027 1 12) none .bankruptcy false = .value false := by
  decide +kernel

end RoFiscal.Procedure.Cpf_Full
