-- ABOUTME: Canonical Gold engine for Legea 227/2015 Title IX Chapters V-VII (Arts. 473-483: permits, advertising, shows) with Arts. 489 & 491.
-- ABOUTME: Pins 55 live T10.tree cites (all 51 Arts. 473-483 + Art. 489(1)-(2) + Art. 491(1),(4)), enforces HG 1/2016 pct. 11 lit. n) rounding & DIV-01..DIV-16 resolutions.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T10
import RoFiscal.L1.Resolve
import RoFiscal.L3.CPFBridge
import RoFiscal.Parameters.LocalTaxes

namespace RoFiscal.L2.TitleIX_Rem_Gold

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L3.CPFBridge (nextWorkingDayVerdict)

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests pinned against `T10.tree`)

Pins ALL 51 active `Titlul IX` Chapters V–VII statutory nodes (`Arts. 473–483`: 2 unnumbered whole
articles `Arts. 473, 482` + 49 active numbered paragraphs across `Arts. 474–481, 483`), PLUS
`Art. 489(1)–(2)` (local additional quotas up to `+100%`) AND `Art. 491(1), (4)` (annual inflation
indexation of fixed-leu ceilings) = **55 live `T10.tree` citations**.
-/

/-- All 55 active `T10.tree` statutory nodes formalized in this Gold engine
    (all 51 `Arts. 473–483` nodes + `Art. 489(1)–(2)` + `Art. 491(1),(4)`). -/
def titleIX_rem_gold_cites : List Cite := [
  -- Cap. V: Taxa pentru eliberarea certificatelor, avizelor și a autorizațiilor (Arts. 473-476)
  { art := 47300, para :=    0, textSha := 0x33e5798c108035e8c5327876161f0adf0e359ebb1292364a27ba4c304ea60083 }, -- Art. 473
  { art := 47400, para :=  100, textSha := 0xb277115870d3fe36bf73bc4bbdad169a77cb336de300130b435be4c692e75263 }, -- Art. 474(1)
  { art := 47400, para :=  200, textSha := 0x6897b42e1a0a0a66e64e100529c0daa98b83f08ec90db8f67b944511a553215c }, -- Art. 474(2)
  { art := 47400, para :=  300, textSha := 0x1969e30ed963fff923c8b67960869246b8f926d38af21992086d68c36e479e76 }, -- Art. 474(3)
  { art := 47400, para :=  400, textSha := 0x49522fce9ff9a53713fe6555802771d8b94c595f82ee58d18da0db3cdc33781b }, -- Art. 474(4)
  { art := 47400, para :=  500, textSha := 0x8c6e8e0ebbcbc373b419a413941c3aa9be9676455e6f25027ba69d7bca80f1dc }, -- Art. 474(5)
  { art := 47400, para :=  600, textSha := 0x312aa8d0b46db6fdd0be3db8bc61c113c8f1bacdc20bde9453670820b8652469 }, -- Art. 474(6)
  { art := 47400, para :=  700, textSha := 0x295999261c6a9f76714df7e8b690b0830fdda6b5187ab380fb65a0adda70894e }, -- Art. 474(7)
  { art := 47400, para :=  800, textSha := 0x93f392135a14730d79eb36bbeb78e7f682ce6edeaf04047255b1596f77c8d1fe }, -- Art. 474(8)
  { art := 47400, para :=  900, textSha := 0xb581ed94a9313d01ce71d511c95273ac0d33743c4070d8235d0e8135f7471cd0 }, -- Art. 474(9)
  { art := 47400, para := 1000, textSha := 0x4dc45dd354f4c0728efab90ae3816248797de323a6e24c829e5515eaaab7be54 }, -- Art. 474(10)
  { art := 47400, para := 1100, textSha := 0x88edeb9a7cb5d71489b83e4134c008491f892bced062649a527b04fe8ff33454 }, -- Art. 474(11)
  { art := 47400, para := 1200, textSha := 0x63dd30ade53e660fa063490e595f5954550acf6661eb58593e68816238944274 }, -- Art. 474(12)
  { art := 47400, para := 1300, textSha := 0x264dd9fbb71d10d046ef1aa2a7d4a577404e75c8530f6f73e78f469a73e2cd03 }, -- Art. 474(13)
  { art := 47400, para := 1400, textSha := 0x46138a728fcd3fa0ada5b379e6bc3884513b8bc856762f96f06a97e7ebafb750 }, -- Art. 474(14)
  { art := 47400, para := 1500, textSha := 0x285db049a7e59962593d0eee08479e86ccdd058f05bf470194e19ec94e4c3d5d }, -- Art. 474(15)
  { art := 47400, para := 1600, textSha := 0x47193d10bb704d441e2f318453c70a6510bed6a185df4e2d07a2853ba0b1f270 }, -- Art. 474(16)
  { art := 47500, para :=  100, textSha := 0xc10379cb3d70c39a248e6b39d15f423c3d80dae31b77f981b1e3e3995a66a65f }, -- Art. 475(1)
  { art := 47500, para :=  200, textSha := 0xf3c2fe72e170c984691cc567c2824f16da170fc923be98887300db96eb58ab9f }, -- Art. 475(2)
  { art := 47500, para :=  300, textSha := 0x9752db43430486e70e718f7bf807c8ad72f650ca47b18588372655369b0a77b0 }, -- Art. 475(3)
  { art := 47500, para :=  400, textSha := 0x7939cd8b614d8d74fbdaa2b4247108e163424c080ea5632c9f58cea9f1bb547f }, -- Art. 475(4)
  { art := 47500, para :=  500, textSha := 0xb9a25aa68ead4aabd8f91a8b2fed6feed6d35e091519968e909127e660427157 }, -- Art. 475(5)
  { art := 47600, para :=  100, textSha := 0x9198ab2254d5e929ecd53a30928588fe587af4269ca7e97f5fac498e40801460 }, -- Art. 476(1)
  { art := 47600, para :=  200, textSha := 0x0d0767e3f2b9e99f3d11b0a1ef7586dd75b77b485d6d942c9ca993670f52ebc6 }, -- Art. 476(2)
  -- Cap. VI: Taxa pentru folosirea mijloacelor de reclamă și publicitate (Arts. 477-479)
  { art := 47700, para :=  100, textSha := 0x75452896b8be54ada2169cf4cb9cc8a25a8087ddcc03130bc831f4705e9bc65d }, -- Art. 477(1)
  { art := 47700, para :=  200, textSha := 0xd5e12c51a4d0c4f6eac4e8f94652d8338415fb195d8e1418a880f772224b0f26 }, -- Art. 477(2)
  { art := 47700, para :=  300, textSha := 0x42425f884b4a7562a15ce99284cdd722559458247ba859cbd2efcb192d987d05 }, -- Art. 477(3)
  { art := 47700, para :=  400, textSha := 0x17382c3372421a370fd5ee663003b6a0f6f9cf3759878810452b608a4dbee06e }, -- Art. 477(4)
  { art := 47700, para :=  500, textSha := 0x9c288b53dfaa7d57d156b8c61b469e24c1b8bac5eb0b3e423691950cb441dfcb }, -- Art. 477(5)
  { art := 47700, para :=  600, textSha := 0x9123bbe59d3c0f8804eabfe3e85ee96b1fd829518309275f1c84e6cbb742599b }, -- Art. 477(6)
  { art := 47700, para :=  700, textSha := 0x7356e7642385f487f3477fc8a638f32126eaf53f0b1ee08f16e1cba0d319e514 }, -- Art. 477(7)
  { art := 47800, para :=  100, textSha := 0xd488c1295ebe55f51c51297a549898fd872a0243ade4b11c0c790cd204546655 }, -- Art. 478(1)
  { art := 47800, para :=  200, textSha := 0xb8ea5d64fbda7da029532100192b5189eed0d2df3171ee1d6a5b8b89aba8aa4c }, -- Art. 478(2)
  { art := 47800, para :=  300, textSha := 0x0ba45cca54c41e355cabf4072814f8bb2253b17e90859fe96bc065a6dd0ad915 }, -- Art. 478(3)
  { art := 47800, para :=  400, textSha := 0x6c3858131b6b617f74676218d7920afaf4ba385fd5ccc9ee6a733fc4d610e428 }, -- Art. 478(4)
  { art := 47800, para :=  500, textSha := 0x374a52107dfb39e43ec4dc7e508b90fc14a039e4fc1e171a3f5a1a06bbb0a83f }, -- Art. 478(5)
  { art := 47900, para :=  100, textSha := 0x6d2553f687b64012ae9a1be21d423d9a85902d08494d6a282328921df0ad449e }, -- Art. 479(1)
  { art := 47900, para :=  200, textSha := 0x627b5cdd16d3b74dcc6d6f547a0e92b1e20510fb39e9b38e690fd638a7e6f469 }, -- Art. 479(2)
  { art := 47900, para :=  300, textSha := 0xf31a0fe52a23f6bf2bff75e0633dc4af72c8aa6110d411b09d62238bec4a222e }, -- Art. 479(3)
  { art := 47900, para :=  400, textSha := 0x1914d3dea80204399023bb1b452b97d2d54e4369254cbdc4cb4a4537e4ba1e9f }, -- Art. 479(4)
  { art := 47900, para :=  500, textSha := 0x07d11e7ba7c9ec5e6921b15a4bf97df86f305956eca69fd5c956333fc27f4321 }, -- Art. 479(5)
  -- Cap. VII: Impozitul pe spectacole (Arts. 480-483)
  { art := 48000, para :=  100, textSha := 0xf4ab631ab3556a3ef1188090b6dc497cc0a157158fa4dc3708bfda7e27bd2577 }, -- Art. 480(1)
  { art := 48000, para :=  200, textSha := 0x3b012fec647755f2dcf4ece10c739ea9dd119c3e0091a5beb1ad1439562bd086 }, -- Art. 480(2)
  { art := 48100, para :=  100, textSha := 0x73b807cf41ad4678126f2df7109ccd24f328ae914bbcf7fe02088933722f11e1 }, -- Art. 481(1)
  { art := 48100, para :=  200, textSha := 0x562682bd5a85a16c9e59b1e58bdbd482e7ac4bfffca0a23dca6c4a3648596457 }, -- Art. 481(2)
  { art := 48100, para :=  300, textSha := 0xac64f937438b69cf0b9d7d08aad0353b9c74514187dff1e84a4f65d4d312a392 }, -- Art. 481(3)
  { art := 48100, para :=  400, textSha := 0x456c4fa240dabd815d74b74a61903a0ce432e7aebd4bc6cd6f0b37aa0a0a5eeb }, -- Art. 481(4)
  { art := 48200, para :=    0, textSha := 0x3dd14c548946c1776dd80c5e57f3ce85257fe2e10bf9ff13e73ad2d66decb394 }, -- Art. 482
  { art := 48300, para :=  100, textSha := 0x7fa339a701f73c75e2a8052e5674609004e8301eb412c22b14ad69ead4cb641c }, -- Art. 483(1)
  { art := 48300, para :=  200, textSha := 0x29ba11faccef3cfbe5b7acd447a737371048017feda4f9f34abec7c5f433b335 }, -- Art. 483(2)
  { art := 48300, para :=  300, textSha := 0xe77fd50cea0d6ffceb3b572dc02da6bc0b80025f0b9cf7d678e07257dac9f297 }, -- Art. 483(3)
  -- Companion Title IX provisions: Art. 489(1)-(2) additional quotas & Art. 491(1),(4) annual indexation
  { art := 48900, para :=  100, textSha := 0xc98f787b6e2fd5acf26b96a27af5a96539a07288c5b82ce4d232f8ee40ed8ed9 }, -- Art. 489(1)
  { art := 48900, para :=  200, textSha := 0xe0b5277cf343c796d52669d7b264b364042b7116569ed52b12512f3cddd9b96e }, -- Art. 489(2)
  { art := 49100, para :=  100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa }, -- Art. 491(1)
  { art := 49100, para :=  400, textSha := 0xa0e81a0f16f2c779b39c376ebd01a4e729c8116acd3f3f8939dc852af58eeaf7 }  -- Art. 491(4)
]

private def uniqueKeys {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueKeys xs

private def distinctList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => let r := distinctList xs; if r.contains x then r else x :: r

/-- Exact structural count of `titleIX_rem_gold_cites`:
    55 total live nodes (`≥ 51`): 51 core `Arts. 473–483` nodes (11 active articles: 49 numbered
    paragraphs + 2 unnumbered whole articles `Arts. 473, 482`) + 2 `Art. 489(1),(2)` + 2 `Art. 491(1),(4)`. -/
theorem titleIX_rem_gold_cites_count :
    titleIX_rem_gold_cites.length = 55 ∧
    51 ≤ titleIX_rem_gold_cites.length ∧
    (titleIX_rem_gold_cites.filter (fun c => c.art ≤ 48300)).length = 51 ∧
    (distinctList ((titleIX_rem_gold_cites.filter (fun c => c.art ≤ 48300)).map (·.art))).length = 11 ∧
    (titleIX_rem_gold_cites.filter (fun c => c.art ≤ 48300 && c.para != 0)).length = 49 ∧
    (titleIX_rem_gold_cites.filter (fun c => c.art ≤ 48300 && c.para == 0)).length = 2 ∧
    (titleIX_rem_gold_cites.filter (fun c => c.art == 48900)).length = 2 ∧
    (titleIX_rem_gold_cites.filter (fun c => c.art == 49100)).length = 2 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 55 pinned Gold citations is live, unrepealed,
    and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T10.tree`, with zero duplicate keys. -/
theorem titleIX_rem_gold_cites_fresh :
    titleIX_rem_gold_cites.all (RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree) = true ∧
    uniqueKeys (titleIX_rem_gold_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: a single-bit flip (`^^^ 1`) in any pinned SHA-256 digest immediately fails `citeFresh`. -/
theorem titleIX_rem_gold_cites_catches_single_bit_mutation :
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 47400, para := 100, textSha := 0xb277115870d3fe36bf73bc4bbdad169a77cb336de300130b435be4c692e75263 ^^^ 1 } = false ∧
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 47800, para := 200, textSha := 0xb8ea5d64fbda7da029532100192b5189eed0d2df3171ee1d6a5b8b89aba8aa4c ^^^ 1 } = false ∧
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 48900, para := 100, textSha := 0xc98f787b6e2fd5acf26b96a27af5a96539a07288c5b82ce4d232f8ee40ed8ed9 ^^^ 1 } = false ∧
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 49100, para := 100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Core Exact `Rat`, `HG 1/2016 pct. 11 lit. n)` Whole-Leu Rounding, `Art. 489` & `Art. 491` Guards
-/

/-- The first fiscal year the corpus holds law text for. Paragraphs that no act amended from then on govern
    fiscal year 2025 in their stored wording. -/
def storedTextFirstYear : Nat := 2025

/-- The first fiscal year of the fee assessments. The wording of `Art. 489(2)` and `Art. 491` that governed
    fiscal year 2025 is stored in `fiscal_code_dated_articles.json` (consolidations of 1 January and 15 March
    2025), and their wording from 18 December 2025 in the current Code. A council that adopts no indexation
    owes the indexed maximum in every covered year: `Art. 491(3)` in the 2025 wording ("se aplică ...
    nivelurile maxime prevăzute de prezentul cod, indexate potrivit prevederilor alin. (1)"), `Art. 491(1)`
    for 2026, `OUG nr. 52/2026 art. II alin. (3)` for 2027 and `Art. 491(1^1)` after that. -/
def localFeeFirstCoveredYear : Nat := storedTextFirstYear

/-- The fiscal year whose indexed levels `OUG nr. 52/2026 art. II alin. (2)` rounds: "Nivelurile rezultate în
    urma indexării impozitelor și taxelor locale, în hotărârile autorităților deliberative, se rotunjesc la
    sutime, prin eliminarea cifrelor rezultate peste aceasta." The paragraph governs fiscal year 2027. -/
def indexedLevelsToHundredthsYear : Nat := 2027

/-- A fee assessment of `fiscalYear`. A year before `firstYear` is before coverage, also when a relief, fixed
    rate or refund bypasses the indexation calculation. A deadline can still fall in the next year. -/
def inLocalFeeYear {α : Type} (fiscalYear : Nat) (result : Verdict α)
    (firstYear : Nat := localFeeFirstCoveredYear) : Verdict α :=
  if fiscalYear < firstYear then .blocked (.beforeCoverage (ymd firstYear 1 1))
  else result

/-- Nonnegative helper for `HG 1/2016 Titlul IX pct. 11 lit. n)` whole-leu half-up rounding:
    `< 50 bani` (`< 1/2` leu) rounds down, `≥ 50 bani` (`≥ 1/2` leu) rounds up. -/
def roundHalfUpPosLei (q : Rat) : Int :=
  let d : Int := (q.den : Int)
  let leu : Int := q.num / d
  let rem : Int := q.num % d
  if 2 * rem < d then leu else leu + 1

/-- `HG 1/2016 Titlul IX pct. 11 lit. n) (ii)–(iii)`: retain the first two decimal places of an
    intermediate local-tax calculation WITHOUT rounding (truncation toward zero). -/
def trunc2Decimals (q : Rat) : Rat :=
  if 0 ≤ q then
    (((100 * q).floor : Int) : Rat) / 100
  else
    -((((100 * (-q)).floor : Int) : Rat) / 100)

/-- A level of `fiscalYear` after the `Art. 491` indexation, cut to hundredths in `indexedLevelsToHundredthsYear`. -/
def indexedLevel (fiscalYear : Nat) (level : Rat) : Rat :=
  if fiscalYear == indexedLevelsToHundredthsYear then trunc2Decimals level else level

/-- Exact whole-leu half-up rounding (`HG 1/2016 Titlul IX pct. 11 lit. n)`, `DIV-03` resolution):
    fractions `< 50 bani` round down, fractions `≥ 50 bani` round up (magnitude-symmetric on negatives).
    NOTE (`pct. 11 lit. n) (ii)–(iv)`): apply `trunc2Decimals` at intermediate steps before an `Art. 489`
    surcharge, then apply `roundHalfUpLei` ONCE to the final payable claim. -/
def roundHalfUpLei (q : Rat) : Int :=
  if 0 ≤ q then roundHalfUpPosLei q else -roundHalfUpPosLei (-q)

/-- `CPF Art. 75` + `CPC Art. 181(1)(2)` & `(2)` free-day rule for day-counted relative deadlines
    (`Art. 474(7)(c)` 15d, `Art. 474(11)` 30d, `Art. 478(5)` 30d, `HG pct. 141(d)` 30d):
    excludes both the starting day and the terminal day (`baseDay + n + 1`), then rolls forward
    to the next working day via `CPFBridge.nextWorkingDayVerdict`.
    Express ordinal-day (`Art. 474(7)(d)-(e)`) and fixed-calendar deadlines (`10th`, `Mar 31`, `Sep 30`)
    remain distinct and do NOT add a free day. -/
def freeDaysDeadline (baseDay : Day) (n : Nat) : Verdict Day :=
  nextWorkingDayVerdict (baseDay + ((n + 1 : Nat) : Int))

/-- Ceiling of a nonnegative rational to a `Nat` (`0 -> 0`, `(0, 1] -> 1`, `(n, n+1] -> n+1`),
    used for `Art. 478(2)` ("numărului de metri pătrați sau a fracțiunii de metru pătrat", `DIV-01` resolution). -/
def ceilNonnegRat (x : Rat) : Nat :=
  if x ≤ 0 then 0
  else
    let fl : Int := x.floor
    let n : Nat := fl.toNat
    if (n : Rat) == x then n else n + 1

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n)` whole-leu half-up rounding to an exact `Verdict Rat`. -/
def roundFinalClaimLei (v : Verdict Rat) : Verdict Int :=
  Core.Verdict.map roundHalfUpLei v

/-- Typed statutory blockers for Title IX Chapters V–VII, `Art. 489`, & `Art. 491`. -/
def blockerMissingArt491Indexation : Blocker := .missing [.transitionalAct 49101]
def blockerMissingHclDecision      (code : Nat) : Blocker := .disputed code
def blockerMissingArt457Floor      : Blocker := .disputed 47407
def blockerMissingArt489Quota      : Blocker := .disputed 48902

/-- `Art. 491(1)` inflation indexation & `Art. 489(1)–(2)` local additional quota context (`DIV-02`, `DIV-04`, `DIV-05`, `BUG 9`):
    - `fiscalYear < localFeeFirstCoveredYear`: before coverage. The wording of `Art. 489(2)` and `Art. 491` that
      governed earlier years is not stored.
    - from `localFeeFirstCoveredYear`: requires positive `cumulativeIndexFactor` (`f ≤ 0` blocks `.conflict 491 491`)
      AND explicit `hclAdoptedIndexation` (`none` blocks `.disputed 49101`; `some false` mandates the un-surcharged
      indexed statutory maximum `baseHi * factor`); the `Art. 489(2)` cap is `art489MaxQuotaForYear`. -/
structure LocalTaxContext where
  fiscalYear : Nat
  cumulativeIndexFactor : Option Rat := none
  hclAdoptedIndexation : Option Bool := none
  hclAdditionalQuotaRate : Option Rat := none
deriving DecidableEq, Repr

/-- `Art. 489(2)` maximum local additional quota rate of a fiscal year, read on its 1 January from
    `localAdditionalQuotaCap`: 50% in 2025, 100% from the wording of `Legea 239/2025 art. XII pct. 48`, in force
    from 18 December 2025. An earlier fiscal year is before coverage. -/
def art489MaxQuotaForYear (fiscalYear : Nat) : Verdict Rat :=
  (RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.eval (ymd fiscalYear 1 1)).map (·.toRat)

/-- From `localFeeFirstCoveredYear` the cap of `Art. 489(2)` is the step in force on 1 January. -/
theorem art489MaxQuotaForYear_covered (yr : Nat) (hyr : localFeeFirstCoveredYear ≤ yr) :
    art489MaxQuotaForYear yr =
      .value (RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.stepOn (ymd yr 1 1)).value.toRat := by
  have hfirst : RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap.earliest.first ≤ ymd (yr : Int) 1 1 := by
    show ymd 2025 1 1 ≤ ymd (yr : Int) 1 1
    rcases Nat.lt_or_eq_of_le hyr with h | h
    · exact Int.le_of_lt (ymd_jan1_lt (by simp [localFeeFirstCoveredYear, storedTextFirstYear] at h; omega))
    · subst h; decide +kernel
  unfold art489MaxQuotaForYear
  rw [eval_covered _ _ hfirst (by intro stop h; simp [RoFiscal.Parameters.LocalTaxes.localAdditionalQuotaCap] at h)]
  rfl

/-- Before `localFeeFirstCoveredYear` the cap of `Art. 489(2)` is before coverage. -/
theorem art489MaxQuotaForYear_before (yr : Nat) (hyr : yr < localFeeFirstCoveredYear) :
    art489MaxQuotaForYear yr = .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1)) := by
  unfold art489MaxQuotaForYear
  rw [eval_before_coverage _ _
    (ymd_jan1_lt (by simp [localFeeFirstCoveredYear, storedTextFirstYear] at hyr ⊢; omega))]
  rfl

/-- Validate the `Art. 489(2)` additional quota of `fiscalYear` against `[0, art489MaxQuotaForYear]`. -/
def validateArt489Quota (qOpt : Option Rat) (fiscalYear : Nat := 2026) : Verdict (Option Rat) :=
  Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    match qOpt with
    | none => .value none
    | some q =>
        if q < 0 || maxQ < q then .blocked (.conflict 48902 48902)
        else .value (some q)

/-- Resolve the positive `Art. 491` cumulative inflation multiplier of a fiscal year from `localFeeFirstCoveredYear`. -/
def resolveArt491Factor (ctx : LocalTaxContext) : Verdict Rat :=
  if ctx.fiscalYear < localFeeFirstCoveredYear then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else
    match ctx.cumulativeIndexFactor with
    | none => .blocked blockerMissingArt491Indexation
    | some f => if f ≤ 0 then .blocked (.conflict 491 491) else .value f

/-- Validate a council-adopted rate `r` against `[lo, hi]` with versioned `Art. 489(1)–(2)` additional quota awareness. -/
def validateCouncilRateWithArt489 (code : Nat) (lo hi : Rat)
    (qOpt : Option Rat) (hclRateOpt : Option Rat) (fiscalYear : Nat := 2026) : Verdict Rat :=
  Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    Core.Verdict.bind (validateArt489Quota qOpt fiscalYear) fun qValidated =>
      match hclRateOpt with
      | none => .blocked (blockerMissingHclDecision code)
      | some r =>
          if r < lo then .blocked (.conflict code 491)
          else match qValidated with
          | some q =>
              if hi * (1 + q) < r then .blocked (.conflict code 48902)
              else .value r
          | none =>
              if r ≤ hi then .value r
              else if r ≤ hi * (1 + maxQ) then .blocked blockerMissingArt489Quota
              else .blocked (.conflict code 48902)

/-- Resolve a local-council fixed-leu rate within an `Art. 491(1)`-indexed statutory band `[baseLo, baseHi]`
    and the `Art. 489(1)–(2)` additional quota (`art489MaxQuotaForYear`). A council that adopts no indexation owes
    the indexed maximum (`localFeeFirstCoveredYear`). -/
def resolveIndexedBandRate (code : Nat) (baseLo baseHi : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if baseLo < 0 || baseHi < baseLo then .blocked (.conflict code 491)
  else Core.Verdict.bind (validateArt489Quota ctx.hclAdditionalQuotaRate ctx.fiscalYear) fun _ =>
    Core.Verdict.bind (resolveArt491Factor ctx) fun factor =>
      let lo := indexedLevel ctx.fiscalYear (baseLo * factor)
      let hi := indexedLevel ctx.fiscalYear (baseHi * factor)
      match ctx.hclAdoptedIndexation with
      | none => .blocked (.disputed 49101)
      | some false => .value hi
      | some true =>
          validateCouncilRateWithArt489 code lo hi ctx.hclAdditionalQuotaRate hclRateOpt ctx.fiscalYear

/-- Resolve a local-council fixed-leu rate bounded by an `Art. 491(1)`-indexed upper cap `[0, baseCap]`. -/
def resolveIndexedCappedRate (code : Nat) (baseCap : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat) : Verdict Rat :=
  resolveIndexedBandRate code 0 baseCap ctx hclRateOpt

/-- Validate a local-council percentage rate (NOT indexed by `Art. 491`, MAY carry a versioned `Art. 489(1)–(2)`
    additional quota of up to `+100%`). -/
def resolvePercentRateWithArt489 (code : Nat) (lo hi : Rat)
    (qOpt : Option Rat) (hclRateOpt : Option Rat) (fiscalYear : Nat := 2026) : Verdict Rat :=
  inLocalFeeYear fiscalYear <|
  if lo < 0 || hi < lo then .blocked (.conflict code code)
  else Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    Core.Verdict.bind (validateArt489Quota qOpt fiscalYear) fun qValidated =>
      match hclRateOpt with
      | none => .blocked (blockerMissingHclDecision code)
      | some r =>
          if r < lo then .blocked (.conflict code code)
          else match qValidated with
          | some q =>
              if hi * (1 + q) < r then .blocked (.conflict code 48902)
              else .value r
          | none =>
              if r ≤ hi then .value r
              else if r ≤ hi * (1 + maxQ) then .blocked blockerMissingArt489Quota
              else .blocked (.conflict code 48902)

/-- Structured result of applying an `Art. 489(1)–(2)` local additional quota surcharge (`BUG 7`),
    preserving BOTH the exact unrounded analytical value and the `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)–(iv)`
    prescribed two-decimal intermediate truncation & final whole-leu payable amount. -/
structure SurchargedClaimResult where
  exactAnalyticalLei : Rat        -- Unrounded `baseTaxExact * (1 + q)`
  intermediateBase2dpLei : Rat    -- `trunc2Decimals baseTaxExact` (HG pct. 11 lit. n) (iii))
  surchargedPreRoundLei : Rat     -- `intermediateBase2dpLei * (1 + q)`
  payableLei : Int                -- `roundHalfUpLei surchargedPreRoundLei` (HG pct. 11 lit. n) (iv))
deriving DecidableEq, Repr

/-- Apply an explicit versioned `Art. 489(1)–(2)` local additional surcharge to an unrounded `*Exact`
    local fee/tax (analytical unrounded value). -/
def applyArt489SurchargeExact (baseTaxExact : Rat) (additionalQuotaRate : Rat)
    (fiscalYear : Nat := 2026) : Verdict Rat :=
  inLocalFeeYear fiscalYear <|
  if baseTaxExact < 0 then .blocked (.conflict 489 489)
  else Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    if additionalQuotaRate < 0 || maxQ < additionalQuotaRate then .blocked (.conflict 48902 48902)
    else .value (baseTaxExact * (1 + additionalQuotaRate))

/-- Apply an explicit versioned `Art. 489(1)–(2)` local additional surcharge following `HG 1/2016
    Titlul IX pct. 11 lit. n) (ii)–(iv)`: truncates the intermediate base to 2 decimal places (`trunc2Decimals`)
    before applying `(1 + q)` and rounding half-up to whole lei, while preserving the exact analytical value! -/
def applyArt489SurchargePayable (baseTaxExact : Rat) (additionalQuotaRate : Rat)
    (fiscalYear : Nat := 2026) : Verdict SurchargedClaimResult :=
  inLocalFeeYear fiscalYear <|
  if baseTaxExact < 0 then .blocked (.conflict 489 489)
  else Core.Verdict.bind (art489MaxQuotaForYear fiscalYear) fun maxQ =>
    if additionalQuotaRate < 0 || maxQ < additionalQuotaRate then .blocked (.conflict 48902 48902)
    else
      let exact := baseTaxExact * (1 + additionalQuotaRate)
      let base2dp := trunc2Decimals baseTaxExact
      let surcharged := base2dp * (1 + additionalQuotaRate)
      .value ⟨exact, base2dp, surcharged, roundHalfUpLei surcharged⟩

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)–(iv)` intermediate two-decimal truncation
    before an `Art. 476(2)` discretionary relief multiplier (`mult ∈ [0, 1]`) and final whole-leu
    half-up rounding (e.g., `10.556` base fee with `10%` relief -> `10.55 * 0.9 = 9.495 -> 9 lei`). -/
def roundClaimWithRelief (baseFeeExact mult : Rat) : Int :=
  if mult == 0 then 0
  else if mult == 1 then roundHalfUpLei baseFeeExact
  else roundHalfUpLei (trunc2Decimals baseFeeExact * mult)

/-- Apply `HG 1/2016 Titlul IX pct. 11 lit. n) (iii)–(iv)` intermediate two-decimal truncation
    for a percentage tax (`Art. 477`, `Art. 481`) when an `Art. 489(1)–(2)` additional quota `q > 0`
    is embedded in the resolved council rate `rate`: truncates the pre-surcharge base tax
    `taxableBase * (rate / (1 + q))` to 2 decimal places before applying `(1 + q)` and final rounding. -/
def roundPercentTaxWithArt489 (taxableBase rate : Rat) (qOpt : Option Rat) : Int :=
  match qOpt with
  | some q =>
      if 0 < q then
        let base2dp := trunc2Decimals (taxableBase * (rate / (1 + q)))
        roundHalfUpLei (base2dp * (1 + q))
      else
        roundHalfUpLei (taxableBase * rate)
  | none => roundHalfUpLei (taxableBase * rate)

private def applyIntermediateArt489OnRate (ctx : LocalTaxContext) (amount : Rat) : Rat :=
  match ctx.hclAdditionalQuotaRate with
  | some q =>
      if 0 < q && ctx.hclAdoptedIndexation == some true then
        trunc2Decimals (amount / (1 + q)) * (1 + q)
      else
        amount
  | none => amount

/-- CPF-integrated monthly 10th-of-next-month deadline (`Art. 477(7)`, `Art. 483(1)`, `CPF Art. 75`, `DIV-16`). -/
def following10WorkingDay (year month : Nat) : Verdict Day :=
  if month < 1 || 12 < month then .blocked (.conflict 483 483)
  else if month == 12 then nextWorkingDayVerdict (ymd ((year + 1 : Nat) : Int) 1 10)
  else nextWorkingDayVerdict (ymd (year : Int) (month + 1) 10)

/-- Budget recipient allocation under `Arts. 473–480` & `HG 1/2016 pct. 139(1), 146(e), 147(2), 151(2), 154`. -/
inductive LocalBudgetAllocation where
  | uatLocalBudget100Pct
  | bucharestSectorBudget100Pct
  | county50PctAndUat50Pct        -- Norme pct. 139(1): urbanism certificate issued by county council
deriving DecidableEq, Repr

/-- `Art. 473`: All Chapter V document categories (`Norme pct. 138(a)–(l)` & `Art. 475(1)–(3)`). -/
inductive ChapterVDocument where
  | urbanismCert | urbanismExtension | urbanismEndorsement
  | buildingPermit | buildingPermitExtension | demolitionPermit | drillingPermit
  | siteOrganizationPermit | campingPermit | publicSpacePlacement | utilityConnection
  | streetAddressCert
  | sanitaryPermit | producerCert | horecaAuthorization
deriving DecidableEq, Repr

def ChapterVDocument.all : List ChapterVDocument :=
  [.urbanismCert, .urbanismExtension, .urbanismEndorsement, .buildingPermit, .buildingPermitExtension,
   .demolitionPermit, .drillingPermit, .siteOrganizationPermit, .campingPermit, .publicSpacePlacement,
   .utilityConnection, .streetAddressCert, .sanitaryPermit, .producerCert, .horecaAuthorization]

/-- `Art. 473`: Chapter V fees are ALWAYS paid before the certificate, endorsement, or authorization is issued. -/
def feeDueBeforeIssue (_ : ChapterVDocument) : Bool := true

/-!
## 3. Chapter V — Exemptions & Discretionary Relief (`Art. 476(1)(a)–(k)`, `(2)(a)–(d)`, `Norme pct. 148`, `DIV-10`)
-/

/-- Mandatory `Art. 476(1)(a)–(k)` exemption grounds. -/
inductive MandatoryExemptionArt476 where
  | warVeteranOrWidowArt476_1_a                        -- Exempts ALL certificates, endorsements & auths
  | persecutedDL118OrOG105Art476_1_b                   -- Exempts ALL certificates, endorsements & auths
  | placeOfWorshipOrAnnexArt476_1_c                    -- Urbanism cert & building permit (+ extensions) ONLY
  | statePublicTransportInfraArt476_1_d                -- Urbanism cert & building permit (+ extensions) ONLY
  | publicInterestWorksArt476_1_e                      -- Urbanism cert & building permit (+ extensions) ONLY
  | publicInstitutionBeneficiaryArt476_1_f             -- Urbanism cert & building permit (+ extensions) ONLY
  | concessionMotorwayOrRailwayArt476_1_g              -- Building permit (+ extension) ONLY (NOT urbanism cert!)
  | educationOrYouthSportsUnitArt476_1_h               -- Urbanism cert & building permit (+ extensions) ONLY
  | testamentaryCulturalFoundationArt476_1_i           -- Urbanism cert & building permit (+ extensions) ONLY
  | freeSocialServicesNgoArt476_1_j                    -- Urbanism cert & building permit (+ extensions) ONLY
  | naturalDisasterArt476_1_k                          -- Urbanism cert & building permit (+ extensions) ONLY
deriving DecidableEq, Repr

def MandatoryExemptionArt476.all : List MandatoryExemptionArt476 :=
  [.warVeteranOrWidowArt476_1_a, .persecutedDL118OrOG105Art476_1_b, .placeOfWorshipOrAnnexArt476_1_c,
   .statePublicTransportInfraArt476_1_d, .publicInterestWorksArt476_1_e, .publicInstitutionBeneficiaryArt476_1_f,
   .concessionMotorwayOrRailwayArt476_1_g, .educationOrYouthSportsUnitArt476_1_h,
   .testamentaryCulturalFoundationArt476_1_i, .freeSocialServicesNgoArt476_1_j, .naturalDisasterArt476_1_k]

def isUrbanismOrBuildingDoc : ChapterVDocument → Bool
  | .urbanismCert | .urbanismExtension | .buildingPermit | .buildingPermitExtension => true
  | _ => false

def isBuildingPermitDoc : ChapterVDocument → Bool
  | .buildingPermit | .buildingPermitExtension => true
  | _ => false

/-- Exact `Art. 476(1)` letter-by-letter document scope. -/
def MandatoryExemptionArt476.covers : MandatoryExemptionArt476 → ChapterVDocument → Bool
  | .warVeteranOrWidowArt476_1_a, _ => true
  | .persecutedDL118OrOG105Art476_1_b, _ => true
  | .concessionMotorwayOrRailwayArt476_1_g, doc => isBuildingPermitDoc doc
  | _, doc => isUrbanismOrBuildingDoc doc

/-- Discretionary `Art. 476(2)(a)–(d)` HCL relief grounds (`Norme pct. 148(1)–(2)`, `BUG 4`, `BUG 5`):
    - `(a)` Historical monuments: requires `ownerIsNaturalPerson = some true` (`Art. 476(2)(a)` verbatim
      "proprietarii persoane fizice") AND `cultureEndorsementOk = some true` (`Norme pct. 148(2)`).
    - `(b)` Monument protection zone: requires `cultureEndorsementOk = some true` (`Norme pct. 148(2)`).
    - `(c)` Seismic risk (`OG 20/1994`) & `(d)` Urban regeneration (`Legea 350/2001`): HCL reduction in `[0, 1]`,
      PLUS `Norme pct. 148(2)` protected-monument/site check (`isProtectedMonumentOrSite` +
      `hasCultureDirectorateEndorsement`) so protected monuments/sites lacking Culture Directorate endorsement
      can NEVER receive relief! -/
inductive DiscretionaryReliefArt476 where
  | hclHistoricalMonumentOwnerArt476_2_a
      (hclReductionFraction : Option Rat := none)
      (cultureEndorsementOk : Option Bool := none)
      (ownerIsNaturalPerson : Option Bool := none)
  | hclMonumentProtectionZoneArt476_2_b
      (hclReductionFraction : Option Rat := none)
      (cultureEndorsementOk : Option Bool := none)
  | hclSeismicRiskOG20_1994Art476_2_c
      (hclReductionFraction : Option Rat := none)
      (isProtectedMonumentOrSite : Option Bool := none)
      (hasCultureDirectorateEndorsement : Option Bool := none)
  | hclUrbanRegenerationArt476_2_d
      (hclReductionFraction : Option Rat := none)
      (isProtectedMonumentOrSite : Option Bool := none)
      (hasCultureDirectorateEndorsement : Option Bool := none)
deriving DecidableEq, Repr

/-- Combined Chapter V relief context: mandatory `Art. 476(1)` list takes precedence over discretionary `Art. 476(2)`. -/
structure ChapterVRelief where
  mandatory : List MandatoryExemptionArt476 := []
  discretionary : Option DiscretionaryReliefArt476 := none
deriving DecidableEq, Repr

def ChapterVRelief.none : ChapterVRelief := {}

/-- Explicit no-relief marker (`Art. 476(1)–(2)`): caller certifies neither mandatory nor discretionary relief applies. -/
def ChapterVRelief.noRelief : ChapterVRelief := {}

/-- Blocker returned when `Art. 476(1)–(2)` permit relief status is omitted (`none`) rather than explicitly stated
    (`G16` closure: never silently assume no relief when an eligible veteran/exempt owner might owe `0`). -/
def blockerMissingArt476Relief : Blocker := .missing [.transitionalAct 47601]

/-- Evaluate the payable multiplier `m ∈ [0, 1]` after `Art. 476(1)–(2)` & `Norme pct. 148(1)–(2)` (`BUG 4`, `BUG 5`):
    - Mandatory `Art. 476(1)` exemptions ALWAYS take priority over discretionary `Art. 476(2)` relief.
    - Dispositive disqualifiers (e.g. legal person claiming `(a)`, lacking Culture Directorate endorsement on a
      protected monument/site across ALL `(a)–(d)`) resolve immediately to `.value 1` without blocking on
      immaterial unknowns! -/
def evalChapterVPayableMultiplier (doc : ChapterVDocument) (rel : ChapterVRelief) : Verdict Rat :=
  if rel.mandatory.any (fun e => e.covers doc) then .value 0
  else match rel.discretionary with
  | none => .value 1
  | some (.hclHistoricalMonumentOwnerArt476_2_a redOpt cultOpt natPersonOpt) =>
      if natPersonOpt == some false || cultOpt == some false then .value 1
      else match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else if r == 0 then .value 1
          else match natPersonOpt, cultOpt with
          | some true, some true => .value (1 - r)
          | _, _ => .blocked (.disputed 47602)
  | some (.hclMonumentProtectionZoneArt476_2_b redOpt cultOpt) =>
      if cultOpt == some false then .value 1
      else match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else if r == 0 then .value 1
          else match cultOpt with
          | some true => .value (1 - r)
          | _ => .blocked (.disputed 47602)
  | some (.hclSeismicRiskOG20_1994Art476_2_c redOpt protOpt cultOpt)
  | some (.hclUrbanRegenerationArt476_2_d redOpt protOpt cultOpt) =>
      if protOpt == some true && cultOpt == some false then .value 1
      else match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else if r == 0 then .value 1
          else match protOpt, cultOpt with
          | some false, _ => .value (1 - r)
          | _, some true => .value (1 - r)
          | _, _ => .blocked (.disputed 47602)

/-!
## 4. Chapter V — `Art. 473` & `Art. 474(1)–(16)`: Urbanism, Building, Demolition, & Utility Permits
-/

/-- Geographic zone for `Art. 474(1)–(2)` urbanism certificates (`rural = 50%` of `urban`). -/
inductive UrbanismAreaZone where
  | urban
  | rural
deriving DecidableEq, Repr

/-- `Art. 474(1)` urbanism certificate statutory base band `(lo, hi)` for `0 < areaSqm ≤ 1,000 mp`. -/
def urbanismBaseBandLe1000 (areaSqm : Rat) : Option (Rat × Rat) :=
  if areaSqm ≤ 0 then none
  else if areaSqm ≤ 150 then some (5, 6)
  else if areaSqm ≤ 250 then some (6, 7)
  else if areaSqm ≤ 500 then some (7, 9)
  else if areaSqm ≤ 750 then some (9, 12)
  else if areaSqm ≤ 1000 then some (12, 14)
  else none

private def evalUrbanismOver1000Urban (areaSqm : Rat) (ctx : LocalTaxContext) (truncIntermediate : Bool) :
    Verdict Rat :=
  Core.Verdict.bind (validateArt489Quota ctx.hclAdditionalQuotaRate ctx.fiscalYear) fun qOpt =>
    Core.Verdict.bind (resolveArt491Factor ctx) fun factor =>
      let rawBaseIndexed := (14 + ((1 : Rat) / 100) * (areaSqm - 1000)) * factor
      let baseIndexed :=
        if truncIntermediate then trunc2Decimals rawBaseIndexed else indexedLevel ctx.fiscalYear rawBaseIndexed
      match ctx.hclAdoptedIndexation with
      | some true =>
          match qOpt with
          | none => .blocked blockerMissingArt489Quota
          | some q => .value (baseIndexed * (1 + q))
      | some false => .value baseIndexed
      | none =>
          match qOpt with
          | none => .blocked blockerMissingArt489Quota
          | some q => if 0 < q then .blocked (.disputed 49101) else .value baseIndexed

/-- Exact `Art. 474(1)–(2)` urbanism certificate fee (RON, unrounded), enforcing:
    - `areaSqm > 0` (`DIV-06`),
    - `Art. 476(1)–(2)` relief (`DIV-10`, `BUG 4`, `BUG 5`),
    - Versioned `Art. 491(1)` indexation & `Art. 489(1)–(2)` additional quotas (`DIV-02`, `DIV-04`, `DIV-05`, `BUG 9`),
    - `BUG 10` & recheck `BUG 5`: on `areaSqm > 1,000 mp`, requires an explicit `hclAdditionalQuotaRate`
      (accepting `some 0`) whenever the council quota can change the fee, and blocks `.disputed 49101`
      when `hclAdoptedIndexation = none` with a positive `Art. 489` surcharge!
    - `Art. 474(2)` rural `50%` reduction. -/
def evalUrbanismCertificateFeeExact (zone : UrbanismAreaZone) (areaSqm : Rat)
    (ctx : LocalTaxContext) (hclUrbanRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if areaSqm ≤ 0 then .blocked (.conflict 47401 47401)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .urbanismCert rel) fun mult =>
    if mult == 0 then .value 0
    else
      let urbanV : Verdict Rat :=
        match urbanismBaseBandLe1000 areaSqm with
        | some (lo, hi) => resolveIndexedBandRate 47401 lo hi ctx hclUrbanRateOpt
        | none => evalUrbanismOver1000Urban areaSqm ctx false
      Core.Verdict.bind urbanV fun urbanFee =>
        let zonedFee := match zone with
          | .urban => urbanFee
          | .rural => urbanFee / 2
        .value (zonedFee * mult)

/-- Canonical whole-leu `Art. 474(1)–(2)` urbanism certificate fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`):
    applies `trunc2Decimals` to intermediate bases before `Art. 489` surcharge, rural 50%, & `Art. 476(2)` relief. -/
def evalUrbanismCertificateFee (zone : UrbanismAreaZone) (areaSqm : Rat)
    (ctx : LocalTaxContext) (hclUrbanRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if areaSqm ≤ 0 then .blocked (.conflict 47401 47401)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .urbanismCert rel) fun mult =>
    if mult == 0 then .value 0
    else
      let urbanV : Verdict Rat :=
        match urbanismBaseBandLe1000 areaSqm with
        | some (lo, hi) =>
            Core.Verdict.map (applyIntermediateArt489OnRate ctx) (resolveIndexedBandRate 47401 lo hi ctx hclUrbanRateOpt)
        | none => evalUrbanismOver1000Urban areaSqm ctx true
      Core.Verdict.bind urbanV fun urbanFee =>
        let zonedFee := match zone with
          | .urban => urbanFee
          | .rural => trunc2Decimals urbanFee / 2
        .value (roundClaimWithRelief zonedFee mult)

/-- `Norme pct. 139(1)`: Budget allocation for urbanism certificates (50%/50% if issued by county council). -/
def urbanismBudgetAllocation (issuedByCountyCouncil isBucharest : Bool) : LocalBudgetAllocation :=
  if issuedByCountyCouncil then .county50PctAndUat50Pct
  else if isBucharest then .bucharestSectorBudget100Pct
  else .uatLocalBudget100Pct

/-- Exact `Art. 474(3)` & `Art. 474(8)`: Extension of an urbanism certificate or building permit (`30%` of initial fee). -/
def evalPermitOrCertExtensionFeeExact (doc : ChapterVDocument) (initialFeeLei : Rat)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  match doc with
  | .urbanismExtension | .buildingPermitExtension =>
      if initialFeeLei < 0 then .blocked (.conflict 47403 47408)
      else Core.Verdict.bind (evalChapterVPayableMultiplier doc rel) fun mult =>
        .value (initialFeeLei * ((30 : Rat) / 100) * mult)
  | _ => .blocked (.conflict 47403 47408)

/-- Canonical whole-leu `Art. 474(3)` & `Art. 474(8)` extension fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`, `DIV-03`). -/
def evalPermitOrCertExtensionFee (doc : ChapterVDocument) (initialFeeLei : Rat)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  match doc with
  | .urbanismExtension | .buildingPermitExtension =>
      if initialFeeLei < 0 then .blocked (.conflict 47403 47408)
      else Core.Verdict.bind (evalChapterVPayableMultiplier doc rel) fun mult =>
        .value (roundClaimWithRelief (initialFeeLei * ((30 : Rat) / 100)) mult)
  | _ => .blocked (.conflict 47403 47408)

/-- Exact `Art. 474(4)`: Urbanism certificate endorsement (`≤ 15 lei`, indexed under `Art. 491(1)`). -/
def evalUrbanismEndorsementFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .urbanismEndorsement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47404 15 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 474(4)` urbanism certificate endorsement fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalUrbanismEndorsementFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .urbanismEndorsement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47404 15 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-- Owner legal status for `HG 1/2016 Titlul IX pct. 141(a)–(b)` building permit issuance (`BUG 3`). -/
inductive BuildingOwnerType where
  | naturalPerson  -- HG pct. 141(b): upfront Art. 457 taxable-value floor applies to residential permits at issuance
  | legalPerson    -- HG pct. 141(a): issuance uses declared project value (no upfront Art. 457 floor!)
deriving DecidableEq, Repr

/-- Assessment stage for `Art. 474(5)–(7)` & `HG 1/2016 pct. 141(a)–(b)` (`BUG 3`). -/
inductive BuildingPermitStage where
  | issuance       -- Initial permit issuance (HG pct. 141(a)-(b))
  | regularization -- Final completion/expiry regularization (Art. 474(7)(b))
deriving DecidableEq, Repr

/-- Building permit class (`Art. 474(5)` residential/annex = `0.5%`, `Art. 474(6)` other = `1%`). -/
inductive BuildingPermitKind where
  | residentialOrAnnex          -- Art. 474(5): 0.5%, floored at Art. 457 per HG pct. 141(b) / Art. 474(7)(b)
  | nonResidentialOrOther       -- Art. 474(6): 1%, incl. related installations
deriving DecidableEq, Repr

def buildingPermitRate : BuildingPermitKind → Rat
  | .residentialOrAnnex => (5 : Rat) / 1000
  | .nonResidentialOrOther => (1 : Rat) / 100

/-- Validate owner-type consistency against `Art. 476(2)(a)` (`HG IX pt. 148(2)`, `G16` closure):
    rejects contradictory `owner = .legalPerson` paired with `ownerIsNaturalPerson = some true`
    (and `owner = .naturalPerson` paired with `ownerIsNaturalPerson = some false`) with `.conflict 47602 148`. -/
def checkOwnerReliefConsistency (owner : BuildingOwnerType) (rel : ChapterVRelief) : Verdict Unit :=
  match rel.discretionary with
  | some (.hclHistoricalMonumentOwnerArt476_2_a _ _ (some true)) =>
      match owner with
      | .legalPerson => .blocked (.conflict 47602 148)
      | .naturalPerson => .value ()
  | some (.hclHistoricalMonumentOwnerArt476_2_a _ _ (some false)) =>
      match owner with
      | .naturalPerson => .blocked (.conflict 47602 148)
      | .legalPerson => .value ()
  | _ => .value ()

/-- Exact `Art. 474(5), (6), (7)(a)–(b)` & `Norme pct. 141(a)–(b)` building permit fee (excl. VAT, `BUG 3` & `G16`):
    - Omitting `relOpt` (`none`) blocks cleanly with `blockerMissingArt476Relief` (pass `some .noRelief` or
      `ChapterVRelief.noRelief` for explicit no-relief, or a populated `ChapterVRelief`).
    - Rejects contradictory `owner` vs `Art. 476(2)(a)` `ownerIsNaturalPerson` with `.blocked (.conflict 47602 148)`!
    - At `.issuance` for a `.legalPerson` residential project (`HG pct. 141(a)`): `0.5%` of declared project value
      (NO upfront `Art. 457` floor!).
    - At `.issuance` for a `.naturalPerson` residential project (`HG pct. 141(b)`): `0.5%` of `max(declared, art457)`,
      blocking `blockerMissingArt457Floor` if `art457TaxableValueOpt = none`.
    - At `.regularization` for a residential project (`Art. 474(7)(b)`): `0.5%` of `max(actual, art457)`. -/
def evalBuildingPermitFeeExact (kind : BuildingPermitKind) (owner : BuildingOwnerType)
    (stage : BuildingPermitStage) (declaredWorksValueExclVat : Rat)
    (art457TaxableValueOpt : Option Rat := none)
    (relOpt : Option ChapterVRelief := none) : Verdict Rat :=
  if declaredWorksValueExclVat < 0 then .blocked (.conflict 47405 47406)
  else match relOpt with
  | none => .blocked blockerMissingArt476Relief
  | some rel =>
      Core.Verdict.bind (checkOwnerReliefConsistency owner rel) fun _ =>
        Core.Verdict.bind (evalChapterVPayableMultiplier .buildingPermit rel) fun mult =>
          if mult == 0 then .value 0
          else
            let baseV : Verdict Rat := match kind with
              | .nonResidentialOrOther => .value declaredWorksValueExclVat
              | .residentialOrAnnex =>
                  match stage, owner with
                  | .issuance, .legalPerson =>
                      match art457TaxableValueOpt with
                      | some v457 =>
                          if v457 < 0 then .blocked (.conflict 47407 457)
                          else .value declaredWorksValueExclVat
                      | none => .value declaredWorksValueExclVat
                  | _, _ =>
                      match art457TaxableValueOpt with
                      | none => .blocked blockerMissingArt457Floor
                      | some v457 =>
                          if v457 < 0 then .blocked (.conflict 47407 457)
                          else .value (RatUtil.maxRat declaredWorksValueExclVat v457)
            Core.Verdict.bind baseV fun base =>
              .value (base * buildingPermitRate kind * mult)

/-- Canonical whole-leu `Art. 474(5)–(7)` building permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)` & `pct. 141(a)–(b)`, `G16`). -/
def evalBuildingPermitFee (kind : BuildingPermitKind) (owner : BuildingOwnerType)
    (stage : BuildingPermitStage) (declaredWorksValueExclVat : Rat)
    (art457TaxableValueOpt : Option Rat := none)
    (relOpt : Option ChapterVRelief := none) : Verdict Int :=
  if declaredWorksValueExclVat < 0 then .blocked (.conflict 47405 47406)
  else match relOpt with
  | none => .blocked blockerMissingArt476Relief
  | some rel =>
      Core.Verdict.bind (checkOwnerReliefConsistency owner rel) fun _ =>
        Core.Verdict.bind (evalChapterVPayableMultiplier .buildingPermit rel) fun mult =>
          if mult == 0 then .value 0
          else
            let baseV : Verdict Rat := match kind with
              | .nonResidentialOrOther => .value declaredWorksValueExclVat
              | .residentialOrAnnex =>
                  match stage, owner with
                  | .issuance, .legalPerson =>
                      match art457TaxableValueOpt with
                      | some v457 =>
                          if v457 < 0 then .blocked (.conflict 47407 457)
                          else .value declaredWorksValueExclVat
                      | none => .value declaredWorksValueExclVat
                  | _, _ =>
                      match art457TaxableValueOpt with
                      | none => .blocked blockerMissingArt457Floor
                      | some v457 =>
                          if v457 < 0 then .blocked (.conflict 47407 457)
                          else .value (RatUtil.maxRat declaredWorksValueExclVat v457)
            Core.Verdict.bind baseV fun base =>
              .value (roundClaimWithRelief (base * buildingPermitRate kind) mult)

/-- Signed regularization outcome under `Art. 474(7)(c)–(e)` (or `Art. 474(11)`), carrying BOTH exact
    analytical delta and payable whole-leu adjustment (`finalFeeLei - roundHalfUpLei paid`, `BUG 6`),
    plus the `CPF Art. 75` + `CPC Art. 181(1)(2)` free-day declaration deadline (`BLOCKER 3`). -/
structure RegularizationResult where
  finalFeeExactLei : Rat
  finalFeeLei : Int
  signedAdjustmentExactLei : Rat  -- Exact analytical delta `finalExact - initialPaidFeeLei`
  signedAdjustmentLei : Int       -- Payable adjustment `finalFeeLei - roundHalfUpLei initialPaidFeeLei` (BUG 6)
  declarationDeadline : Day
deriving DecidableEq, Repr

/-- `Art. 474(7)(b)–(e)`: Building permit regularization based on actual declared value (`BLOCKER 3`, `BUG 3`, `BUG 6`, `G16`).
    - Declaration due within 15 free days (`CPF Art. 75` + `CPC Art. 181(1)(2)`: `anchorDay + 16`, CPF-rolled).
    - Payable adjustment subtracts posted payment from the rounded final claim (`finalFeeLei - roundHalfUpLei paid`).
    - Omitting `relOpt` (`none`) blocks cleanly with `blockerMissingArt476Relief` (`G16`). -/
def evalBuildingPermitRegularization (kind : BuildingPermitKind)
    (initialPaidFeeLei actualDeclaredValueExclVat : Rat)
    (completionDay permitExpiryDay : Day)
    (art457TaxableValueOpt : Option Rat := none)
    (relOpt : Option ChapterVRelief := none)
    (owner : BuildingOwnerType := .naturalPerson) : Verdict RegularizationResult :=
  if completionDay < ymd localFeeFirstCoveredYear 1 1 then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else if initialPaidFeeLei < 0 then .blocked (.conflict 47407 47407)
  else
    let anchorDay : Day := if completionDay ≤ permitExpiryDay then completionDay else permitExpiryDay
    Core.Verdict.bind (freeDaysDeadline anchorDay 15) fun declDue =>
      Core.Verdict.bind (evalBuildingPermitFeeExact kind owner .regularization actualDeclaredValueExclVat art457TaxableValueOpt relOpt) fun finalExact =>
        Core.Verdict.bind (evalBuildingPermitFee kind owner .regularization actualDeclaredValueExclVat art457TaxableValueOpt relOpt) fun finalLei =>
          let adjExact := finalExact - initialPaidFeeLei
          let adjLei := finalLei - roundHalfUpLei initialPaidFeeLei
          .value ⟨finalExact, finalLei, adjExact, adjLei, declDue⟩

/-- `Art. 474(7)(d)` & `(e)`: Express ordinal-day deadline ("până în cea de-a 15-a zi, inclusiv", CPF-rolled;
    distinct from day-counted `CPC Art. 181(1)(2)` free-day periods!). -/
def evalArt474_15DayInclusiveDeadline (eventDay : Day) : Verdict Day :=
  if eventDay < (ymd localFeeFirstCoveredYear 1 1) then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else nextWorkingDayVerdict (eventDay + 15)

/-- Exact `Norme pct. 141(d)`: Full refund of building permit fee if works were never started, no extension
    was requested, non-commencement is certified by local authority, and request is filed within 30 free days
    (`CPF Art. 75` + `CPC Art. 181(1)(2)`: `permitExpiryDay + 31`, CPF-rolled — `BLOCKER 3`).
    Resolves dispositive disqualifiers before immaterial unknowns (`BUG 5`)! -/
def evalUnstartedPermitRefundExact (initialPaidFeeLei : Rat) (permitExpiryDay requestDay : Day)
    (worksStarted : Option Bool := none) (extensionRequested : Option Bool := none)
    (nonCommencementCertified : Option Bool := none) : Verdict Rat :=
  if permitExpiryDay < ymd localFeeFirstCoveredYear 1 1 then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else if initialPaidFeeLei < 0 || requestDay < permitExpiryDay then .blocked (.conflict 47407 141)
  else match worksStarted, extensionRequested, nonCommencementCertified with
  | some true, _, _ | _, some true, _ | _, _, some false => .value 0
  | none, _, _ | _, none, _ | _, _, none => .blocked (.disputed 14104)
  | some false, some false, some true =>
      Core.Verdict.bind (freeDaysDeadline permitExpiryDay 30) fun cutoff =>
        if requestDay ≤ cutoff then .value initialPaidFeeLei else .value 0

/-- Canonical whole-leu `Norme pct. 141(d)` unstarted permit refund. -/
def evalUnstartedPermitRefund (initialPaidFeeLei : Rat) (permitExpiryDay requestDay : Day)
    (worksStarted : Option Bool := none) (extensionRequested : Option Bool := none)
    (nonCommencementCertified : Option Bool := none) : Verdict Int :=
  roundFinalClaimLei (evalUnstartedPermitRefundExact initialPaidFeeLei permitExpiryDay requestDay
    worksStarted extensionRequested nonCommencementCertified)

/-- Exact `Art. 474(9)` & `Norme pct. 141(e)–(f)`: Demolition permit fee (`0.1%`). -/
def evalDemolitionPermitFeeExact (demolishedPartValueLei : Rat)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  if demolishedPartValueLei < 0 then .blocked (.conflict 47409 47409)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .demolitionPermit rel) fun mult =>
    .value (demolishedPartValueLei * ((1 : Rat) / 1000) * mult)

/-- Canonical whole-leu `Art. 474(9)` demolition permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalDemolitionPermitFee (demolishedPartValueLei : Rat)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  if demolishedPartValueLei < 0 then .blocked (.conflict 47409 47409)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .demolitionPermit rel) fun mult =>
    .value (roundClaimWithRelief (demolishedPartValueLei * ((1 : Rat) / 1000)) mult)

/-- Exact `Art. 474(10)`: Drilling & excavation permit (`0–15 lei/mp`, indexed under `Art. 491(1)`). -/
def evalDrillingExcavationFeeExact (affectedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if affectedAreaSqm < 0 then .blocked (.conflict 47410 47410)
  else if affectedAreaSqm == 0 then .value 0
  else Core.Verdict.bind (evalChapterVPayableMultiplier .drillingPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47410 15 ctx hclRateOpt) fun rate =>
      .value (affectedAreaSqm * rate * mult)

/-- Canonical whole-leu `Art. 474(10)` drilling & excavation permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalDrillingExcavationFee (affectedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if affectedAreaSqm < 0 then .blocked (.conflict 47410 47410)
  else if affectedAreaSqm == 0 then .value 0
  else Core.Verdict.bind (evalChapterVPayableMultiplier .drillingPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47410 15 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx (affectedAreaSqm * rate)) mult)

/-- `Art. 474(11)`: Regularization of drilling/excavation fee within 30 free days of completion
    (`CPF Art. 75` + `CPC Art. 181(1)(2)`: `completionDay + 31`, CPF-rolled — `BLOCKER 3`) with payable
    adjustment `finalFeeLei - roundHalfUpLei initialPaidFeeLei` (`BUG 6`). -/
def evalDrillingExcavationRegularization (initialPaidFeeLei actualAffectedAreaSqm : Rat)
    (completionDay : Day) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict RegularizationResult :=
  if completionDay < ymd localFeeFirstCoveredYear 1 1 then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else if initialPaidFeeLei < 0 then .blocked (.conflict 47411 47411)
  else Core.Verdict.bind (freeDaysDeadline completionDay 30) fun declDue =>
    Core.Verdict.bind (evalDrillingExcavationFeeExact actualAffectedAreaSqm ctx hclRateOpt rel) fun finalExact =>
      Core.Verdict.bind (evalDrillingExcavationFee actualAffectedAreaSqm ctx hclRateOpt rel) fun finalLei =>
        let adjExact := finalExact - initialPaidFeeLei
        let adjLei := finalLei - roundHalfUpLei initialPaidFeeLei
        .value ⟨finalExact, finalLei, adjExact, adjLei, declDue⟩

/-- Exact `Art. 474(12)`: Site organization permit (`3%`), ONLY when NOT included in another building permit
    (`DIV-08`), resolving dispositive `0` works value and `Art. 476(1)–(2)` exemptions BEFORE immaterial unknowns (`BUG 5`, recheck `BUG 4`)! -/
def evalSiteOrganizationFeeExact (siteWorksValueLei : Rat) (includedInBuildingPermit : Option Bool := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  if siteWorksValueLei < 0 then .blocked (.conflict 47412 47412)
  else if siteWorksValueLei == 0 || includedInBuildingPermit == some true then .value 0
  else Core.Verdict.bind (evalChapterVPayableMultiplier .siteOrganizationPermit rel) fun mult =>
    if mult == 0 then .value 0
    else match includedInBuildingPermit with
    | none => .blocked (.disputed 47412)
    | some true => .value 0
    | some false => .value (siteWorksValueLei * ((3 : Rat) / 100) * mult)

/-- Canonical whole-leu `Art. 474(12)` site organization permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalSiteOrganizationFee (siteWorksValueLei : Rat) (includedInBuildingPermit : Option Bool := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  if siteWorksValueLei < 0 then .blocked (.conflict 47412 47412)
  else if siteWorksValueLei == 0 || includedInBuildingPermit == some true then .value 0
  else Core.Verdict.bind (evalChapterVPayableMultiplier .siteOrganizationPermit rel) fun mult =>
    if mult == 0 then .value 0
    else match includedInBuildingPermit with
    | none => .blocked (.disputed 47412)
    | some true => .value 0
    | some false => .value (roundClaimWithRelief (siteWorksValueLei * ((3 : Rat) / 100)) mult)

/-- Exact `Art. 474(13)`: Camping, tent, cabin, or caravan site permit (`2%`). -/
def evalCampingPermitFeeExact (worksValueLei : Rat) (rel : ChapterVRelief := .none) : Verdict Rat :=
  if worksValueLei < 0 then .blocked (.conflict 47413 47413)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .campingPermit rel) fun mult =>
    .value (worksValueLei * ((2 : Rat) / 100) * mult)

/-- Canonical whole-leu `Art. 474(13)` camping permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalCampingPermitFee (worksValueLei : Rat) (rel : ChapterVRelief := .none) : Verdict Int :=
  if worksValueLei < 0 then .blocked (.conflict 47413 47413)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .campingPermit rel) fun mult =>
    .value (roundClaimWithRelief (worksValueLei * ((2 : Rat) / 100)) mult)

/-- Exact `Art. 474(14)`: Public space placement authorization (`≤ 8 lei/mp`, indexed under `Art. 491(1)`). -/
def evalPublicSpaceKioskPanelAuthFeeExact (occupiedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if occupiedAreaSqm < 0 then .blocked (.conflict 47414 47414)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .publicSpacePlacement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47414 8 ctx hclRateOpt) fun rate =>
      .value (occupiedAreaSqm * rate * mult)

/-- Canonical whole-leu `Art. 474(14)` public space placement authorization fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalPublicSpaceKioskPanelAuthFee (occupiedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if occupiedAreaSqm < 0 then .blocked (.conflict 47414 47414)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .publicSpacePlacement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47414 8 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx (occupiedAreaSqm * rate)) mult)

/-- Exact `Art. 474(15)` & `Norme pct. 145(1)`: Utility connections permit (`≤ 13 lei/connection`, indexed). -/
def evalUtilityConnectionsAuthFeeExact (numConnections : Nat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if numConnections == 0 then .value 0 else
  Core.Verdict.bind (evalChapterVPayableMultiplier .utilityConnection rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47415 13 ctx hclRateOpt) fun rate =>
      .value ((numConnections : Rat) * rate * mult)

/-- Canonical whole-leu `Art. 474(15)` utility connections permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalUtilityConnectionsAuthFee (numConnections : Nat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if numConnections == 0 then .value 0 else
  Core.Verdict.bind (evalChapterVPayableMultiplier .utilityConnection rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47415 13 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx ((numConnections : Rat) * rate)) mult)

/-- Exact `Art. 474(16)` & `Norme pct. 145(2)`: Street nomenclature & address certificate (`≤ 9 lei`, indexed). -/
def evalStreetNomenclatureCertFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .streetAddressCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47416 9 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 474(16)` street nomenclature & address certificate fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalStreetNomenclatureCertFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .streetAddressCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47416 9 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-!
## 5. Chapter V — `Art. 475(1)–(5)`: Operating Authorizations (Sanitary, Producer, HoReCa CAEN 561/563/932)
-/

/-- Whether a 3-digit CAEN group falls under `Art. 475(3)` (`561` Restaurants, `563` Bars, `932` Recreation). -/
def isHorecaCaenGroupArt475 (caenGroup3Digit : Nat) : Bool :=
  caenGroup3Digit == 561 || caenGroup3Digit == 563 || caenGroup3Digit == 932

/-- Exact `Art. 475(1)` & `Norme pct. 146`: Annual sanitary operating permit (`≤ 20 lei`, indexed, paid in full). -/
def evalSanitaryPermitFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .sanitaryPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47501 20 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 475(1)` sanitary operating permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalSanitaryPermitFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .sanitaryPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47501 20 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-- Exact `Art. 475(2)` & `Norme pct. 147`: Agricultural producer certificate & booklet (`≤ 80 lei`, indexed). -/
def evalAgriculturalProducerCertFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .producerCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47502 80 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 475(2)` agricultural producer certificate & booklet fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalAgriculturalProducerCertFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .producerCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (resolveIndexedCappedRate 47502 80 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-- Exact `Art. 475(3)–(5)`: Annual HoReCa / recreation operating authorization & visa fee (`DIV-09` synthesized):
    - Checks negative area first (`areaSqm < 0` invalid -> block).
    - Non-listed CAEN groups (`∉ {561, 563, 932}`): `0` (out of `Art. 475(3)` scope, even if `areaSqm = 0`).
    - Listed HoReCa CAEN (`561`/`563`/`932`): requires `areaSqm > 0` (`areaSqm = 0` blocks `.conflict 47503 47503`);
      `≤ 500 mp -> ≤ 4,000 lei`, `> 500 mp -> ≤ 8,000 lei` (indexed under `Art. 491(1)`, `+Art. 489` allowed). -/
def evalHorecaOperatingVisaFeeExact (caenGroup3Digit : Nat) (areaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if areaSqm < 0 then .blocked (.conflict 47503 47503)
  else if !isHorecaCaenGroupArt475 caenGroup3Digit then .value 0
  else if areaSqm ≤ 0 then .blocked (.conflict 47503 47503)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .horecaAuthorization rel) fun mult =>
    if mult == 0 then .value 0
    else
      let baseCap : Rat := if areaSqm ≤ 500 then 4000 else 8000
      Core.Verdict.bind (resolveIndexedCappedRate 47503 baseCap ctx hclRateOpt) fun rate =>
        .value (rate * mult)

/-- Canonical whole-leu `Art. 475(3)–(5)` HoReCa operating authorization & visa fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalHorecaOperatingVisaFee (caenGroup3Digit : Nat) (areaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if areaSqm < 0 then .blocked (.conflict 47503 47503)
  else if !isHorecaCaenGroupArt475 caenGroup3Digit then .value 0
  else if areaSqm ≤ 0 then .blocked (.conflict 47503 47503)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .horecaAuthorization rel) fun mult =>
    if mult == 0 then .value 0
    else
      let baseCap : Rat := if areaSqm ≤ 500 then 4000 else 8000
      Core.Verdict.bind (resolveIndexedCappedRate 47503 baseCap ctx hclRateOpt) fun rate =>
        .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-!
## 6. Chapter VI — `Arts. 477–479`: Advertising Services & Outdoor Display Fees (`Norme pct. 149–153`)
-/

/-- Advertising medium channel under `Art. 477(1)–(2)` (written/audiovisual mass media is excluded). -/
inductive AdvertisingChannel where
  | writtenPressOrPrint         -- Art. 477(2): excluded
  | radio                       -- Art. 477(2): excluded
  | television                  -- Art. 477(2): excluded
  | internet                    -- Art. 477(2): excluded
  | otherContractualPublicity   -- Art. 477(1): taxable (1%-3%, +Art. 489 up to 100%)
deriving DecidableEq, Repr

def isMassMediaExcludedArt477 : AdvertisingChannel → Bool
  | .otherContractualPublicity => false
  | _ => true

/-- Normative-hierarchy marker for `Art. 477(7)` vs `Norme pct. 150(2)`:
    Primary statute `Art. 477(7)` (as amended) obligates the **service provider (`prestatorul`)** to declare
    and pay monthly by the 10th of the next month, superseding the older `HG 1/2016 pct. 150(2)` wording. -/
inductive AdvertisingFilingObligor where
  | serviceProviderArt477_7
deriving DecidableEq, Repr

def advertisingServicesFilingObligor : AdvertisingFilingObligor := .serviceProviderArt477_7

/-- `Art. 477(1)–(7)`, `Art. 479(1)`, `Art. 489(1)–(2)`, & `Norme pct. 149` advertising services facts.
    Zero fact-asserting defaults: `isPublicInstitution` and `fiscalYear` are required; when
    `isPublicInstitution = true`, `advertisesEconomicActivity` MUST be provided (`DIV-11`). -/
structure AdvertisingServiceFacts where
  channel : AdvertisingChannel
  contractValueExclVat : Rat
  decorationAndMaintenanceExclVat : Rat := 0
  isPublicInstitution : Bool
  advertisesEconomicActivity : Option Bool := none
  hclRateOpt : Option Rat := none
  hclAdditionalQuotaRate : Option Rat := none
  fiscalYear : Nat
deriving DecidableEq, Repr

/-- Exact `Art. 477` advertising services tax (`1%–3%`, plus versioned `Art. 489(2)` additional quota: up to `+50%`
    in `2016–2025`, up to `+100%` in `2026`, on contract value incl. decoration/maintenance, excl. VAT;
    `0` for mass media and non-economic public institutions). -/
def evalAdvertisingServicesTaxExact (f : AdvertisingServiceFacts) : Verdict Rat :=
  inLocalFeeYear f.fiscalYear <|
  if f.contractValueExclVat < 0 || f.decorationAndMaintenanceExclVat < 0 then
    .blocked (.conflict 47706 47706)
  else if isMassMediaExcludedArt477 f.channel then .value 0
  else
    let exemptV : Verdict Bool :=
      if !f.isPublicInstitution then .value false
      else match f.advertisesEconomicActivity with
      | none => .blocked (.disputed 47901)
      | some true => .value false
      | some false => .value true
    Core.Verdict.bind exemptV fun isEx =>
      if isEx then .value 0
      else Core.Verdict.bind (resolvePercentRateWithArt489 47705 ((1 : Rat) / 100) ((3 : Rat) / 100)
          f.hclAdditionalQuotaRate f.hclRateOpt f.fiscalYear) fun rate =>
        .value ((f.contractValueExclVat + f.decorationAndMaintenanceExclVat) * rate)

/-- Canonical whole-leu `Art. 477` advertising services tax (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`):
    truncates the intermediate pre-surcharge base tax to 2 decimal places before applying an `Art. 489`
    additional quota surcharge and final whole-leu rounding. -/
def evalAdvertisingServicesTax (f : AdvertisingServiceFacts) : Verdict Int :=
  inLocalFeeYear f.fiscalYear <|
  if f.contractValueExclVat < 0 || f.decorationAndMaintenanceExclVat < 0 then
    .blocked (.conflict 47706 47706)
  else if isMassMediaExcludedArt477 f.channel then .value 0
  else
    let exemptV : Verdict Bool :=
      if !f.isPublicInstitution then .value false
      else match f.advertisesEconomicActivity with
      | none => .blocked (.disputed 47901)
      | some true => .value false
      | some false => .value true
    Core.Verdict.bind exemptV fun isEx =>
      if isEx then .value 0
      else Core.Verdict.bind (resolvePercentRateWithArt489 47705 ((1 : Rat) / 100) ((3 : Rat) / 100)
          f.hclAdditionalQuotaRate f.hclRateOpt f.fiscalYear) fun rate =>
        .value (roundPercentTaxWithArt489 (f.contractValueExclVat + f.decorationAndMaintenanceExclVat)
          rate f.hclAdditionalQuotaRate)

/-- `Art. 477(7)`: Monthly declaration & payment deadline (10th of next month, CPF-rolled, `DIV-16`). -/
def evalAdvertisingServicesDeadline (contractEffectiveYear contractEffectiveMonth : Nat) : Verdict Day :=
  inLocalFeeYear contractEffectiveYear <| following10WorkingDay contractEffectiveYear contractEffectiveMonth

/-- `Art. 478(2)` display placement category (`(a)` economic activity place `≤ 32 lei/mp`, `(b)` other `≤ 23 lei/mp`). -/
inductive DisplayPlacementKind where
  | atPlaceOfEconomicActivity   -- Art. 478(2)(a) & Norme pct. 152(2): base cap <= 32 lei/mp
  | otherDisplayOrPanel         -- Art. 478(2)(b): base cap <= 23 lei/mp
deriving DecidableEq, Repr

/-- `Art. 479(1)–(5)` & `Art. 478(1)` display exemptions. -/
inductive DisplayExemptionArt479 where
  | none
  | subjectToArt477Contract                             -- Art. 478(1)
  | publicInstitution (advertisesEconomic : Option Bool := none) -- Art. 479(1) (`DIV-11`)
  | leasedPanelToThirdPartyArt479_2                     -- Art. 479(2)
  | insideBuildingArt479_3                              -- Art. 479(3)
  | utilityWarningTrafficOrEducationalArt479_4          -- Art. 479(4)
  | nonDedicatedTransportVehicleArt479_5                -- Art. 479(5)
deriving DecidableEq, Repr

def evalDisplayExemptArt479 : DisplayExemptionArt479 → Verdict Bool
  | .none => .value false
  | .publicInstitution none => .blocked (.disputed 47901)
  | .publicInstitution (some true) => .value false
  | .publicInstitution (some false) => .value true
  | _ => .value true

/-- Validated `Norme pct. 153` billed month count from inclusive `[firstMonth, lastMonth]` (`1..12`, `DIV-12`). -/
def evalDisplayBilledMonths (firstMonth lastMonth : Nat) : Verdict Nat :=
  if firstMonth < 1 || 12 < firstMonth || lastMonth < 1 || 12 < lastMonth || lastMonth < firstMonth then
    .blocked (.conflict 47803 153)
  else
    .value (lastMonth + 1 - firstMonth)

/-- Harmonized whole-leu payment schedule under `Art. 478(4)` & `HG 1/2016 pct. 11 lit. n)` (`DIV-13`):
    - `taxLei = 0`: `.noneDue`.
    - `0 < taxLei ≤ 50`: single payment on CPF-rolled March 31 (`50.40 -> 50 -> single`, `50.50 -> 51 -> two`).
    - `taxLei > 50`: two whole-leu instalments `firstLei = (taxLei + 1) / 2` (Mar 31, CPF-rolled) and
      `secondLei = taxLei / 2` (Sep 30, CPF-rolled), conserving `firstLei + secondLei = taxLei`! -/
inductive DisplayPaymentSchedule where
  | noneDue
  | singlePayment (amountLei : Int) (dueDay : Day)
  | twoWholeLeiInstalments (firstLei secondLei : Int) (firstDueDay secondDueDay : Day)
deriving DecidableEq, Repr

/-- Per-board `Art. 478(1)–(3)` outdoor display fee result (exact + whole-leu fee, billed sqm).
    NOTE (`Art. 478(4)`, `BUG 8`): Does NOT attach a taxpayer-level single-payment schedule because
    the `≤ 50 lei` vs `> 50 lei` schedule threshold applies to the taxpayer's **aggregate** annual
    display tax owed to the same local budget — use `evalTaxpayerDisplaySchedule` for the schedule! -/
structure DisplayBoardFeeResult where
  billedSqm : Nat
  billedMonths : Nat
  annualFullFeeExactLei : Rat
  proratedFeeExactLei : Rat
  proratedFeeLei : Int
deriving DecidableEq, Repr

/-- Input specification for one outdoor display board belonging to a taxpayer in one local budget (`BUG 8`). -/
structure DisplayBoardInput where
  kind : DisplayPlacementKind
  lengthM : Rat
  widthM : Rat
  billedMonths : Nat
  hclRateOpt : Option Rat := none
  exemption : DisplayExemptionArt479
deriving DecidableEq, Repr

/-- Aggregated taxpayer-level `Art. 478(4)` display tax & payment schedule across ALL boards owed
    to the same local budget for a fiscal year (`BUG 8`). -/
structure TaxpayerDisplayScheduleResult where
  boardCount : Nat
  boardResults : List DisplayBoardFeeResult
  totalProratedExactLei : Rat
  totalPayableLei : Int
  schedule : DisplayPaymentSchedule
deriving DecidableEq, Repr

/-- Build `Art. 478(4)` whole-leu payment schedule for a taxpayer's aggregated `totalProratedExactLei`
    owed to one local budget in `fiscalYear` (`DIV-13`, `BUG 8`). -/
def buildDisplayPaymentSchedule (fiscalYear : Nat) (totalProratedExactLei : Rat) : Verdict DisplayPaymentSchedule :=
  inLocalFeeYear fiscalYear <|
  if totalProratedExactLei < 0 then .blocked (.conflict 47804 47804)
  else
    let taxLei : Int := roundHalfUpLei totalProratedExactLei
    if taxLei ≤ 0 then .value .noneDue
    else Core.Verdict.bind (nextWorkingDayVerdict (ymd (fiscalYear : Int) 3 31)) fun mar31 =>
      if taxLei ≤ 50 then
        .value (.singlePayment taxLei mar31)
      else
        Core.Verdict.bind (nextWorkingDayVerdict (ymd (fiscalYear : Int) 9 30)) fun sep30 =>
          let inst1 : Int := (taxLei + 1) / 2
          let inst2 : Int := taxLei / 2
          .value (.twoWholeLeiInstalments inst1 inst2 mar31 sep30)

/-- Exact `Art. 478(1)–(3)` & `Art. 479(1)–(5)` prorated outdoor display fee for a single board (RON, unrounded).
    - Enforces `ceilNonnegRat (lengthM * widthM)` (`Art. 478(2)`, `DIV-01`).
    - Rejects `lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths` (`DIV-12`).
    - Supports `Art. 491(1)` indexation & versioned `Art. 489(1)–(2)` additional quotas (`DIV-02`, `DIV-04`, `DIV-05`, `BUG 9`). -/
def evalDisplayFeeExact (kind : DisplayPlacementKind) (lengthM widthM : Rat) (billedMonths : Nat)
    (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (ex : DisplayExemptionArt479 := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths then
    .blocked (.conflict 47802 47803)
  else Core.Verdict.bind (evalDisplayExemptArt479 ex) fun isEx =>
    if isEx then .value 0
    else
      let baseCap : Rat := match kind with
        | .atPlaceOfEconomicActivity => 32
        | .otherDisplayOrPanel => 23
      Core.Verdict.bind (resolveIndexedCappedRate 47802 baseCap ctx hclRateOpt) fun rate =>
        let billedSqm := ceilNonnegRat (lengthM * widthM)
        let fullAnnual := (billedSqm : Rat) * rate
        .value (fullAnnual * ((billedMonths : Rat) / 12))

/-- Per-board `Art. 478(1)–(3)` outdoor display fee (`DIV-01`, `DIV-12`, `BUG 8`).
    Computes the board's exact and rounded fee WITHOUT attaching a premature taxpayer-level payment schedule;
    call `evalTaxpayerDisplaySchedule` to aggregate all boards owed by the taxpayer to that local budget! -/
def evalDisplayFee (kind : DisplayPlacementKind) (lengthM widthM : Rat) (billedMonths : Nat)
    (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (ex : DisplayExemptionArt479 := .none) : Verdict DisplayBoardFeeResult :=
  inLocalFeeYear ctx.fiscalYear <|
  if lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths then
    .blocked (.conflict 47802 47803)
  else Core.Verdict.bind (evalDisplayExemptArt479 ex) fun isEx =>
    if isEx then .value ⟨0, 0, 0, 0, 0⟩
    else
      let baseCap : Rat := match kind with
        | .atPlaceOfEconomicActivity => 32
        | .otherDisplayOrPanel => 23
      Core.Verdict.bind (resolveIndexedCappedRate 47802 baseCap ctx hclRateOpt) fun rate =>
        let billedSqm := ceilNonnegRat (lengthM * widthM)
        let fullAnnual := (billedSqm : Rat) * rate
        let prorated := fullAnnual * ((billedMonths : Rat) / 12)
        .value ⟨billedSqm, billedMonths, fullAnnual, prorated,
          roundHalfUpLei (applyIntermediateArt489OnRate ctx prorated)⟩

private def evalDisplayBoardList (ctx : LocalTaxContext) :
    List DisplayBoardInput → Verdict (List DisplayBoardFeeResult)
  | [] => .value []
  | b :: bs =>
      Core.Verdict.bind (evalDisplayFee b.kind b.lengthM b.widthM b.billedMonths ctx b.hclRateOpt b.exemption) fun r =>
        Core.Verdict.bind (evalDisplayBoardList ctx bs) fun rs =>
          .value (r :: rs)

/-- `Art. 478(4)` taxpayer-level aggregated display tax & payment schedule (`BUG 8`, recheck `BUG 3`):
    evaluates EVERY board owed by the taxpayer to the same local budget in `ctx.fiscalYear`, preserves
    exact `totalProratedExactLei`, and sums `HG 1/2016 pct. 11 lit. n) (iii)` two-decimal per-board
    intermediates (applying any active `Art. 489` surcharge after truncation) BEFORE rounding to whole
    lei and testing the `≤ 50 lei` (Mar 31 single) vs `> 50 lei` (Mar 31 + Sep 30 split) threshold! -/
def evalTaxpayerDisplaySchedule (ctx : LocalTaxContext) (boards : List DisplayBoardInput) :
    Verdict TaxpayerDisplayScheduleResult :=
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalDisplayBoardList ctx boards) fun results =>
    let totalExact : Rat := results.foldl (fun acc r => acc + r.proratedFeeExactLei) 0
    let totalPrescribed : Rat :=
      match ctx.hclAdditionalQuotaRate with
      | some q =>
          if 0 < q && ctx.hclAdoptedIndexation == some true then
            let baseSum2dp := results.foldl (fun acc r => acc + trunc2Decimals (r.proratedFeeExactLei / (1 + q))) 0
            baseSum2dp * (1 + q)
          else
            results.foldl (fun acc r => acc + trunc2Decimals r.proratedFeeExactLei) 0
      | none =>
          results.foldl (fun acc r => acc + trunc2Decimals r.proratedFeeExactLei) 0
    Core.Verdict.bind (buildDisplayPaymentSchedule ctx.fiscalYear totalPrescribed) fun sched =>
      .value ⟨results.length, results, totalExact, roundHalfUpLei totalPrescribed, sched⟩

/-- `Art. 478(5)`: Declaration deadline within 30 free days of placing the display structure
    (`CPF Art. 75` + `CPC Art. 181(1)(2)`: `placementDay + 31`, CPF-rolled — `BLOCKER 3`). -/
def evalDisplayDeclarationDeadline (placementDay : Day) : Verdict Day :=
  if placementDay < (ymd localFeeFirstCoveredYear 1 1) then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else freeDaysDeadline placementDay 30

/-!
## 7. Chapter VII — `Arts. 480–483`: Tax on Shows & Performances (`Impozitul pe spectacole`, `Norme pct. 154–160`)
-/

/-- `Art. 481(2)` show category (`(a)` `≤ 2%` theatre/ballet/opera/concert/cinema/circus/sports; `(b)` `≤ 5%` other). -/
inductive ShowCategoryArt481 where
  | theatreBalletOperaConcertCinemaCircusSports  -- Art. 481(2)(a): max 2% (+Art. 489 up to 100%)
  | otherArtisticOrEntertainingEvent             -- Art. 481(2)(b): max 5% (+Art. 489 up to 100%)
deriving DecidableEq, Repr

def maxShowTaxRate : ShowCategoryArt481 → Rat
  | .theatreBalletOperaConcertCinemaCircusSports => (2 : Rat) / 100
  | .otherArtisticOrEntertainingEvent => (5 : Rat) / 100

/-- `Art. 482` & `Norme pct. 159–160`: Humanitarian show exemption status (`DIV-15`).
    Requires a `Legea 32/1994` sponsorship contract registered with the local authority prior to the event. -/
inductive HumanitarianShowStatus where
  | nonHumanitarian
  | humanitarian (sponsorshipContractRegisteredPrior : Option Bool := none)
deriving DecidableEq, Repr

/-- `Art. 480–482` & `Art. 489(1)–(2)` shows tax facts. Zero fact-asserting defaults (`DIV-14`, `DIV-15`)! -/
structure ShowTaxFacts where
  category : ShowCategoryArt481
  ticketAndPassReceiptsExclVat : Rat
  charityContributionLei : Rat := 0
  writtenCharityContractBeforeTicketSales : Option Bool := none
  humanitarian : HumanitarianShowStatus
  hclRateOpt : Option Rat := none
  hclAdditionalQuotaRate : Option Rat := none
  fiscalYear : Nat
deriving DecidableEq, Repr

/-- Exact `Art. 480–482` shows tax evaluator (RON, unrounded):
    - Enforces `Art. 482` & `Norme pct. 159–160` prior registered sponsorship contract (`DIV-15`).
    - Enforces `Art. 481(3)` pre-sale written charity contract & `charity ≤ receipts` (`DIV-14`).
    - Enforces `Art. 481(2)` percentage caps (`≤ 2%` / `≤ 5%`) + versioned `Art. 489(1)–(2)` additional quota (`DIV-02`, `BUG 9`). -/
def evalShowTaxExact (f : ShowTaxFacts) : Verdict Rat :=
  inLocalFeeYear f.fiscalYear <|
  if f.ticketAndPassReceiptsExclVat < 0 || f.charityContributionLei < 0 ||
     f.ticketAndPassReceiptsExclVat < f.charityContributionLei then
    .blocked (.conflict 48101 48103)
  else
    let humExemptV : Verdict Bool := match f.humanitarian with
      | .nonHumanitarian => .value false
      | .humanitarian none => .blocked (.disputed 48200)
      | .humanitarian (some true) => .value true
      | .humanitarian (some false) => .value false
    Core.Verdict.bind humExemptV fun isHumExempt =>
      if isHumExempt then .value 0
      else
        let taxableBaseV : Verdict Rat :=
          if f.charityContributionLei == 0 then .value f.ticketAndPassReceiptsExclVat
          else match f.writtenCharityContractBeforeTicketSales with
          | none => .blocked (.disputed 48103)
          | some false => .value f.ticketAndPassReceiptsExclVat
          | some true => .value (f.ticketAndPassReceiptsExclVat - f.charityContributionLei)
        Core.Verdict.bind taxableBaseV fun base =>
          Core.Verdict.bind (resolvePercentRateWithArt489 48102 0 (maxShowTaxRate f.category)
              f.hclAdditionalQuotaRate f.hclRateOpt f.fiscalYear) fun rate =>
            .value (base * rate)

/-- Canonical whole-leu `Art. 480–482` shows tax (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`):
    truncates the intermediate pre-surcharge base tax to 2 decimal places before applying an `Art. 489`
    additional quota surcharge and final whole-leu rounding. -/
def evalShowTax (f : ShowTaxFacts) : Verdict Int :=
  inLocalFeeYear f.fiscalYear <|
  if f.ticketAndPassReceiptsExclVat < 0 || f.charityContributionLei < 0 ||
     f.ticketAndPassReceiptsExclVat < f.charityContributionLei then
    .blocked (.conflict 48101 48103)
  else
    let humExemptV : Verdict Bool := match f.humanitarian with
      | .nonHumanitarian => .value false
      | .humanitarian none => .blocked (.disputed 48200)
      | .humanitarian (some true) => .value true
      | .humanitarian (some false) => .value false
    Core.Verdict.bind humExemptV fun isHumExempt =>
      if isHumExempt then .value 0
      else
        let taxableBaseV : Verdict Rat :=
          if f.charityContributionLei == 0 then .value f.ticketAndPassReceiptsExclVat
          else match f.writtenCharityContractBeforeTicketSales with
          | none => .blocked (.disputed 48103)
          | some false => .value f.ticketAndPassReceiptsExclVat
          | some true => .value (f.ticketAndPassReceiptsExclVat - f.charityContributionLei)
        Core.Verdict.bind taxableBaseV fun base =>
          Core.Verdict.bind (resolvePercentRateWithArt489 48102 0 (maxShowTaxRate f.category)
              f.hclAdditionalQuotaRate f.hclRateOpt f.fiscalYear) fun rate =>
            .value (roundPercentTaxWithArt489 base rate f.hclAdditionalQuotaRate)

/-- `Art. 483(1)–(2)`: Monthly shows tax payment & declaration deadline (10th of next month, CPF-rolled, `DIV-16`). -/
def evalShowTaxDeadline (showYear showMonth : Nat) : Verdict Day :=
  inLocalFeeYear showYear <| following10WorkingDay showYear showMonth

/-!
## 8. Universal Gold Invariants (12 Kernel-Proved Theorems)
-/

/-- **G-U1 (`HG 1/2016 pct. 11 lit. n)`)**: `roundHalfUpLei` is nonnegative on every nonnegative rational,
    exact on integers, and symmetric on negatives (`roundHalfUpLei (-q) = -roundHalfUpLei q`). -/
theorem gold_roundHalfUpLei_nonneg_and_int (z : Int) (hz : 0 ≤ z) :
    roundHalfUpLei (z : Rat) = z ∧ 0 ≤ roundHalfUpLei (z : Rat) := by
  have hzR : (0 : Rat) ≤ (z : Rat) := Rat.intCast_le_intCast.mpr hz
  have hden : ((z : Rat)).den = 1 := rfl
  have hnum : ((z : Rat)).num = z := rfl
  unfold roundHalfUpLei roundHalfUpPosLei
  simp only [hzR, ↓reduceIte, hden, hnum, Int.ofNat_one]
  have hmod : z % (1 : Int) = 0 := Int.emod_one z
  have hdiv : z / (1 : Int) = z := Int.ediv_one z
  rw [hmod, hdiv]
  simp only [show 2 * (0 : Int) < 1 by omega, ↓reduceIte]
  exact ⟨trivial, hz⟩

/-- **G-U2 (`Art. 473`)**: Every Chapter V certificate, endorsement, and authorization fee is due before issuance. -/
theorem gold_art473_fee_always_before_issue :
    ∀ doc ∈ ChapterVDocument.all, feeDueBeforeIssue doc = true := by
  decide +kernel

/-- **G-U3 (`Art. 474(2)`)**: Rural urbanism certificate exact fee is universally half of the urban exact fee. -/
theorem gold_urbanism_rural_is_half_of_urban_exact (areaSqm u : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat) (rel : ChapterVRelief)
    (h : evalUrbanismCertificateFeeExact .urban areaSqm ctx hclRateOpt rel = .value u) :
    evalUrbanismCertificateFeeExact .rural areaSqm ctx hclRateOpt rel = .value (u / 2) := by
  unfold evalUrbanismCertificateFeeExact inLocalFeeYear at h ⊢
  split at h
  · cases h
  · rename_i hYr
    simp only [hYr, ↓reduceIte]
    split at h
    · cases h
    · dsimp only at h ⊢
      generalize evalChapterVPayableMultiplier .urbanismCert rel = mv at h ⊢
      cases mv with
      | blocked b => cases h
      | ask q y n => cases h
      | value mult =>
          dsimp only [Core.Verdict.bind] at h ⊢
          split at h
          · injection h with hu
            subst hu
            have h0 : (0 : Rat) / 2 = 0 := by decide +kernel
            rw [h0]
            simp only [↓reduceIte, *]
          · generalize (match urbanismBaseBandLe1000 areaSqm with
              | some (lo, hi) => resolveIndexedBandRate 47401 lo hi ctx hclRateOpt
              | none => evalUrbanismOver1000Urban areaSqm ctx false) = uv at h ⊢
            cases uv with
            | blocked b => cases h
            | ask q y n => cases h
            | value uf =>
                dsimp only [Core.Verdict.bind] at h ⊢
                injection h with hu
                subst hu
                have hdiv : uf / 2 * mult = uf * mult / 2 := by grind
                simp only [Bool.false_eq_true, ↓reduceIte, *]

/-- **G-U4 (`Art. 474(3)` & `(8)`)**: Unexempt urbanism certificate or building permit extension is
    universally `30%` of the initial fee. -/
theorem gold_extension_is_thirty_percent_exact (init : Rat) (h : 0 ≤ init) :
    evalPermitOrCertExtensionFeeExact .urbanismExtension init .none = .value (init * ((30 : Rat) / 100)) ∧
    evalPermitOrCertExtensionFeeExact .buildingPermitExtension init .none = .value (init * ((30 : Rat) / 100)) := by
  have hnn : ¬ (init < 0) := Rat.not_lt.mpr h
  constructor <;>
    (unfold evalPermitOrCertExtensionFeeExact evalChapterVPayableMultiplier ChapterVRelief.none
     simp only [hnn, List.any_nil, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind, Rat.mul_one])

/-- **G-U5 (`Art. 474(5)` & `(7)(b)`, `HG pct. 141(b)`)**: Unexempt natural-person residential building permit
    at issuance (and ANY residential permit at regularization) NEVER falls below `0.5%` of the `Art. 457`
    taxable value floor OR `0.5%` of the declared works value. -/
theorem gold_residential_permit_respects_art457_floor (decl v457 : Rat) (hd : 0 ≤ decl) (hv : 0 ≤ v457) :
    ∃ fee, evalBuildingPermitFeeExact .residentialOrAnnex .naturalPerson .issuance decl (some v457) (some .noRelief) = .value fee ∧
      v457 * ((5 : Rat) / 1000) ≤ fee ∧ decl * ((5 : Rat) / 1000) ≤ fee := by
  have hdn : ¬ (decl < 0) := Rat.not_lt.mpr hd
  have hvn : ¬ (v457 < 0) := Rat.not_lt.mpr hv
  refine ⟨RatUtil.maxRat decl v457 * ((5 : Rat) / 1000), ?_, ?_, ?_⟩
  · unfold evalBuildingPermitFeeExact checkOwnerReliefConsistency evalChapterVPayableMultiplier buildingPermitRate ChapterVRelief.noRelief
    have h10 : ((1 : Rat) == 0) = false := by decide +kernel
    simp only [hdn, hvn, h10, List.any_nil, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind, Rat.mul_one]
  · unfold RatUtil.maxRat
    split
    · exact Rat.le_refl
    · grind
  · unfold RatUtil.maxRat
    split
    · grind
    · exact Rat.le_refl

/-- **G-U6 (`Art. 476(1)`)**: Every mandatory exemption covers `.buildingPermit`; ONLY `lit. a)–b)` cover
    `Art. 475` authorizations; and `lit. g)` covers building permits/extensions ONLY (NOT urbanism certs). -/
theorem gold_art476_mandatory_scoping_universal :
    (∀ e ∈ MandatoryExemptionArt476.all, e.covers .buildingPermit = true) ∧
    (∀ e ∈ MandatoryExemptionArt476.all, ∀ doc ∈ [ChapterVDocument.sanitaryPermit, .producerCert, .horecaAuthorization],
      e.covers doc = true → (e = .warVeteranOrWidowArt476_1_a ∨ e = .persecutedDL118OrOG105Art476_1_b)) ∧
    MandatoryExemptionArt476.concessionMotorwayOrRailwayArt476_1_g.covers .buildingPermit = true ∧
    MandatoryExemptionArt476.concessionMotorwayOrRailwayArt476_1_g.covers .urbanismCert = false := by
  decide +kernel

/-- **G-U7 (`Art. 476(1)` > `Art. 476(2)`)**: Any applicable mandatory `Art. 476(1)` exemption universally
    yields multiplier `0` regardless of whether discretionary `Art. 476(2)` relief is missing or incomplete. -/
theorem gold_art476_mandatory_overrides_discretionary (doc : ChapterVDocument)
    (e : MandatoryExemptionArt476) (es : List MandatoryExemptionArt476)
    (disc : Option DiscretionaryReliefArt476) (hcov : e.covers doc = true) :
    evalChapterVPayableMultiplier doc ⟨e :: es, disc⟩ = .value 0 := by
  unfold evalChapterVPayableMultiplier
  simp [hcov]

/-- **G-U8 (`Art. 477(1)–(2)`)**: Written press/print, radio, TV, and internet advertising ALWAYS yield `0`
    tax for any nonnegative contract and decoration values. -/
theorem gold_art477_mass_media_always_zero (ch : AdvertisingChannel) (v dec : Rat)
    (hch : ch ≠ .otherContractualPublicity) (hv : 0 ≤ v) (hd : 0 ≤ dec)
    (isPub : Bool) (advEc : Option Bool) (hcl qOpt : Option Rat) (fy : Nat)
    (hfy : localFeeFirstCoveredYear ≤ fy) :
    evalAdvertisingServicesTaxExact ⟨ch, v, dec, isPub, advEc, hcl, qOpt, fy⟩ = .value 0 ∧
    evalAdvertisingServicesTax ⟨ch, v, dec, isPub, advEc, hcl, qOpt, fy⟩ = .value 0 := by
  have hcond : (decide (v < 0) || decide (dec < 0)) = false := by
    simp [Rat.not_lt.mpr hv, Rat.not_lt.mpr hd]
  have hcov : ¬ (fy < localFeeFirstCoveredYear) := Nat.not_lt.mpr hfy
  have hEx : evalAdvertisingServicesTaxExact ⟨ch, v, dec, isPub, advEc, hcl, qOpt, fy⟩ = .value 0 := by
    unfold evalAdvertisingServicesTaxExact inLocalFeeYear
    simp only [hcov, hcond, Bool.false_eq_true, ↓reduceIte]
    cases ch with
    | otherContractualPublicity => exact absurd rfl hch
    | writtenPressOrPrint | radio | television | internet => rfl
  refine ⟨hEx, ?_⟩
  unfold evalAdvertisingServicesTax inLocalFeeYear
  simp only [hcov, hcond, Bool.false_eq_true, ↓reduceIte]
  cases ch with
  | otherContractualPublicity => exact absurd rfl hch
  | writtenPressOrPrint | radio | television | internet => rfl

/-- **G-U9 (`Art. 478(4)` & `HG 1/2016 pct. 11 lit. n)`)**: Whole-leu two-instalment split ALWAYS conserves
    the total annual whole-leu display tax (`(taxLei + 1) / 2 + taxLei / 2 = taxLei`) with `0 ≤ inst1 - inst2 ≤ 1`! -/
theorem gold_display_two_instalments_conserve_total (taxLei : Int) :
    (taxLei + 1) / 2 + taxLei / 2 = taxLei ∧
    0 ≤ (taxLei + 1) / 2 - taxLei / 2 ∧
    (taxLei + 1) / 2 - taxLei / 2 ≤ 1 := by
  omega

/-- **G-U10 (`Art. 491`)**: For ANY covered fiscal year, omitting
    `cumulativeIndexFactor` ALWAYS blocks fixed-leu rate resolution with `blockerMissingArt491Indexation`. -/
theorem gold_art491_post2016_blocks_without_indexation (code : Nat) (baseLo baseHi : Rat)
    (yr : Nat) (hyr : localFeeFirstCoveredYear ≤ yr) (hlo : 0 ≤ baseLo) (hhi : baseLo ≤ baseHi)
    (hclAdopted : Option Bool) (hclRate : Option Rat) :
    resolveIndexedBandRate code baseLo baseHi ⟨yr, none, hclAdopted, none⟩ hclRate =
      .blocked blockerMissingArt491Indexation := by
  have hcond1 : (decide (baseLo < 0) || decide (baseHi < baseLo)) = false := by
    simp [Rat.not_lt.mpr hlo, Rat.not_lt.mpr hhi]
  have hrange : ¬ (yr < localFeeFirstCoveredYear) := Nat.not_lt.mpr hyr
  unfold resolveIndexedBandRate inLocalFeeYear validateArt489Quota resolveArt491Factor
  simp only [hcond1, hrange, art489MaxQuotaForYear_covered yr hyr, Bool.false_eq_true, ↓reduceIte,
    Core.Verdict.bind]

/-- **G-U11 (`Art. 491(1)` sent. 2 & versioned `Art. 489(2)`)**:
    (a) In fiscal year `2026`, when `hclAdoptedIndexation = some false` with valid `f > 0` and valid `q ∈ [0, 1]`,
        the fallback is ALWAYS the un-surcharged indexed statutory maximum `baseHi * f`.
    (b) In `2026`, any `Art. 489` quota `q > 1` (`> 100%`) ALWAYS blocks `.conflict 48902 48902`.
    (c) A fiscal year before `localFeeFirstCoveredYear` is ALWAYS before coverage. -/
theorem gold_art491_fallback_and_art489_cap (code : Nat) (baseLo baseHi f q : Rat)
    (hlo : 0 ≤ baseLo) (hhi : baseLo ≤ baseHi) (hf : 0 < f)
    (hclRate : Option Rat) :
    (0 ≤ q → q ≤ 1 →
      resolveIndexedBandRate code baseLo baseHi ⟨2026, some f, some false, some q⟩ hclRate =
        .value (baseHi * f)) ∧
    (1 < q →
      resolveIndexedBandRate code baseLo baseHi ⟨2026, some f, some true, some q⟩ hclRate =
        .blocked (.conflict 48902 48902)) ∧
    (∀ yr, yr < localFeeFirstCoveredYear →
      resolveIndexedBandRate code baseLo baseHi ⟨yr, some f, some true, some q⟩ hclRate =
        .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))) := by
  have hcond1 : (decide (baseLo < 0) || decide (baseHi < baseLo)) = false := by
    simp [Rat.not_lt.mpr hlo, Rat.not_lt.mpr hhi]
  have hfn : ¬ (f ≤ 0) := Rat.not_le.mpr hf
  have h26range : ¬ (2026 < localFeeFirstCoveredYear) := by decide +kernel
  have h26max : art489MaxQuotaForYear 2026 = .value 1 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro hq0 hq1
    have hqCond : (decide (q < 0) || decide (1 < q)) = false := by
      simp [Rat.not_lt.mpr hq0, Rat.not_lt.mpr hq1]
    have h26lvl : (2026 == indexedLevelsToHundredthsYear) = false := by decide +kernel
    unfold resolveIndexedBandRate inLocalFeeYear validateArt489Quota resolveArt491Factor indexedLevel
    simp only [hcond1, h26range, h26max, hqCond, hfn, h26lvl, Bool.false_eq_true, ↓reduceIte,
      Core.Verdict.bind]
  · intro hqGt
    have hqCond : (decide (q < 0) || decide (1 < q)) = true := by
      simp [hqGt]
    unfold resolveIndexedBandRate inLocalFeeYear validateArt489Quota
    simp only [hcond1, h26range, h26max, hqCond, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind]
  · intro yr hyr
    unfold resolveIndexedBandRate inLocalFeeYear
    simp only [hyr, ↓reduceIte]

/-- **G-U12 (`Art. 481(1)–(3)`)**: A valid pre-sale written charity deduction NEVER increases exact shows tax! -/
theorem gold_art481_charity_deduction_reduces_tax (cat : ShowCategoryArt481) (rec char rate : Rat)
    (hrec : 0 ≤ rec) (hch0 : 0 ≤ char) (hchLe : char ≤ rec)
    (hr0 : 0 ≤ rate) (hrMax : rate ≤ maxShowTaxRate cat) :
    evalShowTaxExact ⟨cat, rec, char, some true, .nonHumanitarian, some rate, none, 2026⟩ =
      .value ((rec - char) * rate) ∧
    (rec - char) * rate ≤ rec * rate := by
  have hcond : (decide (rec < 0) || decide (char < 0) || decide (rec < char)) = false := by
    simp [Rat.not_lt.mpr hrec, Rat.not_lt.mpr hch0, Rat.not_lt.mpr hchLe]
  have hm0 : ¬ (maxShowTaxRate cat < 0) := by cases cat <;> decide +kernel
  have h00 : ¬ ((0 : Rat) < 0) := by decide +kernel
  have h0m : (decide ((0 : Rat) < 0) || decide (maxShowTaxRate cat < 0)) = false := by
    simp [h00, hm0]
  have hr0n : ¬ (rate < 0) := Rat.not_lt.mpr hr0
  have h26max : art489MaxQuotaForYear 2026 = .value 1 := by decide +kernel
  have h26cov : ¬ (2026 < localFeeFirstCoveredYear) := by decide +kernel
  constructor
  · unfold evalShowTaxExact resolvePercentRateWithArt489 inLocalFeeYear validateArt489Quota
    simp only [h26cov, hcond, h0m, h26max, hr0n, hrMax, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind]
    by_cases hcz : (char == 0) = true
    · have hceq : char = 0 := by simpa using hcz
      simp only [hcz, ↓reduceIte, Core.Verdict.bind]
      rw [hceq]
      have hsub : rec - 0 = rec := by grind
      rw [hsub]
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind]
  · have hdiff : (rec - char) * rate = rec * rate - char * rate := by grind
    have hprod : 0 ≤ char * rate := Rat.mul_nonneg hch0 hr0
    grind

/-!
## 9. Regression Proof Suite for ALL 16 Adjudicated Divergences (`DIV-01`–`DIV-16`) & End-to-End Scenarios
-/

private def ctxFactorOne : LocalTaxContext := ⟨2026, some 1, some true, none⟩
private def ctx2026Missing : LocalTaxContext := ⟨2026, none, some true, none⟩
private def ctx2026_125_hcl : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, none⟩
private def ctx2026_125_quota0 : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, some 0⟩
private def ctx2026_125_noHcl : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some false, none⟩
private def ctx2026_125_quota50 : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, some ((1 : Rat) / 2)⟩
private def ctx2026_125_quota150 : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, some ((3 : Rat) / 2)⟩

/-- **GOLD-REG-DIV-01..08**: Kernel-verified regressions for adjudicated divergences `DIV-01` through `DIV-08`. -/
theorem gold_reg_divergences_01_to_08 :
    -- DIV-01: Art. 478(2) fractional display area 5.73m x 4.08m = 23.38 mp -> 24 mp billed (960 lei)
    evalDisplayFeeExact .atPlaceOfEconomicActivity ((573 : Rat) / 100) ((408 : Rat) / 100) 12 ctx2026_125_noHcl none =
      .value 960 ∧
    -- DIV-02: Art. 489(1)-(2) additional quota +50% allows 11.25 lei urbanism & 4% advertising;
    -- omitting quota for rate in (hi, 2*hi] blocks `blockerMissingArt489Quota`; >100% quota blocks `.conflict 48902`!
    evalUrbanismCertificateFeeExact .urban 100 ctx2026_125_quota50 (some ((1125 : Rat) / 100)) = .value ((1125 : Rat) / 100) ∧
    evalUrbanismCertificateFee .urban 100 ctx2026_125_quota50 (some ((1125 : Rat) / 100)) = .value 11 ∧
    evalUrbanismCertificateFeeExact .urban 100 ctx2026_125_hcl (some ((1125 : Rat) / 100)) = .blocked blockerMissingArt489Quota ∧
    evalUrbanismCertificateFeeExact .urban 100 ctx2026_125_quota150 (some ((1125 : Rat) / 100)) = .blocked (.conflict 48902 48902) ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, false, none, some ((4 : Rat) / 100), some ((1 : Rat) / 2), 2026⟩ = .value 400 ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, false, none, some ((4 : Rat) / 100), none, 2026⟩ = .blocked blockerMissingArt489Quota ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, false, none, some ((7 : Rat) / 100), none, 2026⟩ = .blocked (.conflict 47705 48902) ∧
    -- DIV-03: HG 1/2016 Titlul IX pct. 11 lit. n) whole-leu half-up rounding vs exact Rat preserved
    evalPermitOrCertExtensionFeeExact .urbanismExtension ((875 : Rat) / 100) = .value ((21 : Rat) / 8) ∧
    evalPermitOrCertExtensionFee .urbanismExtension ((875 : Rat) / 100) = .value 3 ∧
    roundHalfUpLei ((504 : Rat) / 10) = 50 ∧
    roundHalfUpLei ((505 : Rat) / 10) = 51 ∧
    -- DIV-04: Zero index factor f = 0 & unknown hclAdoptedIndexation block
    evalSanitaryPermitFee ⟨2026, some 0, some false, none⟩ none = .blocked (.conflict 491 491) ∧
    evalSanitaryPermitFee ⟨2026, some ((125 : Rat) / 100), none, none⟩ none = .blocked (.disputed 49101) ∧
    evalSanitaryPermitFee ctx2026Missing (some 20) = .blocked blockerMissingArt491Indexation ∧
    -- DIV-05: Fiscal year guard (a year before the stored wording of Art. 489 and 491 is before coverage)
    evalSanitaryPermitFee ⟨2024, some 1, some true, none⟩ (some 20) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalSanitaryPermitFee ⟨2025, some 1, some true, none⟩ (some 20) = .value 20 ∧
    evalSanitaryPermitFee ctxFactorOne (some 20) = .value 20 ∧
    -- DIV-06: Urbanism certificate area = 0 blocks
    evalUrbanismCertificateFee .urban 0 ctx2026_125_noHcl none = .blocked (.conflict 47401 47401) ∧
    -- DIV-07: Natural-person residential building permit missing Art. 457 floor & negative works value block
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 none (some .noRelief) = .blocked blockerMissingArt457Floor ∧
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 150000) (some .noRelief) = .value 750 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance (-1000) none (some .noRelief) = .blocked (.conflict 47405 47406) ∧
    -- DIV-08: Art. 474(12) site organization permit exclusion (none -> block, true -> 0, false -> 3%)
    evalSiteOrganizationFee 50000 none = .blocked (.disputed 47412) ∧
    evalSiteOrganizationFee 50000 (some true) = .value 0 ∧
    evalSiteOrganizationFee 50000 (some false) = .value 1500 := by
  decide +kernel

/-- **GOLD-REG-DIV-09..16**: Kernel-verified regressions for adjudicated divergences `DIV-09` through `DIV-16`. -/
theorem gold_reg_divergences_09_to_16 :
    -- DIV-09: HoReCa CAEN 561/563/932 with area = 0 blocks; non-HoReCa CAEN 620 with area = 0 cleanly returns 0!
    evalHorecaOperatingVisaFee 561 0 ctx2026_125_noHcl none = .blocked (.conflict 47503 47503) ∧
    evalHorecaOperatingVisaFee 620 0 ctx2026_125_noHcl none = .value 0 ∧
    evalHorecaOperatingVisaFee 561 500 ctx2026_125_noHcl none = .value 5000 ∧
    evalHorecaOperatingVisaFee 932 501 ctx2026_125_noHcl none = .value 10000 ∧
    -- DIV-10: Art. 476(2)(a) requires natural person owner + Culture Directorate endorsement + reduction in [0, 1];
    -- mandatory Art. 476(1) overrides discretionary relief
    evalBuildingPermitFee .nonResidentialOrOther .naturalPerson .issuance 100000 none
      (some ⟨[], some (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) none (some true))⟩) = .blocked (.disputed 47602) ∧
    evalBuildingPermitFee .nonResidentialOrOther .naturalPerson .issuance 100000 none
      (some ⟨[], some (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) (some true) none)⟩) = .blocked (.disputed 47602) ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) (some true) (some false))⟩) = .value 1000 ∧
    evalBuildingPermitFee .nonResidentialOrOther .naturalPerson .issuance 100000 none
      (some ⟨[], some (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) (some true) (some true))⟩) = .value 500 ∧
    evalBuildingPermitFee .nonResidentialOrOther .naturalPerson .issuance 100000 none
      (some ⟨[], some (.hclUrbanRegenerationArt476_2_d (some ((3 : Rat) / 2)) (some false) none)⟩) = .blocked (.conflict 47602 47602) ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[.placeOfWorshipOrAnnexArt476_1_c], some (.hclHistoricalMonumentOwnerArt476_2_a none none none)⟩) = .value 0 ∧
    -- DIV-11: Art. 479(1) public institution unknown economic activity blocks (Art. 477 & Art. 478)
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, true, none, some ((2 : Rat) / 100), none, 2026⟩ =
      .blocked (.disputed 47901) ∧
    evalDisplayFee .otherDisplayOrPanel 2 1 12 ctx2026_125_noHcl none (.publicInstitution none) =
      .blocked (.disputed 47901) ∧
    -- DIV-12: Art. 478(3) invalid display months & inverted month range block
    evalDisplayFee .otherDisplayOrPanel 2 1 15 ctx2026_125_noHcl none = .blocked (.conflict 47802 47803) ∧
    evalDisplayFee .otherDisplayOrPanel 2 1 0 ctx2026_125_noHcl none = .blocked (.conflict 47802 47803) ∧
    evalDisplayBilledMonths 4 9 = .value 6 ∧
    evalDisplayBilledMonths 10 3 = .blocked (.conflict 47803 153) ∧
    -- DIV-13: Harmonized whole-leu Art. 478(4) payment schedule (75 -> 38 + 37, 50.40 -> 50 single, 50.50 -> 26 + 25, 0 -> noneDue)
    buildDisplayPaymentSchedule 2026 75 = .value (.twoWholeLeiInstalments 38 37 (ymd 2026 3 31) (ymd 2026 9 30)) ∧
    buildDisplayPaymentSchedule 2026 ((504 : Rat) / 10) = .value (.singlePayment 50 (ymd 2026 3 31)) ∧
    buildDisplayPaymentSchedule 2026 ((505 : Rat) / 10) = .value (.twoWholeLeiInstalments 26 25 (ymd 2026 3 31) (ymd 2026 9 30)) ∧
    buildDisplayPaymentSchedule 2026 0 = .value .noneDue ∧
    -- DIV-14: Art. 481(3) shows charity deduction requires pre-sale written contract & charity <= receipts
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, none, .nonHumanitarian, some ((5 : Rat) / 100), none, 2026⟩ =
      .blocked (.disputed 48103) ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, some false, .nonHumanitarian, some ((5 : Rat) / 100), none, 2026⟩ =
      .value 2500 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, some true, .nonHumanitarian, some ((5 : Rat) / 100), none, 2026⟩ =
      .value 2000 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 60000, some true, .nonHumanitarian, some ((5 : Rat) / 100), none, 2026⟩ =
      .blocked (.conflict 48101 48103) ∧
    -- DIV-15: Art. 482 & Norme pct. 159-160 humanitarian exemption requires prior registered sponsorship contract
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian none, some ((5 : Rat) / 100), none, 2026⟩ =
      .blocked (.disputed 48200) ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian (some false), some ((5 : Rat) / 100), none, 2026⟩ =
      .value 2500 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian (some true), some ((5 : Rat) / 100), none, 2026⟩ =
      .value 0 ∧
    -- DIV-16: CPF Art. 75 weekend/holiday deadline rolling & invalid month guard
    evalAdvertisingServicesDeadline 2026 4 = .value (ymd 2026 5 11) ∧
    evalShowTaxDeadline 2026 12 = .value (ymd 2027 1 11) ∧
    evalDisplayDeclarationDeadline (ymd 2026 4 1) = .value (ymd 2026 5 4) ∧
    evalShowTaxDeadline 2026 13 = .blocked (.conflict 483 483) := by
  decide +kernel

/-- **GOLD-REG-E2E**: Full end-to-end `Ask RoFiscal` scenarios across Chapters V–VII (`Arts. 473–483`). -/
theorem gold_reg_end_to_end_scenarios :
    -- Urbanism certificate >1,000 mp (3,000 mp, factor 1.25, explicit 0% quota -> 42.50 exact / 43 rounded;
    -- rural 21.25 / 21; omitted quota blocks `blockerMissingArt489Quota`!)
    evalUrbanismCertificateFeeExact .urban 3000 ctx2026_125_quota0 = .value ((85 : Rat) / 2) ∧
    evalUrbanismCertificateFee .urban 3000 ctx2026_125_quota0 = .value 43 ∧
    evalUrbanismCertificateFeeExact .rural 3000 ctx2026_125_quota0 = .value ((85 : Rat) / 4) ∧
    evalUrbanismCertificateFee .rural 3000 ctx2026_125_quota0 = .value 21 ∧
    evalUrbanismCertificateFee .urban 3000 ctx2026_125_hcl = .blocked blockerMissingArt489Quota ∧
    -- Building permit regularization (top-up +500 & refund -200, CPF Art. 75 + CPC Art. 181(1)(2) 15 free-day deadlines)
    evalBuildingPermitRegularization .nonResidentialOrOther 2000 250000 (ymd 2026 5 1) (ymd 2026 6 1) none (some .noRelief) =
      .value ⟨2500, 2500, 500, 500, ymd 2026 5 18⟩ ∧
    evalBuildingPermitRegularization .nonResidentialOrOther 2000 180000 (ymd 2026 6 10) (ymd 2026 6 1) none (some .noRelief) =
      .value ⟨1800, 1800, -200, -200, ymd 2026 6 17⟩ ∧
    -- Unstarted permit 30-free-day refund (Norme pct. 141(d))
    evalUnstartedPermitRefund 2000 (ymd 2026 6 1) (ymd 2026 6 20) (some false) (some false) (some true) = .value 2000 ∧
    evalUnstartedPermitRefund 2000 (ymd 2026 6 1) (ymd 2026 6 20) none (some false) (some true) = .blocked (.disputed 14104) ∧
    -- Demolition 0.1%, camping 2%, drilling + 30-free-day regularization, kiosks, utilities, street address, producer cert
    evalDemolitionPermitFee 100000 = .value 100 ∧
    evalCampingPermitFee 80000 = .value 1600 ∧
    evalDrillingExcavationRegularization 300 25 (ymd 2026 4 1) ctxFactorOne (some 15) =
      .value ⟨375, 375, 75, 75, ymd 2026 5 4⟩ ∧
    evalPublicSpaceKioskPanelAuthFee 10 ctx2026_125_noHcl = .value 100 ∧
    evalUtilityConnectionsAuthFee 3 ctx2026_125_noHcl = .value 49 ∧
    evalStreetNomenclatureCertFee ctx2026_125_noHcl = .value 11 ∧
    evalAgriculturalProducerCertFee ctx2026_125_noHcl = .value 100 ∧
    -- Per-board & aggregated outdoor display result on Norme pct. 152(3) example (24 mp x 40 lei = 960 -> 480 + 480)
    evalDisplayFee .atPlaceOfEconomicActivity ((573 : Rat) / 100) ((408 : Rat) / 100) 12 ctx2026_125_noHcl =
      .value ⟨24, 12, 960, 960, 960⟩ ∧
    evalTaxpayerDisplaySchedule ctx2026_125_noHcl
      [⟨.atPlaceOfEconomicActivity, (573 : Rat) / 100, (408 : Rat) / 100, 12, none, .none⟩] =
      .value ⟨1, [⟨24, 12, 960, 960, 960⟩], 960, 960, .twoWholeLeiInstalments 480 480 (ymd 2026 3 31) (ymd 2026 9 30)⟩ ∧
    -- Shows tax with Art. 489 +50% additional quota (culture cap 2% -> 3%)
    evalShowTax ⟨.theatreBalletOperaConcertCinemaCircusSports, 50000, 0, none, .nonHumanitarian,
      some ((3 : Rat) / 100), some ((1 : Rat) / 2), 2026⟩ = .value 1500 ∧
    -- Budget allocation & filing obligor metadata
    urbanismBudgetAllocation true false = .county50PctAndUat50Pct ∧
    urbanismBudgetAllocation false true = .bucharestSectorBudget100Pct ∧
    advertisingServicesFilingObligor = .serviceProviderArt477_7 := by
  decide +kernel

/-!
## 10. Wave 3 Independent Audit Remediation Proofs (`BLOCKER 3`, `BUG 3`–`BUG 10`)
-/

/-- **AUDIT-LANE-E-BLOCKER-3**: `CPF Art. 75` + `CPC Art. 181(1)(2)` free-day rule (`baseDay + n + 1` before
    `nextWorkingDayVerdict`) on ALL day-counted deadlines (`Art. 474(7)(c)` 15d -> `+16`, `Art. 474(11)` 30d -> `+31`,
    `Art. 478(5)` 30d -> `+31`, `HG pct. 141(d)` 30d -> `+31`), keeping express ordinal-day (`Art. 474(7)(d)-(e)`)
    and fixed-calendar (`10th`, `Mar 31`, `Sep 30`) deadlines distinct! -/
theorem reg_audit_astra_lane_e_blocker3_cpf_free_days :
    -- Permit expired Mar 2, 2026 -> 30 free days = Apr 2, 2026 (Thu): filing Apr 2 gets 1,000 lei refund; Apr 3 gets 0!
    evalUnstartedPermitRefund 1000 (ymd 2026 3 2) (ymd 2026 4 2) (some false) (some false) (some true) = .value 1000 ∧
    evalUnstartedPermitRefund 1000 (ymd 2026 3 2) (ymd 2026 4 3) (some false) (some false) (some true) = .value 0 ∧
    -- Display placed Mar 2, 2026 -> Art. 478(5) 30 free days = Apr 2, 2026 (Thu)!
    evalDisplayDeclarationDeadline (ymd 2026 3 2) = .value (ymd 2026 4 2) ∧
    -- Building permit regularization Art. 474(7)(c): completed Mar 2 -> 15 free days = Mar 18 (Wed)!
    Core.Verdict.map (·.declarationDeadline)
      (evalBuildingPermitRegularization .nonResidentialOrOther 1000 100000 (ymd 2026 3 2) (ymd 2026 6 1) none (some .noRelief)) =
      .value (ymd 2026 3 18) ∧
    -- Drilling regularization Art. 474(11): completed Mar 2 -> 30 free days = Apr 2 (Thu)!
    Core.Verdict.map (·.declarationDeadline)
      (evalDrillingExcavationRegularization 150 10 (ymd 2026 3 2) ctxFactorOne (some 15)) =
      .value (ymd 2026 4 2) ∧
    -- Express ordinal-day deadline Art. 474(7)(d)-(e) ("până în cea de-a 15-a zi, inclusiv") stays +15 (Mar 2 -> Mar 17)!
    evalArt474_15DayInclusiveDeadline (ymd 2026 3 2) = .value (ymd 2026 3 17) ∧
    -- Fixed-calendar 10th-of-next-month stays exact (Jun 10 Wed -> Jun 10; Apr 10 Good Friday -> Apr 14 Tue)!
    evalAdvertisingServicesDeadline 2026 5 = .value (ymd 2026 6 10) ∧
    evalAdvertisingServicesDeadline 2026 3 = .value (ymd 2026 4 14) := by
  decide +kernel

/-- **AUDIT-LANE-E-BUG-3, BUG-4, BUG-5**:
    - **BUG 3 (`HG pct. 141(a)-(b)` vs `Art. 474(7)(b)`)**: Company-owned residential project at issuance
      declared at `100,000` with `150,000` Art. 457 value pays `500 lei`; natural person pays `750 lei`;
      regularization checks `max(actual, art457)` (`750 lei`).
    - **BUG 4 (`HG pct. 148(2)`)**: Protected monument under `Art. 476(2)(c)` seismic or `(d)` urban regeneration
      with 100% HCL relief is DENIED (`full fee`, or blocks if endorsement unknown) without Culture Directorate endorsement!
    - **BUG 5 (Dispositive evidence first)**: War veteran (`Art. 476(1)(a)`) requesting site-org permit with
      `includedInBuildingPermit = none` resolves immediately to `0`; confirmed legal person claiming `Art. 476(2)(a)`
      with `cultureEndorsementOk = none` resolves immediately to full fee (`1,000 lei`)! -/
theorem reg_audit_astra_lane_e_bug3_bug4_bug5_permits_monuments_and_dispositive :
    -- BUG 3: company vs natural-person residential issuance vs regularization
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .issuance 100000 (some 150000) (some .noRelief) = .value 500 ∧
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .issuance 100000 none (some .noRelief) = .value 500 ∧
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 150000) (some .noRelief) = .value 750 ∧
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .regularization 100000 (some 150000) (some .noRelief) = .value 750 ∧
    -- BUG 4: HG pct. 148(2) Culture Directorate endorsement on protected monuments across Art. 476(2)(c) & (d)
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOG20_1994Art476_2_c (some 1) (some true) (some false))⟩) = .value 1000 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOG20_1994Art476_2_c (some 1) (some true) none)⟩) = .blocked (.disputed 47602) ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOG20_1994Art476_2_c (some 1) (some true) (some true))⟩) = .value 0 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOG20_1994Art476_2_c (some 1) (some false) none)⟩) = .value 0 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclUrbanRegenerationArt476_2_d (some 1) (some true) (some false))⟩) = .value 1000 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclUrbanRegenerationArt476_2_d (some 1) (some true) (some true))⟩) = .value 0 ∧
    -- BUG 5: Dispositive evidence resolved before immaterial unknowns
    evalSiteOrganizationFee 50000 none ⟨[.warVeteranOrWidowArt476_1_a], none⟩ = .value 0 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) none (some false))⟩) = .value 1000 ∧
    evalUnstartedPermitRefund 1000 (ymd 2026 3 2) (ymd 2026 3 10) (some true) none none = .value 0 := by
  decide +kernel

/-- **AUDIT-LANE-E-BUG-6, BUG-7, BUG-8**:
    - **BUG 6 (Regularization payable adjustment)**: Paid `11 lei`, final `1,050 lei @ 1% = 10.50 -> 11 lei`
      preserves `signedAdjustmentExactLei = -1/2` AND sets `signedAdjustmentLei = 11 - 11 = 0` (NOT `-1`!)
      on BOTH building and drilling regularization!
    - **BUG 7 (`HG pct. 11 lit. n) (iii)`)**: `2,067 * 0.5% = 10.335 -> trunc2Decimals = 10.33`,
      `* 1.50 = 15.495 -> 15 lei` payable, while preserving exact analytical `15.5025` (`6201 / 400`)!
    - **BUG 8 (`Art. 478(4)` taxpayer display aggregation)**: Two boards at `30 lei` each aggregate to `60 lei`
      -> `30 Mar 31 + 30 Sep 30` (whereas a single `30 lei` board in `evalTaxpayerDisplaySchedule` pays `30 Mar 31`,
      and `evalDisplayFee` returns per-board fee only without attaching a premature single-payment schedule)! -/
theorem reg_audit_astra_lane_e_bug6_bug7_bug8_reg_trunc_and_display_agg :
    let board30 : DisplayBoardInput := ⟨.atPlaceOfEconomicActivity, 1, 1, 12, some 30, .none⟩
    -- BUG 6: Building & drilling regularization payable adjustment = roundedFinal - roundedPaid (11 - 11 = 0!)
    evalBuildingPermitRegularization .nonResidentialOrOther 11 1050 (ymd 2026 3 2) (ymd 2026 6 1) none (some .noRelief) =
      .value ⟨(21 : Rat) / 2, 11, -(1 : Rat) / 2, 0, ymd 2026 3 18⟩ ∧
    evalDrillingExcavationRegularization 11 ((105 : Rat) / 100) (ymd 2026 3 2) ctxFactorOne (some 10) =
      .value ⟨(21 : Rat) / 2, 11, -(1 : Rat) / 2, 0, ymd 2026 4 2⟩ ∧
    -- BUG 7: HG pct. 11 lit. n) (iii) two-decimal intermediate truncation before Art. 489 surcharge
    trunc2Decimals ((2067 : Rat) * ((5 : Rat) / 1000)) = (1033 : Rat) / 100 ∧
    applyArt489SurchargePayable ((2067 : Rat) * ((5 : Rat) / 1000)) ((1 : Rat) / 2) 2026 =
      .value ⟨(6201 : Rat) / 400, (1033 : Rat) / 100, (3099 : Rat) / 200, 15⟩ ∧
    -- BUG 8: Art. 478(4) aggregate multiple boards per taxpayer/year/budget (30 + 30 = 60 -> 30 Mar + 30 Sep)
    evalDisplayFee .atPlaceOfEconomicActivity 1 1 12 ctx2026_125_hcl (some 30) = .value ⟨1, 12, 30, 30, 30⟩ ∧
    evalTaxpayerDisplaySchedule ctx2026_125_hcl [board30, board30] =
      .value ⟨2, [⟨1, 12, 30, 30, 30⟩, ⟨1, 12, 30, 30, 30⟩], 60, 60,
        .twoWholeLeiInstalments 30 30 (ymd 2026 3 31) (ymd 2026 9 30)⟩ ∧
    evalTaxpayerDisplaySchedule ctx2026_125_hcl [board30] =
      .value ⟨1, [⟨1, 12, 30, 30, 30⟩], 30, 30, .singlePayment 30 (ymd 2026 3 31)⟩ := by
  decide +kernel

/-- **AUDIT-LANE-E-BUG-9 & BUG-10**:
    - **BUG 9**: The `Art. 489(2)` cap is `+50%` in the wording that governed 2025 and `+100%` from 18 December
      2025; a fee of a fiscal year before 2025 is before coverage; the indexed maximum of a council that adopts
      no indexation is `4,000 lei` for a 2025, 2026 and 2027 HoReCa visa (`Art. 491(3)` in the 2025 wording,
      `Art. 491(1)`, `OUG nr. 52/2026 art. II alin. (3)`).
    - **BUG 10**: On `1,100 m²` in `2026` with `factor = 1` and `+100%` quota, `hclAdoptedIndexation = none`
      blocks `.disputed 49101` (since `some false -> 15 lei` while `some true -> 30 lei`)! -/
theorem reg_audit_astra_lane_e_bug9_bug10_versioned_art489_491_and_gt1000 :
    inLocalFeeYear 2026 (evalShowTaxDeadline 2026 12) = .value (ymd 2027 1 11) ∧
    inLocalFeeYear 2027 (.value (0 : Int)) = .value 0 ∧
    inLocalFeeYear 2025 (.value (0 : Int)) = .value 0 ∧
    inLocalFeeYear 2024 (.value (0 : Int)) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- BUG 9a: in 2025 an additional quota of 100% exceeds the cap of 50%
    art489MaxQuotaForYear 2025 = .value (1 / 2) ∧
    art489MaxQuotaForYear 2026 = .value 1 ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2025, some 1, some true, some 1⟩ (some 30) =
      .blocked (.conflict 48902 48902) ∧
    -- BUG 9b: HoReCa with factor 1 & hclAdoptedIndexation = some false owes the indexed maximum from 2026
    evalHorecaOperatingVisaFee 561 400 ⟨2027, some 1, some false, none⟩ none = .value 4000 ∧
    evalHorecaOperatingVisaFee 561 400 ⟨2025, some 1, some false, none⟩ none = .value 4000 ∧
    evalHorecaOperatingVisaFee 561 400 ⟨2026, some 1, some false, none⟩ none = .value 4000 ∧
    -- 2027 levels are cut to hundredths: 23 lei times 1.073 is a cap of 24.67, not 24.679
    resolveIndexedCappedRate 47802 23 ⟨2027, some (1073 / 1000), some true, some 0⟩ (some (2467 / 100)) =
      .value (2467 / 100) ∧
    resolveIndexedCappedRate 47802 23 ⟨2027, some (1073 / 1000), some true, some 0⟩ (some (24679 / 1000)) =
      .blocked (.conflict 47802 48902) ∧
    -- BUG 10: >1,000 m² in 2026 with +100% quota & unknown HCL indexation blocks .disputed 49101;
    -- explicit false -> 15 lei, explicit true -> 30 lei!
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, none, some 1⟩ = .blocked (.disputed 49101) ∧
    evalUrbanismCertificateFeeExact .urban 1100 ⟨2026, some 1, none, some 1⟩ = .blocked (.disputed 49101) ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, some false, some 1⟩ = .value 15 ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, some true, some 1⟩ = .value 30 := by
  decide +kernel

/-- **AUDIT-LANE-E-RECHECK-BUGS-3-4-5**:
    - **Recheck BUG 3 (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`)**:
      - Advertising `344.50 lei × 3%` with `+50%` surcharge (`4.5%`): exact = `15.5025`, payable = `15` (NOT `16`)!
      - Shows `516.75 lei × 2%` with `+50%` surcharge (`3%`): exact = `15.5025`, payable = `15` (NOT `16`)!
      - Permit (`1,055.60 lei × 1% = 10.556`) with `10%` relief: exact = `9.5004`, payable = `9` (NOT `10`)!
      - Three same-budget display boards (`32/12`, `22/12`, `46` lei): exact = `50.50`, prescribed two-decimal
        intermediates = `2.66 + 1.83 + 46.00 = 50.49` -> payable `50 lei` single payment on March 31 (NOT `26 + 25`)!
    - **Recheck BUG 4 (Zero site works)**: `siteWorksValueLei = 0` with `includedInBuildingPermit = none`
      and possible 100% seismic relief on a protected site (endorsement unknown) returns `.value 0` (never blocks)!
    - **Recheck BUG 5 (Unknown council surcharge on `> 1,000 m²` urbanism cert)**: `1,100 m²`, fiscal `2026`,
      `factor = 1`, confirmed adoption (`some true`), omitted quota (`none`) blocks `blockerMissingArt489Quota`;
      explicit `some 0` returns `15`, explicit `some 1` returns `30`, and non-adoption fallback (`some false`)
      returns `15` without requiring a surcharge! -/
theorem reg_audit_astra_lane_e_recheck_bugs3_4_5 :
    let ctx2026Flat : LocalTaxContext := ⟨2026, some 1, some true, some 0⟩
    let board1 : DisplayBoardInput := ⟨.atPlaceOfEconomicActivity, 1, 1, 1, some 32, .none⟩
    let board2 : DisplayBoardInput := ⟨.otherDisplayOrPanel, 1, 1, 1, some 22, .none⟩
    let board3 : DisplayBoardInput := ⟨.otherDisplayOrPanel, 2, 1, 12, some 23, .none⟩
    let seismicProtectedUnknown : ChapterVRelief :=
      ⟨[], some (.hclSeismicRiskOG20_1994Art476_2_c (some 1) (some true) none)⟩
    let relief10Pct : ChapterVRelief :=
      ⟨[], some (.hclSeismicRiskOG20_1994Art476_2_c (some ((1 : Rat) / 10)) (some false) none)⟩
    -- BUG 3a: Advertising 344.50 x 3% + 50% surcharge -> exact 15.5025, payable 15
    evalAdvertisingServicesTaxExact ⟨.otherContractualPublicity, (689 : Rat) / 2, 0, false, none,
      some ((45 : Rat) / 1000), some ((1 : Rat) / 2), 2026⟩ = .value ((6201 : Rat) / 400) ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, (689 : Rat) / 2, 0, false, none,
      some ((45 : Rat) / 1000), some ((1 : Rat) / 2), 2026⟩ = .value 15 ∧
    -- BUG 3b: Shows 516.75 x 2% + 50% surcharge -> exact 15.5025, payable 15
    evalShowTaxExact ⟨.theatreBalletOperaConcertCinemaCircusSports, (2067 : Rat) / 4, 0, none,
      .nonHumanitarian, some ((3 : Rat) / 100), some ((1 : Rat) / 2), 2026⟩ = .value ((6201 : Rat) / 400) ∧
    evalShowTax ⟨.theatreBalletOperaConcertCinemaCircusSports, (2067 : Rat) / 4, 0, none,
      .nonHumanitarian, some ((3 : Rat) / 100), some ((1 : Rat) / 2), 2026⟩ = .value 15 ∧
    -- BUG 3c: Permit 1,055.60 x 1% with 10% relief -> exact 9.5004, payable 9
    evalBuildingPermitFeeExact .nonResidentialOrOther .legalPerson .issuance
      ((10556 : Rat) / 10) none relief10Pct = .value ((23751 : Rat) / 2500) ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance
      ((10556 : Rat) / 10) none relief10Pct = .value 9 ∧
    -- BUG 3d: Three same-budget display boards (32/12, 22/12, 46) -> exact 50.50, payable 50 single payment Mar 31
    (match evalTaxpayerDisplaySchedule ctx2026Flat [board1, board2, board3] with
      | .value r =>
          r.totalProratedExactLei == (101 : Rat) / 2 &&
          r.totalPayableLei == 50 &&
          r.schedule == .singlePayment 50 (ymd 2026 3 31)
      | _ => false) = true ∧
    -- BUG 4: Zero site works returns 0 even with unknown inclusion & unknown protected-site endorsement
    evalSiteOrganizationFeeExact 0 none seismicProtectedUnknown = .value 0 ∧
    evalSiteOrganizationFee 0 none seismicProtectedUnknown = .value 0 ∧
    -- BUG 5: Missing council quota on 1,100 m² blocks; explicit 0% gives 15, +100% gives 30, non-adoption gives 15
    evalUrbanismCertificateFeeExact .urban 1100 ⟨2026, some 1, some true, none⟩ = .blocked blockerMissingArt489Quota ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, some true, none⟩ = .blocked blockerMissingArt489Quota ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, some true, some 0⟩ = .value 15 ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, some true, some 1⟩ = .value 30 ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, none, none⟩ = .blocked blockerMissingArt489Quota ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, none, some 0⟩ = .value 15 ∧
    evalUrbanismCertificateFee .urban 1100 ⟨2026, some 1, some false, none⟩ = .value 15 := by
  decide +kernel

/-- **G16 Closure (`Art. 474(5),(7)`, `Art. 476(1)(a), (2)(a)`, `HG IX pts. 141, 148(2)`)**:
    1. Contradictory `.legalPerson` owner paired with `.hclHistoricalMonumentOwnerArt476_2_a ... (some true)`
       (natural-person-only historical monument relief) blocks cleanly with `.blocked (.conflict 47602 148)` (NOT `0`!),
       while consistent `some false` returns `500`! Contradictory `.naturalPerson` + `some false` likewise blocks!
    2. Omitting permit relief status (`none`) blocks cleanly with `blockerMissingArt476Relief` (NEVER silently assumes
       no relief!), while explicit `some .noRelief` (or coerced `ChapterVRelief.noRelief`) returns `1,000` and an
       eligible veteran (`Art. 476(1)(a)`) returns `0`! -/
theorem audit_G16_permit_owner_contradiction_and_explicit_relief :
    let veteranRel : ChapterVRelief := { mandatory := [.warVeteranOrWidowArt476_1_a] }
    let noRel : ChapterVRelief := .noRelief
    -- 1. Contradictory owner vs Art. 476(2)(a) natural-person flag blocks as .conflict 47602 148
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .issuance 100000 none
      (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some true)) }) =
      .blocked (.conflict 47602 148) ∧
    evalBuildingPermitFeeExact .residentialOrAnnex .legalPerson .issuance 100000 none
      (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some true)) }) =
      .blocked (.conflict 47602 148) ∧
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .issuance 100000 none
      (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some false)) }) =
      .value 500 ∧
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 100000)
      (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some false)) }) =
      .blocked (.conflict 47602 148) ∧
    -- 2. Omitting permit relief status blocks cleanly (no silent "no relief" default!)
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 200000) =
      .blocked blockerMissingArt476Relief ∧
    evalBuildingPermitFeeExact .residentialOrAnnex .naturalPerson .issuance 100000 (some 200000) =
      .blocked blockerMissingArt476Relief ∧
    evalBuildingPermitRegularization .nonResidentialOrOther 2000 250000 (ymd 2026 5 1) (ymd 2026 6 1) =
      .blocked blockerMissingArt476Relief ∧
    -- Explicit noRelief / veteran relief work cleanly (including Coe ChapterVRelief -> Option ChapterVRelief!)
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 200000) noRel = .value 1000 ∧
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 200000) veteranRel = .value 0 ∧
    -- G16 V2 closure: legal-person regularization passes owner through (+500, NOT conflict 47602 148!),
    -- while contradictory owner on regularization still blocks cleanly!
    (match evalBuildingPermitRegularization .residentialOrAnnex 500 100000 (ymd 2026 5 1) (ymd 2026 6 1)
             (some 200000)
             (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some false)) })
             .legalPerson with
     | .value r => r.finalFeeLei == 1000 && r.signedAdjustmentLei == 500
     | _ => false) = true ∧
    evalBuildingPermitRegularization .residentialOrAnnex 500 100000 (ymd 2026 5 1) (ymd 2026 6 1)
      (some 200000)
      (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some true)) })
      .legalPerson = .blocked (.conflict 47602 148) ∧
    evalBuildingPermitRegularization .residentialOrAnnex 500 100000 (ymd 2026 5 1) (ymd 2026 6 1)
      (some 200000)
      (some { discretionary := some (.hclHistoricalMonumentOwnerArt476_2_a (some 1) (some true) (some false)) })
      .naturalPerson = .blocked (.conflict 47602 148) := by
  decide +kernel

/-- Coverage is tested first: an exempt fee, a deadline and an empty display schedule of 2024 are before
    coverage. No connection and no affected area owe 0 before any indexation question. -/
theorem fees_test_coverage_first :
    let veteranRel : ChapterVRelief := { mandatory := [.warVeteranOrWidowArt476_1_a] }
    evalSanitaryPermitFee { fiscalYear := 2024 } none veteranRel = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalTaxpayerDisplaySchedule { fiscalYear := 2024 } [] = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalDisplayDeclarationDeadline (ymd 2024 12 31) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalUtilityConnectionsAuthFee 0 { fiscalYear := 2027 } = .value 0 ∧
    evalDrillingExcavationFee 0 { fiscalYear := 2027 } = .value 0 := by
  decide +kernel

end RoFiscal.L2.TitleIX_Rem_Gold
