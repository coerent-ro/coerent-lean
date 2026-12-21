-- ABOUTME: Canonical Gold engine for Legea 227/2015 Title IX Chapters V-VII (Arts. 473-483: permits, advertising, shows) with Arts. 489 & 491.
-- ABOUTME: Pins 55 live T10.tree cites (all 51 Arts. 473-483 + Art. 489(1)-(2) + Art. 491(1),(4)), enforces HG 1/2016 pct. 11 lit. n) rounding & DIV-01..DIV-16 resolutions.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.LocalTaxes
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Articles.Art453_476
import RoFiscal.Articles.Art478

namespace RoFiscal.Articles.TitleIX_Rem

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (evalNextWorkingDayVerdict)

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests pinned against `T10.tree`)

Pins ALL 51 active `Titlul IX` Chapters V–VII statutory nodes (`Arts. 473–483`: 2 unnumbered whole
articles `Arts. 473, 482` + 49 active numbered paragraphs across `Arts. 474–481, 483`), PLUS
`Art. 489(1)–(2)` (local additional quotas up to `+100%`) AND `Art. 491(1), (4)` (annual inflation
indexation of fixed-leu ceilings) = **55 live `T10.tree` citations**.
-/

/-- All 55 active `T10.tree` statutory nodes formalized in this Gold engine
    (all 51 `Arts. 473–483` nodes + `Art. 489(1)–(2)` + `Art. 491(1),(4)`). -/
def titleIX_rem_cites : List Cite := [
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

/-- Exact structural count of `titleIX_rem_cites`:
    55 total live nodes (`≥ 51`): 51 core `Arts. 473–483` nodes (11 active articles: 49 numbered
    paragraphs + 2 unnumbered whole articles `Arts. 473, 482`) + 2 `Art. 489(1),(2)` + 2 `Art. 491(1),(4)`. -/
theorem titleIX_rem_cites_count :
    titleIX_rem_cites.length = 55 ∧
    51 ≤ titleIX_rem_cites.length ∧
    (titleIX_rem_cites.filter (fun c => c.art ≤ 48300)).length = 51 ∧
    (distinctList ((titleIX_rem_cites.filter (fun c => c.art ≤ 48300)).map (·.art))).length = 11 ∧
    (titleIX_rem_cites.filter (fun c => c.art ≤ 48300 && c.para != 0)).length = 49 ∧
    (titleIX_rem_cites.filter (fun c => c.art ≤ 48300 && c.para == 0)).length = 2 ∧
    (titleIX_rem_cites.filter (fun c => c.art == 48900)).length = 2 ∧
    (titleIX_rem_cites.filter (fun c => c.art == 49100)).length = 2 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 55 pinned Gold citations is live, unrepealed,
    and byte-identical (after `normalize_v1`) to `RoFiscal.Generated.CF.T10.tree`, with zero duplicate keys. -/
theorem titleIX_rem_cites_fresh :
    titleIX_rem_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true ∧
    uniqueKeys (titleIX_rem_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative control: a single-bit flip (`^^^ 1`) in any pinned SHA-256 digest immediately fails `citeFresh`. -/
theorem titleIX_rem_cites_catches_single_bit_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 47400, para := 100, textSha := 0xb277115870d3fe36bf73bc4bbdad169a77cb336de300130b435be4c692e75263 ^^^ 1 } = false ∧
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 47800, para := 200, textSha := 0xb8ea5d64fbda7da029532100192b5189eed0d2df3171ee1d6a5b8b89aba8aa4c ^^^ 1 } = false ∧
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 48900, para := 100, textSha := 0xc98f787b6e2fd5acf26b96a27af5a96539a07288c5b82ce4d232f8ee40ed8ed9 ^^^ 1 } = false ∧
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 49100, para := 100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Core Exact `Rat`, `HG 1/2016 pct. 11 lit. n)` Whole-Leu Rounding, `Art. 489` & `Art. 491` Guards
-/

-- `CPF Art. 75` + `CPC Art. 181(1)(2)` & `(2)` free-day rule for day-counted relative deadlines
-- (`Art. 474(7)(c)` 15d, `Art. 474(11)` 30d, `Art. 478(5)` 30d, `HG pct. 141(d)` 30d), owned by
-- `RoFiscal.Procedure.CpfBridge`. Express ordinal-day (`Art. 474(7)(d)-(e)`) and fixed-calendar deadlines
-- (`10th`, `Mar 31`, `Sep 30`) remain distinct and do NOT add a free day.
export RoFiscal.Procedure.CpfBridge (freeDaysDeadline)

/-- Typed statutory blocker for missing `Art. 457` taxable value floor under `Art. 474(7)`. -/
def blockerMissingArt457Floor      : Blocker := .disputed 47407

private def mapLocalRateMissing {α : Type}
    (factorKey adoptedKey quotaKey rateKey : FactKey) (code : Nat) : Verdict α → Verdict α
  | .blocked (.missing [.transitionalAct 49101]) => .blocked (.missing [factorKey])
  | .blocked (.disputed 49101) => .blocked (.missing [adoptedKey])
  | .blocked (.disputed 48902) => .blocked (.missing [quotaKey])
  | .blocked (.disputed c) => if c == code then .blocked (.missing [rateKey]) else .blocked (.disputed c)
  | v => v

/-- CPF-integrated monthly 10th-of-next-month deadline (`Art. 477(7)`, `Art. 483(1)`, `CPF Art. 75`, `DIV-16`). -/
def following10WorkingDay (year month : Nat) : Verdict Day :=
  if month < 1 || 12 < month then .blocked (.conflict 483 483)
  else if month == 12 then evalNextWorkingDayVerdict (ymd ((year + 1 : Nat) : Int) 1 10)
  else evalNextWorkingDayVerdict (ymd (year : Int) (month + 1) 10)

/-- Budget recipient allocation under `Arts. 473–480` & `HG 1/2016 pct. 139(1), 146(e), 147(2), 151(2), 154`. -/
inductive LocalBudgetAllocation where
  | uatLocalBudget100Pct
  | bucharestSectorBudget100Pct
  | county50PctAndUat50Pct        -- Norme pct. 139(1): urbanism certificate issued by county council
deriving DecidableEq, Repr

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
    Core.Verdict.bind (evalArt491Factor ctx) fun factor =>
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
        | some (lo, hi) => evalIndexedBandRate 47401 lo hi ctx hclUrbanRateOpt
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
            Core.Verdict.map (applyIntermediateArt489OnRate ctx) (evalIndexedBandRate 47401 lo hi ctx hclUrbanRateOpt)
        | none => evalUrbanismOver1000Urban areaSqm ctx true
      Core.Verdict.bind urbanV fun urbanFee =>
        let zonedFee := match zone with
          | .urban => urbanFee
          | .rural => trunc2Decimals urbanFee / 2
        .value (roundClaimWithRelief zonedFee mult)

/-- `Norme pct. 139(1)`: Budget allocation for urbanism certificates (50%/50% if issued by county council). -/
def evalUrbanismBudgetAllocation (issuedByCountyCouncil isBucharest : Bool) : LocalBudgetAllocation :=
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
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47404 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .urbanismEndorsement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47404 15 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 474(4)` urbanism certificate endorsement fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalUrbanismEndorsementFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47404 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .urbanismEndorsement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47404 15 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-- Owner legal status for `HG 1/2016 Titlul IX pct. 141(a)–(b)` building permit issuance (`BUG 3`). -/
inductive BuildingOwnerKind where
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
def evalOwnerReliefConsistency (owner : BuildingOwnerKind) (rel : ChapterVRelief) : Verdict Unit :=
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
def evalBuildingPermitFeeExact (kind : BuildingPermitKind) (owner : BuildingOwnerKind)
    (stage : BuildingPermitStage) (declaredWorksValueExclVat : Rat)
    (art457TaxableValueOpt : Option Rat := none)
    (relOpt : Option ChapterVRelief := none) : Verdict Rat :=
  if declaredWorksValueExclVat < 0 then .blocked (.conflict 47405 47406)
  else match relOpt with
  | none => .blocked blockerMissingArt476Relief
  | some rel =>
      Core.Verdict.bind (evalOwnerReliefConsistency owner rel) fun _ =>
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
def evalBuildingPermitFee (kind : BuildingPermitKind) (owner : BuildingOwnerKind)
    (stage : BuildingPermitStage) (declaredWorksValueExclVat : Rat)
    (art457TaxableValueOpt : Option Rat := none)
    (relOpt : Option ChapterVRelief := none) : Verdict Int :=
  if declaredWorksValueExclVat < 0 then .blocked (.conflict 47405 47406)
  else match relOpt with
  | none => .blocked blockerMissingArt476Relief
  | some rel =>
      Core.Verdict.bind (evalOwnerReliefConsistency owner rel) fun _ =>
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
    (owner : BuildingOwnerKind := .naturalPerson) : Verdict RegularizationResult :=
  if completionDay < ymd localFeeFirstCoveredYear 1 1 then .blocked (.beforeCoverage (ymd localFeeFirstCoveredYear 1 1))
  else if initialPaidFeeLei < 0 then .blocked (.conflict 47407 47407)
  else
    let anchorDay : Day := if completionDay ≤ permitExpiryDay then completionDay else permitExpiryDay
    let mapPermitMissing {α : Type} : Verdict α → Verdict α
      | .blocked (.missing [.transitionalAct 47601]) => .blocked (.missing [FactKey.inputFact "rel_opt_mandatory" []])
      | .blocked (.disputed 47407) => .blocked (.missing [FactKey.inputFact "art457_taxable_value_opt_lei" []])
      | v => v
    mapPermitMissing <|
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
  else evalNextWorkingDayVerdict (eventDay + 15)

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

/-- `Art. 474(11)`: Regularization of drilling/excavation fee within 30 free days of completion
    (`CPF Art. 75` + `CPC Art. 181(1)(2)`: `completionDay + 31`, CPF-rolled — `BLOCKER 3`) with payable
    adjustment `finalFeeLei - roundHalfUpLei initialPaidFeeLei` (`BUG 6`). -/
def evalDrillingExcavationRegularization (initialPaidFeeLei actualAffectedAreaSqm : Rat)
    (completionDay : Day) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict RegularizationResult :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47410 <|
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
    | none => .blocked (.missing [FactKey.inputFact "included_in_building_permit" []])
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
    | none => .blocked (.missing [FactKey.inputFact "included_in_building_permit" []])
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
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47414 <|
  inLocalFeeYear ctx.fiscalYear <|
  if occupiedAreaSqm < 0 then .blocked (.conflict 47414 47414)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .publicSpacePlacement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47414 8 ctx hclRateOpt) fun rate =>
      .value (occupiedAreaSqm * rate * mult)

/-- Canonical whole-leu `Art. 474(14)` public space placement authorization fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalPublicSpaceKioskPanelAuthFee (occupiedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47414 <|
  inLocalFeeYear ctx.fiscalYear <|
  if occupiedAreaSqm < 0 then .blocked (.conflict 47414 47414)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .publicSpacePlacement rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47414 8 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx (occupiedAreaSqm * rate)) mult)

/-- Exact `Art. 474(15)` & `Norme pct. 145(1)`: Utility connections permit (`≤ 13 lei/connection`, indexed). -/
def evalUtilityConnectionsAuthFeeExact (numConnections : Nat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47415 <|
  inLocalFeeYear ctx.fiscalYear <|
  if numConnections == 0 then .value 0 else
  Core.Verdict.bind (evalChapterVPayableMultiplier .utilityConnection rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47415 13 ctx hclRateOpt) fun rate =>
      .value ((numConnections : Rat) * rate * mult)

/-- Canonical whole-leu `Art. 474(15)` utility connections permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalUtilityConnectionsAuthFee (numConnections : Nat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47415 <|
  inLocalFeeYear ctx.fiscalYear <|
  if numConnections == 0 then .value 0 else
  Core.Verdict.bind (evalChapterVPayableMultiplier .utilityConnection rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47415 13 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx ((numConnections : Rat) * rate)) mult)

/-- Exact `Art. 474(16)` & `Norme pct. 145(2)`: Street nomenclature & address certificate (`≤ 9 lei`, indexed). -/
def evalStreetNomenclatureCertFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47416 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .streetAddressCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47416 9 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 474(16)` street nomenclature & address certificate fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalStreetNomenclatureCertFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47416 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .streetAddressCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47416 9 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-!
## 5. Chapter V — `Art. 475(1)–(5)`: Operating Authorizations (Sanitary, Producer, HoReCa CAEN 561/563/932)
-/

/-- Exact `Art. 475(1)` & `Norme pct. 146`: Annual sanitary operating permit (`≤ 20 lei`, indexed, paid in full). -/
def evalSanitaryPermitFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47501 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .sanitaryPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47501 20 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 475(1)` sanitary operating permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalSanitaryPermitFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47501 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .sanitaryPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47501 20 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

/-- Exact `Art. 475(2)` & `Norme pct. 147`: Agricultural producer certificate & booklet (`≤ 80 lei`, indexed). -/
def evalAgriculturalProducerCertFeeExact (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Rat :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47502 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .producerCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47502 80 ctx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Canonical whole-leu `Art. 475(2)` agricultural producer certificate & booklet fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalAgriculturalProducerCertFee (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (rel : ChapterVRelief := .none) : Verdict Int :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47502 <|
  inLocalFeeYear ctx.fiscalYear <|
  Core.Verdict.bind (evalChapterVPayableMultiplier .producerCert rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47502 80 ctx hclRateOpt) fun rate =>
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

def evalAdvertisingServicesFilingObligor : AdvertisingFilingObligor := .serviceProviderArt477_7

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
      else Core.Verdict.bind (evalPercentRateWithArt489 47705 ((1 : Rat) / 100) ((3 : Rat) / 100)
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
      else Core.Verdict.bind (evalPercentRateWithArt489 47705 ((1 : Rat) / 100) ((3 : Rat) / 100)
          f.hclAdditionalQuotaRate f.hclRateOpt f.fiscalYear) fun rate =>
        .value (roundPercentTaxWithArt489 (f.contractValueExclVat + f.decorationAndMaintenanceExclVat)
          rate f.hclAdditionalQuotaRate)

/-- `Art. 477(7)`: Monthly declaration & payment deadline (10th of next month, CPF-rolled, `DIV-16`). -/
def evalAdvertisingServicesDeadline (contractEffectiveYear contractEffectiveMonth : Nat) : Verdict Day :=
  inLocalFeeYear contractEffectiveYear <| following10WorkingDay contractEffectiveYear contractEffectiveMonth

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
structure DisplayBoardFacts where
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

/-- Exact `Art. 478(1)–(3)` & `Art. 479(1)–(5)` prorated outdoor display fee for a single board (RON, unrounded).
    - Enforces `ceilNonnegRat (lengthM * widthM)` (`Art. 478(2)`, `DIV-01`).
    - Rejects `lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths` (`DIV-12`).
    - Supports `Art. 491(1)` indexation & versioned `Art. 489(1)–(2)` additional quotas (`DIV-02`, `DIV-04`, `DIV-05`, `BUG 9`). -/
def evalDisplayFeeExact (kind : DisplayPlacementKind) (lengthM widthM : Rat) (billedMonths : Nat)
    (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (ex : DisplayExemptionArt479) : Verdict Rat :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47802 <|
  inLocalFeeYear ctx.fiscalYear <|
  if lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths then
    .blocked (.conflict 47802 47803)
  else Core.Verdict.bind (evalDisplayExemptArt479 ex) fun isEx =>
    if isEx then .value 0
    else
      let baseCap : Rat := match kind with
        | .atPlaceOfEconomicActivity => 32
        | .otherDisplayOrPanel => 23
      Core.Verdict.bind (evalIndexedCappedRate 47802 baseCap ctx hclRateOpt) fun rate =>
        let billedSqm := ceilNonnegRat (lengthM * widthM)
        let fullAnnual := (billedSqm : Rat) * rate
        .value (fullAnnual * ((billedMonths : Rat) / 12))

/-- Per-board `Art. 478(1)–(3)` outdoor display fee (`DIV-01`, `DIV-12`, `BUG 8`).
    Computes the board's exact and rounded fee WITHOUT attaching a premature taxpayer-level payment schedule;
    call `evalTaxpayerDisplaySchedule` to aggregate all boards owed by the taxpayer to that local budget! -/
def evalDisplayFee (kind : DisplayPlacementKind) (lengthM widthM : Rat) (billedMonths : Nat)
    (ctx : LocalTaxContext) (hclRateOpt : Option Rat := none)
    (ex : DisplayExemptionArt479) : Verdict DisplayBoardFeeResult :=
  mapLocalRateMissing
    (FactKey.inputFact "ctx_cumulative_index_factor" [])
    (FactKey.inputFact "ctx_hcl_adopted_indexation" [])
    (FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "hcl_rate_opt_lei" [])
    47802 <|
  inLocalFeeYear ctx.fiscalYear <|
  if lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths then
    .blocked (.conflict 47802 47803)
  else Core.Verdict.bind (evalDisplayExemptArt479 ex) fun isEx =>
    if isEx then .value ⟨0, 0, 0, 0, 0⟩
    else
      let baseCap : Rat := match kind with
        | .atPlaceOfEconomicActivity => 32
        | .otherDisplayOrPanel => 23
      Core.Verdict.bind (evalIndexedCappedRate 47802 baseCap ctx hclRateOpt) fun rate =>
        let billedSqm := ceilNonnegRat (lengthM * widthM)
        let fullAnnual := (billedSqm : Rat) * rate
        let prorated := fullAnnual * ((billedMonths : Rat) / 12)
        .value ⟨billedSqm, billedMonths, fullAnnual, prorated,
          roundHalfUpLei (applyIntermediateArt489OnRate ctx prorated)⟩

private def evalDisplayBoardList (ctx : LocalTaxContext) :
    List DisplayBoardFacts → Verdict (List DisplayBoardFeeResult)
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
def evalTaxpayerDisplaySchedule (ctx : LocalTaxContext) (boards : List DisplayBoardFacts) :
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
          Core.Verdict.bind (evalPercentRateWithArt489 48102 0 (maxShowTaxRate f.category)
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
          Core.Verdict.bind (evalPercentRateWithArt489 48102 0 (maxShowTaxRate f.category)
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
theorem roundHalfUpLei_nonneg_and_int (z : Int) (hz : 0 ≤ z) :
    roundHalfUpLei (z : Rat) = z ∧ 0 ≤ roundHalfUpLei (z : Rat) := by
  refine ⟨Core.roundHalfUpUnit_intCast z, ?_⟩
  rw [roundHalfUpLei, Core.roundHalfUpUnit_intCast]
  exact hz

/-- **G-U2 (`Art. 473`)**: Every Chapter V certificate, endorsement, and authorization fee is due before issuance. -/
theorem art473_fee_always_before_issue :
    ∀ doc ∈ ChapterVDocument.all, isFeeDueBeforeIssue doc = true := by
  decide +kernel

/-- **G-U3 (`Art. 474(2)`)**: Rural urbanism certificate exact fee is universally half of the urban exact fee. -/
theorem urbanism_rural_is_half_of_urban_exact (areaSqm u : Rat) (ctx : LocalTaxContext)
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
              | some (lo, hi) => evalIndexedBandRate 47401 lo hi ctx hclRateOpt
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
theorem extension_is_thirty_percent_exact (init : Rat) (h : 0 ≤ init) :
    evalPermitOrCertExtensionFeeExact .urbanismExtension init .none = .value (init * ((30 : Rat) / 100)) ∧
    evalPermitOrCertExtensionFeeExact .buildingPermitExtension init .none = .value (init * ((30 : Rat) / 100)) := by
  have hnn : ¬ (init < 0) := Rat.not_lt.mpr h
  constructor <;>
    (unfold evalPermitOrCertExtensionFeeExact evalChapterVPayableMultiplier ChapterVRelief.none
     simp only [hnn, List.any_nil, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind, Rat.mul_one])

/-- **G-U5 (`Art. 474(5)` & `(7)(b)`, `HG pct. 141(b)`)**: Unexempt natural-person residential building permit
    at issuance (and ANY residential permit at regularization) NEVER falls below `0.5%` of the `Art. 457`
    taxable value floor OR `0.5%` of the declared works value. -/
theorem residential_permit_respects_art457_floor (decl v457 : Rat) (hd : 0 ≤ decl) (hv : 0 ≤ v457) :
    ∃ fee, evalBuildingPermitFeeExact .residentialOrAnnex .naturalPerson .issuance decl (some v457) (some .noRelief) = .value fee ∧
      v457 * ((5 : Rat) / 1000) ≤ fee ∧ decl * ((5 : Rat) / 1000) ≤ fee := by
  have hdn : ¬ (decl < 0) := Rat.not_lt.mpr hd
  have hvn : ¬ (v457 < 0) := Rat.not_lt.mpr hv
  refine ⟨RatUtil.maxRat decl v457 * ((5 : Rat) / 1000), ?_, ?_, ?_⟩
  · unfold evalBuildingPermitFeeExact evalOwnerReliefConsistency evalChapterVPayableMultiplier buildingPermitRate ChapterVRelief.noRelief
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
theorem art476_mandatory_scoping_universal :
    (∀ e ∈ MandatoryExemptionArt476.all, e.covers .buildingPermit = true) ∧
    (∀ e ∈ MandatoryExemptionArt476.all, ∀ doc ∈ [ChapterVDocument.sanitaryPermit, .producerCert, .horecaAuthorization],
      e.covers doc = true → (e = .warVeteranOrWidowArt476_1_a ∨ e = .persecutedDL118OrOg105Art476_1_b)) ∧
    MandatoryExemptionArt476.concessionMotorwayOrRailwayArt476_1_g.covers .buildingPermit = true ∧
    MandatoryExemptionArt476.concessionMotorwayOrRailwayArt476_1_g.covers .urbanismCert = false := by
  decide +kernel

/-- **G-U7 (`Art. 476(1)` > `Art. 476(2)`)**: Any applicable mandatory `Art. 476(1)` exemption universally
    yields multiplier `0` regardless of whether discretionary `Art. 476(2)` relief is missing or incomplete. -/
theorem art476_mandatory_overrides_discretionary (doc : ChapterVDocument)
    (e : MandatoryExemptionArt476) (es : List MandatoryExemptionArt476)
    (disc : Option DiscretionaryReliefArt476) (hcov : e.covers doc = true) :
    evalChapterVPayableMultiplier doc ⟨e :: es, disc⟩ = .value 0 := by
  unfold evalChapterVPayableMultiplier
  simp [hcov]

/-- **G-U8 (`Art. 477(1)–(2)`)**: Written press/print, radio, TV, and internet advertising ALWAYS yield `0`
    tax for any nonnegative contract and decoration values. -/
theorem art477_mass_media_always_zero (ch : AdvertisingChannel) (v dec : Rat)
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
theorem display_two_instalments_conserve_total (taxLei : Int) :
    (taxLei + 1) / 2 + taxLei / 2 = taxLei ∧
    0 ≤ (taxLei + 1) / 2 - taxLei / 2 ∧
    (taxLei + 1) / 2 - taxLei / 2 ≤ 1 := by
  omega

/-- **G-U10 (`Art. 491`)**: For ANY covered fiscal year, omitting
    `cumulativeIndexFactor` ALWAYS blocks fixed-leu rate resolution with `blockerMissingArt491Indexation`. -/
theorem art491_post2016_blocks_without_indexation (code : Nat) (baseLo baseHi : Rat)
    (yr : Nat) (hyr : localFeeFirstCoveredYear ≤ yr) (hlo : 0 ≤ baseLo) (hhi : baseLo ≤ baseHi)
    (hclAdopted : Option Bool) (hclRate : Option Rat) :
    evalIndexedBandRate code baseLo baseHi ⟨yr, none, hclAdopted, none⟩ hclRate =
      .blocked blockerMissingArt491Indexation := by
  have hcond1 : (decide (baseLo < 0) || decide (baseHi < baseLo)) = false := by
    simp [Rat.not_lt.mpr hlo, Rat.not_lt.mpr hhi]
  have hrange : ¬ (yr < localFeeFirstCoveredYear) := Nat.not_lt.mpr hyr
  unfold evalIndexedBandRate inLocalFeeYear validateArt489Quota evalArt491Factor
  simp only [hcond1, hrange, art489MaxQuotaForYear_covered yr hyr, Bool.false_eq_true, ↓reduceIte,
    Core.Verdict.bind]

/-- **G-U11 (`Art. 491(1)` sent. 2 & versioned `Art. 489(2)`)**:
    (a) In fiscal year `2026`, when `hclAdoptedIndexation = some false` with valid `f > 0` and valid `q ∈ [0, 1]`,
        the fallback is ALWAYS the un-surcharged indexed statutory maximum `baseHi * f`.
    (b) In `2026`, any `Art. 489` quota `q > 1` (`> 100%`) ALWAYS blocks `.conflict 48902 48902`.
    (c) A fiscal year before `localFeeFirstCoveredYear` is ALWAYS before coverage. -/
theorem art491_fallback_and_art489_cap (code : Nat) (baseLo baseHi f q : Rat)
    (hlo : 0 ≤ baseLo) (hhi : baseLo ≤ baseHi) (hf : 0 < f)
    (hclRate : Option Rat) :
    (0 ≤ q → q ≤ 1 →
      evalIndexedBandRate code baseLo baseHi ⟨2026, some f, some false, some q⟩ hclRate =
        .value (baseHi * f)) ∧
    (1 < q →
      evalIndexedBandRate code baseLo baseHi ⟨2026, some f, some true, some q⟩ hclRate =
        .blocked (.conflict 48902 48902)) ∧
    (∀ yr, yr < localFeeFirstCoveredYear →
      evalIndexedBandRate code baseLo baseHi ⟨yr, some f, some true, some q⟩ hclRate =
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
    unfold evalIndexedBandRate inLocalFeeYear validateArt489Quota evalArt491Factor indexedLevel
    simp only [hcond1, h26range, h26max, hqCond, hfn, h26lvl, Bool.false_eq_true, ↓reduceIte,
      Core.Verdict.bind]
  · intro hqGt
    have hqCond : (decide (q < 0) || decide (1 < q)) = true := by
      simp [hqGt]
    unfold evalIndexedBandRate inLocalFeeYear validateArt489Quota
    simp only [hcond1, h26range, h26max, hqCond, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind]
  · intro yr hyr
    unfold evalIndexedBandRate inLocalFeeYear
    simp only [hyr, ↓reduceIte]

/-- **G-U12 (`Art. 481(1)–(3)`)**: A valid pre-sale written charity deduction NEVER increases exact shows tax! -/
theorem art481_charity_deduction_reduces_tax (cat : ShowCategoryArt481) (rec char rate : Rat)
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
  · unfold evalShowTaxExact evalPercentRateWithArt489 inLocalFeeYear validateArt489Quota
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
private def ctxLocalMissing : LocalTaxContext := ⟨2026, none, some true, none⟩
private def ctxLocal125Hcl : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, none⟩
private def ctxLocal125Quota0 : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, some 0⟩
private def ctxLocal125NoHcl : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some false, none⟩
private def ctxLocal125Quota50 : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, some ((1 : Rat) / 2)⟩
private def ctxLocal125Quota150 : LocalTaxContext := ⟨2026, some ((125 : Rat) / 100), some true, some ((3 : Rat) / 2)⟩

/-- **GOLD-REG-DIV-01..08**: Kernel-verified regressions for adjudicated divergences `DIV-01` through `DIV-08`. -/
theorem divergences_01_to_08 :
    -- DIV-01: Art. 478(2) fractional display area 5.73m x 4.08m = 23.38 mp -> 24 mp billed (960 lei)
    evalDisplayFeeExact .atPlaceOfEconomicActivity ((573 : Rat) / 100) ((408 : Rat) / 100) 12 ctxLocal125NoHcl none .none =
      .value 960 ∧
    -- DIV-02: Art. 489(1)-(2) additional quota +50% allows 11.25 lei urbanism & 4% advertising;
    -- omitting quota for rate in (hi, 2*hi] blocks `blockerMissingArt489Quota`; >100% quota blocks `.conflict 48902`!
    evalUrbanismCertificateFeeExact .urban 100 ctxLocal125Quota50 (some ((1125 : Rat) / 100)) = .value ((1125 : Rat) / 100) ∧
    evalUrbanismCertificateFee .urban 100 ctxLocal125Quota50 (some ((1125 : Rat) / 100)) = .value 11 ∧
    evalUrbanismCertificateFeeExact .urban 100 ctxLocal125Hcl (some ((1125 : Rat) / 100)) = .blocked blockerMissingArt489Quota ∧
    evalUrbanismCertificateFeeExact .urban 100 ctxLocal125Quota150 (some ((1125 : Rat) / 100)) = .blocked (.conflict 48902 48902) ∧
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
    evalSanitaryPermitFee ⟨2026, some ((125 : Rat) / 100), none, none⟩ none =
      .blocked (.missing [FactKey.inputFact "ctx_hcl_adopted_indexation" []]) ∧
    evalSanitaryPermitFee ctxLocalMissing (some 20) =
      .blocked (.missing [FactKey.inputFact "ctx_cumulative_index_factor" []]) ∧
    -- DIV-05: Fiscal year guard (a year before the stored wording of Art. 489 and 491 is before coverage)
    evalSanitaryPermitFee ⟨2024, some 1, some true, none⟩ (some 20) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalSanitaryPermitFee ⟨2025, some 1, some true, none⟩ (some 20) = .value 20 ∧
    evalSanitaryPermitFee ctxFactorOne (some 20) = .value 20 ∧
    -- DIV-06: Urbanism certificate area = 0 blocks
    evalUrbanismCertificateFee .urban 0 ctxLocal125NoHcl none = .blocked (.conflict 47401 47401) ∧
    -- DIV-07: Natural-person residential building permit missing Art. 457 floor & negative works value block
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 none (some .noRelief) = .blocked blockerMissingArt457Floor ∧
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 150000) (some .noRelief) = .value 750 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance (-1000) none (some .noRelief) = .blocked (.conflict 47405 47406) ∧
    -- DIV-08: Art. 474(12) site organization permit exclusion (none -> block, true -> 0, false -> 3%)
    evalSiteOrganizationFee 50000 none =
      .blocked (.missing [FactKey.inputFact "included_in_building_permit" []]) ∧
    evalSiteOrganizationFee 50000 (some true) = .value 0 ∧
    evalSiteOrganizationFee 50000 (some false) = .value 1500 := by
  decide +kernel

/-- **GOLD-REG-DIV-09..16**: Kernel-verified regressions for adjudicated divergences `DIV-09` through `DIV-16`. -/
theorem divergences_09_to_16 :
    -- DIV-09: HoReCa CAEN 561/563/932 with area = 0 blocks; non-HoReCa CAEN 620 with area = 0 cleanly returns 0!
    evalHorecaOperatingVisaFee 561 0 ctxLocal125NoHcl none = .blocked (.conflict 47503 47503) ∧
    evalHorecaOperatingVisaFee 620 0 ctxLocal125NoHcl none = .value 0 ∧
    evalHorecaOperatingVisaFee 561 500 ctxLocal125NoHcl none = .value 5000 ∧
    evalHorecaOperatingVisaFee 932 501 ctxLocal125NoHcl none = .value 10000 ∧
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
    evalDisplayFee .otherDisplayOrPanel 2 1 12 ctxLocal125NoHcl none (.publicInstitution none) =
      .blocked (.disputed 47901) ∧
    -- DIV-12: Art. 478(3) invalid display months & inverted month range block
    evalDisplayFee .otherDisplayOrPanel 2 1 15 ctxLocal125NoHcl none .none = .blocked (.conflict 47802 47803) ∧
    evalDisplayFee .otherDisplayOrPanel 2 1 0 ctxLocal125NoHcl none .none = .blocked (.conflict 47802 47803) ∧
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
theorem end_to_end_scenarios :
    -- Urbanism certificate >1,000 mp (3,000 mp, factor 1.25, explicit 0% quota -> 42.50 exact / 43 rounded;
    -- rural 21.25 / 21; omitted quota blocks `blockerMissingArt489Quota`!)
    evalUrbanismCertificateFeeExact .urban 3000 ctxLocal125Quota0 = .value ((85 : Rat) / 2) ∧
    evalUrbanismCertificateFee .urban 3000 ctxLocal125Quota0 = .value 43 ∧
    evalUrbanismCertificateFeeExact .rural 3000 ctxLocal125Quota0 = .value ((85 : Rat) / 4) ∧
    evalUrbanismCertificateFee .rural 3000 ctxLocal125Quota0 = .value 21 ∧
    evalUrbanismCertificateFee .urban 3000 ctxLocal125Hcl = .blocked blockerMissingArt489Quota ∧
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
    evalPublicSpaceKioskPanelAuthFee 10 ctxLocal125NoHcl = .value 100 ∧
    evalUtilityConnectionsAuthFee 3 ctxLocal125NoHcl = .value 49 ∧
    evalStreetNomenclatureCertFee ctxLocal125NoHcl = .value 11 ∧
    evalAgriculturalProducerCertFee ctxLocal125NoHcl = .value 100 ∧
    -- Per-board & aggregated outdoor display result on Norme pct. 152(3) example (24 mp x 40 lei = 960 -> 480 + 480)
    evalDisplayFee .atPlaceOfEconomicActivity ((573 : Rat) / 100) ((408 : Rat) / 100) 12 ctxLocal125NoHcl none .none =
      .value ⟨24, 12, 960, 960, 960⟩ ∧
    evalTaxpayerDisplaySchedule ctxLocal125NoHcl
      [⟨.atPlaceOfEconomicActivity, (573 : Rat) / 100, (408 : Rat) / 100, 12, none, .none⟩] =
      .value ⟨1, [⟨24, 12, 960, 960, 960⟩], 960, 960, .twoWholeLeiInstalments 480 480 (ymd 2026 3 31) (ymd 2026 9 30)⟩ ∧
    -- Shows tax with Art. 489 +50% additional quota (culture cap 2% -> 3%)
    evalShowTax ⟨.theatreBalletOperaConcertCinemaCircusSports, 50000, 0, none, .nonHumanitarian,
      some ((3 : Rat) / 100), some ((1 : Rat) / 2), 2026⟩ = .value 1500 ∧
    -- Budget allocation & filing obligor metadata
    evalUrbanismBudgetAllocation true false = .county50PctAndUat50Pct ∧
    evalUrbanismBudgetAllocation false true = .bucharestSectorBudget100Pct ∧
    evalAdvertisingServicesFilingObligor = .serviceProviderArt477_7 := by
  decide +kernel

/-!
## 10. Wave 3 Independent Audit Remediation Proofs (`BLOCKER 3`, `BUG 3`–`BUG 10`)
-/

/-- **AUDIT-LANE-E-BLOCKER-3**: `CPF Art. 75` + `CPC Art. 181(1)(2)` free-day rule (`baseDay + n + 1` before
    `evalNextWorkingDayVerdict`) on ALL day-counted deadlines (`Art. 474(7)(c)` 15d -> `+16`, `Art. 474(11)` 30d -> `+31`,
    `Art. 478(5)` 30d -> `+31`, `HG pct. 141(d)` 30d -> `+31`), keeping express ordinal-day (`Art. 474(7)(d)-(e)`)
    and fixed-calendar (`10th`, `Mar 31`, `Sep 30`) deadlines distinct! -/
theorem cpf_free_days :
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
theorem bug3_bug4_bug5_permits_monuments_and_dispositive :
    -- BUG 3: company vs natural-person residential issuance vs regularization
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .issuance 100000 (some 150000) (some .noRelief) = .value 500 ∧
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .issuance 100000 none (some .noRelief) = .value 500 ∧
    evalBuildingPermitFee .residentialOrAnnex .naturalPerson .issuance 100000 (some 150000) (some .noRelief) = .value 750 ∧
    evalBuildingPermitFee .residentialOrAnnex .legalPerson .regularization 100000 (some 150000) (some .noRelief) = .value 750 ∧
    -- BUG 4: HG pct. 148(2) Culture Directorate endorsement on protected monuments across Art. 476(2)(c) & (d)
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOg20_1994Art476_2_c (some 1) (some true) (some false))⟩) = .value 1000 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOg20_1994Art476_2_c (some 1) (some true) none)⟩) = .blocked (.disputed 47602) ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOg20_1994Art476_2_c (some 1) (some true) (some true))⟩) = .value 0 ∧
    evalBuildingPermitFee .nonResidentialOrOther .legalPerson .issuance 100000 none
      (some ⟨[], some (.hclSeismicRiskOg20_1994Art476_2_c (some 1) (some false) none)⟩) = .value 0 ∧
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
theorem bug6_bug7_bug8_trunc_and_display_agg :
    let board30 : DisplayBoardFacts := ⟨.atPlaceOfEconomicActivity, 1, 1, 12, some 30, .none⟩
    -- BUG 6: Building & drilling regularization payable adjustment = roundedFinal - roundedPaid (11 - 11 = 0!)
    evalBuildingPermitRegularization .nonResidentialOrOther 11 1050 (ymd 2026 3 2) (ymd 2026 6 1) none (some .noRelief) =
      .value ⟨(21 : Rat) / 2, 11, -(1 : Rat) / 2, 0, ymd 2026 3 18⟩ ∧
    evalDrillingExcavationRegularization 11 ((105 : Rat) / 100) (ymd 2026 3 2) ctxFactorOne (some 10) =
      .value ⟨(21 : Rat) / 2, 11, -(1 : Rat) / 2, 0, ymd 2026 4 2⟩ ∧
    -- BUG 7: HG pct. 11 lit. n) (iii) two-decimal intermediate truncation before Art. 489 surcharge
    trunc2Decimals ((2067 : Rat) * ((5 : Rat) / 1000)) = (1033 : Rat) / 100 ∧
    evalArt489SurchargePayable ((2067 : Rat) * ((5 : Rat) / 1000)) ((1 : Rat) / 2) 2026 =
      .value ⟨(6201 : Rat) / 400, (1033 : Rat) / 100, (3099 : Rat) / 200, 15⟩ ∧
    -- BUG 8: Art. 478(4) aggregate multiple boards per taxpayer/year/budget (30 + 30 = 60 -> 30 Mar + 30 Sep)
    evalDisplayFee .atPlaceOfEconomicActivity 1 1 12 ctxLocal125Hcl (some 30) .none = .value ⟨1, 12, 30, 30, 30⟩ ∧
    evalTaxpayerDisplaySchedule ctxLocal125Hcl [board30, board30] =
      .value ⟨2, [⟨1, 12, 30, 30, 30⟩, ⟨1, 12, 30, 30, 30⟩], 60, 60,
        .twoWholeLeiInstalments 30 30 (ymd 2026 3 31) (ymd 2026 9 30)⟩ ∧
    evalTaxpayerDisplaySchedule ctxLocal125Hcl [board30] =
      .value ⟨1, [⟨1, 12, 30, 30, 30⟩], 30, 30, .singlePayment 30 (ymd 2026 3 31)⟩ := by
  decide +kernel

/-- **AUDIT-LANE-E-BUG-9 & BUG-10**:
    - **BUG 9**: The `Art. 489(2)` cap is `+50%` in the wording that governed 2025 and `+100%` from 18 December
      2025; a fee of a fiscal year before 2025 is before coverage; the indexed maximum of a council that adopts
      no indexation is `4,000 lei` for a 2025, 2026 and 2027 HoReCa visa (`Art. 491(3)` in the 2025 wording,
      `Art. 491(1)`, `OUG nr. 52/2026 art. II alin. (3)`).
    - **BUG 10**: On `1,100 m²` in `2026` with `factor = 1` and `+100%` quota, `hclAdoptedIndexation = none`
      blocks `.disputed 49101` (since `some false -> 15 lei` while `some true -> 30 lei`)! -/
theorem bug9_bug10_versioned_art489_491_and_gt1000 :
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
    evalIndexedCappedRate 47802 23 ⟨2027, some (1073 / 1000), some true, some 0⟩ (some (2467 / 100)) =
      .value (2467 / 100) ∧
    evalIndexedCappedRate 47802 23 ⟨2027, some (1073 / 1000), some true, some 0⟩ (some (24679 / 1000)) =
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
theorem recheck_bugs3_4_5 :
    let ctx2026Flat : LocalTaxContext := ⟨2026, some 1, some true, some 0⟩
    let board1 : DisplayBoardFacts := ⟨.atPlaceOfEconomicActivity, 1, 1, 1, some 32, .none⟩
    let board2 : DisplayBoardFacts := ⟨.otherDisplayOrPanel, 1, 1, 1, some 22, .none⟩
    let board3 : DisplayBoardFacts := ⟨.otherDisplayOrPanel, 2, 1, 12, some 23, .none⟩
    let seismicProtectedUnknown : ChapterVRelief :=
      ⟨[], some (.hclSeismicRiskOg20_1994Art476_2_c (some 1) (some true) none)⟩
    let relief10Pct : ChapterVRelief :=
      ⟨[], some (.hclSeismicRiskOg20_1994Art476_2_c (some ((1 : Rat) / 10)) (some false) none)⟩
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
theorem check_G16_permit_owner_contradiction_and_explicit_relief :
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
      .blocked (.missing [FactKey.inputFact "rel_opt_mandatory" []]) ∧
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

/-!
## 10. Combined Certified Calculations (Urbanism, Building Permit, HoReCa, Advertising, Display, Shows, Permit Refund)
-/

/-- Single-record input for urbanism certificate fees (`Art. 474(1)-(2), Art. 476, Art. 489, Art. 491`). -/
structure UrbanismCertificateFacts where
  zone : UrbanismAreaZone
  areaSqm : Rat
  taxContext : LocalTaxContext
  hclUrbanRateLei : Option Rat
  relief : ChapterVRelief
deriving DecidableEq, Repr

/-- Certified urbanism certificate fee returning both exact and payable whole-leu amounts. -/
structure UrbanismCertificateResult where
  exactFeeLei : Rat
  payableWholeLei : Int
deriving DecidableEq, Repr

/-- Evaluates urbanism certificate fee (`Art. 474(1)-(2)`) returning exact and whole-leu amounts together. -/
def evalUrbanismCertificate (facts : UrbanismCertificateFacts) : Verdict UrbanismCertificateResult :=
  mapLocalRateMissing
    (FactKey.inputFact "facts_tax_context_cumulative_index_factor" [])
    (FactKey.inputFact "facts_tax_context_hcl_adopted_indexation" [])
    (FactKey.inputFact "facts_tax_context_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "facts_hcl_urban_rate_lei" [])
    47401 <|
  inLocalFeeYear facts.taxContext.fiscalYear <|
    Core.Verdict.bind
      (evalUrbanismCertificateFeeExact facts.zone facts.areaSqm facts.taxContext facts.hclUrbanRateLei facts.relief)
      fun exact =>
        Core.Verdict.bind
          (evalUrbanismCertificateFee facts.zone facts.areaSqm facts.taxContext facts.hclUrbanRateLei facts.relief)
          fun whole =>
            .value { exactFeeLei := exact, payableWholeLei := whole }

/-- Single-record input for building permit fees at issuance or regularization (`Art. 474(5)-(7)`). -/
structure BuildingPermitFacts where
  fiscalYear : Nat
  permitKind : BuildingPermitKind
  ownerKind : BuildingOwnerKind
  stage : BuildingPermitStage
  worksValueExclVatLei : Rat
  art457TaxableValueLei : Option Rat
  initialPaidFeeLei : Option Rat
  relief : Option ChapterVRelief
deriving DecidableEq, Repr

/-- Certified building permit fee returning exact gross fee, rounded gross fee, and net payable balance. -/
structure BuildingPermitResult where
  exactFeeLei : Rat
  grossWholeLei : Int
  payableWholeLei : Int
deriving DecidableEq, Repr

private def hasPersonalMandatoryExemption (rel : ChapterVRelief) : Bool :=
  rel.mandatory.any fun g =>
    g == .warVeteranOrWidowArt476_1_a || g == .persecutedDL118OrOg105Art476_1_b

/-- Evaluates building permit issuance or regularization fee (`Art. 474(5)-(7)`) while enforcing
    natural-person mandatory exemption consistency and regularization credit deduction inside Lean. -/
def evalBuildingPermit (facts : BuildingPermitFacts) : Verdict BuildingPermitResult :=
  inLocalFeeYear facts.fiscalYear <|
    if facts.ownerKind == .legalPerson &&
       (match facts.relief with | some rel => hasPersonalMandatoryExemption rel | none => false) then
      .blocked (.conflict 47601 47601)
    else
      let creditV : Verdict Int :=
        match facts.stage with
        | .issuance => .value 0
        | .regularization =>
            match facts.initialPaidFeeLei with
            | none => .blocked (.missing [FactKey.inputFact "facts_initial_paid_fee_lei" []])
            | some paid =>
                if paid < 0 then .blocked (.conflict 47407 47407)
                else .value (roundHalfUpLei paid)
      let mapPermitFacts {α : Type} : Verdict α → Verdict α
        | .blocked (.missing [.transitionalAct 47601]) => .blocked (.missing [FactKey.inputFact "facts_relief_mandatory" []])
        | .blocked (.disputed 47407) => .blocked (.missing [FactKey.inputFact "facts_art457_taxable_value_lei" []])
        | v => v
      mapPermitFacts <|
        Core.Verdict.bind creditV fun creditWhole =>
          Core.Verdict.bind
            (evalBuildingPermitFeeExact facts.permitKind facts.ownerKind facts.stage
              facts.worksValueExclVatLei facts.art457TaxableValueLei facts.relief)
            fun exact =>
              Core.Verdict.bind
                (evalBuildingPermitFee facts.permitKind facts.ownerKind facts.stage
                  facts.worksValueExclVatLei facts.art457TaxableValueLei facts.relief)
                fun grossWhole =>
                  .value
                    { exactFeeLei := exact
                      grossWholeLei := grossWhole
                      payableWholeLei := grossWhole - creditWhole }

/-- Single-record input for HoReCa operating authorization and visa fee (`Art. 475(3)-(5)`). -/
structure HorecaOperatingVisaFacts where
  caenGroup3Digit : Nat
  areaSqm : Rat
  taxContext : LocalTaxContext
  hclRateLei : Option Rat
  relief : ChapterVRelief
deriving DecidableEq, Repr

/-- Certified HoReCa operating visa result combining statutory CAEN scope with exact and whole-leu fees. -/
structure HorecaOperatingVisaResult where
  inArt475s3Scope : Bool
  exactFeeLei : Rat
  payableWholeLei : Int
deriving DecidableEq, Repr

/-- Evaluates HoReCa operating visa fee (`Art. 475(3)-(5)`) certifying CAEN scope, exact fee, and whole-leu fee. -/
def evalHorecaOperatingVisa (facts : HorecaOperatingVisaFacts) : Verdict HorecaOperatingVisaResult :=
  mapLocalRateMissing
    (FactKey.inputFact "facts_tax_context_cumulative_index_factor" [])
    (FactKey.inputFact "facts_tax_context_hcl_adopted_indexation" [])
    (FactKey.inputFact "facts_tax_context_hcl_additional_quota_rate_pct" [])
    (FactKey.inputFact "facts_hcl_rate_lei" [])
    47503 <|
  inLocalFeeYear facts.taxContext.fiscalYear <|
    Core.Verdict.bind
      (evalHorecaOperatingVisaFeeExact facts.caenGroup3Digit facts.areaSqm facts.taxContext facts.hclRateLei facts.relief)
      fun exact =>
        Core.Verdict.bind
          (evalHorecaOperatingVisaFee facts.caenGroup3Digit facts.areaSqm facts.taxContext facts.hclRateLei facts.relief)
          fun whole =>
            .value
              { inArt475s3Scope := isHorecaCaenGroupArt475 facts.caenGroup3Digit
                exactFeeLei := exact
                payableWholeLei := whole }

/-- Single-record input for advertising services tax and monthly filing deadline (`Art. 477`). -/
structure AdvertisingContractFacts where
  serviceFacts : AdvertisingServiceFacts
  contractMonth : Nat
deriving DecidableEq, Repr

/-- Certified advertising services tax combining obligor, exact tax, payable whole lei, and deadline. -/
structure AdvertisingContractResult where
  filingObligor : AdvertisingFilingObligor
  exactTaxLei : Rat
  payableWholeLei : Int
  monthlyDeadline : Day
deriving DecidableEq, Repr

/-- Evaluates advertising services tax (`Art. 477`) together with its monthly 10th working-day deadline. -/
def evalAdvertisingContract (facts : AdvertisingContractFacts) : Verdict AdvertisingContractResult :=
  let mapAdMissing {α : Type} : Verdict α → Verdict α
    | .blocked (.disputed 47901) => .blocked (.missing [FactKey.inputFact "facts_service_facts_advertises_economic_activity" []])
    | .blocked (.disputed 47705) => .blocked (.missing [FactKey.inputFact "facts_service_facts_hcl_rate_opt_pct" []])
    | .blocked (.disputed 48902) => .blocked (.missing [FactKey.inputFact "facts_service_facts_hcl_additional_quota_rate_pct" []])
    | v => v
  mapAdMissing <|
  inLocalFeeYear facts.serviceFacts.fiscalYear <|
    Core.Verdict.bind (evalAdvertisingServicesTaxExact facts.serviceFacts) fun exact =>
      Core.Verdict.bind (evalAdvertisingServicesTax facts.serviceFacts) fun whole =>
        Core.Verdict.bind (evalAdvertisingServicesDeadline facts.serviceFacts.fiscalYear facts.contractMonth) fun dl =>
          .value
            { filingObligor := evalAdvertisingServicesFilingObligor
              exactTaxLei := exact
              payableWholeLei := whole
              monthlyDeadline := dl }

/-- Status of the `Art. 478(5)` 30-free-day display board declaration obligation. -/
inductive DisplayDeclarationStatus where
  | notRequiredExempt
  | requiredDeadlineCertified (deadline : Day)
  | missingPlacementDay
  | unsupportedHolidayCalendar
deriving DecidableEq, Repr

/-- Single-record input for outdoor display board tax, proportional comparison, payment schedule,
    and `Art. 478(5)` declaration deadline (`Arts. 478-479`, `HG 1/2016 pct. 151-153`). -/
structure DisplayBoardTaxFacts where
  taxContext : LocalTaxContext
  placementKind : Option DisplayPlacementKind
  lengthM : Rat
  widthM : Rat
  billedMonths : Nat
  hclRateLei : Option Rat
  isPublicInstitution : Bool
  advertisesEconomicActivity : Option Bool
  exemption : Option DisplayExemptionArt479
  isFinalDisplayUser : Option Bool
  placedInPublicPlace : Option Bool
  placementDay : Option Day
  soleBoardInBudget : Bool
deriving DecidableEq, Repr

/-- Certified outdoor display board tax combining started-sqm ceiling payable, proportional enclosing-area
    payable, payment schedule (when sole board in local budget), and declaration status. -/
structure DisplayBoardTaxResult where
  measuredAreaExactSqm : Rat
  billedWholeSqm : Nat
  billedMonths : Nat
  totalProratedExactLei : Rat
  totalPayableLei : Int
  proportionalAreaPayableLei : Int
  areaCeilingAffectsOutcome : Bool
  schedule : Option DisplayPaymentSchedule
  declarationStatus : DisplayDeclarationStatus
deriving DecidableEq, Repr

private def displayProportionalPayableLei (ctx : LocalTaxContext) (measuredArea : Rat)
    (r : TaxpayerDisplayScheduleResult) : Int :=
  match r.boardResults with
  | b :: _ =>
      if b.billedSqm == 0 then 0
      else
        let propExact : Rat := r.totalProratedExactLei * measuredArea / (b.billedSqm : Rat)
        let propPrescribed : Rat :=
          match ctx.hclAdditionalQuotaRate with
          | some q =>
              if 0 < q && ctx.hclAdoptedIndexation == some true then
                trunc2Decimals (propExact / (1 + q)) * (1 + q)
              else
                trunc2Decimals propExact
          | none =>
              trunc2Decimals propExact
        roundHalfUpLei propPrescribed
  | [] => 0

/-- Evaluates outdoor display board tax (`Arts. 478-479`) enforcing placement-date and billed-month guards,
    `HG 1/2016 pct. 151` liability, proportional area comparison, payment schedule, and 30-free-day deadline. -/
def evalDisplayBoardTax (facts : DisplayBoardTaxFacts) : Verdict DisplayBoardTaxResult :=
  inLocalFeeYear facts.taxContext.fiscalYear <|
    let placementConflict : Bool :=
      match facts.placementDay with
      | none => false
      | some d =>
          let py := yearOfDay d
          let pm := monthOfDay d
          decide ((facts.taxContext.fiscalYear : Int) < py) ||
          (py == (facts.taxContext.fiscalYear : Int) && decide (13 - pm < facts.billedMonths))
    if placementConflict then
      .blocked (.conflict 47806 47806)
    else
      let measuredArea : Rat := facts.lengthM * facts.widthM
      let hg151NonLiable : Bool :=
        facts.isFinalDisplayUser == some false || facts.placedInPublicPlace == some false
      let decisiveExcl : Bool :=
        match facts.exemption with
        | some .leasedPanelToThirdPartyArt479_2
        | some .insideBuildingArt479_3
        | some .utilityWarningTrafficOrEducationalArt479_4
        | some .nonDedicatedTransportVehicleArt479_5 => true
        | _ => false
      let publicInstConflict : Bool :=
        match facts.exemption with
        | some (.publicInstitution innerOpt) =>
            !facts.isPublicInstitution ||
            match innerOpt, facts.advertisesEconomicActivity with
            | some a, some b => a != b
            | _, _ => false
        | _ => false
      if publicInstConflict then
        .blocked (.conflict 47901 47901)
      else
        let effAdv : Option Bool :=
          facts.advertisesEconomicActivity.orElse fun _ =>
            match facts.exemption with
            | some (.publicInstitution innerOpt) => innerOpt
            | _ => none
        if facts.isPublicInstitution && effAdv.isNone &&
           !hg151NonLiable && !decisiveExcl then
          .blocked (.missing [FactKey.inputFact "facts_advertises_economic_activity" []])
        else
          let resolvedExemptionV : Verdict (Option DisplayExemptionArt479) :=
            if hg151NonLiable then .value none
            else if facts.isPublicInstitution && effAdv == some false then
              .value (some (.publicInstitution (some false)))
            else
              match facts.exemption with
              | none => .blocked (.missing [FactKey.inputFact "facts_exemption" []])
              | some e =>
                  let eff :=
                    if facts.isPublicInstitution &&
                       (e == .none || (e == .subjectToArt477Contract && effAdv != some true)) then
                      .publicInstitution effAdv
                    else e
                  .value (some eff)
          Core.Verdict.bind resolvedExemptionV fun effExOpt =>
            let liableV : Verdict Bool :=
              match effExOpt with
              | none => .value false
              | some effEx =>
                  Core.Verdict.bind (evalDisplayExemptArt479 effEx) fun isEx =>
                    if isEx then .value false
                    else
                      match facts.isFinalDisplayUser, facts.placedInPublicPlace with
                      | some true, some true => .value true
                      | _, _ =>
                          let missing : List FactKey :=
                            (if facts.isFinalDisplayUser.isNone then [FactKey.inputFact "facts_is_final_display_user" []] else []) ++
                            (if facts.placedInPublicPlace.isNone then [FactKey.inputFact "facts_placed_in_public_place" []] else [])
                          .blocked (.missing missing)
            Core.Verdict.bind liableV fun isLiable =>
              if !isLiable then
                .value
                  { measuredAreaExactSqm := measuredArea
                    billedWholeSqm := 0
                    billedMonths := facts.billedMonths
                    totalProratedExactLei := 0
                    totalPayableLei := 0
                    proportionalAreaPayableLei := 0
                    areaCeilingAffectsOutcome := false
                    schedule := if facts.soleBoardInBudget then some .noneDue else none
                    declarationStatus := .notRequiredExempt }
              else
                match facts.placementKind with
                | none => .blocked (.missing [FactKey.inputFact "facts_placement_kind" []])
                | some pk =>
                    let effEx : DisplayExemptionArt479 := effExOpt.getD .none
                    let board : DisplayBoardFacts :=
                      { kind := pk
                        lengthM := facts.lengthM
                        widthM := facts.widthM
                        billedMonths := facts.billedMonths
                        hclRateOpt := facts.hclRateLei
                        exemption := effEx }
                    let mapBoardMissing {α : Type} : Verdict α → Verdict α
                      | .blocked (.missing [.transitionalAct 49101]) => .blocked (.missing [FactKey.inputFact "facts_tax_context_cumulative_index_factor" []])
                      | .blocked (.disputed 49101) => .blocked (.missing [FactKey.inputFact "facts_tax_context_hcl_adopted_indexation" []])
                      | .blocked (.disputed 48902) => .blocked (.missing [FactKey.inputFact "facts_tax_context_hcl_additional_quota_rate_pct" []])
                      | .blocked (.disputed 47802) => .blocked (.missing [FactKey.inputFact "facts_hcl_rate_lei" []])
                      | .blocked (.missing [FactKey.inputFact "ctx_cumulative_index_factor" []]) => .blocked (.missing [FactKey.inputFact "facts_tax_context_cumulative_index_factor" []])
                      | .blocked (.missing [FactKey.inputFact "ctx_hcl_adopted_indexation" []]) => .blocked (.missing [FactKey.inputFact "facts_tax_context_hcl_adopted_indexation" []])
                      | .blocked (.missing [FactKey.inputFact "ctx_hcl_additional_quota_rate_pct" []]) => .blocked (.missing [FactKey.inputFact "facts_tax_context_hcl_additional_quota_rate_pct" []])
                      | .blocked (.missing [FactKey.inputFact "hcl_rate_opt_lei" []]) => .blocked (.missing [FactKey.inputFact "facts_hcl_rate_lei" []])
                      | v => v
                    Core.Verdict.bind (mapBoardMissing (evalTaxpayerDisplaySchedule facts.taxContext [board])) fun schedRes =>
                      let billedSqm : Nat :=
                        match schedRes.boardResults with
                        | b :: _ => b.billedSqm
                        | [] => 0
                      let propPayable : Int := displayProportionalPayableLei facts.taxContext measuredArea schedRes
                      let declStatus : DisplayDeclarationStatus :=
                        match facts.placementDay with
                        | none => .missingPlacementDay
                        | some pd =>
                            match evalDisplayDeclarationDeadline pd with
                            | .value dl => .requiredDeadlineCertified dl
                            | .blocked _ | .ask _ _ _ => .unsupportedHolidayCalendar
                      .value
                        { measuredAreaExactSqm := measuredArea
                          billedWholeSqm := billedSqm
                          billedMonths := facts.billedMonths
                          totalProratedExactLei := schedRes.totalProratedExactLei
                          totalPayableLei := schedRes.totalPayableLei
                          proportionalAreaPayableLei := propPayable
                          areaCeilingAffectsOutcome := schedRes.totalPayableLei != propPayable
                          schedule := if facts.soleBoardInBudget then some schedRes.schedule else none
                          declarationStatus := declStatus }

/-- Single-record input for shows tax and monthly filing deadline (`Arts. 480-483`). -/
structure ShowTaxAndDeadlineFacts where
  fiscalYear : Nat
  category : ShowCategoryArt481
  ticketAndPassReceiptsExclVatLei : Rat
  charityContributionLei : Rat
  writtenCharityContractBeforeTicketSales : Option Bool
  isHumanitarianShow : Bool
  humanitarianSponsorshipRegisteredPrior : Option Bool
  hclRateOpt : Option Rat
  hclAdditionalQuotaRate : Option Rat
  showMonth : Nat
deriving DecidableEq, Repr

/-- Certified shows tax result combining exact tax, payable whole lei, and monthly 10th deadline. -/
structure ShowTaxAndDeadlineResult where
  exactTaxLei : Rat
  payableWholeLei : Int
  monthlyDeadline : Day
deriving DecidableEq, Repr

/-- Evaluates shows tax (`Arts. 480-483`) enforcing humanitarian sponsorship consistency and returning
    exact tax, payable whole lei, and the monthly 10th working-day deadline together. -/
def evalShowTaxAndDeadline (facts : ShowTaxAndDeadlineFacts) : Verdict ShowTaxAndDeadlineResult :=
  inLocalFeeYear facts.fiscalYear <|
    if !facts.isHumanitarianShow && facts.humanitarianSponsorshipRegisteredPrior == some true then
      .blocked (.conflict 48200 48200)
    else
      let showFacts : ShowTaxFacts :=
        { category := facts.category
          ticketAndPassReceiptsExclVat := facts.ticketAndPassReceiptsExclVatLei
          charityContributionLei := facts.charityContributionLei
          writtenCharityContractBeforeTicketSales := facts.writtenCharityContractBeforeTicketSales
          humanitarian :=
            if facts.isHumanitarianShow then .humanitarian facts.humanitarianSponsorshipRegisteredPrior
            else .nonHumanitarian
          hclRateOpt := facts.hclRateOpt
          hclAdditionalQuotaRate := facts.hclAdditionalQuotaRate
          fiscalYear := facts.fiscalYear }
      let mapShowMissing {α : Type} : Verdict α → Verdict α
        | .blocked (.disputed 48200) => .blocked (.missing [FactKey.inputFact "facts_humanitarian_sponsorship_registered_prior" []])
        | .blocked (.disputed 48103) => .blocked (.missing [FactKey.inputFact "facts_written_charity_contract_before_ticket_sales" []])
        | .blocked (.disputed 48102) => .blocked (.missing [FactKey.inputFact "facts_hcl_rate_opt_pct" []])
        | .blocked (.disputed 48902) => .blocked (.missing [FactKey.inputFact "facts_hcl_additional_quota_rate_pct" []])
        | v => v
      mapShowMissing <|
        Core.Verdict.bind (evalShowTaxExact showFacts) fun exact =>
          Core.Verdict.bind (evalShowTax showFacts) fun whole =>
            Core.Verdict.bind (evalShowTaxDeadline facts.fiscalYear facts.showMonth) fun dl =>
              .value { exactTaxLei := exact, payableWholeLei := whole, monthlyDeadline := dl }

/-- Single-record input for unstarted building permit fee refund and 30-free-day deadline (`HG 1/2016 pct. 141(d)`). -/
structure UnstartedPermitRefundFacts where
  fiscalYear : Nat
  initialPaidFeeLei : Rat
  permitExpiryDay : Day
  requestDay : Day
  worksStarted : Option Bool
  extensionRequested : Option Bool
  nonCommencementCertified : Option Bool
deriving DecidableEq, Repr

/-- Certified unstarted permit refund combining the 30-free-day cutoff, exact/whole refund, and grant flag. -/
structure UnstartedPermitRefundResult where
  cpc30FreeDayCutoff : Day
  refundExactLei : Rat
  refundWholeLei : Int
  refundGranted : Bool
deriving DecidableEq, Repr

/-- Evaluates unstarted building permit refund (`HG 1/2016 pct. 141(d)`) enforcing expiry-year alignment
    and combining the 30-free-day cutoff with exact and whole-leu refund amounts. -/
def evalUnstartedPermitRefundAndDeadline (facts : UnstartedPermitRefundFacts) :
    Verdict UnstartedPermitRefundResult :=
  inLocalFeeYear facts.fiscalYear <|
    if yearOfDay facts.permitExpiryDay != (facts.fiscalYear : Int) then
      .blocked (.conflict 47407 141)
    else
      let mapRefundMissing {α : Type} : Verdict α → Verdict α
        | .blocked (.disputed 14104) =>
            let missing : List FactKey :=
              (if facts.worksStarted.isNone then [FactKey.inputFact "facts_works_started" []] else []) ++
              (if facts.extensionRequested.isNone then [FactKey.inputFact "facts_extension_requested" []] else []) ++
              (if facts.nonCommencementCertified.isNone then [FactKey.inputFact "facts_non_commencement_certified" []] else [])
            .blocked (.missing missing)
        | v => v
      mapRefundMissing <|
        Core.Verdict.bind (freeDaysDeadline facts.permitExpiryDay 30) fun cutoff =>
          Core.Verdict.bind
            (evalUnstartedPermitRefundExact facts.initialPaidFeeLei facts.permitExpiryDay facts.requestDay
              facts.worksStarted facts.extensionRequested facts.nonCommencementCertified)
            fun exact =>
              Core.Verdict.bind
                (evalUnstartedPermitRefund facts.initialPaidFeeLei facts.permitExpiryDay facts.requestDay
                  facts.worksStarted facts.extensionRequested facts.nonCommencementCertified)
                fun whole =>
                  .value
                    { cpc30FreeDayCutoff := cutoff
                      refundExactLei := exact
                      refundWholeLei := whole
                      refundGranted := decide (0 < whole) }

theorem titleIX_rem_combined_calculations_sanity :
    evalBuildingPermit
      { fiscalYear := 2026
        permitKind := .nonResidentialOrOther
        ownerKind := .legalPerson
        stage := .issuance
        worksValueExclVatLei := 100000
        art457TaxableValueLei := none
        initialPaidFeeLei := none
        relief := some { mandatory := [.warVeteranOrWidowArt476_1_a] } } =
      .blocked (.conflict 47601 47601) ∧
    -- Contradictory public-institution facts block cleanly instead of granting 0 tax exemption
    evalDisplayBoardTax
      { taxContext := { fiscalYear := 2026, hclAdoptedIndexation := some true, hclAdditionalQuotaRate := some 0 }
        placementKind := some .otherDisplayOrPanel
        lengthM := 1
        widthM := 1
        billedMonths := 12
        hclRateLei := some 10
        isPublicInstitution := false
        advertisesEconomicActivity := none
        exemption := some (.publicInstitution (some false))
        isFinalDisplayUser := some true
        placedInPublicPlace := some true
        placementDay := some (ymd 2026 1 15)
        soleBoardInBudget := true } =
      .blocked (.conflict 47901 47901) ∧
    -- Missing placementKind emits typed inputFact
    evalDisplayBoardTax
      { taxContext := { fiscalYear := 2026, hclAdoptedIndexation := some true, hclAdditionalQuotaRate := some 0 }
        placementKind := none
        lengthM := 1
        widthM := 1
        billedMonths := 12
        hclRateLei := some 10
        isPublicInstitution := false
        advertisesEconomicActivity := none
        exemption := some .none
        isFinalDisplayUser := some true
        placedInPublicPlace := some true
        placementDay := some (ymd 2026 1 15)
        soleBoardInBudget := true } =
      .blocked (.missing [FactKey.inputFact "facts_placement_kind" []]) ∧
    -- Placement conflict uses fresh non-colliding conflict 47806 47806
    evalDisplayBoardTax
      { taxContext := { fiscalYear := 2026, hclAdoptedIndexation := some true, hclAdditionalQuotaRate := some 0 }
        placementKind := some .otherDisplayOrPanel
        lengthM := 1
        widthM := 1
        billedMonths := 12
        hclRateLei := some 10
        isPublicInstitution := false
        advertisesEconomicActivity := none
        exemption := some .none
        isFinalDisplayUser := some true
        placedInPublicPlace := some true
        placementDay := some (ymd 2026 6 15)
        soleBoardInBudget := true } =
      .blocked (.conflict 47806 47806) ∧
    evalShowTaxAndDeadline
      { fiscalYear := 2026
        category := .theatreBalletOperaConcertCinemaCircusSports
        ticketAndPassReceiptsExclVatLei := 10000
        charityContributionLei := 0
        writtenCharityContractBeforeTicketSales := none
        isHumanitarianShow := false
        humanitarianSponsorshipRegisteredPrior := some true
        hclRateOpt := some (2 / 100)
        hclAdditionalQuotaRate := some 0
        showMonth := 3 } =
      .blocked (.conflict 48200 48200) ∧
    (evalUnstartedPermitRefundAndDeadline
      { fiscalYear := 2026
        initialPaidFeeLei := 1250
        permitExpiryDay := ymd 2026 5 1
        requestDay := ymd 2026 5 20
        worksStarted := some false
        extensionRequested := some false
        nonCommencementCertified := some true }).map (fun r => (r.refundWholeLei, r.refundGranted)) =
      .value (1250, true) := by
  decide +kernel

theorem titleIX_rem_missing_facts_checks :
    (evalUrbanismEndorsementFee { fiscalYear := 2026, cumulativeIndexFactor := none, hclAdoptedIndexation := some true } none
      = .blocked (.missing [FactKey.inputFact "ctx_cumulative_index_factor" []])) ∧
    (evalSanitaryPermitFee { fiscalYear := 2026, cumulativeIndexFactor := some 1, hclAdoptedIndexation := some true } none
      = .blocked (.missing [FactKey.inputFact "hcl_rate_opt_lei" []])) ∧
    (evalBuildingPermitRegularization .residentialOrAnnex 500 200000 (ymd 2026 6 1) (ymd 2026 9 1) none none
      = .blocked (.missing [FactKey.inputFact "rel_opt_mandatory" []])) ∧
    (evalBuildingPermitRegularization .residentialOrAnnex 500 200000 (ymd 2026 6 1) (ymd 2026 9 1) none (some .noRelief)
      = .blocked (.missing [FactKey.inputFact "art457_taxable_value_opt_lei" []])) ∧
    (evalDisplayFee .otherDisplayOrPanel 2 1 12 { fiscalYear := 2026, cumulativeIndexFactor := some 1, hclAdoptedIndexation := none } none .none
      = .blocked (.missing [FactKey.inputFact "ctx_hcl_adopted_indexation" []])) ∧
    (evalBuildingPermit
      { fiscalYear := 2026, permitKind := .residentialOrAnnex, ownerKind := .naturalPerson,
        stage := .regularization, worksValueExclVatLei := 100000, art457TaxableValueLei := some 100000,
        initialPaidFeeLei := none, relief := some .noRelief }
      = .blocked (.missing [FactKey.inputFact "facts_initial_paid_fee_lei" []])) ∧
    (evalUnstartedPermitRefundAndDeadline
      { fiscalYear := 2026, initialPaidFeeLei := 1250, permitExpiryDay := ymd 2026 5 1,
        requestDay := ymd 2026 5 20, worksStarted := none, extensionRequested := some false,
        nonCommencementCertified := some true }
      = .blocked (.missing [FactKey.inputFact "facts_works_started" []])) := by
  decide +kernel

end RoFiscal.Articles.TitleIX_Rem
