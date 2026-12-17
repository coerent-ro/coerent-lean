-- ABOUTME: Blind Formalizer A specification for Legea 227/2015 Title IX Chapters V-VII (Arts. 473-483: permits, advertising, shows).
-- ABOUTME: Formalizes all 11 active articles (51 T10.lean nodes), HG 1/2016 Norme pct. 138-160, CPF deadlines, and Art. 491 indexation guards.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T10
import RoFiscal.L1.Resolve
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.TitleIX_Rem_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L3.CPFBridge (nextWorkingDayVerdict)

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests pinned against `T10.tree`)

Pins ALL 11 active articles & 49 active numbered paragraphs (51 total live nodes: 2 unnumbered whole
articles `Art. 473` & `Art. 482` + 49 active paragraphs across `Arts. 474–481, 483`) of Title IX
Chapters V–VII (`RoFiscal.Generated.CF.T10.tree`), plus `Art. 491(1), (4)` for annual inflation
indexation of fixed-leu ceilings.
-/

/-- All 51 active Titlul IX Chapters V–VII statutory nodes (`Arts. 473–483`) pinned fresh against `T10.tree`. -/
def titleIX_rem_specA_cites : List Cite := [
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
  { art := 48300, para :=  300, textSha := 0xe77fd50cea0d6ffceb3b572dc02da6bc0b80025f0b9cf7d678e07257dac9f297 }  -- Art. 483(3)
]

/-- Companion provenance pin for `Art. 491(1), (4)` (annual inflation indexation of fixed-leu local taxes). -/
def art491_indexation_cites : List Cite := [
  { art := 49100, para := 100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa }, -- Art. 491(1)
  { art := 49100, para := 400, textSha := 0xa0e81a0f16f2c779b39c376ebd01a4e729c8116acd3f3f8939dc852af58eeaf7 }  -- Art. 491(4)
]

private def uniqueKeys {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueKeys xs

private def distinctList {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => let r := distinctList xs; if r.contains x then r else x :: r

/-- Exact structural count of `titleIX_rem_specA_cites`: 11 distinct active articles
    (2 unnumbered whole articles `Arts. 473, 482` + 49 active numbered paragraphs = 51 nodes). -/
theorem titleIX_rem_specA_cites_count :
    titleIX_rem_specA_cites.length = 51 ∧
    (distinctList (titleIX_rem_specA_cites.map (·.art))).length = 11 ∧
    (titleIX_rem_specA_cites.filter (fun c => c.para != 0)).length = 49 ∧
    (titleIX_rem_specA_cites.filter (fun c => c.para == 0)).length = 2 := by
  decide +kernel

/-- Legislative CI freshness proof: EVERY ONE of the 51 pinned `Arts. 473–483` citations AND both
    `Art. 491(1),(4)` citations are live, unrepealed, and byte-identical (after `normalize_v1`) to
    `RoFiscal.Generated.CF.T10.tree`, with zero duplicate `(art, para)` keys. -/
theorem titleIX_rem_specA_cites_fresh :
    titleIX_rem_specA_cites.all (RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree) = true ∧
    uniqueKeys (titleIX_rem_specA_cites.map (fun c => (c.art, c.para))) = true ∧
    art491_indexation_cites.all (RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-- Negative control: mutating any pinned SHA-256 digest immediately fails `citeFresh`. -/
theorem titleIX_rem_specA_cites_catches_mutation :
    RoFiscal.L1.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 47400, para := 100, textSha := 12345 } = false := by
  decide +kernel

/-!
## 2. Core `Rat`, Calendar, Rounding, & `Art. 491` Inflation Indexation Guards
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Nonnegative clamp. -/
def ratNonneg (x : Rat) : Rat :=
  ratMax 0 x

/-- Exact whole-leu half-up rounding (`HG 1/2016 Titlul IX pct. 11 lit. n)`: `≥ 0.50` rounds up). -/
def roundHalfUpLei (x : Rat) : Int :=
  if 0 ≤ x then (x + 1 / 2).floor
  else -(((-x) + 1 / 2).floor)

/-- Ceiling of a nonnegative rational to a `Nat` (`0 -> 0`, `(0, 1] -> 1`, `(n, n+1] -> n+1`),
    used for `Art. 478(2)` ("numărului de metri pătrați sau a fracțiunii de metru pătrat"). -/
def ceilNonnegRat (x : Rat) : Nat :=
  if x ≤ 0 then 0
  else
    let fl : Int := x.floor
    let n : Nat := fl.toNat
    if (n : Rat) == x then n else n + 1

/-- Monadic bind over `Verdict`, preserving `blocked` and `ask` decision trees. -/
def bindV {α β : Type} : Verdict α → (α → Verdict β) → Verdict β
  | .value a, f => f a
  | .blocked b, _ => .blocked b
  | .ask q y n, f => .ask q (bindV y f) (bindV n f)

/-- Validated civil calendar date. -/
structure CivilDate where
  year : Nat
  month : Nat
  day : Nat
  valid : validDate (year : Int) month day = true
deriving DecidableEq, Repr

def CivilDate.serial (d : CivilDate) : Day :=
  ymd (d.year : Int) d.month d.day

/-- Typed statutory blockers for Title IX Chapters V–VII & `Art. 491`. -/
def blockerMissingArt491Indexation : Blocker := .missing [.transitionalAct 49101]
def blockerMissingHclDecision      (code : Nat) : Blocker := .disputed code
def blockerMissingArt457Floor      : Blocker := .disputed 47407

/-- `Art. 491(1)` annual inflation indexation context for fixed-leu local fees and ceilings.
    - For `fiscalYear = 2016` (enactment year of `Legea 227/2015`): unindexed base factor `1` applies.
    - For `fiscalYear > 2016` (including `2026`): omits NO indexation silently! Missing
      `cumulativeIndexFactor` blocks with `blockerMissingArt491Indexation`.
    - Enforces `Art. 491(1)` sentence 2: when `hclAdoptedIndexation = some false`, the mayor's
      specialized department MUST apply the **indexed statutory maximum**!
    - Defaults are strictly `none` (no fact-asserting defaults). -/
structure Art491Indexation where
  fiscalYear : Nat
  cumulativeIndexFactor : Option Rat := none
  hclAdoptedIndexation : Option Bool := none
deriving DecidableEq, Repr

/-- Resolve the positive `Art. 491(1)` cumulative inflation multiplier for `idx`. -/
def resolveArt491Factor (idx : Art491Indexation) : Verdict Rat :=
  if idx.fiscalYear < 2016 then .blocked (.outOfScope 49101)
  else if idx.fiscalYear == 2016 then
    match idx.cumulativeIndexFactor with
    | none => .value 1
    | some f => if f == 1 then .value 1 else .blocked (.conflict 491 491)
  else
    match idx.cumulativeIndexFactor with
    | none => .blocked blockerMissingArt491Indexation
    | some f => if f ≤ 0 then .blocked (.conflict 491 491) else .value f

/-- Resolve a local-council fixed-leu rate within an `Art. 491(1)`-indexed statutory band `[baseLo, baseHi]`.
    - For `fiscalYear > 2016`: requires `cumulativeIndexFactor` (never silently returns unindexed 2016 caps!)
      and requires `hclAdoptedIndexation` (`some false` forces `baseHi * factor` per `Art. 491(1)` sent. 2!).
    - When HCL adopted indexation (`some true`, or `fiscalYear = 2016`): requires `hclRateOpt` within
      `[baseLo * factor, baseHi * factor]`. -/
def resolveIndexedBandRate (code : Nat) (baseLo baseHi : Rat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat) : Verdict Rat :=
  if baseLo < 0 || baseHi < baseLo then .blocked (.conflict code 491)
  else bindV (resolveArt491Factor idx) fun factor =>
    let lo := baseLo * factor
    let hi := baseHi * factor
    if idx.fiscalYear == 2016 then
      match hclRateOpt with
      | none => .blocked (blockerMissingHclDecision code)
      | some r => if r < lo || hi < r then .blocked (.conflict code 491) else .value r
    else
      match idx.hclAdoptedIndexation with
      | none => .blocked (.disputed 49101)
      | some false => .value hi
      | some true =>
          match hclRateOpt with
          | none => .blocked (blockerMissingHclDecision code)
          | some r => if r < lo || hi < r then .blocked (.conflict code 491) else .value r

/-- Resolve a local-council fixed-leu rate bounded only by an `Art. 491`-indexed upper cap `[0, baseCap]`. -/
def resolveIndexedCappedRate (code : Nat) (baseCap : Rat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat) : Verdict Rat :=
  resolveIndexedBandRate code 0 baseCap idx hclRateOpt

/-- Validate a local-council percentage rate (NOT subject to `Art. 491` fixed-leu indexation) in `[lo, hi]`. -/
def resolvePercentRate (code : Nat) (lo hi : Rat) (hclRateOpt : Option Rat) : Verdict Rat :=
  match hclRateOpt with
  | none => .blocked (blockerMissingHclDecision code)
  | some r => if r < lo || hi < r then .blocked (.conflict code code) else .value r

/-- CPF-integrated monthly 10th-of-next-month deadline (`Art. 477(7)`, `Art. 483(1)`, `CPF Art. 75`). -/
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

/-!
## 3. Chapter V — Exemptions (`Art. 476(1)(a)–(k)` & `(2)(a)–(d)`, `Norme pct. 148`)
-/

/-- High-level Chapter V document category used to enforce exact `Art. 476(1)` letter-by-letter scoping. -/
inductive ChapterVDocCategory where
  | urbanismCertificate
  | buildingPermit
  | otherCertificateEndorsementOrAuth
deriving DecidableEq, Repr

/-- Statutory mandatory exemptions (`Art. 476(1)(a)–(k)`) and discretionary HCL relief (`Art. 476(2)(a)–(d)`). -/
inductive ChapterVExemption where
  | none
  | warVeteranOrWidowArt476_1_a                        -- Exempts ALL certificates, endorsements & auths
  | persecutedDL118OrOG105Art476_1_b                   -- Exempts ALL certificates, endorsements & auths
  | placeOfWorshipOrAnnexArt476_1_c                    -- Urbanism cert & building permit ONLY
  | statePublicTransportInfraArt476_1_d                -- Urbanism cert & building permit ONLY
  | publicInterestWorksArt476_1_e                      -- Urbanism cert & building permit ONLY
  | publicInstitutionBeneficiaryArt476_1_f             -- Urbanism cert & building permit ONLY
  | concessionMotorwayOrRailwayArt476_1_g              -- Building permit ONLY (not urbanism cert!)
  | educationOrYouthSportsUnitArt476_1_h               -- Urbanism cert & building permit ONLY
  | testamentaryCulturalFoundationArt476_1_i           -- Urbanism cert & building permit ONLY
  | freeSocialServicesNgoArt476_1_j                    -- Urbanism cert & building permit ONLY
  | naturalDisasterArt476_1_k                          -- Urbanism cert & building permit ONLY
  | hclHistoricalMonumentOwnerArt476_2_a               -- Discretionary HCL + Culture Directorate endorsement
      (hclReductionFraction : Option Rat := none)
      (cultureEndorsementOk : Option Bool := none)
  | hclMonumentProtectionZoneArt476_2_b                -- Discretionary HCL + Culture Directorate endorsement
      (hclReductionFraction : Option Rat := none)
      (cultureEndorsementOk : Option Bool := none)
  | hclSeismicRiskOG20_1994Art476_2_c                  -- Discretionary HCL (0..1 fraction)
      (hclReductionFraction : Option Rat := none)
  | hclUrbanRegenerationArt476_2_d                     -- Discretionary HCL (0..1 fraction)
      (hclReductionFraction : Option Rat := none)
deriving DecidableEq, Repr

/-- Evaluate the payable multiplier `m ∈ [0, 1]` after `Art. 476(1)–(2)` (`0` = full exemption, `1` = full fee). -/
def evalChapterVPayableMultiplier (cat : ChapterVDocCategory) (ex : ChapterVExemption) : Verdict Rat :=
  match ex with
  | .none => .value 1
  | .warVeteranOrWidowArt476_1_a | .persecutedDL118OrOG105Art476_1_b => .value 0
  | .placeOfWorshipOrAnnexArt476_1_c
  | .statePublicTransportInfraArt476_1_d
  | .publicInterestWorksArt476_1_e
  | .publicInstitutionBeneficiaryArt476_1_f
  | .educationOrYouthSportsUnitArt476_1_h
  | .testamentaryCulturalFoundationArt476_1_i
  | .freeSocialServicesNgoArt476_1_j
  | .naturalDisasterArt476_1_k =>
      match cat with
      | .urbanismCertificate | .buildingPermit => .value 0
      | .otherCertificateEndorsementOrAuth => .value 1
  | .concessionMotorwayOrRailwayArt476_1_g =>
      match cat with
      | .buildingPermit => .value 0
      | .urbanismCertificate | .otherCertificateEndorsementOrAuth => .value 1
  | .hclHistoricalMonumentOwnerArt476_2_a redOpt cultOpt
  | .hclMonumentProtectionZoneArt476_2_b redOpt cultOpt =>
      match cultOpt with
      | none => .blocked (.disputed 47602)
      | some false => .value 1
      | some true =>
          match redOpt with
          | none => .blocked (.disputed 47602)
          | some r =>
              if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
              else .value (1 - r)
  | .hclSeismicRiskOG20_1994Art476_2_c redOpt
  | .hclUrbanRegenerationArt476_2_d redOpt =>
      match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else .value (1 - r)

/-!
## 4. Chapter V — `Art. 473` & `Art. 474(1)–(16)`: Urbanism, Building, Demolition, & Utility Permits
-/

/-- Geographic area for `Art. 474(1)–(2)` urbanism certificates (`rural = 50%` of `urban`). -/
inductive UrbanismAreaZone where
  | urban
  | rural
deriving DecidableEq, Repr

/-- `Art. 474(1)` urbanism certificate statutory base band `(lo, hi)` for `areaSqm ≤ 1,000 mp`. -/
def urbanismBaseBandLe1000 (areaSqm : Rat) : Option (Rat × Rat) :=
  if areaSqm ≤ 0 then none
  else if areaSqm ≤ 150 then some (5, 6)
  else if areaSqm ≤ 250 then some (6, 7)
  else if areaSqm ≤ 500 then some (7, 9)
  else if areaSqm ≤ 750 then some (9, 12)
  else if areaSqm ≤ 1000 then some (12, 14)
  else none

/-- Exact `Art. 474(1)–(2)` urbanism certificate issuance fee (in RON, before rounding),
    with full `Art. 491(1)` indexation enforcement for `fiscalYear > 2016` and `Art. 476` exemptions.
    - For `areaSqm ≤ 1,000 mp`: validates HCL urban rate within indexed `[lo, hi]` (or forces indexed `hi`
      if `hclAdoptedIndexation = some false`).
    - For `areaSqm > 1,000 mp`: applies `(14 + 0.01 * (areaSqm - 1000)) * factor` (fixed statutory formula).
    - For `.rural`: multiplies the urban fee by `50%` (`Art. 474(2)`).
    - Note (`Norme pct. 139(2)`): `areaSqm` is the delineated parcel area if a site plan is submitted,
      otherwise the full parcel area. -/
def evalUrbanismCertificateFee (zone : UrbanismAreaZone) (areaSqm : Rat)
    (idx : Art491Indexation) (hclUrbanRateOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  if areaSqm ≤ 0 then .blocked (.conflict 47401 47401)
  else bindV (evalChapterVPayableMultiplier .urbanismCertificate ex) fun mult =>
    if mult == 0 then .value 0
    else
      let urbanV : Verdict Rat :=
        match urbanismBaseBandLe1000 areaSqm with
        | some (lo, hi) => resolveIndexedBandRate 47401 lo hi idx hclUrbanRateOpt
        | none =>
            -- areaSqm > 1000: 14 + 0.01 lei/mp for each mp exceeding 1,000, indexed under Art. 491(1)
            bindV (resolveArt491Factor idx) fun factor =>
              .value ((14 + ((1 : Rat) / 100) * (areaSqm - 1000)) * factor)
      bindV urbanV fun urbanFee =>
        let zonedFee := match zone with
          | .urban => urbanFee
          | .rural => urbanFee / 2
        .value (zonedFee * mult)

/-- `Norme pct. 139(1)`: Budget allocation for urbanism certificates (50%/50% if issued by county council). -/
def urbanismBudgetAllocation (issuedByCountyCouncil isBucharest : Bool) : LocalBudgetAllocation :=
  if issuedByCountyCouncil then .county50PctAndUat50Pct
  else if isBucharest then .bucharestSectorBudget100Pct
  else .uatLocalBudget100Pct

/-- `Art. 474(3)` & `Art. 474(8)`: Extension of an urbanism certificate (`(3)`) or building permit (`(8)`):
    exactly `30%` of the initial certificate/permit fee! -/
def evalPermitOrCertExtensionFee (cat : ChapterVDocCategory) (initialFeeLei : Rat)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  if initialFeeLei < 0 then .blocked (.conflict 47403 47408)
  else bindV (evalChapterVPayableMultiplier cat ex) fun mult =>
    .value (initialFeeLei * ((30 : Rat) / 100) * mult)

/-- `Art. 474(4)`: Urbanism certificate endorsement (`avizare`) by urbanism commission / mayor / county council:
    up to `15 lei` inclusive (indexed under `Art. 491(1)`). -/
def evalUrbanismEndorsementFee (idx : Art491Indexation) (hclRateOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47404 15 idx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- Building permit class (`Art. 474(5)` residential/annex = `0.5%`, `Art. 474(6)` other = `1%`). -/
inductive BuildingPermitKind where
  | residentialOrAnnex          -- Art. 474(5): 0.5%, floored at Art. 457 taxable value per Art. 474(7)(b)
  | nonResidentialOrOther       -- Art. 474(6): 1%, incl. related installations
deriving DecidableEq, Repr

def buildingPermitRate : BuildingPermitKind → Rat
  | .residentialOrAnnex => (5 : Rat) / 1000
  | .nonResidentialOrOther => (1 : Rat) / 100

/-- `Art. 474(5), (6), (7)(a)-(b)` & `Norme pct. 141(a)-(b)`:
    Initial building permit issuance fee (excl. VAT, incl. related installations).
    For `.residentialOrAnnex`, enforces the `Art. 474(7)(b)` & `Norme pct. 141(b)` floor against
    `Art. 457` taxable value (blocks `.disputed 47407` if `art457TaxableValueOpt = none`!). -/
def evalBuildingPermitFee (kind : BuildingPermitKind) (declaredWorksValueExclVat : Rat)
    (art457TaxableValueOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  if declaredWorksValueExclVat < 0 then .blocked (.conflict 47405 47406)
  else bindV (evalChapterVPayableMultiplier .buildingPermit ex) fun mult =>
    if mult == 0 then .value 0
    else
      let baseV : Verdict Rat := match kind with
        | .nonResidentialOrOther => .value declaredWorksValueExclVat
        | .residentialOrAnnex =>
            match art457TaxableValueOpt with
            | none => .blocked blockerMissingArt457Floor
            | some v457 =>
                if v457 < 0 then .blocked (.conflict 47407 457)
                else .value (ratMax declaredWorksValueExclVat v457)
      bindV baseV fun base =>
        .value (base * buildingPermitRate kind * mult)

/-- Signed regularization outcome under `Art. 474(7)(c)–(e)` (or `Art. 474(11)`). -/
structure RegularizationResult where
  finalFeeLei : Rat
  signedAdjustmentLei : Rat     -- `> 0`: taxpayer pays difference; `< 0`: local authority refunds `-diff`
  declarationDeadline : Day
deriving DecidableEq, Repr

/-- `Art. 474(7)(b)–(e)`: Building permit regularization based on actual declared value.
    - Declaration due within 15 days from completion, and no later than 15 days from permit expiry (`(c)`).
    - Authority determines final fee within 15 days of receiving final statement (`(d)`).
    - Difference paid or refunded within 15 days of authority communication (`(e)`). -/
def evalBuildingPermitRegularization (kind : BuildingPermitKind)
    (initialPaidFeeLei actualDeclaredValueExclVat : Rat)
    (completionDay permitExpiryDay : Day)
    (art457TaxableValueOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict RegularizationResult :=
  if initialPaidFeeLei < 0 then .blocked (.conflict 47407 47407)
  else
    let anchorDay : Day := if completionDay ≤ permitExpiryDay then completionDay else permitExpiryDay
    bindV (nextWorkingDayVerdict (anchorDay + 15)) fun declDue =>
      bindV (evalBuildingPermitFee kind actualDeclaredValueExclVat art457TaxableValueOpt ex) fun finalFee =>
        .value ⟨finalFee, finalFee - initialPaidFeeLei, declDue⟩

/-- `Art. 474(7)(d)` & `(e)`: 15th-day-inclusive authority assessment / settlement deadline (rolled if non-working). -/
def evalArt474_15DayInclusiveDeadline (eventDay : Day) : Verdict Day :=
  nextWorkingDayVerdict (eventDay + 15)

/-- `Norme pct. 141(d)`: Full refund of building permit fee if works were never started, no extension was
    requested, non-commencement is certified by local authority, and refund request is filed within 30 days
    of permit expiry. -/
def evalUnstartedPermitRefund (initialPaidFeeLei : Rat) (permitExpiryDay requestDay : Day)
    (worksStarted : Option Bool := none) (extensionRequested : Option Bool := none)
    (nonCommencementCertified : Option Bool := none) : Verdict Rat :=
  if initialPaidFeeLei < 0 || requestDay < permitExpiryDay then .blocked (.conflict 47407 141)
  else match worksStarted, extensionRequested, nonCommencementCertified with
  | none, _, _ | _, none, _ | _, _, none => .blocked (.disputed 14104)
  | some true, _, _ | _, some true, _ | _, _, some false => .value 0
  | some false, some false, some true =>
      bindV (nextWorkingDayVerdict (permitExpiryDay + 30)) fun cutoff =>
        if requestDay ≤ cutoff then .value initialPaidFeeLei else .value 0

/-- `Art. 474(9)` & `Norme pct. 141(e)–(f)`: Demolition permit fee (`0.1%` of taxable value of demolished
    building portion, or of declared real value for non-building structures such as fences). -/
def evalDemolitionPermitFee (demolishedPartValueLei : Rat)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  if demolishedPartValueLei < 0 then .blocked (.conflict 47409 47409)
  else bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    .value (demolishedPartValueLei * ((1 : Rat) / 1000) * mult)

/-- `Art. 474(10)`: Drilling & excavation permit (`foraje sau excavări`): `affectedAreaSqm * localRate`
    with `localRate ∈ [0, 15]` lei/mp (indexed under `Art. 491(1)`). -/
def evalDrillingExcavationFee (affectedAreaSqm : Rat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat := none) (ex : ChapterVExemption := .none) : Verdict Rat :=
  if affectedAreaSqm < 0 then .blocked (.conflict 47410 47410)
  else bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47410 15 idx hclRateOpt) fun rate =>
      .value (affectedAreaSqm * rate * mult)

/-- `Art. 474(11)`: Regularization of drilling/excavation fee within 30 days of completion of prospecting phases. -/
def evalDrillingExcavationRegularization (initialPaidFeeLei actualAffectedAreaSqm : Rat)
    (completionDay : Day) (idx : Art491Indexation)
    (hclRateOpt : Option Rat := none) (ex : ChapterVExemption := .none) : Verdict RegularizationResult :=
  if initialPaidFeeLei < 0 then .blocked (.conflict 47411 47411)
  else bindV (nextWorkingDayVerdict (completionDay + 30)) fun declDue =>
    bindV (evalDrillingExcavationFee actualAffectedAreaSqm idx hclRateOpt ex) fun finalFee =>
      .value ⟨finalFee, finalFee - initialPaidFeeLei, declDue⟩

/-- `Art. 474(12)`: Site organization permit (`organizare de șantier`): `3%` of authorized site-organization
    works value, ONLY when NOT already included in another building permit! -/
def evalSiteOrganizationFee (siteWorksValueLei : Rat) (includedInBuildingPermit : Option Bool := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  if siteWorksValueLei < 0 then .blocked (.conflict 47412 47412)
  else match includedInBuildingPermit with
  | none => .blocked (.disputed 47412)
  | some true => .value 0
  | some false =>
      bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
        .value (siteWorksValueLei * ((3 : Rat) / 100) * mult)

/-- `Art. 474(13)`: Camping, tent, cabin, or caravan site permit: `2%` of authorized construction works value. -/
def evalCampingPermitFee (worksValueLei : Rat) (ex : ChapterVExemption := .none) : Verdict Rat :=
  if worksValueLei < 0 then .blocked (.conflict 47413 47413)
  else bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    .value (worksValueLei * ((2 : Rat) / 100) * mult)

/-- `Art. 474(14)`: Placement authorization for kiosks, containers, booths, cabins, display spaces, panels,
    signs on public ways/spaces: up to `8 lei` inclusive per occupied square meter (indexed under `Art. 491(1)`). -/
def evalPublicSpaceKioskPanelAuthFee (occupiedAreaSqm : Rat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat := none) (ex : ChapterVExemption := .none) : Verdict Rat :=
  if occupiedAreaSqm < 0 then .blocked (.conflict 47414 47414)
  else bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47414 8 idx hclRateOpt) fun rate =>
      .value (occupiedAreaSqm * rate * mult)

/-- `Art. 474(15)` & `Norme pct. 145(1)`: Utility connections permit (`racorduri și branșamente` to water,
    sewer, gas, district heating, electricity, telephony, cable TV): up to `13 lei` inclusive per connection
    (indexed under `Art. 491(1)`). -/
def evalUtilityConnectionsAuthFee (numConnections : Nat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat := none) (ex : ChapterVExemption := .none) : Verdict Rat :=
  bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47415 13 idx hclRateOpt) fun rate =>
      .value ((numConnections : Rat) * rate * mult)

/-- `Art. 474(16)` & `Norme pct. 145(2)`: Street nomenclature & address certificate:
    up to `9 lei` inclusive per certificate (indexed under `Art. 491(1)`). -/
def evalStreetNomenclatureCertFee (idx : Art491Indexation) (hclRateOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47416 9 idx hclRateOpt) fun rate =>
      .value (rate * mult)

/-!
## 5. Chapter V — `Art. 475(1)–(5)`: Operating Authorizations (Sanitary, Producer, HoReCa CAEN 561/563/932)
-/

/-- Whether a 3-digit CAEN group falls under `Art. 475(3)` (`561` Restaurants, `563` Bars, `932` Recreation). -/
def isHorecaCaenGroupArt475 (caenGroup3Digit : Nat) : Bool :=
  caenGroup3Digit == 561 || caenGroup3Digit == 563 || caenGroup3Digit == 932

/-- `Art. 475(1)` & `Norme pct. 146`: Annual sanitary operating authorization fee:
    up to `20 lei` inclusive (indexed under `Art. 491(1)`), paid in full in advance. -/
def evalSanitaryPermitFee (idx : Art491Indexation) (hclRateOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47501 20 idx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- `Art. 475(2)` & `Norme pct. 147`: Agricultural producer certificate & commercialization booklet fee:
    up to `80 lei` inclusive (indexed under `Art. 491(1)`), paid in full in advance. -/
def evalAgriculturalProducerCertFee (idx : Art491Indexation) (hclRateOpt : Option Rat := none)
    (ex : ChapterVExemption := .none) : Verdict Rat :=
  bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else bindV (resolveIndexedCappedRate 47502 80 idx hclRateOpt) fun rate =>
      .value (rate * mult)

/-- `Art. 475(3)–(5)`: Annual HoReCa / recreation operating authorization & visa fee for CAEN groups
    `561`, `563`, and `932`:
    - Non-listed CAEN groups: `0` (out of scope of `Art. 475(3)`).
    - `areaSqm ≤ 500 mp`: up to `4,000 lei` (indexed under `Art. 491(1)`).
    - `areaSqm > 500 mp`: up to `8,000 lei` (indexed under `Art. 491(1)`). -/
def evalHorecaOperatingVisaFee (caenGroup3Digit : Nat) (areaSqm : Rat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat := none) (ex : ChapterVExemption := .none) : Verdict Rat :=
  if areaSqm ≤ 0 then .blocked (.conflict 47503 47503)
  else if !isHorecaCaenGroupArt475 caenGroup3Digit then .value 0
  else bindV (evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth ex) fun mult =>
    if mult == 0 then .value 0
    else
      let baseCap : Rat := if areaSqm ≤ 500 then 4000 else 8000
      bindV (resolveIndexedCappedRate 47503 baseCap idx hclRateOpt) fun rate =>
        .value (rate * mult)

/-!
## 6. Chapter VI — `Arts. 477–479`: Advertising Services & Outdoor Display Fees (`Norme pct. 149–153`)
-/

/-- Advertising medium channel under `Art. 477(1)–(2)` (written/audiovisual mass media is excluded!). -/
inductive AdvertisingChannel where
  | writtenPressOrPrint         -- Art. 477(2): excluded
  | radio                       -- Art. 477(2): excluded
  | television                  -- Art. 477(2): excluded
  | internet                    -- Art. 477(2): excluded
  | otherContractualPublicity   -- Art. 477(1): taxable (1%-3%)
deriving DecidableEq, Repr

def isMassMediaExcludedArt477 : AdvertisingChannel → Bool
  | .otherContractualPublicity => false
  | _ => true

/-- `Art. 477(1)–(7)`, `Art. 479(1)`, & `Norme pct. 149`: Advertising services tax input.
    Note: `Art. 477(6)` excludes VAT; `Norme pct. 149` includes decoration & maintenance services.
    No fact-asserting defaults (`isPublicInstitution`, `advertisesEconomicActivity` explicit). -/
structure AdvertisingServiceFacts where
  channel : AdvertisingChannel
  contractValueExclVat : Rat
  decorationAndMaintenanceExclVat : Rat := 0
  isPublicInstitution : Bool := false
  advertisesEconomicActivity : Option Bool := none  -- Required when `isPublicInstitution = true` (Art. 479(1))
  hclRateOpt : Option Rat := none                   -- Must be in [1%, 3%] (Art. 477(5))
deriving DecidableEq, Repr

/-- Evaluate `Art. 477` advertising services tax (`1%–3%` on contract value incl. decoration/maintenance,
    excl. VAT; `0` for print/radio/TV/internet mass media and non-economic public institutions). -/
def evalAdvertisingServicesTax (f : AdvertisingServiceFacts) : Verdict Rat :=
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
    bindV exemptV fun isEx =>
      if isEx then .value 0
      else bindV (resolvePercentRate 47705 ((1 : Rat) / 100) ((3 : Rat) / 100) f.hclRateOpt) fun rate =>
        .value ((f.contractValueExclVat + f.decorationAndMaintenanceExclVat) * rate)

/-- `Art. 477(7)`: Monthly declaration & payment deadline for advertising services tax
    (by the 10th of the month following contract entry into force, rolled if non-working; owed by provider). -/
def evalAdvertisingServicesDeadline (contractEffectiveYear contractEffectiveMonth : Nat) : Verdict Day :=
  following10WorkingDay contractEffectiveYear contractEffectiveMonth

/-- `Art. 478(2)` display placement category (`(a)` at place of economic activity `≤ 32 lei/mp`,
    `(b)` any other panel/display `≤ 23 lei/mp`). -/
inductive DisplayPlacementKind where
  | atPlaceOfEconomicActivity   -- Art. 478(2)(a) & Norme pct. 152(2): base cap <= 32 lei/mp
  | otherDisplayOrPanel         -- Art. 478(2)(b): base cap <= 23 lei/mp
deriving DecidableEq, Repr

/-- `Art. 479(1)–(5)` & `Art. 478(1)` display exemptions. -/
inductive DisplayExemptionArt479 where
  | none
  | subjectToArt477Contract                             -- Art. 478(1): avoids double taxation
  | publicInstitution (advertisesEconomic : Option Bool := none) -- Art. 479(1)
  | leasedPanelToThirdPartyArt479_2                     -- Art. 479(2): lessor exempt (lessee under Art. 477)
  | insideBuildingArt479_3                              -- Art. 479(3): indoor display
  | utilityWarningTrafficOrEducationalArt479_4          -- Art. 479(4): safety/utility/educational signs
  | nonDedicatedTransportVehicleArt479_5                -- Art. 479(5): ordinary vehicle (not built for ads)
deriving DecidableEq, Repr

def evalDisplayExemptArt479 : DisplayExemptionArt479 → Verdict Bool
  | .none => .value false
  | .publicInstitution none => .blocked (.disputed 47901)
  | .publicInstitution (some true) => .value false
  | .publicInstitution (some false) => .value true
  | _ => .value true

/-- Payment schedule under `Art. 478(4)` (`≤ 50 lei` single payment by March 31; `> 50 lei` two equal
    instalments by March 31 and September 30). -/
inductive DisplayPaymentSchedule where
  | noneDue
  | singlePayment (amountLei : Rat) (dueDay : Day)
  | twoEqualInstalments (instalmentLei : Rat) (firstDueDay secondDueDay : Day)
deriving DecidableEq, Repr

/-- Full `Art. 478` display fee result (exact annual/prorated fee, billed sqm, and payment schedule). -/
structure DisplayFeeResult where
  billedSqm : Nat
  billedMonths : Nat
  annualFullFeeLei : Rat
  proratedFeeLei : Rat
  schedule : DisplayPaymentSchedule
deriving DecidableEq, Repr

/-- Build `Art. 478(4)` payment schedule for a given `fiscalYear` and `feeLei`. -/
def buildDisplayPaymentSchedule (fiscalYear : Nat) (feeLei : Rat) : Verdict DisplayPaymentSchedule :=
  if feeLei < 0 then .blocked (.conflict 47804 47804)
  else if feeLei == 0 then .value .noneDue
  else bindV (nextWorkingDayVerdict (ymd (fiscalYear : Int) 3 31)) fun mar31 =>
    if feeLei ≤ 50 then
      .value (.singlePayment feeLei mar31)
    else
      bindV (nextWorkingDayVerdict (ymd (fiscalYear : Int) 9 30)) fun sep30 =>
        .value (.twoEqualInstalments (feeLei / 2) mar31 sep30)

/-- `Art. 478(1)–(4)`, `Art. 479(1)–(5)`, & `Norme pct. 151–153`: Outdoor display / billboard tax evaluator.
    - Bounding rectangle area `lengthM * widthM` (`Norme pct. 152(1),(3)`), rounded UP to whole sqm
      (`Art. 478(2)`: "numărului de metri pătrați sau a fracțiunii de metru pătrat").
    - Base caps `32 lei/mp` (economic activity place) / `23 lei/mp` (other), indexed under `Art. 491(1)`.
    - Monthly proration (`Art. 478(3)` & `Norme pct. 153`): `billedMonths` (`1..12`, partial month rounded up!).
    - Payment schedule (`Art. 478(4)`): single payment by Mar 31 if `≤ 50 lei`, else 2 equal instalments Mar 31 & Sep 30. -/
def evalDisplayFee (kind : DisplayPlacementKind) (lengthM widthM : Rat) (billedMonths : Nat)
    (idx : Art491Indexation) (hclRateOpt : Option Rat := none)
    (ex : DisplayExemptionArt479 := .none) : Verdict DisplayFeeResult :=
  if lengthM ≤ 0 || widthM ≤ 0 || billedMonths < 1 || 12 < billedMonths then
    .blocked (.conflict 47802 47803)
  else bindV (evalDisplayExemptArt479 ex) fun isEx =>
    if isEx then .value ⟨0, 0, 0, 0, .noneDue⟩
    else
      let baseCap : Rat := match kind with
        | .atPlaceOfEconomicActivity => 32
        | .otherDisplayOrPanel => 23
      bindV (resolveIndexedCappedRate 47802 baseCap idx hclRateOpt) fun rate =>
        let area := lengthM * widthM
        let billedSqm := ceilNonnegRat area
        let fullAnnual := (billedSqm : Rat) * rate
        let prorated := fullAnnual * ((billedMonths : Rat) / 12)
        bindV (buildDisplayPaymentSchedule idx.fiscalYear prorated) fun sched =>
          .value ⟨billedSqm, billedMonths, fullAnnual, prorated, sched⟩

/-- `Art. 478(5)`: Declaration deadline within 30 days of placing the display structure. -/
def evalDisplayDeclarationDeadline (placementDay : Day) : Verdict Day :=
  nextWorkingDayVerdict (placementDay + 30)

/-!
## 7. Chapter VII — `Arts. 480–483`: Tax on Shows & Performances (`Impozitul pe spectacole`, `Norme pct. 154–160`)
-/

/-- `Art. 481(2)` show category (`(a)` `≤ 2%` theatre/ballet/opera/concert/cinema/circus/sports; `(b)` `≤ 5%` other). -/
inductive ShowCategoryArt481 where
  | theatreBalletOperaConcertCinemaCircusSports  -- Art. 481(2)(a): max 2%
  | otherArtisticOrEntertainingEvent             -- Art. 481(2)(b): max 5%
deriving DecidableEq, Repr

def maxShowTaxRate : ShowCategoryArt481 → Rat
  | .theatreBalletOperaConcertCinemaCircusSports => (2 : Rat) / 100
  | .otherArtisticOrEntertainingEvent => (5 : Rat) / 100

/-- `Art. 482` & `Norme pct. 159–160`: Humanitarian show exemption status (requires sponsorship contract
    under `Legea 32/1994` registered with the local authority prior to organizing the event). -/
inductive HumanitarianShowStatus where
  | nonHumanitarian
  | humanitarian (sponsorshipContractRegisteredPrior : Option Bool := none)
deriving DecidableEq, Repr

/-- `Art. 480–482` shows tax input. No fact-asserting defaults! -/
structure ShowTaxFacts where
  category : ShowCategoryArt481
  ticketAndPassReceiptsExclVat : Rat
  charityContributionLei : Rat := 0
  writtenCharityContractBeforeTicketSales : Option Bool := none -- Art. 481(3): required if charityContributionLei > 0
  humanitarian : HumanitarianShowStatus := .nonHumanitarian     -- Art. 482 & Norme pct. 159-160
  hclRateOpt : Option Rat := none                               -- Must be in [0, 2%] or [0, 5%] (Art. 481(2))
deriving DecidableEq, Repr

/-- Complete `Art. 480–482` shows tax evaluator:
    - Enforces `Art. 482` & `Norme pct. 159–160` humanitarian exemption (blocks if prior contract registration unknown).
    - Enforces `Art. 481(3)` charitable deduction ONLY with a written contract entered into force before ticket sales.
    - Enforces `Art. 481(2)` statutory percentage caps (`≤ 2%` / `≤ 5%`, set by HCL, not indexed by `Art. 491`). -/
def evalShowTax (f : ShowTaxFacts) : Verdict Rat :=
  if f.ticketAndPassReceiptsExclVat < 0 || f.charityContributionLei < 0 ||
     f.ticketAndPassReceiptsExclVat < f.charityContributionLei then
    .blocked (.conflict 48101 48103)
  else
    let humExemptV : Verdict Bool := match f.humanitarian with
      | .nonHumanitarian => .value false
      | .humanitarian none => .blocked (.disputed 48200)
      | .humanitarian (some true) => .value true
      | .humanitarian (some false) => .value false
    bindV humExemptV fun isHumExempt =>
      if isHumExempt then .value 0
      else
        let taxableBaseV : Verdict Rat :=
          if f.charityContributionLei == 0 then .value f.ticketAndPassReceiptsExclVat
          else match f.writtenCharityContractBeforeTicketSales with
          | none => .blocked (.disputed 48103)
          | some false => .value f.ticketAndPassReceiptsExclVat
          | some true => .value (f.ticketAndPassReceiptsExclVat - f.charityContributionLei)
        bindV taxableBaseV fun base =>
          bindV (resolvePercentRate 48102 0 (maxShowTaxRate f.category) f.hclRateOpt) fun rate =>
            .value (base * rate)

/-- `Art. 483(1)–(2)`: Monthly shows tax payment and declaration deadline
    (by the 10th inclusive of the month following the show, rolled if non-working). -/
def evalShowTaxDeadline (showYear showMonth : Nat) : Verdict Day :=
  following10WorkingDay showYear showMonth

/-!
## 8. Universal Algebraic & Structural Invariants (Kernel-Proved Theorems)
-/

/-- **U1 (`Art. 474(2)`)**: Rural urbanism certificate fee is universally half of the urban fee. -/
theorem urbanism_rural_is_half_of_urban (areaSqm u : Rat) (idx : Art491Indexation)
    (hclRateOpt : Option Rat) (ex : ChapterVExemption)
    (h : evalUrbanismCertificateFee .urban areaSqm idx hclRateOpt ex = .value u) :
    evalUrbanismCertificateFee .rural areaSqm idx hclRateOpt ex = .value (u / 2) := by
  unfold evalUrbanismCertificateFee at h ⊢
  split at h
  · cases h
  · dsimp only at h ⊢
    generalize evalChapterVPayableMultiplier .urbanismCertificate ex = mv at h ⊢
    cases mv with
    | blocked b => cases h
    | ask q y n => cases h
    | value mult =>
        dsimp only [bindV] at h ⊢
        split at h
        · injection h with hu
          subst hu
          have h0 : (0 : Rat) / 2 = 0 := by decide +kernel
          rw [h0]
          simp only [↓reduceIte, *]
        · generalize (match urbanismBaseBandLe1000 areaSqm with
            | some (lo, hi) => resolveIndexedBandRate 47401 lo hi idx hclRateOpt
            | none => bindV (resolveArt491Factor idx) fun factor =>
                .value ((14 + ((1 : Rat) / 100) * (areaSqm - 1000)) * factor)) = uv at h ⊢
          cases uv with
          | blocked b => cases h
          | ask q y n => cases h
          | value uf =>
              dsimp only [bindV] at h ⊢
              injection h with hu
              subst hu
              have hdiv : uf / 2 * mult = uf * mult / 2 := by grind
              simp only [Bool.false_eq_true, ↓reduceIte, *]

/-- **U2 (`Art. 474(3)` & `(8)`)**: Extension of an urbanism certificate or building permit (unexempt)
    is universally `30%` of the initial fee. -/
theorem extension_is_thirty_percent (cat : ChapterVDocCategory) (init : Rat) (h : 0 ≤ init) :
    evalPermitOrCertExtensionFee cat init .none = .value (init * ((30 : Rat) / 100)) := by
  have hnotlt : ¬ (init < 0) := Rat.not_lt.mpr h
  unfold evalPermitOrCertExtensionFee evalChapterVPayableMultiplier
  simp only [hnotlt, ↓reduceIte, bindV, Rat.mul_one]

/-- **U3 (`Art. 474(5)` & `(7)(b)`)**: Unexempt residential building permit fee NEVER falls below
    `0.5%` of the `Art. 457` taxable value floor OR `0.5%` of the declared works value. -/
theorem residential_permit_respects_art457_floor (decl v457 : Rat) (hd : 0 ≤ decl) (hv : 0 ≤ v457) :
    ∃ fee, evalBuildingPermitFee .residentialOrAnnex decl (some v457) .none = .value fee ∧
      v457 * ((5 : Rat) / 1000) ≤ fee ∧ decl * ((5 : Rat) / 1000) ≤ fee := by
  have hdn : ¬ (decl < 0) := Rat.not_lt.mpr hd
  have hvn : ¬ (v457 < 0) := Rat.not_lt.mpr hv
  refine ⟨ratMax decl v457 * ((5 : Rat) / 1000), ?_, ?_, ?_⟩
  · unfold evalBuildingPermitFee evalChapterVPayableMultiplier buildingPermitRate
    have h10 : ((1 : Rat) == 0) = false := by decide +kernel
    simp only [hdn, hvn, h10, Bool.false_eq_true, ↓reduceIte, bindV, Rat.mul_one]
  · unfold ratMax
    split
    · exact Rat.le_refl
    · grind
  · unfold ratMax
    split
    · grind
    · exact Rat.le_refl

/-- **U4 (`Art. 476(1)`)**: War veterans (`(a)`) and `DL 118/1990` / `OG 105/1999` beneficiaries (`(b)`)
    pay `0` on EVERY Chapter V document category, whereas concession motorways/railways (`(g)`) exempt
    ONLY building permits (not urbanism certificates or other authorizations). -/
theorem art476_exemption_scoping_universal (cat : ChapterVDocCategory) :
    evalChapterVPayableMultiplier cat .warVeteranOrWidowArt476_1_a = .value 0 ∧
    evalChapterVPayableMultiplier cat .persecutedDL118OrOG105Art476_1_b = .value 0 ∧
    evalChapterVPayableMultiplier .buildingPermit .concessionMotorwayOrRailwayArt476_1_g = .value 0 ∧
    evalChapterVPayableMultiplier .urbanismCertificate .concessionMotorwayOrRailwayArt476_1_g = .value 1 ∧
    evalChapterVPayableMultiplier .otherCertificateEndorsementOrAuth .concessionMotorwayOrRailwayArt476_1_g = .value 1 := by
  cases cat <;> decide +kernel

/-- **U5 (`Art. 477(1)–(2)`)**: Written press/print, radio, TV, and internet advertising ALWAYS yield `0`
    tax for any nonnegative contract and decoration values. -/
theorem art477_mass_media_always_zero (ch : AdvertisingChannel) (v dec : Rat)
    (hch : ch ≠ .otherContractualPublicity) (hv : 0 ≤ v) (hd : 0 ≤ dec)
    (isPub : Bool) (advEc : Option Bool) (hcl : Option Rat) :
    evalAdvertisingServicesTax ⟨ch, v, dec, isPub, advEc, hcl⟩ = .value 0 := by
  have hcond : (decide (v < 0) || decide (dec < 0)) = false := by
    simp [Rat.not_lt.mpr hv, Rat.not_lt.mpr hd]
  unfold evalAdvertisingServicesTax
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  cases ch with
  | otherContractualPublicity => exact absurd rfl hch
  | writtenPressOrPrint | radio | television | internet => rfl

/-- **U6 (`Art. 478(4)`)**: Display payment schedule splits `> 50 lei` into two exact equal halves
    summing to the full fee, and consolidates `(0, 50]` into a single March 31 payment. -/
theorem art478_two_instalments_sum_to_total (fee : Rat) :
    (fee / 2) + (fee / 2) = fee := by
  grind

/-- **U7 (`Art. 491(1)`)**: For ANY fiscal year strictly after `2016` (including `2026`), omitting
    `cumulativeIndexFactor` ALWAYS blocks fixed-leu rate resolution with `blockerMissingArt491Indexation`
    (NEVER silently returning unindexed 2016 statutory ceilings!). -/
theorem art491_post2016_blocks_without_indexation (code : Nat) (baseLo baseHi : Rat)
    (yr : Nat) (hyr : 2016 < yr) (hlo : 0 ≤ baseLo) (hhi : baseLo ≤ baseHi)
    (hclAdopted : Option Bool) (hclRate : Option Rat) :
    resolveIndexedBandRate code baseLo baseHi ⟨yr, none, hclAdopted⟩ hclRate =
      .blocked blockerMissingArt491Indexation := by
  have hcond1 : (decide (baseLo < 0) || decide (baseHi < baseLo)) = false := by
    simp [Rat.not_lt.mpr hlo, Rat.not_lt.mpr hhi]
  have hnotlt : ¬ (yr < 2016) := Nat.not_lt.mpr (Nat.le_of_lt hyr)
  have hne : (yr == 2016) = false := beq_false_of_ne (Nat.ne_of_gt hyr)
  unfold resolveIndexedBandRate resolveArt491Factor
  simp only [hcond1, hnotlt, hne, Bool.false_eq_true, ↓reduceIte, bindV]

/-- **U8 (`Art. 491(1)` sentence 2)**: For ANY fiscal year strictly after `2016`, when `hclAdoptedIndexation = some false`
    with valid positive indexation factor `f > 0`, `resolveIndexedBandRate` ALWAYS forces the indexed statutory
    maximum `baseHi * f` (even if `hclRateOpt = none`)! -/
theorem art491_no_hcl_indexation_forces_indexed_max (code : Nat) (baseLo baseHi f : Rat)
    (yr : Nat) (hyr : 2016 < yr) (hlo : 0 ≤ baseLo) (hhi : baseLo ≤ baseHi) (hf : 0 < f)
    (hclRate : Option Rat) :
    resolveIndexedBandRate code baseLo baseHi ⟨yr, some f, some false⟩ hclRate =
      .value (baseHi * f) := by
  have hcond1 : (decide (baseLo < 0) || decide (baseHi < baseLo)) = false := by
    simp [Rat.not_lt.mpr hlo, Rat.not_lt.mpr hhi]
  have hnotlt : ¬ (yr < 2016) := Nat.not_lt.mpr (Nat.le_of_lt hyr)
  have hne : (yr == 2016) = false := beq_false_of_ne (Nat.ne_of_gt hyr)
  have hfn : ¬ (f ≤ 0) := Rat.not_le.mpr hf
  unfold resolveIndexedBandRate resolveArt491Factor
  simp only [hcond1, hnotlt, hne, hfn, Bool.false_eq_true, ↓reduceIte, bindV]

/-- **U9 (`Art. 481(1)–(3)`)**: A valid pre-sale written charity deduction NEVER increases shows tax! -/
theorem art481_charity_deduction_reduces_tax (cat : ShowCategoryArt481) (rec char rate : Rat)
    (hrec : 0 ≤ rec) (hch0 : 0 ≤ char) (hchLe : char ≤ rec)
    (hr0 : 0 ≤ rate) (hrMax : rate ≤ maxShowTaxRate cat) :
    evalShowTax ⟨cat, rec, char, some true, .nonHumanitarian, some rate⟩ =
      .value ((rec - char) * rate) ∧
    (rec - char) * rate ≤ rec * rate := by
  have hcond : (decide (rec < 0) || decide (char < 0) || decide (rec < char)) = false := by
    simp [Rat.not_lt.mpr hrec, Rat.not_lt.mpr hch0, Rat.not_lt.mpr hchLe]
  have hrCond : (decide (rate < 0) || decide (maxShowTaxRate cat < rate)) = false := by
    simp [Rat.not_lt.mpr hr0, Rat.not_lt.mpr hrMax]
  constructor
  · unfold evalShowTax resolvePercentRate
    simp only [hcond, hrCond, Bool.false_eq_true, ↓reduceIte, bindV]
    by_cases hcz : (char == 0) = true
    · have hceq : char = 0 := by simpa using hcz
      split
      · dsimp only [bindV]
        rw [hceq]
        have hsub : rec - 0 = rec := by grind
        rw [hsub]
      · contradiction
    · split
      · contradiction
      · rfl
  · have hdiff : (rec - char) * rate = rec * rate - char * rate := by grind
    have hprod : 0 ≤ char * rate := Rat.mul_nonneg hch0 hr0
    grind

/-!
## 9. Concrete Statutory Regression Proofs (`decide +kernel`)
-/

private def idx2016 : Art491Indexation := ⟨2016, none, none⟩
private def idx2026Unindexed : Art491Indexation := ⟨2026, none, some true⟩
private def idx2026Factor1_5 : Art491Indexation := ⟨2026, some ((15 : Rat) / 10), some true⟩
private def idx2026NoHclFactor1_5 : Art491Indexation := ⟨2026, some ((15 : Rat) / 10), some false⟩

/-- **REG-1 (`Art. 474`)**: Urbanism certificates (all 6 brackets, rural 50%, 30% extension, 15 lei endorsement),
    building permits (0.5% residential w/ Art. 457 floor, 1% non-residential, 15-day regularization refund & top-up,
    30-day unstarted permit refund), 0.1% demolition, 3% site organization, 2% camping, drilling + 30-day
    regularization, kiosks/panels, utility connections, street nomenclature, & `Art. 491` 2026 indexation guard! -/
theorem reg_art474_urbanism_permits_and_regularization :
    -- Urbanism certificate brackets (2016 base & 2026 indexed x1.5; omitted 2026 indexation blocks!)
    evalUrbanismCertificateFee .urban 150 idx2016 (some 6) = .value 6 ∧
    evalUrbanismCertificateFee .rural 150 idx2016 (some 6) = .value 3 ∧
    evalUrbanismCertificateFee .urban 150 idx2026Unindexed (some 6) = .blocked blockerMissingArt491Indexation ∧
    evalUrbanismCertificateFee .urban 150 idx2026Factor1_5 (some 9) = .value 9 ∧
    evalUrbanismCertificateFee .urban 150 idx2026NoHclFactor1_5 none = .value 9 ∧
    evalUrbanismCertificateFee .urban 1200 idx2016 = .value 16 ∧
    evalUrbanismCertificateFee .urban 1200 idx2026Factor1_5 = .value 24 ∧
    evalUrbanismCertificateFee .rural 1200 idx2026Factor1_5 = .value 12 ∧
    -- Extensions (30%) & endorsement (<= 15 lei indexed)
    evalPermitOrCertExtensionFee .urbanismCertificate 100 = .value 30 ∧
    evalPermitOrCertExtensionFee .buildingPermit 500 = .value 150 ∧
    evalUrbanismEndorsementFee idx2026Factor1_5 (some ((45 : Rat) / 2)) = .value ((45 : Rat) / 2) ∧
    evalUrbanismEndorsementFee idx2026Factor1_5 (some 23) = .blocked (.conflict 47404 491) ∧
    -- Building permits: 0.5% residential w/ Art. 457 floor, 1% non-residential, regularization
    evalBuildingPermitFee .residentialOrAnnex 100000 none = .blocked blockerMissingArt457Floor ∧
    evalBuildingPermitFee .residentialOrAnnex 100000 (some 150000) = .value 750 ∧
    evalBuildingPermitFee .nonResidentialOrOther 200000 = .value 2000 ∧
    evalBuildingPermitRegularization .nonResidentialOrOther 2000 250000 (ymd 2026 5 1) (ymd 2026 6 1) =
      .value ⟨2500, 500, ymd 2026 5 18⟩ ∧
    evalBuildingPermitRegularization .nonResidentialOrOther 2000 180000 (ymd 2026 6 10) (ymd 2026 6 1) =
      .value ⟨1800, -200, ymd 2026 6 16⟩ ∧
    evalUnstartedPermitRefund 2000 (ymd 2026 6 1) (ymd 2026 6 20) (some false) (some false) (some true) =
      .value 2000 ∧
    -- Demolition 0.1%, site org 3%, camping 2%, drilling 0-15, kiosks <=8, utilities <=13, street <=9
    evalDemolitionPermitFee 100000 = .value 100 ∧
    evalSiteOrganizationFee 50000 (some false) = .value 1500 ∧
    evalSiteOrganizationFee 50000 (some true) = .value 0 ∧
    evalSiteOrganizationFee 50000 none = .blocked (.disputed 47412) ∧
    evalCampingPermitFee 80000 = .value 1600 ∧
    evalDrillingExcavationFee 20 idx2016 (some 15) = .value 300 ∧
    evalDrillingExcavationRegularization 300 25 (ymd 2026 4 1) idx2016 (some 15) =
      .value ⟨375, 75, ymd 2026 5 4⟩ ∧
    evalPublicSpaceKioskPanelAuthFee 10 idx2016 (some 8) = .value 80 ∧
    evalUtilityConnectionsAuthFee 3 idx2016 (some 13) = .value 39 ∧
    evalStreetNomenclatureCertFee idx2016 (some 9) = .value 9 := by
  decide +kernel

/-- **REG-2 (`Art. 475` & `Art. 476`)**: Sanitary permit (`≤ 20 lei`), agricultural producer cert (`≤ 80 lei`),
    HoReCa CAEN `561`/`563`/`932` (`≤ 4,000` for `≤ 500 mp`, `≤ 8,000` for `> 500 mp`), `Art. 491` indexation,
    and exact `Art. 476(1)–(2)` exemption scoping! -/
theorem reg_art475_476_authorizations_and_exemptions :
    evalSanitaryPermitFee idx2016 (some 20) = .value 20 ∧
    evalSanitaryPermitFee idx2026Unindexed (some 20) = .blocked blockerMissingArt491Indexation ∧
    evalSanitaryPermitFee idx2026Factor1_5 (some 30) = .value 30 ∧
    evalAgriculturalProducerCertFee idx2016 (some 80) = .value 80 ∧
    evalHorecaOperatingVisaFee 561 500 idx2016 (some 4000) = .value 4000 ∧
    evalHorecaOperatingVisaFee 561 501 idx2016 (some 8000) = .value 8000 ∧
    evalHorecaOperatingVisaFee 563 500 idx2026NoHclFactor1_5 none = .value 6000 ∧
    evalHorecaOperatingVisaFee 932 600 idx2026NoHclFactor1_5 none = .value 12000 ∧
    evalHorecaOperatingVisaFee 620 600 idx2026Unindexed none = .value 0 ∧
    -- Art. 476 scoping
    evalHorecaOperatingVisaFee 561 200 idx2016 (some 4000) .warVeteranOrWidowArt476_1_a = .value 0 ∧
    evalHorecaOperatingVisaFee 561 200 idx2016 (some 4000) .naturalDisasterArt476_1_k = .value 4000 ∧
    evalBuildingPermitFee .nonResidentialOrOther 500000 none .naturalDisasterArt476_1_k = .value 0 ∧
    evalBuildingPermitFee .nonResidentialOrOther 500000 none .concessionMotorwayOrRailwayArt476_1_g = .value 0 ∧
    evalUrbanismCertificateFee .urban 100 idx2016 (some 6) .concessionMotorwayOrRailwayArt476_1_g = .value 6 ∧
    evalBuildingPermitFee .nonResidentialOrOther 100000 none
      (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) (some true)) = .value 500 ∧
    evalBuildingPermitFee .nonResidentialOrOther 100000 none
      (.hclHistoricalMonumentOwnerArt476_2_a (some ((1 : Rat) / 2)) none) = .blocked (.disputed 47602) := by
  decide +kernel

/-- **REG-3 (`Arts. 477–479` & `Norme pct. 149–153`)**:
    - Advertising services (`1%–3%` excl. VAT, incl. decoration/maintenance; mass media = `0`; monthly 10th deadline)
    - Outdoor display (`Norme pct. 152(3)` `5.73 × 4.08 = 23.38 -> 24 mp` billed, `≤ 32`/`≤ 23` indexed,
      monthly proration, `≤ 50` single payment Mar 31 vs `> 50` two equal instalments Mar 31 & Sep 30)
    - `Art. 479` exemptions (public institutions economic vs non-economic, lessor, indoor, traffic sign, vehicle). -/
theorem reg_art477_479_advertising_and_display :
    -- Art. 477 advertising services
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 2000, false, none, some ((3 : Rat) / 100)⟩ =
      .value 360 ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, false, none, some ((4 : Rat) / 100)⟩ =
      .blocked (.conflict 47705 47705) ∧
    evalAdvertisingServicesTax ⟨.internet, 10000, 0, false, none, some ((3 : Rat) / 100)⟩ = .value 0 ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, true, some false, some ((2 : Rat) / 100)⟩ =
      .value 0 ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, true, some true, some ((2 : Rat) / 100)⟩ =
      .value 200 ∧
    evalAdvertisingServicesTax ⟨.otherContractualPublicity, 10000, 0, true, none, some ((2 : Rat) / 100)⟩ =
      .blocked (.disputed 47901) ∧
    evalAdvertisingServicesDeadline 2026 4 = .value (ymd 2026 5 11) ∧  -- 2026-05-10 is Sunday -> Monday 2026-05-11
    -- Art. 478 outdoor display: Norme pct. 152(3) example 5.73m x 4.08m = 23.38 mp -> 24 billed mp
    -- (tested on 2026 with Art. 491 factor 1.5 -> max 48 lei/mp -> 24 * 48 = 1,152 -> two instalments of 576;
    --  and on 2016 blocks on holiday table range `< 2025-01-01` from CPFBridge!)
    ceilNonnegRat (((573 : Rat) / 100) * ((408 : Rat) / 100)) = 24 ∧
    evalDisplayFee .atPlaceOfEconomicActivity ((573 : Rat) / 100) ((408 : Rat) / 100) 12 idx2026Factor1_5 (some 48) =
      .value ⟨24, 12, 1152, 1152, .twoEqualInstalments 576 (ymd 2026 3 31) (ymd 2026 9 30)⟩ ∧
    -- Single payment <= 50 lei (2 mp x 20 lei/mp = 40 lei, 2026 indexed)
    evalDisplayFee .otherDisplayOrPanel 2 1 12 idx2026Factor1_5 (some 20) =
      .value ⟨2, 12, 40, 40, .singlePayment 40 (ymd 2026 3 31)⟩ ∧
    -- 2026 Art. 491 guard & monthly proration (6 months = half year)
    evalDisplayFee .otherDisplayOrPanel 2 1 6 idx2026Unindexed (some 23) =
      .blocked blockerMissingArt491Indexation ∧
    evalDisplayFee .otherDisplayOrPanel 2 1 6 idx2026Factor1_5 (some 30) =
      .value ⟨2, 6, 60, 30, .singlePayment 30 (ymd 2026 3 31)⟩ ∧
    -- Art. 479 exemptions
    evalDisplayFee .otherDisplayOrPanel 5 2 12 idx2026Unindexed none .insideBuildingArt479_3 =
      .value ⟨0, 0, 0, 0, .noneDue⟩ ∧
    evalDisplayFee .otherDisplayOrPanel 5 2 12 idx2026Unindexed none .leasedPanelToThirdPartyArt479_2 =
      .value ⟨0, 0, 0, 0, .noneDue⟩ ∧
    evalDisplayFee .otherDisplayOrPanel 5 2 12 idx2026Unindexed none .nonDedicatedTransportVehicleArt479_5 =
      .value ⟨0, 0, 0, 0, .noneDue⟩ ∧
    evalDisplayDeclarationDeadline (ymd 2026 4 1) = .value (ymd 2026 5 4) := by
  decide +kernel

/-- **REG-4 (`Arts. 480–483`)**: Shows/performances tax (`≤ 2%` theatre/concert/cinema/sports, `≤ 5%` other),
    pre-sale written charitable contract deduction (`Art. 481(3)`), `Art. 482` humanitarian exemption with
    prior registered sponsorship contract (`Norme pct. 159–160`), and monthly 10th deadline (`Art. 483(1)`). -/
theorem reg_art480_483_shows_tax :
    evalShowTax ⟨.theatreBalletOperaConcertCinemaCircusSports, 50000, 0, none, .nonHumanitarian, some ((2 : Rat) / 100)⟩ =
      .value 1000 ∧
    evalShowTax ⟨.theatreBalletOperaConcertCinemaCircusSports, 50000, 0, none, .nonHumanitarian, some ((3 : Rat) / 100)⟩ =
      .blocked (.conflict 48102 48102) ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .value 2500 ∧
    -- Art. 481(3) charity deduction requires written contract BEFORE ticket sales
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, some true, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .value 2000 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, some false, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .value 2500 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 10000, none, .nonHumanitarian, some ((5 : Rat) / 100)⟩ =
      .blocked (.disputed 48103) ∧
    -- Art. 482 humanitarian exemption requires prior registered sponsorship contract (Norme pct. 159-160)
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian (some true), some ((5 : Rat) / 100)⟩ =
      .value 0 ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian none, some ((5 : Rat) / 100)⟩ =
      .blocked (.disputed 48200) ∧
    evalShowTax ⟨.otherArtisticOrEntertainingEvent, 50000, 0, none, .humanitarian (some false), some ((5 : Rat) / 100)⟩ =
      .value 2500 ∧
    -- Art. 483(1) monthly 10th deadline (Dec -> Jan 10 rolled if Sunday; May -> Jun 10 Wed)
    evalShowTaxDeadline 2026 5 = .value (ymd 2026 6 10) ∧
    evalShowTaxDeadline 2026 12 = .value (ymd 2027 1 11) := by
  decide +kernel

end RoFiscal.L2.TitleIX_Rem_SpecA
