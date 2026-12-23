-- ABOUTME: Implements Title VIII Section 4 (Arts. 349-353) alcohol product classification, small-producer annual obligations/clawbacks, and small-distillery per-person 50 L net ceiling/cutoff.
-- ABOUTME: Pins all 38 active Arts. 349-353 leaves against RoFiscal.Generated.CF.T09.tree with dated statutory Annex 1 rates, CPF Art. 75 deadline adjustment, OG 4/2022 commencement, and kernel-checked proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Excise
import RoFiscal.Articles.Art342

namespace RoFiscal.Articles.TitleVIII

open RoFiscal.Core
open RoFiscal.Parameters.Excise

/-- Alcohol product classification with statutory ABV validation (`Arts. 349–353` — remediates **D6** & **F11**). -/
inductive AlcoholProduct where
  /-- Beer by its degrees Plato as written on the sales label (`HG 1/2016 pct. 5(1)(a)`). From 1 January 2031
      the degree counts every ingredient, including those added after fermentation (`Art. 343(12)`, added by
      `OG nr. 4/2022 art. I pct. 24` with `art. III alin. (5)`); the excise formula stays the same. -/
  | beer (platoDegrees : Rat)
  | stillWine
  | sparklingWine
  | fermented (abvPercent : Rat) (isSparkling : Bool) (isCiderHidromelBerryRecipe : Bool)
  | sparklingApplePearCider (abvPercent : Rat)   -- Art. 351(5): >= 3 bar apple/pear cider (Annex 1 row 3.2.1 if < 8.5%)
  | sparklingMead (abvPercent : Rat)             -- Art. 351(4): mead under NC 2206 00 39 (Annex 1 row 3.1.2 if < 8.5%)
  | intermediateProduct
  | ethylAlcohol (abvPercent : Rat)
deriving DecidableEq, Repr

/-- Standard Annex 1 alcohol unit rate on `day` (validated for `Art. 351(1), (1^2)` `< 8.5% vol` cap — remediates **D6**).
    `Art. 342(1^8), (1^9)`: the level is the one in Annex 1, without CPI indexation. -/
def standardAlcoholUnitRate (day : Day) (prod : AlcoholProduct) : Verdict Rat :=
  match prod with
  | .beer plato =>
      if plato < 0 then .blocked (.conflict 349 349)
      else exciseLevelOn beerExcise day
  | .stillWine => exciseLevelOn stillWineExcise day
  | .sparklingWine => exciseLevelOn sparklingWineExcise day
  | .fermented abv isSparkling isSpecialRecipe =>
      if abv ≤ (12 : Rat) / 10 || abv > 15 then .blocked (.conflict 351 352)
      else if isSparkling then
        -- Annex 1 row 3.2. Under 8.5% vol (Art. 351(1^2)) the recipe alone does not give the row: mead is in row 3.1.2
        -- (Art. 351(4), NC 2206 00 39), apple/pear cider in row 3.2.1 (Art. 351(5)), a forest-fruit beverage in row 3.2.
        if isSpecialRecipe && decide (abv < (85 : Rat) / 10) then .blocked (.disputed 3514)
        else exciseLevelOn sparklingFermentedBeverageExcise day
      else if isSpecialRecipe && decide (abv < (85 : Rat) / 10) then
        -- Art. 351(1^2), (3), (4): still cider / hidromel / forest-fruit < 8.5% vol -> Annex 1 pct. 3.1.1-3.1.3
        exciseLevelOn ciderAndMeadExcise day
      else
        exciseLevelOn stillFermentedBeverageExcise day
  | .sparklingApplePearCider abv | .sparklingMead abv =>
      -- Art. 351(1^2), (4), (5): sparkling apple/pear cider (>= 3 bar) or mead < 8.5% vol -> Annex 1 row 3.2.1 or
      -- 3.1.2; else row 3.2
      if abv ≤ (12 : Rat) / 10 || abv > 15 then .blocked (.conflict 351 352)
      else if decide (abv < (85 : Rat) / 10) then
        exciseLevelOn ciderAndMeadExcise day
      else
        exciseLevelOn sparklingFermentedBeverageExcise day
  | .intermediateProduct => exciseLevelOn intermediateProductExcise day
  | .ethylAlcohol abv =>
      if abv ≤ 0 || abv > 100 then .blocked (.conflict 353 353)
      else exciseLevelOn ethylAlcoholExcise day

end RoFiscal.Articles.TitleVIII

namespace RoFiscal.Articles.Art349_353

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (nextWorkingDay roHolidaysFullSpan holidayTableMinDay holidayTableMaxDay)
open RoFiscal.Parameters.Excise

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 38 active leaves across Title VIII Section 4 (`Arts. 349–353`, Legea 227/2015, 10 Dec 2026 snapshot)
pinned and kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art349_353Cites : List Cite := [
  { art := 34900, para :=  100, textSha := 0x177da52d658d3740661667ffbdf4132934d57da4d7f8ad15d501e129dc6954ef }, -- Art. 349(1)
  { art := 34900, para :=  200, textSha := 0xd47902dd68ea744b3b51cfa003b498e7877a8f8a20629e8435274af023dbad76 }, -- Art. 349(2)
  { art := 34900, para :=  300, textSha := 0x742051df1e036f42d8649eeda2c5aeaa9f948fa7cdb1512577b5393f278c4d94 }, -- Art. 349(3)
  { art := 34900, para :=  400, textSha := 0x8b5c2fdcfc53b65dc39ae28f141a096c304f80e530a282dedbc92fc6ddc8c912 }, -- Art. 349(4)
  { art := 34900, para :=  500, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 349(5)
  { art := 34900, para :=  600, textSha := 0x828336eaaa776e27dabf497688f63ce1b213f9d2a6759af58167a704472ea822 }, -- Art. 349(6)
  { art := 34900, para :=  700, textSha := 0xa9107a487829f42315162f593f3e0240f9f645d6d65c54b587988118f41b43f0 }, -- Art. 349(7)
  { art := 35000, para :=  100, textSha := 0xf59c5529b69f009b3b69c02c04758c568fa4da0984ee0e79488af875c6f0fe2f }, -- Art. 350(1)
  { art := 35000, para :=  200, textSha := 0x3e270742ee72dcc89c943136e02256dcdfb5de07443c1402aab403a332cde564 }, -- Art. 350(2)
  { art := 35000, para :=  300, textSha := 0x4ce2cf461b65cdffb69088d1ca354495378c9019ee6267d441762afa91f53c75 }, -- Art. 350(3)
  { art := 35000, para :=  400, textSha := 0x55190d88427cf877cccf0c9cc50912480c1c5eada97da6db6c964eab1052121f }, -- Art. 350(4)
  { art := 35000, para :=  500, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 350(5)
  { art := 35000, para :=  600, textSha := 0x4854e396488ee65f445d4a0b89ccfff8558db08cbd2b93f1937e3d929da1671f }, -- Art. 350(6)
  { art := 35000, para :=  700, textSha := 0xa9107a487829f42315162f593f3e0240f9f645d6d65c54b587988118f41b43f0 }, -- Art. 350(7)
  { art := 35100, para :=  100, textSha := 0x167c2186e8a3f9e7a6e642e7955e552597de392df36fce185b5b28153e4df96f }, -- Art. 351(1)
  { art := 35100, para :=  101, textSha := 0x3c52d5ee0c73eac548ef354d3e25a8435b22b8fada6262f57256fc89a50814a1 }, -- Art. 351(1^1)
  { art := 35100, para :=  102, textSha := 0x94df94104e4e0d2c2bec216a6ce623fe57a9a15cc824f27bf7161a8a0f1c5056 }, -- Art. 351(1^2)
  { art := 35100, para :=  300, textSha := 0x6e2c54556849a03af57fbef145ae3f51d0220270e8c208204cd7430044ceca31 }, -- Art. 351(3)
  { art := 35100, para :=  400, textSha := 0x32a1c9f5d65a076d068b0ded8379332573458d8b978b0032fee9893c6992a979 }, -- Art. 351(4)
  { art := 35100, para :=  500, textSha := 0x9e23cbba896cce3a6927ed6cdea68bb8668ec52fbc5a9d9fce117aae5f4d9b6c }, -- Art. 351(5)
  { art := 35100, para :=  600, textSha := 0x9e02868fada928c162f6145fc78fa64cf0843e31c77972905aed7e12163915bd }, -- Art. 351(6)
  { art := 35100, para :=  700, textSha := 0x0ace751957f7976bcc21dcc567f25b9aeab296ab9a535b11175aec920c44a85c }, -- Art. 351(7)
  { art := 35100, para :=  800, textSha := 0xa52890dc0577439ffe546e7dfd2d5610658381e61778c74b13dccb7447c07f4e }, -- Art. 351(8)
  { art := 35100, para :=  900, textSha := 0xbb17266a0f92eedfc3767433c4d0f95f4ce9d9eb7183e638c6ba4c36deeef7e9 }, -- Art. 351(9)
  { art := 35100, para := 1000, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 351(10)
  { art := 35100, para := 1100, textSha := 0xfc56fc6d8c3073fe90d33745a2576c711be9bc9a2933a787ba752988fb8aaf60 }, -- Art. 351(11)
  { art := 35100, para := 1200, textSha := 0xa9107a487829f42315162f593f3e0240f9f645d6d65c54b587988118f41b43f0 }, -- Art. 351(12)
  { art := 35200, para :=  100, textSha := 0x607bbac8e52b2cbd5d1a41904119a8872da154a10ca67674f8616865f21c7b5e }, -- Art. 352(1)
  { art := 35200, para :=  200, textSha := 0x7d145a7ab2536b5434ed0def7e861b0dc81e2882dd5fcddf7e94088554085059 }, -- Art. 352(2)
  { art := 35300, para :=  100, textSha := 0xad0ba2fdc4a82a3a72025143b23d63b4ae9c93dff7789eb00a76ac5cf8aa6e4c }, -- Art. 353(1)
  { art := 35300, para :=  200, textSha := 0xc1ce55ae1040c7b937afbf08a54709a59b3aba03c7873f4dcf22cc8f99e64941 }, -- Art. 353(2)
  { art := 35300, para :=  300, textSha := 0xd0ab48e6f096bcab53e2df903dc53dc0cd596df01397283b2b4ff3b2e0ba8a36 }, -- Art. 353(3)
  { art := 35300, para :=  400, textSha := 0xfc60b9bd8f6616013c91e3b94e3c570112bde2199146a567199824e3ebf41ada }, -- Art. 353(4)
  { art := 35300, para :=  500, textSha := 0xf960ca5249aa9becccb9c8ce7113524c39038b7a836a99466598da90bdb4f4fb }, -- Art. 353(5)
  { art := 35300, para :=  600, textSha := 0x32c273d1af9ede53f32ee7eb23842c36c579b67c87ef0e28859fc9a25604896f }, -- Art. 353(6)
  { art := 35300, para :=  700, textSha := 0x68154198759f96700da70fb7768fe5b0720bdbe03fd5d0b13d8063e09c768869 }, -- Art. 353(7)
  { art := 35300, para :=  800, textSha := 0xcf252a8a3728588a5b6c1d02f7124f07fa4a675d4a1171c86d46585907684387 }, -- Art. 353(8)
  { art := 35300, para :=  900, textSha := 0xee928f5caf4620a56d67677b148f835f209d9435c5c08ebbf07e9392b3c4e4e7 }  -- Art. 353(9)
]

theorem art349_353_cites_count : art349_353Cites.length = 38 := by
  decide +kernel

theorem art349_353_cites_fresh :
    art349_353Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art349_353_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 35000, para := 100, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Typed Outcomes & Calendar Helpers
-/

inductive Section4BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Section4DateStatus where
  | determined (day : Day)
  | outside2025_2032HolidayTable
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Section4QtyStatus where
  | determined (qty : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Section4AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

private def firstOfMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  ymd y m 1

private def firstOfNextMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  if m == 12 then ymd (y + 1) 1 1
  else ymd y (m + 1) 1

private def cpfAdjustedDeadline (nominal : Day) : Section4DateStatus :=
  if holidayTableMinDay ≤ nominal && nominal ≤ holidayTableMaxDay then
    .determined (nextWorkingDay nominal roHolidaysFullSpan)
  else
    .outside2025_2032HolidayTable

private def optAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-!
## 3. Unified Section 4 Alcohol Classification (`Arts. 349(1), 350(1), 351(1)-(6), 352(1)-(2), 353(1)`)
-/

inductive Section4CnCode where
  | cn2203Beer
  | cn2204SparklingList
  | cn2204Other
  | cn2205
  | cn2206_00_31
  | cn2206_00_39
  | cn2206_00_59
  | cn2206_00_89
  | cn2206Other
  | cn2207Or2208
  | otherCnCode
deriving DecidableEq, Repr

inductive Section4FermentedSpecialty where
  | noneOrGeneric
  | appleOrPearCider
  | meadFromHoneySolution
  | forestFruitBeverage
deriving DecidableEq, Repr

inductive Section4AlcoholClass where
  | beerArt349
  | stillWineArt350
  | sparklingWineArt350
  | stillFermentedArt351
  | sparklingFermentedArt351
  | intermediateProductArt352_1
  | intermediateProductReclassifiedArt352_2
  | ethylAlcoholArt353
  | outsideSection4
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Section4FermentedAnnex1Pos where
  | pos3_1_1StillApplePearCider
  | pos3_1_2Mead
  | pos3_1_3ForestFruit
  | pos3_1OtherStillFermented
  | pos3_2_1SparklingApplePearCider
  | pos3_2OtherSparklingFermented
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Section4ClassifyStatus where
  | classified
  | referOverlapConflictArt349VsArt353
  | referPressureNotMeasuredAt20C
  | referConflictingCnAndPressure
  | referInconsistentCiderOrCnFacts
  | referFlavorCharacterJudgmentArt351_1_1
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Section4AlcoholFacts where
  cnCode : Section4CnCode
  abvPct : Rat
  isBeerNonAlcoholicMix : Option Bool
  obtainedFromFreshGrapesOrGrapeMustArt350 : Option Bool
  entirelyFromFermentation : Option Bool
  obtainedWithoutEnrichment : Option Bool
  mushroomStopperTied : Option Bool
  co2PressureBar : Option Rat
  co2PressureMeasuredAt20C : Option Bool
  fermentedSpecialty : Section4FermentedSpecialty
  fromPermittedArt351_1_1Substrate : Option Bool
  addedProhibitedAlcoholArt351_1_1 : Option Bool
  addedFlavoringsPresent : Option Bool
  flavorCarrierAbvIncreasePct : Option Rat
  flavorChangedOriginalCharacterArt351_1_1 : Option Bool
  isPotableSpirituousBeverage : Option Bool
  containsIncorporatedCn2207Or2208 : Option Bool
  incorporated2207_2208ComponentAbvPct : Option Rat
deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Section4AlcoholResult where
  status : Section4ClassifyStatus
  alcoholClass : Section4AlcoholClass
  fermentedAnnex1Position : Section4FermentedAnnex1Pos
  inArt335Para2LitA : Section4BoolStatus
  pressure20CVerified : Section4BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def isCn2204Or2205 : Section4CnCode → Bool
  | .cn2204SparklingList | .cn2204Other | .cn2205 => true
  | _ => false

private def isCn2204SparklingOr2205 : Section4CnCode → Bool
  | .cn2204SparklingList | .cn2205 => true
  | _ => false

private def isCn2206 : Section4CnCode → Bool
  | .cn2206_00_31 | .cn2206_00_39 | .cn2206_00_59 | .cn2206_00_89 | .cn2206Other => true
  | _ => false

private def isMeadCnCode : Section4CnCode → Bool
  | .cn2206_00_59 | .cn2206_00_89 | .cn2206_00_39 => true
  | _ => false

private def toBoolOutcome : Option Bool → Section4BoolStatus
  | some true => .yes
  | some false => .no
  | none => .notApplicable

private def mkCls
    (cls : Section4AlcoholClass)
    (pos : Section4FermentedAnnex1Pos := .notApplicable)
    (p20 : Section4BoolStatus := .notApplicable) : Section4AlcoholResult :=
  { status := .classified
  , alcoholClass := cls
  , fermentedAnnex1Position := pos
  , inArt335Para2LitA := if cls == .outsideSection4 then .no else .yes
  , pressure20CVerified := p20
  , missingFacts := [] }

private def mkClsStatus
    (st : Section4ClassifyStatus)
    (p20 : Section4BoolStatus := .pendingEvidence) : Section4AlcoholResult :=
  { status := st
  , alcoholClass := if st == .invalidInput then .notApplicable else .pendingEvidence
  , fermentedAnnex1Position := if st == .invalidInput then .notApplicable else .pendingEvidence
  , inArt335Para2LitA := if st == .invalidInput then .notApplicable else .pendingEvidence
  , pressure20CVerified := if st == .invalidInput then .notApplicable else p20
  , missingFacts := [] }

/-- Deterministic Art. 351(1^1) eligibility gate for fermented beverages other than beer and wine:
    - Permitted substrate (fruits, berries, vegetables, honey-water solution, or juices thereof).
    - No prohibited added alcohol/alcoholic beverage.
    - Known significant character change (`flavorChangedOriginalCharacterArt351_1_1 = some true`) disqualifies even at 0% increase.
    - Flavor-carrier alcohol strictly <= 1.2% vol inclusive; absent carrier evidence is NOT treated as 0 unless wholly fermented or no flavourings added. -/
private inductive Art351_1_1Gate where
  | eligible
  | disqualifiedToArt352
  | referInconsistentEvidence
  | referCharacterJudgment
  | needsEvidence
deriving DecidableEq

/-- P2: True when `containsIncorporatedCn2207Or2208 = some true` declares an incorporated NC 2207/2208
    spirit component whose strength is either > 1.2% vol or unknown (`none`).
    - On NC 2204/2205 with `entirelyFromFermentation = some true`: contradicts Art. 350(1) ("entirely from fermentation").
    - On NC 2206 with `entirelyFromFermentation = some true`: checked in `checkArt351_1_1` against the finished-drink
      flavour-carrier increase `flavorCarrierAbvIncreasePct` (Art. 351(1^1) allows > 0 and <= 1.2% vol finished-drink
      increase from flavour-carrier alcohol regardless of the carrier's own strength). -/
private def hasIncorporatedSpiritOver1_2OrUnknown (f : Section4AlcoholFacts) : Bool :=
  f.containsIncorporatedCn2207Or2208 == some true &&
  match f.incorporated2207_2208ComponentAbvPct with
  | none => true
  | some c => decide ((12 : Rat) / 10 < c)

private def checkArt351_1_1 (f : Section4AlcoholFacts) : Art351_1_1Gate :=
  let substrateOk : Option Bool :=
    match f.fromPermittedArt351_1_1Substrate with
    | some b => some b
    | none =>
        match f.fermentedSpecialty with
        | .appleOrPearCider | .meadFromHoneySolution | .forestFruitBeverage => some true
        | .noneOrGeneric => none
  -- Inconsistent evidence: cannot both be wholly fermented AND have prohibited added alcohol.
  if f.entirelyFromFermentation == some true && f.addedProhibitedAlcoholArt351_1_1 == some true then
    .referInconsistentEvidence
  else
    -- Art. 351(1^1) flavour-carrier exception for NC 2206:
    -- Alcohol used to dissolve flavourings does not count as added alcohol when it raises the
    -- finished drink's ABV (`flavorCarrierAbvIncreasePct`) by > 0 and <= 1.2% vol, regardless of
    -- the carrier's own strength (`incorporated2207_2208ComponentAbvPct`).
    -- If an incorporated NC 2207/2208 spirit (> 1.2% or unknown) is declared alongside wholly fermented:
    --   * flavourings = false, or increase <= 0, or increase > 1.2% -> contradictory -> refer;
    --   * flavourings or increase omitted -> ask (needsEvidence);
    --   * flavourings = true and 0 < increase <= 1.2% -> lawful carrier, continue normal checks.
    let spiritContradiction : Option Art351_1_1Gate :=
      if f.entirelyFromFermentation == some true && hasIncorporatedSpiritOver1_2OrUnknown f then
        if f.addedFlavoringsPresent == some false then
          some .referInconsistentEvidence
        else match f.flavorCarrierAbvIncreasePct with
        | some v =>
            if decide (v ≤ 0) || decide ((12 : Rat) / 10 < v) then
              some .referInconsistentEvidence
            else if f.addedFlavoringsPresent == none then
              some .needsEvidence
            else
              none
        | none => some .needsEvidence
      else
        none
    match spiritContradiction with
    | some g => g
    | none =>
        match substrateOk with
        | some false => .disqualifiedToArt352
        | none => .needsEvidence
        | some true =>
            match f.addedProhibitedAlcoholArt351_1_1 with
            | some true => .disqualifiedToArt352
            | _ =>
                -- Known significant character change ALWAYS disqualifies under Art. 351(1^1), even at 0% carrier increase
                if f.flavorChangedOriginalCharacterArt351_1_1 == some true then
                  .disqualifiedToArt352
                else match f.flavorCarrierAbvIncreasePct with
                | some flavorInc =>
                    if decide ((12 : Rat) / 10 < flavorInc) then
                      .disqualifiedToArt352
                    else if decide (0 < flavorInc) then
                      match f.flavorChangedOriginalCharacterArt351_1_1 with
                      | some true => .disqualifiedToArt352
                      | some false =>
                          match f.addedProhibitedAlcoholArt351_1_1 with
                          | some false => .eligible
                          | _ => .needsEvidence
                      | none => .referCharacterJudgment
                    else
                      -- Explicit 0% carrier alcohol: if non-alcoholic flavourings were added (or unknown), check character / ask!
                      if f.addedFlavoringsPresent == some true && f.flavorChangedOriginalCharacterArt351_1_1 == none then
                        .referCharacterJudgment
                      else if f.addedFlavoringsPresent == none && f.flavorChangedOriginalCharacterArt351_1_1 == none then
                        .needsEvidence
                      else match f.addedProhibitedAlcoholArt351_1_1 with
                      | some false => .eligible
                      | _ => .needsEvidence
                | none =>
                    -- P2-5: NEVER treat omitted addedFlavoringsPresent as "none" even when entirelyFromFermentation = true,
                    -- because non-alcoholic flavourings can still cause a significant character change under Art. 351(1^1)!
                    if f.addedFlavoringsPresent == some false then
                      match f.addedProhibitedAlcoholArt351_1_1 with
                      | some false => .eligible
                      | _ => .needsEvidence
                    else
                      .needsEvidence

/-- Evaluates Art. 351 (still or sparkling fermented) -> Art. 352(2) -> Art. 352(1) cascade.
    `hg11_2StillFromSparklingCn` preserves HG pct. 11(2)'s <= 13% strength band so a 12% non-wholly-fermented
    product at 2 bar reclassifies under Art. 352(2)(a) rather than dropping to Art. 352(1).
    Products disqualified from Art. 351(1) by Art. 351(1^1) (e.g. impermissible substrate or >1.2% carrier)
    fall into residual Art. 352(1) — NEVER Art. 352(2)(a)/(b), which require an Art. 351(1) beverage not wholly fermented. -/
private def evalArt351And352Cascade
    (f : Section4AlcoholFacts)
    (isSparkling : Bool)
    (hg11_2StillFromSparklingCn : Bool)
    (p20 : Section4BoolStatus) : Section4AlcoholResult :=
  let abvGt5_5 : Bool := decide ((55 : Rat) / 10 < f.abvPct)
  let abvLt8_5 : Bool := decide (f.abvPct < (85 : Rat) / 10)
  let abvGt8_5 : Bool := decide ((85 : Rat) / 10 < f.abvPct)
  let abvLe10 : Bool := decide (f.abvPct ≤ 10)
  let abvLe13 : Bool := decide (f.abvPct ≤ 13)
  let abvLe15 : Bool := decide (f.abvPct ≤ 15)
  if !abvLe15 then
    mkCls .intermediateProductArt352_1 .notApplicable p20
  else
    -- Art. 351(1^1) substrate / prohibited alcohol / +1.2% flavor-carrier gate
    match checkArt351_1_1 f with
    | .referInconsistentEvidence =>
        mkClsStatus .referInconsistentCiderOrCnFacts p20
    | .disqualifiedToArt352 =>
        -- Excluded from Art. 351(1) by Art. 351(1^1) -> residual Art. 352(1) intermediate product
        -- (Art. 352(2)(a)/(b) apply only to Art. 351(1) beverages whose alcohol is not wholly from fermentation).
        mkCls .intermediateProductArt352_1 .notApplicable p20
    | .referCharacterJudgment =>
        mkClsStatus .referFlavorCharacterJudgmentArt351_1_1 p20
    | .needsEvidence =>
        mkClsStatus .needsEvidence p20
    | .eligible =>
        if isSparkling then
          -- Art. 351(6): 20 C measurement required for Art. 351(1)(b) pct. 1 (<= 13%) whenever pressure decides
          -- (i.e. not qualified purely by a tied mushroom stopper, or cider pos 3.2.1 which needs >= 3 bar under Art. 351(5)).
          let pressureNeededForSparkling : Bool :=
            f.mushroomStopperTied != some true ||
            (abvLt8_5 && isCn2206 f.cnCode && f.fermentedSpecialty == .appleOrPearCider)
          if abvLe13 && pressureNeededForSparkling && f.co2PressureMeasuredAt20C == some false then
            mkClsStatus .referPressureNotMeasuredAt20C .no
          else if abvLe13 && pressureNeededForSparkling && f.co2PressureMeasuredAt20C == none then
            mkClsStatus .needsEvidence .pendingEvidence
          else
            -- Determine Annex 1 position for sparkling fermented:
            -- Art. 351(4): named honey mead on NC 2206 00 39 (< 8.5%) goes to pos 3.1.2!
            -- Art. 351(5): apple/pear cider on NC 2206 00 (< 8.5%) requires actual pressure >= 3 bar for pos 3.2.1!
            let posAndCheck : Option (Sum Section4ClassifyStatus Section4FermentedAnnex1Pos) :=
              if abvLt8_5 && isCn2206 f.cnCode then
                match f.fermentedSpecialty with
                | .meadFromHoneySolution =>
                    if isMeadCnCode f.cnCode then some (.inr .pos3_1_2Mead)
                    else some (.inr .pos3_2OtherSparklingFermented)
                | .appleOrPearCider =>
                    match f.co2PressureBar with
                    | none => none
                    | some p =>
                        if decide (3 ≤ p) then some (.inr .pos3_2_1SparklingApplePearCider)
                        else some (.inl .referInconsistentCiderOrCnFacts)
                | .forestFruitBeverage => some (.inr .pos3_2OtherSparklingFermented)
                | .noneOrGeneric => some (.inr .pos3_2OtherSparklingFermented)
              else
                some (.inr .pos3_2OtherSparklingFermented)
            match posAndCheck with
            | none => mkClsStatus .needsEvidence p20
            | some (.inl errSt) => mkClsStatus errSt p20
            | some (.inr pos) =>
                if abvLe13 then
                  if abvGt8_5 then
                    match f.entirelyFromFermentation with
                    | some true => mkCls .sparklingFermentedArt351 pos p20
                    | some false => mkCls .intermediateProductReclassifiedArt352_2 .notApplicable p20
                    | none => mkClsStatus .needsEvidence p20
                  else
                    mkCls .sparklingFermentedArt351 pos p20
                else
                  -- 13% < ABV <= 15%: Art. 351(1)(b) pct. 2 (beyond Art. 351(6)'s stated pct. 1!)
                  match f.entirelyFromFermentation with
                  | some true => mkCls .sparklingFermentedArt351 pos p20
                  | some false => mkCls .intermediateProductArt352_1 .notApplicable p20
                  | none => mkClsStatus .needsEvidence p20
        else
          -- Still fermented (Art. 351(1)(a) or HG pct. 11(2) for 2206 00 31/39 with 1.5 <= bar < 3)
          let hasPositiveCarrier : Bool :=
            match f.flavorCarrierAbvIncreasePct with | some v => decide (0 < v) | none => false
          let posAndCheck : Option (Sum Section4ClassifyStatus Section4FermentedAnnex1Pos) :=
            if abvLt8_5 && isCn2206 f.cnCode then
              match f.fermentedSpecialty with
              | .appleOrPearCider =>
                  match f.co2PressureBar with
                  | none => none
                  | some p =>
                      if decide (p < 3) then some (.inr .pos3_1_1StillApplePearCider)
                      else some (.inl .referInconsistentCiderOrCnFacts)
              | .meadFromHoneySolution =>
                  if isMeadCnCode f.cnCode then some (.inr .pos3_1_2Mead)
                  else some (.inr .pos3_1OtherStillFermented)
              | .forestFruitBeverage =>
                  -- Law 141/2025 Annex 1 p. 11 (pos 3.1.3): requires NO added flavourings or alcohol!
                  if f.entirelyFromFermentation == some false || f.addedFlavoringsPresent == some true || hasPositiveCarrier then
                    some (.inr .pos3_1OtherStillFermented)
                  else if f.entirelyFromFermentation == some true && f.addedFlavoringsPresent == some false &&
                      f.addedProhibitedAlcoholArt351_1_1 == some false &&
                      (f.flavorCarrierAbvIncreasePct == some 0 || f.flavorCarrierAbvIncreasePct == none) then
                    some (.inr .pos3_1_3ForestFruit)
                  else
                    none
              | .noneOrGeneric => some (.inr .pos3_1OtherStillFermented)
            else
              some (.inr .pos3_1OtherStillFermented)
          let strengthBandStill : Bool :=
            if hg11_2StillFromSparklingCn then abvLe13 else abvLe10
          if strengthBandStill then
            if abvGt5_5 then
              match f.entirelyFromFermentation with
              | some false => mkCls .intermediateProductReclassifiedArt352_2 .notApplicable p20
              | none => mkClsStatus .needsEvidence p20
              | some true =>
                  match posAndCheck with
                  | none => mkClsStatus .needsEvidence p20
                  | some (.inl errSt) => mkClsStatus errSt p20
                  | some (.inr pos) => mkCls .stillFermentedArt351 pos p20
            else
              match posAndCheck with
              | none => mkClsStatus .needsEvidence p20
              | some (.inl errSt) => mkClsStatus errSt p20
              | some (.inr pos) => mkCls .stillFermentedArt351 pos p20
          else
            match f.entirelyFromFermentation with
            | some true =>
                match posAndCheck with
                | none => mkClsStatus .needsEvidence p20
                | some (.inl errSt) => mkClsStatus errSt p20
                | some (.inr pos) => mkCls .stillFermentedArt351 pos p20
            | some false => mkCls .intermediateProductArt352_1 .notApplicable p20
            | none => mkClsStatus .needsEvidence p20

private def art351MissingFacts (f : Section4AlcoholFacts) (isSparkling : Bool) : List FactKey :=
  let abvLt8_5 : Bool := decide (f.abvPct < (85 : Rat) / 10)
  let abvGt5_5 : Bool := decide ((55 : Rat) / 10 < f.abvPct)
  let abvGt8_5 : Bool := decide ((85 : Rat) / 10 < f.abvPct)
  let abvLe13 : Bool := decide (f.abvPct ≤ 13)
  let sub :=
    if f.fermentedSpecialty == .noneOrGeneric then
      missingIfNone (.inputFact "f_from_permitted_art351_1_1_substrate" []) f.fromPermittedArt351_1_1Substrate
    else []
  let proh :=
    missingIfNone (.inputFact "f_added_prohibited_alcohol_art351_1_1" []) f.addedProhibitedAlcoholArt351_1_1
  let flav :=
    match f.flavorCarrierAbvIncreasePct with
    | none =>
        if f.addedFlavoringsPresent == some true then
          [.inputFact "f_flavor_carrier_abv_increase_pct" []]
        else if f.addedFlavoringsPresent.isNone then
          [.inputFact "f_added_flavorings_present" []]
        else []
    | some inc =>
        if decide (inc == 0) && f.addedFlavoringsPresent.isNone && f.flavorChangedOriginalCharacterArt351_1_1.isNone then
          [.inputFact "f_added_flavorings_present" []]
        else []
  let spiritFlav :=
    if f.entirelyFromFermentation == some true && hasIncorporatedSpiritOver1_2OrUnknown f &&
        f.addedFlavoringsPresent.isNone then
      [.inputFact "f_added_flavorings_present" []]
    else []
  let pressureNeeded :=
    f.mushroomStopperTied != some true ||
    (f.fermentedSpecialty == .appleOrPearCider && abvLt8_5 && isCn2206 f.cnCode)
  let p20 :=
    if isSparkling && abvLe13 && pressureNeeded then
      missingIfNone (.inputFact "f_co2_pressure_measured_at20_c" []) f.co2PressureMeasuredAt20C
    else []
  let ciderP :=
    if f.fermentedSpecialty == .appleOrPearCider && abvLt8_5 then
      missingIfNone (.inputFact "f_co2_pressure_bar" []) f.co2PressureBar
    else []
  let forest :=
    if !isSparkling && f.fermentedSpecialty == .forestFruitBeverage && abvLt8_5 then
      missingIfNone (.inputFact "f_entirely_from_fermentation" []) f.entirelyFromFermentation ++
      (if f.addedFlavoringsPresent.isNone &&
          (f.flavorCarrierAbvIncreasePct.isNone || f.flavorCarrierAbvIncreasePct == some 0) then
        [.inputFact "f_added_flavorings_present" []]
      else [])
    else []
  let ent :=
    if f.entirelyFromFermentation.isNone && ((isSparkling && abvGt8_5) || (!isSparkling && abvGt5_5)) then
      [.inputFact "f_entirely_from_fermentation" []]
    else []
  (sub ++ proh ++ flav ++ spiritFlav ++ p20 ++ ciderP ++ forest ++ ent).eraseDups

private def section4AlcoholMissingFacts (f : Section4AlcoholFacts) : List FactKey :=
  let abvGt0 : Bool := decide (0 < f.abvPct)
  let abvLe13 : Bool := decide (f.abvPct ≤ 13)
  let abvLe15 : Bool := decide (f.abvPct ≤ 15)
  if f.cnCode == .cn2207Or2208 then
    if abvGt0 then missingIfNone (.inputFact "f_is_potable_spirituous_beverage" []) f.isPotableSpirituousBeverage else []
  else if f.cnCode == .otherCnCode then
    if f.containsIncorporatedCn2207Or2208 == some true && f.incorporated2207_2208ComponentAbvPct.isNone then
      [.inputFact "f_incorporated2207_2208_component_abv_pct" []]
    else
      ((if f.containsIncorporatedCn2207Or2208.isNone && (abvGt0 || f.incorporated2207_2208ComponentAbvPct.isSome) then
        [FactKey.inputFact "f_contains_incorporated_cn2207_or2208" []]
      else []) ++
      (if f.isPotableSpirituousBeverage.isNone && abvGt0 then
        [FactKey.inputFact "f_is_potable_spirituous_beverage" []]
      else [])).eraseDups
  else if isCn2206 f.cnCode then
    if f.isBeerNonAlcoholicMix.isNone then
      [.inputFact "f_is_beer_non_alcoholic_mix" []]
    else if f.cnCode == .cn2206_00_31 || f.cnCode == .cn2206_00_39 then
      if f.mushroomStopperTied == some true then art351MissingFacts f true
      else match f.co2PressureBar with
      | none =>
          (missingIfNone (.inputFact "f_mushroom_stopper_tied" []) f.mushroomStopperTied ++
           [FactKey.inputFact "f_co2_pressure_bar" []]).eraseDups
      | some p =>
          if decide (3 ≤ p) then art351MissingFacts f true
          else if f.mushroomStopperTied.isNone then [.inputFact "f_mushroom_stopper_tied" []]
          else if abvLe13 && f.co2PressureMeasuredAt20C.isNone then [.inputFact "f_co2_pressure_measured_at20_c" []]
          else art351MissingFacts f false
    else art351MissingFacts f false
  else if isCn2204Or2205 f.cnCode then
    let isSpCn := isCn2204SparklingOr2205 f.cnCode
    if abvLe15 then
      match f.entirelyFromFermentation with
      | none => [.inputFact "f_entirely_from_fermentation" []]
      | some false => art351MissingFacts f isSpCn
      | some true =>
          if isSpCn && f.mushroomStopperTied != some true then
            match f.co2PressureBar with
            | none =>
                (missingIfNone (.inputFact "f_mushroom_stopper_tied" []) f.mushroomStopperTied ++
                 [FactKey.inputFact "f_co2_pressure_bar" []]).eraseDups
            | some p =>
                if decide (3 ≤ p) then
                  missingIfNone (.inputFact "f_co2_pressure_measured_at20_c" []) f.co2PressureMeasuredAt20C
                else if f.mushroomStopperTied.isNone then [.inputFact "f_mushroom_stopper_tied" []]
                else missingIfNone (.inputFact "f_co2_pressure_measured_at20_c" []) f.co2PressureMeasuredAt20C
          else []
    else
      (missingIfNone (.inputFact "f_entirely_from_fermentation" []) f.entirelyFromFermentation ++
       missingIfNone (.inputFact "f_obtained_without_enrichment" []) f.obtainedWithoutEnrichment).eraseDups
  else
    missingIfNone (.inputFact "f_is_potable_spirituous_beverage" []) f.isPotableSpirituousBeverage ++
    missingIfNone (.inputFact "f_contains_incorporated_cn2207_or2208" []) f.containsIncorporatedCn2207Or2208

private def attachSection4Missing (f : Section4AlcoholFacts) (res : Section4AlcoholResult) : Section4AlcoholResult :=
  { res with missingFacts := if res.status == .needsEvidence then section4AlcoholMissingFacts f else [] }

def evalSection4AlcoholClassification (f : Section4AlcoholFacts) : Section4AlcoholResult :=
  attachSection4Missing f (
    let badPressure : Bool := match f.co2PressureBar with | some p => decide (p < 0) | none => false
  let badFlavorInc : Bool := match f.flavorCarrierAbvIncreasePct with | some v => decide (v < 0) || decide (100 < v) | none => false
  let badNoFlavWithPosCarrier : Bool :=
    f.addedFlavoringsPresent == some false &&
    (match f.flavorCarrierAbvIncreasePct with | some v => decide (0 < v) | none => false)
  let badIncAbv : Bool := match f.incorporated2207_2208ComponentAbvPct with | some v => decide (v < 0) || decide (100 < v) | none => false
  let badZeroPotable : Bool := f.isPotableSpirituousBeverage == some true && decide (f.abvPct ≤ 0)
  if f.abvPct < 0 || f.abvPct > 100 || badPressure || badFlavorInc || badNoFlavWithPosCarrier || badIncAbv || badZeroPotable then
    mkClsStatus .invalidInput
  else
    let abvGt0 : Bool := decide (0 < f.abvPct)
    let abvGt0_5 : Bool := decide ((5 : Rat) / 10 < f.abvPct)
    let abvGt1_2 : Bool := decide ((12 : Rat) / 10 < f.abvPct)
    let abvLe13 : Bool := decide (f.abvPct ≤ 13)
    let abvLe15 : Bool := decide (f.abvPct ≤ 15)
    let abvLe18 : Bool := decide (f.abvPct ≤ 18)
    let abvGt22 : Bool := decide (22 < f.abvPct)
    let incTriggersArt353_1_a : Option Bool :=
      match f.containsIncorporatedCn2207Or2208 with
      | some true =>
          match f.incorporated2207_2208ComponentAbvPct with
          | some compAbv => some (decide ((12 : Rat) / 10 < compAbv))
          | none => none
      | some false => some false
      | none => none
    -- 1. Art. 353(1)(d) potable spirituous beverages (> 0% ABV)
    if f.isPotableSpirituousBeverage == some true then
      mkCls .ethylAlcoholArt353
    -- 2. Art. 353(1)(a) direct NC 2207/2208 > 1.2% (and <= 1.2% > 0% asks potable spirit flag before ruling outside)
    else if f.cnCode == .cn2207Or2208 then
      if abvGt1_2 then mkCls .ethylAlcoholArt353
      else if abvGt0 && f.isPotableSpirituousBeverage == none then mkClsStatus .needsEvidence
      else mkCls .outsideSection4
    -- 3. P1: Art. 353(1)(a) incorporated NC 2207/2208 component > 1.2% applies ONLY to products in ANOTHER CN chapter
    -- ("alt capitol al nomenclaturii combinate" = otherCnCode), NEVER to Chapter 22 drinks (NC 2203-2206)!
    else if f.cnCode == .otherCnCode then
      if incTriggersArt353_1_a == some true then
        mkCls .ethylAlcoholArt353
      else if f.containsIncorporatedCn2207Or2208 == some true && incTriggersArt353_1_a == none then
        mkClsStatus .needsEvidence
      else if f.containsIncorporatedCn2207Or2208 == none && (abvGt0 || f.incorporated2207_2208ComponentAbvPct.isSome) then
        mkClsStatus .needsEvidence
      else if f.isPotableSpirituousBeverage == none && abvGt0 then
        mkClsStatus .needsEvidence
      else
        mkCls .outsideSection4
    -- 4. Independent NC 2204/2205 > 22% -> Art. 353(1)(b)
    else if isCn2204Or2205 f.cnCode && abvGt22 then
      mkCls .ethylAlcoholArt353
    -- 5. Art. 349(1) Straight beer (NC 2203)
    else if f.cnCode == .cn2203Beer then
      if abvGt0_5 then mkCls .beerArt349 else mkCls .outsideSection4
    -- 6. NC 2206 > 22%: check beer-mixture overlap conflict (Art. 349(1) vs Art. 353(1)(b))
    else if isCn2206 f.cnCode && abvGt22 then
      match f.isBeerNonAlcoholicMix with
      | some true => mkClsStatus .referOverlapConflictArt349VsArt353 .notApplicable
      | some false => mkCls .ethylAlcoholArt353
      | none => mkClsStatus .needsEvidence .notApplicable
    -- 7. NC 2206 beer + non-alcoholic mixture (<= 22%) -> Art. 349(1)
    else if isCn2206 f.cnCode && f.isBeerNonAlcoholicMix == some true then
      if abvGt0_5 then mkCls .beerArt349 else mkCls .outsideSection4
    -- 8. NC 2204/2205/2206 with ABV <= 1.2%
    else if !abvGt1_2 then
      if isCn2206 f.cnCode && abvGt0_5 && f.isBeerNonAlcoholicMix == none then
        mkClsStatus .needsEvidence .notApplicable
      else
        mkCls .outsideSection4
    -- 9. P2-1: Explicit non-grape claim on NC 2204/2205 conflicts with CN tariff heading -> refer (NEVER tax wine as Art. 351!)
    else if isCn2204Or2205 f.cnCode && f.obtainedFromFreshGrapesOrGrapeMustArt350 == some false then
      mkClsStatus .referInconsistentCiderOrCnFacts .notApplicable
    -- 10. NC 2204/2205 with 18% < ABV <= 22% -> ALWAYS Art. 352(1) intermediate
    else if isCn2204Or2205 f.cnCode && !abvLe18 then
      mkCls .intermediateProductArt352_1
    -- 11. NC 2206 with 1.2% < ABV <= 22% and unknown beer-mix flag -> ask ONLY isBeerNonAlcoholicMix first
    else if isCn2206 f.cnCode && f.isBeerNonAlcoholicMix == none then
      mkClsStatus .needsEvidence .notApplicable
    -- 12. P2-1 & P2: NC 2204/2205 with 1.2% < ABV <= 18% (Art. 350(1) covers all NC 2204/2205 without a separate grape-origin gate;
    --     wholly fermented + incorporated NC 2207/2208 spirit > 1.2% vol or unknown strength is contradictory -> refer!)
    else if isCn2204Or2205 f.cnCode then
      if f.entirelyFromFermentation == some true && hasIncorporatedSpiritOver1_2OrUnknown f then
        mkClsStatus .referInconsistentCiderOrCnFacts .notApplicable
      else if abvLe15 then
        match f.entirelyFromFermentation with
        | some false =>
            -- Fails Art. 350 completely -> re-evaluate under Art. 351(1) using its CN list:
            -- Art. 351(1)(b) lists cn2204SparklingList and cn2205 outside Art. 350 (HG 11(2) covers 2206 00 31/39 only).
            if isCn2204SparklingOr2205 f.cnCode then
              evalArt351And352Cascade f true false (toBoolOutcome f.co2PressureMeasuredAt20C)
            else
              evalArt351And352Cascade f false false .notApplicable
        | none => mkClsStatus .needsEvidence .notApplicable
        | some true =>
            if isCn2204SparklingOr2205 f.cnCode then
              -- Sparkling vs still wine test (Art. 350(1)(b) + HG pct. 10(2)):
              -- Tied mushroom stopper alone establishes sparkling; otherwise pressure at 20 C decides BOTH sides of 3 bar!
              if f.mushroomStopperTied == some true then
                mkCls .sparklingWineArt350
              else match f.co2PressureBar with
              | none => mkClsStatus .needsEvidence .notApplicable
              | some p =>
                  if decide (3 ≤ p) then
                    match f.co2PressureMeasuredAt20C with
                    | some false => mkClsStatus .referPressureNotMeasuredAt20C .no
                    | none => mkClsStatus .needsEvidence .pendingEvidence
                    | some true => mkCls .sparklingWineArt350 .notApplicable .yes
                  else if f.mushroomStopperTied == some false then
                    -- Pressure < 3 bar with untied stopper decides still wine -> HG pct. 10(2) requires valid 20 C measurement!
                    match f.co2PressureMeasuredAt20C with
                    | some false => mkClsStatus .referPressureNotMeasuredAt20C .no
                    | none => mkClsStatus .needsEvidence .pendingEvidence
                    | some true => mkCls .stillWineArt350 .notApplicable .yes
                  else
                    -- mushroomStopperTied is none and p < 3: stopper could still be tied (sparkling), and non-20C pressure fails HG 10(2)
                    match f.co2PressureMeasuredAt20C with
                    | some false => mkClsStatus .referPressureNotMeasuredAt20C .no
                    | _ => mkClsStatus .needsEvidence (toBoolOutcome f.co2PressureMeasuredAt20C)
            else
              mkCls .stillWineArt350
      else
        -- 15% < ABV <= 18%
        match optAnd f.entirelyFromFermentation f.obtainedWithoutEnrichment with
        | some true => mkCls .stillWineArt350
        | some false => mkCls .intermediateProductArt352_1
        | none => mkClsStatus .needsEvidence .notApplicable
    -- 14. NC 2206 (not beer mix) with 1.2% < ABV <= 22%
    else
      if !abvLe15 then
        mkCls .intermediateProductArt352_1
      else
        let is2206SparklingCode : Bool := f.cnCode == .cn2206_00_31 || f.cnCode == .cn2206_00_39
        if !is2206SparklingCode then
          evalArt351And352Cascade f false false (toBoolOutcome f.co2PressureMeasuredAt20C)
        else if f.mushroomStopperTied == some true then
          evalArt351And352Cascade f true false (toBoolOutcome f.co2PressureMeasuredAt20C)
        else match f.co2PressureBar with
        | none => mkClsStatus .needsEvidence (toBoolOutcome f.co2PressureMeasuredAt20C)
        | some p =>
            if decide (3 ≤ p) then
              evalArt351And352Cascade f true false (toBoolOutcome f.co2PressureMeasuredAt20C)
            else if f.mushroomStopperTied == some false then
              -- HG pct. 11(2): strictly [1.5, 3) bar enters still fermented with <= 13% band; < 1.5 conflicts with 2206 00 31/39!
              if decide (p < (15 : Rat) / 10) then
                mkClsStatus .referConflictingCnAndPressure (toBoolOutcome f.co2PressureMeasuredAt20C)
              else if abvLe13 then
                -- Align >13% boundary with the 3-bar branch: Art. 351(6) cites Art. 351(1)(b) point 1 (<= 13%) only.
                match f.co2PressureMeasuredAt20C with
                | some false => mkClsStatus .referPressureNotMeasuredAt20C .no
                | none => mkClsStatus .needsEvidence .pendingEvidence
                | some true => evalArt351And352Cascade f false true .yes
              else
                evalArt351And352Cascade f false true (toBoolOutcome f.co2PressureMeasuredAt20C)
            else
              mkClsStatus .needsEvidence (toBoolOutcome f.co2PressureMeasuredAt20C)
  )

/-!
## 4. Section 4 Small Producer Annual Obligations, Dated Annex 1 Clawback & CPF Art. 75 Dates
(`Arts. 349(2)-(7), 350(2)-(7), 351(7)-(12), 353(4),(6)-(9)`)
-/

inductive Section4SmallProducerKind where
  | smallBreweryArt349
  | smallSparklingWineProducerArt350
  | smallFermentedBeverageProducerArt351
  | smallDistilleryArt353
deriving DecidableEq, Repr

inductive Section4OtherProductCheck where
  | noneOther
  | otherArt335_2_aAlcoholProduct
  | nonAlcoholProductOutsideArt335_2_a
  | unclassifiedOtherProductNeedsArt335Check
deriving DecidableEq, Repr

inductive Section4FermentedExcessBucket where
  | stillOtherPos3_1
  | sparklingOtherPos3_2
  | specialRecipeUnder8_5Pos3_1_1To3_1_3Or3_2_1
  | mixedUnallocatedFermentedProducts
deriving DecidableEq, Repr

inductive Section4AnnualProducerStatus where
  | annualConditionsMetSubjectToArt342Gates
  | substantiveAnnualGatesMetFilingDefectDetected
  | disqualifiedPriorYearExcess
  | disqualifiedProducesOtherArt335_2_a
  | disqualifiedStartupDeclarationNotBelowCeiling
  | clawbackDueForExcess
  | notApplicableBeforeOg4_2022Commencement
  | referUnsupportedPeriodOrUnallocatedMix
  | referContradictoryOverCeilingForecast
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Section4AnnualProducerFacts where
  producerKind : Section4SmallProducerKind
  calendarYear : Nat
  isNewlyEstablished : Bool
  declarationFiledDay : Option Day
  declarationFiledAtCompetentAuthorityHgAnnex2 : Option Bool
  annex2CeilingUndertakingFiled : Option Bool := none
  declaredCurrentYearQty : Option Rat
  priorYearActualQty : Option Rat
  actualCurrentYearQty : Option Rat
  standardUnitExciseRateLei : Option Rat
  platoDegrees : Option Rat
  isBeerMixtureHg5_1 : Option Bool
  beerMixtureBaseVolumeAndPlatoSeparated : Option Bool
  ordinaryNonMixtureExcessHlHg5_1 : Option Rat := none
  allocatedExcessBeerBaseHlHg5_1 : Option Rat
  allocatedBeerBasePlatoDegreesHg5_1 : Option Rat
  wineYearDeclarationContentConfirmedHg10_3 : Option Bool
  fermentedExcessBucket : Option Section4FermentedExcessBucket
  otherProductProduced : Option Section4OtherProductCheck
  distilleryDeclarationListsServiceQtySeparately : Option Bool
deriving DecidableEq, Repr

structure Section4AnnualProducerResult where
  status : Section4AnnualProducerStatus
  statutoryCeilingQty : Rat
  statutoryAnnex1UnitRateLei : Section4AmountStatus
  annualDeclarationDeadline : Section4DateStatus
  annualDeclarationTimely : Section4BoolStatus
  annualDeclarationAuthorityValid : Section4BoolStatus
  annualDeclarationContentComplete : Section4BoolStatus
  startupDeclarationValid : Section4BoolStatus
  disqualifiedNextYearByPriorExcess : Section4BoolStatus
  disqualifiedByOtherArt335_2_aProduct : Section4BoolStatus
  declarationBreachedWithExcess : Section4BoolStatus
  excessOverCeilingQty : Section4QtyStatus
  clawbackAssessmentDay : Section4DateStatus
  clawbackPaymentDeadline : Section4DateStatus
  clawbackAmountLei : Section4AmountStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def producerKindCeiling : Section4SmallProducerKind → Rat
  | .smallBreweryArt349 => 200000
  | .smallSparklingWineProducerArt350 => 1000
  | .smallFermentedBeverageProducerArt351 => 15000
  | .smallDistilleryArt353 => 10

/-- The Annex 1 row of the standard level that a year-end excess pays (`Arts. 349(4), 350(4), 351(9), 353(6)`). -/
private def statutoryAnnex1Level
    (kind : Section4SmallProducerKind)
    (fermBucket : Option Section4FermentedExcessBucket) : Option (Schedule Nat) :=
  match kind, fermBucket with
  | .smallBreweryArt349, _ => some beerExcise
  | .smallSparklingWineProducerArt350, _ => some sparklingWineExcise
  | .smallDistilleryArt353, _ => some ethylAlcoholExcise
  | .smallFermentedBeverageProducerArt351, some .stillOtherPos3_1 => some stillFermentedBeverageExcise
  | .smallFermentedBeverageProducerArt351, some .sparklingOtherPos3_2 => some sparklingFermentedBeverageExcise
  | .smallFermentedBeverageProducerArt351, some .specialRecipeUnder8_5Pos3_1_1To3_1_3Or3_2_1 => some ciderAndMeadExcise
  | _, _ => none

/-- The standard Annex 1 level in force on 31 December of `yr`, when the excess is assessed (the schedules that
    `TitleVIII.standardAlcoholUnitRate` reads). A year that ends before the stored annex has none. -/
private def statutoryAnnex1Rate
    (kind : Section4SmallProducerKind)
    (yr : Nat)
    (fermBucket : Option Section4FermentedExcessBucket) : Option Rat :=
  (statutoryAnnex1Level kind fermBucket).bind fun level =>
    match RoFiscal.Articles.TitleVIII.exciseLevelOn level (ymd yr 12 31) with
    | .value rate => some rate
    | _ => none

private def mkAnnualErr (st : Section4AnnualProducerStatus) (cap : Rat) : Section4AnnualProducerResult :=
  { status := st
  , statutoryCeilingQty := cap
  , statutoryAnnex1UnitRateLei := .notApplicable
  , annualDeclarationDeadline := .notApplicable
  , annualDeclarationTimely := .notApplicable
  , annualDeclarationAuthorityValid := .notApplicable
  , annualDeclarationContentComplete := .notApplicable
  , startupDeclarationValid := .notApplicable
  , disqualifiedNextYearByPriorExcess := .notApplicable
  , disqualifiedByOtherArt335_2_aProduct := .notApplicable
  , declarationBreachedWithExcess := .notApplicable
  , excessOverCeilingQty := .notApplicable
  , clawbackAssessmentDay := .notApplicable
  , clawbackPaymentDeadline := .notApplicable
  , clawbackAmountLei := .notApplicable
  , missingFacts := [] }

def evalSection4SmallProducerAnnualObligations (f : Section4AnnualProducerFacts) : Section4AnnualProducerResult :=
  let cap := producerKindCeiling f.producerKind
  let negDecl := match f.declaredCurrentYearQty with | some v => decide (v < 0) | none => false
  let negPrior := match f.priorYearActualQty with | some v => decide (v < 0) | none => false
  let negAct := match f.actualCurrentYearQty with | some v => decide (v < 0) | none => false
  let negRate := match f.standardUnitExciseRateLei with | some v => decide (v < 0) | none => false
  let negPlato := match f.platoDegrees with | some v => decide (v ≤ 0) | none => false
  let negOrdMix := match f.ordinaryNonMixtureExcessHlHg5_1 with | some v => decide (v < 0) | none => false
  let negAllocBase := match f.allocatedExcessBeerBaseHlHg5_1 with | some v => decide (v < 0) | none => false
  let badAllocPlato := match f.allocatedBeerBasePlatoDegreesHg5_1 with | some v => decide (v ≤ 0) | none => false
  if f.calendarYear < 2016 || negDecl || negPrior || negAct || negRate || negPlato || negOrdMix || negAllocBase || badAllocPlato then
    mkAnnualErr .invalidInput cap
  else if f.calendarYear < 2022 then
    -- P2-2: OG 4/2022 replaced/introduced Arts. 349(2)-(7), 350(3)-(7), 351(7)-(12), 353(2)-(9) from 1 Feb 2022
    -- (and Law 112/2022 updated Art. 353(2) on 29 Apr 2022). Never apply post-OG 4/2022 rules before 2022!
    mkAnnualErr .notApplicableBeforeOg4_2022Commencement cap
  else if f.calendarYear == 2022 then
    -- Transitional 2022 year (entered into force 1 Feb 2022 after 15 Jan; Art. 353(2) amended 29 Apr 2022)
    mkAnnualErr .referUnsupportedPeriodOrUnallocatedMix cap
  else
    let statRateOpt := statutoryAnnex1Rate f.producerKind f.calendarYear f.fermentedExcessBucket
    -- F2: reject caller-supplied rate contradicting dated statutory Annex 1 rate (e.g. 5 or 0 vs 5.83 for 2026 beer!)
    let rateMismatch : Bool :=
      match statRateOpt, f.standardUnitExciseRateLei with
      | some sr, some supplied => decide (supplied != sr)
      | _, _ => false
    let allocOverTotalExcess : Bool :=
      match f.actualCurrentYearQty, f.allocatedExcessBeerBaseHlHg5_1 with
      | some a, some baseExc => decide (RatUtil.clampNonneg (a - cap) < baseExc)
      | _, _ => false
    -- F2: block contradictory beer mixture / ordinary-only flags, zero allocated beer base on positive mixture volume,
    -- and partial splits whose ordinary + beer-base portions exceed total excess or leave zero mixture volume!
    let badBeerMixSplit : Bool :=
      if f.producerKind != .smallBreweryArt349 then false
      else match f.actualCurrentYearQty with
      | none => false
      | some a =>
          if decide (a ≤ cap) then false
          else
            let exc := RatUtil.clampNonneg (a - cap)
            match f.isBeerMixtureHg5_1 with
            | some false =>
                f.beerMixtureBaseVolumeAndPlatoSeparated == some true ||
                f.allocatedExcessBeerBaseHlHg5_1.isSome ||
                f.allocatedBeerBasePlatoDegreesHg5_1.isSome ||
                (match f.ordinaryNonMixtureExcessHlHg5_1 with | some o => decide (o != exc) | none => false)
            | some true =>
                let zeroBase :=
                  match f.allocatedExcessBeerBaseHlHg5_1 with
                  | some baseExc => decide (baseExc ≤ 0)
                  | none => false
                let ordLeavesNoMix :=
                  match f.ordinaryNonMixtureExcessHlHg5_1 with
                  | some ordHl => decide (exc ≤ ordHl)
                  | none => false
                let baseOverMixPortion :=
                  match f.ordinaryNonMixtureExcessHlHg5_1, f.allocatedExcessBeerBaseHlHg5_1 with
                  | some ordHl, some baseExc => decide (exc - ordHl < baseExc)
                  | _, _ => false
                zeroBase || ordLeavesNoMix || baseOverMixPortion
            | none => false
    if rateMismatch || allocOverTotalExcess || badBeerMixSplit then
      mkAnnualErr .invalidInput cap
    else
      let y : Int := (f.calendarYear : Int)
      let declDue : Section4DateStatus := cpfAdjustedDeadline (ymd y 1 15)
      let payDueRaw : Section4DateStatus := cpfAdjustedDeadline (ymd (y + 1) 1 15)
      -- F3 & P2-4: separate filing date timeliness strictly from competent authority and filing content.
      -- A filing on or before 15 January is ALWAYS timely regardless of the 2025-2032 holiday table!
      let declTimely : Section4BoolStatus :=
        match f.declarationFiledDay, declDue with
        | none, _ => .pendingEvidence
        | some fd, .determined due =>
            if fd < ymd y 1 1 then .no
            else if fd ≤ due then .yes
            else .no
        | some fd, .outside2025_2032HolidayTable =>
            if fd < ymd y 1 1 then .no
            else if fd ≤ ymd y 1 15 then .yes
            else .pendingEvidence
        | _, _ => .pendingEvidence
      let postJan15OutsideHolidayTable : Bool :=
        declDue == .outside2025_2032HolidayTable &&
        f.declarationFiledDay.isSome &&
        declTimely == .pendingEvidence
      let declAuthValid : Section4BoolStatus :=
        match f.declarationFiledAtCompetentAuthorityHgAnnex2 with
        | some true => .yes
        | some false => .no
        | none => .pendingEvidence
      -- F3/F4: ANAF Annex 2 item 7 requires staying within the statutory ceiling (strictly below for startups);
      -- a forecast above the statutory ceiling contradicts Annex 2 and must NEVER pass filing completeness or erase excess!
      let overCeilingForecast : Bool :=
        match f.declaredCurrentYearQty with
        | some d => if f.isNewlyEstablished then decide (cap ≤ d) else decide (cap < d)
        | none => false
      let undertakingEstablished : Bool :=
        if f.annex2CeilingUndertakingFiled == some false || overCeilingForecast then false
        else if f.isNewlyEstablished then
          match f.declaredCurrentYearQty with
          | some d => decide (d < cap)
          | none => false
        else
          (match f.declaredCurrentYearQty with | some d => decide (d ≤ cap) | none => false) ||
          f.annex2CeilingUndertakingFiled == some true
      -- F3/F4: separate filing completeness; for Art. 350(3)/HG 10(3), prior wine-year reporting applies to established
      -- producers only (a new sparkling wine producer has no prior wine-year vintage).
      let declComplete : Section4BoolStatus :=
        if overCeilingForecast || f.annex2CeilingUndertakingFiled == some false then .no
        else match f.producerKind with
        | .smallDistilleryArt353 =>
            match f.distilleryDeclarationListsServiceQtySeparately with
            | some false => .no
            | some true =>
                if undertakingEstablished && (f.isNewlyEstablished || f.priorYearActualQty.isSome) then .yes
                else .pendingEvidence
            | none => .pendingEvidence
        | .smallSparklingWineProducerArt350 =>
            if f.isNewlyEstablished then
              if undertakingEstablished then .yes else .pendingEvidence
            else match f.wineYearDeclarationContentConfirmedHg10_3 with
            | some false => .no
            | some true =>
                if undertakingEstablished then .yes else .pendingEvidence
            | none => .pendingEvidence
        | .smallBreweryArt349 | .smallFermentedBeverageProducerArt351 =>
            if undertakingEstablished && (f.isNewlyEstablished || f.priorYearActualQty.isSome) then .yes
            else .pendingEvidence
      -- F1: NEVER let startup override known prior-year excess!
      let priorBar : Section4BoolStatus :=
        match f.priorYearActualQty with
        | some p => if decide (cap < p) then .yes else .no
        | none => if f.isNewlyEstablished then .no else .pendingEvidence
      let startupValid : Section4BoolStatus :=
        if f.isNewlyEstablished then
          match f.declaredCurrentYearQty with
          | some d => if decide (d < cap) then .yes else .no
          | none => .pendingEvidence
        else .notApplicable
      let otherArt335Bar : Section4BoolStatus :=
        match f.otherProductProduced with
        | some .otherArt335_2_aAlcoholProduct => .yes
        | some .noneOther | some .nonAlcoholProductOutsideArt335_2_a => .no
        | some .unclassifiedOtherProductNeedsArt335Check | none => .pendingEvidence
      let excessQty : Section4QtyStatus :=
        match f.actualCurrentYearQty with
        | some a => .determined (RatUtil.clampNonneg (a - cap))
        | none => .pendingEvidence
      -- F2/F3/F4: NEVER treat omitted declaredCurrentYearQty as a confirmed breach, AND NEVER let a contradictory
      -- over-ceiling forecast certify breach=no or zero clawback!
      let breachOutcome : Section4BoolStatus :=
        if overCeilingForecast then .notApplicable
        else match f.actualCurrentYearQty with
        | none => .pendingEvidence
        | some a =>
            if decide (cap < a) then
              match f.declaredCurrentYearQty with
              | some d => if decide (d < a) then .yes else .no
              | none =>
                  if f.annex2CeilingUndertakingFiled == some true then .yes
                  else .pendingEvidence
            else .no
      let assessDay : Section4DateStatus :=
        match breachOutcome with
        | .yes => .determined (ymd y 12 31)
        | .no | .notApplicable => .notApplicable
        | .pendingEvidence => .pendingEvidence
      let payDay : Section4DateStatus :=
        match breachOutcome with
        | .yes => payDueRaw
        | .no | .notApplicable => .notApplicable
        | .pendingEvidence => .pendingEvidence
      let unallocatedMix : Bool :=
        (f.producerKind == .smallBreweryArt349 &&
          f.isBeerMixtureHg5_1 == some true &&
          f.beerMixtureBaseVolumeAndPlatoSeparated == some false) ||
        (f.producerKind == .smallFermentedBeverageProducerArt351 &&
          f.fermentedExcessBucket == some .mixedUnallocatedFermentedProducts)
      let unsupportedRateYear : Bool := ymd y 12 31 < RoFiscal.Articles.TitleVIII.annexCoveredFrom
      let statRateOut : Section4AmountStatus :=
        match statRateOpt with
        | some sr => .determined sr
        | none =>
            if unsupportedRateYear || unallocatedMix then .notApplicable
            else .pendingEvidence
      -- F2: require explicit isBeerMixtureHg5_1 BEFORE certifying full beer clawback;
      -- for mixtures, require reconciled split (ordinaryNonMixtureExcessHlHg5_1 = 0 for wholly mixed, or >0 with ordinary Plato)
      -- plus positive separated allocated beer-base hl and beer-base Plato under HG pct. 5(1)(a)!
      let clawbackLei : Section4AmountStatus :=
        match breachOutcome, excessQty with
        | .notApplicable, _ => .notApplicable
        | .no, _ => .determined 0
        | .yes, .determined exc =>
            if unallocatedMix || unsupportedRateYear then .notApplicable
            else match statRateOpt with
            | none => .pendingEvidence
            | some sr =>
                if f.producerKind == .smallBreweryArt349 then
                  match f.isBeerMixtureHg5_1 with
                  | none => .pendingEvidence
                  | some false =>
                      match f.platoDegrees with
                      | some p => .determined (exc * p * sr)
                      | none => .pendingEvidence
                  | some true =>
                      match f.beerMixtureBaseVolumeAndPlatoSeparated,
                            f.ordinaryNonMixtureExcessHlHg5_1,
                            f.allocatedExcessBeerBaseHlHg5_1,
                            f.allocatedBeerBasePlatoDegreesHg5_1 with
                      | some true, some ordHl, some baseExc, some basePlato =>
                          if decide (ordHl == 0) then
                            .determined (baseExc * basePlato * sr)
                          else match f.platoDegrees with
                          | some ordPlato => .determined ((ordHl * ordPlato + baseExc * basePlato) * sr)
                          | none => .pendingEvidence
                      | _, _, _, _ => .pendingEvidence
                else
                  .determined (exc * sr)
        | _, _ => .pendingEvidence
      let filingDefect : Bool := declTimely == .no || declAuthValid == .no || declComplete == .no
      let filingPending : Bool :=
        declTimely == .pendingEvidence || declAuthValid == .pendingEvidence || declComplete == .pendingEvidence
      let st : Section4AnnualProducerStatus :=
        if otherArt335Bar == .yes then .disqualifiedProducesOtherArt335_2_a
        else if priorBar == .yes then .disqualifiedPriorYearExcess
        else if startupValid == .no then .disqualifiedStartupDeclarationNotBelowCeiling
        else if overCeilingForecast then .referContradictoryOverCeilingForecast
        else if breachOutcome == .yes && (unallocatedMix || unsupportedRateYear) then
          .referUnsupportedPeriodOrUnallocatedMix
        else if breachOutcome == .yes then
          match clawbackLei with
          | .determined _ => .clawbackDueForExcess
          | _ => .needsEvidence
        else if otherArt335Bar == .pendingEvidence || priorBar == .pendingEvidence ||
            (f.isNewlyEstablished && startupValid == .pendingEvidence) ||
            (f.actualCurrentYearQty.isSome && breachOutcome == .pendingEvidence) then
          .needsEvidence
        else if filingDefect then
          .substantiveAnnualGatesMetFilingDefectDetected
        else if postJan15OutsideHolidayTable then
          .referUnsupportedPeriodOrUnallocatedMix
        else if filingPending then
          .needsEvidence
        else
          .annualConditionsMetSubjectToArt342Gates
      let missingFacts : List FactKey :=
        if st != .needsEvidence then []
        else
          let otherUnresolved :=
            f.otherProductProduced.isNone ||
            f.otherProductProduced == some .unclassifiedOtherProductNeedsArt335Check
          let step1 :=
            missingIfNone (.inputFact "f_other_product_produced" []) f.otherProductProduced ++
            (if f.isNewlyEstablished then
              missingIfNone (.inputFact "f_declared_current_year_qty" []) f.declaredCurrentYearQty
            else
              missingIfNone (.inputFact "f_prior_year_actual_qty" []) f.priorYearActualQty) ++
            (if breachOutcome == .pendingEvidence && f.actualCurrentYearQty.isSome then
              if f.isNewlyEstablished then
                missingIfNone (.inputFact "f_declared_current_year_qty" []) f.declaredCurrentYearQty
              else if f.declaredCurrentYearQty.isNone then
                if f.annex2CeilingUndertakingFiled.isNone then
                  [.inputFact "f_annex2_ceiling_undertaking_filed" []]
                else if f.annex2CeilingUndertakingFiled == some false then
                  [.inputFact "f_declared_current_year_qty" []]
                else []
              else []
            else [])
          let step2 :=
            if breachOutcome == .yes then
              match f.producerKind with
              | .smallBreweryArt349 =>
                  match f.isBeerMixtureHg5_1 with
                  | none => [.inputFact "f_is_beer_mixture_hg5_1" []]
                  | some false => missingIfNone (.inputFact "f_plato_degrees" []) f.platoDegrees
                  | some true =>
                      match f.beerMixtureBaseVolumeAndPlatoSeparated with
                      | none => [.inputFact "f_beer_mixture_base_volume_and_plato_separated" []]
                      | some true =>
                          missingIfNone (.inputFact "f_ordinary_non_mixture_excess_hl_hg5_1" [])
                            f.ordinaryNonMixtureExcessHlHg5_1 ++
                          missingIfNone (.inputFact "f_allocated_excess_beer_base_hl_hg5_1" [])
                            f.allocatedExcessBeerBaseHlHg5_1 ++
                          missingIfNone (.inputFact "f_allocated_beer_base_plato_degrees_hg5_1" [])
                            f.allocatedBeerBasePlatoDegreesHg5_1 ++
                          (match f.ordinaryNonMixtureExcessHlHg5_1 with
                           | some ordHl =>
                               if decide (0 < ordHl) then
                                 missingIfNone (.inputFact "f_plato_degrees" []) f.platoDegrees
                               else []
                           | none => [])
                      | some false => []
              | .smallFermentedBeverageProducerArt351 =>
                  missingIfNone (.inputFact "f_fermented_excess_bucket" []) f.fermentedExcessBucket
              | _ => []
            else if !otherUnresolved && step1.isEmpty then
              (if declTimely == .pendingEvidence then
                missingIfNone (.inputFact "f_declaration_filed_date" []) f.declarationFiledDay
              else []) ++
              (if declAuthValid == .pendingEvidence then
                missingIfNone (.inputFact "f_declaration_filed_at_competent_authority_hg_annex2" [])
                  f.declarationFiledAtCompetentAuthorityHgAnnex2
              else []) ++
              (if declComplete == .pendingEvidence then
                (if f.isNewlyEstablished then
                  missingIfNone (.inputFact "f_declared_current_year_qty" []) f.declaredCurrentYearQty
                else
                  (if f.declaredCurrentYearQty.isNone && f.annex2CeilingUndertakingFiled.isNone then
                    [.inputFact "f_annex2_ceiling_undertaking_filed" []]
                  else []) ++
                  (if f.producerKind != .smallSparklingWineProducerArt350 then
                    missingIfNone (.inputFact "f_prior_year_actual_qty" []) f.priorYearActualQty
                  else
                    missingIfNone (.inputFact "f_wine_year_declaration_content_confirmed_hg10_3" [])
                      f.wineYearDeclarationContentConfirmedHg10_3)) ++
                (if f.producerKind == .smallDistilleryArt353 then
                  missingIfNone (.inputFact "f_distillery_declaration_lists_service_qty_separately" [])
                    f.distilleryDeclarationListsServiceQtySeparately
                else [])
              else [])
            else []
          (step1 ++ step2).eraseDups
      { status := st
      , statutoryCeilingQty := cap
      , statutoryAnnex1UnitRateLei := statRateOut
      , annualDeclarationDeadline := declDue
      , annualDeclarationTimely := declTimely
      , annualDeclarationAuthorityValid := declAuthValid
      , annualDeclarationContentComplete := declComplete
      , startupDeclarationValid := startupValid
      , disqualifiedNextYearByPriorExcess := priorBar
      , disqualifiedByOtherArt335_2_aProduct := otherArt335Bar
      , declarationBreachedWithExcess := breachOutcome
      , excessOverCeilingQty := excessQty
      , clawbackAssessmentDay := assessDay
      , clawbackPaymentDeadline := payDay
      , clawbackAmountLei := clawbackLei
      , missingFacts := missingFacts }

/-!
## 5. Small Distillery Per-Person 50 L Service Exclusion & Rolling Cutoff (`Art. 353(2), (5)`)
-/

structure Art353IndividualServiceLot where
  customerId : Nat
  litresProduced : Rat
  abvPct : Rat
  priorYearToDateServiceLitresForCustomer : Rat
  documentedQualifyingFruitServiceHg12 : Bool
deriving DecidableEq, Repr

inductive Art353MovementKind where
  | releaseForConsumption
  | deliveryUnderExciseSuspension
deriving DecidableEq, Repr

inductive Art353DistilleryStatus where
  | distilleryGatesMetSubjectToArt342AndAnnualGates
  | failsIndependenceOrLicence
  | exceeds10HlNetCeilingInBreachMonthWithdrawalNextMonth
  | reducedRateWithdrawnFromNextMonthArt353_5
  | staleBreachDateOutsideRelevantCycle
  | notApplicableBeforeOg4_2022Commencement
  | referTransitional2022Period
  | referMixedAbvStrengthAllocation
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art353SmallDistilleryFacts where
  asOfDay : Day
  independentOfOtherDistillery : Option Bool
  noOtherDistilleryProductLicence : Option Bool
  grossAnnualPureAlcoholHl : Rat
  individualServiceLots : List Art353IndividualServiceLot
  firstExcessDay : Option Day
  movementKind : Art353MovementKind
deriving DecidableEq, Repr

structure Art353SmallDistilleryResult where
  status : Art353DistilleryStatus
  rawServicePureAlcoholHl : Section4QtyStatus
  excludedServicePureAlcoholHl : Section4QtyStatus
  countedNetPureAlcoholHl : Section4QtyStatus
  netWithin10HlCeiling : Section4BoolStatus
  withdrawnFromNextMonthArt353_5 : Section4BoolStatus
  reducedRateWithdrawalStartDay : Section4DateStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def serviceLotsValid : List Art353IndividualServiceLot → Bool
  | [] => true
  | lot :: rest =>
      decide (0 ≤ lot.litresProduced) &&
      decide (0 ≤ lot.abvPct) && decide (lot.abvPct ≤ 100) &&
      decide (0 ≤ lot.priorYearToDateServiceLitresForCustomer) &&
      serviceLotsValid rest

private def sumRawServicePureAlcoholHl : List Art353IndividualServiceLot → Rat
  | [] => 0
  | lot :: rest =>
      (lot.litresProduced * (lot.abvPct / 100) / 100) + sumRawServicePureAlcoholHl rest

private structure Art353CustAgg where
  customerId : Nat
  priorLitres : Rat
  totalQualLitres : Rat
  firstPosAbv : Option Rat
  hasMixedPosAbv : Bool
  totalQualPureHl : Rat
deriving DecidableEq

private def upsertCustAgg
    (lot : Art353IndividualServiceLot) : List Art353CustAgg → Except Bool (List Art353CustAgg)
  | [] =>
      let pos := decide (0 < lot.litresProduced)
      .ok [{ customerId := lot.customerId
           , priorLitres := lot.priorYearToDateServiceLitresForCustomer
           , totalQualLitres := lot.litresProduced
           , firstPosAbv := if pos then some lot.abvPct else none
           , hasMixedPosAbv := false
           , totalQualPureHl := lot.litresProduced * (lot.abvPct / 100) / 100 }]
  | c :: rest =>
      if c.customerId == lot.customerId then
        if decide (lot.priorYearToDateServiceLitresForCustomer != c.priorLitres) then
          .error true
        else
          let pos := decide (0 < lot.litresProduced)
          let (newFirst, newMixed) :=
            if !pos then (c.firstPosAbv, c.hasMixedPosAbv)
            else match c.firstPosAbv with
            | none => (some lot.abvPct, c.hasMixedPosAbv)
            | some a => (some a, c.hasMixedPosAbv || decide (lot.abvPct != a))
          .ok ({ c with
                 totalQualLitres := c.totalQualLitres + lot.litresProduced
               , firstPosAbv := newFirst
               , hasMixedPosAbv := newMixed
               , totalQualPureHl := c.totalQualPureHl + (lot.litresProduced * (lot.abvPct / 100) / 100) } :: rest)
      else do
        let rest' ← upsertCustAgg lot rest
        .ok (c :: rest')

private def aggregateQualifyingCustomers
    (lots : List Art353IndividualServiceLot)
    (acc : List Art353CustAgg := []) : Except Bool (List Art353CustAgg) :=
  match lots with
  | [] => .ok acc
  | lot :: rest =>
      if !lot.documentedQualifyingFruitServiceHg12 then
        aggregateQualifyingCustomers rest acc
      else do
        let acc' ← upsertCustAgg lot acc
        aggregateQualifyingCustomers rest acc'

private def sumAggregatedCustomerExcludedHl : List Art353CustAgg → Except Bool Rat
  | [] => .ok 0
  | c :: rest => do
      let rem : Rat := RatUtil.clampNonneg (50 - c.priorLitres)
      let custExcl : Rat ←
        if decide (c.totalQualLitres ≤ rem) then
          .ok c.totalQualPureHl
        else if decide (rem == 0) then
          .ok 0
        else if c.hasMixedPosAbv then
          -- F5: order-independent mixed-strength referral whenever distinct positive-volume strengths exceed remaining 50 L cap!
          .error false
        else
          match c.firstPosAbv with
          | some a => .ok (rem * (a / 100) / 100)
          | none => .ok 0
      let tailHl ← sumAggregatedCustomerExcludedHl rest
      .ok (custExcl + tailHl)

/-- Returns `Except Bool Rat`: `Except.error true` = inconsistent prior litres for same customer (invalidInput);
    `Except.error false` = order-independent mixed positive-volume ABV strengths exceeding remaining 50 L cap. -/
private def computePerCustomerExcludedHl (lots : List Art353IndividualServiceLot) : Except Bool Rat := do
  let aggs ← aggregateQualifyingCustomers lots
  sumAggregatedCustomerExcludedHl aggs

private def mkDistErr (st : Art353DistilleryStatus) : Art353SmallDistilleryResult :=
  { status := st
  , rawServicePureAlcoholHl := .notApplicable
  , excludedServicePureAlcoholHl := .notApplicable
  , countedNetPureAlcoholHl := .notApplicable
  , netWithin10HlCeiling := .notApplicable
  , withdrawnFromNextMonthArt353_5 := .notApplicable
  , reducedRateWithdrawalStartDay := .notApplicable
  , missingFacts := [] }

def evalArt353SmallDistilleryNetAndCutoff (f : Art353SmallDistilleryFacts) : Art353SmallDistilleryResult :=
  let (asOfY, _, _) := Core.dayToYmd f.asOfDay
  -- P3: reject any future firstExcessDay after asOfDay (including later in the same month)
  let badExcessDay : Bool :=
    match f.firstExcessDay with
    | some bx => decide (f.asOfDay < bx)
    | none => false
  let staleExcessDay : Bool :=
    match f.firstExcessDay with
    | some bx =>
        let (bxY, _, _) := Core.dayToYmd bx
        decide (bxY + 1 < asOfY)
    | none => false
  if f.grossAnnualPureAlcoholHl < 0 || !serviceLotsValid f.individualServiceLots || badExcessDay then
    mkDistErr .invalidInput
  else if asOfY < 2022 then
    -- P2-2: OG 4/2022 introduced Art. 342(1^6) 50 L exclusion and updated Art. 353(2)-(9) from 1 Feb 2022
    mkDistErr .notApplicableBeforeOg4_2022Commencement
  else if asOfY == 2022 then
    -- P2-2: Transitional 2022 year (OG 4/2022 effective 1 Feb 2022; Law 112/2022 amended Art. 353(2) on 29 Apr 2022)
    mkDistErr .referTransitional2022Period
  else if staleExcessDay then
    mkDistErr .staleBreachDateOutsideRelevantCycle
  else
    let rawHl := sumRawServicePureAlcoholHl f.individualServiceLots
    -- F5: reconcile UNCAPPED gross service alcohol against gross production BEFORE capping!
    if rawHl > f.grossAnnualPureAlcoholHl then
      mkDistErr .invalidInput
    else match computePerCustomerExcludedHl f.individualServiceLots with
    | .error true => mkDistErr .invalidInput
    | .error false =>
        { status := .referMixedAbvStrengthAllocation
        , rawServicePureAlcoholHl := .determined rawHl
        , excludedServicePureAlcoholHl := .pendingEvidence
        , countedNetPureAlcoholHl := .pendingEvidence
        , netWithin10HlCeiling := .pendingEvidence
        , withdrawnFromNextMonthArt353_5 := .pendingEvidence
        , reducedRateWithdrawalStartDay := .pendingEvidence
        , missingFacts := [] }
    | .ok exclHl =>
        let netHl := f.grossAnnualPureAlcoholHl - exclHl
        let within10 : Section4BoolStatus := if decide (netHl ≤ 10) then .yes else .no
        let withdrawalStart : Section4DateStatus :=
          match f.firstExcessDay with
          | some bx => .determined (firstOfNextMonth bx)
          | none => if decide (10 < netHl) then .pendingEvidence else .notApplicable
        let withdrawnOut : Section4BoolStatus :=
          match f.firstExcessDay with
          | some bx =>
              let s := firstOfNextMonth bx
              if s ≤ f.asOfDay then .yes else .no
          | none =>
              if decide (10 < netHl) then .pendingEvidence else .no
        let indepOk := optAnd f.independentOfOtherDistillery f.noOtherDistilleryProductLicence
        let st : Art353DistilleryStatus :=
          match indepOk with
          | some false => .failsIndependenceOrLicence
          | _ =>
              if withdrawnOut == .yes then .reducedRateWithdrawnFromNextMonthArt353_5
              else if decide (10 < netHl) && f.firstExcessDay == none then .needsEvidence
              else if decide (10 < netHl) && withdrawnOut == .no then
                .exceeds10HlNetCeilingInBreachMonthWithdrawalNextMonth
              else match indepOk with
              | some true => .distilleryGatesMetSubjectToArt342AndAnnualGates
              | _ => .needsEvidence
        { status := st
        , rawServicePureAlcoholHl := .determined rawHl
        , excludedServicePureAlcoholHl := .determined exclHl
        , countedNetPureAlcoholHl := .determined netHl
        , netWithin10HlCeiling := within10
        , withdrawnFromNextMonthArt353_5 := withdrawnOut
        , reducedRateWithdrawalStartDay := withdrawalStart
        , missingFacts :=
            if st != .needsEvidence then []
            else
              missingIfNone (.inputFact "f_independent_of_other_distillery" []) f.independentOfOtherDistillery ++
              missingIfNone (.inputFact "f_no_other_distillery_product_licence" []) f.noOtherDistilleryProductLicence ++
              (if within10 == .no then
                missingIfNone (.inputFact "f_first_excess_date" []) f.firstExcessDay
              else []) }

/-!
## 6. Universal Kernel-Checked Proofs & F1–F8 Counterexample Regressions
-/

/-- F1 universal proof: across ALL 4 small-producer kinds, known prior-year excess strictly above the
    statutory ceiling (`priorYearActualQty > ceiling`) ALWAYS bars the reduced rate (even if `isNewlyEstablished = true`),
    provided no invalid/pre-commencement/other-product override fires first. -/
theorem art349_353_prior_excess_never_overridden_by_startup
    (kind : Section4SmallProducerKind)
    (priorQty declQty : Rat)
    (hPriorOver : producerKindCeiling kind < priorQty)
    (hPriorNonneg : ¬ (priorQty < 0))
    (hDeclNonneg : ¬ (declQty < 0)) :
    (evalSection4SmallProducerAnnualObligations {
      producerKind := kind
      calendarYear := 2026
      isNewlyEstablished := true
      declarationFiledDay := none
      declarationFiledAtCompetentAuthorityHgAnnex2 := none
      declaredCurrentYearQty := some declQty
      priorYearActualQty := some priorQty
      actualCurrentYearQty := none
      standardUnitExciseRateLei := none
      platoDegrees := none
      isBeerMixtureHg5_1 := none
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .noneOther
      distilleryDeclarationListsServiceQtySeparately := none
    }).status = .disqualifiedPriorYearExcess := by
  have hDec : decide (producerKindCeiling kind < priorQty) = true := decide_eq_true hPriorOver
  cases kind <;> simp [evalSection4SmallProducerAnnualObligations, producerKindCeiling,
    statutoryAnnex1Rate, hPriorNonneg, hDeclNonneg] at hDec ⊢ <;> simp [hDec]

/-- Concrete kernel-checked regressions closing F1–F8 counterexamples. -/
theorem art349_353_review_counterexamples :
    -- F1: startup forecast below cap with prior excess -> disqualifiedPriorYearExcess across all 4 kinds
    let f1Dist := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallDistilleryArt353
      calendarYear := 2026
      isNewlyEstablished := true
      declarationFiledDay := none
      declarationFiledAtCompetentAuthorityHgAnnex2 := none
      declaredCurrentYearQty := some 9
      priorYearActualQty := some 11
      actualCurrentYearQty := none
      standardUnitExciseRateLei := none
      platoDegrees := none
      isBeerMixtureHg5_1 := none
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .noneOther
      distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F2: 2026 brewery clawback uses statutory 5.83 lei/hl/Plato -> 10,000 * 12 * 5.83 = 699,600 lei; caller 5 lei rejected
    let f2Beer2026 := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349
      calendarYear := 2026
      isNewlyEstablished := false
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 180000
      priorYearActualQty := some 190000
      actualCurrentYearQty := some 210000
      standardUnitExciseRateLei := none
      platoDegrees := some 12
      isBeerMixtureHg5_1 := some false
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .noneOther
      distilleryDeclarationListsServiceQtySeparately := none
    }
    let f2BadRate := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349
      calendarYear := 2026
      isNewlyEstablished := false
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 180000
      priorYearActualQty := some 190000
      actualCurrentYearQty := some 210000
      standardUnitExciseRateLei := some 5
      platoDegrees := some 12
      isBeerMixtureHg5_1 := some false
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .noneOther
      distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F3: 2021 sparkling wine -> notApplicableBeforeOg4_2022Commencement; 2028-01-15 (Sat) -> 2028-01-17 (Mon)
    let f3Wine2021 := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallSparklingWineProducerArt350
      calendarYear := 2021
      isNewlyEstablished := false
      declarationFiledDay := none
      declarationFiledAtCompetentAuthorityHgAnnex2 := none
      declaredCurrentYearQty := some 900
      priorYearActualQty := some 900
      actualCurrentYearQty := some 1200
      standardUnitExciseRateLei := none
      platoDegrees := none
      isBeerMixtureHg5_1 := none
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .noneOther
      distilleryDeclarationListsServiceQtySeparately := none
    }
    let f3Sat2028 := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349
      calendarYear := 2028
      isNewlyEstablished := false
      declarationFiledDay := some (ymd 2028 1 17)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 180000
      priorYearActualQty := some 190000
      actualCurrentYearQty := none
      standardUnitExciseRateLei := none
      platoDegrees := none
      isBeerMixtureHg5_1 := none
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .noneOther
      distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F5: Two 30 L lots for SAME customer (id 1) cap at 50 L (0.25 hl -> net 10.05 hl); two different customers exclude 0.30 hl -> net 10.00 hl
    let f5SameCust := evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2026 7 15
      independentOfOtherDistillery := some true
      noOtherDistilleryProductLicence := some true
      grossAnnualPureAlcoholHl := (103 : Rat) / 10
      individualServiceLots := [⟨1, 30, 50, 0, true⟩, ⟨1, 30, 50, 0, true⟩]
      firstExcessDay := some (ymd 2026 7 10)
      movementKind := .releaseForConsumption
    }
    let f5DiffCust := evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2026 7 15
      independentOfOtherDistillery := some true
      noOtherDistilleryProductLicence := some true
      grossAnnualPureAlcoholHl := (103 : Rat) / 10
      individualServiceLots := [⟨1, 30, 50, 0, true⟩, ⟨2, 30, 50, 0, true⟩]
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    -- F6 & F7: HG 11(2) 2 bar 12% non-wholly-fermented -> 352(2); 22060039 mead 6% 3 bar -> pos 3.1.2
    let f6Hg11_2 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_31
      abvPct := 12
      isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none
      entirelyFromFermentation := some false
      obtainedWithoutEnrichment := none
      mushroomStopperTied := some false
      co2PressureBar := some 2
      co2PressureMeasuredAt20C := some true
      fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true
      addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some false
      flavorCarrierAbvIncreasePct := some 0
      flavorChangedOriginalCharacterArt351_1_1 := none
      isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some false
      incorporated2207_2208ComponentAbvPct := none
    }
    let f7Mead3Bar := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_39
      abvPct := 6
      isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none
      entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none
      mushroomStopperTied := some false
      co2PressureBar := some 3
      co2PressureMeasuredAt20C := some true
      fermentedSpecialty := .meadFromHoneySolution
      fromPermittedArt351_1_1Substrate := some true
      addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some false
      flavorCarrierAbvIncreasePct := some 0
      flavorChangedOriginalCharacterArt351_1_1 := none
      isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some false
      incorporated2207_2208ComponentAbvPct := none
    }
    -- F5: all 3 permutations of mixed strengths (40,60,60,40 / 60,40,40,60 / 40,40,60,60) refer uniformly
    let mkPerm (a b c d : Rat) := evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2026 7 1
      independentOfOtherDistillery := some true
      noOtherDistilleryProductLicence := some true
      grossAnnualPureAlcoholHl := (1025 : Rat) / 100
      individualServiceLots := [⟨1, 15, a, 0, true⟩, ⟨1, 15, b, 0, true⟩, ⟨1, 15, c, 0, true⟩, ⟨1, 15, d, 0, true⟩]
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    let f5Perm1 := mkPerm 40 60 60 40
    let f5Perm2 := mkPerm 60 40 40 60
    let f5Perm3 := mkPerm 40 40 60 60
    f1Dist.status = .disqualifiedPriorYearExcess ∧
    f2Beer2026.status = .clawbackDueForExcess ∧
    f2Beer2026.clawbackAmountLei = .determined 699600 ∧
    f2BadRate.status = .invalidInput ∧
    f3Wine2021.status = .notApplicableBeforeOg4_2022Commencement ∧
    f3Sat2028.annualDeclarationDeadline = .determined (ymd 2028 1 17) ∧
    f3Sat2028.annualDeclarationTimely = .yes ∧
    f5SameCust.excludedServicePureAlcoholHl = .determined ((25 : Rat) / 100) ∧
    f5SameCust.countedNetPureAlcoholHl = .determined ((1005 : Rat) / 100) ∧
    f5DiffCust.excludedServicePureAlcoholHl = .determined ((3 : Rat) / 10) ∧
    f5DiffCust.countedNetPureAlcoholHl = .determined 10 ∧
    f5DiffCust.status = .distilleryGatesMetSubjectToArt342AndAnnualGates ∧
    f5Perm1.status = .referMixedAbvStrengthAllocation ∧
    f5Perm2.status = .referMixedAbvStrengthAllocation ∧
    f5Perm3.status = .referMixedAbvStrengthAllocation ∧
    f5Perm1.rawServicePureAlcoholHl = .determined ((3 : Rat) / 10) ∧
    f6Hg11_2.alcoholClass = .intermediateProductReclassifiedArt352_2 ∧
    f7Mead3Bar.fermentedAnnex1Position = .pos3_1_2Mead := by
  decide +kernel

/-- Kernel-verified regressions closing the final F2 (partial beer mixture 524,700 lei, zero base blocked,
    contradictory ordinary+mixture blocked) and F3/F4 (all 4 cap+1 forecasts rejected/referred preserving
    excess and withholding zero clawback; new wine producer without prior vintage; ceiling undertaking without
    exact numeric forecast) review items. -/
theorem art349_353_final_f2_f3_f4_checks :
    -- F3/F4: all 4 cap+1 forecasts refer contradictory forecast, keep excess = 1, NEVER certify 0.00 or filing complete
    let capPlus1 (k : Section4SmallProducerKind) (c : Rat) (wy : Option Bool) (fb : Option Section4FermentedExcessBucket) (ds : Option Bool) :=
      evalSection4SmallProducerAnnualObligations {
        producerKind := k, calendarYear := 2026, isNewlyEstablished := false
        declarationFiledDay := some (ymd 2026 1 15)
        declarationFiledAtCompetentAuthorityHgAnnex2 := some true
        declaredCurrentYearQty := some (c + 1)
        priorYearActualQty := some c
        actualCurrentYearQty := some (c + 1)
        standardUnitExciseRateLei := none
        platoDegrees := some 12
        isBeerMixtureHg5_1 := some false
        beerMixtureBaseVolumeAndPlatoSeparated := none
        allocatedExcessBeerBaseHlHg5_1 := none
        allocatedBeerBasePlatoDegreesHg5_1 := none
        wineYearDeclarationContentConfirmedHg10_3 := wy
        fermentedExcessBucket := fb
        otherProductProduced := some .noneOther
        distilleryDeclarationListsServiceQtySeparately := ds
      }
    let rBeer := capPlus1 .smallBreweryArt349 200000 none none none
    let rWine := capPlus1 .smallSparklingWineProducerArt350 1000 (some true) none none
    let rFerm := capPlus1 .smallFermentedBeverageProducerArt351 15000 none (some .stillOtherPos3_1) none
    let rDist := capPlus1 .smallDistilleryArt353 10 none none (some true)
    -- F2: partial beer mixture: 5,000 ordinary @ 12 Plato + 5,000 mixed (3,000 base @ 10 Plato) -> 524,700 lei
    let f2PartialMix := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349, calendarYear := 2026, isNewlyEstablished := false
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 199999, priorYearActualQty := some 200000, actualCurrentYearQty := some 210000
      standardUnitExciseRateLei := none, platoDegrees := some 12
      isBeerMixtureHg5_1 := some true, beerMixtureBaseVolumeAndPlatoSeparated := some true
      ordinaryNonMixtureExcessHlHg5_1 := some 5000
      allocatedExcessBeerBaseHlHg5_1 := some 3000, allocatedBeerBasePlatoDegreesHg5_1 := some 10
      wineYearDeclarationContentConfirmedHg10_3 := none, fermentedExcessBucket := none
      otherProductProduced := some .noneOther, distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F2: zero allocated beer base on positive mixture excess -> invalidInput (never 0.00!)
    let f2ZeroBase := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349, calendarYear := 2026, isNewlyEstablished := false
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 199999, priorYearActualQty := some 200000, actualCurrentYearQty := some 210000
      standardUnitExciseRateLei := none, platoDegrees := some 12
      isBeerMixtureHg5_1 := some true, beerMixtureBaseVolumeAndPlatoSeparated := some true
      ordinaryNonMixtureExcessHlHg5_1 := some 0
      allocatedExcessBeerBaseHlHg5_1 := some 0, allocatedBeerBasePlatoDegreesHg5_1 := some 10
      wineYearDeclarationContentConfirmedHg10_3 := none, fermentedExcessBucket := none
      otherProductProduced := some .noneOther, distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F2: contradictory ordinary-only flag + separated mixture allocation -> invalidInput (never 699,600!)
    let f2ContraOrd := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349, calendarYear := 2026, isNewlyEstablished := false
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 199999, priorYearActualQty := some 200000, actualCurrentYearQty := some 210000
      standardUnitExciseRateLei := none, platoDegrees := some 12
      isBeerMixtureHg5_1 := some false, beerMixtureBaseVolumeAndPlatoSeparated := some true
      allocatedExcessBeerBaseHlHg5_1 := some 6000, allocatedBeerBasePlatoDegreesHg5_1 := some 10
      wineYearDeclarationContentConfirmedHg10_3 := none, fermentedExcessBucket := none
      otherProductProduced := some .noneOther, distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F3/F4: new sparkling wine producer (999 forecast, 900 actual, no prior vintage) -> passes without wine-year defect
    let f3NewWine := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallSparklingWineProducerArt350, calendarYear := 2026, isNewlyEstablished := true
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 999, priorYearActualQty := none, actualCurrentYearQty := some 900
      standardUnitExciseRateLei := none, platoDegrees := none
      isBeerMixtureHg5_1 := none, beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none, allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := some false, fermentedExcessBucket := none
      otherProductProduced := some .noneOther, distilleryDeclarationListsServiceQtySeparately := none
    }
    -- F3/F4: established producer below cap with Annex 2 ceiling undertaking & no exact numeric forecast -> passes!
    let f3UndertakingOnly := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349, calendarYear := 2026, isNewlyEstablished := false
      declarationFiledDay := some (ymd 2026 1 15)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      annex2CeilingUndertakingFiled := some true
      declaredCurrentYearQty := none, priorYearActualQty := some 180000, actualCurrentYearQty := some 190000
      standardUnitExciseRateLei := none, platoDegrees := none
      isBeerMixtureHg5_1 := none, beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none, allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none, fermentedExcessBucket := none
      otherProductProduced := some .noneOther, distilleryDeclarationListsServiceQtySeparately := none
    }
    rBeer.status = .referContradictoryOverCeilingForecast ∧
    rBeer.annualDeclarationContentComplete = .no ∧
    rBeer.excessOverCeilingQty = .determined 1 ∧
    rBeer.clawbackAmountLei = .notApplicable ∧
    rWine.status = .referContradictoryOverCeilingForecast ∧
    rWine.excessOverCeilingQty = .determined 1 ∧
    rWine.clawbackAmountLei = .notApplicable ∧
    rFerm.status = .referContradictoryOverCeilingForecast ∧
    rFerm.excessOverCeilingQty = .determined 1 ∧
    rFerm.clawbackAmountLei = .notApplicable ∧
    rDist.status = .referContradictoryOverCeilingForecast ∧
    rDist.excessOverCeilingQty = .determined 1 ∧
    rDist.clawbackAmountLei = .notApplicable ∧
    f2PartialMix.status = .clawbackDueForExcess ∧
    f2PartialMix.clawbackAmountLei = .determined 524700 ∧
    f2ZeroBase.status = .invalidInput ∧
    f2ContraOrd.status = .invalidInput ∧
    f3NewWine.status = .annualConditionsMetSubjectToArt342Gates ∧
    f3NewWine.annualDeclarationContentComplete = .yes ∧
    f3UndertakingOnly.status = .annualConditionsMetSubjectToArt342Gates ∧
    f3UndertakingOnly.annualDeclarationContentComplete = .yes := by
  decide +kernel

private theorem mkClsStatus_ne_ethylAlcohol (st : Section4ClassifyStatus) (p20 : Section4BoolStatus) :
    (mkClsStatus st p20).alcoholClass ≠ .ethylAlcoholArt353 := by
  unfold mkClsStatus
  split <;> simp

private theorem mkCls_ne_ethylAlcohol
    (cls : Section4AlcoholClass) (pos : Section4FermentedAnnex1Pos) (p20 : Section4BoolStatus)
    (h : cls ≠ .ethylAlcoholArt353) :
    (mkCls cls pos p20).alcoholClass ≠ .ethylAlcoholArt353 := h

private theorem ite_alcoholClass_ne {p : Prop} [Decidable p] {a b : Section4AlcoholResult}
    (ha : a.alcoholClass ≠ .ethylAlcoholArt353) (hb : b.alcoholClass ≠ .ethylAlcoholArt353) :
    (if p then a else b).alcoholClass ≠ .ethylAlcoholArt353 := by
  split <;> assumption

private theorem evalArt351And352Cascade_ne_ethylAlcohol
    (f : Section4AlcoholFacts) (isSparkling hg11_2 : Bool) (p20 : Section4BoolStatus) :
    (evalArt351And352Cascade f isSparkling hg11_2 p20).alcoholClass ≠ .ethylAlcoholArt353 := by
  unfold evalArt351And352Cascade
  dsimp only
  repeat (any_goals (first
    | exact mkClsStatus_ne_ethylAlcohol _ _
    | (apply mkCls_ne_ethylAlcohol; decide)
    | apply ite_alcoholClass_ne
    | split))

/-- P1 universal proof (all Chapter 22 drinks <= 22% vol, excluding Art. 353(1)(d) potable spirits):
    NO non-potable-spirit drink in NC 2203, 2204, 2205, or 2206 with `abvPct <= 22` EVER classifies as
    `.ethylAlcoholArt353` under Art. 353(1)(a), regardless of incorporated NC 2207/2208 spirits or any other field. -/
theorem art349_353_p1_chapter22_le22_never_ethyl_alcohol
    (f : Section4AlcoholFacts)
    (hNotPotable : f.isPotableSpirituousBeverage ≠ some true)
    (hNot2207 : f.cnCode ≠ .cn2207Or2208)
    (hNotOther : f.cnCode ≠ .otherCnCode)
    (hNotGt22 : ¬ (22 < f.abvPct)) :
    (evalSection4AlcoholClassification f).alcoholClass ≠ .ethylAlcoholArt353 := by
  have hBeqPot : (f.isPotableSpirituousBeverage == some true) = false := beq_false_of_ne hNotPotable
  have hBeq2207 : (f.cnCode == .cn2207Or2208) = false := beq_false_of_ne hNot2207
  have hBeqOther : (f.cnCode == .otherCnCode) = false := beq_false_of_ne hNotOther
  unfold evalSection4AlcoholClassification attachSection4Missing
  extract_lets _ _ _ _ _ _ _ _ _ _ _ abvGt22
  have hGt22False : abvGt22 = false := by simp [abvGt22, hNotGt22]
  simp only [hBeqPot, hBeq2207, hBeqOther, hGt22False, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  clear_value *
  repeat (any_goals (first
    | exact evalArt351And352Cascade_ne_ethylAlcohol _ _ _ _
    | exact mkClsStatus_ne_ethylAlcohol _ _
    | (apply mkCls_ne_ethylAlcohol; decide)
    | apply ite_alcoholClass_ne
    | split))

/-- P1 specific theorem: fortified NC 2204 (`cn2204Other`) at 18% < ABV <= 22% (not wholly fermented)
    with incorporated NC 2207/2208 spirit of any strength (e.g. 77% port wine) classifies directly as
    `.intermediateProductArt352_1`. -/
theorem art349_353_p1_fortified_wine_never_ethyl_alcohol
    (abv compAbv : Rat)
    (hNonneg : ¬ (abv < 0))
    (hLe100 : ¬ (abv > 100))
    (hGt1_2 : (12 : Rat) / 10 < abv)
    (hNotLe18 : ¬ (abv ≤ 18))
    (hNotGt22 : ¬ (22 < abv))
    (hCompNonneg : ¬ (compAbv < 0))
    (hCompLe100 : ¬ (100 < compAbv)) :
    (evalSection4AlcoholClassification {
      cnCode := .cn2204Other
      abvPct := abv
      isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none
      entirelyFromFermentation := some false
      obtainedWithoutEnrichment := none
      mushroomStopperTied := none
      co2PressureBar := none
      co2PressureMeasuredAt20C := none
      fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none
      addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none
      flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none
      isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true
      incorporated2207_2208ComponentAbvPct := some compAbv
    }).alcoholClass = .intermediateProductArt352_1 := by
  simp [evalSection4AlcoholClassification, attachSection4Missing, isCn2204Or2205, isCn2206, mkCls,
    hNonneg, hLe100, hCompNonneg, hCompLe100, hNotGt22, hGt1_2, hNotLe18]

/-- P2-2 universal proof: across ALL 4 small-producer kinds, calendar years 2016..2021 predate
    OG 4/2022 commencement (1 Feb 2022) and return `notApplicableBeforeOg4_2022Commencement`. -/
theorem art349_353_p2_pre_og4_2022_not_applicable_all_kinds
    (kind : Section4SmallProducerKind)
    (yr : Nat)
    (hGe : 2016 ≤ yr)
    (hLt : yr < 2022) :
    (evalSection4SmallProducerAnnualObligations {
      producerKind := kind
      calendarYear := yr
      isNewlyEstablished := false
      declarationFiledDay := none
      declarationFiledAtCompetentAuthorityHgAnnex2 := none
      declaredCurrentYearQty := none
      priorYearActualQty := none
      actualCurrentYearQty := none
      standardUnitExciseRateLei := none
      platoDegrees := none
      isBeerMixtureHg5_1 := none
      beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none
      allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none
      fermentedExcessBucket := none
      otherProductProduced := some .otherArt335_2_aAlcoholProduct
      distilleryDeclarationListsServiceQtySeparately := none
    }).status = .notApplicableBeforeOg4_2022Commencement := by
  have hNotLt2016 : ¬ (yr < 2016) := by omega
  simp [evalSection4SmallProducerAnnualObligations, mkAnnualErr, hNotLt2016, hLt]

/-- Concrete kernel-verified regressions closing Opus P1, P2-1..P2-5 and P3 findings. -/
theorem art349_353_p1_p2_checks :
    -- P1: Port wine (NC 2204, 20%, +77% spirit), vermouth (NC 2205, 16%, +77% spirit), beer (NC 2203, 8%, +77% spirit)
    let p1Port := evalSection4AlcoholClassification {
      cnCode := .cn2204Other, abvPct := 20, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some false
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 77
    }
    let p1Beer := evalSection4AlcoholClassification {
      cnCode := .cn2203Beer, abvPct := 8, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := none
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 77
    }
    -- P2-1: NC 2204 12% wholly fermented without grape flag -> stillWineArt350; explicit false -> refer (NOT Art. 351!)
    let p2WineOmit := evalSection4AlcoholClassification {
      cnCode := .cn2204Other, abvPct := 12, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some false, incorporated2207_2208ComponentAbvPct := none
    }
    let p2WineFalse := evalSection4AlcoholClassification {
      cnCode := .cn2204Other, abvPct := 12, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := some false, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some false, incorporated2207_2208ComponentAbvPct := none
    }
    -- P2-2: Distillery 2018-07-15 -> notApplicableBeforeOg4_2022Commencement; 2022-07-15 -> referTransitional2022Period
    let p2Dist2018 := evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2018 7 15, independentOfOtherDistillery := some true
      noOtherDistilleryProductLicence := some true, grossAnnualPureAlcoholHl := (102 : Rat) / 10
      individualServiceLots := [⟨1, 50, 50, 0, true⟩], firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    let p2Dist2022 := evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2022 7 15, independentOfOtherDistillery := some true
      noOtherDistilleryProductLicence := some true, grossAnnualPureAlcoholHl := 9
      individualServiceLots := [], firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    -- P2-4: 2024 filing on 2024-01-10 -> timely = yes & passes!
    let p2Filing2024 := evalSection4SmallProducerAnnualObligations {
      producerKind := .smallBreweryArt349, calendarYear := 2024, isNewlyEstablished := false
      declarationFiledDay := some (ymd 2024 1 10)
      declarationFiledAtCompetentAuthorityHgAnnex2 := some true
      declaredCurrentYearQty := some 180000, priorYearActualQty := some 190000
      actualCurrentYearQty := some 180000, standardUnitExciseRateLei := none
      platoDegrees := none, isBeerMixtureHg5_1 := none, beerMixtureBaseVolumeAndPlatoSeparated := none
      allocatedExcessBeerBaseHlHg5_1 := none, allocatedBeerBasePlatoDegreesHg5_1 := none
      wineYearDeclarationContentConfirmedHg10_3 := none, fermentedExcessBucket := none
      otherProductProduced := some .noneOther, distilleryDeclarationListsServiceQtySeparately := none
    }
    -- P2-5: Wholly fermented NC 2206 at 8% with omitted addedFlavoringsPresent -> needsEvidence (NOT Art. 351!)
    let p2OmitFlav := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 8, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some false, incorporated2207_2208ComponentAbvPct := none
    }
    -- P3: future firstExcessDay in same month as asOfDay -> invalidInput; nc2207 1% omitted potable -> needsEvidence
    let p3FutureBx := evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2026 7 10, independentOfOtherDistillery := some true
      noOtherDistilleryProductLicence := some true, grossAnnualPureAlcoholHl := 11
      individualServiceLots := [], firstExcessDay := some (ymd 2026 7 20)
      movementKind := .releaseForConsumption
    }
    let p3Nc2207Low := evalSection4AlcoholClassification {
      cnCode := .cn2207Or2208, abvPct := 1, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := none
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := none
      containsIncorporatedCn2207Or2208 := none, incorporated2207_2208ComponentAbvPct := none
    }
    -- P2 (follow-up): wholly fermented NC 2204/2205/2206 + incorporated spirit >1.2% or unknown -> refer;
    --                 NC 2206 <= 1.2% flavour-carrier exception remains lawful!
    let p2Wine12Spirit := evalSection4AlcoholClassification {
      cnCode := .cn2204Other, abvPct := 12, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 77
    }
    let p2Wine17Spirit := evalSection4AlcoholClassification {
      cnCode := .cn2204Other, abvPct := 17, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := some true, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 77
    }
    let p2VermouthUnkSpirit := evalSection4AlcoholClassification {
      cnCode := .cn2205, abvPct := 14, isBeerNonAlcoholicMix := none
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := none, addedProhibitedAlcoholArt351_1_1 := none
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := none, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := none
    }
    let p2Nc2206Spirit77 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 8, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some false, flavorCarrierAbvIncreasePct := some 0
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 77
    }
    let p2Nc2206Carrier40 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 8, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some true, flavorCarrierAbvIncreasePct := some ((5 : Rat) / 10)
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 40
    }
    let p2Nc2206CarrierNone := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 5, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some true, flavorCarrierAbvIncreasePct := some ((5 : Rat) / 10)
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := none
    }
    let p2Nc2206Cider40 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 5, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := some 1
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .appleOrPearCider
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some true, flavorCarrierAbvIncreasePct := some ((5 : Rat) / 10)
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 40
    }
    let p2Nc2206ZeroInc40 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 8, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some true, flavorCarrierAbvIncreasePct := some 0
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 40
    }
    let p2Nc2206OmitInc40 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 8, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := some true, flavorCarrierAbvIncreasePct := none
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 40
    }
    let p2Nc2206OmitFlav40 := evalSection4AlcoholClassification {
      cnCode := .cn2206_00_59, abvPct := 8, isBeerNonAlcoholicMix := some false
      obtainedFromFreshGrapesOrGrapeMustArt350 := none, entirelyFromFermentation := some true
      obtainedWithoutEnrichment := none, mushroomStopperTied := none, co2PressureBar := none
      co2PressureMeasuredAt20C := none, fermentedSpecialty := .noneOrGeneric
      fromPermittedArt351_1_1Substrate := some true, addedProhibitedAlcoholArt351_1_1 := some false
      addedFlavoringsPresent := none, flavorCarrierAbvIncreasePct := some ((5 : Rat) / 10)
      flavorChangedOriginalCharacterArt351_1_1 := some false, isPotableSpirituousBeverage := some false
      containsIncorporatedCn2207Or2208 := some true, incorporated2207_2208ComponentAbvPct := some 40
    }
    p1Port.alcoholClass = .intermediateProductArt352_1 ∧
    p1Beer.alcoholClass = .beerArt349 ∧
    p2WineOmit.alcoholClass = .stillWineArt350 ∧
    p2WineFalse.status = .referInconsistentCiderOrCnFacts ∧
    p2Dist2018.status = .notApplicableBeforeOg4_2022Commencement ∧
    p2Dist2022.status = .referTransitional2022Period ∧
    p2Filing2024.annualDeclarationTimely = .yes ∧
    p2Filing2024.status = .annualConditionsMetSubjectToArt342Gates ∧
    p2OmitFlav.status = .needsEvidence ∧
    p3FutureBx.status = .invalidInput ∧
    p3Nc2207Low.status = .needsEvidence ∧
    p2Wine12Spirit.status = .referInconsistentCiderOrCnFacts ∧
    p2Wine17Spirit.status = .referInconsistentCiderOrCnFacts ∧
    p2VermouthUnkSpirit.status = .referInconsistentCiderOrCnFacts ∧
    p2Nc2206Spirit77.status = .referInconsistentCiderOrCnFacts ∧
    p2Nc2206Carrier40.alcoholClass = .stillFermentedArt351 ∧
    p2Nc2206CarrierNone.alcoholClass = .stillFermentedArt351 ∧
    p2Nc2206Cider40.alcoholClass = .stillFermentedArt351 ∧
    p2Nc2206Cider40.fermentedAnnex1Position = .pos3_1_1StillApplePearCider ∧
    p2Nc2206ZeroInc40.status = .referInconsistentCiderOrCnFacts ∧
    p2Nc2206OmitInc40.status = .needsEvidence ∧
    p2Nc2206OmitFlav40.status = .needsEvidence := by
  decide +kernel

theorem art349_353_missing_facts_branches :
    (evalArt353SmallDistilleryNetAndCutoff {
      asOfDay := ymd 2026 5 10
      independentOfOtherDistillery := none
      noOtherDistilleryProductLicence := some true
      grossAnnualPureAlcoholHl := 12
      individualServiceLots := []
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }).missingFacts = [
      .inputFact "f_independent_of_other_distillery" [],
      .inputFact "f_first_excess_date" []
    ] := by
  decide +kernel

end RoFiscal.Articles.Art349_353
