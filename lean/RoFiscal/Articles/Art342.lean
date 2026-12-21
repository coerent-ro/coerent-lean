-- ABOUTME: Implements Fiscal Code Art. 342 excise indexation, small-producer ceilings, family/household exemptions, certificates, still wine release, and commercial diesel refund.
-- ABOUTME: Pins all 27 active Art. 342 statutory nodes against RoFiscal.Generated.CF.T09.tree with exact rational arithmetic, pending-vs-inapplicable outcomes, and kernel-checked theorems.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve
import RoFiscal.Corpus.BatchBProvenance
import RoFiscal.Parameters.Excise

namespace RoFiscal.Articles.TitleVIII

open RoFiscal.Core
open RoFiscal.Corpus.BatchBProvenance
open RoFiscal.Parameters.Excise

/-- `Art. 342(4)` exact half-up 2-decimal rounding (`third decimal < 5 → down`, `≥ 5 → up`). -/
def roundHalfUpCents (x : Rat) : Rat :=
  Core.roundHalfUpHundredths x

/-- An excise level of Annex 1 or 2 in lei on a day, read from its dated schedule (`data/parameters/excise.json`).
    The level of the last column stays in force until an act changes it. -/
def exciseLevelOn (level : Schedule Nat) (day : Day) : Verdict Rat :=
  Verdict.map (fun (bani : Nat) => (bani : Rat) / 100) (level.eval day)

/-- First day of the stored Annex 1 and Annex 2 levels: `Legea 141/2025 Art. II pct. 49, 50` replaced both
    annexes from 1 August 2025 (`Art. VII(1)`). The annexes in force before that day are not stored. -/
def annexCoveredFrom : Day := beerExcise.earliest.first

/-- INS CPI indexation evidence for `Art. 342(1), (3), (4)` (12-month price level up to September
    of the prior year vs Oct 2014–Sep 2015). -/
structure CpiEvidence where
  comparisonSeptemberYear : Nat
  factor : Rat
deriving DecidableEq, Repr

/-- Official 2026 INS IPC Total (`Oct 2024–Sep 2025 / Oct 2014–Sep 2015`, rounded factor `1.6202`),
    computed directly from the cryptographically pinned 24-month INS series sums in
    `RoFiscal.Corpus.BatchBProvenance` (`insCpiCurSum100 = 790361762`, `insCpiRefSum100 = 487816535`,
    SHA-256 `insCpiSeriesSha256Hex`); used strictly for calendar year `2026`. -/
def insCpiEvidence : CpiEvidence :=
  let current : Rat := ((insCpiCurSum100 : Int) : Rat) / 100
  let reference : Rat := ((insCpiRefSum100 : Int) : Rat) / 100
  ⟨2025, roundHalfUpCents (100 * current / reference) / 100⟩

end RoFiscal.Articles.TitleVIII

namespace RoFiscal.Articles.Art342

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 27 active leaves of Fiscal Code Art. 342 (Legea 227/2015, 10 Dec 2026 snapshot) pinned and
kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art342Cites : List Cite := [
  { art := 34200, para :=  100, textSha := 0x60f84c665e1c7776e7c5af9ac61a5bf4138e0f54f27350b8322d06e26d6dc9a3 }, -- Art. 342(1)
  { art := 34200, para :=  101, textSha := 0x8020400e654f7b001a6eabc19ecd253a49873072bf54862bfa5484b519952694 }, -- Art. 342(1^1)
  { art := 34200, para :=  102, textSha := 0xfac985ea53e583f129930ebd575cab8cc72864ce141d09f44e0a966b436bcd1a }, -- Art. 342(1^2)
  { art := 34200, para :=  103, textSha := 0xe03eb1d5ced814d43b075f4e96a4eccb96fa3334ac31f2b2864b9ffcf9339ddc }, -- Art. 342(1^3)
  { art := 34200, para :=  104, textSha := 0xe3cb048a961d31be65b333bf05ddd58531810885bcf7739803d7140b6d51b032 }, -- Art. 342(1^4)
  { art := 34200, para :=  105, textSha := 0x0c262a3d69a8fb5249cd7365700dc6738ac8565eadc9657e343d31b74af10013 }, -- Art. 342(1^5)
  { art := 34200, para :=  106, textSha := 0x9191af505487d0001ef42de8a0991d464fb8433dc89b829c8a513e9ebb079e60 }, -- Art. 342(1^6)
  { art := 34200, para :=  107, textSha := 0x8b986882e21fa26b7bef2b1c6952539d59b89fe8ae5c56d83a6ea3aaf7e60d21 }, -- Art. 342(1^7)
  { art := 34200, para :=  108, textSha := 0x08b6e3641cea43777d301fecc7ec3851e20aa4a248271317ebc87e88bf6286cd }, -- Art. 342(1^8)
  { art := 34200, para :=  109, textSha := 0x6d36664c2ad484575da8ab61a97d501dc4934c9ad4d66a0bae807b5b665e4083 }, -- Art. 342(1^9)
  { art := 34200, para :=  110, textSha := 0xf87b432fdb9b8b4a8a3c0c7f937f15a449e8ca942384ff7435b9182a4f6fc067 }, -- Art. 342(1^10)
  { art := 34200, para :=  111, textSha := 0x43f4b76c1c67bebc3fbb60934b261669e63e69414922551789cbedf1f3edcdc1 }, -- Art. 342(1^11)
  { art := 34200, para :=  200, textSha := 0xc3270f7e1891e26fa5cc4c0b55a7a0eb90fc855f32c7ebb7ca09c2e2e6f974dc }, -- Art. 342(2)
  { art := 34200, para :=  300, textSha := 0x0b17cd659f044b8d73521c251eef247a7bed0a88252ee59ffd39169f7bafff13 }, -- Art. 342(3)
  { art := 34200, para :=  400, textSha := 0x012c00c8d279e5ccd5de3f255def1e958eccf0bd9bb01741abb3367f2a9a6a46 }, -- Art. 342(4)
  { art := 34200, para :=  700, textSha := 0xccc7ca27737af5f5599a1246b54dc1ea14338a8bf3e4371816ff0b5de93ef39d }, -- Art. 342(7)
  { art := 34200, para :=  800, textSha := 0xfac38fc0a41009c53190b10b4a8786469c48edc889dce8c9e1537a6210349ff7 }, -- Art. 342(8)
  { art := 34200, para :=  900, textSha := 0x454b9b826292d551131f2a607724713f4a2a7d2dd0b2d4ba3d3e7c6e8a2199fd }, -- Art. 342(9)
  { art := 34200, para := 1000, textSha := 0x761c7f1c663b25a1291086a641627ee47669fa7ebf316d73ed2c45bbc49f9d14 }, -- Art. 342(10)
  { art := 34200, para := 1400, textSha := 0xc5a5e59511411b54fe81ac83b60bd73c225c9250b82bc317564ef3a9d10e82f1 }, -- Art. 342(14)
  { art := 34200, para := 1500, textSha := 0x88838d9492dba57f425b533ead8c8fac06bf853ef8a5f32c15ada6e3b9262eef }, -- Art. 342(15)
  { art := 34200, para := 1600, textSha := 0x65701dea96ea880c4eba15b45b8d4f6e49b06bdc611f8452469b3ffe959185bf }, -- Art. 342(16)
  { art := 34200, para := 1700, textSha := 0x0139e31594deddf5300c28afba0569ce42724ff12cd7bfa7c40beb95ff3135c4 }, -- Art. 342(17)
  { art := 34200, para := 1800, textSha := 0xbaa53172ae792a5d18c9d8eb74fe2fdf6455ac4e9a9424d1ebda1ec596f96b2c }, -- Art. 342(18)
  { art := 34200, para := 1900, textSha := 0x5b6d39424bb2ff083de4965981251de6ff613291928a7333a537a0d7ebaf055a }, -- Art. 342(19)
  { art := 34200, para := 2000, textSha := 0x4ba4d2acfdc25537e73ef70cd11436f3f437738f2e582a09c2b0981a60844b57 }, -- Art. 342(20)
  { art := 34200, para := 2100, textSha := 0x12d622b2d230167c2f65100cf2a8690b92d0b0e294db90835a1c1affa196b39f }  -- Art. 342(21)
]

theorem art342_cites_count : art342Cites.length = 27 := by
  decide +kernel

theorem art342_cites_fresh :
    art342Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

theorem art342_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
      { art := 34200, para := 103, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcomes (Separating Pending Evidence from Inapplicable) & Calendar Helpers
-/

/-- Four-state boolean outcome separating unresolved missing facts (`pendingEvidence`) from
    genuinely inapplicable conditions (`notApplicable`). -/
inductive Art342BoolStatus where
  | yes
  | no
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact lei amount outcome separating determined figures from pending evidence and inapplicable rows. -/
inductive Art342AmountLeiStatus where
  | determined (amountLei : Rat)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact physical quantity outcome separating determined values from pending evidence and inapplicable rows. -/
inductive Art342QuantityStatus where
  | determined (quantity : Rat)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

/-- Exact calendar date outcome separating determined dates from pending evidence and inapplicable rows. -/
inductive Art342DateStatus where
  | determined (day : Day)
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

private def toBoolOutcome : Option Bool → Art342BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def firstOfMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  ymd y m 1

private def firstOfNextMonth (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  if m == 12 then ymd (y + 1) 1 1
  else ymd y (m + 1) 1

private def optAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def optOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
## 3. Annual CPI Indexation, Deflation Freeze, Half-Up Rounding & Deadlines (`Art. 342(1), (1^8), (1^9), (2), (3), (4)`)
-/

inductive Art342RateScheduleGroup where
  | indexedEnergyRows13To18OrOther
  | fuelRows10To12PetrolDiesel
  | beerArt342_1_8
  | otherAlcoholArt342_1_9
  | manufacturedTobaccoArt342_2
deriving DecidableEq, Repr

inductive Art342CpiStatus where
  | indexedAndRounded
  | indexedRateComputedLateOrInvalidTiming
  | deflationBaseUnchanged
  | frozenByLaw141_2025ArtV_1
  | exemptFromCpiAnnex1Direct
  | zeroBaseRate
  | needsCpiFactor
  | contradictsPinned2026Cpi
  | historicalScheduleOutsideScope
  | invalidInput
deriving DecidableEq, Repr

/-- Separates INS/MF procedural timing compliance from arithmetic rate computation without inventing
    an automatic forfeiture rule where `Art. 342(1)` specifies deadlines only. -/
inductive Art342CpiTimingEvidenceStatus where
  | timelyWithinUsualDeadlines
  | timelyWithinOuterDec31Deadline
  | lateOrOutOfWindowRequiresLegalReview
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

structure Art342CpiIndexationFacts where
  applicationYear : Nat
  productGroup : Art342RateScheduleGroup
  annex1BaseRateLei : Rat
  cpiFactor : Option Rat
  insCommunicationDay : Option Day
  mfPublicationDay : Option Day
deriving DecidableEq, Repr

structure Art342CpiIndexationResult where
  status : Art342CpiStatus
  nominalScheduleEffectiveDay : Art342DateStatus
  insCommunicationDeadline : Art342DateStatus
  mfUsualPublicationDeadline : Art342DateStatus
  mfLatestPublicationDeadline : Art342DateStatus
  indexationApplied : Art342BoolStatus
  unroundedRateLei : Art342AmountLeiStatus
  finalRateLei : Art342AmountLeiStatus
  insDeadlineMet : Art342BoolStatus
  mfUsualDeadlineMet : Art342BoolStatus
  mfLatestDeadlineMet : Art342BoolStatus
  proceduralTimingStatus : Art342CpiTimingEvidenceStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def evalCpiProceduralTiming (prevY : Int) (insOpt mfOpt : Option Day) (rateDetermined : Bool) :
    Art342BoolStatus × Art342BoolStatus × Art342BoolStatus × Art342CpiTimingEvidenceStatus × Bool :=
  let sepStart := ymd prevY 9 1
  let insDue := ymd prevY 10 15
  let mfUsual := ymd prevY 10 20
  let mfLatest := ymd prevY 12 31
  let insMetOpt := insOpt.map (fun d => decide (sepStart ≤ d && d ≤ insDue))
  let mfUsualOpt := mfOpt.map (fun d => decide (sepStart ≤ d && d ≤ mfUsual))
  let mfLatestOpt := mfOpt.map (fun d => decide (sepStart ≤ d && d ≤ mfLatest))
  let lateOrOutOfWindow : Bool := insMetOpt == some false || mfLatestOpt == some false
  let timingOut : Art342CpiTimingEvidenceStatus :=
    if lateOrOutOfWindow then .lateOrOutOfWindowRequiresLegalReview
    else if !rateDetermined then .pendingEvidence
    else match insMetOpt, mfUsualOpt, mfLatestOpt with
    | some true, some true, some true => .timelyWithinUsualDeadlines
    | some true, some false, some true => .timelyWithinOuterDec31Deadline
    | _, _, _ => .pendingEvidence
  (toBoolOutcome insMetOpt, toBoolOutcome mfUsualOpt, toBoolOutcome mfLatestOpt, timingOut, lateOrOutOfWindow)

/-- Evaluates `Art. 342(1), (1^8), (1^9), (2), (3), (4)` aligned with `TitleVIII`:
    - Explicitly refuses pre-2026 historical years (`.historicalScheduleOutsideScope`) so Law 141/2025
      replacement schedules are never backdated.
    - Freezes Annex 1 rows 10–12 (leaded/unleaded petrol, diesel, Art. 355(5) motor heavy fuel oil) in
      `applicationYear == 2026` under `Legea 141/2025 Art. V(1)`, returning the enacted base rate unchanged.
    - Pins official INS 2026 CPI (`insCpiEvidence.factor = 1.6202`) for `applicationYear == 2026` indexed rows
      13–18 (rejecting contradictory 2026 CPI inputs such as `0.99` with `.contradictsPinned2026Cpi`).
    - Keeps arithmetic and the nominal statutory schedule date (`nominalScheduleEffectiveDay`) separate from
      INS/MF procedural timing evidence (`proceduralTimingStatus`), preserving `.pendingEvidence` whenever
      INS/MF dates or the CPI factor are missing and `.lateOrOutOfWindowRequiresLegalReview` whenever a
      supplied INS communication (`> 15 Oct` or `< 1 Sep`) or MF publication (`> 31 Dec` or `< 1 Sep`)
      falls outside the statutory window without inventing an automatic forfeiture rule.
    - Applies `Art. 342(3)` deflation freeze when `0 < cpiFactor < 1` and `Art. 342(4)` exact half-up
      2-decimal rounding when `cpiFactor ≥ 1`. -/
private def evalArt342CpiIndexationCore (f : Art342CpiIndexationFacts) : Art342CpiIndexationResult :=
  if f.annex1BaseRateLei < 0 then
    { status := .invalidInput
      nominalScheduleEffectiveDay := .notApplicable
      insCommunicationDeadline := .notApplicable
      mfUsualPublicationDeadline := .notApplicable
      mfLatestPublicationDeadline := .notApplicable
      indexationApplied := .notApplicable
      unroundedRateLei := .notApplicable
      finalRateLei := .notApplicable
      insDeadlineMet := .notApplicable
      mfUsualDeadlineMet := .notApplicable
      mfLatestDeadlineMet := .notApplicable
      proceduralTimingStatus := .notApplicable, missingFacts := [] }
  else if (match RoFiscal.Parameters.Excise.exciseCpiFactor.on (ymd (f.applicationYear : Int) 1 1) with | .beforeCoverage _ => true | _ => false) then
    { status := .historicalScheduleOutsideScope
      nominalScheduleEffectiveDay := .notApplicable
      insCommunicationDeadline := .notApplicable
      mfUsualPublicationDeadline := .notApplicable
      mfLatestPublicationDeadline := .notApplicable
      indexationApplied := .notApplicable
      unroundedRateLei := .notApplicable
      finalRateLei := .notApplicable
      insDeadlineMet := .notApplicable
      mfUsualDeadlineMet := .notApplicable
      mfLatestDeadlineMet := .notApplicable
      proceduralTimingStatus := .notApplicable, missingFacts := [] }
  else
    let y : Int := (f.applicationYear : Int)
    let prevY : Int := y - 1
    match f.productGroup with
    | .beerArt342_1_8 | .otherAlcoholArt342_1_9 =>
        { status := .exemptFromCpiAnnex1Direct
          nominalScheduleEffectiveDay := .determined (ymd y 1 1)
          insCommunicationDeadline := .notApplicable
          mfUsualPublicationDeadline := .notApplicable
          mfLatestPublicationDeadline := .notApplicable
          indexationApplied := .no
          unroundedRateLei := .determined f.annex1BaseRateLei
          finalRateLei := .determined f.annex1BaseRateLei
          insDeadlineMet := .notApplicable
          mfUsualDeadlineMet := .notApplicable
          mfLatestDeadlineMet := .notApplicable
          proceduralTimingStatus := .notApplicable, missingFacts := [] }
    | .manufacturedTobaccoArt342_2 =>
        { status := .exemptFromCpiAnnex1Direct
          nominalScheduleEffectiveDay := .determined (ymd y 4 1)
          insCommunicationDeadline := .notApplicable
          mfUsualPublicationDeadline := .notApplicable
          mfLatestPublicationDeadline := .notApplicable
          indexationApplied := .no
          unroundedRateLei := .determined f.annex1BaseRateLei
          finalRateLei := .determined f.annex1BaseRateLei
          insDeadlineMet := .notApplicable
          mfUsualDeadlineMet := .notApplicable
          mfLatestDeadlineMet := .notApplicable
          proceduralTimingStatus := .notApplicable, missingFacts := [] }
    | .fuelRows10To12PetrolDiesel =>
        if f.applicationYear == 2026 then -- statutory-date: Legea nr. 141/2025 Art. V(1)
          { status := .frozenByLaw141_2025ArtV_1
            nominalScheduleEffectiveDay := .determined (ymd 2026 1 1)
            insCommunicationDeadline := .notApplicable
            mfUsualPublicationDeadline := .notApplicable
            mfLatestPublicationDeadline := .notApplicable
            indexationApplied := .no
            unroundedRateLei := .determined f.annex1BaseRateLei
            finalRateLei := .determined f.annex1BaseRateLei
            insDeadlineMet := .notApplicable
            mfUsualDeadlineMet := .notApplicable
            mfLatestDeadlineMet := .notApplicable
            proceduralTimingStatus := .notApplicable, missingFacts := [] }
        else
          -- 2027+ rows 10–12 return to regular Art. 342(1), (3), (4) CPI indexation.
          let effDay := ymd y 1 1
          let insDue := ymd prevY 10 15
          let mfUsual := ymd prevY 10 20
          let mfLatest := ymd prevY 12 31
          let pubBeforeIns : Bool :=
            match f.insCommunicationDay, f.mfPublicationDay with
            | some insD, some pubD => decide (pubD < insD)
            | _, _ => false
          if pubBeforeIns then
            { status := .invalidInput
              nominalScheduleEffectiveDay := .determined effDay
              insCommunicationDeadline := .determined insDue
              mfUsualPublicationDeadline := .determined mfUsual
              mfLatestPublicationDeadline := .determined mfLatest
              indexationApplied := .notApplicable
              unroundedRateLei := .notApplicable
              finalRateLei := .notApplicable
              insDeadlineMet := .notApplicable
              mfUsualDeadlineMet := .notApplicable
              mfLatestDeadlineMet := .notApplicable
              proceduralTimingStatus := .notApplicable, missingFacts := [] }
          else if f.annex1BaseRateLei == 0 then
            let (insMet, mfUsualMet, mfLatestMet, timingOut, lateOrBad) :=
              evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay true
            { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .zeroBaseRate
              nominalScheduleEffectiveDay := .determined effDay
              insCommunicationDeadline := .determined insDue
              mfUsualPublicationDeadline := .determined mfUsual
              mfLatestPublicationDeadline := .determined mfLatest
              indexationApplied := .no
              unroundedRateLei := .determined 0
              finalRateLei := .determined 0
              insDeadlineMet := insMet
              mfUsualDeadlineMet := mfUsualMet
              mfLatestDeadlineMet := mfLatestMet
              proceduralTimingStatus := timingOut, missingFacts := [] }
          else match f.cpiFactor with
          | none =>
              let (insMet, mfUsualMet, mfLatestMet, timingOut, _) :=
                evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay false
              { status := .needsCpiFactor
                nominalScheduleEffectiveDay := .determined effDay
                insCommunicationDeadline := .determined insDue
                mfUsualPublicationDeadline := .determined mfUsual
                mfLatestPublicationDeadline := .determined mfLatest
                indexationApplied := .pendingEvidence
                unroundedRateLei := .pendingEvidence
                finalRateLei := .pendingEvidence
                insDeadlineMet := insMet
                mfUsualDeadlineMet := mfUsualMet
                mfLatestDeadlineMet := mfLatestMet
                proceduralTimingStatus := timingOut, missingFacts := [] }
          | some factor =>
              if factor ≤ 0 then
                let (insMet, mfUsualMet, mfLatestMet, _, _) :=
                  evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay false
                { status := .invalidInput
                  nominalScheduleEffectiveDay := .determined effDay
                  insCommunicationDeadline := .determined insDue
                  mfUsualPublicationDeadline := .determined mfUsual
                  mfLatestPublicationDeadline := .determined mfLatest
                  indexationApplied := .notApplicable
                  unroundedRateLei := .notApplicable
                  finalRateLei := .notApplicable
                  insDeadlineMet := insMet
                  mfUsualDeadlineMet := mfUsualMet
                  mfLatestDeadlineMet := mfLatestMet
                  proceduralTimingStatus := .notApplicable, missingFacts := [] }
              else
                let (insMet, mfUsualMet, mfLatestMet, timingOut, lateOrBad) :=
                  evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay true
                if factor < 1 then
                  { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .deflationBaseUnchanged
                    nominalScheduleEffectiveDay := .determined effDay
                    insCommunicationDeadline := .determined insDue
                    mfUsualPublicationDeadline := .determined mfUsual
                    mfLatestPublicationDeadline := .determined mfLatest
                    indexationApplied := .no
                    unroundedRateLei := .determined f.annex1BaseRateLei
                    finalRateLei := .determined f.annex1BaseRateLei
                    insDeadlineMet := insMet
                    mfUsualDeadlineMet := mfUsualMet
                    mfLatestDeadlineMet := mfLatestMet
                    proceduralTimingStatus := timingOut, missingFacts := [] }
                else
                  let unrounded := f.annex1BaseRateLei * factor
                  let rounded := RoFiscal.Articles.TitleVIII.roundHalfUpCents unrounded
                  { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .indexedAndRounded
                    nominalScheduleEffectiveDay := .determined effDay
                    insCommunicationDeadline := .determined insDue
                    mfUsualPublicationDeadline := .determined mfUsual
                    mfLatestPublicationDeadline := .determined mfLatest
                    indexationApplied := .yes
                    unroundedRateLei := .determined unrounded
                    finalRateLei := .determined rounded
                    insDeadlineMet := insMet
                    mfUsualDeadlineMet := mfUsualMet
                    mfLatestDeadlineMet := mfLatestMet
                    proceduralTimingStatus := timingOut, missingFacts := [] }
    | .indexedEnergyRows13To18OrOther =>
        let effDay := ymd y 1 1
        let insDue := ymd prevY 10 15
        let mfUsual := ymd prevY 10 20
        let mfLatest := ymd prevY 12 31
        let pubBeforeIns : Bool :=
          match f.insCommunicationDay, f.mfPublicationDay with
          | some insD, some pubD => decide (pubD < insD)
          | _, _ => false
        if pubBeforeIns then
          { status := .invalidInput
            nominalScheduleEffectiveDay := .determined effDay
            insCommunicationDeadline := .determined insDue
            mfUsualPublicationDeadline := .determined mfUsual
            mfLatestPublicationDeadline := .determined mfLatest
            indexationApplied := .notApplicable
            unroundedRateLei := .notApplicable
            finalRateLei := .notApplicable
            insDeadlineMet := .notApplicable
            mfUsualDeadlineMet := .notApplicable
            mfLatestDeadlineMet := .notApplicable
            proceduralTimingStatus := .notApplicable, missingFacts := [] }
        else if f.annex1BaseRateLei == 0 then
          let (insMet, mfUsualMet, mfLatestMet, timingOut, lateOrBad) :=
            evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay true
          { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .zeroBaseRate
            nominalScheduleEffectiveDay := .determined effDay
            insCommunicationDeadline := .determined insDue
            mfUsualPublicationDeadline := .determined mfUsual
            mfLatestPublicationDeadline := .determined mfLatest
            indexationApplied := .no
            unroundedRateLei := .determined 0
            finalRateLei := .determined 0
            insDeadlineMet := insMet
            mfUsualDeadlineMet := mfUsualMet
            mfLatestDeadlineMet := mfLatestMet
            proceduralTimingStatus := timingOut, missingFacts := [] }
        else match RoFiscal.Parameters.Excise.exciseCpiFactor.on (ymd (f.applicationYear : Int) 1 1) with
        | .inForce pinnedRate _ =>
          let pinnedFactor : Rat := pinnedRate.toRat
          match f.cpiFactor with
          | some factor =>
              if factor != pinnedFactor then
                let (insMet, mfUsualMet, mfLatestMet, _, _) :=
                  evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay false
                { status := .contradictsPinned2026Cpi
                  nominalScheduleEffectiveDay := .determined effDay
                  insCommunicationDeadline := .determined insDue
                  mfUsualPublicationDeadline := .determined mfUsual
                  mfLatestPublicationDeadline := .determined mfLatest
                  indexationApplied := .notApplicable
                  unroundedRateLei := .notApplicable
                  finalRateLei := .notApplicable
                  insDeadlineMet := insMet
                  mfUsualDeadlineMet := mfUsualMet
                  mfLatestDeadlineMet := mfLatestMet
                  proceduralTimingStatus := .notApplicable, missingFacts := [] }
              else
                let (insMet, mfUsualMet, mfLatestMet, timingOut, lateOrBad) :=
                  evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay true
                let unrounded := f.annex1BaseRateLei * pinnedFactor
                let rounded := RoFiscal.Articles.TitleVIII.roundHalfUpCents unrounded
                { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .indexedAndRounded
                  nominalScheduleEffectiveDay := .determined effDay
                  insCommunicationDeadline := .determined insDue
                  mfUsualPublicationDeadline := .determined mfUsual
                  mfLatestPublicationDeadline := .determined mfLatest
                  indexationApplied := .yes
                  unroundedRateLei := .determined unrounded
                  finalRateLei := .determined rounded
                  insDeadlineMet := insMet
                  mfUsualDeadlineMet := mfUsualMet
                  mfLatestDeadlineMet := mfLatestMet
                  proceduralTimingStatus := timingOut, missingFacts := [] }
          | none =>
              let (insMet, mfUsualMet, mfLatestMet, timingOut, lateOrBad) :=
                evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay true
              let unrounded := f.annex1BaseRateLei * pinnedFactor
              let rounded := RoFiscal.Articles.TitleVIII.roundHalfUpCents unrounded
              { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .indexedAndRounded
                nominalScheduleEffectiveDay := .determined effDay
                insCommunicationDeadline := .determined insDue
                mfUsualPublicationDeadline := .determined mfUsual
                mfLatestPublicationDeadline := .determined mfLatest
                indexationApplied := .yes
                unroundedRateLei := .determined unrounded
                finalRateLei := .determined rounded
                insDeadlineMet := insMet
                mfUsualDeadlineMet := mfUsualMet
                mfLatestDeadlineMet := mfLatestMet
                proceduralTimingStatus := timingOut, missingFacts := [] }
        | .beforeCoverage _ | .pendingAct _ => match f.cpiFactor with
        | none =>
            let (insMet, mfUsualMet, mfLatestMet, timingOut, _) :=
              evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay false
            { status := .needsCpiFactor
              nominalScheduleEffectiveDay := .determined effDay
              insCommunicationDeadline := .determined insDue
              mfUsualPublicationDeadline := .determined mfUsual
              mfLatestPublicationDeadline := .determined mfLatest
              indexationApplied := .pendingEvidence
              unroundedRateLei := .pendingEvidence
              finalRateLei := .pendingEvidence
              insDeadlineMet := insMet
              mfUsualDeadlineMet := mfUsualMet
              mfLatestDeadlineMet := mfLatestMet
              proceduralTimingStatus := timingOut, missingFacts := [] }
        | some factor =>
            if factor ≤ 0 then
              let (insMet, mfUsualMet, mfLatestMet, _, _) :=
                evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay false
              { status := .invalidInput
                nominalScheduleEffectiveDay := .determined effDay
                insCommunicationDeadline := .determined insDue
                mfUsualPublicationDeadline := .determined mfUsual
                mfLatestPublicationDeadline := .determined mfLatest
                indexationApplied := .notApplicable
                unroundedRateLei := .notApplicable
                finalRateLei := .notApplicable
                insDeadlineMet := insMet
                mfUsualDeadlineMet := mfUsualMet
                mfLatestDeadlineMet := mfLatestMet
                proceduralTimingStatus := .notApplicable, missingFacts := [] }
            else
              let (insMet, mfUsualMet, mfLatestMet, timingOut, lateOrBad) :=
                evalCpiProceduralTiming prevY f.insCommunicationDay f.mfPublicationDay true
              if factor < 1 then
                { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .deflationBaseUnchanged
                  nominalScheduleEffectiveDay := .determined effDay
                  insCommunicationDeadline := .determined insDue
                  mfUsualPublicationDeadline := .determined mfUsual
                  mfLatestPublicationDeadline := .determined mfLatest
                  indexationApplied := .no
                  unroundedRateLei := .determined f.annex1BaseRateLei
                  finalRateLei := .determined f.annex1BaseRateLei
                  insDeadlineMet := insMet
                  mfUsualDeadlineMet := mfUsualMet
                  mfLatestDeadlineMet := mfLatestMet
                  proceduralTimingStatus := timingOut, missingFacts := [] }
              else
                let unrounded := f.annex1BaseRateLei * factor
                let rounded := RoFiscal.Articles.TitleVIII.roundHalfUpCents unrounded
                { status := if lateOrBad then .indexedRateComputedLateOrInvalidTiming else .indexedAndRounded
                  nominalScheduleEffectiveDay := .determined effDay
                  insCommunicationDeadline := .determined insDue
                  mfUsualPublicationDeadline := .determined mfUsual
                  mfLatestPublicationDeadline := .determined mfLatest
                  indexationApplied := .yes
                  unroundedRateLei := .determined unrounded
                  finalRateLei := .determined rounded
                  insDeadlineMet := insMet
                  mfUsualDeadlineMet := mfUsualMet
                  mfLatestDeadlineMet := mfLatestMet
                  proceduralTimingStatus := timingOut, missingFacts := [] }

def evalArt342CpiIndexation (f : Art342CpiIndexationFacts) : Art342CpiIndexationResult :=
  let res := evalArt342CpiIndexationCore f
  if res.status == .needsCpiFactor then
    { res with missingFacts := [.inputFact "f_cpi_factor" []] }
  else res

/-!
## 4. Small Independent Producers: Ceilings, 3-Year Wine Average, Cooperation, Next-Month Cutoff & Traditional Exclusion (`Art. 342(1^1)-(1^4), (1^11)`)
-/

inductive Art342SmallProducerCategory where
  | beer
  | stillWine
  | sparklingWine
  | fermentedBeveragesOtherThanBeerAndWine
  | intermediateProducts
deriving DecidableEq, Repr

inductive Art342ProducerMovementKind where
  | releaseForConsumption
  | deliveryUnderExciseSuspension
deriving DecidableEq, Repr

inductive Art342ReducedRateKind where
  | annex1Point1_1Beer
  | fiftyPercentReduction
  | noReducedRateForCategory
deriving DecidableEq, Repr

inductive Art342SmallProducerStatus where
  | qualifiesWithReducedRate
  | qualifiesSmallProducerNoReducedRate
  | exceedsCeilingTemporaryReducedRateInBreachMonth
  | exceedsCeilingOrWithdrawn
  | priorYearCeilingExceeded
  | failsIndependenceOrPremises
  | failsSingleCategory
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art342SmallProducerFacts where
  category : Art342SmallProducerCategory
  asOfDay : Day
  legallyAndEconomicallyIndependent : Option Bool
  physicallySeparatePremises : Option Bool
  noLicenceProduction : Option Bool
  producesSingleCategoryOnly : Option Bool
  priorYearExceededCeiling : Option Bool
  isStartupYear : Option Bool
  startupSwornForecastWithinCeiling : Option Bool
  ownRolling12MonthHl : Option Rat
  wineYear1Hl : Option Rat
  wineYear2Hl : Option Rat
  wineYear3Hl : Option Rat
  cooperatingRolling12MonthHl : Rat
  cooperatingWine3YearAvgHl : Option Rat
  cooperatingProducerAlsoQualifies : Option Bool
  traditionalNonSaleExcludedHl : Rat
  firstExcessDay : Option Day
  movementKind : Art342ProducerMovementKind
deriving DecidableEq, Repr

structure Art342SmallProducerResult where
  status : Art342SmallProducerStatus
  statutoryCeilingHl : Rat
  countedProductionHl : Art342QuantityStatus
  traditionalNonSaleExclusionApplied : Bool
  treatedAsSingleProducerByCooperation : Art342BoolStatus
  qualifiesAsSmallIndependentProducer : Art342BoolStatus
  reducedRateApplies : Art342BoolStatus
  reducedRateType : Art342ReducedRateKind
  reducedRateWithdrawalStartDay : Art342DateStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def smallProducerCeiling : Art342SmallProducerCategory → Rat
  | .beer => 200000
  | .stillWine => 1000
  | .sparklingWine => 1000
  | .fermentedBeveragesOtherThanBeerAndWine => 15000
  | .intermediateProducts => 250

private def reducedRateKindFor : Art342SmallProducerCategory → Art342ReducedRateKind
  | .beer => .annex1Point1_1Beer
  | .sparklingWine => .fiftyPercentReduction
  | .fermentedBeveragesOtherThanBeerAndWine => .fiftyPercentReduction
  | .stillWine => .noReducedRateForCategory
  | .intermediateProducts => .noReducedRateForCategory

/-- Evaluates `Art. 342(1^1), (1^2), (1^3), (1^4), (1^11)` and `HG 1/2016 Title VIII pct. 4(3), 5(1^1)`:
    - Computes substantive small-producer status (`qualifiesAsSmallIndependentProducer`) strictly
      independently of both prior-calendar-year reduced-rate bars (`Arts. 349(6), 350(6), 351(11)`) and
      temporary `Art. 342(1^4)` breach-month reduced-rate continuation.
    - Gates `Art. 342(1^1)` reduced-rate entitlement on prior-calendar-year ceiling compliance for
      established producers (`Arts. 349(6), 350(6), 351(11)`) OR a sworn startup forecast strictly below
      the statutory ceiling (`< 200,000 / 1,000 / 15,000 hl` under `Arts. 349(2), 350(2), 351(7)`) for
      startups, requiring `isStartupYear` to be established before `priorYearExceededCeiling = false`
      can grant the reduced rate, without denying current-period status for non-reduced-rate categories
      (`stillWine`, `intermediateProducts`).
    - Requires ALL underlying reduced-rate entitlement bases (independence, qualifying cooperating partner,
      single category, and prior-year/startup gate) before granting temporary `Art. 342(1^4)` breach-month
      continuation.
    - Keeps the `HG 1/2016 pct. 4(3)/5(1^1)` 3-consecutive-Aug–Jul wine-year average and the statutory
      `Art. 342(1^2)` rolling 12-month volume as SEPARATE like-period aggregations (combining own 3-year
      wine average ONLY with `cooperatingWine3YearAvgHl`, and own rolling 12-month volume ONLY with
      `cooperatingRolling12MonthHl`), requesting whichever decisive period fact is omitted.
    - Gates `Art. 342(1^3)` single-producer cooperation strictly on qualifying independent parties AND
      combined like-period volumes within the statutory ceiling. -/
private def evalArt342SmallProducerStatusCore (f : Art342SmallProducerFacts) : Art342SmallProducerResult :=
  let cap := smallProducerCeiling f.category
  let rateKind := reducedRateKindFor f.category
  let isFermented := f.category == .fermentedBeveragesOtherThanBeerAndWine
  let isWine := f.category == .stillWine || f.category == .sparklingWine
  let hasReduced := rateKind != .noReducedRateForCategory
  let negOpt (o : Option Rat) : Bool := match o with | some v => decide (v < 0) | none => false
  let anyWineYearSupplied : Bool :=
    f.wineYear1Hl.isSome || f.wineYear2Hl.isSome || f.wineYear3Hl.isSome || f.cooperatingWine3YearAvgHl.isSome
  let badBase : Bool :=
    f.cooperatingRolling12MonthHl < 0 ||
    f.traditionalNonSaleExcludedHl < 0 ||
    (!isFermented && f.traditionalNonSaleExcludedHl != 0) ||
    (!isWine && anyWineYearSupplied) ||
    negOpt f.ownRolling12MonthHl ||
    negOpt f.wineYear1Hl ||
    negOpt f.wineYear2Hl ||
    negOpt f.wineYear3Hl ||
    negOpt f.cooperatingWine3YearAvgHl ||
    (match f.ownRolling12MonthHl with | some own => decide (f.traditionalNonSaleExcludedHl > own) | none => false)
  let badExcessDay : Bool :=
    match f.firstExcessDay with
    | some bx => decide (f.asOfDay < firstOfMonth bx)
    | none => false
  if badBase || badExcessDay then
    { status := .invalidInput
      statutoryCeilingHl := cap
      countedProductionHl := .notApplicable
      traditionalNonSaleExclusionApplied := false
      treatedAsSingleProducerByCooperation := .notApplicable
      qualifiesAsSmallIndependentProducer := .notApplicable
      reducedRateApplies := .notApplicable
      reducedRateType := rateKind
      reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
  else
    let tradApplied := isFermented && decide (ymd 2026 10 25 ≤ f.asOfDay) && decide (0 < f.traditionalNonSaleExcludedHl)
    let hasCoop : Bool :=
      decide (0 < f.cooperatingRolling12MonthHl) ||
      (match f.cooperatingWine3YearAvgHl with | some v => decide (0 < v) | none => false)
    -- Aggregate strictly like periods: 3-year Aug–Jul wine average vs rolling 12-month volume.
    let (countedOpt, volOkOpt) : Option Rat × Option Bool :=
      if isWine then
        let ownAvgOpt : Option Rat :=
          match f.wineYear1Hl, f.wineYear2Hl, f.wineYear3Hl with
          | some y1, some y2, some y3 => some ((y1 + y2 + y3) / 3)
          | _, _, _ => none
        let combinedAvgOpt : Option Rat :=
          if !hasCoop then ownAvgOpt
          else match ownAvgOpt, f.cooperatingWine3YearAvgHl with
          | some oa, some pa => some (oa + pa)
          | _, _ => none
        let ownAvgOver : Bool := match ownAvgOpt with | some oa => decide (oa > cap) | none => false
        let partnerAvgOver : Bool := match f.cooperatingWine3YearAvgHl with | some pa => decide (pa > cap) | none => false
        let avgOkOpt : Option Bool :=
          if f.isStartupYear == some true then
            match combinedAvgOpt with
            | some ca => some (decide (ca ≤ cap))
            | none => if ownAvgOver || partnerAvgOver then some false else some true
          else
            match combinedAvgOpt with
            | some ca => some (decide (ca ≤ cap))
            | none => if ownAvgOver || partnerAvgOver then some false else none
        let combinedRollingOpt : Option Rat :=
          f.ownRolling12MonthHl.map (· + f.cooperatingRolling12MonthHl)
        let rollingOkOpt : Option Bool :=
          match combinedRollingOpt with
          | some cr => some (decide (cr ≤ cap))
          | none => if f.cooperatingRolling12MonthHl > cap then some false else none
        let combinedVolOk := optAnd avgOkOpt rollingOkOpt
        let cOpt : Option Rat :=
          match combinedAvgOpt, combinedRollingOpt with
          | some ca, some cr => some (RatUtil.maxRat ca cr)
          | some ca, none => if ca > cap then some ca else none
          | none, some cr =>
              if cr > cap then some cr
              else if f.isStartupYear == some true && !ownAvgOver && !partnerAvgOver then some cr
              else if ownAvgOver then ownAvgOpt
              else if partnerAvgOver then f.cooperatingWine3YearAvgHl
              else none
          | none, none =>
              if ownAvgOver then ownAvgOpt
              else if partnerAvgOver then f.cooperatingWine3YearAvgHl
              else if f.cooperatingRolling12MonthHl > cap then some f.cooperatingRolling12MonthHl
              else none
        (cOpt, combinedVolOk)
      else
        let cOpt := f.ownRolling12MonthHl.map fun own =>
          let adjOwn := if tradApplied then RatUtil.clampNonneg (own - f.traditionalNonSaleExcludedHl) else own
          adjOwn + f.cooperatingRolling12MonthHl
        let vOpt : Option Bool :=
          match cOpt with
          | some c => some (decide (c ≤ cap))
          | none => if f.cooperatingRolling12MonthHl > cap then some false else none
        (cOpt, vOpt)
    let countedOut : Art342QuantityStatus :=
      match countedOpt with
      | some c => .determined c
      | none => .pendingEvidence
    let indepOk := optAnd (optAnd f.legallyAndEconomicallyIndependent f.physicallySeparatePremises) f.noLicenceProduction
    let coopPartnerOk : Option Bool :=
      if !hasCoop then some true
      else f.cooperatingProducerAlsoQualifies
    -- Gate Art. 342(1^3) cooperation strictly on qualifying independent parties AND combined like-period volumes ≤ cap.
    let coopSingleOut : Art342BoolStatus :=
      if !hasCoop then .no
      else
        let coopPartiesOk := optAnd indepOk f.cooperatingProducerAlsoQualifies
        let coopAll := optAnd coopPartiesOk volOkOpt
        toBoolOutcome coopAll
    -- Prior-calendar-year bar (`Arts. 349(6), 350(6), 351(11)`) & strict startup sworn forecast
    -- (`< 200,000 / 1,000 / 15,000 hl` under `Arts. 349(2), 350(2), 351(7)`) gate reduced-rate entitlement ONLY.
    -- A known prior-calendar-year excess ALWAYS bars the reduced rate for the following calendar year
    -- and can NEVER be overridden by `startupSwornForecastWithinCeiling = true` (including young sparkling
    -- wine producers with < 3 completed wine years who exceeded 1,000 hl in the preceding calendar year).
    -- Earlier operation established by either supplied wine-year volumes or a prior-calendar-year breach
    -- date (`firstExcessDay` in an earlier calendar year than `asOfDay`) requires `priorYearExceededCeiling`
    -- before granting the reduced rate, even if `isStartupYear = some true` and all wine years are omitted.
    -- Operating basis (`isStartupYear`) must be established before `priorYearExceededCeiling = false` can
    -- satisfy the established-producer test, since a newly established business can truthfully report no prior excess.
    let (asY, _, _) := Core.dayToYmd f.asOfDay
    let hasPriorYearBreachSignal : Bool :=
      match f.firstExcessDay with
      | none => false
      | some bx =>
          let (bxY, _, _) := Core.dayToYmd bx
          decide (bxY < asY)
    let hasPriorOperationEvidence : Bool :=
      (isWine && (f.wineYear1Hl.isSome || f.wineYear2Hl.isSome || f.wineYear3Hl.isSome)) ||
      hasPriorYearBreachSignal
    let rateHistoryGateOk : Option Bool :=
      if !hasReduced then some true
      else if f.priorYearExceededCeiling == some true then some false
      else match f.isStartupYear with
      | some true =>
          if hasPriorOperationEvidence then
            match f.priorYearExceededCeiling with
            | some false => f.startupSwornForecastWithinCeiling
            | some true => some false
            | none => none
          else
            f.startupSwornForecastWithinCeiling
      | some false => f.priorYearExceededCeiling.map (fun b => !b)
      | none => none
    -- Substantive small independent producer status derives strictly from Art. 342(1^2)-(1^3),
    -- independently of Art. 342(1^4) reduced-rate withdrawal.
    let qualStatusOpt : Option Bool := optAnd (optAnd indepOk coopPartnerOk) volOkOpt
    let qualOut : Art342BoolStatus := toBoolOutcome qualStatusOpt
    -- Art. 342(1^4) next-month reduced-rate withdrawal applies ONLY to hasReduced categories on current-cycle breaches.
    let relevantBreachDay : Option Day :=
      if !hasReduced then none
      else match f.firstExcessDay with
      | none => none
      | some bx =>
          let (bxY, bxM, _) := Core.dayToYmd bx
          if bxY == asY || (bxY + 1 == asY && bxM == 12) then some bx
          else none
    let withdrawalStartOpt : Option Day := relevantBreachDay.map firstOfNextMonth
    let withdrawalStartOut : Art342DateStatus :=
      if !hasReduced then .notApplicable
      else match withdrawalStartOpt with
      | some d => .determined d
      | none =>
          if volOkOpt == some false then .pendingEvidence
          else .notApplicable
    let withdrawnBy1_4 : Bool :=
      match withdrawalStartOpt with
      | some startDay => decide (startDay ≤ f.asOfDay)
      | none => false
    let inBreachMonthOnly : Bool :=
      match relevantBreachDay, withdrawalStartOpt with
      | some bx, some startDay => decide (firstOfMonth bx ≤ f.asOfDay && f.asOfDay < startDay)
      | _, _ => false
    -- Step 1: Own independence/premises or cooperating partner qualification failure.
    if indepOk == some false || coopPartnerOk == some false then
      { status := .failsIndependenceOrPremises
        statutoryCeilingHl := cap
        countedProductionHl := countedOut
        traditionalNonSaleExclusionApplied := tradApplied
        treatedAsSingleProducerByCooperation := if hasCoop then .no else .no
        qualifiesAsSmallIndependentProducer := .no
        reducedRateApplies := .no
        reducedRateType := rateKind
        reducedRateWithdrawalStartDay := if hasReduced then withdrawalStartOut else .notApplicable, missingFacts := [] }
    -- Step 2: Current-cycle Art. 342(1^4) withdrawal already in force (hasReduced only).
    -- Withdraws ONLY the reduced rate and records the withdrawal start date; substantive status remains `qualOut`.
    else if withdrawnBy1_4 then
      { status := .exceedsCeilingOrWithdrawn
        statutoryCeilingHl := cap
        countedProductionHl := countedOut
        traditionalNonSaleExclusionApplied := tradApplied
        treatedAsSingleProducerByCooperation := coopSingleOut
        qualifiesAsSmallIndependentProducer := qualOut
        reducedRateApplies := .no
        reducedRateType := rateKind
        reducedRateWithdrawalStartDay := withdrawalStartOut, missingFacts := [] }
    -- Step 3: Substantive ceiling exceeded (`volOkOpt == some false`).
    else if volOkOpt == some false then
      if !hasReduced then
        { status := .exceedsCeilingOrWithdrawn
          statutoryCeilingHl := cap
          countedProductionHl := countedOut
          traditionalNonSaleExclusionApplied := tradApplied
          treatedAsSingleProducerByCooperation := coopSingleOut
          qualifiesAsSmallIndependentProducer := .no
          reducedRateApplies := .no
          reducedRateType := rateKind
          reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
      else
        -- Reduced-rate category over ceiling: substantive status is ALWAYS .no,
        -- while temporary (1^4) breach-month continuation requires ALL prior-entitlement bases
        -- (independence, qualifying cooperating partner, single category, prior-year/startup gate, and breach date).
        if f.producesSingleCategoryOnly == some false then
          { status := .failsSingleCategory
            statutoryCeilingHl := cap
            countedProductionHl := countedOut
            traditionalNonSaleExclusionApplied := tradApplied
            treatedAsSingleProducerByCooperation := coopSingleOut
            qualifiesAsSmallIndependentProducer := .no
            reducedRateApplies := .no
            reducedRateType := rateKind
            reducedRateWithdrawalStartDay := withdrawalStartOut, missingFacts := [] }
        else if rateHistoryGateOk == some false then
          { status := .priorYearCeilingExceeded
            statutoryCeilingHl := cap
            countedProductionHl := countedOut
            traditionalNonSaleExclusionApplied := tradApplied
            treatedAsSingleProducerByCooperation := coopSingleOut
            qualifiesAsSmallIndependentProducer := .no
            reducedRateApplies := .no
            reducedRateType := rateKind
            reducedRateWithdrawalStartDay := withdrawalStartOut, missingFacts := [] }
        else if indepOk == some true && coopPartnerOk == some true &&
                f.producesSingleCategoryOnly == some true && rateHistoryGateOk == some true then
          if inBreachMonthOnly then
            { status := .exceedsCeilingTemporaryReducedRateInBreachMonth
              statutoryCeilingHl := cap
              countedProductionHl := countedOut
              traditionalNonSaleExclusionApplied := tradApplied
              treatedAsSingleProducerByCooperation := coopSingleOut
              qualifiesAsSmallIndependentProducer := .no
              reducedRateApplies := .yes
              reducedRateType := rateKind
              reducedRateWithdrawalStartDay := withdrawalStartOut, missingFacts := [] }
          else
            -- Missing current-cycle firstExcessDay: do NOT silently deny temporary (1^4) continuation!
            { status := .needsEvidence
              statutoryCeilingHl := cap
              countedProductionHl := countedOut
              traditionalNonSaleExclusionApplied := tradApplied
              treatedAsSingleProducerByCooperation := coopSingleOut
              qualifiesAsSmallIndependentProducer := .no
              reducedRateApplies := .pendingEvidence
              reducedRateType := rateKind
              reducedRateWithdrawalStartDay := .pendingEvidence, missingFacts := [] }
        else
          { status := .needsEvidence
            statutoryCeilingHl := cap
            countedProductionHl := countedOut
            traditionalNonSaleExclusionApplied := tradApplied
            treatedAsSingleProducerByCooperation := coopSingleOut
            qualifiesAsSmallIndependentProducer := .no
            reducedRateApplies := .pendingEvidence
            reducedRateType := rateKind
            reducedRateWithdrawalStartDay := withdrawalStartOut, missingFacts := [] }
    -- Step 4: Substantive status established within ceiling (`indepOk`, `coopPartnerOk`, `volOkOpt` all `some true`).
    else if indepOk == some true && coopPartnerOk == some true && volOkOpt == some true then
      if !hasReduced then
        { status := .qualifiesSmallProducerNoReducedRate
          statutoryCeilingHl := cap
          countedProductionHl := countedOut
          traditionalNonSaleExclusionApplied := tradApplied
          treatedAsSingleProducerByCooperation := coopSingleOut
          qualifiesAsSmallIndependentProducer := .yes
          reducedRateApplies := .no
          reducedRateType := rateKind
          reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
      else if f.producesSingleCategoryOnly == some false then
        { status := .failsSingleCategory
          statutoryCeilingHl := cap
          countedProductionHl := countedOut
          traditionalNonSaleExclusionApplied := tradApplied
          treatedAsSingleProducerByCooperation := coopSingleOut
          qualifiesAsSmallIndependentProducer := .yes
          reducedRateApplies := .no
          reducedRateType := rateKind
          reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
      else if rateHistoryGateOk == some false then
        -- Prior-year ceiling excess or missing startup forecast bars the reduced rate, NOT current-period small-producer status.
        { status := .priorYearCeilingExceeded
          statutoryCeilingHl := cap
          countedProductionHl := countedOut
          traditionalNonSaleExclusionApplied := tradApplied
          treatedAsSingleProducerByCooperation := coopSingleOut
          qualifiesAsSmallIndependentProducer := .yes
          reducedRateApplies := .no
          reducedRateType := rateKind
          reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
      else if f.producesSingleCategoryOnly == some true && rateHistoryGateOk == some true then
        { status := .qualifiesWithReducedRate
          statutoryCeilingHl := cap
          countedProductionHl := countedOut
          traditionalNonSaleExclusionApplied := tradApplied
          treatedAsSingleProducerByCooperation := coopSingleOut
          qualifiesAsSmallIndependentProducer := .yes
          reducedRateApplies := .yes
          reducedRateType := rateKind
          reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
      else
        { status := .needsEvidence
          statutoryCeilingHl := cap
          countedProductionHl := countedOut
          traditionalNonSaleExclusionApplied := tradApplied
          treatedAsSingleProducerByCooperation := coopSingleOut
          qualifiesAsSmallIndependentProducer := .yes
          reducedRateApplies := .pendingEvidence
          reducedRateType := rateKind
          reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }
    -- Step 5: Substantive volume, independence, or cooperating partner qualification still pending evidence.
    else
      { status := .needsEvidence
        statutoryCeilingHl := cap
        countedProductionHl := countedOut
        traditionalNonSaleExclusionApplied := tradApplied
        treatedAsSingleProducerByCooperation := coopSingleOut
        qualifiesAsSmallIndependentProducer := .pendingEvidence
        reducedRateApplies := if hasReduced then .pendingEvidence else .no
        reducedRateType := rateKind
        reducedRateWithdrawalStartDay := .notApplicable, missingFacts := [] }

def evalArt342SmallProducerStatus (f : Art342SmallProducerFacts) : Art342SmallProducerResult :=
  let res := evalArt342SmallProducerStatusCore f
  if res.status != .needsEvidence && res.qualifiesAsSmallIndependentProducer != .pendingEvidence then
    res
  else
    let isWine := f.category == .stillWine || f.category == .sparklingWine
    let hasReduced := reducedRateKindFor f.category != .noReducedRateForCategory
    let hasCoop : Bool :=
      decide (0 < f.cooperatingRolling12MonthHl) ||
      (match f.cooperatingWine3YearAvgHl with | some v => decide (0 < v) | none => false)
    let hasAllWineYears := f.wineYear1Hl.isSome && f.wineYear2Hl.isSome && f.wineYear3Hl.isSome
    let wineAvgDetermined := hasAllWineYears && (!hasCoop || f.cooperatingWine3YearAvgHl.isSome)
    let wineFields : List FactKey :=
      if isWine && !wineAvgDetermined then
        match f.isStartupYear with
        | none => [.inputFact "f_is_startup_year" []]
        | some false =>
            missingIfNone (.inputFact "f_wine_year1_hl" []) f.wineYear1Hl ++
            missingIfNone (.inputFact "f_wine_year2_hl" []) f.wineYear2Hl ++
            missingIfNone (.inputFact "f_wine_year3_hl" []) f.wineYear3Hl ++
            (if hasCoop then
              missingIfNone (.inputFact "f_cooperating_wine3_year_avg_hl" []) f.cooperatingWine3YearAvgHl
            else [])
        | some true => []
      else []
    let coopQualField : List FactKey :=
      if hasCoop then
        missingIfNone (.inputFact "f_cooperating_producer_also_qualifies" []) f.cooperatingProducerAlsoQualifies
      else []
    let mf : List FactKey :=
      if res.status != .needsEvidence && res.qualifiesAsSmallIndependentProducer == .pendingEvidence then
        (missingIfNone (.inputFact "f_legally_and_economically_independent" []) f.legallyAndEconomicallyIndependent ++
         missingIfNone (.inputFact "f_physically_separate_premises" []) f.physicallySeparatePremises ++
         missingIfNone (.inputFact "f_no_licence_production" []) f.noLicenceProduction ++
         missingIfNone (.inputFact "f_own_rolling12_month_hl" []) f.ownRolling12MonthHl ++
         wineFields ++ coopQualField).eraseDups
      else
        let (asY, _, _) := Core.dayToYmd f.asOfDay
        let hasPriorYearBreachSignal : Bool :=
          match f.firstExcessDay with
          | none => false
          | some bx =>
              let (bxY, _, _) := Core.dayToYmd bx
              decide (bxY < asY)
        let hasWineYearEvidence := f.wineYear1Hl.isSome || f.wineYear2Hl.isSome || f.wineYear3Hl.isSome
        let hasPriorOperationEvidence := (isWine && hasWineYearEvidence) || hasPriorYearBreachSignal
        let rateHistoryFields : List FactKey :=
          match f.isStartupYear with
          | some true =>
              (if hasPriorOperationEvidence then
                missingIfNone (.inputFact "f_prior_year_exceeded_ceiling" []) f.priorYearExceededCeiling
              else []) ++
              missingIfNone (.inputFact "f_startup_sworn_forecast_within_ceiling" [])
                f.startupSwornForecastWithinCeiling
          | some false =>
              missingIfNone (.inputFact "f_prior_year_exceeded_ceiling" []) f.priorYearExceededCeiling
          | none => [.inputFact "f_is_startup_year" []]
        if hasReduced && res.qualifiesAsSmallIndependentProducer == .no && res.reducedRateApplies == .pendingEvidence then
          (missingIfNone (.inputFact "f_legally_and_economically_independent" []) f.legallyAndEconomicallyIndependent ++
           missingIfNone (.inputFact "f_physically_separate_premises" []) f.physicallySeparatePremises ++
           missingIfNone (.inputFact "f_no_licence_production" []) f.noLicenceProduction ++
           missingIfNone (.inputFact "f_produces_single_category_only" []) f.producesSingleCategoryOnly ++
           rateHistoryFields ++
           missingIfNone (.inputFact "f_first_excess_date" []) f.firstExcessDay ++
           coopQualField).eraseDups
        else
          (missingIfNone (.inputFact "f_legally_and_economically_independent" []) f.legallyAndEconomicallyIndependent ++
           missingIfNone (.inputFact "f_physically_separate_premises" []) f.physicallySeparatePremises ++
           missingIfNone (.inputFact "f_no_licence_production" []) f.noLicenceProduction ++
           missingIfNone (.inputFact "f_own_rolling12_month_hl" []) f.ownRolling12MonthHl ++
           wineFields ++ coopQualField ++
           (if hasReduced then
             missingIfNone (.inputFact "f_produces_single_category_only" []) f.producesSingleCategoryOnly ++
             rateHistoryFields
           else [])).eraseDups
    { res with missingFacts := mf }

/-!
## 5. Statutory Family & Child Definition (`Art. 342(1^7)`)
-/

inductive Art342HouseholdStructure where
  | marriedCouple
  | unmarriedSingleParent
  | unmarriedCoupleWithChildren
  | otherHousehold
deriving DecidableEq, Repr

inductive Art342FamilyRole where
  | spouseOrPartner
  | child
  | otherRelativeOrGuest
deriving DecidableEq, Repr

inductive Art342ChildRelation where
  | fromSpousesMarriage
  | ofOneSpouseOrPartner
  | adopted
  | entrustedToOneOrBoth
  | familyPlacement
  | guardianshipOrCuratorship
  | otherRelation
deriving DecidableEq, Repr

inductive Art342FamilyStatus where
  | qualifiesAsFamilyMember
  | notFamilyMember
  | needsEvidence
deriving DecidableEq, Repr

structure Art342FamilyFacts where
  householdStructure : Art342HouseholdStructure
  evaluatingRole : Art342FamilyRole
  liveTogether : Option Bool
  shareHousehold : Option Bool
  childAgeYears : Option Nat
  childAttendsHighSchoolOrVocational : Option Bool
  childRelation : Option Art342ChildRelation
  childIsUnmarried : Option Bool
  childInMaintenance : Option Bool
deriving DecidableEq, Repr

structure Art342FamilyResult where
  status : Art342FamilyStatus
  qualifiesAsChild : Art342BoolStatus
  qualifiesAsFamily : Art342BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def evalChildStatus (ageOpt : Option Nat) (eduOpt : Option Bool)
    (relOpt : Option Art342ChildRelation) : Option Bool :=
  let relOk : Option Bool := relOpt.map (fun r => r != .otherRelation)
  let ageEduOk : Option Bool :=
    match ageOpt with
    | none => none
    | some age =>
        if age < 18 then some true
        else eduOpt
  optAnd relOk ageEduOk

/-- Evaluates `Art. 342(1^7)` statutory "family" (`familie`) and "child" (`copil`) membership:
    - Married couple (`soțul și soția / și copiii lor necăsătoriți`): requires `liveTogether ∨ shareHousehold`,
      plus unmarried qualifying child when evaluating a child.
    - Unmarried single parent with dependent children: applies the SAME statutory child test (`evalChildStatus`)
      plus `liveTogether ∧ childInMaintenance` whether evaluating the parent OR the dependent child.
    - Unmarried man and woman with children: requires `liveTogether ∧ shareHousehold` AND applies the
      statutory child test (`evalChildStatus`) directly (never trusting an unverified legal conclusion boolean)
      for both partners and children.
    - Separates `.notApplicable` (e.g., `qualifiesAsChild` when evaluating a spouse/partner) from
      `.pendingEvidence` (when decisive facts are omitted). -/
private def evalArt342FamilyMemberCore (f : Art342FamilyFacts) : Art342FamilyResult :=
  match f.householdStructure, f.evaluatingRole with
  | .otherHousehold, _ | _, .otherRelativeOrGuest =>
      { status := .notFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .no, missingFacts := [] }
  | .marriedCouple, .spouseOrPartner =>
      match optOr f.liveTogether f.shareHousehold with
      | some true => { status := .qualifiesAsFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .yes, missingFacts := [] }
      | some false => { status := .notFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .no, missingFacts := [] }
      | none => { status := .needsEvidence, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .pendingEvidence, missingFacts := [] }
  | .marriedCouple, .child =>
      let childOk := evalChildStatus f.childAgeYears f.childAttendsHighSchoolOrVocational f.childRelation
      let householdOk := optOr f.liveTogether f.shareHousehold
      let overall := optAnd (optAnd childOk f.childIsUnmarried) householdOk
      match overall with
      | some true => { status := .qualifiesAsFamilyMember, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .yes, missingFacts := [] }
      | some false => { status := .notFamilyMember, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .no, missingFacts := [] }
      | none => { status := .needsEvidence, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .pendingEvidence, missingFacts := [] }
  | .unmarriedSingleParent, .spouseOrPartner =>
      let childOk := evalChildStatus f.childAgeYears f.childAttendsHighSchoolOrVocational f.childRelation
      let overall := optAnd (optAnd childOk f.liveTogether) f.childInMaintenance
      match overall with
      | some true => { status := .qualifiesAsFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .yes, missingFacts := [] }
      | some false => { status := .notFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .no, missingFacts := [] }
      | none => { status := .needsEvidence, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .pendingEvidence, missingFacts := [] }
  | .unmarriedSingleParent, .child =>
      let childOk := evalChildStatus f.childAgeYears f.childAttendsHighSchoolOrVocational f.childRelation
      let overall := optAnd (optAnd childOk f.liveTogether) f.childInMaintenance
      match overall with
      | some true => { status := .qualifiesAsFamilyMember, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .yes, missingFacts := [] }
      | some false => { status := .notFamilyMember, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .no, missingFacts := [] }
      | none => { status := .needsEvidence, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .pendingEvidence, missingFacts := [] }
  | .unmarriedCoupleWithChildren, .spouseOrPartner =>
      let childOk := evalChildStatus f.childAgeYears f.childAttendsHighSchoolOrVocational f.childRelation
      let overall := optAnd (optAnd f.liveTogether f.shareHousehold) childOk
      match overall with
      | some true => { status := .qualifiesAsFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .yes, missingFacts := [] }
      | some false => { status := .notFamilyMember, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .no, missingFacts := [] }
      | none => { status := .needsEvidence, qualifiesAsChild := .notApplicable, qualifiesAsFamily := .pendingEvidence, missingFacts := [] }
  | .unmarriedCoupleWithChildren, .child =>
      let childOk := evalChildStatus f.childAgeYears f.childAttendsHighSchoolOrVocational f.childRelation
      let overall := optAnd (optAnd childOk f.liveTogether) f.shareHousehold
      match overall with
      | some true => { status := .qualifiesAsFamilyMember, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .yes, missingFacts := [] }
      | some false => { status := .notFamilyMember, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .no, missingFacts := [] }
      | none => { status := .needsEvidence, qualifiesAsChild := toBoolOutcome childOk, qualifiesAsFamily := .pendingEvidence, missingFacts := [] }

def evalArt342FamilyMember (f : Art342FamilyFacts) : Art342FamilyResult :=
  let res := evalArt342FamilyMemberCore f
  if res.status != .needsEvidence then res
  else
    let needEdu : List FactKey :=
      match f.childAgeYears with
      | some age =>
          if age ≥ 18 then
            missingIfNone (.inputFact "f_child_attends_high_school_or_vocational" [])
              f.childAttendsHighSchoolOrVocational
          else []
      | none => []
    let mf : List FactKey :=
      match f.householdStructure, f.evaluatingRole with
      | .marriedCouple, .spouseOrPartner =>
          missingIfNone (.inputFact "f_live_together" []) f.liveTogether ++
          missingIfNone (.inputFact "f_share_household" []) f.shareHousehold
      | .marriedCouple, .child =>
          missingIfNone (.inputFact "f_live_together" []) f.liveTogether ++
          missingIfNone (.inputFact "f_share_household" []) f.shareHousehold ++
          missingIfNone (.inputFact "f_child_is_unmarried" []) f.childIsUnmarried ++
          missingIfNone (.inputFact "f_child_relation" []) f.childRelation ++
          missingIfNone (.inputFact "f_child_age_years" []) f.childAgeYears ++ needEdu
      | .unmarriedSingleParent, .spouseOrPartner | .unmarriedSingleParent, .child =>
          missingIfNone (.inputFact "f_live_together" []) f.liveTogether ++
          missingIfNone (.inputFact "f_child_in_maintenance" []) f.childInMaintenance ++
          missingIfNone (.inputFact "f_child_relation" []) f.childRelation ++
          missingIfNone (.inputFact "f_child_age_years" []) f.childAgeYears ++ needEdu
      | .unmarriedCoupleWithChildren, .spouseOrPartner | .unmarriedCoupleWithChildren, .child =>
          missingIfNone (.inputFact "f_live_together" []) f.liveTogether ++
          missingIfNone (.inputFact "f_share_household" []) f.shareHousehold ++
          missingIfNone (.inputFact "f_child_relation" []) f.childRelation ++
          missingIfNone (.inputFact "f_child_age_years" []) f.childAgeYears ++ needEdu
      | _, _ => []
    { res with missingFacts := mf }

/-!
## 6. Household Personal-Consumption & Traditional Drinks Exemptions (`Art. 342(1^5), (1^6), (1^10)`)
-/

inductive Art342HouseholdClaimKind where
  | homeBrewBeerWineFermented
  | fruitAlcohol50L
  | traditionalDrinks200L
  | ineligibleProduct
deriving DecidableEq, Repr

inductive Art342FruitDistillationRoute where
  | registeredSmallStill
  | authorizedDistillery
  | bothRegisteredStillAndAuthorizedDistillery
  | unregisteredOrUnauthorized
deriving DecidableEq, Repr

inductive Art342HouseholdStatus where
  | fullyExempt
  | partiallyExemptOverCap
  | combinedRouteCapComputedHg12ReviewRequired
  | capExhaustedFullyTaxable
  | notExempt
  | provisionNotYetInForce
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art342HouseholdExemptionFacts where
  evalDay : Day
  claimKind : Art342HouseholdClaimKind
  lotLitres : Rat
  priorExemptLitresUsedThisYear : Rat
  noSaleOccurs : Option Bool
  producedByNaturalPerson : Option Bool
  consumedOnlyBySelfFamilyOrGuests : Option Bool
  ownGrownFruitFromRealRightLand : Option Bool
  distillationRoute : Option Art342FruitDistillationRoute
  householdInAgriculturalRegister : Option Bool
deriving DecidableEq, Repr

structure Art342HouseholdExemptionResult where
  status : Art342HouseholdStatus
  annualCapLitres : Art342QuantityStatus
  remainingAllowanceBeforeLotLitres : Art342QuantityStatus
  exemptLitres : Art342QuantityStatus
  taxableLitres : Art342QuantityStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 342(1^5), (1^6), (1^10)` household alcohol exemptions:
    - `(1^5)`: unlimited exemption for home-produced beer, wine, and fermented beverages (still/sparkling)
      produced by a natural person, consumed only by self/Art. 342(1^7) family/guests, with no sale.
    - `(1^6)`: 50 L/year per natural person for fruit alcohol from own-grown fruit on land held under a
      real right. Reconciles distillation route evidence per HG 1/2016 pct. 12(3)–(14): personal
      `registeredSmallStill` or combined route requires `producedByNaturalPerson = true` (rejecting
      `producedByNaturalPerson = false` as conflicting `.invalidInput`), whereas service distillation at
      an `authorizedDistillery` does not require self-production.
    - `(1^10)`: 200 L/year per household recorded in the Agricultural Register (OG 28/2008) for
      traditional alcoholic beverages not subject to sale, effective `2026-10-25` (`Legea 204/2026`).
    - Distinguishes `.capExhaustedFullyTaxable` (`exemptLitres = 0`, `taxableLitres > 0`) from
      `.partiallyExemptOverCap` (`exemptLitres > 0`, `taxableLitres > 0`), and `.pendingEvidence` from
      `.notApplicable`. -/
private def evalArt342HouseholdExemptionCore (f : Art342HouseholdExemptionFacts) : Art342HouseholdExemptionResult :=
  if f.lotLitres < 0 || f.priorExemptLitresUsedThisYear < 0 then
    { status := .invalidInput
      annualCapLitres := .notApplicable
      remainingAllowanceBeforeLotLitres := .notApplicable
      exemptLitres := .notApplicable
      taxableLitres := .notApplicable, missingFacts := [] }
  else match f.claimKind with
  | .ineligibleProduct =>
      { status := .notExempt
        annualCapLitres := .notApplicable
        remainingAllowanceBeforeLotLitres := .notApplicable
        exemptLitres := .determined 0
        taxableLitres := .determined f.lotLitres, missingFacts := [] }
  | .homeBrewBeerWineFermented =>
      let cond := optAnd (optAnd f.producedByNaturalPerson f.consumedOnlyBySelfFamilyOrGuests) f.noSaleOccurs
      match cond with
      | some true =>
          { status := .fullyExempt
            annualCapLitres := .notApplicable
            remainingAllowanceBeforeLotLitres := .notApplicable
            exemptLitres := .determined f.lotLitres
            taxableLitres := .determined 0, missingFacts := [] }
      | some false =>
          { status := .notExempt
            annualCapLitres := .notApplicable
            remainingAllowanceBeforeLotLitres := .notApplicable
            exemptLitres := .determined 0
            taxableLitres := .determined f.lotLitres, missingFacts := [] }
      | none =>
          { status := .needsEvidence
            annualCapLitres := .notApplicable
            remainingAllowanceBeforeLotLitres := .notApplicable
            exemptLitres := .pendingEvidence
            taxableLitres := .pendingEvidence, missingFacts := [] }
  | .fruitAlcohol50L =>
      let cap : Rat := 50
      let rem := RatUtil.clampNonneg (cap - f.priorExemptLitresUsedThisYear)
      let usesPersonalStill : Bool :=
        match f.distillationRoute with
        | some .registeredSmallStill | some .bothRegisteredStillAndAuthorizedDistillery => true
        | _ => false
      if usesPersonalStill && f.producedByNaturalPerson == some false then
        { status := .invalidInput
          annualCapLitres := .determined cap
          remainingAllowanceBeforeLotLitres := .determined rem
          exemptLitres := .notApplicable
          taxableLitres := .notApplicable, missingFacts := [] }
      else
        let routeOk : Option Bool :=
          match f.distillationRoute with
          | none => none
          | some .unregisteredOrUnauthorized => some false
          | some .authorizedDistillery => some true
          | some .registeredSmallStill | some .bothRegisteredStillAndAuthorizedDistillery =>
              f.producedByNaturalPerson
        let cond := optAnd (optAnd (optAnd f.consumedOnlyBySelfFamilyOrGuests f.noSaleOccurs) f.ownGrownFruitFromRealRightLand) routeOk
        match cond with
        | some true =>
            let ex := RatUtil.minRat f.lotLitres rem
            let tax := RatUtil.clampNonneg (f.lotLitres - rem)
            let isCombined := f.distillationRoute == some .bothRegisteredStillAndAuthorizedDistillery
            let st : Art342HouseholdStatus :=
              if ex == 0 && tax > 0 then .capExhaustedFullyTaxable
              else if isCombined then .combinedRouteCapComputedHg12ReviewRequired
              else if tax == 0 then .fullyExempt
              else .partiallyExemptOverCap
            { status := st
              annualCapLitres := .determined cap
              remainingAllowanceBeforeLotLitres := .determined rem
              exemptLitres := .determined ex
              taxableLitres := .determined tax, missingFacts := [] }
        | some false =>
            { status := .notExempt
              annualCapLitres := .determined cap
              remainingAllowanceBeforeLotLitres := .determined rem
              exemptLitres := .determined 0
              taxableLitres := .determined f.lotLitres, missingFacts := [] }
        | none =>
            { status := .needsEvidence
              annualCapLitres := .determined cap
              remainingAllowanceBeforeLotLitres := .determined rem
              exemptLitres := .pendingEvidence
              taxableLitres := .pendingEvidence, missingFacts := [] }
  | .traditionalDrinks200L =>
      let cap : Rat := 200
      if f.evalDay < ymd 2026 10 25 then
        { status := .provisionNotYetInForce
          annualCapLitres := .determined cap
          remainingAllowanceBeforeLotLitres := .determined 0
          exemptLitres := .determined 0
          taxableLitres := .determined f.lotLitres, missingFacts := [] }
      else
        let rem := RatUtil.clampNonneg (cap - f.priorExemptLitresUsedThisYear)
        let cond := optAnd f.householdInAgriculturalRegister f.noSaleOccurs
        match cond with
        | some true =>
            let ex := RatUtil.minRat f.lotLitres rem
            let tax := RatUtil.clampNonneg (f.lotLitres - rem)
            let st : Art342HouseholdStatus :=
              if ex == 0 && tax > 0 then .capExhaustedFullyTaxable
              else if tax == 0 then .fullyExempt
              else .partiallyExemptOverCap
            { status := st
              annualCapLitres := .determined cap
              remainingAllowanceBeforeLotLitres := .determined rem
              exemptLitres := .determined ex
              taxableLitres := .determined tax, missingFacts := [] }
        | some false =>
            { status := .notExempt
              annualCapLitres := .determined cap
              remainingAllowanceBeforeLotLitres := .determined rem
              exemptLitres := .determined 0
              taxableLitres := .determined f.lotLitres, missingFacts := [] }
        | none =>
            { status := .needsEvidence
              annualCapLitres := .determined cap
              remainingAllowanceBeforeLotLitres := .determined rem
              exemptLitres := .pendingEvidence
              taxableLitres := .pendingEvidence, missingFacts := [] }

def evalArt342HouseholdExemption (f : Art342HouseholdExemptionFacts) : Art342HouseholdExemptionResult :=
  let res := evalArt342HouseholdExemptionCore f
  if res.status != .needsEvidence then res
  else
    let mf : List FactKey :=
      match f.claimKind with
      | .homeBrewBeerWineFermented =>
          missingIfNone (.inputFact "f_produced_by_natural_person" []) f.producedByNaturalPerson ++
          missingIfNone (.inputFact "f_consumed_only_by_self_family_or_guests" [])
            f.consumedOnlyBySelfFamilyOrGuests ++
          missingIfNone (.inputFact "f_no_sale_occurs" []) f.noSaleOccurs
      | .fruitAlcohol50L =>
          missingIfNone (.inputFact "f_consumed_only_by_self_family_or_guests" [])
            f.consumedOnlyBySelfFamilyOrGuests ++
          missingIfNone (.inputFact "f_no_sale_occurs" []) f.noSaleOccurs ++
          missingIfNone (.inputFact "f_own_grown_fruit_from_real_right_land" [])
            f.ownGrownFruitFromRealRightLand ++
          missingIfNone (.inputFact "f_distillation_route" []) f.distillationRoute ++
          (match f.distillationRoute with
           | some .registeredSmallStill | some .bothRegisteredStillAndAuthorizedDistillery =>
               missingIfNone (.inputFact "f_produced_by_natural_person" []) f.producedByNaturalPerson
           | _ => [])
      | .traditionalDrinks200L =>
          missingIfNone (.inputFact "f_household_in_agricultural_register" []) f.householdInAgriculturalRegister ++
          missingIfNone (.inputFact "f_no_sale_occurs" []) f.noSaleOccurs
      | .ineligibleProduct => []
    { res with missingFacts := mf }

/-!
## 7. Small Producer / Small Distillery Annual Certificate, Declaration & EU Recognition (`Art. 342(14)-(17)`)
-/

inductive Art342ProducerOrigin where
  | romania
  | otherEuMemberState
deriving DecidableEq, Repr

inductive Art342CertProducerCategory where
  | beer
  | stillWine
  | sparklingWine
  | fermentedBeverages
  | intermediateProducts
  | smallDistillery
deriving DecidableEq, Repr

inductive Art342CertCheckScope where
  | applicationAndDeclarationOnly
  | movementAndRecognition
deriving DecidableEq, Repr

inductive Art342CertMovementKind where
  | underExciseSuspension
  | afterReleaseForConsumption
deriving DecidableEq, Repr

inductive Art342OperatingMode where
  | establishedOver12Months
  | newOrUpTo12Months
deriving DecidableEq, Repr

inductive Art342CertAuthorityStatus where
  | territorialCustomsAuthority
  | notApplicable
deriving DecidableEq, Repr

inductive Art342DocumentReferenceKind where
  | notReferenced
  | originCertificateReferenced
  | selfCertificationReferenced
deriving DecidableEq, Repr

inductive Art342EuRecognitionKind where
  | reducedRateRecognized
  | stillWineStandardDomesticParity
  | notCoveredByArt342_17
  | denied
  | pendingEvidence
  | notApplicable
deriving DecidableEq, Repr

inductive Art342CertificateStatus where
  | compliant
  | nonCompliant
  | notCoveredByArt342_17
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art342CertificateFacts where
  producerOrigin : Art342ProducerOrigin
  producerCategory : Art342CertProducerCategory
  checkScope : Art342CertCheckScope
  movementKind : Option Art342CertMovementKind
  meetsSubstantiveStatusRequirements : Option Bool
  independentSeparateNoLicence : Option Bool
  applicantIsAuthorizedWarehousekeeper : Option Bool
  applicationSubmittedToCustoms : Option Bool
  swornDeclarationFiledWithApplication : Option Bool
  operatingMode : Option Art342OperatingMode
  priorYearActualProductionHl : Option Rat
  estimatedOrToDateProductionHl : Option Rat
  holdsOriginCertificate : Option Bool
  originStatePermitsSelfCertification : Option Bool
  producerSelfCertified : Option Bool
  administrativeDocumentReference : Option Art342DocumentReferenceKind
deriving DecidableEq, Repr

structure Art342CertificateResult where
  status : Art342CertificateStatus
  domesticCertificateAuthority : Art342CertAuthorityStatus
  eligibleForDomesticCertificateArt342_14 : Art342BoolStatus
  declarationRequiredArt342_15 : Bool
  declarationCompliantArt342_15 : Art342BoolStatus
  movementDocumentCompliantArt342_16 : Art342BoolStatus
  euRecognitionKindArt342_17 : Art342EuRecognitionKind
  euReducedRateRecognizedArt342_17 : Art342BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 342(14), (15), (16), (17)` (with `HG 1/2016 Title VIII pct. 4(4)-(6), 9-12` & EU 2021/2266):
    - Rejects incompatible origin/scope (`otherEuMemberState` with `applicationAndDeclarationOnly`) and
      contradictory filings (`applicationSubmittedToCustoms = false` with `swornDeclarationFiledWithApplication = true`).
    - `(14)` & `(15)` (`romania`, `applicationAndDeclarationOnly`): territorial customs authority issues annual
      certificates; wine and intermediate-product applicants must file a simultaneous sworn declaration certifying
      independence/separate premises/no-licence AND actual prior-year production (`≤ 1,000 hl` wine / `≤ 250 hl`
      intermediates) for established (`> 12 months`) operators; for intermediate products and new/≤12-month wine
      operators (`Art. 342(15)` & `(15)(b)`), requires authorized warehousekeeper status (`antrepozitar autorizat`)
      and to-date or next-12-month estimated production (`estimatedOrToDateProductionHl` — prior-year volume alone
      cannot satisfy `(15)(b)`).
    - `(16)` (`romania`, `movementAndRecognition`): verifies the movement regime (`movementKind`), held Romanian
      annual certificate, and matching `originCertificateReferenced` entry in the accompanying administrative
      document without requiring `(14)-(15)` filing history.
    - `(17)` (`otherEuMemberState`, `movementAndRecognition`): strictly excludes `intermediateProducts`, rejects
      expressly failed substantive status, requires `movementKind` plus matching evidence-and-reference basis
      (`holdsOriginCertificate + originCertificateReferenced` OR permitted `producerSelfCertified +
      selfCertificationReferenced`), and returns `stillWineStandardDomesticParity` (ordinary domestic Annex 1
      still-wine parity, without hardcoding any lei rate and with no separate discount) for still wine. -/
private def evalArt342SmallProducerCertificateCore (f : Art342CertificateFacts) : Art342CertificateResult :=
  let negPrior : Bool := match f.priorYearActualProductionHl with | some v => decide (v < 0) | none => false
  let negEst : Bool := match f.estimatedOrToDateProductionHl with | some v => decide (v < 0) | none => false
  let incompatibleOriginScope : Bool :=
    f.producerOrigin == .otherEuMemberState && f.checkScope == .applicationAndDeclarationOnly
  let contradictorySwornFiling : Bool :=
    f.producerOrigin == .romania &&
    f.applicationSubmittedToCustoms == some false &&
    f.swornDeclarationFiledWithApplication == some true
  if negPrior || negEst || incompatibleOriginScope || contradictorySwornFiling then
    { status := .invalidInput
      domesticCertificateAuthority := .notApplicable
      eligibleForDomesticCertificateArt342_14 := .notApplicable
      declarationRequiredArt342_15 := false
      declarationCompliantArt342_15 := .notApplicable
      movementDocumentCompliantArt342_16 := .notApplicable
      euRecognitionKindArt342_17 := .notApplicable
      euReducedRateRecognizedArt342_17 := .notApplicable, missingFacts := [] }
  else match f.producerOrigin with
  | .romania =>
      match f.checkScope with
      | .applicationAndDeclarationOnly =>
          let isWine := f.producerCategory == .stillWine || f.producerCategory == .sparklingWine
          let isInter := f.producerCategory == .intermediateProducts
          let declReq := isWine || isInter
          let declOpt : Option Bool :=
            if !declReq then none
            else
              let cap : Rat := if isWine then 1000 else 250
              let needsWarehousekeeper : Bool :=
                isInter || (isWine && f.operatingMode == some .newOrUpTo12Months)
              let whOk : Option Bool :=
                if needsWarehousekeeper then f.applicantIsAuthorizedWarehousekeeper
                else some true
              let volOk : Option Bool :=
                match f.operatingMode with
                | none => none
                | some .establishedOver12Months =>
                    match f.priorYearActualProductionHl with
                    | some v => some (decide (v ≤ cap))
                    | none =>
                        -- Established operator cannot rely on a forecast instead of prior-year actual production.
                        if f.estimatedOrToDateProductionHl.isSome then some false else none
                | some .newOrUpTo12Months =>
                    -- Art. 342(15)(b) requires to-date or next-12-month estimated production; prior-year volume alone cannot suffice.
                    match f.estimatedOrToDateProductionHl with
                    | some v => some (decide (v ≤ cap))
                    | none => none
              optAnd (optAnd f.swornDeclarationFiledWithApplication f.independentSeparateNoLicence)
                (optAnd whOk volOk)
          let declOut : Art342BoolStatus := if declReq then toBoolOutcome declOpt else .notApplicable
          let baseAppOk : Option Bool :=
            optAnd f.meetsSubstantiveStatusRequirements f.applicationSubmittedToCustoms
          let certEligOpt : Option Bool :=
            if declReq then optAnd baseAppOk declOpt
            else if f.independentSeparateNoLicence == some false then some false
            else baseAppOk
          let st : Art342CertificateStatus :=
            match certEligOpt with
            | some true => .compliant
            | some false => .nonCompliant
            | none => .needsEvidence
          { status := st
            domesticCertificateAuthority := .territorialCustomsAuthority
            eligibleForDomesticCertificateArt342_14 := toBoolOutcome certEligOpt
            declarationRequiredArt342_15 := declReq
            declarationCompliantArt342_15 := declOut
            movementDocumentCompliantArt342_16 := .notApplicable
            euRecognitionKindArt342_17 := .notApplicable
            euReducedRateRecognizedArt342_17 := .notApplicable, missingFacts := [] }
      | .movementAndRecognition =>
          if f.meetsSubstantiveStatusRequirements == some false || f.independentSeparateNoLicence == some false then
            { status := .nonCompliant
              domesticCertificateAuthority := .territorialCustomsAuthority
              eligibleForDomesticCertificateArt342_14 := .notApplicable
              declarationRequiredArt342_15 := false
              declarationCompliantArt342_15 := .notApplicable
              movementDocumentCompliantArt342_16 := .no
              euRecognitionKindArt342_17 := .notApplicable
              euReducedRateRecognizedArt342_17 := .notApplicable, missingFacts := [] }
          else
            let refCertOk : Option Bool :=
              f.administrativeDocumentReference.map (fun r => decide (r == .originCertificateReferenced))
            let moveDocBase : Option Bool := optAnd f.holdsOriginCertificate refCertOk
            let moveRegimePresent : Option Bool := if f.movementKind.isSome then some true else none
            let moveOk : Option Bool := optAnd moveDocBase moveRegimePresent
            let st : Art342CertificateStatus :=
              match moveOk with
              | some true => .compliant
              | some false => .nonCompliant
              | none => .needsEvidence
            { status := st
              domesticCertificateAuthority := .territorialCustomsAuthority
              eligibleForDomesticCertificateArt342_14 := .notApplicable
              declarationRequiredArt342_15 := false
              declarationCompliantArt342_15 := .notApplicable
              movementDocumentCompliantArt342_16 := toBoolOutcome moveOk
              euRecognitionKindArt342_17 := .notApplicable
              euReducedRateRecognizedArt342_17 := .notApplicable, missingFacts := [] }
  | .otherEuMemberState =>
      if f.producerCategory == .intermediateProducts then
        { status := .notCoveredByArt342_17
          domesticCertificateAuthority := .notApplicable
          eligibleForDomesticCertificateArt342_14 := .notApplicable
          declarationRequiredArt342_15 := false
          declarationCompliantArt342_15 := .notApplicable
          movementDocumentCompliantArt342_16 := .notApplicable
          euRecognitionKindArt342_17 := .notCoveredByArt342_17
          euReducedRateRecognizedArt342_17 := .no, missingFacts := [] }
      else if f.meetsSubstantiveStatusRequirements == some false || f.independentSeparateNoLicence == some false then
        { status := .nonCompliant
          domesticCertificateAuthority := .notApplicable
          eligibleForDomesticCertificateArt342_14 := .notApplicable
          declarationRequiredArt342_15 := false
          declarationCompliantArt342_15 := .notApplicable
          movementDocumentCompliantArt342_16 := .notApplicable
          euRecognitionKindArt342_17 := .denied
          euReducedRateRecognizedArt342_17 := .no, missingFacts := [] }
      else
        let certRouteOk : Option Bool :=
          optAnd f.holdsOriginCertificate
            (f.administrativeDocumentReference.map (fun r => decide (r == .originCertificateReferenced)))
        let selfRouteOk : Option Bool :=
          optAnd (optAnd f.originStatePermitsSelfCertification f.producerSelfCertified)
            (f.administrativeDocumentReference.map (fun r => decide (r == .selfCertificationReferenced)))
        let evidenceAndRefOk : Option Bool := optOr certRouteOk selfRouteOk
        let moveRegimePresent : Option Bool := if f.movementKind.isSome then some true else none
        let euOk : Option Bool := optAnd evidenceAndRefOk moveRegimePresent
        if f.producerCategory == .stillWine then
          let (st, kindOut, redOut) : Art342CertificateStatus × Art342EuRecognitionKind × Art342BoolStatus :=
            match euOk with
            | some true => (.compliant, .stillWineStandardDomesticParity, .no)
            | some false => (.nonCompliant, .denied, .no)
            | none => (.needsEvidence, .pendingEvidence, .no)
          { status := st
            domesticCertificateAuthority := .notApplicable
            eligibleForDomesticCertificateArt342_14 := .notApplicable
            declarationRequiredArt342_15 := false
            declarationCompliantArt342_15 := .notApplicable
            movementDocumentCompliantArt342_16 := .notApplicable
            euRecognitionKindArt342_17 := kindOut
            euReducedRateRecognizedArt342_17 := redOut, missingFacts := [] }
        else
          let (st, kindOut, redOut) : Art342CertificateStatus × Art342EuRecognitionKind × Art342BoolStatus :=
            match euOk with
            | some true => (.compliant, .reducedRateRecognized, .yes)
            | some false => (.nonCompliant, .denied, .no)
            | none => (.needsEvidence, .pendingEvidence, .pendingEvidence)
          { status := st
            domesticCertificateAuthority := .notApplicable
            eligibleForDomesticCertificateArt342_14 := .notApplicable
            declarationRequiredArt342_15 := false
            declarationCompliantArt342_15 := .notApplicable
            movementDocumentCompliantArt342_16 := .notApplicable
            euRecognitionKindArt342_17 := kindOut
            euReducedRateRecognizedArt342_17 := redOut, missingFacts := [] }

def evalArt342SmallProducerCertificate (f : Art342CertificateFacts) : Art342CertificateResult :=
  let res := evalArt342SmallProducerCertificateCore f
  if res.status != .needsEvidence then res
  else
    let mf : List FactKey :=
      match f.producerOrigin with
      | .otherEuMemberState =>
          match f.administrativeDocumentReference with
          | some .originCertificateReferenced =>
              missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
              missingIfNone (.inputFact "f_holds_origin_certificate" []) f.holdsOriginCertificate
          | some .selfCertificationReferenced =>
              missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
              missingIfNone (.inputFact "f_origin_state_permits_self_certification" [])
                f.originStatePermitsSelfCertification ++
              missingIfNone (.inputFact "f_producer_self_certified" []) f.producerSelfCertified
          | _ =>
              if f.holdsOriginCertificate == some true ||
                  (f.originStatePermitsSelfCertification == some true && f.producerSelfCertified == some true) then
                missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
                missingIfNone (.inputFact "f_administrative_document_reference" []) f.administrativeDocumentReference
              else if f.holdsOriginCertificate == some false then
                if f.originStatePermitsSelfCertification == some true then
                  missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
                  missingIfNone (.inputFact "f_producer_self_certified" []) f.producerSelfCertified ++
                  missingIfNone (.inputFact "f_administrative_document_reference" []) f.administrativeDocumentReference
                else
                  missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
                  missingIfNone (.inputFact "f_origin_state_permits_self_certification" [])
                    f.originStatePermitsSelfCertification ++
                  missingIfNone (.inputFact "f_producer_self_certified" []) f.producerSelfCertified ++
                  missingIfNone (.inputFact "f_administrative_document_reference" []) f.administrativeDocumentReference
              else
                missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
                missingIfNone (.inputFact "f_holds_origin_certificate" []) f.holdsOriginCertificate ++
                missingIfNone (.inputFact "f_administrative_document_reference" []) f.administrativeDocumentReference
      | .romania =>
          match f.checkScope with
          | .movementAndRecognition =>
              missingIfNone (.inputFact "f_movement_kind" []) f.movementKind ++
              missingIfNone (.inputFact "f_holds_origin_certificate" []) f.holdsOriginCertificate ++
              missingIfNone (.inputFact "f_administrative_document_reference" []) f.administrativeDocumentReference
          | .applicationAndDeclarationOnly =>
              let declCat := f.producerCategory == .stillWine || f.producerCategory == .sparklingWine ||
                f.producerCategory == .intermediateProducts
              missingIfNone (.inputFact "f_meets_substantive_status_requirements" [])
                f.meetsSubstantiveStatusRequirements ++
              missingIfNone (.inputFact "f_application_submitted_to_customs" []) f.applicationSubmittedToCustoms ++
              (if declCat then
                missingIfNone (.inputFact "f_sworn_declaration_filed_with_application" [])
                  f.swornDeclarationFiledWithApplication ++
                missingIfNone (.inputFact "f_independent_separate_no_licence" []) f.independentSeparateNoLicence ++
                missingIfNone (.inputFact "f_operating_mode" []) f.operatingMode ++
                (if f.producerCategory == .intermediateProducts || f.operatingMode == some .newOrUpTo12Months then
                  missingIfNone (.inputFact "f_applicant_is_authorized_warehousekeeper" [])
                    f.applicantIsAuthorizedWarehousekeeper
                else []) ++
                (match f.operatingMode with
                 | some .establishedOver12Months =>
                     missingIfNone (.inputFact "f_prior_year_actual_production_hl" []) f.priorYearActualProductionHl
                 | some .newOrUpTo12Months =>
                     missingIfNone (.inputFact "f_estimated_or_to_date_production_hl" [])
                       f.estimatedOrToDateProductionHl
                 | none => [])
              else [])
    { res with missingFacts := mf }

/-!
## 8. Small Independent Still Wine Commercialization vs. Tax Warehouse Movement (`Art. 342(20), (21)`)
-/

inductive Art342SmallWineStatus where
  | releaseForConsumptionArt342_20
  | exemptWarehouseMovementArt342_21
  | notCommercialized
  | outsideArt342_20_21GeneralRulesApply
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art342SmallWineReleaseFacts where
  isStillWine : Option Bool
  producedByThisProducer : Option Bool
  independentSeparateNoLicence : Option Bool
  isStartupProducer : Option Bool
  wineYear1TotalWineHl : Option Rat
  wineYear2TotalWineHl : Option Rat
  wineYear3TotalWineHl : Option Rat
  rolling12MonthWineHl : Option Rat
  isCommercialSale : Option Bool
  buyerIsTaxWarehouse : Option Bool
  movedFromProductionPremisesToWarehouse : Option Bool
deriving DecidableEq, Repr

structure Art342SmallWineReleaseResult where
  status : Art342SmallWineStatus
  threeWineYearAverageHl : Art342QuantityStatus
  isReleaseForConsumption : Art342BoolStatus
  qualifiesSmallIndependentStillWineProducer : Art342BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 342(20)` and `Art. 342(21)` for still wines produced by small independent wine producers:
    - Enforces `HG 1/2016 Title VIII pct. 4(3)` & `pct. 5(1^1)`: the 1,000 hl ceiling for small independent
      wine producers is tested on the 3-year average of consecutive Aug–Jul wine years (combined still +
      sparkling wine), AND rejects if any supplied rolling 12-month figure exceeds 1,000 hl. Established
      producers without 3 wine-year figures return `needsEvidence` instead of qualifying on rolling alone.
    - Commercial sale to a tax warehouse moved from production premises to the tax warehouse is NOT release
      for consumption (`Art. 342(21)`); any other commercial sale IS release for consumption (`Art. 342(20)`). -/
private def evalArt342SmallWineReleaseCore (f : Art342SmallWineReleaseFacts) : Art342SmallWineReleaseResult :=
  let negOpt (o : Option Rat) : Bool := match o with | some v => decide (v < 0) | none => false
  if negOpt f.wineYear1TotalWineHl || negOpt f.wineYear2TotalWineHl ||
     negOpt f.wineYear3TotalWineHl || negOpt f.rolling12MonthWineHl then
    { status := .invalidInput
      threeWineYearAverageHl := .notApplicable
      isReleaseForConsumption := .notApplicable
      qualifiesSmallIndependentStillWineProducer := .notApplicable, missingFacts := [] }
  else
    let avgOpt : Option Rat :=
      match f.wineYear1TotalWineHl, f.wineYear2TotalWineHl, f.wineYear3TotalWineHl with
      | some y1, some y2, some y3 => some ((y1 + y2 + y3) / 3)
      | _, _, _ => none
    let avgOut : Art342QuantityStatus :=
      match avgOpt with
      | some a => .determined a
      | none => if f.isStartupProducer == some true then .notApplicable else .pendingEvidence
    let avgOk : Option Bool :=
      if f.isStartupProducer == some true then
        match avgOpt with
        | some a => some (decide (a ≤ 1000))
        | none => some true
      else
        avgOpt.map (fun a => decide (a ≤ 1000))
    let rollingOk : Option Bool :=
      f.rolling12MonthWineHl.map (fun r => decide (r ≤ 1000))
    let volOk : Option Bool := optAnd avgOk rollingOk
    let qualProducer := optAnd (optAnd (optAnd f.isStillWine f.producedByThisProducer) f.independentSeparateNoLicence) volOk
    match qualProducer with
    | some false =>
        { status := .outsideArt342_20_21GeneralRulesApply
          threeWineYearAverageHl := avgOut
          isReleaseForConsumption := .notApplicable
          qualifiesSmallIndependentStillWineProducer := .no, missingFacts := [] }
    | none =>
        { status := .needsEvidence
          threeWineYearAverageHl := avgOut
          isReleaseForConsumption := .pendingEvidence
          qualifiesSmallIndependentStillWineProducer := .pendingEvidence, missingFacts := [] }
    | some true =>
        match f.isCommercialSale with
        | some false =>
            { status := .notCommercialized
              threeWineYearAverageHl := avgOut
              isReleaseForConsumption := .no
              qualifiesSmallIndependentStillWineProducer := .yes, missingFacts := [] }
        | none =>
            { status := .needsEvidence
              threeWineYearAverageHl := avgOut
              isReleaseForConsumption := .pendingEvidence
              qualifiesSmallIndependentStillWineProducer := .yes, missingFacts := [] }
        | some true =>
            match optAnd f.buyerIsTaxWarehouse f.movedFromProductionPremisesToWarehouse with
            | some true =>
                { status := .exemptWarehouseMovementArt342_21
                  threeWineYearAverageHl := avgOut
                  isReleaseForConsumption := .no
                  qualifiesSmallIndependentStillWineProducer := .yes, missingFacts := [] }
            | some false =>
                { status := .releaseForConsumptionArt342_20
                  threeWineYearAverageHl := avgOut
                  isReleaseForConsumption := .yes
                  qualifiesSmallIndependentStillWineProducer := .yes, missingFacts := [] }
            | none =>
                { status := .needsEvidence
                  threeWineYearAverageHl := avgOut
                  isReleaseForConsumption := .pendingEvidence
                  qualifiesSmallIndependentStillWineProducer := .yes, missingFacts := [] }

def evalArt342SmallWineRelease (f : Art342SmallWineReleaseFacts) : Art342SmallWineReleaseResult :=
  let res := evalArt342SmallWineReleaseCore f
  if res.status != .needsEvidence then res
  else
    let mf : List FactKey :=
      if res.qualifiesSmallIndependentStillWineProducer == .yes then
        if f.isCommercialSale.isNone then
          [.inputFact "f_is_commercial_sale" []]
        else
          missingIfNone (.inputFact "f_buyer_is_tax_warehouse" []) f.buyerIsTaxWarehouse ++
          missingIfNone (.inputFact "f_moved_from_production_premises_to_warehouse" [])
            f.movedFromProductionPremisesToWarehouse
      else
        missingIfNone (.inputFact "f_is_still_wine" []) f.isStillWine ++
        missingIfNone (.inputFact "f_produced_by_this_producer" []) f.producedByThisProducer ++
        missingIfNone (.inputFact "f_independent_separate_no_licence" []) f.independentSeparateNoLicence ++
        missingIfNone (.inputFact "f_rolling12_month_wine_hl" []) f.rolling12MonthWineHl ++
        (if f.isStartupProducer != some true then
          missingIfNone (.inputFact "f_wine_year1_total_wine_hl" []) f.wineYear1TotalWineHl ++
          missingIfNone (.inputFact "f_wine_year2_total_wine_hl" []) f.wineYear2TotalWineHl ++
          missingIfNone (.inputFact "f_wine_year3_total_wine_hl" []) f.wineYear3TotalWineHl
        else [])
    { res with missingFacts := mf }

/-!
## 9. Commercial Road-Transport Diesel Eligibility & Refund (`Art. 342(9), (10)`)
-/

inductive Art342CommercialVehicleKind where
  | roadFreight
  | passengerM2M3RegularOrOccasional
  | passengerM2M3LocalPublic
  | otherVehicle
deriving DecidableEq, Repr

inductive Art342DieselRefundStatus where
  | eligibleWithRefundComputed
  | eligibleNeedRateOrVolume
  | ineligibleArt342_9
  | ineligibleNotEuLicensed
  | standardRateBelowDirectiveMinimum
  | reducedRateBelowDirectiveMinimum
  | reducedRateExceedsStandard
  | volumeNotAt15C
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art342CommercialDieselFacts where
  fuelIsMotorDiesel : Option Bool
  vehicleKind : Art342CommercialVehicleKind
  exclusiveRoadFreightDesign : Option Bool
  maxAuthorizedGrossWeightTonnes : Option Rat
  euLicensedOperator : Option Bool
  dieselLitres : Option Rat
  litresMeasuredAt15C : Option Bool
  standardExcisePer1000LLei : Option Rat
  reducedExcisePer1000LLei : Option Rat
  directive2003_96MinimumPer1000LLei : Option Rat
deriving DecidableEq, Repr

structure Art342CommercialDieselResult where
  status : Art342DieselRefundStatus
  eligibleArt342_9 : Art342BoolStatus
  refundPer1000LLei : Art342AmountLeiStatus
  totalRefundLei : Art342AmountLeiStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluates `Art. 342(9)` commercial road-transport diesel eligibility and `Art. 342(10)` refund calculation:
    - `(9)`: requires diesel used as motor fuel + either exclusive road-freight vehicle/combination with
      `≥ 7.5 tonnes` max authorized gross weight OR regular/occasional M2/M3 passenger transport
      (excluding local public passenger transport).
    - `(10)`: requires EU-licensed operator, strictly positive Directive 2003/96/EC Annex I Table A
      motor gas-oil minimum floor (`directive2003_96MinimumPer1000LLei > 0`), checks rate conflicts
      (`reduced < minimum`, `reduced > standard`) independently even when the third rate is omitted,
      requires `+15°C` volume measurement (`Art. 342(7)`), and computes exact refund
      `(litres / 1000) * (standard - reduced)`. -/
private def evalArt342CommercialDieselRefundCore (f : Art342CommercialDieselFacts) : Art342CommercialDieselResult :=
  let badNums :=
    (match f.maxAuthorizedGrossWeightTonnes with | some w => w < 0 | none => false) ||
    (match f.dieselLitres with | some l => l < 0 | none => false) ||
    (match f.standardExcisePer1000LLei with | some s => s < 0 | none => false) ||
    (match f.reducedExcisePer1000LLei with | some r => r < 0 | none => false) ||
    (match f.directive2003_96MinimumPer1000LLei with | some m => m ≤ 0 | none => false)
  if badNums then
    { status := .invalidInput
      eligibleArt342_9 := .notApplicable
      refundPer1000LLei := .notApplicable
      totalRefundLei := .notApplicable, missingFacts := [] }
  else
    let vehicleOk : Option Bool :=
      match f.vehicleKind with
      | .passengerM2M3RegularOrOccasional => some true
      | .passengerM2M3LocalPublic | .otherVehicle => some false
      | .roadFreight =>
          let wtOk := f.maxAuthorizedGrossWeightTonnes.map (fun w => decide ((75 : Rat) / 10 ≤ w))
          optAnd f.exclusiveRoadFreightDesign wtOk
    let elig9 := optAnd f.fuelIsMotorDiesel vehicleOk
    match elig9 with
    | some false =>
        { status := .ineligibleArt342_9
          eligibleArt342_9 := .no
          refundPer1000LLei := .determined 0
          totalRefundLei := .determined 0, missingFacts := [] }
    | none =>
        { status := .needsEvidence
          eligibleArt342_9 := .pendingEvidence
          refundPer1000LLei := .pendingEvidence
          totalRefundLei := .pendingEvidence, missingFacts := [] }
    | some true =>
        match f.euLicensedOperator with
        | some false =>
            { status := .ineligibleNotEuLicensed
              eligibleArt342_9 := .yes
              refundPer1000LLei := .determined 0
              totalRefundLei := .determined 0, missingFacts := [] }
        | none =>
            { status := .needsEvidence
              eligibleArt342_9 := .yes
              refundPer1000LLei := .pendingEvidence
              totalRefundLei := .pendingEvidence, missingFacts := [] }
        | some true =>
            -- Check all pairwise rate conflicts independently, even when the third rate is omitted.
            let stdBelowMin : Bool :=
              match f.standardExcisePer1000LLei, f.directive2003_96MinimumPer1000LLei with
              | some stdR, some minR => decide (stdR < minR)
              | _, _ => false
            let belowMin : Bool :=
              match f.reducedExcisePer1000LLei, f.directive2003_96MinimumPer1000LLei with
              | some redR, some minR => decide (redR < minR)
              | _, _ => false
            let exceedsStd : Bool :=
              match f.standardExcisePer1000LLei, f.reducedExcisePer1000LLei with
              | some stdR, some redR => decide (stdR < redR)
              | _, _ => false
            if stdBelowMin then
              { status := .standardRateBelowDirectiveMinimum
                eligibleArt342_9 := .yes
                refundPer1000LLei := .notApplicable
                totalRefundLei := .notApplicable, missingFacts := [] }
            else if belowMin then
              { status := .reducedRateBelowDirectiveMinimum
                eligibleArt342_9 := .yes
                refundPer1000LLei := .notApplicable
                totalRefundLei := .notApplicable, missingFacts := [] }
            else if exceedsStd then
              { status := .reducedRateExceedsStandard
                eligibleArt342_9 := .yes
                refundPer1000LLei := .notApplicable
                totalRefundLei := .notApplicable, missingFacts := [] }
            else match f.standardExcisePer1000LLei, f.reducedExcisePer1000LLei, f.directive2003_96MinimumPer1000LLei with
            | some stdR, some redR, some _ =>
                let diff := stdR - redR
                match f.dieselLitres, f.litresMeasuredAt15C with
                | some litres, some true =>
                    { status := .eligibleWithRefundComputed
                      eligibleArt342_9 := .yes
                      refundPer1000LLei := .determined diff
                      totalRefundLei := .determined ((litres / 1000) * diff), missingFacts := [] }
                | _, some false =>
                    { status := .volumeNotAt15C
                      eligibleArt342_9 := .yes
                      refundPer1000LLei := .determined diff
                      totalRefundLei := .notApplicable, missingFacts := [] }
                | _, _ =>
                    { status := .eligibleNeedRateOrVolume
                      eligibleArt342_9 := .yes
                      refundPer1000LLei := .determined diff
                      totalRefundLei := .pendingEvidence, missingFacts := [] }
            | _, _, _ =>
                { status := .eligibleNeedRateOrVolume
                  eligibleArt342_9 := .yes
                  refundPer1000LLei := .pendingEvidence
                  totalRefundLei := .pendingEvidence, missingFacts := [] }

def evalArt342CommercialDieselRefund (f : Art342CommercialDieselFacts) : Art342CommercialDieselResult :=
  let res := evalArt342CommercialDieselRefundCore f
  if res.status == .eligibleNeedRateOrVolume then
    { res with
      missingFacts :=
        missingIfNone (.inputFact "f_standard_excise_per1000_l_lei" []) f.standardExcisePer1000LLei ++
        missingIfNone (.inputFact "f_reduced_excise_per1000_l_lei" []) f.reducedExcisePer1000LLei ++
        missingIfNone (.inputFact "f_directive2003_96_minimum_per1000_l_lei" []) f.directive2003_96MinimumPer1000LLei ++
        missingIfNone (.inputFact "f_diesel_litres" []) f.dieselLitres ++
        missingIfNone (.inputFact "f_litres_measured_at15_c" []) f.litresMeasuredAt15C }
  else if res.status == .needsEvidence then
    if res.eligibleArt342_9 == .yes then
      { res with missingFacts := missingIfNone (.inputFact "f_eu_licensed_operator" []) f.euLicensedOperator }
    else
      { res with
        missingFacts :=
          missingIfNone (.inputFact "f_fuel_is_motor_diesel" []) f.fuelIsMotorDiesel ++
          (if f.vehicleKind == .roadFreight then
            missingIfNone (.inputFact "f_exclusive_road_freight_design" []) f.exclusiveRoadFreightDesign ++
            missingIfNone (.inputFact "f_max_authorized_gross_weight_tonnes" []) f.maxAuthorizedGrossWeightTonnes
          else []) }
  else res

/-!
## 10. Kernel-Checked Invariants & Statutory Boundary Proofs
-/

/-- `Art. 342(1), (3), (4)` & `Legea 141/2025 Art. V(1)`:
    - 2026 fuel rows 10–12 (unleaded 3059.80, diesel 2804.29) stay frozen (never indexed by 1.6202).
    - 2026 electricity (2.37) indexes via pinned `insCpiEvidence` (1.6202) to 3.84; contradictory 2026 CPI `0.99` is rejected.
    - 2027 half-up rounding (`10.044 -> 10.04`, `10.045 -> 10.05`) and September comparison-year timing bounds hold. -/
theorem art342_cpi_freeze_pinned_2026_and_rounding :
    let unleaded2026 := evalArt342CpiIndexation {
      applicationYear := 2026
      productGroup := .fuelRows10To12PetrolDiesel
      annex1BaseRateLei := (305980 : Rat) / 100
      cpiFactor := some ((16202 : Rat) / 10000)
      insCommunicationDay := none
      mfPublicationDay := none
    }
    let elec2026 := evalArt342CpiIndexation {
      applicationYear := 2026
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := (237 : Rat) / 100
      cpiFactor := none
      insCommunicationDay := some (ymd 2025 10 15)
      mfPublicationDay := some (ymd 2025 10 20)
    }
    let bad2026Cpi := evalArt342CpiIndexation {
      applicationYear := 2026
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := (237 : Rat) / 100
      cpiFactor := some ((99 : Rat) / 100)
      insCommunicationDay := none
      mfPublicationDay := none
    }
    let roundDown := evalArt342CpiIndexation {
      applicationYear := 2027
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := 10
      cpiFactor := some ((10044 : Rat) / 10000)
      insCommunicationDay := some (ymd 2026 10 15)
      mfPublicationDay := some (ymd 2026 10 20)
    }
    let roundUp := evalArt342CpiIndexation {
      applicationYear := 2027
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := 10
      cpiFactor := some ((10045 : Rat) / 10000)
      insCommunicationDay := some (ymd 2026 10 15)
      mfPublicationDay := some (ymd 2026 10 20)
    }
    let staleCycle := evalArt342CpiIndexation {
      applicationYear := 2027
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := 100
      cpiFactor := some ((99 : Rat) / 100)
      insCommunicationDay := some (ymd 2025 10 15)
      mfPublicationDay := some (ymd 2025 10 18)
    }
    let insOct16Late := evalArt342CpiIndexation {
      applicationYear := 2027
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := (237 : Rat) / 100
      cpiFactor := some ((1005 : Rat) / 1000)
      insCommunicationDay := some (ymd 2026 10 16)
      mfPublicationDay := some (ymd 2026 10 20)
    }
    let insAbsent := evalArt342CpiIndexation {
      applicationYear := 2027
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := (237 : Rat) / 100
      cpiFactor := some ((1005 : Rat) / 1000)
      insCommunicationDay := none
      mfPublicationDay := some (ymd 2026 10 20)
    }
    unleaded2026.status = .frozenByLaw141_2025ArtV_1 ∧
    unleaded2026.finalRateLei = .determined ((305980 : Rat) / 100) ∧
    elec2026.status = .indexedAndRounded ∧
    elec2026.finalRateLei = .determined ((384 : Rat) / 100) ∧
    bad2026Cpi.status = .contradictsPinned2026Cpi ∧
    roundDown.finalRateLei = .determined ((1004 : Rat) / 100) ∧
    roundUp.finalRateLei = .determined ((1005 : Rat) / 100) ∧
    staleCycle.insDeadlineMet = .no ∧
    staleCycle.proceduralTimingStatus = .lateOrOutOfWindowRequiresLegalReview ∧
    insOct16Late.status = .indexedRateComputedLateOrInvalidTiming ∧
    insOct16Late.proceduralTimingStatus = .lateOrOutOfWindowRequiresLegalReview ∧
    insAbsent.proceduralTimingStatus = .pendingEvidence := by
  decide +kernel

/-- `Art. 342(1^2), (1^3), (1^4), (1^11)` & `HG 1/2016 pct. 4(3)/5(1^1)`:
    - Intermediate `250.01 hl` with Dec 10 excess on Dec 29 is rejected with NO withdrawal date.
    - 3-year wine average `(1200 + 1200 + 900) / 3 = 1100 > 1000` fails even when rolling is `900`.
    - Like-period wine cooperation (`900 + 80 = 980` 3-year avg, `500 + 101 = 601` rolling) qualifies.
    - Beer `199,999 + 1.01 hl` with unqualified cooperating partner denies temporary `(1^4)` continuation.
    - Beer `200,001 hl` in Dec without `firstExcessDay` requests breach date (`.needsEvidence`, `.pendingEvidence`). -/
theorem art342_small_producer_counterexample_invariants :
    let interOver := evalArt342SmallProducerStatus {
      category := .intermediateProducts
      asOfDay := ymd 2026 12 29
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := none
      priorYearExceededCeiling := none
      isStartupYear := none
      startupSwornForecastWithinCeiling := none
      ownRolling12MonthHl := some ((25001 : Rat) / 100)
      wineYear1Hl := none
      wineYear2Hl := none
      wineYear3Hl := none
      cooperatingRolling12MonthHl := 0
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := none
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := some (ymd 2026 12 10)
      movementKind := .releaseForConsumption
    }
    let wine3YrOver := evalArt342SmallProducerStatus {
      category := .stillWine
      asOfDay := ymd 2026 12 15
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := none
      priorYearExceededCeiling := none
      isStartupYear := some false
      startupSwornForecastWithinCeiling := none
      ownRolling12MonthHl := some 900
      wineYear1Hl := some 1200
      wineYear2Hl := some 1200
      wineYear3Hl := some 900
      cooperatingRolling12MonthHl := 0
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := none
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    let wineLikePeriodsOk := evalArt342SmallProducerStatus {
      category := .stillWine
      asOfDay := ymd 2026 12 15
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := none
      priorYearExceededCeiling := none
      isStartupYear := some false
      startupSwornForecastWithinCeiling := none
      ownRolling12MonthHl := some 500
      wineYear1Hl := some 900
      wineYear2Hl := some 900
      wineYear3Hl := some 900
      cooperatingRolling12MonthHl := 101
      cooperatingWine3YearAvgHl := some 80
      cooperatingProducerAlsoQualifies := some true
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    let beerBadPartnerOver := evalArt342SmallProducerStatus {
      category := .beer
      asOfDay := ymd 2026 12 29
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := some true
      priorYearExceededCeiling := some false
      isStartupYear := some false
      startupSwornForecastWithinCeiling := none
      ownRolling12MonthHl := some 199999
      wineYear1Hl := none
      wineYear2Hl := none
      wineYear3Hl := none
      cooperatingRolling12MonthHl := (101 : Rat) / 100
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := some false
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := some (ymd 2026 12 5)
      movementKind := .releaseForConsumption
    }
    let beerMissingBreachDate := evalArt342SmallProducerStatus {
      category := .beer
      asOfDay := ymd 2026 12 20
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := some true
      priorYearExceededCeiling := some false
      isStartupYear := some false
      startupSwornForecastWithinCeiling := none
      ownRolling12MonthHl := some 200001
      wineYear1Hl := none
      wineYear2Hl := none
      wineYear3Hl := none
      cooperatingRolling12MonthHl := 0
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := none
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    let beerMissingStartupBasis := evalArt342SmallProducerStatus {
      category := .beer
      asOfDay := ymd 2026 6 1
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := some true
      priorYearExceededCeiling := some false
      isStartupYear := none
      startupSwornForecastWithinCeiling := some false
      ownRolling12MonthHl := some 90
      wineYear1Hl := none
      wineYear2Hl := none
      wineYear3Hl := none
      cooperatingRolling12MonthHl := 0
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := none
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := none
      movementKind := .releaseForConsumption
    }
    let beerDecWithdrawalRecoveredStatus := evalArt342SmallProducerStatus {
      category := .beer
      asOfDay := ymd 2027 3 31
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := some true
      priorYearExceededCeiling := some true
      isStartupYear := some false
      startupSwornForecastWithinCeiling := none
      ownRolling12MonthHl := some 100000
      wineYear1Hl := none
      wineYear2Hl := none
      wineYear3Hl := none
      cooperatingRolling12MonthHl := 10000
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := some true
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := some (ymd 2026 12 1)
      movementKind := .releaseForConsumption
    }
    let youngSparklingPriorExcessBar := evalArt342SmallProducerStatus {
      category := .sparklingWine
      asOfDay := ymd 2026 12 29
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := some true
      priorYearExceededCeiling := some true
      isStartupYear := some true
      startupSwornForecastWithinCeiling := some true
      ownRolling12MonthHl := some 90
      wineYear1Hl := some 1001
      wineYear2Hl := some 0
      wineYear3Hl := none
      cooperatingRolling12MonthHl := 0
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := none
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := some (ymd 2025 6 30)
      movementKind := .releaseForConsumption
    }
    let beerConflictPriorExcessBar := evalArt342SmallProducerStatus {
      category := .beer
      asOfDay := ymd 2026 12 29
      legallyAndEconomicallyIndependent := some true
      physicallySeparatePremises := some true
      noLicenceProduction := some true
      producesSingleCategoryOnly := some true
      priorYearExceededCeiling := some true
      isStartupYear := some true
      startupSwornForecastWithinCeiling := some true
      ownRolling12MonthHl := some 90
      wineYear1Hl := none
      wineYear2Hl := none
      wineYear3Hl := none
      cooperatingRolling12MonthHl := 0
      cooperatingWine3YearAvgHl := none
      cooperatingProducerAlsoQualifies := none
      traditionalNonSaleExcludedHl := 0
      firstExcessDay := none
      movementKind := .deliveryUnderExciseSuspension
    }
    interOver.status = .exceedsCeilingOrWithdrawn ∧
    interOver.qualifiesAsSmallIndependentProducer = .no ∧
    interOver.reducedRateWithdrawalStartDay = .notApplicable ∧
    wine3YrOver.status = .exceedsCeilingOrWithdrawn ∧
    wine3YrOver.countedProductionHl = .determined 1100 ∧
    wineLikePeriodsOk.status = .qualifiesSmallProducerNoReducedRate ∧
    wineLikePeriodsOk.countedProductionHl = .determined 980 ∧
    beerBadPartnerOver.status = .failsIndependenceOrPremises ∧
    beerBadPartnerOver.reducedRateApplies = .no ∧
    beerMissingBreachDate.status = .needsEvidence ∧
    beerMissingBreachDate.reducedRateApplies = .pendingEvidence ∧
    beerMissingStartupBasis.status = .needsEvidence ∧
    beerMissingStartupBasis.qualifiesAsSmallIndependentProducer = .yes ∧
    beerMissingStartupBasis.reducedRateApplies = .pendingEvidence ∧
    beerDecWithdrawalRecoveredStatus.qualifiesAsSmallIndependentProducer = .yes ∧
    beerDecWithdrawalRecoveredStatus.treatedAsSingleProducerByCooperation = .yes ∧
    beerDecWithdrawalRecoveredStatus.reducedRateApplies = .no ∧
    beerDecWithdrawalRecoveredStatus.reducedRateWithdrawalStartDay = .determined (ymd 2027 1 1) ∧
    youngSparklingPriorExcessBar.status = .priorYearCeilingExceeded ∧
    youngSparklingPriorExcessBar.qualifiesAsSmallIndependentProducer = .yes ∧
    youngSparklingPriorExcessBar.reducedRateApplies = .no ∧
    beerConflictPriorExcessBar.status = .priorYearCeilingExceeded ∧
    beerConflictPriorExcessBar.qualifiesAsSmallIndependentProducer = .yes ∧
    beerConflictPriorExcessBar.reducedRateApplies = .no := by
  decide +kernel

/-- `Art. 342(1^7)`, `(1^6)`, `(1^10)`:
    - Single parent with 22-year-old adopted child outside high school/vocational fails on BOTH parent and child.
    - Registered personal still with `producedByNaturalPerson = false` is rejected as conflicting `.invalidInput`.
    - Combined personal still + authorized distillery returns `.combinedRouteCapComputedHg12ReviewRequired`.
    - Exhausted 50 L cap + 1 L returns `.capExhaustedFullyTaxable` (NOT `.partiallyExemptOverCap`). -/
theorem art342_family_and_household_counterexamples :
    let singleParentAdultChild := evalArt342FamilyMember {
      householdStructure := .unmarriedSingleParent
      evaluatingRole := .spouseOrPartner
      liveTogether := some true
      shareHousehold := some true
      childAgeYears := some 22
      childAttendsHighSchoolOrVocational := some false
      childRelation := some .adopted
      childIsUnmarried := some true
      childInMaintenance := some true
    }
    let stillConflict := evalArt342HouseholdExemption {
      evalDay := ymd 2026 9 1
      claimKind := .fruitAlcohol50L
      lotLitres := 25
      priorExemptLitresUsedThisYear := 0
      noSaleOccurs := some true
      producedByNaturalPerson := some false
      consumedOnlyBySelfFamilyOrGuests := some true
      ownGrownFruitFromRealRightLand := some true
      distillationRoute := some .registeredSmallStill
      householdInAgriculturalRegister := none
    }
    let combinedRoute := evalArt342HouseholdExemption {
      evalDay := ymd 2026 9 1
      claimKind := .fruitAlcohol50L
      lotLitres := 25
      priorExemptLitresUsedThisYear := 0
      noSaleOccurs := some true
      producedByNaturalPerson := some true
      consumedOnlyBySelfFamilyOrGuests := some true
      ownGrownFruitFromRealRightLand := some true
      distillationRoute := some .bothRegisteredStillAndAuthorizedDistillery
      householdInAgriculturalRegister := none
    }
    let capExhausted := evalArt342HouseholdExemption {
      evalDay := ymd 2026 9 1
      claimKind := .fruitAlcohol50L
      lotLitres := 1
      priorExemptLitresUsedThisYear := 50
      noSaleOccurs := some true
      producedByNaturalPerson := some true
      consumedOnlyBySelfFamilyOrGuests := some true
      ownGrownFruitFromRealRightLand := some true
      distillationRoute := some .registeredSmallStill
      householdInAgriculturalRegister := none
    }
    let trad200WithRoute := evalArt342HouseholdExemption {
      evalDay := ymd 2026 10 25
      claimKind := .traditionalDrinks200L
      lotLitres := 2
      priorExemptLitresUsedThisYear := 199
      noSaleOccurs := some true
      producedByNaturalPerson := none
      consumedOnlyBySelfFamilyOrGuests := none
      ownGrownFruitFromRealRightLand := none
      distillationRoute := some .bothRegisteredStillAndAuthorizedDistillery
      householdInAgriculturalRegister := some true
    }
    singleParentAdultChild.status = .notFamilyMember ∧
    singleParentAdultChild.qualifiesAsFamily = .no ∧
    stillConflict.status = .invalidInput ∧
    combinedRoute.status = .combinedRouteCapComputedHg12ReviewRequired ∧
    combinedRoute.exemptLitres = .determined 25 ∧
    capExhausted.status = .capExhaustedFullyTaxable ∧
    capExhausted.exemptLitres = .determined 0 ∧
    capExhausted.taxableLitres = .determined 1 ∧
    trad200WithRoute.status = .partiallyExemptOverCap ∧
    trad200WithRoute.annualCapLitres = .determined 200 ∧
    trad200WithRoute.exemptLitres = .determined 1 ∧
    trad200WithRoute.taxableLitres = .determined 1 := by
  decide +kernel

/-- `Art. 342(14), (15), (16), (17)`, `Art. 342(20)-(21)` & `Art. 342(9)-(10)` exact boundary checks:
    - Exercises `(15)` domestic sworn declaration for both compliant new warehousekeeper wine producer AND
      rejects prior-year-only on new intermediate producer and contradictory application=false/sworn=true.
    - Exercises `(17)` excluding `intermediateProducts`, returning `stillWineStandardDomesticParity` (not zero excise),
      and rejecting incompatible `otherEuMemberState` + `applicationAndDeclarationOnly`.
    - Exercises `(20)-(21)` dual-period wine check and `(9)-(10)` impossible standard < Directive minimum conflict. -/
theorem art342_cert_art342_15_17_wine_and_diesel_boundaries :
    let roNewWineDecl15 := evalArt342SmallProducerCertificate {
      producerOrigin := .romania
      producerCategory := .stillWine
      checkScope := .applicationAndDeclarationOnly
      movementKind := none
      meetsSubstantiveStatusRequirements := some true
      independentSeparateNoLicence := some true
      applicantIsAuthorizedWarehousekeeper := some true
      applicationSubmittedToCustoms := some true
      swornDeclarationFiledWithApplication := some true
      operatingMode := some .newOrUpTo12Months
      priorYearActualProductionHl := none
      estimatedOrToDateProductionHl := some 1000
      holdsOriginCertificate := none
      originStatePermitsSelfCertification := none
      producerSelfCertified := none
      administrativeDocumentReference := none
    }
    let roNewInterPriorOnly := evalArt342SmallProducerCertificate {
      producerOrigin := .romania
      producerCategory := .intermediateProducts
      checkScope := .applicationAndDeclarationOnly
      movementKind := none
      meetsSubstantiveStatusRequirements := some true
      independentSeparateNoLicence := some true
      applicantIsAuthorizedWarehousekeeper := some true
      applicationSubmittedToCustoms := some true
      swornDeclarationFiledWithApplication := some true
      operatingMode := some .newOrUpTo12Months
      priorYearActualProductionHl := some 10
      estimatedOrToDateProductionHl := none
      holdsOriginCertificate := none
      originStatePermitsSelfCertification := none
      producerSelfCertified := none
      administrativeDocumentReference := none
    }
    let euStillWineParity := evalArt342SmallProducerCertificate {
      producerOrigin := .otherEuMemberState
      producerCategory := .stillWine
      checkScope := .movementAndRecognition
      movementKind := some .underExciseSuspension
      meetsSubstantiveStatusRequirements := some true
      independentSeparateNoLicence := some true
      applicantIsAuthorizedWarehousekeeper := none
      applicationSubmittedToCustoms := none
      swornDeclarationFiledWithApplication := none
      operatingMode := none
      priorYearActualProductionHl := none
      estimatedOrToDateProductionHl := none
      holdsOriginCertificate := some true
      originStatePermitsSelfCertification := none
      producerSelfCertified := none
      administrativeDocumentReference := some .originCertificateReferenced
    }
    let euInterExcluded17 := evalArt342SmallProducerCertificate {
      producerOrigin := .otherEuMemberState
      producerCategory := .intermediateProducts
      checkScope := .movementAndRecognition
      movementKind := some .underExciseSuspension
      meetsSubstantiveStatusRequirements := some true
      independentSeparateNoLicence := some true
      applicantIsAuthorizedWarehousekeeper := none
      applicationSubmittedToCustoms := none
      swornDeclarationFiledWithApplication := none
      operatingMode := none
      priorYearActualProductionHl := none
      estimatedOrToDateProductionHl := none
      holdsOriginCertificate := some true
      originStatePermitsSelfCertification := none
      producerSelfCertified := none
      administrativeDocumentReference := some .originCertificateReferenced
    }
    let wineMissingRolling := evalArt342SmallWineRelease {
      isStillWine := some true
      producedByThisProducer := some true
      independentSeparateNoLicence := some true
      isStartupProducer := some false
      wineYear1TotalWineHl := some 800
      wineYear2TotalWineHl := some 800
      wineYear3TotalWineHl := some 800
      rolling12MonthWineHl := none
      isCommercialSale := some true
      buyerIsTaxWarehouse := some true
      movedFromProductionPremisesToWarehouse := some true
    }
    let dieselStdBelowMin := evalArt342CommercialDieselRefund {
      fuelIsMotorDiesel := some true
      vehicleKind := .roadFreight
      exclusiveRoadFreightDesign := some true
      maxAuthorizedGrossWeightTonnes := some ((75 : Rat) / 10)
      euLicensedOperator := some true
      dieselLitres := some 1500
      litresMeasuredAt15C := some true
      standardExcisePer1000LLei := some 1600
      reducedExcisePer1000LLei := none
      directive2003_96MinimumPer1000LLei := some 1650
    }
    roNewWineDecl15.status = .compliant ∧
    roNewWineDecl15.declarationCompliantArt342_15 = .yes ∧
    roNewInterPriorOnly.status = .needsEvidence ∧
    euStillWineParity.status = .compliant ∧
    euStillWineParity.euRecognitionKindArt342_17 = .stillWineStandardDomesticParity ∧
    euStillWineParity.euReducedRateRecognizedArt342_17 = .no ∧
    euInterExcluded17.status = .notCoveredByArt342_17 ∧
    euInterExcluded17.euReducedRateRecognizedArt342_17 = .no ∧
    wineMissingRolling.status = .needsEvidence ∧
    dieselStdBelowMin.status = .standardRateBelowDirectiveMinimum := by
  decide +kernel

theorem art342_prior_year_breach_date_signal_checks :
    let mkCase (cat : Art342SmallProducerCategory) (mv : Art342ProducerMovementKind)
        (priorOpt : Option Bool) (breachOpt : Option Day) :=
      evalArt342SmallProducerStatus {
        category := cat
        asOfDay := ymd 2026 12 29
        legallyAndEconomicallyIndependent := some true
        physicallySeparatePremises := some true
        noLicenceProduction := some true
        producesSingleCategoryOnly := some true
        isStartupYear := some true
        priorYearExceededCeiling := priorOpt
        startupSwornForecastWithinCeiling := some true
        ownRolling12MonthHl := some 90
        wineYear1Hl := none
        wineYear2Hl := none
        wineYear3Hl := none
        cooperatingRolling12MonthHl := 0
        cooperatingWine3YearAvgHl := none
        cooperatingProducerAlsoQualifies := none
        traditionalNonSaleExcludedHl := 0
        firstExcessDay := breachOpt
        movementKind := mv
      }
    let wineRelMissing := mkCase .sparklingWine .releaseForConsumption none (some (ymd 2025 6 30))
    let wineSuspMissing := mkCase .sparklingWine .deliveryUnderExciseSuspension none (some (ymd 2025 6 30))
    let wineRelBarred := mkCase .sparklingWine .releaseForConsumption (some true) (some (ymd 2025 6 30))
    let wineRelClear := mkCase .sparklingWine .releaseForConsumption (some false) (some (ymd 2025 6 30))
    let beerRelMissing := mkCase .beer .releaseForConsumption none (some (ymd 2025 6 30))
    let fermSuspMissing := mkCase .fermentedBeveragesOtherThanBeerAndWine .deliveryUnderExciseSuspension none (some (ymd 2025 6 30))
    let genuineStartup := mkCase .sparklingWine .releaseForConsumption none none
    wineRelMissing.status = .needsEvidence ∧
    wineRelMissing.qualifiesAsSmallIndependentProducer = .yes ∧
    wineRelMissing.reducedRateApplies = .pendingEvidence ∧
    wineSuspMissing.status = .needsEvidence ∧
    wineSuspMissing.qualifiesAsSmallIndependentProducer = .yes ∧
    wineSuspMissing.reducedRateApplies = .pendingEvidence ∧
    wineRelBarred.status = .priorYearCeilingExceeded ∧
    wineRelBarred.reducedRateApplies = .no ∧
    wineRelClear.status = .qualifiesWithReducedRate ∧
    wineRelClear.reducedRateApplies = .yes ∧
    beerRelMissing.status = .needsEvidence ∧
    beerRelMissing.reducedRateApplies = .pendingEvidence ∧
    fermSuspMissing.status = .needsEvidence ∧
    fermSuspMissing.reducedRateApplies = .pendingEvidence ∧
    genuineStartup.status = .qualifiesWithReducedRate ∧
    genuineStartup.reducedRateApplies = .yes := by
  decide +kernel

theorem art342_missing_facts_branches :
    (evalArt342CpiIndexation {
      applicationYear := 2027
      productGroup := .indexedEnergyRows13To18OrOther
      annex1BaseRateLei := 10
      cpiFactor := none
      insCommunicationDay := none
      mfPublicationDay := none
    }).missingFacts = [.inputFact "f_cpi_factor" []] ∧
    (evalArt342CommercialDieselRefund {
      fuelIsMotorDiesel := some true
      vehicleKind := .passengerM2M3RegularOrOccasional
      exclusiveRoadFreightDesign := none
      maxAuthorizedGrossWeightTonnes := none
      euLicensedOperator := none
      dieselLitres := none
      litresMeasuredAt15C := none
      standardExcisePer1000LLei := none
      reducedExcisePer1000LLei := none
      directive2003_96MinimumPer1000LLei := none
    }).missingFacts = [.inputFact "f_eu_licensed_operator" []] := by
  decide +kernel

end RoFiscal.Articles.Art342
