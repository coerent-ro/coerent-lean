-- ABOUTME: Implements Fiscal Code Articles 461 and 462 (Titlul IX — Building Declaration, Acquisition, Disposal, Modification & Tax/Fee Payment Schedules).
-- ABOUTME: Covers Art. 461(1)-(15) decision logic (ownership cutoff, official findings, new builds, 30% non-declaration surcharge intervals, >25% modifications, demolitions, cadastral precedence, financial leasing, building-fee declarations) and Art. 462(1)-(6), (4^1) schedules.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art455_465
import RoFiscal.Articles.Art478
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.TitleIX_X

open RoFiscal.Core

/-!
## Shared Title IX Payment Schedule, Bonificatie & `Art. 461(4)` Surcharge Helpers

Owned by `Art461_462`, kept in `namespace RoFiscal.Articles.TitleIX_X` to preserve exact wire
and catalog fully-qualified names.
-/

def rateMaxBonusTitleIX     : Rat := 10 / 100      -- 10% max local bonificatie (Arts. 462(2), 467(2), 472(2))
def evalSinglePaymentThreshold  : Rat := 50            -- ≤ 50 lei single March 31 payment (Arts. 462(3), 467(3), 472(3))

/-- Exact floor to whole lei (`⌊q⌋`). -/
def floorNonNegLei (q : Rat) : Int :=
  q.floor

/-- `HG 1/2016 pct. 11 lit. n) (v)` whole-leu bonificatie rounding (`B1` & Opus `N1` fix):
    half-up rounds `exact = taxLei * bonifRate` and ONLY rounds down via floor when the half-up
    rounded value exceeds the statutory `10%` cap `taxLei * (10 / 100)` (NOT `taxLei * bonifRate`!).
    Worked examples:
    - `71 lei × 5% = 3.55 -> 4 lei ≤ 7.10 -> payable 71 - 4 = 67 lei`
    - `67 lei × 10% = 6.70 -> 7 > 6.70 (10% cap) -> floor 6 lei -> payable 67 - 6 = 61 lei`. -/
def bonusLei (taxLei : Int) (bonusRate : Rat) : Int :=
  if taxLei ≤ 0 || bonusRate ≤ 0 then 0
  else
    let exact := (taxLei : Rat) * bonusRate
    let halfUp := roundHalfUpLei exact
    let maxCap := (taxLei : Rat) * rateMaxBonusTitleIX
    if maxCap < (halfUp : Rat) then floorNonNegLei exact else halfUp

/-- Single payment due date and RON amount (whole lei for Title IX per `HG 1/2016 pct. 11 lit. n)`). -/
structure Due where
  day : Day
  lei : Rat
deriving DecidableEq, Repr

/-- Payment schedule arithmetic for Title IX local taxes (`Arts. 462, 467, 472`, `HG 1/2016 pct. 11 lit. n)`, `B1` fix):
    - `annual < 0`: `.blocked (.conflict 462 467)`
    - First rounds `annual` to whole lei: `taxLei := roundHalfUpLei annual`
    - Full advance paid on `paidDay ∈ [Jan 1, Mar 31]` with council `bonificatie ∈ [0, 10%]`:
      single March 31 due `taxLei - bonusLei taxLei r` (`67 -> 61`)
    - `paidDay < Jan 1`: `.blocked (.outOfScope fy)`
    - `taxLei ≤ 50`: single March 31 due `taxLei` (`50.40 -> 50 -> single payment`, `Art. 462(3)`)
    - `taxLei > 50`: two whole-leu instalments `(taxLei + 1) / 2` on March 31 and `taxLei / 2` on Sept 30
      (`67 -> 34 + 33`, conserving `first + second = taxLei`).
    `first` and `second` are the two terms as they fall due (`evalTitleIXInstalments`). -/
def titleIXInstalmentSchedule (fiscalYear : Int) (first second : Day) (annual : Rat)
    (fullAdvancePaidDay : Option Day) (bonusRate : Option Rat) : Verdict (List Due) :=
  if annual < 0 then .blocked (.conflict 462 467)
  else
    let taxLei : Int := roundHalfUpLei annual
    let splitDues : List Due :=
      if taxLei ≤ 50 then
        [Due.mk first (taxLei : Rat)]
      else
        let inst1 : Int := (taxLei + 1) / 2
        let inst2 : Int := taxLei / 2
        [Due.mk first (inst1 : Rat), Due.mk second (inst2 : Rat)]
    match fullAdvancePaidDay with
    | some paid =>
        if paid < ymd fiscalYear 1 1 then .blocked (.outOfScope fiscalYear.toNat)
        else if paid ≤ first then
          Core.Verdict.bind (requireInBand 4622 0 rateMaxBonusTitleIX bonusRate) fun r =>
            let bonif : Int := bonusLei taxLei r
            .value [Due.mk first ((taxLei - bonif : Int) : Rat)]
        else
          .value splitDues
    | none =>
        .value splitDues

/-- The payment terms of `Arts. 462, 467, 472` for a tax of fiscal year `fiscalYear`: 31 March and 30 September, each
    moved to the next working day when it falls on a day that is not one (CPF `Art. 75`, CPC `Art. 181(2)`). -/
def evalTitleIXInstalments (fiscalYear : Int) (annual : Rat)
    (fullAdvancePaidDay : Option Day) (bonusRate : Option Rat) : Verdict (List Due) :=
  if fiscalYear < instalmentsFirstCoveredYear then .blocked (.beforeCoverage (ymd instalmentsFirstCoveredYear 1 1))
  else
    Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd fiscalYear 3 31)) fun first =>
      Core.Verdict.bind (RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd fiscalYear 9 30)) fun second =>
        titleIXInstalmentSchedule fiscalYear first second annual fullAdvancePaidDay bonusRate

/-- Historical Art. 461(4) charged 30% per six-month interval or fraction.
    OUG 52/2026 Art. I pt. 7 and XV(1) retain the declaration duty but remove this
    surcharge. The input is the applicable version day, not the date of payment. -/
def evalArt461NonDeclarationSurcharge (lawDay : Day) (baseTax : Rat) (sixMonthPeriods : Nat) : Rat :=
  if lawDay < ymd 2026 12 11 then baseTax * (1 + (sixMonthPeriods : Rat) * (30 / 100))
  else baseTax

/-- Helper: `floorNonNegLei q` is non-negative and never exceeds `q` for `q ≥ 0`. -/
theorem floorNonNegLei_bounds (q : Rat) (hq : 0 ≤ q) :
    0 ≤ floorNonNegLei q ∧ (floorNonNegLei q : Rat) ≤ q :=
  ⟨Rat.le_floor_iff.mpr hq, Rat.floor_le q⟩

/-- **U04a (`HG 1/2016 pct. 11 lit. n) (v)`, Opus `N1`)**: for any `taxLei ≥ 0` and statutory council rate
    `r ∈ [0, 10%]`, `bonusLei` is ALWAYS non-negative and NEVER exceeds the statutory `10%` cap
    `taxLei * (10 / 100)`! -/
theorem bonusLei_bounds (taxLei : Int) (r : Rat)
    (ht : 0 ≤ taxLei) (hr : 0 ≤ r) (hr10 : r ≤ rateMaxBonusTitleIX) :
    0 ≤ bonusLei taxLei r ∧ (bonusLei taxLei r : Rat) ≤ (taxLei : Rat) * rateMaxBonusTitleIX := by
  unfold bonusLei
  have ht' : (0 : Rat) ≤ (taxLei : Rat) := by exact_mod_cast ht
  have h10 : (0 : Rat) ≤ rateMaxBonusTitleIX := Rat.le_trans hr hr10
  by_cases hc : taxLei ≤ 0 || r ≤ 0
  · simp [hc]
    exact Rat.mul_nonneg ht' h10
  · simp [hc]
    have hexact : 0 ≤ (taxLei : Rat) * r := Rat.mul_nonneg ht' hr
    have hcap : (taxLei : Rat) * r ≤ (taxLei : Rat) * rateMaxBonusTitleIX := by
      rw [Rat.mul_comm _ r, Rat.mul_comm _ rateMaxBonusTitleIX]
      exact Rat.mul_le_mul_of_nonneg_right hr10 ht'
    split
    · have hfl := floorNonNegLei_bounds ((taxLei : Rat) * r) hexact
      exact ⟨hfl.1, Rat.le_trans hfl.2 hcap⟩
    · next hnot =>
      exact ⟨roundHalfUpLei_nonneg _ hexact, Rat.not_lt.mp hnot⟩

/-- **U04 (`Arts. 462, 467, 472`, `HG 1/2016 pct. 11 lit. n) (v)`, `B1` & Opus `N1` fix)**: Whole-leu payment schedule conservation:
    - Without advance bonificatie, the sum of whole-leu instalments ALWAYS equals `roundHalfUpLei annual`
      (both for `≤ 50 lei` single payment and `> 50 lei` `(n+1)/2 + n/2` split!).
    - With advance bonificatie `r ∈ [0, 10%]`, single March 31 payment equals `taxLei - bonusLei taxLei r`,
      where `0 ≤ bonusLei taxLei r ≤ taxLei * 10%`! -/
theorem titleIX_instalments_sum_conservation :
    (∀ (fy : Int) (first second : Day) (annual : Rat), 0 ≤ annual →
      ∃ dues, titleIXInstalmentSchedule fy first second annual none none = .value dues ∧
        (dues.foldl (fun acc d => acc + d.lei) 0) = (roundHalfUpLei annual : Rat)) ∧
    (∀ (fy : Int) (first second : Day) (annual r : Rat) (paid : Day),
      0 ≤ annual → ymd fy 1 1 ≤ paid → paid ≤ first →
      0 ≤ r → r ≤ rateMaxBonusTitleIX →
      let taxLei := roundHalfUpLei annual
      let bonif := bonusLei taxLei r
      titleIXInstalmentSchedule fy first second annual (some paid) (some r) =
        .value [Due.mk first ((taxLei - bonif : Int) : Rat)] ∧
      0 ≤ bonif ∧ (bonif : Rat) ≤ (taxLei : Rat) * rateMaxBonusTitleIX) := by
  constructor
  · intro fy first second annual h0
    have hnt : ¬(annual < 0) := Rat.not_lt.mpr h0
    have htax0 : 0 ≤ roundHalfUpLei annual := roundHalfUpLei_nonneg annual h0
    unfold titleIXInstalmentSchedule
    by_cases h50 : roundHalfUpLei annual ≤ 50
    · refine ⟨[Due.mk first (roundHalfUpLei annual : Rat)], ?_, by simp; grind⟩
      simp [hnt, h50]
    · refine ⟨[Due.mk first (((roundHalfUpLei annual + 1) / 2 : Int) : Rat),
               Due.mk second ((roundHalfUpLei annual / 2 : Int) : Rat)], ?_, ?_⟩
      · simp [hnt, h50]
      · simp
        have hsplit : (roundHalfUpLei annual + 1) / 2 + roundHalfUpLei annual / 2 =
            roundHalfUpLei annual := by omega
        have hcast : (((roundHalfUpLei annual + 1) / 2 : Int) : Rat) +
            ((roundHalfUpLei annual / 2 : Int) : Rat) =
            (((roundHalfUpLei annual + 1) / 2 + roundHalfUpLei annual / 2 : Int) : Rat) := by
          grind
        rw [Rat.zero_add, hcast, hsplit]
  · intro fy first second annual r paid h0 hp1 hp2 hr0 hr10
    have hnt : ¬(annual < 0) := Rat.not_lt.mpr h0
    have hnp1 : ¬(paid < ymd fy 1 1) := Int.not_lt.mpr hp1
    have hnr0 : ¬(r < 0) := Rat.not_lt.mpr hr0
    have hnr10 : ¬(rateMaxBonusTitleIX < r) := Rat.not_lt.mpr hr10
    have htax0 : 0 ≤ roundHalfUpLei annual := roundHalfUpLei_nonneg annual h0
    have hbon := bonusLei_bounds (roundHalfUpLei annual) r htax0 hr0 hr10
    refine ⟨?_, hbon.1, hbon.2⟩
    unfold titleIXInstalmentSchedule Core.Verdict.bind requireInBand
    simp [hnt, hnp1, hp2, hnr0, hnr10]

end RoFiscal.Articles.TitleIX_X

namespace RoFiscal.Articles.Art461_462

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Articles.Art478 (BucharestSector)
open RoFiscal.Procedure.CpfBridge (civilFromDays addMonthsToDay evalNextWorkingDayVerdict freeDaysDeadline)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — All 30 Paragraphs of Arts. 461 & 462)
-/

private def art461_462SourcePins : List Cite := [
  { art := 46100, para :=  100, textSha := 0x714d64eb266964a5a920b5b64e5b936419b3f0a1d0fb2d15fb40accbebf94cd3 }, -- Art. 461(1)
  { art := 46100, para :=  101, textSha := 0xad8e11800e6f63e35427c83ab46a26181a6d433ed637eb3da971567da529c1e5 }, -- Art. 461(1^1)
  { art := 46100, para :=  200, textSha := 0x1ccc940a6eb2effd81ed4a2ee6215f06a4dbf6be663190f8303dbffcb0f81d07 }, -- Art. 461(2)
  { art := 46100, para :=  300, textSha := 0x86d78bf6d8518eb98e1f2f324e473f8fd009ab28ffa8fd4ec045366b3ba9f97c }, -- Art. 461(3)
  { art := 46100, para :=  400, textSha := 0x819e0595ff45e1648b27acbdc38f7b40798071875ec99bb00a286e8277dccc36 }, -- Art. 461(4)
  { art := 46100, para :=  500, textSha := 0xf237b31ab2a73fc12465f01f878b8ae2340fda7f691e8124ef0eb1b34494c476 }, -- Art. 461(5)
  { art := 46100, para :=  600, textSha := 0x8c7d5e7a22dee541f2f60ef15f0a456ebe79e538190c19d8d8717a56eaa59eda }, -- Art. 461(6)
  { art := 46100, para :=  700, textSha := 0x47ad3bf95c06ee6bf76a087d6952b08f1356000da3e718c76259ed352c27795f }, -- Art. 461(7)
  { art := 46100, para :=  800, textSha := 0xe65b68b5f6f546e9a47aae91d570fc4247447ea74310393a5227a0ce1bfe18a5 }, -- Art. 461(8)
  { art := 46100, para :=  900, textSha := 0x5711552ae85d599e5ca981e0b32e612364193cc6cb2d373c8e3324db7d9fbf3a }, -- Art. 461(9)
  { art := 46100, para :=  901, textSha := 0x66a4714be6bbc6c81c7a6645a21aad8ac4fcc66fce309ba550f961af6df0bae5 }, -- Art. 461(9^1)
  { art := 46100, para :=  902, textSha := 0x894fc7c64a70b462d77964115dc179f23d6921834150c5a8e198f47e74c5df88 }, -- Art. 461(9^2)
  { art := 46100, para :=  903, textSha := 0x58e4cf234887ad05a19fc474f63707cb9f23753d7decbb6368ca1cdf89284f09 }, -- Art. 461(9^3)
  { art := 46100, para :=  904, textSha := 0x527b59f3f6c56c3e8af9c308601e1b18136d6e77e786d098094437dedaa09893 }, -- Art. 461(9^4)
  { art := 46100, para :=  905, textSha := 0xb5fb03292471091dd04cdbaf4ce5a1a90134d46db87124e38916792a0fc5dd6a }, -- Art. 461(9^5)
  { art := 46100, para := 1000, textSha := 0x095b917b3919f41fdad916db7a6e4245f4574bec277009b3b39a64def4572236 }, -- Art. 461(10)
  { art := 46100, para := 1100, textSha := 0xd1ccae4d7b00fabeab73ed795a88596433661701b0ec521639795b214182315f }, -- Art. 461(11)
  { art := 46100, para := 1200, textSha := 0x489b07d6aab01233beb7ab67447c598e946d2a95f4f3ea32c99e813d1cf37beb }, -- Art. 461(12)
  { art := 46100, para := 1201, textSha := 0xa83fabe448a807d26ac77063d872e575670ced880df862f21473352a11473428 }, -- Art. 461(12^1)
  { art := 46100, para := 1300, textSha := 0xa555571734adf60a468110fb510d9b4183022492f2434f812efd5c60699ad9a1 }, -- Art. 461(13)
  { art := 46100, para := 1400, textSha := 0x947bc238cb658dc4452341b4eb44287457fc8fc5156cb3f66905bb66803b1b29 }, -- Art. 461(14)
  { art := 46100, para := 1500, textSha := 0x5f68e1afd060f0bd69fc15e04f225e998b0e38152cd9c3a28e21abd94a4a308a }, -- Art. 461(15)
  { art := 46100, para := 1600, textSha := 0x5857028204ce52ac21d0ea568b8760be16070665807bfe79bcdd8717013f92bb }, -- Art. 461(16)
  { art := 46200, para :=  100, textSha := 0x1e505ad7bc1457c5f4e98f7cc6ab5d5fefe96ee39346dd331b1d2385611fc76d }, -- Art. 462(1)
  { art := 46200, para :=  200, textSha := 0x3c176f794eeada90ebe17a76baa03b3496d07f585c6e85e3277f8a09de195f13 }, -- Art. 462(2)
  { art := 46200, para :=  300, textSha := 0x6e2fa3a3573f52f83068ed617cfe73689c434d9e08bdeb8d034c3f584dce91b5 }, -- Art. 462(3)
  { art := 46200, para :=  400, textSha := 0x5aa1eebee2a323e71100a5a30aacfb608acabf761726e4f0f81ef5c9fb5312a6 }, -- Art. 462(4)
  { art := 46200, para :=  401, textSha := 0xea5fc48dfc5950c18c97c4faff66f2da5b286f868527c85da6f581186971047d }, -- Art. 462(4^1)
  { art := 46200, para :=  500, textSha := 0x1ff7e9d736f5323a0064b2dc8f91f08b7ce61780933657f6f5fbf1d12731453f }, -- Art. 462(5)
  { art := 46200, para :=  600, textSha := 0x324b93197c4b5dcb827cdf43d1a4378255866d61da66f05e723d796fdbf28404 }  -- Art. 462(6)
]

theorem art461_462_source_pins_verified :
    art461_462SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-!
## 2. Shared Calendar, Territory, Authority & Duration Helpers (`Art. 455(3)`, `Art. 461`, `Art. 462`)
-/

/-- Number of calendar days in year `y` (`366` in leap years, `365` otherwise). -/
private def daysInYear (y : Int) : Nat :=
  if isLeapYear y then 366 else 365

/-- Ceiling of a strictly positive rational to a natural number (rounding fractional hours up to whole hours). -/
private def ceilPosRat (q : Rat) : Nat :=
  ((q.num + (q.den : Int) - 1) / (q.den : Int)).toNat

/-- Exact administrative-territorial unit or Bucharest sector where the building is located
    (`Art. 455(3)`, `Art. 461(2),(6),(7),(10)–(13)`, `Art. 462(2),(4)`). -/
inductive BuildingTerritory where
  | commune (uatId : Nat)
  | town (uatId : Nat)
  | municipality (uatId : Nat)
  | bucharestSector (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Competent local tax authority where building fiscal declarations are filed (`Art. 461`). -/
inductive BuildingLocalTaxAuthority where
  | communeTaxOffice (uatId : Nat)
  | townTaxOffice (uatId : Nat)
  | municipalityTaxOffice (uatId : Nat)
  | bucharestSectorTaxOffice (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Destination local budget for building tax or building fee (`Art. 455(3)`, `Art. 462`). -/
inductive BuildingBudgetDestination where
  | communeLocalBudget (uatId : Nat)
  | townLocalBudget (uatId : Nat)
  | municipalityLocalBudget (uatId : Nat)
  | bucharestSectorLocalBudget (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Competent deliberative authority for the up-to-10% advance payment bonificatie (`Art. 462(2)`). -/
inductive BuildingBonusAuthority where
  | localCouncil
  | bucharestGeneralCouncil
deriving DecidableEq, Repr

/-- Deliberative authority that enacted a supplied bonificatie resolution (allows validating Bucharest CGMB exclusivity). -/
inductive BuildingBonusEnactingAuthority where
  | localCouncil
  | bucharestGeneralCouncil
  | bucharestSectorCouncil
deriving DecidableEq, Repr

/-- Taxpayer category under `Art. 462(2)–(3)`. -/
inductive BuildingTaxpayerCategory where
  | naturalPerson
  | legalPerson
deriving DecidableEq, Repr

/-- Type of contractual right over a state or UAT public/private-domain building (`Art. 455(2)`, `Art. 461(11)–(12^1)`, `Art. 462(4^1)–(6)`). -/
inductive BuildingFeeContractKind where
  | concession
  | lease
  | administration
  | useRight
deriving DecidableEq, Repr

/-- Exact duration classification relative to the statutory thresholds of `Art. 461(11), (12), (12^1)`
    and `Art. 462(4^1), (5), (6)`. -/
inductive Art461_462ContractDurationClass where
  | shorterThanOneMonth
  | exactlyOneMonth
  | overOneMonthUpToOneYear
  | overOneYear
deriving DecidableEq, Repr

private def routeBuildingTaxOffice : BuildingTerritory → BuildingLocalTaxAuthority
  | .commune u => .communeTaxOffice u
  | .town u => .townTaxOffice u
  | .municipality u => .municipalityTaxOffice u
  | .bucharestSector s => .bucharestSectorTaxOffice s

private def routeBuildingBudget : BuildingTerritory → BuildingBudgetDestination
  | .commune u => .communeLocalBudget u
  | .town u => .townLocalBudget u
  | .municipality u => .municipalityLocalBudget u
  | .bucharestSector s => .bucharestSectorLocalBudget s

private def routeBuildingBonusAuthority : BuildingTerritory → BuildingBonusAuthority
  | .bucharestSector _ => .bucharestGeneralCouncil
  | _ => .localCouncil

private def bonusEnactingMatches (auth : BuildingBonusAuthority)
    (enacting : BuildingBonusEnactingAuthority) : Bool :=
  match auth, enacting with
  | .localCouncil, .localCouncil => true
  | .bucharestGeneralCouncil, .bucharestGeneralCouncil => true
  | _, _ => false

/-- Classify inclusive contract interval `[startDay, endDay]` against exact Romanian calendar month
    and calendar year boundaries (`Codul civil Art. 2552`). -/
private def evalBuildingContractDuration (conflictA conflictB : Nat) (startDay endDay : Day) :
    Verdict Art461_462ContractDurationClass :=
  if endDay < startDay then
    .blocked (.conflict conflictA conflictB)
  else
    let (sy, sm, sd) := civilFromDays startDay
    let (nmY, nmM) := if sm == 12 then (sy + 1, 1) else (sy, sm + 1)
    let nmDays := daysInMonth nmY nmM
    let oneMonthEnd : Day :=
      if sd > nmDays then ymd nmY nmM nmDays
      else ymd nmY nmM sd - 1
    let nyDays := daysInMonth (sy + 1) sm
    let oneYearEnd : Day :=
      if sd > nyDays then ymd (sy + 1) sm nyDays
      else ymd (sy + 1) sm sd - 1
    if endDay < oneMonthEnd then .value .shorterThanOneMonth
    else if endDay == oneMonthEnd then .value .exactlyOneMonth
    else if endDay ≤ oneYearEnd then .value .overOneMonthUpToOneYear
    else .value .overOneYear

private def activeDaysInMonth (fiscalYear : Int) (m : Nat) (cStart cEnd : Day) : Nat :=
  let mStart : Day := ymd fiscalYear m 1
  let mEnd : Day := ymd fiscalYear m (daysInMonth fiscalYear m)
  if cEnd < mStart || mEnd < cStart then 0
  else
    let effStart : Day := if cStart < mStart then mStart else cStart
    let effEnd : Day := if mEnd < cEnd then mEnd else cEnd
    (effEnd - effStart + 1).toNat

private def statutory25thFollowingMonth (y : Int) (m : Nat) : Day :=
  if m < 12 then ymd y (m + 1) 25
  else ymd (y + 1) 1 25

private def allTwelveMonths : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- Count exact 6-month delay intervals (or fractions) strictly after `dueDay` up to `refDay`
    (`Art. 461(4)`, `Codul civil Art. 2552` calendar months via `CpfBridge.addMonthsToDay`).
    Returns `0` when `refDay ≤ dueDay`, and the smallest `k ≥ 1` such that `refDay ≤ addMonthsToDay dueDay (6 * k)`. -/
private def countSixMonthIntervalsAux : Nat → Day → Day → Nat → Nat
  | 0, _, _, k => k
  | fuel + 1, dueDay, refDay, k =>
      if refDay ≤ addMonthsToDay dueDay (6 * k) then k
      else countSixMonthIntervalsAux fuel dueDay refDay (k + 1)

private def countSixMonthDelayIntervals (dueDay refDay : Day) : Nat :=
  if refDay ≤ dueDay then 0
  else
    let fuel : Nat := ((refDay - dueDay).toNat / 180) + 2
    countSixMonthIntervalsAux fuel dueDay refDay 1

/-!
## 3. Annual Building Tax Liability, Official Findings, Leasing, Changes & Cadastral Area
   (`Art. 461(1), (1^1), (5), (8), (9), (10)(a)–(b)`)
-/

/-- Party owing annual building tax (`impozitul pe clădiri`) for the assessed fiscal year. -/
inductive Art461LiableParty where
  | noneNotLiableForFiscalYear
  | ownerOnDec31PriorYear
  | priorDec31SellerDespiteInYearTransfer
  | ownerUnderOfficialFindingArt461_1_1
  | financialLeasingLessee
  | financialLeasingLessor
deriving DecidableEq, Repr

/-- Scenario evaluated for annual building tax liability and effective date under `Art. 461(1), (1^1), (5), (8), (9), (10)`. -/
inductive Art461LiabilityScenario where
  /-- `Art. 461(1)` & `(5)`: ownership on 31 Dec of `fiscalYear - 1`, optionally with an in-year transfer during `fiscalYear`. -/
  | ordinaryOwnership
      (ownedInterval : Option Window)
      (inYearTransferDay : Option Day)
  /-- `Art. 461(1^1)(a)`: building erected with unexpired permit, completion/use found by empowered executive authority by 31 Dec inclusive of prior year, even without reception protocol. -/
  | officialFindingWithUnexpiredPermitArt461_1_1_a
      (permitUnexpiredAtFinding : Option Bool)
      (foundByEmpoweredExecutiveAuthority : Option Bool)
      (completionOrUseFound : Option Bool)
      (findingDay : Day)
      (finalReceptionProtocolExists : Bool)
  /-- `Art. 461(1^1)(b)`: building erected without building permit, full or partial erection/use found by urbanism department or mayor-designated person by 31 Dec inclusive of prior year. -/
  | officialFindingWithoutPermitArt461_1_1_b
      (foundByUrbanismOrMayorDesignee : Option Bool)
      (fullOrPartialErectionOrUseFound : Option Bool)
      (findingDay : Day)
  /-- `Art. 461(10)(a)–(b)`: financial leasing — lessee owes from 1 Jan after contract conclusion; lessor owes from 1 Jan after handover/repossession protocol. -/
  | financialLeasingArt461_10
      (contractConcludedDay : Day)
      (handoverBackToLessorDay : Option Day)
  /-- `Art. 461(8)`: locality rank/zone change or other tax-modifying event occurring during a year takes effect on 1 Jan of the following year. -/
  | rankZoneOrOtherEventChangeArt461_8
      (eventDay : Day)
  /-- `Art. 461(9)`: difference between deed area and real measured area under Law 7/1996 cadastral works (cadastral area prevails from 1 Jan following OCPI registration). -/
  | cadastralAreaDiscrepancyArt461_9
      (deedAreaSqm : Rat)
      (cadastralMeasuredAreaSqm : Rat)
      (law7_1996Compliant : Option Bool)
      (ocpiRegistrationDay : Option Day)
deriving DecidableEq, Repr

/-- Certified result for `Art. 461(1), (1^1), (5), (8), (9), (10)(a)–(b)`. -/
structure Art461OwnershipLiabilityResult where
  fiscalYear : Nat
  targetBudget : BuildingBudgetDestination
  liableInFiscalYear : Bool
  liableParty : Art461LiableParty
  effectiveTaxStartOrChangeDay : Option Day
  newSituationAppliesInFiscalYear : Bool
  cadastralAreaPrevails : Bool
  effectiveTaxableAreaSqm : Option Rat
  requiredFiscalAgriculturalLandBookUpdates : Bool
deriving DecidableEq, Repr

/-- The transfer day is the acquisition or the disposal of the stated ownership period. The recorded end
    may be the transfer day itself or the day after it. -/
private def transferMatchesOwnership (w : Window) (tDay : Day) : Bool :=
  tDay == w.first ||
    match w.stop with
    | none => decide (w.first < tDay)
    | some stopDay => decide (tDay ≤ stopDay && stopDay ≤ tDay + 1)

/-- The first fiscal year of `Art. 461(1^1)`: the paragraph was introduced by OUG 7/2026, in force from
    25 February 2026. -/
def officialFindingFirstCoveredYear : Nat := 2026

/-- `Art. 461(1^1)` liability once the finding facts are settled. A fiscal year before
    `officialFindingFirstCoveredYear` is before coverage. Facts outside the paragraph, or a
    finding after 31 December of the prior year, do not prove that no tax is owed: ordinary ownership under
    `Art. 461(1)–(3)` and, for buildings without a permit, `HG 1/2016 Titlul IX pct. 55(2)` (tax from
    1 January after erection) remain to be checked. -/
private def officialFindingLiability (fiscalYear : Nat) (budget : BuildingBudgetDestination)
    (conditions : List (Option Bool × FactKey)) (findingDay : Day) : Verdict Art461OwnershipLiabilityResult :=
  if fiscalYear < officialFindingFirstCoveredYear then
    .blocked (.beforeCoverage (ymd officialFindingFirstCoveredYear 1 1))
  else if conditions.any (fun p => p.1 == some false) then
    .blocked (.disputed 461102)
  else
    let missing : List FactKey := conditions.filterMap (fun p => if p.1.isNone then some p.2 else none)
    if !missing.isEmpty then
      .blocked (.missing missing)
    else if findingDay ≤ ymd ((fiscalYear : Int) - 1) 12 31 then
      let (fY, _, _) := civilFromDays findingDay
      .value ⟨fiscalYear, budget, true, .ownerUnderOfficialFindingArt461_1_1, some (ymd (fY + 1) 1 1),
        true, false, none, false⟩
    else
      .blocked (.disputed 461102)

/-- Determine annual building tax liability, liable party, effective 1 January date, and cadastral area precedence
    for `fiscalYear` (`2025–2032`) under `Art. 461(1), (1^1), (5), (8), (9), (10)(a)–(b)`. -/
def evalArt461OwnershipAndEventLiability
    (fiscalYear : Nat)
    (territory : BuildingTerritory)
    (scenario : Art461LiabilityScenario) : Verdict Art461OwnershipLiabilityResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else
    let fy : Int := (fiscalYear : Int)
    let budget := routeBuildingBudget territory
    let dec31Prior : Day := ymd (fy - 1) 12 31
    let dec31Curr : Day := ymd fy 12 31
    let jan1Curr : Day := ymd fy 1 1
    let jan1Next : Day := ymd (fy + 1) 1 1
    match scenario with
    | .ordinaryOwnership ownedOpt transferOpt =>
        match ownedOpt with
        | none => .blocked (.missing [FactKey.inputFact "scenario_ordinary_ownership_owned_interval_first_date" []])
        | some w =>
            if !w.wellFormed then
              .blocked (.conflict 461011 461011)
            else
              let ownedPriorDec31 := w.contains dec31Prior
              -- A transfer inside an ownership period with no recorded end is the disposal that ends it.
              let ownedCurrDec31 := w.contains dec31Curr &&
                (w.stop.isSome || transferOpt.all fun tDay => tDay == w.first)
              match transferOpt with
              | none =>
                  if ownedPriorDec31 then
                    .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some jan1Curr, true, false, none, false⟩
                  else
                    .value ⟨fiscalYear, budget, false, .noneNotLiableForFiscalYear,
                      (if ownedCurrDec31 then some jan1Next else none), false, false, none, false⟩
              | some tDay =>
                  if tDay < jan1Curr || dec31Curr < tDay then
                    .blocked (.conflict 46105 46105)
                  else if !transferMatchesOwnership w tDay then
                    .blocked (.conflict 46105 46101)
                  else if ownedPriorDec31 then
                    .value ⟨fiscalYear, budget, true, .priorDec31SellerDespiteInYearTransfer,
                      some jan1Curr, true, false, none, false⟩
                  else
                    .value ⟨fiscalYear, budget, false, .noneNotLiableForFiscalYear,
                      (if ownedCurrDec31 then some jan1Next else none), false, false, none, false⟩
    | .officialFindingWithUnexpiredPermitArt461_1_1_a permitUnexp empowered foundComp findingDay _ =>
        officialFindingLiability fiscalYear budget
          [(permitUnexp, FactKey.inputFact "scenario_official_finding_with_unexpired_permit_art461_1_1_a_permit_unexpired_at_finding" []),
           (empowered, FactKey.inputFact "scenario_official_finding_with_unexpired_permit_art461_1_1_a_found_by_empowered_executive_authority" []),
           (foundComp, FactKey.inputFact "scenario_official_finding_with_unexpired_permit_art461_1_1_a_completion_or_use_found" [])]
          findingDay
    | .officialFindingWithoutPermitArt461_1_1_b authFound erectionFound findingDay =>
        officialFindingLiability fiscalYear budget
          [(authFound, FactKey.inputFact "scenario_official_finding_without_permit_art461_1_1_b_found_by_urbanism_or_mayor_designee" []),
           (erectionFound, FactKey.inputFact "scenario_official_finding_without_permit_art461_1_1_b_full_or_partial_erection_or_use_found" [])]
          findingDay
    | .financialLeasingArt461_10 contractDay handoverOpt =>
        let (cY, _, _) := civilFromDays contractDay
        let lesseeStartY : Int := cY + 1
        -- Until the lessee's liability starts, `Art. 461(1)` still governs: the 31 December owner owes the year,
        -- who may be the seller from whom the lessor bought the building for the lease.
        match handoverOpt with
        | some hDay =>
            if hDay < contractDay then
              .blocked (.conflict 46110 46110)
            else
              let (hY, _, _) := civilFromDays hDay
              let lessorResumeY : Int := hY + 1
              if fy < lesseeStartY then
                .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some (ymd lesseeStartY 1 1), false, false, none, false⟩
              else if fy < lessorResumeY then
                .value ⟨fiscalYear, budget, true, .financialLeasingLessee, some (ymd lesseeStartY 1 1), true, false, none, false⟩
              else
                .value ⟨fiscalYear, budget, true, .financialLeasingLessor, some (ymd lessorResumeY 1 1), true, false, none, false⟩
        | none =>
            if fy ≥ lesseeStartY then
              .value ⟨fiscalYear, budget, true, .financialLeasingLessee, some (ymd lesseeStartY 1 1), true, false, none, false⟩
            else
              .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some (ymd lesseeStartY 1 1), false, false, none, false⟩
    | .rankZoneOrOtherEventChangeArt461_8 eventDay =>
        let (eY, _, _) := civilFromDays eventDay
        let effDay := ymd (eY + 1) 1 1
        let applies := decide (fy ≥ eY + 1)
        .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some effDay, applies, false, none, false⟩
    | .cadastralAreaDiscrepancyArt461_9 deedArea cadArea law7Opt ocpiDayOpt =>
        if deedArea ≤ 0 || cadArea ≤ 0 then
          .blocked (.conflict 46109 46109)
        else
          match law7Opt with
          | none => .blocked (.missing [FactKey.inputFact "scenario_cadastral_area_discrepancy_art461_9_law7_1996_compliant" []])
          | some false =>
              .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, none, false, false, some deedArea, false⟩
          | some true =>
              match ocpiDayOpt with
              | none => .blocked (.missing [FactKey.inputFact "scenario_cadastral_area_discrepancy_art461_9_ocpi_registration_date" []])
              | some regDay =>
                  let (rY, _, _) := civilFromDays regDay
                  let effDay := ymd (rY + 1) 1 1
                  let applies := decide (fy ≥ rY + 1)
                  let areaNow := if applies then cadArea else deedArea
                  .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some effDay, applies, true, some areaNow, true⟩

/-!
## 4. New-Build Acquisition Date, 30-Day Declarations, >25% Changes, Demolitions & 30% Surcharge
   (`Art. 461(2), (3), (4), (6), (7), (10)(c), (14), (15)`)
-/

/-- Optional check for `Art. 461(4)` late/non-declaration 6-month delay intervals and 30% surcharge
    (introduced by OUG 7/2026 from `2026-02-25`; removed by OUG 52/2026 from `2026-12-11` while keeping the
    declaration duty). -/
structure Art461NonDeclarationCheck where
  lawDay : Day
  filedOrAssessedDay : Day
  initialAnnualTaxLei : Rat
deriving DecidableEq, Repr

/-- Certified `Art. 461(4)` late-declaration surcharge outcome. -/
structure Art461NonDeclarationResult where
  sixMonthDelayIntervals : Nat
  surchargeAppliesUnderLawDay : Bool
  surchargeRatePct : Rat
  surchargeAmountExactLei : Rat
  totalTaxWithSurchargeExactLei : Rat
  totalTaxWithSurchargeRoundedLei : Int
deriving DecidableEq, Repr

/-- Building tax declaration event under `Art. 461(2), (3), (6), (7), (10)(c)`. -/
inductive Art461DeclarationEvent where
  /-- `Art. 461(2)` & `HG pct. 57(a)-(c)`: building acquired via inter vivos deed, final court judgment, or fiducia contract. -/
  | acquisitionByDeedJudgmentOrFiducie (acquisitionDay : Day)
  /-- `Art. 461(3)(a)`: new building completed integrally BEFORE building permit expiry. -/
  | newBuildCompletedBeforePermitExpiryArt461_3_a
      (permitExpiryDay : Day)
      (actualCompletionDay : Day)
      (receptionProtocolDay : Option Day)
  /-- `Art. 461(3)(b)`: new building completed integrally ON building permit expiry date. -/
  | newBuildCompletedOnPermitExpiryArt461_3_b (permitExpiryDay : Day)
  /-- `Art. 461(3)(c)`: unfinished new building where building permit expired without extension request or impossibility notice. -/
  | newBuildUnfinishedPermitExpiredArt461_3_c
      (permitExpiryDay : Day)
      (extensionRequested : Option Bool)
      (impossibilityNotified : Option Bool)
      (hasBasicWalls : Option Bool)
      (hasBasicRoof : Option Bool)
      (grossBuiltAreaWithWallsAndRoofSqm : Rat)
      (executedInSelfConstruction : Bool)
  /-- `Art. 461(6)`: extension, improvement, partial demolition, or other modification to an existing building. -/
  | buildingModificationArt461_6
      (isNonresidential : Bool)
      (modificationDay : Day)
      (priorTaxableValueLei : Rat)
      (newTaxableValueLei : Rat)
  /-- `Art. 461(7)`: complete demolition or destruction of a building (with or without demolition permit). -/
  | buildingDemolitionArt461_7
      (demolitionDay : Day)
      (hasDemolitionPermit : Bool)
  /-- `Art. 461(10)(c)`: completion or rescission/handover of a financial leasing contract (both lessor and lessee must file). -/
  | financialLeasingEndOrHandoverArt461_10_c (eventDay : Day)
deriving DecidableEq, Repr

/-- Status explaining why a declaration is or is not triggered under `Art. 461(2)–(7), (10)(c)`. -/
inductive Art461DeclarationStatus where
  | declarationRequiredWithin30Days
  | notTriggeredPermitExtendedOrNotifiedArt461_3_c
  | notTriggeredMissingWallsOrRoofArt461_3_c
  | notTriggeredNonresidentialChangeUpTo25PctOrResidentialArt461_6
deriving DecidableEq, Repr

/-- Certified building tax declaration, acquisition date, 30-day deadline, and `Art. 461(4)` surcharge result. -/
structure Art461DeclarationResult where
  status : Art461DeclarationStatus
  filingOffice : BuildingLocalTaxAuthority
  declarationRequired : Bool
  bothLessorAndLesseeMustDeclare : Bool
  triggerOrAcquisitionDay : Option Day
  cappedAt15DaysAfterCompletion : Bool
  statutory30DayUnrolledDay : Option Day
  effectiveDeclarationDeadlineDay : Option Day
  taxStartOrChangeDay : Option Day
  taxCessationDay : Option Day
  taxableUnfinishedAreaSqm : Option Rat
  partialReceptionProtocolRequired : Bool
  selfConstructionExecutiveNoticeRequired : Bool
  supportingDocumentCopyRequired : Bool
  ocpiRegistrationRequiredForDeclaration : Bool
  declarationWaivedByExemptionOrReduction : Bool
  declarationAppliesWithoutOrBreachingPermit : Bool
  nonDeclarationSurcharge : Option Art461NonDeclarationResult
deriving DecidableEq, Repr

private def evalNonDeclarationOutcome (dueDay : Day) (chk : Art461NonDeclarationCheck) :
    Verdict Art461NonDeclarationResult :=
  if chk.initialAnnualTaxLei < 0 then
    .blocked (.conflict 46104 46104)
  else
    let intervals : Nat := countSixMonthDelayIntervals dueDay chk.filedOrAssessedDay
    let introduced : Day := ymd 2026 2 25
    if intervals > 0 && chk.lawDay < ymd 2026 12 11 &&
        (chk.lawDay < introduced || chk.filedOrAssessedDay < introduced) then
      .blocked (.missing [.historicalText 46100 400])
    else
    let totalExact : Rat := RoFiscal.Articles.TitleIX_X.evalArt461NonDeclarationSurcharge chk.lawDay chk.initialAnnualTaxLei intervals
    let surchExact : Rat := totalExact - chk.initialAnnualTaxLei
    let surchApplies : Bool := decide (chk.lawDay < ymd 2026 12 11 && intervals > 0)
    let ratePct : Rat := if surchApplies then (intervals : Rat) * 30 else 0
    .value ⟨intervals, surchApplies, ratePct, surchExact, totalExact, RoFiscal.Articles.TitleIX_X.roundHalfUpLei totalExact⟩

/-- Evaluate `Art. 461(2), (3), (4), (6), (7), (10)(c), (14), (15)` building acquisition date,
    30-free-day declaration deadline (rolled via `CPF Art. 75` 2025–2032 calendar), next-year
    1 January commencement/cessation, and `Art. 461(4)` 6-month 30% non-declaration surcharge.
    The surcharge runs from the `Art. 461(2)` term for an undeclared building, so a check attached to a
    modification, demolition or leasing event is rejected. -/
def evalArt461NewBuildAndDeclaration
    (territory : BuildingTerritory)
    (event : Art461DeclarationEvent)
    (builtWithoutOrBreachingPermit : Bool)
    (registeredWithOcpi : Option Bool)
    (exemptOrReducedUnderTitleIX : Bool)
    (nonDeclarationCheck : Option Art461NonDeclarationCheck) : Verdict Art461DeclarationResult :=
  let office := routeBuildingTaxOffice territory
  let _ := (builtWithoutOrBreachingPermit, registeredWithOcpi, exemptOrReducedUnderTitleIX)
  let mkRequired (triggerDay : Day) (capped15 : Bool) (isCessation : Bool)
      (bothLeasing : Bool) (unfinArea : Option Rat) (partialRec : Bool)
      (selfNotice : Bool) (docCopy : Bool) (underArt461_2 : Bool := true) : Verdict Art461DeclarationResult :=
    let raw30 : Day := triggerDay + 31
    Core.Verdict.bind (freeDaysDeadline triggerDay 30) fun effDue =>
      let (tY, _, _) := civilFromDays triggerDay
      let jan1Next : Day := ymd (tY + 1) 1 1
      let nonDeclV : Verdict (Option Art461NonDeclarationResult) :=
        match nonDeclarationCheck, underArt461_2 with
        | none, _ => .value none
        | some _, false => .blocked (.conflict 46104 46102)
        | some chk, true => Core.Verdict.bind (evalNonDeclarationOutcome effDue chk) fun out => .value (some out)
      Core.Verdict.bind nonDeclV fun surchOpt =>
        .value ⟨.declarationRequiredWithin30Days, office, true, bothLeasing, some triggerDay, capped15,
          some raw30, some effDue,
          (if isCessation then none else some jan1Next),
          (if isCessation then some jan1Next else none),
          unfinArea, partialRec, selfNotice, docCopy, false, false, true, surchOpt⟩
  match event with
  | .acquisitionByDeedJudgmentOrFiducie acqDay =>
      mkRequired acqDay false false false none false false false
  | .newBuildCompletedBeforePermitExpiryArt461_3_a expiryDay compDay recOpt =>
      if compDay ≥ expiryDay then
        .blocked (.conflict 46103 46103)
      else
        let cap15 : Day := compDay + 15
        match recOpt with
        | none =>
            mkRequired cap15 true false false none false false false
        | some rDay =>
            if rDay < compDay then
              .blocked (.conflict 46103 46103)
            else if rDay ≤ cap15 then
              mkRequired rDay false false false none false false false
            else
              mkRequired cap15 true false false none false false false
  | .newBuildCompletedOnPermitExpiryArt461_3_b expiryDay =>
      mkRequired expiryDay false false false none true false false
  | .newBuildUnfinishedPermitExpiredArt461_3_c expiryDay extOpt notifOpt wallsOpt roofOpt areaSqm selfConst =>
      if areaSqm < 0 then
        .blocked (.conflict 46103 46103)
      else
        match extOpt, notifOpt with
        | some true, _ | _, some true =>
            .value ⟨.notTriggeredPermitExtendedOrNotifiedArt461_3_c, office, false, false,
              none, false, none, none, none, none, some 0, false, false, false, false, false, true, none⟩
        | none, _ | _, none =>
            let missing : List FactKey :=
              (if extOpt.isNone then [FactKey.inputFact "event_new_build_unfinished_permit_expired_art461_3_c_extension_requested" []] else []) ++
              (if notifOpt.isNone then [FactKey.inputFact "event_new_build_unfinished_permit_expired_art461_3_c_impossibility_notified" []] else [])
            .blocked (.missing missing)
        | some false, some false =>
            match wallsOpt, roofOpt with
            | some false, _ | _, some false =>
                .value ⟨.notTriggeredMissingWallsOrRoofArt461_3_c, office, false, false,
                  none, false, none, none, none, none, some 0, false, false, false, false, false, true, none⟩
            | none, _ | _, none =>
                let missing : List FactKey :=
                  (if wallsOpt.isNone then [FactKey.inputFact "event_new_build_unfinished_permit_expired_art461_3_c_has_basic_walls" []] else []) ++
                  (if roofOpt.isNone then [FactKey.inputFact "event_new_build_unfinished_permit_expired_art461_3_c_has_basic_roof" []] else [])
                .blocked (.missing missing)
            | some true, some true =>
                if areaSqm == 0 then
                  .blocked (.conflict 46103 46103)
                else
                  mkRequired expiryDay false false false (some areaSqm) true selfConst true
  | .buildingModificationArt461_6 isNonres modDay priorVal newVal =>
      if priorVal ≤ 0 || newVal < 0 then
        .blocked (.conflict 46106 46106)
      else
        let diff : Rat := if newVal ≥ priorVal then newVal - priorVal else priorVal - newVal
        if !isNonres && diff * 4 > priorVal then
          -- `Art. 461(6)` covers nonresidential buildings only, while `HG 1/2016 Titlul IX pct. 57(e)`
          -- still requires a declaration for any building whose taxable value changes by more than 25%.
          .blocked (.disputed 46106)
        else if diff * 4 > priorVal then
          mkRequired modDay false false false none false false false false
        else
          .value ⟨.notTriggeredNonresidentialChangeUpTo25PctOrResidentialArt461_6, office, false, false,
            some modDay, false, none, none, none, none, none, false, false, false, false, false, true, none⟩
  | .buildingDemolitionArt461_7 demoDay _ =>
      mkRequired demoDay false true false none false false false false
  | .financialLeasingEndOrHandoverArt461_10_c evDay =>
      mkRequired evDay false false true none false false true false

/-!
## 5. Building Fee (`taxa pe clădiri`) Declaration Rules (`Art. 461(11), (12), (12^1), (13), (14), (15)`)
-/

/-- Party obliged to file the building fee declaration (`Art. 461(11)–(13)`, `HG pct. 59`). -/
inductive Art461FeeDeclarant where
  | noneNotBuildingFee
  | nonPublicLawContractHolder
  | grantingPublicLawEntity
  | firstPrivateCounterpartyNotSubholder
  | personOwingBuildingFee
deriving DecidableEq, Repr

/-- Whether a separate document showing the building value is annexed (`HG 1/2016 Titlul IX pct. 60(2)`). -/
inductive Art461ValueDocumentDuty where
  | required
  | notRequired
  | requiredOnlyIfContractOmitsValue
deriving DecidableEq, Repr

/-- Building fee declaration event (`Art. 461(11), (12), (12^1), (13)`). -/
inductive Art461FeeDeclarationEvent where
  | newBuildingFeeContract
      (contractKind : BuildingFeeContractKind)
      (isPublicOrPrivateDomainOfStateOrUat : Option Bool)
      (holderIsPublicLawEntity : Option Bool)
      (contractStartDay contractEndDay : Day)
      (valueIncludedInContract : Option Bool)
      (isSubsequentPrivateSubtransfer : Option Bool)
      (repeatedShortIntervalsUnderOneMonth : Option Bool)
  | buildingFeeModificationEventArt461_13
      (modificationDay : Day)
      (contractSubjectToBuildingFee : Option Bool)
deriving DecidableEq, Repr

/-- Certified building fee declaration obligation & deadline (`Art. 461(11), (12), (12^1), (13), (14), (15)`). -/
structure Art461FeeDeclarationResult where
  declarationRequired : Bool
  declarant : Art461FeeDeclarant
  filingOffice : BuildingLocalTaxAuthority
  durationClass : Option Art461_462ContractDurationClass
  statutoryDeadlineDay : Option Day
  effectiveDeadlineDay : Option Day
  feeCommencementOrChangeDay : Option Day
  contractCopyRequired : Bool
  separateValueDocument : Art461ValueDocumentDuty
  centralizedContractSummaryRequired : Bool
  ocpiRegistrationRequiredForDeclaration : Bool
  declarationWaivedByExemptionOrReduction : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 461(11), (12), (12^1), (13), (14), (15)` declaration party, 25th-of-following-month
    vs 30-day deadline (rolled via `CPF Art. 75` 2025–2032 calendar), required annexes, and
    1 January next-year commencement for contracts exceeding one year.
    - Decisive `Art. 455(2)` exclusions come first. After a private subtransfer only the first private
      counterparty of the public-law entity declares (`HG 1/2016 Titlul IX pct. 15(2), 59(a)`).
    - Repeated intervals shorter than one month follow `Art. 461(12)` whatever the outer contract span
      (`HG 1/2016 Titlul IX pct. 19` Example D).
    - Every contract declaration annexes the contract copy (`HG 1/2016 Titlul IX pct. 60(2)`, `pct. 19` C–D). -/
def evalArt461BuildingFeeDeclaration
    (territory : BuildingTerritory)
    (event : Art461FeeDeclarationEvent)
    (registeredWithOcpi : Option Bool)
    (exemptOrReducedUnderTitleIX : Bool) : Verdict Art461FeeDeclarationResult :=
  let office := routeBuildingTaxOffice territory
  let _ := (registeredWithOcpi, exemptOrReducedUnderTitleIX)
  match event with
  | .newBuildingFeeContract _ domainOpt pubHolderOpt startDay endDay valInContractOpt subtransferOpt repeatedOpt =>
      Core.Verdict.bind (evalBuildingContractDuration 46111 46112 startDay endDay) fun durClass =>
        match domainOpt, pubHolderOpt, subtransferOpt with
        | some false, _, _ | _, some true, _ =>
            .value ⟨false, .noneNotBuildingFee, office, some durClass, none, none, none, false, .notRequired, false, false, false⟩
        | _, _, some true =>
            .value ⟨false, .firstPrivateCounterpartyNotSubholder, office, some durClass, none, none, none,
              false, .notRequired, false, false, false⟩
        | none, _, _ | _, none, _ =>
            let missing : List FactKey :=
              (if domainOpt.isNone then [FactKey.inputFact "event_new_building_fee_contract_is_public_or_private_domain_of_state_or_uat" []] else []) ++
              (if pubHolderOpt.isNone then [FactKey.inputFact "event_new_building_fee_contract_holder_is_public_law_entity" []] else [])
            .blocked (.missing missing)
        | some true, some false, none =>
            .blocked (.missing [FactKey.inputFact "event_new_building_fee_contract_is_subsequent_private_subtransfer" []])
        | some true, some false, some false =>
            let (sY, sM, _) := civilFromDays startDay
            let valueDoc : Art461ValueDocumentDuty :=
              match valInContractOpt with
              | some true => .notRequired
              | some false => .required
              | none => .requiredOnlyIfContractOmitsValue
            let by25th (declarant : Art461FeeDeclarant) (summary : Bool) : Verdict Art461FeeDeclarationResult :=
              let statDue := statutory25thFollowingMonth sY sM
              Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                .value ⟨true, declarant, office, some durClass,
                  some statDue, some effDue, some startDay, true, valueDoc, summary, false, false⟩
            if repeatedOpt == some true then
              by25th .grantingPublicLawEntity true
            else
              match durClass with
              | .shorterThanOneMonth => by25th .grantingPublicLawEntity true
              | .exactlyOneMonth => .blocked (.disputed 46111)
              | .overOneMonthUpToOneYear => by25th .nonPublicLawContractHolder false
              | .overOneYear =>
                  let raw30 := startDay + 31
                  Core.Verdict.bind (freeDaysDeadline startDay 30) fun effDue =>
                    .value ⟨true, .nonPublicLawContractHolder, office, some durClass,
                      some raw30, some effDue, some (ymd (sY + 1) 1 1), true, valueDoc, false, false, false⟩
  | .buildingFeeModificationEventArt461_13 modDay subjOpt =>
      match subjOpt with
      | none => .blocked (.missing [FactKey.inputFact "event_building_fee_modification_event_art461_13_contract_subject_to_building_fee" []])
      | some false =>
          .value ⟨false, .noneNotBuildingFee, office, none, none, none, none, false, .notRequired, false, false, false⟩
      | some true =>
          let (mY, mM, _) := civilFromDays modDay
          let statDue := statutory25thFollowingMonth mY mM
          Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
            .value ⟨true, .personOwingBuildingFee, office, none,
              some statDue, some effDue, some modDay, false, .notRequired, false, false, false⟩

/-!
## 6. Owned Building Tax Payment Schedule (`Art. 462(1)–(4)`, `HG pct. 11 lit. n), pct. 62`)
-/

/-- Advance payment bonificatie context (`Art. 462(2)`, `HG pct. 62`). -/
structure BuildingBonusContext where
  competentCouncilAdopted : Option Bool := none
  enactingAuthority : Option BuildingBonusEnactingAuthority := none
  councilRate : Option Rat := none
  fullAdvancePaidDay : Option Day := none
deriving DecidableEq, Repr

/-- Single owned building annual tax item for `Art. 462(4)` local-budget aggregation. -/
structure BuildingTaxItemFacts where
  territory : BuildingTerritory
  annualBuildingTaxExactLei : Rat
deriving DecidableEq, Repr

/-- Payment schedule produced for owned building tax (`impozitul pe clădiri`, `Art. 462(1)–(4)`). -/
inductive Art462BuildingTaxPaymentSchedule where
  | noneDue
  | advanceSinglePayment (netPayableLei : Int) (statutoryDueDay effectiveDueDay : Day)
  | singlePaymentUpTo50Lei (amountLei : Int) (statutoryDueDay effectiveDueDay : Day)
  | twoInstalments
      (firstLei : Int) (firstStatutoryDueDay firstEffectiveDueDay : Day)
      (secondLei : Int) (secondStatutoryDueDay secondEffectiveDueDay : Day)
deriving DecidableEq, Repr

/-- Certified payment schedule result for owned building tax (`Art. 462(1)–(4)`). -/
structure Art462BuildingTaxScheduleResult where
  taxpayerCategory : BuildingTaxpayerCategory
  targetBudget : BuildingBudgetDestination
  bonusAuthority : BuildingBonusAuthority
  includedBuildingCount : Nat
  excludedOtherBudgetBuildingCount : Nat
  cumulativeExactTaxLei : Rat
  cumulativeRoundedTaxLei : Int
  bonusApplied : Bool
  bonusAmountLei : Int
  totalPayableLei : Int
  exactEqualHalfLei : Option Rat
  oddLeuSplitApplied : Bool
  schedule : Art462BuildingTaxPaymentSchedule
deriving DecidableEq, Repr

private def aggregateTargetBuildings
    (targetTerritory : BuildingTerritory)
    (buildings : List BuildingTaxItemFacts) : Verdict (Nat × Nat × Rat) :=
  match buildings with
  | [] => .value (0, 0, 0)
  | b :: rest =>
      if b.territory != targetTerritory then
        Core.Verdict.bind (aggregateTargetBuildings targetTerritory rest) fun (inc, exc, sum) =>
          .value (inc, exc + 1, sum)
      else if b.annualBuildingTaxExactLei < 0 then
        .blocked (.conflict 46201 46204)
      else
        Core.Verdict.bind (aggregateTargetBuildings targetTerritory rest) fun (inc, exc, sum) =>
          .value (inc + 1, exc, b.annualBuildingTaxExactLei + sum)

/-- Validate `BuildingBonusContext` for internal contradictions and statutory `[0, 10%]` cap
    (`Art. 462(2)`). Rejects `competentCouncilAdopted = some false` paired with an explicitly
    supplied adopted `councilRate`, a decision adopted by a body other than the competent council, and any
    `councilRate` outside `[0, 10%]`. -/
private def validateBonusContext (authority : BuildingBonusAuthority)
    (bonus : BuildingBonusContext) : Verdict Unit :=
  match bonus.competentCouncilAdopted, bonus.councilRate with
  | some false, some _ => .blocked (.conflict 46202 4622)
  | adopted, rate =>
      if adopted == some true && bonus.enactingAuthority.any (!bonusEnactingMatches authority ·) then
        .blocked (.conflict 46202 46202)
      else if rate.any fun r => r < 0 || RoFiscal.Articles.TitleIX_X.rateMaxBonusTitleIX < r then
        .blocked (.conflict 4622 4622)
      else .value ()

/-- Shared `Art. 462(2)` full-year advance bonificatie check for both cumulative owned building tax and
    ALL full-year contractual building fees (1-year and >1-year contracts under either schedule reading).
    Returns `some (bonifApplied, bonifAmt, netLei, firstStat, firstEff)` when timely advance payment
    by working-day-adjusted 31 March extinguishes the full-year obligation in one advance payment, or
    `none` when the regular schedule applies (no advance payment date, late payment, or partial year). -/
private def evalFullYearAdvanceBonus
    (fiscalYear : Nat) (authority : BuildingBonusAuthority) (roundedLei : Int) (coversFullFiscalYear : Bool)
    (bonus : BuildingBonusContext) :
    Verdict (Option (Bool × Int × Int × Day × Day)) :=
  Core.Verdict.bind (validateBonusContext authority bonus) fun () =>
    match bonus.fullAdvancePaidDay with
    | none => .value none
    | some paidDay =>
        let fy : Int := (fiscalYear : Int)
        if paidDay < ymd fy 1 1 then
          .blocked (.outOfScope fiscalYear)
        else if !coversFullFiscalYear then
          .value none
        else
          let firstStat : Day := ymd fy 3 31
          Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
            if paidDay ≤ firstEff then
              match bonus.competentCouncilAdopted with
              | none => .blocked (.missing [FactKey.inputFact "bonus_competent_council_adopted" []])
              | some false => .value (some (false, 0, roundedLei, firstStat, firstEff))
              | some true =>
                  Core.Verdict.bind (RoFiscal.Articles.TitleIX_X.requireInBandFact 4622 (FactKey.inputFact "bonus_council_rate_pct" []) 0 RoFiscal.Articles.TitleIX_X.rateMaxBonusTitleIX bonus.councilRate) fun r =>
                    let bonifAmt : Int := RoFiscal.Articles.TitleIX_X.bonusLei roundedLei r
                    let netLei : Int := roundedLei - bonifAmt
                    .value (some (decide (bonifAmt > 0), bonifAmt, netLei, firstStat, firstEff))
            else
              .value none

/-- Compute the owned building tax (`impozitul pe clădiri`) payment schedule for `fiscalYear` (`2025–2032`)
    under `Art. 462(1)–(4)`, `Art. 455(3)`, `HG 1/2016 Titlul IX pct. 11 lit. n) & pct. 62`, and `CPF Art. 75`.
    - Excludes buildings in other territories / Bucharest sectors before aggregating.
    - Requires explicit confirmation that all buildings owned in `targetTerritory` are included (`462(4)`).
    - Rejects contradictory or over-10% discount evidence and Bucharest sector council decisions before scheduling.
    - Applies `≤ 50 lei` single payment (`462(3)`) and `≤ 10%` advance bonificatie (`462(2)`) to cumulative tax (`462(4)`). -/
def evalArt462BuildingTaxSchedule
    (fiscalYear : Nat)
    (taxpayerCategory : BuildingTaxpayerCategory)
    (targetTerritory : BuildingTerritory)
    (allOwnedBuildingsInTargetBudgetIncluded : Option Bool)
    (buildings : List BuildingTaxItemFacts)
    (bonus : BuildingBonusContext) : Verdict Art462BuildingTaxScheduleResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else
    let auth := routeBuildingBonusAuthority targetTerritory
    Core.Verdict.bind (validateBonusContext auth bonus) fun () =>
      match allOwnedBuildingsInTargetBudgetIncluded with
      | none => .blocked (.missing [FactKey.inputFact "all_owned_buildings_in_target_budget_included" []])
      | some false => .blocked (.disputed 46204)
      | some true =>
          Core.Verdict.bind (aggregateTargetBuildings targetTerritory buildings) fun (incCount, excCount, exactSum) =>
            let fy : Int := (fiscalYear : Int)
            let budget := routeBuildingBudget targetTerritory
            let roundedLei : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactSum
            if incCount == 0 || roundedLei == 0 then
              .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                false, 0, 0, none, false, .noneDue⟩
            else
              Core.Verdict.bind (evalFullYearAdvanceBonus fiscalYear auth roundedLei true bonus) fun advOpt =>
                match advOpt with
                | some (bonifApplied, bonifAmt, netLei, firstStat, firstEff) =>
                    .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                      bonifApplied, bonifAmt, netLei, none, false,
                      .advanceSinglePayment netLei firstStat firstEff⟩
                | none =>
                    let firstStat : Day := ymd fy 3 31
                    let secondStat : Day := ymd fy 9 30
                    Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
                      Core.Verdict.bind (evalNextWorkingDayVerdict secondStat) fun secondEff =>
                        if roundedLei ≤ 50 then
                          .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                            false, 0, roundedLei, none, false,
                            .singlePaymentUpTo50Lei roundedLei firstStat firstEff⟩
                        else
                          let inst1 : Int := (roundedLei + 1) / 2
                          let inst2 : Int := roundedLei / 2
                          .value ⟨taxpayerCategory, budget, auth, incCount, excCount, exactSum, roundedLei,
                            false, 0, roundedLei, some ((roundedLei : Rat) / 2), decide (roundedLei % 2 != 0),
                            .twoInstalments inst1 firstStat firstEff inst2 secondStat secondEff⟩

/-!
## 7. Contractual Building Fee (`taxa pe clădiri`) Payment & Collection Schedule
   (`Art. 462(4^1), (5), (6), (2)`, `Art. 455(2)–(4^1)`, `Art. 461(12^1)`)
-/

/-- Legal reading for contracts exceeding one year, where `Art. 462(4^1)` (annual, two equal instalments) and
    `Art. 462(5)` (monthly, for contracts exceeding one month) textually overlap. -/
inductive Art462LongTermPolicy where
  | para4s1AnnualTwoInstalments
  | para5MonthlyBy25th
deriving DecidableEq, Repr

/-- Who pays or collects & remits the building fee (`Art. 462(4^1)–(6)`). -/
inductive BuildingFeePayerRole where
  | noneNotBuildingFee
  | contractHolderDirectToLocalBudget
  | publicLawGrantorCollectsAndRemits
deriving DecidableEq, Repr

/-- Applicability status of the contractual building fee payment schedule (`Art. 455(2)`, `Art. 461(12^1)`, `Art. 462(4^1)–(6)`). -/
inductive Art462BuildingFeeStatus where
  | notBuildingFeePrivateOwnerBuilding
  | notBuildingFeePublicLawHolder
  | notBuildingFeeSubsequentPrivateSubtransfer
  | noValidityInFiscalYear
  | annualPara4s1StartsNextYear
  | scheduledFullYearAdvancePayment
  | scheduledAnnualPara4s1
  | scheduledMonthlyHolderPara5
  | scheduledMonthlyPublicCollectorPara6
deriving DecidableEq, Repr

/-- Dated monthly hour allocation for hourly contracts spanning multiple calendar months or crossing
    year boundaries (`Art. 455(4^1)`, `Art. 462(6)`, `HG 1/2016 Titlul IX pct. 17(2) & pct. 19 D`). -/
structure BuildingFeeMonthlyHours where
  year : Nat
  month : Nat
  hours : Rat
deriving DecidableEq, Repr

/-- Single monthly payment or remittance entry under `Art. 462(5)` or `Art. 462(6)`. -/
structure BuildingFeeMonthlyDue where
  validityYear : Nat
  validityMonth : Nat
  activeDaysInMonth : Nat
  statutoryDueDay : Day
  effectiveDueDay : Day
  exactAmountLei : Rat
  roundedAmountLei : Int
deriving DecidableEq, Repr

/-- Schedule variant for contractual building fee (`taxa pe clădiri`, `Art. 462(4^1), (5), (6)`). -/
inductive Art462BuildingFeeSchedule where
  | noneDue
  | annualAdvancePayment (netPayableLei : Int) (statutoryDueDay effectiveDueDay : Day)
  | annualTwoInstalmentsPara4s1
      (firstLei : Int) (firstStatutoryDueDay firstEffectiveDueDay : Day)
      (secondLei : Int) (secondStatutoryDueDay secondEffectiveDueDay : Day)
  | monthlyBy25th (instalments : List BuildingFeeMonthlyDue)
deriving DecidableEq, Repr

/-- Certified contractual building fee payment/collection result (`Art. 462(4^1), (5), (6), (2)`). -/
structure Art462BuildingFeeContractResult where
  status : Art462BuildingFeeStatus
  contractKind : BuildingFeeContractKind
  durationClass : Art461_462ContractDurationClass
  payerRole : BuildingFeePayerRole
  publicEntityMustCollectAndRemit : Bool
  targetBudget : BuildingBudgetDestination
  bonusAuthority : BuildingBonusAuthority
  coversFullFiscalYear : Bool
  bonusApplied : Bool
  bonusAmountLei : Int
  totalExactFeeLei : Rat
  totalPayableLei : Int
  exactEqualHalfLei : Option Rat
  oddLeuSplitApplied : Bool
  schedule : Art462BuildingFeeSchedule
deriving DecidableEq, Repr

/-- Monthly building-fee formula of `HG 1/2016 Titlul IX pct. 19` Example B: `annualFee / 12` for whole
    calendar months and `annualFee * actDays / daysInYear fy` for partial months. `Art. 455(4)` refers to the
    days of the respective month, while the worked example divides by the days of the year. -/
private def monthExactFeeHg19B (fiscalYear : Int) (annualFee : Rat) (m : Nat) (actDays : Nat) : Rat :=
  let mDays := daysInMonth fiscalYear m
  if actDays == mDays then
    annualFee / 12
  else
    annualFee * (actDays : Rat) / ((daysInYear fiscalYear : Nat) : Rat)

/-- Pure annual fee principal calculation across `fiscalYear` (no monthly 25th calendar rollovers,
    so annual 2032 schedules never consult the out-of-range January 25, 2033 holiday table). -/
private def computeAnnualFeeExact (fiscalYear : Int) (annualFee : Rat) (cStart cEnd : Day) (coversFullFiscalYear : Bool) : Rat :=
  if coversFullFiscalYear then annualFee
  else
    allTwelveMonths.foldl (fun acc m =>
      let actDays := activeDaysInMonth fiscalYear m cStart cEnd
      if actDays == 0 then acc else acc + monthExactFeeHg19B fiscalYear annualFee m actDays) 0

private def hasDuplicateYearMonth : List BuildingFeeMonthlyHours → Bool
  | [] => false
  | x :: xs =>
      (xs.any fun y => y.year == x.year && y.month == x.month) || hasDuplicateYearMonth xs

private def validateMonthlyHourAllocations
    (cStart cEnd : Day) (contractHoursOpt : Option Rat)
    (allocs : List BuildingFeeMonthlyHours) : Verdict (List BuildingFeeMonthlyHours) :=
  if allocs.isEmpty then
    .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []])
  else if hasDuplicateYearMonth allocs then
    .blocked (.conflict 46206 46209)
  else
    let allValid := allocs.all fun a =>
      if a.month < 1 || 12 < a.month || a.hours ≤ 0 then false
      else
        let actDays := activeDaysInMonth (a.year : Int) a.month cStart cEnd
        actDays > 0 && ceilPosRat a.hours ≤ actDays * 24
    if !allValid then
      .blocked (.conflict 46206 46206)
    else
      match contractHoursOpt with
      | none => .value allocs
      | some totalH =>
          let sumH : Rat := allocs.foldl (fun acc a => acc + a.hours) 0
          if totalH ≤ 0 then
            .blocked (.conflict 46206 46206)
          else if sumH != totalH then
            .blocked (.conflict 46206 46210)
          else
            .value allocs

/-- Full-year monthly principal under `Art. 462(5)` (12 separate monthly claims rounded individually
    under `HG 1/2016 Titlul IX pct. 11 lit. n)`). Computed purely without consulting monthly due-date
    calendars so `2032` early settlement remains isolated from the `2033` holiday table. -/
private def fullYearMonthlyPrincipalLei (annualFee : Rat) : Int :=
  12 * RoFiscal.Articles.TitleIX_X.roundHalfUpLei (annualFee / 12)

private def findAllocatedHours (fiscalYear : Nat) (m : Nat) (allocs : List BuildingFeeMonthlyHours) : Option Nat :=
  match allocs.find? (fun a => a.year == fiscalYear && a.month == m) with
  | none => none
  | some a => some (ceilPosRat a.hours)

private def buildBuildingMonthlyDuesAux
    (fiscalYear : Int) (annualFee : Rat) (cStart cEnd : Day)
    (isUnderOneMonth : Bool) (singleMonthHoursOpt : Option Nat)
    (allocatedHoursOpt : Option (List BuildingFeeMonthlyHours))
    (months : List Nat) : Verdict (List BuildingFeeMonthlyDue) :=
  match months with
  | [] => .value []
  | m :: rest =>
      let actDays := activeDaysInMonth fiscalYear m cStart cEnd
      if actDays == 0 then
        buildBuildingMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest
      else
        match allocatedHoursOpt with
        | some allocs =>
            match findAllocatedHours fiscalYear.toNat m allocs with
            | none =>
                buildBuildingMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest
            | some hrs =>
                let statDue := statutory25thFollowingMonth fiscalYear m
                Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                  let exactAmt : Rat := annualFee * (hrs : Rat) / ((daysInYear fiscalYear * 24 : Nat) : Rat)
                  let roundedAmt : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactAmt
                  let item : BuildingFeeMonthlyDue := ⟨fiscalYear.toNat, m, actDays, statDue, effDue, exactAmt, roundedAmt⟩
                  Core.Verdict.bind (buildBuildingMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest) fun tail =>
                    .value (item :: tail)
        | none =>
            let statDue := statutory25thFollowingMonth fiscalYear m
            Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
              let exactAmt : Rat :=
                if isUnderOneMonth then
                  match singleMonthHoursOpt with
                  | some hrs => annualFee * (hrs : Rat) / ((daysInYear fiscalYear * 24 : Nat) : Rat)
                  | none => annualFee * (actDays : Rat) / ((daysInYear fiscalYear : Nat) : Rat)
                else
                  monthExactFeeHg19B fiscalYear annualFee m actDays
              let roundedAmt : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactAmt
              let item : BuildingFeeMonthlyDue := ⟨fiscalYear.toNat, m, actDays, statDue, effDue, exactAmt, roundedAmt⟩
              Core.Verdict.bind (buildBuildingMonthlyDuesAux fiscalYear annualFee cStart cEnd isUnderOneMonth singleMonthHoursOpt allocatedHoursOpt rest) fun tail =>
                .value (item :: tail)

/-- Evaluate the contractual building fee (`taxa pe clădiri`) payment or collection/remittance schedule
    for `fiscalYear` (`2025–2032`; genuine December 2032 monthly remittances due 25 January 2033 block
    on missing 2033 holiday calendar data) under `Art. 462(2), (4^1), (5), (6)`, `Art. 461(12^1)`,
    `Art. 455(2),(4),(4^1)`, and `HG 1/2016 Titlul IX pct. 11 lit. n), pct. 15, pct. 17 & pct. 19`.
    - Resolves decisive `Art. 455(2)` / `HG pct. 15(2)` exclusions first (privately owned building, public-law
      entity holder even if domain is omitted, and subsequent private subtransfers where the first private
      counterparty with the public entity remains liable).
    - Applies `Art. 461(12^1)` BEFORE either long-term schedule reading: any `> 1 year` contract entering
      into force during `fiscalYear` (including 1 January) owes building fee starting 1 January of `fiscalYear + 1`.
    - Validates hourly billing across the WHOLE contract before slicing by `fiscalYear`, preventing
      cross-year double-counting, supporting dated `monthlyHourAllocations` and `HG IX pct. 17(2) / 19 D`
      repeated short intervals under one month.
    - Applies `Art. 462(2)` advance bonificatie (including contradiction and 10% cap checks) uniformly to
      ALL full-year fees (1-year and `> 1 year` under both annual and monthly readings).
    - Computes annual `Art. 462(4^1)` principal directly without consulting out-of-range monthly 25th due dates. -/
def evalArt462BuildingFeeContractSchedule
    (fiscalYear : Nat)
    (contractKind : BuildingFeeContractKind)
    (targetTerritory : BuildingTerritory)
    (isPublicOrPrivateDomainOfStateOrUat : Option Bool)
    (holderIsPublicLawEntity : Option Bool)
    (contractStartDay contractEndDay : Day)
    (annualEquivalentBuildingFeeLei : Rat)
    (contractHoursOpt : Option Rat)
    (longTermSchedulePolicy : Option Art462LongTermPolicy)
    (bonus : BuildingBonusContext)
    (isSubsequentPrivateSubtransfer : Option Bool := none)
    (repeatedShortIntervalsUnderOneMonth : Option Bool := none)
    (monthlyHourAllocations : Option (List BuildingFeeMonthlyHours) := none) :
    Verdict Art462BuildingFeeContractResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else if annualEquivalentBuildingFeeLei < 0 then
    .blocked (.conflict 46201 46205)
  else
    Core.Verdict.bind (evalBuildingContractDuration 46205 46206 contractStartDay contractEndDay) fun durClass =>
      let budget := routeBuildingBudget targetTerritory
      let auth := routeBuildingBonusAuthority targetTerritory
      let fy : Int := (fiscalYear : Int)
      let fyStart : Day := ymd fy 1 1
      let fyEnd : Day := ymd fy 12 31
      let (startY, startM, _) := civilFromDays contractStartDay
      let (endY, endM, _) := civilFromDays contractEndDay
      let spansSingleMonth : Bool := decide (startY == endY && startM == endM)
      let totalContractDays : Nat := (contractEndDay - contractStartDay + 1).toNat
      let rawCoversFullFY : Bool := decide (contractStartDay ≤ fyStart && fyEnd ≤ contractEndDay)
      let coversFullFY : Bool :=
        if durClass == .overOneYear && startY == fy then false else rawCoversFullFY
      -- Step 1: Verify Art. 455(2) & HG IX pct. 15(2) building-fee scope (decisive exclusions first,
      -- then require explicit confirmation that this is NOT a subsequent private subtransfer!)
      match isPublicOrPrivateDomainOfStateOrUat, holderIsPublicLawEntity, isSubsequentPrivateSubtransfer with
      | some false, _, _ =>
          .value ⟨.notBuildingFeePrivateOwnerBuilding, contractKind, durClass, .noneNotBuildingFee, false,
            budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
      | _, some true, _ =>
          .value ⟨.notBuildingFeePublicLawHolder, contractKind, durClass, .noneNotBuildingFee, false,
            budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
      | _, _, some true =>
          .value ⟨.notBuildingFeeSubsequentPrivateSubtransfer, contractKind, durClass, .noneNotBuildingFee, false,
            budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
      | none, _, _ | _, none, _ =>
          let missing : List FactKey :=
            (if isPublicOrPrivateDomainOfStateOrUat.isNone then [FactKey.inputFact "is_public_or_private_domain_of_state_or_uat" []] else []) ++
            (if holderIsPublicLawEntity.isNone then [FactKey.inputFact "holder_is_public_law_entity" []] else [])
          .blocked (.missing missing)
      | some true, some false, none =>
          .blocked (.missing [FactKey.inputFact "is_subsequent_private_subtransfer" []])
      | some true, some false, some false =>
          -- Step 2: Check whether contract overlaps fiscalYear
          if contractEndDay < fyStart || fyEnd < contractStartDay then
            .value ⟨.noValidityInFiscalYear, contractKind, durClass, .noneNotBuildingFee, false,
              budget, auth, false, false, 0, 0, 0, none, false, .noneDue⟩
          else
            -- Step 3: Validate bonificatie contradictions / 10% cap upfront across ALL regimes
            Core.Verdict.bind (validateBonusContext auth bonus) fun () =>
              -- Step 4: Whole-contract hourly & repeated short-interval validation BEFORE slicing by fiscalYear
              let hasHourlyInput : Bool := contractHoursOpt.isSome || monthlyHourAllocations.isSome
              let hourlyModeV : Verdict (Bool × Option Nat × Option (List BuildingFeeMonthlyHours)) :=
                if !hasHourlyInput then
                  match repeatedShortIntervalsUnderOneMonth with
                  | some true =>
                      -- Never infer continuous daily usage when repeated short hourly intervals lack hours!
                      if spansSingleMonth then .blocked (.missing [FactKey.inputFact "contract_hours_opt" []])
                      else .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []])
                  | _ => .value (durClass == .shorterThanOneMonth, none, none)
                else
                  let checkWholeHours : Verdict (Option Nat × Option (List BuildingFeeMonthlyHours)) :=
                    match monthlyHourAllocations with
                    | some allocs =>
                        Core.Verdict.bind (validateMonthlyHourAllocations contractStartDay contractEndDay contractHoursOpt allocs) fun validAllocs =>
                          .value (none, some validAllocs)
                    | none =>
                        match contractHoursOpt with
                        | none => .value (none, none)
                        | some h =>
                            if h ≤ 0 || ceilPosRat h > totalContractDays * 24 then
                              .blocked (.conflict 46206 46206)
                            else if !spansSingleMonth then
                              .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []])
                            else
                              .value (some (ceilPosRat h), none)
                  if durClass == .shorterThanOneMonth then
                    Core.Verdict.bind checkWholeHours fun (sh, allocs) => .value (true, sh, allocs)
                  else
                    -- Outer span >= 1 month with contracted hours: check HG IX pct. 17(2) / 19 D repeated short intervals
                    let capPrecheck : Verdict Unit :=
                      match contractHoursOpt with
                      | some h =>
                          if h ≤ 0 || ceilPosRat h > totalContractDays * 24 then
                            .blocked (.conflict 46206 46206)
                          else .value ()
                      | none => .value ()
                    Core.Verdict.bind capPrecheck fun () =>
                      match repeatedShortIntervalsUnderOneMonth with
                      | none => .blocked (.missing [FactKey.inputFact "repeated_short_intervals_under_one_month" []])
                      | some false => .blocked (.conflict 46205 46206)
                      | some true =>
                          Core.Verdict.bind checkWholeHours fun (sh, allocs) => .value (true, sh, allocs)
              Core.Verdict.bind hourlyModeV fun (isShortTermRegime, singleMonthHoursOpt, allocsOpt) =>
                let runMonthly (status : Art462BuildingFeeStatus) (role : BuildingFeePayerRole)
                    (pubCollect : Bool) (isUnderOneMonth : Bool) : Verdict Art462BuildingFeeContractResult :=
                  -- Use the exact same monthly-claim principal (12 * roundHalfUpLei (annual / 12)) for
                  -- full-year advance settlement so regular_monthly == zero_discount_advance == net + bonus!
                  let monthlyPrincipal : Int := fullYearMonthlyPrincipalLei annualEquivalentBuildingFeeLei
                  let checkAdvance : Verdict (Option (Bool × Int × Int × Day × Day)) :=
                    if isUnderOneMonth || !coversFullFY then .value none
                    else if monthlyPrincipal == 0 then
                      match bonus.fullAdvancePaidDay with
                      | none => .value none
                      | some paidDay =>
                          if paidDay < fyStart then .blocked (.outOfScope fiscalYear)
                          else
                            let firstStat : Day := ymd fy 3 31
                            Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
                              if paidDay ≤ firstEff then .value (some (false, 0, 0, firstStat, firstEff))
                              else .value none
                    else evalFullYearAdvanceBonus fiscalYear auth monthlyPrincipal coversFullFY bonus
                  Core.Verdict.bind checkAdvance fun advOpt =>
                    match advOpt with
                    | some (bonifApplied, bonifAmt, netLei, firstStat, firstEff) =>
                        .value ⟨.scheduledFullYearAdvancePayment, contractKind, durClass, role, pubCollect,
                          budget, auth, true, bonifApplied, bonifAmt, annualEquivalentBuildingFeeLei, netLei,
                          none, false, .annualAdvancePayment netLei firstStat firstEff⟩
                    | none =>
                        Core.Verdict.bind (buildBuildingMonthlyDuesAux fy annualEquivalentBuildingFeeLei contractStartDay contractEndDay
                          isUnderOneMonth singleMonthHoursOpt allocsOpt allTwelveMonths) fun dues =>
                          let totExact : Rat := dues.foldl (fun acc d => acc + d.exactAmountLei) 0
                          let totPay : Int := dues.foldl (fun acc d => acc + d.roundedAmountLei) 0
                          if totPay == 0 && totExact == 0 then
                            .value ⟨status, contractKind, durClass, role, pubCollect,
                              budget, auth, coversFullFY, false, 0, 0, 0, none, false, .noneDue⟩
                          else
                            .value ⟨status, contractKind, durClass, role, pubCollect,
                              budget, auth, coversFullFY, false, 0, totExact, totPay, none, false,
                              .monthlyBy25th dues⟩
                -- Step 5: Branch on effective regime (Art. 462(6) short/repeated, gap, (5), or (4^1)/(5) long-term)
                if isShortTermRegime then
                  runMonthly .scheduledMonthlyPublicCollectorPara6 .publicLawGrantorCollectsAndRemits true true
                else
                  match durClass with
                  | .shorterThanOneMonth =>
                      runMonthly .scheduledMonthlyPublicCollectorPara6 .publicLawGrantorCollectsAndRemits true true
                  | .exactlyOneMonth =>
                      -- Statutory boundary gap between Art. 462(5) (> 1 month) and Art. 462(6) (< 1 month)
                      .blocked (.disputed 46205)
                  | .overOneMonthUpToOneYear =>
                      runMonthly .scheduledMonthlyHolderPara5 .contractHolderDirectToLocalBudget false false
                  | .overOneYear =>
                      -- Step 5a: Apply Art. 461(12^1) BEFORE scheduling either long-term reading!
                      -- Any > 1 year contract entering into force during fiscalYear (including Jan 1)
                      -- owes building fee starting 1 January of the following fiscal year.
                      if startY == fy then
                        .value ⟨.annualPara4s1StartsNextYear, contractKind, durClass,
                          .contractHolderDirectToLocalBudget, false, budget, auth,
                          false, false, 0, 0, 0, none, false, .noneDue⟩
                      else
                        -- Step 5b: Open question (Art. 462(4^1) annual vs Art. 462(5) monthly)
                        match longTermSchedulePolicy with
                        | none => .blocked (.conflict 46241 46205)
                        | some .para5MonthlyBy25th =>
                            runMonthly .scheduledMonthlyHolderPara5 .contractHolderDirectToLocalBudget false false
                        | some .para4s1AnnualTwoInstalments =>
                            -- Pure annual principal calculation (isolated from monthly 25th calendar rollovers!)
                            let exactYearFee : Rat :=
                              computeAnnualFeeExact fy annualEquivalentBuildingFeeLei contractStartDay contractEndDay coversFullFY
                            let roundedFee : Int := RoFiscal.Articles.TitleIX_X.roundHalfUpLei exactYearFee
                            if roundedFee == 0 then
                              .value ⟨.scheduledAnnualPara4s1, contractKind, durClass,
                                .contractHolderDirectToLocalBudget, false, budget, auth,
                                coversFullFY, false, 0, exactYearFee, 0, none, false, .noneDue⟩
                            else
                              Core.Verdict.bind (evalFullYearAdvanceBonus fiscalYear auth roundedFee coversFullFY bonus) fun advOpt =>
                                match advOpt with
                                | some (bonifApplied, bonifAmt, netLei, firstStat, firstEff) =>
                                    .value ⟨.scheduledFullYearAdvancePayment, contractKind, durClass,
                                      .contractHolderDirectToLocalBudget, false, budget, auth,
                                      true, bonifApplied, bonifAmt, exactYearFee, netLei,
                                      none, false, .annualAdvancePayment netLei firstStat firstEff⟩
                                | none =>
                                    let firstStat : Day := ymd fy 3 31
                                    let secondStat : Day := ymd fy 9 30
                                    Core.Verdict.bind (evalNextWorkingDayVerdict firstStat) fun firstEff =>
                                      Core.Verdict.bind (evalNextWorkingDayVerdict secondStat) fun secondEff =>
                                        -- Art. 462(4^1): two instalments (Art. 462(3) 50 lei rule applies textually to impozitul pe cladiri)
                                        let inst1 : Int := (roundedFee + 1) / 2
                                        let inst2 : Int := roundedFee / 2
                                        .value ⟨.scheduledAnnualPara4s1, contractKind, durClass,
                                          .contractHolderDirectToLocalBudget, false, budget, auth,
                                          coversFullFY, false, 0, exactYearFee, roundedFee,
                                          some ((roundedFee : Rat) / 2), decide (roundedFee % 2 != 0),
                                          .annualTwoInstalmentsPara4s1 inst1 firstStat firstEff inst2 secondStat secondEff⟩

/-!
## 8. Universal Kernel-Verified Invariants & Concrete Boundary Theorems
-/

/-- **U1 (`Art. 462(1), (4^1)` Instalment Conservation & Odd-Leu Parity)**:
    For every whole-leu annual obligation `n`, the two whole-leu instalments `(n + 1) / 2` and `n / 2`
    strictly conserve `inst1 + inst2 = n` with `0 ≤ inst1 - inst2 ≤ 1`. -/
theorem art462_instalment_conservation (n : Int) :
    (n + 1) / 2 + n / 2 = n ∧ n / 2 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ n / 2 + 1 := by
  omega

/-- **U2 (`Art. 461(1), (2), (5)` Jan 1 Ownership Cutoff)**:
    For any ownership window starting on or after `jan1` where `dec31Prior < jan1`,
    the window never contains `dec31Prior` — proving in-year acquisitions do not trigger
    current-year building tax. -/
theorem art461_jan1_ownership_cutoff (dec31Prior startDay : Day) (stopOpt : Option Day)
    (hAfter : dec31Prior < startDay) :
    (Window.mk startDay stopOpt).contains dec31Prior = false := by
  cases stopOpt with
  | none =>
      simp only [Window.contains, Bool.and_true, decide_eq_false_iff_not]
      dsimp [Day] at hAfter ⊢
      omega
  | some stopDay =>
      simp only [Window.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      dsimp [Day] at hAfter ⊢
      omega

/-- **U3 (`Art. 462(3)` 50-Lei Single-Payment Partition)**:
    For any strictly positive rounded building tax `n`, either `n ≤ 50` (single March 31 payment)
    or `n > 50` (two instalments summing to `n`), and the two regimes are mutually exclusive and exhaustive. -/
theorem art462_50lei_threshold_partition (n : Int) (hPos : 0 < n) :
    (n ≤ 50 ∧ ¬(50 < n)) ∨ (50 < n ∧ ¬(n ≤ 50) ∧ (n + 1) / 2 + n / 2 = n) := by
  omega

/-- **U4 (`Art. 461(2), (6), (7), (10)(c), (12^1)` 30-Free-Day Filing Deadline Lower Bound)**:
    Whenever `freeDaysDeadline eventDay 30` certifies a working-day deadline `dueDay`,
    `dueDay` is always at least `eventDay + 31` (never earlier than 30 free days). -/
theorem art461_30day_deadline_lower_bound (eventDay dueDay : Day)
    (h : freeDaysDeadline eventDay 30 = .value dueDay) :
    eventDay + 31 ≤ dueDay := by
  have hAux : ∀ (fuel : Nat) (d : Day) (hs : List Day),
      d ≤ RoFiscal.Procedure.CpfBridge.nextWorkingDayAux fuel d hs := by
    intro fuel
    induction fuel with
    | zero =>
        intro d hs
        simp [RoFiscal.Procedure.CpfBridge.nextWorkingDayAux]
    | succ f ih =>
        intro d hs
        simp only [RoFiscal.Procedure.CpfBridge.nextWorkingDayAux]
        split
        · have hstep := ih (d + 1) hs
          dsimp [Day] at hstep ⊢
          omega
        · dsimp [Day]
          omega
  unfold freeDaysDeadline at h
  unfold RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict at h
  dsimp only at h
  split at h
  · cases h
  · injection h with hEq
    rw [← hEq]
    unfold RoFiscal.Procedure.CpfBridge.nextWorkingDay
    exact hAux _ _ _

/-- **T1 (`Art. 461(1), (1^1), (5), (8), (9), (10)`)**: Concrete kernel checks for ownership cutoff,
    in-year sale seller liability, official completion/unauthorized findings, financial leasing,
    mid-year rank change, and Law 7/1996 cadastral area precedence. -/
theorem art461_ownership_and_events_verified :
    -- 1. In-year sale during 2026: seller who owned on 2025-12-31 still owes 2026 (Art. 461(5))
    (match evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
        (.ordinaryOwnership (some ⟨ymd 2020 1 1, some (ymd 2026 6 15)⟩) (some (ymd 2026 6 15))) with
     | .value r => r.liableInFiscalYear = true && r.liableParty == .priorDec31SellerDespiteInYearTransfer
     | _ => false) = true ∧
    -- 2. Official finding without permit on 2025-12-31 -> liable for 2026 (Art. 461(1^1)(b))
    (match evalArt461OwnershipAndEventLiability 2026 (.commune 5)
        (.officialFindingWithoutPermitArt461_1_1_b (some true) (some true) (ymd 2025 12 31)) with
     | .value r => r.liableInFiscalYear = true && r.liableParty == .ownerUnderOfficialFindingArt461_1_1
     | _ => false) = true ∧
    -- 3. Financial leasing concluded 2025-05-10 -> lessee owes 2026; handed back 2026-08-01 -> lessor owes 2027
    (match evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
        (.financialLeasingArt461_10 (ymd 2025 5 10) (some (ymd 2026 8 1))) with
     | .value r => r.liableParty == .financialLeasingLessee
     | _ => false) = true ∧
    (match evalArt461OwnershipAndEventLiability 2027 (.municipality 1)
        (.financialLeasingArt461_10 (ymd 2025 5 10) (some (ymd 2026 8 1))) with
     | .value r => r.liableParty == .financialLeasingLessor
     | _ => false) = true ∧
    -- 4. Cadastral measurement (125 sqm vs 100 sqm deed) registered OCPI 2025-11-20 -> 125 sqm from 2026-01-01
    (match evalArt461OwnershipAndEventLiability 2026 (.town 3)
        (.cadastralAreaDiscrepancyArt461_9 100 125 (some true) (some (ymd 2025 11 20))) with
     | .value r => r.cadastralAreaPrevails && r.effectiveTaxableAreaSqm == some 125 && r.effectiveTaxStartOrChangeDay == some (ymd 2026 1 1)
     | _ => false) = true := by
  decide +kernel

/-- **T2 (`Art. 461(2), (3), (4), (6), (7), (10)(c), (14), (15)`)**: Concrete kernel checks for 15-day
    new-build cap, unfinished permit-expired walls+roof & self-construction notice, >25% vs exact 25%
    nonresidential threshold, demolition without permit, and 6-month 30% non-declaration intervals. -/
theorem art461_newbuild_declarations_and_surcharge_verified :
    -- 1. Art. 461(3)(a): completed 2026-03-01 before 2026-12-31 expiry, reception 2026-03-25 -> capped at 2026-03-16!
    (match evalArt461NewBuildAndDeclaration (.municipality 1)
        (.newBuildCompletedBeforePermitExpiryArt461_3_a (ymd 2026 12 31) (ymd 2026 3 1) (some (ymd 2026 3 25)))
        false (some false) true none with
     | .value r => r.declarationRequired && r.cappedAt15DaysAfterCompletion &&
         r.triggerOrAcquisitionDay == some (ymd 2026 3 16) &&
         r.ocpiRegistrationRequiredForDeclaration == false &&
         r.declarationWaivedByExemptionOrReduction == false
     | _ => false) = true ∧
    -- 2. Art. 461(3)(c): expired permit 2025-12-31, no extension/notice, walls+roof 180 sqm, self-construction
    (match evalArt461NewBuildAndDeclaration (.commune 7)
        (.newBuildUnfinishedPermitExpiredArt461_3_c (ymd 2025 12 31) (some false) (some false) (some true) (some true) 180 true)
        false none false none with
     | .value r => r.declarationRequired && r.taxableUnfinishedAreaSqm == some 180 &&
         r.partialReceptionProtocolRequired && r.selfConstructionExecutiveNoticeRequired &&
         r.taxStartOrChangeDay == some (ymd 2026 1 1)
     | _ => false) = true ∧
    -- 3. Art. 461(6): exact 25% (100k -> 125k) does NOT trigger; 25.01% (100k -> 125,010) DOES trigger!
    (match evalArt461NewBuildAndDeclaration (.municipality 1)
        (.buildingModificationArt461_6 true (ymd 2026 4 10) 100000 125000) false none false none with
     | .value r => r.declarationRequired == false
     | _ => false) = true ∧
    (match evalArt461NewBuildAndDeclaration (.municipality 1)
        (.buildingModificationArt461_6 true (ymd 2026 4 10) 100000 125010) false none false none with
     | .value r => r.declarationRequired == true && r.taxStartOrChangeDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    -- 4. Art. 461(7): demolition without permit 2026-05-10 -> declaration required, ceases 2027-01-01
    (match evalArt461NewBuildAndDeclaration (.municipality 1)
        (.buildingDemolitionArt461_7 (ymd 2026 5 10) false) false none false none with
     | .value r => r.declarationRequired && r.taxCessationDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    -- 5. Art. 461(4): exact 6-month delay interval counting (0 timely, 1 in first 6m, 2 after 6m) & OUG 52/2026 cutoff
    countSixMonthDelayIntervals (ymd 2025 7 1) (ymd 2025 7 1) = 0 ∧
    countSixMonthDelayIntervals (ymd 2025 7 1) (ymd 2026 1 1) = 1 ∧
    countSixMonthDelayIntervals (ymd 2025 7 1) (ymd 2026 1 2) = 2 ∧
    (match evalArt461NewBuildAndDeclaration (.municipality 1)
        (.acquisitionByDeedJudgmentOrFiducie (ymd 2025 8 1)) true none false
        (some ⟨ymd 2026 12 10, ymd 2026 3 10, 1000⟩) with
     | .value r => match r.nonDeclarationSurcharge with
         | some s => s.sixMonthDelayIntervals == 2 && s.totalTaxWithSurchargeRoundedLei == 1600
         | none => false
     | _ => false) = true ∧
    (match evalArt461NewBuildAndDeclaration (.municipality 1)
        (.acquisitionByDeedJudgmentOrFiducie (ymd 2025 8 1)) true none false
        (some ⟨ymd 2026 12 11, ymd 2026 3 10, 1000⟩) with
     | .value r => match r.nonDeclarationSurcharge with
         | some s => s.surchargeAppliesUnderLawDay == false && s.totalTaxWithSurchargeRoundedLei == 1000
         | none => false
     | _ => false) = true := by
  decide +kernel

/-- **T3 (`Art. 461(11), (12), (12^1), (13)`)**: Concrete kernel checks for building fee declarations:
    `< 1 month` public grantor + summary, `= 1 month` gap block, `> 1 month ≤ 1 year` holder by 25th,
    `> 1 year` holder 30-day deadline + 1 Jan next year, and `(13)` modification by 25th. -/
theorem art461_building_fee_declarations_verified :
    (match evalArt461BuildingFeeDeclaration (.bucharestSector .sector1)
        (.newBuildingFeeContract .lease (some true) (some false) (ymd 2026 5 1) (ymd 2026 5 20) (some true) (some false) none)
        none false with
     | .value r => r.declarant == .grantingPublicLawEntity && r.centralizedContractSummaryRequired &&
         r.contractCopyRequired && r.statutoryDeadlineDay == some (ymd 2026 6 25)
     | _ => false) = true ∧
    (evalArt461BuildingFeeDeclaration (.municipality 1)
        (.newBuildingFeeContract .lease (some true) (some false) (ymd 2026 5 1) (ymd 2026 5 31) (some true) (some false) none)
        none false = .blocked (.disputed 46111)) ∧
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
        (.newBuildingFeeContract .concession (some true) (some false) (ymd 2026 5 1) (ymd 2026 8 31) (some false) (some false) none)
        none false with
     | .value r => r.declarant == .nonPublicLawContractHolder && r.separateValueDocument == .required &&
         r.statutoryDeadlineDay == some (ymd 2026 6 25)
     | _ => false) = true ∧
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
        (.newBuildingFeeContract .concession (some true) (some false) (ymd 2026 5 1) (ymd 2028 5 1) (some true) (some false) none)
        none false with
     | .value r => r.declarant == .nonPublicLawContractHolder &&
         r.feeCommencementOrChangeDay == some (ymd 2027 1 1) &&
         r.statutoryDeadlineDay == some (ymd 2026 6 1)
     | _ => false) = true ∧
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
        (.buildingFeeModificationEventArt461_13 (ymd 2026 12 10) (some true)) none false with
     | .value r => r.declarant == .personOwingBuildingFee && r.statutoryDeadlineDay == some (ymd 2027 1 25)
     | _ => false) = true := by
  decide +kernel

/-- **T4 (`Art. 462(1)–(6), (4^1)`)**: Concrete kernel checks for multi-building local-budget aggregation
    (`30 + 30 = 60 > 50` -> two instalments; separate sector excluded), Bucharest CGMB bonificatie
    exclusivity, odd-leu split (`67 -> 34 + 33`, `exactEqualHalfLei = 33.50`), and building fee
    `< 1 month`, `= 1 month` gap, `> 1 month ≤ 1 year`, and `> 1 year` (`462(4^1)` without 50-lei collapse). -/
theorem art462_schedules_verified :
    -- 1. Two buildings in Sector 1 (30 + 30 = 60 > 50 -> two instalments 30 + 30), Sector 2 (100) excluded!
    (match evalArt462BuildingTaxSchedule 2026 .naturalPerson (.bucharestSector .sector1) (some true)
        [⟨.bucharestSector .sector1, 30⟩, ⟨.bucharestSector .sector1, 30⟩, ⟨.bucharestSector .sector2, 100⟩]
        ⟨none, none, none, none⟩ with
     | .value r => r.includedBuildingCount == 2 && r.excludedOtherBudgetBuildingCount == 1 &&
         r.cumulativeRoundedTaxLei == 60 && r.bonusAuthority == .bucharestGeneralCouncil &&
         match r.schedule with
         | .twoInstalments 30 _ _ 30 _ _ => true
         | _ => false
     | _ => false) = true ∧
    -- 2. Bucharest sector council enacting bonificatie MUST conflict (.conflict 46202 46202)!
    (evalArt462BuildingTaxSchedule 2026 .legalPerson (.bucharestSector .sector1) (some true)
        [⟨.bucharestSector .sector1, 1000⟩]
        ⟨some true, some .bucharestSectorCouncil, some (10 / 100), some (ymd 2026 3 10)⟩
      = .blocked (.conflict 46202 46202)) ∧
    -- 3. Cumulative 45 lei <= 50 -> single payment by 31 March; 67 lei -> 34 + 33 with exactEqualHalfLei = 33.50
    (match evalArt462BuildingTaxSchedule 2026 .naturalPerson (.municipality 1) (some true)
        [⟨.municipality 1, 20⟩, ⟨.municipality 1, 25⟩] ⟨none, none, none, none⟩ with
     | .value r => match r.schedule with | .singlePaymentUpTo50Lei 45 _ _ => true | _ => false
     | _ => false) = true ∧
    (match evalArt462BuildingTaxSchedule 2026 .naturalPerson (.municipality 1) (some true)
        [⟨.municipality 1, 67⟩] ⟨none, none, none, none⟩ with
     | .value r => r.oddLeuSplitApplied && r.exactEqualHalfLei == some (67 / 2) &&
         match r.schedule with | .twoInstalments 34 _ _ 33 _ _ => true | _ => false
     | _ => false) = true ∧
    -- 4. Building fee > 1 year (40 lei annual) under Art. 462(4^1): two instalments 20 + 20 (NOT collapsed to 50-lei rule!)
    (match evalArt462BuildingFeeContractSchedule 2026 .concession (.municipality 1)
        (some true) (some false) (ymd 2025 1 1) (ymd 2027 12 31) 40 none (some .para4s1AnnualTwoInstalments)
        ⟨none, none, none, none⟩ (some false) with
     | .value r => r.status == .scheduledAnnualPara4s1 &&
         match r.schedule with | .annualTwoInstalmentsPara4s1 20 _ _ 20 _ _ => true | _ => false
     | _ => false) = true ∧
    -- 5. Building fee = 1 month blocks (.disputed 46205); < 1 month public entity collects & remits
    (evalArt462BuildingFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2026 5 1) (ymd 2026 5 31) 1200 none none ⟨none, none, none, none⟩ (some false)
      = .blocked (.disputed 46205)) ∧
    (match evalArt462BuildingFeeContractSchedule 2026 .lease (.municipality 1)
        (some true) (some false) (ymd 2026 5 1) (ymd 2026 5 15) 3650 none none ⟨none, none, none, none⟩ (some false) with
     | .value r => r.status == .scheduledMonthlyPublicCollectorPara6 && r.publicEntityMustCollectAndRemit &&
         r.totalPayableLei == 150
     | _ => false) = true := by
  decide +kernel

/-- **U5 (`Art. 461(14)`)**: OCPI registration evidence never changes a building tax or building fee declaration. -/
theorem art461_14_declaration_independent_of_ocpi
    (t : BuildingTerritory) (ev : Art461DeclarationEvent) (fev : Art461FeeDeclarationEvent)
    (p e : Bool) (o₁ o₂ : Option Bool) (chk : Option Art461NonDeclarationCheck) :
    evalArt461NewBuildAndDeclaration t ev p o₁ e chk = evalArt461NewBuildAndDeclaration t ev p o₂ e chk ∧
    evalArt461BuildingFeeDeclaration t fev o₁ e = evalArt461BuildingFeeDeclaration t fev o₂ e :=
  ⟨rfl, rfl⟩

/-- **U6 (`Art. 461(15)`, `HG 1/2016 Titlul IX pct. 56`)**: an exemption or reduction never changes a building tax
    or building fee declaration. -/
theorem art461_15_declaration_independent_of_exemption
    (t : BuildingTerritory) (ev : Art461DeclarationEvent) (fev : Art461FeeDeclarationEvent)
    (p e₁ e₂ : Bool) (o : Option Bool) (chk : Option Art461NonDeclarationCheck) :
    evalArt461NewBuildAndDeclaration t ev p o e₁ chk = evalArt461NewBuildAndDeclaration t ev p o e₂ chk ∧
    evalArt461BuildingFeeDeclaration t fev o e₁ = evalArt461BuildingFeeDeclaration t fev o e₂ :=
  ⟨rfl, rfl⟩

/-- **T5 (`Art. 461(1), (1^1), (4)–(6), (10)`)**: evidence that does not establish a result is never certified
    as tax not owed, tax owed by the lessor, or a 30% surcharge. -/
theorem art461_unestablished_results_verified :
    -- Finding on 2026-01-15: HG pct. 55(2) may still charge 2026 from the erection year
    evalArt461OwnershipAndEventLiability 2026 (.commune 4)
      (.officialFindingWithoutPermitArt461_1_1_b (some true) (some true) (ymd 2026 1 15)) =
      .blocked (.disputed 461102) ∧
    evalArt461OwnershipAndEventLiability 2026 (.commune 4)
      (.officialFindingWithUnexpiredPermitArt461_1_1_a (some false) (some true) (some true) (ymd 2025 6 15) true) =
      .blocked (.disputed 461102) ∧
    evalArt461OwnershipAndEventLiability 2025 (.commune 4)
      (.officialFindingWithoutPermitArt461_1_1_b (some true) (some true) (ymd 2024 6 15)) =
      .blocked (.beforeCoverage (ymd 2026 1 1)) ∧
    evalArt461OwnershipAndEventLiability 2024 (.commune 4)
      (.officialFindingWithoutPermitArt461_1_1_b (some true) (some true) (ymd 2023 6 15)) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- Bought and sold inside 2026: neither liable nor the 31 December seller, no tax from 2027
    (match evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
        (.ordinaryOwnership (some ⟨ymd 2026 2 1, none⟩) (some (ymd 2026 6 15))) with
     | .value r => !r.liableInFiscalYear && r.liableParty == .noneNotLiableForFiscalYear &&
         r.effectiveTaxStartOrChangeDay == none
     | _ => false) = true ∧
    evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
      (.ordinaryOwnership (some ⟨ymd 2020 1 1, some (ymd 2024 5 1)⟩) (some (ymd 2026 6 15))) =
      .blocked (.conflict 46105 46101) ∧
    -- Lease signed in 2026: the 31 December 2025 owner owes 2026, whoever that was
    (match evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
        (.financialLeasingArt461_10 (ymd 2026 5 10) none) with
     | .value r => r.liableParty == .ownerOnDec31PriorYear && r.effectiveTaxStartOrChangeDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    -- The surcharge needs an undeclared building and OUG 7/2026 in force
    evalArt461NewBuildAndDeclaration (.municipality 1) (.buildingDemolitionArt461_7 (ymd 2026 3 1) true)
      false none false (some ⟨ymd 2026 12 10, ymd 2026 12 1, 1000⟩) = .blocked (.conflict 46104 46102) ∧
    evalArt461NewBuildAndDeclaration (.municipality 1) (.acquisitionByDeedJudgmentOrFiducie (ymd 2025 1 10))
      false none false (some ⟨ymd 2025 12 1, ymd 2025 12 1, 1000⟩) = .blocked (.missing [.historicalText 46100 400]) ∧
    -- Residential value doubled: Art. 461(6) and HG pct. 57(e) diverge
    evalArt461NewBuildAndDeclaration (.municipality 1)
      (.buildingModificationArt461_6 false (ymd 2026 4 10) 100000 200000) false none false none =
      .blocked (.disputed 46106) := by
  decide +kernel

/-- **T6 (`Art. 461(11)–(12)`, `HG pct. 15(2), 19 D, 59, 60(2)`)**: first private counterparty, repeated short
    intervals over a longer span, and decisive exclusions with the remaining evidence unknown. -/
theorem art461_fee_declarant_verified :
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
        (.newBuildingFeeContract .lease (some true) (some false) (ymd 2026 10 1) (ymd 2026 11 4) none (some false) (some true))
        none false with
     | .value r => r.declarant == .grantingPublicLawEntity && r.centralizedContractSummaryRequired &&
         r.separateValueDocument == .requiredOnlyIfContractOmitsValue &&
         r.statutoryDeadlineDay == some (ymd 2026 11 25)
     | _ => false) = true ∧
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
        (.newBuildingFeeContract .lease (some true) (some false) (ymd 2026 5 1) (ymd 2026 8 31) none (some true) none)
        none false with
     | .value r => !r.declarationRequired && r.declarant == .firstPrivateCounterpartyNotSubholder
     | _ => false) = true ∧
    evalArt461BuildingFeeDeclaration (.municipality 1)
      (.newBuildingFeeContract .lease (some true) (some false) (ymd 2026 5 1) (ymd 2026 8 31) none none none)
      none false = .blocked (.missing [FactKey.inputFact "event_new_building_fee_contract_is_subsequent_private_subtransfer" []]) ∧
    (match evalArt461BuildingFeeDeclaration (.municipality 1)
        (.newBuildingFeeContract .lease none (some true) (ymd 2026 5 1) (ymd 2026 8 31) none none none) none false with
     | .value r => r.declarant == .noneNotBuildingFee
     | _ => false) = true := by
  decide +kernel

/-- **T7 (`Art. 462(2), (4^1)–(6)`, `Art. 461(12^1)`, `HG pct. 19`)**: long-term readings, entry-year exclusion,
    full-year discount on every schedule, whole-contract hours, partial months and the 2032 calendar edge. -/
theorem art462_fee_contract_regimes_verified :
    let fee := fun (fy : Nat) (cStart cEnd : Day) (annual : Rat) (hours : Option Rat)
        (policy : Option Art462LongTermPolicy) (bonif : BuildingBonusContext) (repeated : Option Bool)
        (allocs : Option (List BuildingFeeMonthlyHours)) =>
      evalArt462BuildingFeeContractSchedule fy .lease (.municipality 1) (some true) (some false)
        cStart cEnd annual hours policy bonif (some false) repeated allocs
    let paid := fun (v : Verdict Art462BuildingFeeContractResult) =>
      match v with | .value r => some (r.totalPayableLei, r.bonusAmountLei) | _ => none
    let tenPct : BuildingBonusContext := ⟨some true, some .localCouncil, some (10 / 100), some (ymd 2026 1 10)⟩
    -- Ongoing contract over one year needs the legal reading
    fee 2026 (ymd 2025 1 1) (ymd 2027 12 31) 40 none none {} none none = .blocked (.conflict 46241 46205) ∧
    -- Entry year owes nothing under either reading, 1 January included
    paid (fee 2026 (ymd 2026 1 1) (ymd 2028 3 23) 1200 none (some .para4s1AnnualTwoInstalments) {} none none) = some (0, 0) ∧
    paid (fee 2026 (ymd 2026 3 24) (ymd 2028 3 23) 1200 none (some .para5MonthlyBy25th) {} none none) = some (0, 0) ∧
    -- Full-year advance discount on one-year and long monthly contracts, on the same principal as twelve claims
    paid (fee 2026 (ymd 2026 1 1) (ymd 2026 12 31) 1200 none none tenPct none none) = some (1080, 120) ∧
    paid (fee 2026 (ymd 2025 2 1) (ymd 2027 1 31) 1200 none (some .para5MonthlyBy25th) tenPct none none) = some (1080, 120) ∧
    paid (fee 2026 (ymd 2026 1 1) (ymd 2026 12 31) 67 none none {} none none) = some (72, 0) ∧
    paid (fee 2026 (ymd 2026 1 1) (ymd 2026 12 31) 67 none none tenPct none none) = some (65, 7) ∧
    -- HG pct. 19 B: 23 March days give 3650 × 23 / 365 = 230 after two months of 304.17
    paid (fee 2026 (ymd 2024 3 24) (ymd 2026 3 23) 3650 none (some .para5MonthlyBy25th) {} none none) = some (838, 0) ∧
    -- Four hours over New Year are never billed twice
    fee 2026 (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} none none =
      .blocked (.missing [FactKey.inputFact "monthly_hour_allocations" []]) ∧
    paid (fee 2026 (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} none (some [⟨2026, 12, 1⟩, ⟨2027, 1, 3⟩])) = some (1, 0) ∧
    paid (fee 2027 (ymd 2026 12 31) (ymd 2027 1 1) 8760 (some 4) none {} none (some [⟨2026, 12, 1⟩, ⟨2027, 1, 3⟩])) = some (3, 0) ∧
    -- HG pct. 19 D: 2 hours, 3 days a week, 5 weeks
    fee 2026 (ymd 2026 10 1) (ymd 2026 11 4) 8760 (some 30) none {} none none =
      .blocked (.missing [FactKey.inputFact "repeated_short_intervals_under_one_month" []]) ∧
    paid (fee 2026 (ymd 2026 10 1) (ymd 2026 11 4) 8760 (some 30) none {} (some true) (some [⟨2026, 10, 26⟩, ⟨2026, 11, 4⟩])) = some (30, 0) ∧
    fee 2026 (ymd 2026 8 1) (ymd 2026 8 21) 8760 none none {} (some true) none =
      .blocked (.missing [FactKey.inputFact "contract_hours_opt" []]) ∧
    -- Annual 2032 instalments never consult the January 2033 holiday table
    paid (fee 2032 (ymd 2031 1 1) (ymd 2033 12 31) 48 none (some .para4s1AnnualTwoInstalments) {} none none) = some (48, 0) := by
  decide +kernel

theorem art461_462_missing_facts_checks :
    (evalArt461OwnershipAndEventLiability 2026 (.municipality 1) (.ordinaryOwnership none none)
      = .blocked (.missing [FactKey.inputFact "scenario_ordinary_ownership_owned_interval_first_date" []])) ∧
    (evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
        (.officialFindingWithoutPermitArt461_1_1_b none (some true) (ymd 2025 10 1))
      = .blocked (.missing [FactKey.inputFact "scenario_official_finding_without_permit_art461_1_1_b_found_by_urbanism_or_mayor_designee" []])) ∧
    (evalArt461OwnershipAndEventLiability 2026 (.municipality 1)
        (.cadastralAreaDiscrepancyArt461_9 100 120 (some true) none)
      = .blocked (.missing [FactKey.inputFact "scenario_cadastral_area_discrepancy_art461_9_ocpi_registration_date" []])) ∧
    (evalArt461NewBuildAndDeclaration (.municipality 1)
        (.newBuildUnfinishedPermitExpiredArt461_3_c (ymd 2026 5 1) none (some false) none none 100 false)
        false none false none
      = .blocked (.missing [FactKey.inputFact "event_new_build_unfinished_permit_expired_art461_3_c_extension_requested" []])) ∧
    (evalArt461BuildingFeeDeclaration (.municipality 1)
        (.buildingFeeModificationEventArt461_13 (ymd 2026 5 1) none) none false
      = .blocked (.missing [FactKey.inputFact "event_building_fee_modification_event_art461_13_contract_subject_to_building_fee" []])) ∧
    (evalArt462BuildingTaxSchedule 2026 .naturalPerson (.municipality 1) none [] {}
      = .blocked (.missing [FactKey.inputFact "all_owned_buildings_in_target_budget_included" []])) ∧
    (evalArt462BuildingTaxSchedule 2026 .naturalPerson (.municipality 1) (some true)
        [⟨.municipality 1, 1000⟩] ⟨none, none, none, some (ymd 2026 3 10)⟩
      = .blocked (.missing [FactKey.inputFact "bonus_competent_council_adopted" []])) ∧
    (evalArt462BuildingTaxSchedule 2026 .naturalPerson (.municipality 1) (some true)
        [⟨.municipality 1, 1000⟩] ⟨some true, some .localCouncil, none, some (ymd 2026 3 10)⟩
      = .blocked (.missing [FactKey.inputFact "bonus_council_rate_pct" []])) := by
  decide +kernel

end RoFiscal.Articles.Art461_462
