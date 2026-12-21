-- ABOUTME: Gold Lean 4 formalization of Romanian Fiscal Code Arts. 83, 85, 89, 91, 92, 93, 95, 95^1, 96, 96^1, 97^1 & 98.
-- ABOUTME: Covers rental scope, short-term rooms FX/records, investment scope/exemptions, derivatives, intermediary & gold duties, direct annual gain, and foreign-market corporate bond interest.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Articles.Art84
import RoFiscal.Articles.Art94_97
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Investment

namespace RoFiscal.Articles.PitSscResidual

namespace BlockId
def outOfScopeCeiBeforeStart : Nat := 2022026
end BlockId

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Articles.Art83_98

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Corpus Citation Pinning (10 Dec 2026 Snapshot — `RoFiscal.Generated.CF.T05`)
-/

private def art83_98Citations : List Cite :=
  [ ⟨8300, 100, 2945537839606864332319557702130762437757923563512806845073261488269616555376⟩
  , ⟨8300, 200, 33603894773161133634083003447876757564006947828634306664849812633259662242573⟩
  , ⟨8300, 300, 98059444221463560877809609928770068813185002910324716121685236091383104085507⟩
  , ⟨8300, 400, 781482292746398566223611907625724734817562327937919204988084243438893271203⟩
  , ⟨8300, 500, 28298151033936161865120621803178494949024929695605799002551899028314322057537⟩
  , ⟨8300, 600, 22250323743906335897970951534556351373318278191487341226221801315925495263868⟩
  , ⟨8500, 100, 9639577088468810858897338384465960200178375600973470435359702341060429116419⟩
  , ⟨8500, 200, 9720579862132360540880467551935961636626472303006890249384474585385527386473⟩
  , ⟨8500, 300, 69426117719503359577082284597849901433539300078464069181724635330861159913119⟩
  , ⟨8500, 400, 41426761450460723357780802545382552665950695210178918905057620895029344272068⟩
  , ⟨8500, 500, 45421103817217384109409481841310542457425334756400444264585614971892034305271⟩
  , ⟨8500, 600, 68244460021621361404554081562693958801933208613606404641359877109582194777022⟩
  , ⟨8500, 700, 31436278890242135384618903974166012931736545356839435310999967531539879945892⟩
  , ⟨8500, 800, 59494821624575293910833017456292723709036872085387724039676297431879643308457⟩
  , ⟨8500, 900, 68674699134217312317004135559059955321725664216331705763511294533429343712930⟩
  , ⟨8500, 1000, 95777183725417845084322132933678777207577284990922160493179673868478636589934⟩
  , ⟨8500, 1100, 87085426747490192238106469270999405003235841605531825746157097525793239893153⟩
  , ⟨8900, 0, 44948969264199774592532204087472335040697766312368827707972954781869112987795⟩
  , ⟨9100, 0, 57494517634706746243972336767813406044165910537263274603187305915452777840029⟩
  , ⟨9200, 0, 46681477303013981931297904856386341408136465827562590108239478709451370165058⟩
  , ⟨9300, 100, 54487467207508325730674488499487492371707766173040297938680261672550828932944⟩
  , ⟨9300, 200, 80087270827178276304767558215621924412212839906885242107907306862843876830744⟩
  , ⟨9500, 100, 111500976753961931209310655777419721292314726855807139785308132024144468872993⟩
  , ⟨9500, 200, 4098852100894944714244160470813639823250585578788318009329839590382959085123⟩
  , ⟨9500, 300, 99579646130339806938761615286850217668138277798348667678691622030719759171948⟩
  , ⟨9500, 400, 53631195041226492490064933223847300219229062308267821540463761700752454214727⟩
  , ⟨9500, 500, 56931475571196722079675195386588950209062812411432878825759796673283342372757⟩
  , ⟨9501, 100, 83275269168957615654950413356878716547436131305226935054103159980278514813119⟩
  , ⟨9501, 200, 6461513083705666164849932737557374185898910302305331372400620190127585698177⟩
  , ⟨9501, 300, 31286432427337223517910537672037869776297112356604266078558078077213212301954⟩
  , ⟨9600, 100, 39033493366996508404522007597650541529149577352066712102427768289028006764162⟩
  , ⟨9600, 200, 73272749657335933792151452339952597420702604876007904449009233256662477125977⟩
  , ⟨9601, 100, 43561321877458297470856346274548109159851095689836052531614921760581700390874⟩
  , ⟨9601, 200, 11691660614103752106570834936361445091166395550201318673403116038034941677834⟩
  , ⟨9701, 100, 82419905908528888560031750437238062407315264694519752281091987564987611373396⟩
  , ⟨9701, 200, 88066822306029846739603260523355686442080271815751801440219273638820445507824⟩
  , ⟨9800, 0, 73588141960340414976319442005167221205392340350815146937500736470492369773758⟩
  ]

theorem art83_98_citations_match_corpus :
    art83_98Citations.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-!
## 2. Typed Blocker Identifiers & Exact Calendar / Arithmetic Helpers
-/

private def scopeIdArt83BadStayChronology : Nat := 8300101
private def scopeIdArt83DuplicateDwelling : Nat := 8300201
private def scopeIdArt85ExcludedOperator : Nat := 8500101
private def scopeIdArt85InvalidRoomCount : Nat := 8500102
private def scopeIdArt85ReceiptOutOfYear : Nat := 8500201
private def scopeIdArt85CommissionExceedsGross : Nat := 8500301
private def scopeIdArt85InvalidFxRate : Nat := 8500401
private def scopeIdArt85InvalidActiveDays : Nat := 8500501
private def scopeIdArt93IncompatibleExemption : Nat := 9300101
private def scopeIdArt95OpOutOfYear : Nat := 9500101
private def scopeIdArt95PrincipalExceedsFlow : Nat := 9500301
private def scopeIdArt95NoSupportingDocs : Nat := 9500201
private def scopeIdArt96s1NonQualifyingEntity : Nat := 9601101
private def scopeIdArt96s1TxOutOfYear : Nat := 9601102
private def scopeIdArt96s1InstrumentMismatch : Nat := 9601103
private def scopeIdArt96IntermediatedExcluded : Nat := 9600101
private def scopeIdArt96TxOutOfYear : Nat := 9600102
private def scopeIdArt97s1OutsideScope : Nat := 9701101
private def scopeIdArt97s1BadPaymentDates : Nat := 9701102

/-- HG 1/2016 Title IV pt. 4 rounds the annual base to lei before applying the rate.
    Keep the unrounded income for deductions and for reconciling net cash proceeds. -/
private def annualPitBaseBani (amount : Rat) : Nat :=
  (roundArt66HalfDownRat amount).toNat

private theorem bindVerdict_eq_value {α β : Type} {v : Verdict α} {f : α → Verdict β} {res : β}
    (h : Core.Verdict.bind v f = .value res) : ∃ x, v = .value x ∧ f x = .value res := by
  cases v with
  | value x => exact ⟨x, rfl, h⟩
  | blocked b => simp [Core.Verdict.bind] at h
  | ask q y n => simp [Core.Verdict.bind] at h

private def dayInYear (year : Nat) (d : Day) : Bool :=
  let y : Int := (year : Int)
  decide (ymd y 1 1 ≤ d && d ≤ ymd y 12 31)

private def monthly25DueDateVerdict (eventDay : Day) : Verdict Day :=
  let (y, m, _) := Core.dayToYmd eventDay
  if m == 11 then
    evalPrevWorkingDayVerdict (ymd y 12 21)
  else if m == 12 then
    evalNextWorkingDayVerdict (ymd (y + 1) 1 25)
  else
    evalNextWorkingDayVerdict (ymd y (m + 1) 25)

private def art132s2AnnualDueDateVerdict (incomeYear : Nat) : Verdict Day :=
  let filingYear : Int := ((incomeYear + 1 : Nat) : Int)
  let lastFebDay : Nat := if isLeapYear filingYear then 29 else 28
  evalNextWorkingDayVerdict (ymd filingYear 2 lastFebDay)

private def ratNonnegLocal (x : Rat) : Rat :=
  if x ≤ 0 then 0 else x

private def rate30Pct : Rate := ⟨30, 100, by decide⟩
private def rate70Pct : Rate := ⟨70, 100, by decide⟩

/-!
## 3. Articles 83(1)-(4),(6) & 89 — Rental Scope, Multi-Dwelling Short-Term Aggregation & Chapter XI Routing
-/

/-- Legal capacity of the individual obtaining rental proceeds (`Art. 83(1)-(2)`). -/
inductive Art83HolderCapacity where
  | owner
  | usufructuary
  | otherLawfulHolder
  | notLawfulHolder
  | unknownHolderCapacity
deriving DecidableEq, Repr

/-- Underlying rental transaction category (`Art. 83(1)-(5)` & `HG 1/2016 Titlul IV pct. 19`). -/
inductive Art83RentalNature where
  | ordinaryLeaseImmovable
  | ordinaryLeaseMovable
  | sublease
  | agriculturalLease
  | shortTermPersonalRooms
  | legalEntityTenantLease
  | independentActivityBusiness
deriving DecidableEq, Repr

/-- One guest stay in a personal-dwelling room during the calendar year (`Art. 83(3)`). -/
structure Art83GuestStayRecord where
  guestId : Nat
  roomId : Nat
  checkInDay : Day
  checkOutDay : Day
  hasFractionalDay : Bool
deriving DecidableEq, Repr

/-- One personal dwelling in which rooms are let short-term during the fiscal year (`Art. 83(2)-(4)`). -/
structure Art83DwellingShortTermRecord where
  dwellingId : Nat
  isPersonalDwelling : Option Bool
  roomsLetShortTermCount : Nat
  stays : List Art83GuestStayRecord
deriving DecidableEq, Repr

/-- Classification outcome for `evalArt83RentalScopeAndShortTerm` (`Arts. 83(1)-(4),(6)` & `89`). -/
inductive Art83TaxationRoute where
  | ordinaryRentalChapterXI
  | legalEntityWithholdingArt84s1
  | agriculturalLeaseWithholdingArt84
  | shortTermRoomsArt85
  | reclassifiedIndependentArt68s3
  | excludedIndependentActivity
  | excludedNonLawfulHolder
  | excludedNonPersonalDwelling
  | exceeds30DayContinuousStayOrdinaryRental
  | needsHolderCapacityEvidence
  | needsPersonalDwellingEvidence
  | needsStayDurationEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt83RentalScopeAndShortTerm`. -/
structure Art83RentalScopeFacts where
  incomeYear : Nat
  holderCapacity : Art83HolderCapacity
  rentalNature : Art83RentalNature
  dwellings : List Art83DwellingShortTermRecord
deriving DecidableEq, Repr

/-- Output of `evalArt83RentalScopeAndShortTerm`. -/
structure Art83RentalScopeResult where
  taxationRoute : Art83TaxationRoute
  isArt83RentalIncome : Option Bool
  qualifiesShortTermRoomsArt85 : Option Bool
  reclassifiedToArt68s3 : Option Bool
  totalDistinctShortTermRooms : Nat
  maxUninterruptedGuestStayDays : Option Nat
  appliesChapterXIArt89 : Option Bool
  leaseRegistrationRequiredArt83s5 : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def hasDuplicateNat : List Nat → Bool
  | [] => false
  | x :: xs => xs.any (fun y => x == y) || hasDuplicateNat xs

private def insertStayByCheckIn (s : Art83GuestStayRecord) :
    List Art83GuestStayRecord → List Art83GuestStayRecord
  | [] => [s]
  | t :: ts => if s.checkInDay ≤ t.checkInDay then s :: t :: ts else t :: insertStayByCheckIn s ts

private def sortStaysByCheckIn : List Art83GuestStayRecord → List Art83GuestStayRecord
  | [] => []
  | s :: ss => insertStayByCheckIn s (sortStaysByCheckIn ss)

/-- End-exclusive interval. A checkout-day fraction occupies that day, even for
    same-day stays. Expand the fraction before clipping to the calendar year. -/
private def clippedStayBounds (jan1 dec31 : Day) (s : Art83GuestStayRecord) : Day × Day :=
  let finish := if s.hasFractionalDay || s.checkInDay == s.checkOutDay then
      s.checkOutDay + 1
    else s.checkOutDay
  (max jan1 s.checkInDay, min (dec31 + 1) finish)

/-- Art. 83(3) counts the union of uninterrupted occupied days for one guest and room.
    An overlapping booking cannot add a day already counted, or bridge an empty night. -/
private def maxMergedDaysForPair (jan1 dec31 : Day) (sorted : List Art83GuestStayRecord) : Nat :=
  let rec go (curStart curEnd : Day) (best : Nat) : List Art83GuestStayRecord → Nat
    | [] => max best (curEnd - curStart).toNat
    | s :: rest =>
        let (lo, hi) := clippedStayBounds jan1 dec31 s
        if lo ≤ curEnd then
          go curStart (max curEnd hi) best rest
        else
          go lo hi (max best (curEnd - curStart).toNat) rest
  match sorted with
  | [] => 0
  | s :: rest =>
      let (lo, hi) := clippedStayBounds jan1 dec31 s
      go lo hi 0 rest

private def maxUninterruptedStayInDwelling (year : Nat) (stays : List Art83GuestStayRecord) : Nat :=
  let y : Int := (year : Int)
  let jan1 := ymd y 1 1
  let dec31 := ymd y 12 31
  stays.foldl (fun best s =>
    let pairStays := sortStaysByCheckIn (stays.filter (fun t => t.guestId == s.guestId && t.roomId == s.roomId))
    Nat.max best (maxMergedDaysForPair jan1 dec31 pairStays)) 0

private def maxUninterruptedStayAcrossDwellings (year : Nat) (dwellings : List Art83DwellingShortTermRecord) : Nat :=
  dwellings.foldl (fun best d => Nat.max best (maxUninterruptedStayInDwelling year d.stays)) 0

private def stayIsInvalidOrOutsideYear (year : Nat) (s : Art83GuestStayRecord) : Bool :=
  let y : Int := (year : Int)
  let jan1 := ymd y 1 1
  let dec31 := ymd y 12 31
  let (lo, hi) := clippedStayBounds jan1 dec31 s
  decide (s.checkOutDay < s.checkInDay ∨ hi ≤ lo)

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 83(1)-(4)` & `Art. 89` (+ `HG 1/2016 Titlul IV pct. 19`).
    - Classifies personal-property rental proceeds by lawful holder capacity, excluding independent-activity
      business income (`Art. 83(1)`).
    - Aggregates short-term let rooms across all personal dwellings in the fiscal year (`Art. 83(2)`),
      derives per-dwelling `(guestId, roomId)` calendar-year continuous stays merging contiguous/back-to-back
      bookings and counting fractional days and year-end nights accurately (`Art. 83(3)`), and prioritizes
      mandatory `> 7` rooms reclassification to `Art. 68^3` (`Art. 83(4)`) before reverting `≤ 7` rooms with
      `> 30`-day stays to ordinary Chapter XI rental (`Art. 89`).
    - Blocks an income year before `firstCoveredIncomeYear` with `.beforeCoverage`, for every kind of letting. -/
def evalArt83RentalScopeAndShortTerm (inp : Art83RentalScopeFacts) : Verdict Art83RentalScopeResult :=
  let totalRooms := if inp.rentalNature == .shortTermPersonalRooms then
      inp.dwellings.foldl (fun acc d => acc + d.roomsLetShortTermCount) 0
    else 0
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else
  match inp.holderCapacity with
  | .unknownHolderCapacity =>
      .value {
        taxationRoute := .needsHolderCapacityEvidence
        isArt83RentalIncome := none
        qualifiesShortTermRoomsArt85 := none
        reclassifiedToArt68s3 := none
        totalDistinctShortTermRooms := totalRooms
        maxUninterruptedGuestStayDays := none
        appliesChapterXIArt89 := none
        leaseRegistrationRequiredArt83s5 := none
        missingFacts := [.inputFact "inp_holder_capacity" []] }
  | .notLawfulHolder =>
      .value {
        taxationRoute := .excludedNonLawfulHolder
        isArt83RentalIncome := some false
        qualifiesShortTermRoomsArt85 := some false
        reclassifiedToArt68s3 := some false
        totalDistinctShortTermRooms := totalRooms
        maxUninterruptedGuestStayDays := none
        appliesChapterXIArt89 := some false
        leaseRegistrationRequiredArt83s5 := some false }
  | .owner | .usufructuary | .otherLawfulHolder =>
      match inp.rentalNature with
      | .independentActivityBusiness =>
          .value {
            taxationRoute := .excludedIndependentActivity
            isArt83RentalIncome := some false
            qualifiesShortTermRoomsArt85 := some false
            reclassifiedToArt68s3 := some false
            totalDistinctShortTermRooms := 0
            maxUninterruptedGuestStayDays := none
            appliesChapterXIArt89 := some false
            leaseRegistrationRequiredArt83s5 := some false }
      | .ordinaryLeaseImmovable | .ordinaryLeaseMovable | .sublease =>
          .value {
            taxationRoute := .ordinaryRentalChapterXI
            isArt83RentalIncome := some true
            qualifiesShortTermRoomsArt85 := some false
            reclassifiedToArt68s3 := some false
            totalDistinctShortTermRooms := 0
            maxUninterruptedGuestStayDays := none
            appliesChapterXIArt89 := some true
            leaseRegistrationRequiredArt83s5 := some true }
      | .legalEntityTenantLease =>
          .value {
            taxationRoute := .legalEntityWithholdingArt84s1
            isArt83RentalIncome := some true
            qualifiesShortTermRoomsArt85 := some false
            reclassifiedToArt68s3 := some false
            totalDistinctShortTermRooms := 0
            maxUninterruptedGuestStayDays := none
            appliesChapterXIArt89 := some false
            leaseRegistrationRequiredArt83s5 := some true }
      | .agriculturalLease =>
          .value {
            taxationRoute := .agriculturalLeaseWithholdingArt84
            isArt83RentalIncome := some true
            qualifiesShortTermRoomsArt85 := some false
            reclassifiedToArt68s3 := some false
            totalDistinctShortTermRooms := 0
            maxUninterruptedGuestStayDays := none
            appliesChapterXIArt89 := some false
            leaseRegistrationRequiredArt83s5 := some false }
      | .shortTermPersonalRooms =>
          if inp.incomeYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 7, Art. XIII(2)(b) (Art. 83)
            .blocked (.missing [.historicalText 83 2])
          else if hasDuplicateNat (inp.dwellings.map (fun d => d.dwellingId)) then
            .blocked (.conflict scopeIdArt83DuplicateDwelling 8302)
          else if inp.dwellings.any (fun d => d.stays.any (stayIsInvalidOrOutsideYear inp.incomeYear)) then
            .blocked (.conflict scopeIdArt83BadStayChronology 8303)
          else if inp.dwellings.any (fun d =>
              decide (d.roomsLetShortTermCount < (d.stays.map (·.roomId)).eraseDups.length)) then
            .blocked (.conflict 8300202 8302)
          else if inp.dwellings.any (fun d => d.isPersonalDwelling.isNone) then
            let missingDwellings :=
              inp.dwellings.zipIdx.filterMap fun (d, idx) =>
                if d.isPersonalDwelling.isNone then
                  some (.inputFact "inp_dwellings_is_personal_dwelling" [idx])
                else none
            .value {
              taxationRoute := .needsPersonalDwellingEvidence
              isArt83RentalIncome := none
              qualifiesShortTermRoomsArt85 := none
              reclassifiedToArt68s3 := none
              totalDistinctShortTermRooms := totalRooms
              maxUninterruptedGuestStayDays := none
              appliesChapterXIArt89 := none
              leaseRegistrationRequiredArt83s5 := none
              missingFacts := missingDwellings }
          else if inp.dwellings.any (fun d => d.isPersonalDwelling == some false) then
            .value {
              taxationRoute := .excludedNonPersonalDwelling
              isArt83RentalIncome := some true
              qualifiesShortTermRoomsArt85 := some false
              reclassifiedToArt68s3 := some false
              totalDistinctShortTermRooms := totalRooms
              maxUninterruptedGuestStayDays := none
              appliesChapterXIArt89 := some true
              leaseRegistrationRequiredArt83s5 := some true }
          else
            let missingStays := inp.dwellings.any (fun d => d.roomsLetShortTermCount > 0 && d.stays.isEmpty)
            if totalRooms == 0 || (missingStays && totalRooms ≤ 7) then
              .value {
                taxationRoute := .needsStayDurationEvidence
                isArt83RentalIncome := none
                qualifiesShortTermRoomsArt85 := none
                reclassifiedToArt68s3 := none
                totalDistinctShortTermRooms := totalRooms
                maxUninterruptedGuestStayDays := none
                appliesChapterXIArt89 := none
                leaseRegistrationRequiredArt83s5 := none
                missingFacts := [.inputFact "inp_dwellings" []] }
            else
              let maxDays := maxUninterruptedStayAcrossDwellings inp.incomeYear inp.dwellings
              if 7 < totalRooms then
                .value {
                  taxationRoute := .reclassifiedIndependentArt68s3
                  isArt83RentalIncome := some false
                  qualifiesShortTermRoomsArt85 := some false
                  reclassifiedToArt68s3 := some true
                  totalDistinctShortTermRooms := totalRooms
                  maxUninterruptedGuestStayDays := if missingStays then none else some maxDays
                  appliesChapterXIArt89 := some false
                  leaseRegistrationRequiredArt83s5 := some false }
              else if 30 < maxDays then
                .value {
                  taxationRoute := .exceeds30DayContinuousStayOrdinaryRental
                  isArt83RentalIncome := some true
                  qualifiesShortTermRoomsArt85 := some false
                  reclassifiedToArt68s3 := some false
                  totalDistinctShortTermRooms := totalRooms
                  maxUninterruptedGuestStayDays := some maxDays
                  appliesChapterXIArt89 := some true
                  leaseRegistrationRequiredArt83s5 := some true }
              else
                .value {
                  taxationRoute := .shortTermRoomsArt85
                  isArt83RentalIncome := some true
                  qualifiesShortTermRoomsArt85 := some true
                  reclassifiedToArt68s3 := some false
                  totalDistinctShortTermRooms := totalRooms
                  maxUninterruptedGuestStayDays := if missingStays then none else some maxDays
                  appliesChapterXIArt89 := some false
                  -- The Art. 83(5) short-term registration exception names owners only.
                  leaseRegistrationRequiredArt83s5 := some (inp.holderCapacity != .owner) }

/-!
## 4. Article 85(1)-(2),(4)-(5),(7)-(11) — Short-Term Room Letting FX, Partial-Year, Records & State-Budget D212
-/

/-- Currency denomination of a short-term room-letting receipt (`Art. 85(2),(4)`). -/
inductive Art85CurrencyKind where
  | ron
  | foreignCurrency
deriving DecidableEq, Repr

/-- One itemized cash or in-kind receipt from short-term room letting (`Art. 85(2)-(4)`). -/
structure Art85ReceiptItem where
  receiptDay : Day
  currencyKind : Art85CurrencyKind
  grossAmountMinor : Nat
  platformCommissionRetainedMinor : Nat
  bnrPrevBankingDayRateRon4 : Option Nat
  bnrRateDay : Option Day
deriving DecidableEq, Repr

/-- Evaluation status for `evalArt85ShortTermRoomsAnnual`. -/
inductive Art85AnnualStatus where
  | computedFinalTax
  | needsBnrPrevBankingDayRate
deriving DecidableEq, Repr

/-- Input facts for `evalArt85ShortTermRoomsAnnual` (`Art. 85(1)-(8),(10)-(11)`). -/
structure Art85ShortTermAnnualFacts where
  incomeYear : Nat
  totalShortTermRoomsAcrossDwellings : Nat
  isArt68_3IndependentOperator : Bool
  isPartialOrDiscontinuousYear : Bool
  activeLettingDaysInYear : Nat
  receipts : List Art85ReceiptItem
deriving DecidableEq, Repr

/-- Output of `evalArt85ShortTermRoomsAnnual`. -/
structure Art85ShortTermAnnualResult where
  status : Art85AnnualStatus
  treatedAsFullAnnualIncomeNoProration : Bool
  statutoryGrossReceiptsExactBani : Option Rat
  flatDeduction30ExactBani : Option Rat
  annualNetIncomeExactBani : Option Rat
  finalAnnualPitExactBani : Option Rat
  finalAnnualPitArt66Bani : Option Bani
  requiresIncomeOnlyFiscalRegisterArt85s7 : Option Bool
  exemptFromAccountingObligationsArt85s7 : Option Bool
  requiresOccupancyRecordFormArt85s8 : Option Bool
  requiresD212FilingArt85s10 : Option Bool
  d212AndPaymentDueDay : Option Day
  payableInFullToStateBudgetArt85s11 : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Exact statutory net receipt in RON bani for one `Art. 85(2)-(4)` receipt item after excluding
    retained platform commission (`Art. 85(3)`) and converting foreign currency at BNR's verified
    previous banking-day rate (`Art. 85(4)` — both rate and `bnrRateDay` required for FX). -/
def art85ReceiptNetRonExactBani (item : Art85ReceiptItem) : Option Rat :=
  let netMinor : Nat := item.grossAmountMinor - item.platformCommissionRetainedMinor
  match item.currencyKind with
  | .ron => some (netMinor : Rat)
  | .foreignCurrency =>
      match item.bnrPrevBankingDayRateRon4, item.bnrRateDay with
      | some r4, some _ => some ((netMinor : Rat) * (r4 : Rat) / 10000)
      | _, _ => none

private def art85ReceiptInvalidFx (item : Art85ReceiptItem) : Bool :=
  match item.currencyKind with
  | .ron => false
  | .foreignCurrency =>
      let badRate := match item.bnrPrevBankingDayRateRon4 with
        | some r4 => r4 == 0
        | none => false
      let badDay := match item.bnrRateDay with
        | some rd => decide (item.receiptDay ≤ rd)
        | none => false
      badRate || badDay

private def sumArt85ReceiptsRon : List Art85ReceiptItem → Option Rat
  | [] => some 0
  | item :: rest =>
      match art85ReceiptNetRonExactBani item, sumArt85ReceiptsRon rest with
      | some a, some b => some (a + b)
      | _, _ => none

/-- Public Gold catalog evaluator for `Fiscal Code Art. 85(1)-(2),(4)-(5),(7)-(8),(10)-(11)` (preserving protected
    `Art. 85(3)` and `Art. 85(6)` in `PitSscResidual`; leaving pure ANAF-order delegation `Art. 85(9)` unimplemented).
    - Enforces `2026+` effective year, `1..7` rooms across dwellings, non-`Art. 68^3` status (`Art. 85(1)`),
      and valid calendar-year active letting days consistent with `isPartialOrDiscontinuousYear` (`Art. 85(5)`).
    - Sums cash and in-kind receipts after excluding retained platform commissions (`Art. 85(2)-(3)`),
      requiring a BNR rate and the preceding banking date for foreign-currency receipts (`Art. 85(4)`).
    - Applies 30% flat deduction and 10% final annual PIT (`Art. 85(2),(6)`), establishes income-only
      fiscal register / accounting exemption (`Art. 85(7)`), occupancy record (`Art. 85(8)`),
      D212 filing deadline when gross > 0 (`Art. 85(10)` + `Art. 122(3)`), and state-budget payment (`Art. 85(11)`). -/
def evalArt85ShortTermRoomsAnnual (inp : Art85ShortTermAnnualFacts) : Verdict Art85ShortTermAnnualResult :=
  let yearDays : Nat := if isLeapYear (inp.incomeYear : Int) then 366 else 365
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear || inp.receipts.any (·.receiptDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay) then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if inp.incomeYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 10, Art. XIII(2)(b) (Art. 85)
    .blocked (.missing [.historicalText 85 1])
  else if inp.isArt68_3IndependentOperator || 7 < inp.totalShortTermRoomsAcrossDwellings then
    .blocked (.outOfScope scopeIdArt85ExcludedOperator)
  else if inp.totalShortTermRoomsAcrossDwellings == 0 then
    .blocked (.outOfScope scopeIdArt85InvalidRoomCount)
  else if yearDays < inp.activeLettingDaysInYear ||
      (inp.isPartialOrDiscontinuousYear != decide (inp.activeLettingDaysInYear < yearDays)) ||
      (inp.activeLettingDaysInYear == 0 && !inp.receipts.isEmpty) then
    .blocked (.conflict scopeIdArt85InvalidActiveDays 8505)
  else if inp.receipts.any (fun r => !(dayInYear inp.incomeYear r.receiptDay)) then
    .blocked (.conflict scopeIdArt85ReceiptOutOfYear 8502)
  else if inp.receipts.any (fun r => decide (r.grossAmountMinor < r.platformCommissionRetainedMinor)) then
    .blocked (.conflict scopeIdArt85CommissionExceedsGross 8503)
  else if inp.receipts.any art85ReceiptInvalidFx then
    .blocked (.conflict scopeIdArt85InvalidFxRate 8504)
  -- Check ordinary banking dates against the pinned Romanian calendar.
  -- Exceptional BNR closures require independent evidence outside this calculation.
  else if inp.receipts.any (fun r => r.currencyKind == .foreignCurrency &&
      r.bnrRateDay.any (fun d => r.receiptDay > holidayTableMaxDay ||
        d != prevWorkingDay (r.receiptDay - 1) roHolidaysFullSpan)) then
    .blocked (.outOfScope 8500402)
  else
    -- A positive receipt after commission remains positive at every valid FX rate.
    -- The filing duty and its date are therefore independent of the missing quote.
    let hasIncome := inp.receipts.any (fun r => r.platformCommissionRetainedMinor < r.grossAmountMinor)
    let deadline : Verdict (Option Day) :=
      if hasIncome then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun d => .value (some d)
      else .value none
    Core.Verdict.bind deadline fun dueDay =>
      let gross := sumArt85ReceiptsRon inp.receipts
      let ded := gross.map (· * rate30Pct.toRat)
      let net := gross.bind (fun amount => ded.map (amount - ·))
      let pit := net.map (fun amount => (annualPitBaseBani amount : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat)
      let pit66 := pit.map roundArt66HalfDownRat
      let missingFx : List FactKey :=
        if gross.isSome then []
        else
          (inp.receipts.zipIdx.map fun (r, idx) =>
            if r.currencyKind == .foreignCurrency then
              (if r.bnrPrevBankingDayRateRon4.isNone then
                [.inputFact "inp_receipts_bnr_prev_banking_day_rate_ron4" [idx]]
               else []) ++
              (if r.bnrRateDay.isNone then
                [.inputFact "inp_receipts_bnr_rate_date" [idx]]
               else [])
            else []).flatten
      .value {
        status := if gross.isSome then .computedFinalTax else .needsBnrPrevBankingDayRate
        treatedAsFullAnnualIncomeNoProration := true
        statutoryGrossReceiptsExactBani := gross
        flatDeduction30ExactBani := ded
        annualNetIncomeExactBani := net
        finalAnnualPitExactBani := pit
        finalAnnualPitArt66Bani := pit66
        requiresIncomeOnlyFiscalRegisterArt85s7 := some true
        exemptFromAccountingObligationsArt85s7 := some true
        requiresOccupancyRecordFormArt85s8 := some true
        requiresD212FilingArt85s10 := some hasIncome
        d212AndPaymentDueDay := dueDay
        payableInFullToStateBudgetArt85s11 := pit66.map (fun amount => decide (0 < amount))
        missingFacts := missingFx }

/-!
## 5. Articles 91, 92 & 93(1)-(2) — Investment Income Scope, Romanian Source & Non-Taxable Events
-/

/-- The statutory investment income categories (`Art. 91(a)-(e)` + `HG 1/2016 Titlul IV pct. 22`), and from
    1 January 2027 the sums withdrawn from CEI-D and CEI-S savings and investment accounts
    (`Art. 91(f)`, added by `Legea nr. 202/2026 Art. 19`). -/
inductive Art91InvestmentCategory where
  | dividends
  | interest
  | securitiesNonDerivative
  | financialDerivatives
  | otherFinancialInstruments
  | investmentGoldTransfer
  | legalEntityLiquidation
  | ceiDWithdrawal
  | ceiSWithdrawal
  | outsideArt91
deriving DecidableEq, Repr

/-- Issuer residence status for `Art. 92(a)`. -/
inductive Art92IssuerResidence where
  | romanianResident
  | nonResident
  | unknownIssuerResidence
deriving DecidableEq, Repr

/-- Intermediary qualification for `Art. 92(b)` derivatives. -/
inductive Art92DerivativeIntermediary where
  | roResidentIntermediary
  | nonResidentWithRoPermanentEstablishmentIntermediary
  | nonResidentWithoutRoPermanentEstablishmentOrDirect
  | unknownIntermediary
deriving DecidableEq, Repr

/-- The administrator of the CEI account at which the holder or the heir has the account
    (`Art. 92(c)`, in force from 1 January 2027). -/
inductive Art92CeiAdministratorKind where
  | romanianResident
  | nonResidentWithRomanianPermanentEstablishment
  | nonResidentWithoutRomanianPermanentEstablishment
  | unknownAdministrator
deriving DecidableEq, Repr

/-- Statutory non-taxable investment income events under `Art. 93(1)(a)-(d)`, and from 1 January 2027
    the income realized in a CEI account while it is held (`Art. 93(1)(e)`). -/
inductive Art93s1ExemptionEvent where
  | none
  | publicDebtStateOrUatRepo
  | carMutualAidSocialFundDistribution
  | fondulProprietateaFirstTradeLaw247
  | anrpPaymentTitleCcsdEntitled
  | ceiIncomeDuringHolding
deriving DecidableEq, Repr

/-- Statutory non-taxable transfer/corporate events under `Art. 93(2)(a)-(m)`, and from 1 January 2027
    the transfer of CEI assets to another account of the same type and holder or to the heirs' account
    (`Art. 93(2)(n)`). -/
inductive Art93s2NonTaxableEvent where
  | none
  | inheritanceOrDonationAtAcquisition
  | judicialVoluntaryPartitionOrSeparation
  | directTransferCoOwnershipPartition
  | directTransferBetweenSpouses
  | law165_2013CompensatoryPoints
  | depositaryReceiptConversion
  | preferenceRightsGrantOrSubscription
  | bonusSharesOrNominalIncreaseFromReserves
  | capitalReductionContributionReturn
  | sharePremiumProRataDistribution
  | shareOrBondClassConversion
  | securitiesLendingTransferOrReturn
  | securitiesLendingCollateralTransfer
  | art32_33Reorganization
  | contributionInKindLaw31_1990
  | ceiTransferToSameTypeAccountOrToHeirs
deriving DecidableEq, Repr

/-- Classification outcome for `evalArt91To93InvestmentScopeAndExemptions`. -/
inductive Art91_93Status where
  | taxableInvestmentIncome
  | nonTaxableArt93s1
  | nonTaxableArt93s2
  | outsideArt91InvestmentIncome
  | needsSourceOrEligibilityEvidence
  | exemptCeiWithdrawal
deriving DecidableEq, Repr

/-- Input facts for `evalArt91To93InvestmentScopeAndExemptions`. `incomeDay` is the day the income is
    realized or the operation takes place. `ceiAdministrator` matters only for a CEI account. -/
structure Art91_93ScopeFacts where
  incomeDay : Day
  category : Art91InvestmentCategory
  issuerResidence : Art92IssuerResidence
  derivativeIntermediary : Art92DerivativeIntermediary
  accountOpenedAtQualifyingIntermediary : Option Bool
  claimedArt93s1 : Art93s1ExemptionEvent
  claimedArt93s2 : Art93s2NonTaxableEvent
  isFirstTradeOfShares : Option Bool
  isInitialEntitledHolderOrHeir : Option Bool
  ceiAdministrator : Art92CeiAdministratorKind
deriving DecidableEq, Repr

/-- Output of `evalArt91To93InvestmentScopeAndExemptions`. -/
structure Art91_93ScopeResult where
  status : Art91_93Status
  isInvestmentIncomeArt91 : Bool
  isRomanianSourceArt92 : Option Bool
  isNonTaxableArt93 : Option Bool
  applicableArt93ProvisionCode : Nat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- The case is about a CEI account: a withdrawal, income while the account is held, or a transfer of its assets. -/
private def concernsCeiAccount (inp : Art91_93ScopeFacts) : Bool :=
  inp.category == .ceiDWithdrawal || inp.category == .ceiSWithdrawal ||
  inp.claimedArt93s1 == .ceiIncomeDuringHolding ||
  inp.claimedArt93s2 == .ceiTransferToSameTypeAccountOrToHeirs

/-- Actionable missing evidence for `evalArt91To93InvestmentScopeAndExemptions` (matching Art. 93 eligibility
    and Art. 92 source checks even when an Art. 93 exemption is already settled). -/
private def art91_93MissingFacts (inp : Art91_93ScopeFacts) (st : Art91_93Status) : List FactKey :=
  if st == .needsSourceOrEligibilityEvidence && inp.claimedArt93s1 == .fondulProprietateaFirstTradeLaw247 then
    (if inp.isFirstTradeOfShares.isNone then [.inputFact "inp_is_first_trade_of_shares" []] else []) ++
    (if inp.isInitialEntitledHolderOrHeir.isNone then [.inputFact "inp_is_initial_entitled_holder_or_heir" []] else [])
  else if st == .needsSourceOrEligibilityEvidence &&
      (inp.claimedArt93s1 == .anrpPaymentTitleCcsdEntitled ||
       inp.claimedArt93s2 == .law165_2013CompensatoryPoints) then
    if inp.isInitialEntitledHolderOrHeir.isNone then [.inputFact "inp_is_initial_entitled_holder_or_heir" []] else []
  else if inp.category == .securitiesNonDerivative && inp.issuerResidence == .unknownIssuerResidence then
    [.inputFact "inp_issuer_residence" []]
  else if inp.category == .financialDerivatives && inp.accountOpenedAtQualifyingIntermediary != some false then
    match inp.derivativeIntermediary with
    | .unknownIntermediary => [.inputFact "inp_derivative_intermediary" []]
    | .roResidentIntermediary | .nonResidentWithRoPermanentEstablishmentIntermediary =>
        if inp.accountOpenedAtQualifyingIntermediary.isNone then
          [.inputFact "inp_account_opened_at_qualifying_intermediary" []]
        else []
    | .nonResidentWithoutRoPermanentEstablishmentOrDirect => []
  else if inp.ceiAdministrator == .unknownAdministrator && concernsCeiAccount inp then
    [.inputFact "inp_cei_administrator" []]
  else []

/-- `Art. 92(c)`: CEI income is obtained from Romania when the administrator holding the account is a
    Romanian tax resident or a non-resident with a permanent establishment in Romania. -/
private def art92CeiSourceResult (admin : Art92CeiAdministratorKind) : Option Bool :=
  match admin with
  | .romanianResident | .nonResidentWithRomanianPermanentEstablishment => some true
  | .nonResidentWithoutRomanianPermanentEstablishment => some false
  | .unknownAdministrator => none

/-- `Art. 92(a)` and `(b)`: the source test by the issuer of a security or the intermediary of a derivative. -/
private def art92IssuerOrIntermediarySourceResult (inp : Art91_93ScopeFacts) : Option Bool :=
  match inp.category with
  | .securitiesNonDerivative =>
      match inp.issuerResidence with
      | .romanianResident => some true
      | .nonResident => some false
      | .unknownIssuerResidence => none
  | .financialDerivatives =>
      if inp.accountOpenedAtQualifyingIntermediary == some false then some false
      else
        match inp.derivativeIntermediary with
        | .roResidentIntermediary | .nonResidentWithRoPermanentEstablishmentIntermediary =>
            inp.accountOpenedAtQualifyingIntermediary
        | .nonResidentWithoutRoPermanentEstablishmentOrDirect => some false
        | .unknownIntermediary => none
  | _ => none

/-- `Art. 92`: income is obtained from Romania when one of its letters applies. For a CEI account letter (c)
    comes first, and letters (a) and (b) still apply to a security or a derivative held in the account. -/
private def art92SourceResult (inp : Art91_93ScopeFacts) : Option Bool :=
  let byIssuerOrIntermediary := art92IssuerOrIntermediarySourceResult inp
  if concernsCeiAccount inp then
    match art92CeiSourceResult inp.ceiAdministrator with
    | some true => some true
    | some false =>
        match inp.category with
        | .securitiesNonDerivative | .financialDerivatives => byIssuerOrIntermediary
        | _ => some false
    | none => if byIssuerOrIntermediary == some true then some true else none
  else byIssuerOrIntermediary

private def art93s1CompatibleWithCategory (cat : Art91InvestmentCategory) (ev : Art93s1ExemptionEvent) : Bool :=
  match ev with
  | .none => true
  | .publicDebtStateOrUatRepo =>
      cat == .interest || cat == .securitiesNonDerivative || cat == .otherFinancialInstruments
  | .carMutualAidSocialFundDistribution =>
      cat == .interest
  | .fondulProprietateaFirstTradeLaw247 =>
      cat == .securitiesNonDerivative
  | .anrpPaymentTitleCcsdEntitled =>
      cat == .securitiesNonDerivative || cat == .otherFinancialInstruments
  | .ceiIncomeDuringHolding =>
      -- `Legea nr. 202/2026 Art. 6`: CEI funds go into bonds, shares, UCITS and other listed instruments, never into derivatives.
      cat == .dividends || cat == .interest || cat == .securitiesNonDerivative ||
      cat == .otherFinancialInstruments || cat == .legalEntityLiquidation

private def art93s2CompatibleWithCategory (cat : Art91InvestmentCategory) (ev : Art93s2NonTaxableEvent) : Bool :=
  match ev with
  | .none => true
  | .inheritanceOrDonationAtAcquisition | .judicialVoluntaryPartitionOrSeparation =>
      cat == .securitiesNonDerivative || cat == .otherFinancialInstruments ||
      cat == .investmentGoldTransfer || cat == .financialDerivatives
  | _ =>
      cat == .securitiesNonDerivative || cat == .otherFinancialInstruments

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 91, 92, 93(1) & 93(2)` (+ `HG 1/2016 Titlul IV pct. 22`).
    - Blocks an `incomeDay` before `firstCoveredDay` with `.beforeCoverage`.
    - CEI accounts (`Legea nr. 202/2026 Art. 19 and 20`, in force from 1 January 2027): `Art. 91(f)` withdrawals,
      the `Art. 92(c)` source test by the account administrator, income while the account is held (`Art. 93(1)(e)`)
      and transfers to a same-type account or to the heirs (`Art. 93(2)(n)`). An earlier day blocks with
      `.outOfScope outOfScopeCeiBeforeStart`. A CEI-D withdrawal through a Romanian resident administrator or one with a
      Romanian permanent establishment is taxable (`Art. 96^2`, amount in `PitSscResidual.evalCeiWithdrawal`).
      A CEI-S withdrawal is exempt (`Legea nr. 202/2026 Art. 3(1)(a)`), and so is any withdrawal through a
      non-resident administrator without a Romanian permanent establishment, whose income during holding is
      taxed as foreign income instead (`Art. 130(3^2)`).
    - Classifies the `Art. 91` investment income categories (dividends, interest, securities/derivatives/other
      financial instruments, investment gold, liquidation) and rejects incompatible `Art. 93` category-exemption pairings.
    - Determines Romanian-source status under `Art. 92(a)` (Romanian-resident issuer for non-derivative securities)
      and `Art. 92(b)` (qualifying Romanian resident or RO-PE intermediary where the taxpayer holds the account
      for derivatives), returning undetermined instead of false `No` when facts are missing.
    - Evaluates every `Art. 93(1)(a)-(d)` and `Art. 93(2)(a)-(m)` exemption with short-circuit failure when
      a cumulative entitlement condition is already `false`. -/
def evalArt91To93InvestmentScopeAndExemptions (inp : Art91_93ScopeFacts) : Verdict Art91_93ScopeResult :=
  if inp.incomeDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if concernsCeiAccount inp && decide (inp.incomeDay < RoFiscal.Parameters.Income.ceiDWithdrawalTaxRate.earliest.first) then
    .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeCeiBeforeStart)
  else
  match inp.category with
  | .outsideArt91 =>
      .value {
        status := .outsideArt91InvestmentIncome
        isInvestmentIncomeArt91 := false
        isRomanianSourceArt92 := none
        isNonTaxableArt93 := none
        applicableArt93ProvisionCode := 0 }
  | cat =>
      if (inp.claimedArt93s1 != .none && inp.claimedArt93s2 != .none) ||
         !art93s1CompatibleWithCategory cat inp.claimedArt93s1 ||
         !art93s2CompatibleWithCategory cat inp.claimedArt93s2 then
        .blocked (.conflict scopeIdArt93IncompatibleExemption 9301)
      else
      let roSource := art92SourceResult inp
      let ceiSource := art92CeiSourceResult inp.ceiAdministrator
      let ceiWithdrawal := cat == .ceiDWithdrawal || cat == .ceiSWithdrawal
      let mkRes (st : Art91_93Status) (src : Option Bool) (nonTax : Option Bool) (code : Nat) :
          Verdict Art91_93ScopeResult :=
        .value {
          status := st
          isInvestmentIncomeArt91 := true
          isRomanianSourceArt92 := src
          isNonTaxableArt93 := nonTax
          applicableArt93ProvisionCode := code
          missingFacts := art91_93MissingFacts inp st }
      if ceiWithdrawal && (cat == .ceiSWithdrawal || ceiSource == some false) then
        mkRes .exemptCeiWithdrawal roSource (some false) 0
      else if ceiWithdrawal && ceiSource.isNone then
        mkRes .needsSourceOrEligibilityEvidence none (some false) 0
      else
      match inp.claimedArt93s1 with
      | .ceiIncomeDuringHolding =>
          match ceiSource with
          | some true => mkRes .nonTaxableArt93s1 roSource (some true) 930105
          | some false => mkRes .taxableInvestmentIncome roSource (some false) 0
          | none => mkRes .needsSourceOrEligibilityEvidence roSource none 930105
      | .publicDebtStateOrUatRepo =>
          mkRes .nonTaxableArt93s1 roSource (some true) 930101
      | .carMutualAidSocialFundDistribution =>
          mkRes .nonTaxableArt93s1 roSource (some true) 930102
      | .fondulProprietateaFirstTradeLaw247 =>
          match inp.isFirstTradeOfShares, inp.isInitialEntitledHolderOrHeir with
          | some false, _ | _, some false => mkRes .taxableInvestmentIncome roSource (some false) 0
          | some true, some true => mkRes .nonTaxableArt93s1 roSource (some true) 930103
          | _, _ => mkRes .needsSourceOrEligibilityEvidence roSource none 930103
      | .anrpPaymentTitleCcsdEntitled =>
          match inp.isInitialEntitledHolderOrHeir with
          | none => mkRes .needsSourceOrEligibilityEvidence roSource none 930104
          | some true => mkRes .nonTaxableArt93s1 roSource (some true) 930104
          | some false => mkRes .taxableInvestmentIncome roSource (some false) 0
      | .none =>
          match inp.claimedArt93s2 with
          | .law165_2013CompensatoryPoints =>
              match inp.isInitialEntitledHolderOrHeir with
              | none => mkRes .needsSourceOrEligibilityEvidence roSource none 930203
              | some true => mkRes .nonTaxableArt93s2 roSource (some true) 930203
              | some false => mkRes .taxableInvestmentIncome roSource (some false) 0
          | .none =>
              let needsSource :=
                match inp.category with
                | .securitiesNonDerivative | .financialDerivatives => roSource.isNone
                | _ => false
              if needsSource then
                mkRes .needsSourceOrEligibilityEvidence none (some false) 0
              else
                mkRes .taxableInvestmentIncome roSource (some false) 0
          | ev =>
              let code : Nat := match ev with
                | .inheritanceOrDonationAtAcquisition => 930201
                | .judicialVoluntaryPartitionOrSeparation => 930211
                | .directTransferCoOwnershipPartition => 930202
                | .directTransferBetweenSpouses => 930212
                | .depositaryReceiptConversion => 930204
                | .preferenceRightsGrantOrSubscription => 930205
                | .bonusSharesOrNominalIncreaseFromReserves => 930206
                | .capitalReductionContributionReturn => 930207
                | .sharePremiumProRataDistribution => 930208
                | .shareOrBondClassConversion => 930209
                | .securitiesLendingTransferOrReturn => 930210
                | .securitiesLendingCollateralTransfer => 930213
                | .art32_33Reorganization => 930214
                | .contributionInKindLaw31_1990 => 930215
                | .ceiTransferToSameTypeAccountOrToHeirs => 930216
                | _ => 0
              mkRes .nonTaxableArt93s2 roSource (some true) code

/-!
## 6. Articles 95(1)-(5) & 95^1(1)-(3) — Intermediated & Non-Intermediated Derivatives Gain/Loss
-/

/-- Intermediary channel for derivative operations (`Art. 95` vs `Art. 95^1`). -/
inductive Art95IntermediaryChannel where
  | roResidentIntermediary
  | nonResidentWithRoPermanentEstablishmentIntermediary
  | nonResidentWithoutRoPermanentEstablishment
  | directNoIntermediary
  | unknownIntermediary
deriving DecidableEq, Repr

/-- Type of derivative settlement event (`Art. 95(1)` & `Art. 95^1(1)`). -/
inductive Art95OperationKind where
  | closedPosition
  | periodicSettlementWithoutClose
deriving DecidableEq, Repr

/-- Who determines the derivative gain/loss and when (`Art. 95(2),(5)` vs `Art. 95^1(2)`). -/
inductive Art95Determiner where
  | intermediaryPerTransactionArt95
  | beneficiaryYearEndCumulativeArt95s1
  | undetermined
deriving DecidableEq, Repr

/-- Evaluation status for `evalArt95DerivativesGainLoss`. -/
inductive Art95EvalStatus where
  | computedArt95Intermediated
  | computedArt95s1NonIntermediated
  | needsIntermediaryEvidence
  | needsSupportingDocumentsEvidence
deriving DecidableEq, Repr

/-- One derivative closed-position or periodic-settlement operation (`Art. 95(1),(3)-(4)` & `Art. 95^1(1),(3)`). -/
structure Art95DerivativeOperation where
  operationDay : Day
  operationKind : Art95OperationKind
  effectiveReceiptsBani : Nat
  principalReceiptsBani : Nat
  effectivePaymentsInclCostsBani : Nat
  principalPaymentsBani : Nat
deriving DecidableEq, Repr

/-- Input facts for `evalArt95DerivativesGainLoss`. -/
structure Art95DerivativesFacts where
  incomeYear : Nat
  intermediaryChannel : Art95IntermediaryChannel
  hasSupportingDocuments : Option Bool
  operations : List Art95DerivativeOperation
deriving DecidableEq, Repr

/-- Output of `evalArt95DerivativesGainLoss`. -/
structure Art95DerivativesResult where
  status : Art95EvalStatus
  determiner : Art95Determiner
  operationsCount : Nat
  closedPositionsCount : Nat
  periodicSettlementsCount : Nat
  totalRevenueExclPrincipalBani : Option Nat
  totalExpenseExclPrincipalBani : Option Nat
  cumulativeNetGainOrLossBani : Option Int
  sumPositiveOperationGainsBani : Option Nat
  sumOperationLossesBani : Option Nat
  withholdingByIntermediaryRequired : Option Bool
  d212BeneficiarySelfAssessmentRequired : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Net derivative revenue excluding principal receipts (`Art. 95(3)`). -/
def art95OpRevenueBani (op : Art95DerivativeOperation) : Nat :=
  op.effectiveReceiptsBani - op.principalReceiptsBani

/-- Net derivative expense including transaction costs and excluding principal payments (`Art. 95(4)`). -/
def art95OpExpenseBani (op : Art95DerivativeOperation) : Nat :=
  op.effectivePaymentsInclCostsBani - op.principalPaymentsBani

/-- Signed per-operation derivative gain or loss (`Art. 95(1)`). -/
def art95OpGainBani (op : Art95DerivativeOperation) : Int :=
  (art95OpRevenueBani op : Int) - (art95OpExpenseBani op : Int)

def art95TotalRevenueBani : List Art95DerivativeOperation → Nat
  | [] => 0
  | op :: rest => art95OpRevenueBani op + art95TotalRevenueBani rest

def art95TotalExpenseBani : List Art95DerivativeOperation → Nat
  | [] => 0
  | op :: rest => art95OpExpenseBani op + art95TotalExpenseBani rest

def art95CumulativeNetBani : List Art95DerivativeOperation → Int
  | [] => 0
  | op :: rest => art95OpGainBani op + art95CumulativeNetBani rest

def art95SumPositiveGainsBani : List Art95DerivativeOperation → Nat
  | [] => 0
  | op :: rest =>
      let g := art95OpGainBani op
      (if 0 < g then g.toNat else 0) + art95SumPositiveGainsBani rest

def art95SumLossesBani : List Art95DerivativeOperation → Nat
  | [] => 0
  | op :: rest =>
      let g := art95OpGainBani op
      (if g < 0 then (-g).toNat else 0) + art95SumLossesBani rest

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 95(1)-(5)` & `95^1(1)-(3)` (+ `HG 1/2016 Titlul IV pct. 24`).
    - Computes per-operation closed-position and periodic-settlement derivative revenues (actual receipts minus
      principal receipts, `Art. 95(3)`) and expenses (payments including transaction costs minus principal payments,
      `Art. 95(4)`).
    - Routes qualifying Romanian-resident / RO-PE intermediaries to per-transaction intermediary determination and
      `Art. 97(8^1)` withholding (`Art. 95(2),(5)`), and non-intermediated / foreign-broker operations to annual
      cumulative beneficiary determination (`Art. 95^1(1)-(3)`).
    - Enforces fiscal-year operation bounds, principal bounds, and documentary support (`hasSupportingDocuments`).
    - Blocks an income year before the stored law text with `.beforeCoverage`. -/
def evalArt95DerivativesGainLoss (inp : Art95DerivativesFacts) : Verdict Art95DerivativesResult :=
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear || inp.operations.any (·.operationDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay) then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if inp.operations.any (fun op => !(dayInYear inp.incomeYear op.operationDay)) then
    .blocked (.conflict scopeIdArt95OpOutOfYear 9501)
  else if inp.operations.any (fun op =>
      decide (op.effectiveReceiptsBani < op.principalReceiptsBani ||
        op.effectivePaymentsInclCostsBani < op.principalPaymentsBani)) then
    .blocked (.conflict scopeIdArt95PrincipalExceedsFlow 9503)
  else
    let closedCnt := (inp.operations.filter (fun op => op.operationKind == .closedPosition)).length
    let periodicCnt := inp.operations.length - closedCnt
    match inp.intermediaryChannel with
    | .unknownIntermediary =>
        .value {
          status := .needsIntermediaryEvidence
          determiner := .undetermined
          operationsCount := inp.operations.length
          closedPositionsCount := closedCnt
          periodicSettlementsCount := periodicCnt
          totalRevenueExclPrincipalBani := none
          totalExpenseExclPrincipalBani := none
          cumulativeNetGainOrLossBani := none
          sumPositiveOperationGainsBani := none
          sumOperationLossesBani := none
          withholdingByIntermediaryRequired := none
          d212BeneficiarySelfAssessmentRequired := none
          missingFacts := [.inputFact "inp_intermediary_channel" []] }
    | ch =>
        match inp.hasSupportingDocuments with
        | none =>
            .value {
              status := .needsSupportingDocumentsEvidence
              determiner := match ch with
                | .roResidentIntermediary | .nonResidentWithRoPermanentEstablishmentIntermediary => .intermediaryPerTransactionArt95
                | _ => .beneficiaryYearEndCumulativeArt95s1
              operationsCount := inp.operations.length
              closedPositionsCount := closedCnt
              periodicSettlementsCount := periodicCnt
              totalRevenueExclPrincipalBani := none
              totalExpenseExclPrincipalBani := none
              cumulativeNetGainOrLossBani := none
              sumPositiveOperationGainsBani := none
              sumOperationLossesBani := none
              withholdingByIntermediaryRequired := none
              d212BeneficiarySelfAssessmentRequired := none
              missingFacts := [.inputFact "inp_has_supporting_documents" []] }
        | some false =>
            .blocked (.conflict scopeIdArt95NoSupportingDocs 9502)
        | some true =>
            let totRev := art95TotalRevenueBani inp.operations
            let totExp := art95TotalExpenseBani inp.operations
            let cumNet := art95CumulativeNetBani inp.operations
            let posGains := art95SumPositiveGainsBani inp.operations
            let losses := art95SumLossesBani inp.operations
            match ch with
            | .roResidentIntermediary | .nonResidentWithRoPermanentEstablishmentIntermediary =>
                -- Under Art. 95(2),(5) & Art. 97(8^1)-(8^5), losses are NOT offset against gains at a Romanian intermediary
                .value {
                  status := .computedArt95Intermediated
                  determiner := .intermediaryPerTransactionArt95
                  operationsCount := inp.operations.length
                  closedPositionsCount := closedCnt
                  periodicSettlementsCount := periodicCnt
                  totalRevenueExclPrincipalBani := some totRev
                  totalExpenseExclPrincipalBani := some totExp
                  cumulativeNetGainOrLossBani := none
                  sumPositiveOperationGainsBani := some posGains
                  sumOperationLossesBani := some losses
                  withholdingByIntermediaryRequired := some (0 < posGains)
                  d212BeneficiarySelfAssessmentRequired := some false }
            | .nonResidentWithoutRoPermanentEstablishment | .directNoIntermediary =>
                .value {
                  status := .computedArt95s1NonIntermediated
                  determiner := .beneficiaryYearEndCumulativeArt95s1
                  operationsCount := inp.operations.length
                  closedPositionsCount := closedCnt
                  periodicSettlementsCount := periodicCnt
                  totalRevenueExclPrincipalBani := some totRev
                  totalExpenseExclPrincipalBani := some totExp
                  cumulativeNetGainOrLossBani := some cumNet
                  sumPositiveOperationGainsBani := some posGains
                  sumOperationLossesBani := some losses
                  withholdingByIntermediaryRequired := some false
                  d212BeneficiarySelfAssessmentRequired := some (!inp.operations.isEmpty) }
            | .unknownIntermediary =>
                .value {
                  status := .needsIntermediaryEvidence
                  determiner := .undetermined
                  operationsCount := inp.operations.length
                  closedPositionsCount := closedCnt
                  periodicSettlementsCount := periodicCnt
                  totalRevenueExclPrincipalBani := none
                  totalExpenseExclPrincipalBani := none
                  cumulativeNetGainOrLossBani := none
                  sumPositiveOperationGainsBani := none
                  sumOperationLossesBani := none
                  withholdingByIntermediaryRequired := none
                  d212BeneficiarySelfAssessmentRequired := none }

/-!
## 7. Article 96^1(1)-(2) — Intermediary & Investment-Gold Entity Annual / Withholding Obligations
-/

/-- Entity class subject to `Art. 96^1(1)` or `Art. 96^1(2)`. -/
inductive Art96s1EntityRole where
  | roResidentIntermediary
  | roResidentSaiOrSelfManagedInvestmentCo
  | roResidentAifm
  | nonResidentWithRoPermanentEstablishmentIntermediary
  | investmentGoldTransferEntity
  | nonResidentWithoutRoPermanentEstablishment
  | unknownEntityRole
deriving DecidableEq, Repr

/-- Source region of a transaction handled under `Art. 96^1(1)` ("atat din Romania cat si din strainatate"). -/
inductive Art96s1SourceRegion where
  | romania
  | abroad
deriving DecidableEq, Repr

/-- Instrument class handled by the entity (`Art. 96^1(1)` vs `(2)`). -/
inductive Art96s1InstrumentKind where
  | securitiesArt94
  | derivativesArt95
  | investmentGoldArt96s1_2
deriving DecidableEq, Repr

/-- One transaction handled by an `Art. 96^1` entity during the fiscal year. -/
structure Art96s1TransactionItem where
  txDay : Day
  instrumentKind : Art96s1InstrumentKind
  sourceRegion : Art96s1SourceRegion
  heldDays : Nat
  gainOrLossBani : Int
  /-- Whether the transaction is realized in a CEI account while it is held (`Art. 93(1)(e)`), asked for a gain
      from 1 January 2027. -/
  ceiIncomeDuringHolding : Option Bool := none
deriving DecidableEq, Repr

/-- Evaluation status for `evalArt96s1IntermediaryAndGoldObligations`. -/
inductive Art96s1Status where
  | obligationsArt96s1_1Intermediary
  | obligationsArt96s1_2InvestmentGold
  | needsEntityEligibilityEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt96s1IntermediaryAndGoldObligations`. -/
structure Art96s1ObligationsFacts where
  incomeYear : Nat
  entityRole : Art96s1EntityRole
  transactions : List Art96s1TransactionItem
deriving DecidableEq, Repr

/-- Output of `evalArt96s1IntermediaryAndGoldObligations`. -/
structure Art96s1ObligationsResult where
  status : Art96s1Status
  transactionsCount : Nat
  abroadTransactionsCount : Option Nat
  totalPositiveGainsBani : Option Nat
  totalLossesBani : Option Nat
  totalWithheldTaxExactBani : Option Rat
  totalWithheldTaxArt66Bani : Option Bani
  mustCalculatePerTxGainLoss : Option Bool
  mustWithholdDeclareAndPayTax : Option Bool
  mustSendAnnualTaxpayerStatement : Option Bool
  mustFileAnnualArt132s2Return : Option Bool
  anafOrderGovernsGoldReturnProcedure : Option Bool
  latestWithholdingRemittanceDueDay : Option Day
  taxpayerAnnualStatementDueDay : Option Day
  anafArt132s2ReturnDueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Tax withheld on one transaction: none on investment gold (`Art. 96^1(2)`), otherwise the
    `Art. 97(8^1)` tax at the rate in force on the day of the transaction, none on a gain realized in a CEI
    account while it is held. `Legea nr. 202/2026 Art. 6(2)`: "din conturile CEI nu se pot investi fonduri în
    instrumente financiare derivate", so a derivative is never asked the CEI fact, and one claimed as CEI income
    on a day `Art. 93(1)(e)` applies conflicts with the exemptions of `Art. 93`. -/
private def art96s1TxWithholdingTax (idx : Nat) (tx : Art96s1TransactionItem) : Verdict Rat :=
  if tx.instrumentKind == .investmentGoldArt96s1_2 then .value 0
  else if tx.instrumentKind == .derivativesArt95 then
    if RoFiscal.Articles.CapitalGains.realizedInCeiAccount tx.txDay tx.ceiIncomeDuringHolding == some true then
      .blocked (.conflict scopeIdArt93IncompatibleExemption 9301)
    else RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding tx.txDay tx.heldDays tx.gainOrLossBani (some false)
  else
    match RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding tx.txDay tx.heldDays tx.gainOrLossBani tx.ceiIncomeDuringHolding with
    | .blocked (.missing _) =>
        .blocked (.missing [.inputFact "inp_transactions_cei_income_during_holding" [idx]])
    | other => other

private def sumArt96s1Gains : List Art96s1TransactionItem → Nat
  | [] => 0
  | t :: rest => (if 0 < t.gainOrLossBani then t.gainOrLossBani.toNat else 0) + sumArt96s1Gains rest

private def sumArt96s1Losses : List Art96s1TransactionItem → Nat
  | [] => 0
  | t :: rest => (if t.gainOrLossBani < 0 then (-t.gainOrLossBani).toNat else 0) + sumArt96s1Losses rest

/-- The exact tax of all transactions, the sum of the per-transaction `Art. 66` rounded amounts, and the day of
    the last transaction that bears tax, which sets the remittance deadline. -/
private def sumArt96s1Tax (txs : List Art96s1TransactionItem) : Verdict (Rat × Bani × Option Day) :=
  let rec go (idx : Nat) : List Art96s1TransactionItem → Verdict (Rat × Bani × Option Day)
    | [] => .value (0, 0, none)
    | t :: rest =>
        Core.Verdict.bind (art96s1TxWithholdingTax idx t) fun tax =>
        (go (idx + 1) rest).map fun (exact, rounded, last) =>
          (tax + exact, roundArt66HalfDownRat tax + rounded,
            if tax == 0 then last else some (match last with
              | some d => if d < t.txDay then t.txDay else d
              | none => t.txDay))
  match go 0 txs with
  | .blocked (.missing _) =>
      let allMissing :=
        (txs.zipIdx.map fun (t, idx) =>
          match art96s1TxWithholdingTax idx t with
          | .blocked (.missing ks) => ks
          | _ => []).flatten
      .blocked (.missing allMissing)
  | other => other

/-- Public Gold catalog evaluator for `Fiscal Code Art. 96^1(1)-(2)` (+ `Art. 97(8^1)-(8^5)`, `Art. 132(2)`,
    `CPF Art. 75` & `Art. 155(2)`).
    - Verifies entity qualification for `Art. 96^1(1)` intermediaries (resident brokers, SAI, self-managed
      investment companies, AIFMs, non-residents with RO PE) across both Romanian and foreign securities/derivatives,
      applying the `Art. 97(8^1)` rate in force on the day of each transaction (`1%/3%` in 2025; `3%/6%` from 2026-01-01), monthly CPF Art. 155(2)
      remittance deadlines, annual taxpayer statement deadline (last day of Feb `Y+1`), and `Art. 132(2)` Form 205 deadline.
    - Implements `Art. 96^1(2)` obligations for investment-gold transfer entities (per-transfer gain/loss, annual
      taxpayer information, and annual `Art. 132(2)` reporting per ANAF order, with ZERO withholding).
    - Blocks an income year before the stored law text with `.beforeCoverage`. -/
def evalArt96s1IntermediaryAndGoldObligations (inp : Art96s1ObligationsFacts) :
    Verdict Art96s1ObligationsResult :=
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear || inp.transactions.any (·.txDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay) then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if inp.transactions.isEmpty then
    .blocked (.outOfScope 9601104)
  else match inp.entityRole with
  | .nonResidentWithoutRoPermanentEstablishment =>
      .blocked (.outOfScope scopeIdArt96s1NonQualifyingEntity)
  | .unknownEntityRole =>
      .value {
        status := .needsEntityEligibilityEvidence
        transactionsCount := inp.transactions.length
        abroadTransactionsCount := none
        totalPositiveGainsBani := none
        totalLossesBani := none
        totalWithheldTaxExactBani := none
        totalWithheldTaxArt66Bani := none
        mustCalculatePerTxGainLoss := none
        mustWithholdDeclareAndPayTax := none
        mustSendAnnualTaxpayerStatement := none
        mustFileAnnualArt132s2Return := none
        anafOrderGovernsGoldReturnProcedure := none
        latestWithholdingRemittanceDueDay := none
        taxpayerAnnualStatementDueDay := none
        anafArt132s2ReturnDueDay := none
        missingFacts := [.inputFact "inp_entity_role" []] }
  | role =>
      let hasGoldTx : Bool := inp.transactions.any (fun t => t.instrumentKind == .investmentGoldArt96s1_2)
      let hasNonGoldTx : Bool := inp.transactions.any (fun t => t.instrumentKind != .investmentGoldArt96s1_2)
      let instrumentMismatch : Bool :=
        match role with
        | .investmentGoldTransferEntity => hasNonGoldTx
        | _ => hasGoldTx
      if inp.transactions.any (fun t => !(dayInYear inp.incomeYear t.txDay)) then
        .blocked (.conflict scopeIdArt96s1TxOutOfYear 9601)
      else if instrumentMismatch then
        .blocked (.conflict scopeIdArt96s1InstrumentMismatch 9602)
      else
        Core.Verdict.bind (art132s2AnnualDueDateVerdict inp.incomeYear) fun febDue =>
          let gains := sumArt96s1Gains inp.transactions
          let losses := sumArt96s1Losses inp.transactions
          let abroadCnt : Nat := (inp.transactions.filter (fun t => t.sourceRegion == .abroad)).length
          match role with
          | .investmentGoldTransferEntity =>
              .value {
                status := .obligationsArt96s1_2InvestmentGold
                transactionsCount := inp.transactions.length
                abroadTransactionsCount := some abroadCnt
                totalPositiveGainsBani := some gains
                totalLossesBani := some losses
                totalWithheldTaxExactBani := some 0
                totalWithheldTaxArt66Bani := some 0
                mustCalculatePerTxGainLoss := some true
                mustWithholdDeclareAndPayTax := some false
                mustSendAnnualTaxpayerStatement := some true
                mustFileAnnualArt132s2Return := some true
                anafOrderGovernsGoldReturnProcedure := some true
                latestWithholdingRemittanceDueDay := none
                taxpayerAnnualStatementDueDay := some febDue
                anafArt132s2ReturnDueDay := some febDue }
          | _ =>
              Core.Verdict.bind (sumArt96s1Tax inp.transactions) fun (taxExact, taxArt66, lastTaxedDay) =>
              match lastTaxedDay with
              | none =>
                  .value {
                    status := .obligationsArt96s1_1Intermediary
                    transactionsCount := inp.transactions.length
                    abroadTransactionsCount := some abroadCnt
                    totalPositiveGainsBani := some gains
                    totalLossesBani := some losses
                    totalWithheldTaxExactBani := some taxExact
                    totalWithheldTaxArt66Bani := some taxArt66
                    mustCalculatePerTxGainLoss := some true
                    mustWithholdDeclareAndPayTax := some false
                    mustSendAnnualTaxpayerStatement := some true
                    mustFileAnnualArt132s2Return := some true
                    anafOrderGovernsGoldReturnProcedure := some false
                    latestWithholdingRemittanceDueDay := none
                    taxpayerAnnualStatementDueDay := some febDue
                    anafArt132s2ReturnDueDay := some febDue }
              | some lastDay =>
                  Core.Verdict.bind (monthly25DueDateVerdict lastDay) fun remitDue =>
                    .value {
                      status := .obligationsArt96s1_1Intermediary
                      transactionsCount := inp.transactions.length
                      abroadTransactionsCount := some abroadCnt
                      totalPositiveGainsBani := some gains
                      totalLossesBani := some losses
                      totalWithheldTaxExactBani := some taxExact
                      totalWithheldTaxArt66Bani := some taxArt66
                      mustCalculatePerTxGainLoss := some true
                      mustWithholdDeclareAndPayTax := some true
                      mustSendAnnualTaxpayerStatement := some true
                      mustFileAnnualArt132s2Return := some true
                      anafOrderGovernsGoldReturnProcedure := some false
                      latestWithholdingRemittanceDueDay := some remitDue
                      taxpayerAnnualStatementDueDay := some febDue
                      anafArt132s2ReturnDueDay := some febDue }

/-!
## 8. Articles 96(1)-(2) & 98 — Annual Direct Net Gain/Loss Construction & Chapter XI Taxation
-/

/-- All four statutory asset classes named in `Art. 96(1)` and `Art. 98`. -/
inductive Art96AssetClass where
  | securities
  | financialDerivatives
  | otherFinancialInstrumentOperations
  | investmentGold
deriving DecidableEq, Repr

/-- One current-year non-intermediated transaction entering `Art. 96(1)` cumulative annual net gain/loss. -/
structure Art96TransactionItem where
  txDay : Day
  assetClass : Art96AssetClass
  effectedThroughArt96s1Intermediary : Bool
  sourceCountryId : Nat
  sourceId : Nat
  gainOrLossBani : Int
deriving DecidableEq, Repr

/-- Input facts for `evalArt96To98AnnualDirectPortfolio` (`Arts. 96(1)-(2)` & `98`). -/
structure Art96_98AnnualDirectFacts where
  incomeYear : Nat
  targetCountryId : Nat
  targetForeignAssetClass : Art96AssetClass
  targetForeignSourceId : Nat
  eligiblePriorCarryforwardLossBani : Nat
  transactions : List Art96TransactionItem
deriving DecidableEq, Repr

/-- Output of `evalArt96To98AnnualDirectPortfolio`. -/
structure Art96_98AnnualDirectResult where
  isForeignBucket : Bool
  matchedTransactionsCount : Nat
  totalCurrentYearGainsBani : Nat
  totalCurrentYearLossesBani : Nat
  annualNetGainOrLossBani : Int
  lossOffsetCap70ExactBani : Rat
  priorLossOffsetAppliedExactBani : Rat
  taxableAnnualNetGainExactBani : Rat
  chapterXITaxRatePct : Nat
  annualPitExactBani : Rat
  annualPitArt66Bani : Bani
  requiresD212DeterminationArt96s2 : Bool
  d212FilingDueDay : Option Day
deriving DecidableEq, Repr

private def art96MatchesBucket (targetCountry : Nat) (targetClass : Art96AssetClass)
    (targetSourceId : Nat) (t : Art96TransactionItem) : Bool :=
  if targetCountry == 0 then t.sourceCountryId == 0
  else t.sourceCountryId == targetCountry && t.assetClass == targetClass && t.sourceId == targetSourceId

private def sumArt96TxGains : List Art96TransactionItem → Nat
  | [] => 0
  | t :: rest => (if 0 < t.gainOrLossBani then t.gainOrLossBani.toNat else 0) + sumArt96TxGains rest

private def sumArt96TxLosses : List Art96TransactionItem → Nat
  | [] => 0
  | t :: rest => (if t.gainOrLossBani < 0 then (-t.gainOrLossBani).toNat else 0) + sumArt96TxLosses rest

private def sumArt96TxNet : List Art96TransactionItem → Int
  | [] => 0
  | t :: rest => t.gainOrLossBani + sumArt96TxNet rest

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 96(1)-(2)` & `Art. 98` (+ Chapter XI `Art. 119` & `Art. 122`).
    - Derives annual net gain or annual net loss cumulatively from current-year transactions across ALL FOUR
      statutory classes: securities, financial derivatives, other financial instrument operations, and investment gold.
    - Excludes non-gold operations effected through `Art. 96^1(1)` Romanian intermediaries (taxed at source under
      `Art. 97(8^1)`), while keeping investment gold inside `Art. 96(1)`.
    - Applies the 70% Chapter XI carried-loss offset cap (`Art. 119`), taxes the taxable annual net gain under
      Chapter XI at the rate of `evalDirectCapitalGainTaxRate` (`10%` in 2025, `16%` from 2026 per
      `Art. 123(1^2)`; an earlier income year blocks with `.beforeCoverage`), and establishes taxpayer D212
      filing and due date (`Art. 96(2)` -> `Art. 122`). -/
def evalArt96To98AnnualDirectPortfolio (inp : Art96_98AnnualDirectFacts) :
    Verdict Art96_98AnnualDirectResult :=
  Core.Verdict.bind (RoFiscal.Articles.CapitalGains.evalDirectCapitalGainTaxRate inp.incomeYear) fun rate =>
  if inp.transactions.any (·.txDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay) then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if inp.transactions.any (fun t => !(dayInYear inp.incomeYear t.txDay)) then
    .blocked (.conflict scopeIdArt96TxOutOfYear 9601)
  else if inp.transactions.any (fun t => t.effectedThroughArt96s1Intermediary && t.assetClass != .investmentGold) then
    .blocked (.outOfScope scopeIdArt96IntermediatedExcluded)
  else
    let matched := inp.transactions.filter
      (art96MatchesBucket inp.targetCountryId inp.targetForeignAssetClass inp.targetForeignSourceId)
    let deadline : Verdict (Option Day) :=
      if matched.isEmpty then .value none
      else Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun due => .value (some due)
    Core.Verdict.bind deadline fun filingDay =>
      let totGains := sumArt96TxGains matched
      let totLosses := sumArt96TxLosses matched
      let annNet := sumArt96TxNet matched
      let ratePct : Nat := rate.num * 100 / rate.den
      if annNet ≤ 0 then
        .value {
          isForeignBucket := inp.targetCountryId != 0
          matchedTransactionsCount := matched.length
          totalCurrentYearGainsBani := totGains
          totalCurrentYearLossesBani := totLosses
          annualNetGainOrLossBani := annNet
          lossOffsetCap70ExactBani := 0
          priorLossOffsetAppliedExactBani := 0
          taxableAnnualNetGainExactBani := 0
          chapterXITaxRatePct := ratePct
          annualPitExactBani := 0
          annualPitArt66Bani := 0
          requiresD212DeterminationArt96s2 := !matched.isEmpty
          d212FilingDueDay := filingDay }
      else
        let cap70 : Rat := (annNet : Rat) * rate70Pct.toRat
        let usedLoss : Rat := RatUtil.minRat (inp.eligiblePriorCarryforwardLossBani : Rat) cap70
        let taxable : Rat := (annNet : Rat) - usedLoss
        let pit : Rat := (annualPitBaseBani taxable : Rat) * rate.toRat
        .value {
          isForeignBucket := inp.targetCountryId != 0
          matchedTransactionsCount := matched.length
          totalCurrentYearGainsBani := totGains
          totalCurrentYearLossesBani := totLosses
          annualNetGainOrLossBani := annNet
          lossOffsetCap70ExactBani := cap70
          priorLossOffsetAppliedExactBani := usedLoss
          taxableAnnualNetGainExactBani := taxable
          chapterXITaxRatePct := ratePct
          annualPitExactBani := pit
          annualPitArt66Bani := roundArt66HalfDownRat pit
          requiresD212DeterminationArt96s2 := true
          d212FilingDueDay := filingDay }

/-!
## 9. Article 97^1(1)-(2) — Foreign-Market Romanian Corporate Bond Interest & D212 Inclusion
-/

/-- One annual corporate-bond interest payment (`Art. 97^1(1)` & `Legea 141/2025 Art. VII(1)(d)`). -/
structure Art97s1InterestPayment where
  issuerPaymentDay : Day
  accountCreditDay : Day
  grossInterestBani : Nat
deriving DecidableEq, Repr

/-- Evaluation status for `evalArt97s1ForeignMarketBondInterest`. -/
inductive Art97s1Status where
  | d212SelfAssessmentArt97s1
  | mixedPreReformWithholdingAndD212
  | preReformWithholdingOnlyArt97s2
  | noInterestReceived
  | exemptPublicDebtArt93s1a
  | needsBondEligibilityEvidence
  | exemptCeiIncomeDuringHoldingArt93s1e
deriving DecidableEq, Repr

/-- Input facts for `evalArt97s1ForeignMarketBondInterest`. The two CEI facts are asked for interest of an
    income year from 2027 (`CapitalGains.ceiHoldingExempt`). -/
structure Art97s1BondInterestFacts where
  incomeYear : Nat
  issuerIsRomanianResidentCompany : Option Bool
  issuedOnCapitalMarketOutsideRomania : Option Bool
  isPublicDebtExemptArt93s1a : Bool
  payments : List Art97s1InterestPayment
  ceiIncomeDuringHolding : Option Bool := none
  ceiAdministratorInRomania : Option Bool := none
deriving DecidableEq, Repr

/-- Output of `evalArt97s1ForeignMarketBondInterest`. -/
structure Art97s1BondInterestResult where
  status : Art97s1Status
  d212QualifyingGrossInterestBani : Option Nat
  preReformWithholdingGrossInterestBani : Option Nat
  taxRatePct : Option Nat
  d212TaxExactBani : Option Rat
  d212TaxArt66Bani : Option Bani
  d212NetAfterTaxExactBani : Option Rat
  requiresD212InclusionArt97s1_2 : Option Bool
  d212FilingAndPaymentDueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def isPostLaw141BondPayment (p : Art97s1InterestPayment) : Bool :=
  decide (RoFiscal.Articles.CapitalGains.dayLaw141Start ≤ p.issuerPaymentDay && RoFiscal.Articles.CapitalGains.dayLaw141Start ≤ p.accountCreditDay)

private def sumD212BondInterest : List Art97s1InterestPayment → Nat
  | [] => 0
  | p :: rest => (if isPostLaw141BondPayment p then p.grossInterestBani else 0) + sumD212BondInterest rest

private def sumPreReformBondInterest : List Art97s1InterestPayment → Nat
  | [] => 0
  | p :: rest => (if isPostLaw141BondPayment p then 0 else p.grossInterestBani) + sumPreReformBondInterest rest

/-- Public Gold catalog evaluator for `Fiscal Code Art. 97^1(1)-(2)` (`Legea 141/2025 Art. VII(1)(d)` + `Art. 122`).
    - Explicitly verifies issuer residence (company legal person resident in Romania) and foreign capital-market
      issuance (capital market outside Romania), returning `needsBondEligibilityEvidence` instead of false `No`/`0%`
      when either is omitted, and blocking out-of-scope when either is `false`.
    - Enforces fiscal-year inclusion (`issuerPaymentDay` and `accountCreditDay` in `incomeYear`, and
      `issuerPaymentDay ≤ accountCreditDay`).
    - Splits payments around the `2025-08-01` Legea 141/2025 cutover (both payment and credit `≥ 2025-08-01`
      enter `Art. 97^1` 10% D212 self-assessment; earlier payments remain under `Art. 97(2)` payer withholding),
      computes exact & Art. 66 tax, and derives the `Art. 122` D212 filing/payment due day.
    - An income year, an issuer payment day or an account credit day before the first step of
      `interestIncomeTaxRate` blocks with `.beforeCoverage` first, before the payment days are checked against
      the year.
    - From income of 2027, interest exempt under `CapitalGains.ceiHoldingExempt` (`Art. 93(1)(e)`,
      `Art. 130(3^2)`) bears no tax and needs no D212 entry. -/
def evalArt97s1ForeignMarketBondInterest (inp : Art97s1BondInterestFacts) :
    Verdict Art97s1BondInterestResult :=
  let coveredFrom := RoFiscal.Parameters.Investment.interestIncomeTaxRate.earliest.first
  if ymd inp.incomeYear 12 31 < coveredFrom ||
      inp.payments.any (fun p => p.issuerPaymentDay < coveredFrom || p.accountCreditDay < coveredFrom) then
    .blocked (.beforeCoverage coveredFrom)
  else if inp.payments.any (fun p =>
      !(dayInYear inp.incomeYear p.issuerPaymentDay) ||
      !(dayInYear inp.incomeYear p.accountCreditDay) ||
      decide (p.accountCreditDay < p.issuerPaymentDay)) then
    .blocked (.conflict scopeIdArt97s1BadPaymentDates 9701)
  else if inp.isPublicDebtExemptArt93s1a then
    .value {
      status := .exemptPublicDebtArt93s1a
      d212QualifyingGrossInterestBani := some 0
      preReformWithholdingGrossInterestBani := some 0
      taxRatePct := none
      d212TaxExactBani := some 0
      d212TaxArt66Bani := some 0
      d212NetAfterTaxExactBani := some ((sumD212BondInterest inp.payments + sumPreReformBondInterest inp.payments : Nat) : Rat)
      requiresD212InclusionArt97s1_2 := some false
      d212FilingAndPaymentDueDay := none }
  else
    match inp.issuerIsRomanianResidentCompany, inp.issuedOnCapitalMarketOutsideRomania with
    | some false, _ | _, some false =>
        .blocked (.outOfScope scopeIdArt97s1OutsideScope)
    | some true, some true =>
        let d212Gross := sumD212BondInterest inp.payments
        let preGross := sumPreReformBondInterest inp.payments
        let tax : Rat := (annualPitBaseBani d212Gross : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
        let taxArt66 : Bani := roundArt66HalfDownRat tax
        let netAfterArt66 : Rat := (d212Gross : Rat) - (taxArt66 : Rat)
        if d212Gross == 0 then
          .value {
            status := if preGross == 0 then .noInterestReceived else .preReformWithholdingOnlyArt97s2
            d212QualifyingGrossInterestBani := some 0
            preReformWithholdingGrossInterestBani := some preGross
            taxRatePct := none
            d212TaxExactBani := some 0
            d212TaxArt66Bani := some 0
            d212NetAfterTaxExactBani := some 0
            requiresD212InclusionArt97s1_2 := some false
            d212FilingAndPaymentDueDay := none }
        else
          let ceiVerdict : Verdict Bool :=
            match RoFiscal.Articles.CapitalGains.ceiHoldingExempt (ymd inp.incomeYear 1 1) inp.ceiIncomeDuringHolding
                inp.ceiAdministratorInRomania with
            | .blocked (.missing _) =>
                if inp.ceiIncomeDuringHolding.isNone then
                  .blocked (.missing [.inputFact "inp_cei_income_during_holding" []])
                else
                  .blocked (.missing [.inputFact "inp_cei_administrator_in_romania" []])
            | other => other
          Core.Verdict.bind ceiVerdict fun cei =>
          if cei then
            .value {
              status := .exemptCeiIncomeDuringHoldingArt93s1e
              d212QualifyingGrossInterestBani := some 0
              preReformWithholdingGrossInterestBani := some preGross
              taxRatePct := none
              d212TaxExactBani := some 0
              d212TaxArt66Bani := some 0
              d212NetAfterTaxExactBani := some (d212Gross : Rat)
              requiresD212InclusionArt97s1_2 := some false
              d212FilingAndPaymentDueDay := none }
          else
          Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun dueDay =>
            .value {
              status := if preGross == 0 then .d212SelfAssessmentArt97s1 else .mixedPreReformWithholdingAndD212
              d212QualifyingGrossInterestBani := some d212Gross
              preReformWithholdingGrossInterestBani := some preGross
              taxRatePct := some 10
              d212TaxExactBani := some tax
              d212TaxArt66Bani := some taxArt66
              d212NetAfterTaxExactBani := some netAfterArt66
              requiresD212InclusionArt97s1_2 := some true
              d212FilingAndPaymentDueDay := some dueDay }
    | _, _ =>
        .value {
          status := .needsBondEligibilityEvidence
          d212QualifyingGrossInterestBani := none
          preReformWithholdingGrossInterestBani := none
          taxRatePct := none
          d212TaxExactBani := none
          d212TaxArt66Bani := none
          d212NetAfterTaxExactBani := none
          requiresD212InclusionArt97s1_2 := none
          d212FilingAndPaymentDueDay := none
          missingFacts :=
            (if inp.issuerIsRomanianResidentCompany.isNone then
              [.inputFact "inp_issuer_is_romanian_resident_company" []]
             else []) ++
            (if inp.issuedOnCapitalMarketOutsideRomania.isNone then
              [.inputFact "inp_issued_on_capital_market_outside_romania" []]
             else []) }

/-!
## 10. Universal Lean Kernel Theorems & Regression Proofs
-/

/-- Universal conservation for `Art. 85(2),(6)`: 30% flat deduction + annual net = statutory gross,
    the 10% annual rate applies to the net base rounded under HG Title IV pt. 4. -/
theorem art85_short_term_tax_conservation (gross : Rat) :
    let ded := gross * rate30Pct.toRat
    let net := gross - ded
    let pit := (annualPitBaseBani net : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
    ded + net = gross ∧ pit = (annualPitBaseBani net : Rat) / 10 := by
  dsimp [rate30Pct, RoFiscal.Articles.CapitalGains.rate10Pct, Rate.toRat]
  constructor <;> grind

/-- Universal conservation for `Art. 95(1),(3)-(4)`: for any list of derivative operations,
    the cumulative net gain/loss equals total revenues excluding principal minus total expenses
    excluding principal, AND equals positive gains minus losses. -/
theorem art95_cumulative_net_conservation (ops : List Art95DerivativeOperation) :
    art95CumulativeNetBani ops = (art95TotalRevenueBani ops : Int) - (art95TotalExpenseBani ops : Int) ∧
    art95CumulativeNetBani ops = (art95SumPositiveGainsBani ops : Int) - (art95SumLossesBani ops : Int) := by
  induction ops with
  | nil => simp [art95CumulativeNetBani, art95TotalRevenueBani, art95TotalExpenseBani,
                  art95SumPositiveGainsBani, art95SumLossesBani]
  | cons op rest ih =>
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · simp only [art95CumulativeNetBani, art95TotalRevenueBani, art95TotalExpenseBani, art95OpGainBani]
        omega
      · simp only [art95CumulativeNetBani, art95SumPositiveGainsBani, art95SumLossesBani]
        by_cases hp : 0 < art95OpGainBani op
        · have hn : ¬(art95OpGainBani op < 0) := by omega
          simp [hp, hn]
          omega
        · by_cases hn : art95OpGainBani op < 0
          · simp [hp, hn]
            omega
          · simp [hp, hn]
            omega

/-- Universal `Art. 96(1)` / `Art. 98` conservation: cumulative net equals total gains minus total losses
    across all transactions in the bucket. -/
theorem art96_tx_net_conservation (txs : List Art96TransactionItem) :
    sumArt96TxNet txs = (sumArt96TxGains txs : Int) - (sumArt96TxLosses txs : Int) := by
  induction txs with
  | nil => simp [sumArt96TxNet, sumArt96TxGains, sumArt96TxLosses]
  | cons t rest ih =>
      simp only [sumArt96TxNet, sumArt96TxGains, sumArt96TxLosses]
      by_cases hp : 0 < t.gainOrLossBani
      · have hn : ¬(t.gainOrLossBani < 0) := by omega
        simp [hp, hn]
        omega
      · by_cases hn : t.gainOrLossBani < 0
        · simp [hp, hn]
          omega
        · simp [hp, hn]
          omega

/-- Universal `Art. 97^1(1)` conservation: Art. 66 rounded 10% bond interest tax + net after Art. 66 tax equals gross interest. -/
theorem art97s1_tax_plus_net_conservation (grossBani : Nat) :
    let tax : Rat := (annualPitBaseBani grossBani : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
    let taxArt66 : Bani := roundArt66HalfDownRat tax
    let net : Rat := (grossBani : Rat) - (taxArt66 : Rat)
    (taxArt66 : Rat) + net = (grossBani : Rat) ∧ 0 ≤ tax := by
  dsimp [RoFiscal.Articles.CapitalGains.rate10Pct, Rate.toRat]
  constructor
  · grind
  · have h0 : (0 : Rat) ≤ (annualPitBaseBani grossBani : Rat) := by exact_mod_cast Nat.zero_le _
    have h1 : (0 : Rat) ≤ (10 : Rat) / (100 : Rat) := by grind
    exact Rat.mul_nonneg h0 h1

/-- Universal `Art. 96^1(1)` / `Art. 97(8^1)` holding-period boundary in 2026+:
    `≥ 365` days uses 3%, `< 365` days uses 6%, and non-positive gains bear 0 tax. -/
theorem art96s1_2026_holding_rates_and_loss_zero (d : Day) (hd : RoFiscal.Articles.CapitalGains.dayReformStart ≤ d)
    (held : Nat) (g : Int) (cei : Option Bool) :
    ((RoFiscal.Articles.CapitalGains.evalBrokerWithholdingRate d held).map Rate.toRat =
      .value (if 365 ≤ held then RoFiscal.Articles.CapitalGains.rate3Pct.toRat else RoFiscal.Articles.CapitalGains.rate6Pct.toRat)) ∧
    (g ≤ 0 → RoFiscal.Articles.CapitalGains.evalBrokerGainWithholding d held g cei = .value 0) := by
  have hnot : ¬(d < RoFiscal.Articles.CapitalGains.dayReformStart) := Int.not_lt.mpr hd
  have hcov : ymd 2025 1 1 ≤ d := Int.le_trans (by decide +kernel) hd
  have h := RoFiscal.Articles.CapitalGains.broker_2026_scaling_and_loss_zero d hcov held g cei
  refine ⟨?_, h.2⟩
  rw [h.1]
  simp only [hnot, ↓reduceIte]
  rfl

/-- Kernel regressions covering all 7 public evaluators across boundary, FX, reclassification,
    exemption, derivative, intermediary/gold, portfolio, and foreign-market bond scenarios. -/
theorem art83_98_kernel_checks :
    -- 1. Art. 83(2)-(4) F1: 2 dwellings totaling 8 short-term rooms reclassify to Art. 68^3 (even if one room has >30d stay!);
    --    different dwellings with same roomId do NOT collide; contiguous calendar-day & year-end stays count accurately.
    (match evalArt83RentalScopeAndShortTerm {
        incomeYear := 2026
        holderCapacity := .owner
        rentalNature := .shortTermPersonalRooms
        dwellings :=
          [ { dwellingId := 1, isPersonalDwelling := some true, roomsLetShortTermCount := 4
              stays := [{ guestId := 1, roomId := 1, checkInDay := ymd 2026 7 1, checkOutDay := ymd 2026 7 1, hasFractionalDay := true }] }
          , { dwellingId := 2, isPersonalDwelling := some true, roomsLetShortTermCount := 4
              stays := [{ guestId := 2, roomId := 5, checkInDay := ymd 2026 8 1, checkOutDay := ymd 2026 8 10, hasFractionalDay := false }] } ] } with
      | .value r => r.taxationRoute == .reclassifiedIndependentArt68s3 && r.totalDistinctShortTermRooms == 8 && r.maxUninterruptedGuestStayDays == some 9
      | _ => false) = true ∧
    (match evalArt83RentalScopeAndShortTerm {
        incomeYear := 2026
        holderCapacity := .owner
        rentalNature := .shortTermPersonalRooms
        dwellings :=
          [ { dwellingId := 1, isPersonalDwelling := some true, roomsLetShortTermCount := 3
              stays := [{ guestId := 1, roomId := 1, checkInDay := ymd 2026 6 1, checkOutDay := ymd 2026 6 20, hasFractionalDay := false }] }
          , { dwellingId := 2, isPersonalDwelling := some true, roomsLetShortTermCount := 3
              stays := [{ guestId := 1, roomId := 1, checkInDay := ymd 2026 6 20, checkOutDay := ymd 2026 7 5, hasFractionalDay := false }] } ] } with
      | .value r => r.taxationRoute == .shortTermRoomsArt85 && r.maxUninterruptedGuestStayDays == some 19
      | _ => false) = true ∧
    (match evalArt83RentalScopeAndShortTerm {
        incomeYear := 2026
        holderCapacity := .owner
        rentalNature := .shortTermPersonalRooms
        dwellings :=
          [ { dwellingId := 1, isPersonalDwelling := some true, roomsLetShortTermCount := 10
              stays := [{ guestId := 1, roomId := 1, checkInDay := ymd 2026 6 1, checkOutDay := ymd 2026 7 2, hasFractionalDay := false }] } ] } with
      | .value r => r.taxationRoute == .reclassifiedIndependentArt68s3 && r.reclassifiedToArt68s3 == some true && r.maxUninterruptedGuestStayDays == some 31
      | _ => false) = true ∧
    (match evalArt83RentalScopeAndShortTerm {
        incomeYear := 2026
        holderCapacity := .owner
        rentalNature := .shortTermPersonalRooms
        dwellings :=
          [ { dwellingId := 1, isPersonalDwelling := some true, roomsLetShortTermCount := 3
              stays :=
                [ { guestId := 7, roomId := 1, checkInDay := ymd 2026 6 1, checkOutDay := ymd 2026 6 15, hasFractionalDay := true }
                , { guestId := 7, roomId := 1, checkInDay := ymd 2026 6 16, checkOutDay := ymd 2026 7 4, hasFractionalDay := false } ] } ] } with
      | .value r => r.taxationRoute == .exceeds30DayContinuousStayOrdinaryRental && r.maxUninterruptedGuestStayDays == some 33 && r.appliesChapterXIArt89 == some true
      | _ => false) = true ∧
    (match evalArt83RentalScopeAndShortTerm {
        incomeYear := 2026
        holderCapacity := .owner
        rentalNature := .shortTermPersonalRooms
        dwellings :=
          [ { dwellingId := 1, isPersonalDwelling := some true, roomsLetShortTermCount := 2
              stays := [{ guestId := 1, roomId := 1, checkInDay := ymd 2026 12 15, checkOutDay := ymd 2027 1 5, hasFractionalDay := false }] } ] } with
      | .value r => r.taxationRoute == .shortTermRoomsArt85 && r.maxUninterruptedGuestStayDays == some 17
      | _ => false) = true ∧
    -- 2. Art. 85(4)-(11): EUR 1,000 gross - EUR 150 platform commission = EUR 850 at BNR 5.0000 = 4,250 RON;
    --    30% ded = 1,275 RON, net = 2,975 RON, 10% PIT = 297.50 RON -> 297 RON (Art. 66 half-down).
    (match evalArt85ShortTermRoomsAnnual {
        incomeYear := 2026
        totalShortTermRoomsAcrossDwellings := 2
        isArt68_3IndependentOperator := false
        isPartialOrDiscontinuousYear := true
        activeLettingDaysInYear := 45
        receipts :=
          [ { receiptDay := ymd 2026 7 15
              currencyKind := .foreignCurrency
              grossAmountMinor := 100000
              platformCommissionRetainedMinor := 15000
              bnrPrevBankingDayRateRon4 := some 50000
              bnrRateDay := some (ymd 2026 7 14) } ] } with
      | .value r =>
          r.status == .computedFinalTax &&
          r.statutoryGrossReceiptsExactBani == some 425000 &&
          r.flatDeduction30ExactBani == some 127500 &&
          r.annualNetIncomeExactBani == some 297500 &&
          r.finalAnnualPitExactBani == some 29750 &&
          r.finalAnnualPitArt66Bani == some 29700 &&
          r.d212AndPaymentDueDay == some (ymd 2027 5 25) &&
          r.payableInFullToStateBudgetArt85s11 == some true
      | _ => false) = true ∧
    -- 3. Art. 91-93 F3: FP first trade by initial holder is non-taxable; short-circuit false works with omitted second flag;
    --    dividends + directTransferBetweenSpouses blocks on conflict 9300101.
    (match evalArt91To93InvestmentScopeAndExemptions {
        incomeDay := ymd 2026 6 1
        ceiAdministrator := .unknownAdministrator
        category := .securitiesNonDerivative
        issuerResidence := .romanianResident
        derivativeIntermediary := .unknownIntermediary
        accountOpenedAtQualifyingIntermediary := none
        claimedArt93s1 := .fondulProprietateaFirstTradeLaw247
        claimedArt93s2 := .none
        isFirstTradeOfShares := some true
        isInitialEntitledHolderOrHeir := some true } with
      | .value r => r.status == .nonTaxableArt93s1 && r.isRomanianSourceArt92 == some true && r.applicableArt93ProvisionCode == 930103
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions {
        incomeDay := ymd 2026 6 1
        ceiAdministrator := .unknownAdministrator
        category := .securitiesNonDerivative
        issuerResidence := .romanianResident
        derivativeIntermediary := .unknownIntermediary
        accountOpenedAtQualifyingIntermediary := none
        claimedArt93s1 := .fondulProprietateaFirstTradeLaw247
        claimedArt93s2 := .none
        isFirstTradeOfShares := some false
        isInitialEntitledHolderOrHeir := none } with
      | .value r => r.status == .taxableInvestmentIncome && r.isNonTaxableArt93 == some false
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions {
        incomeDay := ymd 2026 6 1
        ceiAdministrator := .unknownAdministrator
        category := .dividends
        issuerResidence := .romanianResident
        derivativeIntermediary := .unknownIntermediary
        accountOpenedAtQualifyingIntermediary := none
        claimedArt93s1 := .none
        claimedArt93s2 := .directTransferBetweenSpouses
        isFirstTradeOfShares := none
        isInitialEntitledHolderOrHeir := none } with
      | .blocked (.conflict c _) => c == scopeIdArt93IncompatibleExemption
      | _ => false) = true ∧
    -- 4. Art. 95 / 95^1: Principal excluded from both receipts and payments; positive gain + loss summed accurately.
    (match evalArt95DerivativesGainLoss {
        incomeYear := 2026
        intermediaryChannel := .nonResidentWithoutRoPermanentEstablishment
        hasSupportingDocuments := some true
        operations :=
          [ { operationDay := ymd 2026 3 10, operationKind := .closedPosition
              effectiveReceiptsBani := 1500000, principalReceiptsBani := 1000000
              effectivePaymentsInclCostsBani := 1200000, principalPaymentsBani := 1000000 }
          , { operationDay := ymd 2026 9 15, operationKind := .periodicSettlementWithoutClose
              effectiveReceiptsBani := 50000, principalReceiptsBani := 0
              effectivePaymentsInclCostsBani := 150000, principalPaymentsBani := 0 } ] } with
      | .value r =>
          r.status == .computedArt95s1NonIntermediated &&
          r.totalRevenueExclPrincipalBani == some 550000 &&
          r.totalExpenseExclPrincipalBani == some 350000 &&
          r.cumulativeNetGainOrLossBani == some 200000 &&
          r.sumPositiveOperationGainsBani == some 300000 &&
          r.sumOperationLossesBani == some 100000
      | _ => false) = true ∧
    -- 5. Art. 96^1(1) vs (2) F4: 2026 resident broker withholds 3% (>=365d) and 6% (<365d), tracks abroad count,
    --    and rejects investment gold on an Art. 96^1(1) intermediary!
    (match evalArt96s1IntermediaryAndGoldObligations {
        incomeYear := 2026
        entityRole := .roResidentIntermediary
        transactions :=
          [ { txDay := ymd 2026 11 10, instrumentKind := .securitiesArt94, sourceRegion := .abroad, heldDays := 400, gainOrLossBani := 1000000 }
          , { txDay := ymd 2026 11 12, instrumentKind := .derivativesArt95, sourceRegion := .romania, heldDays := 30, gainOrLossBani := 500000 } ] } with
      | .value r =>
          r.status == .obligationsArt96s1_1Intermediary &&
          r.abroadTransactionsCount == some 1 &&
          r.totalWithheldTaxExactBani == some 60000 &&
          r.latestWithholdingRemittanceDueDay == some (ymd 2026 12 21) &&
          r.anafArt132s2ReturnDueDay == some (ymd 2027 3 1)
      | _ => false) = true ∧
    -- 6. Art. 96 & 98 F5: Direct portfolio isolates foreign buckets by (country, class, sourceId); domestic combines classes.
    (match evalArt96To98AnnualDirectPortfolio {
        incomeYear := 2026
        targetCountryId := 0
        targetForeignAssetClass := .securities
        targetForeignSourceId := 0
        eligiblePriorCarryforwardLossBani := 1000000
        transactions :=
          [ { txDay := ymd 2026 4 1, assetClass := .otherFinancialInstrumentOperations, effectedThroughArt96s1Intermediary := false, sourceCountryId := 0, sourceId := 0, gainOrLossBani := 800000 }
          , { txDay := ymd 2026 8 1, assetClass := .investmentGold, effectedThroughArt96s1Intermediary := true, sourceCountryId := 0, sourceId := 0, gainOrLossBani := 200000 } ] } with
      | .value r =>
          r.annualNetGainOrLossBani == 1000000 &&
          r.lossOffsetCap70ExactBani == 700000 &&
          r.taxableAnnualNetGainExactBani == 300000 &&
          r.chapterXITaxRatePct == 16 &&
          r.annualPitExactBani == 48000 &&
          r.d212FilingDueDay == some (ymd 2027 5 25)
      | _ => false) = true ∧
    -- 7. Art. 97^1(1)-(2) F3/F5: 2025 mixed bond interest, short-circuit outOfScope on (some false, none), and Art. 66 rounded net.
    (match evalArt97s1ForeignMarketBondInterest {
        incomeYear := 2025
        issuerIsRomanianResidentCompany := some true
        issuedOnCapitalMarketOutsideRomania := some true
        isPublicDebtExemptArt93s1a := false
        payments :=
          [ { issuerPaymentDay := ymd 2025 6 10, accountCreditDay := ymd 2025 6 12, grossInterestBani := 400000 }
          , { issuerPaymentDay := ymd 2025 10 10, accountCreditDay := ymd 2025 10 12, grossInterestBani := 600000 } ] } with
      | .value r =>
          r.status == .mixedPreReformWithholdingAndD212 &&
          r.d212QualifyingGrossInterestBani == some 600000 &&
          r.preReformWithholdingGrossInterestBani == some 400000 &&
          r.d212TaxExactBani == some 60000 &&
          r.d212NetAfterTaxExactBani == some 540000 &&
          r.d212FilingAndPaymentDueDay == some (ymd 2026 5 25)
      | _ => false) = true := by
  decide +kernel

/-- A nested checkout fraction is already covered by the longer stay.
    The Art. 83(5) owner exception does not cover a usufructuary. -/
theorem art83_nested_stay_and_registration :
    (match evalArt83RentalScopeAndShortTerm {
        incomeYear := 2026, holderCapacity := .usufructuary, rentalNature := .shortTermPersonalRooms
        dwellings := [{ dwellingId := 1, isPersonalDwelling := some true, roomsLetShortTermCount := 1
                        stays := [
                          { guestId := 1, roomId := 1, checkInDay := ymd 2026 7 1,
                            checkOutDay := ymd 2026 7 31, hasFractionalDay := false },
                          { guestId := 1, roomId := 1, checkInDay := ymd 2026 7 2,
                            checkOutDay := ymd 2026 7 3, hasFractionalDay := true }] }] } with
      | .value r => r.maxUninterruptedGuestStayDays == some 30 &&
          r.qualifiesShortTermRoomsArt85 == some true && r.leaseRegistrationRequiredArt83s5 == some true
      | _ => false) = true := by
  decide +kernel

/-- HG Title IV point 4 rounds the base independently of the Art. 66 tax round. -/
theorem annual_base_and_tax_boundaries :
    annualPitBaseBani 100550 = 100500 ∧ annualPitBaseBani 100551 = 100600 ∧
    (match evalArt85ShortTermRoomsAnnual {
        incomeYear := 2026, totalShortTermRoomsAcrossDwellings := 2
        isArt68_3IndependentOperator := false, isPartialOrDiscontinuousYear := true
        activeLettingDaysInYear := 45
        receipts := [{ receiptDay := ymd 2026 7 15, currencyKind := .ron, grossAmountMinor := 143600
                       platformCommissionRetainedMinor := 0, bnrPrevBankingDayRateRon4 := none, bnrRateDay := none }] } with
      | .value r => r.annualNetIncomeExactBani == some 100520 &&
          r.finalAnnualPitExactBani == some 10050 && r.finalAnnualPitArt66Bani == some 10000
      | _ => false) = true := by
  decide +kernel

/-- Art. 96^1 annual reporting survives the absence of a taxable gain. -/
theorem art96s1_loss_only_reporting :
    (match evalArt96s1IntermediaryAndGoldObligations {
        incomeYear := 2026, entityRole := .roResidentIntermediary
        transactions := [{ txDay := ymd 2026 11 18, instrumentKind := .securitiesArt94
                           sourceRegion := .romania, heldDays := 365, gainOrLossBani := -30000 }] } with
      | .value r => r.mustWithholdDeclareAndPayTax == some false &&
          r.latestWithholdingRemittanceDueDay.isNone && r.mustSendAnnualTaxpayerStatement == some true &&
          r.anafArt132s2ReturnDueDay == some (ymd 2027 3 1)
      | _ => false) = true := by
  decide +kernel

/-- `Art. 93(1)(e)` and `Legea nr. 202/2026 Art. 6(2)` in `Art. 96^1`: a securities gain of `1,000 lei` realized on
    15 June 2027 in a CEI account bears no tax, so the intermediary has none to withhold and remit. A derivative
    gain of `1,000 lei` held 366 days is never asked the CEI fact and bears `30 lei`, and claimed as CEI income it
    conflicts with the act. -/
theorem art96s1_cei_income_during_holding :
    let tx (kind : Art96s1InstrumentKind) (cei : Option Bool) : Art96s1ObligationsFacts := {
      incomeYear := 2027, entityRole := .roResidentIntermediary
      transactions := [{ txDay := ymd 2027 6 15, instrumentKind := kind, sourceRegion := .romania
                         heldDays := 366, gainOrLossBani := 100000, ceiIncomeDuringHolding := cei }] }
    (match evalArt96s1IntermediaryAndGoldObligations (tx .securitiesArt94 (some true)) with
      | .value r => r.mustWithholdDeclareAndPayTax == some false && r.totalWithheldTaxArt66Bani == some 0 &&
          r.latestWithholdingRemittanceDueDay.isNone
      | _ => false) = true ∧
    (match evalArt96s1IntermediaryAndGoldObligations (tx .derivativesArt95 none) with
      | .value r => r.mustWithholdDeclareAndPayTax == some true && r.totalWithheldTaxArt66Bani == some 3000
      | _ => false) = true ∧
    (match evalArt96s1IntermediaryAndGoldObligations (tx .derivativesArt95 (some true)) with
      | .blocked (.conflict c _) => c == scopeIdArt93IncompatibleExemption
      | _ => false) = true := by
  decide +kernel

/-!
## CEI accounts in Articles 91, 92 and 93 (`Legea nr. 202/2026`, in force from 1 January 2027)
-/

private def ceiScopeCase (day : Day) (category : Art91InvestmentCategory) (administrator : Art92CeiAdministratorKind)
    (s1 : Art93s1ExemptionEvent) (s2 : Art93s2NonTaxableEvent) : Art91_93ScopeFacts :=
  { incomeDay := day
    category := category
    issuerResidence := .unknownIssuerResidence
    derivativeIntermediary := .unknownIntermediary
    accountOpenedAtQualifyingIntermediary := none
    claimedArt93s1 := s1
    claimedArt93s2 := s2
    isFirstTradeOfShares := none
    isInitialEntitledHolderOrHeir := none
    ceiAdministrator := administrator }

/-- An income year before the first covered year is blocked, whatever the holder and the kind of letting. -/
theorem art83_before_coverage (inp : Art83RentalScopeFacts) (h : inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear) :
    evalArt83RentalScopeAndShortTerm inp = .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay) := by
  unfold evalArt83RentalScopeAndShortTerm
  simp [h]

/-- A day before the first covered day is blocked, whatever the category. -/
theorem art91_93_before_coverage (inp : Art91_93ScopeFacts) (h : inp.incomeDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay) :
    evalArt91To93InvestmentScopeAndExemptions inp = .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay) := by
  unfold evalArt91To93InvestmentScopeAndExemptions
  simp [h]

/-- A CEI withdrawal, CEI income or CEI transfer on a covered day before 1 January 2027 is blocked:
    `Legea nr. 202/2026 Art. 20` applies the new letters to income realized from that day. -/
theorem art91_93_cei_blocked_before_start (inp : Art91_93ScopeFacts)
    (hcovered : RoFiscal.Articles.PitSscResidual.firstCoveredDay ≤ inp.incomeDay) (hcei : concernsCeiAccount inp = true)
    (hbefore : inp.incomeDay < RoFiscal.Parameters.Income.ceiDWithdrawalTaxRate.earliest.first) :
    evalArt91To93InvestmentScopeAndExemptions inp = .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeCeiBeforeStart) := by
  unfold evalArt91To93InvestmentScopeAndExemptions
  have hnot : ¬ inp.incomeDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay := Int.not_lt.mpr hcovered
  simp [hnot, hcei, hbefore]

/-- `Art. 91(f)`, `92(c)`, `93(1)(e)`, `93(2)(n)` on the first day and after: the outcome follows the account
    type and the administrator. A case without a CEI account keeps its outcome on both sides of the start day. -/
theorem art91_93_cei_cases :
    evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2026 12 31) .ceiDWithdrawal .romanianResident .none .none)
      = .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeCeiBeforeStart) ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 1 1) .ceiDWithdrawal .romanianResident .none .none) with
      | .value r => r.status == .taxableInvestmentIncome && r.isInvestmentIncomeArt91 && r.isRomanianSourceArt92 == some true
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 1 1) .ceiDWithdrawal .nonResidentWithoutRomanianPermanentEstablishment .none .none) with
      | .value r => r.status == .exemptCeiWithdrawal && r.isRomanianSourceArt92 == some false
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 1 1) .ceiDWithdrawal .unknownAdministrator .none .none) with
      | .value r => r.status == .needsSourceOrEligibilityEvidence
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 1 1) .ceiSWithdrawal .romanianResident .none .none) with
      | .value r => r.status == .exemptCeiWithdrawal && r.isInvestmentIncomeArt91 && r.isRomanianSourceArt92 == some true
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 3 1) .dividends .nonResidentWithRomanianPermanentEstablishment .ceiIncomeDuringHolding .none) with
      | .value r => r.status == .nonTaxableArt93s1 && r.applicableArt93ProvisionCode == 930105 && r.isRomanianSourceArt92 == some true
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 3 1) .dividends .nonResidentWithoutRomanianPermanentEstablishment .ceiIncomeDuringHolding .none) with
      | .value r => r.status == .taxableInvestmentIncome && r.isNonTaxableArt93 == some false
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 3 1) .securitiesNonDerivative .unknownAdministrator .none .ceiTransferToSameTypeAccountOrToHeirs) with
      | .value r => r.status == .nonTaxableArt93s2 && r.applicableArt93ProvisionCode == 930216
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions { ceiScopeCase (ymd 2027 3 1) .securitiesNonDerivative
          .nonResidentWithoutRomanianPermanentEstablishment .ceiIncomeDuringHolding .none with issuerResidence := .romanianResident } with
      | .value r => r.status == .taxableInvestmentIncome && r.isRomanianSourceArt92 == some true
      | _ => false) = true ∧
    (match evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 3 1) .financialDerivatives .romanianResident .ceiIncomeDuringHolding .none) with
      | .blocked (.conflict c _) => c == scopeIdArt93IncompatibleExemption
      | _ => false) = true ∧
    evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2024 12 31) .dividends .unknownAdministrator .none .none)
      = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2026 12 31) .dividends .unknownAdministrator .none .none)
      = evalArt91To93InvestmentScopeAndExemptions (ceiScopeCase (ymd 2027 1 1) .dividends .unknownAdministrator .none .none) := by
  decide +kernel

/-- `Art. 93(1)(e)` with `Art. 130(3^2)` for bond interest of 2027 under `Art. 97^1`: `1,000 lei` realized in a
    CEI account administered from Romania bear no tax and need no D212 entry, the same interest with a foreign
    administrator without a Romanian permanent establishment bears `100 lei`, and the rule asks the CEI fact
    when it is not given. Interest declared for 2025 but paid on `2024-12-20`, or paid on `2025-01-20` and
    credited on `2024-12-20`, blocks before coverage. -/
theorem art97s1_cei_income_during_holding :
    let bond (cei admin : Option Bool) : Art97s1BondInterestFacts := {
      incomeYear := 2027, issuerIsRomanianResidentCompany := some true
      issuedOnCapitalMarketOutsideRomania := some true, isPublicDebtExemptArt93s1a := false
      payments := [{ issuerPaymentDay := ymd 2027 6 10, accountCreditDay := ymd 2027 6 12, grossInterestBani := 100000 }]
      ceiIncomeDuringHolding := cei, ceiAdministratorInRomania := admin }
    (evalArt97s1ForeignMarketBondInterest (bond none none)).map (·.d212TaxExactBani) =
      .blocked (.missing [.inputFact "inp_cei_income_during_holding" []]) ∧
    (evalArt97s1ForeignMarketBondInterest (bond (some true) (some true))).map (·.d212TaxExactBani) =
      .value (some 0) ∧
    (evalArt97s1ForeignMarketBondInterest (bond (some true) (some false))).map (·.d212TaxExactBani) =
      .value (some 10000) ∧
    (evalArt97s1ForeignMarketBondInterest { bond none none with
      incomeYear := 2025
      payments := [{ issuerPaymentDay := ymd 2024 12 20, accountCreditDay := ymd 2025 1 3, grossInterestBani := 100000 }] }).map
        (·.d212TaxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt97s1ForeignMarketBondInterest { bond none none with
      incomeYear := 2025
      payments := [{ issuerPaymentDay := ymd 2025 1 20, accountCreditDay := ymd 2024 12 20, grossInterestBani := 100000 }] }).map
        (·.d212TaxExactBani) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.Articles.Art83_98
