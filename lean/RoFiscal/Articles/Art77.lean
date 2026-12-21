-- ABOUTME: Audited Gold formalization of Fiscal Code Article 77 (Titlul IV — Deducere personala, 2023-2026 snapshot).
-- ABOUTME: Covers Art. 77(1)-(14), Art. 59(1)(a)/(2)/(2^1) residence & >183-day stays, HG IV pct. 13 & 16(4) timing/custody/transfer, and Art. 77(10) birthday-month open question.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.List
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05

namespace RoFiscal.Articles.Art77

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (23 Active Title IV `T05` Statutory Nodes)

Every paragraph of `Art. 77(1)-(14)`, plus the directly referenced `Art. 59(1), (2), (2^1), (3), (4), (5), (7)`,
`Art. 62`, and `Art. 66` nodes, is pinned below via its `normalize_v1` SHA-256 digest and kernel-verified
against `RoFiscal.Generated.CF.T05.tree`.
-/

private def art77_t05_cites : List Cite := [
  { art := 5900, para :=  100, textSha := 0xc86c7ac11db2cfb7e3b68ea36b7ddf84de0d8d3e8496011b60ee44ca507bef29 }, -- Art. 59(1)
  { art := 5900, para :=  200, textSha := 0xdfd1700d9a93cb581a86ab59b9e38a0d13f1ab7d779de76320d9b59a772970fa }, -- Art. 59(2)
  { art := 5900, para :=  201, textSha := 0x173bc54a27733caed2f550db76b02c23328b69ba5b8ed3d1a12b83e50f3c9a53 }, -- Art. 59(2^1)
  { art := 5900, para :=  300, textSha := 0xeea3de68d176e32e3ae41dc3bb2ad446eed3776fd1403628738cd1f4489b1dee }, -- Art. 59(3)
  { art := 5900, para :=  400, textSha := 0x3486ff0b1012eb7d197fcfd778a58e90400128996dad7ab936c6c558f3b82851 }, -- Art. 59(4)
  { art := 5900, para :=  500, textSha := 0x17de3780eec044d20647e6906a18b7fb4eeff739a660d81f807b5ac5ae42d7c8 }, -- Art. 59(5)
  { art := 5900, para :=  700, textSha := 0x9a0974306103958a1598576dd8601e9f86553305a04793079376d1516d684f03 }, -- Art. 59(7)
  { art := 6200, para :=    0, textSha := 0xae736f539bd8e83ddec9e701feb1a52dd131fdb575d91dfd7410a460091dc37d }, -- Art. 62
  { art := 6600, para :=    0, textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66
  { art := 7700, para :=  100, textSha := 0x84ea173265f3ff2bda544e62c64aff7902dc3ee9529e2474ceed5711feba28ce }, -- Art. 77(1)
  { art := 7700, para :=  200, textSha := 0xd792b6392c1db362dd521a1f3f62fea4983d2e81b846ab76c0dc46895f1a380f }, -- Art. 77(2)
  { art := 7700, para :=  300, textSha := 0x0b967db6cd438118b92e4ce8d1edef0d05294a6d6de6062d915dcda828eb0c70 }, -- Art. 77(3)
  { art := 7700, para :=  400, textSha := 0x31961563a6f1ef7065daff40cf8501ce7961fd38edad7b785dadf3224509f091 }, -- Art. 77(4)
  { art := 7700, para :=  500, textSha := 0xb3ee951b28cdda097a7aafe1a63cf71618995c2fec5406401982925ac595d763 }, -- Art. 77(5)
  { art := 7700, para :=  600, textSha := 0x8b76c1fea8de19eb1da47224221f3d262c3f3193ce3343112ef14ac807206c09 }, -- Art. 77(6)
  { art := 7700, para :=  700, textSha := 0xbc3a1c88e43051eb8b3f078ba5cc86fc56c81c481862f063eba9f628e439720d }, -- Art. 77(7)
  { art := 7700, para :=  800, textSha := 0xaabf17f3a240a03d465af663d791611828f9507d175e85371b62358a35cb4347 }, -- Art. 77(8)
  { art := 7700, para :=  900, textSha := 0x2149cb2259f9767a734a86feaf8f872229c0f0fcc5516beb0d14c038be36d8a1 }, -- Art. 77(9)
  { art := 7700, para := 1000, textSha := 0x41ae55ce7493bcca888ae2f9947bee821ca8a9639448e699893f7ad1280d1dcb }, -- Art. 77(10)
  { art := 7700, para := 1100, textSha := 0x624139cff372cca12d9c4b96de7e2b17c67a286174a2ed9c7d9739c550b1758a }, -- Art. 77(11)
  { art := 7700, para := 1200, textSha := 0xd51537611c93ebe068ddce7c0e20a9ed0f0ba5c1717f2455f0237b98b82c5f7e }, -- Art. 77(12)
  { art := 7700, para := 1300, textSha := 0xc4a7464db454392b9570d8b1f957fb4460a64b403211b24d06379f57eb71702c }, -- Art. 77(13)
  { art := 7700, para := 1400, textSha := 0x7ebb7ea538620b9dbd6afc8dfe3ace1632a905333f8047c8e7ba68c19328cea1 }  -- Art. 77(14)
]

theorem art77_cites_count :
    art77_t05_cites.length = 23 := by
  decide +kernel

theorem art77_cites_fresh :
    art77_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

theorem art77_cites_catches_single_bit_mutation :
    Corpus.citeFresh RoFiscal.Generated.CF.T05.tree
      { art := 7700, para := 1000
        textSha := 0x41ae55ce7493bcca888ae2f9947bee821ca8a9639448e699893f7ad1280d1dcb ^^^ 1 } = false := by
  decide +kernel

/-!
## 2. Typed Blocker & Missing-Fact Identifiers

Note on `scopeIdArt77_10BirthdayMonth`:
`Art. 77(10)` (enacted by `OG nr. 16/2022 Art. I pct. 40`, effective `2023-01-01`) grants the
supplementary personal deduction for individuals aged up to 26 (`lit. a)`) and enrolled children
aged up to 18 (`lit. b)`), without specifying whether the deduction continues or ceases in the
calendar month in which the birthday occurs. `Art. 77(8)` expressly scopes whole-month rounding to
basic personal deductions (`deducerea personală de bază`), and `HG nr. 1/2016 Titlul IV pct. 13`
was last amended in 2018 before `Art. 77(10)` existed. Accordingly, whenever a turning-26 or
turning-18 birthday month is dispositive, Lean explicitly surfaces `.blocked (.disputed scopeIdArt77_10BirthdayMonth)`.
-/

def scopeIdArt77FractionalGrossGap : Nat := 77040001
def scopeIdDuplicateChildId : Nat := 77100200
def scopeIdDuplicateDependantId : Nat := 77050100

private def scopeIdArt77InvalidMonth : Nat := 77000012
private def scopeIdArt77InvalidMinimumWage : Nat := 77030001
private def scopeIdArt77InvalidSupportInterval : Nat := 77080001
private def scopeIdArt77ResidenceDayOutsideMonth : Nat := 77010001
private def scopeIdArt77InvalidPresenceInterval : Nat := 77010002
private def scopeIdArt77NetExceedsGross : Nat := 77020001
private def scopeIdArt77SubOneLeuGrossGap : Nat := 77040002
private def scopeIdArt77EmployeeNotYetBorn : Nat := 77100001
private def scopeIdArt77OccasionalIncomeInvalidMonth : Nat := 77050001
private def scopeIdArt77OccasionalIncomeDecGap : Nat := 77050012
private def scopeIdArt77_10BirthdayMonth : Nat := 77100026
private def scopeIdArt77ContradictoryOtherEmployerClaim : Nat := 77130002

private def factKeyArt77SubstantiatedPresenceEnd (idx : Nat) : FactKey :=
  .inputFact "inp_residence_basis_foreign_physical_presence_art59_2s1_presence_stays_departure_date" [idx]
private def factKeyArt77ScalarAllocationEvidence : FactKey :=
  .inputFact "inp_dependant_allocation_shared_allocated_here_agreement_evidence_provided" []
private def factKeyArt77ScalarDependantOwnDeclaration : FactKey :=
  .inputFact "inp_dependant_dependant_own_declaration_provided" []
private def factKeyArt77ListAllocationEvidence (idx : Nat) : FactKey :=
  .inputFact "inp_dependants_allocation_shared_allocated_here_agreement_evidence_provided" [idx]
private def factKeyArt77ListDependantOwnDeclaration (idx : Nat) : FactKey :=
  .inputFact "inp_dependants_dependant_own_declaration_provided" [idx]
private def factKeyArt77EnrolmentDocument (idx : Nat) : FactKey :=
  .inputFact "inp_enrolled_children_has_enrolment_document" [idx]
private def factKeyArt77BeneficiaryParentDeclaration (idx : Nat) : FactKey :=
  .inputFact "inp_enrolled_children_has_beneficiary_declaration" [idx]
private def factKeyArt77MultiEmployerChildDeclaration (idx : Nat) : FactKey :=
  .inputFact "inp_enrolled_children_has_no_other_employer_declaration" [idx]

/-!
## 3. Domain Types
-/

/-- Main employment (`funcția de bază`) status under `Art. 77(1)` and `HG 1/2016 Titlul IV pct. 14(9)`. -/
inductive MainEmploymentStatus where
  | singleEmployer
  | multipleEmployersDeclaredMainHere
  | secondaryEmployment
deriving DecidableEq, Repr

/-- Same-month employer transfer status under `HG 1/2016 Titlul IV pct. 16(4)`.
    In a transfer month, personal deduction is granted only by the first employer (up to income
    realized until liquidation), even when the first employer had zero allowance to apply. -/
inductive SameMonthMainJobTransfer where
  | noTransferInMonth
  | transferredFirstEmployer
  | transferredSubsequentEmployer
deriving DecidableEq, Repr

/-- Inclusive dependant support date interval under `Art. 77(8)` (`endDay = none` means ongoing). -/
structure SupportInterval where
  startDay : Day
  endDay : Option Day
deriving DecidableEq, Repr

/-- Inclusive physical presence stay in Romania under `Art. 7 pct. 28 lit. c)` and `Art. 59(2^1), (4)`.
    `departureDay = none` indicates an ongoing stay substantiated only through the evaluation date
    (assumed future stay days beyond `evalDay` are never projected as established presence). -/
structure PresenceStay where
  arrivalDay : Day
  departureDay : Option Day
deriving DecidableEq, Repr

/-- Statutory residence basis evaluated strictly against the three routes listed in `Art. 77(1)`:
    `Art. 59(1)(a)`, `Art. 59(2)`, and `Art. 59(2^1)`. Excludes the `Art. 59(7)` non-DTT emigration tail
    and derives the `> 183` days rolling 12-month presence test from supplied stays. -/
inductive Art77ResidenceBasis where
  | roDomiciledArt59_1a
  | roDomiciledMovedToTreatyState (changeDay : Day) (hasForeignCert : Bool)
  | roDomiciledMovedToNonTreatyStateArt59_7 (changeYear : Nat)
  | foreignVitalInterestsArt59_2 (firstDay : Day) (departureDay : Option Day) (hasForeignTreatyCert : Bool)
  | foreignPhysicalPresenceArt59_2s1 (presenceStays : List PresenceStay) (hasForeignTreatyCert : Bool)
  | nonResidentOther
deriving DecidableEq, Repr

/-- Family relationship classification under `Art. 77(5), (7)` and `HG 1/2016 Titlul IV pct. 13(2)-(3), (6)`. -/
inductive DependantRelationship where
  | spouse
  | ownChild
  | spouseChild
  | parentOrSpouseParent
  | grandparentOrSpouseGrandparent
  | grandchildOrSpouseGrandchild
  | siblingOrSpouseSibling
  | minorUnderGuardianship
  | minorInFosterPlacement
  | relativeBeyondSecondDegree
  | unrelatedPerson
deriving DecidableEq, Repr

/-- Legal custody and new-family status for minor children under `HG 1/2016 Titlul IV pct. 13(6)`. -/
inductive MinorCustodyStatus where
  | jointParentalAuthorityOrGuardianOrFoster
  | priorMarriageEntrustedToTaxpayer
  | priorMarriageNewFamilySpouse
  | priorMarriageNotEntrustedToHousehold
deriving DecidableEq, Repr

/-- Multi-taxpayer allocation status under `Art. 77(6)` and `HG 1/2016 Titlul IV pct. 13(6), (9)-(10)`. -/
inductive DependantAllocation where
  | soleSupporter
  | sharedAllocatedHere (agreementEvidenceProvided : Option Bool)
  | sharedAllocatedElsewhere
  | sharedNoAgreementOrCompetingClaim
deriving DecidableEq, Repr

/-- Prior-month claim & document timing state under `HG 1/2016 Titlul IV pct. 13(8)(a)-(b), (12)-(13)`. -/
inductive DependantClaimStatus where
  | newClaimDocsCompleteInOrBeforeMonth
  | newClaimDocsNotYetCompleteInMonth
  | existingValidClaimNoPriorBreach
  | existingClaimPriorMonthBreach
deriving DecidableEq, Repr

/-- Monthly or occasional income category of a dependant under `Art. 77(5)` and `HG 1/2016 Titlul IV pct. 13(7)`. -/
inductive DependantIncomeKind where
  | taxableMonthly
  | nonTaxableCountableMonthly
  | occasionalIncome (realizationMonth : Nat)
  | scholarshipArt62o
  | sportAwardsArt62w
  | studentCompetitionPrizesArt62x
  | survivorPension
  | disabilitySocialBenefitLaw448Art58
deriving DecidableEq, Repr

/-- Individual income item received by a dependant. -/
structure DependantIncomeItem where
  kind : DependantIncomeKind
  amountBani : Nat
deriving DecidableEq, Repr

/-- Dependant profile for `Art. 77(5)-(9)` and `HG 1/2016 Titlul IV pct. 13(2)-(13)` evaluation. -/
structure Art77DependantSpec where
  id : Nat
  relationship : DependantRelationship
  birthDay : Day
  employedMinorUnderLaborCode : Bool
  maintainedByInstitution : Bool
  minorCustody : MinorCustodyStatus
  adultServingCustodialSentence : Bool
  supportIntervals : List SupportInterval
  allocation : DependantAllocation
  dependantOwnDeclarationProvided : Option Bool
  claimState : DependantClaimStatus
  incomeItems : List DependantIncomeItem
  hillOrPlainAgriculturalForestM2 : Nat
  mountainAgriculturalForestM2 : Nat
deriving DecidableEq, Repr

/-- Detailed eligibility determination for a single dependant under `Art. 77(5)-(9)` and `HG IV pct. 13`. -/
inductive DependantEligibilityStatus where
  | eligibleAutomaticMinor
  | eligibleAdultOrRelative
  | eligibleExistingClaimReducesNextMonth
  | ineligibleNotYetBorn
  | ineligibleRelationship
  | ineligibleNotSupportedInMonth
  | ineligibleNoLegalCustody
  | ineligibleLandExceedsLimit
  | ineligibleEmployedMinor
  | ineligibleAdultCustodialSentence
  | ineligibleIncomeExceeds20PctMinimumWage
  | ineligiblePriorMonthIncomeBreach
  | ineligibleDocumentsNotSubmittedInMonth
  | ineligibleAllocatedElsewhere
  | ineligibleCompetingClaimOrNoAgreement
  | ineligibleMissingAllocationEvidence
  | ineligibleMissingDependantDeclaration
deriving DecidableEq, Repr

/-- Input for single-dependant check under `Art. 77(5)-(9)`. -/
structure Art77DependantCheckFacts where
  payrollYear : Nat
  payrollMonth : Nat
  monthMinWagesBani : List Nat
  dependant : Art77DependantSpec
deriving DecidableEq, Repr

/-- Output of single-dependant check under `Art. 77(5)-(9)`.
    `countableMonthlyIncomeRat` is `none` on short-circuit/automatic-minor branches where income
    is legally disregarded or not reached, avoiding false zeros. -/
structure Art77DependantResult where
  eligible : Bool
  automaticMinorDependant : Bool
  supportedInMonth : Bool
  selectedMinimumWageBani : Nat
  monthlyIncomeCapRat : Rat
  countableMonthlyIncomeRat : Option Rat
  excludedIncomeBani : Nat
  reducesStartingNextMonth : Bool
  status : DependantEligibilityStatus
deriving DecidableEq, Repr

/-- Input for fiscal-year support period rounding under `Art. 77(8)`. -/
structure Art77SupportPeriodFacts where
  fiscalYear : Nat
  intervals : List SupportInterval
deriving DecidableEq, Repr

/-- Output of fiscal-year support period rounding under `Art. 77(8)`. -/
structure Art77SupportPeriodResult where
  fiscalYear : Nat
  supportedCalendarMonths : List Nat
  roundedWholeMonths : Nat
  exactSupportedDaysInYear : Nat
deriving DecidableEq, Repr

/-- Parent capacity classification under `Art. 77(11)` for the `Art. 77(10) lit. b)` child deduction. -/
inductive Art77ParentCapacity where
  | naturalParent
  | adopter
  | entrustedForAdoption
  | fosterPlacement
  | guardian
  | designatedPersonLaw272Art104_2
  | stepParentWithoutAdoptionOrDesignation
  | otherRelativeOrThirdParty
deriving DecidableEq, Repr

/-- Allocation between two supporting parents under `Art. 77(12)`. -/
inductive TwoParentChildAllocation where
  | designatedToThisParent
  | designatedToOtherParent
  | bothClaimingOrUndecided
deriving DecidableEq, Repr

/-- Parental support arrangement under `Art. 77(12)`. -/
inductive ChildSupportArrangement where
  | soleSupportingParent
  | bothParents (allocation : TwoParentChildAllocation)
deriving DecidableEq, Repr

/-- Enrolled minor child profile for `Art. 77(10) lit. b), (11), (12), (13)`.
    All three document flags (`hasEnrolmentDocument`, `hasBeneficiaryDeclaration`,
    `hasNoOtherEmployerDeclaration`) are top-level fields so `Art. 77(12)` two-parent support,
    `Art. 77(13)` multi-employer support (which expressly adds the `(12)` documents even for a
    sole supporting parent), and sole-parent single-employer substantiation are independently verifiable. -/
structure Art77EnrolledChildSpec where
  id : Nat
  birthDay : Day
  parentCapacity : Art77ParentCapacity
  enrolledInEducationalUnit : Bool
  hasEnrolmentDocument : Option Bool
  supportArrangement : ChildSupportArrangement
  hasBeneficiaryDeclaration : Option Bool
  claimsAtOtherEmployer : Bool
  hasNoOtherEmployerDeclaration : Option Bool
deriving DecidableEq, Repr

/-- Reason why monthly personal deduction applies or is denied at the taxpayer level (`Art. 77(1), (2), (14)`). -/
inductive Art77EligibilityStatus where
  | eligible
  | ineligiblePermanentMissionAbroad
  | ineligibleSecondaryEmployment
  | ineligibleSubsequentEmployerSameMonthTransfer
  | ineligibleNonResidentArt59
  | ineligibleNonPositiveNetIncome
deriving DecidableEq, Repr

/-- Input for standalone supplementary personal deduction (`Art. 77(1)-(3), (10)-(14)`). -/
structure Art77SupplementaryFacts where
  payrollYear : Nat
  payrollMonth : Nat
  residenceEvalDay : Day
  residenceBasis : Art77ResidenceBasis
  mainEmployment : MainEmploymentStatus
  sameMonthTransfer : SameMonthMainJobTransfer
  permanentMissionAbroad : Bool
  monthMinWagesBani : List Nat
  grossMonthlyBani : Nat
  netBeforePersonalBani : Nat
  employeeBirthDay : Day
  enrolledChildren : List Art77EnrolledChildSpec
deriving DecidableEq, Repr

/-- Output of standalone supplementary personal deduction (`Art. 77(10)-(13)`). -/
structure Art77SupplementaryResult where
  eligibilityStatus : Art77EligibilityStatus
  selectedMinimumWageBani : Nat
  grossCeilingBani : Nat
  youthEligible : Bool
  youthExactRat : Rat
  youthArt66Bani : Bani
  eligibleChildrenCount : Nat
  childDeductionBani : Bani
  supplementaryTotalBani : Bani
  appliedSupplementaryBani : Bani
deriving DecidableEq, Repr

/-- Monthly personal deduction input (`Art. 77(1)-(14)`). -/
structure Art77PersonalDeductionFacts where
  payrollYear : Nat
  payrollMonth : Nat
  residenceEvalDay : Day
  residenceBasis : Art77ResidenceBasis
  mainEmployment : MainEmploymentStatus
  sameMonthTransfer : SameMonthMainJobTransfer
  permanentMissionAbroad : Bool
  monthMinWagesBani : List Nat
  grossMonthlyBani : Nat
  netBeforePersonalBani : Nat
  employeeBirthDay : Day
  dependants : List Art77DependantSpec
  enrolledChildren : List Art77EnrolledChildSpec
deriving DecidableEq, Repr

/-- Monthly personal deduction output (`Art. 77(1)-(14)`).
    `basicTableBracket`, `basicTableRateBps`, and `eligibleDependantsCount` are `Option` so
    above-ceiling or taxpayer-ineligible runs do not fabricate zero rates or dependant counts. -/
structure Art77PersonalDeductionResult where
  eligibilityStatus : Art77EligibilityStatus
  selectedMinimumWageBani : Nat
  grossCeilingBani : Nat
  basicTableBracket : Option Nat
  basicTableRateBps : Option Nat
  eligibleDependantsCount : Option Nat
  basicExactRat : Rat
  basicArt66Bani : Bani
  youthEligible : Bool
  youthExactRat : Rat
  youthArt66Bani : Bani
  eligibleChildrenCount : Nat
  childDeductionBani : Bani
  supplementaryTotalBani : Bani
  rawTotalBani : Bani
  totalAppliedBani : Bani
deriving DecidableEq, Repr

/-!
## 4. Internal Helpers (Minimum Wage, Dates, Rolling 183-Day Stay, Ages, Support Periods, Dependants, Children)
-/

private def minPosListAux (cur : Nat) : List Nat → Option Nat
  | [] => some cur
  | x :: xs =>
      if x == 0 then none
      else minPosListAux (min cur x) xs

/-- `Art. 77(3)` second sentence: select the lowest positive national gross minimum wage supplied for the month. -/
private def selectLowestMinimumWageBani (ws : List Nat) : Verdict Nat :=
  match ws with
  | [] => .blocked (.outOfScope scopeIdArt77InvalidMinimumWage)
  | w :: rest =>
      if w == 0 then .blocked (.outOfScope scopeIdArt77InvalidMinimumWage)
      else match minPosListAux w rest with
        | none => .blocked (.outOfScope scopeIdArt77InvalidMinimumWage)
        | some lo => .value lo

private def firstCoveredYear77 : Nat := 2025

private def validatePayrollMonth (year month : Nat) : Verdict (Day × Day) :=
  if year < firstCoveredYear77 then
    .blocked (.beforeCoverage (ymd firstCoveredYear77 1 1))
  else if month < 1 || 12 < month then
    .blocked (.outOfScope scopeIdArt77InvalidMonth)
  else
    let yInt : Int := (year : Int)
    .value (ymd yInt month 1, ymd yInt month (daysInMonth yInt month))

private def validateSupportInterval (iv : SupportInterval) : Bool :=
  match iv.endDay with
  | none => true
  | some e => decide (iv.startDay ≤ e)

private def validateSupportIntervals (ivs : List SupportInterval) : Verdict Unit :=
  if ivs.all validateSupportInterval then .value ()
  else .blocked (.conflict scopeIdArt77InvalidSupportInterval 7708)

private def intervalOverlapsRange (rangeStart rangeEnd : Day) (minStart : Option Day) (iv : SupportInterval) : Bool :=
  let effStart : Day :=
    match minStart with
    | none => iv.startDay
    | some ms => max iv.startDay ms
  let effEnd : Day :=
    match iv.endDay with
    | none => rangeEnd
    | some e => min e rangeEnd
  let clippedStart : Day := max effStart rangeStart
  decide (clippedStart ≤ effEnd)

private def insertMergedInterval (seg : Day × Day) : List (Day × Day) → List (Day × Day)
  | [] => [seg]
  | (a, b) :: rest =>
      if seg.2 + 1 < a then
        seg :: (a, b) :: rest
      else if b + 1 < seg.1 then
        (a, b) :: insertMergedInterval seg rest
      else
        insertMergedInterval (min seg.1 a, max seg.2 b) rest

private def clipAndMergeForYear (yearStart yearEnd : Day) (ivs : List SupportInterval) : List (Day × Day) :=
  ivs.foldl (fun acc iv =>
    let lo := max iv.startDay yearStart
    let hi := match iv.endDay with | none => yearEnd | some e => min e yearEnd
    if lo ≤ hi then insertMergedInterval (lo, hi) acc else acc
  ) []

private def mergedSegmentsDayCount (segs : List (Day × Day)) : Nat :=
  segs.foldl (fun acc (a, b) => acc + (b - a + 1).toNat) 0

/-- Start day of the 12-consecutive-month interval ending on `endD` (`Codul civil Art. 2552`). -/
private def rolling12MonthStart (endD : Day) : Day :=
  let (y, m, d) := Core.dayToYmd endD
  let prevY : Int := y - 1
  let prevD : Nat := min d (daysInMonth prevY m)
  ymd prevY m prevD + 1

private def daysInWindow (winStart winEnd : Day) (segs : List (Day × Day)) : Nat :=
  segs.foldl (fun acc (a, b) =>
    let lo := max a winStart
    let hi := min b winEnd
    if lo ≤ hi then acc + (hi - lo + 1).toNat else acc
  ) 0

private def validatePresenceStay (s : PresenceStay) : Bool :=
  match s.departureDay with
  | none => true
  | some d => decide (s.arrivalDay ≤ d)

private def yearDayEndpoints (payrollYear : Nat) : List Day :=
  let yInt : Int := (payrollYear : Int)
  let ys : Day := ymd yInt 1 1
  let n : Nat := if isLeapYear yInt then 366 else 365
  (List.range n).map (fun (i : Nat) => ys + Int.ofNat i)

private def checkPresenceHorizon
    (payrollYear : Nat)
    (evalDay openEndCap : Day)
    (relStays : List PresenceStay) : Bool :=
  let merged : List (Day × Day) :=
    relStays.foldl (fun acc s =>
      let hi : Day := match s.departureDay with | none => openEndCap | some d => d
      if s.arrivalDay ≤ hi then insertMergedInterval (s.arrivalDay, hi) acc else acc
    ) []
  (yearDayEndpoints payrollYear).any (fun e =>
    let ws := rolling12MonthStart e
    if daysInWindow ws e merged > 183 then
      let boundsInWin : Option (Day × Day) :=
        merged.foldl (fun acc (a, b) =>
          let lo := max a ws
          let hi := min b e
          if lo ≤ hi then
            match acc with
            | none => some (lo, b)
            | some (prevArr, prevDep) => some (min prevArr lo, max prevDep b)
          else acc
        ) none
      match boundsInWin with
      | none => false
      | some (arr, dep) =>
          decide (arr ≤ evalDay) && decide (evalDay ≤ dep)
    else false)

/-- Evaluate `Art. 7 pct. 28 lit. c)` & `Art. 59(2^1)` from supplied presence stays:
    - Scans EVERY calendar-day endpoint in `payrollYear` so leap-year rolling 12-month windows
      (e.g. ending Feb 28 after a Feb 29 start) are never missed when a stay extends past Feb 28.
    - Ignores unrelated future-year stays starting after `yearEnd` so a later-year open stay
      never erases a `payrollYear` departure under `Art. 59(4)`.
    - Evaluates substantiated presence first (clipping open stays at `evalDay`); if future
      unsubstantiated days on an open stay would be decisive, blocks on `factKeyArt77SubstantiatedPresenceEnd`
      rather than projecting unverified future presence. -/
private def evalPhysicalPresence183Art59_2s1
    (payrollYear : Nat)
    (evalDay : Day)
    (presenceStays : List PresenceStay)
    (hasForeignTreatyCert : Bool) : Verdict Bool :=
  if !presenceStays.all validatePresenceStay then
    .blocked (.conflict scopeIdArt77InvalidPresenceInterval 7701)
  else if hasForeignTreatyCert then
    .value false
  else
    let yearEnd : Day := ymd (payrollYear : Int) 12 31
    let relStays : List PresenceStay := presenceStays.filter (fun s => decide (s.arrivalDay ≤ yearEnd))
    if checkPresenceHorizon payrollYear evalDay evalDay relStays then
      .value true
    else if checkPresenceHorizon payrollYear evalDay yearEnd relStays then
      let missingStays :=
        presenceStays.zipIdx.filterMap fun (s, idx) =>
          if decide (s.arrivalDay ≤ yearEnd) && s.departureDay.isNone then
            some (factKeyArt77SubstantiatedPresenceEnd idx)
          else none
      .blocked (.missing missingStays)
    else
      .value false

/-- Exact anniversary date (`birthDay + years`), clamping Feb 29 to Feb 28 in non-leap years per `Codul civil Art. 2552(2)`. -/
private def anniversaryDay (birthDay : Day) (years : Nat) : Day :=
  let (byInt, bm, bd) := Core.dayToYmd birthDay
  let ty : Int := byInt + (years : Int)
  ymd ty bm (min bd (daysInMonth ty bm))

private inductive AgeBoundStatus where
  | notYetBorn
  | strictlyUnderInWholeMonth
  | turnsAgeDuringMonth
  | alreadyReachedBeforeMonth
deriving DecidableEq, Repr

/-- Exact calendar-month comparison of `birthDay + limitYears` against `(payrollYear, payrollMonth)`. -/
private def ageBoundStatusInMonth (birthDay : Day) (limitYears payrollYear payrollMonth : Nat) : AgeBoundStatus :=
  let (byInt, bm, _) := Core.dayToYmd birthDay
  let pyInt : Int := (payrollYear : Int)
  if pyInt < byInt || (pyInt == byInt && payrollMonth < bm) then
    .notYetBorn
  else
    let targetY : Int := byInt + (limitYears : Int)
    if pyInt < targetY || (pyInt == targetY && payrollMonth < bm) then
      .strictlyUnderInWholeMonth
    else if pyInt == targetY && payrollMonth == bm then
      .turnsAgeDuringMonth
    else
      .alreadyReachedBeforeMonth

private def isOrdinaryEligibleRelationship : DependantRelationship → Bool
  | .spouse
  | .ownChild
  | .spouseChild
  | .parentOrSpouseParent
  | .grandparentOrSpouseGrandparent
  | .grandchildOrSpouseGrandchild
  | .siblingOrSpouseSibling => true
  | .minorUnderGuardianship
  | .minorInFosterPlacement
  | .relativeBeyondSecondDegree
  | .unrelatedPerson => false

private def isMinorProtectedRelationship : DependantRelationship → Bool
  | .ownChild
  | .spouseChild
  | .minorUnderGuardianship
  | .minorInFosterPlacement => true
  | _ => false

/-- `Art. 77(11)`: exact statutory 6-category parent classifier for `Art. 77(10) lit. b)`. -/
private def isQualifyingArt77Parent : Art77ParentCapacity → Bool
  | .naturalParent
  | .adopter
  | .entrustedForAdoption
  | .fosterPlacement
  | .guardian
  | .designatedPersonLaw272Art104_2 => true
  | .stepParentWithoutAdoptionOrDesignation
  | .otherRelativeOrThirdParty => false

private def sumExcludedIncomeBani (items : List DependantIncomeItem) : Nat :=
  items.foldl (fun acc item =>
    match item.kind with
    | .scholarshipArt62o
    | .sportAwardsArt62w
    | .studentCompetitionPrizesArt62x
    | .survivorPension
    | .disabilitySocialBenefitLaw448Art58 => acc + item.amountBani
    | _ => acc
  ) 0

/-- Compute `(priorOccasionalShareRat, currentMonthlyRat, excludedIncomeBani)` for `payrollMonth`
    under `Art. 77(5)` and `HG 1/2016 Titlul IV pct. 13(7)`:
    - Occasional income realized in month `m` does NOT count when `payrollMonth < m` (future receipt)
      and does NOT count in the realization month `payrollMonth == m` (when `m < 12`, allocated over
      months `m + 1 .. 12`).
    - Only when `payrollMonth == 12` and an occasional receipt occurs in month `12` (`amount > 0`)
      is the `12 - 12 = 0` statutory zero-divisor gap triggered. -/
private def evalDependantCountableIncomeForMonth
    (payrollMonth : Nat)
    (items : List DependantIncomeItem) : Verdict (Rat × Rat × Nat) :=
  items.foldl (fun vAcc item =>
    Core.Verdict.bind vAcc fun (priorOccRat, curMonthlyRat, exclBani) =>
      match item.kind with
      | .taxableMonthly | .nonTaxableCountableMonthly =>
          .value (priorOccRat, curMonthlyRat + (item.amountBani : Rat), exclBani)
      | .occasionalIncome m =>
          if m < 1 || 12 < m then
            .blocked (.outOfScope scopeIdArt77OccasionalIncomeInvalidMonth)
          else if payrollMonth < m then
            .value (priorOccRat, curMonthlyRat, exclBani)
          else if payrollMonth == m then
            if m == 12 && item.amountBani > 0 then
              .blocked (.disputed scopeIdArt77OccasionalIncomeDecGap)
            else
              .value (priorOccRat, curMonthlyRat, exclBani)
          else
            -- Here `m < payrollMonth ≤ 12`, so `12 - m ≥ 1`.
            let remMonths : Nat := 12 - m
            .value (priorOccRat + ((item.amountBani : Rat) / (remMonths : Rat)), curMonthlyRat, exclBani)
      | .scholarshipArt62o
      | .sportAwardsArt62w
      | .studentCompetitionPrizesArt62x
      | .survivorPension
      | .disabilitySocialBenefitLaw448Art58 =>
          .value (priorOccRat, curMonthlyRat, exclBani + item.amountBani)
  ) (.value (0, 0, 0))

private def validateIncomeItemMonths (items : List DependantIncomeItem) : Verdict Unit :=
  if items.all (fun item =>
    match item.kind with
    | .occasionalIncome m => 1 ≤ m && m ≤ 12
    | _ => true)
  then .value ()
  else .blocked (.outOfScope scopeIdArt77OccasionalIncomeInvalidMonth)

private def dayCoveredByIntervals (day : Day) (birthDay : Day) (ivs : List SupportInterval) : Bool :=
  ivs.any (intervalOverlapsRange day day (some birthDay))

/-- Check whether a minor turning 18 during `payrollMonth` had actual minor support prior to
    the 18th birthday (`HG IV pct. 13(6), (12)`):
    - If turning 18 on day ≥ 2 of `payrollMonth`, require actual minor support in `[monthStart, b18 - 1]`
      (or institutional care).
    - If turning 18 on day 1 of `payrollMonth` (`b18 == monthStart`), restrict carryover strictly to
      a documented continuing entitlement (`existingValidClaimNoPriorBreach`) whose interval union
      covers both `b18 - 1` and `b18` continuously (invariant under adjacent interval splits, while
      blocking genuine gaps and disconnected fresh claims). -/
private def hadMinorSupportBeforeMajority
    (monthStart : Day)
    (d : Art77DependantSpec) : Bool :=
  let b18 : Day := anniversaryDay d.birthDay 18
  if monthStart < b18 then
    d.maintainedByInstitution ||
    d.supportIntervals.any (intervalOverlapsRange monthStart (b18 - 1) (some d.birthDay))
  else
    d.claimState == .existingValidClaimNoPriorBreach &&
    (d.maintainedByInstitution ||
      (dayCoveredByIntervals (b18 - 1) d.birthDay d.supportIntervals &&
       dayCoveredByIntervals b18 d.birthDay d.supportIntervals))

private def mkDepOutcome
    (eligible autoMinor supported : Bool)
    (minimumWageBani : Nat)
    (capRat : Rat)
    (cntOpt : Option Rat)
    (exclBani : Nat)
    (reducesNext : Bool)
    (st : DependantEligibilityStatus) : Art77DependantResult :=
  {
    eligible := eligible
    automaticMinorDependant := autoMinor
    supportedInMonth := supported
    selectedMinimumWageBani := minimumWageBani
    monthlyIncomeCapRat := capRat
    countableMonthlyIncomeRat := cntOpt
    excludedIncomeBani := exclBani
    reducesStartingNextMonth := reducesNext
    status := st
  }

/-- Evaluate one dependant against `Art. 77(5)-(9)` and `HG 1/2016 Titlul IV pct. 13(2)-(13)`. -/
private def evalSingleDependant
    (allocKey ownDeclKey : FactKey)
    (payrollYear payrollMonth : Nat)
    (monthStart monthEnd : Day)
    (minimumWageBani : Nat)
    (d : Art77DependantSpec) : Verdict Art77DependantResult :=
  Core.Verdict.bind (validateSupportIntervals d.supportIntervals) fun _ =>
    Core.Verdict.bind (validateIncomeItemMonths d.incomeItems) fun _ =>
      let capRat : Rat := (minimumWageBani : Rat) / 5
      let exclOnly : Nat := sumExcludedIncomeBani d.incomeItems
      let age18 := ageBoundStatusInMonth d.birthDay 18 payrollYear payrollMonth
      match age18 with
      | .notYetBorn =>
          .value (mkDepOutcome false false false minimumWageBani capRat none exclOnly false .ineligibleNotYetBorn)
      | _ =>
          let isMinorForBasic : Bool :=
            age18 == .strictlyUnderInWholeMonth ||
            (age18 == .turnsAgeDuringMonth && hadMinorSupportBeforeMajority monthStart d)
          let isMinorProt : Bool := isMinorProtectedRelationship d.relationship
          let isQualRel : Bool :=
            if isMinorForBasic then isMinorProt || isOrdinaryEligibleRelationship d.relationship
            else isOrdinaryEligibleRelationship d.relationship
          if !isQualRel then
            .value (mkDepOutcome false false false minimumWageBani capRat none exclOnly false .ineligibleRelationship)
          else
            let hasPrivateSupport : Bool :=
              d.supportIntervals.any (intervalOverlapsRange monthStart monthEnd (some d.birthDay))
            if isMinorForBasic && isMinorProt then
              -- HG IV pct. 13(6): minor child (including prior-marriage/stepchild, guardianship, foster)
              -- is always deemed supported (including when maintained by an institution), EXCEPT if
              -- employed under the Labor Code; income is not tested; custody/new-family allocation applies.
              let minorSupported : Bool :=
                d.maintainedByInstitution ||
                hasPrivateSupport ||
                (d.relationship == .ownChild &&
                  age18 == .strictlyUnderInWholeMonth &&
                  d.supportIntervals.isEmpty)
              if !minorSupported then
                .value (mkDepOutcome false false false minimumWageBani capRat none exclOnly false .ineligibleNotSupportedInMonth)
              else if d.employedMinorUnderLaborCode then
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleEmployedMinor)
              else if d.hillOrPlainAgriculturalForestM2 > 10000 || d.mountainAgriculturalForestM2 > 20000 then
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleLandExceedsLimit)
              else if d.minorCustody == .priorMarriageNotEntrustedToHousehold then
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleNoLegalCustody)
              else if d.claimState == .newClaimDocsNotYetCompleteInMonth then
                -- HG IV pct. 13(13): preserve minor status while gating payroll count until complete
                -- documentation is submitted, skipping irrelevant allocation evidence.
                .value (mkDepOutcome false true true minimumWageBani capRat none exclOnly false .ineligibleDocumentsNotSubmittedInMonth)
              else if d.relationship == .spouseChild || d.minorCustody == .priorMarriageNewFamilySpouse then
                match d.allocation with
                | .sharedAllocatedElsewhere =>
                    .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleAllocatedElsewhere)
                | .sharedNoAgreementOrCompetingClaim =>
                    .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleCompetingClaimOrNoAgreement)
                | .sharedAllocatedHere (some false) =>
                    .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleMissingAllocationEvidence)
                | .sharedAllocatedHere none =>
                    .blocked (.missing [allocKey])
                | .soleSupporter | .sharedAllocatedHere (some true) =>
                    .value (mkDepOutcome true true true minimumWageBani capRat none exclOnly false .eligibleAutomaticMinor)
              else
                .value (mkDepOutcome true true true minimumWageBani capRat none exclOnly false .eligibleAutomaticMinor)
            else
              if !hasPrivateSupport then
                .value (mkDepOutcome false false false minimumWageBani capRat none exclOnly false .ineligibleNotSupportedInMonth)
              else if d.hillOrPlainAgriculturalForestM2 > 10000 || d.mountainAgriculturalForestM2 > 20000 then
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleLandExceedsLimit)
              else if isMinorForBasic && d.employedMinorUnderLaborCode then
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleEmployedMinor)
              else if !isMinorForBasic && d.adultServingCustodialSentence then
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleAdultCustodialSentence)
              else if d.claimState == .newClaimDocsNotYetCompleteInMonth then
                -- HG IV pct. 13(13): incomplete documentation already decides the month; skip irrelevant evidence.
                .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleDocumentsNotSubmittedInMonth)
              else
                match d.allocation with
                | .sharedAllocatedElsewhere =>
                    .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleAllocatedElsewhere)
                | .sharedNoAgreementOrCompetingClaim =>
                    .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleCompetingClaimOrNoAgreement)
                | .sharedAllocatedHere (some false) =>
                    .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleMissingAllocationEvidence)
                | .sharedAllocatedHere none =>
                    .blocked (.missing [allocKey])
                | .soleSupporter | .sharedAllocatedHere (some true) =>
                    let ownDeclVerdict : Verdict Bool :=
                      if isMinorForBasic then .value true
                      else match d.dependantOwnDeclarationProvided with
                        | some true => .value true
                        | some false => .value false
                        | none => .blocked (.missing [ownDeclKey])
                    Core.Verdict.bind ownDeclVerdict fun ownDeclOk =>
                      if !ownDeclOk then
                        .value (mkDepOutcome false false true minimumWageBani capRat none exclOnly false .ineligibleMissingDependantDeclaration)
                      else
                        Core.Verdict.bind (evalDependantCountableIncomeForMonth payrollMonth d.incomeItems) fun (priorOccRat, curMonthlyRat, exclBani) =>
                          let totalCntRat : Rat := priorOccRat + curMonthlyRat
                          match d.claimState with
                          | .newClaimDocsNotYetCompleteInMonth =>
                              .value (mkDepOutcome false false true minimumWageBani capRat (some totalCntRat) exclBani false .ineligibleDocumentsNotSubmittedInMonth)
                          | .existingClaimPriorMonthBreach =>
                              .value (mkDepOutcome false false true minimumWageBani capRat (some totalCntRat) exclBani false .ineligiblePriorMonthIncomeBreach)
                          | .newClaimDocsCompleteInOrBeforeMonth =>
                              if totalCntRat ≤ capRat then
                                .value (mkDepOutcome true false true minimumWageBani capRat (some totalCntRat) exclBani false .eligibleAdultOrRelative)
                              else
                                .value (mkDepOutcome false false true minimumWageBani capRat (some totalCntRat) exclBani false .ineligibleIncomeExceeds20PctMinimumWage)
                          | .existingValidClaimNoPriorBreach =>
                              if priorOccRat > capRat then
                                -- Occasional income from an earlier month (m < payrollMonth) already triggered
                                -- reconsideration from month m + 1 ≤ payrollMonth under HG IV pct. 13(7)(b), (8)(a).
                                .value (mkDepOutcome false false true minimumWageBani capRat (some totalCntRat) exclBani false .ineligibleIncomeExceeds20PctMinimumWage)
                              else if totalCntRat ≤ capRat then
                                .value (mkDepOutcome true false true minimumWageBani capRat (some totalCntRat) exclBani false .eligibleAdultOrRelative)
                              else
                                -- Current-month income exceeded 20% MW on an existing valid claim:
                                -- HG IV pct. 13(8)(a) & (12) reduce starting the following month regardless of notice timing.
                                .value (mkDepOutcome true false true minimumWageBani capRat (some totalCntRat) exclBani true .eligibleExistingClaimReducesNextMonth)

private def countEligibleDependantsArt77
    (payrollYear payrollMonth : Nat)
    (monthStart monthEnd : Day)
    (minimumWageBani : Nat)
    (ds : List Art77DependantSpec) : Verdict Nat :=
  if !listUnique (ds.map (·.id)) then
    .blocked (.outOfScope scopeIdDuplicateDependantId)
  else
    let rec go (idx : Nat) (acc : Nat) : List Art77DependantSpec → Verdict Nat
      | [] => .value acc
      | d :: rest =>
          Core.Verdict.bind
            (evalSingleDependant (factKeyArt77ListAllocationEvidence idx) (factKeyArt77ListDependantOwnDeclaration idx)
              payrollYear payrollMonth monthStart monthEnd minimumWageBani d) fun res =>
            go (idx + 1) (if res.eligible then acc + 1 else acc) rest
    match go 0 0 ds with
    | .blocked (.missing _) =>
        let allMissing :=
          (ds.zipIdx.map fun (d, idx) =>
            match evalSingleDependant (factKeyArt77ListAllocationEvidence idx) (factKeyArt77ListDependantOwnDeclaration idx)
              payrollYear payrollMonth monthStart monthEnd minimumWageBani d with
            | .blocked (.missing ks) => ks
            | _ => []).flatten
        .blocked (.missing allMissing)
    | other => other

/-- Evaluate one enrolled child under `Art. 77(10) lit. b), (11), (12), (13)`.
    - Rejects contradictory other-employer claims (`claimsAtOtherEmployer = true` under `singleEmployer`
      or alongside a positive non-receipt declaration).
    - Requires both `Art. 77(12)` documents (`hasEnrolmentDocument` + `hasBeneficiaryDeclaration`)
      when both parents support the child (`Art. 77(12)`) OR when the parent works at multiple
      employers (`Art. 77(13)` expressly references the `(12)` documents even for a sole supporting parent).
    - For a sole supporting parent at a single employer, distinguishes general enrolment substantiation
      (`Art. 77(10)(b)` + `HG IV pct. 13(11)`, key `77100011`) from the two-parent `(12)` rule.
    - Blocks on `.disputed scopeIdArt77_10BirthdayMonth` when the child turns 18 in `payrollMonth`
      and all other conditions are satisfied. -/
private def evalSingleEnrolledChild
    (idx : Nat)
    (payrollYear payrollMonth : Nat)
    (worksAtMultipleEmployers : Bool)
    (c : Art77EnrolledChildSpec) : Verdict Bool :=
  if c.claimsAtOtherEmployer && (!worksAtMultipleEmployers || c.hasNoOtherEmployerDeclaration == some true) then
    .blocked (.conflict scopeIdArt77ContradictoryOtherEmployerClaim 7713)
  else if !isQualifyingArt77Parent c.parentCapacity then
    .value false
  else
    let age18 := ageBoundStatusInMonth c.birthDay 18 payrollYear payrollMonth
    match age18 with
    | .notYetBorn | .alreadyReachedBeforeMonth => .value false
    | .strictlyUnderInWholeMonth | .turnsAgeDuringMonth =>
        if !c.enrolledInEducationalUnit then
          .value false
        else
          let allocFailed : Bool :=
            match c.supportArrangement with
            | .soleSupportingParent => false
            | .bothParents alloc => alloc != .designatedToThisParent
          let requiresArt77_12Docs : Bool :=
            match c.supportArrangement with
            | .bothParents _ => true
            | .soleSupportingParent => worksAtMultipleEmployers
          let enrolFalse : Bool := c.hasEnrolmentDocument == some false
          let benefFalse : Bool := requiresArt77_12Docs && c.hasBeneficiaryDeclaration == some false
          let multiFalse : Bool :=
            worksAtMultipleEmployers && (c.claimsAtOtherEmployer || c.hasNoOtherEmployerDeclaration == some false)
          if allocFailed || enrolFalse || benefFalse || multiFalse then
            .value false
          else
            match c.hasEnrolmentDocument with
            | none =>
                .blocked (.missing [factKeyArt77EnrolmentDocument idx])
            | some false => .value false
            | some true =>
                let benefCheck : Verdict Bool :=
                  if !requiresArt77_12Docs then .value true
                  else match c.hasBeneficiaryDeclaration with
                    | some true => .value true
                    | some false => .value false
                    | none => .blocked (.missing [factKeyArt77BeneficiaryParentDeclaration idx])
                Core.Verdict.bind benefCheck fun benefOk =>
                  if !benefOk then .value false
                  else
                    let multiCheck : Verdict Bool :=
                      if !worksAtMultipleEmployers then .value true
                      else if c.claimsAtOtherEmployer then .value false
                      else match c.hasNoOtherEmployerDeclaration with
                        | some true => .value true
                        | some false => .value false
                        | none => .blocked (.missing [factKeyArt77MultiEmployerChildDeclaration idx])
                    Core.Verdict.bind multiCheck fun multiOk =>
                      if !multiOk then .value false
                      else if age18 == .turnsAgeDuringMonth then
                        .blocked (.disputed scopeIdArt77_10BirthdayMonth)
                      else
                        .value true

private def countEligibleEnrolledChildrenArt77
    (payrollYear payrollMonth : Nat)
    (worksAtMultipleEmployers : Bool)
    (cs : List Art77EnrolledChildSpec) : Verdict Nat :=
  if !listUnique (cs.map (·.id)) then
    .blocked (.outOfScope scopeIdDuplicateChildId)
  else
    let rec go (idx : Nat) (acc : Nat) : List Art77EnrolledChildSpec → Verdict Nat
      | [] => .value acc
      | c :: rest =>
          Core.Verdict.bind (evalSingleEnrolledChild idx payrollYear payrollMonth worksAtMultipleEmployers c) fun ok =>
            go (idx + 1) (if ok then acc + 1 else acc) rest
    match go 0 0 cs with
    | .blocked (.missing _) =>
        let allMissing :=
          (cs.zipIdx.map fun (c, idx) =>
            match evalSingleEnrolledChild idx payrollYear payrollMonth worksAtMultipleEmployers c with
            | .blocked (.missing ks) => ks
            | _ => []).flatten
        .blocked (.missing allMissing)
    | other => other

/-- Evaluate `Art. 77(1)` residence eligibility strictly under `Art. 59(1)(a), (2), (2^1)`. -/
private def evalArt77ResidenceBasis
    (payrollYear : Nat)
    (evalDay : Day)
    (basis : Art77ResidenceBasis) : Verdict Bool :=
  match basis with
  | .roDomiciledArt59_1a => .value true
  | .roDomiciledMovedToTreatyState changeDay hasForeignCert =>
      if evalDay < changeDay then .value true
      else .value (!hasForeignCert)
  | .roDomiciledMovedToNonTreatyStateArt59_7 changeYear =>
      let (ey, _, _) := Core.dayToYmd evalDay
      -- Once residence has moved to a non-DTT state, worldwide taxation arises under Art. 59(7),
      -- which is NOT among the routes listed in Art. 77(1) (Art. 59(1)(a), (2), (2^1)).
      .value (ey < (changeYear : Int))
  | .foreignVitalInterestsArt59_2 firstDay depOpt hasForeignDttCert =>
      match depOpt with
      | some dep =>
          if dep < firstDay then
            .blocked (.conflict scopeIdArt77InvalidPresenceInterval 7701)
          else if hasForeignDttCert then .value false
          else .value (decide (firstDay ≤ evalDay && evalDay ≤ dep))
      | none =>
          if hasForeignDttCert then .value false
          else .value (decide (firstDay ≤ evalDay))
  | .foreignPhysicalPresenceArt59_2s1 presenceIntervals hasForeignDttCert =>
      evalPhysicalPresence183Art59_2s1 payrollYear evalDay presenceIntervals hasForeignDttCert
  | .nonResidentOther => .value false

/-- Evaluate taxpayer-level eligibility under `Art. 77(1), (2), (14)`, `Art. 59(1)(a), (2), (2^1)`,
    `HG 1/2016 Titlul IV pct. 14(9)`, and `HG 1/2016 Titlul IV pct. 16(4)`. -/
private def evalTaxpayerEligibility
    (payrollYear : Nat)
    (monthStart monthEnd residenceEvalDay employeeBirthDay : Day)
    (residenceBasis : Art77ResidenceBasis)
    (mainEmployment : MainEmploymentStatus)
    (sameMonthTransfer : SameMonthMainJobTransfer)
    (permanentMissionAbroad : Bool)
    (grossMonthlyBani netBeforePersonalBani : Nat) : Verdict Art77EligibilityStatus :=
  if residenceEvalDay < monthStart || monthEnd < residenceEvalDay then
    .blocked (.conflict scopeIdArt77ResidenceDayOutsideMonth 7701)
  else if residenceEvalDay < employeeBirthDay then
    .blocked (.conflict scopeIdArt77EmployeeNotYetBorn 7710)
  else if netBeforePersonalBani > grossMonthlyBani then
    .blocked (.conflict scopeIdArt77NetExceedsGross 7702)
  else if permanentMissionAbroad then
    .value .ineligiblePermanentMissionAbroad
  else if mainEmployment == .secondaryEmployment then
    .value .ineligibleSecondaryEmployment
  else if sameMonthTransfer == .transferredSubsequentEmployer then
    .value .ineligibleSubsequentEmployerSameMonthTransfer
  else
    Core.Verdict.bind (evalArt77ResidenceBasis payrollYear residenceEvalDay residenceBasis) fun resOk =>
      if !resOk then
        .value .ineligibleNonResidentArt59
      else if netBeforePersonalBani == 0 then
        .value .ineligibleNonPositiveNetIncome
      else
        .value .eligible

/-- Evaluate `Art. 77(10) lit. a)` youth supplementary deduction (`15% * lowestMW` if under 26 and `gross ≤ MW + 2,000 lei`).
    Surfaces `.blocked (.disputed scopeIdArt77_10BirthdayMonth)` when the employee turns 26 during the payroll month
    and satisfies the `Art. 77(3)` gross ceiling. -/
private def evalYouthSupplementary
    (payrollYear payrollMonth : Nat)
    (minimumWageBani grossMonthlyBani : Nat)
    (employeeBirthDay : Day) : Verdict (Bool × Rat × Bani) :=
  let age26 := ageBoundStatusInMonth employeeBirthDay 26 payrollYear payrollMonth
  match age26 with
  | .notYetBorn => .blocked (.conflict scopeIdArt77EmployeeNotYetBorn 7710)
  | .alreadyReachedBeforeMonth => .value (false, 0, 0)
  | .strictlyUnderInWholeMonth =>
      if grossMonthlyBani ≤ minimumWageBani + 200000 then
        let exact : Rat := ((minimumWageBani * 15 : Nat) : Rat) / 100
        .value (true, exact, roundArt66HalfDownRat exact)
      else
        .value (false, 0, 0)
  | .turnsAgeDuringMonth =>
      if grossMonthlyBani ≤ minimumWageBani + 200000 then
        .blocked (.disputed scopeIdArt77_10BirthdayMonth)
      else
        .value (false, 0, 0)

/-- Explicit 41-row statutory percentage table from `Art. 77(4)` in basis points (`0..4+` dependants). -/
def art77TableRowsBps : List (Nat × Nat × Nat × Nat × Nat) := [
  (2000, 2500, 3000, 3500, 4500), -- Row  0: <= MW
  (1950, 2450, 2950, 3450, 4450), -- Row  1: MW +    1 .. MW +   50
  (1900, 2400, 2900, 3400, 4400), -- Row  2: MW +   51 .. MW +  100
  (1850, 2350, 2850, 3350, 4350), -- Row  3: MW +  101 .. MW +  150
  (1800, 2300, 2800, 3300, 4300), -- Row  4: MW +  151 .. MW +  200
  (1750, 2250, 2750, 3250, 4250), -- Row  5: MW +  201 .. MW +  250
  (1700, 2200, 2700, 3200, 4200), -- Row  6: MW +  251 .. MW +  300
  (1650, 2150, 2650, 3150, 4150), -- Row  7: MW +  301 .. MW +  350
  (1600, 2100, 2600, 3100, 4100), -- Row  8: MW +  351 .. MW +  400
  (1550, 2050, 2550, 3050, 4050), -- Row  9: MW +  401 .. MW +  450
  (1500, 2000, 2500, 3000, 4000), -- Row 10: MW +  451 .. MW +  500
  (1450, 1950, 2450, 2950, 3950), -- Row 11: MW +  501 .. MW +  550
  (1400, 1900, 2400, 2900, 3900), -- Row 12: MW +  551 .. MW +  600
  (1350, 1850, 2350, 2850, 3850), -- Row 13: MW +  601 .. MW +  650
  (1300, 1800, 2300, 2800, 3800), -- Row 14: MW +  651 .. MW +  700
  (1250, 1750, 2250, 2750, 3750), -- Row 15: MW +  701 .. MW +  750
  (1200, 1700, 2200, 2700, 3700), -- Row 16: MW +  751 .. MW +  800
  (1150, 1650, 2150, 2650, 3650), -- Row 17: MW +  801 .. MW +  850
  (1100, 1600, 2100, 2600, 3600), -- Row 18: MW +  851 .. MW +  900
  (1050, 1550, 2050, 2550, 3550), -- Row 19: MW +  901 .. MW +  950
  (1000, 1500, 2000, 2500, 3500), -- Row 20: MW +  951 .. MW + 1000
  ( 950, 1450, 1950, 2450, 3450), -- Row 21: MW + 1001 .. MW + 1050
  ( 900, 1400, 1900, 2400, 3400), -- Row 22: MW + 1051 .. MW + 1100
  ( 850, 1350, 1850, 2350, 3350), -- Row 23: MW + 1101 .. MW + 1150
  ( 800, 1300, 1800, 2300, 3300), -- Row 24: MW + 1151 .. MW + 1200
  ( 750, 1250, 1750, 2250, 3250), -- Row 25: MW + 1201 .. MW + 1250
  ( 700, 1200, 1700, 2200, 3200), -- Row 26: MW + 1251 .. MW + 1300
  ( 650, 1150, 1650, 2150, 3150), -- Row 27: MW + 1301 .. MW + 1350
  ( 600, 1100, 1600, 2100, 3100), -- Row 28: MW + 1351 .. MW + 1400
  ( 550, 1050, 1550, 2050, 3050), -- Row 29: MW + 1401 .. MW + 1450
  ( 500, 1000, 1500, 2000, 3000), -- Row 30: MW + 1451 .. MW + 1500
  ( 450,  950, 1450, 1950, 2950), -- Row 31: MW + 1501 .. MW + 1550
  ( 400,  900, 1400, 1900, 2900), -- Row 32: MW + 1551 .. MW + 1600
  ( 350,  850, 1350, 1850, 2850), -- Row 33: MW + 1601 .. MW + 1650
  ( 300,  800, 1300, 1800, 2800), -- Row 34: MW + 1651 .. MW + 1700
  ( 250,  750, 1250, 1750, 2750), -- Row 35: MW + 1701 .. MW + 1750
  ( 200,  700, 1200, 1700, 2700), -- Row 36: MW + 1751 .. MW + 1800
  ( 150,  650, 1150, 1650, 2650), -- Row 37: MW + 1801 .. MW + 1850
  ( 100,  600, 1100, 1600, 2600), -- Row 38: MW + 1851 .. MW + 1900
  (  50,  550, 1050, 1550, 2550), -- Row 39: MW + 1901 .. MW + 1950
  (   0,  500, 1000, 1500, 2500)  -- Row 40: MW + 1951 .. MW + 2000
]

def art77TableLookupBps (bracket dependants : Nat) : Nat :=
  match art77TableRowsBps[bracket]? with
  | none => 0
  | some (c0, c1, c2, c3, c4) =>
      match dependants with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3
      | _ => c4

def art77BasePctBps : Nat → Nat
  | 0 => 2000
  | 1 => 2500
  | 2 => 3000
  | 3 => 3500
  | _ => 4500

def art77FormulaBps (bracket dependants : Nat) : Nat :=
  if bracket ≤ 40 then art77BasePctBps dependants - 50 * bracket else 0

/-- Resolve `Art. 77(4)` bracket `0..40` (or `none` above `MW + 2,000 lei`).
    Blocks on `.disputed scopeIdArt77FractionalGrossGap` if `grossExactBani` lies strictly in the unprinted
    `(MW + 50k, MW + 50k + 1)` fractional-leu gap. -/
def art77DeductionBracket (minimumWageBani : Nat) (grossExactBani : Rat) : Verdict (Option Nat) :=
  let excess : Rat := grossExactBani - (minimumWageBani : Rat)
  if excess ≤ 0 then .value (some 0)
  else if excess > 200000 then .value none
  else
    let row : Nat := (excess / 5000).ceil.toNat
    if excess < (((row - 1) * 5000 + 100 : Nat) : Rat) then
      .blocked (.disputed scopeIdArt77FractionalGrossGap)
    else .value (some row)

/-!
## 5. Public Catalog Entrypoints
-/

/-- Public catalog rule: evaluate a single dependant's eligibility for basic personal deduction
    under `Art. 77(3), (5), (6), (7), (8), (9)` and `HG 1/2016 Titlul IV pct. 13(2)-(13)`. -/
def evalArt77DependantEligibility (inp : Art77DependantCheckFacts) : Verdict Art77DependantResult :=
  Core.Verdict.bind (validatePayrollMonth inp.payrollYear inp.payrollMonth) fun (monthStart, monthEnd) =>
    Core.Verdict.bind (selectLowestMinimumWageBani inp.monthMinWagesBani) fun mwBani =>
      evalSingleDependant factKeyArt77ScalarAllocationEvidence factKeyArt77ScalarDependantOwnDeclaration
        inp.payrollYear inp.payrollMonth monthStart monthEnd mwBani inp.dependant

/-- Public catalog rule: determine fiscal-year support months and round partial support periods
    to whole months in the taxpayer's favor under `Art. 77(8)`. -/
def evalArt77SupportPeriod (inp : Art77SupportPeriodFacts) : Verdict Art77SupportPeriodResult :=
  if inp.fiscalYear < firstCoveredYear77 then
    .blocked (.beforeCoverage (ymd firstCoveredYear77 1 1))
  else
    Core.Verdict.bind (validateSupportIntervals inp.intervals) fun _ =>
      let yInt : Int := (inp.fiscalYear : Int)
      let yearStart : Day := ymd yInt 1 1
      let yearEnd : Day := ymd yInt 12 31
      let months : List Nat :=
        ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter fun m =>
          let ms := ymd yInt m 1
          let me := ymd yInt m (daysInMonth yInt m)
          inp.intervals.any (intervalOverlapsRange ms me none)
      let merged := clipAndMergeForYear yearStart yearEnd inp.intervals
      .value {
        fiscalYear := inp.fiscalYear
        supportedCalendarMonths := months
        roundedWholeMonths := months.length
        exactSupportedDaysInYear := mergedSegmentsDayCount merged
      }

/-- Public catalog rule: evaluate supplementary personal deductions (`Art. 77(10)` youth 15% under 26
    and `100 lei/month` per enrolled child under 18) with `Art. 59(1)(a)/(2)/(2^1)`, `Art. 77(1)-(3), (11)-(14)`,
    `HG IV pct. 16(4)` transfer checks, and explicit blocking on the `Art. 77(10)` birthday-month open question. -/
def evalArt77SupplementaryDeduction (inp : Art77SupplementaryFacts) : Verdict Art77SupplementaryResult :=
  Core.Verdict.bind (validatePayrollMonth inp.payrollYear inp.payrollMonth) fun (monthStart, monthEnd) =>
    Core.Verdict.bind (selectLowestMinimumWageBani inp.monthMinWagesBani) fun mwBani =>
      let ceiling : Nat := mwBani + 200000
      Core.Verdict.bind (evalTaxpayerEligibility inp.payrollYear monthStart monthEnd inp.residenceEvalDay
        inp.employeeBirthDay inp.residenceBasis inp.mainEmployment inp.sameMonthTransfer
        inp.permanentMissionAbroad inp.grossMonthlyBani inp.netBeforePersonalBani) fun elig =>
        match elig with
        | .eligible =>
            let worksAtMultiple : Bool := inp.mainEmployment == .multipleEmployersDeclaredMainHere
            Core.Verdict.bind (evalYouthSupplementary inp.payrollYear inp.payrollMonth mwBani
              inp.grossMonthlyBani inp.employeeBirthDay) fun (youthElig, youthExact, youthRounded) =>
              Core.Verdict.bind (countEligibleEnrolledChildrenArt77 inp.payrollYear inp.payrollMonth
                worksAtMultiple inp.enrolledChildren) fun eligChildren =>
                let childBani : Bani := (10000 * eligChildren : Nat)
                let suppTotal : Bani := youthRounded + childBani
                let applied : Bani := min (inp.netBeforePersonalBani : Bani) suppTotal
                .value {
                  eligibilityStatus := .eligible
                  selectedMinimumWageBani := mwBani
                  grossCeilingBani := ceiling
                  youthEligible := youthElig
                  youthExactRat := youthExact
                  youthArt66Bani := youthRounded
                  eligibleChildrenCount := eligChildren
                  childDeductionBani := childBani
                  supplementaryTotalBani := suppTotal
                  appliedSupplementaryBani := applied
                }
        | other =>
            .value {
              eligibilityStatus := other
              selectedMinimumWageBani := mwBani
              grossCeilingBani := ceiling
              youthEligible := false
              youthExactRat := 0
              youthArt66Bani := 0
              eligibleChildrenCount := 0
              childDeductionBani := 0
              supplementaryTotalBani := 0
              appliedSupplementaryBani := 0
            }

/-- Public catalog rule: monthly personal deduction calculation covering `Art. 77(1)-(14)` on supplied
    residence, transfer, active minimum wage, dependant, and enrolled-child facts.
    Guards the unprinted `< 1 leu` lower table edge and fractional-leu interior gaps, bypasses
    irrelevant basic-dependant evaluation when `gross > MW + 2,000 lei` (preserving independent
    enrolled-child deductions), and blocks on the `Art. 77(10)` birthday-month open question. -/
def evalArt77PersonalDeduction (inp : Art77PersonalDeductionFacts) : Verdict Art77PersonalDeductionResult :=
  Core.Verdict.bind (validatePayrollMonth inp.payrollYear inp.payrollMonth) fun (monthStart, monthEnd) =>
    Core.Verdict.bind (selectLowestMinimumWageBani inp.monthMinWagesBani) fun mwBani =>
      let ceiling : Nat := mwBani + 200000
      Core.Verdict.bind (evalTaxpayerEligibility inp.payrollYear monthStart monthEnd inp.residenceEvalDay
        inp.employeeBirthDay inp.residenceBasis inp.mainEmployment inp.sameMonthTransfer
        inp.permanentMissionAbroad inp.grossMonthlyBani inp.netBeforePersonalBani) fun elig =>
        match elig with
        | .eligible =>
            if 0 < inp.grossMonthlyBani && inp.grossMonthlyBani < 100 then
              .blocked (.disputed scopeIdArt77SubOneLeuGrossGap)
            else
              let worksAtMultiple : Bool := inp.mainEmployment == .multipleEmployersDeclaredMainHere
              Core.Verdict.bind (art77DeductionBracket mwBani (inp.grossMonthlyBani : Rat)) fun rowOpt =>
                let basicVerdict : Verdict (Option Nat × Option Nat × Rat × Bani) :=
                  match rowOpt with
                  | none =>
                      -- Above `MW + 2,000 lei`, basic personal deduction is 0 regardless of dependants;
                      -- skip basic dependant evaluation so independent Art. 77(10)(b) child deductions remain proved.
                      .value (none, none, 0, 0)
                  | some k =>
                      Core.Verdict.bind (countEligibleDependantsArt77 inp.payrollYear inp.payrollMonth
                        monthStart monthEnd mwBani inp.dependants) fun eligDeps =>
                        let rateBps : Nat := art77TableLookupBps k eligDeps
                        let basicExact : Rat := ((mwBani * rateBps : Nat) : Rat) / 10000
                        let basicRounded : Bani := roundArt66HalfDownRat basicExact
                        .value (some rateBps, some eligDeps, basicExact, basicRounded)
                Core.Verdict.bind basicVerdict fun (rateBpsOpt, eligDepsOpt, basicExact, basicRounded) =>
                  Core.Verdict.bind (evalYouthSupplementary inp.payrollYear inp.payrollMonth mwBani
                    inp.grossMonthlyBani inp.employeeBirthDay) fun (youthElig, youthExact, youthRounded) =>
                    Core.Verdict.bind (countEligibleEnrolledChildrenArt77 inp.payrollYear inp.payrollMonth
                      worksAtMultiple inp.enrolledChildren) fun eligChildren =>
                      let childBani : Bani := (10000 * eligChildren : Nat)
                      let suppTotal : Bani := youthRounded + childBani
                      let rawTotal : Bani := basicRounded + suppTotal
                      let applied : Bani := min (inp.netBeforePersonalBani : Bani) rawTotal
                      .value {
                        eligibilityStatus := .eligible
                        selectedMinimumWageBani := mwBani
                        grossCeilingBani := ceiling
                        basicTableBracket := rowOpt
                        basicTableRateBps := rateBpsOpt
                        eligibleDependantsCount := eligDepsOpt
                        basicExactRat := basicExact
                        basicArt66Bani := basicRounded
                        youthEligible := youthElig
                        youthExactRat := youthExact
                        youthArt66Bani := youthRounded
                        eligibleChildrenCount := eligChildren
                        childDeductionBani := childBani
                        supplementaryTotalBani := suppTotal
                        rawTotalBani := rawTotal
                        totalAppliedBani := applied
                      }
        | other =>
            .value {
              eligibilityStatus := other
              selectedMinimumWageBani := mwBani
              grossCeilingBani := ceiling
              basicTableBracket := none
              basicTableRateBps := none
              eligibleDependantsCount := none
              basicExactRat := 0
              basicArt66Bani := 0
              youthEligible := false
              youthExactRat := 0
              youthArt66Bani := 0
              eligibleChildrenCount := 0
              childDeductionBani := 0
              supplementaryTotalBani := 0
              rawTotalBani := 0
              totalAppliedBani := 0
            }

/-!
## 6. Kernel-Verified Universal Theorems & Statutory Regressions
-/

private theorem minPosListAux_le_cur (cur : Nat) (ws : List Nat) (lo : Nat)
    (h : minPosListAux cur ws = some lo) : lo ≤ cur := by
  induction ws generalizing cur with
  | nil =>
      simp [minPosListAux] at h
      omega
  | cons x xs ih =>
      simp only [minPosListAux] at h
      split at h
      · contradiction
      · have hle := ih (min cur x) h
        omega

private theorem minPosListAux_le_mem (cur : Nat) (ws : List Nat) (lo w : Nat)
    (h : minPosListAux cur ws = some lo) (hw : w ∈ ws) : lo ≤ w := by
  induction ws generalizing cur with
  | nil => cases hw
  | cons x xs ih =>
      simp only [minPosListAux] at h
      split at h
      · contradiction
      · cases hw with
        | head =>
            have hle := minPosListAux_le_cur (min cur w) xs lo h
            omega
        | tail _ hmem =>
            exact ih (min cur x) h hmem

/-- Universal `Art. 77(3)` invariant: when multiple national minimum wages are active in the same month,
    `selectLowestMinimumWageBani` returns a value `≤` every active minimum wage in the list. -/
theorem art77_3_selectLowestMinimumWage_le_all (ws : List Nat) (lo w : Nat)
    (h : selectLowestMinimumWageBani ws = .value lo) (hw : w ∈ ws) : lo ≤ w := by
  cases ws with
  | nil => cases hw
  | cons x xs =>
      simp only [selectLowestMinimumWageBani] at h
      split at h
      · contradiction
      · cases haux : minPosListAux x xs with
        | none => simp [haux] at h
        | some m =>
            simp [haux] at h
            subst h
            cases hw with
            | head => exact minPosListAux_le_cur w xs m haux
            | tail _ hmem => exact minPosListAux_le_mem x xs m w haux hmem

/-- Universal `Art. 77(8)` invariant: `roundedWholeMonths` never exceeds `12`. -/
theorem art77_8_support_period_le_12 (inp : Art77SupportPeriodFacts) (out : Art77SupportPeriodResult)
    (h : evalArt77SupportPeriod inp = .value out) : out.roundedWholeMonths ≤ 12 := by
  unfold evalArt77SupportPeriod at h
  split at h
  · contradiction
  · cases hval : validateSupportIntervals inp.intervals with
    | blocked b => simp [hval, Core.Verdict.bind] at h
    | ask q y n => simp [hval, Core.Verdict.bind] at h
    | value u =>
        simp [hval, Core.Verdict.bind] at h
        rw [← h]
        exact Nat.le_trans (List.length_filter_le _ _) (by decide)

/-- Universal `Art. 77(9)` invariant: no dependant exceeding `10,000 m²` (hills/plains) or `20,000 m²`
    (mountains) can ever be marked eligible. -/
theorem art77_9_land_exceeding_always_ineligible
    (allocKey ownDeclKey : FactKey)
    (payrollYear payrollMonth : Nat) (monthStart monthEnd : Day) (mwBani : Nat)
    (d : Art77DependantSpec) (out : Art77DependantResult)
    (hland : d.hillOrPlainAgriculturalForestM2 > 10000 ∨ d.mountainAgriculturalForestM2 > 20000)
    (h : evalSingleDependant allocKey ownDeclKey payrollYear payrollMonth monthStart monthEnd mwBani d = .value out) :
    out.eligible = false := by
  have hlandB : (d.hillOrPlainAgriculturalForestM2 > 10000 || d.mountainAgriculturalForestM2 > 20000) = true := by
    rcases hland with h1 | h2
    · simp [h1]
    · simp [h2]
  unfold evalSingleDependant at h
  cases h1 : validateSupportIntervals d.supportIntervals with
  | blocked b => simp [h1, Core.Verdict.bind] at h
  | ask q y n => simp [h1, Core.Verdict.bind] at h
  | value u1 =>
      simp [h1, Core.Verdict.bind] at h
      cases h2 : validateIncomeItemMonths d.incomeItems with
      | blocked b => simp [h2, Core.Verdict.bind] at h
      | ask q y n => simp [h2, Core.Verdict.bind] at h
      | value u2 =>
          simp [h2, Core.Verdict.bind] at h
          cases hage : ageBoundStatusInMonth d.birthDay 18 payrollYear payrollMonth with
          | notYetBorn =>
              simp [hage] at h; rw [← h]; rfl
          | strictlyUnderInWholeMonth | turnsAgeDuringMonth | alreadyReachedBeforeMonth =>
              simp only [hage] at h
              repeat (first
                | (simp only [Verdict.value.injEq] at h; rw [← h]; rfl)
                | (simp only [hlandB, ↓reduceIte] at h)
                | (split at h))

/-- Universal `Art. 77(11)` invariant: non-qualifying parent capacities (`stepParentWithoutAdoptionOrDesignation`,
    `otherRelativeOrThirdParty`) never qualify for the `Art. 77(10) lit. b)` child deduction (when no
    contradictory employer conflict blocks). -/
theorem art77_11_non_qualifying_parent_always_false
    (idx : Nat) (payrollYear payrollMonth : Nat) (worksAtMultiple : Bool) (c : Art77EnrolledChildSpec)
    (hnoConflict : !(c.claimsAtOtherEmployer && (!worksAtMultiple || c.hasNoOtherEmployerDeclaration == some true)))
    (hcap : c.parentCapacity = .stepParentWithoutAdoptionOrDesignation ∨
            c.parentCapacity = .otherRelativeOrThirdParty) :
    evalSingleEnrolledChild idx payrollYear payrollMonth worksAtMultiple c = .value false := by
  unfold evalSingleEnrolledChild
  have hcf : (c.claimsAtOtherEmployer && (!worksAtMultiple || c.hasNoOtherEmployerDeclaration == some true)) = false := by
    cases hb : (c.claimsAtOtherEmployer && (!worksAtMultiple || c.hasNoOtherEmployerDeclaration == some true)) <;> simp_all
  rcases hcap with h1 | h2
  · simp [hcf, h1, isQualifyingArt77Parent]
  · simp [hcf, h2, isQualifyingArt77Parent]

/-- Universal `Art. 77(2)`, `Art. 77(14)`, and `HG IV pct. 16(4)` invariants on `evalArt77PersonalDeduction`:
    1. `totalAppliedBani ≤ netBeforePersonalBani` always.
    2. `permanentMissionAbroad = true` always yields `totalAppliedBani = 0`.
    3. `sameMonthTransfer = .transferredSubsequentEmployer` always yields `totalAppliedBani = 0`. -/
theorem art77_2_and_14_invariants (inp : Art77PersonalDeductionFacts) (out : Art77PersonalDeductionResult)
    (h : evalArt77PersonalDeduction inp = .value out) :
    out.totalAppliedBani ≤ (inp.netBeforePersonalBani : Bani) ∧
    (inp.permanentMissionAbroad = true → out.totalAppliedBani = 0) ∧
    (inp.sameMonthTransfer = .transferredSubsequentEmployer → out.totalAppliedBani = 0) := by
  unfold evalArt77PersonalDeduction at h
  cases hm : validatePayrollMonth inp.payrollYear inp.payrollMonth with
  | blocked b => simp [hm, Core.Verdict.bind] at h
  | ask q y n => simp [hm, Core.Verdict.bind] at h
  | value pair =>
      rcases pair with ⟨ms, me⟩
      simp [hm, Core.Verdict.bind] at h
      cases hmw : selectLowestMinimumWageBani inp.monthMinWagesBani with
      | blocked b => simp [hmw, Core.Verdict.bind] at h
      | ask q y n => simp [hmw, Core.Verdict.bind] at h
      | value mw =>
          simp [hmw, Core.Verdict.bind] at h
          cases hel : evalTaxpayerEligibility inp.payrollYear ms me inp.residenceEvalDay
              inp.employeeBirthDay inp.residenceBasis inp.mainEmployment inp.sameMonthTransfer
              inp.permanentMissionAbroad inp.grossMonthlyBani inp.netBeforePersonalBani with
          | blocked b => simp [hel, Core.Verdict.bind] at h
          | ask q y n => simp [hel, Core.Verdict.bind] at h
          | value st =>
              simp [hel, Core.Verdict.bind] at h
              cases st with
              | eligible =>
                  have hchecks : inp.permanentMissionAbroad = false ∧
                      inp.sameMonthTransfer ≠ .transferredSubsequentEmployer := by
                    unfold evalTaxpayerEligibility at hel
                    split at hel
                    · contradiction
                    · split at hel
                      · contradiction
                      · split at hel
                        · contradiction
                        · split at hel
                          · simp at hel
                          · split at hel
                            · simp at hel
                            · split at hel
                              · simp at hel
                              · constructor
                                · cases hpm : inp.permanentMissionAbroad <;> simp_all
                                · intro htr; simp_all
                  by_cases hgap : 0 < inp.grossMonthlyBani ∧ inp.grossMonthlyBani < 100
                  · simp [hgap] at h
                  · simp only [hgap, ↓reduceIte] at h
                    cases hb : art77DeductionBracket mw (inp.grossMonthlyBani : Rat) with
                    | blocked b => simp [hb, Core.Verdict.bind] at h
                    | ask q y n => simp [hb, Core.Verdict.bind] at h
                    | value rowOpt =>
                        simp only [hb, Core.Verdict.bind] at h
                        cases rowOpt with
                        | none =>
                            simp only [Core.Verdict.bind] at h
                            cases hy : evalYouthSupplementary inp.payrollYear inp.payrollMonth mw
                                inp.grossMonthlyBani inp.employeeBirthDay with
                            | blocked b => simp [hy, Core.Verdict.bind] at h
                            | ask q y n => simp [hy, Core.Verdict.bind] at h
                            | value yres =>
                                rcases yres with ⟨ye, yex, yr⟩
                                simp only [hy, Core.Verdict.bind] at h
                                cases hc : countEligibleEnrolledChildrenArt77 inp.payrollYear inp.payrollMonth
                                    (inp.mainEmployment == .multipleEmployersDeclaredMainHere) inp.enrolledChildren with
                                | blocked b => simp [hc, Core.Verdict.bind] at h
                                | ask q y n => simp [hc, Core.Verdict.bind] at h
                                | value nc =>
                                    simp only [hc, Core.Verdict.bind, Verdict.value.injEq] at h
                                    rw [← h]
                                    refine ⟨Int.min_le_left _ _, ?_, ?_⟩
                                    · intro hpm; simp [hchecks.1] at hpm
                                    · intro htr; exact absurd htr hchecks.2
                        | some k =>
                            cases hd : countEligibleDependantsArt77 inp.payrollYear inp.payrollMonth
                                ms me mw inp.dependants with
                            | blocked b => simp [hd, Core.Verdict.bind] at h
                            | ask q y n => simp [hd, Core.Verdict.bind] at h
                            | value eligDeps =>
                                simp only [hd, Core.Verdict.bind] at h
                                cases hy : evalYouthSupplementary inp.payrollYear inp.payrollMonth mw
                                    inp.grossMonthlyBani inp.employeeBirthDay with
                                | blocked b => simp [hy, Core.Verdict.bind] at h
                                | ask q y n => simp [hy, Core.Verdict.bind] at h
                                | value yres =>
                                    rcases yres with ⟨ye, yex, yr⟩
                                    simp only [hy, Core.Verdict.bind] at h
                                    cases hc : countEligibleEnrolledChildrenArt77 inp.payrollYear inp.payrollMonth
                                        (inp.mainEmployment == .multipleEmployersDeclaredMainHere) inp.enrolledChildren with
                                    | blocked b => simp [hc, Core.Verdict.bind] at h
                                    | ask q y n => simp [hc, Core.Verdict.bind] at h
                                    | value nc =>
                                        simp only [hc, Core.Verdict.bind, Verdict.value.injEq] at h
                                        rw [← h]
                                        refine ⟨Int.min_le_left _ _, ?_, ?_⟩
                                        · intro hpm; simp [hchecks.1] at hpm
                                        · intro htr; exact absurd htr hchecks.2
              | ineligiblePermanentMissionAbroad
              | ineligibleSecondaryEmployment
              | ineligibleSubsequentEmployerSameMonthTransfer
              | ineligibleNonResidentArt59
              | ineligibleNonPositiveNetIncome =>
                  simp at h
                  rw [← h]
                  exact ⟨Int.natCast_nonneg _, fun _ => rfl, fun _ => rfl⟩

/-- Kernel regression suite covering `Art. 77(1)-(14)`, `Art. 59(1)(a)/(2)/(2^1)` rolling 183-day
    presence and `Art. 59(7)` exclusion, `HG IV pct. 16(4)` transfer, `HG IV pct. 13(6)-(13)`
    occasional-income timing, institutional minor care, custody, `Art. 77(10)` birthday-month block,
    and `Art. 77(12)-(13)` parent/employer document checks. -/
theorem art77_checks :
    -- 1. Core.dayToYmd exact on pre-1970, leap-day, and 2026 anchors
    Core.dayToYmd (ymd 1940 3 15) = (1940, 3, 15) ∧
    Core.dayToYmd (ymd 2000 2 29) = (2000, 2, 29) ∧
    Core.dayToYmd (ymd 2008 5 15) = (2008, 5, 15) ∧
    -- 2. Art. 59(2^1) >183-day presence: Stay183 = false, Stay184 = true, OneDayPresence = false,
    --    Ends28/Ends01/Ends02 leap-window = true, DepartFuture = false, OpenOne = missing substantiated end!
    evalArt77ResidenceBasis 2026 (ymd 2026 5 15)
      (.foreignPhysicalPresenceArt59_2s1 [{ arrivalDay := ymd 2026 1 1, departureDay := some (ymd 2026 7 2) }] false) = .value false ∧
    evalArt77ResidenceBasis 2026 (ymd 2026 5 15)
      (.foreignPhysicalPresenceArt59_2s1 [{ arrivalDay := ymd 2026 1 1, departureDay := some (ymd 2026 7 3) }] false) = .value true ∧
    evalArt77ResidenceBasis 2026 (ymd 2026 5 15)
      (.foreignPhysicalPresenceArt59_2s1 [{ arrivalDay := ymd 2026 5 15, departureDay := some (ymd 2026 5 15) }] false) = .value false ∧
    evalArt77ResidenceBasis 2025 (ymd 2025 2 28)
      (.foreignPhysicalPresenceArt59_2s1 [
        { arrivalDay := ymd 2024 2 29, departureDay := some (ymd 2024 8 29) },
        { arrivalDay := ymd 2025 2 28, departureDay := some (ymd 2025 3 2) }
      ] false) = .value true ∧
    evalArt77ResidenceBasis 2026 (ymd 2026 5 15)
      (.foreignPhysicalPresenceArt59_2s1 [
        { arrivalDay := ymd 2025 10 1, departureDay := some (ymd 2026 4 25) },
        { arrivalDay := ymd 2027 12 15, departureDay := none }
      ] false) = .value false ∧
    evalArt77ResidenceBasis 2026 (ymd 2026 5 15)
      (.foreignPhysicalPresenceArt59_2s1 [{ arrivalDay := ymd 2026 5 15, departureDay := none }] false) =
        .blocked (.missing [factKeyArt77SubstantiatedPresenceEnd 0]) ∧
    -- 3. Art. 59(7) non-DTT emigration tail excluded from Art. 77(1)
    evalArt77ResidenceBasis 2026 (ymd 2026 5 15) (.roDomiciledMovedToNonTreatyStateArt59_7 2025) = .value false ∧
    -- 4. HG IV pct. 13(7)(b) occasional income: May 6,300 prize = 0 in May, 900 in June; Nov/Dec = 0 in May
    evalDependantCountableIncomeForMonth 5 [{ kind := .occasionalIncome 5, amountBani := 630000 }] = .value (0, 0, 0) ∧
    evalDependantCountableIncomeForMonth 6 [{ kind := .occasionalIncome 5, amountBani := 630000 }] = .value (90000, 0, 0) ∧
    evalDependantCountableIncomeForMonth 5 [{ kind := .occasionalIncome 12, amountBani := 500000 }] = .value (0, 0, 0) ∧
    evalDependantCountableIncomeForMonth 12 [{ kind := .occasionalIncome 12, amountBani := 500000 }] =
      .blocked (.disputed scopeIdArt77OccasionalIncomeDecGap) ∧
    -- 5. Art. 77(3) selects lowest active MW among multiple values in the same month
    selectLowestMinimumWageBani [432500, 405000, 458200] = .value 405000 ∧
    -- 6. Art. 77(8) rounds Mar 25 .. May 3 (40 days) to 3 whole months [3, 4, 5]
    evalArt77SupportPeriod {
      fiscalYear := 2026
      intervals := [{ startDay := ymd 2026 3 25, endDay := some (ymd 2026 5 3) }]
    } = .value {
      fiscalYear := 2026
      supportedCalendarMonths := [3, 4, 5]
      roundedWholeMonths := 3
      exactSupportedDaysInYear := 40
    } ∧
    -- 7. Art. 77(10)(a) employee turning 26 in May 2026 within gross ceiling blocks on open question
    evalYouthSupplementary 2026 5 405000 500000 (ymd 2000 5 18) =
      .blocked (.disputed scopeIdArt77_10BirthdayMonth) ∧
    -- 8. Art. 77(10)(a) employee turning 26 in May 2026 ABOVE gross ceiling returns 0 without spurious block
    evalYouthSupplementary 2026 5 405000 700000 (ymd 2000 5 18) =
      .value (false, 0, 0) ∧
    -- 9. Art. 77(13) MultiSole requires beneficiary declaration from (12) in addition to non-receipt declaration
    evalSingleEnrolledChild 0 2026 5 true {
      id := 1
      birthDay := ymd 2012 4 1
      parentCapacity := .naturalParent
      enrolledInEducationalUnit := true
      hasEnrolmentDocument := some true
      supportArrangement := .soleSupportingParent
      hasBeneficiaryDeclaration := none
      claimsAtOtherEmployer := false
      hasNoOtherEmployerDeclaration := some true
    } = .blocked (.missing [factKeyArt77BeneficiaryParentDeclaration 0]) ∧
    -- 10. SingleClaimElsewhere contradictory employer claim blocks on conflict
    evalSingleEnrolledChild 0 2026 5 false {
      id := 2
      birthDay := ymd 2012 4 1
      parentCapacity := .naturalParent
      enrolledInEducationalUnit := true
      hasEnrolmentDocument := some true
      supportArrangement := .soleSupportingParent
      hasBeneficiaryDeclaration := none
      claimsAtOtherEmployer := true
      hasNoOtherEmployerDeclaration := none
    } = .blocked (.conflict scopeIdArt77ContradictoryOtherEmployerClaim 7713) := by
  decide +kernel

theorem art77_final2_checks :
    -- 11. Same-year December visit (closed or open) never overrides completed April 25 departure in May 2026
    evalPhysicalPresence183Art59_2s1 2026 (ymd 2026 5 15)
      [{ arrivalDay := ymd 2025 10 1, departureDay := some (ymd 2026 4 25) },
       { arrivalDay := ymd 2026 12 15, departureDay := some (ymd 2026 12 15) }] false = .value false ∧
    evalPhysicalPresence183Art59_2s1 2026 (ymd 2026 5 15)
      [{ arrivalDay := ymd 2025 10 1, departureDay := some (ymd 2026 4 25) },
       { arrivalDay := ymd 2026 12 15, departureDay := none }] false = .value false ∧
    evalPhysicalPresence183Art59_2s1 2026 (ymd 2026 5 15)
      [{ arrivalDay := ymd 2025 10 1, departureDay := some (ymd 2026 4 25) },
       { arrivalDay := ymd 2026 12 31, departureDay := none }] false = .value false ∧
    -- 12. Adjacent support split at 18th birthday preserves continuing minor status (including year boundary Dec 31 + Jan 1)
    hadMinorSupportBeforeMajority (ymd 2026 5 1) {
      id := 1, relationship := .ownChild, birthDay := ymd 2008 5 1
      employedMinorUnderLaborCode := false, maintainedByInstitution := false
      minorCustody := .jointParentalAuthorityOrGuardianOrFoster
      adultServingCustodialSentence := false
      supportIntervals := [
        { startDay := ymd 2026 1 1, endDay := some (ymd 2026 4 30) },
        { startDay := ymd 2026 5 1, endDay := none }
      ]
      allocation := .soleSupporter, dependantOwnDeclarationProvided := some false
      claimState := .existingValidClaimNoPriorBreach, incomeItems := []
      hillOrPlainAgriculturalForestM2 := 0, mountainAgriculturalForestM2 := 0
    } = true ∧
    hadMinorSupportBeforeMajority (ymd 2026 1 1) {
      id := 2, relationship := .ownChild, birthDay := ymd 2008 1 1
      employedMinorUnderLaborCode := false, maintainedByInstitution := false
      minorCustody := .jointParentalAuthorityOrGuardianOrFoster
      adultServingCustodialSentence := false
      supportIntervals := [
        { startDay := ymd 2025 1 1, endDay := some (ymd 2025 12 31) },
        { startDay := ymd 2026 1 1, endDay := none }
      ]
      allocation := .soleSupporter, dependantOwnDeclarationProvided := some false
      claimState := .existingValidClaimNoPriorBreach, incomeItems := []
      hillOrPlainAgriculturalForestM2 := 0, mountainAgriculturalForestM2 := 0
    } = true := by
  decide +kernel

end RoFiscal.Articles.Art77
