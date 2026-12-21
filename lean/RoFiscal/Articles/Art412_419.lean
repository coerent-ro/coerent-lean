-- ABOUTME: Implements Fiscal Code Articles 412, 413, 414, 414^1, 418, and 419 (Title VIII — Excise movement irregularities, private individuals, duty-paid movements, origin refunds, and transit losses).
-- ABOUTME: Enforces Art. 412(1)-(9) timelines and exclusions, Art. 413(1)-(5) limits and atypical energy, Art. 414/414^1/418/419 gates, HG 1/2016 norms, and universal Lean invariants without false defaults.

import RoFiscal.Core.Time
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Procedure.ProcSanctions

open RoFiscal.Core

def dateMonthIdx (x : Core.Date) : Int := 12 * x.year + x.month - 1
def dateMonthLast (x : Core.Date) : Day := ymd x.year x.month (daysInMonth x.year x.month)

def dayFromMonthIdx (idx : Int) (day : Nat) : Day :=
  let m := (idx % 12).toNat + 1
  let y := idx / 12
  ymd y m (Nat.min day (daysInMonth y m))

/-- Add `n` calendar months clamping day to end of target month (`CPC Art. 181(1) pct. 3`). -/
def dateAddMonths (x : Core.Date) (n : Nat) : Day :=
  dayFromMonthIdx (dateMonthIdx x + n) x.day

abbrev MemberStateId := Nat

end RoFiscal.Procedure.ProcSanctions

namespace RoFiscal.Articles.Art412_419

open RoFiscal.Core
open RoFiscal.Procedure.ProcSanctions

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

private def firstNonEmpty : List (List FactKey) → List FactKey
  | [] => []
  | [] :: rest => firstNonEmpty rest
  | xs :: _ => xs

/-!
# Fiscal Code Articles 412, 413, 414, 414^1, 418, and 419 (Titlul VIII — Accize)

Primary statutory source: Law 227/2015 (Fiscal Code, 10 Dec 2026 snapshot) and HG 1/2016 Title VIII
norms (`pct. 2, 3, 122, 134, 135, 136, 140, 141`), plus Delegated Reg. (EU) 2022/1636 (0% partial
natural-loss threshold for manufactured tobacco in HG `pct. 140(7)`).

All six public evaluators preserve uncertainty with explicit `needsEvidence` / `undeterminedNeedsEvidence`
constructors (never emitting false `0`, `false`, or `"Not applicable"` on unresolved branches) and keep
external authority appraisals, EMCS transmission, and foreign-state acts candidly bounded.
-/

/-! ## 1. Article 412 — Suspensive Excise Movement Irregularities (Art. 412(1)-(9), HG pct. 3, 134) -/

/-- Qualification of a suspensive movement event under Art. 412(8)-(9) and Art. 340(1)(a), (10)-(11). -/
inductive Art412EventQualification where
  | movementCompletedNormallyArt401_8
  | excludedDestructionOrLossArt340_10_11
  | metrologyDifferenceCandidateArt412_9
  | incompleteMovementWithArt340_1_aRelease
  | incompleteMovementNoArt340_1_aRelease
  | unknown
deriving DecidableEq, Repr

/-- Scenario locating the suspensive irregularity under Art. 412(1), (2), or (4). -/
inductive Art412IrregularityScenario where
  | occurredAtKnownMemberState (irregMs : MemberStateId)
  | detectedAtUnknownOccurrencePlace (detectedMs : MemberStateId) (detectionDay : Day)
  | nonArrivalNoIrregularityDetectedInTransit
  | unknown
deriving DecidableEq, Repr

/-- Proof submitted by the consignor under Art. 412(5) (4 months) or unaware guarantor under Art. 412(6) (1 month). -/
inductive Art412ProofSubmission where
  | noneSubmitted
  | senderProofOfCompletionArt401_7 (submittedDay : Day) (acceptedByDispatchMs : Option Bool)
  | senderProofOfActualPlace (submittedDay : Day) (actualMs : MemberStateId) (acceptedByDispatchMs : Option Bool)
  | guarantorProofOfCompletionArt401_7
      (noticeDay : Core.Date) (submittedDay : Day)
      (guarantorHadNoKnowledge : Option Bool) (acceptedByDispatchMs : Option Bool)
  | guarantorProofOfActualPlace
      (noticeDay : Core.Date) (submittedDay : Day) (actualMs : MemberStateId)
      (guarantorHadNoKnowledge : Option Bool) (acceptedByDispatchMs : Option Bool)
deriving DecidableEq, Repr

structure Art412SuspensiveFacts where
  departure : Core.Date
  dispatchMs : MemberStateId
  eventQualification : Art412EventQualification
  attributableToMeasuringInstrumentTolerance : Option Bool
  withinHg711_2015AccuracyClass : Option Bool
  scenario : Art412IrregularityScenario
  proofSubmission : Art412ProofSubmission
  laterActualPlace : Option (Day × MemberStateId)
  collectionProofInActualMs : Option Bool
deriving DecidableEq, Repr

inductive Art412ResolutionStatus where
  | chargeableInKnownIrregularityMsArt412_1
  | chargeableInDetectionMsPresumedArt412_2
  | chargeableInDispatchMsNonArrivalArt412_4
  | reallocatedToActualMsViaSenderProofArt412_5
  | reallocatedToActualMsViaGuarantorProofArt412_6
  | reallocatedToActualMsWithin3YearsArt412_7
  | actualPlaceConfirmedSameAsPresumedArt412_7
  | noIrregularityMovementCompletedArt401_8
  | noIrregularityCompletionProvedArt412_5_6
  | excludedDestructionOrLossArt340_10_11
  | excludedMetrologyToleranceArt412_9
  | outsideArt412NoArt340_1_aRelease
  | invalidDateChronology
  | deadlineOutsideWorkingCalendar
  | needsEvidence
deriving DecidableEq, Repr

inductive Art412ChargingJurisdiction where
  | memberState (ms : MemberStateId)
  | noneNoChargeableIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art412ChargeabilityMoment where
  | irregularityOccurrenceTimeArt412_1
  | detectionMomentArt412_2 (day : Day)
  | movementCommencementArt412_4 (day : Day)
  | noneNoChargeableIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art412InterAuthorityNotice where
  | informDispatchMsAuthorityArt412_3
  | actualMsInformsChargingMsAndDispatchMsArt412_7
  | actualMsInformsPriorChargingMsArt412_7
  | sameMemberStateNoCrossBorderNotice
  | notApplicableNoIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art412RefundRemissionStatus where
  | refundOrRemitInPriorChargingMsArt412_7
  | awaitingCollectionProofInActualMsArt412_7
  | needsCollectionProofEvidenceArt412_7
  | notNeededSameMemberState
  | notApplicableNoReallocation
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art412SuspensiveResult where
  status : Art412ResolutionStatus
  chargingJurisdiction : Art412ChargingJurisdiction
  chargeabilityMoment : Art412ChargeabilityMoment
  interAuthorityNotice : Art412InterAuthorityNotice
  refundRemissionStatus : Art412RefundRemissionStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def withinExciseTerm (start : Core.Date) (months : Nat) (day : Day) : Option Bool :=
  match RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (dateAddMonths start months) with
  | .value deadline => some (decide (day ≤ deadline))
  | _ => none

private def unresolved412 (status : Art412ResolutionStatus) : Art412SuspensiveResult :=
  ⟨status, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence,
   .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩

private def dispatchNotice (dispatchMs actualMs : MemberStateId) : Art412InterAuthorityNotice :=
  if actualMs != dispatchMs then .informDispatchMsAuthorityArt412_3
  else .sameMemberStateNoCrossBorderNotice

private def applyArt412_7LaterActual (f : Art412SuspensiveFacts)
    (detected : Option (MemberStateId × Day)) : Art412SuspensiveResult :=
  let (presumedMs, firstDay) := detected.getD (f.dispatchMs, f.departure.serial)
  let notice := dispatchNotice f.dispatchMs presumedMs
  let presumed : Art412SuspensiveResult :=
    match detected with
    | some (ms, day) =>
        ⟨.chargeableInDetectionMsPresumedArt412_2, .memberState ms,
         .detectionMomentArt412_2 day, notice, .notApplicableNoReallocation, []⟩
    | none =>
        ⟨.chargeableInDispatchMsNonArrivalArt412_4, .memberState f.dispatchMs,
         .movementCommencementArt412_4 f.departure.serial, notice, .notApplicableNoReallocation, []⟩
  if firstDay < f.departure.serial then unresolved412 .invalidDateChronology
  else
    match f.laterActualPlace with
    | none => presumed
    | some (idDay, actualMs) =>
        if idDay < firstDay then unresolved412 .invalidDateChronology
        else
          match withinExciseTerm f.departure 36 idDay with
          | none => unresolved412 .deadlineOutsideWorkingCalendar
          | some false => presumed
          | some true =>
              if actualMs == presumedMs then
                ⟨.actualPlaceConfirmedSameAsPresumedArt412_7, .memberState actualMs,
                 .irregularityOccurrenceTimeArt412_1, notice, .notNeededSameMemberState, []⟩
              else
                let refund :=
                  match f.collectionProofInActualMs with
                  | some true => Art412RefundRemissionStatus.refundOrRemitInPriorChargingMsArt412_7
                  | some false => .awaitingCollectionProofInActualMsArt412_7
                  | none => .needsCollectionProofEvidenceArt412_7
                let recipients :=
                  if actualMs == f.dispatchMs || presumedMs == f.dispatchMs then
                    Art412InterAuthorityNotice.actualMsInformsPriorChargingMsArt412_7
                  else .actualMsInformsChargingMsAndDispatchMsArt412_7
                ⟨.reallocatedToActualMsWithin3YearsArt412_7, .memberState actualMs,
                 .irregularityOccurrenceTimeArt412_1, recipients, refund, []⟩

private inductive Art412ProofEffect where
  | presumption
  | invalid
  | outsideCalendar
  | unresolved
  | completion
  | actualPlace (ms : MemberStateId) (byGuarantor : Bool)

/-- Only the sender can invoke (5). The guarantor's distinct (6) term runs from notice. -/
private def art412ProofEffect (f : Art412SuspensiveFacts) : Art412ProofEffect :=
  let assess (start : Core.Date) (byGuarantor : Bool) (eligible : Option Bool)
      (day : Day) (accepted : Option Bool) (place : Option MemberStateId) :=
    if start.serial < f.departure.serial ∨ day < start.serial then Art412ProofEffect.invalid
    else if eligible = some false ∨ accepted = some false then .presumption
    else
      match withinExciseTerm start (if byGuarantor then 1 else 4) day with
      | none => .outsideCalendar
      | some false => .presumption
      | some true =>
          if eligible = none ∨ accepted = none then .unresolved
          else match place with
            | none => .completion
            | some ms => .actualPlace ms byGuarantor
  match f.proofSubmission with
  | .noneSubmitted => .presumption
  | .senderProofOfCompletionArt401_7 day accepted =>
      assess f.departure false (some true) day accepted none
  | .senderProofOfActualPlace day ms accepted =>
      assess f.departure false (some true) day accepted (some ms)
  | .guarantorProofOfCompletionArt401_7 notice day unaware accepted =>
      assess notice true unaware day accepted none
  | .guarantorProofOfActualPlace notice day ms unaware accepted =>
      assess notice true unaware day accepted (some ms)

private def resolveArt412Irregularity (f : Art412SuspensiveFacts) : Art412SuspensiveResult :=
  match f.scenario with
  | .unknown => unresolved412 .needsEvidence
  | .occurredAtKnownMemberState ms =>
      ⟨.chargeableInKnownIrregularityMsArt412_1, .memberState ms, .irregularityOccurrenceTimeArt412_1,
       dispatchNotice f.dispatchMs ms, .notApplicableNoReallocation, []⟩
  | .detectedAtUnknownOccurrencePlace ms day => applyArt412_7LaterActual f (some (ms, day))
  | .nonArrivalNoIrregularityDetectedInTransit =>
      match art412ProofEffect f with
      | .invalid => unresolved412 .invalidDateChronology
      | .outsideCalendar => unresolved412 .deadlineOutsideWorkingCalendar
      | .unresolved => unresolved412 .needsEvidence
      | .presumption => applyArt412_7LaterActual f none
      | .completion =>
          ⟨.noIrregularityCompletionProvedArt412_5_6, .noneNoChargeableIrregularity,
           .noneNoChargeableIrregularity, .notApplicableNoIrregularity, .notApplicableNoReallocation, []⟩
      | .actualPlace ms byGuarantor =>
          ⟨if byGuarantor then .reallocatedToActualMsViaGuarantorProofArt412_6
           else .reallocatedToActualMsViaSenderProofArt412_5, .memberState ms,
           .irregularityOccurrenceTimeArt412_1, dispatchNotice f.dispatchMs ms, .notApplicableNoReallocation, []⟩

/-- Public evaluator for Fiscal Code Art. 412(1)-(9) and HG 1/2016 Title VIII pts. 3 and 134.
    Enforces Art. 412(8) definition & Art. 340(10)-(11) exclusion, Art. 412(9) cumulative metrology
    tolerance & HG 711/2015 accuracy-class gates, Art. 412(1)/(2)/(4) jurisdiction and timestamps,
    Art. 412(3) cross-border notification, Art. 412(5) 4-month sender proof, Art. 412(6) 1-month
    unaware-guarantor term, and Art. 412(7) 3-year reallocation, notice, and refund/remission. -/
def evalArt412SuspensiveIrregularity (f : Art412SuspensiveFacts) : Art412SuspensiveResult :=
  let res : Art412SuspensiveResult :=
    match f.eventQualification with
    | .movementCompletedNormallyArt401_8 =>
        ⟨.noIrregularityMovementCompletedArt401_8, .noneNoChargeableIrregularity,
         .noneNoChargeableIrregularity, .notApplicableNoIrregularity, .notApplicableNoReallocation, []⟩
    | .excludedDestructionOrLossArt340_10_11 =>
        ⟨.excludedDestructionOrLossArt340_10_11, .noneNoChargeableIrregularity,
         .noneNoChargeableIrregularity, .notApplicableNoIrregularity, .notApplicableNoReallocation, []⟩
    | .incompleteMovementNoArt340_1_aRelease =>
        ⟨.outsideArt412NoArt340_1_aRelease, .noneNoChargeableIrregularity,
         .noneNoChargeableIrregularity, .notApplicableNoIrregularity, .notApplicableNoReallocation, []⟩
    | .unknown =>
        ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence,
         .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | .metrologyDifferenceCandidateArt412_9 =>
        if f.attributableToMeasuringInstrumentTolerance = some true ∧
           f.withinHg711_2015AccuracyClass = some true then
          ⟨.excludedMetrologyToleranceArt412_9, .noneNoChargeableIrregularity,
           .noneNoChargeableIrregularity, .notApplicableNoIrregularity, .notApplicableNoReallocation, []⟩
        else if f.attributableToMeasuringInstrumentTolerance = some false ∨
                f.withinHg711_2015AccuracyClass = some false then
          resolveArt412Irregularity f
        else unresolved412 .needsEvidence
    | .incompleteMovementWithArt340_1_aRelease => resolveArt412Irregularity f
  { res with
    missingFacts :=
      if res.refundRemissionStatus == .needsCollectionProofEvidenceArt412_7 then
        missingIfNone (.inputFact "f_collection_proof_in_actual_ms" []) f.collectionProofInActualMs
      else if res.status != .needsEvidence then []
      else if f.eventQualification == .unknown then [.inputFact "f_event_qualification" []]
      else if f.eventQualification == .metrologyDifferenceCandidateArt412_9 &&
              f.attributableToMeasuringInstrumentTolerance != some false &&
              f.withinHg711_2015AccuracyClass != some false then
        missingIfNone (.inputFact "f_attributable_to_measuring_instrument_tolerance" []) f.attributableToMeasuringInstrumentTolerance ++
        missingIfNone (.inputFact "f_within_hg711_2015_accuracy_class" []) f.withinHg711_2015AccuracyClass
      else if f.scenario == .unknown then [.inputFact "f_scenario" []]
      else
        match f.proofSubmission with
        | .noneSubmitted => []
        | .senderProofOfCompletionArt401_7 _ acc =>
            missingIfNone (.inputFact "f_proof_submission_sender_proof_of_completion_art401_7_accepted_by_dispatch_ms" []) acc
        | .senderProofOfActualPlace _ _ acc =>
            missingIfNone (.inputFact "f_proof_submission_sender_proof_of_actual_place_accepted_by_dispatch_ms" []) acc
        | .guarantorProofOfCompletionArt401_7 _ _ unaware acc =>
            missingIfNone (.inputFact "f_proof_submission_guarantor_proof_of_completion_art401_7_guarantor_had_no_knowledge" []) unaware ++
            missingIfNone (.inputFact "f_proof_submission_guarantor_proof_of_completion_art401_7_accepted_by_dispatch_ms" []) acc
        | .guarantorProofOfActualPlace _ _ _ unaware acc =>
            missingIfNone (.inputFact "f_proof_submission_guarantor_proof_of_actual_place_guarantor_had_no_knowledge" []) unaware ++
            missingIfNone (.inputFact "f_proof_submission_guarantor_proof_of_actual_place_accepted_by_dispatch_ms" []) acc }

/-! ## 2. Article 413 — Private Individuals (Art. 413(1), (1^1), (2), (2^1), (3), (4), (5)) -/

/-- Structural container classification for Art. 413(5) atypical energy transport. -/
inductive Art413EnergyTransportMode where
  | notEnergyProducts
  | motorFuelInVehicleTankOrAdequateCanister
  | motorFuelInOtherContainerByOrOnBehalfOfIndividual
  | liquidHeatingFuelInRoadTankerForEconomicOperator
  | liquidHeatingFuelInOtherContainerByOrOnBehalfOfIndividual
  | unknown
deriving DecidableEq, Repr

/-- Occasional transport classification under Art. 413(1^1) and joint AVR/ANAF order (Art. 413(2^1)). -/
inductive Art413OccasionalStatus where
  | occasionalNotRepetitiveOrSystematic
  | repetitiveOrSystematic
  | unknownNeedsAvrAnafOrderCriteria
deriving DecidableEq, Repr

structure Art413PersonalFacts where
  isPhysicalPerson : Option Bool
  acquiredDutyPaidInOtherEuMs : Option Bool
  personallyTransportedByIndividual : Option Bool
  energyTransportMode : Art413EnergyTransportMode
  occasionalStatus : Art413OccasionalStatus
  ownUseFactorsConfirmedArt413_2 : Option Bool
  destinedForConsumptionInRomania : Option Bool
  cigarettes : Nat
  cigarillosMax3g : Nat
  cigars : Nat
  smokingTobaccoGrams : Nat
  spiritsMl : Nat
  intermediateMl : Nat
  totalWineMl : Nat
  sparklingWineMl : Nat
  beerMl : Nat
deriving DecidableEq, Repr

inductive Art413DecisionStatus where
  | exciseDueInAcquisitionMsOnlyArt413_1
  | atypicalEnergyChargeableInRomaniaArt413_5
  | commercialExceedsGuideLimitsChargeableInRoArt413_4
  | commercialRepetitiveOrNonOwnUseChargeableInRo
  | commercialNotForConsumptionInRomaniaCheckDestMs
  | commercialHeatingFuelTankerCheckArt414
  | outsideArt413NotPhysicalPersonCheckArt414
  | outsideArt413NotPersonallyTransportedCheckArt414Or417
  | outsideArt413NotDutyPaidOtherEuMsCheckArt395_7
  | invalidSparklingExceedsTotalWine
  | needsEvidence
deriving DecidableEq, Repr

inductive Art413GuideLimitResult where
  | noTobaccoOrAlcoholCarried
  | withinAllArt413_3Limits
  | exceedsOneOrMoreArt413_3Limits
  | invalidSparklingExceedsTotalWine
  | notApplicableAtypicalEnergyOrOutsideScope
deriving DecidableEq, Repr

structure Art413PersonalResult where
  status : Art413DecisionStatus
  guideLimitStatus : Art413GuideLimitResult
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Exact statutory indicative quantity caps under Fiscal Code Art. 413(3)(a)-(b). -/
def withinArt413_3IndicativeLimits (f : Art413PersonalFacts) : Bool :=
  f.cigarettes ≤ 800 &&
  f.cigarillosMax3g ≤ 400 &&
  f.cigars ≤ 200 &&
  f.smokingTobaccoGrams ≤ 1000 &&
  f.spiritsMl ≤ 10000 &&
  f.intermediateMl ≤ 20000 &&
  f.totalWineMl ≤ 90000 &&
  f.sparklingWineMl ≤ 60000 &&
  f.beerMl ≤ 110000

private def art413GuideStatus (f : Art413PersonalFacts) : Art413GuideLimitResult :=
  if f.cigarettes + f.cigarillosMax3g + f.cigars + f.smokingTobaccoGrams +
     f.spiritsMl + f.intermediateMl + f.totalWineMl + f.beerMl = 0 then .noTobaccoOrAlcoholCarried
  else if withinArt413_3IndicativeLimits f then .withinAllArt413_3Limits
  else .exceedsOneOrMoreArt413_3Limits

/-- Public evaluator for Fiscal Code Art. 413(1), (1^1), (2), (2^1), (3), (4), and (5).
    Checks Art. 413(5) atypical energy containers (including carriage on an individual's behalf),
    validates sparkling ≤ total wine and all 9 Art. 413(3) limits, enforces Art. 413(1^1) occasional
    transport (acknowledging Art. 413(2^1) external AVR/ANAF order), gates Art. 413(2) multifactor
    own-use appraisal, and checks intended consumption in Romania under Art. 413(4). -/
def evalArt413PrivateIndividualExcise (f : Art413PersonalFacts) : Art413PersonalResult :=
  let res : Art413PersonalResult :=
    if f.sparklingWineMl > f.totalWineMl then
      ⟨.invalidSparklingExceedsTotalWine, .invalidSparklingExceedsTotalWine, []⟩
    else if f.isPhysicalPerson = some false then
      ⟨.outsideArt413NotPhysicalPersonCheckArt414, .notApplicableAtypicalEnergyOrOutsideScope, []⟩
    else if f.acquiredDutyPaidInOtherEuMs = some false then
      ⟨.outsideArt413NotDutyPaidOtherEuMsCheckArt395_7, .notApplicableAtypicalEnergyOrOutsideScope, []⟩
    else if f.isPhysicalPerson = none ∨ f.acquiredDutyPaidInOtherEuMs = none then
      ⟨.needsEvidence, art413GuideStatus f, []⟩
    else
      -- Art. 413(5): atypical energy transport by OR ON BEHALF OF an individual -> exigible in RO
      match f.energyTransportMode with
      | .motorFuelInOtherContainerByOrOnBehalfOfIndividual
      | .liquidHeatingFuelInOtherContainerByOrOnBehalfOfIndividual =>
          ⟨.atypicalEnergyChargeableInRomaniaArt413_5, .notApplicableAtypicalEnergyOrOutsideScope, []⟩
      | .unknown =>
          ⟨.needsEvidence, art413GuideStatus f, []⟩
      | .liquidHeatingFuelInRoadTankerForEconomicOperator =>
          ⟨.commercialHeatingFuelTankerCheckArt414, .notApplicableAtypicalEnergyOrOutsideScope, []⟩
      | .notEnergyProducts
      | .motorFuelInVehicleTankOrAdequateCanister =>
          if f.personallyTransportedByIndividual = some false then
            ⟨.outsideArt413NotPersonallyTransportedCheckArt414Or417, .notApplicableAtypicalEnergyOrOutsideScope, []⟩
          else if f.personallyTransportedByIndividual = none then
            ⟨.needsEvidence, art413GuideStatus f, []⟩
          else
            let limStatus := art413GuideStatus f
            let commercial (status : Art413DecisionStatus) : Art413PersonalResult :=
              match f.destinedForConsumptionInRomania with
              | some true => ⟨status, limStatus, []⟩
              | some false => ⟨.commercialNotForConsumptionInRomaniaCheckDestMs, limStatus, []⟩
              | none => ⟨.needsEvidence, limStatus, []⟩
            match f.occasionalStatus with
            | .unknownNeedsAvrAnafOrderCriteria => ⟨.needsEvidence, limStatus, []⟩
            | .repetitiveOrSystematic => commercial .commercialRepetitiveOrNonOwnUseChargeableInRo
            | .occasionalNotRepetitiveOrSystematic =>
                -- The quantity presumption in (4) expressly concerns occasional transport.
                if !withinArt413_3IndicativeLimits f then
                  commercial .commercialExceedsGuideLimitsChargeableInRoArt413_4
                else match f.ownUseFactorsConfirmedArt413_2 with
                  | some true => ⟨.exciseDueInAcquisitionMsOnlyArt413_1, limStatus, []⟩
                  | some false => commercial .commercialRepetitiveOrNonOwnUseChargeableInRo
                  | none => ⟨.needsEvidence, limStatus, []⟩
  { res with
    missingFacts :=
      if res.status != .needsEvidence then []
      else
        let prereqs := firstNonEmpty [
          missingIfNone (.inputFact "f_is_physical_person" []) f.isPhysicalPerson ++
          missingIfNone (.inputFact "f_acquired_duty_paid_in_other_eu_ms" []) f.acquiredDutyPaidInOtherEuMs,
          if f.energyTransportMode == .unknown then [.inputFact "f_energy_transport_mode" []] else [],
          missingIfNone (.inputFact "f_personally_transported_by_individual" []) f.personallyTransportedByIndividual
        ]
        if !prereqs.isEmpty then prereqs
        else if f.occasionalStatus == .unknownNeedsAvrAnafOrderCriteria then
          [.inputFact "f_occasional_status" []]
        else if res.guideLimitStatus == .exceedsOneOrMoreArt413_3Limits ||
                f.occasionalStatus == .repetitiveOrSystematic ||
                f.ownUseFactorsConfirmedArt413_2 == some false then
          missingIfNone (.inputFact "f_destined_for_consumption_in_romania" []) f.destinedForConsumptionInRomania
        else
          missingIfNone (.inputFact "f_own_use_factors_confirmed_art413_2" []) f.ownUseFactorsConfirmedArt413_2 }

/-! ## 3. Articles 414 & 414^1 — Duty-Paid Commercial Movements & Onboard Exemption -/

/-- Onboard vessel/aircraft detention under Art. 414^1(3). -/
inductive Art414OnboardStatus where
  | notOnboardVesselOrAircraft
  | onboardCrossBorderVesselOrAircraftNotAvailableForSale
  | onboardCrossBorderVesselOrAircraftAvailableForSale
  | onboardDomesticOrNonCrossBorder
  | unknown
deriving DecidableEq, Repr

/-- Commercial delivery/use scope under Art. 414(1)-(2) (excluding Art. 413 own-use and Art. 417 distance sales). -/
inductive Art414RecipientAndPurpose where
  | nonIndividualRecipientCommercialArt414_2
  | individualOutsideArt413AndArt417CommercialArt414_2
  | ownBusinessUseInDestinationMsArt414_1
  | individualPersonalOwnUseCarriageArt413
  | individualDistanceSaleArt417
  | unknown
deriving DecidableEq, Repr

/-- Movement commencement under Art. 414(3). -/
inductive Art414DispatchCommencement where
  | leftCertifiedConsignorPremises (departDay : Day)
  | leftPreNotifiedDispatchMsLocation (departDay : Day)
  | leftUnnotifiedLocation
  | notYetDeparted
  | unknown
deriving DecidableEq, Repr

/-- Movement completion under Art. 414(4) and HG 1/2016 pt. 136(1). -/
inductive Art414ReceptionCompletion where
  | inTransitNotYetReceived
  | receivedAtCertifiedConsigneePremises (receiptDay : Day)
  | receivedAtPreNotifiedDestinationLocation (receiptDay : Day)
  | receivedAtUnnotifiedLocation
  | unknown
deriving DecidableEq, Repr

structure Art414MovementFacts where
  onboardStatus : Art414OnboardStatus
  releasedForConsumptionInDispatchMs : Option Bool
  destinationMs : MemberStateId
  recipientAndPurpose : Art414RecipientAndPurpose
  dispatchCommencement : Art414DispatchCommencement
  receptionCompletion : Art414ReceptionCompletion
  certifiedConsignorRegistered : Option Bool
  certifiedConsigneeRegistered : Option Bool
  otherParticipantUnregistered : Option Bool
  accompaniedByArt416Esad : Option Bool
  art419IrregularityOccurred : Option Bool
deriving DecidableEq, Repr

inductive Art414MovementStatus where
  | exemptOnboardNotAvailableForSaleArt414_1_3
  | chargeableCertifiedConsigneeAtDestinationArt414_1_414s1_1
  | inTransitCompliantNotYetExigibleArt414_3_4
  | notYetDepartedNoMovementStartedArt414_3
  | routedToArt419IrregularityMissingRegistrationOrEsadOrEvent
  | outsideArt414PersonalOwnUseCheckArt413
  | outsideArt414DistanceSaleCheckArt417
  | outsideArt414NotReleasedForConsumptionInOtherMs
  | invalidReceiptBeforeDeparture
  | needsEvidence
deriving DecidableEq, Repr

inductive Art414DebtorScope where
  | certifiedConsigneeArt414s1_1
  | unregisteredParticipantsJointlyLiableArt414s1_2AndArt419
  | art419IrregularityGuarantorAndParticipants
  | noneExemptOrNotYetExigible
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art414ChargeabilityAndRateDate where
  | destinationReceiptDateArt414_5_6 (destMs : MemberStateId) (rateDay : Day)
  | inTransitNotYetExigible
  | exemptOnboardNoChargeability
  | routedToArt419Irregularity
  | outsideArt414Scope
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art414MovementResult where
  status : Art414MovementStatus
  debtorScope : Art414DebtorScope
  chargeabilityAndRateDate : Art414ChargeabilityAndRateDate
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Evaluate registration and transit breaches only after actual departure and chronology checks. -/
private def resolveArt414Started (f : Art414MovementFacts) (receipt : Option Day) : Art414MovementResult :=
  if f.certifiedConsignorRegistered = some false ∨ f.certifiedConsigneeRegistered = some false ∨
      f.otherParticipantUnregistered = some true then
    ⟨.routedToArt419IrregularityMissingRegistrationOrEsadOrEvent,
     .unregisteredParticipantsJointlyLiableArt414s1_2AndArt419, .routedToArt419Irregularity, []⟩
  else if f.certifiedConsignorRegistered = none ∨ f.certifiedConsigneeRegistered = none ∨
          f.otherParticipantUnregistered = none then
    ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
  else if f.accompaniedByArt416Esad = some false ∨ f.art419IrregularityOccurred = some true ∨
          f.dispatchCommencement = .leftUnnotifiedLocation ∨
          f.receptionCompletion = .receivedAtUnnotifiedLocation then
    ⟨.routedToArt419IrregularityMissingRegistrationOrEsadOrEvent,
     .art419IrregularityGuarantorAndParticipants, .routedToArt419Irregularity, []⟩
  else if f.accompaniedByArt416Esad = none ∨ f.art419IrregularityOccurred = none ∨
          f.receptionCompletion = .unknown then
    ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
  else match receipt with
    | none =>
        ⟨.inTransitCompliantNotYetExigibleArt414_3_4, .noneExemptOrNotYetExigible, .inTransitNotYetExigible, []⟩
    | some day =>
        ⟨.chargeableCertifiedConsigneeAtDestinationArt414_1_414s1_1, .certifiedConsigneeArt414s1_1,
         .destinationReceiptDateArt414_5_6 f.destinationMs day, []⟩

/-- Public evaluator for Fiscal Code Arts. 414(1)-(6) and 414^1(1)-(3) and HG 1/2016 pts. 135-136.
    Checks Art. 414^1(3) cross-border vessel/aircraft non-sale exemption, Art. 414(2) commercial
    delivery vs Art. 413/417 exclusions, Art. 414(3)-(4) lawful dispatch/reception premises or
    pre-notified locations, certified consignor/consignee registration & Art. 415(1) e-SAD compliance,
    Art. 414^1(2) unregistered participant liability, and Art. 414(5)-(6) destination rate date. -/
def evalArt414DutyPaidMovement (f : Art414MovementFacts) : Art414MovementResult :=
  let res : Art414MovementResult :=
    match f.onboardStatus with
    | .onboardCrossBorderVesselOrAircraftNotAvailableForSale =>
        ⟨.exemptOnboardNotAvailableForSaleArt414_1_3, .noneExemptOrNotYetExigible, .exemptOnboardNoChargeability, []⟩
    | .unknown =>
        ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    | .notOnboardVesselOrAircraft
    | .onboardCrossBorderVesselOrAircraftAvailableForSale
    | .onboardDomesticOrNonCrossBorder =>
        if f.releasedForConsumptionInDispatchMs = some false then
          ⟨.outsideArt414NotReleasedForConsumptionInOtherMs, .noneExemptOrNotYetExigible, .outsideArt414Scope, []⟩
        else
          match f.recipientAndPurpose with
          | .individualPersonalOwnUseCarriageArt413 =>
              ⟨.outsideArt414PersonalOwnUseCheckArt413, .noneExemptOrNotYetExigible, .outsideArt414Scope, []⟩
          | .individualDistanceSaleArt417 =>
              ⟨.outsideArt414DistanceSaleCheckArt417, .noneExemptOrNotYetExigible, .outsideArt414Scope, []⟩
          | .unknown =>
              ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
          | .nonIndividualRecipientCommercialArt414_2
          | .individualOutsideArt413AndArt417CommercialArt414_2
          | .ownBusinessUseInDestinationMsArt414_1 =>
              if f.releasedForConsumptionInDispatchMs = none then
                ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
              else
                match f.dispatchCommencement with
                | .unknown => ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
                | .notYetDeparted =>
                    match f.receptionCompletion with
                    | .inTransitNotYetReceived | .unknown =>
                        ⟨.notYetDepartedNoMovementStartedArt414_3, .noneExemptOrNotYetExigible, .inTransitNotYetExigible, []⟩
                    | _ => ⟨.invalidReceiptBeforeDeparture, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
                | .leftUnnotifiedLocation => resolveArt414Started f none
                | .leftCertifiedConsignorPremises depDay | .leftPreNotifiedDispatchMsLocation depDay =>
                    match f.receptionCompletion with
                    | .receivedAtCertifiedConsigneePremises recDay
                    | .receivedAtPreNotifiedDestinationLocation recDay =>
                        if recDay < depDay then
                          ⟨.invalidReceiptBeforeDeparture, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
                        else resolveArt414Started f (some recDay)
                    | _ => resolveArt414Started f none
  { res with
    missingFacts :=
      if res.status != .needsEvidence then []
      else
        firstNonEmpty [
          if f.onboardStatus == .unknown then [.inputFact "f_onboard_status" []] else [],
          if f.recipientAndPurpose == .unknown then [.inputFact "f_recipient_and_purpose" []] else [],
          missingIfNone (.inputFact "f_released_for_consumption_in_dispatch_ms" []) f.releasedForConsumptionInDispatchMs,
          if f.dispatchCommencement == .unknown then [.inputFact "f_dispatch_commencement" []] else [],
          if f.receptionCompletion == .unknown then [.inputFact "f_reception_completion" []] else [],
          missingIfNone (.inputFact "f_certified_consignor_registered" []) f.certifiedConsignorRegistered ++
          missingIfNone (.inputFact "f_certified_consignee_registered" []) f.certifiedConsigneeRegistered ++
          missingIfNone (.inputFact "f_other_participant_unregistered" []) f.otherParticipantUnregistered,
          missingIfNone (.inputFact "f_accompanied_by_art416_esad" []) f.accompaniedByArt416Esad ++
          missingIfNone (.inputFact "f_art419_irregularity_occurred" []) f.art419IrregularityOccurred
        ] }

/-! ## 4. Article 414(7) — Origin-State Refund on Intra-EU Delivery of Romanian Duty-Paid Goods -/

/-- Excise marking removal status under HG 1/2016 Title VIII pt. 122(4) (referenced by pt. 136(2)). -/
inductive Art414_7MarkingStatus where
  | notMarkedProducts
  | markedWithCustomsRemovalMinutesPt122_4
  | markedWithoutRemovalMinutes
  | unknown
deriving DecidableEq, Repr

structure Art414_7OriginRefundFacts where
  previouslyReleasedForConsumptionInRo : Option Bool
  deliveredToOtherEuMs : Option Bool
  accompaniedByArt416Esad : Option Bool
  priorTwoWorkingDayCustomsNoticeGiven : Option Bool
  markingStatus : Art414_7MarkingStatus
  certifiedCopy3SentToTerritorialCustoms : Option Bool
  productOriginDocumentsProvided : Option Bool
  romanianExcisePaymentProofProvided : Option Bool
  destinationMsConfirmedChargeabilityAndCollection : Option Bool
  refundRequestFiledWithRoFiscalAuthority : Option Bool
deriving DecidableEq, Repr

inductive Art414_7OriginRefundStatus where
  | eligibleFor30DayRefundDecisionCpf168
  | notEligibleNotReleasedForConsumptionInRo
  | notEligibleNotDeliveredToOtherEuMs
  | notEligibleMissingEsadOrNoticeOrUnmarkingPt122
  | missingCustomsCopyOrRefundDocumentsPt122
  | notEligibleAwaitingDestMsChargeabilityAndCollectionProof
  | awaitingFormalRefundRequestArt414_7
  | needsEvidence
deriving DecidableEq, Repr

inductive Art414_7ProceduralTimeline where
  | customsOpinion5WorkingDaysFiscalDecision30DaysCpf168
  | notApplicable
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art414_7OriginRefundResult where
  status : Art414_7OriginRefundStatus
  proceduralTimeline : Art414_7ProceduralTimeline
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 414(7) and HG 1/2016 Title VIII pts. 136(2) and 122.
    Verifies Romanian prior release, delivery to another EU MS, Art. 416 e-SAD, 2-working-day
    prior customs notice, removal minutes, certified copy 3, provenance, Romanian payment proof, confirmation of
    exigibility & collection, and formal refund request ("la cerere"). -/
def evalArt414Para7OriginRefund (f : Art414_7OriginRefundFacts) : Art414_7OriginRefundResult :=
  let res : Art414_7OriginRefundResult :=
    if f.previouslyReleasedForConsumptionInRo = some false then
      ⟨.notEligibleNotReleasedForConsumptionInRo, .notApplicable, []⟩
    else if f.deliveredToOtherEuMs = some false then
      ⟨.notEligibleNotDeliveredToOtherEuMs, .notApplicable, []⟩
    else if f.accompaniedByArt416Esad = some false ∨
            f.priorTwoWorkingDayCustomsNoticeGiven = some false ∨
            f.markingStatus = .markedWithoutRemovalMinutes then
      ⟨.notEligibleMissingEsadOrNoticeOrUnmarkingPt122, .notApplicable, []⟩
    else if f.certifiedCopy3SentToTerritorialCustoms = some false ∨
            f.productOriginDocumentsProvided = some false ∨ f.romanianExcisePaymentProofProvided = some false then
      ⟨.missingCustomsCopyOrRefundDocumentsPt122, .notApplicable, []⟩
    else if f.destinationMsConfirmedChargeabilityAndCollection = some false then
      ⟨.notEligibleAwaitingDestMsChargeabilityAndCollectionProof, .notApplicable, []⟩
    else if f.previouslyReleasedForConsumptionInRo = none ∨
            f.deliveredToOtherEuMs = none ∨
            f.accompaniedByArt416Esad = none ∨
            f.priorTwoWorkingDayCustomsNoticeGiven = none ∨
            f.markingStatus = .unknown ∨
            f.certifiedCopy3SentToTerritorialCustoms = none ∨
            f.productOriginDocumentsProvided = none ∨ f.romanianExcisePaymentProofProvided = none ∨
            f.destinationMsConfirmedChargeabilityAndCollection = none then
      ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
    else
      match f.refundRequestFiledWithRoFiscalAuthority with
      | some true => ⟨.eligibleFor30DayRefundDecisionCpf168, .customsOpinion5WorkingDaysFiscalDecision30DaysCpf168, []⟩
      | some false => ⟨.awaitingFormalRefundRequestArt414_7, .customsOpinion5WorkingDaysFiscalDecision30DaysCpf168, []⟩
      | none => ⟨.needsEvidence, .undeterminedNeedsEvidence, []⟩
  { res with
    missingFacts :=
      if res.status != .needsEvidence then []
      else
        firstNonEmpty [
          missingIfNone (.inputFact "f_previously_released_for_consumption_in_ro" []) f.previouslyReleasedForConsumptionInRo ++
          missingIfNone (.inputFact "f_delivered_to_other_eu_ms" []) f.deliveredToOtherEuMs ++
          missingIfNone (.inputFact "f_accompanied_by_art416_esad" []) f.accompaniedByArt416Esad ++
          missingIfNone (.inputFact "f_prior_two_working_day_customs_notice_given" []) f.priorTwoWorkingDayCustomsNoticeGiven,
          if f.markingStatus == .unknown then [.inputFact "f_marking_status" []] else [],
          missingIfNone (.inputFact "f_certified_copy3_sent_to_territorial_customs" []) f.certifiedCopy3SentToTerritorialCustoms ++
          missingIfNone (.inputFact "f_product_origin_documents_provided" []) f.productOriginDocumentsProvided ++
          missingIfNone (.inputFact "f_romanian_excise_payment_proof_provided" []) f.romanianExcisePaymentProofProvided ++
          missingIfNone (.inputFact "f_destination_ms_confirmed_chargeability_and_collection" []) f.destinationMsConfirmedChargeabilityAndCollection,
          missingIfNone (.inputFact "f_refund_request_filed_with_ro_fiscal_authority" []) f.refundRequestFiledWithRoFiscalAuthority
        ] }

/-! ## 5. Article 418 — Transit Destruction & Loss Relief (Art. 418(1)-(5), HG pct. 140) -/

/-- Movement regime covered by Arts. 418 and 419 (Art. 414(1) commercial duty-paid or Art. 417(1) distance sale). -/
inductive Art418MovementRegime where
  | commercialDutyPaidArt414_1
  | distanceSaleArt417_1
  | otherOutsideArt418_419
  | unknown
deriving DecidableEq, Repr

inductive Art418LossKind where
  | totalDestructionOrIrretrievableLossArt418_1
  | naturalPartialLossArt418_2
  | otherPartialLossOutsideArt418
  | unknown
deriving DecidableEq, Repr

inductive Art418DestructionCause where
  | fortuitousEventOrForceMajeure
  | authorizedDestructionByCompetentAuthority
  | otherUnqualifyingCause
  | unknown
deriving DecidableEq, Repr

inductive Art418GuaranteeScope where
  | art414_8_1_aCommercialGuarantee
  | art417_4_aDistanceSaleGuarantee
  | noGuaranteeDeposited
  | unknown
deriving DecidableEq, Repr

inductive Art418LossExtent where
  | totalMovementLost
  | partialMovementLost
  | unknown
deriving DecidableEq, Repr

structure Art418LossFacts where
  movementRegime : Art418MovementRegime
  occurredDuringTransportInOtherMsThanRelease : Option Bool
  lossKind : Art418LossKind
  destructionCauseArt418_1 : Art418DestructionCause
  unusableAsExcisableGoods : Option Bool
  isManufacturedTobaccoArt354 : Option Bool
  lossQuantity : Rat
  commonPartialLossThreshold : Option Rat
  reasonableGroundsToSuspectFraud : Option Bool
  reasonableGroundsToSuspectIrregularity : Option Bool
  lossLocationKnown : Option Bool
  proofSatisfactoryToCompetentAuthority : Option Bool
  guaranteeScope : Art418GuaranteeScope
  lossExtent : Art418LossExtent
  supportingProofPresentedForGuaranteeRelease : Option Bool
deriving DecidableEq, Repr

inductive Art418ChargeabilityStatus where
  | notExigibleTotalDestructionOrLossArt418_1
  | notExigibleNaturalPartialLossWithinThresholdArt418_2
  | exigibleExceedsCommonThresholdCheckArt419
  | excessOnlyArt418_2 (relievedQuantity excessQuantity : Rat)
  | exigibleSuspectedFraudOrIrregularityCheckArt419
  | exigibleUnqualifyingCauseOrStillUsableCheckArt419
  | exigibleProofNotSatisfactoryToAuthority
  | outsideArt418Scope
  | invalidNegativeQuantityOrThreshold
  | invalidZeroLossOrInconsistentExtent
  | needsEvidence
deriving DecidableEq, Repr

inductive Art418ProofAuthority where
  | occurrenceMsCompetentAuthorityArt418_3
  | detectionMsCompetentAuthorityLocationUnknownArt418_3
  | notApplicable
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art418GuaranteeReleaseStatus where
  | releaseFullGuaranteeArt418_4
  | releasePartialGuaranteeArt418_4
  | releasePendingSupportingProofPresentationArt418_4
  | noGuaranteeReleaseExciseExigible
  | outsideArt418GuaranteeScope
  | guaranteeRegimeMismatch
  | noGuaranteeDeposited
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art418LossResult where
  chargeabilityStatus : Art418ChargeabilityStatus
  proofAuthority : Art418ProofAuthority
  guaranteeReleaseStatus : Art418GuaranteeReleaseStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def resolveArt418ProofAuthority (locKnown : Option Bool) : Art418ProofAuthority :=
  match locKnown with
  | some true => .occurrenceMsCompetentAuthorityArt418_3
  | some false => .detectionMsCompetentAuthorityLocationUnknownArt418_3
  | none => .undeterminedNeedsEvidence

private def resolveArt418GuaranteeRelease (f : Art418LossFacts) : Art418GuaranteeReleaseStatus :=
  match f.guaranteeScope, f.movementRegime with
  | .noGuaranteeDeposited, _ => .noGuaranteeDeposited
  | .unknown, _ => .undeterminedNeedsEvidence
  | .art414_8_1_aCommercialGuarantee, .commercialDutyPaidArt414_1
  | .art417_4_aDistanceSaleGuarantee, .distanceSaleArt417_1 =>
      match f.supportingProofPresentedForGuaranteeRelease with
      | some false => .releasePendingSupportingProofPresentationArt418_4
      | none => .undeterminedNeedsEvidence
      | some true =>
          match f.lossExtent with
          | .totalMovementLost => .releaseFullGuaranteeArt418_4
          | .partialMovementLost => .releasePartialGuaranteeArt418_4
          | .unknown => .undeterminedNeedsEvidence
  | _, _ => .guaranteeRegimeMismatch

private def evalArt418NaturalLoss (f : Art418LossFacts) : Art418ChargeabilityStatus :=
  if f.reasonableGroundsToSuspectFraud = some true ∨
     f.reasonableGroundsToSuspectIrregularity = some true then
    .exigibleSuspectedFraudOrIrregularityCheckArt419
  else
    let threshold := match f.isManufacturedTobaccoArt354 with
      | some true => some 0
      | some false => f.commonPartialLossThreshold
      | none => none
    match threshold with
    | none => .needsEvidence
    | some lim =>
        if lim < 0 then .invalidNegativeQuantityOrThreshold
        else if lim = 0 then .exigibleExceedsCommonThresholdCheckArt419
        else if f.reasonableGroundsToSuspectFraud = none ∨
                f.reasonableGroundsToSuspectIrregularity = none then .needsEvidence
        else match f.proofSatisfactoryToCompetentAuthority with
          | some false => .exigibleProofNotSatisfactoryToAuthority
          | none => .needsEvidence
          | some true =>
              -- Art. 340(11^1) limits the release for consumption to the excess.
              if f.lossQuantity > lim then .excessOnlyArt418_2 lim (f.lossQuantity - lim)
              else .notExigibleNaturalPartialLossWithinThresholdArt418_2

private def evalArt418Loss (f : Art418LossFacts) : Art418ChargeabilityStatus :=
  if f.lossQuantity < 0 then .invalidNegativeQuantityOrThreshold
  else if f.lossQuantity = 0 then .invalidZeroLossOrInconsistentExtent
  else match f.lossKind with
    | .unknown => .needsEvidence
    | .otherPartialLossOutsideArt418 => .exigibleUnqualifyingCauseOrStillUsableCheckArt419
    | .naturalPartialLossArt418_2 =>
        if f.lossExtent = .totalMovementLost then .invalidZeroLossOrInconsistentExtent
        else evalArt418NaturalLoss f
    | .totalDestructionOrIrretrievableLossArt418_1 =>
        if f.destructionCauseArt418_1 = .otherUnqualifyingCause ∨
           f.unusableAsExcisableGoods = some false then .exigibleUnqualifyingCauseOrStillUsableCheckArt419
        else if f.destructionCauseArt418_1 = .unknown ∨ f.unusableAsExcisableGoods = none then .needsEvidence
        else match f.proofSatisfactoryToCompetentAuthority with
          | some false => .exigibleProofNotSatisfactoryToAuthority
          | none => .needsEvidence
          | some true => .notExigibleTotalDestructionOrLossArt418_1

/-- Public evaluator for Fiscal Code Art. 418(1)-(5) and HG 1/2016 Title VIII pt. 140.
    Enforces Art. 414(1)/417(1) scope, transport in another MS than release, Art. 418(1)
    fortuitous/force-majeure/authorized-destruction + unusability as excisable goods, Art. 418(2)
    common partial-loss threshold (pinning 0% for Art. 354 manufactured tobacco per HG pt. 140(7)
    and Delegated Reg. (EU) 2022/1636) with separate fraud and irregularity suspicion gates,
    Art. 418(3) occurrence-MS vs detection-MS jurisdiction and authority satisfaction, and
    Art. 418(4) full or partial guarantee release for both Art. 414^8(1)(a) and Art. 417(4)(a). -/
def evalArt418TransitDestructionAndLoss (f : Art418LossFacts) : Art418LossResult :=
  let res : Art418LossResult :=
    if f.movementRegime = .otherOutsideArt418_419 ∨
       f.occurredDuringTransportInOtherMsThanRelease = some false then
      ⟨.outsideArt418Scope, .notApplicable, .outsideArt418GuaranteeScope, []⟩
    else if f.movementRegime = .unknown ∨ f.occurredDuringTransportInOtherMsThanRelease = none then
      ⟨.needsEvidence, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩
    else
      let status := evalArt418Loss f
      let guarantee := match status with
        | .notExigibleTotalDestructionOrLossArt418_1
        | .notExigibleNaturalPartialLossWithinThresholdArt418_2
        | .excessOnlyArt418_2 .. => resolveArt418GuaranteeRelease f
        | .needsEvidence | .invalidNegativeQuantityOrThreshold | .invalidZeroLossOrInconsistentExtent =>
            .undeterminedNeedsEvidence
        | _ => .noGuaranteeReleaseExciseExigible
      ⟨status, resolveArt418ProofAuthority f.lossLocationKnown, guarantee, []⟩
  { res with
    missingFacts :=
      if res.chargeabilityStatus == .needsEvidence then
        let prereqs := firstNonEmpty [
          if f.movementRegime == .unknown then [.inputFact "f_movement_regime" []] else [],
          missingIfNone (.inputFact "f_occurred_during_transport_in_other_ms_than_release" []) f.occurredDuringTransportInOtherMsThanRelease,
          if f.lossKind == .unknown then [.inputFact "f_loss_kind" []] else []
        ]
        if !prereqs.isEmpty then prereqs
        else if f.lossKind == .totalDestructionOrIrretrievableLossArt418_1 then
          firstNonEmpty [
            if f.destructionCauseArt418_1 == .unknown then [.inputFact "f_destruction_cause_art418_1" []] else [],
            missingIfNone (.inputFact "f_unusable_as_excisable_goods" []) f.unusableAsExcisableGoods ++
            missingIfNone (.inputFact "f_proof_satisfactory_to_competent_authority" []) f.proofSatisfactoryToCompetentAuthority
          ]
        else
          firstNonEmpty [
            missingIfNone (.inputFact "f_is_manufactured_tobacco_art354" []) f.isManufacturedTobaccoArt354,
            missingIfNone (.inputFact "f_common_partial_loss_threshold" []) f.commonPartialLossThreshold,
            missingIfNone (.inputFact "f_reasonable_grounds_to_suspect_fraud" []) f.reasonableGroundsToSuspectFraud ++
            missingIfNone (.inputFact "f_reasonable_grounds_to_suspect_irregularity" []) f.reasonableGroundsToSuspectIrregularity,
            missingIfNone (.inputFact "f_proof_satisfactory_to_competent_authority" []) f.proofSatisfactoryToCompetentAuthority
          ]
      else if res.chargeabilityStatus == .invalidNegativeQuantityOrThreshold ||
              res.chargeabilityStatus == .invalidZeroLossOrInconsistentExtent then []
      else if res.proofAuthority == .undeterminedNeedsEvidence then
        missingIfNone (.inputFact "f_loss_location_known" []) f.lossLocationKnown
      else if res.guaranteeReleaseStatus == .undeterminedNeedsEvidence then
        firstNonEmpty [
          if f.guaranteeScope == .unknown then [.inputFact "f_guarantee_scope" []] else [],
          if f.lossExtent == .unknown then [.inputFact "f_loss_extent" []] else [],
          missingIfNone (.inputFact "f_supporting_proof_presented_for_guarantee_release" []) f.supportingProofPresentedForGuaranteeRelease
        ]
      else [] }

/-! ## 6. Article 419 — Duty-Paid Movement Irregularities (Art. 419(1)-(6), HG pct. 141) -/

/-- Territorial attribution of an Art. 419 irregularity under Art. 419(1)-(2) (3-year window anchored at acquisition). -/
inductive Art419IrregularityLocation where
  | knownOccurrenceMs (ms : MemberStateId)
  | detectedUnknownOccurrence (detectedMs : MemberStateId) (laterIdentified : Option (Day × MemberStateId))
  | unknown
deriving DecidableEq, Repr

structure Art419IrregularityFacts where
  movementRegime : Art418MovementRegime
  occurredInOtherMsThanRelease : Option Bool
  coveredByArt418LossRelief : Option Bool
  movementEndedImproperlyOrSegmentUnclosed : Option Bool
  missingRegistrationArt414_1Or417_4_a : Option Bool
  nonComplianceArt415_1Esad : Option Bool
  acquiredDate : Core.Date
  location : Art419IrregularityLocation
  hasGuarantorArt414_8Or417_4 : Option Bool
  otherParticipantsInIrregularity : Option Bool
  exciseCollectedInIrregularityMs : Option Bool
  originRefundRequested : Option Bool
deriving DecidableEq, Repr

inductive Art419ResolutionStatus where
  | chargeableInKnownIrregularityMsArt419_1
  | chargeableInDetectionMsPresumedArt419_2
  | reallocatedToActualMsWithin3YearsOfAcquisitionArt419_2
  | actualPlaceConfirmedSameAsPresumedArt419_2
  | excludedCoveredByArt418LossReliefArt419_5
  | noIrregularityMovementCompletedProperlyArt419_5
  | outsideArt419ScopeOrSameReleaseMs
  | invalidDateChronology
  | deadlineOutsideWorkingCalendar
  | needsEvidence
deriving DecidableEq, Repr

inductive Art419ChargingJurisdiction where
  | actualIrregularityMs (ms : MemberStateId)
  | detectedMsPresumed (ms : MemberStateId)
  | noneNoChargeableIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art419DebtorLiability where
  | guarantorOnlyArt419_3
  | participatingPersonsOnlyArt419_3
  | jointAndSeveralGuarantorAndParticipantsArt419_3
  | jointAndSeveralIncludingUnregisteredPersonsArt419_3_6AndArt414s1_2
  | noneNoChargeableIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art419OriginRefundStatus where
  | refundOrRemitInReleaseMsOnRequestArt419_4
  | eligibleUponRequestAfterCollectionArt419_4
  | awaitingCollectionInIrregularityMsArt419_4
  | notApplicableNoChargeableIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

inductive Art419DestGuaranteeRelease where
  | noDestinationGuaranteeDeposited
  | releaseDestinationGuaranteeArt419_4
  | retainUntilIrregularityExciseCollectedArt419_4
  | notApplicableNoChargeableIrregularity
  | undeterminedNeedsEvidence
deriving DecidableEq, Repr

structure Art419IrregularityResult where
  status : Art419ResolutionStatus
  chargingJurisdiction : Art419ChargingJurisdiction
  debtorLiability : Art419DebtorLiability
  originRefundStatus : Art419OriginRefundStatus
  destinationGuaranteeRelease : Art419DestGuaranteeRelease
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def resolveArt419Debtors
    (missingReg : Bool)
    (hasGuar : Option Bool)
    (hasPart : Option Bool) : Art419DebtorLiability :=
  if missingReg then
    .jointAndSeveralIncludingUnregisteredPersonsArt419_3_6AndArt414s1_2
  else
    match hasGuar, hasPart with
    | some true, some true => .jointAndSeveralGuarantorAndParticipantsArt419_3
    | some true, some false => .guarantorOnlyArt419_3
    | some false, some true => .participatingPersonsOnlyArt419_3
    | _, _ => .undeterminedNeedsEvidence

private def resolveArt419OriginAndGuarantee (f : Art419IrregularityFacts) :
    Art419OriginRefundStatus × Art419DestGuaranteeRelease :=
  let refund := match f.exciseCollectedInIrregularityMs, f.originRefundRequested with
    | some false, _ => Art419OriginRefundStatus.awaitingCollectionInIrregularityMsArt419_4
    | some true, some true => .refundOrRemitInReleaseMsOnRequestArt419_4
    | some true, some false => .eligibleUponRequestAfterCollectionArt419_4
    | _, _ => .undeterminedNeedsEvidence
  let guarantee := match f.hasGuarantorArt414_8Or417_4, f.exciseCollectedInIrregularityMs with
    | some false, _ => Art419DestGuaranteeRelease.noDestinationGuaranteeDeposited
    | some true, some true => .releaseDestinationGuaranteeArt419_4
    | some true, some false => .retainUntilIrregularityExciseCollectedArt419_4
    | _, _ => .undeterminedNeedsEvidence
  (refund, guarantee)

private def unresolved419 (status : Art419ResolutionStatus) : Art419IrregularityResult :=
  ⟨status, .undeterminedNeedsEvidence, .undeterminedNeedsEvidence,
   .undeterminedNeedsEvidence, .undeterminedNeedsEvidence, []⟩

private def noArt419Charge (status : Art419ResolutionStatus) : Art419IrregularityResult :=
  ⟨status, .noneNoChargeableIrregularity, .noneNoChargeableIrregularity,
   .notApplicableNoChargeableIrregularity, .notApplicableNoChargeableIrregularity, []⟩

private def locateArt419Irregularity (f : Art419IrregularityFacts) : Art419IrregularityResult :=
  -- Art. 414^1(2) concerns certified commercial movements. Art. 417(4)(a) has its own registration duty.
  let unregistered := f.movementRegime == .commercialDutyPaidArt414_1 &&
    f.missingRegistrationArt414_1Or417_4_a == some true
  let debtors := resolveArt419Debtors unregistered f.hasGuarantorArt414_8Or417_4 f.otherParticipantsInIrregularity
  let (refund, guarantee) := resolveArt419OriginAndGuarantee f
  match f.location with
  | .unknown => unresolved419 .needsEvidence
  | .knownOccurrenceMs ms =>
      ⟨.chargeableInKnownIrregularityMsArt419_1, .actualIrregularityMs ms, debtors, refund, guarantee, []⟩
  | .detectedUnknownOccurrence detMs later =>
      let presumed : Art419IrregularityResult :=
        ⟨.chargeableInDetectionMsPresumedArt419_2, .detectedMsPresumed detMs, debtors, refund, guarantee, []⟩
      match later with
      | none => presumed
      | some (idDay, actualMs) =>
          if idDay < f.acquiredDate.serial then unresolved419 .invalidDateChronology
          else match withinExciseTerm f.acquiredDate 36 idDay with
            | none => unresolved419 .deadlineOutsideWorkingCalendar
            | some false => presumed
            | some true =>
                ⟨if actualMs == detMs then .actualPlaceConfirmedSameAsPresumedArt419_2
                 else .reallocatedToActualMsWithin3YearsOfAcquisitionArt419_2,
                 .actualIrregularityMs actualMs, debtors, refund, guarantee, []⟩

/-- Public evaluator for Fiscal Code Art. 419(1)-(6) and HG 1/2016 Title VIII pt. 141.
    Enforces Art. 414(1)/417(1) scope, territoriality in another MS than release, Art. 419(5)
    exclusion of Art. 418 losses & improper completion definition, Art. 419(6) deemed irregularities
    (missing registration or, for commercial movements, Art. 415(1) non-compliance), Art. 419(1)-(2) jurisdiction with 3-year
    window anchored at `acquiredDate`, Art. 419(3) joint and several debtor liability, and
    Art. 419(4) origin-state refund/remission on request + destination-state guarantee release. -/
def evalArt419DutyPaidIrregularity (f : Art419IrregularityFacts) : Art419IrregularityResult :=
  let res : Art419IrregularityResult :=
    if f.movementRegime = .otherOutsideArt418_419 ∨ f.occurredInOtherMsThanRelease = some false then
      noArt419Charge .outsideArt419ScopeOrSameReleaseMs
    else if f.movementRegime = .unknown ∨ f.occurredInOtherMsThanRelease = none ∨
            f.missingRegistrationArt414_1Or417_4_a = none then unresolved419 .needsEvidence
    else
      let commercial := f.movementRegime = .commercialDutyPaidArt414_1
      if f.missingRegistrationArt414_1Or417_4_a = some true ∨
         (commercial ∧ f.nonComplianceArt415_1Esad = some true) then locateArt419Irregularity f
      else if commercial ∧ f.nonComplianceArt415_1Esad = none then unresolved419 .needsEvidence
      else if f.coveredByArt418LossRelief = some true then
        noArt419Charge .excludedCoveredByArt418LossReliefArt419_5
      else if f.movementEndedImproperlyOrSegmentUnclosed = some false then
        noArt419Charge .noIrregularityMovementCompletedProperlyArt419_5
      else if f.coveredByArt418LossRelief = some false ∧
              f.movementEndedImproperlyOrSegmentUnclosed = some true then locateArt419Irregularity f
      else unresolved419 .needsEvidence
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        let prereqs := firstNonEmpty [
          if f.movementRegime == .unknown then [.inputFact "f_movement_regime" []] else [],
          missingIfNone (.inputFact "f_occurred_in_other_ms_than_release" []) f.occurredInOtherMsThanRelease,
          missingIfNone (.inputFact "f_missing_registration_art414_1_or417_4_a" []) f.missingRegistrationArt414_1Or417_4_a
        ]
        if !prereqs.isEmpty then prereqs
        else if f.missingRegistrationArt414_1Or417_4_a == some false then
          let commercial := f.movementRegime == .commercialDutyPaidArt414_1
          if commercial && f.nonComplianceArt415_1Esad.isNone then
            [.inputFact "f_non_compliance_art415_1_esad" []]
          else if !commercial || f.nonComplianceArt415_1Esad == some false then
            firstNonEmpty [
              missingIfNone (.inputFact "f_covered_by_art418_loss_relief" []) f.coveredByArt418LossRelief ++
              missingIfNone (.inputFact "f_movement_ended_improperly_or_segment_unclosed" []) f.movementEndedImproperlyOrSegmentUnclosed,
              if f.location == .unknown then [.inputFact "f_location" []] else []
            ]
          else if f.location == .unknown then [.inputFact "f_location" []] else []
        else if f.location == .unknown then [.inputFact "f_location" []] else []
      else if res.status == .invalidDateChronology || res.status == .deadlineOutsideWorkingCalendar then []
      else if res.debtorLiability == .undeterminedNeedsEvidence then
        let dm :=
          missingIfNone (.inputFact "f_has_guarantor_art414_8_or417_4" []) f.hasGuarantorArt414_8Or417_4 ++
          missingIfNone (.inputFact "f_other_participants_in_irregularity" []) f.otherParticipantsInIrregularity
        if !dm.isEmpty then dm
        else [.inputFact "f_has_guarantor_art414_8_or417_4" [], .inputFact "f_other_participants_in_irregularity" []]
      else if res.destinationGuaranteeRelease == .undeterminedNeedsEvidence && f.hasGuarantorArt414_8Or417_4.isNone then
        [.inputFact "f_has_guarantor_art414_8_or417_4" []]
      else if res.originRefundStatus == .undeterminedNeedsEvidence then
        firstNonEmpty [
          missingIfNone (.inputFact "f_excise_collected_in_irregularity_ms" []) f.exciseCollectedInIrregularityMs,
          missingIfNone (.inputFact "f_origin_refund_requested" []) f.originRefundRequested
        ]
      else [] }

/-! ## Kernel-Verified Universal Invariants & Concrete Examples -/

private theorem resolveArt412Irregularity_ne_metrology (f : Art412SuspensiveFacts) :
    (resolveArt412Irregularity f).status ≠ .excludedMetrologyToleranceArt412_9 := by
  have presumption (det : Option (MemberStateId × Day)) :
      (applyArt412_7LaterActual f det).status ≠ .excludedMetrologyToleranceArt412_9 := by
    cases det <;> simp [applyArt412_7LaterActual, unresolved412] <;> repeat' first | split | simp_all
  unfold resolveArt412Irregularity
  cases f.scenario <;> simp [unresolved412, presumption]
  cases art412ProofEffect f <;> simp [presumption]
  split <;> simp

/-- Universal invariant (Art. 412(9)): metrology tolerance exclusion NEVER applies if either
    measuring-instrument attribution or HG 711/2015 accuracy-class compliance is false. -/
theorem art412_metrology_exclusion_requires_both_conditions (f : Art412SuspensiveFacts)
    (hfail : f.attributableToMeasuringInstrumentTolerance = some false ∨
             f.withinHg711_2015AccuracyClass = some false) :
    (evalArt412SuspensiveIrregularity f).status ≠ .excludedMetrologyToleranceArt412_9 := by
  unfold evalArt412SuspensiveIrregularity
  cases f.eventQualification <;> simp [resolveArt412Irregularity_ne_metrology]
  rcases hfail with hf | hf <;>
    simp [hf, resolveArt412Irregularity_ne_metrology]

/-- Universal invariant (Art. 412(3)): whenever a known-place irregularity occurs in a Member State
    distinct from `dispatchMs`, Art. 412(3) ALWAYS requires informing the dispatch MS authority. -/
theorem art412_3_known_cross_border_irregularity_informs_dispatch_ms
    (f : Art412SuspensiveFacts) (irregMs : MemberStateId)
    (heq : f.eventQualification = .incompleteMovementWithArt340_1_aRelease)
    (hsc : f.scenario = .occurredAtKnownMemberState irregMs)
    (hne : irregMs ≠ f.dispatchMs) :
    evalArt412SuspensiveIrregularity f =
      ⟨.chargeableInKnownIrregularityMsArt412_1, .memberState irregMs,
       .irregularityOccurrenceTimeArt412_1, .informDispatchMsAuthorityArt412_3,
       .notApplicableNoReallocation, []⟩ := by
  unfold evalArt412SuspensiveIrregularity
  have hb : (irregMs != f.dispatchMs) = true := bne_iff_ne.mpr hne
  simp [heq, hsc, resolveArt412Irregularity, dispatchNotice, hb]

/-- Universal invariant (Art. 413(3)-(4)): exceeding the 800-cigarette or 60 L sparkling-wine cap
    NEVER qualifies for acquisition-state-only personal use under Art. 413(1). -/
theorem art413_exceeding_limits_never_personal_only (f : Art413PersonalFacts)
    (hex : f.cigarettes > 800 ∨ f.sparklingWineMl > 60000 ∨ f.totalWineMl > 90000) :
    (evalArt413PrivateIndividualExcise f).status ≠ .exciseDueInAcquisitionMsOnlyArt413_1 := by
  have hnot : withinArt413_3IndicativeLimits f = false := by
    unfold withinArt413_3IndicativeLimits
    rcases hex with h | h | h <;> simp [Nat.not_le.mpr h]
  unfold evalArt413PrivateIndividualExcise
  simp only [hnot, Bool.not_false, ↓reduceIte]
  repeat' first | split | simp

/-- Universal invariant (Art. 413(5)): atypical energy transport by or on behalf of an individual
    of energy products released in another MS ALWAYS triggers Romanian excise under Art. 413(5). -/
theorem art413_5_atypical_energy_always_chargeable_in_ro (f : Art413PersonalFacts)
    (hw : f.sparklingWineMl ≤ f.totalWineMl)
    (hp : f.isPhysicalPerson = some true)
    (ha : f.acquiredDutyPaidInOtherEuMs = some true)
    (hm : f.energyTransportMode = .motorFuelInOtherContainerByOrOnBehalfOfIndividual ∨
          f.energyTransportMode = .liquidHeatingFuelInOtherContainerByOrOnBehalfOfIndividual) :
    evalArt413PrivateIndividualExcise f =
      ⟨.atypicalEnergyChargeableInRomaniaArt413_5, .notApplicableAtypicalEnergyOrOutsideScope, []⟩ := by
  unfold evalArt413PrivateIndividualExcise
  have hnw : ¬(f.sparklingWineMl > f.totalWineMl) := Nat.not_lt.mpr hw
  rcases hm with hm | hm <;> simp [hnw, hp, ha, hm]

/-- Universal invariant (Art. 414^1(3)): goods held on board a cross-border vessel/aircraft and NOT
    available for sale are ALWAYS exempt; goods available for sale are NEVER exempt under Art. 414^1(3). -/
theorem art414_1_3_onboard_exemption_boundary (f : Art414MovementFacts) :
    (f.onboardStatus = .onboardCrossBorderVesselOrAircraftNotAvailableForSale →
      (evalArt414DutyPaidMovement f).status = .exemptOnboardNotAvailableForSaleArt414_1_3) ∧
    (f.onboardStatus = .onboardCrossBorderVesselOrAircraftAvailableForSale →
      (evalArt414DutyPaidMovement f).status ≠ .exemptOnboardNotAvailableForSaleArt414_1_3) := by
  constructor
  · intro h
    unfold evalArt414DutyPaidMovement
    simp [h]
  · intro h
    have started (day : Option Day) :
        (resolveArt414Started f day).status ≠ .exemptOnboardNotAvailableForSaleArt414_1_3 := by
      unfold resolveArt414Started
      repeat' first | split | simp
    simp only [evalArt414DutyPaidMovement, h]
    repeat' first | apply started | split | simp

/-- Universal invariant (Art. 418(2) & HG 1/2016 pt. 140(7) / Reg. (EU) 2022/1636):
    any positive natural partial loss of Art. 354 manufactured tobacco exceeds the 0% common threshold
    and NEVER receives Art. 418(2) non-exigibility relief. -/
theorem art418_2_manufactured_tobacco_zero_percent_threshold (f : Art418LossFacts)
    (hk : f.lossKind = .naturalPartialLossArt418_2)
    (ht : f.isManufacturedTobaccoArt354 = some true)
    (hpos : f.lossQuantity > 0) :
    (evalArt418TransitDestructionAndLoss f).chargeabilityStatus ≠
      .notExigibleNaturalPartialLossWithinThresholdArt418_2 := by
  have hn : f.lossQuantity ≠ 0 := fun h => by rw [h] at hpos; exact Rat.lt_irrefl hpos
  simp [evalArt418TransitDestructionAndLoss, evalArt418Loss, hk, evalArt418NaturalLoss, ht, hn]
  repeat' first | split | simp

/-- Universal invariant (Art. 418(2)): reasonable grounds to suspect EITHER fraud OR irregularity
    ALWAYS blocks Art. 418(2) natural partial-loss relief. -/
theorem art418_2_fraud_or_irregularity_suspicion_blocks_relief (f : Art418LossFacts)
    (hk : f.lossKind = .naturalPartialLossArt418_2)
    (hsusp : f.reasonableGroundsToSuspectFraud = some true ∨
             f.reasonableGroundsToSuspectIrregularity = some true) :
    (evalArt418TransitDestructionAndLoss f).chargeabilityStatus ≠
      .notExigibleNaturalPartialLossWithinThresholdArt418_2 := by
  simp [evalArt418TransitDestructionAndLoss, evalArt418Loss, hk, evalArt418NaturalLoss, hsusp]
  repeat' first | split | simp

/-- All in-scope destruction and loss claims require a positive measured quantity. -/
theorem art418_negative_quantity_invalid (f : Art418LossFacts) (h : f.lossQuantity < 0) :
    evalArt418Loss f = .invalidNegativeQuantityOrThreshold := by
  simp [evalArt418Loss, h]

/-- A natural partial loss never releases a guarantee for the entire movement. -/
theorem art418_partial_loss_never_releases_full_guarantee (f : Art418LossFacts)
    (hk : f.lossKind = .naturalPartialLossArt418_2) :
    (evalArt418TransitDestructionAndLoss f).guaranteeReleaseStatus ≠ .releaseFullGuaranteeArt418_4 := by
  by_cases h : f.lossExtent = .totalMovementLost
  · simp [evalArt418TransitDestructionAndLoss, evalArt418Loss, hk, h]
    repeat' first | split | simp_all
  · have noFull : resolveArt418GuaranteeRelease f ≠ .releaseFullGuaranteeArt418_4 := by
      unfold resolveArt418GuaranteeRelease
      repeat' first | split | simp_all
    unfold evalArt418TransitDestructionAndLoss
    dsimp only
    repeat' first | split | simp [noFull]

/-- Universal invariant (Art. 419(4)): origin-state refund/remission and destination-state guarantee
    release NEVER grant when `exciseCollectedInIrregularityMs = some false`. -/
theorem art419_4_refund_and_guarantee_require_collection (f : Art419IrregularityFacts)
    (hnc : f.exciseCollectedInIrregularityMs = some false) :
    (evalArt419DutyPaidIrregularity f).originRefundStatus ≠ .refundOrRemitInReleaseMsOnRequestArt419_4 ∧
    (evalArt419DutyPaidIrregularity f).destinationGuaranteeRelease ≠ .releaseDestinationGuaranteeArt419_4 := by
  have located :
      (locateArt419Irregularity f).originRefundStatus ≠ .refundOrRemitInReleaseMsOnRequestArt419_4 ∧
      (locateArt419Irregularity f).destinationGuaranteeRelease ≠ .releaseDestinationGuaranteeArt419_4 := by
    simp [locateArt419Irregularity, resolveArt419OriginAndGuarantee, hnc, unresolved419]
    repeat' first | contradiction | split | simp
  unfold evalArt419DutyPaidIrregularity
  repeat' first | exact located | split | simp [noArt419Charge, unresolved419]

private def testDateJan10 : Core.Date := ⟨2026, 1, 10⟩
private def testDateJun01 : Core.Date := ⟨2026, 6, 1⟩

/-- A non-working end date extends each term through the next Romanian working day. -/
theorem art412_419_calendar_examples :
    withinExciseTerm testDateJan10 4 (ymd 2026 5 11) = some true ∧
    withinExciseTerm testDateJan10 4 (ymd 2026 5 12) = some false ∧
    withinExciseTerm ⟨2026, 6, 4⟩ 1 (ymd 2026 7 6) = some true ∧
    withinExciseTerm ⟨2026, 1, 13⟩ 36 (ymd 2029 1 15) = some true ∧
    withinExciseTerm ⟨2026, 1, 24⟩ 36 (ymd 2029 1 25) = some true ∧
    withinExciseTerm ⟨2026, 1, 24⟩ 36 (ymd 2029 1 26) = some false := by
  decide +kernel

/-- Kernel-verified concrete examples covering all six public evaluators across Arts. 412, 413, 414, 414^1, 418, and 419. -/
theorem art412_419_examples :
    -- 1. Art. 412(4)+(6): Unaware guarantor proves actual MS within 1 month of notice -> reallocates to actual MS & informs dispatch
    (evalArt412SuspensiveIrregularity
      ⟨testDateJan10, 40, .incompleteMovementWithArt340_1_aRelease, none, none,
       .nonArrivalNoIrregularityDetectedInTransit,
       .guarantorProofOfActualPlace testDateJun01 (ymd 2026 6 20) 276 (some true) (some true),
       none, none⟩).status = .reallocatedToActualMsViaGuarantorProofArt412_6 ∧
    -- 2. Art. 412(7): Later actual MS identified within 3 years of departure with collection proof -> refund/remission
    (evalArt412SuspensiveIrregularity
      ⟨testDateJan10, 40, .incompleteMovementWithArt340_1_aRelease, none, none,
       .detectedAtUnknownOccurrencePlace 348 (ymd 2026 1 15),
       .noneSubmitted, some (ymd 2027 5 1, 276), some true⟩).refundRemissionStatus =
      .refundOrRemitInPriorChargingMsArt412_7 ∧
    -- 3. Art. 413(1)+(3): Personal occasional carry within all 9 limits -> acquisition MS only
    (evalArt413PrivateIndividualExcise
      ⟨some true, some true, some true, .notEnergyProducts, .occasionalNotRepetitiveOrSystematic,
       some true, some true, 800, 400, 200, 1000, 10000, 20000, 90000, 60000, 110000⟩).status =
      .exciseDueInAcquisitionMsOnlyArt413_1 ∧
    -- 4. Art. 414(1)-(6): Compliant certified movement received at pre-notified RO location -> chargeable at receipt day
    (evalArt414DutyPaidMovement
      ⟨.notOnboardVesselOrAircraft, some true, 642, .nonIndividualRecipientCommercialArt414_2,
       .leftCertifiedConsignorPremises (ymd 2026 4 1),
       .receivedAtPreNotifiedDestinationLocation (ymd 2026 4 5),
       some true, some true, some false, some true, some false⟩) =
      ⟨.chargeableCertifiedConsigneeAtDestinationArt414_1_414s1_1,
       .certifiedConsigneeArt414s1_1,
       .destinationReceiptDateArt414_5_6 642 (ymd 2026 4 5), []⟩ ∧
    -- 5. Art. 414(7) + HG pct. 122: RO duty-paid delivered to other EU MS with all proofs & request -> 30-day CPF 168 refund
    (evalArt414Para7OriginRefund
      ⟨some true, some true, some true, some true, .markedWithCustomsRemovalMinutesPt122_4,
       some true, some true, some true, some true, some true⟩).status = .eligibleFor30DayRefundDecisionCpf168 ∧
    -- 6. Art. 418(1)+(3)+(4): Total destruction by force majeure in other MS, location unknown, proof satisfactory -> detection MS authority & full guarantee release
    evalArt418TransitDestructionAndLoss
      ⟨.commercialDutyPaidArt414_1, some true, .totalDestructionOrIrretrievableLossArt418_1,
       .fortuitousEventOrForceMajeure, some true, none, 100, none, none, none,
       some false, some true, .art414_8_1_aCommercialGuarantee, .totalMovementLost, some true⟩ =
      ⟨.notExigibleTotalDestructionOrLossArt418_1,
       .detectionMsCompetentAuthorityLocationUnknownArt418_3,
       .releaseFullGuaranteeArt418_4, []⟩ ∧
    -- 7. Art. 419(2)+(3)+(4): Detected in 348, actual MS 276 found within 3 years of acquisition, collected & requested -> reallocated, joint liability, origin refund & dest guarantee release
    evalArt419DutyPaidIrregularity
      ⟨.commercialDutyPaidArt414_1, some true, some false, some true, some false, some false,
       testDateJan10, .detectedUnknownOccurrence 348 (some (ymd 2028 1 10, 276)),
       some true, some true, some true, some true⟩ =
      ⟨.reallocatedToActualMsWithin3YearsOfAcquisitionArt419_2,
       .actualIrregularityMs 276,
       .jointAndSeveralGuarantorAndParticipantsArt419_3,
       .refundOrRemitInReleaseMsOnRequestArt419_4,
       .releaseDestinationGuaranteeArt419_4, []⟩ := by
  decide +kernel

theorem art412_419_missing_facts_checks :
    (evalArt412SuspensiveIrregularity
      ⟨testDateJan10, 40, .incompleteMovementWithArt340_1_aRelease, none, none,
       .detectedAtUnknownOccurrencePlace 348 (ymd 2026 1 15),
       .noneSubmitted, some (ymd 2027 5 1, 276), none⟩).missingFacts =
      [.inputFact "f_collection_proof_in_actual_ms" []] ∧
    (evalArt413PrivateIndividualExcise
      ⟨some true, some true, some true, .notEnergyProducts, .unknownNeedsAvrAnafOrderCriteria,
       none, none, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).missingFacts =
      [.inputFact "f_occasional_status" []] ∧
    (evalArt419DutyPaidIrregularity
      ⟨.commercialDutyPaidArt414_1, some true, some false, some true, some false, some false,
       testDateJan10, .knownOccurrenceMs 276, some false, some false, some true, some true⟩).missingFacts =
      [.inputFact "f_has_guarantor_art414_8_or417_4" [],
       .inputFact "f_other_participants_in_irregularity" []] := by
  decide +kernel

end RoFiscal.Articles.Art412_419
