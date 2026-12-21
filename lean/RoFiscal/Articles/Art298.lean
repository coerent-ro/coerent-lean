-- ABOUTME: Formalization of Romanian Fiscal Code Art. 298(1)-(4) and HG 1/2016 Titlul VII pct. 68 vehicle VAT rules.
-- ABOUTME: Covers Art. 298(2) thresholds, multi-ground Art. 298(3) & HG 68(5)-(7) checks, Art. 298(4) cash-VAT history, Art. 282(6), and CPF 75 deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Articles.Art297_306
import RoFiscal.Articles.Art300
import RoFiscal.Procedure.CpfBridge
import RoFiscal.OtherActs.VatDirectiveBridge

namespace RoFiscal.Articles.TitleVII

open RoFiscal.Core
open RoFiscal.OtherActs.VatDirectiveBridge

def fkArt298ExclusiveUse       : FactKey := .transitionalAct 29803
def fkArt298AgentSingleVehicle : FactKey := .transitionalAct 29804
def fkArt299InvoiceDoc         : FactKey := .transitionalAct 29901

/-- Art. 297(2)-(3) buyer input-VAT deduction deferral & AIC/import/reverse-charge carve-outs. -/
inductive AcquisitionKind where
  | standardDomestic
  | ica
  | importOfGoods
  | reverseChargeArt307Or331
deriving DecidableEq, Repr

def isBuyerDeductionDeferredUntilPayment
    (supplierCashAccountingApplies buyerUsesCashAccounting : Bool)
    (acqKind : AcquisitionKind) : Bool :=
  match acqKind with
  | .ica | .importOfGoods | .reverseChargeArt307Or331 => false
  | .standardDomestic => supplierCashAccountingApplies || buyerUsesCashAccounting

inductive InputAllocation where
  | taxableOrZeroRated
  | exemptNoDeductArt292
  | mixedUseProRata
  | nonDeductAlcoholTobacco
  | passThroughDisbursement
deriving DecidableEq, Repr

inductive VehicleException where
  | none
  | emergencySecurityCourier
  | salesPurchasingAgent
  | paidPassengerTaxi
  | paidServiceDrivingSchool
  | rentalOrLeasing
  | goodsForResale
deriving DecidableEq, Repr

structure VehicleVatFacts where
  vehicleId : Nat
  inputVatBani : Bani
  maxAuthorizedMassKg : Nat
  seatCountInclDriver : Nat
  exception : VehicleException
  exclusiveBusinessUse : Option Bool
  /-- `Art. 299(1)(a)` formal invoice held (`none` blocks `.missing [fkArt299InvoiceDoc]` — G09!). -/
  documentHeldArt299 : Option Bool := none
  /-- `Art. 297(4)`: wholly exempt activity => `0` before `Art. 298`! -/
  isExemptNoDeductActivity : Bool
  /-- `HG Titlul VII pct. 68(4)` & `Art. 300`: general deduction entitlement / pro-rata percentage (`0..100`)
      applied BEFORE the 50% cap (`none` blocks `.missing [fkArt300ProRataEntitlement]` — G09!). -/
  proRataPct : Option Nat := none
  /-- `Art. 298(3)(b)` & `HG Titlul VII pct. 68(6)(b)-(c)` (`G10`): whether the same sales/purchasing agent
      already holds another concurrently exempt vehicle under `(3)(b)` (`none` blocks on `.salesPurchasingAgent`
      unless exclusive business use is proven; `some true` caps the second car at 50% when mixed-use!). -/
  agentAlreadyHasExemptVehicle : Option Bool := none
deriving DecidableEq, Repr

/-- Whether `f` is determinately exempt from the `Art. 298(1)` 50% cap:
    - `> 3,500 kg` or `> 9` seats: outside `Art. 298(1)` (`HG VII pct. 68(1)`);
    - `.emergencySecurityCourier` (`Art. 298(3)(a)`): requires EXCLUSIVE business use (`some true` — B5!);
    - `.salesPurchasingAgent` (`Art. 298(3)(b)`): at most ONE vehicle per agent (`agentAlreadyHasExemptVehicle == some false` — G10!);
    - `(3)(c)-(f)`: private-use tolerance covers `(c)-(f)` per `HG VII pct. 68(5)`. -/
def isVehicleExemptFrom50PctCap (f : VehicleVatFacts) : Bool :=
  decide (3500 < f.maxAuthorizedMassKg) ||
  decide (9 < f.seatCountInclDriver) ||
  match f.exception with
  | .none => false
  | .emergencySecurityCourier => f.exclusiveBusinessUse == some true
  | .salesPurchasingAgent => f.agentAlreadyHasExemptVehicle == some false
  | .paidPassengerTaxi | .paidServiceDrivingSchool | .rentalOrLeasing | .goodsForResale => true

/-- Gold `Art. 298(1)-(4)` + `Art. 299(1)` + `Art. 300` + `HG Titlul VII pct. 68(4)-(6)` vehicle input VAT evaluator:
    - Blocks on missing `documentHeldArt299` or missing `proRataPct` (G09);
    - Applies general deduction entitlement / `Art. 300` pro-rata FIRST, then the `Art. 298` 50% limitation;
    - Enforces exclusive business use on `.emergencySecurityCourier` (`Art. 298(3)(a)` — B5: mixed use -> 50%, `none` blocks);
    - Enforces the 1-vehicle-per-agent limit on `.salesPurchasingAgent` (`Art. 298(3)(b)`, `HG VII pct. 68(6)(b)-(c)` — G10). -/
def evalVehicleInputVat (d : Day) (f : VehicleVatFacts) : Verdict Rat :=
  if d < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else match f.documentHeldArt299 with
    | none => .blocked (.missing [fkArt299InvoiceDoc])
    | some false => .value 0
    | some true =>
        if f.isExemptNoDeductActivity then .value 0
        else match f.proRataPct with
          | none => .blocked (.missing [fkArt300ProRataEntitlement])
          | some pct =>
              if 100 < pct then .blocked (.outOfScope BlockId.invalidProRataPct)
              else if f.inputVatBani == 0 || pct == 0 then .value 0
              else
                let full : Rat := (f.inputVatBani : Rat) * (pct : Rat) / 100
                let half : Rat := full / 2
                let applyOrdinaryArt298 : Verdict Rat :=
                  match f.exclusiveBusinessUse with
                  | some true => .value full
                  | some false => .value half
                  | none => Verdict.collapse (.ask (.exclusiveBusinessUse f.vehicleId) (.value full) (.value half))
                if decide (3500 < f.maxAuthorizedMassKg) || decide (9 < f.seatCountInclDriver) then
                  .value full
                else match f.exception with
                  | .emergencySecurityCourier =>
                      -- B5 (`Art. 298(3)(a)`, `HG VII pct. 68(4)-(6)`): exclusive business use is mandatory!
                      match f.exclusiveBusinessUse with
                      | some true => .value full
                      | some false => .value half
                      | none => .blocked (.missing [fkArt298ExclusiveUse])
                  | .salesPurchasingAgent =>
                      -- G10 (`Art. 298(3)(b)`, `HG VII pct. 68(6)(b)-(c)`): at most 1 exempt vehicle per agent!
                      if f.exclusiveBusinessUse == some true then .value full
                      else match f.agentAlreadyHasExemptVehicle with
                        | some false => .value full
                        | some true => applyOrdinaryArt298
                        | none => .blocked (.missing [fkArt298AgentSingleVehicle])
                  | .paidPassengerTaxi | .paidServiceDrivingSchool | .rentalOrLeasing | .goodsForResale =>
                      .value full
                  | .none => applyOrdinaryArt298

/-- Add a constant `Rat` to a `Verdict Rat` (structurally recursive for fast kernel reduction). -/
def addRatToVerdict (x : Rat) : Verdict Rat → Verdict Rat
  | .blocked b => .blocked b
  | .value y => .value (x + y)
  | .ask q a b => Verdict.collapse (.ask q (addRatToVerdict x a) (addRatToVerdict x b))

/-- Add two `Verdict Rat` outcomes cleanly (structurally recursive; short-circuits `.blocked`, preserves `.ask`). -/
def addVerdictRat : Verdict Rat → Verdict Rat → Verdict Rat
  | .blocked b, _ => .blocked b
  | .value x, v => addRatToVerdict x v
  | .ask q a b, v => Verdict.collapse (.ask q (addVerdictRat a v) (addVerdictRat b v))

/-- Whether a vehicle actually needs the `Art. 298(3)(b)` single-car mixed-use sales/purchasing agent slot (`G10`):
    cars already outside `Art. 298(1)` (`> 3,500 kg` or `> 9` seats), cars with proven exclusive business use
    (`exclusiveBusinessUse = some true`), wholly non-deductible / zero-entitlement cars (`documentHeldArt299 ≠ some true`,
    exempt activity, `proRataPct` not in `1..100`, or `inputVatBani = 0`) do NOT consume an agent's single `(3)(b)` mixed-use slot! -/
def isVehicleNeedsAgent3bSlot (vf : VehicleVatFacts) : Bool :=
  vf.exception == .salesPurchasingAgent &&
  !(3500 < vf.maxAuthorizedMassKg) &&
  !(9 < vf.seatCountInclDriver) &&
  vf.exclusiveBusinessUse != some true &&
  vf.documentHeldArt299 == some true &&
  !vf.isExemptNoDeductActivity &&
  vf.inputVatBani != 0 &&
  match vf.proRataPct with
  | some pct => decide (0 < pct && pct ≤ 100)
  | none => false

private def vehicleFullDeductibleVat (vf : VehicleVatFacts) : Rat :=
  match vf.proRataPct with
  | some pct => (vf.inputVatBani : Rat) * (pct : Rat) / 100
  | none => 0

private def insertSortedUniqueNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedUniqueNat x ys

private def distinctVehicleIds (cars : List VehicleVatFacts) : List Nat :=
  cars.foldl (fun acc v => insertSortedUniqueNat v.vehicleId acc) []

/-- Resolve a single agent's `Art. 298(3)(b)` slot-relevant mixed-use vehicles (`exclusiveBusinessUse = some false`),
    grouping rows by **distinct `vehicleId`** so multiple invoices (e.g. purchase + fuel/repair) for the SAME
    vehicle share ONE `(3)(b)` slot rather than being miscounted as separate cars, and guaranteeing 100%
    permutation invariance (`G10`):
    - Within one `vehicleId`, combining `agentAlreadyHasExemptVehicle = some false` and `some true` conflicts;
    - At most one distinct `vehicleId` may explicitly hold `some false` (≥ 2 distinct `vehicleId`s conflict);
    - Distinct `vehicleId`s marked `some true` always take `50%`;
    - Remaining unspecified (`none`) distinct `vehicleId`s compete for the single remaining `(3)(b)` slot:
      - If 0 or 1 distinct `vehicleId` (or slot already taken): deterministic;
      - If ≥ 2 distinct `vehicleId`s compete: if all have identical summed deductible VAT, return that `.value`,
        otherwise block `.missing [fkArt298AgentSingleVehicle]` symmetrically in every input order! -/
private def evalAgentMixedSlotCars (cars : List VehicleVatFacts) : Verdict Rat :=
  let sumFull (xs : List VehicleVatFacts) : Rat :=
    xs.foldl (fun acc v => acc + vehicleFullDeductibleVat v) 0
  let vids := distinctVehicleIds cars
  let groups : List (Nat × List VehicleVatFacts) :=
    vids.map (fun vid => (vid, cars.filter (fun v => v.vehicleId == vid)))
  let hasInternalConflict : Bool :=
    groups.any (fun (_, rows) =>
      rows.any (fun v => v.agentAlreadyHasExemptVehicle == some false) &&
      rows.any (fun v => v.agentAlreadyHasExemptVehicle == some true))
  if hasInternalConflict then
    .blocked (.conflict 2983 2983)
  else
    let claimed := groups.filter (fun (_, rows) =>
      rows.any (fun v => v.agentAlreadyHasExemptVehicle == some false))
    let capped := groups.filter (fun (_, rows) =>
      rows.any (fun v => v.agentAlreadyHasExemptVehicle == some true))
    let unspec := groups.filter (fun (_, rows) =>
      rows.all (fun v => v.agentAlreadyHasExemptVehicle.isNone))
    let sumGroupFull (gs : List (Nat × List VehicleVatFacts)) : Rat :=
      gs.foldl (fun acc (_, rows) => acc + sumFull rows) 0
    let sumGroupHalf (gs : List (Nat × List VehicleVatFacts)) : Rat :=
      gs.foldl (fun acc (_, rows) => acc + sumFull rows / 2) 0
    if 1 < claimed.length then
      .blocked (.conflict 2983 2983)
    else if claimed.length == 1 then
      .value (sumGroupFull claimed + sumGroupHalf capped + sumGroupHalf unspec)
    else
      let baseCapped := sumGroupHalf capped
      match unspec with
      | [] => .value baseCapped
      | [(_, rows)] => .value (baseCapped + sumFull rows)
      | (_, rows0) :: rest =>
          let f0 := sumFull rows0
          if rest.all (fun (_, rows) => sumFull rows == f0) then
            .value (baseCapped + f0 + sumGroupHalf rest)
          else
            .blocked (.missing [fkArt298AgentSingleVehicle])

private def optBoolRank : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def optNatRank : Option Nat → Nat × Nat
  | none => (0, 0)
  | some n => (1, n)

private def vehicleExceptionRank : VehicleException → Nat
  | .none => 0
  | .emergencySecurityCourier => 1
  | .salesPurchasingAgent => 2
  | .paidPassengerTaxi => 3
  | .paidServiceDrivingSchool => 4
  | .rentalOrLeasing => 5
  | .goodsForResale => 6

private def vehicleCanonKey (v : VehicleVatFacts) : List Nat :=
  let (prTag, prVal) := optNatRank v.proRataPct
  [v.vehicleId,
   if v.inputVatBani < 0 then 0 else 1,
   v.inputVatBani.natAbs,
   v.maxAuthorizedMassKg,
   v.seatCountInclDriver,
   vehicleExceptionRank v.exception,
   optBoolRank v.documentHeldArt299,
   prTag, prVal,
   optBoolRank v.exclusiveBusinessUse,
   optBoolRank v.agentAlreadyHasExemptVehicle,
   if v.isExemptNoDeductActivity then 1 else 0]

private def natListLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x < y then true
      else if x == y then natListLt xs ys
      else false

private def insertSortedVehicle (v : VehicleVatFacts) : List VehicleVatFacts → List VehicleVatFacts
  | [] => [v]
  | w :: ws =>
      if natListLt (vehicleCanonKey v) (vehicleCanonKey w) then v :: w :: ws
      else w :: insertSortedVehicle v ws

private def sortVehiclesCanon (vs : List VehicleVatFacts) : List VehicleVatFacts :=
  vs.foldl (fun acc v => insertSortedVehicle v acc) []

/-- Summarizes resolved `(claimed, capped, unspecified)` vehicle-ID buckets within one known agent's
    mixed-use slot cars (carrying summed full deductible VAT per unspecified vehicle), resolving all
    invoices for each `vehicleId` together before any fleet check. -/
private def summarizeAgentMixedSlotCars (cars : List VehicleVatFacts) :
    List Nat × List Nat × List (Nat × Rat) :=
  let vids := distinctVehicleIds cars
  vids.foldl (fun (cl, cp, un) vid =>
    let rows := cars.filter (fun v => v.vehicleId == vid)
    if rows.any (fun v => v.agentAlreadyHasExemptVehicle == some false) then
      (insertSortedUniqueNat vid cl, cp, un)
    else if rows.any (fun v => v.agentAlreadyHasExemptVehicle == some true) then
      (cl, insertSortedUniqueNat vid cp, un)
    else
      let tot := rows.foldl (fun acc v => acc + vehicleFullDeductibleVat v) 0
      (cl, cp, un ++ [(vid, tot)])) ([], [], [])

private def insertSortedUniqueRat (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x < y then x :: y :: ys
      else y :: insertSortedUniqueRat x ys

private def subsetSumsUpTo (base maxTarget : Rat) (ws : List Rat) : List Rat :=
  ws.foldl (fun acc w =>
    acc.foldl (fun acc2 s =>
      let s' := s + w
      if s' ≤ maxTarget then insertSortedUniqueRat s' acc2 else acc2) acc) [base]

private def cappableSubsets : List Nat → List (List Nat)
  | [] => [[]]
  | v :: vs =>
      let rest := cappableSubsets vs
      rest ++ rest.map (fun s => v :: s)

private def lookupCapCount (vid : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, c) :: rest => if v == vid then c else lookupCapCount vid rest

private def decCapCount (vid : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (v, c) :: rest => if v == vid then (v, c - 1) :: rest else (v, c) :: decCapCount vid rest

private def lookupNonePool (vid : Nat) : List (Nat × List Rat) → List Rat
  | [] => []
  | (v, ws) :: rest => if v == vid then ws else lookupNonePool vid rest

private def setNonePool (vid : Nat) (ws : List Rat) : List (Nat × List Rat) → List (Nat × List Rat)
  | [] => [(vid, ws)]
  | (v, cur) :: rest => if v == vid then (v, ws) :: rest else (v, cur) :: setNonePool vid ws rest

private def insertSortedRat (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedRat x ys

private def insertUniqueRatList (xs : List Rat) : List (List Rat) → List (List Rat)
  | [] => [xs]
  | y :: ys => if xs == y then y :: ys else y :: insertUniqueRatList xs ys

/-- Returns deduplicated remaining weight pools after choosing a subset of `ws` summing to `target`. -/
private def subsetsSummingTo : List Rat → Rat → List (List Rat)
  | ws, target =>
      if target == 0 then [ws]
      else if target < 0 then []
      else
        match ws with
        | [] => []
        | w :: rest =>
            let taking := if w ≤ target then subsetsSummingTo rest (target - w) else []
            let skipping := (subsetsSummingTo rest target).map (fun r => insertSortedRat w r)
            skipping.foldl (fun acc r => insertUniqueRatList r acc) taking

private def consumeForVehicles :
    List (Nat × Rat) → Rat → List (Nat × List Rat) → List (List (Nat × List Rat))
  | [], _, pool => [pool]
  | (vid, base) :: rest, target, pool =>
      let need := target - base
      let nextPools : List (List (Nat × List Rat)) :=
        if need == 0 then [pool]
        else
          let ws := lookupNonePool vid pool
          (subsetsSummingTo ws need).map (fun rem => setNonePool vid rem pool)
      nextPools.foldl (fun acc np => acc ++ consumeForVehicles rest target np) []

private def commonEqualizableTargets (kGroup : List (Nat × Rat)) (nonePool : List (Nat × List Rat)) :
    List Rat :=
  match kGroup with
  | [] => []
  | (v0, b0) :: rest =>
      let sumList (xs : List Rat) : Rat := xs.foldl (· + ·) 0
      let minT := rest.foldl (fun m (_, b) => if m < b then b else m) b0
      let maxT0 := b0 + sumList (lookupNonePool v0 nonePool)
      let maxT := rest.foldl (fun m (v, b) =>
        let cap := b + sumList (lookupNonePool v nonePool)
        if cap < m then cap else m) maxT0
      if maxT < minT then []
      else
        let ach0 := (subsetSumsUpTo b0 maxT (lookupNonePool v0 nonePool)).filter (fun s => minT ≤ s)
        rest.foldl (fun common (v, b) =>
          if common.isEmpty then []
          else
            let ach := (subsetSumsUpTo b maxT (lookupNonePool v nonePool)).filter (fun s => minT ≤ s)
            common.filter (fun s => ach.contains s)) ach0

/-- Exact decision procedure for Theorem 2: assuming no completion creates a conflict, returns `true`
    iff there exist pairwise-disjoint subsets of unassigned rows resolving every currently-missing
    known agent in `missingAgents` simultaneously to `.value`. -/
private def canResolveMissingAgents :
    List (List (Nat × Rat)) → Nat → List (Nat × Nat) → List (Nat × List Rat) → Bool
  | [], _, _, _ => true
  | un0 :: rest, claimCount, capCounts, nonePool =>
      if rest.length + 1 ≤ claimCount then
        true
      else
        let viaClaim :=
          if 0 < claimCount then
            canResolveMissingAgents rest (claimCount - 1) capCounts nonePool
          else false
        if viaClaim then true
        else
          let cappable := un0.filterMap (fun (v, _) =>
            if 0 < lookupCapCount v capCounts then some v else none)
          (cappableSubsets cappable).any (fun cappedSet =>
            let newCaps := cappedSet.foldl (fun acc v => decCapCount v acc) capCounts
            let kGroup := un0.filter (fun (v, _) => !cappedSet.contains v)
            if kGroup.length ≤ 1 then
              canResolveMissingAgents rest claimCount newCaps nonePool
            else
              let targets := commonEqualizableTargets kGroup nonePool
              if targets.isEmpty then false
              else if rest.isEmpty then true
              else
                targets.any (fun t =>
                  (consumeForVehicles kGroup t nonePool).any (fun nextPool =>
                    canResolveMissingAgents rest claimCount newCaps nextPool)))

/-- Exact closed-form completion-invariance evaluator for mixed-use (`exclusiveBusinessUse = some false`)
    slot cars across known and unassigned agent IDs (for positive-VAT slot rows):
    - Returns `(true, .blocked (.conflict 2983 2983))` immediately if any known agent ALREADY has a
      statutory `Art. 298(3)(b)` conflict (precedence: assigning missing agent IDs cannot cure an
      existing contradiction within a known agent);
    - If no known agent conflicts and at least one known agent ALREADY returns `.blocked (.missing [29804])`,
      returns `(true, .blocked (.missing [29804]))` iff NO completion can create a conflict and NO
      completion can simultaneously resolve every missing known agent to `.value` (preserving common
      conditional `ask` trees when the missing agent ID cannot alter the leaf), and `(false, ...)` otherwise;
    - If every known agent returns `.value`, checks the exact necessary-and-sufficient fresh-agent and
      known-agent invariance conditions against every subset split of capped (`some true`), explicitly
      claiming (`some false`), and unspecified (`none`) unassigned invoices, returning `(true, .value total)`
      iff every assignment yields `total` and `(false, .blocked (.missing [fkArt298AgentSingleVehicle]))`
      iff some assignment changes conflict, eligibility, tie resolution, or amount. -/
private def evalMixedFleetAlgebraic (knownSlot : List (Nat × VehicleVatFacts))
    (unknownSlot : List VehicleVatFacts) : Bool × Verdict Rat :=
  let knownAids := knownSlot.foldl (fun acc (aid, _) => insertSortedUniqueNat aid acc) []
  let knownEval : Bool × List (List (Nat × Rat)) × Rat × List (List Nat × List Nat × List (Nat × Rat)) :=
    knownAids.foldl (fun (hasConflict, missingList, accSum, summaries) aid =>
      let cars := knownSlot.filterMap (fun (a, v) => if a == aid then some v else none)
      let summary := summarizeAgentMixedSlotCars cars
      match evalAgentMixedSlotCars cars with
      | .blocked (.conflict 2983 2983) => (true, missingList, accSum, summary :: summaries)
      | .value x => (hasConflict, missingList, accSum + x, summary :: summaries)
      | _ => (hasConflict, missingList ++ [summary.2.2], accSum, summary :: summaries))
      (false, [], 0, [])
  if knownEval.1 then
    -- Conflict precedence applies identically whether or not unassigned rows remain (invariant to numeric agent IDs).
    (true, .blocked (.conflict 2983 2983))
  else if unknownSlot.isEmpty then
    if knownEval.2.1.isEmpty then
      (true, .value knownEval.2.2.1)
    else
      (true, .blocked (.missing [fkArt298AgentSingleVehicle]))
  else
    let missingAgents := knownEval.2.1
    let knownSum := knownEval.2.2.1
    let knownSummaries := knownEval.2.2.2
    let uClaim := unknownSlot.filter (fun u => u.agentAlreadyHasExemptVehicle == some false)
    let uCap := unknownSlot.filter (fun u => u.agentAlreadyHasExemptVehicle == some true)
    let uNone := unknownSlot.filter (fun u => u.agentAlreadyHasExemptVehicle.isNone)
    let claimVids := distinctVehicleIds uClaim
    let capVids := distinctVehicleIds uCap
    if !missingAgents.isEmpty then
      let conflictReachable : Bool :=
        1 < claimVids.length ||
        claimVids.any (fun v => capVids.contains v) ||
        knownSummaries.any (fun (cl, cp, _) =>
          capVids.any (fun vc => cl.contains vc) ||
          claimVids.any (fun vf => cp.contains vf) ||
          (!cl.isEmpty && claimVids.any (fun vf => !cl.contains vf)))
      if conflictReachable then
        (false, .blocked (.missing [fkArt298AgentSingleVehicle]))
      else
        let relevantVids : List Nat :=
          missingAgents.foldl (fun acc un =>
            un.foldl (fun a (v, _) => insertSortedUniqueNat v a) acc) []
        let capCounts : List (Nat × Nat) :=
          relevantVids.map (fun vid =>
            (vid, (uCap.filter (fun u => u.vehicleId == vid)).length))
        let nonePool : List (Nat × List Rat) :=
          relevantVids.map (fun vid =>
            let ws := (uNone.filter (fun u => u.vehicleId == vid)).foldl
              (fun acc u => insertSortedRat (vehicleFullDeductibleVat u) acc) []
            (vid, ws))
        if canResolveMissingAgents missingAgents uClaim.length capCounts nonePool then
          (false, .blocked (.missing [fkArt298AgentSingleVehicle]))
        else
          (true, .blocked (.missing [fkArt298AgentSingleVehicle]))
    else
      let uNc := unknownSlot.filter (fun u => u.agentAlreadyHasExemptVehicle != some true)
      let ncVids := distinctVehicleIds uNc
      let hasNcNone := !uNone.isEmpty
      -- Condition (I): Fresh-agent invariance across all subsets of unassigned rows.
      if 1 < ncVids.length then
        (false, .blocked (.missing [fkArt298AgentSingleVehicle]))
      else
        let v0Opt := ncVids.head?
        let freshClash := match v0Opt with
          | some v0 => capVids.contains v0
          | none => false
        if freshClash then
          (false, .blocked (.missing [fkArt298AgentSingleVehicle]))
        else
          -- Condition (II): Known-agent invariance for every known agent after resolving its vehicle groups.
          let allKnownInvariant := knownSummaries.all (fun (cl, cp, unPairs) =>
            let un := unPairs.map Prod.fst
            let capClashesClaimed := capVids.any (fun vc => cl.contains vc)
            let capKillsAllUnspec := cl.isEmpty && !un.isEmpty && un.all (fun vu => capVids.contains vu)
            let ncViolates := match v0Opt with
              | none => false
              | some v0 =>
                  if !cl.isEmpty then !cl.contains v0
                  else if cp.contains v0 then true
                  else if un.isEmpty then false
                  else if !un.contains v0 then true
                  else 1 < un.length && hasNcNone
            !(capClashesClaimed || capKillsAllUnspec || ncViolates))
          if allKnownInvariant then
            let freshContrib :=
              uCap.foldl (fun acc u => acc + vehicleFullDeductibleVat u / 2) 0 +
              uNc.foldl (fun acc u => acc + vehicleFullDeductibleVat u) 0
            (true, .value (knownSum + freshContrib))
          else
            (false, .blocked (.missing [fkArt298AgentSingleVehicle]))

private def findMinUnknownExclVidInFleet (knownSlot : List (Nat × VehicleVatFacts))
    (unknownSlot : List VehicleVatFacts) : Option Nat :=
  let step (best : Option Nat) (v : VehicleVatFacts) : Option Nat :=
    if v.exclusiveBusinessUse.isNone then
      match best with
      | none => some v.vehicleId
      | some b => if v.vehicleId < b then some v.vehicleId else some b
    else best
  let b1 := knownSlot.foldl (fun best (_, v) => step best v) none
  unknownSlot.foldl step b1

private def evalFleetSlotWithExclFuel :
    Nat → List (Nat × VehicleVatFacts) → List VehicleVatFacts → Bool × Verdict Rat
  | 0, knownSlot, unknownSlot => evalMixedFleetAlgebraic knownSlot unknownSlot
  | fuel + 1, knownSlot, unknownSlot =>
      match findMinUnknownExclVidInFleet knownSlot unknownSlot with
      | none => evalMixedFleetAlgebraic knownSlot unknownSlot
      | some vid =>
          let isTarget (v : VehicleVatFacts) : Bool :=
            v.vehicleId == vid && v.exclusiveBusinessUse.isNone
          let addedTrue :=
            knownSlot.foldl (fun acc (_, v) =>
              if isTarget v then acc + vehicleFullDeductibleVat v else acc) 0 +
            unknownSlot.foldl (fun acc v =>
              if isTarget v then acc + vehicleFullDeductibleVat v else acc) 0
          let kTrue := knownSlot.filter (fun (_, v) => !isTarget v)
          let uTrue := unknownSlot.filter (fun v => !isTarget v)
          let (invT, vt) := evalFleetSlotWithExclFuel fuel kTrue uTrue
          if !invT then
            (false, .blocked (.missing [fkArt298AgentSingleVehicle]))
          else
            let setMixed (v : VehicleVatFacts) : VehicleVatFacts :=
              if isTarget v then { v with exclusiveBusinessUse := some false } else v
            let kFalse := knownSlot.map (fun (a, v) => (a, setMixed v))
            let uFalse := unknownSlot.map setMixed
            let (invF, vf) := evalFleetSlotWithExclFuel fuel kFalse uFalse
            if !invF then
              (false, .blocked (.missing [fkArt298AgentSingleVehicle]))
            else
              (true, Verdict.collapse (.ask (.exclusiveBusinessUse vid) (addRatToVerdict addedTrue vt) vf))

private def overlayMissingOnVerdict : Verdict Rat → Verdict Rat
  | .value _ => .blocked (.missing [fkArt298AgentSingleVehicle])
  | .blocked b => .blocked b
  | .ask q vt vf =>
      Verdict.collapse (.ask q (overlayMissingOnVerdict vt) (overlayMissingOnVerdict vf))

private def evalSingleKnownAgentSlot (aid : Nat) (cars : List VehicleVatFacts) : Verdict Rat :=
  let exclVids := distinctVehicleIds (cars.filter (fun v => v.exclusiveBusinessUse.isNone))
  (evalFleetSlotWithExclFuel exclVids.length (cars.map (fun v => (aid, v))) []).2

/-- Multi-vehicle fleet evaluator enforcing `Art. 298(3)(b)` & `HG Titlul VII pct. 68(6)(b)-(c)` (`G10`):
    - Permutation-invariant across vehicle ordering for every known agent and unassigned invoice list;
    - Uses exact closed-form completion-invariance checks over resolved per-agent `(claimed, capped, unspecified)`
      vehicle groups with no search budget or partition enumeration:
      1. Evaluates each known agent group individually first: any definite `Art. 298(3)(b)` contradiction
         (`conflict 2983 2983`) takes immediate precedence regardless of agent ID ordering or unassigned rows;
      2. For completed fleets (`unknownSlot` empty), accumulates already-determined per-agent `.value` amounts
         and constant `.missing [29804]` flags separately and branches ONLY on genuinely unresolved `.ask`
         agent groups, preserving common vehicle questions and conflict-over-missing precedence on every branch
         in linear time across independent constant agents;
      3. For partial fleets (`unknownSlot` non-empty), resolves `exclusiveBusinessUse = none` rows canonically
         by `vehicleId` across all interacting rows, preserving any common conditional `ask` tree (including
         common `.blocked (.missing [29804])` leaves) whenever every placement of capped, claiming, and
         unspecified unassigned invoices across known and fresh agents produces the identical verdict, and
         blocking on `missing [fkArt298AgentSingleVehicle]` (`29804`) otherwise. -/
def evalAgentFleetVehicleInputVat (d : Day) (fleet : List (Option Nat × VehicleVatFacts)) : Verdict Rat :=
  if d < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else if fleet.isEmpty then .value 0
  else
    let nonSlotCars := sortVehiclesCanon (fleet.filterMap (fun (_, v) =>
      if !isVehicleNeedsAgent3bSlot v then some v else none))
    let nonSlotVerdict :=
      nonSlotCars.foldl (fun acc v => addVerdictRat acc (evalVehicleInputVat d v)) (.value 0)
    let knownSlot := fleet.filterMap (fun (a, v) =>
      match a with
      | some aid => if isVehicleNeedsAgent3bSlot v then some (aid, v) else none
      | none => none)
    let unknownSlot := sortVehiclesCanon (fleet.filterMap (fun (a, v) =>
      if a.isNone && isVehicleNeedsAgent3bSlot v then some v else none))
    let slotVerdict : Verdict Rat :=
      let knownAids := knownSlot.foldl (fun acc (aid, _) => insertSortedUniqueNat aid acc) []
      let partitioned :
          Bool × Bool × Rat × List (Nat × VehicleVatFacts) :=
        knownAids.foldl (fun (hasConflict, hasConstMissing, constValSum, askRows) aid =>
          if hasConflict then
            (true, hasConstMissing, constValSum, askRows)
          else
            let cars := knownSlot.filterMap (fun (a, v) => if a == aid then some v else none)
            match evalSingleKnownAgentSlot aid cars with
            | .blocked (.conflict 2983 2983) =>
                (true, hasConstMissing, constValSum, askRows)
            | .value x =>
                (false, hasConstMissing, constValSum + x, askRows)
            | .blocked (.missing [k]) =>
                if k == fkArt298AgentSingleVehicle then
                  (false, true, constValSum, askRows)
                else
                  (false, hasConstMissing, constValSum, askRows ++ cars.map (fun v => (aid, v)))
            | _ =>
                (false, hasConstMissing, constValSum, askRows ++ cars.map (fun v => (aid, v))))
          (false, false, 0, [])
      if partitioned.1 then
        .blocked (.conflict 2983 2983)
      else if unknownSlot.isEmpty then
        let hasConstMissing := partitioned.2.1
        let constValSum := partitioned.2.2.1
        let askRows := partitioned.2.2.2
        if askRows.isEmpty then
          if hasConstMissing then .blocked (.missing [fkArt298AgentSingleVehicle])
          else .value constValSum
        else
          let exclNoneVids := distinctVehicleIds (
            (askRows.map Prod.snd).filter (fun v => v.exclusiveBusinessUse.isNone))
          let (_, vAsk) := evalFleetSlotWithExclFuel exclNoneVids.length askRows []
          if hasConstMissing then overlayMissingOnVerdict vAsk
          else addRatToVerdict constValSum vAsk
      else
        let exclNoneVids := distinctVehicleIds (
          (knownSlot.map Prod.snd ++ unknownSlot).filter (fun v => v.exclusiveBusinessUse.isNone))
        let (inv, v) := evalFleetSlotWithExclFuel exclNoneVids.length knownSlot unknownSlot
        if inv then v else .blocked (.missing [fkArt298AgentSingleVehicle])
    addVerdictRat nonSlotVerdict slotVerdict

end RoFiscal.Articles.TitleVII

namespace RoFiscal.Articles.Art298

open RoFiscal.Core RoFiscal.Procedure.CpfBridge RoFiscal.OtherActs.VatDirectiveBridge

/-- `Art. 298(2)` strict physical thresholds: mass must strictly exceed `3,500 kg` or seats strictly exceed `9`. -/
def art298MassLimitKg : Nat := 3500
def art298SeatLimitInclDriver : Nat := 9

/-- Activity exception categories under `Art. 298(3)(a)-(f)` and `HG 1/2016 Titlul VII pct. 68(6)`.
    Explicitly separates the three `HG 68(6)(a) pct. 1-3` definitions (emergency interventions, Law 333/2003
    security/protection, and parcel/letter courier services) and allows supplying multiple independent grounds. -/
inductive VehicleCategory298_3 where
  | none
  | emergencyInterventionHg68_6a1
  | securityProtectionLaw333Hg68_6a2
  | courierParcelDeliveryHg68_6a3
  | salesAgent
  | purchasingAgent
  | paidPassengerOrTaxi
  | paidServiceOrDrivingSchool
  | rentalOrLeasingOut
  | goodsForResale
deriving DecidableEq, Repr

/-- Usage pattern for `Art. 298(3)(a)` emergency, security, and courier vehicles under `HG 1/2016 pct. 68(5)`:
    - `exclusivelyEmergencySecurityCourier`: strictly `Art. 298(3)(a)`;
    - `emergencyCourierPlusOtherEconomicOnly`: `HG 68(5)` final sentence — also used for other economic activities
      (including `Art. 298(3)(b)-(f)`), with zero personal use;
    - `includesPersonalUse`: any personal use disqualifies `Art. 298(3)(a)`. -/
inductive EmergencyCourierUse298_3a where
  | exclusivelyEmergencySecurityCourier
  | emergencyCourierPlusOtherEconomicOnly
  | includesPersonalUse
deriving DecidableEq, Repr

/-- Usage pattern for ordinary vehicles under `Art. 298(1)` and `HG 1/2016 Titlul VII pct. 68(2)-(4)`:
    - `exclusiveBusinessNoCommuting`: exclusively economic use (`HG 68(2)`);
    - `employeeCommutingWithPublicDiff`: employee transport to/from work with evident public transport
      difficulties (`HG 68(3)` -> counts as economic use);
    - `employeeCommutingWithoutDiff`: employee commuting without such difficulties (`HG 68(4)` -> personal use);
    - `mixedBusinessAndPersonal`: occasional or continuous personal use (`HG 68(4)` -> 50% cap, no logbook needed). -/
inductive VehicleUsagePattern298 where
  | exclusiveBusinessNoCommuting
  | employeeCommutingWithPublicDiff
  | employeeCommutingWithoutDiff
  | mixedBusinessAndPersonal
deriving DecidableEq, Repr

inductive VehicleCapStatus298 where
  | outsideCapNotVehicleAttributableHg68_1
  | outsideCapPhysicalThresholdArt298_2
  | exemptExclusiveBusinessUseArt298_1
  | exemptArt298_3aExclusive
  | exemptArt298_3aPlusOtherEconomicHg68_5
  | exemptArt298_3bAgentSingleVehicle
  | exemptArt298_3cToF
  | capped50PctArt298_1
  | capped50PctMissingLogbook
  | capped50PctAbusivePracticeHg68_5
  | conflictingUsageEvidence
  | missingUsageEvidence
  | missingEmergencyUseEvidence
  | missingLogbookEvidence
  | missingAgentEmployeePrimaryDutyEvidence
  | missingAgentSingleVehicleEvidence
  | missingPaidServiceEssentialityEvidence
deriving DecidableEq, Repr

structure VehicleCap298Facts where
  expenseDirectlyAttributableToVehicle : Bool := true
  maxAuthorizedMassKg : Nat
  seatCountInclDriver : Nat
  /-- Primary claimed `Art. 298(3)` exception ground (`.none` for ordinary vehicles). -/
  category : VehicleCategory298_3
  /-- Optional additional independent `Art. 298(3)` ground (e.g. a courier vehicle also operating as paid taxi)
      so independent grounds are evaluated together rather than depending on which single category was picked. -/
  secondaryCategory : Option VehicleCategory298_3 := none
  usagePattern : Option VehicleUsagePattern298 := none
  emergencyCourierUse : Option EmergencyCourierUse298_3a := none
  logbookCompleteHg68_2_7 : Option Bool := none
  /-- `HG 1/2016 pct. 68(6)(b)-(c)`: whether the vehicle is used by an employee whose primary duties are
      sales or purchasing (distinguishing eligible employees from external contractors or occasional buyers). -/
  agentIsEmployeeWithPrimaryDutyHg68_6bc : Option Bool := none
  agentAlreadyHasExemptVehicle : Option Bool := none
  essentialForDirectPaidServiceHg68_6d : Option Bool := none
  abusivePracticeProvenHg68_5 : Bool := false
deriving DecidableEq, Repr

structure VehicleCap298Result where
  /-- `some false` = exempt/outside 50% cap (general rules apply); `some true` = 50% cap applies;
      `none` = additional evidence required or conflicting usage evidence detected. -/
  capApplies : Option Bool
  status : VehicleCapStatus298
  logbookRequired : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art298CapMissingFacts : VehicleCapStatus298 → List FactKey
  | .missingUsageEvidence => [.inputFact "f_usage_pattern" []]
  | .missingEmergencyUseEvidence => [.inputFact "f_emergency_courier_use" []]
  | .missingLogbookEvidence => [.inputFact "f_logbook_complete_hg68_2_7" []]
  | .missingAgentEmployeePrimaryDutyEvidence => [.inputFact "f_agent_is_employee_with_primary_duty_hg68_6bc" []]
  | .missingAgentSingleVehicleEvidence => [.inputFact "f_agent_already_has_exempt_vehicle" []]
  | .missingPaidServiceEssentialityEvidence => [.inputFact "f_essential_for_direct_paid_service_hg68_6d" []]
  | _ => []

private def art298NestedCapMissingFacts : VehicleCapStatus298 → List FactKey
  | .missingUsageEvidence => [.inputFact "f_cap_facts_usage_pattern" []]
  | .missingEmergencyUseEvidence => [.inputFact "f_cap_facts_emergency_courier_use" []]
  | .missingLogbookEvidence => [.inputFact "f_cap_facts_logbook_complete_hg68_2_7" []]
  | .missingAgentEmployeePrimaryDutyEvidence => [.inputFact "f_cap_facts_agent_is_employee_with_primary_duty_hg68_6bc" []]
  | .missingAgentSingleVehicleEvidence => [.inputFact "f_cap_facts_agent_already_has_exempt_vehicle" []]
  | .missingPaidServiceEssentialityEvidence => [.inputFact "f_cap_facts_essential_for_direct_paid_service_hg68_6d" []]
  | _ => []

/-- Detects contradictions between `emergencyCourierUse` and `usagePattern` (e.g. claiming zero-personal-use
    `emergencyCourierPlusOtherEconomicOnly` alongside `mixedBusinessAndPersonal`, or exclusive courier use
    alongside `employeeCommutingWithoutDiff` which `HG 68(4)` classifies as personal use). -/
private def hasUsageContradiction (usage : Option VehicleUsagePattern298)
    (emerg : Option EmergencyCourierUse298_3a) : Bool :=
  match emerg, usage with
  | some .exclusivelyEmergencySecurityCourier, some .mixedBusinessAndPersonal => true
  | some .exclusivelyEmergencySecurityCourier, some .employeeCommutingWithoutDiff => true
  | some .emergencyCourierPlusOtherEconomicOnly, some .mixedBusinessAndPersonal => true
  | some .emergencyCourierPlusOtherEconomicOnly, some .employeeCommutingWithoutDiff => true
  | some .includesPersonalUse, some .exclusiveBusinessNoCommuting => true
  | some .includesPersonalUse, some .employeeCommutingWithPublicDiff => true
  | _, _ => false

private def evalOrdinaryArt298 (usage : Option VehicleUsagePattern298) (logbook : Option Bool)
    (abusiveFallback : Bool) : VehicleCap298Result :=
  match usage with
  | none => ⟨none, .missingUsageEvidence, false, art298CapMissingFacts .missingUsageEvidence⟩
  | some .mixedBusinessAndPersonal | some .employeeCommutingWithoutDiff =>
      ⟨some true, if abusiveFallback then .capped50PctAbusivePracticeHg68_5 else .capped50PctArt298_1, false, []⟩
  | some .exclusiveBusinessNoCommuting | some .employeeCommutingWithPublicDiff =>
      match logbook with
      | some true => ⟨some false, .exemptExclusiveBusinessUseArt298_1, true, []⟩
      | some false => ⟨some true, .capped50PctMissingLogbook, true, []⟩
      | none => ⟨none, .missingLogbookEvidence, true, art298CapMissingFacts .missingLogbookEvidence⟩

private def evalSingleCategory298 (f : VehicleCap298Facts) (cat : VehicleCategory298_3) : VehicleCap298Result :=
  match cat with
  | .none =>
      evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 false
  | .emergencyInterventionHg68_6a1 | .securityProtectionLaw333Hg68_6a2 | .courierParcelDeliveryHg68_6a3 =>
      match f.emergencyCourierUse with
      | none => ⟨none, .missingEmergencyUseEvidence, true, art298CapMissingFacts .missingEmergencyUseEvidence⟩
      | some .includesPersonalUse => ⟨some true, .capped50PctArt298_1, false, []⟩
      | some .exclusivelyEmergencySecurityCourier =>
          match f.logbookCompleteHg68_2_7 with
          | some true => ⟨some false, .exemptArt298_3aExclusive, true, []⟩
          | some false => ⟨some true, .capped50PctMissingLogbook, true, []⟩
          | none => ⟨none, .missingLogbookEvidence, true, art298CapMissingFacts .missingLogbookEvidence⟩
      | some .emergencyCourierPlusOtherEconomicOnly =>
          match f.logbookCompleteHg68_2_7 with
          | some true => ⟨some false, .exemptArt298_3aPlusOtherEconomicHg68_5, true, []⟩
          | some false => ⟨some true, .capped50PctMissingLogbook, true, []⟩
          | none => ⟨none, .missingLogbookEvidence, true, art298CapMissingFacts .missingLogbookEvidence⟩
  | .salesAgent | .purchasingAgent =>
      if f.abusivePracticeProvenHg68_5 then
        evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 true
      else match f.agentIsEmployeeWithPrimaryDutyHg68_6bc with
        | some false => evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 false
        | none => ⟨none, .missingAgentEmployeePrimaryDutyEvidence, false, art298CapMissingFacts .missingAgentEmployeePrimaryDutyEvidence⟩
        | some true =>
            match f.agentAlreadyHasExemptVehicle with
            | some false => ⟨some false, .exemptArt298_3bAgentSingleVehicle, false, []⟩
            | some true => evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 false
            | none => ⟨none, .missingAgentSingleVehicleEvidence, false, art298CapMissingFacts .missingAgentSingleVehicleEvidence⟩
  | .paidServiceOrDrivingSchool =>
      if f.abusivePracticeProvenHg68_5 then
        evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 true
      else match f.essentialForDirectPaidServiceHg68_6d with
        | some true => ⟨some false, .exemptArt298_3cToF, false, []⟩
        | some false => evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 false
        | none => ⟨none, .missingPaidServiceEssentialityEvidence, false, art298CapMissingFacts .missingPaidServiceEssentialityEvidence⟩
  | .paidPassengerOrTaxi | .rentalOrLeasingOut | .goodsForResale =>
      if f.abusivePracticeProvenHg68_5 then
        evalOrdinaryArt298 f.usagePattern f.logbookCompleteHg68_2_7 true
      else
        ⟨some false, .exemptArt298_3cToF, false, []⟩

/-- Evaluates `Art. 298(1)-(3)` and `HG 1/2016 Titlul VII pct. 68(1)-(7)`:
    - Direct vehicle attributability (`HG 68(1)`) and strict `> 3,500 kg` or `> 9` seats (`Art. 298(2)`);
    - Rejects contradictions between `emergencyCourierUse` and `usagePattern` (`.conflictingUsageEvidence`);
    - Evaluates primary ground, optional secondary ground, and ordinary `Art. 298(1)` exclusive business use
      together so any qualifying independent ground exempts the vehicle regardless of selection order;
    - Enforces `HG 68(6)(b)-(c)` employee & primary-duty requirement for sales/purchasing agents. -/
def evalArt298ExceptionAndCap (f : VehicleCap298Facts) : VehicleCap298Result :=
  if !f.expenseDirectlyAttributableToVehicle then
    ⟨some false, .outsideCapNotVehicleAttributableHg68_1, false, []⟩
  else if decide (art298MassLimitKg < f.maxAuthorizedMassKg) ||
          decide (art298SeatLimitInclDriver < f.seatCountInclDriver) then
    ⟨some false, .outsideCapPhysicalThresholdArt298_2, false, []⟩
  else if hasUsageContradiction f.usagePattern f.emergencyCourierUse then
    ⟨none, .conflictingUsageEvidence, false, []⟩
  else
    let primaryRes := evalSingleCategory298 f f.category
    let secondaryResOpt : Option VehicleCap298Result :=
      match f.secondaryCategory with
      | none | some .none => none
      | some cat2 => some (evalSingleCategory298 f cat2)
    let ordinaryExclusiveOk : Bool :=
      (f.usagePattern == some .exclusiveBusinessNoCommuting ||
       f.usagePattern == some .employeeCommutingWithPublicDiff) &&
      f.logbookCompleteHg68_2_7 == some true
    -- If ANY independent ground cleanly exempts (`capApplies == some false`), the vehicle is exempt!
    if primaryRes.capApplies == some false then
      primaryRes
    else match secondaryResOpt with
      | some secRes =>
          if secRes.capApplies == some false then
            secRes
          else if ordinaryExclusiveOk then
            ⟨some false, .exemptExclusiveBusinessUseArt298_1, true, []⟩
          else if primaryRes.capApplies.isNone then
            primaryRes
          else if secRes.capApplies.isNone then
            secRes
          else
            primaryRes
      | none =>
          if ordinaryExclusiveOk then
            ⟨some false, .exemptExclusiveBusinessUseArt298_1, true, []⟩
          else
            primaryRes

/-!
## 2. `Art. 298(1)-(4)` + `Arts. 282(6), 297, 299-301, 324` + `CPF 75` Vehicle VAT Deduction & Timing
-/

/-- Import VAT justification route under `Art. 299(1)(c)` vs `Art. 299(1)(d)` (`Art. 326(4)-(5)`). -/
inductive ImportVatEvidence299 where
  | ordinaryImportCustomsAndPaymentProofArt299_1c
  | deferredImportCustomsAndReturnSelfChargeArt299_1d
  | incompleteImportEvidence
deriving DecidableEq, Repr

/-- Specific special VAT scheme referenced by `Art. 282(6)(c)` (`Arts. 311, 312, 313`):
    - `secondHandMarginArt312`: dealer margin scheme (`Art. 312(10),(12)` bars separate VAT and buyer deduction);
    - `travelAgencyMarginArt311`: travel agency margin scheme (`Art. 311(8)` bars separate VAT on invoices);
    - `investmentGoldTaxedByOptionArt313`: investment gold taxed by option under `Art. 313(4)-(5)` (outside the
      margin-scheme deduction bar; unambiguously excluded from cash VAT under `Art. 282(6)(a)` when subject to
      `Art. 331(2)(h)` reverse charge, while `Art. 282(6)(c)` applicability to a normally taxed opted-out supply
      with an unregistered buyer is disputed and withheld via `.blocked (.disputed 28206)`). -/
inductive SpecialSchemeArt311To313 where
  | secondHandMarginArt312
  | travelAgencyMarginArt311
  | investmentGoldTaxedByOptionArt313
deriving DecidableEq, Repr

/-- One newly settled (not yet claimed in a prior VAT return) cash-VAT payment tranche (`Arts. 297(2)-(3), 301(3)`). -/
structure CashVatPaymentTranche298 where
  paymentDate : Core.Date
  paidVatBani : Nat
deriving DecidableEq, Repr

private inductive ExerciseShareResolution298 where
  | missingPaymentEvidence
  | missingPaymentHistoryByYear
  | missingHg71_3Notification
  | resolved (deductibleNowBaseBani deniedLateBaseBani remainingUnpaidBani : Nat)
deriving DecidableEq, Repr

/-- Per-supply cash-VAT deferral applicability deriving `Art. 282(6)(a)-(d)`, `Art. 297(2)-(3)`,
    `Art. 324(13)`, and `HG 1/2016 pct. 67(6)` before applying buyer deferral. -/
def supplierCashVatAppliesToSupply (supplierInCashReg : Bool) (acqKind : RoFiscal.Articles.TitleVII.AcquisitionKind)
    (affiliatedArt7_26 specialScheme311To313 errReg324_13 : Bool) : Bool :=
  match acqKind with
  | .standardDomestic =>
      supplierInCashReg && !affiliatedArt7_26 && !specialScheme311To313 && !errReg324_13
  | _ => false

def effectiveCashVatDeferral298 (supplierInCashReg buyerInCashReg : Bool) (acqKind : RoFiscal.Articles.TitleVII.AcquisitionKind)
    (affiliatedArt7_26 specialScheme311To313 supErr324_13 buyErrGeneral324_13 : Bool) : Bool :=
  let supApplies := supplierCashVatAppliesToSupply supplierInCashReg acqKind
    affiliatedArt7_26 specialScheme311To313 supErr324_13
  let buyApplies := buyerInCashReg && !buyErrGeneral324_13
  RoFiscal.Articles.TitleVII.isBuyerDeductionDeferredUntilPayment supApplies buyApplies acqKind

inductive VehicleDeductionStatus298 where
  | deductibleGeneralRulesArt298_4
  | deductibleMixedInvestmentArt300_5SubjectToArt305
  | deductibleCapped50PctArt298_1
  | deductibleViaArt324_9cPostCancellationHg67_12
  | alreadyFullyDeductedInPriorReturn
  | partiallyDeferredCashVatGeneralArt298_4
  | partiallyDeferredCashVatCapped50Pct
  | partiallyDeniedLateTrancheArt301_3
  | deferredNotYetExigibleArt297_1
  | deferredPendingDocumentArt299_301
  | deferredPendingPaymentArt297_2_3
  | deniedNotRegisteredArt316
  | deniedExcludedAllocationArt297
  | deniedZeroProRataArt300
  | deniedFraudRefusalArt297_8
  | deniedTravelAgencyMarginArt311_8
  | deniedMarginSchemeArt312_10
  | deniedTimeBarredArt301_2
  | deniedLateOver3YearsArt301_3
  | missingSpecialSchemeClassificationArt311To313
  | missingLateOver3YearsNotificationHg71_3
  | missingCashVatPaymentHistoryByYear
  | missingImportEvidenceArt299_1cd
  | needsArt298Evidence
  | conflictingUsageEvidence
  | conflictingSpecialSchemeVatArt311_312
  | conflictingInvestmentGoldReverseChargeArt331_2h
  | conflictingCashVatPaymentDates
  | missingProRataEvidence
  | missingCashVatPaymentEvidence
  | invalidDates
  | invalidProRataPct
  | conflictingPaidVatExceedsInvoice
  | conflictingPriorDeductionExceedsEligible
deriving DecidableEq, Repr

structure VehicleDeduction298Facts where
  inputVatBani : Nat
  capFacts : VehicleCap298Facts
  allocation : RoFiscal.Articles.TitleVII.InputAllocation
  proRataPct : Option Nat := none
  /-- `Art. 300(5)`: taxpayer elects full deduction during a mixed-output investment in progress,
      subject to subsequent `Art. 305` adjustment upon first mixed use. -/
  isMixedInvestmentInProgressArt300_5 : Bool := false
  taxpayerRegisteredArt316 : Bool
  /-- `HG 1/2016 pct. 67(12)` & `Art. 324(9)(c)`: post-cancellation payment for a pre-cancellation
      cash-VAT purchase of goods not in stock at `Art. 316(11)(g)` deregistration. -/
  postCancellationArt316_11gNonStockPaymentHg67_12 : Bool := false
  /-- `Art. 297(8)`: tax authorities have established beyond doubt involvement in VAT fraud. -/
  fraudRefusalEstablishedArt297_8 : Bool := false
  acquisitionKind : RoFiscal.Articles.TitleVII.AcquisitionKind := .standardDomestic
  importVatEvidenceArt299 : Option ImportVatEvidence299 := none
  supplierUsesCashVat : Bool := false
  supplierBuyerAffiliatedArt7_26 : Bool := false
  supplyUnderSpecialSchemeArt311To313 : Bool := false
  /-- Specific `Art. 311`, `Art. 312`, or `Art. 313` special scheme when `supplyUnderSpecialSchemeArt311To313 = true`. -/
  specialSchemeKindArt311To313 : Option SpecialSchemeArt311To313 := none
  supplierErroneouslyInCashVatRegisterArt324_13 : Bool := false
  buyerUsesCashVat : Bool := false
  buyerErroneouslyInCashVatRegisterGeneralRulesArt324_13 : Bool := false
  /-- Cumulative VAT settled to the supplier up to `returnFilingDate` (`Arts. 297(2)-(3)`, `HG 67(8)-(11)`). -/
  cumulativePaidVatBani : Option Nat := none
  /-- Invoice VAT base already exercised in earlier VAT returns (prevents double-counting across returns). -/
  previouslyClaimedVatBaseBani : Nat := 0
  /-- Date of the payment settling the newly claimed share (determines entitlement year for deferred cash VAT). -/
  latestPaymentDate : Option Core.Date := none
  /-- Confirmation that ALL newly claimed cash-VAT was settled in `latestPaymentDate`'s calendar year
      (required when `vatExigibleDate.year + 3 < returnFilingDate.year` and `unclaimedPaymentTranches` is empty). -/
  allNewlyClaimedSettledInLatestPaymentYear : Option Bool := none
  /-- Optional per-payment breakdown of newly settled (not yet claimed) cash-VAT tranches by payment date,
      allowing multi-year settlement histories to deny `> 3`-year tranches while preserving timely tranches. -/
  unclaimedPaymentTranches : Option (List CashVatPaymentTranche298) := none
  vatExigibleDate : Core.Date
  formalitiesMetDay : Option Day := none
  returnFilingDate : Core.Date
  prescriptionEndDay : Day
  correctionInvoiceReceived : Option Core.Date := none
  /-- `HG 1/2016 pct. 71(3)`: registered-mail notification sent to ANAF for > 3-year late deduction. -/
  hg71_3RegisteredMailNotificationSent : Option Bool := none
  /-- `HG 1/2016 pct. 71(3)`: copies of invoices/supporting documents attached to the notification. -/
  hg71_3SupportingCopiesAttached : Option Bool := none
deriving DecidableEq, Repr

structure VehicleDeduction298Result where
  status : VehicleDeductionStatus298
  capStatus : VehicleCapStatus298
  cashVatDeferralApplies : Bool
  deductibleNowBani : Option Rat
  deferredPendingPaymentBani : Option Rat
  nonDeductibleCap50Bani : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art298DeductionMissingFacts (f : VehicleDeduction298Facts)
    (st : VehicleDeductionStatus298) (capStatus : VehicleCapStatus298) : List FactKey :=
  match st with
  | .missingSpecialSchemeClassificationArt311To313 => [.inputFact "f_special_scheme_kind_art311_to313" []]
  | .missingProRataEvidence => [.inputFact "f_pro_rata_pct" []]
  | .missingImportEvidenceArt299_1cd => [.inputFact "f_import_vat_evidence_art299" []]
  | .missingCashVatPaymentEvidence =>
      if f.cumulativePaidVatBani.isNone then [.inputFact "f_cumulative_paid_vat_lei" []]
      else [.inputFact "f_latest_payment_date" []]
  | .missingCashVatPaymentHistoryByYear =>
      if f.allNewlyClaimedSettledInLatestPaymentYear.isNone then
        [.inputFact "f_all_newly_claimed_settled_in_latest_payment_year" []]
      else [.inputFact "f_unclaimed_payment_tranches" []]
  | .missingLateOver3YearsNotificationHg71_3 =>
      (if f.hg71_3RegisteredMailNotificationSent.isNone then [.inputFact "f_hg71_3_registered_mail_notification_sent" []] else []) ++
      (if f.hg71_3SupportingCopiesAttached.isNone then [.inputFact "f_hg71_3_supporting_copies_attached" []] else [])
  | .needsArt298Evidence => art298NestedCapMissingFacts capStatus
  | _ => []

/-- `Art. 298(1)-(4)` + `Arts. 282(6), 297, 299-301, 324, 501` + `HG 1/2016 pct. 67, 68, 71` + `CPF 75`
    vehicle input VAT evaluator:
    - Blocks pre-2016 dates (`< 2016-01-01`) for historical text under `Art. 501`;
    - Adjusts the `Art. 301(2)` 12-month correction-invoice cutoff to the first working day via
      `art301CorrectionExpiryVerdict` (`CPF 75` & `CPC 181(1) pct. 3, (2)`);
    - Derives per-supply cash-VAT deferral (`Art. 282(6)(c)-(d)`, `Art. 324(13)`, `HG 67(6),(8)`), tracks
      cumulative settlements minus prior-return claims, and uses payment year for deferred entitlement;
    - Distinguishes `Art. 299(1)(c)` vs `(d)` import evidence, `Art. 300(5)` mixed investments,
      `Art. 297(8)` fraud refusal, `HG 67(12)` / `Art. 324(9)(c)` post-cancellation payments, and `HG 71(3)`
      notification evidence. -/
def evalArt298VehicleDeduction (f : VehicleDeduction298Facts) : Verdict VehicleDeduction298Result :=
  let capRes := evalArt298ExceptionAndCap f.capFacts
  let cashDeferred := effectiveCashVatDeferral298
    f.supplierUsesCashVat f.buyerUsesCashVat f.acquisitionKind
    f.supplierBuyerAffiliatedArt7_26 f.supplyUnderSpecialSchemeArt311To313
    f.supplierErroneouslyInCashVatRegisterArt324_13 f.buyerErroneouslyInCashVatRegisterGeneralRulesArt324_13
  let corrInvalid :=
    match f.correctionInvoiceReceived with
    | none => false
    | some d => !d.isValid
  let payDateInvalid :=
    match f.latestPaymentDate with
    | none => false
    | some d => !d.isValid
  let tranches : List CashVatPaymentTranche298 := f.unclaimedPaymentTranches.getD []
  let trancheDateInvalid :=
    tranches.any (fun t => !t.paymentDate.isValid)
  let totalAllTranches :=
    tranches.foldl (fun acc t => acc + t.paidVatBani) 0
  let tranchesByReturn :=
    tranches.filter (fun t => decide (t.paymentDate.serial ≤ f.returnFilingDate.serial))
  let totalTranchesByReturn :=
    tranchesByReturn.foldl (fun acc t => acc + t.paidVatBani) 0
  let trancheMismatchWithCumPaid : Bool :=
    !tranches.isEmpty &&
    match f.cumulativePaidVatBani with
    | none => false
    | some cp => cp != f.previouslyClaimedVatBaseBani + totalTranchesByReturn
  let posTranchesByReturn := tranchesByReturn.filter (fun t => 0 < t.paidVatBani)
  let posAllTranches := tranches.filter (fun t => 0 < t.paidVatBani)
  let trancheDateConflict : Bool :=
    !tranches.isEmpty &&
    (let latestDateMismatch : Bool :=
       match f.latestPaymentDate with
       | none => false
       | some lpd =>
           if !posTranchesByReturn.isEmpty then
             let maxInPeriodSerial := posTranchesByReturn.foldl (fun acc t => max acc t.paymentDate.serial) 0
             lpd.serial != maxInPeriodSerial
           else if !posAllTranches.isEmpty then
             let maxAllSerial := posAllTranches.foldl (fun acc t => max acc t.paymentDate.serial) 0
             lpd.serial != maxAllSerial
           else false
     let singleYearFlagMismatch : Bool :=
       match f.allNewlyClaimedSettledInLatestPaymentYear with
       | none => false
       | some flag =>
           if !posTranchesByReturn.isEmpty then
             let maxInPeriodYear := posTranchesByReturn.foldl (fun acc t => max acc t.paymentDate.year) 0
             let allSameMaxYear := posTranchesByReturn.all (fun t => t.paymentDate.year == maxInPeriodYear)
             flag != allSameMaxYear
           else false
     latestDateMismatch || singleYearFlagMismatch)
  -- `Art. 298` is tested on the day the tax becomes chargeable, before any other date or fact.
  if f.vatExigibleDate.isValid && f.vatExigibleDate.serial < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if !f.vatExigibleDate.isValid || !f.returnFilingDate.isValid || corrInvalid || payDateInvalid || trancheDateInvalid then
    .value ⟨.invalidDates, capRes.status, cashDeferred, none, none, none, []⟩
  else if f.allocation == .mixedUseProRata &&
          (match f.proRataPct with | some p => decide (100 < p) | none => false) then
    .value ⟨.invalidProRataPct, capRes.status, cashDeferred, none, none, none, []⟩
  else if cashDeferred && trancheDateConflict then
    .value ⟨.conflictingCashVatPaymentDates, capRes.status, cashDeferred, none, none, none, []⟩
  else if cashDeferred &&
          ((match f.cumulativePaidVatBani with | some p => decide (f.inputVatBani < p) | none => false) ||
           (!tranches.isEmpty &&
            decide (f.inputVatBani < f.previouslyClaimedVatBaseBani + totalAllTranches)) ||
           trancheMismatchWithCumPaid) then
    .value ⟨.conflictingPaidVatExceedsInvoice, capRes.status, cashDeferred, none, none, none, []⟩
  else if decide (f.inputVatBani < f.previouslyClaimedVatBaseBani) ||
          (cashDeferred &&
           (match f.cumulativePaidVatBani with
            | some p => decide (p < f.previouslyClaimedVatBaseBani)
            | none => false)) then
    .value ⟨.conflictingPriorDeductionExceedsEligible, capRes.status, cashDeferred, none, none, none, []⟩
  else if !f.supplyUnderSpecialSchemeArt311To313 && f.specialSchemeKindArt311To313.isSome then
    .value ⟨.conflictingSpecialSchemeVatArt311_312, capRes.status, false, none, none, none, []⟩
  else if f.supplyUnderSpecialSchemeArt311To313 && f.specialSchemeKindArt311To313.isNone then
    .value ⟨.missingSpecialSchemeClassificationArt311To313, capRes.status, false, none, none, none,
      art298DeductionMissingFacts f .missingSpecialSchemeClassificationArt311To313 capRes.status⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .travelAgencyMarginArt311 then
    if 0 < f.inputVatBani then
      .value ⟨.conflictingSpecialSchemeVatArt311_312, capRes.status, false, none, none, none, []⟩
    else
      .value ⟨.deniedTravelAgencyMarginArt311_8, capRes.status, false, some 0, some 0, some 0, []⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .secondHandMarginArt312 then
    if 0 < f.inputVatBani then
      .value ⟨.conflictingSpecialSchemeVatArt311_312, capRes.status, false, none, none, none, []⟩
    else
      .value ⟨.deniedMarginSchemeArt312_10, capRes.status, false, some 0, some 0, some 0, []⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .investmentGoldTaxedByOptionArt313 &&
          f.acquisitionKind == .standardDomestic &&
          (f.taxpayerRegisteredArt316 || f.postCancellationArt316_11gNonStockPaymentHg67_12) then
    -- Arts. 282(3^1), 313(4)-(5), 331(1),(2)(h), 297(3): domestic opted investment gold between Art. 316
    -- registered parties is subject to mandatory reverse charge, incompatible with standardDomestic cash-VAT wait.
    .value ⟨.conflictingInvestmentGoldReverseChargeArt331_2h, capRes.status, false, none, none, none, []⟩
  else if f.fraudRefusalEstablishedArt297_8 then
    .value ⟨.deniedFraudRefusalArt297_8, capRes.status, false, some 0, some 0, some 0, []⟩
  else if f.supplyUnderSpecialSchemeArt311To313 &&
          f.specialSchemeKindArt311To313 == some .investmentGoldTaxedByOptionArt313 &&
          f.acquisitionKind == .standardDomestic &&
          f.supplierUsesCashVat && !f.supplierBuyerAffiliatedArt7_26 &&
          !f.supplierErroneouslyInCashVatRegisterArt324_13 &&
          !(f.buyerUsesCashVat && !f.buyerErroneouslyInCashVatRegisterGeneralRulesArt324_13) then
    -- Art. 282(6)(c) vs Art. 313(4)-(5),(7): whether supplier cash VAT applies to an opted-out normal-regime
    -- investment-gold supply where buyer is unregistered under Art. 316 is disputed -> withhold cashVatDeferralApplies!
    .blocked (.disputed 28206)
  else if !f.taxpayerRegisteredArt316 && !(cashDeferred && f.postCancellationArt316_11gNonStockPaymentHg67_12) then
    .value ⟨.deniedNotRegisteredArt316, capRes.status, cashDeferred, some 0, some 0, some 0, []⟩
  else if f.allocation == .exemptNoDeductArt292 ||
          f.allocation == .nonDeductAlcoholTobacco ||
          f.allocation == .passThroughDisbursement then
    .value ⟨.deniedExcludedAllocationArt297, capRes.status, false, some 0, some 0, some 0, []⟩
  else if decide (f.returnFilingDate.serial < f.vatExigibleDate.serial) then
    .value ⟨.deferredNotYetExigibleArt297_1, capRes.status, cashDeferred, some 0, some 0, some 0, []⟩
  else
    let generalPctOpt : Option Nat :=
      match f.allocation with
      | .taxableOrZeroRated => some 100
      | .mixedUseProRata =>
          if f.isMixedInvestmentInProgressArt300_5 then some 100 else f.proRataPct
      | _ => some 0
    match generalPctOpt with
    | none =>
        .value ⟨.missingProRataEvidence, capRes.status, cashDeferred, none, none, none,
          art298DeductionMissingFacts f .missingProRataEvidence capRes.status⟩
    | some pct =>
        -- HG 1/2016 pct. 67(8): deferral applies ONLY to otherwise deductible VAT; at 0% pro rata, never defer or request payment!
        if pct == 0 then
          .value ⟨.deniedZeroProRataArt300, capRes.status, false, some 0, some 0, some 0, []⟩
        else
          let windowVerdict : Verdict Bool :=
            match f.correctionInvoiceReceived with
            | none => .value (decide (f.returnFilingDate.serial ≤ f.prescriptionEndDay))
            | some c =>
                match RoFiscal.Articles.VatResidual.art301CorrectionExpiryVerdict c with
                | .blocked b => .blocked b
                | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
                | .value cutoff =>
                    .value (decide (c.serial ≤ f.returnFilingDate.serial ∧ f.returnFilingDate.serial ≤ cutoff))
          match windowVerdict with
          | .blocked b => .blocked b
          | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0))
          | .value false =>
              .value ⟨.deniedTimeBarredArt301_2, capRes.status, cashDeferred, some 0, some 0, some 0, []⟩
          | .value true =>
              let importDocCheck : Option VehicleDeductionStatus298 :=
                if f.acquisitionKind != .importOfGoods then none
                else match f.importVatEvidenceArt299 with
                  | none => some .missingImportEvidenceArt299_1cd
                  | some .incompleteImportEvidence => some .deferredPendingDocumentArt299_301
                  | some .ordinaryImportCustomsAndPaymentProofArt299_1c
                  | some .deferredImportCustomsAndReturnSelfChargeArt299_1d => none
              match importDocCheck with
              | some .missingImportEvidenceArt299_1cd =>
                  .value ⟨.missingImportEvidenceArt299_1cd, capRes.status, cashDeferred, none, none, none,
                    art298DeductionMissingFacts f .missingImportEvidenceArt299_1cd capRes.status⟩
              | some st =>
                  .value ⟨st, capRes.status, cashDeferred, some 0, some 0, some 0, []⟩
              | none =>
                  let formalitiesOk : Bool :=
                    f.formalitiesMetDay.any (fun d => decide (d ≤ f.returnFilingDate.serial))
                  if !formalitiesOk then
                    .value ⟨.deferredPendingDocumentArt299_301, capRes.status, cashDeferred, some 0, some 0, some 0, []⟩
                  else
                    -- Resolve newly exercised timely vs >3-year late shares and remaining unpaid VAT base.
                    -- HG 1/2016 pct. 71(3) applies STRICTLY to a newly exercised share (never to unpaid/already-claimed VAT).
                    let hg71NotifSatisfied : Bool :=
                      f.hg71_3RegisteredMailNotificationSent == some true &&
                      f.hg71_3SupportingCopiesAttached == some true
                    let hg71NotifFailed : Bool :=
                      f.hg71_3RegisteredMailNotificationSent == some false ||
                      f.hg71_3SupportingCopiesAttached == some false
                    let shareRes : ExerciseShareResolution298 :=
                      if cashDeferred then
                        if !tranches.isEmpty then
                          let remainingUnpaid :=
                            f.inputVatBani - (f.previouslyClaimedVatBaseBani + totalTranchesByReturn)
                          let (timelyBani, lateBani) :=
                            tranchesByReturn.foldl (fun (tim, lat) t =>
                              let effYr :=
                                if f.vatExigibleDate.year ≤ t.paymentDate.year then t.paymentDate.year
                                else f.vatExigibleDate.year
                              if decide (effYr + 3 < f.returnFilingDate.year) then
                                (tim, lat + t.paidVatBani)
                              else
                                (tim + t.paidVatBani, lat)) (0, 0)
                          if lateBani == 0 then
                            .resolved timelyBani 0 remainingUnpaid
                          else if hg71NotifSatisfied then
                            .resolved (timelyBani + lateBani) 0 remainingUnpaid
                          else if hg71NotifFailed then
                            .resolved timelyBani lateBani remainingUnpaid
                          else
                            .missingHg71_3Notification
                        else
                          match f.cumulativePaidVatBani with
                          | none => .missingPaymentEvidence
                          | some cumPaid =>
                              let paymentAfterReturn : Bool :=
                                match f.latestPaymentDate with
                                | some pd => decide (f.returnFilingDate.serial < pd.serial)
                                | none => false
                              let newlyEligibleBani :=
                                if paymentAfterReturn then 0
                                else cumPaid - f.previouslyClaimedVatBaseBani
                              let remainingUnpaidBani :=
                                if paymentAfterReturn then f.inputVatBani - f.previouslyClaimedVatBaseBani
                                else f.inputVatBani - cumPaid
                              if newlyEligibleBani == 0 then
                                .resolved 0 0 remainingUnpaidBani
                              else if !decide (f.vatExigibleDate.year + 3 < f.returnFilingDate.year) then
                                .resolved newlyEligibleBani 0 remainingUnpaidBani
                              else if hg71NotifSatisfied then
                                .resolved newlyEligibleBani 0 remainingUnpaidBani
                              else match f.latestPaymentDate with
                                | none => .missingPaymentEvidence
                                | some pd =>
                                    let effYr :=
                                      if f.vatExigibleDate.year ≤ pd.year then pd.year
                                      else f.vatExigibleDate.year
                                    if decide (effYr + 3 < f.returnFilingDate.year) then
                                      if hg71NotifFailed then
                                        .resolved 0 newlyEligibleBani remainingUnpaidBani
                                      else
                                        .missingHg71_3Notification
                                    else if f.allNewlyClaimedSettledInLatestPaymentYear == some true then
                                      .resolved newlyEligibleBani 0 remainingUnpaidBani
                                    else
                                      .missingPaymentHistoryByYear
                      else
                        let newlyEligibleBani := f.inputVatBani - f.previouslyClaimedVatBaseBani
                        if newlyEligibleBani == 0 then
                          .resolved 0 0 0
                        else if !decide (f.vatExigibleDate.year + 3 < f.returnFilingDate.year) then
                          .resolved newlyEligibleBani 0 0
                        else if hg71NotifSatisfied then
                          .resolved newlyEligibleBani 0 0
                        else if hg71NotifFailed then
                          .resolved 0 newlyEligibleBani 0
                        else
                          .missingHg71_3Notification
                    match shareRes with
                    | .missingPaymentEvidence =>
                        .value ⟨.missingCashVatPaymentEvidence, capRes.status, cashDeferred, none, none, none,
                          art298DeductionMissingFacts f .missingCashVatPaymentEvidence capRes.status⟩
                    | .missingPaymentHistoryByYear =>
                        .value ⟨.missingCashVatPaymentHistoryByYear, capRes.status, cashDeferred, none, none, none,
                          art298DeductionMissingFacts f .missingCashVatPaymentHistoryByYear capRes.status⟩
                    | .missingHg71_3Notification =>
                        .value ⟨.missingLateOver3YearsNotificationHg71_3, capRes.status, cashDeferred, none, none, none,
                          art298DeductionMissingFacts f .missingLateOver3YearsNotificationHg71_3 capRes.status⟩
                    | .resolved dedNowBaseBani deniedLateBaseBani remainingUnpaidBani =>
                        match capRes.capApplies with
                        | none =>
                            let st :=
                              if capRes.status == .conflictingUsageEvidence then .conflictingUsageEvidence
                              else .needsArt298Evidence
                            .value ⟨st, capRes.status, cashDeferred, none, none, none,
                              art298DeductionMissingFacts f st capRes.status⟩
                        | some capped =>
                            let genNow : Rat := (dedNowBaseBani : Rat) * (pct : Rat) / 100
                            let genDef : Rat := (remainingUnpaidBani : Rat) * (pct : Rat) / 100
                            let isPostCancel : Bool :=
                              !f.taxpayerRegisteredArt316 && cashDeferred &&
                              f.postCancellationArt316_11gNonStockPaymentHg67_12
                            let isMixedInv : Bool :=
                              f.allocation == .mixedUseProRata && f.isMixedInvestmentInProgressArt300_5
                            let dedNow := if capped then genNow / 2 else genNow
                            let defPay := if capped then genDef / 2 else genDef
                            let capLost := if capped then (genNow + genDef) / 2 else 0
                            let st : VehicleDeductionStatus298 :=
                              if 0 < deniedLateBaseBani && dedNowBaseBani == 0 then
                                .deniedLateOver3YearsArt301_3
                              else if 0 < deniedLateBaseBani && 0 < dedNowBaseBani then
                                .partiallyDeniedLateTrancheArt301_3
                              else if dedNowBaseBani == 0 && remainingUnpaidBani == 0 then
                                .alreadyFullyDeductedInPriorReturn
                              else if dedNowBaseBani == 0 && 0 < remainingUnpaidBani then
                                .deferredPendingPaymentArt297_2_3
                              else if isPostCancel then
                                .deductibleViaArt324_9cPostCancellationHg67_12
                              else if 0 < remainingUnpaidBani then
                                if capped then .partiallyDeferredCashVatCapped50Pct
                                else .partiallyDeferredCashVatGeneralArt298_4
                              else if capped then
                                .deductibleCapped50PctArt298_1
                              else if isMixedInv then
                                .deductibleMixedInvestmentArt300_5SubjectToArt305
                              else
                                .deductibleGeneralRulesArt298_4
                            .value ⟨st, capRes.status, cashDeferred, some dedNow, some defPay, some capLost, []⟩

/-!
## 3. Kernel-Verified Theorems & Counterexample Proofs
-/

/-- **Universal `Art. 298(2)` Threshold Theorem**:
    Strictly exceeding `3,500 kg` OR strictly exceeding `9` seats (incl. driver) ALWAYS removes the 50% cap
    whenever the expense is vehicle-attributable. -/
theorem art298_2_strict_thresholds (f : VehicleCap298Facts)
    (hAttr : f.expenseDirectlyAttributableToVehicle = true)
    (hExceed : art298MassLimitKg < f.maxAuthorizedMassKg ∨ art298SeatLimitInclDriver < f.seatCountInclDriver) :
    (evalArt298ExceptionAndCap f).capApplies = some false ∧
    (evalArt298ExceptionAndCap f).status = .outsideCapPhysicalThresholdArt298_2 := by
  unfold evalArt298ExceptionAndCap
  have hBool : (decide (art298MassLimitKg < f.maxAuthorizedMassKg) ||
                decide (art298SeatLimitInclDriver < f.seatCountInclDriver)) = true := by
    rcases hExceed with hM | hS
    · simp [hM]
    · simp [hS]
  simp [hAttr, hBool]

/-- **Universal `HG 1/2016 pct. 68(5)` Non-Contradictory `Art. 298(3)(a)` Exemption Theorem**:
    Every covered `Art. 298(3)(a)` category (emergency intervention, Law 333/2003 security/protection, or
    parcel/letter courier) with `≤ 3,500 kg`, `≤ 9` seats, vehicle-attributable expense, any non-contradictory
    `usagePattern` (`none`, `exclusiveBusinessNoCommuting`, or `employeeCommutingWithPublicDiff`),
    `emergencyCourierPlusOtherEconomicOnly`, and a complete logbook is universally exempt from the 50% cap. -/
theorem art298_3a_hg68_5_universal (f : VehicleCap298Facts)
    (hAttr : f.expenseDirectlyAttributableToVehicle = true)
    (hMass : ¬ art298MassLimitKg < f.maxAuthorizedMassKg)
    (hSeat : ¬ art298SeatLimitInclDriver < f.seatCountInclDriver)
    (hCat : f.category = .emergencyInterventionHg68_6a1 ∨
            f.category = .securityProtectionLaw333Hg68_6a2 ∨
            f.category = .courierParcelDeliveryHg68_6a3)
    (hNoConflict : f.usagePattern = none ∨
                   f.usagePattern = some .exclusiveBusinessNoCommuting ∨
                   f.usagePattern = some .employeeCommutingWithPublicDiff)
    (hUse : f.emergencyCourierUse = some .emergencyCourierPlusOtherEconomicOnly)
    (hLog : f.logbookCompleteHg68_2_7 = some true) :
    (evalArt298ExceptionAndCap f).capApplies = some false ∧
    (evalArt298ExceptionAndCap f).status = .exemptArt298_3aPlusOtherEconomicHg68_5 := by
  unfold evalArt298ExceptionAndCap evalSingleCategory298 hasUsageContradiction
  rcases hCat with hC | hC | hC <;> rcases hNoConflict with hU | hU | hU <;>
    simp [hAttr, hMass, hSeat, hC, hU, hUse, hLog]

/-- **Closed Counterexample & Boundary Proofs (All Review & Re-Review Findings)**:
    Verifies every exact counterexample cited in independent review and re-review:
    1. Multi-return cash VAT (June 400 + July 600 -> 600 now, 0 deferred; paid June, invoice July 5 -> 1,000 now on July 31);
    2. Affiliated cash-VAT supplier (`Art. 282(6)(d)` & `HG 67(6)`) -> 1,000 now for non-cash buyer; 0% pro rata never defers;
    3. Saturday correction expiry (`2026-07-17` -> Mon `2027-07-19` passes, Tue `2027-07-20` fails),
       out-of-calendar correction (`2023-01-02` -> `2024-01-03`) blocks identically on both `canArt301ClaimDeduction` and
       `evalArt298VehicleDeduction`, and confirmed 2030 first payment passes without `HG 71(3)` notification;
    4. Conflicting courier+mixed/commuting rejected; courier+paid-taxi exempt; purchasing agent missing primary-duty blocked;
    5. Retained `evalAgentFleetVehicleInputVat`: same-car grouping, `agent-other-1/2/None` (both orders), and
       `agent-both-capped-None` (both orders -> 1,000);
    6. Pre-2016 blocks (`Art. 501`), `Art. 299(1)(c)-(d)` import evidence, `Art. 300(5)` mixed investment,
       `Art. 297(8)` fraud refusal, `HG 67(12)` post-cancellation, `Art. 312(10),(12)` margin-scheme bar/conflict,
       and `HG 71(3)` empty-claim + multi-year tranche preservation (`400` in 2026 denied, `600` in 2030 preserved). -/
theorem art298_review_counterexamples_verified :
    let exDate : Core.Date := ⟨2026, 6, 15⟩
    let filJune : Core.Date := ⟨2026, 6, 30⟩
    let filJuly : Core.Date := ⟨2026, 7, 31⟩
    let prescEnd : Day := ymd 2031 12 31
    let taxiCap : VehicleCap298Facts := {
      maxAuthorizedMassKg := 3500, seatCountInclDriver := 9, category := .paidPassengerOrTaxi
    }
    -- 1a. Multi-return cash VAT: June 400 -> 400 now, 600 deferred; July cum 1000 prev 400 -> 600 now, 0 deferred!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 40000, previouslyClaimedVatBaseBani := 0,
        latestPaymentDate := some ⟨2026, 6, 20⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.partiallyDeferredCashVatGeneralArt298_4, .exemptArt298_3cToF, true, some 40000, some 60000, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 40000,
        latestPaymentDate := some ⟨2026, 7, 10⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJuly, prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, true, some 60000, some 0, some 0, []⟩) ∧
    -- 1b. Paid 1000 in June, invoice received July 5, 0 paid in July -> July 31 gets 1000 now, 0 deferred!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 0,
        latestPaymentDate := some ⟨2026, 6, 20⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 7 5),
        returnFilingDate := filJuly, prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, true, some 100000, some 0, some 0, []⟩) ∧
    -- 2a. Affiliated cash-VAT supplier (Art. 282(6)(d) & HG 67(6)), non-cash buyer, unpaid -> 1000 now!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplierBuyerAffiliatedArt7_26 := true, buyerUsesCashVat := false,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, false, some 100000, some 0, some 0, []⟩) ∧
    -- 2b. 0% pro rata with cash VAT and missing payment -> deniedZeroProRataArt300 (never asks for payment!)
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .mixedUseProRata,
        proRataPct := some 0, taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deniedZeroProRataArt300, .exemptArt298_3cToF, false, some 0, some 0, some 0, []⟩) ∧
    -- 3a. Correction received 2026-07-17 (nominal Sat 2027-07-17): Mon 2027-07-19 PASSES, Tue 2027-07-20 FAILS!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 7 17), returnFilingDate := ⟨2027, 7, 19⟩,
        prescriptionEndDay := ymd 2026 12 31, correctionInvoiceReceived := some ⟨2026, 7, 17⟩
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, false, some 100000, some 0, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 7 17), returnFilingDate := ⟨2027, 7, 20⟩,
        prescriptionEndDay := ymd 2026 12 31, correctionInvoiceReceived := some ⟨2026, 7, 17⟩
      } = .value ⟨.deniedTimeBarredArt301_2, .exemptArt298_3cToF, false, some 0, some 0, some 0, []⟩) ∧
    (RoFiscal.Articles.VatResidual.canArt301ClaimDeduction true exDate (some (ymd 2026 7 17)) ⟨2027, 7, 19⟩
      (ymd 2026 12 31) (some ⟨2026, 7, 17⟩) false = .value true) ∧
    (RoFiscal.Articles.VatResidual.canArt301ClaimDeduction true exDate (some (ymd 2026 7 17)) ⟨2027, 7, 20⟩
      (ymd 2026 12 31) (some ⟨2026, 7, 17⟩) false = .value false) ∧
    -- 3b. Item D (bool-ny24-3): 2023-01-02 correction -> 2024-01-03 blocks on both routes (never silent false!):
    --     the vehicle route on the 2022 chargeability before coverage, `canArt301ClaimDeduction` on the holiday table
    (RoFiscal.Articles.VatResidual.canArt301ClaimDeduction true ⟨2022, 6, 15⟩ (some (ymd 2023 1 2)) ⟨2024, 1, 3⟩
      (ymd 2023 12 31) (some ⟨2023, 1, 2⟩) false = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := ⟨2022, 6, 15⟩,
        formalitiesMetDay := some (ymd 2023 1 2), returnFilingDate := ⟨2024, 1, 3⟩,
        prescriptionEndDay := ymd 2023 12 31, correctionInvoiceReceived := some ⟨2023, 1, 2⟩
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    -- 3c. Confirmed first payment in Jan 2030 passes without HG 71(3) notification!
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, latestPaymentDate := some ⟨2030, 1, 15⟩,
        allNewlyClaimedSettledInLatestPaymentYear := some true,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.deductibleGeneralRulesArt298_4, .exemptArt298_3cToF, true, some 100000, some 0, some 0, []⟩) ∧
    -- 4a. Contradictory courier+mixed/commuting rejected; courier+paid-taxi exempt; purchasing agent missing primary-duty blocked
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .courierParcelDeliveryHg68_6a3,
        usagePattern := some .mixedBusinessAndPersonal,
        emergencyCourierUse := some .emergencyCourierPlusOtherEconomicOnly,
        logbookCompleteHg68_2_7 := some true
      }) = ⟨none, .conflictingUsageEvidence, false, []⟩) ∧
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .courierParcelDeliveryHg68_6a3,
        usagePattern := some .employeeCommutingWithoutDiff,
        emergencyCourierUse := some .exclusivelyEmergencySecurityCourier,
        logbookCompleteHg68_2_7 := some true
      }) = ⟨none, .conflictingUsageEvidence, false, []⟩) ∧
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .courierParcelDeliveryHg68_6a3,
        secondaryCategory := some .paidPassengerOrTaxi,
        usagePattern := some .mixedBusinessAndPersonal,
        emergencyCourierUse := some .includesPersonalUse,
        abusivePracticeProvenHg68_5 := false
      }) = ⟨some false, .exemptArt298_3cToF, false, []⟩) ∧
    ((evalArt298ExceptionAndCap {
        maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
        category := .purchasingAgent,
        agentIsEmployeeWithPrimaryDutyHg68_6bc := none,
        agentAlreadyHasExemptVehicle := some false
      }) = ⟨none, .missingAgentEmployeePrimaryDutyEvidence, false,
        [.inputFact "f_agent_is_employee_with_primary_duty_hg68_6bc" []]⟩) ∧
    -- 5. Item A: fleet same-car grouping, agent-other-1/2/None (both orders), agent-both-capped-None (both orders)!
    (let c1 : RoFiscal.Articles.TitleVII.VehicleVatFacts := {
       vehicleId := 1, inputVatBani := 100000, maxAuthorizedMassKg := 2200, seatCountInclDriver := 5,
       exception := .salesPurchasingAgent, exclusiveBusinessUse := some false,
       documentHeldArt299 := some true, isExemptNoDeductActivity := false, proRataPct := some 100
     }
     let c2Claim : RoFiscal.Articles.TitleVII.VehicleVatFacts := { c1 with vehicleId := 2, agentAlreadyHasExemptVehicle := some false }
     let c1Cap : RoFiscal.Articles.TitleVII.VehicleVatFacts := { c1 with agentAlreadyHasExemptVehicle := some true }
     let c2Cap : RoFiscal.Articles.TitleVII.VehicleVatFacts := { c1 with vehicleId := 2, agentAlreadyHasExemptVehicle := some true }
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (some 1, c1)] = .value 200000 ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (some 1, c2Claim)] = .value 150000 ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (some 2, c2Claim)] = .value 200000 ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(some 1, c1), (none, c2Claim)] =
       .blocked (.missing [RoFiscal.Articles.TitleVII.fkArt298AgentSingleVehicle]) ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(none, c2Claim), (some 1, c1)] =
       .blocked (.missing [RoFiscal.Articles.TitleVII.fkArt298AgentSingleVehicle]) ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(none, c1Cap), (none, c2Cap)] = .value 100000 ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15) [(none, c2Cap), (none, c1Cap)] = .value 100000 ∧
     RoFiscal.Articles.TitleVII.evalAgentFleetVehicleInputVat (ymd 2026 6 15)
       [(none, { c1 with agentAlreadyHasExemptVehicle := some false }), (none, c2Claim)] =
       .blocked (.missing [RoFiscal.Articles.TitleVII.fkArt298AgentSingleVehicle])) ∧
    -- 6a. Before coverage, import evidence (Art. 299(1)(c)-(d)), Art. 300(5), Art. 297(8) fraud, HG 67(12)
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, vatExigibleDate := ⟨2015, 1, 15⟩,
        formalitiesMetDay := some (ymd 2015 1 15), returnFilingDate := ⟨2015, 1, 31⟩,
        prescriptionEndDay := ymd 2020 12 31
      } = .blocked (.beforeCoverage (ymd 2025 1 1))) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, acquisitionKind := .importOfGoods,
        importVatEvidenceArt299 := none, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 6 15), returnFilingDate := filJune,
        prescriptionEndDay := prescEnd
      } = .value ⟨.missingImportEvidenceArt299_1cd, .exemptArt298_3cToF, false, none, none, none,
        [.inputFact "f_import_vat_evidence_art299" []]⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, fraudRefusalEstablishedArt297_8 := true,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deniedFraudRefusalArt297_8, .exemptArt298_3cToF, false, some 0, some 0, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .mixedUseProRata,
        proRataPct := some 60, isMixedInvestmentInProgressArt300_5 := true,
        taxpayerRegisteredArt316 := true, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 6 15), returnFilingDate := filJune,
        prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleMixedInvestmentArt300_5SubjectToArt305, .exemptArt298_3cToF, false, some 100000, some 0, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := false, postCancellationArt316_11gNonStockPaymentHg67_12 := true,
        buyerUsesCashVat := true, cumulativePaidVatBani := some 100000,
        latestPaymentDate := some ⟨2026, 6, 20⟩, vatExigibleDate := exDate,
        formalitiesMetDay := some (ymd 2026 6 15), returnFilingDate := filJune,
        prescriptionEndDay := prescEnd
      } = .value ⟨.deductibleViaArt324_9cPostCancellationHg67_12, .exemptArt298_3cToF, true, some 100000, some 0, some 0, []⟩) ∧
    -- 6b. Item B: margin-scheme Art. 312(10),(12) bars positive VAT input & combined flag asks for classification
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplyUnderSpecialSchemeArt311To313 := true,
        specialSchemeKindArt311To313 := some .secondHandMarginArt312,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.conflictingSpecialSchemeVatArt311_312, .exemptArt298_3cToF, false, none, none, none, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 0, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplyUnderSpecialSchemeArt311To313 := true,
        specialSchemeKindArt311To313 := some .secondHandMarginArt312,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.deniedMarginSchemeArt312_10, .exemptArt298_3cToF, false, some 0, some 0, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, supplierUsesCashVat := true,
        supplyUnderSpecialSchemeArt311To313 := true, specialSchemeKindArt311To313 := none,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := filJune, prescriptionEndDay := prescEnd
      } = .value ⟨.missingSpecialSchemeClassificationArt311To313, .exemptArt298_3cToF, false, none, none, none,
        [.inputFact "f_special_scheme_kind_art311_to313" []]⟩) ∧
    -- 6c. Item C: HG 71(3) empty-claim (y-unpaid-no, old-no-new, y-stale-no) & multi-year tranches (400 in 2026 denied, 600 in 2030 preserved)
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 0, previouslyClaimedVatBaseBani := 0,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.deferredPendingPaymentArt297_2_3, .exemptArt298_3cToF, true, some 0, some 100000, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 40000, previouslyClaimedVatBaseBani := 40000,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.deferredPendingPaymentArt297_2_3, .exemptArt298_3cToF, true, some 0, some 60000, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 100000,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 1, 31⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.alreadyFullyDeductedInPriorReturn, .exemptArt298_3cToF, true, some 0, some 0, some 0, []⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        cumulativePaidVatBani := some 100000, previouslyClaimedVatBaseBani := 0,
        latestPaymentDate := some ⟨2030, 6, 20⟩,
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 6, 30⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.missingCashVatPaymentHistoryByYear, .exemptArt298_3cToF, true, none, none, none,
        [.inputFact "f_all_newly_claimed_settled_in_latest_payment_year" []]⟩) ∧
    (evalArt298VehicleDeduction {
        inputVatBani := 100000, capFacts := taxiCap, allocation := .taxableOrZeroRated,
        taxpayerRegisteredArt316 := true, buyerUsesCashVat := true,
        unclaimedPaymentTranches := some [⟨⟨2026, 6, 20⟩, 40000⟩, ⟨⟨2030, 6, 20⟩, 60000⟩],
        vatExigibleDate := exDate, formalitiesMetDay := some (ymd 2026 6 15),
        returnFilingDate := ⟨2030, 6, 30⟩, prescriptionEndDay := prescEnd,
        hg71_3RegisteredMailNotificationSent := some false
      } = .value ⟨.partiallyDeniedLateTrancheArt301_3, .exemptArt298_3cToF, true, some 60000, some 0, some 0, []⟩) := by
  decide +kernel

end RoFiscal.Articles.Art298
