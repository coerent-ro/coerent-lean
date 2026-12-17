-- ABOUTME: Computes ordinary Romanian group CIT, international relief and jurisdictional Pillar Two charges.
-- ABOUTME: Checks dated statutory evidence, exact monetary arithmetic, allocation invariants and source digests.
import RoFiscal.Core.Verdict
import RoFiscal.BatchC.Provenance
import RoFiscal.Generated.CF.T01
import RoFiscal.Generated.CF.T02

namespace RoFiscal.L2.CitIntlPillar2_SpecB_Astra
open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

/- Fiscal Code amounts are RON. Pillar Two thresholds use EUR-equivalent amounts after
Art. 2(3) conversion. Calculations use exact rationals. A blocked outcome requests a
missing source fact or identifies an inconsistent input. Periods are fiscal ordinals where
specified, civil dates elsewhere. The snapshot is the consolidated law of 2026-12-10. -/

private def bindV (v : Verdict α) (next : α → Verdict β) : Verdict β :=
  match v with
  | .value x => next x
  | .blocked b => .blocked b
  | .ask q yes no => .ask q (bindV yes next) (bindV no next)
private def required (a p : Nat) : Option α → Verdict α
  | none => .blocked (.missing [.historicalText a p])
  | some x => .value x
private def pos (x : Rat) := max 0 x
def citRate : Rat := 16/100
def cit (profit : Rat) := pos profit * citRate

structure Civil where
  year : Nat
  month : Nat
  day : Nat
deriving DecidableEq, Repr
def Civil.valid (d : Civil) : Bool := d.year > 0 && validDate d.year d.month d.day
def Civil.serial (d : Civil) := ymd d.year d.month d.day
def Civil.monthsLater (d : Civil) (months : Nat) : Civil :=
  let n := 12*d.year + (d.month-1) + months
  let m := n % 12 + 1
  ⟨n / 12, m, min d.day (daysInMonth (n / 12 : Nat) m)⟩

/- FISCAL GROUP. The topology describes documented relationships under Art. 42^2.
Parent/PE anchors need no holding in themselves. For each subsidiary the evidence is the
lowest qualifying share maintained throughout the evidenced interval, including indirect
and common-owner holdings. Each row concerns the same identified controlling owner.
The percentages for participation and votes are alternative tests. -/
inductive GroupRoute where
  | domesticParent | romanianIndividual | foreignCommonOwner | foreignCompanyWithPE
deriving DecidableEq, Repr
inductive MemberRole where
  | parent | subsidiary | designatedPE
deriving DecidableEq, Repr
structure Holding where
  ownerId : Nat
  participationPct : Rat
  votesPct : Rat
  continuousFrom : Civil
deriving DecidableEq, Repr
def chainShare (pathFractions : List Rat) := pathFractions.foldl (· * ·) 1
structure Member where
  id : Nat
  role : MemberRole
  art42_2LegalFormAndResidence : Bool
  holding : Option Holding
  citArt13abe : Bool
  paymentSystem : Nat
  fiscalCalendar : Nat
  otherGroup : Bool
  micro : Bool
  art18 : Bool
  dissolutionOrLiquidation : Bool
deriving DecidableEq, Repr
structure Election where
  route : GroupRoute
  controllingOwnerId : Nat
  controllingOwnerJurisdictionQualifies : Bool
  responsibleMemberId : Nat
  signedJointApplication : Bool
  fraudOrEvasionPurpose : Bool
  filed : Civil
  fiscalYearAtFiling : FiscalYear
  nextFiscalYearStart : Civil
  members : List Member
deriving DecidableEq, Repr

private def ownershipOK (e : Election) (m : Member) : Verdict Bool :=
  if m.role != .subsidiary then .value true else
  bindV (required 4202 1 m.holding) fun h =>
    if !h.continuousFrom.valid || h.participationPct < 0 || h.participationPct > 100 ||
        h.votesPct < 0 || h.votesPct > 100 then .blocked (.conflict 4202 4203)
    else .value (h.ownerId == e.controllingOwnerId && max h.participationPct h.votesPct ≥ 75 &&
      h.continuousFrom.serial ≤ e.filed.serial &&
      (h.continuousFrom.monthsLater 12).serial ≤ e.nextFiscalYearStart.serial)
private def allKnown (xs : List (Verdict Bool)) : Verdict Bool :=
  if xs.contains (.value false) then .value false
  else xs.foldr (fun v acc => bindV v fun ok => if ok then acc else .value false) (.value true)
def electGroup (e : Election) : Verdict Bool :=
  if !e.filed.valid || !e.nextFiscalYearStart.valid || !(e.members.map (·.id)).Nodup ||
      e.filed.serial < e.fiscalYearAtFiling.startDay || e.filed.serial ≥ e.fiscalYearAtFiling.endDayExcl ||
      e.fiscalYearAtFiling.endDayExcl != e.nextFiscalYearStart.serial then
    .blocked (.conflict 4202 4203)
  else
    let ids := e.members.map (·.id)
    let parents := e.members.filter (·.role == .parent)
    let pes := e.members.filter (·.role == .designatedPE)
    let topology := match e.route with
      | .domesticParent => parents.map (·.id) == [e.controllingOwnerId] && pes.isEmpty
      | .foreignCompanyWithPE => parents.isEmpty && pes.length == 1
      | _ => parents.isEmpty && pes.isEmpty
    let same := fun (m : Member) => e.members.all fun n =>
      n.paymentSystem == m.paymentSystem && n.fiscalCalendar == m.fiscalCalendar
    if e.members.length < 2 || !ids.contains e.responsibleMemberId ||
        e.members.any (fun m => m.id == e.responsibleMemberId && m.role == .designatedPE) ||
        !topology || !e.controllingOwnerJurisdictionQualifies || e.fraudOrEvasionPurpose ||
        !e.signedJointApplication || e.filed.serial + 60 > e.nextFiscalYearStart.serial ||
        !(e.members.all fun m => m.art42_2LegalFormAndResidence && m.citArt13abe && same m &&
          !m.otherGroup && !m.micro && !m.art18 && !m.dissolutionOrLiquidation) then .value false
    else allKnown (e.members.map (ownershipOK e))

/-- Opening balances belong to a single owner. Fiscal ordinal is the starting FY year,
including modified years. Art. 31(7) retains the remaining seven-year lifetime of pre-2024 losses. -/
structure Loss where
  origin : Nat
  amount : Rat
deriving DecidableEq, Repr
structure Recovery where
  used : Rat
  closing : List Loss
deriving DecidableEq, Repr
private def insertVintage (v : Loss) : List Loss → List Loss
  | [] => [v]
  | x :: xs => if v.origin ≤ x.origin then v :: x :: xs else x :: insertVintage v xs

private def draw (cap : Rat) : List Loss → Recovery
  | [] => ⟨0, []⟩
  | l :: ls =>
    let take := min cap l.amount
    let rest := draw (cap-take) ls
    ⟨take + rest.used, if take < l.amount then {l with amount := l.amount-take} :: rest.closing else rest.closing⟩
def recover (year : Nat) (profit : Rat) (opening : List Loss) : Verdict Recovery :=
  if year < 2024 then .blocked (.outOfScope 3101)
  else if opening.any (fun l => l.amount < 0 || l.origin ≥ year) then .blocked (.conflict 3101 3107)
  else
    let live := opening.filter fun l => year ≤ l.origin + (if l.origin < 2024 then 7 else 5)
    .value (draw (pos profit * 7/10) (live.foldr insertVintage []))

structure MemberPeriod where
  memberId : Nat
  fiscalResult : Rat
  openingPreGroup : List Loss
  communicatedReliefs : Rat
deriving DecidableEq, Repr
structure MemberClose where
  memberId : Nat
  afterOwnLosses : Rat
  ringFenced : Recovery
deriving DecidableEq, Repr
structure Consolidation where
  members : List MemberClose
  consolidatedResult : Rat
  groupLosses : Recovery
  newGroupLoss : Rat
  taxBeforeRelief : Rat
  taxPayable : Rat
deriving DecidableEq, Repr

/-- YTD calculation from opening-year balances. Final annual group loss is recognized once. -/
def consolidate (firstYear year : Nat) (annualFinal : Bool) (rows : List MemberPeriod)
    (groupOpening : List Loss) : Verdict Consolidation :=
  if rows.length < 2 || !(rows.map (·.memberId)).Nodup || firstYear > year ||
      rows.any (fun m => m.communicatedReliefs < 0 || m.openingPreGroup.any (·.origin ≥ firstYear)) ||
      groupOpening.any (·.origin < firstYear) then .blocked (.conflict 4205 4207)
  else
    let closes := rows.foldr (fun m acc =>
      bindV (recover year m.fiscalResult m.openingPreGroup) fun recov =>
      bindV acc fun tail => .value (⟨m.memberId,m.fiscalResult-recov.used,recov⟩ :: tail))
      (.value [] : Verdict (List MemberClose))
    bindV closes fun ms =>
      let net := (ms.map (·.afterOwnLosses)).sum
      bindV (recover year net groupOpening) fun g =>
        let gross := cit (net-g.used)
        .value ⟨ms,net,g,if annualFinal then pos (-net) else 0,gross,
          pos (gross - (rows.map (·.communicatedReliefs)).sum)⟩

/-- A direct holding has one edge. Parallel paths must represent documented, disjoint
rights in the issuer; the parcel identifier denotes those rights. Capital and votes are
calculated separately. All fractions are lower bounds over the same continuous interval. -/
structure OwnershipParcel where
  parcelId : Nat
  edgeFractions : List Rat
deriving DecidableEq, Repr
def indirectPct (parcels : List OwnershipParcel) : Verdict Rat :=
  if !(parcels.map (·.parcelId)).Nodup || parcels.any (fun p => p.edgeFractions.isEmpty ||
      p.edgeFractions.any (fun v => v < 0 || v > 1)) then .blocked (.conflict 4202 1)
  else
    let pct := 100 * (parcels.map fun p => chainShare p.edgeFractions).sum
    if pct > 100 then .blocked (.conflict 4202 1) else .value pct
def documentedHolding (owner : Nat) (since : Civil) (capital votes : List OwnershipParcel) :
    Verdict Holding :=
  bindV (indirectPct capital) fun a => bindV (indirectPct votes) fun v =>
    if !since.valid then .blocked (.conflict 4202 1) else .value ⟨owner,a,v,since⟩

/-- Computes an unchanged roster within a five-FY election or renewal. The group's
original inception remains the dividing line for its pre-group losses after renewal.
Changed rosters must be assessed under the entry/exit provisions before consolidation. -/
def assessElectedGroup (e : Election) (originalStart year : Nat) (continuouslyEligible annualFinal : Bool)
    (periods : List MemberPeriod) (groupOpening : List Loss) : Verdict Consolidation :=
  bindV (electGroup e) fun eligible =>
    let start := e.nextFiscalYearStart.year
    if !eligible || !continuouslyEligible || year < start || year ≥ start+5 then .blocked (.outOfScope 4203)
    else if originalStart > start || (start-originalStart)%5 != 0 ||
        periods.length != e.members.length ||
        !(e.members.all fun m => periods.any (·.memberId == m.id)) then .blocked (.conflict 4203 4205)
    else consolidate originalStart year annualFinal periods groupOpening

theorem indirect_holdings_respect_dimension_and_identity :
    documentedHolding 7 ⟨2025,1,1⟩ [⟨1,[0.90,0.85]⟩] [⟨2,[0.20]⟩] =
      .value ⟨7,76.5,20,⟨2025,1,1⟩⟩ ∧
    indirectPct [⟨1,[0.40]⟩,⟨1,[0.40]⟩] = .blocked (.conflict 4202 1) := by decide +kernel

inductive ExitReason where
  | losesCondition | sale (retainedSharePct : Rat) | statutoryDissolution
  | qualifyingReorganization | voluntaryEnd
deriving DecidableEq, Repr
inductive Reassessment where
  | none | departingAndResponsible | allAndResponsible
deriving DecidableEq, Repr
structure ExitEffect where
  reassessFromInception : Reassessment
  nextFYInsteadOfNextQuarter : Bool
  amendmentsAndStatutoryAccessories : Bool
deriving DecidableEq, Repr
def exitEffect (completedFYs remainingMembers : Nat) (reason : ExitReason) : Verdict ExitEffect :=
  match reason with
  | .sale p => if p < 0 || p > 100 then .blocked (.conflict 4208 3) else
      if completedFYs ≥ 5 || p < 25 || p ≥ 75 then .value ⟨.none,false,false⟩
      else .value ⟨if remainingMembers ≥ 2 then .departingAndResponsible else .allAndResponsible,false,true⟩
  | .statutoryDissolution | .qualifyingReorganization => .value ⟨.none,false,false⟩
  | .voluntaryEnd => .value ⟨if completedFYs < 5 then .allAndResponsible else .none,true,completedFYs < 5⟩
  | .losesCondition => if completedFYs ≥ 5 then .value ⟨.none,false,false⟩
      else .value ⟨if remainingMembers ≥ 2 then .departingAndResponsible else .allAndResponsible,false,true⟩

/-- Signed differences permit both additional liabilities and corrective decreases.
Inputs are recomputed YTD endpoint liabilities for each affected taxpayer, excluding accessories. -/
def correctiveDifference (recomputed originallyDeclared : Rat) := recomputed - originallyDeclared
theorem corrective_reconciles (a b : Rat) : correctiveDifference a b + b = a := Rat.sub_add_cancel ..

/- CROSS-BORDER CIT. Art. 36 attributes a distinct enterprise's arm's-length income and expenses.
Art. 37 pools only establishments of one foreign legal entity at its designated Romanian PE.
Art. 38 separately taxes Romanian property, resource and certain share disposals. -/
structure PE where
  ownerId : Nat
  establishmentId : Nat
  attributableRevenue : Rat
  deductibleAttributedExpense : Rat
  armLengthAdjustment : Rat
deriving DecidableEq, Repr
def peResult (p : PE) := p.attributableRevenue - p.deductibleAttributedExpense + p.armLengthAdjustment
def romanianPE (owner designated : Nat) (sites : List PE) (earlierTitleVIWithholding : Rat) : Verdict Rat :=
  if !(sites.map (·.establishmentId)).Nodup || !sites.any (·.establishmentId == designated) ||
      earlierTitleVIWithholding < 0 || sites.any (fun p => p.ownerId != owner ||
        p.attributableRevenue < 0 || p.deductibleAttributedExpense < 0) then .blocked (.conflict 3602 3701)
  else .value (pos (cit ((sites.map peResult).sum) - earlierTitleVIWithholding))
inductive RomanianSource where
  | propertyOrAssociatedRight | naturalResources | shares (art23i : Bool) (treatyResidenceProved : Bool)
      (applicableTreaty : Bool) (romaniaMayTax : Option Bool)
deriving DecidableEq, Repr
def taxableArt38 : RomanianSource → Verdict Bool
  | .propertyOrAssociatedRight | .naturalResources => .value true
  | .shares true .. => .value false
  | .shares false true true right => required 38 1 right
  | .shares false .. => .value true

inductive ForeignRoute where
  | treatyCredit | exemptTreatyPE | noApplicableTreaty
  | romanianPEofEEA (bothEEASourceAndResidence doubleTaxed exchangeInstrumentIfNeeded : Bool)
deriving DecidableEq, Repr
structure ForeignBucket where
  country : Nat
  source : Nat
  route : ForeignRoute
  domesticTaxableBase : Rat
  foreignTaxPaid : Rat
  paidFY : Nat
  paymentDocument : Option Bool
deriving DecidableEq, Repr
structure CreditResult where
  credit : Rat
  foreignTaxUnused : Rat
  exemptPEProfit : Rat
deriving DecidableEq, Repr

/-- One complete country/base bucket: PE profit under Romanian rules, or the relevant
withholding income. Sub-buckets require a separate source limitation under the applicable treaty.
The Art. 39(6) ceiling is per foreign state. Each bucket is computed before domestic CIT is capped. -/
def ordinaryCredit (base paid : Rat) := min (pos paid) (cit base)
def foreignCredits (year : Nat) (domesticCIT : Rat) (buckets : List ForeignBucket)
    (separateSourcesUnderTreaty : Bool) : Verdict CreditResult :=
  let keys := buckets.map fun b => (b.country, if separateSourcesUnderTreaty then b.source else 0)
  if !keys.Nodup || domesticCIT < 0 || buckets.any (fun b => b.foreignTaxPaid < 0 || b.paidFY != year) then
    .blocked (.conflict 39 6)
  else
    let credits := buckets.foldr (fun b acc =>
      let eligible := match b.route with
        | .treatyCredit => true
        | .romanianPEofEEA a c d => a && c && d
        | _ => false
      if !eligible || b.foreignTaxPaid == 0 then acc else
        bindV (required 39 6 b.paymentDocument) fun doc =>
          if !doc then acc else bindV acc fun prior => .value (prior + ordinaryCredit b.domesticTaxableBase b.foreignTaxPaid))
      (.value (0 : Rat))
    bindV credits fun gross =>
      let used := min domesticCIT gross
      .value ⟨used,(buckets.map (·.foreignTaxPaid)).sum - used,
        ((buckets.filter (·.route == .exemptTreatyPE)).map (·.domesticTaxableBase)).sum⟩

theorem credit_bounded_by_paid (base paid : Rat) : ordinaryCredit base paid ≤ pos paid := by
  unfold ordinaryCredit
  grind
theorem credit_conservation (paid used : Rat) : paid - used + used = paid := Rat.sub_add_cancel ..

/- REINVESTED PROFIT. Ordinary annual/quarterly Art. 22 asset track, distinct from the
dual education programme in (1^1). Financial leasing qualifies on the same conditions.
Generic patents and licences have no blanket eligibility under (1). -/
inductive Asset where
  | technological2_1 | computerOrPeripheral | cashControlOrBilling2_2_9
  | qualifyingProductionProcessing | qualifyingRetooling | software | softwareUseRight
  | patent | otherLicence | other
deriving DecidableEq, Repr
def Asset.qualifies : Asset → Bool
  | .patent | .otherLicence | .other => false
  | _ => true
inductive Depreciation where | ordinary | accelerated | superaccelerated
deriving DecidableEq, Repr
structure Investment where
  asset : Asset
  newAsset : Bool
  commissioned : Bool
  inEconomicActivity : Bool
  eligibleCostCommissioned : Rat
  periodGrossBookProfit : Rat
  priorBookProfitAlreadyRelieved : Rat
  ytdCITBeforeExemption : Rat
  priorExemptionUsed : Rat
  depreciation : Depreciation
  eligible2026AcceleratedPeriod : Bool
deriving DecidableEq, Repr
structure Relief where
  qualifyingBase : Rat
  exemptTax : Rat
  remainingCIT : Rat
deriving DecidableEq, Repr
def reinvest (i : Investment) : Verdict Relief :=
  if i.eligibleCostCommissioned < 0 || i.priorBookProfitAlreadyRelieved < 0 ||
      i.ytdCITBeforeExemption < 0 || i.priorExemptionUsed < 0 then .blocked (.conflict 22 3)
  else
    let available := pos (i.ytdCITBeforeExemption - i.priorExemptionUsed)
    let assetOK := i.asset.qualifies && i.newAsset && i.commissioned && i.inEconomicActivity
    let acceleratedOK := i.eligible2026AcceleratedPeriod &&
      (i.asset == .technological2_1 || i.asset == .computerOrPeripheral)
    if !assetOK then .value ⟨0,0,available⟩
    else if i.depreciation == .superaccelerated || (i.depreciation == .accelerated && !acceleratedOK) then
      .blocked (.conflict 22 9)
    else
      let investable := min i.eligibleCostCommissioned (pos (i.periodGrossBookProfit-i.priorBookProfitAlreadyRelieved))
      let tax := min available (cit investable)
      .value ⟨tax/citRate, tax, available-tax⟩

/-- Art. 26(1)(a) deductible legal reserve ceiling. Art. 22(5) allocates the relieved profit
less its actual legal-reserve portion, limited by year-end accounting profit, even if CIT was
relieved earlier. Year-end loss entails no reserve and no reversal merely because of that loss. -/
def legalReserveCeiling (bookProfitPlusCIT paidInCapital existingLegalReserve : Rat) : Rat :=
  min (pos bookProfitPlusCIT * 5/100) (pos (paidInCapital/5-existingLegalReserve))
def art22YearEndReserve (relievedProfit legalPortion yearEndBookProfit : Rat) : Verdict Rat :=
  if relievedProfit < 0 || legalPortion < 0 || legalPortion > relievedProfit then .blocked (.conflict 22 5)
  else .value (min (relievedProfit-legalPortion) (pos yearEndBookProfit))
inductive Disposal where
  | ordinary | lawfulReorganization | liquidationOrBankruptcy | documentedDestructionLoss
  | theftWithJudicialEvidence | defectiveAndReplacedWithEvidence | statutoryRemoval
deriving DecidableEq, Repr
def art22Recapture (lifeMonths heldMonths taxPreviouslyExempt : Rat) (why : Disposal) : Verdict Rat :=
  if lifeMonths ≤ 0 || heldMonths < 0 || taxPreviouslyExempt < 0 then .blocked (.conflict 22 8)
  else .value (if why == .ordinary && heldMonths < min (lifeMonths/2) 60 then taxPreviouslyExempt else 0)

/- TRANSFER PRICING. Art. 7(26) includes indirect/affiliated holdings, effective control,
common control and close relatives. Art. 11(4) delegates determination of central tendency
to procedure. An IQR/median is accepted only with an established applicable benchmarking
method. The opposite-side adjustment requires a documented domestic corresponding decision. -/
structure Interest where
  participationPct : Rat
  votePct : Rat
  effectiveControl : Bool
deriving DecidableEq, Repr
def Interest.valid (s : Interest) := 0 ≤ s.participationPct && s.participationPct ≤ 100 &&
  0 ≤ s.votePct && s.votePct ≤ 100
def Interest.controls (s : Interest) := s.effectiveControl || max s.participationPct s.votePct ≥ 25
structure Affiliation where
  spousesOrRelativesToThirdDegree : Bool
  inEitherDirection : Interest
  commonOwnerInFirst : Interest
  commonOwnerInSecond : Interest
deriving DecidableEq, Repr
def affiliated (a : Affiliation) : Verdict Bool :=
  if ![a.inEitherDirection,a.commonOwnerInFirst,a.commonOwnerInSecond].all Interest.valid then
    .blocked (.conflict 7 26)
  else .value (a.spousesOrRelativesToThirdDegree || a.inEitherDirection.controls ||
    (a.commonOwnerInFirst.controls && a.commonOwnerInSecond.controls))
structure Benchmark where
  lowerQuartile : Rat
  median : Rat
  upperQuartile : Rat
deriving DecidableEq, Repr
inductive TPDecision where
  | noAdjustment | adjustOutsideRange | estimateMissingDocumentation
deriving DecidableEq, Repr
structure TPAdjustment where
  sellerProfitDelta : Rat
  buyerProfitDelta : Option Rat
deriving DecidableEq, Repr
def domesticCorresponding (sellerDelta : Rat) : TPAdjustment := ⟨sellerDelta,some (-sellerDelta)⟩
def transferPrice (a : Affiliation) (observed : Rat) (ruling : TPDecision)
    (supportedBenchmark : Option Benchmark) (domesticCorrespondingDecision : Bool) : Verdict TPAdjustment :=
  bindV (affiliated a) fun linked =>
    if !linked || ruling == .noAdjustment then .value ⟨0,some 0⟩ else
    bindV (required 11 4 supportedBenchmark) fun b =>
      if b.median < b.lowerQuartile || b.upperQuartile < b.median then .blocked (.conflict 11 4)
      else
        let delta := if ruling == .estimateMissingDocumentation ||
            observed < b.lowerQuartile || b.upperQuartile < observed then b.median-observed else 0
        .value (if domesticCorrespondingDecision then domesticCorresponding delta else ⟨delta,none⟩)
theorem corresponding_conserves (d : Rat) :
    (domesticCorresponding d).buyerProfitDelta.map (fun x => d+x) = some 0 := by
  change some (d + -d) = some 0
  congr 1
  grind

/- PILLAR TWO. Four preceding FYs in order, inclusive revenue of excluded entities.
The ordinary scope test assumes an established group with four prior FYs. Art. 37 reorganizations need separate history. Days/365 is rounded
to four decimal places BEFORE multiplication. A twelve-month leap FY keeps the full threshold. -/
structure PriorFY where
  twelveMonths : Bool
  days : Nat
  consolidatedRevenueEUR : Rat
deriving DecidableEq, Repr
def scopeThreshold (y : PriorFY) : Rat :=
  let factor : Rat := if y.twelveMonths then 1 else
    (((2*y.days*10000 + 365)/(2*365) : Nat) : Rat)/10000
  (pillar2ThresholdEur : Rat)*factor
def thresholdInLei (thresholdEUR : Rat) (previousDecemberECBMean : Option Rat) : Verdict Rat :=
  bindV (required 2 3 previousDecemberECBMean) fun fx =>
    if fx ≤ 0 then .blocked (.conflict 2 3) else .value (thresholdEUR*fx)
inductive Exclusion where
  | ordinary | governmentInternationalNonprofitOrPension | ultimateFundOrRealEstateVehicle
  | owned95ActivityTest (pct : Rat) (qualifyingActivity : Bool)
  | owned85IncomeTest (pct : Rat) (qualifyingIncome : Bool)
deriving DecidableEq, Repr
def entityExcluded (e : Exclusion) (electIn : Bool) : Bool :=
  match e with
  | .ordinary => false
  | .governmentInternationalNonprofitOrPension | .ultimateFundOrRealEstateVehicle => true
  | .owned95ActivityTest pct activity => !electIn && pct ≥ 95 && activity
  | .owned85IncomeTest pct income => !electIn && pct ≥ 85 && income
private def validExclusion : Exclusion → Bool
  | .owned95ActivityTest p _ | .owned85IncomeTest p _ => 0 ≤ p && p ≤ 100
  | _ => true
def inScope (isRomanianConstituent isMNEOrLargeDomestic : Bool) (e : Exclusion) (electIn : Bool)
    (preceding : List PriorFY) : Verdict Bool :=
  if !isRomanianConstituent || !isMNEOrLargeDomestic then .value false
  else if !validExclusion e then .blocked (.conflict 2 4)
  else if entityExcluded e electIn then .value false
  else if preceding.length != 4 then .blocked (.missing [.historicalText 2 1])
  else if preceding.any (fun y => y.days == 0 || y.consolidatedRevenueEUR < 0) then .blocked (.conflict 2 2)
  else .value ((preceding.filter fun y => y.consolidatedRevenueEUR ≥ scopeThreshold y).length ≥ 2)

/-- Basis points, first payroll and then assets. Art. 52's Romanian wording specifies FYs
starting on 31 December. For other starts in the transition we expose the literal reading
and the calendar-year-table reading, requiring an explicit choice when amounts differ. -/
def tableRates (year : Nat) : Nat × Nat :=
  match year with
  | 2023 => (1000,800) | 2024 => (980,780) | 2025 => (960,760) | 2026 => (940,740)
  | 2027 => (920,720) | 2028 => (900,700) | 2029 => (820,660) | 2030 => (740,620)
  | 2031 => (660,580) | 2032 => (580,540) | _ => (500,500)
inductive Art52Reading where | literalDecember31 | annualRow
deriving DecidableEq, Repr
def ratesOn (start : Civil) (reading : Option Art52Reading) : Verdict (Nat × Nat) :=
  if !start.valid || start.serial < ymd 2023 12 31 then .blocked (.outOfScope 5701)
  else if (start.month == 12 && start.day == 31) || start.year > 2032 then .value (tableRates start.year)
  else match reading with
    | none => .blocked (.disputed 5201)
    | some .literalDecember31 => .value (500,500)
    | some .annualRow => .value (tableRates start.year)

/-- Net eligible payroll excludes capitalization and shipping. Net eligible assets exclude
assets for sale, lease or investment and shipping. Art. 32 uses average opening/closing
carrying values; inputs are after jurisdiction/PE allocation and entity exclusions. -/
structure Substance where
  eligiblePayroll : Rat
  eligibleOpeningAssets : Rat
  eligibleClosingAssets : Rat
deriving DecidableEq, Repr
def substanceExclusion (start : Civil) (reading : Option Art52Reading) (electedOmission : Bool)
    (s : Substance) : Verdict Rat :=
  if s.eligiblePayroll < 0 || s.eligibleOpeningAssets < 0 || s.eligibleClosingAssets < 0 then
    .blocked (.conflict 32 5)
  else if !start.valid || start.serial < ymd 2023 12 31 then .blocked (.outOfScope 5701)
  else if electedOmission then .value 0
  else bindV (ratesOn start reading) fun (pay,asset) =>
    .value ((s.eligiblePayroll*pay + ((s.eligibleOpeningAssets+s.eligibleClosingAssets)/2)*asset)/10000)

structure Jurisdiction where
  adjustedCoveredTaxes : Rat
  netQualifiedIncome : Rat
  substanceExclusionAmount : Rat
  additionalCurrentTopUp : Rat
deriving DecidableEq, Repr
def minRate : Rat := (pillar2MinEtrPct : Rat)/100
def effectiveRate (j : Jurisdiction) : Option Rat :=
  if j.netQualifiedIncome > 0 then some (j.adjustedCoveredTaxes/j.netQualifiedIncome) else none
def excessProfit (net sbie : Rat) : Rat := pos (net-sbie)
def percentage (etr : Rat) : Rat := pos (minRate-etr)
def grossTopUp (j : Jurisdiction) : Rat :=
  let baseCharge := match effectiveRate j with
    | some etr => percentage etr * excessProfit j.netQualifiedIncome j.substanceExclusionAmount
    | none => 0
  pos (baseCharge+j.additionalCurrentTopUp)
def jurisdictionalTopUp (j : Jurisdiction) (qualifiedDomesticTax : Rat) : Verdict Rat :=
  if j.substanceExclusionAmount < 0 || j.additionalCurrentTopUp < 0 || qualifiedDomesticTax < 0 then
    .blocked (.conflict 31 3)
  else .value (pos (grossTopUp j-qualifiedDomesticTax))
theorem more_sbie_less_excess (n x y : Rat) (h : x ≤ y) : excessProfit n y ≤ excessProfit n x := by
  unfold excessProfit pos
  grind
theorem higher_etr_lower_rate (a b : Rat) (h : a ≤ b) : percentage b ≤ percentage a := by
  unfold percentage pos
  grind

/-- Art. 34 annual election. A prior year with no qualifying entities is excluded from
the denominator; unknown records are distinct from evidenced absence. Current year is required. -/
structure GlobeYear where
  revenueEUR : Rat
  incomeEUR : Rat
deriving DecidableEq, Repr
inductive PriorStatus where | absent | known (figures : GlobeYear) | unknown
deriving DecidableEq, Repr
def deMinimis (elected ordinaryConstituents : Bool) (current : GlobeYear) (one two : PriorStatus) :
    Verdict Bool :=
  if !elected || !ordinaryConstituents then .value false
  else if one == .unknown || two == .unknown then .blocked (.missing [.historicalText 34 2])
  else
    let ys := current :: ([one,two].filterMap fun | .known g => some g | _ => none)
    let count : Rat := ys.length
    .value ((ys.map (·.revenueEUR)).sum < (pillar2DeMinimisRevEur : Rat)*count &&
      (ys.map (·.incomeEUR)).sum < (pillar2DeMinimisProfitEur : Rat)*count)

structure SafeHarbour where
  startDate : Civil
  endInclusive : Civil
  elected : Bool
  qualifiedCbcrOrDomesticFinancials : Bool
  excludedUnderArt36 : Bool
  priorBreachWithPresence : Bool
  revenueEUR : Rat
  adjustedPbtEUR : Rat
  simplifiedCoveredTaxesEUR : Rat
  substanceWithDisclosures : Option Rat
deriving DecidableEq, Repr
def cbcr (f : SafeHarbour) : Verdict Bool :=
  let start := f.startDate
  let stop := f.endInclusive
  if !start.valid || !stop.valid || stop.serial < start.serial then .blocked (.conflict 36 11)
  else if !f.elected || !f.qualifiedCbcrOrDomesticFinancials || f.excludedUnderArt36 ||
      f.priorBreachWithPresence || start.serial < ymd 2023 12 31 || start.serial > ymd 2026 12 31 ||
      stop.serial > ymd 2028 6 30 then .value false
  else
    let hurdle : Rat := if start.year < 2025 then 15/100 else if start.year == 2025 then 16/100 else 17/100
    if (f.revenueEUR < 10000000 && f.adjustedPbtEUR < 1000000) ||
        (f.adjustedPbtEUR > 0 && f.simplifiedCoveredTaxesEUR ≥ f.adjustedPbtEUR*hurdle) then .value true
    else bindV (required 36 10 f.substanceWithDisclosures) fun s =>
      if s < 0 then .blocked (.conflict 36 10) else .value (f.adjustedPbtEUR ≤ s)

/-- Aggregate on a single Art. 30 jurisdiction. Investment entities are excluded; stateless
entities need an individual pool. This evaluator receives already adjusted Art. 19–29 figures. -/
structure ConstituentFigures where
  id : Nat
  adjustedTax : Rat
  qualifiedResult : Rat
  investmentEntity : Bool
  stateless : Bool
deriving DecidableEq, Repr
def ordinaryPool (rows : List ConstituentFigures) (sbie additional : Rat) : Verdict Jurisdiction :=
  let eligible := rows.filter fun e => !e.investmentEntity
  if !(rows.map (·.id)).Nodup || sbie < 0 || additional < 0 then .blocked (.conflict 30 31)
  else if eligible.any (·.stateless) && eligible.length > 1 then .blocked (.conflict 30 4)
  else .value ⟨(eligible.map (·.adjustedTax)).sum,(eligible.map (·.qualifiedResult)).sum,sbie,additional⟩

inductive AccountingBasis where | localAccounts | groupArt19
deriving DecidableEq, Repr
def domesticBasis (sameLocalStandard sameFYAsGroup : Bool) : AccountingBasis :=
  if sameLocalStandard && sameFYAsGroup then .localAccounts else .groupArt19
/-- Input is a separately constituted domestic pool after Art. 18(3),(4) tax exclusions.
Each minority subgroup is assessed individually. Art. 18(7) charges the whole domestic amount. -/
def domesticTopUp (art18TransparentOrInvestment : Bool) (pool : Jurisdiction) : Verdict Rat :=
  if art18TransparentOrInvestment then .value 0 else jurisdictionalTopUp pool 0

/-- Art. 17(5) protects a qualifying domestic regime, with the Art. 33 exception.
Art. 17(6) adds the still-unpaid domestic charge back after four following FYs for MNEs. -/
def unpaidDomesticReversal (unpaid : Rat) (completedFollowingFYs : Nat) (purelyDomestic : Bool) : Verdict Rat :=
  if unpaid < 0 then .blocked (.conflict 17 6)
  else .value (if !purelyDomestic && completedFollowingFYs ≥ 4 then unpaid else 0)

structure ChargeOrder where
  domestic : Rat
  iir : Rat
  utprPool : Rat
  unallocated : Rat
deriving DecidableEq, Repr
/-- The outstanding amount remains explicit when a charging rule is inapplicable. -/
def settleResidual (domestic residual inclusionRatio : Rat) (applyUTPR : Bool) : ChargeOrder :=
  let iir := residual * inclusionRatio
  let afterIIR := residual - iir
  let utpr := if applyUTPR then afterIIR else 0
  ⟨domestic,iir,utpr,afterIIR-utpr⟩

theorem residual_accounted_for (domestic residual ratio : Rat) (applies : Bool) :
    let a := settleResidual domestic residual ratio applies
    a.iir + a.utprPool + a.unallocated = residual := by
  dsimp [settleResidual]
  grind

/-- IIR participation is the Art. 12 profit inclusion ratio after Art. 13 offsets, not
necessarily the legal shareholding. The Art. 16(3) wholly held UPE-interest condition
removes UTPR even if effective IIR ownership is below 100%. Foreign QDMTT is deducted
only if qualified under Art. 31(8). Domestic and ordinary pool calculations can differ. -/
def chargeOrder (start : Civil) (ordinary : Jurisdiction) (qualifiedDomestic : Rat)
    (domesticSafeHarbour : Bool) (uncollectedAdditionalArt33 : Rat) (netIIRRatio : Rat)
    (allUpeInterestUnderQualifiedIIR utprAppliesToGroup : Bool) : Verdict ChargeOrder :=
  if !start.valid || start.serial < ymd 2023 12 31 then .blocked (.outOfScope 5701)
  else if netIIRRatio < 0 || netIIRRatio > 1 || uncollectedAdditionalArt33 < 0 ||
      uncollectedAdditionalArt33 > ordinary.additionalCurrentTopUp then .blocked (.conflict 12 17)
  else bindV (jurisdictionalTopUp ordinary qualifiedDomestic) fun postDomestic =>
    let residual := if domesticSafeHarbour then uncollectedAdditionalArt33 else postDomestic
    .value (settleResidual qualifiedDomestic residual netIIRRatio
      (utprAppliesToGroup && !allUpeInterestUnderQualifiedIIR && start.serial ≥ ymd 2024 12 31))

structure UtprJurisdiction where
  id : Nat
  fullTimeEquivalent : Rat
  netTangibleAssets : Rat
  uncollectedPriorAllocation : Bool
deriving DecidableEq, Repr
def utprWeight (employees totalEmployees assets totalAssets : Rat) : Rat :=
  (employees/totalEmployees + assets/totalAssets)/2
/-- Arts. 16(5)–(9). Only qualified UTPR jurisdictions enter the input roster. FTEs
include eligible contractors, assets and staff of PEs belong to the PE jurisdiction.
Missing denominators block. When all shares would be suspended, (9) restores the pool. -/
def allocateUtpr (residual : Rat) (js : List UtprJurisdiction) : Verdict (List (Nat × Rat)) :=
  if residual < 0 || !(js.map (·.id)).Nodup ||
      js.any (fun j => j.fullTimeEquivalent < 0 || j.netTangibleAssets < 0) then .blocked (.conflict 16 5)
  else if residual == 0 then .value (js.map fun j => (j.id,0))
  else
    let allBlocked := js.all (·.uncollectedPriorAllocation)
    let active := js.filter fun j => allBlocked || !j.uncollectedPriorAllocation
    let staff := (active.map (·.fullTimeEquivalent)).sum
    let assets := (active.map (·.netTangibleAssets)).sum
    if staff == 0 || assets == 0 then .blocked (.disputed 1605)
    else .value (js.map fun j => (j.id, if allBlocked || !j.uncollectedPriorAllocation then
        residual * utprWeight j.fullTimeEquivalent staff j.netTangibleAssets assets else 0))


inductive Filing where
  | informationAndTopUp | nationalTopUpAndArt49 | singleDomesticFilerNotification
deriving DecidableEq, Repr
/-- Nominal calendar deadlines, counted from the last day inclusive of the reporting FY.
The Art. 48(9),(10) first-application distinction is separate from the Art. 55 transition year. -/
def filingDeadline (lastDay : Civil) (kind : Filing) (art51Transition firstApplication : Bool) :
    Verdict Civil :=
  if !lastDay.valid then .blocked (.conflict 48 55)
  else .value (lastDay.monthsLater (match kind with
    | .informationAndTopUp => if art51Transition then 18 else 15
    | .nationalTopUpAndArt49 => if firstApplication then 18 else 15
    | .singleDomesticFilerNotification => if firstApplication then 12 else 6))

/-- End-to-end ordinary jurisdiction settlement. This ordinary calculation assumes any initial-phase Art. 53 exceptions
have been assessed separately. The ordinary and qualifying domestic pools carry separately prepared financial figures. A Romanian operator using national accounts
may have a different QDMTT base. Confirmed elected exemptions short-circuit calculation. -/
structure PillarAssessment where
  start : Civil
  scopeArt2 : Verdict Bool
  deMinimisArt34 : Verdict Bool
  cbcrArt36 : Verdict Bool
  ordinary : Jurisdiction
  domestic : Option Jurisdiction
  domesticSafeHarbour : Bool
  additionalUncollectedArt33 : Rat
  netParentRatio : Rat
  fullUpeInterestUnderIIR : Bool
  utprApplies : Bool
deriving DecidableEq, Repr
def assessPillar (f : PillarAssessment) : Verdict ChargeOrder :=
  if !f.start.valid || f.start.serial < ymd 2023 12 31 then .blocked (.outOfScope 5701)
  else bindV f.scopeArt2 fun inGroup =>
    if !inGroup then .value ⟨0,0,0,0⟩
    else if f.deMinimisArt34 == .value true || f.cbcrArt36 == .value true then .value ⟨0,0,0,0⟩
    else bindV f.deMinimisArt34 fun exempt =>
      if exempt then .value ⟨0,0,0,0⟩ else bindV f.cbcrArt36 fun safe =>
      if safe then .value ⟨0,0,0,0⟩ else bindV (match f.domestic with
        | none => .value 0
        | some pool => domesticTopUp false pool) fun qdmtt =>
      chargeOrder f.start f.ordinary qdmtt f.domesticSafeHarbour f.additionalUncollectedArt33
        f.netParentRatio f.fullUpeInterestUnderIIR f.utprApplies

/-- Art. 42^5(4^2) annual allocation of the group's actual Art. 22 relief back to members. -/
def allocateGroupReinvestedRelief (claims : List Rat) (used : Rat) : Verdict (List Rat) :=
  if claims.any (· < 0) || used < 0 || claims.sum < used then .blocked (.conflict 4205 22)
  else if claims.sum == 0 then .value (claims.map fun _ => 0)
  else .value (claims.map fun x => used*x/claims.sum)

/-- Art. 42^4: membership lost in a quarter takes effect next quarter; a qualifying
reorganization follows its event date. Notification of those changes is due in 15 days.
Art. 42^6 and 42^9–10 obligations attach to the responsible company and individual members. -/
structure GroupDuties where
  responsibleCompany : Nat
  individualReturnsAndTransferPricingFiles : List Nat
  jointlyLiableForMembershipPeriod : List Nat
  annualGroupReturnRequired : Bool
deriving DecidableEq, Repr
def groupDuties (e : Election) : Verdict GroupDuties :=
  bindV (electGroup e) fun qualifies =>
    if !qualifies then .blocked (.outOfScope 4203)
    else .value ⟨e.responsibleMemberId,e.members.map (·.id),e.members.map (·.id),true⟩

/-- At ordinary dissolution after five FYs the responsible company inherits the unexpired
consolidated ledger, preserving vintages; before that Art. 42^8 controls the reassessment. -/
def ordinaryDissolutionLedger (completedFYs responsibleId : Nat) (groupClosing : List Loss) :
    Verdict (Nat × List Loss) :=
  if completedFYs < 5 then .blocked (.outOfScope 4208)
  else .value (responsibleId,groupClosing)

/-- Art. 42^8 amended assessment of one cumulative comparison period. The reconstituted
standalone ledger can contain individual losses from years previously consolidated.
A surviving group must exclude the departing member before recomputing its own liability.
Summing successive YTD differences would double count prior instalments. -/
structure ReopenedMember where
  period : MemberPeriod
  standaloneOpening : List Loss
  exits : Bool
  originalStandaloneCIT : Rat
deriving DecidableEq, Repr
structure Correction where
  standaloneDifferences : List (Nat × Rat)
  responsibleGroupDifference : Rat
deriving DecidableEq, Repr
def recalculateTerm (firstYear year : Nat) (members : List ReopenedMember)
    (reconstructedSurvivingGroupOpening : List Loss) (originalGroupCIT : Rat) : Verdict Correction :=
  let exiting := members.filter (·.exits)
  let survivors := members.filter fun m => !m.exits
  if year < firstYear || members.length < 2 || !(members.map (fun m => m.period.memberId)).Nodup ||
      members.any (fun m => m.originalStandaloneCIT < 0 || m.period.communicatedReliefs < 0) ||
      exiting.isEmpty || survivors.length == 1 || originalGroupCIT < 0 then .blocked (.conflict 4208 4205)
  else
    let revisions := exiting.foldr (fun m acc =>
      bindV (recover year m.period.fiscalResult m.standaloneOpening) fun loss =>
      bindV acc fun tail =>
        let newTax := pos (cit (m.period.fiscalResult-loss.used)-m.period.communicatedReliefs)
        .value ((m.period.memberId,correctiveDifference newTax m.originalStandaloneCIT) :: tail))
      (.value [] : Verdict (List (Nat × Rat)))
    bindV revisions fun rs =>
      let remaining := if survivors.isEmpty then .value 0 else
        bindV (consolidate firstYear year false (survivors.map (·.period)) reconstructedSurvivingGroupOpening)
          fun g => .value g.taxPayable
      bindV remaining fun g => .value ⟨rs,correctiveDifference g originalGroupCIT⟩

/-- Art. 36(4) tracks source-period amounts until a PE duration is established.
The treaty duration, or the domestic six-month duration in its absence, is tested
by the evidence provider. The statutory comparator is strictly exceeded. -/
inductive PEDuration where | pendingAtYearEnd | durationNotExceeded | exceeded
deriving DecidableEq, Repr
inductive PEDisposition where | awaitNextYear | outsidePE | assessFromStart (due : Rat)
deriving DecidableEq, Repr
def delayedPE (duration : PEDuration) (owner designated : Nat) (fromStart : List PE)
    (priorWithholding : Rat) : Verdict PEDisposition :=
  match duration with
  | .pendingAtYearEnd => .value .awaitNextYear
  | .durationNotExceeded => .value .outsidePE
  | .exceeded => bindV (romanianPE owner designated fromStart priorWithholding) fun due =>
      .value (.assessFromStart due)

/-- Art. 36 concerns inward PE taxation. For an outward PE Art. 39(2),(7) determines
the treaty credit or profit exemption. Art. 39(3)–(5) separately addresses a Romanian PE
of an EU/EEA-resident company. Amounts returned here concern Romanian tax only. -/
def outwardPE (year country : Nat) (treatyMethod : Option ForeignRoute) (profit foreignPaid : Rat)
    (document : Option Bool) : Verdict Rat :=
  bindV (required 39 1 treatyMethod) fun route =>
    match route with
    | .exemptTreatyPE => .value 0
    | .romanianPEofEEA .. => .blocked (.conflict 39 3)
    | _ =>
      bindV (foreignCredits year (cit profit) [⟨country,0,route,profit,foreignPaid,year,document⟩] false)
        fun relief => .value (cit profit-relief.credit)

inductive RomanianParent where
  | ultimate
  | intermediateThirdCountry (qualifiedUpe qualifiedControllingIntermediateInThirdCountry : Bool)
  | intermediateExcludedUpe (qualifiedControllingIntermediate : Bool)
  | partlyOwned (whollyOwnedByAnotherQualifiedPartlyOwnedParent : Bool)
deriving DecidableEq, Repr
def iirApplies : RomanianParent → Bool
  | .ultimate => true
  | .intermediateThirdCountry upe intermediate => !upe && !intermediate
  | .intermediateExcludedUpe intermediate => !intermediate
  | .partlyOwned higher => !higher
/-- Arts. 8–13 for an otherwise in-scope, low-tax constituent and a Romanian parent.
The offset is the parent's attributable share already payable by intermediate parents.
The parent's own low-tax liability is included in full when Art. 12(3)(a) applies. -/
def parentIIR (tier : RomanianParent) (isParentOwnTax : Bool)
    (entityTopUp qualifiedProfit profitOfOtherOwners lowerTierOffset : Rat) : Verdict Rat :=
  if !iirApplies tier then .value 0
  else if entityTopUp < 0 || lowerTierOffset < 0 then .blocked (.conflict 12 13)
  else if isParentOwnTax then
    if lowerTierOffset != 0 then .blocked (.conflict 12 13) else .value entityTopUp
  else if qualifiedProfit ≤ 0 || profitOfOtherOwners < 0 || profitOfOtherOwners > qualifiedProfit then
    .blocked (.disputed 1202)
  else
    let own := entityTopUp * (qualifiedProfit-profitOfOtherOwners)/qualifiedProfit
    if lowerTierOffset > own then .blocked (.conflict 12 13) else .value (own-lowerTierOffset)

/-- Art. 14: a third-country UPE without a qualified IIR or an excluded UPE.
Art. 15: a low-tax third-country UPE outside a qualified IIR covering itself and domestic
constituents. Investment entities are outside both routes. Art. 57(2) gates the start. -/
def utprApplicable (start : Civil) (isMNE investmentEntity thirdCountryUpe excludedUpe
    qualifiedUpeIIR lowTaxUpe iirCoversUpeAndLocalGroup : Bool) : Bool :=
  start.valid && start.serial ≥ ymd 2024 12 31 && isMNE && !investmentEntity &&
    (excludedUpe || (thirdCountryUpe && (!qualifiedUpeIIR || (lowTaxUpe && !iirCoversUpeAndLocalGroup))))

theorem corrective_and_parent_cases :
    recalculateTerm 2025 2026 [⟨⟨1,100,[],0⟩,[],true,0⟩,⟨⟨2,-40,[],0⟩,[],true,0⟩] [] 9.6 =
      .value ⟨[(1,16),(2,0)],-9.6⟩ ∧
    parentIIR .ultimate false 100 200 50 25 = .value 50 ∧
    parentIIR (.intermediateThirdCountry true false) false 100 200 50 0 = .value 0 ∧
    utprApplicable ⟨2024,12,30⟩ true false true false false true false = false ∧
    outwardPE 2026 9 (some .treatyCredit) 100 30 (some true) = .value 0 := by decide +kernel

/- Source digests. The 78 lane pins below are independent literals from the manifest,
rehash-checked against the permitted Fiscal Code JSON. Supporting Art. 7, 17, 26 and 31
pins are separate. A one-bit change must fail even when the article and paragraph resolve. -/
def fresh (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a => !a.repealed && (if c.para == 0 then a.textSha == c.textSha else
      match a.paras.find c.para with
      | none => false
      | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha)

def laneTitle1 : List Cite := [
  ⟨1100, 100, 0xaa479bb6bb44401409f963294afce3264c49299eb314093cea35916603d884f5⟩,
  ⟨1100, 200, 0x392adac0d8d7d272df937615f773560589c43609f35faf5210d7fb78699d1869⟩,
  ⟨1100, 300, 0xd3c1a7a1aff119f74fb01d99074f3432500d44095b7dae54d96de830c89ca7d5⟩,
  ⟨1100, 400, 0x55edb4666e980632c5bb3dd9040d1f8dee1a383cadc262f3eda4938c0f2aa36c⟩,
  ⟨1100, 500, 0x95c482ade175433ca601cc6739a09cebde22400a957ef857567146d8e7381a0d⟩,
  ⟨1100, 600, 0xc7916f5c4fe507bcadea8f78c1e999e6dc159c783c3f3566bff40b695b930dcc⟩,
  ⟨1100, 700, 0xad25f0fa3c980856a6498db3547d9aff695ce2f9e821ac1c200b6170c79f5f1c⟩,
  ⟨1100, 800, 0x6de86c7419bf6820646ffb6ff01903af7381f8250abf3ba9f307aca5c63620d2⟩,
  ⟨1100, 900, 0xa45528b8f0eaa21d5ae390446711d3ff6e400d81af8bc5f37c4739ff4a277e43⟩,
  ⟨1100, 1000, 0x445911e3f2ddd9efdffd04a6bac66418479605563a7089c03be55c78dac2e0df⟩,
  ⟨1100, 1100, 0x3c200047886dd2ede939b3c7cff8d58826eaac1e74e1c3f3115015bae4052606⟩,
  ⟨1100, 1200, 0x2d9d3c40befef53b596c7e64554d9679137ff536abb410d766ec8633859336a6⟩,
  ⟨1100, 1300, 0x7c74b02c588671b786e65d3c6a4e634e1cba7b777d2f08ef80b9d2c03c5bf047⟩
]

def laneTitle2 : List Cite := [
  ⟨2200, 100, 0xf16cf565818e42c3dd5a9b2a6b1f2ff0d240864e590e6df1d6b45043a256fcbf⟩,
  ⟨2200, 101, 0x66b1e56956785b30aa47fcd356c5bd6888cf0d8afcadb18afbfecff6fa11fc88⟩,
  ⟨2200, 200, 0xe5e959481c2374a23a026fbb707dfb5228cdad71a938e4f8167bb4c18fe0d380⟩,
  ⟨2200, 300, 0x8927d4cb4f0794cbb65f1cf0f470991c7e8816e3b1317ac6ec15358028ca133e⟩,
  ⟨2200, 400, 0xde50678b42efb75a81bece288e00abf931e8f5c078d7114550671349307388b7⟩,
  ⟨2200, 500, 0x48c583d21bf204562e114df44942406a0da2d7df63967a030267e66f087bb335⟩,
  ⟨2200, 600, 0x6a3514814884ef277a3251d5aa0bc7d711513220157898e28cd8846f959219b4⟩,
  ⟨2200, 700, 0x51836972ac425bc337d2ee691150553480cfe38e9de851516fc8c966f41114b3⟩,
  ⟨2200, 800, 0xa59105c30877ce3e8459a6effbe79d4fbfad55bb8d58533cae54cf67e3c43d06⟩,
  ⟨2200, 900, 0x67a7bba81bc129f159b3266ee5a1dc30fc0892a4b8d56bbc3291050a03a7041e⟩,
  ⟨2200, 1000, 0xc9672f25c0ee572f297f1e14616719c06492409bc589da94741521b466e7f524⟩,
  ⟨3600, 100, 0x901c456caaf78d5a2902dd32ca5db9af16b4c8e089008d858236908d55058370⟩,
  ⟨3600, 200, 0x6c04f03d736669c2d1fc8c06d54c37f0ad3889e84fd5faf7b6bc1f3179cd48ea⟩,
  ⟨3600, 300, 0xd2aed0499fb7ff9c7d1bc77a6d69be2d43e4bb97f93cbc7ad368b4bc91a07cf8⟩,
  ⟨3600, 400, 0xac5c4a15aaceef98ad403b9f31724c8de6b4fc177dc1198ecd2f972152841fca⟩,
  ⟨3600, 500, 0x8471116ad237f01c44229586caf39f75a9b2d0617c8881b990e4a186903fdf13⟩,
  ⟨3700, 100, 0x34b22cf24e9a0d14395a0e86b689f7c985333e0c359ec4dcbd431d0905c53110⟩,
  ⟨3700, 200, 0xb1c896fc59e8dafd65a58a87fa3274b28ce6953b73c700aade01c32d0c51f1f9⟩,
  ⟨3700, 300, 0xbf9f029eba79df145fecd41a5f350c32d049d6494924b92eb7a2bc9d18fb824d⟩,
  ⟨3700, 400, 0xca1b0ecb3f5be635a72bb831ce1038211e4478466c9fbf2ee6d631121a799049⟩,
  ⟨3700, 500, 0xd816084cf21d5842701c5f5a6fc746ef33258280baece6de85f225b00db70c79⟩,
  ⟨3800, 100, 0x7f6eb79089533ede60bfeeee0393031cefd791b645faf2af503841dec02a10e0⟩,
  ⟨3800, 200, 0xb5e5f404d8ae81a4e9ace003ae5e2f6fb6cf37496e8e3470be7ff5cc7b601062⟩,
  ⟨3900, 100, 0xb5ed4c1b98d3516dcc4e14bb7f18508bd41c156c1af04c486fbf4fe679932d55⟩,
  ⟨3900, 200, 0xa268aaee9b23e29dbf75fe10a74af3017723e282acc554a5613a962904e0f6dd⟩,
  ⟨3900, 300, 0x90ac3e7b74315861db38b0c14a5dc79902c3e3a5536054c31ad0241bb5fc6e55⟩,
  ⟨3900, 400, 0x6b17da3acfda044663d4ccef5070040d6afdec8efb0ab8167ed5877a992ba3bd⟩,
  ⟨3900, 500, 0x7555420c63bea0ab95b1cb838d268b40b3ac6c1bfb5fd15736928014c3df9fd3⟩,
  ⟨3900, 600, 0x7c3f563c5714bc4be316fc9710d1602dfe75c16c5ef4d334e9edac8c2bdd0325⟩,
  ⟨3900, 700, 0xe3dc9590d0c64b4ea0902ba261953baa8a880becf55be39df464d68d086302e7⟩,
  ⟨4201, 0, 0x377317a4d385ee0b0e99d3b6621b011dfd06297d9f9f6648dde5be442d7c1833⟩,
  ⟨4202, 0, 0xbeb59d0cd9bb7ae04593202811da58091ee2bdc3d2e741e1380c6d2b7e5bf5a7⟩,
  ⟨4203, 100, 0x1be95559fe043c05d1333d371411bde8b3c09fda49335506abaf5184370dbd8f⟩,
  ⟨4203, 200, 0xe4df32fc9ef6f2778d85203bfd61e29e13aad990ab50d99752609be3e3c4ccd3⟩,
  ⟨4203, 300, 0xc853b25f90da075a5c9e62a4eb9bb8c1fd348f13d2d439c4b8eb0aec31319d38⟩,
  ⟨4203, 500, 0x49fa4cd26e3f02b14239e299137405074dea3defb33aefcf4f657bb21b688bd3⟩,
  ⟨4203, 600, 0x4aaae2ab5ab363faf062b72531dc18120a17c051b0d3d4104c4f43cd53819a71⟩,
  ⟨4204, 100, 0xff3cb1238c2d8545742a58ad51814a873abf84327f4dbee91391844389857e72⟩,
  ⟨4204, 200, 0xfd163db605513f40d7eda58a13b9c790c83986c73f44ad8dfb8712e4b9daddef⟩,
  ⟨4204, 300, 0x4a0dd54776a250e33a80cf21ba179c0b78d0c96ccdb2f58c7be9682ed75c7439⟩,
  ⟨4204, 400, 0xf8dc320d5d4f78e8e84804c338b114e009e82c687941fb4ebfa1fe8df739e260⟩,
  ⟨4205, 100, 0xeffcbd171b4956fdfc7963965cea9c534c0695a52e449a8662d345970a27e321⟩,
  ⟨4205, 200, 0x654b6b4345b48f8e02008e050eaea66ad03f09ab50c1f991826672b6c496aa46⟩,
  ⟨4205, 300, 0x39dafcd0cef7dd92b47038e50ac73f910c2277555eeea7399da965ea1f533215⟩,
  ⟨4205, 400, 0xca56e4addf75f480fb9579e8e233a18f31b3b0bb5c434bda567430db9cdc1873⟩,
  ⟨4205, 401, 0xe38ffed09aaccfc7ed9fd14ad263dd890aedbf29ba0a75509b6b21b54c993ad7⟩,
  ⟨4205, 402, 0xe11ae2851cf89f6ba80d008667168308aa80377036ca6ffe3f03040e49fe9d69⟩,
  ⟨4205, 500, 0x24386f642f19953d41a8a0a4cf780badd1c59f8710c10ae41646981391d52b92⟩,
  ⟨4206, 0, 0xba9622684df493f337188e73940601e50a8d22e60c112c7be393951375bcbc2f⟩,
  ⟨4207, 100, 0xd204f52e1bed1ab3729b6f836c95ae7c9dfe5567bfd5bc35696fd60d714fccbd⟩,
  ⟨4207, 200, 0x307a50ccf4c458848184143d96b6cd577b8aefbafc28f24292f9301deea99849⟩,
  ⟨4207, 201, 0xad441afa3d01b3e78075a53022c06ad464ca05c2db5cf398d046109608c8a683⟩,
  ⟨4207, 300, 0x070e3687996f6765a92c04f6958724cf8fd77f0bc3a35e4a77c582b0f5812b7d⟩,
  ⟨4208, 100, 0xa34bb1b7a1913367a0041b60d27abbb2f185e74e88bd3b1d6097e377068563c5⟩,
  ⟨4208, 200, 0x545888f6f98cd61d2381abeee2d6b2c448db317a846aaac590e3def2439b327f⟩,
  ⟨4208, 300, 0xba80e4c8033082332bd8da4e4156215e045d6984aa64eb3fc204868009987573⟩,
  ⟨4208, 400, 0x4abc4066d8d10838db00fb88200c3e8770f55c573d5463a38a7ee79fa9f46abb⟩,
  ⟨4208, 500, 0x1d85dccf92d31996ddbd9b51ee67952d9fc155fc4fdaeefee4a13e32d8ab8115⟩,
  ⟨4209, 100, 0x11a82142c2c1800df9e18ddde12c045eeba12cb2254068e6f5ad0684246bbdcd⟩,
  ⟨4209, 200, 0x1c64dc2da0ffab370d30985df8fab8a95ea8e1d64c9cf08884580017e17882c0⟩,
  ⟨4209, 300, 0x99d9c29359544dd77a29b46f54351a94f191c97e131b0ad46e77560d42ed792b⟩,
  ⟨4209, 400, 0xe308a9d169f988cc2c76c490c9718594e13d274c911cd5e8b11b78626955afc7⟩,
  ⟨4209, 500, 0xc35e981a8662d42fdc3d1f22be427d50c737d6fcee514622aa0e95ef8d391396⟩,
  ⟨4210, 0, 0x7b997d2d306a3475443fef94936a9878a9a996f7798c62d0863926218d5621cc⟩,
  ⟨4211, 0, 0x07b84ae43b5444f458bf33a09ba5624a52d63fe49ccd6f0bff2902c730ce30bb⟩
]

def supportTitle1 : List Cite := [
  ⟨700, 0, 0x4c3296bf69028f4277f9e13da00dafd2a8732c0f2eb1dc568e1f049d8e34c5ad⟩
]

def supportTitle2 : List Cite := [
  ⟨1700, 0, 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b⟩,
  ⟨2600, 100, 0x9464e2597291482116029d1abb277cfc1e9e40ac4bf166c812be31dd94c94cab⟩,
  ⟨3100, 100, 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902⟩,
  ⟨3100, 700, 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53⟩,
  ⟨3100, 800, 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89⟩
]

set_option maxRecDepth 8192 in
theorem fiscal_source_pins :
    laneTitle1.length + laneTitle2.length = 78 ∧
    (laneTitle1 ++ supportTitle1).all (fresh RoFiscal.Generated.CF.T01.tree) = true ∧
    (laneTitle2 ++ supportTitle2).all (fresh RoFiscal.Generated.CF.T02.tree) = true ∧
    laneTitle1.all (fun c => !fresh RoFiscal.Generated.CF.T01.tree {c with textSha := c.textSha ^^^ 1}) = true ∧
    laneTitle2.all (fun c => !fresh RoFiscal.Generated.CF.T02.tree {c with textSha := c.textSha ^^^ 1}) = true := by
  decide +kernel

theorem pillar_source_pin :
    batchCLawPins.any (fun p => p.actId == "legea_431_2023_pillar2" && p.docId == "277951" &&
      p.rawSha256 == 0x8785f7ed40a2fa3408febbcec7b5b865fe9551abf16711b257ea1a1ed061dac6 &&
      p.keyExtractSha256 == 0x6832f471649d420026331639eeac81682ec03458b08776a313bd12aae7512793) = true := by
  decide +kernel

section Witnesses

private def parentMember : Member := ⟨7,.parent,true,none,true,1,1,false,false,false,false⟩
private def subMember (pct : Rat) (since : Civil) : Member :=
  {parentMember with id := 8, role := .subsidiary, holding := some ⟨7,pct,0,since⟩}
private def election (sub : Member) : Election :=
  ⟨.domesticParent,7,true,7,true,false,⟨2025,11,2⟩,calendarFY 2025,⟨2026,1,1⟩,[parentMember,sub]⟩
theorem group_admission_boundaries :
    let s := subMember 75 ⟨2025,1,1⟩
    electGroup (election s) = .value true ∧ chainShare [3/4,1] = 3/4 ∧
    electGroup (election (subMember 74.99 ⟨2025,1,1⟩)) = .value false ∧
    electGroup (election (subMember 75 ⟨2025,1,2⟩)) = .value false ∧
    electGroup {election s with filed := ⟨2025,11,3⟩} = .value false ∧
    electGroup (election {s with holding := none}) = .blocked (.missing [.historicalText 4202 1]) ∧
    electGroup (election {s with micro := true}) = .value false ∧
    electGroup (election {s with dissolutionOrLiquidation := true}) = .value false ∧
    electGroup (election {s with fiscalCalendar := 2}) = .value false := by decide +kernel

theorem election_cycle_and_roster :
    let e := election (subMember 75 ⟨2025,1,1⟩)
    let rows : List MemberPeriod := [⟨8,-10,[],0⟩,⟨7,30,[],0⟩]
    bindV (assessElectedGroup e 2026 2030 true true rows []) (fun g => .value g.taxPayable) = .value 3.2 ∧
    assessElectedGroup e 2026 2031 true true rows [] = .blocked (.outOfScope 4203) ∧
    assessElectedGroup e 2026 2026 true true [⟨8,20,[],0⟩,⟨9,30,[],0⟩] [] =
      .blocked (.conflict 4203 4205) := by decide +kernel

theorem losses_ringfenced_and_fifo :
    let a : MemberPeriod := ⟨1,100,[⟨2024,90⟩,⟨2021,40⟩],0⟩
    let b : MemberPeriod := ⟨2,-10,[⟨2024,1000⟩],0⟩
    consolidate 2025 2026 true [a,b] [⟨2025,60⟩] =
      .value ⟨[⟨1,30,⟨70,[⟨2024,60⟩]⟩⟩,⟨2,-10,⟨0,[⟨2024,1000⟩]⟩⟩],20,
        ⟨14,[⟨2025,46⟩]⟩,0,0.96,0.96⟩ ∧
    recover 2030 100 [⟨2024,100⟩] = .value ⟨0,[]⟩ ∧
    recover 2029 100 [⟨2024,100⟩] = .value ⟨70,[⟨2024,30⟩]⟩ ∧
    allocateGroupReinvestedRelief [60,40] 50 = .value [30,20] := by decide +kernel

theorem exit_and_dissolution_boundaries :
    exitEffect 4 2 (.sale 25) = .value ⟨.departingAndResponsible,false,true⟩ ∧
    exitEffect 4 1 (.sale 24.99) = .value ⟨.none,false,false⟩ ∧
    exitEffect 4 1 .losesCondition = .value ⟨.allAndResponsible,false,true⟩ ∧
    exitEffect 4 0 .voluntaryEnd = .value ⟨.allAndResponsible,true,true⟩ ∧
    exitEffect 5 0 .voluntaryEnd = .value ⟨.none,true,false⟩ ∧
    ordinaryDissolutionLedger 5 7 [⟨2024,5⟩] = .value (7,[⟨2024,5⟩]) := by decide +kernel

private def abroad (country source : Nat) (taxable paid : Rat) : ForeignBucket :=
  ⟨country,source,.treatyCredit,taxable,paid,2026,some true⟩
theorem pe_and_credit_limits :
    romanianPE 8 1 [⟨8,1,100,10,5⟩,⟨8,2,70,100,0⟩] 3 = .value 7.4 ∧
    taxableArt38 (.shares false true true none) = .blocked (.missing [.historicalText 38 1]) ∧
    foreignCredits 2026 99 [abroad 1 1 100 30,abroad 2 1 100 2] false = .value ⟨18,14,0⟩ ∧
    foreignCredits 2026 10 [abroad 1 1 100 30,abroad 1 2 100 2] true = .value ⟨10,22,0⟩ ∧
    foreignCredits 2026 99 [{abroad 1 1 100 30 with route := .exemptTreatyPE}] false = .value ⟨0,30,100⟩ ∧
    foreignCredits 2026 99 [{abroad 1 1 100 30 with paymentDocument := none}] false =
      .blocked (.missing [.historicalText 39 6]) := by decide +kernel

private def software : Investment := ⟨.softwareUseRight,true,true,true,200,100,10,12,2,.ordinary,false⟩
theorem reinvestment_boundaries :
    reinvest software = .value ⟨62.5,10,0⟩ ∧
    reinvest {software with asset := .patent} = .value ⟨0,0,10⟩ ∧
    reinvest {software with asset := .computerOrPeripheral, depreciation := .accelerated, eligible2026AcceleratedPeriod := true} = .value ⟨62.5,10,0⟩ ∧
    legalReserveCeiling 100 100 19 = 1 ∧ art22YearEndReserve 62.5 1 70 = .value 61.5 ∧
    art22YearEndReserve 62.5 1 (-2) = .value 0 ∧ art22Recapture 144 59 10 .ordinary = .value 10 ∧
    art22Recapture 144 60 10 .ordinary = .value 0 ∧ art22Recapture 72 35 10 .theftWithJudicialEvidence = .value 0 := by
  decide +kernel

private def linked : Affiliation := ⟨false,⟨25,0,false⟩,⟨0,0,false⟩,⟨0,0,false⟩⟩
theorem arm_length_boundaries :
    affiliated {linked with inEitherDirection := ⟨24.99,0,false⟩} = .value false ∧
    transferPrice linked 80 .adjustOutsideRange (some ⟨90,100,110⟩) true = .value ⟨20,some (-20)⟩ ∧
    transferPrice linked 90 .adjustOutsideRange (some ⟨90,100,110⟩) false = .value ⟨0,none⟩ ∧
    transferPrice linked 80 .adjustOutsideRange none false = .blocked (.missing [.historicalText 11 4]) := by
  decide +kernel

theorem revenue_and_exclusion_boundaries :
    let short : PriorFY := ⟨false,182,373950000⟩
    let full : PriorFY := ⟨true,366,750000000⟩
    let small : PriorFY := ⟨true,365,0⟩
    scopeThreshold short = 373950000 ∧ scopeThreshold full = 750000000 ∧
    inScope true true .ordinary false [short,small,full,small] = .value true ∧
    inScope true true .ordinary false [{short with consolidatedRevenueEUR := 373949999},small,full,small] = .value false ∧
    inScope true true .ultimateFundOrRealEstateVehicle true [full,full,full,full] = .value false ∧
    thresholdInLei 750000000 (some 5) = .value 3750000000 := by decide +kernel

theorem substance_schedule_boundaries :
    ([2023,2024,2025,2026,2027,2028,2029,2030,2031,2032,2033].map tableRates) =
      [(1000,800),(980,780),(960,760),(940,740),(920,720),(900,700),(820,660),
       (740,620),(660,580),(580,540),(500,500)] ∧
    substanceExclusion ⟨2026,12,31⟩ none false ⟨100,50,150⟩ = .value 16.8 ∧
    substanceExclusion ⟨2026,1,1⟩ none false ⟨100,50,150⟩ = .blocked (.disputed 5201) ∧
    substanceExclusion ⟨2034,1,1⟩ none false ⟨100,50,150⟩ = .value 10 := by decide +kernel

private def harbour : SafeHarbour :=
  ⟨⟨2026,1,1⟩,⟨2026,12,31⟩,true,true,false,false,10000000,1000000,170000,some 0⟩
theorem elections_and_safe_harbours :
    deMinimis true true ⟨11000000,2000000⟩ (.known ⟨8000000,-100000⟩) .absent = .value true ∧
    deMinimis true true ⟨10000000,-5⟩ .absent .absent = .value false ∧
    deMinimis true true ⟨1,1000000⟩ .absent .absent = .value false ∧
    cbcr harbour = .value true ∧ cbcr {harbour with simplifiedCoveredTaxesEUR := 169999} = .value false ∧
    cbcr {harbour with simplifiedCoveredTaxesEUR := 0, substanceWithDisclosures := some 1000000} = .value true ∧
    cbcr {harbour with priorBreachWithPresence := true} = .value false ∧
    cbcr {harbour with startDate := ⟨2026,12,31⟩,endInclusive := ⟨2028,6,30⟩} = .value true ∧
    cbcr {harbour with endInclusive := ⟨2028,7,1⟩} = .value false := by decide +kernel

theorem top_up_and_priority_boundaries :
    let j : Jurisdiction := ⟨10,100,20,2⟩
    effectiveRate j = some (1/10) ∧ grossTopUp j = 6 ∧ jurisdictionalTopUp j 10 = .value 0 ∧
    jurisdictionalTopUp ⟨0,-10,0,2⟩ 0 = .value 2 ∧
    chargeOrder ⟨2026,1,1⟩ j 2 false 0 (3/4) false true = .value ⟨2,3,1,0⟩ ∧
    chargeOrder ⟨2026,1,1⟩ j 2 false 0 (3/4) true true = .value ⟨2,3,0,1⟩ ∧
    allocateUtpr 40 [⟨1,1,3,false⟩,⟨2,3,1,false⟩] = .value [(1,20),(2,20)] ∧
    allocateUtpr 40 [⟨1,1,3,true⟩,⟨2,3,1,false⟩] = .value [(1,0),(2,40)] ∧
    allocateUtpr 40 [⟨1,0,3,false⟩] = .blocked (.disputed 1605) ∧
    unpaidDomesticReversal 7 4 false = .value 7 ∧ unpaidDomesticReversal 7 4 true = .value 0 := by decide +kernel

theorem aggregation_and_harbour_priority :
    let j : Jurisdiction := ⟨10,100,20,2⟩
    let a : PillarAssessment :=
      ⟨⟨2026,1,1⟩,.value true,.value false,.value false,j,some ⟨13,100,0,0⟩,false,0,3/4,false,true⟩
    ordinaryPool [⟨1,10,110,false,false⟩,⟨2,0,-10,false,false⟩,⟨3,50,400,true,false⟩] 20 2 =
      .value j ∧ assessPillar a = .value ⟨2,3,1,0⟩ ∧
    assessPillar {a with deMinimisArt34 := .blocked (.disputed 3402), cbcrArt36 := .value true} =
      .value ⟨0,0,0,0⟩ ∧
    assessPillar {a with deMinimisArt34 := .ask (.businessPurpose 1) (.value true) (.value false)} =
      .ask (.businessPurpose 1) (.value ⟨0,0,0,0⟩) (.value ⟨2,3,1,0⟩) := by decide +kernel

theorem filing_boundaries :
    filingDeadline ⟨2024,12,31⟩ .informationAndTopUp true false = .value ⟨2026,6,30⟩ ∧
    filingDeadline ⟨2025,12,31⟩ .informationAndTopUp false false = .value ⟨2027,3,31⟩ ∧
    filingDeadline ⟨2025,12,31⟩ .nationalTopUpAndArt49 false true = .value ⟨2027,6,30⟩ ∧
    filingDeadline ⟨2025,12,31⟩ .singleDomesticFilerNotification false true = .value ⟨2026,12,31⟩ := by
  decide +kernel

end Witnesses
end RoFiscal.L2.CitIntlPillar2_SpecB_Astra
