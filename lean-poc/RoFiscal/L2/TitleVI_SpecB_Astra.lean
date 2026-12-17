-- ABOUTME: Independent snapshot specification of Romanian nonresident withholding, relief and settlements.
-- ABOUTME: Uses exact bani and distinguishes legal routing, missing evidence and cash actually withheld.
import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict

namespace RoFiscal.BlindTitleVIAstra
open RoFiscal.Core

/- Source: official Fiscal Code snapshot 2026-12-10, Arts. 221–264, raw HTML SHA-256
d61055e7bd9d2efb8bfb8fe77b584ea10e47e576bc6d8fbb8ac2548b8a630a23.
The computation covers 2026 current-cohort payments. Domestic investment-interest rates
assume the stated residence is established; an unsupported claim of EU residence is not a Home fact. Predicates such as treaty entitlement,
foreign legal form and continuous holding are evidenced transaction facts. The model does
not infer them from names or enumerate foreign treaty rates. All deadlines here are nominal
Title VI dates before CPF holiday adjustments. Exact liabilities precede declaration rounding. -/

structure Civil where
  year : Nat
  month : Nat
  day : Nat
  valid : validDate year month day = true
deriving DecidableEq, Repr

def Civil.serial (d : Civil) : Day := ymd d.year d.month d.day

/-- Calendar anniversary; a February 29 anniversary in a common year uses February 28. -/
def anniversary (d : Civil) (years : Nat) : Day :=
  ymd (d.year + years : Nat) d.month (min d.day (daysInMonth (d.year + years : Nat) d.month))

abbrev Bps := {n : Nat // n ≤ 10000}

/-- Stable local evidence codes for Core.Blocker.disputed. None denotes an unknown fact.
Known absence of a timely document instead selects domestic withholding under Art. 230(2). -/
inductive Need where
  | residence | treatyTerms | accountExchange | ownership | euDeclaration | contractAttestation
  | fixing | priorDividendRegime | armLengthSplit | treatyAbusePriority | limitation | election
deriving Repr, DecidableEq

def Need.code : Need → Nat
  | .residence => 2300201 | .treatyTerms => 2300101 | .accountExchange => 2240403
  | .ownership => 2290103 | .euDeclaration => 2300202 | .contractAttestation => 2550011
  | .fixing => 2240501 | .priorDividendRegime => 2240402 | .armLengthSplit => 2590002
  | .treatyAbusePriority => 2300102 | .limitation => 2300203 | .election => 2250002

def need (n : Need) : Verdict α := .blocked (.disputed n.code)

inductive Payee where | individual | legalEntity deriving DecidableEq, Repr
inductive Home where | eu | eeaOutsideEu | other deriving DecidableEq, Repr
inductive Source where | romanianResident | chargedToRomanianPE | other deriving DecidableEq, Repr
inductive Kind where
  | dividend | interest | royalty | commission | performance | management | board
  | service | independent | prize | liquidation | fiduciary
deriving DecidableEq, Repr

/-- Classifications must be made before applying a rate. Art. 223(2) PE attribution refers
to the recipient; a payer's PE bearing interest under 223(1)(c) is a different fact. -/
inductive Route where
  | gross (k : Kind) | titleII | titleIV | outsideRomanianSource | nonTaxable228
  | exempt229Domestic | transparentAllocation
deriving DecidableEq, Repr

structure SourceFacts where
  kind : Kind
  payer : Source
  payee : Payee
  performedInRomania : Bool
  /-- Includes the auxiliary services of the international transport under Art. 223(1)(k). -/
  internationalTransport : Bool := false
  /-- Art. 223(2)(a), incl. designated PE. -/
  recipientPEAttribution : Bool := false
  foreignPerformancePayer : Bool := false
  /-- Art. 223(1)(l), already tested against rolling periods, PE and the relevant convention. -/
  independentGrossScope : Bool

def classify (s : SourceFacts) : Route :=
  let netTitle := if s.payee == .individual then Route.titleIV else Route.titleII
  if s.recipientPEAttribution then netTitle else
  match s.kind with
  | .dividend | .liquidation =>
    if s.payer == .romanianResident then .gross s.kind else .outsideRomanianSource
  | .interest | .royalty | .commission | .management =>
    if s.payer != .other then .gross s.kind else .outsideRomanianSource
  | .board =>
    if s.payer != .romanianResident then .outsideRomanianSource
    else if s.payee == .individual then .titleIV else .gross .board
  | .performance =>
    if !s.performedInRomania then .outsideRomanianSource
    else if s.foreignPerformancePayer then netTitle else .gross .performance
  | .service =>
    if s.performedInRomania && !s.internationalTransport then .gross .service else .outsideRomanianSource
  | .independent =>
    if !s.performedInRomania then .outsideRomanianSource
    else if s.independentGrossScope then .gross .independent else netTitle
  | .prize => if s.performedInRomania then .gross .prize else .outsideRomanianSource
  | .fiduciary => .gross .fiduciary -- Preclassified Romanian Art. 223(1)(p) transfer; Art. 228 takes precedence.

/-- Art. 223(1)(o): distributions on liquidation/capital reduction, above the applicable
fiscal value. Caller determines the value of the securities and the nature of the return. -/
def liquidationTaxable (distributed fiscalValue : Nat) : Nat := distributed - fiscalValue

def exposedToFifty : Kind → Bool
  | .interest | .royalty | .commission | .management | .service | .independent | .liquidation => true
  | _ => false

def individualTen : Kind → Bool
  | .dividend | .board => false
  | _ => true

structure Holding where
  /-- Direct capital held throughout [since, payment], in basis points. -/
  share : Bps
  since : Civil
deriving DecidableEq, Repr

def qualifiesHolding (h : Holding) (minimum years : Nat) (atDay : Civil) : Bool :=
  minimum ≤ h.share.val && decide (anniversary h.since years ≤ atDay.serial)

inductive Affiliation where
  | payerOwnsRecipient (stake : Holding) | recipientOwnsPayer (stake : Holding)
  | euCommonParent (inPayer inRecipient : Holding)
deriving DecidableEq, Repr

def associatedForTwoYears (a : Affiliation) (d : Civil) : Bool :=
  match a with
  | .payerOwnsRecipient h | .recipientOwnsPayer h => qualifiesHolding h 2500 2 d
  | .euCommonParent x y => qualifiesHolding x 2500 2 d && qualifiesHolding y 2500 2 d

structure ParentFacts where
  /-- Art. 229(1)(c)1(i)–(iii) and 3: both forms, company taxes, residence, no third-state residence. -/
  qualifyingRecipient : Bool
  qualifyingPayer : Bool
  /-- True for direct receipt or a qualifying taxable EU PE under point 2. -/
  recipientOrTaxedPE : Bool
  genuineArrangement : Bool
  stake : Option Holding

structure RoyaltyFacts where
  /-- Arts. 255(1)–(8), 256–258 and 263: forms, tax status, beneficial owner,
  qualifying payer and PE nexus, no third-country PE, qualifying interest/royalty. -/
  qualifyingCompaniesAndPEs : Bool
  beneficialOwner : Bool
  noExcludedInstrument259 : Bool
  noAbuse260 : Bool
  /-- False means a separate determination of the arm's-length portion is required. -/
  whollyArmLength : Bool
  affiliation : Option Affiliation
  /-- Art. 255(11)–(14): evidence for this contract, incl. one-year validity,
  timely at source or accepted evidence on an in-time refund claim. -/
  attestedForThisAssessment : Option Bool

inductive EuClaim where
  | none | parent (f : ParentFacts) | interestRoyalty (f : RoyaltyFacts)
  | eeaDividend (satisfiesArt43 : Option Bool)

structure ResidentDoc where
  /-- Admissible issuing authority, original/legalised (electronic original allowed), translation. -/
  formalitiesMet : Bool
  covered : Window
  presented : Civil
  /-- Attested unchanged residence for the 60-day continuation. -/
  unchangedIntoNextYear : Bool

inductive Certificate where | unknown | absent | document (d : ResidentDoc)

def ResidentDoc.supports (d : ResidentDoc) (payment : Civil) (asOf : Day) : Bool :=
  let y := d.presented.year
  let jan := ymd (y + 1 : Nat) 1 1
  d.formalitiesMet && d.covered.wellFormed && decide (d.presented.serial ≤ asOf) &&
    (d.covered.contains payment.serial ||
      (d.unchangedIntoNextYear && d.covered.contains (ymd y 12 31) &&
       payment.year == y + 1 && decide (payment.serial < jan + 60)))

def docSupported (c : Certificate) (payment : Civil) (asOf : Day) : Option Bool :=
  match c with
  | .unknown => none | .absent => some false
  | .document d => some (d.supports payment asOf)

inductive Treaty where
  | noApplicableBenefit
  /-- Vetted rate cap for this particular recipient, instrument, income, date and treaty.
  A zero cap covers exclusive residence-state taxation. -/
  | verifiedCap (rate : Bps)
  | termsUnknown
deriving Repr

structure Facts where
  eventId : Nat
  date : Civil
  payee : Payee
  /-- Home is an established residence, independent of merely asserting a treaty rate. -/
  home : Home
  residentStateHasDTT : Bool
  /-- State of the payee's BANK ACCOUNT, independent of residence. -/
  accountStateExchanges : Option Bool
  artificialArt11 : Option Bool
  certificate : Certificate
  treaty : Treaty
  eu : EuClaim
  /-- Art. 230(2) beneficiary declaration supplied where applicable. -/
  declarationMet : Option Bool
  /-- Current 16% dividend distribution cohort independently established.
  Earlier interim distributions and modified-FY transitions require separate evidence. -/
  currentDividendCohort : Bool := false

inductive Basis where | gross | netGuaranteed deriving DecidableEq, Repr

private def bindV (v : Verdict α) (next : α → Verdict β) : Verdict β :=
  match v with
  | .value a => next a | .blocked b => .blocked b
  | .ask q a b => .ask q (bindV a next) (bindV b next)

private def euZero (f : Facts) (k : Kind) : Verdict Bool :=
  match f.eu with
  | .none => .value false
  | .parent p =>
    if k != .dividend || f.home != .eu || f.payee != .legalEntity || !p.qualifyingPayer ||
        !p.qualifyingRecipient || !p.recipientOrTaxedPE || !p.genuineArrangement then .value false
    else match p.stake with
      | none => need .ownership
      | some h => .value (qualifiesHolding h 1000 1 f.date)
  | .eeaDividend qualifies =>
    if k != .dividend || f.home != .eeaOutsideEu || f.payee != .legalEntity then .value false
    else match qualifies with | none => need .ownership | some b => .value b
  | .interestRoyalty p =>
    if !(k == .interest || k == .royalty) || f.home != .eu || f.payee != .legalEntity ||
        !p.qualifyingCompaniesAndPEs || !p.beneficialOwner || !p.noExcludedInstrument259 ||
        !p.noAbuse260 then .value false
    else if p.attestedForThisAssessment == some false then .value false
    else match p.affiliation with
      | none => need .ownership
      | some a =>
        if !associatedForTwoYears a f.date then .value false
        else if p.attestedForThisAssessment.isNone then need .contractAttestation
        else if !p.whollyArmLength then need .armLengthSplit
        else .value true

private def capFor (f : Facts) (basis : Basis) (domestic : Nat) : Verdict Nat :=
  -- HG 1/2016, Title VI point 18(5): domestic treatment of tax borne by the Romanian payer.
  if !f.residentStateHasDTT || basis == .netGuaranteed then .value domestic
  else match f.treaty with
    | .noApplicableBenefit => .value domestic
    | .termsUnknown => need .treatyTerms
    | .verifiedCap c =>
      -- Art. 224(4)(c), HG point 9(1) vs a claimed overriding treaty after an Art. 11 finding.
      -- Leave actual treaty/anti-abuse priority to an evidenced legal determination.
      if domestic == 5000 && c.val < domestic then need .treatyAbusePriority
      else .value (min domestic c.val)

private def withDocuments (f : Facts) (k : Kind) (basis : Basis) (asOf : Day)
    (domestic : Nat) : Verdict Nat :=
  let mayUseTreaty := f.residentStateHasDTT && basis == .gross &&
    (match f.treaty with | .noApplicableBenefit => false | _ => true)
  let claimsEU := match f.eu with | .none => false | _ => true
  if !mayUseTreaty && !claimsEU then .value domestic
  else match docSupported f.certificate f.date asOf with
    | none => need .residence
    | some false => .value domestic
    | some true =>
      if !claimsEU || f.declarationMet == some false then capFor f basis domestic
      else bindV (euZero f k) fun exempt =>
        if !exempt then capFor f basis domestic
        else if f.declarationMet.isNone then need .euDeclaration
        else if domestic == 5000 then need .treatyAbusePriority else .value 0

private def ordinaryRate (f : Facts) (k : Kind) : Nat :=
  if f.payee == .individual && (f.home == .eu || f.residentStateHasDTT) && individualTen k
  then 1000 else 1600

private def rates (f : Facts) (k : Kind) (basis : Basis) (asOf : Day) : Verdict Nat :=
  let ordinary := withDocuments f k basis asOf (ordinaryRate f k)
  if !exposedToFifty k || f.artificialArt11 == some false || f.accountStateExchanges == some true then ordinary
  else match f.accountStateExchanges with
    | none => need .accountExchange
    | some _ =>
      let special := withDocuments f k basis asOf 5000
      match f.artificialArt11 with
      | some true => special
      | some false => ordinary
      | none => Verdict.collapse (.ask (.artificialTransaction f.eventId) special ordinary)

/-- Monetary input in exact major units. The quote is the effective payment-day BNR fixing for
the same currency, expressed as RON × 10,000 per quoted block of foreign currency units. -/
structure Fixing where
  currency : Nat
  effectiveDay : Day
  units : Nat
  rate : BnrRate

inductive Price where
  | ron (bani : Nat)
  | foreign (currency : Nat) (major : Rat) (quote : Option Fixing)

def inBani (day : Day) : Price → Verdict Rat
  | .ron n => .value n
  | .foreign _ x none => if x < 0 then .blocked (.conflict 222 224) else need .fixing
  | .foreign c x (some q) =>
    if x < 0 || q.units == 0 || c != q.currency || day != q.effectiveDay then .blocked (.conflict 2245 2245)
    else .value (x * (q.rate.ron4 : Rat) / (100 * (q.units : Rat)))

structure Charge where
  grossBani : Rat
  rateBps : Nat
  taxBani : Rat
  paidToRecipientBani : Rat
deriving Repr, DecidableEq

/-- Contract arithmetic. A guaranteed net N means G - G*r = N; grossing up is not
a second tax prescribed by 224(5). Its FX day comes from 224(5); payer reporting from 231(1¹). -/
private def charge (n : Rat) (basis : Basis) (bps : Nat) : Charge :=
  let r := (bps : Rat) / 10000
  let g := if basis == .gross then n else n / (1 - r)
  ⟨g, bps, g*r, g-g*r⟩

/-- The accounting identity holds on every exact unrounded settlement, independently of rate selection. -/
theorem settlement_conserves_gross (n : Rat) (b : Basis) (bps : Nat) :
    (charge n b bps).paidToRecipientBani + (charge n b bps).taxBani = (charge n b bps).grossBani := by
  dsimp [charge]
  grind

inductive Assessment where
  | atSource
  /-- Later evidence must cover the original earning period. The prescription ruling and
  any required accepted contract evidence are supplied by the procedural layer. -/
  | reassess (asOf : Day) (withinLimitation : Option Bool)

/-- Principal monetary entry point for classified, current-cohort payments.
Art. 228/229 domestic non-taxability/exemption is asserted only after external classification.
Title II/IV and association allocations are separate computations, never zero-rated payments. -/
def assess (f : Facts) (route : Route) (basis : Basis) (p : Price)
    (phase : Assessment := .atSource) : Verdict Charge := Id.run do
  if f.date.year != 2026 then return .blocked (.outOfScope 2026)
  let asOf := match phase with | .atSource => f.date.serial | .reassess d _ => d
  if asOf < f.date.serial then return .blocked (.conflict 2302 2245)
  match phase with
  | .reassess _ none => return need .limitation
  | .reassess _ (some false) => return .blocked (.outOfScope 2304)
  | _ => pure ()
  let rate : Verdict Nat := match route with
    | .gross k =>
      if k == .dividend && !f.currentDividendCohort then need .priorDividendRegime
      else rates f k basis asOf
    | .outsideRomanianSource | .nonTaxable228 | .exempt229Domestic => .value 0
    | .titleII => .blocked (.outOfScope 2)
    | .titleIV => .blocked (.outOfScope 4)
    | .transparentAllocation => .blocked (.outOfScope 233)
  return bindV rate (fun b => bindV (inBani f.date.serial p) (fun n => .value (charge n basis b)))

/-- Arts. 225–227. Inputs are the tax actually withheld and the final tax already assessed
under the designated title, both in bani. Positive balance is due, negative is a refund claim.
The returned amount does not assert that a refund has been authorised or paid. -/
inductive NetTitle where | profitII | incomeIV deriving Repr, DecidableEq
structure NetSettlement where
  title : NetTitle
  assessedTax : Rat
  withholdingCredit : Rat
  balance : Rat
deriving Repr, DecidableEq

structure ElectionFacts where
  income : Kind
  payee : Payee
  home : Home
  hasDTT : Bool
  homeExchanges : Bool
  /-- Entitlement evidenced at filing, including a late certificate under 225/226(3).
  On a no-DTT route, verified residence in the qualifying state is required. -/
  residenceEstablished : Option Bool
  chapterVInterest : Bool
  elected : Bool

def regulariseNet (e : ElectionFacts) (finalTitle : NetTitle) (tax credit : Rat) : Verdict NetSettlement :=
  let euEea := e.home != .other
  let geo := if e.income == .performance then e.home == .eu || e.hasDTT
             else euEea && (e.hasDTT || e.homeExchanges)
  let permittedKind := (e.income == .interest && e.payee == .legalEntity && !e.chapterVInterest) ||
    (e.income == .independent && e.payee == .individual) || e.income == .performance
  let title := if e.payee == .legalEntity then NetTitle.profitII else NetTitle.incomeIV
  if !e.elected || !geo || !permittedKind then .blocked (.outOfScope 225)
  else if finalTitle != title || tax < 0 || credit < 0 then .blocked (.conflict 225 227)
  else match e.residenceEstablished with
    | none => need .election | some false => .blocked (.outOfScope 230)
    | some true => .value ⟨title, tax, credit, tax-credit⟩

/-- Signed relief under 230(2),(4), against the actual tax withheld; separate from 225–227. -/
def regulariseTreaty (f : Facts) (k : Kind) (basis : Basis) (p : Price)
    (asOf : Day) (inTime : Option Bool) (withheld : Nat) : Verdict Rat :=
  bindV (assess f (.gross k) basis p (.reassess asOf inTime))
    (fun c => .value (c.taxBani - (withheld : Rat)))

/-- Arts. 224(5)–(8) and 227. Supply the civil date of payment, account entry,
capitalisation or redemption as applicable; renewal constitutes a new deposit. -/
def monthlyDue (event : Civil) : Day :=
  if event.month == 12 then ymd (event.year + 1 : Nat) 1 25 else ymd event.year (event.month+1) 25

/-- First day of the following fiscal year, supplied by the FY layer. The exemption test
is on the previous year's last day, independently of any later dividend payment. -/
def unpaidDividendDue (nextFYStart : Civil) (qualifies229cOrC1AtClose : Option Bool) : Verdict (Option Day) :=
  if nextFYStart.day != 1 then .blocked (.outOfScope 2245)
  else match qualifies229cOrC1AtClose with
    | none => need .ownership | some true => .value none
    | some false => .value (some (ymd nextFYStart.year nextFYStart.month 25))

/-- Per beneficiary. Payer-borne tax is included; salary is outside the Art. 231 return. -/
def annualReturn231 (incomeYear : Nat) (withholdingRegime salary : Bool) : Option Day :=
  if withholdingRegime && !salary then
    some (ymd (incomeYear+1 : Nat) 2 (daysInMonth (incomeYear+1 : Nat) 2))
  else none

inductive WithholdingAgent where
  | incomePayer | designatedAssociate | romanianPayerForForeignTransparent
deriving DecidableEq, Repr

structure AnnualDisclosure where
  beneficiaryId : Nat
  agent : WithholdingAgent
  due : Day
deriving DecidableEq, Repr

/-- 231(1),(1¹), 233(2)(e)–(f), 234(2). One record per beneficiary per filer.
The contract's net guarantee changes the reported calculation but does not remove the filing. -/
def disclosure (year beneficiary : Nat) (agent : WithholdingAgent) (_basis : Basis)
    (underWithholding salary : Bool) : Option AnnualDisclosure :=
  (annualReturn231 year underWithholding salary).map (fun d => ⟨beneficiary, agent, d⟩)

/-- Arts. 235–237. Count the establishment and dissolution months, including partial ones. -/
def officeTax (firstMonth lastMonth : Nat) : Verdict Nat :=
  if firstMonth == 0 || 12 < lastMonth || lastMonth < firstMonth then .blocked (.conflict 236 237)
  else .value (150000 * (lastMonth+1-firstMonth)) -- 18,000 lei/year = 150,000 bani/month

def officeAnnualDue (y : Nat) := ymd y 2 (daysInMonth y 2)
def officeChangeDue (event : Civil) := event.serial + 30

/- Art. 232 provides a tax-paid certificate on request; it is not the residence evidence
above. Arts. 233–234 require partner-level allocation/designated filer or routing to II/IV.
Arts. 238–254 are repealed in this snapshot. Arts. 256–264 supply definitions, exclusions,
anti-abuse, other available relief, administrative rules and the list of company forms.
Treaty tables, external legal-form determinations, split non-arm's-length payments and
the prescription clock are outside this blind core. -/

/-- Source layer paired with the same payee as the rate layer. Special Art. 228 and 229
domestic exemptions are determined before calling this ordinary source entry point. -/
def assessSource (f : Facts) (s : SourceFacts) (basis : Basis) (price : Price) : Verdict Charge :=
  if f.payee != s.payee then .blocked (.conflict 223 224)
  else assess f (classify s) basis price

/-- Art. 255(15). Receipt of the request AND supporting information starts the one-year clock. -/
def interestRoyaltyRefundDeadline (completeRequest : Civil) : Day := anniversary completeRequest 1

section Witnesses

private def jul : Civil := ⟨2026, 7, 1, by decide⟩
private def yearStart : Civil := ⟨2026, 1, 1, by decide⟩
private def cert : ResidentDoc :=
  ⟨true, ⟨yearStart.serial, some (ymd 2027 1 1)⟩, yearStart, false⟩
private def company : Facts := {
  eventId := 91, date := jul, payee := .legalEntity, home := .eu, residentStateHasDTT := true
  accountStateExchanges := some true, artificialArt11 := some false, certificate := .document cert
  treaty := .noApplicableBenefit, eu := .none, declarationMet := some true, currentDividendCohort := true }
private def rateOf (f : Facts) (k : Kind) :=
  bindV (assess f (.gross k) .gross (.ron 10000)) (fun c => .value c.rateBps)
private def stake (s : Bps) (since : Civil) : Holding := ⟨s,since⟩
private def oneYear : Civil := ⟨2025,7,1,by decide⟩
private def twoYears : Civil := ⟨2024,7,1,by decide⟩
private def laterOne : Civil := ⟨2025,7,2,by decide⟩
private def laterTwo : Civil := ⟨2024,7,2,by decide⟩
private def parent (h : Option Holding) : EuClaim := .parent ⟨true,true,true,true,h⟩
private def ir (a : Option Affiliation) (attested : Option Bool := some true) : EuClaim :=
  .interestRoyalty ⟨true,true,true,true,true,a,attested⟩

theorem article224_rate_classes :
    rateOf company .dividend = .value 1600 ∧
    rateOf {company with payee := .individual} .royalty = .value 1000 ∧
    rateOf {company with payee := .individual, home := .other, residentStateHasDTT := false}
      .royalty = .value 1600 ∧
    rateOf {company with currentDividendCohort := false} .dividend = need .priorDividendRegime := by
  decide +kernel

theorem artificial_account_requires_both_facts :
    let high := {company with artificialArt11 := some true, accountStateExchanges := some false}
    rateOf high .management = .value 5000 ∧
    rateOf {high with artificialArt11 := some false} .management = .value 1600 ∧
    rateOf {high with accountStateExchanges := some true} .management = .value 1600 ∧
    rateOf high .dividend = .value 1600 ∧ rateOf high .performance = .value 1600 ∧
    rateOf {high with artificialArt11 := none} .management =
      .ask (.artificialTransaction 91) (.value 5000) (.value 1600) := by
  decide +kernel

theorem certificate_precedence_and_domestic_floor :
    let reduced := {company with treaty := .verifiedCap ⟨500,by decide⟩}
    rateOf reduced .royalty = .value 500 ∧
    rateOf {company with treaty := .verifiedCap ⟨2000,by decide⟩} .royalty = .value 1600 ∧
    rateOf {reduced with certificate := .absent} .royalty = .value 1600 ∧
    rateOf {reduced with certificate := .unknown} .royalty = need .residence ∧
    rateOf {company with treaty := .verifiedCap ⟨0,by decide⟩} .royalty = .value 0 := by
  decide +kernel

theorem later_evidence_regularises_only_within_limitation :
    let august : Civil := ⟨2026,8,1,by decide⟩
    let f := {company with certificate := .document {cert with presented := august},
                           treaty := .verifiedCap ⟨500,by decide⟩}
    rateOf f .interest = .value 1600 ∧
    regulariseTreaty f .interest .gross (.ron 10000) august.serial (some true) 1600 = .value (-1100) ∧
    regulariseTreaty f .interest .gross (.ron 10000) august.serial (some false) 1600 =
      .blocked (.outOfScope 2304) := by decide +kernel

theorem extension_60_calendar_days :
    let prior : ResidentDoc :=
      ⟨true, ⟨ymd 2025 1 1, some (ymd 2026 1 1)⟩, ⟨2025,12,10,by decide⟩, true⟩
    let d60 : Civil := ⟨2026,3,1,by decide⟩
    let d61 : Civil := ⟨2026,3,2,by decide⟩
    prior.supports d60 d60.serial = true ∧ prior.supports d61 d61.serial = false ∧
    ({prior with unchangedIntoNextYear := false} : ResidentDoc).supports d60 d60.serial = false := by
  decide +kernel

theorem parent_percentage_period_and_missing_proof :
    let exact := stake ⟨1000,by decide⟩ oneYear
    rateOf {company with eu := parent (some exact)} .dividend = .value 0 ∧
    rateOf {company with eu := parent (some {exact with since := laterOne})} .dividend = .value 1600 ∧
    rateOf {company with eu := parent (some {exact with share := ⟨999,by decide⟩})} .dividend = .value 1600 ∧
    rateOf {company with eu := parent none} .dividend = need .ownership ∧
    rateOf {company with eu := parent (some exact), declarationMet := none} .dividend = need .euDeclaration ∧
    rateOf {company with eu := parent (some exact), certificate := .absent} .dividend = .value 1600 := by
  decide +kernel

theorem common_parent_must_qualify_on_both_legs :
    let exact := stake ⟨2500,by decide⟩ twoYears
    let sister := Affiliation.euCommonParent exact exact
    rateOf {company with eu := ir (some sister)} .royalty = .value 0 ∧
    rateOf {company with eu := ir (some (.euCommonParent exact {exact with since := laterTwo}))}
      .interest = .value 1600 ∧
    rateOf {company with eu := ir (some (.euCommonParent {exact with share := ⟨2499,by decide⟩} exact))}
      .royalty = .value 1600 ∧
    rateOf {company with eu := ir none} .royalty = need .ownership ∧
    rateOf {company with eu := ir (some sister) (some false)} .royalty = .value 1600 := by
  decide +kernel

theorem grossup_and_effective_bnr_day :
    let q : Fixing := ⟨978, jul.serial, 1, ⟨50000,by decide⟩⟩
    let f := {company with treaty := .verifiedCap ⟨500,by decide⟩}
    assess f (.gross .commission) .netGuaranteed (.foreign 978 84 (some q)) =
      .value ⟨50000,1600,8000,42000⟩ ∧
    assess company (.gross .commission) .netGuaranteed (.ron 10000) =
      .value ⟨250000 / 21,1600,40000 / 21,10000⟩ ∧
    inBani jul.serial (.foreign 978 84 (some {q with effectiveDay := jul.serial-1})) =
      .blocked (.conflict 2245 2245) ∧
    inBani jul.serial (.foreign 978 84 none) = need .fixing := by decide +kernel

theorem source_is_not_place_of_receipt :
    let a : SourceFacts := {
      kind := .royalty, payer := .chargedToRomanianPE, payee := .legalEntity
      performedInRomania := false, independentGrossScope := false }
    classify a = .gross .royalty ∧ classify {a with payer := .other} = .outsideRomanianSource ∧
    classify {a with recipientPEAttribution := true} = .titleII ∧
    classify {a with kind := .service, performedInRomania := true, internationalTransport := true} =
      .outsideRomanianSource ∧ liquidationTaxable 9000 10000 = 0 := by decide +kernel

theorem net_elections_distinguish_eea_and_treaty_artist :
    let e : ElectionFacts := ⟨.interest,.legalEntity,.eeaOutsideEu,false,true,some true,false,true⟩
    regulariseNet e .profitII 900 1600 = .value ⟨.profitII,900,1600,-700⟩ ∧
    regulariseNet {e with homeExchanges := false} .profitII 900 1600 = .blocked (.outOfScope 225) ∧
    regulariseNet {e with chapterVInterest := true} .profitII 900 1600 = .blocked (.outOfScope 225) ∧
    regulariseNet {e with income := .performance} .profitII 900 1600 = .blocked (.outOfScope 225) ∧
    regulariseNet {e with income := .performance, payee := .individual, home := .other, hasDTT := true}
      .incomeIV 900 1000 = .value ⟨.incomeIV,900,1000,-100⟩ ∧
    regulariseNet {e with income := .independent, payee := .individual}
      .incomeIV 1100 1000 = .value ⟨.incomeIV,1100,1000,100⟩ := by decide +kernel

theorem monthly_annual_and_unpaid_dividend_deadlines :
    monthlyDue ⟨2026,12,31,by decide⟩ = ymd 2027 1 25 ∧
    annualReturn231 2026 true false = some (ymd 2027 2 28) ∧
    annualReturn231 2027 true false = some (ymd 2028 2 29) ∧
    annualReturn231 2026 true true = none ∧
    unpaidDividendDue jul (some false) = .value (some (ymd 2026 7 25)) ∧
    unpaidDividendDue jul (some true) = .value none ∧
    officeTax 7 9 = .value 450000 ∧ officeTax 1 12 = .value 1800000 := by decide +kernel

theorem payer_borne_income_is_reportable :
    disclosure 2026 42 .incomePayer .netGuaranteed true false =
      some ⟨42, .incomePayer, ymd 2027 2 28⟩ ∧
    disclosure 2026 43 .designatedAssociate .gross true false =
      some ⟨43, .designatedAssociate, ymd 2027 2 28⟩ := by decide +kernel

theorem eea_parent_tax_status_and_abuse_gates :
    let h := some (stake ⟨1000,by decide⟩ oneYear)
    rateOf {company with eu := .parent ⟨true,false,true,true,h⟩} .dividend = .value 1600 ∧
    rateOf {company with eu := .parent ⟨true,true,true,false,h⟩} .dividend = .value 1600 ∧
    rateOf {company with home := .eeaOutsideEu, eu := parent h} .dividend = .value 1600 ∧
    rateOf {company with home := .eeaOutsideEu, eu := .eeaDividend (some true)} .dividend =
      .value 0 := by decide +kernel

end Witnesses
end RoFiscal.BlindTitleVIAstra
