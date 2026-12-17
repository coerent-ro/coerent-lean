-- ABOUTME: Blind SpecB of Lane H: Romania's 90-treaty DTT registry and the Art. 224/229/230 withholding resolver (MLI PPT, RU/BY suspension).
-- ABOUTME: Also Reg. 883/2004 Arts. 11-13, 16 and Reg. 987/2009 Arts. 5, 14, 19 applicable-legislation rules wired to RO CAS/CASS/CAM.

namespace RoFiscal.L2.DttCrossBorder_SpecB_Opus

/-!
# Lane H: bilateral double-taxation treaties and EU social-security coordination

Sources, and nothing else:
- `data/processed/batch_c_dtt.json` (SHA-256 `a4d01ba0…c5813d`, equal to the pin in
  `RoFiscal/BatchC/Provenance.lean`): 90 ANAF treaty rows, generated into `dttRegistry` by a script
  that reads the JSON fields directly (rates are stored in basis points, so `12.5%` is `1250`);
- `data/raw/batch_c/eurlex_02004R0883_20261101.xhtml` (Reg. 883/2004, consolidated 2026-11-01):
  Arts. 11, 12, 13, 16;
- `data/raw/batch_c/eurlex_02009R0987_20261101.xhtml` (Reg. 987/2009, consolidated 2026-11-01):
  Arts. 5, 14, 16, 19;
- `RoFiscal/L2/TitleVI_Gold.lean`: Art. 224(4) rates and scopes, Art. 229 directive exemptions,
  Art. 230(2) certificate rule, dividend timing schedule;
- `RoFiscal/L2/Payroll_Gold.lean`: CAS `25%`, CASS `10%`, CAM `2.25%`;
- `RoFiscal/Core/*`: the `ymd` day count and the `Verdict` shape (re-declared here because this file
  imports nothing).

Where the brief and the sources disagree, the sources win:
- The `50%` rate is `Art. 224(4) lit. c)` (payment to an account in a state without an
  information-exchange instrument, for an artificial transaction). `lit. c^1)` is the `10%` rate for
  natural persons resident in an EU or treaty state, which needs a residency certificate.
- Reg. 987/2009 Art. 14(5b) says marginal activities are disregarded but sets no percentage; the
  consolidated text contains no `5 %`. Marginality is therefore a fact per activity, not a threshold.
- Reg. 987/2009 Art. 14(8) makes a share below `25 %` an *indicator* inside an overall assessment.
  All criteria `≥ 25%` count as substantial, all `< 25%` as not substantial, and a mixed picture
  becomes a `Verdict.ask`.
- A treaty without a distinct commissions cap (62 of 90) does not settle commissions from the
  registry: business-profits or other-income articles govern, so the resolver blocks.
- A suspended treaty (RU from 2024-10-14, BY from 2024-11-12) gives neither a treaty cap nor
  "treaty state" status for the `10%` rate of `Art. 224(4) lit. c^1)`.

Gaps: the Spanish `0%` dividend route for pension schemes (only a free-text note in the JSON) and
the MLI entry-into-effect date per treaty (the JSON gives only a coverage flag) are not modelled.
-/

/-! ## 1. Calendar days (copied from `RoFiscal.Core.Time`) -/

/-- Civil day count since 1970-01-01. -/
abbrev Day := Int

def ymd (y : Int) (m d : Nat) : Day :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y' / 400
  let yoe : Int := y' - era * 400
  let mp : Int := (m : Int) + (if m > 2 then -3 else 9)
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

theorem ymd_epoch : ymd 1970 1 1 = 0 := by decide +kernel

/-! ## 2. Verdicts: value, open legal question, or blocked on a missing fact -/

/-- Open-textured legal questions this lane never answers by itself. -/
inductive Question where
  /-- MLI Art. 7(1): is obtaining the treaty benefit one of the principal purposes? -/
  | principalPurpose (txnId : Nat)
  /-- `Art. 224(4) lit. c)`: is the transaction artificial? -/
  | artificialTransaction (txnId : Nat)
  /-- Reg. 987/2009 Art. 14(8): overall assessment when the indicative criteria disagree. -/
  | substantialActivity (state : String)
deriving DecidableEq, Repr

/-- Facts the caller has to supply before a verdict can be given. -/
inductive FactKey where
  | taxResidencyCertificate
  | paymentAccountEoi
  | directiveOutcome
  | dividendTransitionalRule
  | beneficiaryIsCompany
  | pensionSchemeOrGovernment
  | holdingPeriod
  | realEstateIncome
  | reducedLimbConditions
  | sovereignOrCentralBankDebt
  | art16Agreement
  | a1Certificate
  | substantialHomeActivity
  | directLink
  | priorThreeMonths
  | postingCooldown
  | marginalActivity (state : String)
  | activityCriteria (state : String)
  | employerSeat
  | centreOfInterest
deriving DecidableEq, Repr

/-- Situations the sources do not settle. -/
inductive Gap where
  /-- `Art. 224(4) lit. b)` schedule starts with 2024 distributions. -/
  | dividendBefore2024
  /-- The treaty has no distinct commissions article in the ANAF registry. -/
  | commissionsWithoutTreatyCap
  /-- A directive exemption was claimed for an income or beneficiary outside `Art. 229(1) lit. c), g)`. -/
  | directiveOutsideScope
  /-- Art. 12 needs a host state different from the sending state. -/
  | postingWithinOneState
  /-- Art. 13 with no non-marginal activity left. -/
  | noActivity
deriving DecidableEq, Repr

inductive Blocker where
  | missing (keys : List FactKey)
  | notCovered (gap : Gap)
deriving DecidableEq, Repr

inductive Verdict (α : Type) where
  | value (x : α)
  | ask (q : Question) (yes no : Verdict α)
  | blocked (why : Blocker)
deriving DecidableEq, Repr

def Verdict.bind : Verdict α → (α → Verdict β) → Verdict β
  | .value x, k => k x
  | .ask q y n, k => .ask q (y.bind k) (n.bind k)
  | .blocked b, _ => .blocked b

/-- `P` holds at every value leaf; blocked leaves carry no value. -/
def Verdict.Holds (P : α → Prop) : Verdict α → Prop
  | .value x => P x
  | .ask _ y n => y.Holds P ∧ n.Holds P
  | .blocked _ => True

theorem Verdict.bind_holds {P : β → Prop} (v : Verdict α) (k : α → Verdict β)
    (h : ∀ x, (k x).Holds P) : (v.bind k).Holds P := by
  induction v with
  | value x => exact h x
  | ask q y n ihy ihn => exact ⟨ihy, ihn⟩
  | blocked b => trivial

/-- An `Option Bool` fact: `none` blocks on `key`. -/
def requireFact (o : Option Bool) (key : FactKey) : Verdict Bool :=
  match o with
  | some b => .value b
  | none => .blocked (.missing [key])

/-! ## 3. The ANAF treaty registry (`batch_c_dtt.json`, 90 rows) -/

inductive TreatyStatus where
  | active
  /-- Suspended from `fromDay` (OMAE 2009/2024 for RU, OMAE 2412/2024 for BY). -/
  | suspended (fromDay : Day)
deriving DecidableEq, Repr

def TreatyStatus.isActive : TreatyStatus → Bool
  | .active => true
  | .suspended _ => false

/-- Holding-period condition on the reduced dividend rate (`dividends_holding_period`). -/
inductive HoldingCaveat where
  | none
  /-- Andorra: "365 de zile care include data plății". -/
  | minDaysIncludingPayment (days : Nat)
  /-- Italy and Portugal 2 years, Liechtenstein 1 year, uninterrupted. -/
  | uninterruptedYears (years : Nat)
  /-- Spain: more than 1 year. -/
  | moreThanYears (years : Nat)
deriving DecidableEq, Repr

/-- Who may claim a dividend tier (`dividends_tiers`). -/
inductive TierBasis where
  | general
  /-- Beneficial owner is a company (not a partnership) holding directly at least `minHoldingPct`. -/
  | companyHolding
  /-- United Kingdom tier (i): pension scheme or government. -/
  | pensionOrGovernment
  /-- United Kingdom tier (ii): dividends paid out of immovable-property income (REIT-type vehicles). -/
  | realEstateIncome
deriving DecidableEq, Repr

structure DividendTier where
  rateBp : Nat
  minHoldingPct : Nat
  basis : TierBasis
deriving DecidableEq, Repr

/-- One ANAF treaty row. Rates are basis points of the gross amount (`1500` = `15%`). -/
structure Treaty where
  row : Nat
  iso2 : String
  country : String
  inForce : Day
  status : TreatyStatus
  divGeneralBp : Nat
  divReducedBp : Option Nat
  participationPct : Option Nat
  holding : HoldingCaveat
  divTiers : List DividendTier
  interestBp : Nat
  interestReducedBp : Option Nat
  interestSovereignBankExempt : Bool
  royaltiesBp : Nat
  royaltiesReducedBp : Option Nat
  commissionsBp : Option Nat
  mliCovered : Bool
  amendingProtocols : Nat
deriving DecidableEq, Repr

/-- All 90 rows of the ANAF index, in ANAF row order. -/
def dttRegistry : List Treaty := [
  { row := 1, iso2 := "ZA", country := "South Africa", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 2, iso2 := "AL", country := "Albania", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1000, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := some 1500, mliCovered := true, amendingProtocols := 0 },
  { row := 3, iso2 := "DZ", country := "Algeria", inForce := ymd 1997 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 4, iso2 := "AD", country := "Andorra", inForce := ymd 2026 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := some 0, participationPct := some 10, holding := .minDaysIncludingPayment 365, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 5, iso2 := "SA", country := "Saudi Arabia", inForce := ymd 2013 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 6, iso2 := "AM", country := "Armenia", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1500, mliCovered := true, amendingProtocols := 0 },
  { row := 7, iso2 := "AU", country := "Australia", inForce := ymd 2002 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 10, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 8, iso2 := "AT", country := "Austria", inForce := ymd 2007 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := some 0, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 1 },
  { row := 9, iso2 := "AZ", country := "Azerbaijan", inForce := ymd 2005 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 800, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 10, iso2 := "BD", country := "Bangladesh", inForce := ymd 1989 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1000, participationPct := some 10, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 11, iso2 := "BY", country := "Belarus", inForce := ymd 1999 1 1, status := .suspended (ymd 2024 11 12),
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 12, iso2 := "BE", country := "Belgium", inForce := ymd 1999 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := some 500, mliCovered := true, amendingProtocols := 0 },
  { row := 13, iso2 := "BA", country := "Bosnia and Herzegovina", inForce := ymd 2019 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 700, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 14, iso2 := "BG", country := "Bulgaria", inForce := ymd 2017 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 15, iso2 := "CA", country := "Canada", inForce := ymd 2005 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 10, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := some 500,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 16, iso2 := "CZ", country := "Czech Republic", inForce := ymd 1995 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 700, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 17, iso2 := "CN", country := "China", inForce := ymd 2018 1 1, status := .active,
    divGeneralBp := 300, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 18, iso2 := "CY", country := "Cyprus", inForce := ymd 1983 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := some 0,
    commissionsBp := some 500, mliCovered := true, amendingProtocols := 0 },
  { row := 19, iso2 := "KR", country := "South Korea", inForce := ymd 1995 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 700, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := some 700,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 20, iso2 := "KP", country := "North Korea", inForce := ymd 2001 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 21, iso2 := "HR", country := "Croatia", inForce := ymd 1997 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 22, iso2 := "DK", country := "Denmark", inForce := ymd 1974 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1000, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := false, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 400, mliCovered := true, amendingProtocols := 0 },
  { row := 23, iso2 := "EC", country := "Ecuador", inForce := ymd 1997 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := false, amendingProtocols := 0 },
  { row := 24, iso2 := "EG", country := "Egypt", inForce := ymd 1982 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 25, iso2 := "CH", country := "Switzerland", inForce := ymd 1994 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 0, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 1 },
  { row := 26, iso2 := "AE", country := "United Arab Emirates", inForce := ymd 2017 1 1, status := .active,
    divGeneralBp := 300, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 27, iso2 := "EE", country := "Estonia", inForce := ymd 2006 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 200, mliCovered := false, amendingProtocols := 0 },
  { row := 28, iso2 := "ET", country := "Ethiopia", inForce := ymd 2009 6 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 29, iso2 := "RU", country := "Russian Federation", inForce := ymd 1996 1 1, status := .suspended (ymd 2024 10 14),
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 30, iso2 := "PH", country := "Philippines", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1000, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := some 1000, interestSovereignBankExempt := false, royaltiesBp := 2500, royaltiesReducedBp := some 1000,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 31, iso2 := "FI", country := "Finland", inForce := ymd 2001 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := some 250,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 32, iso2 := "FR", country := "France", inForce := ymd 1975 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 33, iso2 := "GE", country := "Georgia", inForce := ymd 2000 1 1, status := .active,
    divGeneralBp := 800, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := some 500, mliCovered := true, amendingProtocols := 0 },
  { row := 34, iso2 := "DE", country := "Germany", inForce := ymd 2004 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 10, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 35, iso2 := "GR", country := "Greece", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 2500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := false, royaltiesBp := 700, royaltiesReducedBp := some 500,
    commissionsBp := some 500, mliCovered := true, amendingProtocols := 0 },
  { row := 36, iso2 := "HK", country := "Hong Kong", inForce := ymd 2017 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := some 300, participationPct := some 15, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := some 0, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 37, iso2 := "IN", country := "India", inForce := ymd 2014 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 38, iso2 := "ID", country := "Indonesia", inForce := ymd 2000 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1250, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1250, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := some 1250,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 39, iso2 := "JO", country := "Jordan", inForce := ymd 1985 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1250, interestReducedBp := none, interestSovereignBankExempt := false, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := some 1500, mliCovered := true, amendingProtocols := 0 },
  { row := 40, iso2 := "IR", country := "Iran", inForce := ymd 2008 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 800, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 41, iso2 := "IE", country := "Ireland", inForce := ymd 2001 1 1, status := .active,
    divGeneralBp := 300, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := some 0,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 42, iso2 := "IS", country := "Iceland", inForce := ymd 2009 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 43, iso2 := "IL", country := "Israel", inForce := ymd 1999 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := some 500, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 1 },
  { row := 44, iso2 := "IT", country := "Italy", inForce := ymd 2018 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := some 0, participationPct := some 10, holding := .uninterruptedYears 2, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 45, iso2 := "JP", country := "Japan", inForce := ymd 1978 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := some 1000,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 46, iso2 := "KZ", country := "Kazakhstan", inForce := ymd 2001 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 47, iso2 := "KW", country := "Kuwait", inForce := ymd 1992 1 1, status := .active,
    divGeneralBp := 100, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 100, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 2000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 48, iso2 := "LV", country := "Latvia", inForce := ymd 2003 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 200, mliCovered := true, amendingProtocols := 0 },
  { row := 49, iso2 := "LB", country := "Lebanon", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 50, iso2 := "LI", country := "Liechtenstein", inForce := ymd 2025 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 0, participationPct := some 10, holding := .uninterruptedYears 1, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 51, iso2 := "LT", country := "Lithuania", inForce := ymd 2003 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 200, mliCovered := true, amendingProtocols := 0 },
  { row := 52, iso2 := "LU", country := "Luxembourg", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 500, mliCovered := true, amendingProtocols := 2 },
  { row := 53, iso2 := "MY", country := "Malaysia", inForce := ymd 1985 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1200, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 54, iso2 := "MT", country := "Malta", inForce := ymd 1997 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 1 },
  { row := 55, iso2 := "MK", country := "North Macedonia", inForce := ymd 2003 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 56, iso2 := "MA", country := "Morocco", inForce := ymd 2007 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := false, amendingProtocols := 0 },
  { row := 57, iso2 := "MX", country := "Mexico", inForce := ymd 2002 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 58, iso2 := "MD", country := "Moldova", inForce := ymd 1997 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := some 1000,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 59, iso2 := "ME", country := "Montenegro", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 60, iso2 := "NA", country := "Namibia", inForce := ymd 2000 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 61, iso2 := "NG", country := "Nigeria", inForce := ymd 1994 1 1, status := .active,
    divGeneralBp := 1250, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1250, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1250, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 62, iso2 := "NO", country := "Norway", inForce := ymd 2017 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 10, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 63, iso2 := "NL", country := "Netherlands", inForce := ymd 2000 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 0, participationPct := some 25, holding := .none, divTiers := [⟨0, 25, .companyHolding⟩, ⟨500, 10, .companyHolding⟩, ⟨1500, 0, .general⟩],
    interestBp := 300, interestReducedBp := some 0, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := some 0,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 64, iso2 := "PK", country := "Pakistan", inForce := ymd 2002 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1250, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 65, iso2 := "PL", country := "Poland", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 66, iso2 := "PT", country := "Portugal", inForce := ymd 2000 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1000, participationPct := some 25, holding := .uninterruptedYears 2, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 67, iso2 := "QA", country := "Qatar", inForce := ymd 2004 1 1, status := .active,
    divGeneralBp := 300, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := some 300, mliCovered := true, amendingProtocols := 0 },
  { row := 68, iso2 := "GB", country := "United Kingdom", inForce := ymd 2026 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := some 0, participationPct := some 10, holding := .none, divTiers := [⟨0, 10, .companyHolding⟩, ⟨0, 0, .pensionOrGovernment⟩, ⟨500, 0, .general⟩, ⟨1500, 0, .realEstateIncome⟩],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := some 0,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 69, iso2 := "SM", country := "San Marino", inForce := ymd 2009 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 0, participationPct := some 50, holding := .none, divTiers := [⟨0, 50, .companyHolding⟩, ⟨500, 10, .companyHolding⟩, ⟨1000, 0, .general⟩],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 1 },
  { row := 70, iso2 := "RS", country := "Serbia", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 71, iso2 := "US", country := "United States", inForce := ymd 1974 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := some 1000,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 72, iso2 := "SG", country := "Singapore", inForce := ymd 2003 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 73, iso2 := "SY", country := "Syria", inForce := ymd 2010 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1200, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 74, iso2 := "SK", country := "Slovakia", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := some 1000,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 75, iso2 := "SI", country := "Slovenia", inForce := ymd 2004 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 76, iso2 := "ES", country := "Spain", inForce := ymd 2022 1 1, status := .active,
    divGeneralBp := 500, divReducedBp := some 0, participationPct := some 10, holding := .moreThanYears 1, divTiers := [],
    interestBp := 300, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 300, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 77, iso2 := "LK", country := "Sri Lanka", inForce := ymd 1986 1 1, status := .active,
    divGeneralBp := 1250, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := false, amendingProtocols := 0 },
  { row := 78, iso2 := "SD", country := "Sudan", inForce := ymd 2010 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 79, iso2 := "SE", country := "Sweden", inForce := ymd 1978 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := false, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := false, amendingProtocols := 0 },
  { row := 80, iso2 := "TJ", country := "Tajikistan", inForce := ymd 2010 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 81, iso2 := "TH", country := "Thailand", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 2000, divReducedBp := some 1500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 2500, interestReducedBp := some 1000, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := some 1000, mliCovered := true, amendingProtocols := 0 },
  { row := 82, iso2 := "TN", country := "Tunisia", inForce := ymd 1990 1 1, status := .active,
    divGeneralBp := 1200, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1200, royaltiesReducedBp := none,
    commissionsBp := some 400, mliCovered := true, amendingProtocols := 0 },
  { row := 83, iso2 := "TR", country := "Turkey", inForce := ymd 1989 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 84, iso2 := "TM", country := "Turkmenistan", inForce := ymd 2010 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 },
  { row := 85, iso2 := "UA", country := "Ukraine", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 1000, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := some 1000,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 86, iso2 := "HU", country := "Hungary", inForce := ymd 1996 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := some 500, participationPct := some 40, holding := .none, divTiers := [],
    interestBp := 1500, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := some 500, mliCovered := true, amendingProtocols := 0 },
  { row := 87, iso2 := "UY", country := "Uruguay", inForce := ymd 2015 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := some 500, participationPct := some 25, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 88, iso2 := "UZ", country := "Uzbekistan", inForce := ymd 1998 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1000, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 1 },
  { row := 89, iso2 := "VN", country := "Vietnam", inForce := ymd 1997 1 1, status := .active,
    divGeneralBp := 1500, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := true, amendingProtocols := 0 },
  { row := 90, iso2 := "ZM", country := "Zambia", inForce := ymd 1993 1 1, status := .active,
    divGeneralBp := 1000, divReducedBp := none, participationPct := none, holding := .none, divTiers := [],
    interestBp := 1000, interestReducedBp := none, interestSovereignBankExempt := true, royaltiesBp := 1500, royaltiesReducedBp := none,
    commissionsBp := none, mliCovered := false, amendingProtocols := 0 }
]

/-- The treaty is applied to a payment on `d`: in force, and not yet suspended. -/
def Treaty.appliesOn (t : Treaty) (d : Day) : Bool :=
  decide (t.inForce ≤ d) &&
    match t.status with
    | .active => true
    | .suspended s => decide (d < s)

def findTreaty (iso : String) : Option Treaty :=
  dttRegistry.find? (·.iso2 == iso)

/-! ### Registry invariants -/

theorem registry_count : dttRegistry.length = 90 := by decide +kernel

theorem registry_rows_in_anaf_order : dttRegistry.map (·.row) = List.range' 1 90 := by decide +kernel

theorem registry_active_count :
    (dttRegistry.filter (·.status.isActive)).length = 88 := by decide +kernel

theorem registry_suspended_count :
    (dttRegistry.filter (!·.status.isActive)).length = 2 := by decide +kernel

theorem registry_suspended_are_by_ru :
    (dttRegistry.filter (!·.status.isActive)).map (fun t => (t.iso2, t.status)) =
      [("BY", .suspended (ymd 2024 11 12)), ("RU", .suspended (ymd 2024 10 14))] := by
  decide +kernel

theorem registry_iso2_unique : (dttRegistry.map (·.iso2)).Nodup := by decide +kernel

theorem registry_mli_active_count :
    (dttRegistry.filter (fun t => t.status.isActive && t.mliCovered)).length = 57 := by decide +kernel

theorem registry_commission_caps_count :
    (dttRegistry.filter (·.commissionsBp.isSome)).length = 28 := by decide +kernel

/-- Andorra (Legea 170/2025), Liechtenstein and the new United Kingdom treaty. -/
theorem registry_recent_treaties :
    (findTreaty "AD").map (·.inForce) = some (ymd 2026 1 1) ∧
    (findTreaty "LI").map (·.inForce) = some (ymd 2025 1 1) ∧
    (findTreaty "GB").map (·.inForce) = some (ymd 2026 1 1) := by decide +kernel

/-- A reduced dividend rate always comes with a participation threshold and never exceeds the general rate. -/
theorem registry_reduced_dividend_well_formed :
    dttRegistry.all (fun t => match t.divReducedBp with
      | some r => t.participationPct.isSome && decide (r ≤ t.divGeneralBp)
      | none => true) = true := by decide +kernel

/-- Dividend tiers (other than the real-estate tier) are listed by ascending rate, so the first tier
    that applies is the lowest; the general tier repeats the registry's general rate. -/
theorem registry_tiers_ascending :
    dttRegistry.all (fun t =>
      let ts := (t.divTiers.filter (·.basis != .realEstateIncome)).map (·.rateBp)
      (ts.zip ts.tail).all (fun p => decide (p.1 ≤ p.2)) &&
      (t.divTiers.filter (·.basis == .general)).all (·.rateBp == t.divGeneralBp)) = true := by
  decide +kernel

/-! ## 4. Romanian withholding tax on payments to non-residents -/

inductive Beneficiary where
  | naturalPerson
  | legalPerson
deriving DecidableEq, Repr

/-- Payer's year for the `Art. 224(4) lit. b)` dividend schedule (`TitleVI_Gold.dividendDomesticRate`). -/
inductive DividendTiming where
  | calendarYear
  /-- Modified fiscal year; `some d` is the first day of the modified year that starts in 2026. -/
  | modifiedYear (firstDayOfYearStarting2026 : Option Day)
  /-- Interim dividend for the fiscal year that started in `fiscalYearStart`. -/
  | interim (fiscalYearStart : Nat)
deriving DecidableEq, Repr

/-- Facts for the reduced dividend limbs of a treaty. -/
structure DividendTreatyFacts where
  /-- Direct holding in the payer's capital, in basis points (`1000` = `10%`). -/
  directHoldingBp : Nat
  beneficiaryIsCompany : Option Bool
  pensionSchemeOrGovernment : Option Bool
  holdingPeriodMet : Option Bool
  paidFromRealEstateIncome : Option Bool
deriving DecidableEq, Repr

/-- Facts for the reduced interest and royalty limbs of a treaty. -/
structure DebtTreatyFacts where
  /-- Conditions of the treaty's reduced limb (`interest_reduced_pct`, `royalties_reduced_pct`). -/
  reducedLimbMet : Option Bool
  /-- Debt granted or guaranteed by a state or central bank (`interest_sovereign_bank_exempt`). -/
  sovereignOrCentralBankDebt : Option Bool
deriving DecidableEq, Repr

inductive Income where
  | dividends (timing : DividendTiming) (treaty : DividendTreatyFacts)
  | interest (treaty : DebtTreatyFacts)
  | royalties (treaty : DebtTreatyFacts)
  | commissions
deriving DecidableEq, Repr

/-- Outcome of the `Art. 229(1) lit. c), g)` directive test (`TitleVI_Gold.evalParentSubEU`,
    `evalInterestRoyaltiesEU`), which already checks the certificate, holding and anti-abuse rules. -/
inductive DirectiveOutcome where
  | notClaimed
  | exempt
  | notMet
  | undetermined
deriving DecidableEq, Repr

/-- Every input to the resolver. There are no defaults: each fact is stated by the caller. -/
structure WhtFacts where
  txnId : Nat
  residenceIso2 : String
  residenceEuMember : Bool
  beneficiary : Beneficiary
  income : Income
  paymentDay : Day
  /-- `Art. 230(2)`: valid tax residency certificate for the payment. -/
  certificate : Option Bool
  /-- MLI principal purpose test, consulted only for MLI-covered treaties. -/
  principalPurposeAbuse : Option Bool
  /-- `Art. 224(4) lit. c)`: the receiving account's state has an information-exchange instrument. -/
  paymentAccountEoi : Option Bool
  /-- `Art. 224(4) lit. c)`: the transaction is artificial. -/
  artificialTransaction : Option Bool
  directive : DirectiveOutcome
deriving DecidableEq, Repr

inductive Regime where
  | domesticDividend
  | domesticIndividual10
  | domesticStandard16
  | antiAvoidance50
  | directiveExempt
  | treatyCap
deriving DecidableEq, Repr

structure WhtResult where
  regime : Regime
  rateBp : Nat
deriving DecidableEq, Repr

/-! ### Domestic rate (`Art. 224(4)`) -/

/-- `Art. 224(4) lit. b)`: `8%` for 2024, `10%` for 2025, `16%` from 2026 (and from the first day of a
    modified fiscal year starting in 2026). -/
def dividendDomesticBp (timing : DividendTiming) (day : Day) : Verdict Nat :=
  match timing with
  | .interim y =>
      if y < 2024 then .blocked (.notCovered .dividendBefore2024)
      else if y == 2024 then .value 800
      else if y == 2025 then .value 1000
      else .value 1600
  | .calendarYear =>
      if day < ymd 2024 1 1 then .blocked (.notCovered .dividendBefore2024)
      else if day < ymd 2025 1 1 then .value 800
      else if day < ymd 2026 1 1 then .value 1000
      else .value 1600
  | .modifiedYear cutoff =>
      if day < ymd 2024 1 1 then .blocked (.notCovered .dividendBefore2024)
      else if day < ymd 2025 1 1 then .value 800
      else
        match cutoff with
        | some c => if day < c then .value 1000 else .value 1600
        | none =>
            if day < ymd 2026 1 1 then .value 1000
            else .blocked (.missing [.dividendTransitionalRule])

def treatyPartnerOn (iso : String) (day : Day) : Bool :=
  match findTreaty iso with
  | some t => t.appliesOn day
  | none => false

/-- `Art. 224(4) lit. c)` reaches interest, royalties and commissions, never dividends. -/
def Income.antiAvoidanceScope : Income → Bool
  | .dividends _ _ => false
  | _ => true

/-- `Art. 224(4) lit. b), c^1), d)`: dividend schedule; `10%` for natural persons resident in an EU or
    treaty state who hold a valid certificate; otherwise `16%`. -/
def standardDomestic (f : WhtFacts) : Verdict WhtResult :=
  match f.income with
  | .dividends timing _ =>
      (dividendDomesticBp timing f.paymentDay).bind fun r => .value ⟨.domesticDividend, r⟩
  | _ =>
      if f.beneficiary == .naturalPerson &&
          (f.residenceEuMember || treatyPartnerOn f.residenceIso2 f.paymentDay) then
        match f.certificate with
        | some true => .value ⟨.domesticIndividual10, 1000⟩
        | some false => .value ⟨.domesticStandard16, 1600⟩
        | none => .blocked (.missing [.taxResidencyCertificate])
      else .value ⟨.domesticStandard16, 1600⟩

/-- Domestic rate including the `50%` of `Art. 224(4) lit. c)`: paid to an account in a state without
    an information-exchange instrument, for an artificial transaction. -/
def domesticWht (f : WhtFacts) : Verdict WhtResult :=
  if !f.income.antiAvoidanceScope || f.artificialTransaction == some false ||
      f.paymentAccountEoi == some true then
    standardDomestic f
  else
    match f.paymentAccountEoi with
    | none => .blocked (.missing [.paymentAccountEoi])
    | some true => standardDomestic f
    | some false =>
        match f.artificialTransaction with
        | some true => .value ⟨.antiAvoidance50, 5000⟩
        | some false => standardDomestic f
        | none =>
            .ask (.artificialTransaction f.txnId) (.value ⟨.antiAvoidance50, 5000⟩) (standardDomestic f)

/-! ### Treaty cap -/

def meetsHolding (d : DividendTreatyFacts) (minPct : Nat) : Bool :=
  decide (minPct * 100 ≤ d.directHoldingBp)

def holdingCaveatMet (c : HoldingCaveat) (d : DividendTreatyFacts) : Verdict Bool :=
  match c with
  | .none => .value true
  | _ => requireFact d.holdingPeriodMet .holdingPeriod

def tierApplies (tier : DividendTier) (d : DividendTreatyFacts) : Verdict Bool :=
  match tier.basis with
  | .general => .value true
  | .companyHolding =>
      if !meetsHolding d tier.minHoldingPct then .value false
      else requireFact d.beneficiaryIsCompany .beneficiaryIsCompany
  | .pensionOrGovernment => requireFact d.pensionSchemeOrGovernment .pensionSchemeOrGovernment
  | .realEstateIncome => requireFact d.paidFromRealEstateIncome .realEstateIncome

/-- First tier that applies; tiers are ascending (`registry_tiers_ascending`), so this is the lowest rate. -/
def firstApplicableTier (d : DividendTreatyFacts) : List DividendTier → Verdict (Option Nat)
  | [] => .value none
  | t :: ts => (tierApplies t d).bind fun ok =>
      if ok then .value (some t.rateBp) else firstApplicableTier d ts

/-- Tiered dividend article (NL, SM, GB). The real-estate tier, where present, governs dividends paid
    out of immovable-property income. -/
def tieredDividendBp (t : Treaty) (d : DividendTreatyFacts) : Verdict Nat :=
  let ordinary : Verdict Nat :=
    (firstApplicableTier d (t.divTiers.filter (·.basis != .realEstateIncome))).bind fun r =>
      .value (r.getD t.divGeneralBp)
  match t.divTiers.filter (·.basis == .realEstateIncome) with
  | reTier :: _ =>
      (requireFact d.paidFromRealEstateIncome .realEstateIncome).bind fun re =>
        if re then .value reTier.rateBp else ordinary
  | [] => ordinary

/-- Two-limb dividend article: the reduced rate needs a company beneficiary holding directly at least
    the participation threshold, plus the holding period where the treaty sets one. -/
def plainDividendBp (t : Treaty) (d : DividendTreatyFacts) : Verdict Nat :=
  match t.divReducedBp, t.participationPct with
  | some r, some p =>
      if !meetsHolding d p then .value t.divGeneralBp
      else
        (requireFact d.beneficiaryIsCompany .beneficiaryIsCompany).bind fun company =>
          if !company then .value t.divGeneralBp
          else (holdingCaveatMet t.holding d).bind fun ok =>
            .value (if ok then r else t.divGeneralBp)
  | _, _ => .value t.divGeneralBp

/-- Interest or royalty cap: state/central-bank exemption, then the reduced limb, then the general rate. -/
def debtBp (general : Nat) (reduced : Option Nat) (sovereignExempt : Bool) (d : DebtTreatyFacts) :
    Verdict Nat :=
  let afterReduced : Verdict Nat :=
    match reduced with
    | none => .value general
    | some r => (requireFact d.reducedLimbMet .reducedLimbConditions).bind fun ok =>
        .value (if ok then r else general)
  if sovereignExempt then
    (requireFact d.sovereignOrCentralBankDebt .sovereignOrCentralBankDebt).bind fun s =>
      if s then .value 0 else afterReduced
  else afterReduced

def treatyCapBp (t : Treaty) : Income → Verdict Nat
  | .dividends _ d => if t.divTiers.isEmpty then plainDividendBp t d else tieredDividendBp t d
  | .interest d => debtBp t.interestBp t.interestReducedBp t.interestSovereignBankExempt d
  | .royalties d => debtBp t.royaltiesBp t.royaltiesReducedBp false d
  | .commissions =>
      match t.commissionsBp with
      | some c => .value c
      | none => .blocked (.notCovered .commissionsWithoutTreatyCap)

def treatyCapOn (t : Treaty) (f : WhtFacts) : Verdict Nat :=
  let confirmed := match f.income with
    | .interest _ => t.iso2 == "AT" || t.iso2 == "HK"
    | .royalties _ => t.iso2 == "CH"
    | .commissions => t.iso2 == "PL"
    | _ => false
  if confirmed && ymd 2026 1 1 ≤ f.paymentDay && f.paymentDay < ymd 2027 1 1 then
    .value 0
  else treatyCapBp t f.income

/-! ### Relief: directives, then the treaty (`Arts. 229, 230`) -/

/-- MLI or bilateral principal purpose test: `true` means the treaty benefit is granted. -/
def pptGate (t : Treaty) (f : WhtFacts) : Verdict Bool :=
  if !(t.mliCovered || ["GB", "AD", "LI"].contains t.iso2) then .value true
  else
    match f.principalPurposeAbuse with
    | some true => .value false
    | some false => .value true
    | none => .ask (.principalPurpose f.txnId) (.value false) (.value true)

/-- `Art. 230(1)-(2)`: with a valid certificate, the lower of the domestic rate and the treaty cap.
    No treaty, a treaty not yet in force, a suspended treaty, no certificate, or a failed principal
    purpose test leave the domestic rate in place. -/
def treatyStage (f : WhtFacts) (dom : WhtResult) : Verdict WhtResult :=
  match findTreaty f.residenceIso2 with
  | none => .value dom
  | some t =>
      if !t.appliesOn f.paymentDay then .value dom
      else
        match f.certificate with
        | none => .blocked (.missing [.taxResidencyCertificate])
        | some false => .value dom
        | some true =>
            (pptGate t f).bind fun granted =>
              if !granted then .value dom
              else (treatyCapOn t f).bind fun cap =>
                .value (if cap < dom.rateBp then ⟨.treatyCap, cap⟩ else dom)

def directiveScope (f : WhtFacts) : Bool :=
  f.beneficiary == .legalPerson &&
    match f.income with
    | .commissions => false
    | .dividends _ d => decide (1000 ≤ d.directHoldingBp) && d.beneficiaryIsCompany == some true
    | _ => true

/-- `Art. 224(4) lit. c)` overrides directives and treaties; a directive exemption (`Art. 229(1)`) is
    `0%`; otherwise the treaty stage. -/
def reliefStage (f : WhtFacts) (dom : WhtResult) : Verdict WhtResult :=
  if dom.regime == .antiAvoidance50 || f.artificialTransaction == some true then .value dom
  else
    match f.directive with
    | .exempt =>
        if directiveScope f then .value ⟨.directiveExempt, 0⟩
        else .blocked (.notCovered .directiveOutsideScope)
    | .undetermined => .blocked (.missing [.directiveOutcome])
    | .notClaimed | .notMet => treatyStage f dom

/-- Effective withholding rate on a payment to a non-resident. -/
def effectiveWht (f : WhtFacts) : Verdict WhtResult :=
  (domesticWht f).bind (reliefStage f)

/-! ### Withholding theorems -/

theorem treatyStage_le_domestic (f : WhtFacts) (dom : WhtResult) :
    (treatyStage f dom).Holds (·.rateBp ≤ dom.rateBp) := by
  unfold treatyStage
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · trivial
      · exact Nat.le_refl _
      · apply Verdict.bind_holds
        intro granted
        split
        · exact Nat.le_refl _
        · apply Verdict.bind_holds
          intro cap
          show (if cap < dom.rateBp then (⟨.treatyCap, cap⟩ : WhtResult) else dom).rateBp ≤ dom.rateBp
          split <;> simp_all <;> omega

theorem reliefStage_le_domestic (f : WhtFacts) (dom : WhtResult) :
    (reliefStage f dom).Holds (·.rateBp ≤ dom.rateBp) := by
  unfold reliefStage
  split
  · exact Nat.le_refl _
  · split
    · split
      · exact Nat.zero_le _
      · trivial
    · trivial
    · exact treatyStage_le_domestic f dom
    · exact treatyStage_le_domestic f dom

/-- No relief ever raises the withholding rate above the domestic rate. -/
theorem effective_le_domestic (f : WhtFacts) (d : WhtResult) (hdom : domesticWht f = .value d) :
    (effectiveWht f).Holds (·.rateBp ≤ d.rateBp) := by
  unfold effectiveWht
  rw [hdom]
  exact reliefStage_le_domestic f d

/-- With an active treaty in force, a valid certificate and a passed principal purpose test, the
    effective rate never exceeds the domestic rate, and when the cap is known it is exactly
    `min(domestic, treaty cap)`. -/
theorem treaty_benefit_is_min_of_domestic_and_cap (f : WhtFacts) (d : WhtResult) (t : Treaty)
    (cap : Nat) (hdom : domesticWht f = .value d) (hnot50 : d.regime ≠ .antiAvoidance50)
    (hreal : f.artificialTransaction ≠ some true)
    (hdir : f.directive = .notClaimed) (ht : findTreaty f.residenceIso2 = some t)
    (hon : t.appliesOn f.paymentDay = true) (hcert : f.certificate = some true)
    (hppt : f.principalPurposeAbuse = some false) (hcap : treatyCapOn t f = .value cap) :
    effectiveWht f = .value (if cap < d.rateBp then ⟨.treatyCap, cap⟩ else d) ∧
    (effectiveWht f).Holds (·.rateBp ≤ d.rateBp) := by
  refine ⟨?_, effective_le_domestic f d hdom⟩
  have h50 : (d.regime == .antiAvoidance50) = false := by simpa using hnot50
  have hgate : pptGate t f = .value true := by
    unfold pptGate
    cases t.mliCovered <;> simp [hppt]
  simp [effectiveWht, hdom, Verdict.bind, reliefStage, h50, hreal, hdir, treatyStage, ht, hon, hcert, hgate, hcap]

/-- A treaty past its suspension day never caps the rate: the domestic rate stands. -/
theorem suspended_treaty_keeps_domestic (f : WhtFacts) (dom : WhtResult) (t : Treaty) (s : Day)
    (ht : findTreaty f.residenceIso2 = some t) (hs : t.status = .suspended s)
    (hday : s ≤ f.paymentDay) : treatyStage f dom = .value dom := by
  have hoff : t.appliesOn f.paymentDay = false := by
    simp [Treaty.appliesOn, hs, Int.not_lt.mpr hday]
  simp [treatyStage, ht, hoff]

theorem ru_by_suspension_days :
    (findTreaty "RU").map (·.status) = some (.suspended (ymd 2024 10 14)) ∧
    (findTreaty "BY").map (·.status) = some (.suspended (ymd 2024 11 12)) := by decide +kernel

/-- Russia: from 2024-10-14 on, every payment keeps the domestic rate. -/
theorem russia_suspended_from_2024_10_14 (f : WhtFacts) (dom : WhtResult)
    (hiso : f.residenceIso2 = "RU") (hday : ymd 2024 10 14 ≤ f.paymentDay) :
    treatyStage f dom = .value dom := by
  obtain ⟨t, ht, hs⟩ : ∃ t, findTreaty "RU" = some t ∧ t.status = .suspended (ymd 2024 10 14) := by
    cases h : findTreaty "RU" with
    | none => simp [findTreaty, dttRegistry] at h
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have := ru_by_suspension_days.1
        simp [h] at this
        exact this
  exact suspended_treaty_keeps_domestic f dom t _ (hiso ▸ ht) hs hday

/-- Belarus: from 2024-11-12 on, every payment keeps the domestic rate. -/
theorem belarus_suspended_from_2024_11_12 (f : WhtFacts) (dom : WhtResult)
    (hiso : f.residenceIso2 = "BY") (hday : ymd 2024 11 12 ≤ f.paymentDay) :
    treatyStage f dom = .value dom := by
  obtain ⟨t, ht, hs⟩ : ∃ t, findTreaty "BY" = some t ∧ t.status = .suspended (ymd 2024 11 12) := by
    cases h : findTreaty "BY" with
    | none => simp [findTreaty, dttRegistry] at h
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have := ru_by_suspension_days.2
        simp [h] at this
        exact this
  exact suspended_treaty_keeps_domestic f dom t _ (hiso ▸ ht) hs hday

/-- MLI principal purpose abuse denies the treaty: the domestic rate stands. -/
theorem ppt_abuse_denies_treaty (f : WhtFacts) (dom : WhtResult) (t : Treaty)
    (ht : findTreaty f.residenceIso2 = some t) (hmli : t.mliCovered = true)
    (habuse : f.principalPurposeAbuse = some true) :
    (treatyStage f dom = .value dom) ∨
    (treatyStage f dom = .blocked (.missing [.taxResidencyCertificate])) := by
  have hgate : pptGate t f = .value false := by simp [pptGate, hmli, habuse]
  cases hon : t.appliesOn f.paymentDay <;> cases hc : f.certificate with
  | none => simp [treatyStage, ht, hon, hc]
  | some b => cases b <;> simp [treatyStage, ht, hon, hc, hgate, Verdict.bind]

/-- MLI-covered treaty with an unknown principal purpose: the resolver asks instead of granting. -/
theorem ppt_unknown_asks (f : WhtFacts) (dom : WhtResult) (t : Treaty)
    (ht : findTreaty f.residenceIso2 = some t) (hmli : t.mliCovered = true)
    (hon : t.appliesOn f.paymentDay = true) (hcert : f.certificate = some true)
    (hppa : f.principalPurposeAbuse = none) :
    ∃ granted, treatyStage f dom = .ask (.principalPurpose f.txnId) (.value dom) granted := by
  simp [treatyStage, ht, hon, hcert, pptGate, hmli, hppa, Verdict.bind]

/-- An unknown certificate blocks every treaty that would apply. -/
theorem unknown_certificate_blocks_treaty (f : WhtFacts) (dom : WhtResult) (t : Treaty)
    (ht : findTreaty f.residenceIso2 = some t) (hon : t.appliesOn f.paymentDay = true)
    (hcert : f.certificate = none) :
    treatyStage f dom = .blocked (.missing [.taxResidencyCertificate]) := by
  simp [treatyStage, ht, hon, hcert]

/-! ### Withholding regression cases -/

def noDebtFacts : DebtTreatyFacts := ⟨some false, some false⟩

def companyHolding (bp : Nat) : DividendTreatyFacts :=
  ⟨bp, some true, some false, some true, some false⟩

def payment (iso : String) (eu : Bool) (b : Beneficiary) (i : Income) (day : Day) : WhtFacts :=
  { txnId := 1, residenceIso2 := iso, residenceEuMember := eu, beneficiary := b, income := i,
    paymentDay := day, certificate := some true, principalPurposeAbuse := some false,
    paymentAccountEoi := some true, artificialTransaction := some false, directive := .notClaimed }

/-- Germany 2026 (not MLI-covered): company holding `10%` gets the `5%` reduced rate. -/
theorem case_de_dividend_reduced :
    effectiveWht (payment "DE" true .legalPerson (.dividends .calendarYear (companyHolding 1000)) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 500⟩ := by decide +kernel

/-- Germany 2026: a `5%` holding stays on the `15%` general rate, below the domestic `16%`. -/
theorem case_de_dividend_general :
    effectiveWht (payment "DE" true .legalPerson (.dividends .calendarYear (companyHolding 500)) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 1500⟩ := by decide +kernel

/-- Germany 2025: domestic dividend rate `10%` beats the `15%` general treaty rate. -/
theorem case_de_dividend_2025_domestic :
    effectiveWht (payment "DE" true .legalPerson (.dividends .calendarYear (companyHolding 500)) (ymd 2025 6 1))
      = .value ⟨.domesticDividend, 1000⟩ := by decide +kernel

/-- United Kingdom: the new treaty is not applied in 2025, and REIT-type dividends are `15%` in 2026. -/
theorem case_gb_in_force_and_reit :
    effectiveWht (payment "GB" false .legalPerson (.dividends .calendarYear (companyHolding 500)) (ymd 2025 6 1))
      = .value ⟨.domesticDividend, 1000⟩ ∧
    effectiveWht (payment "GB" false .legalPerson
        (.dividends .calendarYear ⟨500, some true, some false, some true, some true⟩) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 1500⟩ ∧
    effectiveWht (payment "GB" false .legalPerson (.dividends .calendarYear (companyHolding 1000)) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 0⟩ := by decide +kernel

/-- Netherlands tiers: `10%` company holding is `5%`, `25%` is `0%`. -/
theorem case_nl_tiers :
    effectiveWht (payment "NL" true .legalPerson (.dividends .calendarYear (companyHolding 1000)) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 500⟩ ∧
    effectiveWht (payment "NL" true .legalPerson (.dividends .calendarYear (companyHolding 2500)) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 0⟩ := by decide +kernel

/-- Andorra: `0%` needs the 365-day holding; without it the `5%` general rate applies. -/
theorem case_ad_holding_period :
    effectiveWht (payment "AD" false .legalPerson
        (.dividends .calendarYear ⟨1000, some true, some false, some false, some false⟩) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 500⟩ ∧
    effectiveWht (payment "AD" false .legalPerson
        (.dividends .calendarYear ⟨1000, some true, some false, none, some false⟩) (ymd 2026 6 1))
      = .blocked (.missing [.holdingPeriod]) := by decide +kernel

/-- Finland: reduced royalty limb `2.5%` (`250` bp). -/
theorem case_fi_royalties_reduced :
    effectiveWht (payment "FI" true .legalPerson (.royalties ⟨some true, some false⟩) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 250⟩ := by decide +kernel

/-- Russia (suspended 2024-10-14): treaty `15%` the day before, domestic `16%` from that day. -/
theorem case_ru_suspension_boundary :
    effectiveWht (payment "RU" false .legalPerson (.interest noDebtFacts) (ymd 2024 10 13))
      = .value ⟨.treatyCap, 1500⟩ ∧
    effectiveWht (payment "RU" false .legalPerson (.interest noDebtFacts) (ymd 2024 10 14))
      = .value ⟨.domesticStandard16, 1600⟩ := by decide +kernel

/-- Belarus (suspended 2024-11-12): royalties fall back to `16%` and a natural person loses the `10%`
    treaty-state rate. -/
theorem case_by_suspension :
    effectiveWht (payment "BY" false .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1))
      = .value ⟨.domesticStandard16, 1600⟩ ∧
    effectiveWht (payment "BY" false .naturalPerson (.royalties noDebtFacts) (ymd 2026 6 1))
      = .value ⟨.domesticStandard16, 1600⟩ := by decide +kernel

/-- France is MLI-covered: an unknown principal purpose asks; abuse keeps the domestic rate. -/
theorem case_fr_ppt :
    effectiveWht { payment "FR" true .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1) with
        principalPurposeAbuse := none }
      = .ask (.principalPurpose 1) (.value ⟨.domesticStandard16, 1600⟩) (.value ⟨.treatyCap, 1000⟩) ∧
    effectiveWht { payment "FR" true .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1) with
        principalPurposeAbuse := some true }
      = .value ⟨.domesticStandard16, 1600⟩ := by decide +kernel

/-- No certificate: blocked; certificate refused: domestic rate. -/
theorem case_certificate :
    effectiveWht { payment "AT" true .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1) with
        certificate := none }
      = .blocked (.missing [.taxResidencyCertificate]) ∧
    effectiveWht { payment "AT" true .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1) with
        certificate := some false }
      = .value ⟨.domesticStandard16, 1600⟩ := by decide +kernel

/-- `Art. 224(4) lit. c)`: artificial payment to an account without exchange of information is `50%`,
    overriding the `3%` Austrian cap; an unknown artificiality asks. -/
theorem case_anti_avoidance_50 :
    effectiveWht { payment "AT" true .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1) with
        paymentAccountEoi := some false, artificialTransaction := some true }
      = .value ⟨.antiAvoidance50, 5000⟩ ∧
    effectiveWht { payment "AT" true .legalPerson (.royalties noDebtFacts) (ymd 2026 6 1) with
        paymentAccountEoi := some false, artificialTransaction := none }
      = .ask (.artificialTransaction 1) (.value ⟨.antiAvoidance50, 5000⟩) (.value ⟨.treatyCap, 300⟩) := by
  decide +kernel

/-- Natural person resident in Germany: domestic `10%` (`lit. c^1)`), then the `3%` treaty cap. -/
theorem case_individual_interest :
    effectiveWht (payment "DE" true .naturalPerson (.interest noDebtFacts) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 300⟩ := by decide +kernel

/-- Directive exemption is `0%`; claimed for commissions it is outside scope. -/
theorem case_directive :
    effectiveWht { payment "IT" true .legalPerson (.dividends .calendarYear (companyHolding 500)) (ymd 2026 6 1) with
        directive := .exempt }
      = .blocked (.notCovered .directiveOutsideScope) ∧
    effectiveWht { payment "IT" true .legalPerson (.dividends .calendarYear (companyHolding 1000)) (ymd 2026 6 1) with
        directive := .exempt }
      = .value ⟨.directiveExempt, 0⟩ ∧
    effectiveWht { payment "IT" true .legalPerson .commissions (ymd 2026 6 1) with directive := .exempt }
      = .blocked (.notCovered .directiveOutsideScope) := by decide +kernel

/-- Commissions: Belgium caps at `5%`; Germany has no commissions article in the registry. -/
theorem case_commissions :
    effectiveWht (payment "BE" true .legalPerson .commissions (ymd 2026 6 1))
      = .value ⟨.treatyCap, 500⟩ ∧
    effectiveWht (payment "DE" true .legalPerson .commissions (ymd 2026 6 1))
      = .blocked (.notCovered .commissionsWithoutTreatyCap) := by decide +kernel

/-- State or central-bank debt is exempt under the South African treaty. -/
theorem case_sovereign_interest :
    effectiveWht (payment "ZA" false .legalPerson (.interest ⟨some false, some true⟩) (ymd 2026 6 1))
      = .value ⟨.treatyCap, 0⟩ := by decide +kernel

/-! ## 5. EU social-security coordination (Reg. 883/2004 Title II, Reg. 987/2009) -/

inductive ActivityKind where
  | employed
  | selfEmployed
deriving DecidableEq, Repr

/-- Art. 12(1)-(3): whether the posted person replaces someone. -/
inductive Replacement where
  | notReplacing
  /-- Art. 12(3): replaces a posted person who did not complete the work; `combinedMonths` covers all. -/
  | replacesUncompleted (combinedMonths : Nat)
  /-- Any other replacement of a posted person (barred by Art. 12(1)-(2)). -/
  | replacesOther
deriving DecidableEq, Repr

structure PostingFacts where
  activity : ActivityKind
  sendingState : String
  hostState : String
  anticipatedMonths : Nat
  replacement : Replacement
  /-- Reg. 987/2009 Art. 14(1): recruited with a view to being sent (employed persons only). -/
  recruitedForPosting : Bool
  /-- 987/2009 Art. 14(2): employer ordinarily performs substantial activities in the sending state;
      Art. 14(3): self-employed person habitually carries out substantial activities there. -/
  substantialHomeActivity : Option Bool
  /-- Art. 12(1): work performed on the sending employer's behalf; Art. 12(2) with 987/2009
      Art. 14(4): a similar self-employed activity. -/
  directLink : Option Bool
  /-- 987/2009 Art. 14(1), (3): at least three months under the sending state's legislation or activity. -/
  priorThreeMonths : Option Bool
  /-- 987/2009 Art. 14(1a): two months have passed since a previous 24-month posting to that state. -/
  cooldownRespected : Option Bool
deriving DecidableEq, Repr

/-- Art. 12(1)-(2): maximum anticipated duration. -/
def postingMaxMonths : Nat := 24

def postingConditions (p : PostingFacts) : List (Option Bool × FactKey) :=
  [(p.substantialHomeActivity, .substantialHomeActivity), (p.directLink, .directLink),
   (p.cooldownRespected, .postingCooldown)] ++
  (if p.activity == .selfEmployed || p.recruitedForPosting then
    [(p.priorThreeMonths, .priorThreeMonths)] else [])

def postingDurationOk (p : PostingFacts) : Bool :=
  decide (p.anticipatedMonths ≤ postingMaxMonths) &&
    match p.replacement with
    | .notReplacing => true
    | .replacesUncompleted c => decide (c ≤ postingMaxMonths)
    | .replacesOther => false

/-- Art. 12: the sending state's legislation continues when every condition holds; otherwise
    Art. 11(3)(a) applies the legislation of the state where the work is done. -/
def postingLegislation (p : PostingFacts) : Verdict String :=
  if p.sendingState == p.hostState then .blocked (.notCovered .postingWithinOneState)
  else if !postingDurationOk p then .value p.hostState
  else
    let conds := postingConditions p
    if conds.any (fun c => c.1 == some false) then .value p.hostState
    else
      match conds.filterMap (fun c => if c.1.isNone then some c.2 else none) with
      | [] => .value p.sendingState
      | keys => .blocked (.missing keys)

/-- One state in which a person works under Art. 13, with Reg. 987/2009 Art. 14(8) criteria. -/
structure StateActivity where
  state : String
  /-- Share of each indicative criterion in this state, in basis points: working time and/or
      remuneration (employed); turnover, working time, services, income (self-employed). -/
  criteriaBp : List Nat
  /-- Reg. 987/2009 Art. 14(5b): marginal activities are disregarded. -/
  marginal : Option Bool
deriving DecidableEq, Repr

structure MultiStateFacts where
  residence : String
  employed : List StateActivity
  selfEmployed : List StateActivity
  /-- Registered office or place of business of each employer (987/2009 Art. 14(5a)), one per employer. -/
  employerSeats : List String
  /-- Art. 13(2)(b) with 987/2009 Art. 14(9). -/
  centreOfInterest : Option String
deriving DecidableEq, Repr

/-- Reg. 987/2009 Art. 14(8): the `25 %` indicator. -/
def substantialThresholdBp : Nat := 2500

def dropMarginal : List StateActivity → Verdict (List StateActivity)
  | [] => .value []
  | a :: as =>
      match a.marginal with
      | none => .blocked (.missing [.marginalActivity a.state])
      | some true => dropMarginal as
      | some false => (dropMarginal as).bind fun rest => .value (a :: rest)

/-- Substantial part of the activity in `state` (987/2009 Art. 14(8)). -/
def substantialIn (state : String) (acts : List StateActivity) : Verdict Bool :=
  match acts.find? (·.state == state) with
  | none => .value false
  | some a =>
      if a.criteriaBp.isEmpty then .blocked (.missing [.activityCriteria state])
      else if a.criteriaBp.all (substantialThresholdBp ≤ ·) then .value true
      else if a.criteriaBp.all (· < substantialThresholdBp) then .value false
      else .ask (.substantialActivity state) (.value true) (.value false)

/-- Art. 13(1)(b)(i)-(iv): employer seat rules when the residence state is not substantial. -/
def employerSeatRule (residence : String) (seats : List String) : Verdict String :=
  match seats with
  | [] => .blocked (.missing [.employerSeat])
  | [s] => .value s
  | _ =>
      match seats.eraseDups with
      | [s] => .value s
      | [a, b] =>
          if a == residence then .value b
          else if b == residence then .value a
          else .value residence
      | _ => .value residence

/-- Art. 13(1)-(3): employed activity takes priority (Art. 13(3)); a single remaining state is
    Art. 11(3)(a); several states go to residence when substantial, otherwise to the employer seat
    (employed) or the centre of interest (self-employed). -/
def multiStateLegislation (m : MultiStateFacts) : Verdict String :=
  (dropMarginal m.employed).bind fun emp =>
    match (emp.map (·.state)).eraseDups with
    | [st] => .value st
    | _ :: _ :: _ =>
        (substantialIn m.residence emp).bind fun sub =>
          if sub then .value m.residence else employerSeatRule m.residence m.employerSeats
    | [] =>
        (dropMarginal m.selfEmployed).bind fun se =>
          match (se.map (·.state)).eraseDups with
          | [] => .blocked (.notCovered .noActivity)
          | [st] => .value st
          | _ :: _ :: _ =>
              (substantialIn m.residence se).bind fun sub =>
                if sub then .value m.residence
                else
                  match m.centreOfInterest with
                  | some c => .value c
                  | none => .blocked (.missing [.centreOfInterest])

inductive Situation where
  /-- Art. 11(3)(a): activity in one Member State. -/
  | singleState (state : String)
  /-- Art. 11(3)(b), Art. 13(4): civil servant. -/
  | civilServant (administrationState : String)
  | posting (p : PostingFacts)
  | multiState (m : MultiStateFacts)
deriving DecidableEq, Repr

/-- Art. 16(1): exception agreed between Member States. -/
inductive Art16Status where
  | noAgreement
  | agreed (state : String)
  | unknown
deriving DecidableEq, Repr

/-- Art. 11(1): exactly one Member State's legislation, determined by Title II. -/
def applicableLegislation (s : Situation) (art16 : Art16Status) : Verdict String :=
  match art16 with
  | .agreed st => .value st
  | .unknown => .blocked (.missing [.art16Agreement])
  | .noAgreement =>
      match s with
      | .singleState st => .value st
      | .civilServant st => .value st
      | .posting p => postingLegislation p
      | .multiState m => multiStateLegislation m

/-! ### Romanian contributions and the A1 attestation (987/2009 Arts. 5, 19) -/

inductive ContributionChannel where
  /-- Employer payroll: CAS, CASS and employer CAM. -/
  | payrollD112
  /-- Self-declared income in the single return: CAS and CASS, no CAM. -/
  | selfDeclaredD212
deriving DecidableEq, Repr

/-- Portable document A1 (987/2009 Art. 19(2)). -/
inductive A1Evidence where
  | unknown
  | noneIssued
  | issued (state : String) (validFrom : Day) (validUntil : Option Day) (withdrawn : Bool)
deriving DecidableEq, Repr

structure RoContributions where
  romanianLegislation : Bool
  casBp : Nat
  cassBp : Nat
  camBp : Nat
deriving DecidableEq, Repr

/-- CAS `25%`, CASS `10%`, CAM `2.25%` (employer only), from `Payroll_Gold`. -/
def roDue (ch : ContributionChannel) : RoContributions :=
  ⟨true, 2500, 1000, match ch with | .payrollD112 => 225 | .selfDeclaredD212 => 0⟩

def roExempt : RoContributions := ⟨false, 0, 0, 0⟩

/-- Issuing state of an A1 that covers `day` and has not been withdrawn. -/
def A1Evidence.validOn (a1 : A1Evidence) (day : Day) : Option String :=
  match a1 with
  | .issued st start stop withdrawn =>
      if !withdrawn && decide (start ≤ day) &&
          (match stop with | some u => decide (day ≤ u) | none => true) then some st
      else none
  | _ => none

def contributionsWithoutA1 (legislation : Verdict String) (ch : ContributionChannel) :
    Verdict RoContributions :=
  legislation.bind fun st =>
    if st == "RO" then .value (roDue ch) else .blocked (.missing [.a1Certificate])

/-- A valid A1 binds Romanian institutions (987/2009 Art. 5(1)): a foreign A1 removes Romanian
    contributions, a Romanian A1 keeps them. Without a valid A1, Romanian legislation means
    contributions are due, and foreign legislation still needs the A1 before payroll can stop them. -/
def roContributions (legislation : Verdict String) (a1 : A1Evidence) (ch : ContributionChannel)
    (day : Day) : Verdict RoContributions :=
  match a1 with
  | .unknown => .blocked (.missing [.a1Certificate])
  | _ =>
      match a1.validOn day with
      | some st => .value (if st == "RO" then roDue ch else roExempt)
      | none => contributionsWithoutA1 legislation ch

def crossBorderContributions (s : Situation) (art16 : Art16Status) (a1 : A1Evidence)
    (ch : ContributionChannel) (day : Day) : Verdict RoContributions :=
  roContributions (applicableLegislation s art16) a1 ch day

/-! ### Coordination theorems -/

/-- Art. 11(1) with Art. 12: a posting ends in exactly one state, the sending or the host state. -/
theorem posting_single_state (p : PostingFacts) :
    (postingLegislation p).Holds (fun s => s = p.sendingState ∨ s = p.hostState) := by
  unfold postingLegislation
  dsimp only
  split
  · trivial
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inl rfl
        · trivial

/-- Art. 12(1)-(2): up to 24 months, with every condition met, the sending state's legislation continues. -/
theorem posting_within_24_months_keeps_sending_state (p : PostingFacts)
    (hne : p.sendingState ≠ p.hostState) (hm : p.anticipatedMonths ≤ 24)
    (hr : p.replacement = .notReplacing) (h1 : p.substantialHomeActivity = some true)
    (h2 : p.directLink = some true) (h3 : p.priorThreeMonths = some true)
    (h4 : p.cooldownRespected = some true) :
    postingLegislation p = .value p.sendingState := by
  have hd : postingDurationOk p = true := by
    simp [postingDurationOk, postingMaxMonths, hm, hr]
  unfold postingLegislation postingConditions
  by_cases hc : p.activity = .selfEmployed ∨ p.recruitedForPosting = true <;> simp_all

/-- Beyond 24 months the host state's legislation applies (Art. 11(3)(a)) absent an Art. 16 agreement. -/
theorem posting_over_24_months_switches_to_host (p : PostingFacts)
    (hne : p.sendingState ≠ p.hostState) (hm : 24 < p.anticipatedMonths) :
    applicableLegislation (.posting p) .noAgreement = .value p.hostState := by
  have hgt : ¬ p.anticipatedMonths ≤ postingMaxMonths := by unfold postingMaxMonths; omega
  have hd : postingDurationOk p = false := by simp [postingDurationOk, hgt]
  simp [applicableLegislation, postingLegislation, hne, hd]

/-- Art. 16(1): an agreed exception decides, whatever Title II would give. -/
theorem art16_agreement_decides (s : Situation) (st : String) :
    applicableLegislation s (.agreed st) = .value st := rfl

/-- Art. 13(3): one non-marginal employed state wins over any self-employed activity elsewhere. -/
theorem employed_activity_takes_priority (m : MultiStateFacts) (a : StateActivity)
    (hemp : m.employed = [a]) (hm : a.marginal = some false) :
    multiStateLegislation m = .value a.state := by
  simp only [multiStateLegislation, hemp, dropMarginal, hm, Verdict.bind, List.map]
  rfl

/-- 987/2009 Art. 5(1): a valid foreign A1 removes all Romanian contributions. -/
theorem valid_foreign_a1_exempts (legislation : Verdict String) (ch : ContributionChannel)
    (day : Day) (st : String) (start : Day) (stop : Option Day) (hst : st ≠ "RO")
    (hfrom : start ≤ day) (huntil : ∀ u, stop = some u → day ≤ u) :
    roContributions legislation (.issued st start stop false) ch day = .value roExempt := by
  have hv : (A1Evidence.issued st start stop false).validOn day = some st := by
    cases stop with
    | none => simp [A1Evidence.validOn, hfrom]
    | some u => simp [A1Evidence.validOn, hfrom, huntil u rfl]
  simp [roContributions, hv, hst]

/-- Romanian legislation and no A1: CAS, CASS (and CAM on payroll) are due. -/
theorem ro_legislation_without_a1_due (ch : ContributionChannel) (day : Day) :
    roContributions (.value "RO") .noneIssued ch day = .value (roDue ch) := by
  simp [roContributions, A1Evidence.validOn, contributionsWithoutA1, Verdict.bind]

/-- An unknown A1 position always blocks. -/
theorem unknown_a1_blocks (legislation : Verdict String) (ch : ContributionChannel) (day : Day) :
    roContributions legislation .unknown ch day = .blocked (.missing [.a1Certificate]) := rfl

/-! ### Coordination regression cases -/

def postingRoToDe (months : Nat) : PostingFacts :=
  { activity := .employed, sendingState := "RO", hostState := "DE", anticipatedMonths := months,
    replacement := .notReplacing, recruitedForPosting := false, substantialHomeActivity := some true,
    directLink := some true, priorThreeMonths := none, cooldownRespected := some true }

/-- Posting RO to DE: 24 months stays RO (contributions due), 25 months goes to DE (A1 needed),
    25 months under an Art. 16 agreement for RO stays RO. -/
theorem case_posting :
    crossBorderContributions (.posting (postingRoToDe 24)) .noAgreement .noneIssued .payrollD112 (ymd 2026 6 1)
      = .value ⟨true, 2500, 1000, 225⟩ ∧
    applicableLegislation (.posting (postingRoToDe 25)) .noAgreement = .value "DE" ∧
    crossBorderContributions (.posting (postingRoToDe 25)) .noAgreement .noneIssued .payrollD112 (ymd 2026 6 1)
      = .blocked (.missing [.a1Certificate]) ∧
    applicableLegislation (.posting (postingRoToDe 25)) (.agreed "RO") = .value "RO" := by
  decide +kernel

/-- Recruited for posting without three prior months: unknown blocks, `false` goes to the host state;
    rotating replacement goes to the host state; replacing an uncompleted posting within 24 months keeps RO. -/
theorem case_posting_conditions :
    postingLegislation { postingRoToDe 12 with recruitedForPosting := true }
      = .blocked (.missing [.priorThreeMonths]) ∧
    postingLegislation { postingRoToDe 12 with recruitedForPosting := true, priorThreeMonths := some false }
      = .value "DE" ∧
    postingLegislation { postingRoToDe 12 with replacement := .replacesOther } = .value "DE" ∧
    postingLegislation { postingRoToDe 12 with replacement := .replacesUncompleted 20 } = .value "RO" ∧
    postingLegislation { postingRoToDe 12 with replacement := .replacesUncompleted 30 } = .value "DE" := by
  decide +kernel

def act (st : String) (crit : List Nat) : StateActivity := ⟨st, crit, some false⟩

/-- Art. 13(1): residence RO with `30%` → RO; with `10%` and one employer in DE → DE;
    two employers seated in RO and AT → AT (iii); two employers in DE and AT → RO (iv);
    split criteria → ask. -/
theorem case_multi_state_employed :
    multiStateLegislation ⟨"RO", [act "RO" [3000, 3000], act "DE" [7000, 7000]], [], ["DE"], none⟩
      = .value "RO" ∧
    multiStateLegislation ⟨"RO", [act "RO" [1000, 1000], act "DE" [9000, 9000]], [], ["DE"], none⟩
      = .value "DE" ∧
    multiStateLegislation ⟨"RO", [act "RO" [1000, 1000], act "AT" [9000, 9000]], [], ["RO", "AT"], none⟩
      = .value "AT" ∧
    multiStateLegislation ⟨"RO", [act "RO" [1000, 1000], act "AT" [9000, 9000]], [], ["DE", "AT"], none⟩
      = .value "RO" ∧
    multiStateLegislation ⟨"RO", [act "RO" [3000, 1000], act "DE" [7000, 9000]], [], ["DE"], none⟩
      = .ask (.substantialActivity "RO") (.value "RO") (.value "DE") := by
  decide +kernel

/-- 987/2009 Art. 14(5b): a marginal employed activity in DE is disregarded, so Art. 13(2) decides
    the self-employed activity in RO and HU; unknown marginality blocks. -/
theorem case_marginal_and_self_employed :
    multiStateLegislation ⟨"RO", [⟨"DE", [300], some true⟩],
        [act "RO" [4000], act "HU" [6000]], [], none⟩ = .value "RO" ∧
    multiStateLegislation ⟨"RO", [⟨"DE", [300], some true⟩],
        [act "RO" [1000], act "HU" [9000]], [], some "HU"⟩ = .value "HU" ∧
    multiStateLegislation ⟨"RO", [⟨"DE", [300], none⟩], [act "RO" [4000]], [], none⟩
      = .blocked (.missing [.marginalActivity "DE"]) := by
  decide +kernel

/-- Art. 13(3): employed in AT, self-employed in RO → AT; with a valid Austrian A1 RO payroll owes
    nothing, a withdrawn one falls back to the determination and needs an A1. -/
theorem case_a1_wiring :
    applicableLegislation (.multiState ⟨"RO", [act "AT" [10000]], [act "RO" [10000]], ["AT"], none⟩)
        .noAgreement = .value "AT" ∧
    crossBorderContributions (.multiState ⟨"RO", [act "AT" [10000]], [act "RO" [10000]], ["AT"], none⟩)
        .noAgreement (.issued "AT" (ymd 2026 1 1) (some (ymd 2027 12 31)) false) .selfDeclaredD212 (ymd 2026 6 1)
      = .value roExempt ∧
    crossBorderContributions (.multiState ⟨"RO", [act "AT" [10000]], [act "RO" [10000]], ["AT"], none⟩)
        .noAgreement (.issued "AT" (ymd 2026 1 1) none true) .selfDeclaredD212 (ymd 2026 6 1)
      = .blocked (.missing [.a1Certificate]) ∧
    crossBorderContributions (.singleState "RO") .noAgreement .noneIssued .selfDeclaredD212 (ymd 2026 6 1)
      = .value ⟨true, 2500, 1000, 0⟩ := by
  decide +kernel

end RoFiscal.L2.DttCrossBorder_SpecB_Opus
