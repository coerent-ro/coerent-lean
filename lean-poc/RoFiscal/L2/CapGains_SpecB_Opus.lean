-- ABOUTME: Blind Lean 4 specification of Romanian Fiscal Code Title IV Arts. 91-117 (investments, crypto, pensions, agriculture, prizes, gambling, real estate, other sources).
-- ABOUTME: Self-contained core Lean 4.36.0; encodes the 2025 and 2026 statutory rules with concrete and universal theorems checked by the kernel.

namespace RoFiscal.BlindCapGainsOpus

/-!
# Lane B: capital gains and passive personal income, 2025 vs 2026

Sources, and nothing else:
- `data/processed/fiscal_code_official.json`: consolidated text, snapshot 2026-12-10 (the 2026 wording).
- `data/processed/tier1_article_manifest.json` (`lane_b_capgains`) and `batch_b_payroll.json`
  (`summary_rates_and_thresholds_2025_2026`): rates and application dates of Legea 141/2025,
  Legea 239/2025, OUG 89/2025 and OUG 156/2024.
- `data/raw/batch_a/legea_141_2025.pdf` Art. VII and `data/raw/batch_a/L_239_2025.pdf` Art. XIII:
  the days from which each amendment applies.
- `data/processed/historical_2025_regimes.json` Art. 97 and the lexifina mirror commit
  `37ba5f125c44a3e578402efe98dbe8d6e299aeb7` (the tree just before the 2025-08-01 Legea 141/2025 commit)
  for the 2025 wording of Arts. 110, 116 and 123.

Conventions:
- Money is `Int` bani (1 leu = 100 bani). Rates are `Nat` basis points (1% = 100).
- `pct r x` is `max 0 x * r / 10000`: the base is clamped at zero, and the result rounds down to whole bani.
  The statute fixes no rounding for these taxes; rounding down is this specification's choice.
- Dates are proleptic Gregorian `Date`s compared by their day number.
- The rules cover days from 2025-01-01. Functions are total, but their values before 2025 are not a
  statement about earlier law (e.g. dividends were 8% in 2024).
-/

/-! ## 1. Money, rates, dates -/

def lei (n : Int) : Int := n * 100

/-- `r` basis points of the non-negative part of `x`, rounded down to whole bani. -/
def pct (r : Nat) (x : Int) : Int := max 0 x * (r : Int) / 10000

def pos (x : Int) : Int := max 0 x

def sumInt (xs : List Int) : Int := xs.foldl (· + ·) 0

structure Date where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

/-- Day number of a Gregorian date (H. Hinnant's days-from-civil, shifted so year 0 March 1 is day 0).
    Only differences and comparisons of day numbers are used. -/
def Date.toDays (t : Date) : Nat :=
  let y := if t.m ≤ 2 then t.y - 1 else t.y
  let era := y / 400
  let yoe := y - era * 400
  let mp := (t.m + 9) % 12
  let doy := (153 * mp + 2) / 5 + t.d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- `a` is on or after `b`. -/
def Date.onOrAfter (a b : Date) : Bool := b.toDays ≤ a.toDays

/-- Whole days from `a` to `b` (zero if `b` precedes `a`). -/
def daysBetween (a b : Date) : Nat := b.toDays - a.toDays

def Date.addYears (t : Date) (n : Nat) : Date := { t with y := t.y + n }

/-- Art. 97 alin. (7) and alin. (8^1), Art. 115, Art. 116 alin. (2^1), Art. 123 alin. (1^2): the
    2026 wording applies from this day (Legea 141/2025 Art. VII alin. (1) lit. c); Legea 239/2025
    Art. XIII alin. (2) lit. b)-d); OUG 89/2025). -/
def day2026 : Date := ⟨2026, 1, 1⟩

/-- Legea 141/2025 Art. VII alin. (1): Art. II applies from 1 August 2025 (Art. 97^1, Art. 110
    alin. (2) and (2^2) for income paid from this day). -/
def legea141Day : Date := ⟨2025, 8, 1⟩

/-- OUG 11/2025 repealed Art. 101^1 with effect from this day. -/
def art101_1RepealDay : Date := ⟨2025, 3, 13⟩

/-! ## 2. Investments (Arts. 91-98, 97^1) -/

inductive InvestmentIncome where
  /-- Art. 97 alin. (1): sight deposits / current accounts, collective housing savings. -/
  | sightInterest
  /-- Art. 97 alin. (2): term deposits, savings instruments, civil contracts. -/
  | termInterest
  /-- Art. 97 alin. (3): interest paid on lent securities during the loan. -/
  | lentSecuritiesInterest
  /-- Art. 97 alin. (5): liquidation of a legal person or reduction of share capital. -/
  | liquidation
  /-- Art. 97 alin. (7): dividends. -/
  | dividend
  /-- Art. 97 alin. (7): gain from holding units in collective investment undertakings. -/
  | fundUnitGain
deriving DecidableEq, Repr

/-- Final withholding rate for Art. 97 alin. (1)-(3), (5), (7) income.
    `distributedOn` is the payment/registration/distribution day. `interimDividend2025` marks a
    dividend distributed on 2025 interim financial statements (Legea 141/2025 Art. VII alin. (2):
    "cota de impozit pe dividende este de 10%, fara recalcularea impozitului"). -/
def investmentRateBps (kind : InvestmentIncome) (distributedOn : Date) (interimDividend2025 : Bool) : Nat :=
  match kind with
  | .dividend | .fundUnitGain =>
    if interimDividend2025 then 1000
    else if distributedOn.onOrAfter day2026 then 1600 else 1000
  | _ => 1000

def investmentTax (kind : InvestmentIncome) (distributedOn : Date) (interimDividend2025 : Bool)
    (amount : Int) : Int :=
  pct (investmentRateBps kind distributedOn interimDividend2025) amount

/-- Art. 97^1 alin. (1): interest on bonds issued by Romanian-resident companies on capital markets
    outside Romania, 10%, self-assessed in the D212 (alin. (2)). Applies to interest registered in
    the taxpayer's account from 2025-08-01 (Legea 141/2025 Art. VII alin. (1) lit. d)). -/
def art97_1Applies (registeredOn : Date) : Bool := registeredOn.onOrAfter legea141Day

def art97_1RateBps : Nat := 1000

/-! ### 2.1 Romanian intermediary withholding, Art. 97 alin. (8^1)-(8^5) -/

/-- Art. 97 alin. (8^1): rate on one gain, by transfer day and holding period.
    2026 (Legea 239/2025 Art. XIII alin. (2) lit. c), gains from 2026-01-01): "3% ... mai mare de
    365 de zile inclusiv", "6% ... mai mica de 365 de zile". 2025: 1% and 3%. -/
def brokerRateBps (transferDay : Date) (heldDays : Nat) : Nat :=
  if transferDay.onOrAfter day2026 then
    (if heldDays ≥ 365 then 300 else 600)
  else
    (if heldDays ≥ 365 then 100 else 300)

/-- One acquisition lot of a symbol, kept in acquisition order. -/
structure Lot where
  acquired : Date
  qty : Nat
deriving DecidableEq, Repr

/-- One symbol's position at a Romanian intermediary: FIFO lots (alin. (8^1) last sentence,
    "primul intrat - primul iesit, pe fiecare simbol") and the total fiscal cost, including
    acquisition costs, for the weighted-average price (alin. (8^2)). -/
structure Ledger where
  lots : List Lot
  qty : Nat
  cost : Int
deriving DecidableEq, Repr

def Ledger.empty : Ledger := ⟨[], 0, 0⟩

def Ledger.buy (l : Ledger) (day : Date) (qty : Nat) (cost : Int) : Ledger :=
  { lots := l.lots ++ [⟨day, qty⟩], qty := l.qty + qty, cost := l.cost + cost }

/-- Take `q` units from the oldest lots first: (lots taken, lots left). -/
def fifoTake : List Lot → Nat → List Lot × List Lot
  | [], _ => ([], [])
  | l :: ls, q =>
    if q = 0 then ([], l :: ls)
    else if l.qty ≤ q then
      let r := fifoTake ls (q - l.qty)
      (l :: r.1, r.2)
    else
      ([⟨l.acquired, q⟩], ⟨l.acquired, l.qty - q⟩ :: ls)

structure Sale where
  day : Date
  qty : Nat
  proceeds : Int
  /-- Transfer costs, part of the fiscal value under alin. (8^2). -/
  costs : Int
deriving DecidableEq, Repr

/-- Units of the taken lots held at least 365 days on the sale day. -/
def longQty (sale : Date) (taken : List Lot) : Nat :=
  (taken.filter (fun t => daysBetween t.acquired sale ≥ 365)).foldl (fun a t => a + t.qty) 0

structure SaleResult where
  gain : Int
  tax : Int
  ledger : Ledger
deriving DecidableEq, Repr

/-- Withholding on one sale. Gain = proceeds - transfer costs - weighted-average cost of the units
    sold (alin. (8^2)). The gain is split over the FIFO lots by quantity; the long part (held
    >= 365 days) and the short part are taxed at their own rates. A loss is taxed at zero and is
    neither carried forward nor offset (alin. (8^5)). `none` when the sale exceeds the position or
    sells nothing. -/
def Ledger.sell (l : Ledger) (s : Sale) : Option SaleResult :=
  if s.qty = 0 ∨ l.qty < s.qty then none
  else
    let soldCost := l.cost * (s.qty : Int) / (l.qty : Int)
    let gain := s.proceeds - s.costs - soldCost
    let split := fifoTake l.lots s.qty
    let qLong := longQty s.day split.1
    let qShort := s.qty - qLong
    let weighted : Int :=
      (brokerRateBps s.day 365 : Int) * qLong + (brokerRateBps s.day 0 : Int) * qShort
    let tax := pos gain * weighted / (10000 * (s.qty : Int))
    some ⟨gain, tax, ⟨split.2, l.qty - s.qty, l.cost - soldCost⟩⟩

inductive Trade where
  | buy (day : Date) (qty : Nat) (cost : Int)
  | sell (s : Sale)
deriving DecidableEq, Repr

/-- Positions per symbol. -/
abbrev Portfolio := List (String × Ledger)

def Portfolio.get (p : Portfolio) (sym : String) : Ledger :=
  match p.find? (fun e => e.1 == sym) with
  | some e => e.2
  | none => Ledger.empty

def Portfolio.set (p : Portfolio) (sym : String) (l : Ledger) : Portfolio :=
  (sym, l) :: p.filter (fun e => e.1 != sym)

/-- Run trades in order; total withholding, or `none` if a sale exceeds its symbol's position. -/
def runTrades : Portfolio → List (String × Trade) → Option Int
  | _, [] => some 0
  | p, (sym, .buy day qty cost) :: ts => runTrades (p.set sym ((p.get sym).buy day qty cost)) ts
  | p, (sym, .sell s) :: ts =>
    match (p.get sym).sell s with
    | none => none
    | some r => (runTrades (p.set sym r.ledger) ts).map (r.tax + ·)

/-! ### 2.2 Direct and foreign-intermediary gains, Arts. 96, 119, 123 alin. (1^2) -/

/-- Art. 123 alin. (1^2): rate on the net annual taxable gain. 16% for 2026 income (Legea 239/2025
    Art. XIII alin. (2) lit. b), "veniturile aferente anului 2026"); 10% for 2025 income. -/
def netGainRateBps (incomeYear : Nat) : Nat := if incomeYear ≥ 2026 then 1600 else 1000

/-- A net annual loss not yet recovered, with the year it arose. -/
structure Loss where
  origin : Nat
  amount : Int
deriving DecidableEq, Repr

/-- A loss from year Y is recoverable in Y+1 .. Y+5 (Art. 119 alin. (2), (3) lit. a)). -/
def Loss.usableIn (l : Loss) (year : Nat) : Bool := l.origin < year && year ≤ l.origin + 5

/-- Spend at most `budget` on losses, oldest first (alin. (3) lit. a)). Expired losses are dropped as
    definitive (lit. c)). Returns (amount used, losses left). The list is in chronological order. -/
def consumeLosses (year : Nat) : Int → List Loss → Int × List Loss
  | _, [] => (0, [])
  | budget, l :: ls =>
    if l.origin + 5 < year then consumeLosses year budget ls
    else if l.usableIn year then
      let use := max 0 (min budget l.amount)
      let r := consumeLosses year (budget - use) ls
      (use + r.1, if l.amount - use > 0 then ⟨l.origin, l.amount - use⟩ :: r.2 else r.2)
    else
      let r := consumeLosses year budget ls
      (r.1, l :: r.2)

structure NetGainResult where
  taxable : Int
  tax : Int
  losses : List Loss
deriving DecidableEq, Repr

/-- One year's D212 computation for one loss bucket. Art. 119 alin. (1): taxable = net annual gain
    (Art. 96) minus carried losses, which recover "in limita a 70% din castigurile nete anuale"
    (alin. (2)). A net loss joins the carried losses. Foreign losses form one bucket per country
    and nature (alin. (4)); the computation per bucket is the same. -/
def netGainYear (year : Nat) (netGain : Int) (losses : List Loss) : NetGainResult :=
  if netGain ≤ 0 then
    let kept := losses.filter (fun l => year ≤ l.origin + 5)
    ⟨0, 0, if netGain < 0 then kept ++ [⟨year, -netGain⟩] else kept⟩
  else
    let cap := netGain * 70 / 100
    let r := consumeLosses year cap losses
    let taxable := netGain - r.1
    ⟨taxable, pct (netGainRateBps year) taxable, r.2⟩

/-! ## 3. Pensions (Arts. 99-101, Art. 157^6) -/

structure YearMonth where
  y : Nat
  m : Nat
deriving DecidableEq, Repr

def YearMonth.key (t : YearMonth) : Nat := t.y * 12 + t.m

/-- Art. 100 alin. (1) and Art. 157^6: "suma neimpozabila lunara de 3.000 lei", "pentru fiecare
    drept de pensie". -/
def pensionThreshold : Int := lei 3000

/-- Legea 141/2025 Art. VII alin. (3): pension CASS applies to income "aferente perioadei cuprinse
    intre 1 august 2025 si 31 decembrie 2027"; Art. 220^8 alin. (4) exempts pension income from
    1 January 2028. -/
def pensionCassApplies (month : YearMonth) : Bool :=
  (⟨2025, 8⟩ : YearMonth).key ≤ month.key && month.key ≤ (⟨2027, 12⟩ : YearMonth).key

/-- Art. 156: CASS rate 10%; base per Art. 157^6 = pension - 3,000 lei per pension right. -/
def pensionCass (month : YearMonth) (pension : Int) : Int :=
  if pensionCassApplies month then pct 1000 (pension - pensionThreshold) else 0

/-- Art. 100 alin. (1): pension - 3,000 lei - CASS due, never below zero. -/
def pensionTaxable (month : YearMonth) (pension : Int) : Int :=
  pos (pension - pensionThreshold - pensionCass month pension)

/-- Art. 101 alin. (2): 10% of the monthly taxable pension; final tax (alin. (1)). -/
def pensionTax (month : YearMonth) (pension : Int) : Int := pct 1000 (pensionTaxable month pension)

/-- Each pension right (and each survivor's share, Art. 101 alin. (5)) is computed separately. -/
def pensionTaxAll (month : YearMonth) (rights : List Int) : Int :=
  sumInt (rights.map (pensionTax month))

/-- Art. 100 alin. (2)-(5): Pillar II/III and occupational payouts. Taxable = the part above the
    participant's net contributions, less one 3,000 lei allowance per fund (per monthly instalment)
    and the CASS due, within the taxable income. -/
def privatePensionTaxable (payout netContributions cass : Int) : Int :=
  pos (payout - netContributions - pensionThreshold - cass)

/-- Art. 101^1 (special-pension tax) is repealed from 2025-03-13 (OUG 11/2025). -/
def art101_1InForce (d : Date) : Bool := !d.onOrAfter art101_1RepealDay

/-! ## 4. Agriculture, forestry, pisciculture (Arts. 103-107) -/

/-- Art. 105 alin. (2), vegetable products. -/
inductive Crop where
  | cereale | oleaginoase | cartof | sfeclaZahar | tutun | hamei | legumeCamp | legumeProtejate
  | leguminoaseBoabe | pomi | vie | arbustiFructiferi | flori | medicinale | capsun | furajere
deriving DecidableEq, Repr

/-- Art. 105 alin. (2) limits in ares (1 ha = 100 ares): "Cereale pana la 2 ha ... Legume in spatii
    protejate pana la 0,2 ha ... Plante furajere pana la 2,0 ha inclusiv". -/
def cropLimitAres : Crop → Nat
  | .cereale => 200 | .oleaginoase => 200 | .cartof => 200 | .sfeclaZahar => 200
  | .tutun => 100 | .hamei => 200 | .legumeCamp => 50 | .legumeProtejate => 20
  | .leguminoaseBoabe => 150 | .pomi => 150 | .vie => 100 | .arbustiFructiferi => 100
  | .flori => 30 | .medicinale => 200 | .capsun => 100 | .furajere => 200

/-- Art. 105 alin. (2), animals. -/
inductive Animal where
  | vaci | bivolite | oi | capre | porciIngrasat | albine | pasariCurte
deriving DecidableEq, Repr

/-- Head counts (bee families for `albine`): "Vaci pana la 2 ... Albine pana la 75 de familii,
    Pasari de curte pana la 100". -/
def animalLimit : Animal → Nat
  | .vaci => 2 | .bivolite => 2 | .oi => 50 | .capre => 25 | .porciIngrasat => 6
  | .albine => 75 | .pasariCurte => 100

/-- Art. 106 alin. (5): a loss above 30% from natural disasters or epizootics reduces the norm
    proportionally. `lossPct` is the assessed loss in whole percent. -/
def reducedNorm (norm : Int) (lossPct : Nat) : Int :=
  if lossPct > 30 then norm * (100 - min lossPct 100 : Nat) / 100 else norm

/-- Income from one crop: the area above the Art. 105 alin. (2) limit times the income norm per
    hectare (Art. 106 alin. (2)). Reading: the limit is a non-taxable allowance, and the norm applies
    to the excess. -/
def cropIncome (c : Crop) (ares : Nat) (normPerHa : Int) (lossPct : Nat) : Int :=
  ((ares - cropLimitAres c : Nat) : Int) * reducedNorm normPerHa lossPct / 100

def animalIncome (a : Animal) (heads : Nat) (normPerHead : Int) (lossPct : Nat) : Int :=
  ((heads - animalLimit a : Nat) : Int) * reducedNorm normPerHead lossPct

/-- Art. 107 alin. (1): 10% of the annual income norm; Art. 106 alin. (4): incomes from several
    activities are summed. -/
def agricultureTax (incomes : List Int) : Int := pct 1000 (sumInt incomes)

/-- Art. 105 alin. (1) lit. a): timber is non-taxable only from owned forests, "maximum 20 mc/an". -/
def timberExempt (ownForest : Bool) (cubicMetres : Nat) : Bool := ownForest && cubicMetres ≤ 20

/-! ## 5. Prizes and gambling (Arts. 108-110) -/

/-- Art. 110 alin. (4) lit. a): prizes up to 600 lei inclusive are non-taxable. -/
def prizeThreshold : Int := lei 600

/-- Art. 109 and Art. 110 alin. (1): 10% of the net prize (prize - 600 lei), per prize. -/
def prizeTax (prize : Int) : Int :=
  if prize ≤ prizeThreshold then 0 else pct 1000 (prize - prizeThreshold)

/-- The Art. 110 alin. (2) brackets and the alin. (2^2) deduction. -/
structure GamblingBarem where
  firstRateBps : Nat
  secondBase : Int
  thirdBase : Int
  casinoDeduction : Int
deriving DecidableEq, Repr

/-- Before 2025-08-01: "pana la 10.000 inclusiv 3%; peste 10.000-66.750 inclusiv 300 + 20%; peste
    66.750 11.650 + 40%"; alin. (2^2) deduction 11.650 lei. -/
def baremBeforeAug2025 : GamblingBarem := ⟨300, lei 300, lei 11650, lei 11650⟩

/-- From 2025-08-01 (Legea 141/2025 Art. II pct. 8, income paid from that day): 4%, 400 + 20%,
    11.750 + 40%; alin. (2^2) deduction 11.750 lei. -/
def baremFromAug2025 : GamblingBarem := ⟨400, lei 400, lei 11750, lei 11750⟩

def gamblingBarem (paidOn : Date) : GamblingBarem :=
  if paidOn.onOrAfter legea141Day then baremFromAug2025 else baremBeforeAug2025

/-- Art. 110 alin. (2): applied to each gross payment. -/
def baremTax (b : GamblingBarem) (gross : Int) : Int :=
  if gross ≤ lei 10000 then pct b.firstRateBps gross
  else if gross ≤ lei 66750 then b.secondBase + pct 2000 (gross - lei 10000)
  else b.thirdBase + pct 4000 (gross - lei 66750)

inductive GameKind where
  /-- Casinos, poker clubs, slot machines and lottery tickets ("lozuri"), Art. 110 alin. (2^2), (4) lit. b). -/
  | casinoType
  | other
deriving DecidableEq, Repr

/-- Art. 110 alin. (4) lit. b): casino-type winnings up to 66,750 lei inclusive are non-taxable; above,
    the barem result minus the alin. (2^2) deduction. Other games pay the barem from the first leu. -/
def gamblingTax (paidOn : Date) (kind : GameKind) (gross : Int) : Int :=
  let b := gamblingBarem paidOn
  match kind with
  | .casinoType => if gross ≤ lei 66750 then 0 else baremTax b gross - b.casinoDeduction
  | .other => baremTax b gross

/-! ## 6. Real-estate transfers (Art. 111) -/

/-- Art. 111 alin. (2) lit. a)-e): reconstitution, donation between relatives up to the 3rd degree and
    spouses, retroactive annulment, notation of possession, first "dare in plata". -/
inductive TransferExemption where
  | reconstitution | familyDonation | retroactiveAnnulment | possessionNotation | firstDationInPayment
deriving DecidableEq, Repr

/-- Art. 111 alin. (1): "3% ... detinute o perioada de pana la 3 ani inclusiv", "1% ... mai mare de 3 ani". -/
def realEstateRateBps (acquired transferred : Date) : Nat :=
  if (acquired.addYears 3).onOrAfter transferred then 300 else 100

/-- Art. 111 alin. (4), (4^1) lit. a): base is the declared value, or the notarial-study minimum when
    the declared value is lower. -/
def realEstateBase (declared notaryMinimum : Int) : Int := max declared notaryMinimum

def realEstateTax (acquired transferred : Date) (declared notaryMinimum : Int)
    (exemption : Option TransferExemption) : Int :=
  match exemption with
  | some _ => 0
  | none => pct (realEstateRateBps acquired transferred) (realEstateBase declared notaryMinimum)

/-- Art. 111 alin. (3): no tax if the succession is settled within 2 years of death; otherwise 1% of
    the estate value. -/
def inheritanceTax (death settled : Date) (estateValue : Int) : Int :=
  if (death.addYears 2).onOrAfter settled then 0 else pct 100 estateValue

/-! ## 7. Other sources (Arts. 114-116), crypto (Art. 116 alin. (2^1)), unidentified income (Art. 117) -/

/-- Art. 114 alin. (2) letters (lit. n) is repealed). -/
inductive OtherSource where
  | a | a1 | a2 | a3 | a4 | b | c | d | e | f | g | h | i | j | k | k1 | l | m | m1 | m2
deriving DecidableEq, Repr

def OtherSource.all : List OtherSource :=
  [.a, .a1, .a2, .a3, .a4, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .k1, .l, .m, .m1, .m2]

/-- Art. 115 alin. (1): withheld at source for lit. a)-g), j)-k^1), m^2), h), i). Lit. l), m), m^1) are
    self-assessed under Art. 116 alin. (1). -/
def withheldAtSource : OtherSource → Bool
  | .l | .m | .m1 => false
  | _ => true

/-- Art. 115 alin. (1): 2026 wording (OUG 89/2025), "a) 10% ... lit. a)-g), j)-k^1) si m^2); b) 16% ...
    lit. h) si i)". Before 2026 all withheld letters were taxed at 10%. `none` for self-assessed letters. -/
def art115RateBps (grantedOn : Date) (s : OtherSource) : Option Nat :=
  if !withheldAtSource s then none
  else match s with
    | .h | .i => some (if grantedOn.onOrAfter day2026 then 1600 else 1000)
    | _ => some 1000

/-- Art. 116 alin. (2): self-assessed other-source income at 10%; lit. a) on gross income, lit. b) on
    income minus expenses per operation for lit. k^1) and l). Crypto (lit. m) has its own rule below. -/
def art116Tax (s : OtherSource) (gross expenses : Int) : Option Int :=
  match s with
  | .m => none
  | .k1 | .l => some (pct 1000 (gross - expenses))
  | _ => if withheldAtSource s then none else some (pct 1000 gross)

structure CryptoTxn where
  salePrice : Int
  acquisitionPrice : Int
  directCosts : Int
deriving DecidableEq, Repr

/-- Art. 116 alin. (2^1): "diferenta pozitiva intre pretul de vanzare si pretul de achizitie, inclusiv
    costurile directe aferente tranzactiei". -/
def CryptoTxn.gain (t : CryptoTxn) : Int := pos (t.salePrice - t.acquisitionPrice - t.directCosts)

/-- "Castigul sub nivelul a 200 lei/tranzactie nu se impoziteaza cu conditia ca totalul castigurilor
    intr-un an fiscal sa nu depaseasca nivelul de 600 lei." -/
def cryptoTaxableBase (txns : List CryptoTxn) : Int :=
  let gains := txns.map CryptoTxn.gain
  let total := sumInt gains
  if total ≤ lei 600 then sumInt (gains.filter (fun g => g ≥ lei 200)) else total

/-- 2026: 16% (Art. 116 alin. (2^1), Legea 239/2025 Art. XIII alin. (2) lit. d), gains from
    2026-01-01). 2025: 10% under the former Art. 116 alin. (2) lit. c), same de minimis rule. -/
def cryptoRateBps (incomeYear : Nat) : Nat := if incomeYear ≥ 2026 then 1600 else 1000

def cryptoTax (incomeYear : Nat) (txns : List CryptoTxn) : Int :=
  pct (cryptoRateBps incomeYear) (cryptoTaxableBase txns)

/-- Art. 117: "se impun cu o cota de 70% aplicata asupra bazei impozabile ajustate". -/
def unidentifiedIncomeTax (adjustedBase : Int) : Int := pct 7000 adjustedBase

/-! ## 8. Concrete theorems (kernel-checked) -/

section Concrete

def d (y m dd : Nat) : Date := ⟨y, m, dd⟩

-- Interest, liquidation: 10% in both years.
theorem interest_10_both_years :
    investmentTax .termInterest (d 2025 6 1) false (lei 10000) = lei 1000 ∧
    investmentTax .termInterest (d 2026 6 1) false (lei 10000) = lei 1000 ∧
    investmentTax .liquidation (d 2026 6 1) false (lei 10000) = lei 1000 := by decide +kernel

-- Dividends: 10% in 2025 (including Aug-Dec 2025), 16% from 2026; 2025 interim dividends stay at 10%.
theorem dividends_2025_vs_2026 :
    investmentTax .dividend (d 2025 12 31) false (lei 10000) = lei 1000 ∧
    investmentTax .dividend (d 2026 1 1) false (lei 10000) = lei 1600 ∧
    investmentTax .dividend (d 2026 4 15) true (lei 10000) = lei 1000 ∧
    investmentTax .fundUnitGain (d 2026 4 15) false (lei 10000) = lei 1600 := by decide +kernel

theorem art97_1_from_august_2025 :
    art97_1Applies (d 2025 7 31) = false ∧ art97_1Applies (d 2025 8 1) = true ∧
    pct art97_1RateBps (lei 5000) = lei 500 := by decide +kernel

-- Broker rates: the 365-day boundary is inclusive on the long side.
theorem broker_rates :
    brokerRateBps (d 2025 6 1) 365 = 100 ∧ brokerRateBps (d 2025 6 1) 364 = 300 ∧
    brokerRateBps (d 2026 6 1) 365 = 300 ∧ brokerRateBps (d 2026 6 1) 364 = 600 := by decide +kernel

theorem days_2025_is_365 : daysBetween (d 2025 1 1) (d 2026 1 1) = 365 ∧
    daysBetween (d 2024 1 1) (d 2025 1 1) = 366 := by decide +kernel

/-- Two lots of one symbol: 100 units bought 2025-01-10 for 10,000 lei, 100 units bought 2025-12-01
    for 12,000 lei. Weighted average cost 110 lei. -/
def twoLots : Ledger :=
  (Ledger.empty.buy (d 2025 1 10) 100 (lei 10000)).buy (d 2025 12 1) 100 (lei 12000)

/-- Sell 150 units on 2026-02-01 for 18,000 lei: cost 16,500, gain 1,500. FIFO: 100 units held 387
    days (3%) and 50 units held 62 days (6%): 1,000 x 3% + 500 x 6% = 60 lei. -/
theorem fifo_split_2026 :
    (twoLots.sell ⟨d 2026 2 1, 150, lei 18000, 0⟩).map (fun r => (r.gain, r.tax)) =
      some (lei 1500, lei 60) := by decide +kernel

/-- The same sale on 2025-12-20: 100 units held 344 days, 50 held 19 days, all short at 3%: 45 lei. -/
theorem fifo_all_short_2025 :
    (twoLots.sell ⟨d 2025 12 20, 150, lei 18000, 0⟩).map (fun r => r.tax) = some (lei 45) := by
  decide +kernel

/-- Selling at a loss withholds nothing; the remaining position keeps its average cost. -/
theorem loss_sale_no_tax :
    (twoLots.sell ⟨d 2026 2 1, 100, lei 9000, 0⟩).map (fun r => (r.gain, r.tax, r.ledger.qty, r.ledger.cost)) =
      some (lei (-2000), 0, 100, lei 11000) := by decide +kernel

/-- No loss offset (alin. (8^5)): a loss on one symbol does not reduce the tax on another. -/
theorem losses_not_offset_across_sales :
    runTrades [] [("AAA", .buy (d 2025 1 2) 10 (lei 1000)), ("BBB", .buy (d 2025 1 2) 10 (lei 1000)),
      ("AAA", .sell ⟨d 2026 3 2, 10, lei 2000, 0⟩), ("BBB", .sell ⟨d 2026 3 2, 10, lei 500, 0⟩)] =
      some (lei 30) := by decide +kernel

theorem oversell_rejected :
    runTrades [] [("AAA", .buy (d 2025 1 2) 10 (lei 1000)), ("AAA", .sell ⟨d 2026 3 2, 11, lei 2000, 0⟩)] =
      none := by decide +kernel

-- Direct/foreign gains: 10% for 2025, 16% for 2026; carried losses capped at 70% of the gain.
theorem net_gain_2025_vs_2026 :
    (netGainYear 2025 (lei 10000) []).tax = lei 1000 ∧
    (netGainYear 2026 (lei 10000) []).tax = lei 1600 := by decide +kernel

theorem loss_carryforward_cap_70 :
    netGainYear 2026 (lei 10000) [⟨2024, lei 10000⟩] =
      ⟨lei 3000, lei 480, [⟨2024, lei 3000⟩]⟩ := by decide +kernel

theorem loss_expires_after_5_years :
    (netGainYear 2025 (lei 10000) [⟨2019, lei 5000⟩, ⟨2020, lei 2000⟩]) =
      ⟨lei 8000, lei 800, []⟩ := by decide +kernel

theorem net_loss_is_carried :
    netGainYear 2025 (lei (-4000)) [] = ⟨0, 0, [⟨2025, lei 4000⟩]⟩ := by decide +kernel

-- Pensions: no CASS before August 2025 and from 2028; 10% CASS on the excess in between.
theorem pension_5000_by_month :
    (pensionCass ⟨2025, 7⟩ (lei 5000), pensionTax ⟨2025, 7⟩ (lei 5000)) = (0, lei 200) ∧
    (pensionCass ⟨2025, 8⟩ (lei 5000), pensionTax ⟨2025, 8⟩ (lei 5000)) = (lei 200, lei 180) ∧
    (pensionCass ⟨2027, 12⟩ (lei 5000), pensionTax ⟨2027, 12⟩ (lei 5000)) = (lei 200, lei 180) ∧
    (pensionCass ⟨2028, 1⟩ (lei 5000), pensionTax ⟨2028, 1⟩ (lei 5000)) = (0, lei 200) := by
  decide +kernel

theorem pension_at_threshold_free :
    pensionCass ⟨2026, 3⟩ (lei 3000) = 0 ∧ pensionTax ⟨2026, 3⟩ (lei 3000) = 0 := by decide +kernel

theorem pension_rights_separate :
    pensionTaxAll ⟨2026, 3⟩ [lei 2500, lei 2500] = 0 ∧ pensionTax ⟨2026, 3⟩ (lei 5000) = lei 180 := by
  decide +kernel

theorem art101_1_repealed :
    art101_1InForce (d 2025 3 12) = true ∧ art101_1InForce (d 2025 3 13) = false := by decide +kernel

theorem pillar_ii_payout :
    privatePensionTaxable (lei 50000) (lei 40000) (lei 700) = lei 6300 := by decide +kernel

-- Agriculture.
theorem cereals_3ha :
    agricultureTax [cropIncome .cereale 300 (lei 1000) 0] = lei 100 ∧
    agricultureTax [cropIncome .cereale 300 (lei 1000) 40] = lei 60 ∧
    agricultureTax [cropIncome .cereale 300 (lei 1000) 30] = lei 100 ∧
    agricultureTax [cropIncome .cereale 200 (lei 1000) 0] = 0 := by decide +kernel

theorem animals_and_timber :
    agricultureTax [animalIncome .oi 60 (lei 50) 0, animalIncome .vaci 2 (lei 900) 0] = lei 50 ∧
    timberExempt true 20 = true ∧ timberExempt true 21 = false ∧ timberExempt false 5 = false := by
  decide +kernel

-- Prizes.
theorem prizes :
    prizeTax (lei 600) = 0 ∧ prizeTax (lei 1600) = lei 100 := by decide +kernel

-- Gambling: brackets before and after 2025-08-01.
theorem gambling_brackets :
    gamblingTax (d 2025 7 31) .other (lei 10000) = lei 300 ∧
    gamblingTax (d 2025 8 1) .other (lei 10000) = lei 400 ∧
    gamblingTax (d 2025 7 31) .other (lei 66750) = lei 11650 ∧
    gamblingTax (d 2026 1 5) .other (lei 66750) = lei 11750 ∧
    gamblingTax (d 2026 1 5) .other (lei 100000) = lei 25050 := by decide +kernel

theorem casino_threshold :
    gamblingTax (d 2026 1 5) .casinoType (lei 66750) = 0 ∧
    gamblingTax (d 2026 1 5) .casinoType (lei 100000) = lei 13300 ∧
    gamblingTax (d 2025 5 5) .casinoType (lei 100000) = lei 13300 ∧
    gamblingTax (d 2026 1 5) .other (lei 50000) = lei 8400 := by decide +kernel

-- Real estate: "pana la 3 ani inclusiv".
theorem real_estate_rates :
    realEstateTax (d 2023 5 10) (d 2025 5 10) (lei 500000) 0 none = lei 15000 ∧
    realEstateTax (d 2023 5 10) (d 2026 5 10) (lei 500000) 0 none = lei 15000 ∧
    realEstateTax (d 2023 5 10) (d 2026 5 11) (lei 500000) 0 none = lei 5000 ∧
    realEstateTax (d 2023 5 10) (d 2026 5 11) (lei 400000) (lei 500000) none = lei 5000 ∧
    realEstateTax (d 2020 1 1) (d 2026 5 11) (lei 500000) 0 (some .familyDonation) = 0 := by
  decide +kernel

theorem inheritance :
    inheritanceTax (d 2024 3 1) (d 2026 3 1) (lei 300000) = 0 ∧
    inheritanceTax (d 2024 3 1) (d 2026 3 2) (lei 300000) = lei 3000 := by decide +kernel

-- Other sources.
theorem art115_h_i_raised_2026 :
    art115RateBps (d 2025 12 31) .h = some 1000 ∧ art115RateBps (d 2026 1 1) .h = some 1600 ∧
    art115RateBps (d 2026 1 1) .i = some 1600 ∧ art115RateBps (d 2026 1 1) .a = some 1000 ∧
    art115RateBps (d 2026 1 1) .m2 = some 1000 ∧ art115RateBps (d 2026 1 1) .l = none := by
  decide +kernel

theorem art116_examples :
    art116Tax .l (lei 10000) (lei 6000) = some (lei 400) ∧
    art116Tax .m1 (lei 10000) 0 = some (lei 1000) ∧
    art116Tax .h (lei 10000) 0 = none := by decide +kernel

-- Crypto de minimis.
def gainOf (g : Int) : CryptoTxn := ⟨lei g, 0, 0⟩

theorem crypto_de_minimis :
    cryptoTax 2026 [gainOf 150, gainOf 150, gainOf 150] = 0 ∧
    cryptoTax 2026 [gainOf 150, gainOf 300] = lei 48 ∧
    cryptoTax 2025 [gainOf 150, gainOf 300] = lei 30 ∧
    cryptoTax 2026 [gainOf 150, gainOf 500] = lei 104 ∧
    cryptoTax 2026 [⟨lei 1000, lei 1200, lei 10⟩, gainOf 700] = lei 112 := by decide +kernel

theorem unidentified :
    unidentifiedIncomeTax (lei 10000) = lei 7000 := by decide +kernel

end Concrete

/-! ## 9. Universal theorems -/

section Universal

theorem crop_limits_at_most_2ha : ∀ c : Crop, cropLimitAres c ≤ 200 := by
  intro c; cases c <;> decide +kernel

theorem animal_limits_at_most_100 : ∀ a : Animal, animalLimit a ≤ 100 := by
  intro a; cases a <;> decide +kernel

theorem other_sources_2025_flat_10 : ∀ s ∈ OtherSource.all,
    art115RateBps (⟨2025, 6, 1⟩ : Date) s = none ∨ art115RateBps (⟨2025, 6, 1⟩ : Date) s = some 1000 := by
  decide +kernel

theorem other_sources_2026_at_most_16 : ∀ s ∈ OtherSource.all,
    art115RateBps (⟨2026, 6, 1⟩ : Date) s = none ∨ art115RateBps (⟨2026, 6, 1⟩ : Date) s = some 1000 ∨
    art115RateBps (⟨2026, 6, 1⟩ : Date) s = some 1600 := by
  decide +kernel

theorem broker_rate_values (day : Date) (held : Nat) :
    brokerRateBps day held = 100 ∨ brokerRateBps day held = 300 ∨ brokerRateBps day held = 600 := by
  unfold brokerRateBps; split <;> split <;> simp

theorem broker_2026_not_lower (held : Nat) :
    brokerRateBps ⟨2025, 6, 1⟩ held < brokerRateBps ⟨2026, 6, 1⟩ held := by
  unfold brokerRateBps
  have h1 : (Date.onOrAfter ⟨2026, 6, 1⟩ day2026) = true := by decide +kernel
  have h2 : (Date.onOrAfter ⟨2025, 6, 1⟩ day2026) = false := by decide +kernel
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem broker_long_not_above_short (day : Date) (h : Nat) :
    brokerRateBps day (h + 365) ≤ brokerRateBps day h := by
  unfold brokerRateBps; split <;> split <;> split <;> omega

/-- A sale without a positive gain never withholds tax (Art. 97 alin. (8^5)). -/
theorem loss_never_taxed (l : Ledger) (s : Sale) (r : SaleResult)
    (hs : l.sell s = some r) (hg : r.gain ≤ 0) : r.tax = 0 := by
  unfold Ledger.sell at hs
  split at hs
  · cases hs
  · cases hs
    simp only [pos] at hg ⊢
    rw [Int.max_eq_left hg]
    simp

theorem pct_nonneg (r : Nat) (x : Int) : 0 ≤ pct r x := by
  unfold pct
  have : 0 ≤ max 0 x := Int.le_max_left 0 x
  exact Int.ediv_nonneg (Int.mul_nonneg this (Int.natCast_nonneg r)) (by decide)

/-- From August 2025, casino-type winnings above 66,750 lei pay 40% of the excess (the alin. (2^2)
    deduction cancels the barem's fixed part). -/
theorem casino_above_threshold_is_40pct (day : Date) (g : Int) (hd : day.onOrAfter legea141Day = true)
    (hg : lei 66750 < g) : gamblingTax day .casinoType g = pct 4000 (g - lei 66750) := by
  have h1 : ¬ g ≤ lei 66750 := by omega
  have h2 : ¬ g ≤ lei 10000 := by unfold lei at *; omega
  simp only [gamblingTax, gamblingBarem, hd, ↓reduceIte, baremTax, baremFromAug2025, h1, h2]
  unfold pct lei
  omega

/-- The same holds for the pre-August 2025 barem (deduction 11,650 lei). -/
theorem casino_above_threshold_is_40pct_before (day : Date) (g : Int)
    (hd : day.onOrAfter legea141Day = false) (hg : lei 66750 < g) :
    gamblingTax day .casinoType g = pct 4000 (g - lei 66750) := by
  have h1 : ¬ g ≤ lei 66750 := by omega
  have h2 : ¬ g ≤ lei 10000 := by unfold lei at *; omega
  simp only [gamblingTax, gamblingBarem, hd, Bool.false_eq_true, ↓reduceIte, baremTax,
    baremBeforeAug2025, h1, h2]
  unfold pct lei
  omega

/-- The Legea 141/2025 barem is never below the previous one, for any non-negative payment. -/
theorem gambling_2025_08_not_lower (g : Int) (hg : 0 ≤ g) :
    baremTax baremBeforeAug2025 g ≤ baremTax baremFromAug2025 g := by
  unfold baremTax
  by_cases h1 : g ≤ lei 10000 <;> by_cases h2 : g ≤ lei 66750 <;>
    simp only [h1, h2, ↓reduceIte] <;>
    simp only [baremBeforeAug2025, baremFromAug2025, pct, lei] at * <;> omega

/-- Gambling barem continuity at 10,000 and 66,750 lei, both regimes. -/
theorem gambling_barem_continuous :
    baremTax baremFromAug2025 (lei 10000) = lei 400 ∧ baremTax baremFromAug2025 (lei 10000 + 1) = lei 400 ∧
    baremTax baremFromAug2025 (lei 66750) = lei 11750 ∧
    baremTax baremBeforeAug2025 (lei 66750) = lei 11650 := by decide +kernel

/-- Prizes up to 600 lei are free, and the tax never exceeds 10% of the prize. -/
theorem prize_free_up_to_600 (p : Int) (h : p ≤ lei 600) : prizeTax p = 0 := by
  simp [prizeTax, prizeThreshold, h]

theorem prize_at_most_10pct (p : Int) (h : 0 ≤ p) : prizeTax p ≤ pct 1000 p := by
  unfold prizeTax prizeThreshold pct lei
  split <;> omega

/-- Pension CASS never makes the income tax higher: in the CASS window the PIT base is the
    pre-window base minus CASS. -/
theorem pension_cass_lowers_tax (month : YearMonth) (p : Int) :
    pensionTax month p ≤ pct 1000 (pos (p - pensionThreshold)) := by
  unfold pensionTax pensionTaxable pensionCass pct pos pensionThreshold lei
  split <;> omega

/-- Outside August 2025 - December 2027 there is no pension CASS. -/
theorem pension_cass_window (month : YearMonth) (p : Int)
    (h : month.key < (⟨2025, 8⟩ : YearMonth).key ∨ (⟨2027, 12⟩ : YearMonth).key < month.key) :
    pensionCass month p = 0 := by
  unfold pensionCass pensionCassApplies
  have : (decide ((⟨2025, 8⟩ : YearMonth).key ≤ month.key) && decide (month.key ≤ (⟨2027, 12⟩ : YearMonth).key)) = false := by
    rcases h with h | h <;> simp [Nat.not_le.mpr h]
  simp [this]

/-- Pension at or below 3,000 lei per right: no CASS and no tax, in every month. -/
theorem pension_below_threshold_free (month : YearMonth) (p : Int) (h : p ≤ lei 3000) :
    pensionCass month p = 0 ∧ pensionTax month p = 0 := by
  unfold pensionTax pensionTaxable pensionCass pct pos pensionThreshold lei at *
  constructor <;> split <;> omega

/-- Real estate: the rate is 3% or 1%. -/
theorem real_estate_rate_values (a t : Date) :
    realEstateRateBps a t = 300 ∨ realEstateRateBps a t = 100 := by
  unfold realEstateRateBps; split <;> simp

/-- Unidentified income: 70% of a non-negative base, rounded down. -/
theorem unidentified_is_70pct (x : Int) (h : 0 ≤ x) : unidentifiedIncomeTax x = x * 7000 / 10000 := by
  simp [unidentifiedIncomeTax, pct, Int.max_eq_right h]

/-- Loss consumption never spends more than the budget (the 70% cap). -/
theorem consumeLosses_within_budget (year : Nat) :
    ∀ (ls : List Loss) (budget : Int), 0 ≤ budget →
      0 ≤ (consumeLosses year budget ls).1 ∧ (consumeLosses year budget ls).1 ≤ budget := by
  intro ls
  induction ls with
  | nil => intro budget hb; simp [consumeLosses]; omega
  | cons l ls ih =>
    intro budget hb
    simp only [consumeLosses]
    split
    · exact ih budget hb
    · split
      · have huse0 : 0 ≤ max 0 (min budget l.amount) := Int.le_max_left _ _
        have huse1 : max 0 (min budget l.amount) ≤ budget := by omega
        have := ih (budget - max 0 (min budget l.amount)) (by omega)
        constructor <;> omega
      · exact ih budget hb

/-- A positive net gain is taxed on at least 30% of itself, whatever the carried losses. -/
theorem net_gain_keeps_30pct (year : Nat) (g : Int) (ls : List Loss) (hg : 0 < g) :
    g - g * 70 / 100 ≤ (netGainYear year g ls).taxable := by
  have hb : 0 ≤ g * 70 / 100 := by omega
  have h := consumeLosses_within_budget year ls (g * 70 / 100) hb
  simp only [netGainYear, show ¬ g ≤ 0 by omega, ↓reduceIte]
  omega

end Universal

end RoFiscal.BlindCapGainsOpus
