-- ABOUTME: Blind Lean 4 specification of Fiscal Code Title II^1 (Arts. 46^1, 46^2), Art. 45(21)-(23) and Title X^1 (Arts. 500^1-500^3).
-- ABOUTME: Self-contained core Lean; every rule quotes the 2026-12-10 official snapshot or a pinned amending-act extract.

namespace RoFiscal.BlindLaneDOpus

/-!
# Lane D: bank and oil & gas turnover taxes, IMCA links, high-value property tax

Sources, and nothing else:
- `data/processed/fiscal_code_official.json` (consolidated text, snapshot 2026-12-10);
- `data/processed/tier1_article_manifest.json`, lane `lane_d_t2s1_t10s1` (paragraph list, text SHA-256);
- `data/processed/batch_b_payroll.json` (verified extracts of Legea 141/2025, OUG 89/2025, Legea 239/2025);
- `data/processed/amendment_events.jsonl` (entry-into-force dates of the current wording).

Quotes are ASCII-folded (no diacritics) and otherwise verbatim; ` ... ` marks an elision.

Conventions:
- Money is integer bani (1 leu = 100 bani). Rates are basis points (1 bp = 0.01%): 0.3% = 30,
  0.5% = 50, 0.9% = 90, 2% = 200, 4% = 400.
- A tax is returned *scaled*: `rate_bp * base_bani`, i.e. the exact tax in units of 1/10000 ban.
  None of these articles prescribes a rounding rule, so nothing is rounded here.
- Superscripts are encoded as `n * 100 + k`: Art. 46^1 is 4601, alin. (4^1) is 401, Art. 500^2 is 50002.
  An article without numbered paragraphs (Art. 500^2) uses paragraph 0.
- `Outcome.gap` names a question the statute does not answer; it is never silently filled in.
-/

/-! ## 0. Days, quarters, fiscal years, outcomes -/

structure Day where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

def ymd (y m d : Nat) : Day := ⟨y, m, d⟩

/-- Lexicographic sort key. -/
def Day.key (x : Day) : Nat := x.y * 10000 + x.m * 100 + x.d

def Day.leB (a b : Day) : Bool := a.key ≤ b.key

/-- Days since 0000-03-01 of the proleptic Gregorian calendar (days-from-civil). Only differences
    are used: `x.ord + n` is the day `n` days after `x`. -/
def Day.ord (x : Day) : Nat :=
  let y := if x.m ≤ 2 then x.y - 1 else x.y
  let mp := if x.m ≤ 2 then x.m + 9 else x.m - 3
  let era := y / 400
  let yoe := y - era * 400
  let doy := (153 * mp + 2) / 5 + x.d - 1
  era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy

/-- A calendar quarter: `idx` 0..3 is trimestrul I..IV. -/
structure Quarter where
  year : Nat
  idx : Fin 4
deriving DecidableEq, Repr

/-- A fiscal year. `startMonth = 1` is the calendar year; any other month is an "an fiscal
    modificat" (Art. 16(5)), which starts in `startYear` and ends in `startYear + 1`. -/
structure FiscalYear where
  startYear : Nat
  startMonth : Nat
deriving DecidableEq, Repr

def FiscalYear.calendar (y : Nat) : FiscalYear := ⟨y, 1⟩

def FiscalYear.endYear (fy : FiscalYear) : Nat :=
  if fy.startMonth = 1 then fy.startYear else fy.startYear + 1

/-- Questions the quoted text leaves open. -/
inductive Gap where
  /-- The snapshot has no wording for a fiscal year that starts before Title II^1 existed and ends after. -/
  | fiscalYearStraddlesTitleII1Start
  /-- Art. 46^2(2) gives `0,5% x (VT - Vs - I - A)` and says nothing about a negative bracket. -/
  | negativeIcasBase
  /-- Art. 46^1(1) lit. c) averages market shares; with no observation (or a zero sector total) there is no average. -/
  | noMarketShareData
  /-- Art. 500^1(1) lit. a) and 500^2 lit. a) tax the building; neither splits the tax among co-owners. -/
  | coOwnerShareSplit
  /-- The snapshot holds the Art. 500^2 wording in force from 2026-01-01 only; for 2024 the corpus has no rate. -/
  | luxuryRateBefore2025
deriving DecidableEq, Repr

inductive Outcome (α : Type) where
  | due (v : α)
  /-- The statute applies on that date and the person owes nothing (not a taxpayer, threshold not exceeded). -/
  | notDue
  /-- The date or period lies outside the period the article applies to. -/
  | outOfForce
  | gap (g : Gap)
deriving DecidableEq, Repr

/-- Art. 46^1(4) and Art. 46^2(4), second sentence: "Impozitul ... datorat trimestrial se determina ca
    diferenta intre impozitul ... calculat cumulat de la inceputul anului fiscal si impozitul ... datorat
    pentru perioada anterioara celei de calcul." `cum k` is the cumulative tax through quarter `k`. -/
def quarterlyDifference (cum : Nat → Int) : Nat → Int
  | 0 => cum 0
  | k + 1 => cum (k + 1) - cum k

/-- Who receives and administers the tax. Art. 46^1(6), 46^2(6), 500^3(4). -/
inductive Budget where
  | stateBudget
deriving DecidableEq, Repr

inductive Administrator where
  | anaf
deriving DecidableEq, Repr

structure Administration where
  budget : Budget
  administrator : Administrator
  /-- "potrivit Legii nr. 207/2015" (Codul de procedura fiscala). -/
  procedureLaw : Nat × Nat
deriving DecidableEq, Repr

/-- Art. 46^1(6): "Impozitul suplimentar reprezinta venit la bugetul de stat si se administreaza de catre
    Agentia Nationala de Administrare Fiscala, potrivit Legii nr. 207/2015 ..." Art. 46^2(6) and
    Art. 500^3(4) say the same of their taxes. -/
def stateBudgetAnaf : Administration := ⟨.stateBudget, .anaf, (207, 2015)⟩

def art4601_6 : Administration := stateBudgetAnaf
def art4602_6 : Administration := stateBudgetAnaf
def art50003_4 : Administration := stateBudgetAnaf

/-! ## 1. Art. 46^1: additional turnover tax on credit institutions -/

/-- Art. 46^1(1): "Institutiile de credit - persoane juridice romane si sucursalele din Romania ale
    institutiilor de credit - persoane juridice straine datoreaza suplimentar impozitului pe profit un
    impozit specific pe cifra de afaceri ..." -/
inductive BankForm where
  | romanianCreditInstitution
  | romanianBranchOfForeignCreditInstitution
  | other
deriving DecidableEq, Repr

def BankForm.inScope : BankForm → Bool
  | .romanianCreditInstitution => true
  | .romanianBranchOfForeignCreditInstitution => true
  | .other => false

/-- Art. 46^1(1) lit. a)-c), rate in bp. `secondHalf` selects 1 iulie-31 decembrie of the year;
    `small` is the lit. c) market-share test for that year.
    a) "2%, pentru perioada 1 ianuarie 2025-30 iunie 2025 inclusiv, respectiv 4%, pentru perioada
       1 iulie 2025-31 decembrie 2025 inclusiv;"
    b) "4%, pentru perioada 1 ianuarie 2026-31 decembrie 2026 inclusiv;"
    c) "2%, pentru perioada 1 iulie 2025-31 decembrie 2026 inclusiv, prin exceptie de la lit. a) si b) ..."
    No rate exists outside 2025-2026 (manifest applicability `.untilEnd 2026 2026`). -/
def bankRateBp (year : Nat) (secondHalf small : Bool) : Option Nat :=
  if year = 2025 then
    if !secondHalf then some 200
    else if small then some 200 else some 400
  else if year = 2026 then
    if small then some 200 else some 400
  else none

def bankQuarterRateBp (q : Quarter) (small : Bool) : Option Nat :=
  bankRateBp q.year (decide (2 ≤ q.idx.val)) small

/-- One market-share observation: "raport intre totalul activelor contabile nete ale institutiei de
    credit/sucursalei si totalul activelor contabile nete agregate pentru sectorul bancar, inclusiv
    sucursalele din Romania ale institutiilor de credit persoane juridice straine." -/
structure MarketShareObs where
  institutionNetAssets : Nat
  sectorNetAssets : Nat
deriving DecidableEq, Repr

/-- Sum of the observed shares as an unreduced fraction `(num, den)`. -/
def shareSum : List MarketShareObs → Nat × Nat
  | [] => (0, 1)
  | o :: os =>
    let (n, d) := shareSum os
    (o.institutionNetAssets * d + n * o.sectorNetAssets, o.sectorNetAssets * d)

/-- Art. 46^1(1) lit. c): "o cota de piata mai mica de 0,2% din totalul activelor nete ale sectorului
    bancar din Romania, calculata ca medie aritmetica a cotelor de piata ale institutiei de
    credit/sucursalei, din anul precedent celui de calcul." `obs` are the preceding year's shares.
    mean < 2/1000  <->  1000 * (sum of shares) < 2 * n. -/
def smallBank (obs : List MarketShareObs) : Outcome Bool :=
  if obs.isEmpty || obs.any (fun o => o.sectorNetAssets == 0) then .gap .noMarketShareData
  else
    let (num, den) := shareSum obs
    .due (decide (1000 * num < 2 * obs.length * den))

/-- Art. 46^1(2): "cifra de afaceri cuprinde:" lit. a)-k). Lit. d)-j) are net gains or losses and may be
    negative. -/
structure BankTurnover where
  /-- a) venituri din dobanzi -/
  interest : Int
  /-- b) venituri din dividende -/
  dividends : Int
  /-- c) venituri din taxe si comisioane -/
  feesAndCommissions : Int
  /-- d) castiguri (pierderi) din derecunoasterea activelor si datoriilor financiare care nu sunt
      evaluate la valoarea justa prin profit sau pierdere, net -/
  derecognitionNotFvtpl : Int
  /-- e) castiguri sau pierderi aferente activelor si datoriilor financiare detinute in vederea
      tranzactionarii, net -/
  heldForTrading : Int
  /-- f) ... nedestinate tranzactionarii, evaluate obligatoriu la valoarea justa prin profit sau pierdere, net -/
  mandatorilyFvtpl : Int
  /-- g) ... desemnate ca fiind evaluate la valoarea justa prin profit sau pierdere, net -/
  designatedFvtpl : Int
  /-- h) castiguri sau pierderi din contabilitatea de acoperire, net -/
  hedgeAccounting : Int
  /-- i) diferente de curs de schimb (castig sau pierdere), net -/
  fxDifferences : Int
  /-- j) castiguri sau pierderi din derecunoasterea activelor nefinanciare, net -/
  derecognitionNonFinancial : Int
  /-- k) alte venituri din exploatare -/
  otherOperatingIncome : Int
deriving DecidableEq, Repr

def BankTurnover.total (t : BankTurnover) : Int :=
  t.interest + t.dividends + t.feesAndCommissions + t.derecognitionNotFvtpl + t.heldForTrading +
    t.mandatorilyFvtpl + t.designatedFvtpl + t.hedgeAccounting + t.fxDifferences +
    t.derecognitionNonFinancial + t.otherOperatingIncome

/-- A bank's calendar year. `turnover j` is the Art. 46^1(2) turnover of quarter `j` (0 = trim. I),
    with adjustments attributed by `h1AdjustmentPeriod` (alin. (4^2)) and `errorTurnoverYear` (alin. (4^3)). -/
structure BankYear where
  year : Nat
  form : BankForm
  /-- The lit. c) result for this year (`smallBank` of the preceding year's observations). -/
  small : Bool
  turnover : Nat → Int

/-- Cumulative turnover of quarters `0..k`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k + 1 => sumTo f k + f (k + 1)

/-- Art. 46^1(4), first sentence: "Impozitul pe cifra de afaceri se calculeaza cumulat de la inceputul
    anului fiscal." Alin. (4^1): "Prin exceptie de la prevederile alin. (4), pentru determinarea impozitului
    pe cifra de afaceri aferent perioadei 1 iulie 2025-31 decembrie 2025 inclusiv, cota de impozitare de 4%
    prevazuta la alin. (1) lit. a) se aplica asupra cifrei de afaceri prevazute la alin. (2) realizate
    incepand cu data de 1 iulie 2025." So in 2025 the first-half turnover keeps 2% and only the turnover
    realised from 1 July bears the second-half rate. `k` is 0..3. -/
def bankCumulativeRaw (b : BankYear) (r1 r2 : Nat) (k : Nat) : Int :=
  if b.year = 2025 then
    let h1 := sumTo b.turnover (min k 1)
    let h2 := if 2 ≤ k then sumTo b.turnover k - sumTo b.turnover 1 else 0
    (r1 : Int) * h1 + (r2 : Int) * h2
  else
    (r2 : Int) * sumTo b.turnover k

/-- Cumulative tax through quarter `k`, scaled (bp x bani). -/
def bankCumulativeScaled (b : BankYear) (k : Nat) : Outcome Int :=
  if !b.form.inScope then .notDue
  else match bankRateBp b.year false b.small, bankRateBp b.year true b.small with
    | some r1, some r2 => .due (bankCumulativeRaw b r1 r2 k)
    | _, _ => .outOfForce

/-- Art. 46^1(4), second sentence: tax due for quarter `k`, scaled. -/
def bankQuarterDueScaled (b : BankYear) (k : Nat) : Outcome Int :=
  if !b.form.inScope then .notDue
  else match bankRateBp b.year false b.small, bankRateBp b.year true b.small with
    | some r1, some r2 => .due (quarterlyDifference (bankCumulativeRaw b r1 r2) k)
    | _, _ => .outOfForce

/-- Art. 46^1(3): "Impozitul pe cifra de afaceri se calculeaza, se declara si se plateste trimestrial,
    astfel: a) pentru trimestrele I-III, pana la data de 25 inclusiv a lunii urmatoare trimestrului pentru
    care se efectueaza plata; b) pentru trimestrul IV, pana la data de 25 martie inclusiv a anului urmator." -/
def bankDeadline (q : Quarter) : Day :=
  if q.idx.val < 3 then ymd q.year (3 * (q.idx.val + 1) + 1) 25 else ymd (q.year + 1) 3 25

/-- Art. 46^1(4^2): "Contribuabilii care aplica cota de impozitare de 4% prevazute alin. (1) lit. a), care
    in perioada 1 iulie 2025-31 decembrie 2025 inclusiv efectueaza operatiuni, potrivit reglementarilor
    contabile, ce determina cresterea/diminuarea elementelor cuprinse in calculul cifrei de afaceri
    corespunzatoare perioadei 1 ianuarie 2025-30 iunie 2025 inclusiv, recalculeaza impozitul pe cifra de
    afaceri aferent perioadei 1 ianuarie 2025-30 iunie 2025 inclusiv, prin depunerea unei declaratii
    rectificative ..." Returns `true` when the operation must go into a rectified first-half 2025
    declaration (and so bears the lit. a) 2% rate) rather than into the second-half turnover. -/
def h1AdjustmentPeriod (paysFourPercentLitA : Bool) (operationDay : Day) (affectsH1Elements : Bool) : Bool :=
  paysFourPercentLitA && affectsH1Elements &&
    (ymd 2025 7 1).leB operationDay && operationDay.leB (ymd 2025 12 31)

/-- An accounting error in prior-year turnover elements, corrected through retained earnings. -/
structure TurnoverErrorCorrection where
  /-- The fiscal year whose turnover elements were wrong. -/
  elementYear : Nat
  /-- The fiscal year in which the error is found and corrected. -/
  correctionYear : Nat
  viaRetainedEarnings : Bool
deriving DecidableEq, Repr

/-- Art. 46^1(4^3): "erorile constatate ... care se corecteaza pe seama rezultatului reportat, pentru
    elementele cifrei de afaceri corespunzatoare unor ani fiscali anteriori, se iau in calculul cifrei de
    afaceri a anului pentru care se constata eroarea, prin depunerea unei declaratii rectificative ..."
    Read: "the year for which the error is found" is the year the wrong element belongs to; the rectifying
    declaration confirms that reading (a current-year return would not need rectifying).
    `none` when the paragraph does not apply. -/
def errorTurnoverYear (e : TurnoverErrorCorrection) : Option Nat :=
  if e.viaRetainedEarnings && decide (e.elementYear < e.correctionYear) then some e.elementYear else none

/-- Art. 46^1(5): "Modelul si continutul declaratiei impozitului suplimentar se stabilesc prin ordin al
    presedintelui Agentiei Nationale de Administrare Fiscala. Ordinul ... se emite in termen de 60 de zile
    de la intrarea in vigoare a Legii nr. 290/2024." -/
structure DeclarationForm where
  issuer : Administrator
  /-- Days allowed to issue the order, counted from the entry into force of the named law; `none` if no term. -/
  issueTermDays : Option (Nat × (Nat × Nat))
deriving DecidableEq, Repr

def art4601_5 : DeclarationForm := ⟨.anaf, some (60, (290, 2024))⟩

/-! ## 2. Art. 46^2: specific turnover tax (ICAS) on the oil and gas sectors -/

/-- Art. 46^2(1^2): "Codurile CAEN corespunzatoare activitatilor, principale sau secundare, desfasurate
    in sectoarele petrol si gaze naturale sunt urmatoarele: a) 0610 ... b) 0620 ... c) 0910 ... d) 1920 ...
    e) 3522 ... f) 3523 ... g) 4671 ... respectiv 4681 ..., dupa caz; h) 4730 ...; i) 4950 - «Transporturi
    prin conducte»." -/
def oilGasCaen : List Nat := [610, 620, 910, 1920, 3522, 3523, 4671, 4681, 4730, 4950]

def isOilGasCaen (c : Nat) : Bool := oilGasCaen.contains c

/-- The CAEN codes named in alin. (1^3) (wholesale and retail fuel trade). -/
def fuelTradeCaen : List Nat := [4671, 4681, 4730]

/-- A legal person, as Art. 46^2(1), (1^1), (1^3), (9) and (13) look at it. -/
structure OilGasEntity where
  romanian : Bool
  /-- One of the entities of Art. 15, which alin. (1) excludes ("altele decat cele prevazute la art. 15"). -/
  art15Entity : Bool
  /-- Foreign person: "livreaza bunuri, presteaza servicii pe teritoriul Romaniei sau livreaza bunuri de pe
      teritoriul Romaniei". -/
  suppliesInOrFromRomania : Bool
  /-- Foreign person: has registered a permanent establishment in Romania. -/
  permanentEstablishment : Bool
  /-- Foreign person: established in the European Union (alin. (13)). -/
  euEstablished : Bool
  principalCaen : Nat
  secondaryCaen : List Nat
  /-- Alin. (9): carries on exclusively ANRE-regulated/licensed distribution/supply/transport of
      electricity and natural gas. -/
  exclusivelyRegulatedEnergy : Bool
deriving DecidableEq, Repr

/-- Which paragraph makes the person liable. -/
inductive IcasRegime where
  /-- Alin. (1): Romanian legal persons and foreign legal persons (with a permanent establishment). -/
  | general
  /-- Alin. (1^1): "Persoanele juridice straine ... care nu au inregistrat un sediu permanent in Romania". -/
  | foreignWithoutPE
deriving DecidableEq, Repr

/-- The facts of one quarter. -/
structure IcasQuarterFacts where
  /-- CAEN codes of the activities actually carried on in the quarter. -/
  activeCaen : List Nat
  /-- Alin. (1^3): the person has obtained, in this or an earlier quarter of the year, revenue from selling
      "combustibililor solizi, naftalinei, uleiului pentru incalzire, petrolului lampant, hidrogenului,
      produselor lubrifiante si de racire" within CAEN 4671/4681/4730. -/
  listedFuelRevenueObtained : Bool
deriving DecidableEq, Repr

/-- Alin. (1^3): "... a caror activitate principala desfasurata corespunde altor coduri CAEN decat celor
    prevazute la alin. (1^2) nu datoreaza impozit specific pe cifra de afaceri incepand cu trimestrul in
    care obtin aceste venituri. Prevederile prezentului alineat nu se aplica in cazul in care acesti
    contribuabili desfasoara ca activitati secundare si alte activitati corespunzatoare codurilor CAEN
    prevazute la alin. (1^2) decat cele mentionate in prezentul alineat."
    Applied literally: the text does not require these to be the person's only oil/gas revenues. -/
def fuelTradeException (e : OilGasEntity) (f : IcasQuarterFacts) : Bool :=
  f.listedFuelRevenueObtained && !isOilGasCaen e.principalCaen &&
    e.secondaryCaen.all (fun c => !isOilGasCaen c || fuelTradeCaen.contains c)

/-- Liability for one quarter.
    Alin. (1^4): persons that start the listed activities during the year "datoreaza impozit specific pe
    cifra de afaceri incepand cu trimestrul in care se desfasoara activitatile respective" (also newly
    founded persons). Alin. (1^5): persons that stop them "nu mai datoreaza acest impozit incepand cu
    trimestrul urmator trimestrului in care nu se mai desfasoara activitatile respective". Both reduce to:
    liable in a quarter in which a listed activity is carried on.
    Alin. (9): "Contribuabilii care desfasoara exclusiv activitati de distributie/furnizare/transport de
    energie electrica si gaze naturale si care sunt reglementati/licentiati de [ANRE] nu intra sub
    incidenta prezentului articol."
    The supply condition of alin. (1) is read as qualifying the foreign persons it follows. -/
def icasLiability (e : OilGasEntity) (f : IcasQuarterFacts) : Outcome IcasRegime :=
  if e.exclusivelyRegulatedEnergy then .notDue
  else if e.romanian && e.art15Entity then .notDue
  else if !e.romanian && !e.suppliesInOrFromRomania then .notDue
  else if !f.activeCaen.any isOilGasCaen then .notDue
  else if fuelTradeException e f then .notDue
  else if !e.romanian && !e.permanentEstablishment then .due .foreignWithoutPE
  else .due .general

/-- Alin. (10): "Prevederile prezentului articol se aplica pana la data de 31 decembrie 2026 inclusiv,
    respectiv ultima zi a anului fiscal modificat care se incheie in anul 2027 inclusiv." (OUG 89/2025
    Art. I pct. 3, in force 2026-01-01.) Title II^1 itself was added from 2025-01-01 (Legea 290/2024). -/
def icasInForce (fy : FiscalYear) : Outcome Unit :=
  if fy.startMonth = 1 then
    if fy.startYear < 2025 then .outOfForce
    else if fy.startYear ≤ 2026 then .due ()
    else .outOfForce
  else
    if fy.startYear < 2025 then
      if fy.endYear < 2025 then .outOfForce else .gap .fiscalYearStraddlesTitleII1Start
    else if fy.endYear ≤ 2027 then .due ()
    else .outOfForce

/-- Alin. (2), Vs items (i)-(vii): "veniturile neimpozabile prevazute la art. 23 si 24; ... aferente
    costurilor stocurilor de produse; ... aferente costurilor serviciilor in curs de executie; ... din
    productia de imobilizari corporale si necorporale; ... din subventii; ... din despagubiri, de la
    societatile de asigurare/reasigurare, pentru pagubele produse bunurilor de natura stocurilor sau a
    activelor corporale proprii; ... reprezentand accizele care au fost reflectate concomitent in conturile
    de cheltuieli". -/
inductive VsKind where
  | nonTaxableArt23And24
  | inventoryCost
  | servicesInProgressCost
  | ownFixedAssetProduction
  | subsidies
  | insuranceIndemnities
  | excisesExpensed
deriving DecidableEq, Repr

/-- A revenue line. `energyRegulated` marks the ANRE-regulated electricity/gas distribution, supply or
    transport elements that alin. (8) removes from VT, Vs, I and A. -/
structure RevenueLine (κ : Type) where
  kind : κ
  amount : Int
  energyRegulated : Bool
deriving DecidableEq, Repr

/-- A fixed asset or asset under construction, for indicators I and A. -/
structure IcasAsset where
  /-- I: day the asset under construction was recorded; A: day the asset was acquired/produced. -/
  since : Day
  /-- Alin. (7): "Activele luate in calcul pentru determinarea indicatorilor I si A ... sunt cele stabilite
      prin ordin al ministrului finantelor". -/
  eligibleByOrder : Bool
  energyRegulated : Bool
  /-- Value counted in I (asset under construction). -/
  underConstructionValue : Int
  /-- Accounting depreciation at historical cost, for A. -/
  depreciation : Int
  /-- The asset's value is in indicator I. -/
  inIndicatorI : Bool
deriving DecidableEq, Repr

/-- Alin. (2): I and A count from "1 ianuarie 2025, respectiv incepand cu prima zi a anului fiscal
    modificat care incepe in anul 2025". -/
def iaCutoff (fy : FiscalYear) : Day :=
  if fy.startMonth = 1 then ymd 2025 1 1 else ymd 2025 fy.startMonth 1

def lineSum {κ : Type} (ls : List (RevenueLine κ)) : Int :=
  (ls.filter (fun l => !l.energyRegulated)).foldr (fun l acc => l.amount + acc) 0

def iaCounts (fy : FiscalYear) (a : IcasAsset) : Bool :=
  (iaCutoff fy).leB a.since && a.eligibleByOrder && !a.energyRegulated

/-- I: "valoarea imobilizarilor in curs de executie ocazionate de achizitia/productia de active,
    inregistrate in evidenta contabila incepand cu data de 1 ianuarie 2025 ..." -/
def indicatorI (fy : FiscalYear) (as : List IcasAsset) : Int :=
  ((as.filter (iaCounts fy)).map (·.underConstructionValue)).foldr (· + ·) 0

/-- A: "amortizarea contabila la nivelul costului istoric aferenta activelor achizitionate/produse
    incepand cu data de 1 ianuarie 2025 ... Nu se cuprinde in acest indicator amortizarea contabila a
    activelor incluse in valoarea indicatorului I." -/
def indicatorA (fy : FiscalYear) (as : List IcasAsset) : Int :=
  ((as.filter (fun a => iaCounts fy a && !a.inIndicatorI)).map (·.depreciation)).foldr (· + ·) 0

/-- The cumulative indicators from the start of the fiscal year to the end of the quarter. -/
structure IcasInputs where
  fy : FiscalYear
  vt : List (RevenueLine Unit)
  vs : List (RevenueLine VsKind)
  assets : List IcasAsset

def IcasInputs.base (x : IcasInputs) : Int :=
  lineSum x.vt - lineSum x.vs - indicatorI x.fy x.assets - indicatorA x.fy x.assets

/-- Alin. (2): "ICAS = 0,5% x (VT - Vs - I - A)", cumulative from the start of the (modified) fiscal year
    to the end of the quarter. Scaled (bp x bani). -/
def icasCumulativeScaled (x : IcasInputs) : Outcome Int :=
  match icasInForce x.fy with
  | .due () => if x.base < 0 then .gap .negativeIcasBase else .due (50 * x.base)
  | .notDue => .notDue
  | .outOfForce => .outOfForce
  | .gap g => .gap g

/-- One supply of a foreign person without a permanent establishment. -/
structure ForeignSupply where
  caen : Nat
  /-- Value "inscrisa in declaratia vamala sau in documentele care atesta livrarile intracomunitare". -/
  documentedValue : Int
  /-- A supply or service on Romanian territory. -/
  onRomanianTerritory : Bool
  /-- "livrarea de pe teritoriul Romaniei inseamna orice operatiune care presupune scoaterea bunurilor de
      pe teritoriul Romaniei". -/
  removesGoodsFromRomania : Bool
deriving DecidableEq, Repr

/-- Alin. (1^1): for foreign persons without a permanent establishment "indicatorul VT ... reprezinta
    veniturile realizate din livrarile/prestarile de servicii pe teritoriul Romaniei, respectiv din
    livrarile de pe teritoriul Romaniei corespunzatoare codurilor CAEN prevazute la alin. (1^2) ..." -/
def foreignVt (ss : List ForeignSupply) : Int :=
  ((ss.filter (fun s => isOilGasCaen s.caen && (s.onRomanianTerritory || s.removesGoodsFromRomania))).map
    (·.documentedValue)).foldr (· + ·) 0

/-- Alin. (3): "a) pentru trimestrele I-III, pana la data de 25 inclusiv a lunii urmatoare trimestrului
    pentru care se efectueaza plata; b) pentru trimestrul IV, pana la data depunerii declaratiei anuale
    privind impozitul pe profit." The annual return date belongs to Title II (outside this lane) and is
    a parameter. Alin. (3^1): foreign persons without a PE pay "pentru trimestrele I-IV, pana la data de 25
    inclusiv a lunii urmatoare trimestrului respectiv". Calendar quarters. -/
def icasDeadline (r : IcasRegime) (q : Quarter) (annualProfitReturnDay : Day) : Day :=
  if q.idx.val < 3 then ymd q.year (3 * (q.idx.val + 1) + 1) 25
  else match r with
    | .general => annualProfitReturnDay
    | .foreignWithoutPE => ymd (q.year + 1) 1 25

/-- Alin. (12): "Impozitul specific pe cifra de afaceri datorat de persoane nerezidente din tranzactiile
    prevazute la alin. (1) si (1^1) nu intra in sfera de aplicare a conventiilor de evitare a dublei
    impuneri incheiate de Romania cu alt stat." -/
def icasWithinTaxTreaties : Bool := false

/-- Alin. (13): EU-established persons of alin. (1^1) "isi pot indeplini direct obligatiile fiscale ...
    sau pot desemna un reprezentant"; non-EU ones "sunt obligate sa isi desemneze un reprezentant".
    `none` for persons outside alin. (1^1). -/
def representativeRequired (e : OilGasEntity) : Option Bool :=
  if !e.romanian && !e.permanentEstablishment then some (!e.euEstablished) else none

/-- Alin. (13), last sentence: "Plata impozitului se efectueaza prin decontare bancara, pana la termenul
    prevazut la alin. (3^1)." -/
inductive PaymentMethod where
  | bankTransfer
deriving DecidableEq, Repr

def art4602_13_payment : PaymentMethod := .bankTransfer

structure Representative where
  romanianLegalPerson : Bool
  fiscalDomicileInRomania : Bool
  acceptedByFiscalAuthority : Bool
deriving DecidableEq, Repr

/-- Alin. (15): "Reprezentantul trebuie sa fie persoana juridica romana cu domiciliul fiscal in Romania si
    raspunde in solidar cu persoana juridica straina pentru declararea si plata impozitului ..." -/
def Representative.eligible (r : Representative) : Bool := r.romanianLegalPerson && r.fiscalDomicileInRomania

/-- Alin. (14): the representative "dupa ce a fost acceptat de organul fiscal competent, este angajat ...
    pentru toate operatiunile pentru care a fost mandatat". Alin. (15): jointly liable. -/
def Representative.boundAndJointlyLiable (r : Representative) : Bool := r.eligible && r.acceptedByFiscalAuthority

/-- Alin. (16): "garantie sub forma de scrisoare de garantie emisa de o institutie de credit sau consemnare
    de mijloace banesti la o unitate a Trezoreriei Statului pe seama organului fiscal central." -/
inductive GuaranteeForm where
  | bankGuaranteeLetter
  | treasuryDeposit
deriving DecidableEq, Repr

/-- Alin. (16): "Cuantumul garantiei este de 1 milion euro, echivalent in lei, stabilit la cursul comunicat
    de Banca Nationala a Romaniei la data constituirii garantiei." -/
def guaranteeEur : Nat := 1000000

/-- Lei equivalent in bani, from the BNR rate on the constitution day in bani per euro (scaled by 10^4,
    as BNR publishes four decimals): result is bani x 10^4. -/
def guaranteeLeiScaled (bnrRateBaniTimes10000 : Nat) : Nat := guaranteeEur * bnrRateBaniTimes10000

/-- Alin. (17): the bank letter "se depune la organul fiscal central si trebuie sa respecte prevederile
    art. 211 lit. b) din Legea nr. 207/2015". Recorded as (article, letter index b = 2, law). -/
def art4602_17_letterRule : Nat × Nat × (Nat × Nat) := (211, 2, (207, 2015))

/-- Alin. (18): "Termenul de constituire a garantiei ... este de 15 zile de la data inregistrarii persoanelor
    prevazute la alin. (1^1) sau a reprezentantului acestora." Last day as an ordinal. -/
def guaranteeDeadlineOrd (registration : Day) : Nat := registration.ord + 15

/-- Alin. (19): if the tax is not paid "in cel mult 30 de zile de la data expirarii termenului prevazut la
    alin. (3^1), organul fiscal central executa garantia pentru stingerea acestui impozit declarat si
    neachitat". `paidOn = none` means not paid. -/
def guaranteeExecuted (paymentDeadline : Day) (paidOn : Option Day) : Bool :=
  match paidOn with
  | none => true
  | some p => decide (paymentDeadline.ord + 30 < p.ord)

/-- Alin. (20): replenish the guarantee to the alin. (16) amount "in termen de cel mult 15 zile de la data
    comunicarii deciziei de reintregire a garantiei". -/
def replenishDeadlineOrd (decisionCommunicated : Day) : Nat := decisionCommunicated.ord + 15

/-- Alin. (21): "Nerespectarea dispozitiilor alin. (16)-(20) atrage interzicerea efectuarii oricaror
    formalitati vamale sau in domeniul miscarii produselor accizabile ... pana la momentul indeplinirii
    acestor obligatii." Alin. (22): "organul fiscal central informeaza organul vamal teritorial competent." -/
structure GuaranteeSanction where
  customsAndExciseFormalitiesBlocked : Bool
  customsInformed : Bool
deriving DecidableEq, Repr

def guaranteeSanction (compliedWith16To20 : Bool) : GuaranteeSanction :=
  ⟨!compliedWith16To20, !compliedWith16To20⟩

/-- Alin. (5): "Modelul si continutul declaratiei ... se stabilesc prin ordin al presedintelui [ANAF]."
    (No term.) Alin. (7): eligible I/A assets "stabilite prin ordin al ministrului finantelor"; modelled by
    `IcasAsset.eligibleByOrder`. -/
def art4602_5 : DeclarationForm := ⟨.anaf, none⟩

/-! ## 3. Holding obligation for I/A assets: Art. 46^2(11) and Art. 45(21^1) -/

/-- Alin. (11) lit. a)-d) and Art. 45(21^1) lit. a)-d), identical wording: "a) sunt transferate in cadrul
    operatiunilor de reorganizare ...; b) sunt instrainate in procedura de lichidare/faliment ...; c) sunt
    distruse, pierdute, furate sau defecte si inlocuite, in conditiile in care aceste situatii sunt
    demonstrate sau confirmate in mod corespunzator de contribuabil. In cazul activelor furate, contribuabilul
    demonstreaza furtul pe baza actelor doveditoare emise de organele judiciare; d) sunt scoase din
    patrimoniu ca urmare a indeplinirii unor obligatii prevazute de lege." -/
inductive Disposal where
  | reorganisation
  | liquidationOrBankruptcy
  | destroyedLostOrDefectiveReplaced (demonstrated : Bool)
  | stolen (judicialEvidence : Bool)
  | legalObligation
  | other
deriving DecidableEq, Repr

def Disposal.exempt : Disposal → Bool
  | .reorganisation => true
  | .liquidationOrBankruptcy => true
  | .destroyedLostOrDefectiveReplaced demonstrated => demonstrated
  | .stolen judicialEvidence => judicialEvidence
  | .legalObligation => true
  | .other => false

/-- "o perioada egala cu jumatate din durata de utilizare economica ... dar nu mai mult de 5 ani":
    `2 * held < min(life, 120)` in months means the asset left too early. -/
def holdingBreached (economicLifeMonths heldMonths : Nat) (d : Disposal) : Bool :=
  !d.exempt && decide (2 * heldMonths < min economicLifeMonths 120)

/-- What a breach triggers. -/
structure BreachConsequence where
  recomputeTax : Bool
  /-- Interest and penalties: unconditional, or "dupa caz". -/
  accessoriesAlways : Bool
  /-- Rectifying return: unconditional, or "dupa caz". -/
  rectifyingReturnAlways : Bool
deriving DecidableEq, Repr

/-- Art. 46^2(11): "se recalculeaza impozitul suplimentar si se percep creante fiscale accesorii ... din
    trimestrul scaderii acestora ... contribuabilul are obligatia depunerii declaratiei fiscale
    rectificative, dupa caz." -/
def art4602_11_consequence : BreachConsequence := ⟨true, true, false⟩

/-- Art. 45(21^1): the same obligation survives the sunset, "pe perioada ramasa din perioada egala cu
    jumatate din durata de utilizare economica ... dar nu mai mult de 5 ani", for I/A amounts deducted
    under Art. 18^1(3) or 46^2(2) "in vigoare pana la data de 31 decembrie 2026 inclusiv/ultima zi a anului
    fiscal modificat care se incheie in anul 2027 inclusiv": "se recalculeaza impozitul minim pe cifra de
    afaceri/impozitul specific pe cifra de afaceri si, dupa caz, se percep creante fiscale accesorii ...
    In acest caz, contribuabilul are obligatia depunerii declaratiei fiscale rectificative." -/
def art4500_21_1_consequence : BreachConsequence := ⟨true, false, true⟩

/-! ## 4. Art. 45(21), (21^2), (22), (23): links with Title II -/

/-- Art. 45(21): "Contribuabilii care intra sub incidenta art. 46^1 si art. 46^2 din titlul II^1, pe
    perioada aplicarii acestor prevederi, sunt exceptati de la aplicarea prevederilor art. 18^1."
    A bank is in the period while Art. 46^1(1) has a rate for the year; an oil/gas taxpayer while
    `icasInForce` holds for its fiscal year. -/
def imcaExempt (bank : BankForm) (oilGasLiable : Bool) (fy : FiscalYear) : Bool :=
  (bank.inScope && (bankRateBp fy.startYear false false).isSome) ||
    (oilGasLiable && icasInForce fy == .due ())

/-- Art. 45(21^2): excess borrowing costs of transactions that financed the I/A assets "se aloca, pentru
    aplicarea prevederilor art. 40^2 alin. (4) in anii fiscali urmatori, plafonului deductibil reprezentat
    de echivalentul in lei al sumei de 1.000.000 euro." -/
def art402CeilingEur : Nat := 1000000

/-- The part of the Art. 40^2(4) ceiling (in any unit) left for other excess borrowing costs once the
    I/A-related costs are allocated to it. -/
def ceilingLeftAfterIaCosts (ceiling iaRelatedExcessCosts : Nat) : Nat := ceiling - iaRelatedExcessCosts

/-- Art. 45(22): "In cazul grupului fiscal, prevederile art. 46^1 si 46^2 din titlul II^1 se aplica in mod
    corespunzator de catre membri, in functie de situatia individuala." The group's result is each
    member's own result; nothing is consolidated. -/
def groupApply {α β : Type} (individual : α → β) (members : List α) : List β := members.map individual

/-- Art. 45(23): "Incepand cu anul fiscal 2025, respectiv anul fiscal modificat care incepe in anul 2025,
    trimiterea la prevederile art. 18^3 alin. (2) si (9) din cadrul art. 40^2 se considera efectuata la
    prevederile art. 46^2 alin. (2) si (7)." Maps an (article, paragraph) cited in Art. 40^2. -/
def art402Reference (fy : FiscalYear) (ref : Nat × Nat) : Nat × Nat :=
  if 2025 ≤ fy.startYear then
    if ref = (1803, 200) then (4602, 200)
    else if ref = (1803, 900) then (4602, 700)
    else ref
  else ref

/-! ## 5. Title X^1: special tax on high-value immovable and movable property -/

inductive OwnerKind where
  | individual
  | legalPerson
deriving DecidableEq, Repr

def residentialThresholdBani : Nat := 2500000 * 100
def carThresholdBani : Nat := 375000 * 100

/-- Art. 500^2: "a) in cazul proprietatilor reprezentand cladiri rezidentiale, prin aplicarea unei cote de
    0,9% asupra diferentei dintre valoarea impozabila a cladirii comunicata de catre organul fiscal local si
    plafonul de 2.500.000 lei; b) in cazul proprietatilor reprezentand autoturisme, prin aplicarea unei cote
    de 0,9% asupra diferentei dintre valoarea de achizitie si plafonul de 375.000 lei." In force from
    2026-01-01 (Legea 239/2025 Art. XII pct. 51, Art. XIII(1) lit. a)).
    For 2025 the corpus holds no wording of Art. 500^2: the 0.3% rate is taken from
    `batch_b_payroll.json` (`title_X_1_luxury_tax_art_500_2.2025_pct = 0.3` and the Legea 239/2025 extract
    note "triples ... from 0.3% to 0.9%"), not from a quoted text. Title X^1 exists from 2024-01-01
    (Legea 296/2023); the corpus gives no 2024 rate. -/
def luxuryRateBp (year : Nat) : Outcome Nat :=
  if year < 2024 then .outOfForce
  else if year = 2024 then .gap .luxuryRateBefore2025
  else if year = 2025 then .due 30
  else .due 90

/-- A residential building as Art. 500^1(1) lit. a) looks at it. -/
structure Building where
  /-- "cladiri rezidentiale, astfel cum sunt definite la art. 453 lit. f)" -/
  residential : Bool
  /-- "situate in Romania" -/
  inRomania : Bool
  /-- "valoarea impozabila a cladirii, calculata potrivit dispozitiilor art. 457", as communicated by the
      local fiscal authority (Art. 500^2 lit. a)). One building: values are never added across buildings. -/
  taxableValueBani : Nat
  /-- Number of owners: 1 for "proprietate", more for "proprietate comuna". -/
  owners : Nat
deriving DecidableEq, Repr

/-- Art. 500^1(1) lit. a): "persoanele fizice care, la data de 31 decembrie a anului fiscal anterior, au in
    proprietate/proprietate comuna cladiri rezidentiale ... situate in Romania, daca valoarea impozabila a
    cladirii ... depaseste 2.500.000 lei." Every owner, sole or common, is a taxpayer; the test is the
    building's whole value. -/
def buildingTaxpayer (owner : OwnerKind) (ownedOnDec31PrevYear : Bool) (b : Building) : Bool :=
  owner == .individual && ownedOnDec31PrevYear && b.residential && b.inRomania &&
    decide (residentialThresholdBani < b.taxableValueBani)

/-- Tax on the building for `year` (Art. 500^2 lit. a)), scaled (bp x bani). Art. 500^3(1): "datorat pentru
    intregul an fiscal": no proration. -/
def buildingTaxScaled (year : Nat) (owner : OwnerKind) (ownedOnDec31PrevYear : Bool) (b : Building) :
    Outcome Int :=
  match luxuryRateBp year with
  | .due r =>
    if buildingTaxpayer owner ownedOnDec31PrevYear b then
      .due ((r : Int) * ((b.taxableValueBani : Int) - residentialThresholdBani))
    else .notDue
  | .notDue => .notDue
  | .outOfForce => .outOfForce
  | .gap g => .gap g

/-- One co-owner's tax. The statute makes each co-owner a taxpayer and computes one amount on the
    building; it does not say how that amount is divided. -/
def buildingTaxPerOwnerScaled (year : Nat) (owner : OwnerKind) (ownedOnDec31PrevYear : Bool) (b : Building) :
    Outcome Int :=
  match buildingTaxScaled year owner ownedOnDec31PrevYear b with
  | .due v => if b.owners ≤ 1 then .due v else .gap .coOwnerShareSplit
  | o => o

/-- A passenger car as Art. 500^1(1) lit. b) looks at it. -/
structure Car where
  /-- "autoturisme inmatriculate/inregistrate in Romania" -/
  registeredInRomania : Bool
  /-- "valoare de achizitie individuala": per car, never summed. -/
  acquisitionValueBani : Nat
  /-- Fiscal year of the "predarea-primirea autoturismului". -/
  handoverYear : Nat
deriving DecidableEq, Repr

/-- Art. 500^1(1) lit. b): "Impozitul se datoreaza pe o perioada de 5 ani incepand cu anul fiscal in care
    are loc predarea-primirea autoturismului sau pentru fractiunea de ani ramasa pana la implinirea perioadei
    de 5 ani de la aceasta data pentru cele la care predarea-primirea autoturismului a avut loc anterior."
    Both cases: the handover year and the four following years. -/
def carInWindow (handoverYear year : Nat) : Bool :=
  decide (handoverYear ≤ year) && decide (year ≤ handoverYear + 4)

/-- Art. 500^1(1) lit. b): "persoanele fizice si persoanele juridice care au in proprietate autoturisme
    inmatriculate/inregistrate in Romania a caror valoare de achizitie individuala depaseste 375.000 lei."
    Both owner kinds are covered. The statute names no reference day for car ownership within the year. -/
def carTaxScaled (year : Nat) (_owner : OwnerKind) (c : Car) : Outcome Int :=
  match luxuryRateBp year with
  | .due r =>
    if c.registeredInRomania && decide (carThresholdBani < c.acquisitionValueBani) &&
        carInWindow c.handoverYear year then
      .due ((r : Int) * ((c.acquisitionValueBani : Int) - carThresholdBani))
    else .notDue
  | .notDue => .notDue
  | .outOfForce => .outOfForce
  | .gap g => .gap g

/-- Art. 500^1(1) lit. a): taxpayers whose Art. 457 value exceeds 2,500,000 lei "sunt instiintati de catre
    acesta pana la data de 30 mai a anului pentru care se datoreaza impozitul special". -/
def buildingNoticeDeadline (year : Nat) : Day := ymd year 5 30

/-- The minimum content of the notice, Art. 500^1(1) lit. a) pct. 1-5. -/
inductive NoticeElement where
  | issuingAuthority
  | taxpayerIdentification
  | subject
  | taxableValueOfTheBuilding
  | signaturesAndStamp
deriving DecidableEq, Repr

def noticeElements : List NoticeElement :=
  [.issuingAuthority, .taxpayerIdentification, .subject, .taxableValueOfTheBuilding, .signaturesAndStamp]

/-- Fiscal authorities in Title X^1. -/
inductive Authority where
  | localFiscalAuthority
  | centralAuthorityOfDomicile
  | centralAuthorityOfDomicileOrSeat
  | anaf
deriving DecidableEq, Repr

/-- Art. 500^1(2): the local fiscal authority "transmite organului fiscal central in a carui raza de
    competenta se afla domiciliul contribuabilului atat o copie a documentatiei care atesta data comunicarii
    instiintarii, cat si date si informatii cu privire la valoarea impozabila stabilita ... organul fiscal
    local solicita A.N.A.F. sa il informeze cu privire la organul fiscal central ..." (from, to). -/
def art50001_2_transfers : List (Authority × Authority) :=
  [(.localFiscalAuthority, .anaf), (.anaf, .localFiscalAuthority),
   (.localFiscalAuthority, .centralAuthorityOfDomicile)]

inductive LuxuryAsset where
  | building
  | car
deriving DecidableEq, Repr

/-- Art. 500^3(2) (declare) and (3) (pay): "a) pana la data de 30 septembrie inclusiv a anului fiscal
    curent, la organul fiscal central in a carui raza de competenta se afla domiciliul contribuabilului, in
    cazul contribuabililor prevazuti la art. 500^1 alin. (1) lit. a); b) pana la data de 31 decembrie
    inclusiv a anului fiscal curent, la organul fiscal central in a carui raza de competenta se afla
    domiciliul/sediul contribuabilului, in cazul contribuabililor prevazuti la art. 500^1 lit. b)."
    Alin. (3) gives the same two days for payment. -/
def luxuryDeadline (a : LuxuryAsset) (year : Nat) : Day :=
  match a with
  | .building => ymd year 9 30
  | .car => ymd year 12 31

def luxuryFilingAuthority : LuxuryAsset → Authority
  | .building => .centralAuthorityOfDomicile
  | .car => .centralAuthorityOfDomicileOrSeat

/-- Art. 500^3(5): the return form and the Art. 500^1(2) cooperation "se stabilesc prin ordin al
    presedintelui [ANAF]". -/
def art50003_5 : DeclarationForm := ⟨.anaf, none⟩

/-! ## 6. Provenance -/

/-- One statutory unit of the lane and the SHA-256 of its official text (manifest `textShaHex`). -/
structure Cite where
  art : Nat
  para : Nat
  sha : Nat
deriving DecidableEq, Repr

/-- Every active paragraph of the lane (49) plus the unnumbered Art. 500^2. -/
def laneCites : List Cite := [
  ⟨4500, 2100, 0xb582e12b0400bf7262a4214b914e53ff6dddbd886687641c6103932ee62013e5⟩,
  ⟨4500, 2101, 0x60147f466b220648e01d4949acd6d9abed4f6ca7f846a70280ef06fa1feb9d93⟩,
  ⟨4500, 2102, 0xc0a3081979ddccf1e1c939febb800f0dcc11b52a8a65632575a0b1f3027c17c9⟩,
  ⟨4500, 2200, 0x2685a1ec6abd104634e3575f1e05b4b66705d8eb481f12a53238aee148e2e2e9⟩,
  ⟨4500, 2300, 0x70794ebe22ef6ecebb56acf8365ebf6fe347d3ae160a0987b22aed92b78a8590⟩,
  ⟨4601, 100, 0x994084344da9223e98961f5d62e0e03f15f9592dfdb435d022b904e6994fd834⟩,
  ⟨4601, 200, 0x98263486a96f8e1213b9ff1755a76c2ad6013bfc39e1ec6c322bfd2083b1dff7⟩,
  ⟨4601, 300, 0x1db5dfbb852a925df2008677854a420c69f2ab98a8233e522e7e5f8fcbb141a1⟩,
  ⟨4601, 400, 0xd593ef875438c1105873f64621c5ce4434cdbfabd2a90119619677112de2ed63⟩,
  ⟨4601, 401, 0x5f88dd9a28b10bb9351eb06c5d6774a8d5753bb9e4d7e8a3fd092e3538f0b11a⟩,
  ⟨4601, 402, 0x9aff93dfa30b533553631d45e15344b45c5870fd010d0bdc03f886de99c164a8⟩,
  ⟨4601, 403, 0x37b59edc2168c87f1b47e2af35a85e10ae61f278f93495ddc81e00ec73f1bdff⟩,
  ⟨4601, 500, 0x80351400695a0e0c6cf9f720f97f2ccff6c5ed1adda668ea4985ee03e9497149⟩,
  ⟨4601, 600, 0xfac32abfca60bacfa0aa5e9b04e5223ee9dacbfb56f5d0490540217513682a56⟩,
  ⟨4602, 100, 0xd77947c2aa0c3a12e797e97f471535e1a78d8ea171f396b683a824803a34c8b0⟩,
  ⟨4602, 101, 0x1db21b1ee71a3a86da8ea9933917d7c9e0afca706c0a23964cf3dcf514ebf4bb⟩,
  ⟨4602, 102, 0xcc749400af6726cfc9a2a4d41822bad924390adbe410c2f252490e8c820877d0⟩,
  ⟨4602, 103, 0xdc1413d184ef7a3ff6063f4cc70765c48a45bb7331675df673e314fb18c91b0c⟩,
  ⟨4602, 104, 0x1ccc23bcb337e536fc2bf7f90d2248022ebcfaf7eaa209b15d8678fb5d366743⟩,
  ⟨4602, 105, 0x829158f412d9e13f1f826696f3a0148db7dcd125309216869eddafc35aee1af6⟩,
  ⟨4602, 200, 0x8fcb969bae70c52dfaf9db81c434e843764da3a94180f364adbe72992d3de321⟩,
  ⟨4602, 300, 0x8c8acde8dfd14cf6af46ec0c1deb130f9b49e365b6e6fc5e33525fdfe307fff0⟩,
  ⟨4602, 301, 0xdaeb5115016b4a43f11acfb7fd44370b2873fc429fe4147244f4cf5f0abee9f4⟩,
  ⟨4602, 400, 0x0fbaf86c844c2b7ce7bfb5910c66fadd47d9126747343a66751a8211d31b9c5e⟩,
  ⟨4602, 500, 0xb3ce4f1618fbf3c48e6aad1b1ce4d60615471261db9ec09f8ec3cd22abeba91a⟩,
  ⟨4602, 600, 0x8b673c11164a9e16bb30572c1a31d0a86c5820c612b7368ef6976a92db2e46e8⟩,
  ⟨4602, 700, 0x04e1323db85830bdb48f0cbfd25432d6b3f50190fb5214572cb634cf745e970f⟩,
  ⟨4602, 800, 0x8b836ac8c168543795eda3931f8bb847061bcdfb66f4505c0008462fdc7f3e07⟩,
  ⟨4602, 900, 0x373d702667fea8c1f16afc02607db7da92a4fcf9aa09fe6b84ddab7181696078⟩,
  ⟨4602, 1000, 0x5456855f9ec4a639dd0f6ae15a23ebd83d94d060d910f81cb9d26ef8861f2b32⟩,
  ⟨4602, 1100, 0x98c865b4507304cbff30c695fca2325bc70911ecaf3921a981d06a2e5eeba991⟩,
  ⟨4602, 1200, 0x44446a1a4acbe1e50204a32026110f941f73575f0407876b2b4acb649698af9a⟩,
  ⟨4602, 1300, 0x91d773e6b517588cd1e8144f21ef2785df7c57deddbd757130819629dacdf35b⟩,
  ⟨4602, 1400, 0x85d47255ddf8ffcb8e9f594b0a3f2eb81a80b531b0de540ba389845c13b0a3b2⟩,
  ⟨4602, 1500, 0x4ec5a133e2132002df6257fda6a48672325c9a0d3093e604f023a270500326c1⟩,
  ⟨4602, 1600, 0x06ecf6a4cdcd38f19eb45a8a6e475477715f308fb270dbdf3c3269557a5be1f2⟩,
  ⟨4602, 1700, 0x5ea25b99a363b690e438d8d7250cfd7d405ceeda0d01dddffdefa809d7ebede2⟩,
  ⟨4602, 1800, 0xf2f39e21e00e9d61394227c1b0bfdcdbacfe56a55e0bf30eec49eb3c886e5af2⟩,
  ⟨4602, 1900, 0x531cd63abd74d783329c2ca99aff94acb9daaf9af3c12ce65f252338d3c43585⟩,
  ⟨4602, 2000, 0x8e784c8f99a877b53c3b2d56a434fd082b88721978a35c9f79fea5b706f80c1b⟩,
  ⟨4602, 2100, 0x5aed5718bd1f3c65423b8ac7e1e8029074017ba1b3b5128295db43334adbb3b4⟩,
  ⟨4602, 2200, 0x09a0d0dc419ac119abdc463fb348af7dff6c441774007fd9ed1b965213c05a5b⟩,
  ⟨50001, 100, 0x49ca733aa38e26e6319edd6462aa419f35834e96244ab71147c25c672602b0f5⟩,
  ⟨50001, 200, 0xfa40bb842f694197b681a25a6f11cf1bc85d16cc8461687ea56058115fdea60b⟩,
  ⟨50002, 0, 0x379155e8684d80424462427552c68879fd9bb5b3806753459c12128e7c68a0a1⟩,
  ⟨50003, 100, 0x8454f1ca818313e5e82ba6b491980d2b15ca5cefedea8fbdcc55a1b74ba12697⟩,
  ⟨50003, 200, 0x6083aaa57d314d4e6882d181bafcae54fb7a0127c59ddd4098f167607426d410⟩,
  ⟨50003, 300, 0x4a08d6768c650680c491cfc8b7c1b94dc920b1db8cd4b71d364b0b44e168b19c⟩,
  ⟨50003, 400, 0x92acafe2ce5d093c98a0c31b5f7cc818932ce47cb15b43ef2cfa0f127d0b5f9c⟩,
  ⟨50003, 500, 0x01d1f5ba67b943caf0fa9fa7810c409545ab6cfb93a3c3c21449a702dad1c2c5⟩
]

/-- The definition (or field) of this file that carries each unit. -/
def coveredBy : Nat × Nat → String
  | (4500, 2100) => "imcaExempt"
  | (4500, 2101) => "holdingBreached, art4500_21_1_consequence"
  | (4500, 2102) => "art402CeilingEur, ceilingLeftAfterIaCosts"
  | (4500, 2200) => "groupApply"
  | (4500, 2300) => "art402Reference"
  | (4601, 100) => "BankForm.inScope, bankRateBp, smallBank"
  | (4601, 200) => "BankTurnover.total"
  | (4601, 300) => "bankDeadline"
  | (4601, 400) => "bankCumulativeScaled, bankQuarterDueScaled"
  | (4601, 401) => "bankCumulativeRaw"
  | (4601, 402) => "h1AdjustmentPeriod"
  | (4601, 403) => "errorTurnoverYear"
  | (4601, 500) => "art4601_5"
  | (4601, 600) => "art4601_6"
  | (4602, 100) => "icasLiability"
  | (4602, 101) => "icasLiability (.foreignWithoutPE), foreignVt"
  | (4602, 102) => "oilGasCaen"
  | (4602, 103) => "fuelTradeException"
  | (4602, 104) => "icasLiability (start of activity)"
  | (4602, 105) => "icasLiability (end of activity)"
  | (4602, 200) => "icasCumulativeScaled, indicatorI, indicatorA, iaCutoff"
  | (4602, 300) => "icasDeadline (.general)"
  | (4602, 301) => "icasDeadline (.foreignWithoutPE)"
  | (4602, 400) => "quarterlyDifference"
  | (4602, 500) => "art4602_5"
  | (4602, 600) => "art4602_6"
  | (4602, 700) => "IcasAsset.eligibleByOrder"
  | (4602, 800) => "lineSum, iaCounts (energyRegulated)"
  | (4602, 900) => "icasLiability (exclusivelyRegulatedEnergy)"
  | (4602, 1000) => "icasInForce"
  | (4602, 1100) => "holdingBreached, art4602_11_consequence"
  | (4602, 1200) => "icasWithinTaxTreaties"
  | (4602, 1300) => "representativeRequired, art4602_13_payment"
  | (4602, 1400) => "Representative.boundAndJointlyLiable"
  | (4602, 1500) => "Representative.eligible"
  | (4602, 1600) => "guaranteeEur, guaranteeLeiScaled, GuaranteeForm"
  | (4602, 1700) => "art4602_17_letterRule"
  | (4602, 1800) => "guaranteeDeadlineOrd"
  | (4602, 1900) => "guaranteeExecuted"
  | (4602, 2000) => "replenishDeadlineOrd"
  | (4602, 2100) => "guaranteeSanction"
  | (4602, 2200) => "guaranteeSanction (customsInformed)"
  | (50001, 100) => "buildingTaxpayer, carInWindow, carTaxScaled, buildingNoticeDeadline, noticeElements"
  | (50001, 200) => "art50001_2_transfers"
  | (50002, 0) => "luxuryRateBp, buildingTaxScaled, carTaxScaled"
  | (50003, 100) => "buildingTaxScaled (no proration)"
  | (50003, 200) => "luxuryDeadline, luxuryFilingAuthority"
  | (50003, 300) => "luxuryDeadline"
  | (50003, 400) => "art50003_4"
  | (50003, 500) => "art50003_5"
  | _ => ""

/-- Amending acts behind the current wording (`batch_b_payroll.json`, raw PDF SHA-256 and verified extract
    SHA-256). -/
structure ActPin where
  act : String
  rawSha256 : Nat
  extractSha256 : Nat
deriving DecidableEq, Repr

def actPins : List ActPin := [
  /- Art. 46^1(1), (4^1)-(4^3): Art. II pct. 2-3, in force 2025-08-01 (Art. VII). -/
  ⟨"Legea nr. 141/2025", 0xee46f1e5164bdd0262de8707269cb83d263dadf40366f5b273e79699bbc434ef,
    0x4b1fa206b142809ff12665f1e12601d284d489cf85ad57932a8d2dc71ab8958c⟩,
  /- Art. 45(21^1), (21^2), Art. 46^2(10): Art. I pct. 2-3, in force 2026-01-01 (Art. II). -/
  ⟨"OUG nr. 89/2025", 0x135051fde8008bcddc8982586827fbfaddc49a57c1fa50b25d8dc4521e7ba728,
    0xd3f31040a46b32394763a66ca24c952ef3e3465a6a6f3dc43d6e4d9e55635e0c⟩,
  /- Art. 500^2 lit. a)-b) at 0.9%: Art. XII pct. 51, in force 2026-01-01 (Art. XIII(1) lit. a)). -/
  ⟨"Legea nr. 239/2025", 0x376bcec34439ffc37f2e74a83d12f828eab1ba6471e772ec6ce12dc2981ccd08,
    0xce654db71a502a11b46e80b17b2ce0c4cf03e48d39937a3c66b0b07689093d86⟩
]

/-! ## 7. Theorems -/

/-! ### 7.1 Provenance -/

theorem laneCites_count : laneCites.length = 50 := by decide +kernel

theorem laneCites_keys_distinct : (laneCites.map (fun c => (c.art, c.para))).Nodup := by decide +kernel

theorem laneCites_shas_distinct : (laneCites.map (·.sha)).Nodup := by decide +kernel

theorem laneCites_all_covered : laneCites.all (fun c => coveredBy (c.art, c.para) != "") = true := by
  decide +kernel

theorem laneCites_per_article :
    (laneCites.filter (·.art == 4500)).length = 5 ∧ (laneCites.filter (·.art == 4601)).length = 9 ∧
    (laneCites.filter (·.art == 4602)).length = 28 ∧ (laneCites.filter (·.art == 50001)).length = 2 ∧
    (laneCites.filter (·.art == 50002)).length = 1 ∧ (laneCites.filter (·.art == 50003)).length = 5 := by
  decide +kernel

/-! ### 7.2 Art. 46^1: rates -/

theorem bank_rate_2025_h1 : bankRateBp 2025 false false = some 200 := by decide +kernel
theorem bank_rate_2025_h2 : bankRateBp 2025 true false = some 400 := by decide +kernel
theorem bank_rate_2026 : bankRateBp 2026 false false = some 400 ∧ bankRateBp 2026 true false = some 400 := by
  decide +kernel

/-- Lit. c) starts on 1 July 2025: a small bank still pays 2% under lit. a) in the first half of 2025. -/
theorem bank_rate_small : bankRateBp 2025 false true = some 200 ∧ bankRateBp 2025 true true = some 200 ∧
    bankRateBp 2026 false true = some 200 ∧ bankRateBp 2026 true true = some 200 := by decide +kernel

/-- No Art. 46^1 rate before 2025 or from 2027. -/
theorem bank_rate_blocked : bankRateBp 2024 true false = none ∧ bankRateBp 2027 false false = none ∧
    bankRateBp 2027 true true = none := by decide +kernel

theorem bank_rate_only_2025_2026 (y : Nat) (h s : Bool) (hs : (bankRateBp y h s).isSome) :
    y = 2025 ∨ y = 2026 := by
  unfold bankRateBp at hs
  by_cases h1 : y = 2025
  · exact Or.inl h1
  · by_cases h2 : y = 2026
    · exact Or.inr h2
    · simp [h1, h2] at hs

/-- Every rate the statute gives is 2% or 4%, and a small bank never pays more than a large one. -/
theorem bank_rate_values (y : Nat) (h s : Bool) (r : Nat) (hr : bankRateBp y h s = some r) :
    r = 200 ∨ r = 400 := by
  unfold bankRateBp at hr
  split at hr
  · split at hr
    · simp at hr; omega
    · split at hr <;> (simp at hr; omega)
  · split at hr
    · split at hr <;> (simp at hr; omega)
    · simp at hr

theorem bank_small_not_dearer (y : Nat) (h : Bool) :
    ((bankRateBp y h true).getD 0) ≤ ((bankRateBp y h false).getD 0) := by
  unfold bankRateBp
  by_cases h1 : y = 2025 <;> by_cases h2 : y = 2026 <;> cases h <;> simp [h1, h2]

/-! ### 7.3 Art. 46^1: market share -/

/-- Shares 0.1% and 0.3%: the mean is exactly 0.2%, which is not "mai mica de 0,2%". -/
theorem small_bank_boundary :
    smallBank [⟨1, 1000⟩, ⟨3, 1000⟩] = .due false ∧ smallBank [⟨1, 1000⟩, ⟨2, 1000⟩] = .due true := by
  decide +kernel

/-- Shares are averaged as ratios, not pooled: 0.1% and 0.25% average 0.175% (small), although the
    pooled assets 6/3000 would be exactly 0.2% (not small). -/
theorem small_bank_mean_of_ratios : smallBank [⟨1, 1000⟩, ⟨5, 2000⟩] = .due true := by decide +kernel

theorem small_bank_no_data : smallBank [] = .gap .noMarketShareData ∧
    smallBank [⟨1, 0⟩] = .gap .noMarketShareData := by decide +kernel

/-! ### 7.4 Art. 46^1: turnover, cumulative computation, deadlines -/

def exTurnover : BankTurnover := ⟨70, 5, 20, -3, 4, 1, -2, 1, 3, 0, 1⟩

theorem bank_turnover_example : exTurnover.total = 100 := by decide +kernel

/-- A large bank with 100,000,000 lei turnover in every quarter of 2025. -/
def bank2025 : BankYear := ⟨2025, .romanianCreditInstitution, false, fun _ => 10000000000⟩

/-- Q1 2025: 2% of 100,000,000 lei = 2,000,000 lei (scaled: x 10^4, in bani). Q3: 4% applies only to the
    third-quarter turnover (alin. (4^1)): 4,000,000 lei. Cumulative to Q4: 2*2 + 2*4 = 12,000,000 lei. -/
theorem bank_2025_quarters :
    bankQuarterDueScaled bank2025 0 = .due (2000000 * 100 * 10000) ∧
    bankQuarterDueScaled bank2025 1 = .due (2000000 * 100 * 10000) ∧
    bankQuarterDueScaled bank2025 2 = .due (4000000 * 100 * 10000) ∧
    bankQuarterDueScaled bank2025 3 = .due (4000000 * 100 * 10000) ∧
    bankCumulativeScaled bank2025 3 = .due (12000000 * 100 * 10000) := by decide +kernel

/-- The same bank in 2027: Art. 46^1 gives no rate. -/
theorem bank_2027_blocked : bankQuarterDueScaled { bank2025 with year := 2027 } 0 = .outOfForce := by
  decide +kernel

/-- A non-bank is not a taxpayer. -/
theorem bank_scope : bankQuarterDueScaled { bank2025 with form := .other } 2 = .notDue := by decide +kernel

/-- The rate for each quarter `j` (0..3). -/
def bankRateFor (b : BankYear) (j : Nat) : Int := ((bankRateBp b.year (decide (2 ≤ j)) b.small).getD 0 : Nat)

/-- Alin. (4) with (4^1): in 2025 and 2026 the cumulative tax equals the sum, quarter by quarter, of that
    quarter's rate times that quarter's turnover. -/
theorem bank_cumulative_is_per_quarter_sum (b : BankYear) (hy : b.year = 2025 ∨ b.year = 2026)
    (k : Nat) (hk : k < 4) :
    bankCumulativeRaw b ((bankRateBp b.year false b.small).getD 0) ((bankRateBp b.year true b.small).getD 0) k =
      sumTo (fun j => bankRateFor b j * b.turnover j) k := by
  rcases hy with hy | hy <;> cases hs : b.small <;>
    (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [bankCumulativeRaw, bankRateFor, bankRateBp, sumTo, hy, hs] <;> omega)

/-- Alin. (4): the four quarterly amounts add up to the cumulative annual tax. -/
theorem quarterly_amounts_telescope (cum : Nat → Int) :
    quarterlyDifference cum 0 + quarterlyDifference cum 1 + quarterlyDifference cum 2 +
      quarterlyDifference cum 3 = cum 3 := by
  simp [quarterlyDifference]; omega

theorem bank_deadlines :
    bankDeadline ⟨2026, 0⟩ = ymd 2026 4 25 ∧ bankDeadline ⟨2026, 1⟩ = ymd 2026 7 25 ∧
    bankDeadline ⟨2026, 2⟩ = ymd 2026 10 25 ∧ bankDeadline ⟨2026, 3⟩ = ymd 2027 3 25 := by decide +kernel

/-- Every bank deadline falls after its quarter ends. -/
theorem bank_deadline_after_quarter (y : Nat) (q : Fin 4) :
    (ymd y (3 * (q.val + 1)) 31).key < (bankDeadline ⟨y, q⟩).key := by
  unfold bankDeadline Day.key ymd
  split <;> simp <;> omega

/-- Alin. (4^2): a December 2025 correction of first-half elements goes to the rectified H1 return; a
    January 2026 one does not fall under the paragraph. -/
theorem bank_h1_adjustment :
    h1AdjustmentPeriod true (ymd 2025 12 15) true = true ∧
    h1AdjustmentPeriod true (ymd 2026 1 15) true = false ∧
    h1AdjustmentPeriod false (ymd 2025 12 15) true = false := by decide +kernel

/-- Alin. (4^3): a 2024 element corrected in 2026 via retained earnings belongs to 2024. -/
theorem bank_error_correction :
    errorTurnoverYear ⟨2024, 2026, true⟩ = some 2024 ∧ errorTurnoverYear ⟨2026, 2026, true⟩ = none ∧
    errorTurnoverYear ⟨2024, 2026, false⟩ = none := by decide +kernel

/-! ### 7.5 Art. 46^2: scope -/

theorem caen_list : oilGasCaen.length = 10 ∧ isOilGasCaen 4681 = true ∧ isOilGasCaen 4672 = false ∧
    isOilGasCaen 610 = true := by decide +kernel

def refinery : OilGasEntity := ⟨true, false, true, false, false, 1920, [], false⟩

def facts (codes : List Nat) : IcasQuarterFacts := ⟨codes, false⟩

theorem refinery_liable : icasLiability refinery (facts [1920]) = .due .general := by decide +kernel

/-- Alin. (1^4)/(1^5): a pipeline operator is liable in a quarter in which it carries on CAEN 4950 and not
    in one in which it does not (before it starts, or from the quarter after the one in which it stops). -/
theorem start_and_stop :
    icasLiability { refinery with principalCaen := 4950 } (facts []) = .notDue ∧
    icasLiability { refinery with principalCaen := 4950 } (facts [4950]) = .due .general := by decide +kernel

/-- Alin. (1^1): a foreign seller without a PE, exporting fuel from Romania. -/
def foreignTrader : OilGasEntity := ⟨false, false, true, false, false, 4671, [], false⟩

theorem foreign_without_pe : icasLiability foreignTrader (facts [4671]) = .due .foreignWithoutPE ∧
    icasLiability { foreignTrader with permanentEstablishment := true } (facts [4671]) = .due .general ∧
    icasLiability { foreignTrader with suppliesInOrFromRomania := false } (facts [4671]) = .notDue := by
  decide +kernel

/-- Alin. (1^3): a supermarket (principal CAEN 4711) selling heating oil under 4730 is outside from the
    quarter of that revenue, unless it also carries on another listed activity, e.g. 3523. -/
def supermarket : OilGasEntity := ⟨true, false, true, false, false, 4711, [4730], false⟩

theorem fuel_trade_exception :
    icasLiability supermarket ⟨[4730], true⟩ = .notDue ∧
    icasLiability supermarket ⟨[4730], false⟩ = .due .general ∧
    icasLiability { supermarket with secondaryCaen := [4730, 3523] } ⟨[4730], true⟩ = .due .general ∧
    icasLiability { supermarket with principalCaen := 4730, secondaryCaen := [] } ⟨[4730], true⟩ =
      .due .general := by decide +kernel

/-- Alin. (9) and alin. (1) "altele decat cele prevazute la art. 15". -/
theorem icas_exclusions :
    icasLiability { refinery with exclusivelyRegulatedEnergy := true } (facts [3522]) = .notDue ∧
    icasLiability { refinery with art15Entity := true } (facts [1920]) = .notDue := by decide +kernel

/-- No combination of facts makes an exclusively regulated energy company liable. -/
theorem regulated_energy_never_liable (e : OilGasEntity) (f : IcasQuarterFacts)
    (h : e.exclusivelyRegulatedEnergy = true) : icasLiability e f = .notDue := by
  simp [icasLiability, h]

/-- A quarter without any listed activity is never taxed (alin. (1^4), (1^5)). -/
theorem no_listed_activity_not_liable (e : OilGasEntity) (f : IcasQuarterFacts)
    (h : f.activeCaen.any isOilGasCaen = false) : icasLiability e f = .notDue := by
  unfold icasLiability
  simp only [h]
  split <;> (try rfl) <;> split <;> (try rfl) <;> split <;> rfl

/-! ### 7.6 Art. 46^2: formula, sunset, deadlines -/

/-- VT 1,000,000,000 lei; Vs 200,000,000 (stock costs) + 10,000,000 energy-regulated (removed by
    alin. (8)); I 50,000,000 (recorded 2025-03-01); A 50,000,000 on an asset acquired 2025-02-01;
    a 2024 asset is ignored. Base 700,000,000 lei; ICAS 0.5% = 3,500,000 lei. -/
def exIcas : IcasInputs :=
  { fy := FiscalYear.calendar 2026
    vt := [⟨(), 100000000000, false⟩, ⟨(), 7777, true⟩]
    vs := [⟨.inventoryCost, 20000000000, false⟩, ⟨.subsidies, 1000000000, true⟩]
    assets := [⟨ymd 2025 3 1, true, false, 5000000000, 0, true⟩,
               ⟨ymd 2025 2 1, true, false, 0, 5000000000, false⟩,
               ⟨ymd 2024 12 31, true, false, 9999, 9999, false⟩,
               ⟨ymd 2025 6 1, false, false, 9999, 9999, false⟩] }

theorem icas_example : exIcas.base = 70000000000 ∧
    icasCumulativeScaled exIcas = .due (3500000 * 100 * 10000) := by decide +kernel

theorem icas_negative_base :
    icasCumulativeScaled { exIcas with vt := [] } = .gap .negativeIcasBase := by decide +kernel

/-- Alin. (2): depreciation of an asset already in I is not counted again in A. -/
theorem a_excludes_i_assets :
    indicatorA (FiscalYear.calendar 2026) [⟨ymd 2025 3 1, true, false, 10, 7, true⟩] = 0 := by decide +kernel

/-- Alin. (2): a modified fiscal year starting 1 April counts I/A from 2025-04-01. -/
theorem ia_cutoff_modified : iaCutoff ⟨2025, 4⟩ = ymd 2025 4 1 ∧ iaCutoff (FiscalYear.calendar 2026) = ymd 2025 1 1 := by
  decide +kernel

/-- Alin. (10): calendar 2026 is the last year; a modified year ending in 2027 is covered, one ending in
    2028 is not. -/
theorem icas_sunset :
    icasInForce (FiscalYear.calendar 2025) = .due () ∧ icasInForce (FiscalYear.calendar 2026) = .due () ∧
    icasInForce (FiscalYear.calendar 2027) = .outOfForce ∧ icasInForce ⟨2026, 7⟩ = .due () ∧
    icasInForce ⟨2027, 4⟩ = .outOfForce ∧ icasInForce (FiscalYear.calendar 2024) = .outOfForce ∧
    icasInForce ⟨2024, 7⟩ = .gap .fiscalYearStraddlesTitleII1Start := by decide +kernel

theorem icas_calendar_years (y : Nat) :
    icasInForce (FiscalYear.calendar y) = .due () ↔ 2025 ≤ y ∧ y ≤ 2026 := by
  unfold icasInForce FiscalYear.calendar
  by_cases h1 : y < 2025 <;> by_cases h2 : y ≤ 2026 <;> simp [h1, h2] <;> omega

theorem icas_deadlines :
    icasDeadline .general ⟨2026, 2⟩ (ymd 2027 6 25) = ymd 2026 10 25 ∧
    icasDeadline .general ⟨2026, 3⟩ (ymd 2027 6 25) = ymd 2027 6 25 ∧
    icasDeadline .foreignWithoutPE ⟨2026, 3⟩ (ymd 2027 6 25) = ymd 2027 1 25 := by decide +kernel

/-- Alin. (1^1): VT of a foreign person without a PE counts only listed-CAEN supplies in or from Romania. -/
theorem foreign_vt : foreignVt [⟨4671, 100, false, true⟩, ⟨4671, 50, false, false⟩, ⟨4711, 70, true, false⟩,
    ⟨1920, 30, true, false⟩] = 130 := by decide +kernel

theorem icas_outside_treaties : icasWithinTaxTreaties = false := rfl

/-! ### 7.7 Art. 46^2: representative and guarantee -/

theorem representative_rules :
    representativeRequired foreignTrader = some true ∧
    representativeRequired { foreignTrader with euEstablished := true } = some false ∧
    representativeRequired refinery = none ∧
    Representative.boundAndJointlyLiable ⟨true, true, true⟩ = true ∧
    Representative.boundAndJointlyLiable ⟨false, true, true⟩ = false := by decide +kernel

/-- 1,000,000 EUR at a BNR rate of 5.0912 lei/EUR is 5,091,200 lei. -/
theorem guarantee_amount : guaranteeLeiScaled 5091200 = 5091200 * 100 * 10000 := by decide +kernel

/-- Q2 2026 deadline 2026-07-25: payment on 24 August is within 30 days; on 25 August it is late and the
    guarantee is executed. Registration on 2026-03-20 gives a guarantee deadline of 4 April. -/
theorem guarantee_dates :
    guaranteeExecuted (ymd 2026 7 25) (some (ymd 2026 8 24)) = false ∧
    guaranteeExecuted (ymd 2026 7 25) (some (ymd 2026 8 25)) = true ∧
    guaranteeExecuted (ymd 2026 7 25) none = true ∧
    guaranteeDeadlineOrd (ymd 2026 3 20) = (ymd 2026 4 4).ord ∧
    replenishDeadlineOrd (ymd 2026 12 20) = (ymd 2027 1 4).ord := by decide +kernel

theorem guarantee_sanction : guaranteeSanction false = ⟨true, true⟩ ∧ guaranteeSanction true = ⟨false, false⟩ := by
  decide +kernel

/-! ### 7.8 Holding obligation -/

/-- An 8-year asset must be kept 4 years; a 20-year asset 5 years (cap); a reorganisation transfer or a
    proven theft is exempt, an unproven one is not. -/
theorem holding_examples :
    holdingBreached 96 47 .other = true ∧ holdingBreached 96 48 .other = false ∧
    holdingBreached 240 59 .other = true ∧ holdingBreached 240 60 .other = false ∧
    holdingBreached 240 1 .reorganisation = false ∧ holdingBreached 240 1 (.stolen true) = false ∧
    holdingBreached 240 1 (.stolen false) = true := by decide +kernel

theorem holding_never_beyond_five_years (life held : Nat) (d : Disposal) (h : 60 ≤ held) :
    holdingBreached life held d = false := by
  simp [holdingBreached]; omega

/-- The two paragraphs differ in what is unconditional. -/
theorem breach_consequences_differ :
    art4602_11_consequence.accessoriesAlways = true ∧ art4602_11_consequence.rectifyingReturnAlways = false ∧
    art4500_21_1_consequence.accessoriesAlways = false ∧ art4500_21_1_consequence.rectifyingReturnAlways = true := by
  decide +kernel

/-! ### 7.9 Art. 45(21)-(23) -/

theorem imca_exemption :
    imcaExempt .romanianCreditInstitution false (FiscalYear.calendar 2026) = true ∧
    imcaExempt .romanianCreditInstitution false (FiscalYear.calendar 2027) = false ∧
    imcaExempt .other true ⟨2026, 7⟩ = true ∧
    imcaExempt .other true ⟨2027, 7⟩ = false ∧
    imcaExempt .other false (FiscalYear.calendar 2026) = false := by decide +kernel

theorem art402_references :
    art402Reference (FiscalYear.calendar 2025) (1803, 200) = (4602, 200) ∧
    art402Reference ⟨2025, 4⟩ (1803, 900) = (4602, 700) ∧
    art402Reference (FiscalYear.calendar 2024) (1803, 200) = (1803, 200) ∧
    art402Reference (FiscalYear.calendar 2026) (1803, 300) = (1803, 300) := by decide +kernel

/-- Art. 45(22): a member's result is its own, whoever else is in the group. -/
theorem group_member_individual {α β : Type} (f : α → β) (pre post : List α) (m : α) :
    (groupApply f (pre ++ m :: post))[pre.length]? = some (f m) := by
  simp [groupApply]

theorem ceiling_allocation : ceilingLeftAfterIaCosts art402CeilingEur 300000 = 700000 := by decide +kernel

/-! ### 7.10 Title X^1 -/

def villa : Building := ⟨true, true, 3000000 * 100, 1⟩

/-- 3,000,000 lei villa: 0.9% x 500,000 lei = 4,500 lei in 2026; 0.3% = 1,500 lei in 2025. -/
theorem villa_tax :
    buildingTaxScaled 2026 .individual true villa = .due (4500 * 100 * 10000) ∧
    buildingTaxScaled 2025 .individual true villa = .due (1500 * 100 * 10000) := by decide +kernel

/-- "depaseste": exactly 2,500,000 lei is not taxed; a legal person, a building bought after 31 December
    of the previous year, a non-residential or a foreign building are outside lit. a). -/
theorem building_scope :
    buildingTaxScaled 2026 .individual true { villa with taxableValueBani := residentialThresholdBani } = .notDue ∧
    buildingTaxScaled 2026 .individual true { villa with taxableValueBani := residentialThresholdBani + 1 } =
      .due 90 ∧
    buildingTaxScaled 2026 .legalPerson true villa = .notDue ∧
    buildingTaxScaled 2026 .individual false villa = .notDue ∧
    buildingTaxScaled 2026 .individual true { villa with residential := false } = .notDue ∧
    buildingTaxScaled 2026 .individual true { villa with inRomania := false } = .notDue := by decide +kernel

/-- Values are not added across buildings: two 2,000,000 lei flats owe nothing. -/
theorem buildings_not_aggregated :
    buildingTaxScaled 2026 .individual true ⟨true, true, 2000000 * 100, 1⟩ = .notDue := by decide +kernel

/-- Co-ownership: a co-owner of the villa is a taxpayer (the test uses the building's whole value, not
    the share); the statute does not say how the 4,500 lei are split. -/
theorem co_ownership :
    buildingTaxpayer .individual true { villa with owners := 2 } = true ∧
    buildingTaxScaled 2026 .individual true { villa with owners := 2 } = .due (4500 * 100 * 10000) ∧
    buildingTaxPerOwnerScaled 2026 .individual true { villa with owners := 2 } = .gap .coOwnerShareSplit ∧
    buildingTaxPerOwnerScaled 2026 .individual true villa = .due (4500 * 100 * 10000) := by decide +kernel

/-- The rate was tripled: for any building, the 2026 tax is three times the 2025 tax. -/
theorem building_tax_tripled (o : OwnerKind) (own : Bool) (b : Building) (v : Int)
    (h : buildingTaxScaled 2025 o own b = .due v) : buildingTaxScaled 2026 o own b = .due (3 * v) := by
  simp only [buildingTaxScaled, luxuryRateBp] at h ⊢
  simp at h ⊢
  split at h
  · simp at h; subst h; split
    · simp; omega
    · simp_all
  · simp at h

theorem building_at_or_below_threshold_not_due (y : Nat) (o : OwnerKind) (own : Bool) (b : Building)
    (h : b.taxableValueBani ≤ residentialThresholdBani) :
    ∀ v, buildingTaxScaled y o own b ≠ .due v := by
  intro v
  unfold buildingTaxScaled
  split
  · have : buildingTaxpayer o own b = false := by
      simp [buildingTaxpayer]; intros; omega
    simp [this]
  · simp
  · simp
  · simp

def sportsCar : Car := ⟨true, 500000 * 100, 2022⟩

/-- 500,000 lei car: 0.9% x 125,000 lei = 1,125 lei in 2026. Handed over in 2022 it is taxed 2024-2026
    ("fractiunea de ani ramasa") and no more from 2027; a legal person pays too. -/
theorem car_tax :
    carTaxScaled 2026 .individual sportsCar = .due (1125 * 100 * 10000) ∧
    carTaxScaled 2026 .legalPerson sportsCar = .due (1125 * 100 * 10000) ∧
    carTaxScaled 2025 .individual sportsCar = .due (375 * 100 * 10000) ∧
    carTaxScaled 2027 .individual sportsCar = .notDue ∧
    carTaxScaled 2026 .individual { sportsCar with acquisitionValueBani := carThresholdBani } = .notDue ∧
    carTaxScaled 2026 .individual { sportsCar with registeredInRomania := false } = .notDue := by decide +kernel

/-- A car handed over on 31 December 2026 owes the full 2026 tax (Art. 500^3(1)) and is taxed through 2030. -/
theorem car_handover_late_in_year :
    carTaxScaled 2026 .individual { sportsCar with handoverYear := 2026 } = .due (1125 * 100 * 10000) ∧
    carTaxScaled 2030 .individual { sportsCar with handoverYear := 2026 } = .due (1125 * 100 * 10000) ∧
    carTaxScaled 2031 .individual { sportsCar with handoverYear := 2026 } = .notDue := by decide +kernel

/-- The window is exactly five fiscal years, for every handover year 2024..2073. -/
theorem car_window_five_years :
    ∀ h : Fin 50, ((List.range 200).filter (fun i => carInWindow (2024 + h.val) (1950 + i))).length = 5 := by
  decide +kernel

theorem luxury_rates : luxuryRateBp 2023 = .outOfForce ∧ luxuryRateBp 2024 = .gap .luxuryRateBefore2025 ∧
    luxuryRateBp 2025 = .due 30 ∧ luxuryRateBp 2026 = .due 90 ∧ luxuryRateBp 2040 = .due 90 := by decide +kernel

theorem luxury_deadlines :
    buildingNoticeDeadline 2026 = ymd 2026 5 30 ∧ luxuryDeadline .building 2026 = ymd 2026 9 30 ∧
    luxuryDeadline .car 2026 = ymd 2026 12 31 ∧
    luxuryFilingAuthority .building = .centralAuthorityOfDomicile ∧
    luxuryFilingAuthority .car = .centralAuthorityOfDomicileOrSeat ∧ noticeElements.length = 5 := by
  decide +kernel

theorem administration :
    art4601_6 = ⟨.stateBudget, .anaf, (207, 2015)⟩ ∧ art4602_6 = art4601_6 ∧ art50003_4 = art4601_6 ∧
    art4601_5.issueTermDays = some (60, (290, 2024)) ∧ art4602_5.issueTermDays = none := by decide +kernel

end RoFiscal.BlindLaneDOpus
