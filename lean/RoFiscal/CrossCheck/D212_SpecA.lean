-- ABOUTME: Complete D212 Annual Engine for Title IV PFA + Dividends and Title V CAS/CASS (Legea 227/2015).
-- ABOUTME: Models 2025 vs 2026 rules, Bucket A/B isolation, Verdict trees, exact Rat math, and universal cliff theorems.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model

namespace RoFiscal.CrossCheck.D212_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` SHA-256 digests from `fiscal_code_official.json`)

Every statutory paragraph driving the 2026 D212 engine is pinned below with its exact
`desig_num` and 256-bit `Nat` SHA-256 digest of `normalize_v1(text)`.
-/

def d212_cites : List Cite := [
  { art := 2700,  para := 0,   textSha := 0x335deb72966eb874eaea272ce056087e8253f8dc7f1bb527fbbdb71402cb3a65 }, -- Art. 27 (repealed target of Art. 68(5) lit. n))
  { art := 6400,  para := 100, textSha := 0xc608a857bd46fcf2688c272affcbb390ca997a4db1c384f1414ff89e023b9bde }, -- Art. 64(1) 10% income tax rate
  { art := 6400,  para := 200, textSha := 0x76902e36c8cc8fb70e4754beb799b67fd6853a52b5165e8d5b022e9a5f055230 }, -- Art. 64(2) Titlul IV specific rate exceptions
  { art := 6600,  para := 0,   textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66 rounding to whole leu (<=50 bani down, >50 bani up)
  { art := 6800,  para := 100, textSha := 0x7dc12a92f9460237a78c5ad310c974c0e46b5ab84fb3f940976d2af27a59efb7 }, -- Art. 68(1) PFA sistem real net = gross - deductible
  { art := 6800,  para := 200, textSha := 0x37cf175c04f8defc315412a14c106b0325afc34526366121fa36b3359fdc87d0 }, -- Art. 68(2) PFA gross income scope
  { art := 6800,  para := 300, textSha := 0xaf9920c15d64416bd11151a612b343411b0fc5fafe7b00a4e5056fe1d79454fc }, -- Art. 68(3) PFA non-gross inflows
  { art := 6800,  para := 400, textSha := 0x86a58c18d746a45760fee1757b8aeb2be4001784cc3cf7902d6f11c82d95b4bd }, -- Art. 68(4) PFA general deductible expenses (incl. lit. j) business purpose)
  { art := 6800,  para := 500, textSha := 0x80e5c7594160c5b4c7c97c2eb8956e736fd7d63e8ec429e702a6662310ed99a3 }, -- Art. 68(5) PFA limited deductibles (incl. lit. n) -> repealed Art. 27(7) lit. b))
  { art := 6800,  para := 700, textSha := 0x8bb478632a1c7fb7c9fcc782644c629353cc5d2f5025549a4b204e68de44dc30 }, -- Art. 68(7) PFA non-deductible expenses
  { art := 9700,  para := 700, textSha := 0x39745e96e3b33f60b454af738886309d1ae3b85c45793378b911959f69fede4e }, -- Art. 97(7) 16% dividend final withholding tax (2026)
  { art := 11800, para := 200, textSha := 0x837e799f76f7442a2863782e30b40f33f7541dc8afda2efab43770ee4c4b811c }, -- Art. 118(2) PFA taxable income = net recalc - CAS - CASS (excl. Art. 174(6) diff)
  { art := 11800, para := 202, textSha := 0xfdfd7a4d52d88ac4b4fdf27bc776d4f8c701699a70e21894d5efda3cff1e2826 }, -- Art. 118(2^2) proportional CAS deductibility
  { art := 11800, para := 203, textSha := 0x2100b5ee7a3f1a1c5a823a45a8345e9788d5062fbf1cee2481ef193705845d38 }, -- Art. 118(2^3) proportional CASS deductibility (Art. 174(1) only)
  { art := 11800, para := 204, textSha := 0x65dcc74d304f8092bd3d431df4c1e27d898c306d7257e322db7cf010dba127af }, -- Art. 118(2^4) deductible CAS+CASS capped at net recalc (taxable >= 0)
  { art := 11800, para := 400, textSha := 0x16e472580d8449031fe07b2487cc9bf0595b874d86ba9fb84014671b09b234b0 }, -- Art. 118(4) prior fiscal loss carryforward (70% cap, 5 years)
  { art := 12200, para := 100, textSha := 0x29b8bd1cceab0130a6fdfab74769cf807cb75c03a7537e81f5a4b0e584984f76 }, -- Art. 122(1) D212 filing categories
  { art := 12200, para := 300, textSha := 0x031b5a1e77d43b2c754a4213b80c97709400a0453d26cf233bdc46b57c96eaf3 }, -- Art. 122(3) D212 May 25 filing deadline
  { art := 12300, para := 100, textSha := 0x36d4a0a1371e5aece21a2950781cf2d452cfc9892453330aa50c7bfe47d21568 }, -- Art. 123(1) 10% annual income tax on Art. 118 taxable income
  { art := 13501, para := 300, textSha := 0xebd4f9fb0b2ad0f7537f293e9fbf33300490463bc651f8ca399110f5593f7ee2 }, -- Art. 135^1(3) Jan 1 national minimum wage selector
  { art := 13800, para := 0,   textSha := 0xc50ccfa322b72cc2c1405ebc2183a0d0576db99919b34907025ebb5e59e4bf4b }, -- Art. 138 25% CAS rate (lit. a))
  { art := 14800, para := 100, textSha := 0x3ae2db3fd80b833396e5414a42913d79a87074352b55ce85f5438f1e5a59bb95 }, -- Art. 148(1) CAS mandatory threshold >= 12 MW
  { art := 14800, para := 200, textSha := 0x8cbf942f8f36837af0e689576763cb64e95d708594c990f837926853afda35ee }, -- Art. 148(2) CAS chosen base floor 12 MW / 24 MW
  { art := 14800, para := 300, textSha := 0x7e4f2e880837307edde8b618e9fc960d759da8986be92fc08d40747524beccb3 }, -- Art. 148(3) CAS income cumulation
  { art := 14800, para := 400, textSha := 0x5e30e03e1e5c4ea0663c4d713ea65e841e00e1bba549046746327b0f82b56cc7 }, -- Art. 148(4) CAS voluntary election below 12 MW
  { art := 15000, para := 100, textSha := 0x95c8087ffc644ce70b9a11f190cf6e2449eb1dca77a3a715008bc0345aa69cc8 }, -- Art. 150(1) CAS exemption for own system / pensioners
  { art := 15000, para := 200, textSha := 0x59fe03cb8b8cd4c5838622a7422211d5a23dbc27839a13cc2fe9e7a2eac8b16b }, -- Art. 150(2) CAS exemption on IP for salaried persons
  { art := 15100, para := 100, textSha := 0x88c7d7d8e71abbdfb17a13fb194b51b051c69720223bb7b4d59b32ec0ecf6e58 }, -- Art. 151(1) CAS calculation = 25% * Art. 148(2) base
  { art := 15100, para := 400, textSha := 0x632df09b5d9003f29ae7b67a9edf8763a2c0d8b262c614f1ff25e603c1a5cbb2 }, -- Art. 151(4) CAS non-refundability on voluntary / sub-12 MW payments
  { art := 15400, para := 100, textSha := 0x011ca1bab6135097e5bb1909cb978b21ea2867737313645280ca61d35042da94 }, -- Art. 154(1) CASS exempt categories (lit. a), b), e), f))
  { art := 15500, para := 100, textSha := 0x818186361731860f3dd7831392b5d6e80f0a7d967842c1dbdcd78856220a0028 }, -- Art. 155(1) CASS income categories b) vs c)-h)
  { art := 15600, para := 0,   textSha := 0xbbd241c913805fa045e475ec3165630e96a1ab8ad7df796c886ec8296ad097ca }, -- Art. 156 10% CASS rate
  { art := 17000, para := 100, textSha := 0xe3b770c1e730e0da164861bcdb4d5219fa628c8e88c34a6a635e88639a5b71ff }, -- Art. 170(1) Bucket A PFA CASS base capped at 72 MW (no Art. 118 loss)
  { art := 17000, para := 200, textSha := 0xde3b53c72f0d5ef532361a696e5d3511bbfd31ca04ea07fd697537fde531573b }, -- Art. 170(2) Bucket B c)-h) CASS >= 6 MW threshold
  { art := 17000, para := 300, textSha := 0x7c495d76e96e09f8373a0464535ac2b1665db9a37d2a060f2f323866fd0e6401 }, -- Art. 170(3) Bucket B c)-h) 6 / 12 / 24 MW bands
  { art := 17000, para := 400, textSha := 0x7311c48064ae1a68833fd2bed3da9d68eb7dc9a83e4a4c4a42da606f13e83ea2 }, -- Art. 170(4) Bucket B c)-h) cumulation (incl. lit. d) paid net dividends)
  { art := 17000, para := 500, textSha := 0xf250ffca9fe2b1bdd4269801409907868fd1720aa41d8b307dd3ad9c3e44509b }, -- Art. 170(5) Bucket B exclusion of Art. 93 & Art. 105 exempt income
  { art := 17400, para := 100, textSha := 0xe0f0a160f53bf6c9a8c56b57df7490f20a5fd0d10c9ed7185b6d4a669035be19 }, -- Art. 174(1) Bucket A PFA CASS = 10% * Art. 170(1) base
  { art := 17400, para := 200, textSha := 0x935462cf4a7a6c1cdf2baa3f241afcb9f5100df8fe0b3584f7310fe73033b4da }, -- Art. 174(2) Bucket A PFA loss or zero net -> 0 CASS
  { art := 17400, para := 600, textSha := 0x3d8d5a5ac5a16224d26a25f869533e465b108c82a8a53828e9dabad101ef6770 }, -- Art. 174(6) Bucket A PFA 6 MW minimum floor & top-up difference
  { art := 17400, para := 700, textSha := 0xc75dec8489ad28b489f8caa4736d51416786b9c278888374b7065a256eca4625 }, -- Art. 174(7) Bucket A floor exemptions: salary >= 6 MW, c)-h) >= 6 MW, pensions
  { art := 17400, para := 800, textSha := 0x263bb1cad307df3d334e3a0bd0deaf582e3748beef4dd581347ad1a8e00638d1 }, -- Art. 174(8) Bucket A floor exemptions: Art. 154(1) a,b,e,f & Art. 180 opt-in
  { art := 17400, para := 900, textSha := 0x55c8ac040978f6974d3d894c1f4d8bd512a2b3d9bdc6cfad89634e8dddc4e9eb }, -- Art. 174(9) Bucket A Art. 180 current-year opt-in credit
  { art := 17401, para := 100, textSha := 0xc591409863badec77d35fc7b40e5fe63029037a5aed89787a93bbb2cffcec8df }, -- Art. 174^1(1) Bucket B c)-h) CASS = 10% * Art. 170(3) base
  { art := 17401, para := 200, textSha := 0x07841bdc0c8133880be41e160aa82d95e66a91eb13d2d03400cfa0bbe8ed9166 }, -- Art. 174^1(2) Bucket B c)-h) D212 filing obligation
  { art := 17401, para := 600, textSha := 0x8b48e60e96f44d64e54664bcdc9ca9f3a2d01072b5a0463eb287a4283f108b9a }, -- Art. 174^1(6) Bucket B c)-h) settlement & withholding credit
  { art := 17401, para := 900, textSha := 0x4fb1b79d7c5111cd1fe4db7defc6111bd383b931ad39707a52340d095ffabc54 }  -- Art. 174^1(9) Bucket B c)-h) D212 filing exception when withholding matches band
]

/-- L1 statutory gap identifier: Art. 68(5) lit. n) cross-references repealed Art. 27(7) lit. b). -/
def refIdArt68_5_n_Art27_7_b : Nat := 680514

/-!
## 2. Statutory Version (`TaxYearRule`), Rates, and Minimum Wage Selector (`Art. 135^1(3)`)
-/

/-- Statutory regime version: 2025 (10% dividends, 60 MW PFA CASS cap) vs 2026 (16% dividends, 72 MW PFA CASS cap). -/
inductive TaxYearRule where
  | y2025
  | y2026
deriving DecidableEq, Repr

/-- Art. 97(7) final dividend withholding rate: 10% in 2025 vs 16% in 2026. -/
def dividendTaxRate : TaxYearRule → Rate
  | .y2025 => { num := 10, den := 100, den_pos := by omega }
  | .y2026 => { num := 16, den := 100, den_pos := by omega }

/-- Art. 170(1) Bucket A PFA annual CASS cap multiplier: 60 MW in 2025 vs 72 MW in 2026. -/
def pfaCassCapMultiplier : TaxYearRule → Nat
  | .y2025 => 60
  | .y2026 => 72

/-- Art. 64(1) & Art. 123(1): 10% personal income tax rate. -/
def pfaIncomeTaxRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 138 lit. a): 25% CAS (pension contribution) rate. -/
def casRate : Rate := { num := 25, den := 100, den_pos := by omega }

/-- Art. 156: 10% CASS (health contribution) rate. -/
def cassRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 118(4): 70% annual cap on carried-forward prior fiscal losses. -/
def lossCarryforwardCapRate : Rate := { num := 70, den := 100, den_pos := by omega }

/-- Exact rational application of a statutory rate to an exact rational base (in bani). -/
def applyRateRat (r : Rate) (baseExactBani : Rat) : Rat :=
  baseExactBani * r.toRat

/-- Exact nonnegative clamp `max(0, q)` on core Lean `Rat`. -/
def ratMaxZero (q : Rat) : Rat :=
  if q ≤ 0 then 0 else q

/-- Exact minimum of two `Rat` values. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Minimum wage schedule for an income year (Jan 1 value + optional mid-year hike). -/
structure MinimumWageSchedule where
  jan1Bani : Nat
  midYearBani : Option Nat := none
deriving DecidableEq, Repr

/-- Art. 135^1(3): For Art. 148, 151, 170, 174, and 174^1, ALWAYS select the gross national
    minimum wage in force on January 1 of the income year, ignoring mid-year changes. -/
def statutoryMinimumWageBani (s : MinimumWageSchedule) : Nat :=
  s.jan1Bani

/-- Reference Jan 1 minimum wage schedule: 4,050 RON = 405,000 bani. -/
def minimumWage4050 : MinimumWageSchedule :=
  { jan1Bani := 405000, midYearBani := none }

/-!
## 3. Input Facts (`PfaYearFacts` for Bucket A, `GroupCHFacts` for Bucket B)
-/

/-- An expense whose business-purpose nexus under Art. 68(4) lit. j) is open-textured / disputed. -/
structure DisputedExpense where
  expenseId : Nat
  amountBani : Nat
deriving DecidableEq, Repr

/-- Personal exemption flags waiving the Art. 174(6) 6 MW PFA CASS minimum floor, per Art. 174(7)-(8).
    Note: Art. 174(7) lit. b) (owing Bucket B CASS >= 6 MW) is computed dynamically from Bucket B. -/
structure PfaFloorExemptions where
  salaryAtLeast6MinimumWage : Bool := false         -- Art. 174(7) lit. a)
  pensionIncome : Bool := false            -- Art. 174(7) lit. c)
  studentUnder26 : Bool := false           -- Art. 174(8) lit. a) -> Art. 154(1) lit. a)
  childProtectionUnder26 : Bool := false   -- Art. 174(8) lit. a) -> Art. 154(1) lit. b)
  disabledPerson : Bool := false           -- Art. 174(8) lit. a) -> Art. 154(1) lit. e)
  oncologyPatient : Bool := false          -- Art. 174(8) lit. a) -> Art. 154(1) lit. f)
  optedArt180PriorYear : Bool := false     -- Art. 174(8) lit. b)
deriving DecidableEq, Repr

def PfaFloorExemptions.isPersonallyExempt (e : PfaFloorExemptions) : Bool :=
  e.salaryAtLeast6MinimumWage || e.pensionIncome || e.studentUnder26 ||
  e.childProtectionUnder26 || e.disabledPerson || e.oncologyPatient ||
  e.optedArt180PriorYear

/-- Bucket A (Art. 155(1) lit. b) + Art. 68 sistem real) annual facts for a PFA taxpayer. -/
structure PfaYearFacts where
  grossRevenueBani : Nat
  deductibleExpensesBani : Nat
  priorLossCarryforwardBani : Nat := 0
  disputedExpense : Option DisputedExpense := none
  fxLoanInterestBani : Option Nat := none
  floorExemptions : PfaFloorExemptions := {}
  casExemptOwnSystemOrPensioner : Bool := false
  voluntaryCasElection : Bool := false
  chosenCasBaseBani : Option Nat := none
deriving DecidableEq, Repr

/-- Bucket B (Art. 155(1) lit. c)-h) + Art. 97(7) dividends) annual facts.
    Strictly isolated from Bucket A PFA revenues/expenses. -/
structure GroupCHFacts where
  ipNetBani : Nat := 0                          -- Art. 170(4) lit. a) net IP income
  associationsNetBani : Nat := 0                -- Art. 170(4) lit. b) net distributed association income
  rentsNetBani : Nat := 0                       -- Art. 170(4) lit. c) net rental income
  dividendsPaidGrossBani : Nat := 0             -- Art. 97(7) + Art. 170(4) lit. d) gross dividends paid (distributed >= 2018)
  dividendsPaidNetDirectBani : Nat := 0         -- Art. 170(4) lit. d) already-netted paid dividends (optional direct input)
  dividendsDistributedUnpaidGrossBani : Nat := 0 -- Art. 97(7) distributed & unpaid at Dec 31 (taxed, excluded from CASS!)
  dividendPaymentStatusKnown : Bool := true     -- Missing payment status blocks when gross dividends > 0
  otherInvestmentsNetBani : Nat := 0            -- Art. 170(4) lit. d) paid net interest & investment gains
  agricultureNetBani : Nat := 0                 -- Art. 170(4) lit. e) net/norm agriculture, forestry, pisciculture
  otherSourcesBani : Nat := 0                   -- Art. 170(4) lit. f) other sources (Art. 114-116)
  exemptArt93_105Bani : Nat := 0                -- Art. 170(5) Art. 93 & Art. 105 non-taxable income (EXCLUDED!)
  cassWithheldBani : Nat := 0                   -- Art. 174^1(6) CASS already withheld at source
deriving DecidableEq, Repr

/-!
## 4. Structured Outputs (`PfaBucketResult`, `GroupCHBucketResult`, `D212AnnualResult`)
-/

/-- Computed Bucket A (PFA sistem real + CAS + Bucket A CASS + 10% income tax) annual output. -/
structure PfaBucketResult where
  netIncomeBani : Int                   -- Art. 68(1): gross - deductible (signed: negative = fiscal loss)
  netRecalculatedExactBani : Rat             -- Art. 118(2)(a) & (4): after 70%-capped prior loss carryforward
  casBaseBani : Nat                     -- Art. 148(1)-(4): 0, >= 12 MW, or >= 24 MW
  casExactBani : Rat                    -- Art. 138(a), Art. 151(1): 25% * casBaseBani
  cassBaseArt170_1Bani : Nat            -- Art. 170(1): 0 if net <= 0, else min(net, cap * mw)
  cassBaseEffectiveBani : Nat           -- Art. 170(1) + Art. 174(2),(6)-(8): effective base incl. 6 MW floor
  cassArt174_1ExactBani : Rat           -- Art. 174(1): 10% * cassBaseArt170_1Bani (deductible under Art. 118(2)(b))
  cassFloorDiffArt174_6ExactBani : Rat  -- Art. 174(6): top-up difference to 6 MW (NON-deductible per Art. 118(2)(b)!)
  cassTotalExactBani : Rat              -- Total Bucket A CASS owed = cassArt174_1 + cassFloorDiffArt174_6
  deductibleCasExactBani : Rat          -- Art. 118(2)(b): deductible CAS
  deductibleCassExactBani : Rat         -- Art. 118(2)(b) & (2^3): deductible CASS (= cassArt174_1ExactBani)
  taxableIncomeExactBani : Rat          -- Art. 118(2)(b) & (2^4): max(0, netRecalculated - deductibleCas - deductibleCass)
  incomeTaxExactBani : Rat              -- Art. 64(1), Art. 123(1): 10% * taxableIncomeExactBani
  incomeTaxRoundedBani : Bani           -- Whole-leu rounded tax (Art. 66 half-down vs standard half-up)
deriving DecidableEq, Repr

/-- Computed Bucket B (c)-h) CASS + Art. 97(7) dividends + Art. 174^1(6) settlement) annual output. -/
structure GroupCHBucketResult where
  dividendWithholdingPaidExactBani : Rat    -- Art. 97(7): 10% (2025) vs 16% (2026) on paid gross dividends
  dividendWithholdingUnpaidExactBani : Rat  -- Art. 97(7): final tax on distributed-unpaid gross dividends (due Jan 25)
  dividendNetPaidExactBani : Rat            -- Art. 170(4)(d): paid dividends diminished by withholding tax
  cumulatedIncomeExactBani : Rat            -- Art. 170(4) cumulated c)-h) income (excludes Art. 170(5) & unpaid dividends)
  cassBaseBani : Nat                        -- Art. 170(2)-(3): 0, 6 MW, 12 MW, or 24 MW
  cassAnnualExactBani : Rat                 -- Art. 156, Art. 174^1(1): 10% * cassBaseBani
  cassWithheldBani : Nat                    -- Art. 174^1(6) credit for CASS withheld at source
  cassSettlementBalanceExactBani : Rat      -- Art. 174^1(6) signed balance: annualCASS - withheld (< 0 = refund/credit)
deriving DecidableEq, Repr

/-- Full D212 annual calculation combining isolated Bucket A (PFA) and Bucket B (c)-h) + dividends). -/
structure D212AnnualResult where
  rule : TaxYearRule
  minimumWageBani : Nat
  bucketA : PfaBucketResult
  bucketB : GroupCHBucketResult
  totalD212OwedExactBani : Rat              -- CAS + PFA CASS + PFA income tax + Bucket B settlement balance
  totalAllTaxesAndContribExactBani : Rat    -- Total annual burden incl. source-withheld dividend tax & withheld CASS
deriving DecidableEq, Repr

/-!
## 5. Core Statutory Calculation Functions
-/

/-- Art. 148(1)-(4) & Art. 150(1): PFA annual CAS base (in bani). -/
def computeCasBase (minimumWage : Nat) (netIncomeBani : Int) (casExempt : Bool)
    (voluntary : Bool) (chosen : Option Nat) : Nat :=
  if casExempt then 0
  else
    let ch := chosen.getD 0
    if netIncomeBani ≥ (24 * minimumWage : Int) then max ch (24 * minimumWage)
    else if netIncomeBani ≥ (12 * minimumWage : Int) then max ch (12 * minimumWage)
    else if voluntary then max ch (12 * minimumWage)
    else 0

/-- Art. 170(1) & Art. 174(2): Bucket A PFA CASS base before the Art. 174(6) 6 MW floor.
    Zero on fiscal loss or zero net income; capped at 60 MW (2025) or 72 MW (2026).
    Ignores Art. 118 prior fiscal losses per Art. 170(1) last sentence. -/
def computePfaCassBaseArt170_1 (rule : TaxYearRule) (minimumWage : Nat) (netIncomeBani : Int) : Nat :=
  if netIncomeBani ≤ 0 then 0
  else min netIncomeBani.toNat (pfaCassCapMultiplier rule * minimumWage)

/-- Art. 170(1) + Art. 174(2), (6)-(8): Effective Bucket A PFA CASS base including 6 MW minimum floor.
    Loss or zero net income yields 0 (Art. 174(2)); positive net < 6 MW is raised to 6 MW unless exempt. -/
def computePfaCassBaseEffective (rule : TaxYearRule) (minimumWage : Nat) (netIncomeBani : Int)
    (floorExempt : Bool) : Nat :=
  if netIncomeBani ≤ 0 then 0
  else
    let base1 := computePfaCassBaseArt170_1 rule minimumWage netIncomeBani
    if base1 < 6 * minimumWage && !floorExempt then 6 * minimumWage else base1

/-- Art. 170(2)-(3): Bucket B (c)-h)) banded CASS base: 0, 6 MW, 12 MW, or 24 MW. -/
def computeGroupCHCassBase (minimumWage : Nat) (cumulExactBani : Rat) : Nat :=
  if cumulExactBani < ((6 * minimumWage : Nat) : Rat) then 0
  else if cumulExactBani < ((12 * minimumWage : Nat) : Rat) then 6 * minimumWage
  else if cumulExactBani < ((24 * minimumWage : Nat) : Rat) then 12 * minimumWage
  else 24 * minimumWage

/-- Art. 118(2)(a) & (4): PFA recalculated net income after 70%-capped prior fiscal loss carryforward. -/
def computePfaNetRecalculated (netIncomeBani : Int) (priorLossBani : Nat) : Rat :=
  if netIncomeBani ≤ 0 then (netIncomeBani : Rat)
  else
    let netR : Rat := (netIncomeBani : Rat)
    let capLoss : Rat := applyRateRat lossCarryforwardCapRate netR
    let usedLoss : Rat := ratMin (priorLossBani : Rat) capLoss
    netR - usedLoss

/-- Pure Bucket B evaluator (Art. 97(7), Art. 156, Art. 170(2)-(5), Art. 174^1).
    Takes NO `PfaYearFacts` argument — strict Bucket B isolation by construction. -/
def evalBucketB (rule : TaxYearRule) (minimumWage : Nat) (ch : GroupCHFacts) : GroupCHBucketResult :=
  let divRate := dividendTaxRate rule
  let divTaxPaid : Rat := divRate.exactBani (ch.dividendsPaidGrossBani : Int)
  let divTaxUnpaid : Rat := divRate.exactBani (ch.dividendsDistributedUnpaidGrossBani : Int)
  let divNetPaid : Rat :=
    ((ch.dividendsPaidGrossBani : Int) : Rat) - divTaxPaid + ((ch.dividendsPaidNetDirectBani : Int) : Rat)
  -- Art. 170(4): cumulate lit. a)-f); explicitly excludes Art. 170(5) (`exemptArt93_105Bani`)
  -- and unpaid distributed dividends (`dividendsDistributedUnpaidGrossBani`).
  let cumul : Rat :=
    ((ch.ipNetBani : Int) : Rat) +
    ((ch.associationsNetBani : Int) : Rat) +
    ((ch.rentsNetBani : Int) : Rat) +
    divNetPaid +
    ((ch.otherInvestmentsNetBani : Int) : Rat) +
    ((ch.agricultureNetBani : Int) : Rat) +
    ((ch.otherSourcesBani : Int) : Rat)
  let cassBase := computeGroupCHCassBase minimumWage cumul
  let cassAnnual : Rat := cassRate.exactBani (cassBase : Int)
  let balance : Rat := cassAnnual - ((ch.cassWithheldBani : Int) : Rat)
  { dividendWithholdingPaidExactBani := divTaxPaid
    dividendWithholdingUnpaidExactBani := divTaxUnpaid
    dividendNetPaidExactBani := divNetPaid
    cumulatedIncomeExactBani := cumul
    cassBaseBani := cassBase
    cassAnnualExactBani := cassAnnual
    cassWithheldBani := ch.cassWithheldBani
    cassSettlementBalanceExactBani := balance }

/-- Pure Bucket A evaluator for a resolved disputed-expense deduction and rounding policy.
    `groupCHWaivesFloor` captures ONLY the Art. 174(7) lit. b) floor-difference waiver (never mixes bases). -/
def evalBucketAWithRounding (rule : TaxYearRule) (minimumWage : Nat) (pfa : PfaYearFacts)
    (extraDeductibleBani : Nat) (groupCHWaivesFloor : Bool) (useArt66HalfDown : Bool) :
    PfaBucketResult :=
  let totalDed : Nat := pfa.deductibleExpensesBani + extraDeductibleBani
  let netBani : Int := (pfa.grossRevenueBani : Int) - (totalDed : Int)
  let netRecalc : Rat := computePfaNetRecalculated netBani pfa.priorLossCarryforwardBani
  let casBase := computeCasBase minimumWage netBani pfa.casExemptOwnSystemOrPensioner
                   pfa.voluntaryCasElection pfa.chosenCasBaseBani
  let casExact : Rat := casRate.exactBani (casBase : Int)
  let floorExempt : Bool := pfa.floorExemptions.isPersonallyExempt || groupCHWaivesFloor
  let cassBase1 := computePfaCassBaseArt170_1 rule minimumWage netBani
  let cassBaseEff := computePfaCassBaseEffective rule minimumWage netBani floorExempt
  let cass174_1 : Rat := cassRate.exactBani (cassBase1 : Int)
  let cassTotal : Rat := cassRate.exactBani (cassBaseEff : Int)
  let cassFloorDiff : Rat := cassTotal - cass174_1
  -- Art. 118(2)(b): deduct CAS and Art. 174(1) CASS, EXCLUDING the Art. 174(6) floor top-up difference.
  -- Art. 118(2^4): deductions cannot exceed recalculated net income -> taxable = max(0, netRecalc - CAS - CASS_174_1).
  let dedCas : Rat := casExact
  let dedCass : Rat := cass174_1
  let taxable : Rat := ratMaxZero (netRecalc - dedCas - dedCass)
  let taxExact : Rat := applyRateRat pfaIncomeTaxRate taxable
  let taxRounded : Bani :=
    if useArt66HalfDown then roundArt66HalfDownRat taxExact else roundHalfUpRat taxExact
  { netIncomeBani := netBani
    netRecalculatedExactBani := netRecalc
    casBaseBani := casBase
    casExactBani := casExact
    cassBaseArt170_1Bani := cassBase1
    cassBaseEffectiveBani := cassBaseEff
    cassArt174_1ExactBani := cass174_1
    cassFloorDiffArt174_6ExactBani := cassFloorDiff
    cassTotalExactBani := cassTotal
    deductibleCasExactBani := dedCas
    deductibleCassExactBani := dedCass
    taxableIncomeExactBani := taxable
    incomeTaxExactBani := taxExact
    incomeTaxRoundedBani := taxRounded }

/-- Assemble a `D212AnnualResult` from already-evaluated Bucket A and Bucket B records. -/
def assembleD212 (rule : TaxYearRule) (minimumWage : Nat) (a : PfaBucketResult) (b : GroupCHBucketResult) :
    D212AnnualResult :=
  let d212Owed : Rat :=
    a.casExactBani + a.cassTotalExactBani + a.incomeTaxExactBani + b.cassSettlementBalanceExactBani
  let totalAll : Rat :=
    d212Owed + b.dividendWithholdingPaidExactBani + b.dividendWithholdingUnpaidExactBani +
    ((b.cassWithheldBani : Int) : Rat)
  { rule := rule
    minimumWageBani := minimumWage
    bucketA := a
    bucketB := b
    totalD212OwedExactBani := d212Owed
    totalAllTaxesAndContribExactBani := totalAll }

/-- Build the leaf Verdict for a fixed disputed-expense deduction, asking `.roundingScopeArt66`
    if and only if `incomeTaxExactBani` lands on an exact 50.00-ban tie (collapsing otherwise). -/
def evalD212Leaf (rule : TaxYearRule) (minimumWage : Nat) (pfa : PfaYearFacts) (b : GroupCHBucketResult)
    (extraDeductibleBani : Nat) : Verdict D212AnnualResult :=
  let groupCHWaivesFloor : Bool := decide (0 < b.cassBaseBani ∧ 6 * minimumWage ≤ b.cassBaseBani)
  let resArt66 := assembleD212 rule minimumWage
    (evalBucketAWithRounding rule minimumWage pfa extraDeductibleBani groupCHWaivesFloor true) b
  let resHalfUp := assembleD212 rule minimumWage
    (evalBucketAWithRounding rule minimumWage pfa extraDeductibleBani groupCHWaivesFloor false) b
  Verdict.collapse (.ask .roundingScopeArt66 (.value resArt66) (.value resHalfUp))

/-- Master D212 Annual Engine returning a `Verdict D212AnnualResult`:
    1. Blocks with `.unresolvedRef` on positive non-bank FX loan interest (Art. 68(5)(n) -> repealed Art. 27(7)(b)).
    2. Blocks with `.missing [.dividendPaidStatus]` if gross dividends > 0 and payment status is unknown.
    3. Branches with `.ask (.businessPurpose id)` on disputed Art. 68(4)(j) business-purpose expenses.
    4. Branches with `.ask .roundingScopeArt66` on exact 50.00-ban ties in PFA 10% income tax, collapsing otherwise. -/
def evalD212 (rule : TaxYearRule) (minimumWageSched : MinimumWageSchedule) (pfa : PfaYearFacts)
    (ch : GroupCHFacts) : Verdict D212AnnualResult :=
  match pfa.fxLoanInterestBani with
  | some amt =>
      if amt > 0 then .blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b)
      else
        if !ch.dividendPaymentStatusKnown &&
           (ch.dividendsPaidGrossBani > 0 || ch.dividendsDistributedUnpaidGrossBani > 0) then
          .blocked (.missing [.dividendPaidStatus])
        else
          let mw := statutoryMinimumWageBani minimumWageSched
          let b := evalBucketB rule mw ch
          match pfa.disputedExpense with
          | none => evalD212Leaf rule mw pfa b 0
          | some disp =>
              Verdict.collapse (.ask (.businessPurpose disp.expenseId)
                (evalD212Leaf rule mw pfa b disp.amountBani)
                (evalD212Leaf rule mw pfa b 0))
  | none =>
      if !ch.dividendPaymentStatusKnown &&
         (ch.dividendsPaidGrossBani > 0 || ch.dividendsDistributedUnpaidGrossBani > 0) then
        .blocked (.missing [.dividendPaidStatus])
      else
        let mw := statutoryMinimumWageBani minimumWageSched
        let b := evalBucketB rule mw ch
        match pfa.disputedExpense with
        | none => evalD212Leaf rule mw pfa b 0
        | some disp =>
            Verdict.collapse (.ask (.businessPurpose disp.expenseId)
              (evalD212Leaf rule mw pfa b disp.amountBani)
              (evalD212Leaf rule mw pfa b 0))

/-!
## 6. Core Invariant & Statutory Theorems (Zero `sorry`, Zero `native_decide`)
-/

/-! ### 6.1 Art. 135^1(3) Jan 1 Minimum Wage Selector Invariance -/

/-- Art. 135^1(3): Mid-year minimum wage increases NEVER alter D212 thresholds or liabilities. -/
theorem art135_1_3_ignores_midyear_minimum_wage (rule : TaxYearRule) (jan1 : Nat)
    (mid1 mid2 : Option Nat) (pfa : PfaYearFacts) (ch : GroupCHFacts) :
    evalD212 rule { jan1Bani := jan1, midYearBani := mid1 } pfa ch =
    evalD212 rule { jan1Bani := jan1, midYearBani := mid2 } pfa ch := by
  rfl

/-! ### 6.2 CAS & CASS Deductibility Reduces PFA Taxable Base (`Art. 118(2)(b) & (2^4)`) -/

private theorem natCast_rat_mul (a b : Nat) :
    ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, ← Rat.intCast_natCast]
  rw [Int.natCast_mul, Rat.intCast_mul]

private theorem natCast_rat_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  rw [← Rat.intCast_natCast]
  have hi : (0 : Int) < (n : Int) := by omega
  exact Rat.intCast_lt_intCast.mpr hi

private theorem natCast_rat_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
  have hi : (a : Int) < (b : Int) := by omega
  exact Rat.intCast_lt_intCast.mpr hi

private theorem rate_exactBani_nonneg (r : Rate) (n : Nat) :
    0 ≤ r.exactBani (n : Int) := by
  rw [Rate.exactBani, Rate.toRat, Rat.intCast_natCast, Rat.div_def]
  have hd_pos : (0 : Rat) < (r.den : Rat) := natCast_rat_pos r.den_pos
  have hd_ne : (r.den : Rat) ≠ 0 := by grind
  have hinv : (0 : Rat) ≤ (r.den : Rat)⁻¹ := by
    by_cases h : (0 : Rat) ≤ (r.den : Rat)⁻¹
    · exact h
    · have h1 : (r.den : Rat) * (r.den : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (r.den : Rat) hd_ne
      have h2 : (0 : Rat) ≤ (r.den : Rat) * (-(r.den : Rat)⁻¹) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hinv)

/-- Art. 118(2^4): PFA taxable income is always nonnegative (`>= 0`). -/
theorem pfa_taxable_nonneg (rule : TaxYearRule) (mw : Nat) (pfa : PfaYearFacts)
    (extraDed : Nat) (gWaive useArt66 : Bool) :
    0 ≤ (evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66).taxableIncomeExactBani := by
  simp only [evalBucketAWithRounding, ratMaxZero]
  grind

/-- Art. 118(2)(b): Deducting CAS and Art. 174(1) CASS never increases PFA taxable income above `max(0, netRecalc)`. -/
theorem cas_cass_deductibility_reduces_taxable_base (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (gWaive useArt66 : Bool) :
    let res := evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66
    res.taxableIncomeExactBani ≤ ratMaxZero res.netRecalculatedExactBani := by
  simp only [evalBucketAWithRounding, ratMaxZero]
  have hcas : 0 ≤ casRate.exactBani ((computeCasBase mw
      ((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int))
      pfa.casExemptOwnSystemOrPensioner pfa.voluntaryCasElection pfa.chosenCasBaseBani : Nat) : Int) :=
    rate_exactBani_nonneg casRate _
  have hcass : 0 ≤ cassRate.exactBani ((computePfaCassBaseArt170_1 rule mw
      ((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)) : Nat) : Int) :=
    rate_exactBani_nonneg cassRate _
  grind

/-- Whenever recalculated PFA net income is positive and deductible CAS + CASS > 0,
    CAS/CASS deductibility STRICTLY reduces PFA taxable income below `netRecalculatedExactBani`. -/
theorem cas_cass_deductibility_strictly_reduces_taxable (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (gWaive useArt66 : Bool)
    (hnet : 0 < (evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66).netRecalculatedExactBani)
    (hded : 0 < (evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66).deductibleCasExactBani +
                (evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66).deductibleCassExactBani) :
    (evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66).taxableIncomeExactBani <
    (evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66).netRecalculatedExactBani := by
  simp only [evalBucketAWithRounding, ratMaxZero] at hnet hded ⊢
  grind

/-- Above the 6 MW floor (or when floor-exempt, or at loss/zero net), the Art. 174(6) floor top-up is 0
    and the ENTIRE Bucket A CASS is deductible under Art. 118(2)(b). -/
theorem pfa_deductibleCass_eq_total_above_floor_or_exempt (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (gWaive useArt66 : Bool)
    (h : ((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≤ 0) ∨
         ((6 * mw : Int) ≤ (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)) ∨
         (pfa.floorExemptions.isPersonallyExempt || gWaive) = true) :
    let res := evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66
    res.cassFloorDiffArt174_6ExactBani = 0 ∧
    res.deductibleCassExactBani = res.cassTotalExactBani := by
  simp only [evalBucketAWithRounding, computePfaCassBaseEffective, computePfaCassBaseArt170_1]
  have hcap : 6 * mw ≤ pfaCassCapMultiplier rule * mw := by
    cases rule <;> simp [pfaCassCapMultiplier] <;> omega
  rcases h with hle | hge | hex
  · simp only [hle, ↓reduceIte]; grind
  · by_cases hpos : (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≤ 0
    · simp only [hpos, ↓reduceIte]; grind
    · have hmin : ¬(min (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat)
                      (pfaCassCapMultiplier rule * mw) < 6 * mw) := by omega
      simp only [hpos, ↓reduceIte, hmin]
      grind
  · simp only [hex, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> grind

/-- Art. 118(2)(b) statutory nuance: when `0 < net < 6 MW` and not floor-exempt, the Art. 174(6)
    floor top-up difference is strictly positive and EXCLUDED from PFA taxable-income deduction. -/
theorem art174_6_floor_diff_excluded_from_deduction (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (gWaive useArt66 : Bool)
    (hpos : 0 < (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int))
    (hlt : (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) < (6 * mw : Int))
    (hnoex : (pfa.floorExemptions.isPersonallyExempt || gWaive) = false) :
    let res := evalBucketAWithRounding rule mw pfa extraDed gWaive useArt66
    0 < res.cassFloorDiffArt174_6ExactBani ∧
    res.deductibleCassExactBani = res.cassArt174_1ExactBani ∧
    res.deductibleCassExactBani < res.cassTotalExactBani := by
  simp only [evalBucketAWithRounding, computePfaCassBaseEffective, computePfaCassBaseArt170_1,
             hnoex, Bool.not_false, Bool.and_true, cassRate, Rate.exactBani, Rate.toRat]
  have hle : ¬((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≤ 0) := by omega
  have hcap : 6 * mw ≤ pfaCassCapMultiplier rule * mw := by
    cases rule <;> simp [pfaCassCapMultiplier] <;> omega
  have hmin : min (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat)
                  (pfaCassCapMultiplier rule * mw) =
              ((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat := by omega
  have hlt_nat : ((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat < 6 * mw := by omega
  have hlt_rat : (((((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat) : Int) : Rat) <
                 (((6 * mw : Nat) : Int) : Rat) := by
    rw [Rat.intCast_natCast, Rat.intCast_natCast]
    exact natCast_rat_lt hlt_nat
  simp only [hle, ↓reduceIte, hmin, hlt_nat]
  refine ⟨by grind, trivial, by grind⟩

/-! ### 6.3 Bucket A vs Bucket B Isolation (`Art. 170(1)` vs `Art. 170(2)-(5)`) -/

/-- Bucket B (`c)-h)`) is unconditionally isolated from Bucket A (`PFA`):
    `evalBucketB` does not depend on PFA facts, and its output inside `evalD212Leaf` is identical for any `pfa1`, `pfa2`. -/
theorem bucketB_isolated_from_pfa (rule : TaxYearRule) (mw : Nat)
    (pfa1 pfa2 : PfaYearFacts) (ch : GroupCHFacts) :
    let b := evalBucketB rule mw ch
    (assembleD212 rule mw (evalBucketAWithRounding rule mw pfa1 0 false true) b).bucketB =
    (assembleD212 rule mw (evalBucketAWithRounding rule mw pfa2 0 false true) b).bucketB := by
  rfl

/-- Unconditional Bucket A core isolation: Bucket A net income, CAS, Art. 170(1) CASS base,
    deductible CASS, taxable income, and 10% PFA income tax are ALWAYS independent of `GroupCHFacts`
    (even when Art. 174(7)(b) waives the non-deductible Art. 174(6) floor top-up!). -/
theorem bucketA_core_isolated_from_groupCH (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (gWaive1 gWaive2 useArt66 : Bool) :
    let a1 := evalBucketAWithRounding rule mw pfa extraDed gWaive1 useArt66
    let a2 := evalBucketAWithRounding rule mw pfa extraDed gWaive2 useArt66
    a1.netIncomeBani = a2.netIncomeBani ∧
    a1.casBaseBani = a2.casBaseBani ∧
    a1.casExactBani = a2.casExactBani ∧
    a1.cassBaseArt170_1Bani = a2.cassBaseArt170_1Bani ∧
    a1.deductibleCassExactBani = a2.deductibleCassExactBani ∧
    a1.taxableIncomeExactBani = a2.taxableIncomeExactBani ∧
    a1.incomeTaxExactBani = a2.incomeTaxExactBani ∧
    a1.incomeTaxRoundedBani = a2.incomeTaxRoundedBani := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Full Bucket A isolation from Bucket B (`c)-h)`) whenever PFA net income is `>= 6 MW`, `<= 0`,
    or covered by a personal Art. 174(7)(a),(c) / 174(8) floor exemption: the ENTIRE `PfaBucketResult`
    (including `cassTotalExactBani`) is invariant to arbitrary changes in `GroupCHFacts`! -/
theorem bucketA_full_isolated_from_groupCH_when_above_floor_or_exempt (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (gWaive1 gWaive2 useArt66 : Bool)
    (h : ((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≤ 0) ∨
         ((6 * mw : Int) ≤ (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)) ∨
         pfa.floorExemptions.isPersonallyExempt = true) :
    evalBucketAWithRounding rule mw pfa extraDed gWaive1 useArt66 =
    evalBucketAWithRounding rule mw pfa extraDed gWaive2 useArt66 := by
  have hcap : 6 * mw ≤ pfaCassCapMultiplier rule * mw := by
    cases rule <;> simp [pfaCassCapMultiplier] <;> omega
  simp only [evalBucketAWithRounding, computePfaCassBaseEffective, computePfaCassBaseArt170_1]
  rcases h with hle | hge | hex
  · simp only [hle, ↓reduceIte]
  · by_cases hpos : (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≤ 0
    · simp only [hpos, ↓reduceIte]
    · have hmin : ¬(min (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat)
                      (pfaCassCapMultiplier rule * mw) < 6 * mw) := by omega
      have hcond : ∀ g : Bool,
          (decide (min (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat)
                     (pfaCassCapMultiplier rule * mw) < 6 * mw) &&
           !(pfa.floorExemptions.isPersonallyExempt || g)) = false := by
        intro g; simp only [decide_eq_false hmin, Bool.false_and]
      simp only [hpos, ↓reduceIte, hcond, Bool.false_eq_true]
  · simp only [hex, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Art. 174(7) lit. b) statutory bridge: when `0 < PFA net < 6 MW` and no personal exemption holds,
    owing Bucket B CASS (`>= 6 MW`) waives the Art. 174(6) PFA floor top-up difference (`cassFloorDiff = 0`),
    reducing PFA CASS from `10% * 6 MW` to `10% * net`, while leaving PFA taxable income unchanged! -/
theorem art174_7_b_groupCH_waives_pfa_floor_topup (rule : TaxYearRule) (mw : Nat)
    (pfa : PfaYearFacts) (extraDed : Nat) (useArt66 : Bool)
    (hpos : 0 < (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int))
    (hlt : (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) < (6 * mw : Int))
    (hnoex : pfa.floorExemptions.isPersonallyExempt = false) :
    let aWithout := evalBucketAWithRounding rule mw pfa extraDed false useArt66
    let aWith := evalBucketAWithRounding rule mw pfa extraDed true useArt66
    aWith.cassFloorDiffArt174_6ExactBani = 0 ∧
    aWith.cassTotalExactBani < aWithout.cassTotalExactBani ∧
    aWith.taxableIncomeExactBani = aWithout.taxableIncomeExactBani := by
  have h1 := art174_6_floor_diff_excluded_from_deduction rule mw pfa extraDed false useArt66 hpos hlt (by simp [hnoex])
  have h2 := pfa_deductibleCass_eq_total_above_floor_or_exempt rule mw pfa extraDed true useArt66 (Or.inr (Or.inr (by simp)))
  have h3 := bucketA_core_isolated_from_groupCH rule mw pfa extraDed true false useArt66
  refine ⟨h2.1, ?_, h3.2.2.2.2.2.1⟩
  have hded_eq : (evalBucketAWithRounding rule mw pfa extraDed true useArt66).deductibleCassExactBani =
                 (evalBucketAWithRounding rule mw pfa extraDed false useArt66).deductibleCassExactBani :=
    h3.2.2.2.2.1
  grind

/-- Art. 170(5): Non-taxable Art. 93 and Art. 105 income is STRICTLY excluded from Bucket B CASS. -/
theorem art170_5_exempt_income_excluded (rule : TaxYearRule) (mw : Nat)
    (ch : GroupCHFacts) (ex1 ex2 : Nat) :
    evalBucketB rule mw { ch with exemptArt93_105Bani := ex1 } =
    evalBucketB rule mw { ch with exemptArt93_105Bani := ex2 } := by
  rfl

/-- Art. 170(4) lit. d): Distributed-but-unpaid dividends incur Art. 97(7) withholding tax,
    but NEVER enter Bucket B CASS cumulation or CASS settlement balance. -/
theorem art170_4_d_unpaid_dividends_excluded_from_cass (rule : TaxYearRule) (mw : Nat)
    (ch : GroupCHFacts) (u1 u2 : Nat) :
    let b1 := evalBucketB rule mw { ch with dividendsDistributedUnpaidGrossBani := u1 }
    let b2 := evalBucketB rule mw { ch with dividendsDistributedUnpaidGrossBani := u2 }
    b1.cumulatedIncomeExactBani = b2.cumulatedIncomeExactBani ∧
    b1.cassBaseBani = b2.cassBaseBani ∧
    b1.cassAnnualExactBani = b2.cassAnnualExactBani ∧
    b1.cassSettlementBalanceExactBani = b2.cassSettlementBalanceExactBani := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 6.4 Universal Cliff Theorems (Polymorphic Over Any Positive `mw : Nat`) -/

/-- Universal 12 MW CAS cliff (`Art. 148(1)-(2)`, `Art. 138(a)`):
    For any `mw > 0`, crossing from `12 * mw - 1` to `12 * mw` (1 single ban!) jumps CAS from `0` to `3 * mw`. -/
theorem cas_cliff_12MinimumWage (mw : Nat) (hmw : 0 < mw) :
    computeCasBase mw ((12 * mw : Int) - 1) false false none = 0 ∧
    casRate.exactBani (computeCasBase mw ((12 * mw : Int) - 1) false false none : Int) = 0 ∧
    computeCasBase mw (12 * mw : Int) false false none = 12 * mw ∧
    casRate.exactBani (computeCasBase mw (12 * mw : Int) false false none : Int) = ((3 * mw : Nat) : Rat) := by
  simp only [computeCasBase, Option.getD, casRate, Rate.exactBani, Rate.toRat, Bool.false_eq_true, ↓reduceIte]
  have h1 : ¬((12 * mw : Int) - 1 ≥ (24 * mw : Int)) := by omega
  have h2 : ¬((12 * mw : Int) - 1 ≥ (12 * mw : Int)) := by omega
  have h3 : ¬((12 * mw : Int) ≥ (24 * mw : Int)) := by omega
  have h4 : (12 * mw : Int) ≥ (12 * mw : Int) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, Nat.zero_max, Rat.intCast_natCast, natCast_rat_mul]
  refine ⟨trivial, by grind, trivial, by grind⟩

/-- Universal 24 MW CAS cliff (`Art. 148(2)(b)`, `Art. 138(a)`):
    For any `mw > 0`, crossing from `24 * mw - 1` to `24 * mw` (1 single ban!) jumps CAS from `3 * mw` to `6 * mw`. -/
theorem cas_cliff_24MinimumWage (mw : Nat) (hmw : 0 < mw) :
    computeCasBase mw ((24 * mw : Int) - 1) false false none = 12 * mw ∧
    casRate.exactBani (computeCasBase mw ((24 * mw : Int) - 1) false false none : Int) = ((3 * mw : Nat) : Rat) ∧
    computeCasBase mw (24 * mw : Int) false false none = 24 * mw ∧
    casRate.exactBani (computeCasBase mw (24 * mw : Int) false false none : Int) = ((6 * mw : Nat) : Rat) := by
  simp only [computeCasBase, Option.getD, casRate, Rate.exactBani, Rate.toRat, Bool.false_eq_true, ↓reduceIte]
  have h1 : ¬((24 * mw : Int) - 1 ≥ (24 * mw : Int)) := by omega
  have h2 : (24 * mw : Int) - 1 ≥ (12 * mw : Int) := by omega
  have h3 : (24 * mw : Int) ≥ (24 * mw : Int) := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.zero_max, Rat.intCast_natCast, natCast_rat_mul]
  refine ⟨trivial, by grind, trivial, by grind⟩

/-- Art. 148(4) voluntary CAS opt-in: below 12 MW, electing voluntary CAS sets base to `max chosen (12 * mw)`. -/
theorem cas_voluntary_below_12MinimumWage (mw : Nat) (net : Int) (chosen : Option Nat)
    (hlt : net < (12 * mw : Int)) :
    computeCasBase mw net false true chosen = max (chosen.getD 0) (12 * mw) := by
  simp only [computeCasBase, Bool.false_eq_true, ↓reduceIte]
  have h1 : ¬(net ≥ (24 * mw : Int)) := by omega
  have h2 : ¬(net ≥ (12 * mw : Int)) := by omega
  simp only [h1, h2, ↓reduceIte]

/-- Art. 174(2) vs Art. 174(6) zero-to-one-ban PFA CASS cliff:
    For any `mw > 0` and non-exempt PFA, `net = 0` owes `0` CASS, whereas `net = 1` (one ban!) owes `6/10 * mw`. -/
theorem pfa_cass_zero_to_one_ban_cliff (rule : TaxYearRule) (mw : Nat) (hmw : 0 < mw) :
    computePfaCassBaseEffective rule mw 0 false = 0 ∧
    cassRate.exactBani (computePfaCassBaseEffective rule mw 0 false : Int) = 0 ∧
    computePfaCassBaseEffective rule mw 1 false = 6 * mw ∧
    cassRate.exactBani (computePfaCassBaseEffective rule mw 1 false : Int) = ((mw : Int) : Rat) * ((6 : Rat) / 10) := by
  simp only [computePfaCassBaseEffective, computePfaCassBaseArt170_1, cassRate, Rate.exactBani, Rate.toRat]
  have hcap : 1 ≤ pfaCassCapMultiplier rule * mw := by
    cases rule <;> simp [pfaCassCapMultiplier] <;> omega
  have hmin : min (1 : Nat) (pfaCassCapMultiplier rule * mw) = 1 := by omega
  have hlt : 1 < 6 * mw := by omega
  have h0le : (0 : Int) ≤ 0 := by omega
  have h1notle : ¬((1 : Int) ≤ 0) := by omega
  have h1toNat : (1 : Int).toNat = 1 := rfl
  simp only [h0le, h1notle, h1toNat, hmin, decide_eq_true hlt, Bool.not_false, Bool.and_true, ↓reduceIte]
  simp only [Rat.intCast_natCast, natCast_rat_mul]
  refine ⟨trivial, by grind, trivial, by grind⟩

/-- Art. 170(1): Bucket A PFA CASS base is universally capped at `60 MW` (2025) / `72 MW` (2026). -/
theorem pfa_cass_capped (rule : TaxYearRule) (mw : Nat) (net : Int) :
    computePfaCassBaseArt170_1 rule mw net ≤ pfaCassCapMultiplier rule * mw := by
  simp only [computePfaCassBaseArt170_1]
  split <;> omega

/-- Universal 6 MW Bucket B CASS cliff (`Art. 170(2)-(3)`):
    For any `mw > 0`, `6 * mw - 1` yields base `0` (CASS `0`), while `6 * mw` yields base `6 * mw` (CASS `6/10 * mw`). -/
theorem groupCH_cass_cliff_6MinimumWage (mw : Nat) (hmw : 0 < mw) :
    computeGroupCHCassBase mw (((6 * mw : Nat) : Rat) - 1) = 0 ∧
    cassRate.exactBani (computeGroupCHCassBase mw (((6 * mw : Nat) : Rat) - 1) : Int) = 0 ∧
    computeGroupCHCassBase mw ((6 * mw : Nat) : Rat) = 6 * mw ∧
    cassRate.exactBani (computeGroupCHCassBase mw ((6 * mw : Nat) : Rat) : Int) =
      ((mw : Int) : Rat) * ((6 : Rat) / 10) := by
  simp only [computeGroupCHCassBase, cassRate, Rate.exactBani, Rate.toRat]
  have h1 : ((6 * mw : Nat) : Rat) - 1 < ((6 * mw : Nat) : Rat) := by grind
  have h2 : ¬(((6 * mw : Nat) : Rat) < ((6 * mw : Nat) : Rat)) := by grind
  have h3 : ((6 * mw : Nat) : Rat) < ((12 * mw : Nat) : Rat) := natCast_rat_lt (by omega)
  simp only [h1, h2, h3, ↓reduceIte]
  simp only [Rat.intCast_natCast, natCast_rat_mul]
  refine ⟨trivial, by grind, trivial, by grind⟩

/-- Universal 12 MW Bucket B CASS cliff (`Art. 170(3)(a)-(b)`):
    For any `mw > 0`, `12 * mw - 1` yields base `6 * mw` (`6/10 * mw`), while `12 * mw` yields base `12 * mw` (`12/10 * mw`). -/
theorem groupCH_cass_cliff_12MinimumWage (mw : Nat) (hmw : 0 < mw) :
    computeGroupCHCassBase mw (((12 * mw : Nat) : Rat) - 1) = 6 * mw ∧
    cassRate.exactBani (computeGroupCHCassBase mw (((12 * mw : Nat) : Rat) - 1) : Int) =
      ((mw : Int) : Rat) * ((6 : Rat) / 10) ∧
    computeGroupCHCassBase mw ((12 * mw : Nat) : Rat) = 12 * mw ∧
    cassRate.exactBani (computeGroupCHCassBase mw ((12 * mw : Nat) : Rat) : Int) =
      ((mw : Int) : Rat) * ((12 : Rat) / 10) := by
  simp only [computeGroupCHCassBase, cassRate, Rate.exactBani, Rate.toRat]
  have hmwR : (1 : Rat) ≤ (mw : Rat) := by
    have : (1 : Nat) ≤ mw := by omega
    exact Rat.natCast_le_natCast.mpr this
  have h1 : ¬(((12 * mw : Nat) : Rat) - 1 < ((6 * mw : Nat) : Rat)) := by
    rw [natCast_rat_mul, natCast_rat_mul]; grind
  have h2 : ((12 * mw : Nat) : Rat) - 1 < ((12 * mw : Nat) : Rat) := by grind
  have h3 : ¬(((12 * mw : Nat) : Rat) < ((6 * mw : Nat) : Rat)) := by
    have : ((6 * mw : Nat) : Rat) < ((12 * mw : Nat) : Rat) := natCast_rat_lt (by omega)
    grind
  have h4 : ¬(((12 * mw : Nat) : Rat) < ((12 * mw : Nat) : Rat)) := by grind
  have h5 : ((12 * mw : Nat) : Rat) < ((24 * mw : Nat) : Rat) := natCast_rat_lt (by omega)
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  simp only [Rat.intCast_natCast, natCast_rat_mul]
  refine ⟨trivial, by grind, trivial, by grind⟩

/-- Universal 24 MW Bucket B CASS cliff (`Art. 170(3)(b)-(c)`):
    For any `mw > 0`, `24 * mw - 1` yields base `12 * mw` (`12/10 * mw`), while `24 * mw` yields base `24 * mw` (`24/10 * mw`). -/
theorem groupCH_cass_cliff_24MinimumWage (mw : Nat) (hmw : 0 < mw) :
    computeGroupCHCassBase mw (((24 * mw : Nat) : Rat) - 1) = 12 * mw ∧
    cassRate.exactBani (computeGroupCHCassBase mw (((24 * mw : Nat) : Rat) - 1) : Int) =
      ((mw : Int) : Rat) * ((12 : Rat) / 10) ∧
    computeGroupCHCassBase mw ((24 * mw : Nat) : Rat) = 24 * mw ∧
    cassRate.exactBani (computeGroupCHCassBase mw ((24 * mw : Nat) : Rat) : Int) =
      ((mw : Int) : Rat) * ((24 : Rat) / 10) := by
  simp only [computeGroupCHCassBase, cassRate, Rate.exactBani, Rate.toRat]
  have hmwR : (1 : Rat) ≤ (mw : Rat) := by
    have : (1 : Nat) ≤ mw := by omega
    exact Rat.natCast_le_natCast.mpr this
  have h1 : ¬(((24 * mw : Nat) : Rat) - 1 < ((6 * mw : Nat) : Rat)) := by
    rw [natCast_rat_mul, natCast_rat_mul]; grind
  have h2 : ¬(((24 * mw : Nat) : Rat) - 1 < ((12 * mw : Nat) : Rat)) := by
    rw [natCast_rat_mul, natCast_rat_mul]; grind
  have h3 : ((24 * mw : Nat) : Rat) - 1 < ((24 * mw : Nat) : Rat) := by grind
  have h4 : ¬(((24 * mw : Nat) : Rat) < ((6 * mw : Nat) : Rat)) := by
    have : ((6 * mw : Nat) : Rat) < ((24 * mw : Nat) : Rat) := natCast_rat_lt (by omega)
    grind
  have h5 : ¬(((24 * mw : Nat) : Rat) < ((12 * mw : Nat) : Rat)) := by
    have : ((12 * mw : Nat) : Rat) < ((24 * mw : Nat) : Rat) := natCast_rat_lt (by omega)
    grind
  have h6 : ¬(((24 * mw : Nat) : Rat) < ((24 * mw : Nat) : Rat)) := by grind
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  simp only [Rat.intCast_natCast, natCast_rat_mul]
  refine ⟨trivial, by grind, trivial, by grind⟩

/-- Art. 174^1(6) signed settlement balance: over-withholding at source produces a strictly negative
    settlement balance (credit / refund owed to the taxpayer). -/
theorem groupCH_settlement_overwithheld_negative (rule : TaxYearRule) (mw : Nat) (ch : GroupCHFacts)
    (h : (evalBucketB rule mw ch).cassAnnualExactBani < ((ch.cassWithheldBani : Int) : Rat)) :
    (evalBucketB rule mw ch).cassSettlementBalanceExactBani < 0 := by
  simp only [evalBucketB] at h ⊢
  grind

/-! ### 6.5 2025 vs 2026 Amendment-Impact Delta Theorems (Identical Taxpayer Facts!) -/

/-- 2025 vs 2026 Dividend Tax Delta (`Art. 97(7)` + `Art. 170(4)(d)`):
    On identical paid gross dividends `D_gross`, switching 2025 -> 2026 raises dividend withholding tax
    by EXACTLY `+6% * D_gross` and correspondingly reduces net paid dividends entering CASS by `-6% * D_gross`. -/
theorem delta_2026_vs_2025_dividend_withholding (mw : Nat) (ch : GroupCHFacts) :
    let b25 := evalBucketB .y2025 mw ch
    let b26 := evalBucketB .y2026 mw ch
    b26.dividendWithholdingPaidExactBani - b25.dividendWithholdingPaidExactBani =
      ((ch.dividendsPaidGrossBani : Int) : Rat) * ((6 : Rat) / 100) ∧
    b25.dividendNetPaidExactBani - b26.dividendNetPaidExactBani =
      ((ch.dividendsPaidGrossBani : Int) : Rat) * ((6 : Rat) / 100) := by
  simp only [evalBucketB, dividendTaxRate, Rate.exactBani, Rate.toRat]
  constructor <;> grind

/-- 2025 vs 2026 PFA 60 MW -> 72 MW CASS Cap Amendment Delta (`Art. 170(1)` + `Art. 118(2)(b)` + `Art. 123(1)`):
    For ANY `mw > 0` and ANY high-earning PFA with `net >= 72 * mw`, `priorLoss = 0`, and default CAS base:
    1. PFA CASS increases by EXACTLY `+1.2 * mw` (`10% * (72 - 60) * mw`).
    2. Because PFA CASS is deductible against 10% income tax (`Art. 118(2)(b)`), PFA income tax DECREASES by `-0.12 * mw`!
    3. Therefore the NET combined PFA fiscal burden hike is EXACTLY `+1.08 * mw` (90% of the CASS hike)! -/
theorem delta_2026_vs_2025_pfa_cap_above_72MinimumWage (mw : Nat) (hmw : 0 < mw) (pfa : PfaYearFacts)
    (extraDed : Nat) (gWaive useArt66 : Bool)
    (hnet : (72 * mw : Int) ≤ (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int))
    (hloss : pfa.priorLossCarryforwardBani = 0)
    (hchosen : pfa.chosenCasBaseBani = none) :
    let a25 := evalBucketAWithRounding .y2025 mw pfa extraDed gWaive useArt66
    let a26 := evalBucketAWithRounding .y2026 mw pfa extraDed gWaive useArt66
    a26.cassTotalExactBani - a25.cassTotalExactBani = ((mw : Int) : Rat) * ((12 : Rat) / 10) ∧
    a26.incomeTaxExactBani - a25.incomeTaxExactBani = -(((mw : Int) : Rat) * ((12 : Rat) / 100)) ∧
    (a26.cassTotalExactBani + a26.incomeTaxExactBani) -
    (a25.cassTotalExactBani + a25.incomeTaxExactBani) = ((mw : Int) : Rat) * ((108 : Rat) / 100) := by
  have hmwR : (0 : Rat) < (mw : Rat) := natCast_rat_pos hmw
  have hnetR : (72 : Rat) * (mw : Rat) ≤
      (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)) : Rat) := by
    have h1 := Rat.intCast_le_intCast.mpr hnet
    have h2 : (((72 * mw : Int)) : Rat) = (72 : Rat) * (mw : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_natCast]
      rfl
    grind
  simp only [evalBucketAWithRounding, computePfaNetRecalculated, computePfaCassBaseEffective,
             computePfaCassBaseArt170_1, computeCasBase, pfaCassCapMultiplier, hloss, hchosen,
             Option.getD, ratMaxZero, ratMin, applyRateRat, pfaIncomeTaxRate, casRate, cassRate,
             lossCarryforwardCapRate, Rate.exactBani, Rate.toRat]
  have hnotle : ¬((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≤ 0) := by omega
  have hmin60 : min (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat)
                    (60 * mw) = 60 * mw := by omega
  have hmin72 : min (((pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int)).toNat)
                    (72 * mw) = 72 * mw := by omega
  have h60ge6 : ¬(60 * mw < 6 * mw) := by omega
  have h72ge6 : ¬(72 * mw < 6 * mw) := by omega
  have hge24 : (pfa.grossRevenueBani : Int) - ((pfa.deductibleExpensesBani + extraDed : Nat) : Int) ≥ (24 * mw : Int) := by omega
  simp only [hnotle, ↓reduceIte, hmin60, hmin72, h60ge6, h72ge6,
             hge24, Nat.zero_max, Rat.intCast_natCast, natCast_rat_mul]
  cases pfa.casExemptOwnSystemOrPensioner <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by grind, by grind, by grind⟩

/-- Combined 2025 vs 2026 Amendment Impact Theorem (PFA 72 MW cap + 16% Dividend Tax):
    On identical taxpayer facts where PFA `net >= 72 * mw` (no prior loss, default CAS) and Bucket B
    stays in the same CASS band (`b25.cassBaseBani = b26.cassBaseBani`, e.g., net dividends still >= 24 MW
    or < 6 MW), the EXACT total annual fiscal burden increase is `1.08 * mw + 0.06 * D_paid + 0.06 * D_unpaid`! -/
theorem delta_2026_vs_2025_combined_pfa_and_dividends (mw : Nat) (hmw : 0 < mw)
    (pfa : PfaYearFacts) (ch : GroupCHFacts) (useArt66 : Bool)
    (hnet : (72 * mw : Int) ≤ (pfa.grossRevenueBani : Int) - (pfa.deductibleExpensesBani : Int))
    (hloss : pfa.priorLossCarryforwardBani = 0)
    (hchosen : pfa.chosenCasBaseBani = none)
    (hsameBand : (evalBucketB .y2025 mw ch).cassBaseBani = (evalBucketB .y2026 mw ch).cassBaseBani) :
    let b25 := evalBucketB .y2025 mw ch
    let b26 := evalBucketB .y2026 mw ch
    let r25 := assembleD212 .y2025 mw (evalBucketAWithRounding .y2025 mw pfa 0 false useArt66) b25
    let r26 := assembleD212 .y2026 mw (evalBucketAWithRounding .y2026 mw pfa 0 false useArt66) b26
    r26.totalAllTaxesAndContribExactBani - r25.totalAllTaxesAndContribExactBani =
      ((mw : Int) : Rat) * ((108 : Rat) / 100) +
      ((ch.dividendsPaidGrossBani : Int) : Rat) * ((6 : Rat) / 100) +
      ((ch.dividendsDistributedUnpaidGrossBani : Int) : Rat) * ((6 : Rat) / 100) := by
  have hpfa := delta_2026_vs_2025_pfa_cap_above_72MinimumWage mw hmw pfa 0 false useArt66 (by simpa using hnet) hloss hchosen
  have hcas_eq : (evalBucketAWithRounding .y2026 mw pfa 0 false useArt66).casExactBani =
                 (evalBucketAWithRounding .y2025 mw pfa 0 false useArt66).casExactBani := rfl
  have hdiv_paid : (evalBucketB .y2026 mw ch).dividendWithholdingPaidExactBani -
                   (evalBucketB .y2025 mw ch).dividendWithholdingPaidExactBani =
                   ((ch.dividendsPaidGrossBani : Int) : Rat) * ((6 : Rat) / 100) :=
    (delta_2026_vs_2025_dividend_withholding mw ch).1
  have hdiv_unpaid : (evalBucketB .y2026 mw ch).dividendWithholdingUnpaidExactBani -
                     (evalBucketB .y2025 mw ch).dividendWithholdingUnpaidExactBani =
                     ((ch.dividendsDistributedUnpaidGrossBani : Int) : Rat) * ((6 : Rat) / 100) := by
    simp only [evalBucketB, dividendTaxRate, Rate.exactBani, Rate.toRat]
    grind
  have hcassB_eq : (evalBucketB .y2026 mw ch).cassAnnualExactBani =
                   (evalBucketB .y2025 mw ch).cassAnnualExactBani := by
    simp only [evalBucketB] at hsameBand ⊢
    rw [hsameBand]
  have hbal_eq : (evalBucketB .y2026 mw ch).cassSettlementBalanceExactBani =
                 (evalBucketB .y2025 mw ch).cassSettlementBalanceExactBani := by
    simp only [evalBucketB] at hcassB_eq ⊢
    grind
  simp only [assembleD212, evalBucketB] at hbal_eq hdiv_paid hdiv_unpaid ⊢
  grind

/-- Concrete counter-intuitive 2025 -> 2026 dividend band-drop witness:
    At `mw = 4,050 RON`, gross paid dividends of `110,000 RON` yield net `99,000 RON >= 24 MW (97,200)` in 2025
    (24 MW CASS = `9,720 RON`), but net `92,400 RON < 24 MW` in 2026 (12 MW CASS = `4,860 RON`)!
    Dividend tax rises `+6,600 RON` while Bucket B CASS drops `-4,860 RON` -> net delta `+1,740 RON`! -/
theorem delta_2026_vs_2025_dividend_band_drop_witness :
    let ch : GroupCHFacts := { dividendsPaidGrossBani := 11000000 }
    let b25 := evalBucketB .y2025 405000 ch
    let b26 := evalBucketB .y2026 405000 ch
    b25.cassBaseBani = 9720000 ∧
    b26.cassBaseBani = 4860000 ∧
    (b26.dividendWithholdingPaidExactBani + b26.cassAnnualExactBani) -
    (b25.dividendWithholdingPaidExactBani + b25.cassAnnualExactBani) = 174000 := by
  decide +kernel

/-! ### 6.6 Verdict Tree, L1 Statutory Gap, Disputed Expense, & Art. 66 50-Ban Tie Theorems -/

/-- L1 statutory gap: positive non-bank FX loan interest (`Art. 68(5) lit. n)` -> repealed `Art. 27(7) lit. b)`)
    ALWAYS produces `Verdict.blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b)`. -/
theorem fx_loan_interest_blocks_l1_gap (rule : TaxYearRule) (mwSched : MinimumWageSchedule)
    (pfa : PfaYearFacts) (ch : GroupCHFacts) (amt : Nat) (hamt : amt > 0) :
    evalD212 rule mwSched { pfa with fxLoanInterestBani := some amt } ch =
    .blocked (.unresolvedRef refIdArt68_5_n_Art27_7_b) := by
  simp only [evalD212, hamt, ↓reduceIte]

/-- Missing dividend payment status (`Art. 170(4)(d)` requires PAID dividends) blocks evaluation
    whenever positive gross dividends exist and no L1 FX loan gap short-circuits first. -/
theorem unknown_dividend_payment_blocks (rule : TaxYearRule) (mwSched : MinimumWageSchedule)
    (pfa : PfaYearFacts) (ch : GroupCHFacts)
    (hnofx : pfa.fxLoanInterestBani = none)
    (hdiv : ch.dividendsPaidGrossBani > 0) :
    evalD212 rule mwSched pfa { ch with dividendPaymentStatusKnown := false } =
    .blocked (.missing [.dividendPaidStatus]) := by
  simp [evalD212, hnofx, hdiv]

/-- Art. 66 exact 50.00-ban tie witness:
    PFA net = `40,050 RON` (`< 12 MW`, `>= 6 MW` at `mw = 4,050 RON`), CAS = `0`, CASS = `4,005 RON`,
    taxable = `36,045 RON`, exact 10% income tax = `3,604.50 RON` (`360,450 bani`).
    `evalD212` MUST emit `Verdict.ask .roundingScopeArt66` with `3,604 RON` (Art. 66 half-down) vs `3,605 RON` (half-up)! -/
theorem exact_50_ban_tie_asks_art66_rounding :
    (let pfa : PfaYearFacts := { grossRevenueBani := 4005000, deductibleExpensesBani := 0 }
     let ch : GroupCHFacts := {}
     match evalD212 .y2026 minimumWage4050 pfa ch with
     | .ask .roundingScopeArt66 (.value rDown) (.value rUp) =>
         decide (rDown.bucketA.incomeTaxExactBani = 360450 ∧
                 rDown.bucketA.incomeTaxRoundedBani = 360400 ∧
                 rUp.bucketA.incomeTaxRoundedBani = 360500)
     | _ => false) = true := by
  decide +kernel

/-- Non-tie collapse witness: when PFA 10% income tax is NOT an exact 50.00-ban tie (e.g., `net = 50,000 RON`),
    `Verdict.collapse` removes `.roundingScopeArt66` and returns an unconditional `.value` with zero open questions. -/
theorem non_tie_collapses_art66_question :
    (let pfa : PfaYearFacts := { grossRevenueBani := 5000000, deductibleExpensesBani := 0 }
     let ch : GroupCHFacts := {}
     match evalD212 .y2026 minimumWage4050 pfa ch with
     | .value r =>
         decide (r.bucketA.casExactBani = 1215000 ∧
                 r.bucketA.cassTotalExactBani = 500000 ∧
                 r.bucketA.taxableIncomeExactBani = 3285000 ∧
                 r.bucketA.incomeTaxExactBani = 328500 ∧
                 r.bucketA.incomeTaxRoundedBani = 328500)
     | _ => false) = true := by
  decide +kernel

/-- Disputed business-purpose expense witness (`Art. 68(4) lit. j)`):
    A disputed `10,000 RON` expense emits `Verdict.ask (.businessPurpose 7)` with distinct `yes` vs `no` verdicts. -/
theorem disputed_expense_asks_business_purpose :
    (let pfa : PfaYearFacts :=
       { grossRevenueBani := 6000000
         deductibleExpensesBani := 0
         disputedExpense := some { expenseId := 7, amountBani := 1000000 } }
     let ch : GroupCHFacts := {}
     match evalD212 .y2026 minimumWage4050 pfa ch with
     | .ask (.businessPurpose 7) (.value rYes) (.value rNo) =>
         decide (rYes.bucketA.netIncomeBani = 5000000 ∧
                 rNo.bucketA.netIncomeBani = 6000000 ∧
                 rYes.bucketA.incomeTaxRoundedBani < rNo.bucketA.incomeTaxRoundedBani)
     | _ => false) = true := by
  decide +kernel

end RoFiscal.CrossCheck.D212_SpecA
