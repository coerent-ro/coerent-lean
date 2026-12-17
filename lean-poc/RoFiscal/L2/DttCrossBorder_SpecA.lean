-- ABOUTME: Blind Formalizer SpecA for Lane H — Complete 90-treaty Romanian bilateral DTT registry and EU Reg. 883/2004 + 987/2009 A1 coordination.
-- ABOUTME: Encodes all 90 ANAF bilateral treaties verbatim from batch_c_dtt.json, effective WHT with MLI PPT and suspension fallback, and RO CAS/CASS/CAM linkage.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.BatchC.Provenance
import RoFiscal.L2.TitleVI_Gold
import RoFiscal.L2.Payroll_Gold

namespace RoFiscal.L2.DttCrossBorder_SpecA

open RoFiscal.Core
open RoFiscal.BatchC.Provenance

/-!
## 1. Provenance Pins, Basis-Point Helpers, and Typed Missing-Evidence Keys

All 90 bilateral double-taxation treaties (`88` active + `2` suspended `BY`/`RU`) and all
EU Regulation (EC) No 883/2004 (`CELEX:02004R0883-20261101`) & Implementing Regulation (EC)
No 987/2009 (`CELEX:02009R0987-20261101`) rules are grounded in the SHA-256 digests pinned
in `RoFiscal.BatchC.Provenance` and verbatim article digests below.

Zero fact-asserting struct defaults are permitted anywhere in this module: every structure
field is explicit, and every unverified legal gate blocks via `Verdict.blocked (.missing ...)`
or emits `Verdict.ask`.
-/

/-- Verbatim EUR-Lex `2026-11-01` consolidated article text SHA-256 pins (`Reg. 883/2004` & `Reg. 987/2009`). -/
def eu883Art11TextSha256 : Nat := 0x5750b1437055d99309de7c95db35d718d85961c6f1b4b983c320ca61dfc66ea7
def eu883Art12TextSha256 : Nat := 0x33e762e18e39b6a7e6cecb24c6165cf1114d05e27cb9d436b1c8fab8b28611da
def eu883Art13TextSha256 : Nat := 0x18e0a5a3c8d411a6eecbbd8a9b509e069a0739c9c3d9d4cd79cc2bde27c1e89f
def eu883Art16TextSha256 : Nat := 0xbae26ad71197342bd19cc27bbdb559c955dd73b19d5ebbb4b6920fe5f10a3fae
def eu987Art14TextSha256 : Nat := 0x556372cb0b72835307eaf9dc897e74a3754edf710845e2d5bde98e3a5d394b93

/-- Verbatim OMAE suspension order SHA-256 digests and effective suspension dates (`RU`, `BY`). -/
def ruSuspensionDay : Day := ymd 2024 10 14
def bySuspensionDay : Day := ymd 2024 11 12
def ruOmae2009Sha256 : Nat := 0xb878951354bb751d8d39235ef0b3f899f78e4277c6c2a823eddab73402297532
def byOmae2412Sha256 : Nat := 0xad56fc50979c051fdeee7c04ddf7b96fc107f3650ea99238eb5c9273d4d9520a

/-- Exact basis-point rate constants (`100 bps = 1%`, `10000 bps = 100%`). -/
def bps0    : Nat := 0
def bps800  : Nat := 800    -- 8% (2024 dividends)
def bps1000 : Nat := 1000   -- 10% (2025 dividends; Art. 224(4)(c^1) EU/DTT individual)
def bps1600 : Nat := 1600   -- 16% (2026 dividends; Art. 224(4)(d) standard WHT)
def bps5000 : Nat := 5000   -- 50% (Art. 224(4)(c) non-EOI artificial anti-haven)

/-- Lossless conversion from basis points (`Nat`) to exact Core Lean `Rat` (`bps / 10000`). -/
def bpsToRat (bps : Nat) : Rat :=
  (bps : Rat) / 10000

/-- Monotonicity of `bpsToRat`: `a ≤ b → bpsToRat a ≤ bpsToRat b`. -/
theorem bpsToRat_le_of_le {a b : Nat} (h : a ≤ b) : bpsToRat a ≤ bpsToRat b := by
  unfold bpsToRat
  rw [Rat.div_def, Rat.div_def]
  have hinv : (0 : Rat) ≤ (10000 : Rat)⁻¹ := by decide +kernel
  have hab : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h
  exact Rat.mul_le_mul_of_nonneg_right hab hinv

/-- Monadic bind on `Verdict` (preserving `.ask` trees and short-circuiting `.blocked`). -/
def bindVerdict {α β : Type} (v : Verdict α) (next : α → Verdict β) : Verdict β :=
  match v with
  | .value x => next x
  | .blocked b => .blocked b
  | .ask q y n => .ask q (bindVerdict y next) (bindVerdict n next)

/-- Statutory EU Regulation 883/2004 & Implementing Regulation 987/2009 (`2026-11-01`) thresholds. -/
def euPostingMaxMonths           : Nat := 24    -- Reg. 883/2004 Art. 12(1)-(3)
def euPriorAffiliationMinMonths  : Nat := 3     -- Reg. 987/2009 Art. 14(1), (3) (M7)
def euCoolingOffMinMonths        : Nat := 2     -- Reg. 987/2009 Art. 14(1a) (M7)
def euSubstantialMinBps          : Nat := 2500  -- Reg. 987/2009 Art. 14(8): >= 25%
def euMarginalLtBps              : Nat := 500   -- Reg. 987/2009 Art. 14(5b): < 5% disregarded
def euArt13MaxValidityMonths     : Nat := 24    -- Reg. 987/2009 Art. 14(10) (M7)
def euArt13ProjectionMonths      : Nat := 12    -- Reg. 987/2009 Art. 14(10) (M7)

/-- Typed `FactKey`s for missing-evidence blockers in DTT and EU 883/2004 evaluation. -/
def fkMliPptAssessment           : FactKey := .transitionalAct 5202207  -- OECD MLI Art. 7(1) / Legea 5/2022
def fkBeneficialOwnership        : FactKey := .historicalText 230 102   -- DTT Arts. 10/11/12 beneficial owner
def fkArt16Agreement             : FactKey := .transitionalAct 8831601  -- Reg. 883/2004 Art. 16(1)
def fkPostingHomeEmployerActive  : FactKey := .transitionalAct 9871402  -- Reg. 987/2009 Art. 14(2)
def fkPostingDirectLink          : FactKey := .transitionalAct 8831201  -- Reg. 883/2004 Art. 12(1)
def fkPostingPriorAffiliation    : FactKey := .transitionalAct 9871401  -- Reg. 987/2009 Art. 14(1)/(3)
def fkPostingNonReplacement      : FactKey := .transitionalAct 8831203  -- Reg. 883/2004 Art. 12(1)-(3)
def fkPostingCoolingOff          : FactKey := .transitionalAct 98714011 -- Reg. 987/2009 Art. 14(1a)
def fkSelfEmpSimilarActivity     : FactKey := .transitionalAct 9871404  -- Reg. 987/2009 Art. 14(4)
def fkSelfEmpHomeInfrastructure  : FactKey := .transitionalAct 9871403  -- Reg. 987/2009 Art. 14(3)
def fkCentreOfInterest           : FactKey := .transitionalAct 9871409  -- Reg. 987/2009 Art. 14(9)
def fkForeignA1Certificate       : FactKey := .transitionalAct 9871902  -- Reg. 987/2009 Art. 19(2)

/-- Provenance theorem linking Lane H constants to `RoFiscal.BatchC.Provenance`. -/
theorem laneH_provenance_aligned :
    dttTotalCount = 90 ∧
    dttActiveCount = 88 ∧
    dttSuspendedCount = 2 ∧
    euPostingMaxMonths = eu883PostingMaxMonths ∧
    euSubstantialMinBps = eu987SubstantialActivityPct * 100 ∧
    (findBatchCEuDttPin "anaf_dtt_index").isSome = true ∧
    (findBatchCEuDttPin "eurlex_reg_883_2004").isSome = true ∧
    (findBatchCEuDttPin "eurlex_reg_987_2009").isSome = true ∧
    0 < batchCDttJsonSha256 ∧
    0 < eu883Art11TextSha256 ∧
    0 < eu883Art12TextSha256 ∧
    0 < eu883Art13TextSha256 ∧
    0 < eu883Art16TextSha256 ∧
    0 < eu987Art14TextSha256 := by
  decide +kernel

/-!
## 2. Complete 90-Country Romanian Bilateral DTT Registry

Every entry below is transcribed verbatim from `data/processed/batch_c_dtt.json`
(`SHA-256 = a4d01ba0613aa01c1aa17d96710e9d8b21b98a92d0f9baa4f437be4d90c5813d`):
- `88` active bilateral treaties (including Liechtenstein `LI` from `2025-01-01`,
  Andorra `AD` from `2026-01-01`, and the New United Kingdom treaty `GB` from `2026-01-01`),
- `2` suspended treaties: Belarus `BY` (suspended from `2024-11-12` via `OMAE nr. 2412/2024`)
  and Russian Federation `RU` (suspended from `2024-10-14` via `OMAE nr. 2009/2024`),
- `57` active MLI-covered treaties (Covered Tax Agreements under `Legea nr. 5/2022`),
- `28` treaties with a distinct bilateral Commissions withholding cap (`2%`–`15%`).
-/

/-- Bilateral treaty legal status (`active` vs `suspended` with exact OMAE suspension date and SHA-256). -/
inductive TreatyStatus where
  | active
  | suspended (sinceDay : Day) (omaeOrder : String) (suspensionOrderSha256 : Nat)
deriving DecidableEq, Repr

/-- Explicit minimum shareholding holding-period requirement for treaty reduced dividend rates. -/
inductive TreatyHoldingReq where
  | none
  | days365      -- Andorra (AD): 365 days
  | years1       -- Liechtenstein (LI): 1 uninterrupted year
  | years1Strict -- Spain (ES): strictly > 1 year
  | years2       -- Italy (IT), Portugal (PT): 2 uninterrupted years
deriving DecidableEq, Repr

/-- Intermediate dividend participation tier for 3-tier treaties (`NL` 10%->5%, `SM` 10%->5%). -/
structure DividendMidTier where
  minHoldingPct : Nat
  rateBps : Nat
deriving DecidableEq, Repr

/-- Verbatim Romanian bilateral DTT record (ALL fields explicit, zero defaults). -/
structure DttEntry where
  anafRowNr : Nat
  iso2 : String
  countryEn : String
  status : TreatyStatus
  inForceDay : Day
  residencyZone : TitleVI_Gold.ResidencyZone
  dividendsGeneralBps : Nat
  dividendsReducedBps : Option Nat
  participationThresholdPct : Option Nat
  dividendsMidTier : Option DividendMidTier
  dividendsReitBps : Option Nat
  dividendsPensionGovExempt : Bool
  dividendsHoldingReq : TreatyHoldingReq
  interestBps : Nat
  interestReducedBps : Option Nat
  interestSovereignBankExempt : Bool
  royaltiesBps : Nat
  royaltiesReducedBps : Option Nat
  commissionsBps : Option Nat
  mliCovered : Bool
  rawSha256 : Nat
deriving DecidableEq, Repr

def DttEntry.isActive (e : DttEntry) : Bool :=
  match e.status with
  | .active => true
  | .suspended _ _ _ => false

def DttEntry.isSuspended (e : DttEntry) : Bool :=
  !e.isActive

def DttEntry.hasCommissionsCap (e : DttEntry) : Bool :=
  e.commissionsBps.isSome

/-- Whether bilateral treaty `e` is legally effective on civil day `d`
    (already entered into force AND not yet suspended on day `d`). -/
def DttEntry.isEffectiveOn (e : DttEntry) (d : Day) : Bool :=
  decide (e.inForceDay ≤ d) &&
  match e.status with
  | .active => true
  | .suspended sinceDay _ _ => decide (d < sinceDay)

/-- Complete 90-country Romanian bilateral DTT registry (ANAF `Conventii.htm`, rows `1..90`). -/
def dttRegistry : List DttEntry := [
  { anafRowNr := 1
    iso2 := "ZA"
    countryEn := "South Africa"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x388e5f53bb6587caabbf46c82bf8d00752d6a7db0081d8a68de28c7619746879 },
  { anafRowNr := 2
    iso2 := "AL"
    countryEn := "Albania"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1000
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := some 1500
    mliCovered := true
    rawSha256 := 0xd90e8b19993fb8bd8ded2246393f4921fa921e20bf1bad69790381a210a54da5 },
  { anafRowNr := 3
    iso2 := "DZ"
    countryEn := "Algeria"
    status := .active
    inForceDay := ymd 1997 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x0d3175e85b3659d3043ae76155401d3d3ad60121a264b6eca14f48800b177ed9 },
  { anafRowNr := 4
    iso2 := "AD"
    countryEn := "Andorra"
    status := .active
    inForceDay := ymd 2026 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := some 0
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .days365
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xc5bd96fa3689623cd8c4ba4ded7b03a9c2d4635e1ab8772636d11b036d32a9e3 },
  { anafRowNr := 5
    iso2 := "SA"
    countryEn := "Saudi Arabia"
    status := .active
    inForceDay := ymd 2013 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xd2e0d054dac351dc64ba570c8172fff124c0f50bbe42e0a5601778d07d119e1b },
  { anafRowNr := 6
    iso2 := "AM"
    countryEn := "Armenia"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1500
    mliCovered := true
    rawSha256 := 0xf9dd067ba6267112a7bfbbcb48040282cdb6c496984ebf500c578e76aea7a9f5 },
  { anafRowNr := 7
    iso2 := "AU"
    countryEn := "Australia"
    status := .active
    inForceDay := ymd 2002 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xc6ae73edb19b3cd4f4268fd2f28d152fe444779a85de6a7ae1fc4ae8e616027d },
  { anafRowNr := 8
    iso2 := "AT"
    countryEn := "Austria"
    status := .active
    inForceDay := ymd 2007 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := some 0
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xd2fc6c00ea62487785f18bf753538489d47946eb007597d3ca76cbf8850f63d3 },
  { anafRowNr := 9
    iso2 := "AZ"
    countryEn := "Azerbaijan"
    status := .active
    inForceDay := ymd 2005 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 800
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x5336e83185c5df5da3f381c05a338dbf2cb4ac3d903853ccabf35c1cd1189107 },
  { anafRowNr := 10
    iso2 := "BD"
    countryEn := "Bangladesh"
    status := .active
    inForceDay := ymd 1989 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1000
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x14fd1973d53594ca04adac6add98b78f663227431d257a8d2e47f8fb225721fe },
  { anafRowNr := 11
    iso2 := "BY"
    countryEn := "Belarus"
    status := .suspended (ymd 2024 11 12) "OMAE nr. 2412/2024" 0xad56fc50979c051fdeee7c04ddf7b96fc107f3650ea99238eb5c9273d4d9520a
    inForceDay := ymd 1999 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xf92d785c82ea487cad5037642e15cae8273a898a5c86fe7370feaf97223960e5 },
  { anafRowNr := 12
    iso2 := "BE"
    countryEn := "Belgium"
    status := .active
    inForceDay := ymd 1999 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := some 500
    mliCovered := true
    rawSha256 := 0xc8059553e69f9b931528eeaadbc661da345f703be0c6c25686bde4f3ed914172 },
  { anafRowNr := 13
    iso2 := "BA"
    countryEn := "Bosnia and Herzegovina"
    status := .active
    inForceDay := ymd 2019 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 700
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x1b3e91dfec3472793a4cc58b1337ba4e5b960540de79b10cef9c2e9fab7ba369 },
  { anafRowNr := 14
    iso2 := "BG"
    countryEn := "Bulgaria"
    status := .active
    inForceDay := ymd 2017 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xf9556868085b8a9116dc35bb7776d001f4e95e740a0c29586df412b9c8117550 },
  { anafRowNr := 15
    iso2 := "CA"
    countryEn := "Canada"
    status := .active
    inForceDay := ymd 2005 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := some 500
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xb47b1ffe86b916af243d38144894b00023bde1f8dba184766f0b6c5d041bc0f5 },
  { anafRowNr := 16
    iso2 := "CZ"
    countryEn := "Czech Republic"
    status := .active
    inForceDay := ymd 1995 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 700
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x8a9a310f7777d47da5a43e3d557c96814771cb589ec6b44108e5a7160d1f7abe },
  { anafRowNr := 17
    iso2 := "CN"
    countryEn := "China"
    status := .active
    inForceDay := ymd 2018 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 300
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x6551be0f59b85101984a69a169671ab1b60517e256e86c82a080dd4a417e6233 },
  { anafRowNr := 18
    iso2 := "CY"
    countryEn := "Cyprus"
    status := .active
    inForceDay := ymd 1983 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := some 0
    commissionsBps := some 500
    mliCovered := true
    rawSha256 := 0x8455375c9757260e193cee4112b2e275de9320d6d6b5819e84bf15dbadf32690 },
  { anafRowNr := 19
    iso2 := "KR"
    countryEn := "South Korea"
    status := .active
    inForceDay := ymd 1995 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 700
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := some 700
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0x88d9ba0ab3f4efe8d25d4758b547fd8e562c51a20d218ab87e30a6997d33c9e4 },
  { anafRowNr := 20
    iso2 := "KP"
    countryEn := "North Korea"
    status := .active
    inForceDay := ymd 2001 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x0de86911ae587d8dc802f5d1b9f2600d0f067abf8d081b88ac4184e8cd3a99ed },
  { anafRowNr := 21
    iso2 := "HR"
    countryEn := "Croatia"
    status := .active
    inForceDay := ymd 1997 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x7c5a0c92a465c24dcfbe58f37d73fae7ce16a45711659d0e10ab3d95cecec267 },
  { anafRowNr := 22
    iso2 := "DK"
    countryEn := "Denmark"
    status := .active
    inForceDay := ymd 1974 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1000
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := false
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 400
    mliCovered := true
    rawSha256 := 0x03cff00469426c57e6e6346106cd2a1a142a5a5b3d433fce2d9bb7a86f2fc63c },
  { anafRowNr := 23
    iso2 := "EC"
    countryEn := "Ecuador"
    status := .active
    inForceDay := ymd 1997 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := false
    rawSha256 := 0xaa5e3bedda2722044931b9ba95413c6ad75190d99a07f1c66473653d31fd8bcc },
  { anafRowNr := 24
    iso2 := "EG"
    countryEn := "Egypt"
    status := .active
    inForceDay := ymd 1982 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x57fec8fda2c3c9a38f9217234c48003b6a7aad1c6239bf77bbe47f2d71b358e3 },
  { anafRowNr := 25
    iso2 := "CH"
    countryEn := "Switzerland"
    status := .active
    inForceDay := ymd 1994 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.equivalentEuAgreementState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 0
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x908c501f38f13c76d2945461ca649155b481805bee52b3f382f2731b9c727861 },
  { anafRowNr := 26
    iso2 := "AE"
    countryEn := "United Arab Emirates"
    status := .active
    inForceDay := ymd 2017 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 300
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xfd0296ed09f0a910348577747d81d26bf6e8877e9b779ea6b152242757272742 },
  { anafRowNr := 27
    iso2 := "EE"
    countryEn := "Estonia"
    status := .active
    inForceDay := ymd 2006 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 200
    mliCovered := false
    rawSha256 := 0xaa9f091168ec6cc1e421cf09ccad39dfd0d72c89259e04c945f00c0038b30fa9 },
  { anafRowNr := 28
    iso2 := "ET"
    countryEn := "Ethiopia"
    status := .active
    inForceDay := ymd 2009 6 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x24c37fe958038528f22548ae1cf221258dd11cf178e7adbad7c726ba8a81d6be },
  { anafRowNr := 29
    iso2 := "RU"
    countryEn := "Russian Federation"
    status := .suspended (ymd 2024 10 14) "OMAE nr. 2009/2024" 0xb878951354bb751d8d39235ef0b3f899f78e4277c6c2a823eddab73402297532
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xd0a52839da23c22e2fd0cf730a803d0efcd29568808cf37a8173fcee4027d340 },
  { anafRowNr := 30
    iso2 := "PH"
    countryEn := "Philippines"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1000
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := some 1000
    interestSovereignBankExempt := false
    royaltiesBps := 2500
    royaltiesReducedBps := some 1000
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x3e6dd52d0a811127f9b091336b8b7eab6815ab2e0e9fd18d005690249891b5ca },
  { anafRowNr := 31
    iso2 := "FI"
    countryEn := "Finland"
    status := .active
    inForceDay := ymd 2001 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := some 250
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xc7a3ccd9ef9908dfeeba0c9f5d341774753b4ad7c87ea65f243ed75c984247fa },
  { anafRowNr := 32
    iso2 := "FR"
    countryEn := "France"
    status := .active
    inForceDay := ymd 1975 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x8d31fa044db95c9d767c724c53e307e34fa8dfd0ca6b2559ac45a2e943f836d0 },
  { anafRowNr := 33
    iso2 := "GE"
    countryEn := "Georgia"
    status := .active
    inForceDay := ymd 2000 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 800
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := some 500
    mliCovered := true
    rawSha256 := 0x748ff65d9a5e1ea88805663ba7ffd1cb411d13f10eb5656fd1303f43433afcac },
  { anafRowNr := 34
    iso2 := "DE"
    countryEn := "Germany"
    status := .active
    inForceDay := ymd 2004 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xbca69037f9c919ece04159f5226a5ffd5b0299a637b6809b857c914c3e94cc73 },
  { anafRowNr := 35
    iso2 := "GR"
    countryEn := "Greece"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 2500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := false
    royaltiesBps := 700
    royaltiesReducedBps := some 500
    commissionsBps := some 500
    mliCovered := true
    rawSha256 := 0xb6f29b769b6ecfb346a590b85b69020d60b506e3b758e725723f38a9345567aa },
  { anafRowNr := 36
    iso2 := "HK"
    countryEn := "Hong Kong"
    status := .active
    inForceDay := ymd 2017 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := some 300
    participationThresholdPct := some 15
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := some 0
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xf5a2c41ba78c84c2a25978c8dd4d0f454165eed1ec9b69b6e32a7d811ce44746 },
  { anafRowNr := 37
    iso2 := "IN"
    countryEn := "India"
    status := .active
    inForceDay := ymd 2014 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xe0305d02616b62ed6a55d841da4ee63591a84c8bc313746f4aba5e9abaa4cb80 },
  { anafRowNr := 38
    iso2 := "ID"
    countryEn := "Indonesia"
    status := .active
    inForceDay := ymd 2000 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1250
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1250
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := some 1250
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0x8a2cf68ee2b601b750e0c7f02401603d582311e335166f98c1dcb3264dc010ee },
  { anafRowNr := 39
    iso2 := "JO"
    countryEn := "Jordan"
    status := .active
    inForceDay := ymd 1985 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1250
    interestReducedBps := none
    interestSovereignBankExempt := false
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := some 1500
    mliCovered := true
    rawSha256 := 0xda05aaa204dc9a55f97ee9f4258cb7e0d4d0481f074536b7e36ea806a288bc99 },
  { anafRowNr := 40
    iso2 := "IR"
    countryEn := "Iran"
    status := .active
    inForceDay := ymd 2008 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 800
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x256ca29ed76a22663db2970d582f092ab9f73f640b16a7e80bab537ef9e9e716 },
  { anafRowNr := 41
    iso2 := "IE"
    countryEn := "Ireland"
    status := .active
    inForceDay := ymd 2001 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 300
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := some 0
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x481a6d9cc0e1fcb2898c7d7a033e97003dc94a0df40d03bd44a5d433bcc5435c },
  { anafRowNr := 42
    iso2 := "IS"
    countryEn := "Iceland"
    status := .active
    inForceDay := ymd 2009 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.eeaNonEU
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x788d3c61272056a76d45c9dc86fe70a3808e08cbd1e5964d18e1d03f91355b71 },
  { anafRowNr := 43
    iso2 := "IL"
    countryEn := "Israel"
    status := .active
    inForceDay := ymd 1999 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := some 500
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x8edbfbd79d1cc041114031dd4e025f618a78bcbef968a1917a0ff8a6135e427b },
  { anafRowNr := 44
    iso2 := "IT"
    countryEn := "Italy"
    status := .active
    inForceDay := ymd 2018 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := some 0
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .years2
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xacda6ac24801951610f449acbfa7018e852b805b15c3de69742499fa2bc613b7 },
  { anafRowNr := 45
    iso2 := "JP"
    countryEn := "Japan"
    status := .active
    inForceDay := ymd 1978 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := some 1000
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x009f70604b6894d8936dac38273e5e3fafc8278f26c389c59f7f004cb5b61539 },
  { anafRowNr := 46
    iso2 := "KZ"
    countryEn := "Kazakhstan"
    status := .active
    inForceDay := ymd 2001 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0xf915a92ccde8d7ff010a2a2c6bd8acde0a50880c91c42d419b5a2681f7057760 },
  { anafRowNr := 47
    iso2 := "KW"
    countryEn := "Kuwait"
    status := .active
    inForceDay := ymd 1992 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 100
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 100
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 2000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x5ede2e8873963beb16a6e51236c71db9eef104b3c89c92424def7b92a2aba363 },
  { anafRowNr := 48
    iso2 := "LV"
    countryEn := "Latvia"
    status := .active
    inForceDay := ymd 2003 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 200
    mliCovered := true
    rawSha256 := 0x7d51aa64821d4b7ef82493a2d2b036cd456cc533f9a4743476aab8f9373ab5ef },
  { anafRowNr := 49
    iso2 := "LB"
    countryEn := "Lebanon"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xca886e1ed076fdf04ba9344427ec7e483cf0bd155c55e077555e936cde76cce4 },
  { anafRowNr := 50
    iso2 := "LI"
    countryEn := "Liechtenstein"
    status := .active
    inForceDay := ymd 2025 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.eeaNonEU
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 0
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .years1
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xebcbc6ad336cb2994fe4885828a57598d0d811680734d2cd5aea81972605563e },
  { anafRowNr := 51
    iso2 := "LT"
    countryEn := "Lithuania"
    status := .active
    inForceDay := ymd 2003 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 200
    mliCovered := true
    rawSha256 := 0xa2710459a7a44d6bfd5ec7ed0bd4a6b6d44ff7a5101ef35bf648f178856dbdb1 },
  { anafRowNr := 52
    iso2 := "LU"
    countryEn := "Luxembourg"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 500
    mliCovered := true
    rawSha256 := 0x1b800f0eeef05f4ac11bd4bf5c9289e47d9a7a7c472b5528008ab88b37ad7e49 },
  { anafRowNr := 53
    iso2 := "MY"
    countryEn := "Malaysia"
    status := .active
    inForceDay := ymd 1985 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1200
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x7f3d9374bc03077a14774b4dcfd00d10d9175a63a9256760f0337a9dc2221a93 },
  { anafRowNr := 54
    iso2 := "MT"
    countryEn := "Malta"
    status := .active
    inForceDay := ymd 1997 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0xf29bfbb438ea75b7865e8c6bd613d81ad0433b2c73cab4e5e3e3136a56a5c600 },
  { anafRowNr := 55
    iso2 := "MK"
    countryEn := "North Macedonia"
    status := .active
    inForceDay := ymd 2003 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xe680ab3fdb9e50f1ae330922c1a2ab3765092bf4ab954209737bf1072ac15cfa },
  { anafRowNr := 56
    iso2 := "MA"
    countryEn := "Morocco"
    status := .active
    inForceDay := ymd 2007 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := false
    rawSha256 := 0xb20311c9180587809831510720ecd1a8c24d4fb95217f7d47ba6f1e6cae44a61 },
  { anafRowNr := 57
    iso2 := "MX"
    countryEn := "Mexico"
    status := .active
    inForceDay := ymd 2002 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x0d96e999d1f15ec99f07126cddd7f076128f689fd57b6bf084c320af193ea5b2 },
  { anafRowNr := 58
    iso2 := "MD"
    countryEn := "Moldova"
    status := .active
    inForceDay := ymd 1997 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := some 1000
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x628c8ec3cfb0faae19d160d72ade04a9ebae087c878c4ab2205c6d08090c49d2 },
  { anafRowNr := 59
    iso2 := "ME"
    countryEn := "Montenegro"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0x43926a1ad1c493f52bd82e7fa8c3aa2ad668a4b6d15509806027edb6ee0c668a },
  { anafRowNr := 60
    iso2 := "NA"
    countryEn := "Namibia"
    status := .active
    inForceDay := ymd 2000 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x8b4d646bb0b0fbf2b76e12c6868c8360a8681d43d25c793f37d95ae0d664d826 },
  { anafRowNr := 61
    iso2 := "NG"
    countryEn := "Nigeria"
    status := .active
    inForceDay := ymd 1994 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1250
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1250
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1250
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x677475a63642e381933e0b6dd5a418e719a33acbf5f3dbd1d301608ae83e0a20 },
  { anafRowNr := 62
    iso2 := "NO"
    countryEn := "Norway"
    status := .active
    inForceDay := ymd 2017 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.eeaNonEU
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x222a786285b54b0e36eeaf204a92a4d503703f78456facf6611dc2c7720d5746 },
  { anafRowNr := 63
    iso2 := "NL"
    countryEn := "Netherlands"
    status := .active
    inForceDay := ymd 2000 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 0
    participationThresholdPct := some 25
    dividendsMidTier := some { minHoldingPct := 10, rateBps := 500 }
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := some 0
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := some 0
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x82439389a7301c5531ed7d9cf6f3addbe8df9a196b57c9e0dc99003aa9db3f51 },
  { anafRowNr := 64
    iso2 := "PK"
    countryEn := "Pakistan"
    status := .active
    inForceDay := ymd 2002 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1250
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0xd3aa8654cbd7c6cbff94c8127302caf71187435f4569403d05d93260f1c5f6cf },
  { anafRowNr := 65
    iso2 := "PL"
    countryEn := "Poland"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0x973d2317109f2508e4529845d74d72e22d5e97d037262436046a14bf798db5ea },
  { anafRowNr := 66
    iso2 := "PT"
    countryEn := "Portugal"
    status := .active
    inForceDay := ymd 2000 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1000
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .years2
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xdcb554350c6f7841abec5b332cae87bbe89e1e91fa5b6b179ac339b67753bdf6 },
  { anafRowNr := 67
    iso2 := "QA"
    countryEn := "Qatar"
    status := .active
    inForceDay := ymd 2004 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 300
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := some 300
    mliCovered := true
    rawSha256 := 0xe63455da6d40ee6c2f216dfc5c2b040b6c1863117374f47c409fa7acc4c72b54 },
  { anafRowNr := 68
    iso2 := "GB"
    countryEn := "United Kingdom"
    status := .active
    inForceDay := ymd 2026 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := some 0
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := some 1500
    dividendsPensionGovExempt := true
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := some 0
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x10edd1a4ece0e52fb5ffbd96d1ce9934682bffc414b858c0cf55b9db5222bdb4 },
  { anafRowNr := 69
    iso2 := "SM"
    countryEn := "San Marino"
    status := .active
    inForceDay := ymd 2009 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 0
    participationThresholdPct := some 50
    dividendsMidTier := some { minHoldingPct := 10, rateBps := 500 }
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x4a4c895529ee5755246f595f8101282abcd0c4d0339584c7597e64fec0020bce },
  { anafRowNr := 70
    iso2 := "RS"
    countryEn := "Serbia"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0x43926a1ad1c493f52bd82e7fa8c3aa2ad668a4b6d15509806027edb6ee0c668a },
  { anafRowNr := 71
    iso2 := "US"
    countryEn := "United States"
    status := .active
    inForceDay := ymd 1974 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := some 1000
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xf798de13282844935879da47afd55098f49e05b8262063bf390097b31e14e77a },
  { anafRowNr := 72
    iso2 := "SG"
    countryEn := "Singapore"
    status := .active
    inForceDay := ymd 2003 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x4507d1b7c10ace3f2d355643bd41acb7a7e5c9e442afa001df70f085bf373a33 },
  { anafRowNr := 73
    iso2 := "SY"
    countryEn := "Syria"
    status := .active
    inForceDay := ymd 2010 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1200
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x2a2d3e27a8417193029373c639d4999ba632fa179dfa3da4fde2290275ad2893 },
  { anafRowNr := 74
    iso2 := "SK"
    countryEn := "Slovakia"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := some 1000
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x4d35d02773d98a1a56ddf958d2fd7a209e210f82049f476a5f22a6c117c8e6c0 },
  { anafRowNr := 75
    iso2 := "SI"
    countryEn := "Slovenia"
    status := .active
    inForceDay := ymd 2004 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x38788f0a0d271eb70a939ca09a068189119df2b064ff88a554f7d2dded3aaa6e },
  { anafRowNr := 76
    iso2 := "ES"
    countryEn := "Spain"
    status := .active
    inForceDay := ymd 2022 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 500
    dividendsReducedBps := some 0
    participationThresholdPct := some 10
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := true
    dividendsHoldingReq := .years1Strict
    interestBps := 300
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 300
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0x693f8e23210dce8baf26d9dcd8976d830cf41e3bbcfd058dbaf2ddea80913655 },
  { anafRowNr := 77
    iso2 := "LK"
    countryEn := "Sri Lanka"
    status := .active
    inForceDay := ymd 1986 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1250
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := false
    rawSha256 := 0x369c9561fcf4e08575ab8cbe3aec75310de07126e1c89d28cafcc92551fdbc17 },
  { anafRowNr := 78
    iso2 := "SD"
    countryEn := "Sudan"
    status := .active
    inForceDay := ymd 2010 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x146f10f9b6ba8c1ec12e4100de51383db94b3033bf03cca68e4135ac450e1c78 },
  { anafRowNr := 79
    iso2 := "SE"
    countryEn := "Sweden"
    status := .active
    inForceDay := ymd 1978 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := false
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := false
    rawSha256 := 0x0dbe7930e1c8030ce9fc3ad9b3946e995fa4e141e79d52c2cdc1d0097686fb2a },
  { anafRowNr := 80
    iso2 := "TJ"
    countryEn := "Tajikistan"
    status := .active
    inForceDay := ymd 2010 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xdc175abde614554dad18d53c767ddf32b463de214525398f3f4897002e7dcad3 },
  { anafRowNr := 81
    iso2 := "TH"
    countryEn := "Thailand"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 2000
    dividendsReducedBps := some 1500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 2500
    interestReducedBps := some 1000
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := some 1000
    mliCovered := true
    rawSha256 := 0x6d8764466f6ec18825c91c249d691f9b987ca8afb19759783002ed5fc8274150 },
  { anafRowNr := 82
    iso2 := "TN"
    countryEn := "Tunisia"
    status := .active
    inForceDay := ymd 1990 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1200
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1200
    royaltiesReducedBps := none
    commissionsBps := some 400
    mliCovered := true
    rawSha256 := 0x8ae2e2f04214270b2e407a982c99dbe644c4943319aca1b3e6f671467194bac5 },
  { anafRowNr := 83
    iso2 := "TR"
    countryEn := "Turkey"
    status := .active
    inForceDay := ymd 1989 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x78d39a66b03fc3ff60421e26c8401f9ec8858e992e34a72edf2e555046cfd00f },
  { anafRowNr := 84
    iso2 := "TM"
    countryEn := "Turkmenistan"
    status := .active
    inForceDay := ymd 2010 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xe7a5883a470ada37436890541448ac6b53df5d2721dca7c36f09776b9b976723 },
  { anafRowNr := 85
    iso2 := "UA"
    countryEn := "Ukraine"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 1000
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := some 1000
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xcadba652bfa2c8f7646fd50d3da721b9848c7e813ad5e6416384721c7cf6fc40 },
  { anafRowNr := 86
    iso2 := "HU"
    countryEn := "Hungary"
    status := .active
    inForceDay := ymd 1996 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.euMemberState
    dividendsGeneralBps := 1500
    dividendsReducedBps := some 500
    participationThresholdPct := some 40
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1500
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := some 500
    mliCovered := true
    rawSha256 := 0x36da12c7dee5fa223db291b6c965b158306ff826c9aeb08779bb05b6fa7364fc },
  { anafRowNr := 87
    iso2 := "UY"
    countryEn := "Uruguay"
    status := .active
    inForceDay := ymd 2015 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := some 500
    participationThresholdPct := some 25
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xf63dd7b4601a0ab53e83b938b04329ea77e41475bc41f139cfcb23ea81babbda },
  { anafRowNr := 88
    iso2 := "UZ"
    countryEn := "Uzbekistan"
    status := .active
    inForceDay := ymd 1998 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1000
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0x4a4d6af616539d3d6c22e0a09873dc2b56785da2f74487dca20a119e7f3bb17b },
  { anafRowNr := 89
    iso2 := "VN"
    countryEn := "Vietnam"
    status := .active
    inForceDay := ymd 1997 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1500
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := true
    rawSha256 := 0xef9c11d67eff8b161f4867571180cb657e614792a639a6040f953e5f9bed19ea },
  { anafRowNr := 90
    iso2 := "ZM"
    countryEn := "Zambia"
    status := .active
    inForceDay := ymd 1993 1 1
    residencyZone := TitleVI_Gold.ResidencyZone.thirdCountry
    dividendsGeneralBps := 1000
    dividendsReducedBps := none
    participationThresholdPct := none
    dividendsMidTier := none
    dividendsReitBps := none
    dividendsPensionGovExempt := false
    dividendsHoldingReq := .none
    interestBps := 1000
    interestReducedBps := none
    interestSovereignBankExempt := true
    royaltiesBps := 1500
    royaltiesReducedBps := none
    commissionsBps := none
    mliCovered := false
    rawSha256 := 0xb5bba504b9675987e0a954aed95a9ea181d2e3ac0ad2d4efe585c3fbcfd79e9a }
]

/-- Lookup a Romanian bilateral DTT entry by exact ISO 3166-1 alpha-2 country code. -/
def findDtt (iso2 : String) : Option DttEntry :=
  dttRegistry.find? (fun e => e.iso2 == iso2)

/-! ### Kernel-Proved Registry Integrity Theorems -/

theorem dttRegistry_count : dttRegistry.length = 90 := by
  decide +kernel

theorem dttRegistry_active_count :
    (dttRegistry.filter DttEntry.isActive).length = 88 := by
  decide +kernel

theorem dttRegistry_suspended_count :
    (dttRegistry.filter DttEntry.isSuspended).length = 2 := by
  decide +kernel

theorem dttRegistry_partition :
    (dttRegistry.filter DttEntry.isActive).length +
    (dttRegistry.filter DttEntry.isSuspended).length = dttRegistry.length := by
  decide +kernel

theorem dttRegistry_suspended_exact_iso2 :
    (dttRegistry.filter DttEntry.isSuspended).map (·.iso2) = ["BY", "RU"] := by
  decide +kernel

theorem dttRegistry_mli_active_count :
    (dttRegistry.filter (fun e => e.isActive && e.mliCovered)).length = 57 := by
  decide +kernel

theorem dttRegistry_commissions_count :
    (dttRegistry.filter DttEntry.hasCommissionsCap).length = 28 := by
  decide +kernel

theorem dttRegistry_iso2_pairwise_unique :
    uniqueStrings (dttRegistry.map (·.iso2)) = true := by
  decide +kernel

theorem dttRegistry_anaf_rows_unique :
    uniqueNats (dttRegistry.map (·.anafRowNr)) = true := by
  decide +kernel

theorem dttRegistry_entries_wellformed :
    dttRegistry.all (fun e =>
      e.iso2.length == 2 &&
      decide (0 < e.rawSha256) &&
      (e.dividendsReducedBps.isSome == e.participationThresholdPct.isSome) &&
      decide (e.dividendsGeneralBps ≤ 2500) &&
      decide (e.interestBps ≤ 2500) &&
      decide (e.royaltiesBps ≤ 2500) &&
      (match e.commissionsBps with | none => true | some c => decide (c ≤ 1500))) = true ∧
    (dttRegistry.filter (fun e => e.residencyZone == .euMemberState)).length = 26 ∧
    (dttRegistry.filter (fun e => e.residencyZone == .eeaNonEU)).length = 3 ∧
    (dttRegistry.filter (fun e => e.residencyZone == .equivalentEuAgreementState)).length = 1 := by
  decide +kernel

theorem dttRegistry_key_2025_2026_and_suspended_anchors :
    (match findDtt "LI" with
     | some e => e.isActive && e.inForceDay == ymd 2025 1 1 && e.dividendsGeneralBps == 1000 &&
                 e.dividendsReducedBps == some 0 && e.interestBps == 500 && e.royaltiesBps == 500 && !e.mliCovered
     | none => false) = true ∧
    (match findDtt "AD" with
     | some e => e.isActive && e.inForceDay == ymd 2026 1 1 && e.dividendsGeneralBps == 500 &&
                 e.dividendsReducedBps == some 0 && e.interestBps == 300 && e.royaltiesBps == 500 && !e.mliCovered
     | none => false) = true ∧
    (match findDtt "GB" with
     | some e => e.isActive && e.inForceDay == ymd 2026 1 1 && e.dividendsGeneralBps == 500 &&
                 e.dividendsReducedBps == some 0 && e.dividendsReitBps == some 1500 &&
                 e.interestBps == 300 && e.royaltiesBps == 300 && e.royaltiesReducedBps == some 0 && !e.mliCovered
     | none => false) = true ∧
    (match findDtt "RU" with
     | some e => e.isSuspended && e.isEffectiveOn (ymd 2024 10 13) && !e.isEffectiveOn ruSuspensionDay
     | none => false) = true ∧
    (match findDtt "BY" with
     | some e => e.isSuspended && e.isEffectiveOn (ymd 2024 11 11) && !e.isEffectiveOn bySuspensionDay
     | none => false) = true := by
  decide +kernel

/-!
## 3. Effective WHT Engine (`Art. 224`, `Art. 229`, `Art. 230`, `TitleVI_Gold`, MLI PPT & Suspension Fallback)

Integrates:
1. `Art. 224(4)(c)` 50% anti-haven override (non-EOI receiving account + artificial transaction on
   interest/royalties/commissions; dividends excluded per verbatim `Art. 224(4)(c)`).
2. `Art. 224(4)(b), (c^1), (d)` & `Legea 141/2025` domestic WHT rates:
   - `8%` (2024 dividends), `10%` (2025 dividends & pre-cutoff modified FY), `16%` (2026+ dividends),
   - `10%` EU/active-DTT individual rate with valid residency cert (`Art. 224(4)(c^1)`),
   - `16%` standard interest / royalties / commissions (`Art. 224(4)(d)`).
3. `Art. 229(1)` specific exemptions & EU/EEA Directives directly delegated to `TitleVI_Gold`
   (`evalParentSubEU`, `evalParentSubEEA`, `evalInterestRoyaltiesEU`).
4. `Art. 230(1)-(2)` bilateral DTT evaluation across all 90 treaties:
   - Entry-into-force check (`paymentDate ≥ inForceDay`),
   - Suspension fallback (`RU` from `2024-10-14`, `BY` from `2024-11-12` -> domestic rate),
   - `Art. 230(2)` tax residency certificate gate (including 60-day carryover & presentation date),
   - `HG 1/2016 pct. 18(5)` gross-up disallowance (`payerBearsTax = true`, preserving `Art. 225(1)`),
   - Beneficial ownership gate (`beneficialOwner : Option Bool`),
   - **MLI Art. 7(1) Principal Purpose Test (PPT)** gate (`mliPptPassed : Option Bool`):
     explicitly blocks `.missing [fkMliPptAssessment]` when `none` on any of the 57 MLI-covered treaties!
   - Most-favorable-rate comparison `Nat.min domesticBps treatyCapBps` (`Art. 230(2)`).
-/

/-- Income category covered by bilateral DTT WHT caps. -/
inductive DttIncomeCategory where
  | dividends
  | interest
  | royalties
  | commissions
deriving DecidableEq, Repr

def DttIncomeCategory.toTitleVIKind : DttIncomeCategory → TitleVI_Gold.IncomeKind
  | .dividends => .dividends
  | .interest => .interestResident
  | .royalties => .royaltiesResident
  | .commissions => .commissionsResident

/-- Exact domestic dividend WHT rate in basis points (`800` / `1000` / `1600`), matching `TitleVI_Gold.dividendDomesticRate`. -/
def dividendDomesticBps (dt : TitleVI_Gold.DividendTiming) : Verdict Nat :=
  if dt.isInterimDistribution then
    match dt.interimFYStartYear with
    | none => .blocked (.missing [TitleVI_Gold.fkDividendTransitionalRule])
    | some y =>
        if y < 2024 then .blocked (.outOfScope 22401)
        else if y == 2024 then .value bps800
        else if y == 2025 then .value bps1000
        else .value bps1600
  else
    let d2024 := ymd 2024 1 1
    let d2025 := ymd 2025 1 1
    let d2026 := ymd 2026 1 1
    if dt.distributionDay < d2024 then
      .blocked (.outOfScope 22401)
    else if dt.distributionDay < d2025 then
      .value bps800
    else if !dt.payerFY.isModified then
      if dt.distributionDay < d2026 then .value bps1000
      else .value bps1600
    else
      if dt.payerFY.startYear ≥ 2026 then
        .value bps1600
      else
        match dt.firstDayOfModifiedFYStarting2026 with
        | some cutoff =>
            if dt.distributionDay < cutoff then .value bps1000
            else .value bps1600
        | none =>
            if dt.distributionDay < d2026 then .value bps1000
            else .blocked (.missing [TitleVI_Gold.fkDividendTransitionalRule])

/-- Exact kernel proof that `dividendDomesticBps` matches `TitleVI_Gold.dividendDomesticRate` identically on EVERY input. -/
theorem dividendDomesticBps_equiv_TitleVI_Gold (dt : TitleVI_Gold.DividendTiming) :
    match dividendDomesticBps dt, TitleVI_Gold.dividendDomesticRate dt with
    | .value bps, .value r => bpsToRat bps = r
    | .blocked b1, .blocked b2 => b1 = b2
    | _, _ => False := by
  unfold dividendDomesticBps TitleVI_Gold.dividendDomesticRate
  by_cases hi : dt.isInterimDistribution = true
  · simp only [hi, ↓reduceIte]
    cases hiy : dt.interimFYStartYear with
    | none => rfl
    | some y =>
        by_cases h1 : y < 2024
        · simp [h1]
        · by_cases h2 : y == 2024
          · simp [h1, h2]; decide +kernel
          · by_cases h3 : y == 2025
            · simp [h1, h2, h3]; decide +kernel
            · simp [h1, h2, h3]; decide +kernel
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    by_cases h24 : dt.distributionDay < ymd 2024 1 1
    · simp [h24]
    · by_cases h25 : dt.distributionDay < ymd 2025 1 1
      · simp [h24, h25]; decide +kernel
      · by_cases hmod : (!dt.payerFY.isModified) = true
        · simp only [h24, h25, hmod, ↓reduceIte]
          by_cases h26 : dt.distributionDay < ymd 2026 1 1
          · simp [h26]; decide +kernel
          · simp [h26]; decide +kernel
        · simp only [h24, h25, hmod, Bool.false_eq_true, ↓reduceIte]
          by_cases hsy : dt.payerFY.startYear ≥ 2026
          · simp [hsy]; decide +kernel
          · simp only [hsy, ↓reduceIte]
            cases hcut : dt.firstDayOfModifiedFYStarting2026 with
            | some cutoff =>
                by_cases hdc : dt.distributionDay < cutoff
                · simp [hdc]; decide +kernel
                · simp [hdc]; decide +kernel
            | none =>
                by_cases h26 : dt.distributionDay < ymd 2026 1 1
                · simp [h26]; decide +kernel
                · simp [h26]

/-- Complete input request for the DTT + Title VI Effective WHT Engine (ZERO struct defaults). -/
structure DttWhtRequest where
  txnId : Nat
  partnerIso2 : String
  incomeCategory : DttIncomeCategory
  beneficiaryKind : TitleVI_Gold.BeneficiaryKind
  paymentDate : TitleVI_Gold.CivilDate
  asOfDay : Day
  dividendTiming : Option TitleVI_Gold.DividendTiming
  taxResidencyCert : TitleVI_Gold.CertEvidence
  mliPptPassed : Option Bool
  paymentAccountHasEOI : Option Bool
  isArtificialTxn : Option Bool
  payerBearsTax : Bool
  beneficialOwner : Option Bool
  holdingLeg : Option TitleVI_Gold.HoldingLeg
  isReitDistribution : Bool
  isPensionOrGovRecipient : Bool
  isSovereignOrCentralBank : Bool
  qualifiesReducedInterest : Bool
  qualifiesReducedRoyalty : Bool
  hasRomanianPE : Bool
  directiveClaim : TitleVI_Gold.DirectiveClaim
  specificExemption : TitleVI_Gold.SpecificArt229Exemption
deriving Repr

/-- Legal basis that determined the effective WHT rate. -/
inductive AppliedWhtBasis where
  | antiHaven50PctArt224_4_c
  | exemptSpecificArt229_1
  | exemptParentSubEUArt229_1_c
  | exemptParentSubEEAArt229_1_c1
  | exemptInterestRoyaltiesCapV
  | dttCapApplied (iso2 : String)
  | dttBusinessProfitsZeroArt7 (iso2 : String)
  | dttSovereignInterestExempt (iso2 : String)
  | domesticMoreFavorableThanDtt (iso2 : String)
  | domesticFallbackTreatySuspended (iso2 : String)
  | domesticFallbackTreatyNotYetInForce (iso2 : String)
  | domesticFallbackNoTreaty
  | domesticFallbackNoCert
  | domesticFallbackMliPptDenied (iso2 : String)
  | domesticFallbackNotBeneficialOwner (iso2 : String)
  | domesticFallbackPayerBearsTax
deriving DecidableEq, Repr

/-- Result of the Effective WHT Engine (`effectiveRate = bpsToRat effectiveRateBps`). -/
structure DttWhtResult where
  effectiveRateBps : Nat
  effectiveRate : Rat
  domesticRateBps : Nat
  treatyCapBps : Option Nat
  basis : AppliedWhtBasis
deriving DecidableEq, Repr

/-- Check whether `leg` satisfies a bilateral treaty's explicit dividend holding-period rule on `asOfDay`. -/
def meetsTreatyHoldingReq (req : TreatyHoldingReq) (leg : TitleVI_Gold.HoldingLeg) (asOfDay : Day) : Bool :=
  match req with
  | .none => true
  | .days365 => decide (leg.heldSince.serial + 365 ≤ asOfDay)
  | .years1 => leg.meetsYearsOnDay 1 asOfDay
  | .years1Strict => decide (TitleVI_Gold.anniversary leg.heldSince 1 < asOfDay)
  | .years2 => leg.meetsYearsOnDay 2 asOfDay

/-- Compute the exact bilateral DTT withholding rate cap in basis points (plus semantic basis) for an active treaty. -/
def treatyCapForEntry (entry : DttEntry) (req : DttWhtRequest) : Nat × AppliedWhtBasis :=
  if req.paymentDate.year == 2026 &&
      (((entry.iso2 == "AT" || entry.iso2 == "HK") && req.incomeCategory == .interest) ||
       (entry.iso2 == "CH" && req.incomeCategory == .royalties) ||
       (entry.iso2 == "PL" && req.incomeCategory == .commissions)) then
    (bps0, .dttCapApplied entry.iso2)
  else match req.incomeCategory with
  | .dividends =>
      if req.isReitDistribution then
        match entry.dividendsReitBps with
        | some rb => (rb, .dttCapApplied entry.iso2)
        | none => (entry.dividendsGeneralBps, .dttCapApplied entry.iso2)
      else if entry.dividendsPensionGovExempt && req.isPensionOrGovRecipient then
        (bps0, .dttCapApplied entry.iso2)
      else
        let reducedQualifies : Bool :=
          match entry.dividendsReducedBps, entry.participationThresholdPct, req.holdingLeg with
          | some _, some thr, some leg =>
              req.beneficiaryKind == .legalPerson &&
              leg.meetsPct thr 100 &&
              meetsTreatyHoldingReq entry.dividendsHoldingReq leg req.asOfDay
          | _, _, _ => false
        if reducedQualifies then
          match entry.dividendsReducedBps with
          | some rb => (rb, .dttCapApplied entry.iso2)
          | none => (entry.dividendsGeneralBps, .dttCapApplied entry.iso2)
        else
          match entry.dividendsMidTier, req.holdingLeg with
          | some mid, some leg =>
              if req.beneficiaryKind == .legalPerson &&
                 leg.meetsPct mid.minHoldingPct 100 &&
                 meetsTreatyHoldingReq entry.dividendsHoldingReq leg req.asOfDay then
                (mid.rateBps, .dttCapApplied entry.iso2)
              else
                (entry.dividendsGeneralBps, .dttCapApplied entry.iso2)
          | _, _ => (entry.dividendsGeneralBps, .dttCapApplied entry.iso2)
  | .interest =>
      if entry.interestSovereignBankExempt && req.isSovereignOrCentralBank then
        (bps0, .dttSovereignInterestExempt entry.iso2)
      else if req.qualifiesReducedInterest then
        match entry.interestReducedBps with
        | some rb => (rb, .dttCapApplied entry.iso2)
        | none => (entry.interestBps, .dttCapApplied entry.iso2)
      else
        (entry.interestBps, .dttCapApplied entry.iso2)
  | .royalties =>
      if req.qualifiesReducedRoyalty then
        match entry.royaltiesReducedBps with
        | some rb => (rb, .dttCapApplied entry.iso2)
        | none => (entry.royaltiesBps, .dttCapApplied entry.iso2)
      else
        (entry.royaltiesBps, .dttCapApplied entry.iso2)
  | .commissions =>
      match entry.commissionsBps with
      | some cb => (cb, .dttCapApplied entry.iso2)
      | none => (bps0, .dttBusinessProfitsZeroArt7 entry.iso2)

/-- Resolve domestic WHT rate in basis points (`Art. 224(4)(b), (c^1), (d)` & `Legea 141/2025`). -/
def evalDomesticWhtBps (req : DttWhtRequest) (zone : TitleVI_Gold.ResidencyZone)
    (hasEffectiveDtt : Bool) (certValid : Option Bool) : Verdict Nat :=
  match req.incomeCategory with
  | .dividends =>
      let dt : TitleVI_Gold.DividendTiming :=
        match req.dividendTiming with
        | some t => t
        | none =>
            { distributionDay := req.paymentDate.serial
              payerFY := calendarFY req.paymentDate.year
              isInterimDistribution := false
              interimFYStartYear := none
              firstDayOfModifiedFYStarting2026 := none }
      dividendDomesticBps dt
  | .interest | .royalties | .commissions =>
      if req.beneficiaryKind == .naturalPerson &&
         (zone == .euMemberState || hasEffectiveDtt) then
        match certValid with
        | some true => .value bps1000
        | some false => .value bps1600
        | none => .blocked (.missing [TitleVI_Gold.fkTaxResidencyCert])
      else
        .value bps1600

/-- Helper constructing a `DttWhtResult` with guaranteed `effectiveRate = bpsToRat effectiveRateBps`. -/
def mkWhtResult (effBps domBps : Nat) (treatyCap : Option Nat) (basis : AppliedWhtBasis) : DttWhtResult :=
  { effectiveRateBps := effBps
    effectiveRate := bpsToRat effBps
    domesticRateBps := domBps
    treatyCapBps := treatyCap
    basis := basis }

/-- Core bilateral DTT gate for a treaty that is in force and non-suspended on `req.paymentDate`:
    checks `HG 1/2016 pct. 18(5)` gross-up, `Art. 230(2)` certificate, beneficial ownership,
    MLI Art. 7(1) PPT (`none` blocks on all 57 MLI treaties!), and `Art. 230(2)` most-favorable rate. -/
def applyEffectiveDttCore (req : DttWhtRequest) (entry : DttEntry)
    (certValid : Option Bool) (domBps : Nat) : Verdict DttWhtResult :=
  let allowGrossUp := !req.payerBearsTax ||
    ((entry.residencyZone == .euMemberState || entry.residencyZone == .eeaNonEU) &&
      req.incomeCategory == .interest && req.beneficiaryKind == .legalPerson)
  if !allowGrossUp then
    .value (mkWhtResult domBps domBps none .domesticFallbackPayerBearsTax)
  else
    match certValid with
    | none => .blocked (.missing [TitleVI_Gold.fkTaxResidencyCert])
    | some false => .value (mkWhtResult domBps domBps none .domesticFallbackNoCert)
    | some true =>
        match req.beneficialOwner with
        | none => .blocked (.missing [fkBeneficialOwnership])
        | some false =>
            .value (mkWhtResult domBps domBps none (.domesticFallbackNotBeneficialOwner entry.iso2))
        | some true =>
            let pptGate : Verdict Bool :=
              if entry.mliCovered || ["AD", "LI", "GB"].contains entry.iso2 then
                match req.mliPptPassed with
                | none => .blocked (.missing [fkMliPptAssessment])
                | some b => .value b
              else
                .value true
            bindVerdict pptGate fun pptOk =>
              if !pptOk then
                .value (mkWhtResult domBps domBps none (.domesticFallbackMliPptDenied entry.iso2))
              else
                let (capBps, capBasis) := treatyCapForEntry entry req
                let effBps := Nat.min domBps capBps
                let finalBasis :=
                  if capBps < domBps then capBasis
                  else .domesticMoreFavorableThanDtt entry.iso2
                .value (mkWhtResult effBps domBps (some capBps) finalBasis)

/-- Apply bilateral DTT lookup, entry-into-force, and suspension fallback (`RU`/`BY`) on top of `domBps`. -/
def applyRegistryDtt (req : DttWhtRequest) (optEntry : Option DttEntry)
    (certValid : Option Bool) (domBps : Nat) : Verdict DttWhtResult :=
  match optEntry with
  | none => .value (mkWhtResult domBps domBps none .domesticFallbackNoTreaty)
  | some entry =>
      if req.paymentDate.serial < entry.inForceDay then
        .value (mkWhtResult domBps domBps none (.domesticFallbackTreatyNotYetInForce entry.iso2))
      else
        match entry.status with
        | .suspended sinceDay _ _ =>
            if sinceDay ≤ req.paymentDate.serial then
              .value (mkWhtResult domBps domBps none (.domesticFallbackTreatySuspended entry.iso2))
            else
              applyEffectiveDttCore req entry certValid domBps
        | .active =>
            applyEffectiveDttCore req entry certValid domBps

/-- Evaluate the non-anti-haven path: `Art. 229(1)` specific exemptions -> `TitleVI_Gold` EU/EEA Directives
    -> 90-treaty DTT + MLI PPT -> `Art. 224` domestic rate. -/
def evalNormalEffectiveWht (req : DttWhtRequest) (optEntry : Option DttEntry)
    (zone : TitleVI_Gold.ResidencyZone) (hasEffectiveDtt : Bool)
    (certValid : Option Bool) : Verdict DttWhtResult :=
  let kind := req.incomeCategory.toTitleVIKind
  bindVerdict (evalDomesticWhtBps req zone hasEffectiveDtt certValid) fun domBps =>
    if req.specificExemption.applies kind req.beneficiaryKind zone then
      .value (mkWhtResult bps0 domBps none .exemptSpecificArt229_1)
    else
      let dttFallback := applyRegistryDtt req optEntry certValid domBps
      match req.directiveClaim with
      | .none => dttFallback
      | .parentSubEU ps =>
          let ev := TitleVI_Gold.evalParentSubEU kind req.beneficiaryKind zone
                      req.paymentDate certValid ps req.txnId req.asOfDay
          (bindVerdict ev fun exempt =>
            if exempt then .value (mkWhtResult bps0 domBps none .exemptParentSubEUArt229_1_c)
            else dttFallback).collapse
      | .parentSubEEA eea =>
          let ev := TitleVI_Gold.evalParentSubEEA kind req.beneficiaryKind zone
                      req.paymentDate certValid eea req.asOfDay
          (bindVerdict ev fun exempt =>
            if exempt then .value (mkWhtResult bps0 domBps none .exemptParentSubEEAArt229_1_c1)
            else dttFallback).collapse
      | .interestRoyaltiesEU ir =>
          let ev := TitleVI_Gold.evalInterestRoyaltiesEU kind req.beneficiaryKind zone
                      req.paymentDate certValid ir req.txnId req.asOfDay
          (bindVerdict ev fun exempt =>
            if exempt then
              match ir.armsLength with
              | .whollyArmsLength => .value (mkWhtResult bps0 domBps none .exemptInterestRoyaltiesCapV)
              | .splitUnknown => .blocked (.missing [TitleVI_Gold.fkArmsLengthSplit])
              | .cappedAt _ => .value (mkWhtResult bps0 domBps none .exemptInterestRoyaltiesCapV)
            else dttFallback).collapse

/-- Master Lane H Effective WHT Evaluator integrating all 90 bilateral DTTs, `Art. 230` certificate,
    `Art. 224` domestic rates (incl. `50%` anti-haven `Art. 224(4)(c)` & `10%` `Art. 224(4)(c^1)`),
    `TitleVI_Gold` EU/EEA Directives, MLI Art. 7(1) PPT gate, and `RU`/`BY` suspension fallback. -/
def evalEffectiveWht (req : DttWhtRequest) : Verdict DttWhtResult :=
  if req.asOfDay < req.paymentDate.serial then
    .blocked (.conflict 2302 2245)
  else if req.hasRomanianPE then
    .blocked (.outOfScope 2232)
  else
    let optEntry := findDtt req.partnerIso2
    let zone : TitleVI_Gold.ResidencyZone :=
      match optEntry with
      | some e => e.residencyZone
      | none => .thirdCountry
    let hasEffectiveDtt : Bool :=
      match optEntry with
      | some e => e.isEffectiveOn req.paymentDate.serial
      | none => false
    let certValid := req.taxResidencyCert.validFor req.paymentDate req.asOfDay
    let kind := req.incomeCategory.toTitleVIKind
    let normal := evalNormalEffectiveWht req
      (if req.isArtificialTxn == some true then none else optEntry) zone hasEffectiveDtt certValid
    if !kind.eligibleFor50PctAntiHaven ||
       req.isArtificialTxn == some false ||
       req.paymentAccountHasEOI == some true then
      normal
    else
      match req.paymentAccountHasEOI with
      | none => .blocked (.missing [TitleVI_Gold.fkPaymentAccountEOI])
      | some true => normal
      | some false =>
          match req.isArtificialTxn with
          | some true => .value (mkWhtResult bps5000 bps5000 none .antiHaven50PctArt224_4_c)
          | some false => normal
          | none =>
              (Verdict.ask (.artificialTransaction req.txnId)
                (.value (mkWhtResult bps5000 bps5000 none .antiHaven50PctArt224_4_c))
                normal).collapse

/-! ### Universal & Concrete Effective WHT Theorems -/

/-- Inductive predicate: every `.value` leaf of a `Verdict` tree satisfies `P`. -/
def VerdictLeavesSatisfy (P : α → Prop) : Verdict α → Prop
  | .value x => P x
  | .blocked _ => True
  | .ask _ y n => VerdictLeavesSatisfy P y ∧ VerdictLeavesSatisfy P n

private theorem bindVerdict_leaves (P : β → Prop) (v : Verdict α) (next : α → Verdict β)
    (hnext : ∀ a, VerdictLeavesSatisfy P (next a)) :
    VerdictLeavesSatisfy P (bindVerdict v next) := by
  induction v with
  | value x => exact hnext x
  | blocked _ => trivial
  | ask _ _ _ ihy ihn => exact ⟨ihy, ihn⟩

private theorem collapseWith_leaves [DecidableEq α] (P : α → Prop) :
    ∀ (v : Verdict α) (assigned : List (Question × Bool)),
      VerdictLeavesSatisfy P v → VerdictLeavesSatisfy P (v.collapseWith assigned)
  | .value _, _, h => h
  | .blocked _, _, _ => trivial
  | .ask q y n, assigned, ⟨hy, hn⟩ => by
      unfold Verdict.collapseWith
      split
      · exact collapseWith_leaves P y assigned hy
      · exact collapseWith_leaves P n assigned hn
      · dsimp only
        split
        · exact collapseWith_leaves P y ((q, true) :: assigned) hy
        · exact ⟨collapseWith_leaves P y ((q, true) :: assigned) hy,
                 collapseWith_leaves P n ((q, false) :: assigned) hn⟩

private theorem collapse_leaves [DecidableEq α] (P : α → Prop) (v : Verdict α)
    (h : VerdictLeavesSatisfy P v) : VerdictLeavesSatisfy P v.collapse := by
  cases v with
  | value _ => exact h
  | blocked _ => trivial
  | ask q y n =>
      rcases h with ⟨hy, hn⟩
      unfold Verdict.collapse
      cases y with
      | value x =>
          cases n with
          | value z =>
              dsimp only
              split
              · exact hy
              · exact ⟨hy, hn⟩
          | blocked b =>
              dsimp only
              split
              · exact collapseWith_leaves P (.value x) [(q, true)] hy
              · exact ⟨collapseWith_leaves P (.value x) [(q, true)] hy,
                       collapseWith_leaves P (.blocked b) [(q, false)] hn⟩
          | ask q2 y2 n2 =>
              dsimp only
              split
              · exact collapseWith_leaves P (.value x) [(q, true)] hy
              · exact ⟨collapseWith_leaves P (.value x) [(q, true)] hy,
                       collapseWith_leaves P (.ask q2 y2 n2) [(q, false)] hn⟩
      | blocked b =>
          dsimp only
          split
          · exact collapseWith_leaves P (.blocked b) [(q, true)] hy
          · exact ⟨collapseWith_leaves P (.blocked b) [(q, true)] hy,
                   collapseWith_leaves P n [(q, false)] hn⟩
      | ask q1 y1 n1 =>
          dsimp only
          split
          · exact collapseWith_leaves P (.ask q1 y1 n1) [(q, true)] hy
          · exact ⟨collapseWith_leaves P (.ask q1 y1 n1) [(q, true)] hy,
                   collapseWith_leaves P n [(q, false)] hn⟩

/-- Property that a `DttWhtResult` satisfies `effectiveRateBps ≤ domesticRateBps` and exact `Rat` bound. -/
def WhtLeDomestic (res : DttWhtResult) : Prop :=
  res.effectiveRateBps ≤ res.domesticRateBps ∧ res.effectiveRate ≤ bpsToRat res.domesticRateBps

private theorem mkWhtResult_le_domestic {eff dom : Nat} (h : eff ≤ dom)
    (cap : Option Nat) (basis : AppliedWhtBasis) :
    WhtLeDomestic (mkWhtResult eff dom cap basis) :=
  ⟨h, bpsToRat_le_of_le h⟩

private theorem applyEffectiveDttCore_leaves_le_domestic (req : DttWhtRequest) (entry : DttEntry)
    (certValid : Option Bool) (domBps : Nat) :
    VerdictLeavesSatisfy WhtLeDomestic (applyEffectiveDttCore req entry certValid domBps) := by
  unfold applyEffectiveDttCore
  dsimp only
  split
  · exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
  · cases certValid with
    | none => trivial
    | some cb =>
        cases cb with
        | false => exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
        | true =>
            cases req.beneficialOwner with
            | none => trivial
            | some bo =>
                cases bo with
                | false => exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
                | true =>
                    apply bindVerdict_leaves
                    intro pptOk
                    split
                    · exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
                    · exact mkWhtResult_le_domestic (Nat.min_le_left _ _) _ _

private theorem applyRegistryDtt_leaves_le_domestic (req : DttWhtRequest) (optEntry : Option DttEntry)
    (certValid : Option Bool) (domBps : Nat) :
    VerdictLeavesSatisfy WhtLeDomestic (applyRegistryDtt req optEntry certValid domBps) := by
  unfold applyRegistryDtt
  cases optEntry with
  | none => exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
  | some entry =>
      dsimp only
      split
      · exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
      · cases entry.status with
        | active => exact applyEffectiveDttCore_leaves_le_domestic req entry certValid domBps
        | suspended _ _ _ =>
            dsimp only
            split
            · exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
            · exact applyEffectiveDttCore_leaves_le_domestic req entry certValid domBps

/-- UNIVERSAL THEOREM: Across ALL 90 bilateral treaties and ALL valid inputs, EVERY `.value` leaf of
    `evalNormalEffectiveWht` satisfies `res.effectiveRateBps ≤ res.domesticRateBps` and
    `res.effectiveRate ≤ bpsToRat res.domesticRateBps`! -/
theorem evalNormalEffectiveWht_leaves_le_domestic (req : DttWhtRequest) (optEntry : Option DttEntry)
    (zone : TitleVI_Gold.ResidencyZone) (hasEffectiveDtt : Bool) (certValid : Option Bool) :
    VerdictLeavesSatisfy WhtLeDomestic
      (evalNormalEffectiveWht req optEntry zone hasEffectiveDtt certValid) := by
  unfold evalNormalEffectiveWht
  apply bindVerdict_leaves
  intro domBps
  split
  · exact mkWhtResult_le_domestic (Nat.zero_le _) _ _
  · cases req.directiveClaim with
    | none => exact applyRegistryDtt_leaves_le_domestic req optEntry certValid domBps
    | parentSubEU _ =>
        apply collapse_leaves
        apply bindVerdict_leaves
        intro exempt
        split
        · exact mkWhtResult_le_domestic (Nat.zero_le _) _ _
        · exact applyRegistryDtt_leaves_le_domestic req optEntry certValid domBps
    | parentSubEEA _ =>
        apply collapse_leaves
        apply bindVerdict_leaves
        intro exempt
        split
        · exact mkWhtResult_le_domestic (Nat.zero_le _) _ _
        · exact applyRegistryDtt_leaves_le_domestic req optEntry certValid domBps
    | interestRoyaltiesEU ir =>
        apply collapse_leaves
        apply bindVerdict_leaves
        intro exempt
        split
        · cases ir.armsLength with
          | whollyArmsLength => exact mkWhtResult_le_domestic (Nat.zero_le _) _ _
          | splitUnknown => trivial
          | cappedAt _ => exact mkWhtResult_le_domestic (Nat.zero_le _) _ _
        · exact applyRegistryDtt_leaves_le_domestic req optEntry certValid domBps

/-- UNIVERSAL MASTER THEOREM (`Art. 230(2)` most-favorable-rate guarantee):
    For EVERY request `req` (including every valid active bilateral treaty + certificate + non-abusive PPT,
    EU Directives, specific exemptions, and suspended/fallback cases), whenever `evalEffectiveWht req = .value res`,
    BOTH `res.effectiveRateBps ≤ res.domesticRateBps` AND `res.effectiveRate ≤ bpsToRat res.domesticRateBps` hold! -/
theorem effectiveWht_le_domestic_universal (req : DttWhtRequest) (res : DttWhtResult)
    (h : evalEffectiveWht req = .value res) :
    res.effectiveRateBps ≤ res.domesticRateBps ∧
    res.effectiveRate ≤ bpsToRat res.domesticRateBps := by
  have hleaves : VerdictLeavesSatisfy WhtLeDomestic (evalEffectiveWht req) := by
    unfold evalEffectiveWht
    split
    · trivial
    · split
      · trivial
      · dsimp only
        split
        · exact evalNormalEffectiveWht_leaves_le_domestic _ _ _ _ _
        · cases req.paymentAccountHasEOI with
          | none => trivial
          | some eoi =>
              cases eoi with
              | true => exact evalNormalEffectiveWht_leaves_le_domestic _ _ _ _ _
              | false =>
                  cases req.isArtificialTxn with
                  | none =>
                      apply collapse_leaves
                      exact ⟨mkWhtResult_le_domestic (Nat.le_refl _) _ _,
                             evalNormalEffectiveWht_leaves_le_domestic _ _ _ _ _⟩
                  | some art =>
                      cases art with
                      | true => exact mkWhtResult_le_domestic (Nat.le_refl _) _ _
                      | false => exact evalNormalEffectiveWht_leaves_le_domestic _ _ _ _ _
  rw [h] at hleaves
  exact hleaves

/-- UNIVERSAL MLI PPT BLOCKING THEOREM:
    For ANY active MLI-covered treaty `entry` in `dttRegistry`, presenting a valid residency certificate
    and beneficial ownership WITHOUT an MLI PPT determination (`mliPptPassed = none`) ALWAYS blocks
    with `.blocked (.missing [fkMliPptAssessment])`! -/
theorem applyRegistryDtt_mli_none_blocks (req : DttWhtRequest) (entry : DttEntry) (domBps : Nat)
    (hActive : entry.status = .active)
    (hInForce : ¬(req.paymentDate.serial < entry.inForceDay))
    (hNotGrossUp : req.payerBearsTax = false)
    (hBO : req.beneficialOwner = some true)
    (hMli : entry.mliCovered = true)
    (hPptNone : req.mliPptPassed = none) :
    applyRegistryDtt req (some entry) (some true) domBps =
      .blocked (.missing [fkMliPptAssessment]) := by
  unfold applyRegistryDtt applyEffectiveDttCore
  simp [hInForce, hActive, hNotGrossUp, hBO, hMli, hPptNone, bindVerdict]

/-- UNIVERSAL SUSPENDED TREATY FALLBACK THEOREM:
    For ANY suspended treaty (`RU` from `2024-10-14`, `BY` from `2024-11-12`) on a payment day
    `≥ sinceDay`, `applyRegistryDtt` ALWAYS falls back to the domestic rate `domBps`! -/
theorem applyRegistryDtt_suspended_falls_back_to_domestic (req : DttWhtRequest) (entry : DttEntry)
    (sinceDay : Day) (omae : String) (sha : Nat) (certValid : Option Bool) (domBps : Nat)
    (hSusp : entry.status = .suspended sinceDay omae sha)
    (hInForce : ¬(req.paymentDate.serial < entry.inForceDay))
    (hAfterSusp : sinceDay ≤ req.paymentDate.serial) :
    applyRegistryDtt req (some entry) certValid domBps =
      .value (mkWhtResult domBps domBps none (.domesticFallbackTreatySuspended entry.iso2)) := by
  unfold applyRegistryDtt
  simp [hInForce, hSusp, hAfterSusp]

/-! ### Concrete Kernel-Verified DTT + WHT Scenarios -/

private def sampleValidCert2026 : TitleVI_Gold.CertEvidence :=
  .document
    { formalitiesMet := true
      covered := ⟨ymd 2026 1 1, some (ymd 2027 1 1)⟩
      presented := ⟨2026, 2, 1, by decide⟩
      residencyUnchangedNextYear := true }

private def sampleValidCert2024 : TitleVI_Gold.CertEvidence :=
  .document
    { formalitiesMet := true
      covered := ⟨ymd 2024 1 1, some (ymd 2025 1 1)⟩
      presented := ⟨2024, 1, 15, by decide⟩
      residencyUnchangedNextYear := true }

private def sampleValidCert2025 : TitleVI_Gold.CertEvidence :=
  .document
    { formalitiesMet := true
      covered := ⟨ymd 2025 1 1, some (ymd 2026 1 1)⟩
      presented := ⟨2025, 2, 1, by decide⟩
      residencyUnchangedNextYear := true }

private def mkBaseWhtReq (iso2 : String) (cat : DttIncomeCategory)
    (payDate : TitleVI_Gold.CivilDate) (cert : TitleVI_Gold.CertEvidence)
    (ppt : Option Bool) : DttWhtRequest :=
  { txnId := 100
    partnerIso2 := iso2
    incomeCategory := cat
    beneficiaryKind := .legalPerson
    paymentDate := payDate
    asOfDay := payDate.serial
    dividendTiming := none
    taxResidencyCert := cert
    mliPptPassed := ppt
    paymentAccountHasEOI := some true
    isArtificialTxn := some false
    payerBearsTax := false
    beneficialOwner := some true
    holdingLeg := none
    isReitDistribution := false
    isPensionOrGovRecipient := false
    isSovereignOrCentralBank := false
    qualifiesReducedInterest := false
    qualifiesReducedRoyalty := false
    hasRomanianPE := false
    directiveClaim := .none
    specificExemption := .none }

/-- Verified scenarios across suspended treaties (`RU`/`BY`), new 2025-2026 treaties (`LI`/`AD`/`GB`),
    MLI PPT blocking, 3-tier dividends (`NL`), `Art. 230(2)` most-favorable-rate (`GR`/`PH`),
    commissions (`EE` 2% vs `DE` 0% Art. 7), and `Art. 224(4)(c)` 50% anti-haven! -/
theorem dtt_wht_scenarios_verified :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    let d2025 : TitleVI_Gold.CivilDate := ⟨2025, 6, 1, by decide⟩
    let d2025Dec31 : TitleVI_Gold.CivilDate := ⟨2025, 12, 31, by decide⟩
    let dRuBefore : TitleVI_Gold.CivilDate := ⟨2024, 10, 13, by decide⟩
    let leg10Pct2024 : TitleVI_Gold.HoldingLeg := ⟨10, 100, by omega, ⟨2024, 1, 1, by decide⟩⟩
    let leg25Pct2024 : TitleVI_Gold.HoldingLeg := ⟨25, 100, by omega, ⟨2024, 1, 1, by decide⟩⟩
    -- 1. RU suspended post-2024-10-14 vs active pre-suspension
    evalEffectiveWht (mkBaseWhtReq "RU" .dividends d2026 sampleValidCert2026 none) =
      .value (mkWhtResult bps1600 bps1600 none (.domesticFallbackTreatySuspended "RU")) ∧
    evalEffectiveWht (mkBaseWhtReq "RU" .royalties dRuBefore sampleValidCert2024 none) =
      .value (mkWhtResult 1000 bps1600 (some 1000) (.dttCapApplied "RU")) ∧
    -- 2. BY suspended post-2024-11-12 (10% domestic in 2025 vs 16% domestic in 2026)
    evalEffectiveWht (mkBaseWhtReq "BY" .dividends d2025 sampleValidCert2025 none) =
      .value (mkWhtResult bps1000 bps1000 none (.domesticFallbackTreatySuspended "BY")) ∧
    evalEffectiveWht (mkBaseWhtReq "BY" .dividends d2026 sampleValidCert2026 none) =
      .value (mkWhtResult bps1600 bps1600 none (.domesticFallbackTreatySuspended "BY")) ∧
    -- 3. GB (New UK 2026): bilateral Art. 27 PPT blocks on none, passes on some true (5%, 0%, 15% REIT)
    evalEffectiveWht (mkBaseWhtReq "GB" .dividends d2026 sampleValidCert2026 none) =
      .blocked (.missing [fkMliPptAssessment]) ∧
    evalEffectiveWht (mkBaseWhtReq "GB" .dividends d2026 sampleValidCert2026 (some true)) =
      .value (mkWhtResult 500 bps1600 (some 500) (.dttCapApplied "GB")) ∧
    evalEffectiveWht { mkBaseWhtReq "GB" .dividends d2026 sampleValidCert2026 (some true) with
        holdingLeg := some leg10Pct2024 } =
      .value (mkWhtResult 0 bps1600 (some 0) (.dttCapApplied "GB")) ∧
    evalEffectiveWht { mkBaseWhtReq "GB" .dividends d2026 sampleValidCert2026 (some true) with
        isReitDistribution := true } =
      .value (mkWhtResult 1500 bps1600 (some 1500) (.dttCapApplied "GB")) ∧
    -- 4. AD (Andorra 2026): not in force on 2025-12-31, active on 2026-06-01 (non-MLI)
    evalEffectiveWht (mkBaseWhtReq "AD" .dividends d2025Dec31 sampleValidCert2025 none) =
      .value (mkWhtResult bps1000 bps1000 none (.domesticFallbackTreatyNotYetInForce "AD")) ∧
    evalEffectiveWht { mkBaseWhtReq "AD" .dividends d2026 sampleValidCert2026 (some true) with
        holdingLeg := some leg10Pct2024 } =
      .value (mkWhtResult 0 bps1600 (some 0) (.dttCapApplied "AD")) ∧
    -- 5. LI (Liechtenstein 2025): active in 2025 (non-MLI)
    evalEffectiveWht { mkBaseWhtReq "LI" .dividends d2025 sampleValidCert2025 (some true) with
        holdingLeg := some leg10Pct2024 } =
      .value (mkWhtResult 0 bps1000 (some 0) (.dttCapApplied "LI")) ∧
    -- 6. NL 3-tier dividends: 15% general, 5% @ 10%, 0% @ 25%
    evalEffectiveWht { mkBaseWhtReq "NL" .dividends d2026 sampleValidCert2026 (some true) with
        holdingLeg := some leg10Pct2024 } =
      .value (mkWhtResult 500 bps1600 (some 500) (.dttCapApplied "NL")) ∧
    evalEffectiveWht { mkBaseWhtReq "NL" .dividends d2026 sampleValidCert2026 (some true) with
        holdingLeg := some leg25Pct2024 } =
      .value (mkWhtResult 0 bps1600 (some 0) (.dttCapApplied "NL")) ∧
    -- 7. Most-favorable-rate: GR 25% div cap & PH 25% roy cap yield 16% domestic!
    evalEffectiveWht (mkBaseWhtReq "GR" .dividends d2026 sampleValidCert2026 (some true)) =
      .value (mkWhtResult bps1600 bps1600 (some 2500) (.domesticMoreFavorableThanDtt "GR")) ∧
    evalEffectiveWht (mkBaseWhtReq "PH" .royalties d2026 sampleValidCert2026 none) =
      .value (mkWhtResult bps1600 bps1600 (some 2500) (.domesticMoreFavorableThanDtt "PH")) ∧
    -- 8. Commissions: EE 2% distinct cap vs DE 0% Art. 7 Business Profits
    evalEffectiveWht (mkBaseWhtReq "EE" .commissions d2026 sampleValidCert2026 none) =
      .value (mkWhtResult 200 bps1600 (some 200) (.dttCapApplied "EE")) ∧
    evalEffectiveWht (mkBaseWhtReq "DE" .commissions d2026 sampleValidCert2026 none) =
      .value (mkWhtResult 0 bps1600 (some 0) (.dttBusinessProfitsZeroArt7 "DE")) ∧
    -- 9. Anti-haven 50% overrides active DE treaty on interest, but NOT on dividends!
    evalEffectiveWht { mkBaseWhtReq "DE" .interest d2026 sampleValidCert2026 none with
        paymentAccountHasEOI := some false, isArtificialTxn := some true } =
      .value (mkWhtResult bps5000 bps5000 none .antiHaven50PctArt224_4_c) ∧
    evalEffectiveWht { mkBaseWhtReq "DE" .dividends d2026 sampleValidCert2026 none with
        paymentAccountHasEOI := some false, isArtificialTxn := some true } =
      .value (mkWhtResult 1600 bps1600 none .domesticFallbackNoTreaty) := by
  decide +kernel

/-- Verified EU Directives (`TitleVI_Gold` integration) & `Art. 224(4)(c^1)` 10% individual EU/DTT scenarios:
    1. EU Parent-Subsidiary Directive (`Art. 229(1)(c)`): DE corporate parent holding `10%` for `≥1 year`
       yields `0%` (improving on DE DTT `5%` reduced / `15%` general)!
    2. EEA Parent-Subsidiary Directive (`Art. 229(1)(c^1)`): NO corporate parent holding `10%` for `≥1 year`
       yields `0%` (improving on NO DTT `5%` reduced)!
    3. EU Interest & Royalties Directive (`Cap. V Arts. 255–264`): FR associated company holding `25%` for `≥2 years`
       on royalties yields `0%` (improving on FR DTT `10%`)!
    4. `Art. 224(4)(c^1)` 10% domestic individual EU rate: FR individual receiving royalties with valid cert
       gets `10%` domestic (`domBps = 1000`), matching FR DTT `10%` (`domesticMoreFavorableThanDtt`)! -/
theorem dtt_eu_directives_and_art224_c1_verified :
    let d2026 : TitleVI_Gold.CivilDate := ⟨2026, 6, 1, by decide⟩
    let leg10Pct2024 : TitleVI_Gold.HoldingLeg := ⟨10, 100, by omega, ⟨2024, 1, 1, by decide⟩⟩
    let leg25Pct2023 : TitleVI_Gold.HoldingLeg := ⟨25, 100, by omega, ⟨2023, 1, 1, by decide⟩⟩
    let psEu : TitleVI_Gold.ParentSubEUInfo :=
      { stake := some leg10Pct2024
        qualifyingLegalForm := true
        beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true
        recipientOrTaxedEUPE := true
        payerQualifyingFormAndProfitTax := true
        beneficiarySelfDeclaration := some true
        isGenuineArrangement := some true }
    let psEea : TitleVI_Gold.ParentSubEEAInfo :=
      { stake := some leg10Pct2024
        meetsArt43BeneficiaryConditions := some true
        payerQualifyingFormAndProfitTax := true
        beneficiarySelfDeclaration := some true }
    let irEu : TitleVI_Gold.InterestRoyaltiesInfo :=
      { association := some (.beneficiaryHoldsPayer leg25Pct2023)
        isBeneficialOwner := true
        bothEUCompaniesAnnexFormAndTax := true
        noThirdStatePEInvolved := true
        attestationValidAtAssessment := some true
        excludedHybridOrOver50Yr := false
        noFraudOrAbuse := some true
        armsLength := .whollyArmsLength }
    evalEffectiveWht { mkBaseWhtReq "DE" .dividends d2026 sampleValidCert2026 none with
        directiveClaim := .parentSubEU psEu } =
      .value (mkWhtResult bps0 bps1600 none .exemptParentSubEUArt229_1_c) ∧
    evalEffectiveWht { mkBaseWhtReq "NO" .dividends d2026 sampleValidCert2026 (some true) with
        directiveClaim := .parentSubEEA psEea } =
      .value (mkWhtResult bps0 bps1600 none .exemptParentSubEEAArt229_1_c1) ∧
    evalEffectiveWht { mkBaseWhtReq "FR" .royalties d2026 sampleValidCert2026 (some true) with
        directiveClaim := .interestRoyaltiesEU irEu } =
      .value (mkWhtResult bps0 bps1600 none .exemptInterestRoyaltiesCapV) ∧
    evalEffectiveWht { mkBaseWhtReq "FR" .royalties d2026 sampleValidCert2026 (some true) with
        beneficiaryKind := .naturalPerson } =
      .value (mkWhtResult bps1000 bps1000 (some 1000) (.domesticMoreFavorableThanDtt "FR")) := by
  decide +kernel

/-!
## 4. EU Social Security Coordination (`Reg. 883/2004` Arts. 11–13, 16 & `Reg. 987/2009` Art. 14)

Formalizes verbatim from EUR-Lex consolidated `2026-11-01` (`CELEX:02004R0883-20261101` and
`CELEX:02009R0987-20261101`):
- **Single-legislation principle (`Art. 11(1)`)**: every determination yields a unique `CoordMemberState`.
- **General rules (`Art. 11(3)-(5)`)**: `lex loci laboris`, civil servants, Art. 65 unemployment,
  armed/civilian service, residual residence, seafarer flag-state (+ residence-remuneration exception),
  and flight/cabin crew home base.
- **Posting (`Art. 12(1)-(3)` & `Reg. 987/2009 Art. 14(1),(1a),(2)-(4)`)**:
  - `≤ 24 months`, non-replacement (plus `Art. 12(3)` incomplete-work replacement within `≤ 24m` combined),
  - Home-state substantial employer link (`Art. 14(2)`) & direct relationship,
  - `≥ 3 months` prior home affiliation (`Art. 14(1)` / `Art. 14(3)` M7),
  - `2-month` cooling-off period after 24m posting (`Art. 14(1a)` M7),
  - `Art. 16(1)` bilateral mutual agreement derogation (e.g., extending A1 posting beyond 24 months).
- **Multi-state activity (`Art. 13(1)-(5)` & `Reg. 987/2009 Art. 14(5)-(12)`)**:
  - Marginal activities `< 5%` (`< 500 bps`) disregarded (`Art. 14(5b)`),
  - Substantial part in residence state `≥ 25%` (`≥ 2500 bps`, `Art. 14(8)`),
  - Full `Art. 13(1)(b)(i)-(iv)` employer registered-office tie-breakers + `Art. 14(11)` non-EU employer
    + `Art. 14(12)` non-EU resident deemed residence,
  - `Art. 13(2)` self-employed residence vs centre of interest,
  - `Art. 13(3)` employed priority over self-employed, `Art. 13(4)` civil servant priority,
    `Art. 13(4a)` unemployment benefit priority (M10),
  - `Art. 13(5)` single-state treatment & `Art. 14(10)` 24-month reassessment validity.
- **A1 Verdict Linkage into Romanian `Payroll_Gold` CAS (`25%`) / CASS (`10%`) / CAM (`2.25%`) applicability**.
-/

/-- All 31 EU / EEA / Switzerland Member States coordinated under Reg. (EC) No 883/2004. -/
inductive CoordMemberState where
  | RO | AT | BE | BG | HR | CY | CZ | DK | EE | FI | FR | DE | GR | HU
  | IE | IT | LV | LT | LU | MT | NL | PL | PT | SK | SI | ES | SE
  | IS | LI | NO | CH
deriving DecidableEq, Repr

def CoordMemberState.toIso2 : CoordMemberState → String
  | .RO => "RO" | .AT => "AT" | .BE => "BE" | .BG => "BG" | .HR => "HR" | .CY => "CY"
  | .CZ => "CZ" | .DK => "DK" | .EE => "EE" | .FI => "FI" | .FR => "FR" | .DE => "DE"
  | .GR => "GR" | .HU => "HU" | .IE => "IE" | .IT => "IT" | .LV => "LV" | .LT => "LT"
  | .LU => "LU" | .MT => "MT" | .NL => "NL" | .PL => "PL" | .PT => "PT" | .SK => "SK"
  | .SI => "SI" | .ES => "ES" | .SE => "SE" | .IS => "IS" | .LI => "LI" | .NO => "NO"
  | .CH => "CH"

/-- Legal basis within `Reg. 883/2004` Title II & `Reg. 987/2009` Art. 14. -/
inductive Eu883LegalBasis where
  | art11_3_a_lexLociLaboris
  | art11_3_b_civilServant
  | art11_3_c_unemploymentResidence
  | art11_3_d_armedOrCivilianService
  | art11_3_e_residualResidence
  | art11_4_vesselFlagState
  | art11_4_vesselResidentRemunerated
  | art11_5_flightCrewHomeBase
  | art12_1_postedEmployed
  | art12_2_postedSelfEmployed
  | art12_3_replacementWithin24m
  | art13_1_a_multiStateEmployedResidence
  | art13_1_b_i_singleEmployerSeat
  | art13_1_b_ii_multiEmployerSingleSeat
  | art13_1_b_iii_twoStatesOtherThanResidence
  | art13_1_b_iv_multiNonResidenceSeats
  | art14_11_nonEuEmployerResidence
  | art13_2_a_multiStateSelfEmployedResidence
  | art13_2_b_centreOfInterest
  | art13_3_employedPriorityOverSelfEmployed
  | art13_4_civilServantPriority
  | art13_4a_unemploymentBenefitPriority
  | art16_1_mutualAgreement
deriving DecidableEq, Repr

/-- Activity kind for RO CAM applicability (`Art. 220^1` CF applies to employment, not pure self-employment). -/
inductive CoordActivityKind where
  | employed
  | selfEmployed
  | civilServant
  | nonActiveOrOther
deriving DecidableEq, Repr

/-- Mutual agreement derogation under `Reg. 883/2004 Art. 16(1)` (ZERO defaults). -/
structure Art16Exception where
  agreedState : CoordMemberState
  signedByBothAuthorities : Option Bool
  agreedMaxMonths : Nat
  requestedMonths : Nat
deriving DecidableEq, Repr

/-- Posting replacement status (`Reg. 883/2004 Art. 12(1), (2), (3)` — 2026 consolidated!). -/
inductive ReplacementStatus where
  | notReplacing
  | replacingCompletedOrRegular
  | replacingIncompleteWork (combinedTotalMonths : Nat)
  | unknown
deriving DecidableEq, Repr

/-- Activity share in one Member State in exact basis points (`100 bps = 1%`, `500 = 5%`, `2500 = 25%`). -/
structure StateActivitySlice where
  state : CoordMemberState
  workingTimeBps : Nat
  remunerationOrTurnoverBps : Nat
deriving DecidableEq, Repr

/-- `Reg. 987/2009 Art. 14(5b)`: marginal activity (`< 5%` working time AND `< 5%` remuneration/turnover) is disregarded. -/
def isMarginalSlice (s : StateActivitySlice) : Bool :=
  decide (s.workingTimeBps < euMarginalLtBps) &&
  decide (s.remunerationOrTurnoverBps < euMarginalLtBps)

/-- Remove all marginal (`< 5%`) state activity slices per `Art. 14(5b)`. -/
def filterNonMarginal (slices : List StateActivitySlice) : List StateActivitySlice :=
  slices.filter (fun s => !isMarginalSlice s)

/-- Total working-time basis points in state `st` across a list of slices. -/
def totalWorkingTimeBpsIn (slices : List StateActivitySlice) (st : CoordMemberState) : Nat :=
  (slices.filter (fun s => s.state == st)).foldl (fun acc s => acc + s.workingTimeBps) 0

/-- Total remuneration/turnover basis points in state `st` across a list of slices. -/
def totalRemunerationBpsIn (slices : List StateActivitySlice) (st : CoordMemberState) : Nat :=
  (slices.filter (fun s => s.state == st)).foldl (fun acc s => acc + s.remunerationOrTurnoverBps) 0

/-- `Reg. 987/2009 Art. 14(8)`: substantial part of activity in `st` iff `≥ 25%` (`≥ 2500 bps`)
    in working time and/or remuneration/turnover (computed on non-marginal slices!). -/
def isSubstantialInState (slices : List StateActivitySlice) (st : CoordMemberState) : Bool :=
  let nm := filterNonMarginal slices
  decide (euSubstantialMinBps ≤ totalWorkingTimeBpsIn nm st) ||
  decide (euSubstantialMinBps ≤ totalRemunerationBpsIn nm st)

/-- Distinct Member States appearing in a list of slices (preserving first occurrence). -/
def distinctStates : List StateActivitySlice → List CoordMemberState
  | [] => []
  | s :: rest =>
      let tail := distinctStates rest
      if tail.contains s.state then tail else s.state :: tail

/-- Determine deemed residence state under `Reg. 987/2009 Art. 14(12)` (M7) for a person residing
    outside the EU/EEA/CH: the coordinated state with the highest non-marginal working time. -/
def majorWorkingTimeState (slices : List StateActivitySlice) : Option CoordMemberState :=
  let nm := filterNonMarginal slices
  let states := distinctStates nm
  states.foldl (fun best st =>
    match best with
    | none => some st
    | some b =>
        if totalWorkingTimeBpsIn nm st > totalWorkingTimeBpsIn nm b then some st else some b) none

/-- Employer registered-office configuration under `Reg. 883/2004 Art. 13(1)(b)(i)-(iv)` & `Reg. 987/2009 Art. 14(11)`. -/
inductive EmployerSeatConfig where
  | singleEmployer (seat : CoordMemberState)
  | multipleEmployersSingleState (seat : CoordMemberState)
  | multipleEmployersTwoStatesOneResidence (otherState : CoordMemberState)
  | multipleEmployersTwoOrMoreNonResidence
  | employerOutsideEU
deriving DecidableEq, Repr

/-- Single-state general-rule cases under `Reg. 883/2004 Art. 11(3)-(5)`. -/
inductive SingleStateCase where
  | employed (workState : CoordMemberState)
  | selfEmployed (workState : CoordMemberState)
  | civilServant (adminState : CoordMemberState)
  | unemploymentArt65 (residenceState : CoordMemberState)
  | armedOrCivilianService (serviceState : CoordMemberState)
  | residualNonActive (residenceState : CoordMemberState)
  | vesselSeafarer (flagState : CoordMemberState) (remuneratingSeat : CoordMemberState) (residenceState : CoordMemberState)
  | flightOrCabinCrew (homeBaseState : CoordMemberState)
deriving DecidableEq, Repr

/-- Posted employed worker case (`Reg. 883/2004 Art. 12(1), (3)` & `Reg. 987/2009 Art. 14(1), (1a), (2)` — ZERO defaults). -/
structure PostedEmployedCase where
  homeState : CoordMemberState
  hostState : CoordMemberState
  anticipatedMonths : Nat
  employerSubstantialInHomeState : Option Bool
  directLinkMaintained : Option Bool
  priorHomeAffiliationMonths : Option Nat
  replacementStatus : ReplacementStatus
  coolingOffSatisfied : Option Bool
  art16Derogation : Option Art16Exception
deriving DecidableEq, Repr

/-- Posted self-employed worker case (`Reg. 883/2004 Art. 12(2), (3)` & `Reg. 987/2009 Art. 14(1a), (3), (4)` — ZERO defaults). -/
structure PostedSelfEmployedCase where
  homeState : CoordMemberState
  hostState : CoordMemberState
  anticipatedMonths : Nat
  similarActivity : Option Bool
  priorHomeActivityMonths : Option Nat
  maintainsHomeInfrastructure : Option Bool
  replacementStatus : ReplacementStatus
  coolingOffSatisfied : Option Bool
  art16Derogation : Option Art16Exception
deriving DecidableEq, Repr

/-- Multi-state employed worker case (`Reg. 883/2004 Art. 13(1)` & `Reg. 987/2009 Art. 14(5),(5b),(8),(10)-(12)` — ZERO defaults). -/
structure MultiStateEmployedCase where
  residenceState : Option CoordMemberState
  activitySlices : List StateActivitySlice
  employerSeats : EmployerSeatConfig
  art16Derogation : Option Art16Exception
deriving DecidableEq, Repr

/-- Multi-state self-employed worker case (`Reg. 883/2004 Art. 13(2)` & `Reg. 987/2009 Art. 14(5b),(6),(8),(9),(12)` — ZERO defaults). -/
structure MultiStateSelfEmployedCase where
  residenceState : Option CoordMemberState
  activitySlices : List StateActivitySlice
  centreOfInterest : Option CoordMemberState
  art16Derogation : Option Art16Exception
deriving DecidableEq, Repr

/-- Combined employed + self-employed across Member States (`Reg. 883/2004 Art. 13(3)` — ZERO defaults). -/
structure MixedEmployedSelfEmployedCase where
  employedCase : MultiStateEmployedCase
  selfEmployedSlices : List StateActivitySlice
  art16Derogation : Option Art16Exception
deriving DecidableEq, Repr

/-- Top-level EU Regulation 883/2004 social security coordination scenario. -/
inductive Eu883Scenario where
  | singleState (c : SingleStateCase) (art16 : Option Art16Exception)
  | postedEmployed (c : PostedEmployedCase)
  | postedSelfEmployed (c : PostedSelfEmployedCase)
  | multiStateEmployed (c : MultiStateEmployedCase)
  | multiStateSelfEmployed (c : MultiStateSelfEmployedCase)
  | mixedEmployedAndSelfEmployed (c : MixedEmployedSelfEmployedCase)
  | civilServantPlusOther (adminState : CoordMemberState) (art16 : Option Art16Exception)
  | activityPlusUnemploymentBenefit (benefitPayingState : CoordMemberState) (activityKind : CoordActivityKind) (art16 : Option Art16Exception)
deriving DecidableEq, Repr

/-- Result of an EU Regulation 883/2004 applicable-legislation determination (unique `applicableState`, Art. 11(1)!). -/
structure Eu883Determination where
  applicableState : CoordMemberState
  legalBasis : Eu883LegalBasis
  activityKind : CoordActivityKind
  a1Required : Bool
  maxValidityMonths : Option Nat
deriving DecidableEq, Repr

/-- Evaluate optional `Art. 16(1)` mutual agreement exception (returns `some det` if valid agreement overrides). -/
def evalArt16Override (opt : Option Art16Exception) (kind : CoordActivityKind) :
    Verdict (Option Eu883Determination) :=
  match opt with
  | none => .value none
  | some ex =>
      match ex.signedByBothAuthorities with
      | none => .blocked (.missing [fkArt16Agreement])
      | some false => .value none
      | some true =>
          if ex.requestedMonths ≤ ex.agreedMaxMonths then
            .value (some
              { applicableState := ex.agreedState
                legalBasis := .art16_1_mutualAgreement
                activityKind := kind
                a1Required := true
                maxValidityMonths := some ex.agreedMaxMonths })
          else
            .value none

/-- Evaluate `Reg. 883/2004 Art. 13(1)` multi-state employed activity (with `Art. 14(5b)` `<5%` marginal
    disregard, `Art. 14(8)` `≥25%` substantial check, `Art. 14(11)` non-EU employer, and `Art. 14(12)` non-EU residence). -/
def evalMultiStateEmployedCore (c : MultiStateEmployedCase) (fromArt13_3 : Bool) : Verdict Eu883Determination :=
  let nm := filterNonMarginal c.activitySlices
  let states := distinctStates nm
  match states with
  | [] => .blocked (.outOfScope 88313)
  | [singleSt] =>
      .value
        { applicableState := singleSt
          legalBasis := if fromArt13_3 then .art13_3_employedPriorityOverSelfEmployed else .art11_3_a_lexLociLaboris
          activityKind := .employed
          a1Required := fromArt13_3
          maxValidityMonths := if fromArt13_3 then some euArt13MaxValidityMonths else none }
  | _ :: _ :: _ =>
      let effResOpt : Option CoordMemberState :=
        match c.residenceState with
        | some r => some r
        | none => majorWorkingTimeState nm
      match effResOpt with
      | none => .blocked (.outOfScope 88313)
      | some resSt =>
          if isSubstantialInState nm resSt then
            .value
              { applicableState := resSt
                legalBasis := .art13_1_a_multiStateEmployedResidence
                activityKind := .employed
                a1Required := true
                maxValidityMonths := some euArt13MaxValidityMonths }
          else
            match c.employerSeats with
            | .singleEmployer seat =>
                .value
                  { applicableState := seat
                    legalBasis := .art13_1_b_i_singleEmployerSeat
                    activityKind := .employed
                    a1Required := true
                    maxValidityMonths := some euArt13MaxValidityMonths }
            | .multipleEmployersSingleState seat =>
                .value
                  { applicableState := seat
                    legalBasis := .art13_1_b_ii_multiEmployerSingleSeat
                    activityKind := .employed
                    a1Required := true
                    maxValidityMonths := some euArt13MaxValidityMonths }
            | .multipleEmployersTwoStatesOneResidence otherSt =>
                .value
                  { applicableState := otherSt
                    legalBasis := .art13_1_b_iii_twoStatesOtherThanResidence
                    activityKind := .employed
                    a1Required := true
                    maxValidityMonths := some euArt13MaxValidityMonths }
            | .multipleEmployersTwoOrMoreNonResidence =>
                .value
                  { applicableState := resSt
                    legalBasis := .art13_1_b_iv_multiNonResidenceSeats
                    activityKind := .employed
                    a1Required := true
                    maxValidityMonths := some euArt13MaxValidityMonths }
            | .employerOutsideEU =>
                .value
                  { applicableState := resSt
                    legalBasis := .art14_11_nonEuEmployerResidence
                    activityKind := .employed
                    a1Required := true
                    maxValidityMonths := some euArt13MaxValidityMonths }

/-- Master EU Regulation 883/2004 (Arts. 11–13, 16) & Implementing Regulation 987/2009 (Art. 14) evaluator. -/
def evalEu883Coordination (sc : Eu883Scenario) : Verdict Eu883Determination :=
  match sc with
  | .singleState c art16 =>
      let kind : CoordActivityKind :=
        match c with
        | .employed _ | .vesselSeafarer _ _ _ | .flightOrCabinCrew _ => .employed
        | .selfEmployed _ => .selfEmployed
        | .civilServant _ => .civilServant
        | .unemploymentArt65 _ | .armedOrCivilianService _ | .residualNonActive _ => .nonActiveOrOther
      bindVerdict (evalArt16Override art16 kind) fun ov =>
        match ov with
        | some det => .value det
        | none =>
            match c with
            | .employed st =>
                .value ⟨st, .art11_3_a_lexLociLaboris, .employed, false, none⟩
            | .selfEmployed st =>
                .value ⟨st, .art11_3_a_lexLociLaboris, .selfEmployed, false, none⟩
            | .civilServant st =>
                .value ⟨st, .art11_3_b_civilServant, .civilServant, false, none⟩
            | .unemploymentArt65 st =>
                .value ⟨st, .art11_3_c_unemploymentResidence, .nonActiveOrOther, false, none⟩
            | .armedOrCivilianService st =>
                .value ⟨st, .art11_3_d_armedOrCivilianService, .nonActiveOrOther, false, none⟩
            | .residualNonActive st =>
                .value ⟨st, .art11_3_e_residualResidence, .nonActiveOrOther, false, none⟩
            | .vesselSeafarer flagSt remSeat resSt =>
                if remSeat != flagSt && resSt == remSeat then
                  .value ⟨remSeat, .art11_4_vesselResidentRemunerated, .employed, true, none⟩
                else
                  .value ⟨flagSt, .art11_4_vesselFlagState, .employed, false, none⟩
            | .flightOrCabinCrew baseSt =>
                .value ⟨baseSt, .art11_5_flightCrewHomeBase, .employed, true, none⟩
  | .postedEmployed c =>
      bindVerdict (evalArt16Override c.art16Derogation .employed) fun ov =>
        match ov with
        | some det => .value det
        | none =>
            let fallbackHost : Verdict Eu883Determination :=
              .value ⟨c.hostState, .art11_3_a_lexLociLaboris, .employed, false, none⟩
            if c.anticipatedMonths > euPostingMaxMonths then fallbackHost
            else if c.employerSubstantialInHomeState == some false then fallbackHost
            else if c.directLinkMaintained == some false then fallbackHost
            else if c.coolingOffSatisfied == some false then fallbackHost
            else if (match c.priorHomeAffiliationMonths with | some m => decide (m < euPriorAffiliationMinMonths) | none => false) then
              fallbackHost
            else if c.replacementStatus == .replacingCompletedOrRegular then fallbackHost
            else if (match c.replacementStatus with | .replacingIncompleteWork tot => decide (tot > euPostingMaxMonths) | _ => false) then
              fallbackHost
            else
              match c.employerSubstantialInHomeState with
              | none => .blocked (.missing [fkPostingHomeEmployerActive])
              | some false => fallbackHost
              | some true =>
                  match c.directLinkMaintained with
                  | none => .blocked (.missing [fkPostingDirectLink])
                  | some false => fallbackHost
                  | some true =>
                      match c.priorHomeAffiliationMonths with
                      | none => .blocked (.missing [fkPostingPriorAffiliation])
                      | some _ =>
                          match c.coolingOffSatisfied with
                          | none => .blocked (.missing [fkPostingCoolingOff])
                          | some false => fallbackHost
                          | some true =>
                              match c.replacementStatus with
                              | .unknown => .blocked (.missing [fkPostingNonReplacement])
                              | .replacingCompletedOrRegular => fallbackHost
                              | .notReplacing =>
                                  .value ⟨c.homeState, .art12_1_postedEmployed, .employed, true, some euPostingMaxMonths⟩
                              | .replacingIncompleteWork _ =>
                                  .value ⟨c.homeState, .art12_3_replacementWithin24m, .employed, true, some euPostingMaxMonths⟩
  | .postedSelfEmployed c =>
      bindVerdict (evalArt16Override c.art16Derogation .selfEmployed) fun ov =>
        match ov with
        | some det => .value det
        | none =>
            let fallbackHost : Verdict Eu883Determination :=
              .value ⟨c.hostState, .art11_3_a_lexLociLaboris, .selfEmployed, false, none⟩
            if c.anticipatedMonths > euPostingMaxMonths then fallbackHost
            else if c.similarActivity == some false then fallbackHost
            else if c.maintainsHomeInfrastructure == some false then fallbackHost
            else if c.coolingOffSatisfied == some false then fallbackHost
            else if (match c.priorHomeActivityMonths with | some m => decide (m < euPriorAffiliationMinMonths) | none => false) then
              fallbackHost
            else if c.replacementStatus == .replacingCompletedOrRegular then fallbackHost
            else if (match c.replacementStatus with | .replacingIncompleteWork tot => decide (tot > euPostingMaxMonths) | _ => false) then
              fallbackHost
            else
              match c.similarActivity with
              | none => .blocked (.missing [fkSelfEmpSimilarActivity])
              | some false => fallbackHost
              | some true =>
                  match c.maintainsHomeInfrastructure with
                  | none => .blocked (.missing [fkSelfEmpHomeInfrastructure])
                  | some false => fallbackHost
                  | some true =>
                      match c.priorHomeActivityMonths with
                      | none => .blocked (.missing [fkPostingPriorAffiliation])
                      | some _ =>
                          match c.coolingOffSatisfied with
                          | none => .blocked (.missing [fkPostingCoolingOff])
                          | some false => fallbackHost
                          | some true =>
                              match c.replacementStatus with
                              | .unknown => .blocked (.missing [fkPostingNonReplacement])
                              | .replacingCompletedOrRegular => fallbackHost
                              | .notReplacing =>
                                  .value ⟨c.homeState, .art12_2_postedSelfEmployed, .selfEmployed, true, some euPostingMaxMonths⟩
                              | .replacingIncompleteWork _ =>
                                  .value ⟨c.homeState, .art12_3_replacementWithin24m, .selfEmployed, true, some euPostingMaxMonths⟩
  | .multiStateEmployed c =>
      bindVerdict (evalArt16Override c.art16Derogation .employed) fun ov =>
        match ov with
        | some det => .value det
        | none => evalMultiStateEmployedCore c false
  | .multiStateSelfEmployed c =>
      bindVerdict (evalArt16Override c.art16Derogation .selfEmployed) fun ov =>
        match ov with
        | some det => .value det
        | none =>
            let nm := filterNonMarginal c.activitySlices
            match distinctStates nm with
            | [] => .blocked (.outOfScope 88313)
            | [singleSt] =>
                .value ⟨singleSt, .art11_3_a_lexLociLaboris, .selfEmployed, false, none⟩
            | _ :: _ :: _ =>
                let effResOpt := match c.residenceState with | some r => some r | none => majorWorkingTimeState nm
                match effResOpt with
                | none => .blocked (.outOfScope 88313)
                | some resSt =>
                    if isSubstantialInState nm resSt then
                      .value ⟨resSt, .art13_2_a_multiStateSelfEmployedResidence, .selfEmployed, true, some euArt13MaxValidityMonths⟩
                    else
                      match c.centreOfInterest with
                      | none => .blocked (.missing [fkCentreOfInterest])
                      | some coi =>
                          .value ⟨coi, .art13_2_b_centreOfInterest, .selfEmployed, true, some euArt13MaxValidityMonths⟩
  | .mixedEmployedAndSelfEmployed c =>
      bindVerdict (evalArt16Override c.art16Derogation .employed) fun ov =>
        match ov with
        | some det => .value det
        | none => evalMultiStateEmployedCore c.employedCase true
  | .civilServantPlusOther adminSt art16 =>
      bindVerdict (evalArt16Override art16 .civilServant) fun ov =>
        match ov with
        | some det => .value det
        | none => .value ⟨adminSt, .art13_4_civilServantPriority, .civilServant, true, some euArt13MaxValidityMonths⟩
  | .activityPlusUnemploymentBenefit benefitSt kind art16 =>
      bindVerdict (evalArt16Override art16 kind) fun ov =>
        match ov with
        | some det => .value det
        | none => .value ⟨benefitSt, .art13_4a_unemploymentBenefitPriority, kind, true, some euArt13MaxValidityMonths⟩

/-! ### A1 Verdict Linkage into Romanian CAS / CASS / CAM Applicability (`Payroll_Gold` & Title V) -/

/-- Zero statutory rate (`0/100`) for exempt social contributions when another Member State's A1 applies. -/
def zeroSocialRate : Rate := { num := 0, den := 100, den_pos := by omega }

/-- Romanian social security contribution obligations linked directly to `Payroll_Gold` statutory rates
    (`CAS 25%`, `CASS 10%`, `CAM 2.25%`) and `Reg. 987/2009 Art. 21` foreign-employer registration. -/
structure RoSocialObligations where
  applicableState : CoordMemberState
  legalBasis : Eu883LegalBasis
  a1CertificateRequired : Bool
  a1IssuingState : CoordMemberState
  maxValidityMonths : Option Nat
  roCasApplicable : Bool
  roCassApplicable : Bool
  roCamApplicable : Bool
  effectiveRoCasRate : Rate
  effectiveRoCassRate : Rate
  effectiveRoCamRate : Rate
  foreignEmployerArt21MandateOrRegRequired : Bool

/-- Link an EU Reg. 883/2004 determination to Romanian CAS / CASS / CAM applicability:
    - If `applicableState == .RO`: RO CAS (`25%`) & CASS (`10%`) apply, plus CAM (`2.25%`) for employed/civil-servant
      activity (`false` for pure self-employed per `Art. 220^1` CF!). If employer is established outside RO,
      `Reg. 987/2009 Art. 21` registration or D112 employee mandate is required.
    - If `applicableState ≠ .RO`:
      - When `physicalWorkInRomania = true` and `a1Required = true`, a valid foreign A1 certificate
        (`foreignA1Held = some true`, `Reg. 987/2009 Art. 5 & Art. 19(2)`) is required to exempt RO payroll;
        `foreignA1Held = none` blocks `.missing [fkForeignA1Certificate]`; `foreignA1Held = some false` falls
        back to provisional RO liability until A1 is issued!
      - When exempt under foreign legislation (verified foreign A1 or no physical work in RO),
        RO CAS / CASS / CAM are all `false` (`0%`). -/
def evalRoSocialSecurityLinkage (sc : Eu883Scenario) (physicalWorkInRomania : Bool)
    (employerOutsideRomania : Bool) (foreignA1Held : Option Bool) : Verdict RoSocialObligations :=
  bindVerdict (evalEu883Coordination sc) fun det =>
    let isEmp := det.activityKind == .employed || det.activityKind == .civilServant
    let isActiveWork := det.activityKind != .nonActiveOrOther
    let mkRoActive (basis : Eu883LegalBasis) (a1Req : Bool) (maxM : Option Nat) : RoSocialObligations :=
      { applicableState := .RO
        legalBasis := basis
        a1CertificateRequired := a1Req
        a1IssuingState := .RO
        maxValidityMonths := maxM
        roCasApplicable := isActiveWork
        roCassApplicable := isActiveWork
        roCamApplicable := isEmp
        effectiveRoCasRate := if isActiveWork then Payroll_Gold.casEmployeeRate else zeroSocialRate
        effectiveRoCassRate := if isActiveWork then Payroll_Gold.cassEmployeeRate else zeroSocialRate
        effectiveRoCamRate := if isEmp then Payroll_Gold.camEmployerRate else zeroSocialRate
        foreignEmployerArt21MandateOrRegRequired := isEmp && employerOutsideRomania }
    let mkRoExempt : RoSocialObligations :=
      { applicableState := det.applicableState
        legalBasis := det.legalBasis
        a1CertificateRequired := det.a1Required
        a1IssuingState := det.applicableState
        maxValidityMonths := det.maxValidityMonths
        roCasApplicable := false
        roCassApplicable := false
        roCamApplicable := false
        effectiveRoCasRate := zeroSocialRate
        effectiveRoCassRate := zeroSocialRate
        effectiveRoCamRate := zeroSocialRate
        foreignEmployerArt21MandateOrRegRequired := false }
    if det.applicableState == .RO then
      .value (mkRoActive det.legalBasis det.a1Required det.maxValidityMonths)
    else if physicalWorkInRomania && det.a1Required then
      match foreignA1Held with
      | none => .blocked (.missing [fkForeignA1Certificate])
      | some true => .value mkRoExempt
      | some false => .value (mkRoActive .art11_3_a_lexLociLaboris false none)
    else
      .value mkRoExempt

/-! ### Universal & Concrete EU Reg. 883/2004 + A1 Linkage Theorems -/

/-- `Art. 11(1)` Single-Legislation Principle: no scenario can simultaneously determine two distinct Member States. -/
theorem eu883_single_legislation_unique (sc : Eu883Scenario) (d1 d2 : Eu883Determination)
    (h1 : evalEu883Coordination sc = .value d1)
    (h2 : evalEu883Coordination sc = .value d2) :
    d1.applicableState = d2.applicableState := by
  rw [h1] at h2
  injection h2 with heq
  rw [heq]

/-- `Art. 11(3)(a)` Lex Loci Laboris: single-state employed or self-employed activity in `st` (without Art. 16)
    is unconditionally subject to `st`. -/
theorem eu883_lex_loci_laboris (st : CoordMemberState) :
    evalEu883Coordination (.singleState (.employed st) none) =
      .value ⟨st, .art11_3_a_lexLociLaboris, .employed, false, none⟩ ∧
    evalEu883Coordination (.singleState (.selfEmployed st) none) =
      .value ⟨st, .art11_3_a_lexLociLaboris, .selfEmployed, false, none⟩ := by
  exact ⟨rfl, rfl⟩

/-- `Art. 12(1)` Posting within `≤ 24` months retains home-state legislation (universal over `home`, `host`, `months ≤ 24`, `prior ≥ 3`). -/
theorem eu883_posting_within_24m_retains_home (home host : CoordMemberState)
    (months priorMonths : Nat) (hDur : months ≤ 24) (hPrior : 3 ≤ priorMonths) :
    evalEu883Coordination (.postedEmployed
      { homeState := home
        hostState := host
        anticipatedMonths := months
        employerSubstantialInHomeState := some true
        directLinkMaintained := some true
        priorHomeAffiliationMonths := some priorMonths
        replacementStatus := .notReplacing
        coolingOffSatisfied := some true
        art16Derogation := none }) =
      .value ⟨home, .art12_1_postedEmployed, .employed, true, some 24⟩ := by
  have h2 : ¬(priorMonths < euPriorAffiliationMinMonths) := by unfold euPriorAffiliationMinMonths; omega
  unfold evalEu883Coordination evalArt16Override bindVerdict
  simp [hDur, h2, euPostingMaxMonths]

/-- `Art. 12(1)` Posting exceeding `24` months without `Art. 16(1)` derogation ALWAYS falls back to
    host-state `lex loci laboris` (even when other posting facts are unknown!). -/
theorem eu883_posting_over_24m_falls_back_to_host (c : PostedEmployedCase)
    (hNoArt16 : c.art16Derogation = none) (hOver : 24 < c.anticipatedMonths) :
    evalEu883Coordination (.postedEmployed c) =
      .value ⟨c.hostState, .art11_3_a_lexLociLaboris, .employed, false, none⟩ := by
  have h1 : c.anticipatedMonths > euPostingMaxMonths := by unfold euPostingMaxMonths; omega
  unfold evalEu883Coordination
  dsimp only
  rw [hNoArt16]
  simp [evalArt16Override, bindVerdict, h1]

/-- `Art. 12(1)` Ordinary replacement is ALWAYS disqualified (falls back to `hostState`),
    even when `anticipatedMonths ≤ 24`! -/
theorem eu883_posting_replacement_disqualified (c : PostedEmployedCase)
    (hNoArt16 : c.art16Derogation = none)
    (hRep : c.replacementStatus = .replacingCompletedOrRegular) :
    evalEu883Coordination (.postedEmployed c) =
      .value ⟨c.hostState, .art11_3_a_lexLociLaboris, .employed, false, none⟩ := by
  unfold evalEu883Coordination
  dsimp only
  rw [hNoArt16]
  simp only [evalArt16Override, bindVerdict]
  by_cases h1 : c.anticipatedMonths > euPostingMaxMonths
  · simp [h1]
  · by_cases h2 : c.employerSubstantialInHomeState == some false
    · simp [h1, h2]
    · by_cases h3 : c.directLinkMaintained == some false
      · simp [h1, h2, h3]
      · by_cases h4 : c.coolingOffSatisfied == some false
        · simp [h1, h2, h3, h4]
        · by_cases h5 : (match c.priorHomeAffiliationMonths with | some m => decide (m < euPriorAffiliationMinMonths) | none => false) = true
          · simp [h1, h2, h3, h4, h5]
          · simp [h1, h2, h3, h4, h5, hRep]

/-- `Art. 16(1)` Signed mutual agreement overrides the 24-month cap and applies `agreedState` universally! -/
theorem eu883_art16_overrides_posting_cap (c : PostedEmployedCase) (ex : Art16Exception)
    (hArt16 : c.art16Derogation = some ex)
    (hSigned : ex.signedByBothAuthorities = some true)
    (hWithin : ex.requestedMonths ≤ ex.agreedMaxMonths) :
    evalEu883Coordination (.postedEmployed c) =
      .value ⟨ex.agreedState, .art16_1_mutualAgreement, .employed, true, some ex.agreedMaxMonths⟩ := by
  unfold evalEu883Coordination
  dsimp only
  rw [hArt16]
  simp [evalArt16Override, hSigned, hWithin, bindVerdict]

/-- `Art. 14(5b)` Marginal Activity Disregard: adding a marginal (`< 5%` working time AND `< 5%` remuneration)
    slice in another state leaves single-state `lex loci laboris` unchanged! -/
theorem eu883_marginal_under_5pct_disregarded (stMain stMarg : CoordMemberState)
    (wtMain remMain wtMarg remMarg : Nat)
    (hMainNonMarg : 500 ≤ wtMain)
    (hMargWt : wtMarg < 500) (hMargRem : remMarg < 500)
    (res : Option CoordMemberState) (seats : EmployerSeatConfig) :
    evalEu883Coordination (.multiStateEmployed
      { residenceState := res
        activitySlices := [⟨stMain, wtMain, remMain⟩, ⟨stMarg, wtMarg, remMarg⟩]
        employerSeats := seats
        art16Derogation := none }) =
      .value ⟨stMain, .art11_3_a_lexLociLaboris, .employed, false, none⟩ := by
  have hm1 : isMarginalSlice ⟨stMain, wtMain, remMain⟩ = false := by
    unfold isMarginalSlice euMarginalLtBps
    have : ¬(wtMain < 500) := by omega
    simp [this]
  have hm2 : isMarginalSlice ⟨stMarg, wtMarg, remMarg⟩ = true := by
    unfold isMarginalSlice euMarginalLtBps
    simp [hMargWt, hMargRem]
  unfold evalEu883Coordination evalArt16Override bindVerdict evalMultiStateEmployedCore
    filterNonMarginal
  simp [hm1, hm2, distinctStates]

/-- `Art. 13(1)(a)` + `Art. 14(8)` Substantial Activity (`≥ 25%`) in Residence State:
    For ANY two distinct Member States `resSt ≠ otherSt` with non-marginal activity in both
    and `≥ 25%` (`≥ 2500 bps`) working time in `resSt`, applicable legislation is ALWAYS `resSt`
    regardless of where the employer's registered office is located! -/
theorem eu883_multistate_substantial_25pct_residence (resSt otherSt : CoordMemberState)
    (hNe : resSt ≠ otherSt) (resWt resRem otherWt otherRem : Nat)
    (hSub : 2500 ≤ resWt) (hOtherNonMarg : 500 ≤ otherWt) (seats : EmployerSeatConfig) :
    evalEu883Coordination (.multiStateEmployed
      { residenceState := some resSt
        activitySlices := [⟨resSt, resWt, resRem⟩, ⟨otherSt, otherWt, otherRem⟩]
        employerSeats := seats
        art16Derogation := none }) =
      .value ⟨resSt, .art13_1_a_multiStateEmployedResidence, .employed, true, some 24⟩ := by
  have hm1 : isMarginalSlice ⟨resSt, resWt, resRem⟩ = false := by
    unfold isMarginalSlice euMarginalLtBps
    have : ¬(resWt < 500) := by omega
    simp [this]
  have hm2 : isMarginalSlice ⟨otherSt, otherWt, otherRem⟩ = false := by
    unfold isMarginalSlice euMarginalLtBps
    have : ¬(otherWt < 500) := by omega
    simp [this]
  have hNeB' : (otherSt == resSt) = false := by
    have : otherSt ≠ resSt := Ne.symm hNe
    simp [this]
  have hSubB : euSubstantialMinBps ≤ resWt := by unfold euSubstantialMinBps; omega
  unfold evalEu883Coordination evalArt16Override bindVerdict evalMultiStateEmployedCore
    isSubstantialInState totalWorkingTimeBpsIn
  simp [filterNonMarginal, hm1, hm2, distinctStates, hNe, hNeB', hSubB, euArt13MaxValidityMonths]

/-- `Art. 13(1)(b)(i)` + `Art. 14(8)` Non-Substantial (`< 25%`) in Residence State + Single Employer:
    For ANY two distinct Member States `resSt ≠ otherSt` with non-marginal activity in both,
    `< 25%` (`< 2500 bps`) working time AND `< 25%` remuneration in `resSt`, and a single employer
    seated in `seat`, applicable legislation is ALWAYS `seat`! -/
theorem eu883_multistate_below_25pct_single_employer_seat (resSt otherSt seat : CoordMemberState)
    (hNe : resSt ≠ otherSt) (resWt resRem otherWt otherRem : Nat)
    (hResNonMarg : 500 ≤ resWt) (hOtherNonMarg : 500 ≤ otherWt)
    (hLtWt : resWt < 2500) (hLtRem : resRem < 2500) :
    evalEu883Coordination (.multiStateEmployed
      { residenceState := some resSt
        activitySlices := [⟨resSt, resWt, resRem⟩, ⟨otherSt, otherWt, otherRem⟩]
        employerSeats := .singleEmployer seat
        art16Derogation := none }) =
      .value ⟨seat, .art13_1_b_i_singleEmployerSeat, .employed, true, some 24⟩ := by
  have hm1 : isMarginalSlice ⟨resSt, resWt, resRem⟩ = false := by
    unfold isMarginalSlice euMarginalLtBps
    have : ¬(resWt < 500) := by omega
    simp [this]
  have hm2 : isMarginalSlice ⟨otherSt, otherWt, otherRem⟩ = false := by
    unfold isMarginalSlice euMarginalLtBps
    have : ¬(otherWt < 500) := by omega
    simp [this]
  have hNeB' : (otherSt == resSt) = false := by
    have : otherSt ≠ resSt := Ne.symm hNe
    simp [this]
  have hNotWt : ¬(euSubstantialMinBps ≤ resWt) := by unfold euSubstantialMinBps; omega
  have hNotRem : ¬(euSubstantialMinBps ≤ resRem) := by unfold euSubstantialMinBps; omega
  unfold evalEu883Coordination evalArt16Override bindVerdict evalMultiStateEmployedCore
    isSubstantialInState totalWorkingTimeBpsIn totalRemunerationBpsIn
  simp [filterNonMarginal, hm1, hm2, distinctStates, hNe, hNeB', hNotWt, hNotRem, euArt13MaxValidityMonths]

/-- `Art. 13(3)` Employed Priority Over Self-Employed: a worker employed in a single Member State `empSt`
    and simultaneously self-employed in any other Member States is ALWAYS subject to `empSt`! -/
theorem eu883_employed_priority_over_self_employed (empSt : CoordMemberState)
    (res : Option CoordMemberState) (seats : EmployerSeatConfig)
    (seSlices : List StateActivitySlice) :
    evalEu883Coordination (.mixedEmployedAndSelfEmployed
      { employedCase :=
          { residenceState := res
            activitySlices := [⟨empSt, 10000, 10000⟩]
            employerSeats := seats
            art16Derogation := none }
        selfEmployedSlices := seSlices
        art16Derogation := none }) =
      .value ⟨empSt, .art13_3_employedPriorityOverSelfEmployed, .employed, true, some 24⟩ := by
  rfl

/-- Universal RO Social Security Exclusivity (`Reg. 883/2004 Art. 11(1)` + Title V Fiscal Code):
    Whenever `evalRoSocialSecurityLinkage` returns `.value o`:
    - If `o.applicableState ≠ .RO`, then Romanian CAS, CASS, and CAM are ALL exempt (`false`, `0%`),
      and no foreign-employer Art. 21 Romanian registration is required.
    - Conversely, if Romanian CAS, CASS, or CAM applies, then `o.applicableState = .RO`! -/
theorem ro_social_exclusivity_universal (sc : Eu883Scenario) (physRo empOutRo : Bool)
    (a1 : Option Bool) (o : RoSocialObligations)
    (h : evalRoSocialSecurityLinkage sc physRo empOutRo a1 = .value o) :
    (o.applicableState ≠ .RO →
      o.roCasApplicable = false ∧ o.roCassApplicable = false ∧ o.roCamApplicable = false ∧
      o.foreignEmployerArt21MandateOrRegRequired = false) ∧
    (o.roCasApplicable = true → o.applicableState = .RO) := by
  unfold evalRoSocialSecurityLinkage at h
  cases hev : evalEu883Coordination sc with
  | blocked _ => simp [hev, bindVerdict] at h
  | ask _ _ _ => simp [hev, bindVerdict] at h
  | value det =>
      rw [hev] at h
      unfold bindVerdict at h
      dsimp only at h
      by_cases hro : det.applicableState = .RO
      · simp only [hro, beq_self_eq_true, ↓reduceIte, Verdict.value.injEq] at h
        subst h
        exact ⟨fun hne => absurd rfl hne, fun _ => rfl⟩
      · have hroB : (det.applicableState == .RO) = false := by simp [hro]
        simp only [hroB, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpa : (physRo && det.a1Required) = true
        · simp only [hpa, ↓reduceIte] at h
          cases a1 with
          | none => simp at h
          | some b =>
              cases b with
              | true =>
                  simp only [Verdict.value.injEq] at h
                  subst h
                  exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hcas => by simp at hcas⟩
              | false =>
                  simp only [Verdict.value.injEq] at h
                  subst h
                  exact ⟨fun hne => absurd rfl hne, fun _ => rfl⟩
        · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Verdict.value.injEq] at h
          subst h
          exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hcas => by simp at hcas⟩

/-- Concrete verified EU Reg. 883/2004 & RO CAS/CASS/CAM linkage scenarios:
    1. Inbound DE->RO posting (`18m ≤ 24m`) with valid DE A1 -> `applicableState = .DE`, RO CAS/CASS/CAM ALL `false` (`0%`)!
    2. Inbound DE->RO posting (`18m`) with `foreignA1Held = none` -> blocks `.missing [fkForeignA1Certificate]`!
    3. Inbound DE->RO posting (`25m > 24m`, no Art. 16) -> falls back to `.RO`, RO CAS `25%`, CASS `10%`, CAM `2.25%` + Art. 21 mandate!
    4. Inbound DE->RO posting (`36m`) WITH signed `Art. 16(1)` agreement -> remains `.DE`, RO CAS/CASS/CAM exempt!
    5. `Art. 12(3)` incomplete-work replacement (`10m + 12m = 22m ≤ 24m`) -> retains `.DE`!
    6. Outbound RO->FR posting (`12m`) -> remains `.RO`, CNPP issues A1, RO CAS/CASS/CAM apply!
    7. Multi-state employed (RO residence `30%` ≥ `25%`, DE `70%`, DE employer) -> `.RO` (`Art. 13(1)(a)`), RO CAS/CASS/CAM + Art. 21 mandate!
    8. Multi-state employed (RO residence `20%` < `25%`, DE `80%`, single DE employer) -> `.DE` (`Art. 13(1)(b)(i)`), exempt in RO with DE A1!
    9. Multi-state employed (RO residence `15%` < `25%`, employer outside EU) -> `.RO` (`Art. 14(11)`)!
    10. Self-employed in `.RO` (`PFA`) -> RO CAS `25%`, CASS `10%`, but **CAM = `false` (`0%`)** (`Art. 220^1` CF)! -/
theorem eu883_ro_social_linkage_scenarios_verified :
    let inboundDe18 : Eu883Scenario := .postedEmployed
      { homeState := .DE, hostState := .RO, anticipatedMonths := 18
        employerSubstantialInHomeState := some true, directLinkMaintained := some true
        priorHomeAffiliationMonths := some 12, replacementStatus := .notReplacing
        coolingOffSatisfied := some true, art16Derogation := none }
    let inboundDe25 : Eu883Scenario := .postedEmployed
      { homeState := .DE, hostState := .RO, anticipatedMonths := 25
        employerSubstantialInHomeState := some true, directLinkMaintained := some true
        priorHomeAffiliationMonths := some 12, replacementStatus := .notReplacing
        coolingOffSatisfied := some true, art16Derogation := none }
    let inboundDe36Art16 : Eu883Scenario := .postedEmployed
      { homeState := .DE, hostState := .RO, anticipatedMonths := 36
        employerSubstantialInHomeState := some true, directLinkMaintained := some true
        priorHomeAffiliationMonths := some 12, replacementStatus := .notReplacing
        coolingOffSatisfied := some true
        art16Derogation := some ⟨.DE, some true, 36, 36⟩ }
    let inboundDeRep22 : Eu883Scenario := .postedEmployed
      { homeState := .DE, hostState := .RO, anticipatedMonths := 12
        employerSubstantialInHomeState := some true, directLinkMaintained := some true
        priorHomeAffiliationMonths := some 6, replacementStatus := .replacingIncompleteWork 22
        coolingOffSatisfied := some true, art16Derogation := none }
    let outboundRo12 : Eu883Scenario := .postedEmployed
      { homeState := .RO, hostState := .FR, anticipatedMonths := 12
        employerSubstantialInHomeState := some true, directLinkMaintained := some true
        priorHomeAffiliationMonths := some 6, replacementStatus := .notReplacing
        coolingOffSatisfied := some true, art16Derogation := none }
    let multiRo30 : Eu883Scenario := .multiStateEmployed
      { residenceState := some .RO
        activitySlices := [⟨.RO, 3000, 3000⟩, ⟨.DE, 7000, 7000⟩]
        employerSeats := .singleEmployer .DE, art16Derogation := none }
    let multiRo20 : Eu883Scenario := .multiStateEmployed
      { residenceState := some .RO
        activitySlices := [⟨.RO, 2000, 2000⟩, ⟨.DE, 8000, 8000⟩]
        employerSeats := .singleEmployer .DE, art16Derogation := none }
    let multiNonEuEmp : Eu883Scenario := .multiStateEmployed
      { residenceState := some .RO
        activitySlices := [⟨.RO, 1500, 1500⟩, ⟨.DE, 8500, 8500⟩]
        employerSeats := .employerOutsideEU, art16Derogation := none }
    let singleSelfEmpRo : Eu883Scenario := .singleState (.selfEmployed .RO) none
    -- 1. Inbound DE 18m with DE A1 -> RO exempt
    (match evalRoSocialSecurityLinkage inboundDe18 true true (some true) with
     | .value o => o.applicableState == .DE && !o.roCasApplicable && !o.roCassApplicable && !o.roCamApplicable
     | _ => false) = true ∧
    -- 2. Inbound DE 18m with missing A1 -> blocks
    (match evalRoSocialSecurityLinkage inboundDe18 true true none with
     | .blocked (.missing [k]) => k == fkForeignA1Certificate
     | _ => false) = true ∧
    -- 3. Inbound DE 25m without Art. 16 -> RO CAS/CASS/CAM + Art. 21 mandate
    (match evalRoSocialSecurityLinkage inboundDe25 true true (some true) with
     | .value o => o.applicableState == .RO && o.roCasApplicable && o.roCassApplicable &&
                   o.roCamApplicable && o.foreignEmployerArt21MandateOrRegRequired &&
                   o.effectiveRoCasRate.num == 25 && o.effectiveRoCassRate.num == 10 &&
                   o.effectiveRoCamRate.num == 225
     | _ => false) = true ∧
    -- 4. Inbound DE 36m with Art. 16 -> DE, RO exempt
    (match evalRoSocialSecurityLinkage inboundDe36Art16 true true (some true) with
     | .value o => o.applicableState == .DE && o.legalBasis == .art16_1_mutualAgreement && !o.roCasApplicable
     | _ => false) = true ∧
    -- 5. Art. 12(3) incomplete-work replacement within 24m -> DE
    (match evalEu883Coordination inboundDeRep22 with
     | .value d => d.applicableState == .DE && d.legalBasis == .art12_3_replacementWithin24m
     | _ => false) = true ∧
    -- 6. Outbound RO->FR 12m -> RO, CNPP A1, RO CAS/CASS/CAM active
    (match evalRoSocialSecurityLinkage outboundRo12 false false none with
     | .value o => o.applicableState == .RO && o.a1CertificateRequired && o.roCasApplicable &&
                   o.roCassApplicable && o.roCamApplicable && !o.foreignEmployerArt21MandateOrRegRequired
     | _ => false) = true ∧
    -- 7. Multi-state RO 30% (>=25%) -> RO + Art. 21 foreign employer mandate
    (match evalRoSocialSecurityLinkage multiRo30 true true none with
     | .value o => o.applicableState == .RO && o.legalBasis == .art13_1_a_multiStateEmployedResidence &&
                   o.roCasApplicable && o.foreignEmployerArt21MandateOrRegRequired
     | _ => false) = true ∧
    -- 8. Multi-state RO 20% (<25%) + single DE employer -> DE, RO exempt with DE A1
    (match evalRoSocialSecurityLinkage multiRo20 true true (some true) with
     | .value o => o.applicableState == .DE && o.legalBasis == .art13_1_b_i_singleEmployerSeat && !o.roCasApplicable
     | _ => false) = true ∧
    -- 9. Multi-state RO 15% + non-EU employer -> RO (Art. 14(11))
    (match evalEu883Coordination multiNonEuEmp with
     | .value d => d.applicableState == .RO && d.legalBasis == .art14_11_nonEuEmployerResidence
     | _ => false) = true ∧
    -- 10. Self-employed in RO -> CAS & CASS active, CAM = false!
    (match evalRoSocialSecurityLinkage singleSelfEmpRo true false none with
     | .value o => o.applicableState == .RO && o.roCasApplicable && o.roCassApplicable &&
                   !o.roCamApplicable && o.effectiveRoCamRate.num == 0
     | _ => false) = true := by
  decide +kernel

end RoFiscal.L2.DttCrossBorder_SpecA
