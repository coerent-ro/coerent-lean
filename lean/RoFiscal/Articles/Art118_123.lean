-- ABOUTME: Audited Gold formalization of Fiscal Code Arts. 118, 122, and 123 (Titlul IV — Annual net/taxable income, 70% loss carry-forward, D212 filing, and annual PIT settlement).
-- ABOUTME: Covers Art. 118(1)-(7), Art. 122(1)-(9), Art. 123(1),(1^2),(2),(7),(8), Art. 133(27),(34)-(35), HG 1/2016 IV pct. 35 & 38, and CPF Art. 75 May 25 deadlines (2025-2032).

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Articles.Art60
import RoFiscal.Articles.Art68s1_73
import RoFiscal.Parameters.Income
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

open RoFiscal.Core

def lossCarryforwardCapRate : Rate := { num := 70, den := 100, den_pos := by omega }

/-- A chronological fiscal loss vintage (`Art. 118(4)-(5), (7)` & `Art. 133(27),(34)-(35)`). -/
structure LossVintage where
  originYear : Int
  remainingExactBani : Rat
  isDefinitiveTransitionalLoss : Bool  -- Art. 133(34)-(35): e.g. 2025 tourist rental loss is definitive
deriving DecidableEq, Repr

/-- `Art. 133(27)` vs `Art. 118(4)`: Pre-2024 losses (`≤ 2023`) retain their 7-year horizon;
    post-2023 losses (`≥ 2024`) use the 5-year horizon. -/
def lossCarryforwardHorizonYears (originYear : Int) : Int :=
  if originYear ≤ 2023 then 7 else 5

/-- Whether a loss vintage from `originYear` has expired before `currentYear`. -/
def isLossVintageExpired (currentYear originYear : Int) : Bool :=
  decide (originYear + lossCarryforwardHorizonYears originYear < currentYear)

/-- Insert a loss vintage preserving oldest-first (`originYear` ascending) chronological order (`Art. 118(5)(a)`). -/
private def insertVintageOldestFirst (v : LossVintage) : List LossVintage → List LossVintage
  | [] => [v]
  | w :: ws =>
      if v.originYear ≤ w.originYear then v :: w :: ws
      else w :: insertVintageOldestFirst v ws

/-- Total insertion sort of loss vintages oldest-first (`originYear` ascending) for `Art. 118(5)(a)`. -/
def sortLossVintagesOldestFirst : List LossVintage → List LossVintage
  | [] => []
  | v :: vs => insertVintageOldestFirst v (sortLossVintagesOldestFirst vs)

/-- Helper over already-sorted vintages: chronological FIFO vintage-by-vintage compensation
    enforcing `Art. 133(27)` 7-year pre-2024 / `Art. 118(4)` 5-year post-2023 windows and
    `Art. 133(34)-(35)` definitive transitional losses, capped at `cap`.
    Returns `(usedTotal, remainingVintages, expiredDefinitiveTotal)`. -/
def compensateLossesSorted (year : Int) (cap : Rat) : List LossVintage → Rat × List LossVintage × Rat
  | [] => (0, [], 0)
  | v :: rest =>
      if v.isDefinitiveTransitionalLoss || isLossVintageExpired year v.originYear then
        let (u, rem, exp) := compensateLossesSorted year cap rest
        (u, rem, RatUtil.clampNonneg v.remainingExactBani + exp)
      else if v.originYear < year then
        let avail := RatUtil.clampNonneg v.remainingExactBani
        let use := RatUtil.minRat avail cap
        let (u, rem, exp) := compensateLossesSorted year (cap - use) rest
        (use + u,
          { originYear := v.originYear
            remainingExactBani := avail - use
            isDefinitiveTransitionalLoss := false } :: rem,
          exp)
      else
        let (u, rem, exp) := compensateLossesSorted year cap rest
        (u, v :: rem, exp)

/-- **Div 6 Resolution (`Art. 118(4)-(5)(a)` & `Art. 133(27),(34)-(35)`)**:
    Sorts `vintages` strictly oldest-first (`originYear` ascending) before applying FIFO compensation
    within the 7-year (`≤ 2023`) / 5-year (`≥ 2024`) horizon, expiring transitional final losses. -/
def compensateLossesFifo (year : Int) (cap : Rat) (vintages : List LossVintage) :
    Rat × List LossVintage × Rat :=
  compensateLossesSorted year cap (sortLossVintagesOldestFirst vintages)

/-- Output of `Art. 118(4)-(5),(7)` & `Art. 133(27)` chronological FIFO loss carry-forward. -/
structure Art118LossResult where
  annualCap70ExactBani : Rat
  lossOffsetUsedExactBani : Rat
  recalculatedNetExactBani : Rat
  remainingVintages : List LossVintage
  expiredDefinitiveLossExactBani : Rat
deriving DecidableEq, Repr

/-- **Div 6 Resolution (`Art. 118(4)-(7)` & `Art. 133(27),(34)-(35)`)**: 70%-capped chronological FIFO
    loss carry-forward preserving 7-year pre-2024 vintages and sorting oldest-first automatically. -/
def evalArt118LossCarryforward (currentYear : Int) (currentNetExactBani : Rat)
    (vintages : List LossVintage) : Art118LossResult :=
  let cap70 := (RatUtil.clampNonneg currentNetExactBani) * lossCarryforwardCapRate.toRat
  let (used, rem, exp) := compensateLossesFifo currentYear cap70 vintages
  { annualCap70ExactBani := cap70
    lossOffsetUsedExactBani := used
    recalculatedNetExactBani := currentNetExactBani - used
    remainingVintages := rem
    expiredDefinitiveLossExactBani := exp }

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Articles.Art118_123

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Articles.Art60
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Provenance Citations (All 25 Active Title IV `T05` Statutory Nodes)

Every active paragraph of `Art. 118(1)-(7)`, `Art. 122(1)-(9)`, and `Art. 123(1),(1^2),(2),(7),(8)`
is pinned below via its `normalize_v1` SHA-256 digest and kernel-verified against `T05`.
-/

private def art118_123_t05_cites : List Cite := [
  { art := 11800, para := 100, textSha := 0xd05b2634deb415c20bea3bf35a16a636bafda160e733c213bb4689eb689df7c9 }, -- Art. 118(1)
  { art := 11800, para := 200, textSha := 0x837e799f76f7442a2863782e30b40f33f7541dc8afda2efab43770ee4c4b811c }, -- Art. 118(2)
  { art := 11800, para := 201, textSha := 0x09bfe31e5c5d5fd74fd7a79dc0dd4dc836459e84490237daa46113e1fbd285de }, -- Art. 118(2^1)
  { art := 11800, para := 202, textSha := 0xfdfd7a4d52d88ac4b4fdf27bc776d4f8c701699a70e21894d5efda3cff1e2826 }, -- Art. 118(2^2)
  { art := 11800, para := 203, textSha := 0x2100b5ee7a3f1a1c5a823a45a8345e9788d5062fbf1cee2481ef193705845d38 }, -- Art. 118(2^3)
  { art := 11800, para := 204, textSha := 0x65dcc74d304f8092bd3d431df4c1e27d898c306d7257e322db7cf010dba127af }, -- Art. 118(2^4)
  { art := 11800, para := 300, textSha := 0xeecb83edd1727d6b37aff29def8197dc94effb29d31e8f081fb122c1203621b8 }, -- Art. 118(3)
  { art := 11800, para := 400, textSha := 0x16e472580d8449031fe07b2487cc9bf0595b874d86ba9fb84014671b09b234b0 }, -- Art. 118(4)
  { art := 11800, para := 500, textSha := 0x5082da2692bbe85eeb5eb08880081fb1ba2b526a8fb92eabcd571211787d15ea }, -- Art. 118(5)
  { art := 11800, para := 600, textSha := 0x4a62ae55b77df4f7d5b0973a47098700a79440a63cdddf5925ec22546701c8d7 }, -- Art. 118(6)
  { art := 11800, para := 700, textSha := 0xbbf80927e1109a1f05c58ce5f026b46f31d5b9a56d71c9dfc2139c49b3128238 }, -- Art. 118(7)
  { art := 12200, para := 100, textSha := 0x29b8bd1cceab0130a6fdfab74769cf807cb75c03a7537e81f5a4b0e584984f76 }, -- Art. 122(1)
  { art := 12200, para := 200, textSha := 0xd4e2b07c25a45ea63d30a4ce309ce7d52462873b3d69d2626d3a994a7e49f90f }, -- Art. 122(2)
  { art := 12200, para := 300, textSha := 0x031b5a1e77d43b2c754a4213b80c97709400a0453d26cf233bdc46b57c96eaf3 }, -- Art. 122(3)
  { art := 12200, para := 400, textSha := 0xc7225fa20ad5aab466f53673417d1a7af473c12fc6b794857a4657fa31b806ce }, -- Art. 122(4)
  { art := 12200, para := 500, textSha := 0x2b85a07c79b004096b683a6d7b3f49fd28b90a79e8aae6cf890132656f0db959 }, -- Art. 122(5)
  { art := 12200, para := 600, textSha := 0x5a445cd4d312fac09e31c4cce91f650f2be771d1e041bafb4a2f618870bb3f5f }, -- Art. 122(6)
  { art := 12200, para := 700, textSha := 0xac01527567a303ab61cc33bb8fc5c5359d8bba8c5ff511d49e22c5b96596decc }, -- Art. 122(7)
  { art := 12200, para := 800, textSha := 0x48a15d6b12c2b4cab7944247a8d3b938d49c9497ed8679cc1c0217f5b11fde80 }, -- Art. 122(8)
  { art := 12200, para := 900, textSha := 0x145e2f78464ffb5b562a969024723084ab25db3158cd038c8c0f0d373fc32b45 }, -- Art. 122(9)
  { art := 12300, para := 100, textSha := 0x36d4a0a1371e5aece21a2950781cf2d452cfc9892453330aa50c7bfe47d21568 }, -- Art. 123(1)
  { art := 12300, para := 102, textSha := 0x2adaca86d8d486316fc4f27b6e0c711286fea11a26eaebfa4a168c107dd2d39c }, -- Art. 123(1^2)
  { art := 12300, para := 200, textSha := 0xb713928eb84f64f2ebba5dd840f35cf45ac604e83de0f5da67d0d78df92283cc }, -- Art. 123(2)
  { art := 12300, para := 700, textSha := 0x422256a5a406f1676ef401cad71780955dd1ace5931138526bd2a11c7ae87a52 }, -- Art. 123(7)
  { art := 12300, para := 800, textSha := 0x518e0c5ed95119825f80dbcb9ece98d0e7072b505713f811724d3d177230a36d }  -- Art. 123(8)
]

theorem art118_123_cites_verified :
    art118_123_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-! ## 2. Typed Blocker Keys, Scope IDs & Conflict Codes -/

def factKeyArt118ForeignSscCoverage (idx : Nat) : FactKey :=
  .inputFact "inp_sources_jurisdiction_foreign_subject_to_romanian_social_security" [idx]
def factKeyArt122TitleVSscStatus         : FactKey := .inputFact "inp_owes_title_v_cas_or_cass" []
def factKeyArt122VoluntaryElectionDay    : FactKey := .inputFact "inp_voluntary_ssc_election_date" []
def factKeyArt122ProrationCert           : FactKey := .inputFact "inp_proration_has_justifying_certificate" []

def scopeIdArt122InvalidNormActiveDays   : Nat := 1220201
def scopeIdArt123FinalWithholdingRental  : Nat := 1230201

/-- The first day the stored law text covers. A fiscal year that starts before it is blocked with
    `beforeCoverage`. -/
def firstCoveredDay : Day := ymd 2025 1 1

def clauseIdArt118DuplicateSourceId          : Nat := 1180101
def clauseIdArt118LossOriginNotPriorYear     : Nat := 1180401
def clauseIdArt118MismatchedSourceLoss       : Nat := 1180402
def clauseIdArt118RentalLossDisallowed       : Nat := 1180403
def clauseIdArt118InvalidDefinitiveLossFlag  : Nat := 1180404
def clauseIdArt122InvalidCertYear            : Nat := 1220501
def clauseIdArt122FinalWithholdingNotWithheld : Nat := 1220601
def clauseIdArt122UnexpectedElectionDay      : Nat := 1220701
def clauseIdArt122InvalidElectionDay         : Nat := 1220702
def clauseIdArt123NegativeBase               : Nat := 1230101

private def daysInFiscalYear (year : Nat) : Nat :=
  let yInt : Int := (year : Int)
  if isLeapYear yInt then 366 else 365

/-!
## 3. Entrypoint 1 — `evalArt118AnnualTaxableIncome` (`Arts. 118(1)-(7)` + `Art. 133(27),(34)-(35)` + `HG IV pct. 35`)
-/

inductive Art118IncomeCategory where
  | independentActivityRealArt61_a
  | intellectualPropertyRealArt61_a1
  | agricultureForestryPiscicultureRealArt61_f
  | rentalIncomeArt61_c
  | excludedAgricultureNormOrFinalTax
deriving DecidableEq, Repr

inductive Art118Jurisdiction where
  | romania
  | foreign (countryCode : Nat) (subjectToRomanianSocialSecurity : Option Bool := none)
deriving DecidableEq, Repr

inductive Art118AnnualResultKind where
  | netProfit (annualNetProfitBani : Nat)
  | currentYearFiscalLoss (currentYearLossBani : Nat) (isDefinitiveTransitionalLossArt133_34_35 : Bool)
deriving DecidableEq, Repr

structure Art118CarriedLoss where
  originYear : Nat
  remainingLossBani : Nat
  sameTaxpayerPersonalLoss : Bool
  matchesCountryNatureAndSource : Bool
  isDefinitiveTransitionalLoss : Bool
deriving DecidableEq, Repr

structure Art118SourceEntry where
  sourceId : Nat
  category : Art118IncomeCategory
  jurisdiction : Art118Jurisdiction
  realizedInYearFractionOrSplitPeriods : Bool
  distributedFromAssociation : Bool
  annualResult : Art118AnnualResultKind
  carriedLosses : List Art118CarriedLoss
deriving DecidableEq, Repr

structure Art118AnnualTaxableFacts where
  fiscalYear : Nat
  sources : List Art118SourceEntry
  totalCasOwedArt151_1Bani : Nat
  otherCumulatedCasIncomeArt148_3Bani : Nat
  totalCassOwedArt174_1Bani : Nat
  cassTopUpDifferenceArt174_6Bani : Nat
  otherCumulatedCassIncomeArt170_1Bani : Nat
deriving DecidableEq, Repr

structure Art118AnnualTaxableResult where
  fiscalYear : Nat
  evaluatedSourcesCount : Nat
  fractionalYearAnnualizedCount : Nat
  associationSourcesCount : Nat
  foreignSourcesCount : Nat
  excludedByArt118_6Count : Nat
  totalLossOffsetUsedExactBani : Rat
  totalCurrentYearLossesPreservedBani : Nat
  totalExpiredDefinitiveLossExactBani : Rat
  totalRejectedNonPersonalLossBani : Nat
  recalculatedIndepNetExactBani : Rat
  recalculatedIpNetExactBani : Rat
  recalculatedAgriculturalNetExactBani : Rat
  annualizedRentalNetForArt123_2ExactBani : Rat
  foreignRecalculatedNetTotalExactBani : Rat
  deductibleCasIndepExactBani : Rat
  deductibleCassIndepExactBani : Rat
  excludedCassTopUpArt174_6Bani : Nat
  deductibleCasIpExactBani : Rat
  taxableIndepIncomeExactBani : Rat
  taxableIpIncomeExactBani : Rat
  taxableAgriculturalIncomeExactBani : Rat
  totalArt118TaxableIncomeExactBani : Rat
deriving DecidableEq, Repr

private def art118JurisdictionKey : Art118Jurisdiction → Option Nat
  | .romania => none
  | .foreign cc _ => some cc

private def art118SourcesUnique (srcs : List Art118SourceEntry) : Bool :=
  let rec go : List (Art118IncomeCategory × Option Nat × Nat) →
      List (Art118IncomeCategory × Option Nat × Nat) → Bool
    | [], _ => true
    | k :: rest, seen => if seen.contains k then false else go rest (k :: seen)
  go (srcs.map fun s => (s.category, art118JurisdictionKey s.jurisdiction, s.sourceId)) []

private def art118CategoryAllowsLossCarryforward : Art118IncomeCategory → Bool
  | .independentActivityRealArt61_a => true
  | .intellectualPropertyRealArt61_a1 => true
  | .agricultureForestryPiscicultureRealArt61_f => true
  | .rentalIncomeArt61_c => false
  | .excludedAgricultureNormOrFinalTax => false

private def art118CategoryAnnualizedByPara3 : Art118IncomeCategory → Bool
  | .independentActivityRealArt61_a => true
  | .intellectualPropertyRealArt61_a1 => true
  | .rentalIncomeArt61_c => true
  | .agricultureForestryPiscicultureRealArt61_f => true
  | .excludedAgricultureNormOrFinalTax => false

private def validateSourceCarriedLosses (fiscalYear : Nat) (s : Art118SourceEntry) : Verdict Unit :=
  let curMarkedDefinitive : Bool :=
    match s.annualResult with
    | .currentYearFiscalLoss _ true => true
    | _ => false
  let anyMarkedDefinitive : Bool :=
    curMarkedDefinitive || s.carriedLosses.any (·.isDefinitiveTransitionalLoss)
  if s.category == .excludedAgricultureNormOrFinalTax then
    if anyMarkedDefinitive then
      .blocked (.conflict clauseIdArt118InvalidDefinitiveLossFlag clauseIdArt118InvalidDefinitiveLossFlag)
    else
      .value ()
  else if s.category == .rentalIncomeArt61_c then
    if !s.carriedLosses.isEmpty then
      .blocked (.conflict clauseIdArt118RentalLossDisallowed clauseIdArt118RentalLossDisallowed)
    else
      match s.annualResult with
      | .netProfit _ => .value ()
      | .currentYearFiscalLoss l isDefinitive =>
          if isDefinitive && !(fiscalYear == 2025 && s.jurisdiction == .romania) then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 17 (Art. 133(35))
            .blocked (.conflict clauseIdArt118InvalidDefinitiveLossFlag clauseIdArt118InvalidDefinitiveLossFlag)
          else if l > 0 && !isDefinitive then
            .blocked (.conflict clauseIdArt118RentalLossDisallowed clauseIdArt118RentalLossDisallowed)
          else
            .value ()
  else
    let allowsDefinitive133_34 : Bool :=
      fiscalYear == 2025 && s.jurisdiction == .romania && s.category == .independentActivityRealArt61_a -- statutory-date: Legea nr. 239/2025 Art. XII pct. 17 (Art. 133(34))
    let curUnmarkedPositiveLoss : Bool :=
      match s.annualResult with
      | .currentYearFiscalLoss l false => l > 0
      | _ => false
    let anyUnmarkedCarried : Bool :=
      s.carriedLosses.any (fun v => !v.isDefinitiveTransitionalLoss)
    if anyMarkedDefinitive && !allowsDefinitive133_34 then
      .blocked (.conflict clauseIdArt118InvalidDefinitiveLossFlag clauseIdArt118InvalidDefinitiveLossFlag)
    else if anyMarkedDefinitive && (curUnmarkedPositiveLoss || anyUnmarkedCarried) then
      .blocked (.conflict clauseIdArt118InvalidDefinitiveLossFlag clauseIdArt118InvalidDefinitiveLossFlag)
    else if s.carriedLosses.any (fun v => decide (v.originYear ≥ fiscalYear)) then
      .blocked (.conflict clauseIdArt118LossOriginNotPriorYear clauseIdArt118LossOriginNotPriorYear)
    else if s.carriedLosses.any (fun v => !v.matchesCountryNatureAndSource) then
      .blocked (.conflict clauseIdArt118MismatchedSourceLoss clauseIdArt118MismatchedSourceLoss)
    else
      .value ()

private def evalSingleSourceLosses (fiscalYear : Nat) (s : Art118SourceEntry) :
    Nat × Rat × Nat × Rat × Nat :=
  -- Returns: (annualPositiveNet, offsetUsed, preservedCurrentYearLoss, expiredOrDefinitiveLoss, nonPersonalRejected)
  let (posNet, curPreservedLoss, curDefinitiveLoss) :=
    match s.annualResult with
    | .netProfit n => (n, 0, (0 : Rat))
    | .currentYearFiscalLoss l isDefinitive =>
        if isDefinitive then (0, 0, (l : Rat))
        else (0, l, (0 : Rat))
  if !art118CategoryAllowsLossCarryforward s.category then
    (posNet, 0, curPreservedLoss, curDefinitiveLoss, 0)
  else
    let nonPersonal : Nat :=
      s.carriedLosses.foldl (fun acc v => if !v.sameTaxpayerPersonalLoss then acc + v.remainingLossBani else acc) 0
    let personalVintages : List RoFiscal.Articles.PitSscResidual.LossVintage :=
      s.carriedLosses.filterMap fun v =>
        if v.sameTaxpayerPersonalLoss then
          some {
            originYear := (v.originYear : Int)
            remainingExactBani := (v.remainingLossBani : Rat)
            isDefinitiveTransitionalLoss := v.isDefinitiveTransitionalLoss
          }
        else none
    let lr := RoFiscal.Articles.PitSscResidual.evalArt118LossCarryforward (fiscalYear : Int) (posNet : Rat) personalVintages
    (posNet, lr.lossOffsetUsedExactBani, curPreservedLoss, lr.expiredDefinitiveLossExactBani + curDefinitiveLoss, nonPersonal)

/-- Public `Ask RoFiscal` entrypoint: complete `Art. 118(1)-(7)` annual net & taxable income
    engine across real-system independent activities (`61(a)`), real-system intellectual property
    (`61(a^1)`), real-system agriculture/forestry/pisciculture (`61(f)`), fractional-year
    annualization (`118(3)`), `118(6)` exclusion, per-source/per-country 70% chronological FIFO
    loss carry-forward enforcing personal non-transferability (`118(5)(b)`), preserved negative
    current-year losses, proportional CAS (`118(2^2)`) & CASS excluding `Art. 174(6)` top-up
    (`118(2^3)`), and recalculated-income caps (`118(2^4)`). -/
private def firstCoveredYear118 : Nat := 2025

def evalArt118AnnualTaxableIncome (inp : Art118AnnualTaxableFacts) : Verdict Art118AnnualTaxableResult :=
  if inp.fiscalYear < firstCoveredYear118 then
    .blocked (.beforeCoverage firstCoveredDay)
  else if !art118SourcesUnique inp.sources then
    .blocked (.conflict clauseIdArt118DuplicateSourceId clauseIdArt118DuplicateSourceId)
  else
    let validAll : Verdict Unit :=
      inp.sources.foldl (fun acc s => Core.Verdict.bind acc (fun _ => validateSourceCarriedLosses inp.fiscalYear s)) (.value ())
    Core.Verdict.bind validAll fun _ =>
    let fracCount : Nat :=
      (inp.sources.filter fun s =>
        s.realizedInYearFractionOrSplitPeriods && art118CategoryAnnualizedByPara3 s.category).length
    let assocCount : Nat :=
      (inp.sources.filter fun s =>
        s.category != .excludedAgricultureNormOrFinalTax && s.distributedFromAssociation).length
    let foreignCount : Nat :=
      (inp.sources.filter fun s =>
        s.category != .excludedAgricultureNormOrFinalTax && s.jurisdiction != .romania).length
    let exclCount : Nat :=
      (inp.sources.filter fun s => s.category == .excludedAgricultureNormOrFinalTax).length
    -- (sumNetIndepRO, sumNetIpRO, sumNetIndepForSsc, sumNetIpForSsc, unkForIndepNet, unkForIpNet,
    --  recalcIndepRO, recalcIpRO, recalcAgriRO, rentRO, foreignRecalcTot, curLosses, usedTot, expTot, nonPersTot)
    let accInit : Nat × Nat × Nat × Nat × Nat × Nat × Rat × Rat × Rat × Rat × Rat × Nat × Rat × Rat × Nat :=
      (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    let (sumNetIndep, sumNetIp, sumForIndepSsc, sumForIpSsc, unkForIndepNet, unkForIpNet,
         recalcIndep, recalcIp, recalcAgri, rentRo, foreignRecalcTot, curLosses, usedTot, expTot, nonPersTot) :=
      inp.sources.foldl
        (fun (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra, rro, ftot, cl, u, ex, np) s =>
          match s.category with
          | .excludedAgricultureNormOrFinalTax =>
              (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra, rro, ftot, cl, u, ex, np)
          | .rentalIncomeArt61_c =>
              match s.annualResult with
              | .netProfit n =>
                  match s.jurisdiction with
                  | .romania =>
                      (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra, rro + (n : Rat), ftot, cl, u, ex, np)
                  | .foreign _ _ =>
                      (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra, rro, ftot + (n : Rat), cl, u, ex, np)
              | .currentYearFiscalLoss l isDefinitive =>
                  let addExp : Rat := if isDefinitive then (l : Rat) else 0
                  (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra, rro, ftot, cl, u, ex + addExp, np)
          | .independentActivityRealArt61_a =>
              let (posNet, used, curL, expL, nonP) := evalSingleSourceLosses inp.fiscalYear s
              let recalc := RatUtil.clampNonneg ((posNet : Rat) - used)
              match s.jurisdiction with
              | .romania =>
                  (ni + posNet, nip, fni, fnip, ufi, ufip, ri + recalc, rip, ra, rro, ftot, cl + curL, u + used, ex + expL, np + nonP)
              | .foreign _ sscOpt =>
                  let addSsc : Nat := if sscOpt == some true then posNet else 0
                  let addUnk : Nat := if sscOpt.isNone then posNet else 0
                  (ni, nip, fni + addSsc, fnip, ufi + addUnk, ufip,
                   ri, rip, ra, rro, ftot + recalc, cl + curL, u + used, ex + expL, np + nonP)
          | .intellectualPropertyRealArt61_a1 =>
              let (posNet, used, curL, expL, nonP) := evalSingleSourceLosses inp.fiscalYear s
              let recalc := RatUtil.clampNonneg ((posNet : Rat) - used)
              match s.jurisdiction with
              | .romania =>
                  (ni, nip + posNet, fni, fnip, ufi, ufip, ri, rip + recalc, ra, rro, ftot, cl + curL, u + used, ex + expL, np + nonP)
              | .foreign _ sscOpt =>
                  let addSsc : Nat := if sscOpt == some true then posNet else 0
                  let addUnk : Nat := if sscOpt.isNone then posNet else 0
                  (ni, nip, fni, fnip + addSsc, ufi, ufip + addUnk,
                   ri, rip, ra, rro, ftot + recalc, cl + curL, u + used, ex + expL, np + nonP)
          | .agricultureForestryPiscicultureRealArt61_f =>
              let (posNet, used, curL, expL, nonP) := evalSingleSourceLosses inp.fiscalYear s
              let recalc := RatUtil.clampNonneg ((posNet : Rat) - used)
              match s.jurisdiction with
              | .romania =>
                  (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra + recalc, rro, ftot, cl + curL, u + used, ex + expL, np + nonP)
              | .foreign _ _ =>
                  (ni, nip, fni, fnip, ufi, ufip, ri, rip, ra, rro, ftot + recalc, cl + curL, u + used, ex + expL, np + nonP))
        accInit
    -- Art. 118(2^2)-(2^4) monotonicity & cap-sensitivity check:
    -- Only block when unknown foreign social-security coverage can actually change a capped CAS or CASS deduction.
    let casDenomMin : Nat := sumNetIndep + sumNetIp + sumForIndepSsc + sumForIpSsc + inp.otherCumulatedCasIncomeArt148_3Bani
    let casDenomMax : Nat := casDenomMin + unkForIndepNet + unkForIpNet
    let propCasIndepMin : Rat :=
      if casDenomMax == 0 then 0
      else (inp.totalCasOwedArt151_1Bani : Rat) * ((sumNetIndep : Rat) / (casDenomMax : Rat))
    let propCasIndepMax : Rat :=
      if casDenomMin == 0 then 0
      else (inp.totalCasOwedArt151_1Bani : Rat) * ((sumNetIndep : Rat) / (casDenomMin : Rat))
    let dedCasIndepMin : Rat := RatUtil.minRat recalcIndep propCasIndepMin
    let dedCasIndepMax : Rat := RatUtil.minRat recalcIndep propCasIndepMax
    let propCasIpMin : Rat :=
      if casDenomMax == 0 then 0
      else (inp.totalCasOwedArt151_1Bani : Rat) * ((sumNetIp : Rat) / (casDenomMax : Rat))
    let propCasIpMax : Rat :=
      if casDenomMin == 0 then 0
      else (inp.totalCasOwedArt151_1Bani : Rat) * ((sumNetIp : Rat) / (casDenomMin : Rat))
    let dedCasIpMin : Rat := RatUtil.minRat recalcIp propCasIpMin
    let dedCasIpMax : Rat := RatUtil.minRat recalcIp propCasIpMax
    let casSensitive : Bool :=
      (unkForIndepNet > 0 || unkForIpNet > 0) &&
      (dedCasIndepMin != dedCasIndepMax || dedCasIpMin != dedCasIpMax)
    let cassDenomMin : Nat := sumNetIndep + sumForIndepSsc + inp.otherCumulatedCassIncomeArt170_1Bani
    let cassDenomMax : Nat := cassDenomMin + unkForIndepNet
    let remAfterCasIndep : Rat := recalcIndep - dedCasIndepMin
    let propCassIndepMin : Rat :=
      if cassDenomMax == 0 then 0
      else (inp.totalCassOwedArt174_1Bani : Rat) * ((sumNetIndep : Rat) / (cassDenomMax : Rat))
    let propCassIndepMax : Rat :=
      if cassDenomMin == 0 then 0
      else (inp.totalCassOwedArt174_1Bani : Rat) * ((sumNetIndep : Rat) / (cassDenomMin : Rat))
    let dedCassIndepMin : Rat := RatUtil.minRat remAfterCasIndep propCassIndepMin
    let dedCassIndepMax : Rat := RatUtil.minRat remAfterCasIndep propCassIndepMax
    let cassSensitive : Bool :=
      unkForIndepNet > 0 && dedCassIndepMin != dedCassIndepMax
    if casSensitive then
      let missingCas :=
        inp.sources.zipIdx.filterMap fun (s, idx) =>
          match s.category, s.jurisdiction, s.annualResult with
          | .independentActivityRealArt61_a, .foreign _ none, .netProfit p =>
              if 0 < p then some (factKeyArt118ForeignSscCoverage idx) else none
          | .intellectualPropertyRealArt61_a1, .foreign _ none, .netProfit p =>
              if 0 < p then some (factKeyArt118ForeignSscCoverage idx) else none
          | _, _, _ => none
      .blocked (.missing missingCas)
    else if cassSensitive then
      let missingCass :=
        inp.sources.zipIdx.filterMap fun (s, idx) =>
          match s.category, s.jurisdiction, s.annualResult with
          | .independentActivityRealArt61_a, .foreign _ none, .netProfit p =>
              if 0 < p then some (factKeyArt118ForeignSscCoverage idx) else none
          | _, _, _ => none
      .blocked (.missing missingCass)
    else
      let dedCasIndep : Rat := dedCasIndepMin
      let dedCassIndep : Rat := dedCassIndepMin
      let taxableIndep : Rat := remAfterCasIndep - dedCassIndep
      let dedCasIp : Rat := dedCasIpMin
      let taxableIp : Rat := recalcIp - dedCasIp
      let taxableAgri : Rat := recalcAgri
      .value {
        fiscalYear := inp.fiscalYear
        evaluatedSourcesCount := inp.sources.length
        fractionalYearAnnualizedCount := fracCount
        associationSourcesCount := assocCount
        foreignSourcesCount := foreignCount
        excludedByArt118_6Count := exclCount
        totalLossOffsetUsedExactBani := usedTot
        totalCurrentYearLossesPreservedBani := curLosses
        totalExpiredDefinitiveLossExactBani := expTot
        totalRejectedNonPersonalLossBani := nonPersTot
        recalculatedIndepNetExactBani := recalcIndep
        recalculatedIpNetExactBani := recalcIp
        recalculatedAgriculturalNetExactBani := recalcAgri
        annualizedRentalNetForArt123_2ExactBani := rentRo
        foreignRecalculatedNetTotalExactBani := foreignRecalcTot
        deductibleCasIndepExactBani := dedCasIndep
        deductibleCassIndepExactBani := dedCassIndep
        excludedCassTopUpArt174_6Bani := inp.cassTopUpDifferenceArt174_6Bani
        deductibleCasIpExactBani := dedCasIp
        taxableIndepIncomeExactBani := taxableIndep
        taxableIpIncomeExactBani := taxableIp
        taxableAgriculturalIncomeExactBani := taxableAgri
        totalArt118TaxableIncomeExactBani := taxableIndep + taxableIp + taxableAgri
      }

/-!
## 4. Entrypoint 2 — `evalArt122D212Filing` (`Arts. 122(1)-(4), (6)-(9)` + `HG IV pct. 38` + `CPF Art. 75`)
-/

inductive Art122IncomeItemKind where
  | independentActivitiesArt122_1a
  | intellectualPropertyNonFinalArt122_1b
  | rentalPersonalNonFinalArt122_1c
  | investmentsNonFinalArt122_1d
  | agricultureForestryPiscicultureNonFinalArt122_1e
  | otherSourcesNonFinalArt122_1f
  | foreignTaxablePensionArt130_4
  | exemptFinalWithholdingArt122_6a
  | exemptSalariesArt122_6b
  | exemptDomesticPensionsArt122_6c
  | exemptRealEstateTransferArt122_6d
  | exemptPrizesOrGamblingArt122_6e
  | exemptProsumerElectricityArt122_6f
deriving DecidableEq, Repr

def Art122IncomeItemKind.isArt122_1NonExempt : Art122IncomeItemKind → Bool
  | .independentActivitiesArt122_1a => true
  | .intellectualPropertyNonFinalArt122_1b => true
  | .rentalPersonalNonFinalArt122_1c => true
  | .investmentsNonFinalArt122_1d => true
  | .agricultureForestryPiscicultureNonFinalArt122_1e => true
  | .otherSourcesNonFinalArt122_1f => true
  | .foreignTaxablePensionArt130_4 => true
  | _ => false

def Art122IncomeItemKind.isArt122_1Category : Art122IncomeItemKind → Bool
  | .independentActivitiesArt122_1a => true
  | .intellectualPropertyNonFinalArt122_1b => true
  | .rentalPersonalNonFinalArt122_1c => true
  | .investmentsNonFinalArt122_1d => true
  | .agricultureForestryPiscicultureNonFinalArt122_1e => true
  | .otherSourcesNonFinalArt122_1f => true
  | .exemptFinalWithholdingArt122_6a => true
  | _ => false

structure Art122SourceItem where
  kind : Art122IncomeItemKind
  realizedInAssociation : Bool
  taxWithheldAtSource : Bool
  hasReportableIncomeOrFiscalLoss : Bool
deriving DecidableEq, Repr

inductive Art122LifecycleEvent where
  | none
  | startedOrCeasedActivity
  | temporaryInterruptionOrSuspension
  | startedNonFinalPersonalRental
  | nonFinalPersonalRentalModifiedOrTerminated
  | startedFinalWithholdingAgriculturalLeaseOrLegalEntityRental
  | finalWithholdingLeaseModifiedOrTerminatedArt83_5
deriving DecidableEq, Repr

def Art122LifecycleEvent.triggersD212Pit : Art122LifecycleEvent → Bool
  | .startedOrCeasedActivity => true
  | .temporaryInterruptionOrSuspension => true
  | .startedNonFinalPersonalRental => true
  | .nonFinalPersonalRentalModifiedOrTerminated => true
  | .none => false
  | .startedFinalWithholdingAgriculturalLeaseOrLegalEntityRental => false
  | .finalWithholdingLeaseModifiedOrTerminatedArt83_5 => false

def Art122LifecycleEvent.requiresSeparateArt83_5Registration : Art122LifecycleEvent → Bool
  | .startedFinalWithholdingAgriculturalLeaseOrLegalEntityRental => true
  | .finalWithholdingLeaseModifiedOrTerminatedArt83_5 => true
  | _ => false

structure Art122NormProrationFacts where
  annualIncomeNormBani : Nat
  activeDaysInYear : Nat
deriving DecidableEq, Repr

inductive Art122VoluntarySscPaymentSchedule where
  | notApplicable
  | singlePayment100PctByMay25Art220_8_3
  | split25AtFilingAnd75ByMay25Art182
deriving DecidableEq, Repr

structure Art122D212FilingFacts where
  incomeYear : Nat
  incomeItems : List Art122SourceItem
  lifecycleEvent : Art122LifecycleEvent
  normProration : Option Art122NormProrationFacts
  owesTitleVCasOrCass : Option Bool
  sscFullyCoveredByFinalWithholding : Bool
  optedTitleVSscArt180Or182_1 : Bool
  voluntarySscElectionDay : Option Day := none
deriving DecidableEq, Repr

structure Art122D212FilingResult where
  d212FilingRequired : Bool
  d212RequiredForPit : Bool
  d212RequiredForSscArt122_7 : Option Bool
  otherTitleVSscFilingOutsideArt122_7 : Option Bool
  voluntarySscElectionInCurrentYearArt180Or182_1 : Bool
  voluntarySscPaymentSchedule : Art122VoluntarySscPaymentSchedule
  pitExemptUnderArt122_6 : Bool
  requiresSeparateArt83_5LeaseRegistrationCheck : Bool
  nonExemptSourcesToDeclareCount : Nat
  associationDistributedSourcesCount : Nat
  proratedIncomeNormBani : Option Rat
  filingDueDay : Option Day
  voluntarySscPaymentDueDay : Option Day
  constitutesFiscalClaimTitleCpfArt122_9 : Bool
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: complete post-OUG 128/2024 `Art. 122(1)-(4), (6)-(7), (9)` D212
    filing determination (starting income year 2025 per OUG 128/2024 Art. II(2) & Art. 220^8(1))
    across all six `122(1)` categories (individual or association) and taxable foreign pensions
    (`Art. 130(4)` / `HG IV pct. 38(2)`), all `122(2)` mid-year activity/rental events distinguishing
    non-final personal rental changes from final-withholding `Art. 83(5)` lease events, proportional
    norm adjustment (`122(2)`), all six `122(6)(a)-(f)` domestic PIT exemptions, `122(7)`
    withheld-source Title V SSC filing separated from other Title V duties and from current-year
    voluntary/dependent `Art. 180/182^1` elections (distinguishing `Art. 220^8(3)` single 100% payment
    by 25 May 2026 for elections up to 31 July 2025 from the `Art. 182`/`182^1` 25%/75% split from
    1 August 2025), `122(3)` CPF Art. 75 May 25 deadline, and `122(9)` CPF fiscal claim title. -/
def evalArt122D212Filing (inp : Art122D212FilingFacts) : Verdict Art122D212FilingResult :=
  if inp.incomeYear < firstCoveredYear118 then
    .blocked (.beforeCoverage firstCoveredDay)
  else if inp.incomeItems.any (fun it => it.kind == .exemptFinalWithholdingArt122_6a && it.hasReportableIncomeOrFiscalLoss && !it.taxWithheldAtSource) then
    .blocked (.conflict clauseIdArt122FinalWithholdingNotWithheld clauseIdArt122FinalWithholdingNotWithheld)
  else if !inp.optedTitleVSscArt180Or182_1 && inp.voluntarySscElectionDay.isSome then
    .blocked (.conflict clauseIdArt122UnexpectedElectionDay clauseIdArt122UnexpectedElectionDay)
  else
    let electionDayValid : Verdict Unit :=
      match inp.voluntarySscElectionDay with
      | none => .value ()
      | some d =>
          let yStart := ymd (inp.incomeYear : Int) 1 1
          let yEnd := ymd (inp.incomeYear : Int) 12 31
          if d < yStart || yEnd < d then
            .blocked (.conflict clauseIdArt122InvalidElectionDay clauseIdArt122InvalidElectionDay)
          else
            .value ()
    Core.Verdict.bind electionDayValid fun _ =>
    let totalYearDays := daysInFiscalYear inp.incomeYear
    let normVerdict : Verdict (Option Rat) :=
      match inp.normProration with
      | none => .value none
      | some np =>
          if np.activeDaysInYear > totalYearDays then
            .blocked (.outOfScope scopeIdArt122InvalidNormActiveDays)
          else
            .value (some ((np.annualIncomeNormBani : Rat) * ((np.activeDaysInYear : Rat) / (totalYearDays : Rat))))
    Core.Verdict.bind normVerdict fun proratedNormOpt =>
    let nonExemptSources :=
      inp.incomeItems.filter fun it => it.kind.isArt122_1NonExempt && it.hasReportableIncomeOrFiscalLoss
    let assocSources := nonExemptSources.filter (·.realizedInAssociation)
    let hasReportableArt122_6Item : Bool :=
      inp.incomeItems.any fun it => !it.kind.isArt122_1NonExempt && it.hasReportableIncomeOrFiscalLoss
    let hasWithheldArt122_1Source : Bool :=
      inp.incomeItems.any fun it =>
        it.hasReportableIncomeOrFiscalLoss &&
        (it.kind == .exemptFinalWithholdingArt122_6a || (it.kind.isArt122_1Category && it.taxWithheldAtSource))
    let hasNonWithheldArt122_1Source : Bool :=
      inp.incomeItems.any (fun it =>
        it.kind.isArt122_1NonExempt && it.hasReportableIncomeOrFiscalLoss && !it.taxWithheldAtSource) ||
      inp.lifecycleEvent.triggersD212Pit
    let reqPit : Bool := !nonExemptSources.isEmpty || inp.lifecycleEvent.triggersD212Pit
    let pitEx122_6 : Bool := !reqPit && hasReportableArt122_6Item
    let art83_5Reg : Bool := inp.lifecycleEvent.requiresSeparateArt83_5Registration
    -- Never let a voluntary Art. 180/182^1 election bypass unknown mandatory Title V liability;
    -- also clarify the 2025 election date because Art. 220^8(3) (Art. 180 only) vs Art. 182/182^1 split changes on 2025-08-01.
    let needElecDay2025 : Bool :=
      inp.optedTitleVSscArt180Or182_1 && inp.incomeYear == 2025 && inp.voluntarySscElectionDay.isNone -- statutory-date: Codul fiscal Art. 220^8(3) (Legea nr. 141/2025)
    let missingKeys : List FactKey :=
      (if inp.owesTitleVCasOrCass.isNone then [factKeyArt122TitleVSscStatus] else []) ++
      (if needElecDay2025 then [factKeyArt122VoluntaryElectionDay] else [])
    let mandatorySscVerdict : Verdict Bool :=
      if !missingKeys.isEmpty then
        .blocked (.missing missingKeys)
      else
        match inp.owesTitleVCasOrCass with
        | some true => .value (!inp.sscFullyCoveredByFinalWithholding)
        | some false => .value false
        | none => .blocked (.missing [factKeyArt122TitleVSscStatus])
    Core.Verdict.bind mandatorySscVerdict fun hasUncoveredMandatorySsc =>
    -- When both withheld and non-withheld sources coexist alongside uncovered mandatory Title V SSC,
    -- attribution between Art. 122(7) and other Title V filing is left unresolved (none) rather than
    -- asserted unconditionally, while overall mandatory D212 filing and deadline remain settled.
    let (reqSsc122_7, otherSscOutside122_7) : Option Bool × Option Bool :=
      if !hasUncoveredMandatorySsc then
        (some false, some false)
      else if hasWithheldArt122_1Source && hasNonWithheldArt122_1Source then
        (none, none)
      else if hasWithheldArt122_1Source then
        (some true, some false)
      else
        (some false, some true)
    let mandatoryAnnualFilingReq : Bool := reqPit || hasUncoveredMandatorySsc
    let voluntaryOpt : Bool := inp.optedTitleVSscArt180Or182_1
    let volSchedule : Art122VoluntarySscPaymentSchedule :=
      if !voluntaryOpt then .notApplicable
      else
        match inp.voluntarySscElectionDay with
        | some d =>
            if d ≤ ymd 2025 7 31 then .singlePayment100PctByMay25Art220_8_3
            else .split25AtFilingAnd75ByMay25Art182
        | none => .split25AtFilingAnd75ByMay25Art182
    let needsMay25 : Bool := mandatoryAnnualFilingReq || voluntaryOpt
    let dueVerdict : Verdict (Option Day) :=
      if needsMay25 then
        Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun d => .value (some d)
      else
        .value none
    Core.Verdict.bind dueVerdict fun may25Opt =>
    .value {
      d212FilingRequired := mandatoryAnnualFilingReq
      d212RequiredForPit := reqPit
      d212RequiredForSscArt122_7 := reqSsc122_7
      otherTitleVSscFilingOutsideArt122_7 := otherSscOutside122_7
      voluntarySscElectionInCurrentYearArt180Or182_1 := voluntaryOpt
      voluntarySscPaymentSchedule := volSchedule
      pitExemptUnderArt122_6 := pitEx122_6
      requiresSeparateArt83_5LeaseRegistrationCheck := art83_5Reg
      nonExemptSourcesToDeclareCount := nonExemptSources.length
      associationDistributedSourcesCount := assocSources.length
      proratedIncomeNormBani := proratedNormOpt
      filingDueDay := if mandatoryAnnualFilingReq then may25Opt else none
      voluntarySscPaymentDueDay := if voluntaryOpt then may25Opt else none
      constitutesFiscalClaimTitleCpfArt122_9 := mandatoryAnnualFilingReq || voluntaryOpt
    }

/-!
## 5. Entrypoint 3 — `evalArt122DisabilityProrationAndDeadline` (`Art. 122(5)` + `Art. 60 pct. 1` + `CPF Art. 75`)
-/

structure Art122DisabilityDeadlineFacts where
  proration : Art60AnnualProrationFacts
  certificateObtainedYear : Nat
deriving DecidableEq, Repr

structure Art122DisabilityDeadlineResult where
  categoryEligible : Bool
  activeDaysInYear : Option Nat
  exemptCalendarDays : Option Nat
  taxableCalendarDays : Option Nat
  exemptBaseExactBani : Option Rat
  reducedTaxableBaseExactBani : Option Rat
  pitDueExactBani : Option Rat
  pitDueArt66Bani : Option Bani
  certificateYearD212DeadlineDay : Option Day
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: `Art. 122(5)` annual disability proration combining
    `Art60.evalArt60DisabilityAnnualProration` across all covered categories (individual or
    association) with the `25 May` filing deadline under `Art. 122(5)` / `CPF Art. 75`
    (the later of `fiscalYear` and `certificateObtainedYear`, so prior-year ongoing certificates
    follow the income-year May 25 deadline while retroactive certificates follow May 25 of the
    year after the certificate was obtained). -/
def evalArt122DisabilityProrationAndDeadline (inp : Art122DisabilityDeadlineFacts) :
    Verdict Art122DisabilityDeadlineResult :=
  let prorationVerdict : Verdict Art60AnnualProrationResult :=
    match evalArt60DisabilityAnnualProration inp.proration with
    | .blocked (.missing [.inputFact "inp_has_justifying_certificate" []]) =>
        .blocked (.missing [factKeyArt122ProrationCert])
    | other => other
  Core.Verdict.bind prorationVerdict fun pr =>
  if !pr.categoryEligible then
    .value {
      categoryEligible := false
      activeDaysInYear := none
      exemptCalendarDays := none
      taxableCalendarDays := none
      exemptBaseExactBani := none
      reducedTaxableBaseExactBani := none
      pitDueExactBani := none
      pitDueArt66Bani := none
      certificateYearD212DeadlineDay := none
    }
  else
    let hasExemptDays : Bool :=
      match pr.exemptCalendarDays with
      | some d => d > 0
      | none => false
    if !hasExemptDays then
      .value {
        categoryEligible := true
        activeDaysInYear := pr.activeDaysInYear
        exemptCalendarDays := pr.exemptCalendarDays
        taxableCalendarDays := pr.taxableCalendarDays
        exemptBaseExactBani := pr.exemptBaseExactBani
        reducedTaxableBaseExactBani := pr.reducedTaxableBaseExactBani
        pitDueExactBani := pr.pitDueExactBani
        pitDueArt66Bani := pr.pitDueArt66Bani
        certificateYearD212DeadlineDay := none
      }
    else if inp.certificateObtainedYear < 1900 then
      .blocked (.conflict clauseIdArt122InvalidCertYear clauseIdArt122InvalidCertYear)
    else
      let deadlineBaseYear : Nat := max inp.proration.fiscalYear inp.certificateObtainedYear
      Core.Verdict.bind (d212AnnualDueDateVerdict (deadlineBaseYear : Int)) fun certDueDay =>
      .value {
        categoryEligible := true
        activeDaysInYear := pr.activeDaysInYear
        exemptCalendarDays := pr.exemptCalendarDays
        taxableCalendarDays := pr.taxableCalendarDays
        exemptBaseExactBani := pr.exemptBaseExactBani
        reducedTaxableBaseExactBani := pr.reducedTaxableBaseExactBani
        pitDueExactBani := pr.pitDueExactBani
        pitDueArt66Bani := pr.pitDueArt66Bani
        certificateYearD212DeadlineDay := some certDueDay
      }

/-!
## 6. Entrypoint 4 — `evalArt123AnnualTaxAndPayment` (`Arts. 123(1), (1^2), (2), (7), (8)` + `Art. 66` + `CPF Art. 75`)
-/

inductive Art123PaymentDestination where
  | stateBudget
  | noneZeroTaxPayable
deriving DecidableEq, Repr

structure Art123AnnualTaxFacts where
  incomeYear : Nat
  art118IndepTaxableIncomeLei : Rat
  art118IpTaxableIncomeLei : Rat
  art118AgriculturalTaxableUnitsLei : List Rat
  art119CapitalGainTaxableUnitsLei : List Rat
  nonWithheldRentalNetUnitsLei : List Rat
  isFinalWithholdingRentalArt84Or84s1 : Bool
  shortTermRoomRentalNetUnitsLei : List Rat
  ipFlatRateArt72_1NetUnitsLei : List Rat
  art114_2k1AnrpTaxableIncomeLei : Rat
  advanceWithheldArt68_2Bani : Nat
  advanceWithheldArt114_2k1Bani : Nat
deriving DecidableEq, Repr

structure Art123AnnualTaxResult where
  incomeYear : Nat
  taxpayerSelfAssessesInPriorYearD212 : Bool
  pitArt123_1ExactBani : Rat
  pitArt123_1s2ExactBani : Rat
  pitArt123_2ExactBani : Rat
  pitArt114_2k1ExactBani : Rat
  grossAnnualPitExactBani : Rat
  grossAnnualPitArt66Bani : Bani
  totalAdvanceWithholdingCreditsBani : Nat
  netTaxPayableToStateBudgetBani : Bani
  excessRefundableUnderCpfBani : Bani
  cpfRefundProcedureAppliesArt123_8 : Bool
  paymentDestination : Art123PaymentDestination
  paymentDueDay : Option Day
  redirection3_5PctAvailableOnD212 : Bool
deriving DecidableEq, Repr

private def sumUnitsTax (rateNum rateDen : Nat) (unitsLei : List Rat) : Rat × Bani :=
  unitsLei.foldl
    (fun (exAcc, r66Acc) uLei =>
      let taxExactBani : Rat := (uLei * 100) * ((rateNum : Rat) / (rateDen : Rat))
      (exAcc + taxExactBani, r66Acc + roundArt66HalfDownRat taxExactBani))
    (0, 0)

/-- Public `Ask RoFiscal` entrypoint: complete post-OUG 128/2024 `Art. 123(1), (1^2), (2), (7), (8)`
    annual PIT settlement in D212 (`OPANAF 2736/2025` Instructions 5.2 & 56.1, D212 sections 4–5):
    - Validates `incomeYear ≥ 2025` and non-negative exact rational lei bases (supporting fractional
      `Art. 118` 70% loss-offset bases like `1,005.003` without intermediate truncation).
    - Computes 10% on the single aggregated `Art. 118(2)(b)` independent-activity total (D212 Sec. 4),
      the single aggregated `Art. 118(2^1)(b)` IP total (D212 Sec. 5), and each `Art. 118(1)`
      agriculture unit (`Art. 123(1)`), the rate of `annualCapitalGainTaxRate` for the income year on
      each `Art. 119` capital-gain unit (`Art. 123(1^2)`: 10% in the Code of 2025, 16% from income of
      2026), 10% per contract/subsection on non-withheld rentals, short-term rooms
      (`Art. 85` from 2026), and `Art. 72^1` flat-rate IP (`Art. 123(2)`), plus 10% on
      `Art. 114(2)(k^1)` ANRP income (`Art. 116(2)(b)`), applying `Art. 66` 1-leu rounding
      independently to every D212 subsection before summing Row 1.
    - Sums eligible `Art. 68^2` and `Art. 114(2)(k^1)` advance withholdings on Row 2 and computes
      one signed D212 balance (`netPay` vs `refund`, strictly mutually exclusive under `OPANAF 2736/2025`
      Instructions 56.1 and `Art. 123(8)`), with CPF refund trigger and state-budget payment due by
      the `Art. 122(3)` May 25 `CPF Art. 75` deadline. -/
def evalArt123AnnualTaxAndPayment (inp : Art123AnnualTaxFacts) : Verdict Art123AnnualTaxResult :=
  let hasNegative : Bool :=
    decide (inp.art118IndepTaxableIncomeLei < 0) ||
    decide (inp.art118IpTaxableIncomeLei < 0) ||
    inp.art118AgriculturalTaxableUnitsLei.any (fun x => decide (x < 0)) ||
    inp.art119CapitalGainTaxableUnitsLei.any (fun x => decide (x < 0)) ||
    inp.nonWithheldRentalNetUnitsLei.any (fun x => decide (x < 0)) ||
    inp.shortTermRoomRentalNetUnitsLei.any (fun x => decide (x < 0)) ||
    inp.ipFlatRateArt72_1NetUnitsLei.any (fun x => decide (x < 0)) ||
    decide (inp.art114_2k1AnrpTaxableIncomeLei < 0)
  if inp.incomeYear < firstCoveredYear118 then
    .blocked (.beforeCoverage firstCoveredDay)
  else if hasNegative then
    .blocked (.conflict clauseIdArt123NegativeBase clauseIdArt123NegativeBase)
  else if inp.isFinalWithholdingRentalArt84Or84s1 && inp.nonWithheldRentalNetUnitsLei.any (fun x => decide (0 < x)) then
    .blocked (.outOfScope scopeIdArt123FinalWithholdingRental)
  else if inp.shortTermRoomRentalNetUnitsLei.any (fun x => decide (0 < x)) && inp.incomeYear < 2026 then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 10, Art. XIII(2)(b)
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.law239WordingFirstDay)
  else
    -- `Art. 123(1^2)`: the rate of the income year, asked only when a capital gain is taxed.
    let capitalGainPit : Verdict (Rat × Bani) :=
      if inp.art119CapitalGainTaxableUnitsLei.any (fun x => decide (0 < x)) then
        (RoFiscal.Parameters.Income.annualCapitalGainTaxRate.eval (ymd inp.incomeYear 1 1)).map fun rate =>
          sumUnitsTax rate.num rate.den inp.art119CapitalGainTaxableUnitsLei
      else .value (0, 0)
    Core.Verdict.bind capitalGainPit fun (pit1s2, pit1s2Art66) =>
    -- Per-subsection Art. 66 1-leu rounding across D212 sections 4, 5 & contract subsections before Row 1 summation
    let pitIndepEx : Rat := (inp.art118IndepTaxableIncomeLei * 100) / 10
    let pitIndep66 : Bani := roundArt66HalfDownRat pitIndepEx
    let pitIpEx : Rat := (inp.art118IpTaxableIncomeLei * 100) / 10
    let pitIp66 : Bani := roundArt66HalfDownRat pitIpEx
    let (pitAgriEx, pitAgri66) := sumUnitsTax 10 100 inp.art118AgriculturalTaxableUnitsLei
    let pit1 : Rat := pitIndepEx + pitIpEx + pitAgriEx
    let pit1Art66 : Bani := pitIndep66 + pitIp66 + pitAgri66
    let (pit2RentEx, pit2Rent66) := sumUnitsTax 10 100 inp.nonWithheldRentalNetUnitsLei
    let (pit2RoomsEx, pit2Rooms66) := sumUnitsTax 10 100 inp.shortTermRoomRentalNetUnitsLei
    let (pit2IpFlatEx, pit2IpFlat66) := sumUnitsTax 10 100 inp.ipFlatRateArt72_1NetUnitsLei
    let pit2 : Rat := pit2RentEx + pit2RoomsEx + pit2IpFlatEx
    let pit2Art66 : Bani := pit2Rent66 + pit2Rooms66 + pit2IpFlat66
    let pit114_2k1 : Rat := (inp.art114_2k1AnrpTaxableIncomeLei * 100) / 10
    let pit114_2k1Art66 : Bani := roundArt66HalfDownRat pit114_2k1
    let grossExact : Rat := pit1 + pit1s2 + pit2 + pit114_2k1
    let grossArt66 : Bani := pit1Art66 + pit1s2Art66 + pit2Art66 + pit114_2k1Art66
    -- OPANAF 2736/2025 Instructions 56.1 (pp. 42-43) & Art. 123(8):
    -- Row 1 = total Art. 66 tax; Row 2 = sum of eligible Art. 68^2 and Art. 114(2)(k^1) advances;
    -- single signed balance ensures Row 3 (net payable) and Row 4 (excess refundable) are mutually exclusive.
    let credits : Nat := inp.advanceWithheldArt68_2Bani + inp.advanceWithheldArt114_2k1Bani
    let creditsInt : Bani := (credits : Int)
    let netPay : Bani := max 0 (grossArt66 - creditsInt)
    let refund : Bani := max 0 (creditsInt - grossArt66)
    let dest : Art123PaymentDestination :=
      if netPay > 0 then .stateBudget else .noneZeroTaxPayable
    let dueVerdict : Verdict (Option Day) :=
      if netPay > 0 then
        Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun d => .value (some d)
      else
        .value none
    Core.Verdict.bind dueVerdict fun dueOpt =>
    .value {
      incomeYear := inp.incomeYear
      taxpayerSelfAssessesInPriorYearD212 := true
      pitArt123_1ExactBani := pit1
      pitArt123_1s2ExactBani := pit1s2
      pitArt123_2ExactBani := pit2
      pitArt114_2k1ExactBani := pit114_2k1
      grossAnnualPitExactBani := grossExact
      grossAnnualPitArt66Bani := grossArt66
      totalAdvanceWithholdingCreditsBani := credits
      netTaxPayableToStateBudgetBani := netPay
      excessRefundableUnderCpfBani := refund
      cpfRefundProcedureAppliesArt123_8 := (refund > 0)
      paymentDestination := dest
      paymentDueDay := dueOpt
      redirection3_5PctAvailableOnD212 := false
    }

/-!
## 7. Universal Algebraic & Statutory Invariants
-/

/-- Universal `Art. 123(8)` & `OPANAF 2736/2025` Instructions 56.1 settlement conservation:
    `grossArt66 + excessRefundable = totalCredits + netTaxPayable`. -/
theorem art123_8_advance_credit_conservation (grossArt66 credits : Bani) :
    grossArt66 + max 0 (credits - grossArt66) = credits + max 0 (grossArt66 - credits) := by
  dsimp [Bani] at *
  omega

/-- Universal `OPANAF 2736/2025` Instructions 56.1 mutual-exclusion invariant: Row 3 (net tax
    payable to state budget) and Row 4 (excess refundable under CPF) can never both be positive. -/
theorem art123_8_payment_refund_mutually_exclusive (grossArt66 credits : Bani) :
    max 0 (grossArt66 - credits) = 0 ∨ max 0 (credits - grossArt66) = 0 := by
  dsimp [Bani] at *
  omega

/-- Universal `Art. 118(3)` annualization invariant: every source in the four statutory categories
    `61(a), (a^1), (c), (f)` is characterized as annual income when realized in a fraction of a year,
    while `excludedAgricultureNormOrFinalTax` is not. -/
theorem art118_3_four_categories_annualized :
    art118CategoryAnnualizedByPara3 .independentActivityRealArt61_a = true ∧
    art118CategoryAnnualizedByPara3 .intellectualPropertyRealArt61_a1 = true ∧
    art118CategoryAnnualizedByPara3 .rentalIncomeArt61_c = true ∧
    art118CategoryAnnualizedByPara3 .agricultureForestryPiscicultureRealArt61_f = true ∧
    art118CategoryAnnualizedByPara3 .excludedAgricultureNormOrFinalTax = false := by
  decide +kernel

private theorem bindVerdict_eq_value {α β : Type} {v : Verdict α} {f : α → Verdict β} {y : β}
    (h : Core.Verdict.bind v f = .value y) : ∃ x, v = .value x ∧ f x = .value y := by
  cases v with
  | value x => exact ⟨x, rfl, h⟩
  | blocked _ => simp [Core.Verdict.bind] at h
  | ask _ => simp [Core.Verdict.bind] at h

/-- Universal `Art. 122(9)` fiscal claim title invariant for modeled D212 filings: whenever
    `evalArt122D212Filing` returns a value, `constitutesFiscalClaimTitleCpfArt122_9` holds iff a
    modeled mandatory annual D212 or current-year voluntary Title V SSC election is filed. -/
theorem art122_9_claim_title_iff_modeled_filing
    (inp : Art122D212FilingFacts) (out : Art122D212FilingResult)
    (h : evalArt122D212Filing inp = .value out) :
    out.constitutesFiscalClaimTitleCpfArt122_9 =
      (out.d212FilingRequired || out.voluntarySscElectionInCurrentYearArt180Or182_1) := by
  unfold evalArt122D212Filing at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        injection h with hEq
        rw [← hEq]

/-- Universal `Art. 122(6)` PIT exemption invariant: when all income items are domestic `Art. 122(6)(a)-(f)`
    items (with no non-final `Art. 122(2)` lifecycle event), `d212RequiredForPit = false`. -/
theorem art122_6_exempt_items_never_require_pit_filing
    (inp : Art122D212FilingFacts) (out : Art122D212FilingResult)
    (hNoNonEx : (inp.incomeItems.filter fun it => it.kind.isArt122_1NonExempt && it.hasReportableIncomeOrFiscalLoss) = [])
    (hNoLife : inp.lifecycleEvent.triggersD212Pit = false)
    (h : evalArt122D212Filing inp = .value out) :
    out.d212RequiredForPit = false := by
  unfold evalArt122D212Filing at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        simp only [hNoNonEx, hNoLife, List.isEmpty_nil, Bool.not_true, Bool.false_or] at h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        obtain ⟨_, _, h⟩ := bindVerdict_eq_value h
        injection h with hEq
        rw [← hEq]

/-- Universal `Art. 118(2^4)` cap invariant: deductible CAS and CASS never exceed recalculated net income,
    so `taxableIndepIncomeExactBani ≥ 0` and `taxableIpIncomeExactBani ≥ 0`. -/
theorem art118_2s4_deductions_capped_at_recalculated_net (recalc propCas propCass : Rat) :
    let dedCas := RatUtil.minRat recalc propCas
    let rem := recalc - dedCas
    let dedCass := RatUtil.minRat rem propCass
    0 ≤ rem - dedCass := by
  dsimp only
  generalize hrem : recalc - RatUtil.minRat recalc propCas = rem
  unfold RatUtil.minRat
  split
  · simp [Rat.sub_self]
  · next h =>
      have hlt : propCass < rem := Rat.not_le.mp h
      have hle : propCass ≤ rem := Rat.le_of_lt hlt
      have hsub := (Rat.add_le_add_right (c := -propCass)).mpr hle
      simpa [Rat.sub_eq_add_neg, Rat.add_neg_cancel] using hsub

/-!
## 8. Kernel-Verified Concrete Statutory Boundary Regressions (`decide +kernel`)
-/

theorem art118_123_checks :
    -- 1. Art. 118(2),(2^1),(2^2),(2^3),(2^4),(4),(5): multi-source real-system PFA + IP + preserved loss + proportional CAS/CASS (excl. Art. 174(6) top-up)
    evalArt118AnnualTaxableIncome {
      fiscalYear := 2026
      sources := [
        { sourceId := 1, category := .independentActivityRealArt61_a, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := true, distributedFromAssociation := false
          annualResult := .netProfit 10000000
          carriedLosses := [
            { originYear := 2024, remainingLossBani := 8000000, sameTaxpayerPersonalLoss := true
              matchesCountryNatureAndSource := true, isDefinitiveTransitionalLoss := false },
            { originYear := 2025, remainingLossBani := 1000000, sameTaxpayerPersonalLoss := false
              matchesCountryNatureAndSource := true, isDefinitiveTransitionalLoss := false }
          ] },
        { sourceId := 2, category := .independentActivityRealArt61_a, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .currentYearFiscalLoss 1200000 false
          carriedLosses := [] },
        { sourceId := 3, category := .intellectualPropertyRealArt61_a1, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 10000000
          carriedLosses := [] }
      ]
      totalCasOwedArt151_1Bani := 2000000
      otherCumulatedCasIncomeArt148_3Bani := 0
      totalCassOwedArt174_1Bani := 1000000
      cassTopUpDifferenceArt174_6Bani := 500000
      otherCumulatedCassIncomeArt170_1Bani := 0
    } = .value {
      fiscalYear := 2026
      evaluatedSourcesCount := 3
      fractionalYearAnnualizedCount := 1
      associationSourcesCount := 0
      foreignSourcesCount := 0
      excludedByArt118_6Count := 0
      totalLossOffsetUsedExactBani := 7000000
      totalCurrentYearLossesPreservedBani := 1200000
      totalExpiredDefinitiveLossExactBani := 0
      totalRejectedNonPersonalLossBani := 1000000
      recalculatedIndepNetExactBani := 3000000
      recalculatedIpNetExactBani := 10000000
      recalculatedAgriculturalNetExactBani := 0
      annualizedRentalNetForArt123_2ExactBani := 0
      foreignRecalculatedNetTotalExactBani := 0
      deductibleCasIndepExactBani := 1000000
      deductibleCassIndepExactBani := 1000000
      excludedCassTopUpArt174_6Bani := 500000
      deductibleCasIpExactBani := 1000000
      taxableIndepIncomeExactBani := 1000000
      taxableIpIncomeExactBani := 9000000
      taxableAgriculturalIncomeExactBani := 0
      totalArt118TaxableIncomeExactBani := 10000000
    } ∧
    -- 2. Art. 122(6) all-exempt final withholding + final lease amendment -> no D212, Art. 83(5) flag set
    evalArt122D212Filing {
      incomeYear := 2025
      incomeItems := [
        { kind := .exemptFinalWithholdingArt122_6a, realizedInAssociation := false, taxWithheldAtSource := true, hasReportableIncomeOrFiscalLoss := true },
        { kind := .exemptSalariesArt122_6b, realizedInAssociation := false, taxWithheldAtSource := true, hasReportableIncomeOrFiscalLoss := true }
      ]
      lifecycleEvent := .finalWithholdingLeaseModifiedOrTerminatedArt83_5
      normProration := none
      owesTitleVCasOrCass := some false
      sscFullyCoveredByFinalWithholding := false
      optedTitleVSscArt180Or182_1 := false
    } = .value {
      d212FilingRequired := false
      d212RequiredForPit := false
      d212RequiredForSscArt122_7 := some false
      otherTitleVSscFilingOutsideArt122_7 := some false
      voluntarySscElectionInCurrentYearArt180Or182_1 := false
      voluntarySscPaymentSchedule := .notApplicable
      pitExemptUnderArt122_6 := true
      requiresSeparateArt83_5LeaseRegistrationCheck := true
      nonExemptSourcesToDeclareCount := 0
      associationDistributedSourcesCount := 0
      proratedIncomeNormBani := none
      filingDueDay := none
      voluntarySscPaymentDueDay := none
      constitutesFiscalClaimTitleCpfArt122_9 := false
    } ∧
    -- 3. Art. 122(7) final-withholding dividends + owes CASS -> D212 required for SSC under 122(7) by 2026-05-25
    evalArt122D212Filing {
      incomeYear := 2025
      incomeItems := [
        { kind := .exemptFinalWithholdingArt122_6a, realizedInAssociation := false, taxWithheldAtSource := true, hasReportableIncomeOrFiscalLoss := true }
      ]
      lifecycleEvent := .none
      normProration := none
      owesTitleVCasOrCass := some true
      sscFullyCoveredByFinalWithholding := false
      optedTitleVSscArt180Or182_1 := false
    } = .value {
      d212FilingRequired := true
      d212RequiredForPit := false
      d212RequiredForSscArt122_7 := some true
      otherTitleVSscFilingOutsideArt122_7 := some false
      voluntarySscElectionInCurrentYearArt180Or182_1 := false
      voluntarySscPaymentSchedule := .notApplicable
      pitExemptUnderArt122_6 := true
      requiresSeparateArt83_5LeaseRegistrationCheck := false
      nonExemptSourcesToDeclareCount := 0
      associationDistributedSourcesCount := 0
      proratedIncomeNormBani := none
      filingDueDay := some (ymd 2026 5 25)
      voluntarySscPaymentDueDay := none
      constitutesFiscalClaimTitleCpfArt122_9 := true
    } ∧
    -- 4a. Voluntary25 pre-Aug 1 (Art. 220^8(3)): single 100% payment due 2026-05-25!
    evalArt122D212Filing {
      incomeYear := 2025
      incomeItems := []
      lifecycleEvent := .none
      normProration := none
      owesTitleVCasOrCass := some false
      sscFullyCoveredByFinalWithholding := false
      optedTitleVSscArt180Or182_1 := true
      voluntarySscElectionDay := some (ymd 2025 7 31)
    } = .value {
      d212FilingRequired := false
      d212RequiredForPit := false
      d212RequiredForSscArt122_7 := some false
      otherTitleVSscFilingOutsideArt122_7 := some false
      voluntarySscElectionInCurrentYearArt180Or182_1 := true
      voluntarySscPaymentSchedule := .singlePayment100PctByMay25Art220_8_3
      pitExemptUnderArt122_6 := false
      requiresSeparateArt83_5LeaseRegistrationCheck := false
      nonExemptSourcesToDeclareCount := 0
      associationDistributedSourcesCount := 0
      proratedIncomeNormBani := none
      filingDueDay := none
      voluntarySscPaymentDueDay := some (ymd 2026 5 25)
      constitutesFiscalClaimTitleCpfArt122_9 := true
    } ∧
    -- 4b. Voluntary26 (Art. 182/182^1 election): 25%/75% split, May 25 2027 due
    evalArt122D212Filing {
      incomeYear := 2026
      incomeItems := []
      lifecycleEvent := .none
      normProration := none
      owesTitleVCasOrCass := some false
      sscFullyCoveredByFinalWithholding := false
      optedTitleVSscArt180Or182_1 := true
    } = .value {
      d212FilingRequired := false
      d212RequiredForPit := false
      d212RequiredForSscArt122_7 := some false
      otherTitleVSscFilingOutsideArt122_7 := some false
      voluntarySscElectionInCurrentYearArt180Or182_1 := true
      voluntarySscPaymentSchedule := .split25AtFilingAnd75ByMay25Art182
      pitExemptUnderArt122_6 := false
      requiresSeparateArt83_5LeaseRegistrationCheck := false
      nonExemptSourcesToDeclareCount := 0
      associationDistributedSourcesCount := 0
      proratedIncomeNormBani := none
      filingDueDay := none
      voluntarySscPaymentDueDay := some (ymd 2027 5 25)
      constitutesFiscalClaimTitleCpfArt122_9 := true
    } ∧
    -- 5. Year25RentPay (OPANAF 2736/2025 56.1 single balance): Art.118 1,000 + rent 2,000 - advance 200 -> 100 due, 0 refund
    evalArt123AnnualTaxAndPayment {
      incomeYear := 2025
      art118IndepTaxableIncomeLei := 1000
      art118IpTaxableIncomeLei := 0
      art118AgriculturalTaxableUnitsLei := []
      art119CapitalGainTaxableUnitsLei := []
      nonWithheldRentalNetUnitsLei := [2000]
      isFinalWithholdingRentalArt84Or84s1 := false
      shortTermRoomRentalNetUnitsLei := []
      ipFlatRateArt72_1NetUnitsLei := []
      art114_2k1AnrpTaxableIncomeLei := 0
      advanceWithheldArt68_2Bani := 20000
      advanceWithheldArt114_2k1Bani := 0
    } = .value {
      incomeYear := 2025
      taxpayerSelfAssessesInPriorYearD212 := true
      pitArt123_1ExactBani := 10000
      pitArt123_1s2ExactBani := 0
      pitArt123_2ExactBani := 20000
      pitArt114_2k1ExactBani := 0
      grossAnnualPitExactBani := 30000
      grossAnnualPitArt66Bani := 30000
      totalAdvanceWithholdingCreditsBani := 20000
      netTaxPayableToStateBudgetBani := 10000
      excessRefundableUnderCpfBani := 0
      cpfRefundProcedureAppliesArt123_8 := false
      paymentDestination := .stateBudget
      paymentDueDay := some (ymd 2026 5 25)
      redirection3_5PctAvailableOnD212 := false
    } ∧
    -- 6. Year25Combined & TwoRentContracts: 1,005 indep + 1,005 IP -> 200; two 1,005 rentals -> 200 (per contract); single 2,010 PFA -> 201!
    evalArt123AnnualTaxAndPayment {
      incomeYear := 2025
      art118IndepTaxableIncomeLei := 2010
      art118IpTaxableIncomeLei := 0
      art118AgriculturalTaxableUnitsLei := []
      art119CapitalGainTaxableUnitsLei := []
      nonWithheldRentalNetUnitsLei := [1005, 1005]
      isFinalWithholdingRentalArt84Or84s1 := false
      shortTermRoomRentalNetUnitsLei := []
      ipFlatRateArt72_1NetUnitsLei := []
      art114_2k1AnrpTaxableIncomeLei := 0
      advanceWithheldArt68_2Bani := 0
      advanceWithheldArt114_2k1Bani := 0
    } = .value {
      incomeYear := 2025
      taxpayerSelfAssessesInPriorYearD212 := true
      pitArt123_1ExactBani := 20100
      pitArt123_1s2ExactBani := 0
      pitArt123_2ExactBani := 20100
      pitArt114_2k1ExactBani := 0
      grossAnnualPitExactBani := 40200
      grossAnnualPitArt66Bani := 40100
      totalAdvanceWithholdingCreditsBani := 0
      netTaxPayableToStateBudgetBani := 40100
      excessRefundableUnderCpfBani := 0
      cpfRefundProcedureAppliesArt123_8 := false
      paymentDestination := .stateBudget
      paymentDueDay := some (ymd 2026 5 25)
      redirection3_5PctAvailableOnD212 := false
    } ∧
    -- 7. Exact fractional precision: 1,005.003 lei -> 100.5003 lei tax -> rounds UP to 101.00 lei under Art. 66
    evalArt123AnnualTaxAndPayment {
      incomeYear := 2025
      art118IndepTaxableIncomeLei := 1005003 / 1000
      art118IpTaxableIncomeLei := 0
      art118AgriculturalTaxableUnitsLei := []
      art119CapitalGainTaxableUnitsLei := []
      nonWithheldRentalNetUnitsLei := []
      isFinalWithholdingRentalArt84Or84s1 := false
      shortTermRoomRentalNetUnitsLei := []
      ipFlatRateArt72_1NetUnitsLei := []
      art114_2k1AnrpTaxableIncomeLei := 0
      advanceWithheldArt68_2Bani := 0
      advanceWithheldArt114_2k1Bani := 0
    } = .value {
      incomeYear := 2025
      taxpayerSelfAssessesInPriorYearD212 := true
      pitArt123_1ExactBani := 1005003 / 100
      pitArt123_1s2ExactBani := 0
      pitArt123_2ExactBani := 0
      pitArt114_2k1ExactBani := 0
      grossAnnualPitExactBani := 1005003 / 100
      grossAnnualPitArt66Bani := 10100
      totalAdvanceWithholdingCreditsBani := 0
      netTaxPayableToStateBudgetBani := 10100
      excessRefundableUnderCpfBani := 0
      cpfRefundProcedureAppliesArt123_8 := false
      paymentDestination := .stateBudget
      paymentDueDay := some (ymd 2026 5 25)
      redirection3_5PctAvailableOnD212 := false
    } ∧
    -- 8. OptPlusUnknown blocks on missing Title V status even when optedTitleVSscArt180Or182_1=true
    evalArt122D212Filing {
      incomeYear := 2026
      incomeItems := [
        { kind := .exemptFinalWithholdingArt122_6a, realizedInAssociation := false, taxWithheldAtSource := true, hasReportableIncomeOrFiscalLoss := true }
      ]
      lifecycleEvent := .none
      normProration := none
      owesTitleVCasOrCass := none
      sscFullyCoveredByFinalWithholding := false
      optedTitleVSscArt180Or182_1 := true
    } = .blocked (.missing [factKeyArt122TitleVSscStatus]) ∧
    -- 9. Income year 2024 blocks as before coverage before any refund shortcut
    evalArt123AnnualTaxAndPayment {
      incomeYear := 2024
      art118IndepTaxableIncomeLei := 0
      art118IpTaxableIncomeLei := 0
      art118AgriculturalTaxableUnitsLei := []
      art119CapitalGainTaxableUnitsLei := []
      nonWithheldRentalNetUnitsLei := []
      isFinalWithholdingRentalArt84Or84s1 := false
      shortTermRoomRentalNetUnitsLei := []
      ipFlatRateArt72_1NetUnitsLei := []
      art114_2k1AnrpTaxableIncomeLei := 0
      advanceWithheldArt68_2Bani := 50000
      advanceWithheldArt114_2k1Bani := 0
    } = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    -- 10. P1 exact rational composition (30,306.63 + 18,325.64 IP, CAS 12,150 -> 11056546584501/486322700 lei -> 2,274 lei)
    (match evalArt118AnnualTaxableIncome {
      fiscalYear := 2025
      sources := [
        { sourceId := 1, category := .intellectualPropertyRealArt61_a1, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 3030663, carriedLosses := [] },
        { sourceId := 2, category := .intellectualPropertyRealArt61_a1, jurisdiction := .foreign 276 (some true)
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 1832564, carriedLosses := [] }
      ]
      totalCasOwedArt151_1Bani := 1215000, otherCumulatedCasIncomeArt148_3Bani := 0
      totalCassOwedArt174_1Bani := 0, cassTopUpDifferenceArt174_6Bani := 0, otherCumulatedCassIncomeArt170_1Bani := 0
    } with
    | .value r118 =>
        r118.taxableIpIncomeExactBani == (11056546584501 : Rat) / 4863227 &&
        (match evalArt123AnnualTaxAndPayment {
          incomeYear := 2025
          art118IndepTaxableIncomeLei := 0
          art118IpTaxableIncomeLei := r118.taxableIpIncomeExactBani / 100
          art118AgriculturalTaxableUnitsLei := [], art119CapitalGainTaxableUnitsLei := []
          nonWithheldRentalNetUnitsLei := [], isFinalWithholdingRentalArt84Or84s1 := false
          shortTermRoomRentalNetUnitsLei := [], ipFlatRateArt72_1NetUnitsLei := []
          art114_2k1AnrpTaxableIncomeLei := 0, advanceWithheldArt68_2Bani := 0, advanceWithheldArt114_2k1Bani := 0
        } with | .value r123 => r123.grossAnnualPitArt66Bani == 227400 | _ => false)
    | _ => false) = true ∧
    -- 11. P2 cap-identical: 10,000 RO PFA + 1,000 foreign PFA (none) + 12,150 CAS settles without blocking
    (match evalArt118AnnualTaxableIncome {
      fiscalYear := 2025
      sources := [
        { sourceId := 1, category := .independentActivityRealArt61_a, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 1000000, carriedLosses := [] },
        { sourceId := 2, category := .independentActivityRealArt61_a, jurisdiction := .foreign 276 none
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 100000, carriedLosses := [] }
      ]
      totalCasOwedArt151_1Bani := 1215000, otherCumulatedCasIncomeArt148_3Bani := 0
      totalCassOwedArt174_1Bani := 0, cassTopUpDifferenceArt174_6Bani := 0, otherCumulatedCassIncomeArt170_1Bani := 0
    } with | .value r => r.deductibleCasIndepExactBani == 1000000 && r.taxableIndepIncomeExactBani == 0 | _ => false) = true ∧
    -- 12. P2 CASS-only emits row-indexed foreign SSC coverage only for independent-activity row [1], skipping IP row [2]
    evalArt118AnnualTaxableIncome {
      fiscalYear := 2025
      sources := [
        { sourceId := 1, category := .independentActivityRealArt61_a, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 10000000, carriedLosses := [] },
        { sourceId := 2, category := .independentActivityRealArt61_a, jurisdiction := .foreign 276 none
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 5000000, carriedLosses := [] },
        { sourceId := 3, category := .intellectualPropertyRealArt61_a1, jurisdiction := .foreign 276 none
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 5000000, carriedLosses := [] }
      ]
      totalCasOwedArt151_1Bani := 0, otherCumulatedCasIncomeArt148_3Bani := 0
      totalCassOwedArt174_1Bani := 243000, cassTopUpDifferenceArt174_6Bani := 0, otherCumulatedCassIncomeArt170_1Bani := 0
    } = .blocked (.missing [factKeyArt118ForeignSscCoverage 1]) ∧
    -- 13. P2 tour-pair-off rejects contradictory Art. 133(34) flags within one source
    evalArt118AnnualTaxableIncome {
      fiscalYear := 2025
      sources := [
        { sourceId := 1, category := .independentActivityRealArt61_a, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .currentYearFiscalLoss 25000 true
          carriedLosses := [
            { originYear := 2024, remainingLossBani := 50000, sameTaxpayerPersonalLoss := true
              matchesCountryNatureAndSource := true, isDefinitiveTransitionalLoss := false }
          ] }
      ]
      totalCasOwedArt151_1Bani := 0, otherCumulatedCasIncomeArt148_3Bani := 0
      totalCassOwedArt174_1Bani := 0, cassTopUpDifferenceArt174_6Bani := 0, otherCumulatedCassIncomeArt170_1Bani := 0
    } = .blocked (.conflict clauseIdArt118InvalidDefinitiveLossFlag clauseIdArt118InvalidDefinitiveLossFlag) ∧
    -- 14. P3-4 mixed-source pfaAndDiv leaves SSC attribution unresolved (none) while preserving filing & deadline
    (match evalArt122D212Filing {
      incomeYear := 2025
      incomeItems := [
        { kind := .independentActivitiesArt122_1a, realizedInAssociation := false, taxWithheldAtSource := false, hasReportableIncomeOrFiscalLoss := true },
        { kind := .exemptFinalWithholdingArt122_6a, realizedInAssociation := false, taxWithheldAtSource := true, hasReportableIncomeOrFiscalLoss := true }
      ]
      lifecycleEvent := .none, normProration := none
      owesTitleVCasOrCass := some true, sscFullyCoveredByFinalWithholding := false, optedTitleVSscArt180Or182_1 := false
    } with
    | .value r =>
        r.d212FilingRequired && r.d212RequiredForPit &&
        r.d212RequiredForSscArt122_7 == none && r.otherTitleVSscFilingOutsideArt122_7 == none &&
        r.filingDueDay == some (ymd 2026 5 25)
    | _ => false) = true ∧
    -- 15. P1 Term0 finite-decimal >8 places exact handoff (35,628.38 dom IP + 299,915.94 foreign IP, CAS 24,330 -> 3,305 lei)
    (match evalArt118AnnualTaxableIncome {
      fiscalYear := 2025
      sources := [
        { sourceId := 1, category := .intellectualPropertyRealArt61_a1, jurisdiction := .romania
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 3562838, carriedLosses := [] },
        { sourceId := 2, category := .intellectualPropertyRealArt61_a1, jurisdiction := .foreign 276 (some true)
          realizedInYearFractionOrSplitPeriods := false, distributedFromAssociation := false
          annualResult := .netProfit 29991594, carriedLosses := [] }
      ]
      totalCasOwedArt151_1Bani := 2433000, otherCumulatedCasIncomeArt148_3Bani := 0
      totalCassOwedArt174_1Bani := 0, cassTopUpDifferenceArt174_6Bani := 0, otherCumulatedCassIncomeArt170_1Bani := 0
    } with
    | .value r118 =>
        r118.taxableIpIncomeExactBani == ((6930038784001 : Rat) / 2097152) &&
        (match evalArt123AnnualTaxAndPayment {
          incomeYear := 2025
          art118IndepTaxableIncomeLei := 0
          art118IpTaxableIncomeLei := r118.taxableIpIncomeExactBani / 100
          art118AgriculturalTaxableUnitsLei := []
          art119CapitalGainTaxableUnitsLei := []
          nonWithheldRentalNetUnitsLei := []
          isFinalWithholdingRentalArt84Or84s1 := false
          shortTermRoomRentalNetUnitsLei := []
          ipFlatRateArt72_1NetUnitsLei := []
          art114_2k1AnrpTaxableIncomeLei := 0
          advanceWithheldArt68_2Bani := 0
          advanceWithheldArt114_2k1Bani := 0
        } with | .value r123 => r123.grossAnnualPitArt66Bani == 330500 | _ => false)
    | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art118_123
