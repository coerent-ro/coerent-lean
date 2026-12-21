-- ABOUTME: Level 2 Gold formalization of Fiscal Code Arts. 40^1, 40^2, 40^3, 40^4, 40^5, 40^6, 40^7, 40^9 & 40^10 (Title II Chapter III^1 ATAD Anti-Avoidance Rules).
-- ABOUTME: Covers ATAD definitions, borrowing-cost caps/EU infra/reorg/asset-value/pre-2018 Art. 27 carryforwards, exit tax/instalments/Art. 42^10 waiver/EEA recovery/inbound basis, GAAR Title II recomputation, CFC control/period/PE-loss/relief/Art. 39 credit, hybrid mismatches, reverse hybrids, OECD Action 2 & ATAD directive transposition.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art40s1_40s10_Atad

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (50 Active Title II Chapter III^1 Statutory Nodes in `T02`)

Pins all 50 active statutory nodes across Fiscal Code Arts. 40^1, 40^2(1)-(9), 40^3(1)-(7),(9)-(11)
(noting Art. 40^3(8) is repealed), 40^4(1)-(3), 40^5(1)-(11), 40^6(1)-(7), 40^7(1)-(2), 40^9, and
40^10 against `RoFiscal.Generated.CF.T02.tree` using their exact `normalize_v1` SHA-256 digests from
the 10 Dec 2026 Fiscal Code snapshot.
-/

/-- All 50 active Title II Chapter III^1 (`T02`) statutory nodes pinned for ATAD Arts. 40^1–40^10. -/
def art40s1_40s10_cites : List Cite := [
  { art := 4001, para :=    0, textSha := 39618091760510949608117236828114066956783245501216630697389826694009611062568 }, -- Art. 40^1
  { art := 4002, para :=  100, textSha := 66100876910555398376371407093683435311998046740229266391885009162133606795198 }, -- Art. 40^2(1)
  { art := 4002, para :=  200, textSha := 73329419489514466695956695886004326297087271176368188271149172787017357901931 }, -- Art. 40^2(2)
  { art := 4002, para :=  300, textSha := 26246482161894293573609225734250101067005134208809888203576334846599783525375 }, -- Art. 40^2(3)
  { art := 4002, para :=  400, textSha := 73610712344544691921627466336054905411503929318864986560716172467313166341756 }, -- Art. 40^2(4)
  { art := 4002, para :=  500, textSha := 81507736257248014867625524448427543080504676055432217641489721098216574023653 }, -- Art. 40^2(5)
  { art := 4002, para :=  600, textSha := 49881404659645532926755866931514822573421872178761259151597884550699265015605 }, -- Art. 40^2(6)
  { art := 4002, para :=  700, textSha := 25945497165587675939001318833618618978521713244676922131642959576655246483855 }, -- Art. 40^2(7)
  { art := 4002, para :=  701, textSha := 87506606537451264804593642170944708452219394928938577612697537816509250164551 }, -- Art. 40^2(7^1)
  { art := 4002, para :=  800, textSha := 41454897217144914366396428155573723754152289702560144263460237515793604771986 }, -- Art. 40^2(8)
  { art := 4002, para :=  900, textSha := 19148416207085729603179846886504304681475770058723019797410648452865192557048 }, -- Art. 40^2(9)
  { art := 4003, para :=  100, textSha := 114220343243940430754889089523812664203145185422221231332326937029149539584851 }, -- Art. 40^3(1)
  { art := 4003, para :=  200, textSha := 104996110662817060061366401107105165268097299304507142396782968507017323431744 }, -- Art. 40^3(2)
  { art := 4003, para :=  300, textSha := 53280058416021516820694892712647053343210558924987374639173375490206374938535 }, -- Art. 40^3(3)
  { art := 4003, para :=  400, textSha := 65365900641824471426519708876356382846214718070113493532189020752763190135491 }, -- Art. 40^3(4)
  { art := 4003, para :=  401, textSha := 2515191224831146755219836911165030359203046665426431174486461958684642850227 }, -- Art. 40^3(4^1)
  { art := 4003, para :=  402, textSha := 87819049606854426426848122318949818492569940464839883179484939905802911829922 }, -- Art. 40^3(4^2)
  { art := 4003, para :=  403, textSha := 70528415842901178388955805964499794581475979378338632744225400424696403193828 }, -- Art. 40^3(4^3)
  { art := 4003, para :=  404, textSha := 112420720948796559959505585296426053770549239661921433876330702934779292530192 }, -- Art. 40^3(4^4)
  { art := 4003, para :=  500, textSha := 54274562235512835771290125199634620473344102451223913349460324297346604086641 }, -- Art. 40^3(5)
  { art := 4003, para :=  600, textSha := 71292106894598811478847322617491480223354213878732580847196840858465116986015 }, -- Art. 40^3(6)
  { art := 4003, para :=  700, textSha := 35778885959751841716009657299532986108475995948833082847366857582824076983993 }, -- Art. 40^3(7)
  { art := 4003, para :=  900, textSha := 104814233922903458009758234325472289326184959965275821754626639954892156253908 }, -- Art. 40^3(9)
  { art := 4003, para := 1000, textSha := 30342522157467067890289660718030624925946836334053384017122683439818273385730 }, -- Art. 40^3(10)
  { art := 4003, para := 1100, textSha := 39843846158706418701696557570763714564894839687099160595868384113813913898591 }, -- Art. 40^3(11)
  { art := 4004, para :=  100, textSha := 107991512732349398217638354315708500245149584564486690825460032470262759097115 }, -- Art. 40^4(1)
  { art := 4004, para :=  200, textSha := 57996819883335457928282669335004580796064523997218412871013376980986002926538 }, -- Art. 40^4(2)
  { art := 4004, para :=  300, textSha := 28255840806341194321047350143812177878957318940938401352515676923332025277569 }, -- Art. 40^4(3)
  { art := 4005, para :=  100, textSha := 6255166743163476512660187537782355369419725012513283584535781989335427653464 }, -- Art. 40^5(1)
  { art := 4005, para :=  200, textSha := 9155007937607385015539609420552812318251713346461697482478249537631022468447 }, -- Art. 40^5(2)
  { art := 4005, para :=  300, textSha := 33468084628402416116739494512456197618705294907594599931665560390851008902291 }, -- Art. 40^5(3)
  { art := 4005, para :=  400, textSha := 102829558855438967231927078462827218206216855853775430182868085955588966293453 }, -- Art. 40^5(4)
  { art := 4005, para :=  500, textSha := 6150844628560774348815785207674049713864962041025339020614509737136932041976 }, -- Art. 40^5(5)
  { art := 4005, para :=  600, textSha := 93892841963663392283600108029251756369710573103207461442887033583058576767586 }, -- Art. 40^5(6)
  { art := 4005, para :=  700, textSha := 32428748973239224450507263247972585190621016880738979473199299748945714523750 }, -- Art. 40^5(7)
  { art := 4005, para :=  800, textSha := 18986812952892314076287114806335342536992749608788927486643830950357187040757 }, -- Art. 40^5(8)
  { art := 4005, para :=  900, textSha := 38630923516232832616131583689092220374966543662731981125041372744001127985700 }, -- Art. 40^5(9)
  { art := 4005, para := 1000, textSha := 95099208233966444396742333698281002302580902524401714114483315765264938588753 }, -- Art. 40^5(10)
  { art := 4005, para := 1100, textSha := 22950583376436462443987997015819012986827886458882236807282173890217559202128 }, -- Art. 40^5(11)
  { art := 4006, para :=  100, textSha := 85250097768807913162521552941754806149207110940374349803572676554503119406887 }, -- Art. 40^6(1)
  { art := 4006, para :=  200, textSha := 111982285144503365099256000627350196686093564751623313137892586487619336077128 }, -- Art. 40^6(2)
  { art := 4006, para :=  300, textSha := 12060727296023494959037920431635059664600841741303779643213186972806012804015 }, -- Art. 40^6(3)
  { art := 4006, para :=  400, textSha := 15325339699627019988945137062981214203442303555330731291174248055739035589342 }, -- Art. 40^6(4)
  { art := 4006, para :=  500, textSha := 73641860306392309222666322477813580179146844934214500777460944989723446644260 }, -- Art. 40^6(5)
  { art := 4006, para :=  600, textSha := 62793181191709721614849053709318367653424285642109223397108949395303843218814 }, -- Art. 40^6(6)
  { art := 4006, para :=  700, textSha := 22855970302402647056199697061840503082337020902745469549855274596114572479747 }, -- Art. 40^6(7)
  { art := 4007, para :=  100, textSha := 88413146816060038104141825699658155314425952391908871910222313035293087817401 }, -- Art. 40^7(1)
  { art := 4007, para :=  200, textSha := 73599043480119640803566716832017727817170272557868398361709368655240617011486 }, -- Art. 40^7(2)
  { art := 4009, para :=    0, textSha := 107674061440800789006647714868762648925930048991653710490256774615572006843451 }, -- Art. 40^9
  { art := 4010, para :=    0, textSha := 53708215573044135481403210796283344771096347562978247957478210124095607461723 }  -- Art. 40^10
]

/-- Check that a pinned `Cite` exists, is active, and matches its SHA-256 digest in `T02.tree`. -/
def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Kernel-checked freshness proof for all 50 active ATAD nodes in `T02.tree`. -/
theorem art40s1_40s10_cites_fresh :
    art40s1_40s10_cites.length = 50 ∧
    art40s1_40s10_cites.all citeMatchesT02 = true := by
  decide +kernel

/-- Kernel-checked single-bit mutation detector across all 50 pinned ATAD digests. -/
theorem art40s1_40s10_cites_mutation_detected :
    art40s1_40s10_cites.all (fun c => !citeMatchesT02 { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Helpers & Statutory Constants
-/

private def atadCitRate : Rat := 16 / 100
private def atadEbitdaRate : Rat := 30 / 100
private def atadArt31LossCapRate : Rat := 70 / 100
private def atadCpf197StandardDailyRate : Rat := 2 / 10000
private def atadCpf197PreferentialDailyRate : Rat := 15 / 100000

/-- Validated ATAD calendar date predicate (`1900 <= year <= 2100` and valid Gregorian date). -/
private def isAtadDateValid (d : Core.Date) : Bool :=
  d.year ≥ 1900 && d.year ≤ 2100 && d.isValid

private def addMonthsDay25 (startYear : Int) (startMonth addM : Nat) : Core.Date :=
  let total0 := (startMonth - 1) + addM
  let y := startYear + Int.ofNat (total0 / 12)
  let m := (total0 % 12) + 1
  { year := y, month := m, day := 25 }

private def optMissing {α : Type} (o : Option α) (k : FactKey) : List FactKey :=
  match o with
  | none => [k]
  | some _ => []

/-- Outcome status for ATAD evaluations (never emits false 0%/No on unresolved evidence). -/
inductive AtadEvalStatus where
  | resolved
  | needsEvidence
  | disputedAllocation
  | outsideScope
  | invalidInput
deriving DecidableEq, Repr

/-!
## 3. Art. 40^1 — Specific ATAD Definitions
-/

/-- Financial undertaking category under `Art. 40^1 pct. 5 lit. a)-i)` (note: no `lit. e)` in statute). -/
inductive AtadFinancialUndertakingKind where
  | none
  | creditOrInvestmentOrFundManager_a
  | insurer_b
  | reinsurer_c
  | privatePensionAdmin_d
  | aif_f
  | ucits_g
  | centralCounterparty_h
  | centralSecuritiesDepository_i
deriving DecidableEq, Repr

/-- Hybrid mismatch pattern under `Art. 40^1 pct. 11`. -/
inductive AtadHybridPattern where
  | none
  | deductionWithoutInclusionFinancialInstrument_11a_i
  | deductionWithoutInclusionPaymentToHybridEntity_11a_ii
  | deductionWithoutInclusionAllocationBetweenHoAndPermanentEstablishment_11a_iii
  | deductionWithoutInclusionDisregardedPermanentEstablishment_11a_iv
  | deductionWithoutInclusionPaymentByHybridEntity_11a_v
  | deductionWithoutInclusionDeemedPermanentEstablishmentPayment_11a_vi
  | doubleDeduction_11e_ii
deriving DecidableEq, Repr

/-- Relationship connecting parties under `Art. 40^1 pct. 11 lit. d)`. -/
inductive AtadPartyLink where
  | unrelatedNonStructured
  | associatedEnterprise
  | headOfficeAndPermanentEstablishmentOrTwoPes
  | structuredArrangement
deriving DecidableEq, Repr

/-- Scope selector for `Art. 40^1 pct. 4` (25%) vs `Art. 40^1 pct. 4^1` (50% hybrid rules). -/
inductive AtadAssociationScope where
  | generalChapter_25pct
  | hybridRule_50pct
deriving DecidableEq, Repr

/-- Input for `evalArt40s1AtadDefinitions` (`Art. 40^1 pct. 1-13`). -/
structure Art40s1Facts where
  borrowingCostsTotal : Rat
  interestAndEquivalentIncome : Rat
  associationScope : AtadAssociationScope
  directAndIndirectVotingPct : Rat
  directAndIndirectCapitalPct : Rat
  directAndIndirectProfitPct : Rat
  actingTogetherAddedPct : Rat
  actingTogetherCapitalAddedPct : Rat
  sameConsolidatedFinancialGroup : Bool
  significantManagementInfluence : Bool
  financialUndertakingKind : AtadFinancialUndertakingKind
  hybridPattern : AtadHybridPattern
  partyLink : AtadPartyLink
  payeeIncludesWithin12MonthsOrReasonableArmLength : Option Bool
  regulatedMarketFinancialTraderIncludesAllReceipts : Option Bool
  payerAllowsOffsetAgainstNonDualInclusion : Option Bool
deriving DecidableEq, Repr

/-- Output for `evalArt40s1AtadDefinitions`. -/
structure Art40s1Result where
  status : AtadEvalStatus
  exceedingBorrowingCosts : Option Rat
  applicableAssociationThresholdPct : Nat
  effectiveMaxParticipationPct : Rat
  isAssociatedEnterprise : Bool
  isFinancialUndertaking : Bool
  qualifiesAsHybridMismatch : Option Bool
  regulatedMarketTraderCarveOutApplied : Bool
  needsPayeeInclusionEvidence : Bool
  needsNonDualOffsetEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def patternUsesFiftyPctHybridTest (pat : AtadHybridPattern) : Bool :=
  match pat with
  | .deductionWithoutInclusionPaymentToHybridEntity_11a_ii
  | .deductionWithoutInclusionAllocationBetweenHoAndPermanentEstablishment_11a_iii
  | .deductionWithoutInclusionDisregardedPermanentEstablishment_11a_iv
  | .deductionWithoutInclusionPaymentByHybridEntity_11a_v
  | .doubleDeduction_11e_ii => true
  | _ => false

/-- `Art. 40^1 pct. 1-13`: Evaluates exceeding borrowing costs (`pct. 2`), associated-enterprise status
    (`pct. 4` 25% vs `pct. 4^1` 50% + separate voting/capital acting-together + consolidated group +
    significant influence, rejecting >100% totals), financial undertaking status (`pct. 5`), and hybrid
    mismatch qualification (`pct. 11`, using the 50% hybrid test independently of `associationScope` for
    `pt. 11(a)(ii)-(v)/(e)(ii)`, requiring ordinary non-structured trading for the regulated-market
    financial-trader carve-out `lit. b)` & `(e)(xiv)`, and prompting when trader evidence is missing). -/
def evalArt40s1AtadDefinitions (inp : Art40s1Facts) : Art40s1Result :=
  let effVotingCheck := inp.directAndIndirectVotingPct + inp.actingTogetherAddedPct
  let effCapitalCheck := inp.directAndIndirectCapitalPct + inp.actingTogetherCapitalAddedPct
  if inp.borrowingCostsTotal < 0 || inp.interestAndEquivalentIncome < 0 ||
     inp.directAndIndirectVotingPct < 0 || inp.directAndIndirectVotingPct > 100 ||
     inp.directAndIndirectCapitalPct < 0 || inp.directAndIndirectCapitalPct > 100 ||
     inp.directAndIndirectProfitPct < 0 || inp.directAndIndirectProfitPct > 100 ||
     inp.actingTogetherAddedPct < 0 || inp.actingTogetherAddedPct > 100 ||
     inp.actingTogetherCapitalAddedPct < 0 || inp.actingTogetherCapitalAddedPct > 100 ||
     effVotingCheck > 100 || effCapitalCheck > 100 then
    { status := .invalidInput
      exceedingBorrowingCosts := none
      applicableAssociationThresholdPct := 25
      effectiveMaxParticipationPct := 0
      isAssociatedEnterprise := false
      isFinancialUndertaking := false
      qualifiesAsHybridMismatch := none
      regulatedMarketTraderCarveOutApplied := false
      needsPayeeInclusionEvidence := false
      needsNonDualOffsetEvidence := false
      missingFacts := [] }
  else
    let ebc := RatUtil.clampNonneg (inp.borrowingCostsTotal - inp.interestAndEquivalentIncome)
    -- General association test respects `associationScope` when no hybrid pattern is active;
    -- hybrid patterns `11(a)(ii)-(v)` and `11(e)(ii)` ALWAYS apply the 50% hybrid test independently of `associationScope`!
    let hybridPatternActive := inp.hybridPattern != .none
    let use50 := if hybridPatternActive then patternUsesFiftyPctHybridTest inp.hybridPattern
                 else inp.associationScope == .hybridRule_50pct
    let useHybridExtras := hybridPatternActive || inp.associationScope == .hybridRule_50pct
    let thresholdNat : Nat := if use50 then 50 else 25
    let thresholdRat : Rat := (thresholdNat : Rat)
    let effVoting := inp.directAndIndirectVotingPct + (if useHybridExtras then inp.actingTogetherAddedPct else 0)
    let effCapital := inp.directAndIndirectCapitalPct + (if useHybridExtras then inp.actingTogetherCapitalAddedPct else 0)
    let effMax := RatUtil.maxRat (RatUtil.maxRat effVoting effCapital) inp.directAndIndirectProfitPct
    let assocByPct := decide (thresholdRat ≤ effMax)
    let assocByHybridExtra := useHybridExtras && (inp.sameConsolidatedFinancialGroup || inp.significantManagementInfluence)
    let isAssoc := assocByPct || assocByHybridExtra
    let isFin := inp.financialUndertakingKind != .none
    let inLinkScope :=
      match inp.partyLink with
      | .unrelatedNonStructured => isAssoc
      | .associatedEnterprise => isAssoc
      | .headOfficeAndPermanentEstablishmentOrTwoPes => true
      | .structuredArrangement => true
    match inp.hybridPattern with
    | .none =>
        { status := .resolved
          exceedingBorrowingCosts := some ebc
          applicableAssociationThresholdPct := thresholdNat
          effectiveMaxParticipationPct := effMax
          isAssociatedEnterprise := isAssoc
          isFinancialUndertaking := isFin
          qualifiesAsHybridMismatch := some false
          regulatedMarketTraderCarveOutApplied := false
          needsPayeeInclusionEvidence := false
          needsNonDualOffsetEvidence := false
          missingFacts := [] }
    | .deductionWithoutInclusionFinancialInstrument_11a_i =>
        if !inLinkScope then
          { status := .resolved
            exceedingBorrowingCosts := some ebc
            applicableAssociationThresholdPct := thresholdNat
            effectiveMaxParticipationPct := effMax
            isAssociatedEnterprise := isAssoc
            isFinancialUndertaking := isFin
            qualifiesAsHybridMismatch := some false
            regulatedMarketTraderCarveOutApplied := false
            needsPayeeInclusionEvidence := false
            needsNonDualOffsetEvidence := false
            missingFacts := [] }
        else
          -- Art. 40^1 pct. 11 lit. b) & (e)(xiv): dealer carve-out applies ONLY to ordinary non-structured trading!
          let traderAllowed := inp.partyLink != .structuredArrangement
          if traderAllowed && inp.regulatedMarketFinancialTraderIncludesAllReceipts == some true then
            { status := .resolved
              exceedingBorrowingCosts := some ebc
              applicableAssociationThresholdPct := thresholdNat
              effectiveMaxParticipationPct := effMax
              isAssociatedEnterprise := isAssoc
              isFinancialUndertaking := isFin
              qualifiesAsHybridMismatch := some false
              regulatedMarketTraderCarveOutApplied := true
              needsPayeeInclusionEvidence := false
              needsNonDualOffsetEvidence := false
              missingFacts := [] }
          else
            match inp.payeeIncludesWithin12MonthsOrReasonableArmLength with
            | some true =>
                { status := .resolved
                  exceedingBorrowingCosts := some ebc
                  applicableAssociationThresholdPct := thresholdNat
                  effectiveMaxParticipationPct := effMax
                  isAssociatedEnterprise := isAssoc
                  isFinancialUndertaking := isFin
                  qualifiesAsHybridMismatch := some false
                  regulatedMarketTraderCarveOutApplied := false
                  needsPayeeInclusionEvidence := false
                  needsNonDualOffsetEvidence := false
                  missingFacts := [] }
            | none =>
                let mf :=
                  [.inputFact "inp_payee_includes_within12_months_or_reasonable_arm_length" []] ++
                  (if traderAllowed then
                    optMissing inp.regulatedMarketFinancialTraderIncludesAllReceipts
                      (.inputFact "inp_regulated_market_financial_trader_includes_all_receipts" [])
                   else [])
                { status := .needsEvidence
                  exceedingBorrowingCosts := some ebc
                  applicableAssociationThresholdPct := thresholdNat
                  effectiveMaxParticipationPct := effMax
                  isAssociatedEnterprise := isAssoc
                  isFinancialUndertaking := isFin
                  qualifiesAsHybridMismatch := none
                  regulatedMarketTraderCarveOutApplied := false
                  needsPayeeInclusionEvidence := true
                  needsNonDualOffsetEvidence := false
                  missingFacts := mf }
            | some false =>
                -- When non-structured and trader evidence is missing, ask before certifying mismatch Yes!
                if traderAllowed && inp.regulatedMarketFinancialTraderIncludesAllReceipts.isNone then
                  { status := .needsEvidence
                    exceedingBorrowingCosts := some ebc
                    applicableAssociationThresholdPct := thresholdNat
                    effectiveMaxParticipationPct := effMax
                    isAssociatedEnterprise := isAssoc
                    isFinancialUndertaking := isFin
                    qualifiesAsHybridMismatch := none
                    regulatedMarketTraderCarveOutApplied := false
                    needsPayeeInclusionEvidence := true
                    needsNonDualOffsetEvidence := false
                    missingFacts := [.inputFact "inp_regulated_market_financial_trader_includes_all_receipts" []] }
                else
                  { status := .resolved
                    exceedingBorrowingCosts := some ebc
                    applicableAssociationThresholdPct := thresholdNat
                    effectiveMaxParticipationPct := effMax
                    isAssociatedEnterprise := isAssoc
                    isFinancialUndertaking := isFin
                    qualifiesAsHybridMismatch := some true
                    regulatedMarketTraderCarveOutApplied := false
                    needsPayeeInclusionEvidence := false
                    needsNonDualOffsetEvidence := false
                    missingFacts := [] }
    | .deductionWithoutInclusionPaymentByHybridEntity_11a_v | .deductionWithoutInclusionDeemedPermanentEstablishmentPayment_11a_vi | .doubleDeduction_11e_ii =>
        if !inLinkScope then
          { status := .resolved
            exceedingBorrowingCosts := some ebc
            applicableAssociationThresholdPct := thresholdNat
            effectiveMaxParticipationPct := effMax
            isAssociatedEnterprise := isAssoc
            isFinancialUndertaking := isFin
            qualifiesAsHybridMismatch := some false
            regulatedMarketTraderCarveOutApplied := false
            needsPayeeInclusionEvidence := false
            needsNonDualOffsetEvidence := false
            missingFacts := [] }
        else
          match inp.payerAllowsOffsetAgainstNonDualInclusion with
          | none =>
              { status := .needsEvidence
                exceedingBorrowingCosts := some ebc
                applicableAssociationThresholdPct := thresholdNat
                effectiveMaxParticipationPct := effMax
                isAssociatedEnterprise := isAssoc
                isFinancialUndertaking := isFin
                qualifiesAsHybridMismatch := none
                regulatedMarketTraderCarveOutApplied := false
                needsPayeeInclusionEvidence := false
                needsNonDualOffsetEvidence := true
                missingFacts := [.inputFact "inp_payer_allows_offset_against_non_dual_inclusion" []] }
          | some nonDualAllowed =>
              { status := .resolved
                exceedingBorrowingCosts := some ebc
                applicableAssociationThresholdPct := thresholdNat
                effectiveMaxParticipationPct := effMax
                isAssociatedEnterprise := isAssoc
                isFinancialUndertaking := isFin
                qualifiesAsHybridMismatch := some nonDualAllowed
                regulatedMarketTraderCarveOutApplied := false
                needsPayeeInclusionEvidence := false
                needsNonDualOffsetEvidence := false
                missingFacts := [] }
    | .deductionWithoutInclusionPaymentToHybridEntity_11a_ii | .deductionWithoutInclusionAllocationBetweenHoAndPermanentEstablishment_11a_iii | .deductionWithoutInclusionDisregardedPermanentEstablishment_11a_iv =>
        { status := .resolved
          exceedingBorrowingCosts := some ebc
          applicableAssociationThresholdPct := thresholdNat
          effectiveMaxParticipationPct := effMax
          isAssociatedEnterprise := isAssoc
          isFinancialUndertaking := isFin
          qualifiesAsHybridMismatch := some inLinkScope
          regulatedMarketTraderCarveOutApplied := false
          needsPayeeInclusionEvidence := false
          needsNonDualOffsetEvidence := false
          missingFacts := [] }

/-!
## 4. Art. 40^2 — Excessive Borrowing Costs, EU Infrastructure, Reorganization, Asset Fiscal Value & Pre-2018 Art. 27
-/

/-- Corporate reorganization type under `Art. 40^2(7)` sentences 2–3. -/
inductive Art40s2ReorganizationKind where
  | none
  | mergerOrDivisionCeasingExistence
  | partialSpinOffRetainingExistence
deriving DecidableEq, Repr

/-- Entity category for the `Art. 40^2(4)` final sentence exemption from the EUR 500,000 affiliated sub-cap. -/
inductive Art40s2FinancialSubcapExemption where
  | none
  | roCreditInstitution
  | roBranchForeignCreditInstitution
  | roNonBankFinancialInstitution
  | roBranchForeignNonBankFinancialInstitution
  | investmentFirm
deriving DecidableEq, Repr

/-- Input for `evalArt40s2BorrowingLimitsAndCarryforward` (`Art. 40^2(1)-(9)`). -/
structure Art40s2Facts where
  isIndependentEntityArt40s2_5 : Bool
  financialSubcapExemption : Art40s2FinancialSubcapExemption
  accountingRevenue : Rat
  accountingExpense : Rat
  nonTaxableRevenue : Rat
  citExpense : Rat
  taxDepreciationArt28 : Rat
  currentAffiliatedNonAssetEbc : Rat
  currentOtherEbc : Rat
  openingCarryforwardAffiliated : Rat
  openingCarryforwardOther : Rat
  pre2018Art27CarryforwardAffiliated : Rat
  pre2018Art27CarryforwardOther : Rat
  bnrRateEndOfPeriodOpt : Option Rat
  affiliatedShelteredInCapOpt : Option Rat
  -- Art. 40^2(6) EU long-term public infrastructure project
  infraBorrowingCosts : Rat
  infraInterestIncome : Rat
  infraProjectIsAffiliated : Bool
  infraOperatorRegisteredInEu : Option Bool
  infraCostsAssetsRevenuesInEu : Option Bool
  -- Art. 40^2(7) reorganization carryforward succession
  reorganizationKind : Art40s2ReorganizationKind
  reorganizationTransferredAssets : Rat
  reorganizationRetainedAssets : Rat
  -- Art. 40^2(8) & HG pct. 40^1(4) asset fiscal value exclusion (post-1 Jan 2018 assets only!)
  assetRawFiscalValue : Rat
  capitalizedBorrowingCostsInAsset : Rat
  assetAcquiredOrProducedAfterJan1_2018Opt : Option Bool
deriving DecidableEq, Repr

/-- Output for `evalArt40s2BorrowingLimitsAndCarryforward`. -/
structure Art40s2Result where
  status : AtadEvalStatus
  taxEbitda : Option Rat
  euInfraExcludedEbc : Option Rat
  safeHarborCap1MLei : Option Rat
  affiliatedSubCap500kLei : Option Rat
  safeHarborDeductible : Option Rat
  ebitda30PctDeductible : Option Rat
  pre2018IndependentFullDeduction : Option Rat
  totalDeductible : Option Rat
  closingCarryforwardTotal : Option Rat
  closingCarryforwardAffiliated : Option Rat
  closingCarryforwardOther : Option Rat
  reorganizationTransferredCarryforward : Option Rat
  reorganizationRetainedCarryforward : Option Rat
  adjustedAssetFiscalValueArt40s2_8 : Option Rat
  borrowingCostsExcludedFromAssetValue : Option Bool
  needsBnrRate : Bool
  needsInfraEuVerification : Bool
  needsShelteredAllocation : Bool
  needsAssetDateEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkArt40s2Failure (st : AtadEvalStatus) (needBnr needInfra needAlloc needAssetDate : Bool)
    (missing : List FactKey) : Art40s2Result :=
  { status := st
    taxEbitda := none
    euInfraExcludedEbc := none
    safeHarborCap1MLei := none
    affiliatedSubCap500kLei := none
    safeHarborDeductible := none
    ebitda30PctDeductible := none
    pre2018IndependentFullDeduction := none
    totalDeductible := none
    closingCarryforwardTotal := none
    closingCarryforwardAffiliated := none
    closingCarryforwardOther := none
    reorganizationTransferredCarryforward := none
    reorganizationRetainedCarryforward := none
    adjustedAssetFiscalValueArt40s2_8 := none
    borrowingCostsExcludedFromAssetValue := none
    needsBnrRate := needBnr
    needsInfraEuVerification := needInfra
    needsShelteredAllocation := needAlloc
    needsAssetDateEvidence := needAssetDate
    missingFacts := missing }

/-- `Art. 40^2(1)-(9)`: Full borrowing-cost limitation engine extending `ProfitDeep` with:
    - `Art. 40^2(4)` explicit EUR 500k exemption enumeration;
    - `Art. 40^2(6)` EU public infrastructure exclusion (recombining signed failed-project net costs
      BEFORE flooring at 0 and respecting affiliation so excess project interest income is never lost!);
    - `Art. 40^2(7)` carryforward transfer on merger/full division (aggregate) and split on partial spin-off
      requiring strictly positive transferred and retained assets;
    - `Art. 40^2(7^1)` proportional allocation separating invalid out-of-range sheltered amounts from missing evidence;
    - `Art. 40^2(8)` & `HG pct. 40^1(4)` post-1 Jan 2018 asset fiscal-value exclusion for non-independent entities;
    - `Art. 40^2(9)` pre-31 Dec 2017 Art. 27 carryforward. -/
def evalArt40s2BorrowingLimitsAndCarryforward (inp : Art40s2Facts) : Art40s2Result :=
  if inp.currentAffiliatedNonAssetEbc < 0 || inp.currentOtherEbc < 0 ||
     inp.openingCarryforwardAffiliated < 0 || inp.openingCarryforwardOther < 0 ||
     inp.pre2018Art27CarryforwardAffiliated < 0 || inp.pre2018Art27CarryforwardOther < 0 ||
     inp.infraBorrowingCosts < 0 || inp.infraInterestIncome < 0 ||
     inp.reorganizationTransferredAssets < 0 || inp.reorganizationRetainedAssets < 0 ||
     inp.assetRawFiscalValue < 0 || inp.capitalizedBorrowingCostsInAsset < 0 ||
     inp.capitalizedBorrowingCostsInAsset > inp.assetRawFiscalValue then
    mkArt40s2Failure .invalidInput false false false false []
  else
    let reorgTotalAssets := inp.reorganizationTransferredAssets + inp.reorganizationRetainedAssets
    let reorgInvalid :=
      match inp.reorganizationKind with
      | .none => false
      | .mergerOrDivisionCeasingExistence => decide (inp.reorganizationTransferredAssets ≤ 0) || decide (inp.reorganizationRetainedAssets > 0)
      | .partialSpinOffRetainingExistence => decide (inp.reorganizationTransferredAssets ≤ 0) || decide (inp.reorganizationRetainedAssets ≤ 0)
    if reorgInvalid then
      mkArt40s2Failure .invalidInput false false false false []
    else
      let hasInfra := decide (inp.infraBorrowingCosts > 0 ∨ inp.infraInterestIncome > 0)
      let infraQualOpt : Option Bool :=
        if !hasInfra then some false
        else match inp.infraOperatorRegisteredInEu, inp.infraCostsAssetsRevenuesInEu with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
      match infraQualOpt with
      | none =>
          let mf :=
            optMissing inp.infraOperatorRegisteredInEu (.inputFact "inp_infra_operator_registered_in_eu" []) ++
            optMissing inp.infraCostsAssetsRevenuesInEu (.inputFact "inp_infra_costs_assets_revenues_in_eu" [])
          mkArt40s2Failure .needsEvidence false true false false mf
      | some infraQual =>
          -- HG pct. 40^1(4): Art. 40^2(8) asset borrowing-cost exclusion applies ONLY to assets acquired/produced after 1 Jan 2018!
          let assetDateOpt : Option Bool :=
            if inp.isIndependentEntityArt40s2_5 || inp.capitalizedBorrowingCostsInAsset == 0 then some false
            else inp.assetAcquiredOrProducedAfterJan1_2018Opt
          match assetDateOpt with
          | none =>
              mkArt40s2Failure .needsEvidence false false false true
                [.inputFact "inp_asset_acquired_or_produced_after_jan1_2018_opt" []]
          | some assetExcluded =>
              let infraSigned := inp.infraBorrowingCosts - inp.infraInterestIncome
              let infraExcluded := if infraQual then RatUtil.clampNonneg infraSigned else 0
              -- F2: Recombine failed EU infrastructure project signed net BEFORE flooring at 0, respecting affiliation!
              let (currAff, currOth) :=
                if infraQual then (inp.currentAffiliatedNonAssetEbc, inp.currentOtherEbc)
                else if inp.infraProjectIsAffiliated then
                  let rawAff := inp.currentAffiliatedNonAssetEbc + infraSigned
                  if rawAff ≥ 0 then (rawAff, inp.currentOtherEbc)
                  else (0, RatUtil.clampNonneg (inp.currentOtherEbc + rawAff))
                else
                  let rawOth := inp.currentOtherEbc + infraSigned
                  if rawOth ≥ 0 then (inp.currentAffiliatedNonAssetEbc, rawOth)
                  else (RatUtil.clampNonneg (inp.currentAffiliatedNonAssetEbc + rawOth), 0)
              let currTotal := currAff + currOth
              -- Art. 40^2(6) final sentence: exclude BOTH interest income and interest expense of qualifying EU infra project from EBITDA!
              let infraRevAdj := if infraQual then inp.infraInterestIncome else 0
              let infraExpAdj := if infraQual then inp.infraBorrowingCosts else 0
              let ebitda :=
                (inp.accountingRevenue - infraRevAdj) - (inp.accountingExpense - infraExpAdj) -
                inp.nonTaxableRevenue + inp.citExpense + currTotal + inp.taxDepreciationArt28
              let pre2018Total := inp.pre2018Art27CarryforwardAffiliated + inp.pre2018Art27CarryforwardOther
              let adjAssetVal := if assetExcluded then inp.assetRawFiscalValue - inp.capitalizedBorrowingCostsInAsset else inp.assetRawFiscalValue
              if inp.isIndependentEntityArt40s2_5 then
                let openTotal := inp.openingCarryforwardAffiliated + inp.openingCarryforwardOther
                let totDed := infraExcluded + currTotal + openTotal + pre2018Total
                { status := .resolved
                  taxEbitda := some ebitda
                  euInfraExcludedEbc := some infraExcluded
                  safeHarborCap1MLei := none
                  affiliatedSubCap500kLei := none
                  safeHarborDeductible := some (currTotal + openTotal)
                  ebitda30PctDeductible := some 0
                  pre2018IndependentFullDeduction := some pre2018Total
                  totalDeductible := some totDed
                  closingCarryforwardTotal := some 0
                  closingCarryforwardAffiliated := some 0
                  closingCarryforwardOther := some 0
                  reorganizationTransferredCarryforward := some 0
                  reorganizationRetainedCarryforward := some 0
                  adjustedAssetFiscalValueArt40s2_8 := some adjAssetVal
                  borrowingCostsExcludedFromAssetValue := some false
                  needsBnrRate := false
                  needsInfraEuVerification := false
                  needsShelteredAllocation := false
                  needsAssetDateEvidence := false
                  missingFacts := [] }
              else
                let poolAff := inp.openingCarryforwardAffiliated + inp.pre2018Art27CarryforwardAffiliated + currAff
                let poolOth := inp.openingCarryforwardOther + inp.pre2018Art27CarryforwardOther + currOth
                let poolTotal := poolAff + poolOth
                if poolTotal = 0 then
                  -- P2 (Item 8): Reject nonzero supplied affiliatedShelteredInCapOpt on an empty pool
                  -- while still allowing 0 or omitted allocation to resolve without FX evidence.
                  if (match inp.affiliatedShelteredInCapOpt with | some s => decide (s ≠ 0) | none => false) then
                    mkArt40s2Failure .invalidInput false false false false []
                  else
                    { status := .resolved
                      taxEbitda := some ebitda
                      euInfraExcludedEbc := some infraExcluded
                      safeHarborCap1MLei := none
                      affiliatedSubCap500kLei := none
                      safeHarborDeductible := some 0
                      ebitda30PctDeductible := some 0
                      pre2018IndependentFullDeduction := some 0
                      totalDeductible := some infraExcluded
                      closingCarryforwardTotal := some 0
                      closingCarryforwardAffiliated := some 0
                      closingCarryforwardOther := some 0
                      reorganizationTransferredCarryforward := some 0
                      reorganizationRetainedCarryforward := some 0
                      adjustedAssetFiscalValueArt40s2_8 := some adjAssetVal
                      borrowingCostsExcludedFromAssetValue := some assetExcluded
                      needsBnrRate := false
                      needsInfraEuVerification := false
                      needsShelteredAllocation := false
                      needsAssetDateEvidence := false
                      missingFacts := [] }
                else
                  match inp.bnrRateEndOfPeriodOpt with
                  | none =>
                      mkArt40s2Failure .needsEvidence true false false false
                        [.inputFact "inp_bnr_rate_end_of_period_opt" []]
                  | some bnr =>
                      if bnr ≤ 0 then mkArt40s2Failure .invalidInput false false false false []
                      else
                        let cap1M := (1000000 : Rat) * bnr
                        let cap500k := (500000 : Rat) * bnr
                        let exempt500k := inp.financialSubcapExemption != .none
                        let affAllow := if exempt500k then poolAff else RatUtil.minRat poolAff cap500k
                        let safe := RatUtil.minRat cap1M (poolOth + affAllow)
                        let excessBefore30 := poolTotal - safe
                        let ebitdaAllow := if ebitda ≤ 0 then 0 else atadEbitdaRate * ebitda
                        let ebitdaDed := RatUtil.minRat excessBefore30 ebitdaAllow
                        let totDed := infraExcluded + safe + ebitdaDed
                        let cfTotal := excessBefore30 - ebitdaDed
                        let computeReorg (cf : Rat) : Rat × Rat :=
                          match inp.reorganizationKind with
                          | .none => (0, cf)
                          | .mergerOrDivisionCeasingExistence => (cf, 0)
                          | .partialSpinOffRetainingExistence =>
                              let tr := cf * (inp.reorganizationTransferredAssets / reorgTotalAssets)
                              (tr, cf - tr)
                        let lo := RatUtil.maxRat 0 (safe - poolOth)
                        let hi := RatUtil.minRat safe affAllow
                        -- F2: Validate supplied sheltered allocation BEFORE the zero-carry shortcut!
                        let allocOutOfRange : Bool :=
                          match inp.affiliatedShelteredInCapOpt with
                          | some s => !(decide (lo ≤ s ∧ s ≤ hi))
                          | none => false
                        if allocOutOfRange then
                          mkArt40s2Failure .invalidInput false false false false []
                        else if cfTotal = 0 then
                          { status := .resolved
                            taxEbitda := some ebitda
                            euInfraExcludedEbc := some infraExcluded
                            safeHarborCap1MLei := some cap1M
                            affiliatedSubCap500kLei := if exempt500k then none else some cap500k
                            safeHarborDeductible := some safe
                            ebitda30PctDeductible := some ebitdaDed
                            pre2018IndependentFullDeduction := some 0
                            totalDeductible := some totDed
                            closingCarryforwardTotal := some 0
                            closingCarryforwardAffiliated := some 0
                            closingCarryforwardOther := some 0
                            reorganizationTransferredCarryforward := some 0
                            reorganizationRetainedCarryforward := some 0
                            adjustedAssetFiscalValueArt40s2_8 := some adjAssetVal
                            borrowingCostsExcludedFromAssetValue := some assetExcluded
                            needsBnrRate := false
                            needsInfraEuVerification := false
                            needsShelteredAllocation := false
                            needsAssetDateEvidence := false
                            missingFacts := [] }
                        else
                          -- F2: Separate out-of-range supplied sheltered amount (invalidInput) from omitted (disputedAllocation)!
                          match inp.affiliatedShelteredInCapOpt with
                          | some s =>
                              let cfAff := if excessBefore30 = 0 then 0
                                           else cfTotal * ((poolAff - s) / excessBefore30)
                              let cfOth := cfTotal - cfAff
                              let (rTr, rRet) := computeReorg cfTotal
                              { status := .resolved
                                taxEbitda := some ebitda
                                euInfraExcludedEbc := some infraExcluded
                                safeHarborCap1MLei := some cap1M
                                affiliatedSubCap500kLei := if exempt500k then none else some cap500k
                                safeHarborDeductible := some safe
                                ebitda30PctDeductible := some ebitdaDed
                                pre2018IndependentFullDeduction := some 0
                                totalDeductible := some totDed
                                closingCarryforwardTotal := some cfTotal
                                closingCarryforwardAffiliated := some cfAff
                                closingCarryforwardOther := some cfOth
                                reorganizationTransferredCarryforward := some rTr
                                reorganizationRetainedCarryforward := some rRet
                                adjustedAssetFiscalValueArt40s2_8 := some adjAssetVal
                                borrowingCostsExcludedFromAssetValue := some assetExcluded
                                needsBnrRate := false
                                needsInfraEuVerification := false
                                needsShelteredAllocation := false
                                needsAssetDateEvidence := false
                                missingFacts := [] }
                          | none =>
                              if lo = hi then
                                let cfAff := if excessBefore30 = 0 then 0
                                             else cfTotal * ((poolAff - lo) / excessBefore30)
                                let cfOth := cfTotal - cfAff
                                let (rTr, rRet) := computeReorg cfTotal
                                { status := .resolved
                                  taxEbitda := some ebitda
                                  euInfraExcludedEbc := some infraExcluded
                                  safeHarborCap1MLei := some cap1M
                                  affiliatedSubCap500kLei := if exempt500k then none else some cap500k
                                  safeHarborDeductible := some safe
                                  ebitda30PctDeductible := some ebitdaDed
                                  pre2018IndependentFullDeduction := some 0
                                  totalDeductible := some totDed
                                  closingCarryforwardTotal := some cfTotal
                                  closingCarryforwardAffiliated := some cfAff
                                  closingCarryforwardOther := some cfOth
                                  reorganizationTransferredCarryforward := some rTr
                                  reorganizationRetainedCarryforward := some rRet
                                  adjustedAssetFiscalValueArt40s2_8 := some adjAssetVal
                                  borrowingCostsExcludedFromAssetValue := some assetExcluded
                                  needsBnrRate := false
                                  needsInfraEuVerification := false
                                  needsShelteredAllocation := false
                                  needsAssetDateEvidence := false
                                  missingFacts := [] }
                              else
                                mkArt40s2Failure .disputedAllocation false false true false
                                  [.inputFact "inp_affiliated_sheltered_in_cap_opt_lei" []]

/-!
## 5. Art. 40^3 — Exit Taxation, Art. 41/42 Filing, Art. 42^10 Waiver, EEA Recovery, Invalidation & Inbound Value
-/

/-- Direction and scenario under `Art. 40^3(3)` & `(9)`. -/
inductive Art40s3TransferRoute where
  | outboundHeadOfficeToForeignPermanentEstablishment
  | outboundRomanianPermanentEstablishmentToForeignOfficeOrPermanentEstablishment
  | outboundTaxResidenceAbroad
  | outboundRomanianPermanentEstablishmentBusinessAbroad
  | inboundFromEuMemberState
deriving DecidableEq, Repr

/-- Temporary transfer purpose under `Art. 40^3(11)` (only for asset transfers `(3)(a)-(b)`). -/
inductive Art40s3TemporaryPurpose where
  | none
  | financialInstrumentFinancing
  | postedAsCollateral
  | prudentialCapitalRequirement
  | liquidityManagement
deriving DecidableEq, Repr

/-- Destination / retransfer jurisdiction status for `Art. 40^3(4),(5),(6),(7)`. -/
inductive Art40s3JurisdictionClass where
  | euMemberState
  | eeaNonEuState
  | nonEeaThirdCountry
deriving DecidableEq, Repr

/-- Filing cadence under `Art. 40^3(2)` referencing Arts. 41 & 42. -/
inductive Art40s3FilingCadence where
  | quarterlyArt41_1
  | annualStandardMar25
  | annualExtendedJun25Oug153
  | specialRegimeArt41_5_16_17
deriving DecidableEq, Repr

/-- Input for `evalArt40s3ExitTaxInstalmentsAndInbound` (`Art. 40^3(1)-(7),(9),(11)`). -/
structure Art40s3Facts where
  route : Art40s3TransferRoute
  losesRomanianTaxRight : Bool
  assetsRetainedInRomanianPermanentEstablishment : Bool
  marketValue : Rat
  fiscalValue : Rat
  -- Art. 40^3(1)(c) same-nature loss recovery under Art. 31
  priorSameNatureExitLossAvailable : Rat
  -- Art. 40^3(11) temporary 12-month exemption
  temporaryPurpose : Art40s3TemporaryPurpose
  establishedReturnMonthsOpt : Option Nat
  -- Art. 40^3(2) declaration & payment deadline
  filingCadence : Art40s3FilingCadence
  fiscalYearStart : Core.Date
  quarterIndex : Nat
  -- Art. 40^3(4)-(5) 5-year instalment plan & EEA mutual assistance
  destinationClass : Art40s3JurisdictionClass
  destEeaHasMutualAssistanceWithRoOrEu : Option Bool
  destEeaEquivalentToDirective2010_24 : Option Bool
  electFiveYearInstalments : Bool
  inBankruptcyOrLiquidation : Bool
  offsettableCpfArt167AtFiling : Rat
  -- Art. 40^3(4^1)-(4^2) guarantee & Art. 42^10 CIT fiscal group joint liability waiver
  oldestArrearsDays : Nat
  otherBudgetArrearsExclExitTax : Rat
  isMemberOfCitFiscalGroupArt42_10 : Bool
  guaranteeProvidedWithin10DaysOpt : Option Bool
  -- Art. 40^3(4^3) CPF Art. 197 interest (0.015%/day for cash, bank letter, full qualifying insurance, or combinations)
  instalmentInterestDays : Nat
  liquidOrBankLetterGuarantee : Bool
  qualifyingInsuranceGuarantee : Bool
  -- Art. 40^3(6)-(7) post-grant invalidation monitoring
  assetsOrPermanentEstablishmentBusinessDisposed : Bool
  retransferHappened : Bool
  retransferTargetClass : Art40s3JurisdictionClass
  retransferEeaHasMutualAssistanceWithRoOrEu : Option Bool
  retransferEeaEquivalentToDirective2010_24 : Option Bool
  enteredBankruptcyOrLiquidationPostGrant : Bool
  instalmentDaysLate : Nat
  instalmentUnpaidOrPartialAfter90Days : Bool
  instalmentPrincipalAlreadyPaidOpt : Option Rat
  -- Art. 40^3(9) inbound from another EU Member State
  transferringMemberStateExitValueOpt : Option Rat
  memberStateValueReflectsMarketValueOpt : Option Bool
deriving DecidableEq, Repr

/-- Output for `evalArt40s3ExitTaxInstalmentsAndInbound`. -/
structure Art40s3Result where
  status : AtadEvalStatus
  taxableExitEvent : Option Bool
  temporaryExemptionApplied : Bool
  exitGainBeforePriorLoss : Option Rat
  sameNatureLossRecoveredArt31 : Option Rat
  netTaxableExitGain : Option Rat
  newExitLossCarryforwardArt31 : Option Rat
  exitTaxDue : Option Rat
  cpfArt167Offset : Option Rat
  dueImmediately : Option Rat
  instalment5YrGranted : Option Bool
  annualInstalmentAmount : Option Rat
  guaranteeRequiredArt40s3_4_1 : Option Bool
  guaranteeWaivedArt42_10 : Bool
  cpfArt197DailyRate : Option Rat
  cpfArt197EstimatedInterest : Option Rat
  instalmentValidityLost : Option Bool
  eeaRetransferCarveOutApplied : Bool
  inboundRomanianFiscalValue : Option Rat
  nominalDeclarationDueDate : Option Day
  adjustedDeclarationDueDate : Option Day
  needsEeaAgreementEvidence : Bool
  needsGuaranteeComplianceEvidence : Bool
  needsInboundValueEvidence : Bool
  needsTemporaryReturnEvidence : Bool
  needsPaidPrincipalEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkArt40s3Failure (st : AtadEvalStatus) (needEea needGuar needInb needTemp needPaid : Bool)
    (missing : List FactKey) : Art40s3Result :=
  { status := st
    taxableExitEvent := none
    temporaryExemptionApplied := false
    exitGainBeforePriorLoss := none
    sameNatureLossRecoveredArt31 := none
    netTaxableExitGain := none
    newExitLossCarryforwardArt31 := none
    exitTaxDue := none
    cpfArt167Offset := none
    dueImmediately := none
    instalment5YrGranted := none
    annualInstalmentAmount := none
    guaranteeRequiredArt40s3_4_1 := none
    guaranteeWaivedArt42_10 := false
    cpfArt197DailyRate := none
    cpfArt197EstimatedInterest := none
    instalmentValidityLost := none
    eeaRetransferCarveOutApplied := false
    inboundRomanianFiscalValue := none
    nominalDeclarationDueDate := none
    adjustedDeclarationDueDate := none
    needsEeaAgreementEvidence := needEea
    needsGuaranteeComplianceEvidence := needGuar
    needsInboundValueEvidence := needInb
    needsTemporaryReturnEvidence := needTemp
    needsPaidPrincipalEvidence := needPaid
    missingFacts := missing }

private def evalEeaMutualAssistance (cls : Art40s3JurisdictionClass)
    (hasAgreement equivDir : Option Bool) : Option Bool :=
  match cls with
  | .euMemberState => some true
  | .nonEeaThirdCountry => some false
  | .eeaNonEuState =>
      match hasAgreement, equivDir with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none

private def computeArt40s3Deadlines (cadence : Art40s3FilingCadence)
    (fiscalYearStart : Core.Date) (q : Nat) : Option (Day × Option Day) :=
  if !isAtadDateValid fiscalYearStart then none
  else
    -- Pinned Arts. 41(1) & 42(1)-(2): Q1-Q3 due day 25 of following month; Q4 and annual settlement
    -- due 25 June of the following year (calendar FY) or 25th of month 6 after modified FY close (+17 months).
    let nomDateOpt : Option Core.Date :=
      match cadence with
      | .quarterlyArt41_1 =>
          if q ≥ 1 && q ≤ 3 then some (addMonthsDay25 fiscalYearStart.year fiscalYearStart.month (3 * q))
          else if q == 4 then some (addMonthsDay25 fiscalYearStart.year fiscalYearStart.month 17)
          else none
      | .annualStandardMar25 | .annualExtendedJun25Oug153 =>
          some (addMonthsDay25 fiscalYearStart.year fiscalYearStart.month 17)
      | .specialRegimeArt41_5_16_17 =>
          none
    match nomDateOpt with
    | none => none
    | some nomD =>
        -- CPF Art. 155(2): obligations with statutory due date 25 December are pulled back to 21 December (prev working day)
        let effNomDay : Day :=
          if nomD.month == 12 && nomD.day == 25 then ymd nomD.year 12 21 else nomD.serial
        let adjOpt : Option Day :=
          if effNomDay < RoFiscal.Procedure.CpfBridge.holidayTableMinDay ||
             effNomDay > RoFiscal.Procedure.CpfBridge.holidayTableMaxDay then none
          else if nomD.month == 12 && nomD.day == 25 then
            some (RoFiscal.Procedure.CpfBridge.prevWorkingDay effNomDay RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan)
          else
            some (RoFiscal.Procedure.CpfBridge.nextWorkingDay effNomDay RoFiscal.Procedure.CpfBridge.roHolidaysFullSpan)
        some (nomD.serial, adjOpt)

/-- `Art. 40^3(1)-(7),(9),(11)`: Full exit-taxation and inbound-basis evaluator closing all open gaps:
    - `(1)` 16% CIT on exit gain, Art. 31 70%-capped same-nature exit loss recovery (gated to FY 2024+);
    - `(2)` Art. 41(1) (Q1-Q3) & Art. 42(1)-(2) (Q4/annual 25 June / 25th of month 6 after modified FY close)
      with CPF Art. 75 rollover, CPF Art. 155(2) Dec 21 pullback, and explicit gate for special regimes;
    - `(4^1)-(4^2)` >90-day / >20,000 lei (incl. exit tax) risk test & executable Art. 42^10 CIT fiscal group waiver;
    - `(4^3)` CPF Art. 197 daily interest (`0.02%/day` standard, `0.015%/day` cash, bank letter, full qualifying insurance,
      or combinations; flat-balance estimate);
    - `(4^4)` bankruptcy/liquidation bar and CPF Art. 167 offset before scheduling;
    - `(5)` & `(7)` 2-prong EEA mutual recovery assistance test (agreement with RO/EU + Directive 2010/24/EU equivalence);
    - `(6)` full invalidation triggers separating `(a)` disposal, `(b)` transferred-asset retransfer, `(c)` tax-residence /
      PE-business retransfer, `(d)` post-grant bankruptcy, and `(e)` >90-day late or unpaid/partial instalment, preserving
      already-established grant/tax/deadline when only EEA retransfer equivalence is pending and reporting full recoverable
      balance as `dueImmediately` upon invalidation;
    - `(9)` inbound EU Member State step-up value subject to market-value override;
    - `(11)` 4-purpose ≤12-month temporary asset transfer exemption (asking before taxing when return period is omitted,
      and emitting no exit-tax filing date when exempt). -/
private def art40s3Outcome (inp : Art40s3Facts) : Art40s3Result :=
  if inp.marketValue < 0 || inp.fiscalValue < 0 || inp.priorSameNatureExitLossAvailable < 0 ||
     inp.offsettableCpfArt167AtFiling < 0 || inp.otherBudgetArrearsExclExitTax < 0 ||
     (match inp.instalmentPrincipalAlreadyPaidOpt with | some p => decide (p < 0) | none => false) then
    mkArt40s3Failure .invalidInput false false false false false []
  else
    match inp.route with
    | .inboundFromEuMemberState =>
        match inp.transferringMemberStateExitValueOpt, inp.memberStateValueReflectsMarketValueOpt with
        | some msVal, some reflects =>
            if msVal < 0 then mkArt40s3Failure .invalidInput false false false false false []
            else
              let adopted := if reflects then msVal else inp.marketValue
              { status := .resolved
                taxableExitEvent := some false
                temporaryExemptionApplied := false
                exitGainBeforePriorLoss := none
                sameNatureLossRecoveredArt31 := none
                netTaxableExitGain := none
                newExitLossCarryforwardArt31 := none
                exitTaxDue := none
                cpfArt167Offset := none
                dueImmediately := none
                instalment5YrGranted := none
                annualInstalmentAmount := none
                guaranteeRequiredArt40s3_4_1 := none
                guaranteeWaivedArt42_10 := false
                cpfArt197DailyRate := none
                cpfArt197EstimatedInterest := none
                instalmentValidityLost := none
                eeaRetransferCarveOutApplied := false
                inboundRomanianFiscalValue := some adopted
                nominalDeclarationDueDate := none
                adjustedDeclarationDueDate := none
                needsEeaAgreementEvidence := false
                needsGuaranteeComplianceEvidence := false
                needsInboundValueEvidence := false
                needsTemporaryReturnEvidence := false
                needsPaidPrincipalEvidence := false
                missingFacts := [] }
        | _, _ =>
            let mf :=
              optMissing inp.transferringMemberStateExitValueOpt (.inputFact "inp_transferring_member_state_exit_value_opt_lei" []) ++
              optMissing inp.memberStateValueReflectsMarketValueOpt (.inputFact "inp_member_state_value_reflects_market_value_opt" [])
            mkArt40s3Failure .needsEvidence false false true false false mf
    | _ =>
        if !isAtadDateValid inp.fiscalYearStart then
          mkArt40s3Failure .invalidInput false false false false false []
        else if inp.filingCadence == .specialRegimeArt41_5_16_17 then
          -- F3: Do not apply the current Art. 42(1)-(2) deadlines to Art. 41(5)/(16)/(17) special regimes.
          mkArt40s3Failure .outsideScope false false false false false []
        else
          match computeArt40s3Deadlines inp.filingCadence inp.fiscalYearStart inp.quarterIndex with
          | none => mkArt40s3Failure .invalidInput false false false false false []
          | some (nomDue, adjDue) =>
              let isAssetRoute :=
                inp.route == .outboundHeadOfficeToForeignPermanentEstablishment || inp.route == .outboundRomanianPermanentEstablishmentToForeignOfficeOrPermanentEstablishment
              if isAssetRoute && inp.losesRomanianTaxRight && inp.temporaryPurpose != .none &&
                 inp.establishedReturnMonthsOpt == none then
                -- F3: Art. 40^3(11) temporary collateral/financing/prudential/liquidity asset transfer with
                -- omitted return-period evidence must request evidence instead of certifying exit tax.
                mkArt40s3Failure .needsEvidence false false false true false
                  [.inputFact "inp_established_return_months_opt" []]
              else
                let tempExempt :=
                  isAssetRoute && (inp.temporaryPurpose != .none) &&
                  match inp.establishedReturnMonthsOpt with
                  | some m => decide (m ≤ 12)
                  | none => false
                let isTaxable :=
                  match inp.route with
                  | .outboundHeadOfficeToForeignPermanentEstablishment | .outboundRomanianPermanentEstablishmentToForeignOfficeOrPermanentEstablishment =>
                      inp.losesRomanianTaxRight && !tempExempt
                  | .outboundTaxResidenceAbroad => !inp.assetsRetainedInRomanianPermanentEstablishment
                  | .outboundRomanianPermanentEstablishmentBusinessAbroad => inp.losesRomanianTaxRight
                  | .inboundFromEuMemberState => false
                if !isTaxable then
                  { status := .resolved
                    taxableExitEvent := some false
                    temporaryExemptionApplied := tempExempt
                    exitGainBeforePriorLoss := some 0
                    sameNatureLossRecoveredArt31 := some 0
                    netTaxableExitGain := some 0
                    newExitLossCarryforwardArt31 := some 0
                    exitTaxDue := some 0
                    cpfArt167Offset := some 0
                    dueImmediately := some 0
                    instalment5YrGranted := some false
                    annualInstalmentAmount := some 0
                    guaranteeRequiredArt40s3_4_1 := some false
                    guaranteeWaivedArt42_10 := false
                    cpfArt197DailyRate := none
                    cpfArt197EstimatedInterest := none
                    instalmentValidityLost := none
                    eeaRetransferCarveOutApplied := false
                    inboundRomanianFiscalValue := none
                    nominalDeclarationDueDate := none
                    adjustedDeclarationDueDate := none
                    needsEeaAgreementEvidence := false
                    needsGuaranteeComplianceEvidence := false
                    needsInboundValueEvidence := false
                    needsTemporaryReturnEvidence := false
                    needsPaidPrincipalEvidence := false
                    missingFacts := [] }
                else
                  let diff := inp.marketValue - inp.fiscalValue
                  let rawGain := RatUtil.clampNonneg diff
                  let newLoss := RatUtil.clampNonneg (-diff)
                  let maxArt31Recov := atadArt31LossCapRate * rawGain
                  let lossRecov := RatUtil.minRat inp.priorSameNatureExitLossAvailable maxArt31Recov
                  let netGain := rawGain - lossRecov
                  let exitTax := atadCitRate * netGain
                  let offset := RatUtil.minRat exitTax inp.offsettableCpfArt167AtFiling
                  let balance := exitTax - offset
                  let destEligOpt : Option Bool :=
                    if !inp.electFiveYearInstalments || balance = 0 || inp.inBankruptcyOrLiquidation then some false
                    else evalEeaMutualAssistance inp.destinationClass
                           inp.destEeaHasMutualAssistanceWithRoOrEu
                           inp.destEeaEquivalentToDirective2010_24
                  match destEligOpt with
                  | none =>
                      -- Preserve already-established exit tax and filing deadline while asking EEA eligibility evidence
                      { status := .needsEvidence
                        taxableExitEvent := some true
                        temporaryExemptionApplied := false
                        exitGainBeforePriorLoss := some rawGain
                        sameNatureLossRecoveredArt31 := some lossRecov
                        netTaxableExitGain := some netGain
                        newExitLossCarryforwardArt31 := some newLoss
                        exitTaxDue := some exitTax
                        cpfArt167Offset := some offset
                        dueImmediately := none
                        instalment5YrGranted := none
                        annualInstalmentAmount := none
                        guaranteeRequiredArt40s3_4_1 := none
                        guaranteeWaivedArt42_10 := false
                        cpfArt197DailyRate := none
                        cpfArt197EstimatedInterest := none
                        instalmentValidityLost := none
                        eeaRetransferCarveOutApplied := false
                        inboundRomanianFiscalValue := none
                        nominalDeclarationDueDate := some nomDue
                        adjustedDeclarationDueDate := adjDue
                        needsEeaAgreementEvidence := true
                        needsGuaranteeComplianceEvidence := false
                        needsInboundValueEvidence := false
                        needsTemporaryReturnEvidence := false
                        needsPaidPrincipalEvidence := false
                        missingFacts :=
                          optMissing inp.destEeaHasMutualAssistanceWithRoOrEu (.inputFact "inp_dest_eea_has_mutual_assistance_with_ro_or_eu" []) ++
                          optMissing inp.destEeaEquivalentToDirective2010_24 (.inputFact "inp_dest_eea_equivalent_to_directive2010_24" []) }
                  | some destElig =>
                      let totalArrears := inp.otherBudgetArrearsExclExitTax + exitTax
                      let hasRisk := decide (90 < inp.oldestArrearsDays ∨ 20000 < totalArrears)
                      let baseEligible := decide (0 < balance) && inp.electFiveYearInstalments &&
                                          destElig && !inp.inBankruptcyOrLiquidation
                      let waived42_10 := baseEligible && hasRisk && inp.isMemberOfCitFiscalGroupArt42_10
                      let guarReq := baseEligible && hasRisk && !inp.isMemberOfCitFiscalGroupArt42_10
                      let guarOkOpt : Option Bool :=
                        if !guarReq then some true
                        else inp.guaranteeProvidedWithin10DaysOpt
                      match guarOkOpt with
                      | none =>
                          -- Preserve already-established exit tax, guarantee requirement & deadline while asking guarantee compliance
                          { status := .needsEvidence
                            taxableExitEvent := some true
                            temporaryExemptionApplied := false
                            exitGainBeforePriorLoss := some rawGain
                            sameNatureLossRecoveredArt31 := some lossRecov
                            netTaxableExitGain := some netGain
                            newExitLossCarryforwardArt31 := some newLoss
                            exitTaxDue := some exitTax
                            cpfArt167Offset := some offset
                            dueImmediately := none
                            instalment5YrGranted := none
                            annualInstalmentAmount := none
                            guaranteeRequiredArt40s3_4_1 := some true
                            guaranteeWaivedArt42_10 := false
                            cpfArt197DailyRate := none
                            cpfArt197EstimatedInterest := none
                            instalmentValidityLost := none
                            eeaRetransferCarveOutApplied := false
                            inboundRomanianFiscalValue := none
                            nominalDeclarationDueDate := some nomDue
                            adjustedDeclarationDueDate := adjDue
                            needsEeaAgreementEvidence := false
                            needsGuaranteeComplianceEvidence := true
                            needsInboundValueEvidence := false
                            needsTemporaryReturnEvidence := false
                            needsPaidPrincipalEvidence := false
                            missingFacts := [.inputFact "inp_guarantee_provided_within10_days_opt" []] }
                      | some guarOk =>
                          let granted := baseEligible && guarOk
                          let annualInst := if granted then balance / 5 else 0
                          -- F4: CPF Art. 197 preferential 0.015%/day covers cash, bank letter, full qualifying insurance, or combinations
                          let dailyRate := if inp.liquidOrBankLetterGuarantee || inp.qualifyingInsuranceGuarantee
                                           then atadCpf197PreferentialDailyRate
                                           else atadCpf197StandardDailyRate
                          let estInterest := if granted then balance * (inp.instalmentInterestDays : Rat) * dailyRate else 0
                          -- F4: Evaluate independent invalidation triggers ((6)(a) disposal, (6)(d) bankruptcy, (6)(e) >90-day late/unpaid)
                          -- BEFORE checking EEA retransfer equivalence so disposalPending does not erase lapse/grant/tax/deadline!
                          let otherInvalid :=
                            inp.assetsOrPermanentEstablishmentBusinessDisposed ||
                            inp.enteredBankruptcyOrLiquidationPostGrant ||
                            decide (90 < inp.instalmentDaysLate) ||
                            inp.instalmentUnpaidOrPartialAfter90Days
                          -- F4: Art. 40^3(6)(c) specifies PE business / residence initially transferred to another EU Member State;
                          -- refer non-EU EEA initial destination for (6)(c) retransfer (distinct from (6)(b) assets)!
                          let unsupported6cEeaOrigin :=
                            granted && inp.retransferHappened && !otherInvalid && !isAssetRoute &&
                            inp.destinationClass == .eeaNonEuState
                          if unsupported6cEeaOrigin then
                            { status := .outsideScope
                              taxableExitEvent := some true
                              temporaryExemptionApplied := false
                              exitGainBeforePriorLoss := some rawGain
                              sameNatureLossRecoveredArt31 := some lossRecov
                              netTaxableExitGain := some netGain
                              newExitLossCarryforwardArt31 := some newLoss
                              exitTaxDue := some exitTax
                              cpfArt167Offset := some offset
                              dueImmediately := none
                              instalment5YrGranted := some true
                              annualInstalmentAmount := some annualInst
                              guaranteeRequiredArt40s3_4_1 := some guarReq
                              guaranteeWaivedArt42_10 := waived42_10
                              cpfArt197DailyRate := some dailyRate
                              cpfArt197EstimatedInterest := some estInterest
                              instalmentValidityLost := none
                              eeaRetransferCarveOutApplied := false
                              inboundRomanianFiscalValue := none
                              nominalDeclarationDueDate := some nomDue
                              adjustedDeclarationDueDate := adjDue
                              needsEeaAgreementEvidence := false
                              needsGuaranteeComplianceEvidence := false
                              needsInboundValueEvidence := false
                              needsTemporaryReturnEvidence := false
                              needsPaidPrincipalEvidence := false
                              missingFacts := [] }
                          else
                            let retransferExemptOpt : Option Bool :=
                              if !granted || !inp.retransferHappened || otherInvalid then some true
                              else evalEeaMutualAssistance inp.retransferTargetClass
                                     inp.retransferEeaHasMutualAssistanceWithRoOrEu
                                     inp.retransferEeaEquivalentToDirective2010_24
                            match retransferExemptOpt with
                            | none =>
                                -- F4: Preserve all already-established grant, tax, instalment & deadline fields while asking EEA retransfer proof!
                                { status := .needsEvidence
                                  taxableExitEvent := some true
                                  temporaryExemptionApplied := false
                                  exitGainBeforePriorLoss := some rawGain
                                  sameNatureLossRecoveredArt31 := some lossRecov
                                  netTaxableExitGain := some netGain
                                  newExitLossCarryforwardArt31 := some newLoss
                                  exitTaxDue := some exitTax
                                  cpfArt167Offset := some offset
                                  dueImmediately := none
                                  instalment5YrGranted := some true
                                  annualInstalmentAmount := some annualInst
                                  guaranteeRequiredArt40s3_4_1 := some guarReq
                                  guaranteeWaivedArt42_10 := waived42_10
                                  cpfArt197DailyRate := some dailyRate
                                  cpfArt197EstimatedInterest := some estInterest
                                  instalmentValidityLost := none
                                  eeaRetransferCarveOutApplied := false
                                  inboundRomanianFiscalValue := none
                                  nominalDeclarationDueDate := some nomDue
                                  adjustedDeclarationDueDate := adjDue
                                  needsEeaAgreementEvidence := true
                                  needsGuaranteeComplianceEvidence := false
                                  needsInboundValueEvidence := false
                                  needsTemporaryReturnEvidence := false
                                  needsPaidPrincipalEvidence := false
                                  missingFacts :=
                                    optMissing inp.retransferEeaHasMutualAssistanceWithRoOrEu (.inputFact "inp_retransfer_eea_has_mutual_assistance_with_ro_or_eu" []) ++
                                    optMissing inp.retransferEeaEquivalentToDirective2010_24 (.inputFact "inp_retransfer_eea_equivalent_to_directive2010_24" []) }
                            | some retransferPreserves =>
                                let invalidByRetransfer := inp.retransferHappened && !retransferPreserves
                                let eeaCarveOut := granted && inp.retransferHappened && !otherInvalid &&
                                                   (inp.retransferTargetClass == .eeaNonEuState) && retransferPreserves
                                let validityLost := granted && (otherInvalid || invalidByRetransfer)
                                let validityLostOpt : Option Bool :=
                                  if !granted then none else some validityLost
                                if validityLost then
                                  -- F4: On lapse, compute outstanding principal net of instalments already paid;
                                  -- withhold dueImmediately until paid principal is evidenced!
                                  match inp.instalmentPrincipalAlreadyPaidOpt with
                                  | none =>
                                      { status := .needsEvidence
                                        taxableExitEvent := some true
                                        temporaryExemptionApplied := false
                                        exitGainBeforePriorLoss := some rawGain
                                        sameNatureLossRecoveredArt31 := some lossRecov
                                        netTaxableExitGain := some netGain
                                        newExitLossCarryforwardArt31 := some newLoss
                                        exitTaxDue := some exitTax
                                        cpfArt167Offset := some offset
                                        dueImmediately := none
                                        instalment5YrGranted := some true
                                        annualInstalmentAmount := some annualInst
                                        guaranteeRequiredArt40s3_4_1 := some guarReq
                                        guaranteeWaivedArt42_10 := waived42_10
                                        cpfArt197DailyRate := some dailyRate
                                        cpfArt197EstimatedInterest := some estInterest
                                        instalmentValidityLost := some true
                                        eeaRetransferCarveOutApplied := false
                                        inboundRomanianFiscalValue := none
                                        nominalDeclarationDueDate := some nomDue
                                        adjustedDeclarationDueDate := adjDue
                                        needsEeaAgreementEvidence := false
                                        needsGuaranteeComplianceEvidence := false
                                        needsInboundValueEvidence := false
                                        needsTemporaryReturnEvidence := false
                                        needsPaidPrincipalEvidence := true
                                        missingFacts := [.inputFact "inp_instalment_principal_already_paid_opt_lei" []] }
                                  | some paid =>
                                      if paid > balance then
                                        mkArt40s3Failure .invalidInput false false false false false []
                                      else
                                        { status := .resolved
                                          taxableExitEvent := some true
                                          temporaryExemptionApplied := false
                                          exitGainBeforePriorLoss := some rawGain
                                          sameNatureLossRecoveredArt31 := some lossRecov
                                          netTaxableExitGain := some netGain
                                          newExitLossCarryforwardArt31 := some newLoss
                                          exitTaxDue := some exitTax
                                          cpfArt167Offset := some offset
                                          dueImmediately := some (balance - paid)
                                          instalment5YrGranted := some true
                                          annualInstalmentAmount := some annualInst
                                          guaranteeRequiredArt40s3_4_1 := some guarReq
                                          guaranteeWaivedArt42_10 := waived42_10
                                          cpfArt197DailyRate := some dailyRate
                                          cpfArt197EstimatedInterest := some estInterest
                                          instalmentValidityLost := some true
                                          eeaRetransferCarveOutApplied := false
                                          inboundRomanianFiscalValue := none
                                          nominalDeclarationDueDate := some nomDue
                                          adjustedDeclarationDueDate := adjDue
                                          needsEeaAgreementEvidence := false
                                          needsGuaranteeComplianceEvidence := false
                                          needsInboundValueEvidence := false
                                          needsTemporaryReturnEvidence := false
                                          needsPaidPrincipalEvidence := false
                                          missingFacts := [] }
                                else
                                  let dueNow := if granted then 0 else balance
                                  { status := .resolved
                                    taxableExitEvent := some true
                                    temporaryExemptionApplied := false
                                    exitGainBeforePriorLoss := some rawGain
                                    sameNatureLossRecoveredArt31 := some lossRecov
                                    netTaxableExitGain := some netGain
                                    newExitLossCarryforwardArt31 := some newLoss
                                    exitTaxDue := some exitTax
                                    cpfArt167Offset := some offset
                                    dueImmediately := some dueNow
                                    instalment5YrGranted := some granted
                                    annualInstalmentAmount := some annualInst
                                    guaranteeRequiredArt40s3_4_1 := some guarReq
                                    guaranteeWaivedArt42_10 := waived42_10
                                    cpfArt197DailyRate := if granted then some dailyRate else none
                                    cpfArt197EstimatedInterest := if granted then some estInterest else none
                                    instalmentValidityLost := validityLostOpt
                                    eeaRetransferCarveOutApplied := eeaCarveOut
                                    inboundRomanianFiscalValue := none
                                    nominalDeclarationDueDate := some nomDue
                                    adjustedDeclarationDueDate := adjDue
                                    needsEeaAgreementEvidence := false
                                    needsGuaranteeComplianceEvidence := false
                                    needsInboundValueEvidence := false
                                    needsTemporaryReturnEvidence := false
                                    needsPaidPrincipalEvidence := false
                                    missingFacts := [] }

/-- First fiscal year whose `Art. 40^3` and `Art. 31` wording the corpus holds. -/
def art40s3FirstCoveredYear : Nat := 2025

/-- `Art. 40^3`: an exit in a fiscal year that starts before `art40s3FirstCoveredYear` is before coverage,
    whatever the other facts say. An inbound transfer (`Art. 40^3(9)`) names no fiscal year. Every other case
    is `art40s3Outcome`. -/
def evalArt40s3ExitTaxInstalmentsAndInbound (inp : Art40s3Facts) : Verdict Art40s3Result :=
  if inp.route != .inboundFromEuMemberState && isAtadDateValid inp.fiscalYearStart &&
      inp.fiscalYearStart.year < art40s3FirstCoveredYear then
    .blocked (.beforeCoverage (ymd art40s3FirstCoveredYear 1 1))
  else .value (art40s3Outcome inp)

/-!
## 6. Art. 40^4 — GAAR Disregard & Title II CIT Liability Recomputation
-/

/-- Input for `evalArt40s4GaarDisregardAndRecomputation` (`Art. 40^4(1),(3)`; substantive economic-reality
    appraisal under `Art. 40^4(2)` remains supplied as `validCommercialReasonsOpt`). -/
structure Art40s4Facts where
  taxAdvantageMainPurposeOpt : Option Bool
  defeatsStatutoryPurposeOpt : Option Bool
  validCommercialReasonsOpt : Option Bool
  reportedCitDue : Rat
  -- Title II CIT recomputation inputs after disregarding the non-genuine arrangement (Art. 40^4(3))
  reconstructedTotalRevenue : Rat
  reconstructedTotalExpense : Rat
  reconstructedNonTaxableRevenue : Rat
  reconstructedNonDeductibleExpense : Rat
  reconstructedLegalDeductions : Rat
  priorFiscalLossAvailableArt31 : Rat
  allowableCitCredits : Rat
deriving DecidableEq, Repr

/-- Output for `evalArt40s4GaarDisregardAndRecomputation`. -/
structure Art40s4Result where
  status : AtadEvalStatus
  arrangementDisregarded : Option Bool
  reconstructedFiscalResultBeforeLoss : Option Rat
  art31LossRecovered : Option Rat
  reconstructedTaxableProfit : Option Rat
  reconstructedGrossCit : Option Rat
  finalCitDue : Option Rat
  additionalCitAdjustment : Option Rat
  needsGaarProngEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- `Art. 40^4(1),(3)`: Evaluates the 3 cumulative GAAR prongs with short-circuiting on any known
    non-abusive prong, and when disregarded computes the actual Title II CIT liability (16% CIT on
    reconstructed fiscal result net of 70%-capped Art. 31 fiscal loss recovery and allowable credits). -/
def evalArt40s4GaarDisregardAndRecomputation (inp : Art40s4Facts) : Art40s4Result :=
  if inp.reportedCitDue < 0 || inp.reconstructedTotalRevenue < 0 || inp.reconstructedTotalExpense < 0 ||
     inp.reconstructedNonTaxableRevenue < 0 || inp.reconstructedNonDeductibleExpense < 0 ||
     inp.reconstructedLegalDeductions < 0 || inp.priorFiscalLossAvailableArt31 < 0 ||
     inp.allowableCitCredits < 0 ||
     inp.reconstructedNonTaxableRevenue > inp.reconstructedTotalRevenue ||
     inp.reconstructedNonDeductibleExpense > inp.reconstructedTotalExpense then
    { status := .invalidInput
      arrangementDisregarded := none
      reconstructedFiscalResultBeforeLoss := none
      art31LossRecovered := none
      reconstructedTaxableProfit := none
      reconstructedGrossCit := none
      finalCitDue := none
      additionalCitAdjustment := none
      needsGaarProngEvidence := false
      missingFacts := [] }
  else if inp.taxAdvantageMainPurposeOpt == some false ||
          inp.defeatsStatutoryPurposeOpt == some false ||
          inp.validCommercialReasonsOpt == some true then
    { status := .resolved
      arrangementDisregarded := some false
      reconstructedFiscalResultBeforeLoss := none
      art31LossRecovered := none
      reconstructedTaxableProfit := none
      reconstructedGrossCit := none
      finalCitDue := some inp.reportedCitDue
      additionalCitAdjustment := some 0
      needsGaarProngEvidence := false
      missingFacts := [] }
  else if inp.taxAdvantageMainPurposeOpt == some true &&
          inp.defeatsStatutoryPurposeOpt == some true &&
          inp.validCommercialReasonsOpt == some false then
    let fiscalBeforeLoss :=
      inp.reconstructedTotalRevenue - inp.reconstructedTotalExpense -
      inp.reconstructedNonTaxableRevenue + inp.reconstructedNonDeductibleExpense -
      inp.reconstructedLegalDeductions
    let posBeforeLoss := RatUtil.clampNonneg fiscalBeforeLoss
    let lossRecov := RatUtil.minRat inp.priorFiscalLossAvailableArt31 (atadArt31LossCapRate * posBeforeLoss)
    let taxableProfit := posBeforeLoss - lossRecov
    let grossCit := atadCitRate * taxableProfit
    let finalCit := RatUtil.clampNonneg (grossCit - inp.allowableCitCredits)
    let addAdj := RatUtil.clampNonneg (finalCit - inp.reportedCitDue)
    { status := .resolved
      arrangementDisregarded := some true
      reconstructedFiscalResultBeforeLoss := some fiscalBeforeLoss
      art31LossRecovered := some lossRecov
      reconstructedTaxableProfit := some taxableProfit
      reconstructedGrossCit := some grossCit
      finalCitDue := some finalCit
      additionalCitAdjustment := some addAdj
      needsGaarProngEvidence := false
      missingFacts := [] }
  else
    let mf :=
      optMissing inp.taxAdvantageMainPurposeOpt (.inputFact "inp_tax_advantage_main_purpose_opt" []) ++
      optMissing inp.defeatsStatutoryPurposeOpt (.inputFact "inp_defeats_statutory_purpose_opt" []) ++
      optMissing inp.validCommercialReasonsOpt (.inputFact "inp_valid_commercial_reasons_opt" [])
    { status := .needsEvidence
      arrangementDisregarded := none
      reconstructedFiscalResultBeforeLoss := none
      art31LossRecovered := none
      reconstructedTaxableProfit := none
      reconstructedGrossCit := none
      finalCitDue := none
      additionalCitAdjustment := none
      needsGaarProngEvidence := true
      missingFacts := mf }

/-!
## 7. Art. 40^5 — CFC Control Aggregation, Period Attribution, PE Loss Routing, Relief & Art. 39 Credit
-/

/-- Subject type under `Art. 40^5(1)` vs `(2)`. -/
inductive Art40s5SubjectKind where
  | foreignSubsidiary
  | ownForeignPermanentEstablishmentExemptInRo
deriving DecidableEq, Repr

/-- Foreign tax credit status under `Art. 40^5(11)` & `Art. 39` (decoupled from inclusion!). -/
inductive Art40s5CreditStatus where
  | notApplicable
  | pendingSubstanceDecision
  | allowed
  | deniedNoTreatyOrProof
  | deniedMethodOrPaymentYearNotMet
  | needsTreatyOrPaymentProof
deriving DecidableEq, Repr

/-- Loss routing regime under `Art. 40^5(8)` for foreign PEs. -/
inductive Art40s5PermanentEstablishmentLossRegime where
  | noPermanentEstablishmentLoss
  | art40SeparatePerCountryForeignLoss
  | referToArt40GeographyAndTreatyCheck
  | generalArt31DomesticPooling
deriving DecidableEq, Repr

/-- Input for `evalArt40s5CfcControlPeriodAndRelief` (`Art. 40^5(1)-(11)`). -/
structure Art40s5Facts where
  subjectKind : Art40s5SubjectKind
  -- Art. 40^5(1)(a) aggregated direct + indirect holdings (taxpayer + associated enterprises)
  taxpayerDirectVotingPct : Rat
  taxpayerIndirectVotingPct : Rat
  associatedVotingPct : Rat
  taxpayerDirectCapitalPct : Rat
  taxpayerIndirectCapitalPct : Rat
  associatedCapitalPct : Rat
  taxpayerDirectProfitPct : Rat
  taxpayerIndirectProfitPct : Rat
  associatedProfitPct : Rat
  taxpayerAttributionSharePct : Rat
  -- Art. 40^5(1)(b) low-tax test excluding exempt/untaxed foreign PEs of the CFC
  cfcActualForeignTaxTotal : Rat
  cfcNotionalRoCitTotal : Rat
  exemptForeignPermanentEstablishmentOfCfcActualTax : Rat
  exemptForeignPermanentEstablishmentOfCfcNotionalRoCit : Rat
  -- Art. 40^5(5) one-third thresholds & (3) 6 passive categories
  totalEntityRevenues : Rat
  totalListedPassiveRevenues : Rat
  isFinancialUndertaking : Bool
  listedRevenuesWithTaxpayerAndAssoc : Rat
  undistributedInterestFinAssets : Rat
  undistributedRoyaltiesIp : Rat
  undistributedDividendsDisposal : Rat
  undistributedFinancialLeasing : Rat
  undistributedInsuranceBankingFin : Rat
  undistributedLowValueAddInvoicing : Rat
  -- Art. 40^5(4) EU/EEA substantial economic activity carve-out
  locatedInEuOrEea : Bool
  substantiveActivityStaffEquipAssetsPremisesOpt : Option Bool
  -- Art. 40^5(7) period attribution
  taxpayerPeriodStart : Core.Date
  taxpayerPeriodEnd : Core.Date
  cfcPeriodStart : Core.Date
  cfcPeriodEnd : Core.Date
  -- Art. 40^5(8) own foreign PE loss routing
  foreignPermanentEstablishmentFiscalLoss : Rat
  -- Art. 40^5(9)-(10) period-attributed double-taxation relief
  unrecoveredPriorCfcInclusionBalance : Rat
  currentPeriodDistributedProfitFromCfc : Rat
  currentPeriodDisposalProceedsFromCfc : Rat
  -- Art. 40^5(11) Art. 39 foreign tax credit (decoupled from inclusion!)
  hasApplicableTreatyArt39Opt : Option Bool
  hasDocumentaryForeignTaxProofOpt : Option Bool
  art39CreditMethodAndPaymentYearConfirmedOpt : Option Bool
deriving DecidableEq, Repr

/-- Output for `evalArt40s5CfcControlPeriodAndRelief`. -/
structure Art40s5Result where
  status : AtadEvalStatus
  aggregatedControlPct : Option Rat
  adjustedCfcActualTax : Option Rat
  adjustedCfcNotionalRoCit : Option Rat
  meetsLowTaxTest : Option Bool
  qualifiesAsCfc : Option Bool
  exemptUnderEuEeaSubstance : Option Bool
  cfcEndsInTaxpayerPeriod : Option Bool
  includedPassiveBaseCurrentPeriod : Option Rat
  grossRoCitOnCfc : Option Rat
  art39CreditStatus : Art40s5CreditStatus
  art39ForeignTaxCredit : Option Rat
  netAdditionalRoCit : Option Rat
  permanentEstablishmentLossRegime : Art40s5PermanentEstablishmentLossRegime
  distributionReliefArt40s5_9 : Option Rat
  disposalReliefArt40s5_10 : Option Rat
  totalDoubleTaxRelief : Option Rat
  remainingUnrecoveredCfcBalance : Option Rat
  needsSubstanceEvidence : Bool
  needsArt39CreditEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkArt40s5Invalid : Art40s5Result :=
  { status := .invalidInput
    aggregatedControlPct := none
    adjustedCfcActualTax := none
    adjustedCfcNotionalRoCit := none
    meetsLowTaxTest := none
    qualifiesAsCfc := none
    exemptUnderEuEeaSubstance := none
    cfcEndsInTaxpayerPeriod := none
    includedPassiveBaseCurrentPeriod := none
    grossRoCitOnCfc := none
    art39CreditStatus := .notApplicable
    art39ForeignTaxCredit := none
    netAdditionalRoCit := none
    permanentEstablishmentLossRegime := .noPermanentEstablishmentLoss
    distributionReliefArt40s5_9 := none
    disposalReliefArt40s5_10 := none
    totalDoubleTaxRelief := none
    remainingUnrecoveredCfcBalance := none
    needsSubstanceEvidence := false
    needsArt39CreditEvidence := false
    missingFacts := [] }

/-- `Art. 40^5(1)-(11)`: Full CFC evaluator closing all open gaps:
    - `(1)` aggregates direct + indirect taxpayer & associated holdings (>50%) and excludes exempt/untaxed
      PEs of the CFC from the effective-tax comparison (`actual < notional - actual`);
    - `(3)` computes all 6 passive categories independently of missing Art. 39 credit evidence;
    - `(7)` assigns inclusion to the taxpayer fiscal period in which the CFC/PE fiscal period ends;
    - `(8)` routes qualifying CFC foreign PE losses automatically to Art. 40;
    - `(9)-(10)` caps distribution and disposal double-tax relief at unrecovered prior CFC inclusion;
    - `(11)` gates Art. 39 credit on treaty + payment proof without blocking the underlying CFC inclusion! -/
def evalArt40s5CfcControlPeriodAndRelief (inp : Art40s5Facts) : Art40s5Result :=
  let ownVoting := inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct
  let ownCapital := inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct
  let ownProfit := inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct
  let ownMin := RatUtil.minRat (RatUtil.minRat ownVoting ownCapital) ownProfit
  let ownMax := RatUtil.maxRat (RatUtil.maxRat ownVoting ownCapital) ownProfit
  let aggVoting := ownVoting + inp.associatedVotingPct
  let aggCapital := ownCapital + inp.associatedCapitalPct
  let aggProfit := ownProfit + inp.associatedProfitPct
  let totalUndist :=
    inp.undistributedInterestFinAssets + inp.undistributedRoyaltiesIp +
    inp.undistributedDividendsDisposal + inp.undistributedFinancialLeasing +
    inp.undistributedInsuranceBankingFin + inp.undistributedLowValueAddInvoicing
  if !isAtadDateValid inp.taxpayerPeriodStart || !isAtadDateValid inp.taxpayerPeriodEnd ||
     !isAtadDateValid inp.cfcPeriodStart || !isAtadDateValid inp.cfcPeriodEnd ||
     inp.taxpayerPeriodEnd.serial < inp.taxpayerPeriodStart.serial ||
     inp.cfcPeriodEnd.serial < inp.cfcPeriodStart.serial ||
     inp.taxpayerDirectVotingPct < 0 || inp.taxpayerIndirectVotingPct < 0 || inp.associatedVotingPct < 0 ||
     inp.taxpayerDirectCapitalPct < 0 || inp.taxpayerIndirectCapitalPct < 0 || inp.associatedCapitalPct < 0 ||
     inp.taxpayerDirectProfitPct < 0 || inp.taxpayerIndirectProfitPct < 0 || inp.associatedProfitPct < 0 ||
     aggVoting > 100 || aggCapital > 100 || aggProfit > 100 ||
     inp.taxpayerAttributionSharePct < 0 || inp.taxpayerAttributionSharePct > 100 ||
     -- F6: Reconcile subsidiary attribution share against BOTH lower and upper bounds of own participation!
     (inp.subjectKind == .foreignSubsidiary &&
       (decide (inp.taxpayerAttributionSharePct < ownMin) || decide (inp.taxpayerAttributionSharePct > ownMax))) ||
     (inp.subjectKind == .ownForeignPermanentEstablishmentExemptInRo && decide (inp.currentPeriodDistributedProfitFromCfc > 0)) ||
     inp.cfcActualForeignTaxTotal < 0 || inp.cfcNotionalRoCitTotal < 0 ||
     inp.exemptForeignPermanentEstablishmentOfCfcActualTax < 0 || inp.exemptForeignPermanentEstablishmentOfCfcNotionalRoCit < 0 ||
     inp.exemptForeignPermanentEstablishmentOfCfcActualTax > inp.cfcActualForeignTaxTotal ||
     inp.exemptForeignPermanentEstablishmentOfCfcNotionalRoCit > inp.cfcNotionalRoCitTotal ||
     inp.totalEntityRevenues < 0 || inp.totalListedPassiveRevenues < 0 ||
     inp.listedRevenuesWithTaxpayerAndAssoc < 0 ||
     inp.totalListedPassiveRevenues > inp.totalEntityRevenues ||
     inp.listedRevenuesWithTaxpayerAndAssoc > inp.totalListedPassiveRevenues ||
     inp.undistributedInterestFinAssets < 0 || inp.undistributedRoyaltiesIp < 0 ||
     inp.undistributedDividendsDisposal < 0 || inp.undistributedFinancialLeasing < 0 ||
     inp.undistributedInsuranceBankingFin < 0 || inp.undistributedLowValueAddInvoicing < 0 ||
     totalUndist > inp.totalListedPassiveRevenues || totalUndist > inp.totalEntityRevenues ||
     inp.foreignPermanentEstablishmentFiscalLoss < 0 || inp.unrecoveredPriorCfcInclusionBalance < 0 ||
     inp.currentPeriodDistributedProfitFromCfc < 0 || inp.currentPeriodDisposalProceedsFromCfc < 0 then
    mkArt40s5Invalid
  else
    let maxControl : Rat := match inp.subjectKind with
      | .ownForeignPermanentEstablishmentExemptInRo => (100 : Rat)
      | .foreignSubsidiary => RatUtil.maxRat (RatUtil.maxRat aggVoting aggCapital) aggProfit
    let meetsControl := match inp.subjectKind with
      | .ownForeignPermanentEstablishmentExemptInRo => true
      | .foreignSubsidiary => decide ((50 : Rat) < maxControl)
    let adjActualTax := inp.cfcActualForeignTaxTotal - inp.exemptForeignPermanentEstablishmentOfCfcActualTax
    let adjNotionalCit := inp.cfcNotionalRoCitTotal - inp.exemptForeignPermanentEstablishmentOfCfcNotionalRoCit
    let lowTax := decide (adjActualTax < adjNotionalCit - adjActualTax)
    let overOneThirdAll := decide (inp.totalEntityRevenues < 3 * inp.totalListedPassiveRevenues)
    let overOneThirdFin := !inp.isFinancialUndertaking ||
      decide (inp.totalEntityRevenues < 3 * inp.listedRevenuesWithTaxpayerAndAssoc)
    let isCfc := meetsControl && lowTax && overOneThirdAll && overOneThirdFin
    -- F6: Never default a non-CFC own foreign PE loss to domestic Art. 31 pooling without Art. 40 EU/EFTA/treaty check!
    let peRegime : Art40s5PermanentEstablishmentLossRegime :=
      if inp.foreignPermanentEstablishmentFiscalLoss = 0 then .noPermanentEstablishmentLoss
      else match inp.subjectKind with
        | .ownForeignPermanentEstablishmentExemptInRo =>
            if isCfc then .art40SeparatePerCountryForeignLoss else .referToArt40GeographyAndTreatyCheck
        | .foreignSubsidiary => .noPermanentEstablishmentLoss
    let distRelief := RatUtil.minRat inp.currentPeriodDistributedProfitFromCfc inp.unrecoveredPriorCfcInclusionBalance
    let remAfterDist := inp.unrecoveredPriorCfcInclusionBalance - distRelief
    let dispRelief := RatUtil.minRat inp.currentPeriodDisposalProceedsFromCfc remAfterDist
    let totRelief := distRelief + dispRelief
    let remBalance := remAfterDist - dispRelief
    let endsInPeriod := decide (inp.taxpayerPeriodStart.serial ≤ inp.cfcPeriodEnd.serial ∧
                                inp.cfcPeriodEnd.serial ≤ inp.taxpayerPeriodEnd.serial)
    let shareFrac : Rat :=
      match inp.subjectKind with
      | .ownForeignPermanentEstablishmentExemptInRo => 1
      | .foreignSubsidiary => inp.taxpayerAttributionSharePct / 100
    if !isCfc then
      { status := .resolved
        aggregatedControlPct := some maxControl
        adjustedCfcActualTax := some adjActualTax
        adjustedCfcNotionalRoCit := some adjNotionalCit
        meetsLowTaxTest := some lowTax
        qualifiesAsCfc := some false
        exemptUnderEuEeaSubstance := some false
        cfcEndsInTaxpayerPeriod := some endsInPeriod
        includedPassiveBaseCurrentPeriod := some 0
        grossRoCitOnCfc := some 0
        art39CreditStatus := .notApplicable
        art39ForeignTaxCredit := some 0
        netAdditionalRoCit := some 0
        permanentEstablishmentLossRegime := peRegime
        distributionReliefArt40s5_9 := some distRelief
        disposalReliefArt40s5_10 := some dispRelief
        totalDoubleTaxRelief := some totRelief
        remainingUnrecoveredCfcBalance := some remBalance
        needsSubstanceEvidence := false
        needsArt39CreditEvidence := false
        missingFacts := [] }
    else
      let substOpt : Option Bool :=
        if !inp.locatedInEuOrEea then some false
        else inp.substantiveActivityStaffEquipAssetsPremisesOpt
      -- F6: Under Art. 40^5(7), if the CFC period does NOT end in the taxpayer's fiscal period,
      -- current-period inclusion is 0 even when EU/EEA substance is unverified!
      if !endsInPeriod then
        { status := .resolved
          aggregatedControlPct := some maxControl
          adjustedCfcActualTax := some adjActualTax
          adjustedCfcNotionalRoCit := some adjNotionalCit
          meetsLowTaxTest := some lowTax
          qualifiesAsCfc := some true
          exemptUnderEuEeaSubstance := substOpt
          cfcEndsInTaxpayerPeriod := some false
          includedPassiveBaseCurrentPeriod := some 0
          grossRoCitOnCfc := some 0
          art39CreditStatus := .notApplicable
          art39ForeignTaxCredit := some 0
          netAdditionalRoCit := some 0
          permanentEstablishmentLossRegime := peRegime
          distributionReliefArt40s5_9 := some distRelief
          disposalReliefArt40s5_10 := some dispRelief
          totalDoubleTaxRelief := some totRelief
          remainingUnrecoveredCfcBalance := some remBalance
          needsSubstanceEvidence := false
          needsArt39CreditEvidence := false
          missingFacts := [] }
      else
        match substOpt with
        | none =>
            { status := .needsEvidence
              aggregatedControlPct := some maxControl
              adjustedCfcActualTax := some adjActualTax
              adjustedCfcNotionalRoCit := some adjNotionalCit
              meetsLowTaxTest := some lowTax
              qualifiesAsCfc := some true
              exemptUnderEuEeaSubstance := none
              cfcEndsInTaxpayerPeriod := some true
              includedPassiveBaseCurrentPeriod := none
              grossRoCitOnCfc := none
              art39CreditStatus := .pendingSubstanceDecision
              art39ForeignTaxCredit := none
              netAdditionalRoCit := none
              permanentEstablishmentLossRegime := peRegime
              distributionReliefArt40s5_9 := some distRelief
              disposalReliefArt40s5_10 := some dispRelief
              totalDoubleTaxRelief := some totRelief
              remainingUnrecoveredCfcBalance := some remBalance
              needsSubstanceEvidence := true
              needsArt39CreditEvidence := false
              missingFacts := [.inputFact "inp_substantive_activity_staff_equip_assets_premises_opt" []] }
        | some true =>
            { status := .resolved
              aggregatedControlPct := some maxControl
              adjustedCfcActualTax := some adjActualTax
              adjustedCfcNotionalRoCit := some adjNotionalCit
              meetsLowTaxTest := some lowTax
              qualifiesAsCfc := some true
              exemptUnderEuEeaSubstance := some true
              cfcEndsInTaxpayerPeriod := some true
              includedPassiveBaseCurrentPeriod := some 0
              grossRoCitOnCfc := some 0
              art39CreditStatus := .notApplicable
              art39ForeignTaxCredit := some 0
              netAdditionalRoCit := some 0
              permanentEstablishmentLossRegime := peRegime
              distributionReliefArt40s5_9 := some distRelief
              disposalReliefArt40s5_10 := some dispRelief
              totalDoubleTaxRelief := some totRelief
              remainingUnrecoveredCfcBalance := some remBalance
              needsSubstanceEvidence := false
              needsArt39CreditEvidence := false
              missingFacts := [] }
        | some false =>
            let inclBase := totalUndist * shareFrac
            let grossCit := atadCitRate * inclBase
            let attrForeignTax := adjActualTax * shareFrac
            if inclBase = 0 || attrForeignTax = 0 then
              { status := .resolved
                aggregatedControlPct := some maxControl
                adjustedCfcActualTax := some adjActualTax
                adjustedCfcNotionalRoCit := some adjNotionalCit
                meetsLowTaxTest := some lowTax
                qualifiesAsCfc := some true
                exemptUnderEuEeaSubstance := some false
                cfcEndsInTaxpayerPeriod := some true
                includedPassiveBaseCurrentPeriod := some inclBase
                grossRoCitOnCfc := some grossCit
                art39CreditStatus := .notApplicable
                art39ForeignTaxCredit := some 0
                netAdditionalRoCit := some grossCit
                permanentEstablishmentLossRegime := peRegime
                distributionReliefArt40s5_9 := some distRelief
                disposalReliefArt40s5_10 := some dispRelief
                totalDoubleTaxRelief := some totRelief
                remainingUnrecoveredCfcBalance := some remBalance
                needsSubstanceEvidence := false
                needsArt39CreditEvidence := false
                missingFacts := [] }
            else
              -- F6: Require applicable treaty, documentary proof, AND Art. 39 credit method / payment-year confirmation before certifying net tax!
              match inp.hasApplicableTreatyArt39Opt, inp.hasDocumentaryForeignTaxProofOpt,
                    inp.art39CreditMethodAndPaymentYearConfirmedOpt with
              | some false, _, _ | _, some false, _ =>
                  { status := .resolved
                    aggregatedControlPct := some maxControl
                    adjustedCfcActualTax := some adjActualTax
                    adjustedCfcNotionalRoCit := some adjNotionalCit
                    meetsLowTaxTest := some lowTax
                    qualifiesAsCfc := some true
                    exemptUnderEuEeaSubstance := some false
                    cfcEndsInTaxpayerPeriod := some true
                    includedPassiveBaseCurrentPeriod := some inclBase
                    grossRoCitOnCfc := some grossCit
                    art39CreditStatus := .deniedNoTreatyOrProof
                    art39ForeignTaxCredit := some 0
                    netAdditionalRoCit := some grossCit
                    permanentEstablishmentLossRegime := peRegime
                    distributionReliefArt40s5_9 := some distRelief
                    disposalReliefArt40s5_10 := some dispRelief
                    totalDoubleTaxRelief := some totRelief
                    remainingUnrecoveredCfcBalance := some remBalance
                    needsSubstanceEvidence := false
                    needsArt39CreditEvidence := false
                    missingFacts := [] }
              | _, _, some false =>
                  { status := .resolved
                    aggregatedControlPct := some maxControl
                    adjustedCfcActualTax := some adjActualTax
                    adjustedCfcNotionalRoCit := some adjNotionalCit
                    meetsLowTaxTest := some lowTax
                    qualifiesAsCfc := some true
                    exemptUnderEuEeaSubstance := some false
                    cfcEndsInTaxpayerPeriod := some true
                    includedPassiveBaseCurrentPeriod := some inclBase
                    grossRoCitOnCfc := some grossCit
                    art39CreditStatus := .deniedMethodOrPaymentYearNotMet
                    art39ForeignTaxCredit := some 0
                    netAdditionalRoCit := some grossCit
                    permanentEstablishmentLossRegime := peRegime
                    distributionReliefArt40s5_9 := some distRelief
                    disposalReliefArt40s5_10 := some dispRelief
                    totalDoubleTaxRelief := some totRelief
                    remainingUnrecoveredCfcBalance := some remBalance
                    needsSubstanceEvidence := false
                    needsArt39CreditEvidence := false
                    missingFacts := [] }
              | some true, some true, some true =>
                  let ftc := RatUtil.minRat attrForeignTax grossCit
                  { status := .resolved
                    aggregatedControlPct := some maxControl
                    adjustedCfcActualTax := some adjActualTax
                    adjustedCfcNotionalRoCit := some adjNotionalCit
                    meetsLowTaxTest := some lowTax
                    qualifiesAsCfc := some true
                    exemptUnderEuEeaSubstance := some false
                    cfcEndsInTaxpayerPeriod := some true
                    includedPassiveBaseCurrentPeriod := some inclBase
                    grossRoCitOnCfc := some grossCit
                    art39CreditStatus := .allowed
                    art39ForeignTaxCredit := some ftc
                    netAdditionalRoCit := some (grossCit - ftc)
                    permanentEstablishmentLossRegime := peRegime
                    distributionReliefArt40s5_9 := some distRelief
                    disposalReliefArt40s5_10 := some dispRelief
                    totalDoubleTaxRelief := some totRelief
                    remainingUnrecoveredCfcBalance := some remBalance
                    needsSubstanceEvidence := false
                    needsArt39CreditEvidence := false
                    missingFacts := [] }
              | _, _, _ =>
                  -- Key Art. 40^5(3) fix: inclusion & gross CIT are certified even while Art. 39 credit awaits evidence!
                  let mf :=
                    optMissing inp.hasApplicableTreatyArt39Opt (.inputFact "inp_has_applicable_treaty_art39_opt" []) ++
                    optMissing inp.hasDocumentaryForeignTaxProofOpt (.inputFact "inp_has_documentary_foreign_tax_proof_opt" []) ++
                    optMissing inp.art39CreditMethodAndPaymentYearConfirmedOpt (.inputFact "inp_art39_credit_method_and_payment_year_confirmed_opt" [])
                  { status := .needsEvidence
                    aggregatedControlPct := some maxControl
                    adjustedCfcActualTax := some adjActualTax
                    adjustedCfcNotionalRoCit := some adjNotionalCit
                    meetsLowTaxTest := some lowTax
                    qualifiesAsCfc := some true
                    exemptUnderEuEeaSubstance := some false
                    cfcEndsInTaxpayerPeriod := some true
                    includedPassiveBaseCurrentPeriod := some inclBase
                    grossRoCitOnCfc := some grossCit
                    art39CreditStatus := .needsTreatyOrPaymentProof
                    art39ForeignTaxCredit := none
                    netAdditionalRoCit := none
                    permanentEstablishmentLossRegime := peRegime
                    distributionReliefArt40s5_9 := some distRelief
                    disposalReliefArt40s5_10 := some dispRelief
                    totalDoubleTaxRelief := some totRelief
                    remainingUnrecoveredCfcBalance := some remBalance
                    needsSubstanceEvidence := false
                    needsArt39CreditEvidence := true
                    missingFacts := mf }

/-!
## 8. Art. 40^6 — Hybrid Mismatches Extended (DD Carryforward, Imported Mismatch, Exclusions, Disregarded PE, Hybrid Transfer)
-/

/-- Branch selector for `Art. 40^6` hybrid mismatch evaluation. -/
inductive Art40s6Branch where
  | doubleDeduction_40s6_1
  | deductionWithoutInclusion_40s6_2_4_5
  | importedMismatch_40s6_3
  | disregardedPermanentEstablishment_40s6_6
  | hybridTransferWithholdingRelief_40s6_7
deriving DecidableEq, Repr

/-- Taxpayer role for `Art. 40^6(1)` and `(2)`. -/
inductive Art40s6Role where
  | payerOrHybridEntity
  | payeeOrInvestor
deriving DecidableEq, Repr

/-- Input for `evalArt40s6HybridMismatchesExtended` (`Art. 40^6(1),(3),(4),(6),(7)`). -/
structure Art40s6Facts where
  branch : Art40s6Branch
  role : Art40s6Role
  amount : Rat
  paymentDate : Core.Date
  -- (1) Double deduction + subsequent-period dual-inclusion carryforward
  otherJurisdictionDeductsOpt : Option Bool
  priorUnabsorbedDoubleDeduction : Rat
  currentDualInclusionIncome : Rat
  -- (2),(4),(5) DNI & statutory exclusions
  originJurisdictionDeductedOpt : Option Bool
  hybridPattern : AtadHybridPattern
  bankingInterestToAssociatedEnterpriseOpt : Option Bool
  bankingProng1ConversionBailIn : Option Bool
  bankingProng2SoleLossAbsorbingPurpose : Option Bool
  bankingProng3ParentLinkRequiredLevelNonStructured : Option Bool
  bankingProng4GroupNetDeductionNotExceedMarket : Option Bool
  -- (3) Imported mismatch chain
  fundsHybridMismatchDirectlyOrIndirectlyOpt : Option Bool
  chainAssociated50PctOrStructuredOpt : Option Bool
  otherInvolvedStateAdjustedOpt : Option Bool
  importedMismatchFundedAmountOpt : Option Rat
  -- (6) Disregarded PE
  isRomanianTaxResident : Option Bool
  foreignActivityThroughDisregardedPermanentEstablishment : Option Bool
  incomeOtherwiseUntaxedInRo : Option Bool
  exemptUnderApplicableTreaty : Option Bool
  -- (7) Hybrid transfer WHT relief
  hybridTransferMultiPartyWithholdingReliefOpt : Option Bool
  claimedWithholdingRelief : Rat
  netTaxableIncomeFromPayment : Rat
deriving DecidableEq, Repr

/-- Output for `evalArt40s6HybridMismatchesExtended`. -/
structure Art40s6Result where
  status : AtadEvalStatus
  disallowedDeductionCurrent : Option Rat
  allowedDeductionCurrent : Option Rat
  carryforwardForFutureDualInclusion : Option Rat
  includedTaxableIncome : Option Rat
  allowedWithholdingRelief : Option Rat
  exclusion4aApplied : Bool
  exclusion4bBankingApplied : Bool
  needsForeignTreatmentEvidence : Bool
  needsChainOrExclusionEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def mkArt40s6Failure (st : AtadEvalStatus) (needFor needChain : Bool)
    (missing : List FactKey) : Art40s6Result :=
  { status := st
    disallowedDeductionCurrent := none
    allowedDeductionCurrent := none
    carryforwardForFutureDualInclusion := none
    includedTaxableIncome := none
    allowedWithholdingRelief := none
    exclusion4aApplied := false
    exclusion4bBankingApplied := false
    needsForeignTreatmentEvidence := needFor
    needsChainOrExclusionEvidence := needChain
    missingFacts := missing }

private def isExcluded4aPattern (pat : AtadHybridPattern) : Bool :=
  match pat with
  | .deductionWithoutInclusionPaymentToHybridEntity_11a_ii
  | .deductionWithoutInclusionAllocationBetweenHoAndPermanentEstablishment_11a_iii
  | .deductionWithoutInclusionDisregardedPermanentEstablishment_11a_iv
  | .deductionWithoutInclusionDeemedPermanentEstablishmentPayment_11a_vi => true
  | _ => false

private def evalBanking4bEligibility (pat : AtadHybridPattern) (payDay : Day)
    (intAssoc p1 p2 p3 p4 : Option Bool) : Option Bool :=
  -- F7: OG 6/2020 Art. I pts. 4-5 & Art. VI added Art. 40^6 effective 3 February 2020;
  -- banking loss-absorbing exclusion (4)(b) applies ONLY to financial-instrument interest to associated enterprises
  -- from 2020-02-03 through 2022-12-31 (Art. 40^6(5) sunset).
  if pat != .deductionWithoutInclusionFinancialInstrument_11a_i ||
     decide (payDay < ymd 2020 2 3) ||
     decide (ymd 2022 12 31 < payDay) then some false
  else match intAssoc, p1, p2, p3, p4 with
    | some false, _, _, _, _ | _, some false, _, _, _ | _, _, some false, _, _
    | _, _, _, some false, _ | _, _, _, _, some false => some false
    | some true, some true, some true, some true, some true => some true
    | _, _, _, _, _ => none

/-- `Art. 40^6(1),(3),(4),(6),(7)`: Extended ATAD2 hybrid-mismatch evaluator closing all open gaps:
    - Gated to payments on or after `2020-02-03` (OG 6/2020 Art. I pts. 4-5 & Art. VI commencement);
    - `(1)(c)` separates current-period denial (`≤ amount`) from closing carryforward balance across both
      foreign-deduction branches, never prematurely releasing prior denied deductions, and rejects non-DD patterns;
    - `(3)` tests the financing chain, 50%-associated/structured nexus, other-state equivalent adjustment, and
      limits disallowance to the evidenced `importedMismatchFundedAmountOpt` (≤ payment amount);
    - `(4)` tests statutory `(a)` beneficiary-only exclusion (`40^1(11)(a)(ii),(iii),(iv),(vi)`) BEFORE banking
      questions, and tests interest-to-associated-enterprise + all 4 prongs of `(b)` within `2020-02-03`..`2022-12-31`;
    - `(6)` tests Romanian tax residence, foreign disregarded-PE activity, non-taxation in Romania, and DTT exemption;
    - `(7)` tests multi-party WHT-relief design and caps relief proportionally to `netTaxableIncome / grossPayment`. -/
def evalArt40s6HybridMismatchesExtended (inp : Art40s6Facts) : Art40s6Result :=
  if !isAtadDateValid inp.paymentDate || inp.amount < 0 || inp.priorUnabsorbedDoubleDeduction < 0 ||
     inp.currentDualInclusionIncome < 0 || inp.claimedWithholdingRelief < 0 ||
     inp.netTaxableIncomeFromPayment < 0 then
    mkArt40s6Failure .invalidInput false false []
  else if inp.paymentDate.serial < ymd 2020 2 3 then
    -- F7: Art. 40^6 was introduced by OG 6/2020 effective 3 February 2020; refer pre-commencement payments!
    mkArt40s6Failure .outsideScope false false []
  else
    match inp.branch with
    | .doubleDeduction_40s6_1 =>
        -- F7: Reject contradictory explicit no-mismatch or DNI patterns on the double-deduction route!
        if inp.hybridPattern != .doubleDeduction_11e_ii then
          mkArt40s6Failure .invalidInput false false []
        else
          match inp.otherJurisdictionDeductsOpt with
          | none =>
              mkArt40s6Failure .needsEvidence true false [.inputFact "inp_other_jurisdiction_deducts_opt" []]
          | some false =>
              -- F7: Prior denied double deductions can ONLY be released against current dual-inclusion income!
              let priorReleased := RatUtil.minRat inp.priorUnabsorbedDoubleDeduction inp.currentDualInclusionIncome
              let carry := inp.priorUnabsorbedDoubleDeduction - priorReleased
              let allowed := inp.amount + priorReleased
              { status := .resolved
                disallowedDeductionCurrent := some 0
                allowedDeductionCurrent := some allowed
                carryforwardForFutureDualInclusion := some carry
                includedTaxableIncome := none
                allowedWithholdingRelief := none
                exclusion4aApplied := false
                exclusion4bBankingApplied := false
                needsForeignTreatmentEvidence := false
                needsChainOrExclusionEvidence := false
                missingFacts := [] }
          | some true =>
              -- F7: Separate current-period disallowed deduction (<= amount) from closing carryforward balance!
              let currAllowed := RatUtil.minRat inp.amount inp.currentDualInclusionIncome
              let currDenied := inp.amount - currAllowed
              let remDual := inp.currentDualInclusionIncome - currAllowed
              let priorReleased := RatUtil.minRat inp.priorUnabsorbedDoubleDeduction remDual
              let allowed := currAllowed + priorReleased
              let carry := (inp.priorUnabsorbedDoubleDeduction - priorReleased) + currDenied
              { status := .resolved
                disallowedDeductionCurrent := some currDenied
                allowedDeductionCurrent := some allowed
                carryforwardForFutureDualInclusion := some carry
                includedTaxableIncome := none
                allowedWithholdingRelief := none
                exclusion4aApplied := false
                exclusion4bBankingApplied := false
                needsForeignTreatmentEvidence := false
                needsChainOrExclusionEvidence := false
                missingFacts := [] }
    | .deductionWithoutInclusion_40s6_2_4_5 =>
        -- F7: Reject non-DNI patterns (.none and .doubleDeduction_11e_ii) on the DNI route!
        if inp.hybridPattern == .none || inp.hybridPattern == .doubleDeduction_11e_ii then
          mkArt40s6Failure .invalidInput false false []
        else if inp.role == .payeeOrInvestor && isExcluded4aPattern inp.hybridPattern then
          -- F7: Art. 40^6(4)(a) immediately exempts recipients on 40^1(11)(a)(ii),(iii),(iv),(vi) without banking questions!
          { status := .resolved
            disallowedDeductionCurrent := none
            allowedDeductionCurrent := none
            carryforwardForFutureDualInclusion := none
            includedTaxableIncome := some 0
            allowedWithholdingRelief := none
            exclusion4aApplied := true
            exclusion4bBankingApplied := false
            needsForeignTreatmentEvidence := false
            needsChainOrExclusionEvidence := false
            missingFacts := [] }
        else
          let bankOpt := evalBanking4bEligibility inp.hybridPattern inp.paymentDate.serial
            inp.bankingInterestToAssociatedEnterpriseOpt
            inp.bankingProng1ConversionBailIn inp.bankingProng2SoleLossAbsorbingPurpose
            inp.bankingProng3ParentLinkRequiredLevelNonStructured inp.bankingProng4GroupNetDeductionNotExceedMarket
          match bankOpt with
          | none =>
              let mf :=
                optMissing inp.bankingInterestToAssociatedEnterpriseOpt (.inputFact "inp_banking_interest_to_associated_enterprise_opt" []) ++
                optMissing inp.bankingProng1ConversionBailIn (.inputFact "inp_banking_prong1_conversion_bail_in" []) ++
                optMissing inp.bankingProng2SoleLossAbsorbingPurpose (.inputFact "inp_banking_prong2_sole_loss_absorbing_purpose" []) ++
                optMissing inp.bankingProng3ParentLinkRequiredLevelNonStructured (.inputFact "inp_banking_prong3_parent_link_required_level_non_structured" []) ++
                optMissing inp.bankingProng4GroupNetDeductionNotExceedMarket (.inputFact "inp_banking_prong4_group_net_deduction_not_exceed_market" [])
              mkArt40s6Failure .needsEvidence false true mf
          | some true =>
              match inp.role with
              | .payerOrHybridEntity =>
                  { status := .resolved
                    disallowedDeductionCurrent := some 0
                    allowedDeductionCurrent := some inp.amount
                    carryforwardForFutureDualInclusion := none
                    includedTaxableIncome := none
                    allowedWithholdingRelief := none
                    exclusion4aApplied := false
                    exclusion4bBankingApplied := true
                    needsForeignTreatmentEvidence := false
                    needsChainOrExclusionEvidence := false
                    missingFacts := [] }
              | .payeeOrInvestor =>
                  -- F7: A qualifying recipient receives 0 secondary inclusion, NEVER a payer deduction!
                  { status := .resolved
                    disallowedDeductionCurrent := none
                    allowedDeductionCurrent := none
                    carryforwardForFutureDualInclusion := none
                    includedTaxableIncome := some 0
                    allowedWithholdingRelief := none
                    exclusion4aApplied := false
                    exclusion4bBankingApplied := true
                    needsForeignTreatmentEvidence := false
                    needsChainOrExclusionEvidence := false
                    missingFacts := [] }
          | some false =>
              match inp.role with
              | .payerOrHybridEntity =>
                  { status := .resolved
                    disallowedDeductionCurrent := some inp.amount
                    allowedDeductionCurrent := some 0
                    carryforwardForFutureDualInclusion := none
                    includedTaxableIncome := none
                    allowedWithholdingRelief := none
                    exclusion4aApplied := false
                    exclusion4bBankingApplied := false
                    needsForeignTreatmentEvidence := false
                    needsChainOrExclusionEvidence := false
                    missingFacts := [] }
              | .payeeOrInvestor =>
                  match inp.originJurisdictionDeductedOpt with
                  | none =>
                      mkArt40s6Failure .needsEvidence true false [.inputFact "inp_origin_jurisdiction_deducted_opt" []]
                  | some origDed =>
                      { status := .resolved
                        disallowedDeductionCurrent := none
                        allowedDeductionCurrent := none
                        carryforwardForFutureDualInclusion := none
                        includedTaxableIncome := some (if origDed then inp.amount else 0)
                        allowedWithholdingRelief := none
                        exclusion4aApplied := false
                        exclusion4bBankingApplied := false
                        needsForeignTreatmentEvidence := false
                        needsChainOrExclusionEvidence := false
                        missingFacts := [] }
    | .importedMismatch_40s6_3 =>
        if inp.role == .payeeOrInvestor then
          mkArt40s6Failure .invalidInput false false []
        else
          match inp.fundsHybridMismatchDirectlyOrIndirectlyOpt, inp.chainAssociated50PctOrStructuredOpt,
                inp.otherInvolvedStateAdjustedOpt with
          | some false, _, _ | _, some false, _ | _, _, some true =>
              { status := .resolved
                disallowedDeductionCurrent := some 0
                allowedDeductionCurrent := some inp.amount
                carryforwardForFutureDualInclusion := none
                includedTaxableIncome := none
                allowedWithholdingRelief := none
                exclusion4aApplied := false
                exclusion4bBankingApplied := false
                needsForeignTreatmentEvidence := false
                needsChainOrExclusionEvidence := false
                missingFacts := [] }
          | some true, some true, some false =>
              -- F7: Deny ONLY the evidenced portion financing the imported hybrid mismatch (<= inp.amount)!
              match inp.importedMismatchFundedAmountOpt with
              | none =>
                  mkArt40s6Failure .needsEvidence false true [.inputFact "inp_imported_mismatch_funded_amount_opt_lei" []]
              | some funded =>
                  if funded < 0 || funded > inp.amount then
                    mkArt40s6Failure .invalidInput false false []
                  else
                    { status := .resolved
                      disallowedDeductionCurrent := some funded
                      allowedDeductionCurrent := some (inp.amount - funded)
                      carryforwardForFutureDualInclusion := none
                      includedTaxableIncome := none
                      allowedWithholdingRelief := none
                      exclusion4aApplied := false
                      exclusion4bBankingApplied := false
                      needsForeignTreatmentEvidence := false
                      needsChainOrExclusionEvidence := false
                      missingFacts := [] }
          | _, _, _ =>
              let mf :=
                optMissing inp.fundsHybridMismatchDirectlyOrIndirectlyOpt (.inputFact "inp_funds_hybrid_mismatch_directly_or_indirectly_opt" []) ++
                optMissing inp.chainAssociated50PctOrStructuredOpt (.inputFact "inp_chain_associated50_pct_or_structured_opt" []) ++
                optMissing inp.otherInvolvedStateAdjustedOpt (.inputFact "inp_other_involved_state_adjusted_opt" [])
              mkArt40s6Failure .needsEvidence false true mf
    | .disregardedPermanentEstablishment_40s6_6 =>
        match inp.isRomanianTaxResident, inp.foreignActivityThroughDisregardedPermanentEstablishment,
              inp.incomeOtherwiseUntaxedInRo, inp.exemptUnderApplicableTreaty with
        | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some true =>
            { status := .resolved
              disallowedDeductionCurrent := none
              allowedDeductionCurrent := none
              carryforwardForFutureDualInclusion := none
              includedTaxableIncome := some 0
              allowedWithholdingRelief := none
              exclusion4aApplied := false
              exclusion4bBankingApplied := false
              needsForeignTreatmentEvidence := false
              needsChainOrExclusionEvidence := false
              missingFacts := [] }
        | some true, some true, some true, some false =>
            { status := .resolved
              disallowedDeductionCurrent := none
              allowedDeductionCurrent := none
              carryforwardForFutureDualInclusion := none
              includedTaxableIncome := some inp.amount
              allowedWithholdingRelief := none
              exclusion4aApplied := false
              exclusion4bBankingApplied := false
              needsForeignTreatmentEvidence := false
              needsChainOrExclusionEvidence := false
              missingFacts := [] }
        | _, _, _, _ =>
            let mf :=
              optMissing inp.isRomanianTaxResident (.inputFact "inp_is_romanian_tax_resident" []) ++
              optMissing inp.foreignActivityThroughDisregardedPermanentEstablishment (.inputFact "inp_foreign_activity_through_disregarded_permanent_establishment" []) ++
              optMissing inp.incomeOtherwiseUntaxedInRo (.inputFact "inp_income_otherwise_untaxed_in_ro" []) ++
              optMissing inp.exemptUnderApplicableTreaty (.inputFact "inp_exempt_under_applicable_treaty" [])
            mkArt40s6Failure .needsEvidence true false mf
    | .hybridTransferWithholdingRelief_40s6_7 =>
        if inp.amount ≤ 0 then mkArt40s6Failure .invalidInput false false []
        else
          match inp.hybridTransferMultiPartyWithholdingReliefOpt with
          | none =>
              mkArt40s6Failure .needsEvidence false true [.inputFact "inp_hybrid_transfer_multi_party_withholding_relief_opt" []]
          | some false =>
              { status := .resolved
                disallowedDeductionCurrent := none
                allowedDeductionCurrent := none
                carryforwardForFutureDualInclusion := none
                includedTaxableIncome := none
                allowedWithholdingRelief := some inp.claimedWithholdingRelief
                exclusion4aApplied := false
                exclusion4bBankingApplied := false
                needsForeignTreatmentEvidence := false
                needsChainOrExclusionEvidence := false
                missingFacts := [] }
          | some true =>
              let ratio := RatUtil.minRat 1 (inp.netTaxableIncomeFromPayment / inp.amount)
              let capped := inp.claimedWithholdingRelief * ratio
              { status := .resolved
                disallowedDeductionCurrent := none
                allowedDeductionCurrent := none
                carryforwardForFutureDualInclusion := none
                includedTaxableIncome := none
                allowedWithholdingRelief := some capped
                exclusion4aApplied := false
                exclusion4bBankingApplied := false
                needsForeignTreatmentEvidence := false
                needsChainOrExclusionEvidence := false
                missingFacts := [] }

/-!
## 9. Arts. 40^7, 40^9 & 40^10 — Reverse Hybrid Mismatches, OECD Action 2 Scope & EU ATAD Transposition
-/

/-- Provision selector for `Art. 40^9` OECD BEPS Action 2 interpretive scope check. -/
inductive Art40s9ReferencedArticle where
  | art40s6HybridMismatches
  | art40s7ReverseHybridMismatches
  | art40s8DualResidenceMismatches
  | otherTitleIIProvision
deriving DecidableEq, Repr

/-- Explicit query mode for `evalArt40s7_9_10ReverseHybridAndAtadFramework` so standalone Art. 40^9 / 40^10
    reference queries (including for Art. 40^7 itself) never demand entity facts or artificial zeroes. -/
inductive Art40s7_9_10QueryMode where
  | reverseHybridAssessmentArt40s7
  | oecdAndAtadReferenceOnlyArt40s9_10
deriving DecidableEq, Repr

/-- Input for `evalArt40s7_9_10ReverseHybridAndAtadFramework` (`Arts. 40^7(1)-(2), 40^9, 40^10`).
    Only `referencedArticle` is required; all Art. 40^7 entity fields are optional so standalone
    Art. 40^9 / 40^10 queries work without artificial zeroes, and ownership rights are separated by axis
    (voting rights, capital ownership, profit entitlement) under `Art. 40^1 pt. 4^1(b)`. -/
structure Art40s7_9_10Facts where
  -- Explicit query mode (omit to infer reference-only when no Art. 40^7 entity facts are supplied)
  queryMode : Option Art40s7_9_10QueryMode := none
  -- Art. 40^7(1) Romanian establishment, hybrid status, separate voting/capital/profit axes (>=50%, <=100%), foreign treatment
  establishedOrRegisteredInRomaniaOpt : Option Bool := none
  isHybridEntityOpt : Option Bool := none
  nonResidentAssociatedDirectIndirectPctOpt : Option Rat := none
  actingTogetherAddedPct : Option Rat := none
  nonResidentAssociatedCapitalPctOpt : Option Rat := none
  actingTogetherCapitalAddedPctOpt : Option Rat := none
  nonResidentAssociatedProfitPctOpt : Option Rat := none
  investorJurisdictionTreatsAsTaxpayerOpt : Option Bool := none
  entityTotalIncome : Option Rat := none
  incomeAlreadyTaxedElsewhere : Option Rat := none
  -- Art. 40^7(2) 4-prong Romanian collective investment vehicle (CIV) carve-out
  isCollectiveInvestmentUndertakingInRoOpt : Option Bool := none
  civWidelyHeldOpt : Option Bool := none
  civDiversifiedPortfolioOpt : Option Bool := none
  civInvestorProtectionRegulatedOpt : Option Bool := none
  -- Art. 40^9 OECD Action 2 interpretive scope
  referencedArticle : Art40s9ReferencedArticle
deriving DecidableEq, Repr

/-- Output for `evalArt40s7_9_10ReverseHybridAndAtadFramework`. -/
structure Art40s7_9_10Result where
  status : AtadEvalStatus
  effectiveAssociatedNonResidentPct : Option Rat
  civCarveOutApplies : Option Bool
  deemedRomanianTaxResident : Option Bool
  taxableIncomeInRomania : Option Rat
  estimatedRomanianCitLei : Option Rat
  oecdAction2InterpretiveNormsApply : Bool
  transposesAtadDirectives2016_1164And2017_952 : Bool
  needsReverseHybridEvidence : Bool
  needsCivEvidence : Bool
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def evalArt40s7Civ4Prong (roCiu wide div prot : Option Bool) : Option Bool :=
  match roCiu, wide, div, prot with
  | some false, _, _, _ | _, some false, _, _ | _, _, some false, _ | _, _, _, some false => some false
  | some true, some true, some true, some true => some true
  | _, _, _, _ => none

private def optPctInvalid (x : Option Rat) : Bool :=
  match x with
  | some p => decide (p < 0 ∨ p > 100)
  | none => false

private def combineAxisOpt (baseOpt atOpt : Option Rat) : Option Rat :=
  match baseOpt, atOpt with
  | some b, some a => some (b + a)
  | some b, none => if b ≥ 50 then some b else none
  | none, some a => if a ≥ 50 then some a else none
  | none, none => none

private def maxOptRat (a b : Option Rat) : Option Rat :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (RatUtil.maxRat x y)

/-- `Arts. 40^7(1)-(2), 40^9, 40^10`: Evaluates reverse-hybrid deemed Romanian CIT residency (verifying
    Romanian establishment, hybrid status, aggregate >=50% participation on like-for-like voting, capital,
    or profit axes including acting-together aggregation under `Art. 40^1 pt. 4^1(b)`, and foreign taxpayer
    treatment), the 4-prong Romanian collective investment vehicle carve-out under `Art. 40^7(2)`,
    standalone or combined mandatory OECD BEPS Action 2 (2015 Final Report, as amended) interpretive
    applicability for Arts. 40^6–40^8 under `Art. 40^9`, and EU ATAD I (`2016/1164`) & ATAD II
    (`2017/952`) transposition confirmation under `Art. 40^10`. -/
def evalArt40s7_9_10ReverseHybridAndAtadFramework (inp : Art40s7_9_10Facts) : Art40s7_9_10Result :=
  let oecdApplies := inp.referencedArticle != .otherTitleIIProvision
  let hasAnyEntityFact :=
    inp.establishedOrRegisteredInRomaniaOpt.isSome ||
    inp.isHybridEntityOpt.isSome ||
    inp.nonResidentAssociatedDirectIndirectPctOpt.isSome ||
    inp.actingTogetherAddedPct.isSome ||
    inp.nonResidentAssociatedCapitalPctOpt.isSome ||
    inp.actingTogetherCapitalAddedPctOpt.isSome ||
    inp.nonResidentAssociatedProfitPctOpt.isSome ||
    inp.investorJurisdictionTreatsAsTaxpayerOpt.isSome ||
    inp.entityTotalIncome.isSome ||
    inp.incomeAlreadyTaxedElsewhere.isSome ||
    inp.isCollectiveInvestmentUndertakingInRoOpt.isSome ||
    inp.civWidelyHeldOpt.isSome ||
    inp.civDiversifiedPortfolioOpt.isSome ||
    inp.civInvestorProtectionRegulatedOpt.isSome
  let isStandaloneReference :=
    inp.queryMode == some .oecdAndAtadReferenceOnlyArt40s9_10 ||
    (inp.queryMode == none && !hasAnyEntityFact)
  if isStandaloneReference then
    { status := .resolved
      effectiveAssociatedNonResidentPct := none
      civCarveOutApplies := none
      deemedRomanianTaxResident := none
      taxableIncomeInRomania := none
      estimatedRomanianCitLei := none
      oecdAction2InterpretiveNormsApply := oecdApplies
      transposesAtadDirectives2016_1164And2017_952 := true
      needsReverseHybridEvidence := false
      needsCivEvidence := false
      missingFacts := [] }
  else
    let effVotingOpt := combineAxisOpt inp.nonResidentAssociatedDirectIndirectPctOpt inp.actingTogetherAddedPct
    let effCapitalOpt := combineAxisOpt inp.nonResidentAssociatedCapitalPctOpt inp.actingTogetherCapitalAddedPctOpt
    let effProfitOpt := inp.nonResidentAssociatedProfitPctOpt
    let effMaxKnownOpt := maxOptRat (maxOptRat effVotingOpt effCapitalOpt) effProfitOpt
    let effMeets50Opt : Option Rat :=
      match effMaxKnownOpt with
      | some p => if p ≥ 50 then some p else none
      | none => none
    -- P1 (Item 6): Never certify < 50% (nonresident / 0 CIT) unless ALL THREE statutory axes
    -- (voting + acting-together, capital + acting-together, and profit entitlement) are bounded < 50%!
    let allAxesBoundedBelow50 : Bool :=
      match effVotingOpt, effCapitalOpt, effProfitOpt with
      | some v, some c, some p => decide (v < 50 ∧ c < 50 ∧ p < 50)
      | _, _, _ => false
    let effPctOpt : Option Rat :=
      match effMeets50Opt with
      | some p => some p
      | none => if allAxesBoundedBelow50 then effMaxKnownOpt else none
    let axisInvalid :=
      optPctInvalid inp.nonResidentAssociatedDirectIndirectPctOpt ||
      optPctInvalid inp.actingTogetherAddedPct ||
      optPctInvalid inp.nonResidentAssociatedCapitalPctOpt ||
      optPctInvalid inp.actingTogetherCapitalAddedPctOpt ||
      optPctInvalid inp.nonResidentAssociatedProfitPctOpt ||
      (match effVotingOpt with | some v => decide (v > 100) | none => false) ||
      (match effCapitalOpt with | some c => decide (c > 100) | none => false)
    let incomeInvalid :=
      (match inp.entityTotalIncome with | some t => decide (t < 0) | none => false) ||
      (match inp.incomeAlreadyTaxedElsewhere with | some a => decide (a < 0) | none => false) ||
      (match inp.entityTotalIncome, inp.incomeAlreadyTaxedElsewhere with
       | some t, some a => decide (a > t)
       | _, _ => false)
    if axisInvalid || incomeInvalid then
      { status := .invalidInput
        effectiveAssociatedNonResidentPct := none
        civCarveOutApplies := none
        deemedRomanianTaxResident := none
        taxableIncomeInRomania := none
        estimatedRomanianCitLei := none
        oecdAction2InterpretiveNormsApply := oecdApplies
        transposesAtadDirectives2016_1164And2017_952 := true
        needsReverseHybridEvidence := false
        needsCivEvidence := false
        missingFacts := [] }
    else
      let civOpt := evalArt40s7Civ4Prong
        inp.isCollectiveInvestmentUndertakingInRoOpt inp.civWidelyHeldOpt
        inp.civDiversifiedPortfolioOpt inp.civInvestorProtectionRegulatedOpt
      if inp.establishedOrRegisteredInRomaniaOpt == some false ||
         inp.isHybridEntityOpt == some false ||
         allAxesBoundedBelow50 ||
         inp.investorJurisdictionTreatsAsTaxpayerOpt == some false ||
         civOpt == some true then
        { status := .resolved
          effectiveAssociatedNonResidentPct := effPctOpt
          civCarveOutApplies := civOpt
          deemedRomanianTaxResident := some false
          taxableIncomeInRomania := some 0
          estimatedRomanianCitLei := some 0
          oecdAction2InterpretiveNormsApply := oecdApplies
          transposesAtadDirectives2016_1164And2017_952 := true
          needsReverseHybridEvidence := false
          needsCivEvidence := false
          missingFacts := [] }
      else
        match inp.establishedOrRegisteredInRomaniaOpt, inp.isHybridEntityOpt, effMeets50Opt,
              inp.investorJurisdictionTreatsAsTaxpayerOpt, civOpt with
        | some true, some true, some effPct, some true, some false =>
            match inp.entityTotalIncome, inp.incomeAlreadyTaxedElsewhere with
            | some 0, _ =>
                { status := .resolved
                  effectiveAssociatedNonResidentPct := some effPct
                  civCarveOutApplies := some false
                  deemedRomanianTaxResident := some true
                  taxableIncomeInRomania := some 0
                  estimatedRomanianCitLei := some 0
                  oecdAction2InterpretiveNormsApply := oecdApplies
                  transposesAtadDirectives2016_1164And2017_952 := true
                  needsReverseHybridEvidence := false
                  needsCivEvidence := false
                  missingFacts := [] }
            | some totInc, some alreadyTaxed =>
                let taxable := RatUtil.clampNonneg (totInc - alreadyTaxed)
                let cit := atadCitRate * taxable
                { status := .resolved
                  effectiveAssociatedNonResidentPct := some effPct
                  civCarveOutApplies := some false
                  deemedRomanianTaxResident := some true
                  taxableIncomeInRomania := some taxable
                  estimatedRomanianCitLei := some cit
                  oecdAction2InterpretiveNormsApply := oecdApplies
                  transposesAtadDirectives2016_1164And2017_952 := true
                  needsReverseHybridEvidence := false
                  needsCivEvidence := false
                  missingFacts := [] }
            | _, _ =>
                let mf :=
                  optMissing inp.entityTotalIncome (.inputFact "inp_entity_total_income_lei" []) ++
                  optMissing inp.incomeAlreadyTaxedElsewhere (.inputFact "inp_income_already_taxed_elsewhere_lei" [])
                { status := .needsEvidence
                  effectiveAssociatedNonResidentPct := some effPct
                  civCarveOutApplies := some false
                  deemedRomanianTaxResident := some true
                  taxableIncomeInRomania := none
                  estimatedRomanianCitLei := none
                  oecdAction2InterpretiveNormsApply := oecdApplies
                  transposesAtadDirectives2016_1164And2017_952 := true
                  needsReverseHybridEvidence := true
                  needsCivEvidence := false
                  missingFacts := mf }
        | some true, some true, some effPct, some true, none =>
            let mf :=
              optMissing inp.isCollectiveInvestmentUndertakingInRoOpt (.inputFact "inp_is_collective_investment_undertaking_in_ro_opt" []) ++
              optMissing inp.civWidelyHeldOpt (.inputFact "inp_civ_widely_held_opt" []) ++
              optMissing inp.civDiversifiedPortfolioOpt (.inputFact "inp_civ_diversified_portfolio_opt" []) ++
              optMissing inp.civInvestorProtectionRegulatedOpt (.inputFact "inp_civ_investor_protection_regulated_opt" [])
            { status := .needsEvidence
              effectiveAssociatedNonResidentPct := some effPct
              civCarveOutApplies := none
              deemedRomanianTaxResident := none
              taxableIncomeInRomania := none
              estimatedRomanianCitLei := none
              oecdAction2InterpretiveNormsApply := oecdApplies
              transposesAtadDirectives2016_1164And2017_952 := true
              needsReverseHybridEvidence := false
              needsCivEvidence := true
              missingFacts := mf }
        | _, _, _, _, _ =>
            let holdingMissing :=
              if effPctOpt.isNone then
                optMissing inp.nonResidentAssociatedDirectIndirectPctOpt (.inputFact "inp_non_resident_associated_direct_indirect_pct_opt_pct" []) ++
                optMissing inp.actingTogetherAddedPct (.inputFact "inp_acting_together_added_pct" []) ++
                optMissing inp.nonResidentAssociatedCapitalPctOpt (.inputFact "inp_non_resident_associated_capital_pct_opt_pct" []) ++
                optMissing inp.actingTogetherCapitalAddedPctOpt (.inputFact "inp_acting_together_capital_added_pct_opt_pct" []) ++
                optMissing inp.nonResidentAssociatedProfitPctOpt (.inputFact "inp_non_resident_associated_profit_pct_opt_pct" [])
              else []
            let mf :=
              optMissing inp.establishedOrRegisteredInRomaniaOpt (.inputFact "inp_established_or_registered_in_romania_opt" []) ++
              optMissing inp.isHybridEntityOpt (.inputFact "inp_is_hybrid_entity_opt" []) ++
              optMissing inp.investorJurisdictionTreatsAsTaxpayerOpt (.inputFact "inp_investor_jurisdiction_treats_as_taxpayer_opt" []) ++
              holdingMissing
            { status := .needsEvidence
              effectiveAssociatedNonResidentPct := effPctOpt
              civCarveOutApplies := civOpt
              deemedRomanianTaxResident := none
              taxableIncomeInRomania := none
              estimatedRomanianCitLei := none
              oecdAction2InterpretiveNormsApply := oecdApplies
              transposesAtadDirectives2016_1164And2017_952 := true
              needsReverseHybridEvidence := true
              needsCivEvidence := false
              missingFacts := mf }

/-!
## 10. Universal Lean Invariant Proofs
-/

/-- Universal `Art. 40^1` invariant: resolved exceeding borrowing costs are always nonnegative. -/
theorem art40s1_ebc_nonneg (inp : Art40s1Facts) (ebc : Rat)
    (h : (evalArt40s1AtadDefinitions inp).exceedingBorrowingCosts = some ebc) :
    0 ≤ ebc := by
  unfold evalArt40s1AtadDefinitions at h
  dsimp only at h
  split at h
  · contradiction
  · generalize hLink : (match inp.partyLink with
      | .unrelatedNonStructured => _
      | .associatedEnterprise => _
      | .headOfficeAndPermanentEstablishmentOrTwoPes => true
      | .structuredArrangement => true) = inLink at h
    cases hPat : inp.hybridPattern <;> rw [hPat] at h <;> dsimp only at h
    · injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
    · cases inLink <;> simp at h
      · subst h; exact RatUtil.clampNonneg_nonneg _
      · split at h
        · injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
        · cases hInc : inp.payeeIncludesWithin12MonthsOrReasonableArmLength with
          | none => rw [hInc] at h; injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
          | some b =>
              rw [hInc] at h
              cases b with
              | true => injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
              | false =>
                  dsimp only at h
                  split at h <;> (injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _)
    · injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
    · injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
    · injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _
    · cases inLink <;> simp at h
      · subst h; exact RatUtil.clampNonneg_nonneg _
      · cases hOff : inp.payerAllowsOffsetAgainstNonDualInclusion <;>
        (rw [hOff] at h; injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _)
    · cases inLink <;> simp at h
      · subst h; exact RatUtil.clampNonneg_nonneg _
      · cases hOff : inp.payerAllowsOffsetAgainstNonDualInclusion <;>
        (rw [hOff] at h; injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _)
    · cases inLink <;> simp at h
      · subst h; exact RatUtil.clampNonneg_nonneg _
      · cases hOff : inp.payerAllowsOffsetAgainstNonDualInclusion <;>
        (rw [hOff] at h; injection h with heq; subst heq; exact RatUtil.clampNonneg_nonneg _)

/-- Universal `Art. 40^2(5),(8),(9)` invariant: an independent entity with valid non-negative inputs
    deducts pre-2018 Art. 27 carryforwards in full, carries forward 0, and is NOT subject to Art. 40^2(8)
    asset borrowing-cost exclusion. -/
theorem art40s2_independent_pre2018_full_deduction (inp : Art40s2Facts)
    (hInd : inp.isIndependentEntityArt40s2_5 = true)
    (hRes : (evalArt40s2BorrowingLimitsAndCarryforward inp).status = .resolved) :
    (evalArt40s2BorrowingLimitsAndCarryforward inp).pre2018IndependentFullDeduction =
      some (inp.pre2018Art27CarryforwardAffiliated + inp.pre2018Art27CarryforwardOther) ∧
    (evalArt40s2BorrowingLimitsAndCarryforward inp).closingCarryforwardTotal = some 0 ∧
    (evalArt40s2BorrowingLimitsAndCarryforward inp).borrowingCostsExcludedFromAssetValue = some false := by
  generalize hEq : evalArt40s2BorrowingLimitsAndCarryforward inp = res at hRes ⊢
  unfold evalArt40s2BorrowingLimitsAndCarryforward at hEq
  rw [hInd] at hEq
  dsimp only [Bool.true_or, ↓reduceIte] at hEq
  by_cases h1 : (inp.currentAffiliatedNonAssetEbc < 0 || inp.currentOtherEbc < 0 ||
      inp.openingCarryforwardAffiliated < 0 || inp.openingCarryforwardOther < 0 ||
      inp.pre2018Art27CarryforwardAffiliated < 0 || inp.pre2018Art27CarryforwardOther < 0 ||
      inp.infraBorrowingCosts < 0 || inp.infraInterestIncome < 0 ||
      inp.reorganizationTransferredAssets < 0 || inp.reorganizationRetainedAssets < 0 ||
      inp.assetRawFiscalValue < 0 || inp.capitalizedBorrowingCostsInAsset < 0 ||
      inp.capitalizedBorrowingCostsInAsset > inp.assetRawFiscalValue) = true
  · simp only [h1, ↓reduceIte] at hEq; subst hEq; simp [mkArt40s2Failure] at hRes
  · simp only [h1, ↓reduceIte] at hEq
    by_cases h2 : (match inp.reorganizationKind with
      | .none => false
      | .mergerOrDivisionCeasingExistence => decide (inp.reorganizationTransferredAssets ≤ 0) || decide (inp.reorganizationRetainedAssets > 0)
      | .partialSpinOffRetainingExistence => decide (inp.reorganizationTransferredAssets ≤ 0) || decide (inp.reorganizationRetainedAssets ≤ 0)) = true
    · simp only [h2, ↓reduceIte] at hEq; subst hEq; simp [mkArt40s2Failure] at hRes
    · simp only [h2] at hEq
      cases h3 : (if (!decide (inp.infraBorrowingCosts > 0 ∨ inp.infraInterestIncome > 0)) = true then some false
        else match inp.infraOperatorRegisteredInEu, inp.infraCostsAssetsRevenuesInEu with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none) with
      | none => rw [h3] at hEq; subst hEq; simp [mkArt40s2Failure] at hRes
      | some infraQ =>
          rw [h3] at hEq
          subst hEq
          exact ⟨rfl, rfl, rfl⟩

/-- Universal `Art. 40^3(9)` invariant: an inbound EU Member State transfer with non-negative
    values resolves to the transferring Member State's exit-tax value when it reflects market value,
    and to market value when it does not. -/
theorem art40s3_inbound_member_state_basis (inp : Art40s3Facts) (msVal : Rat) (reflects : Bool)
    (hRoute : inp.route = .inboundFromEuMemberState)
    (hNonNeg : !(inp.marketValue < 0 || inp.fiscalValue < 0 || inp.priorSameNatureExitLossAvailable < 0 ||
                 inp.offsettableCpfArt167AtFiling < 0 || inp.otherBudgetArrearsExclExitTax < 0 ||
                 (match inp.instalmentPrincipalAlreadyPaidOpt with | some p => decide (p < 0) | none => false)))
    (hMs : inp.transferringMemberStateExitValueOpt = some msVal)
    (hMsGe : ¬(msVal < 0))
    (hRef : inp.memberStateValueReflectsMarketValueOpt = some reflects) :
    (art40s3Outcome inp).inboundRomanianFiscalValue =
      some (if reflects then msVal else inp.marketValue) := by
  unfold art40s3Outcome
  have hFalse : (inp.marketValue < 0 || inp.fiscalValue < 0 || inp.priorSameNatureExitLossAvailable < 0 ||
                 inp.offsettableCpfArt167AtFiling < 0 || inp.otherBudgetArrearsExclExitTax < 0 ||
                 (match inp.instalmentPrincipalAlreadyPaidOpt with | some p => decide (p < 0) | none => false)) = false := by
    cases h : (inp.marketValue < 0 || inp.fiscalValue < 0 || inp.priorSameNatureExitLossAvailable < 0 ||
               inp.offsettableCpfArt167AtFiling < 0 || inp.otherBudgetArrearsExclExitTax < 0 ||
               (match inp.instalmentPrincipalAlreadyPaidOpt with | some p => decide (p < 0) | none => false)) <;> simp_all
  simp [hFalse, hRoute, hMs, hRef, hMsGe]

/-- Universal `Art. 40^4(1),(3)` invariant: when valid commercial reasons are established (`some true`)
    with non-contradictory non-negative subtotals, GAAR never disregards the arrangement and preserves
    reported CIT with zero adjustment. -/
theorem art40s4_commercial_reasons_preserve_reported_cit (inp : Art40s4Facts)
    (hValidSub : !(inp.reportedCitDue < 0 || inp.reconstructedTotalRevenue < 0 || inp.reconstructedTotalExpense < 0 ||
                   inp.reconstructedNonTaxableRevenue < 0 || inp.reconstructedNonDeductibleExpense < 0 ||
                   inp.reconstructedLegalDeductions < 0 || inp.priorFiscalLossAvailableArt31 < 0 ||
                   inp.allowableCitCredits < 0 ||
                   inp.reconstructedNonTaxableRevenue > inp.reconstructedTotalRevenue ||
                   inp.reconstructedNonDeductibleExpense > inp.reconstructedTotalExpense))
    (hValid : inp.validCommercialReasonsOpt = some true) :
    (evalArt40s4GaarDisregardAndRecomputation inp).arrangementDisregarded = some false ∧
    (evalArt40s4GaarDisregardAndRecomputation inp).finalCitDue = some inp.reportedCitDue ∧
    (evalArt40s4GaarDisregardAndRecomputation inp).additionalCitAdjustment = some 0 := by
  unfold evalArt40s4GaarDisregardAndRecomputation
  have hFalse : (inp.reportedCitDue < 0 || inp.reconstructedTotalRevenue < 0 || inp.reconstructedTotalExpense < 0 ||
                 inp.reconstructedNonTaxableRevenue < 0 || inp.reconstructedNonDeductibleExpense < 0 ||
                 inp.reconstructedLegalDeductions < 0 || inp.priorFiscalLossAvailableArt31 < 0 ||
                 inp.allowableCitCredits < 0 ||
                 inp.reconstructedNonTaxableRevenue > inp.reconstructedTotalRevenue ||
                 inp.reconstructedNonDeductibleExpense > inp.reconstructedTotalExpense) = false := by
    cases h : (inp.reportedCitDue < 0 || inp.reconstructedTotalRevenue < 0 || inp.reconstructedTotalExpense < 0 ||
               inp.reconstructedNonTaxableRevenue < 0 || inp.reconstructedNonDeductibleExpense < 0 ||
               inp.reconstructedLegalDeductions < 0 || inp.priorFiscalLossAvailableArt31 < 0 ||
               inp.allowableCitCredits < 0 ||
               inp.reconstructedNonTaxableRevenue > inp.reconstructedTotalRevenue ||
               inp.reconstructedNonDeductibleExpense > inp.reconstructedTotalExpense) <;> simp_all
  simp [hFalse, hValid]

private theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h1 : 0 ≤ c - b := by grind
  have h2 : 0 ≤ a * (c - b) := Rat.mul_nonneg ha h1
  have h3 : a * (c - b) = a * c - a * b := by grind
  grind

/-- Universal `Art. 40^5(1),(3)` attribution invariant: for any foreign subsidiary, any certified
    current-period CFC passive income inclusion is bounded above by the taxpayer's own maximum
    direct+indirect participation share applied to total undistributed listed passive income. -/
theorem art40s5_attribution_bounded_by_own_share (inp : Art40s5Facts) (incl : Rat)
    (hSub : inp.subjectKind = .foreignSubsidiary)
    (hIncl : (evalArt40s5CfcControlPeriodAndRelief inp).includedPassiveBaseCurrentPeriod = some incl) :
    incl ≤ (inp.undistributedInterestFinAssets + inp.undistributedRoyaltiesIp +
            inp.undistributedDividendsDisposal + inp.undistributedFinancialLeasing +
            inp.undistributedInsuranceBankingFin + inp.undistributedLowValueAddInvoicing) *
           (RatUtil.maxRat (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                       (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
                 (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct) / 100) := by
  unfold evalArt40s5CfcControlPeriodAndRelief at hIncl
  dsimp only at hIncl
  split at hIncl
  · simp [mkArt40s5Invalid] at hIncl
  · rename_i hNotInv
    have hUndistNonNeg : 0 ≤ inp.undistributedInterestFinAssets + inp.undistributedRoyaltiesIp +
        inp.undistributedDividendsDisposal + inp.undistributedFinancialLeasing +
        inp.undistributedInsuranceBankingFin + inp.undistributedLowValueAddInvoicing := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hNotInv
      grind
    have hOwnNonNeg : 0 ≤ RatUtil.maxRat (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                                     (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
                               (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hNotInv
      have h1 : 0 ≤ inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct := by grind
      have h2 := RatUtil.le_maxRat_left (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                              (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct)
      have h3 := RatUtil.le_maxRat_left (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                                    (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
                              (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct)
      grind
    have hShareLeOwn : inp.taxpayerAttributionSharePct ≤
        RatUtil.maxRat (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                   (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
             (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct) := by
      simp only [hSub, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hNotInv
      grind
    have hZeroBound : 0 ≤ (inp.undistributedInterestFinAssets + inp.undistributedRoyaltiesIp +
        inp.undistributedDividendsDisposal + inp.undistributedFinancialLeasing +
        inp.undistributedInsuranceBankingFin + inp.undistributedLowValueAddInvoicing) *
        (RatUtil.maxRat (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                    (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
              (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct) / 100) := by
      apply Rat.mul_nonneg hUndistNonNeg
      have hDiv : (0 : Rat) ≤ RatUtil.maxRat (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                                         (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
                                   (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct) / 100 := by
        grind
      exact hDiv
    have hShareBound : (inp.undistributedInterestFinAssets + inp.undistributedRoyaltiesIp +
        inp.undistributedDividendsDisposal + inp.undistributedFinancialLeasing +
        inp.undistributedInsuranceBankingFin + inp.undistributedLowValueAddInvoicing) *
        (inp.taxpayerAttributionSharePct / 100) ≤
        (inp.undistributedInterestFinAssets + inp.undistributedRoyaltiesIp +
        inp.undistributedDividendsDisposal + inp.undistributedFinancialLeasing +
        inp.undistributedInsuranceBankingFin + inp.undistributedLowValueAddInvoicing) *
        (RatUtil.maxRat (RatUtil.maxRat (inp.taxpayerDirectVotingPct + inp.taxpayerIndirectVotingPct)
                    (inp.taxpayerDirectCapitalPct + inp.taxpayerIndirectCapitalPct))
              (inp.taxpayerDirectProfitPct + inp.taxpayerIndirectProfitPct) / 100) := by
      apply rat_mul_le_mul_of_nonneg_left hUndistNonNeg
      grind
    simp only [hSub] at hIncl
    split at hIncl
    · injection hIncl with hEq; subst hEq; exact hZeroBound
    · split at hIncl
      · injection hIncl with hEq; subst hEq; exact hZeroBound
      · split at hIncl
        · contradiction
        · injection hIncl with hEq; subst hEq; exact hZeroBound
        · split at hIncl
          · injection hIncl with hEq; subst hEq; exact hShareBound
          · split at hIncl <;> (injection hIncl with hEq; subst hEq; exact hShareBound)

/-- Universal `Art. 40^6(1)(c)` conservation, current-denial bound, AND release-bound invariant
    across BOTH branches (`otherJurisdictionDeductsOpt = some true` AND `some false`) from
    3 February 2020 onward (OG 6/2020):
    1. `disallowedDeductionCurrent ≤ amount` (prior carryforward is NEVER misreported as current-period denial);
    2. `allowedDeductionCurrent + carryforwardForFutureDualInclusion = priorUnabsorbedDoubleDeduction + amount`;
    3. `allowedDeductionCurrent ≤ (if otherDed then 0 else amount) + currentDualInclusionIncome`
       (prior denied deductions can NEVER be released beyond `currentDualInclusionIncome`!). -/
theorem art40s6_double_deduction_conservation (inp : Art40s6Facts) (otherDed : Bool)
    (hBr : inp.branch = .doubleDeduction_40s6_1)
    (hPat : inp.hybridPattern = .doubleDeduction_11e_ii)
    (hDate : ¬(inp.paymentDate.serial < ymd 2020 2 3))
    (hOther : inp.otherJurisdictionDeductsOpt = some otherDed)
    (hValid : !(!isAtadDateValid inp.paymentDate || inp.amount < 0 || inp.priorUnabsorbedDoubleDeduction < 0 ||
                inp.currentDualInclusionIncome < 0 || inp.claimedWithholdingRelief < 0 ||
                inp.netTaxableIncomeFromPayment < 0)) :
    ∃ dis all cf,
      (evalArt40s6HybridMismatchesExtended inp).disallowedDeductionCurrent = some dis ∧
      (evalArt40s6HybridMismatchesExtended inp).allowedDeductionCurrent = some all ∧
      (evalArt40s6HybridMismatchesExtended inp).carryforwardForFutureDualInclusion = some cf ∧
      dis ≤ inp.amount ∧
      all + cf = inp.priorUnabsorbedDoubleDeduction + inp.amount ∧
      all ≤ (if otherDed then 0 else inp.amount) + inp.currentDualInclusionIncome := by
  unfold evalArt40s6HybridMismatchesExtended
  have hFalse : (!isAtadDateValid inp.paymentDate || inp.amount < 0 || inp.priorUnabsorbedDoubleDeduction < 0 ||
                 inp.currentDualInclusionIncome < 0 || inp.claimedWithholdingRelief < 0 ||
                 inp.netTaxableIncomeFromPayment < 0) = false := by
    cases h : (!isAtadDateValid inp.paymentDate || inp.amount < 0 || inp.priorUnabsorbedDoubleDeduction < 0 ||
               inp.currentDualInclusionIncome < 0 || inp.claimedWithholdingRelief < 0 ||
               inp.netTaxableIncomeFromPayment < 0) <;> simp_all
  have hAmtGe : 0 ≤ inp.amount := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hFalse
    grind
  have hDualGe : 0 ≤ inp.currentDualInclusionIncome := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hFalse
    grind
  cases otherDed with
  | false =>
      simp only [hFalse, hDate, hBr, hPat, hOther, Bool.false_eq_true, ↓reduceIte,
                 bne_self_eq_false]
      refine ⟨_, _, _, rfl, rfl, rfl, hAmtGe, ?_, ?_⟩
      · grind
      · have hle := RatUtil.minRat_le_right inp.priorUnabsorbedDoubleDeduction inp.currentDualInclusionIncome
        grind
  | true =>
      simp only [hFalse, hDate, hBr, hPat, hOther, Bool.false_eq_true, ↓reduceIte,
                 bne_self_eq_false]
      refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · have hMinGe : 0 ≤ RatUtil.minRat inp.amount inp.currentDualInclusionIncome :=
          RatUtil.minRat_nonneg hAmtGe hDualGe
        grind
      · grind
      · have hRem := RatUtil.minRat_le_right inp.priorUnabsorbedDoubleDeduction
          (inp.currentDualInclusionIncome - RatUtil.minRat inp.amount inp.currentDualInclusionIncome)
        grind

/-- Universal `Art. 40^6(5)` sunset invariant: after 31 December 2022, banking loss-absorbing
    exclusion `Art. 40^6(4)(b)` is NEVER applied. -/
theorem art40s6_banking_exclusion_sunset_after_2022 (pat : AtadHybridPattern) (payDay : Day)
    (intAssoc p1 p2 p3 p4 : Option Bool)
    (hAfter : ymd 2022 12 31 < payDay) :
    evalBanking4bEligibility pat payDay intAssoc p1 p2 p3 p4 = some false := by
  unfold evalBanking4bEligibility
  simp [hAfter]

/-- Universal `Art. 40^6(4)(b)` operative-window invariant: prior to 3 February 2020 (OG 6/2020
    commencement of `Art. 40^6`), banking loss-absorbing exclusion `Art. 40^6(4)(b)` is NEVER applied. -/
theorem art40s6_banking_exclusion_pre2020_inapplicable (pat : AtadHybridPattern) (payDay : Day)
    (intAssoc p1 p2 p3 p4 : Option Bool)
    (hBefore : payDay < ymd 2020 2 3) :
    evalBanking4bEligibility pat payDay intAssoc p1 p2 p3 p4 = some false := by
  unfold evalBanking4bEligibility
  simp [hBefore]

/-- Universal `Art. 40^7(2)` CIV carve-out invariant: a qualifying 4-prong Romanian collective
    investment vehicle (when not in standalone reference-only mode) is NEVER deemed Romanian tax
    resident under `Art. 40^7(1)`. -/
theorem art40s7_civ_exempts_reverse_hybrid (inp : Art40s7_9_10Facts)
    (hNotRef : inp.queryMode ≠ some .oecdAndAtadReferenceOnlyArt40s9_10)
    (hAxisValid : !(optPctInvalid inp.nonResidentAssociatedDirectIndirectPctOpt ||
                    optPctInvalid inp.actingTogetherAddedPct ||
                    optPctInvalid inp.nonResidentAssociatedCapitalPctOpt ||
                    optPctInvalid inp.actingTogetherCapitalAddedPctOpt ||
                    optPctInvalid inp.nonResidentAssociatedProfitPctOpt ||
                    (match combineAxisOpt inp.nonResidentAssociatedDirectIndirectPctOpt inp.actingTogetherAddedPct with
                     | some v => decide (v > 100) | none => false) ||
                    (match combineAxisOpt inp.nonResidentAssociatedCapitalPctOpt inp.actingTogetherCapitalAddedPctOpt with
                     | some c => decide (c > 100) | none => false)))
    (hIncValid : !((match inp.entityTotalIncome with | some t => decide (t < 0) | none => false) ||
                   (match inp.incomeAlreadyTaxedElsewhere with | some a => decide (a < 0) | none => false) ||
                   (match inp.entityTotalIncome, inp.incomeAlreadyTaxedElsewhere with
                    | some t, some a => decide (a > t) | _, _ => false)))
    (hCiu : inp.isCollectiveInvestmentUndertakingInRoOpt = some true)
    (hWide : inp.civWidelyHeldOpt = some true)
    (hDiv : inp.civDiversifiedPortfolioOpt = some true)
    (hProt : inp.civInvestorProtectionRegulatedOpt = some true) :
    (evalArt40s7_9_10ReverseHybridAndAtadFramework inp).deemedRomanianTaxResident = some false ∧
    (evalArt40s7_9_10ReverseHybridAndAtadFramework inp).taxableIncomeInRomania = some 0 := by
  unfold evalArt40s7_9_10ReverseHybridAndAtadFramework
  have hModeFalse : (inp.queryMode == some .oecdAndAtadReferenceOnlyArt40s9_10) = false := by
    cases h : (inp.queryMode == some .oecdAndAtadReferenceOnlyArt40s9_10)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hNotRef
  have hAxFalse : (optPctInvalid inp.nonResidentAssociatedDirectIndirectPctOpt ||
                   optPctInvalid inp.actingTogetherAddedPct ||
                   optPctInvalid inp.nonResidentAssociatedCapitalPctOpt ||
                   optPctInvalid inp.actingTogetherCapitalAddedPctOpt ||
                   optPctInvalid inp.nonResidentAssociatedProfitPctOpt ||
                   (match combineAxisOpt inp.nonResidentAssociatedDirectIndirectPctOpt inp.actingTogetherAddedPct with
                    | some v => decide (v > 100) | none => false) ||
                   (match combineAxisOpt inp.nonResidentAssociatedCapitalPctOpt inp.actingTogetherCapitalAddedPctOpt with
                    | some c => decide (c > 100) | none => false)) = false := by
    cases h : (optPctInvalid inp.nonResidentAssociatedDirectIndirectPctOpt ||
               optPctInvalid inp.actingTogetherAddedPct ||
               optPctInvalid inp.nonResidentAssociatedCapitalPctOpt ||
               optPctInvalid inp.actingTogetherCapitalAddedPctOpt ||
               optPctInvalid inp.nonResidentAssociatedProfitPctOpt ||
               (match combineAxisOpt inp.nonResidentAssociatedDirectIndirectPctOpt inp.actingTogetherAddedPct with
                | some v => decide (v > 100) | none => false) ||
               (match combineAxisOpt inp.nonResidentAssociatedCapitalPctOpt inp.actingTogetherCapitalAddedPctOpt with
                | some c => decide (c > 100) | none => false)) <;> simp_all
  have hInFalse : ((match inp.entityTotalIncome with | some t => decide (t < 0) | none => false) ||
                   (match inp.incomeAlreadyTaxedElsewhere with | some a => decide (a < 0) | none => false) ||
                   (match inp.entityTotalIncome, inp.incomeAlreadyTaxedElsewhere with
                    | some t, some a => decide (a > t) | _, _ => false)) = false := by
    cases h : ((match inp.entityTotalIncome with | some t => decide (t < 0) | none => false) ||
               (match inp.incomeAlreadyTaxedElsewhere with | some a => decide (a < 0) | none => false) ||
               (match inp.entityTotalIncome, inp.incomeAlreadyTaxedElsewhere with
                | some t, some a => decide (a > t) | _, _ => false)) <;> simp_all
  dsimp only
  simp [hModeFalse, hCiu, hAxFalse, hInFalse, evalArt40s7Civ4Prong, hWide, hDiv, hProt]

/-!
## 11. Kernel Regression Suites (`decide +kernel`)
-/

/-- Kernel regressions for `Art. 40^1` definitions (25% vs 50%, acting-together, financial trader carve-out, missing evidence). -/
theorem art40s1_kernel_checks :
    -- 1. General 25% associated enterprise + EBC = 200k
    (let r := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 500000, interestAndEquivalentIncome := 300000,
        associationScope := .generalChapter_25pct,
        directAndIndirectVotingPct := 25, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .none, partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := none,
        regulatedMarketFinancialTraderIncludesAllReceipts := none,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      r.status = .resolved ∧ r.exceedingBorrowingCosts = some 200000 ∧
      r.applicableAssociationThresholdPct = 25 ∧ r.isAssociatedEnterprise = true) ∧
    -- 2. Hybrid 50% threshold with acting-together aggregation (30% + 25% = 55% >= 50%)
    (let r := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 100000, interestAndEquivalentIncome := 0,
        associationScope := .hybridRule_50pct,
        directAndIndirectVotingPct := 30, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 25, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .insurer_b, hybridPattern := .deductionWithoutInclusionPaymentToHybridEntity_11a_ii,
        partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := none,
        regulatedMarketFinancialTraderIncludesAllReceipts := none,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      r.status = .resolved ∧ r.applicableAssociationThresholdPct = 50 ∧
      r.isAssociatedEnterprise = true ∧ r.isFinancialUndertaking = true ∧
      r.qualifiesAsHybridMismatch = some true) ∧
    -- 3. Regulated-market financial-trader carve-out under Art. 40^1(11)(b)
    (let r := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 50000, interestAndEquivalentIncome := 0,
        associationScope := .hybridRule_50pct,
        directAndIndirectVotingPct := 60, directAndIndirectCapitalPct := 60, directAndIndirectProfitPct := 60,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := true, significantManagementInfluence := true,
        financialUndertakingKind := .creditOrInvestmentOrFundManager_a,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i, partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := some false,
        regulatedMarketFinancialTraderIncludesAllReceipts := some true,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      r.status = .resolved ∧ r.qualifiesAsHybridMismatch = some false ∧
      r.regulatedMarketTraderCarveOutApplied = true) ∧
    -- 4. Missing 12-month inclusion evidence returns needsEvidence (never false No)
    (let r := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 50000, interestAndEquivalentIncome := 0,
        associationScope := .hybridRule_50pct,
        directAndIndirectVotingPct := 60, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := none,
        regulatedMarketFinancialTraderIncludesAllReceipts := some false,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      r.status = .needsEvidence ∧ r.qualifiesAsHybridMismatch = none ∧ r.needsPayeeInclusionEvidence = true) := by
  decide +kernel

/-- Kernel regressions for `Art. 40^2` (EU infra expense+income exclusion, spin-off split, Art. 40^2(8) asset value, Art. 40^2(9) pre-2018). -/
theorem art40s2_kernel_checks :
    -- 1. Independent entity: full deduction of pre-2018 Art. 27 carryforward, no Art. 40^2(8) asset exclusion
    (let r := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := true, financialSubcapExemption := .none,
        accountingRevenue := 5000000, accountingExpense := 4000000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 200000,
        currentAffiliatedNonAssetEbc := 0, currentOtherEbc := 800000,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 100000,
        pre2018Art27CarryforwardAffiliated := 0, pre2018Art27CarryforwardOther := 300000,
        bnrRateEndOfPeriodOpt := none, affiliatedShelteredInCapOpt := none,
        infraBorrowingCosts := 0, infraInterestIncome := 0, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := none, infraCostsAssetsRevenuesInEu := none,
        reorganizationKind := .none, reorganizationTransferredAssets := 0, reorganizationRetainedAssets := 0,
        assetRawFiscalValue := 2000000, capitalizedBorrowingCostsInAsset := 150000,
        assetAcquiredOrProducedAfterJan1_2018Opt := some true };
      r.status = .resolved ∧ r.pre2018IndependentFullDeduction = some 300000 ∧
      r.totalDeductible = some 1200000 ∧ r.adjustedAssetFiscalValueArt40s2_8 = some 2000000 ∧
      r.borrowingCostsExcludedFromAssetValue = some false) ∧
    -- 2. Non-independent entity with EUR 500k cap, 30% EBITDA, EU infra exclusion (expense & income),
    --    partial spin-off 40%/60% carryforward split, and Art. 40^2(8) post-2018 asset value reduction
    (let r := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := false, financialSubcapExemption := .none,
        accountingRevenue := 20100000, accountingExpense := 10500000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 0,
        currentAffiliatedNonAssetEbc := 4000000, currentOtherEbc := 0,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 0,
        pre2018Art27CarryforwardAffiliated := 1000000, pre2018Art27CarryforwardOther := 0,
        bnrRateEndOfPeriodOpt := some 5, affiliatedShelteredInCapOpt := none,
        infraBorrowingCosts := 500000, infraInterestIncome := 100000, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := some true, infraCostsAssetsRevenuesInEu := some true,
        reorganizationKind := .partialSpinOffRetainingExistence,
        reorganizationTransferredAssets := 4000000, reorganizationRetainedAssets := 6000000,
        assetRawFiscalValue := 2000000, capitalizedBorrowingCostsInAsset := 150000,
        assetAcquiredOrProducedAfterJan1_2018Opt := some true };
      r.status = .resolved ∧ r.euInfraExcludedEbc = some 400000 ∧
      r.taxEbitda = some 14000000 ∧ r.safeHarborDeductible = some 2500000 ∧
      r.ebitda30PctDeductible = some 2500000 ∧ r.totalDeductible = some 5400000 ∧
      r.closingCarryforwardTotal = some 0 ∧ r.adjustedAssetFiscalValueArt40s2_8 = some 1850000 ∧
      r.borrowingCostsExcludedFromAssetValue = some true) ∧
    -- 3. Non-positive EBITDA with partial spin-off (40% transferred / 60% retained) of 2.5M carryforward
    (let r := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := false, financialSubcapExemption := .none,
        accountingRevenue := 1000000, accountingExpense := 6000000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 0,
        currentAffiliatedNonAssetEbc := 5000000, currentOtherEbc := 0,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 0,
        pre2018Art27CarryforwardAffiliated := 0, pre2018Art27CarryforwardOther := 0,
        bnrRateEndOfPeriodOpt := some 5, affiliatedShelteredInCapOpt := none,
        infraBorrowingCosts := 0, infraInterestIncome := 0, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := none, infraCostsAssetsRevenuesInEu := none,
        reorganizationKind := .partialSpinOffRetainingExistence,
        reorganizationTransferredAssets := 4000000, reorganizationRetainedAssets := 6000000,
        assetRawFiscalValue := 1000000, capitalizedBorrowingCostsInAsset := 0,
        assetAcquiredOrProducedAfterJan1_2018Opt := none };
      r.status = .resolved ∧ r.safeHarborDeductible = some 2500000 ∧
      r.ebitda30PctDeductible = some 0 ∧ r.closingCarryforwardTotal = some 2500000 ∧
      r.reorganizationTransferredCarryforward = some 1000000 ∧ r.reorganizationRetainedCarryforward = some 1500000) := by
  decide +kernel

/-- Kernel regressions for `Art. 40^3` (Art. 42^10 waiver, EEA retransfer carve-out, inbound EU basis, Dec 21 pullback). -/
theorem art40s3_kernel_checks :
    -- 1. Outbound to EU with >20k exit tax, waived guarantee via Art. 42^10 CIT fiscal group, and eligible EEA retransfer
    (let r := art40s3Outcome {
        route := .outboundHeadOfficeToForeignPermanentEstablishment, losesRomanianTaxRight := true,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 2000000, fiscalValue := 1000000,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .none,
        establishedReturnMonthsOpt := none, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 1,
        destinationClass := .euMemberState, destEeaHasMutualAssistanceWithRoOrEu := none,
        destEeaEquivalentToDirective2010_24 := none, electFiveYearInstalments := true,
        inBankruptcyOrLiquidation := false, offsettableCpfArt167AtFiling := 10000,
        oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := true, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 100, liquidOrBankLetterGuarantee := true,
        qualifyingInsuranceGuarantee := false,
        assetsOrPermanentEstablishmentBusinessDisposed := false, retransferHappened := true,
        retransferTargetClass := .eeaNonEuState,
        retransferEeaHasMutualAssistanceWithRoOrEu := some true,
        retransferEeaEquivalentToDirective2010_24 := some true,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 30,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := none,
        transferringMemberStateExitValueOpt := none, memberStateValueReflectsMarketValueOpt := none };
      r.status = .resolved ∧ r.exitTaxDue = some 160000 ∧ r.cpfArt167Offset = some 10000 ∧
      r.instalment5YrGranted = some true ∧ r.annualInstalmentAmount = some 30000 ∧
      r.guaranteeRequiredArt40s3_4_1 = some false ∧ r.guaranteeWaivedArt42_10 = true ∧
      r.cpfArt197DailyRate = some (15 / 100000) ∧ r.cpfArt197EstimatedInterest = some 2250 ∧
      r.instalmentValidityLost = some false ∧ r.eeaRetransferCarveOutApplied = true ∧
      r.nominalDeclarationDueDate = some (ymd 2026 4 25) ∧ r.adjustedDeclarationDueDate = some (ymd 2026 4 27)) ∧
    -- 2. Inbound EU Member State transfer: adopt MS exit value when it reflects market value
    (let r := art40s3Outcome {
        route := .inboundFromEuMemberState, losesRomanianTaxRight := false,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 500000, fiscalValue := 0,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .none,
        establishedReturnMonthsOpt := none, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 1,
        destinationClass := .euMemberState, destEeaHasMutualAssistanceWithRoOrEu := none,
        destEeaEquivalentToDirective2010_24 := none, electFiveYearInstalments := false,
        inBankruptcyOrLiquidation := false, offsettableCpfArt167AtFiling := 0,
        oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := false, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 0, liquidOrBankLetterGuarantee := false,
        qualifyingInsuranceGuarantee := false,
        assetsOrPermanentEstablishmentBusinessDisposed := false, retransferHappened := false,
        retransferTargetClass := .euMemberState,
        retransferEeaHasMutualAssistanceWithRoOrEu := none,
        retransferEeaEquivalentToDirective2010_24 := none,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 0,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := none,
        transferringMemberStateExitValueOpt := some 480000,
        memberStateValueReflectsMarketValueOpt := some true };
      r.status = .resolved ∧ r.inboundRomanianFiscalValue = some 480000 ∧ r.exitTaxDue = none) ∧
    -- 3. Temporary <=12m collateral asset transfer exempt under Art. 40^3(11) with NO exit-tax filing date
    (let r := art40s3Outcome {
        route := .outboundHeadOfficeToForeignPermanentEstablishment, losesRomanianTaxRight := true,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 1000000, fiscalValue := 400000,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .postedAsCollateral,
        establishedReturnMonthsOpt := some 12, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 2,
        destinationClass := .nonEeaThirdCountry, destEeaHasMutualAssistanceWithRoOrEu := none,
        destEeaEquivalentToDirective2010_24 := none, electFiveYearInstalments := false,
        inBankruptcyOrLiquidation := false, offsettableCpfArt167AtFiling := 0,
        oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := false, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 0, liquidOrBankLetterGuarantee := false,
        qualifyingInsuranceGuarantee := false,
        assetsOrPermanentEstablishmentBusinessDisposed := false, retransferHappened := false,
        retransferTargetClass := .euMemberState,
        retransferEeaHasMutualAssistanceWithRoOrEu := none,
        retransferEeaEquivalentToDirective2010_24 := none,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 0,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := none,
        transferringMemberStateExitValueOpt := none, memberStateValueReflectsMarketValueOpt := none };
      r.status = .resolved ∧ r.taxableExitEvent = some false ∧ r.temporaryExemptionApplied = true ∧
      r.exitTaxDue = some 0 ∧ r.nominalDeclarationDueDate = none ∧ r.adjustedDeclarationDueDate = none) := by
  decide +kernel

/-- Kernel regressions for `Art. 40^4` GAAR recomputation & `Art. 40^5` CFC period/credit decoupling/PE loss. -/
theorem art40s4_art40s5_kernel_checks :
    -- 1. Art. 40^4(3): disregarded arrangement recomputes Title II CIT with 70% Art. 31 loss cap
    (let r := evalArt40s4GaarDisregardAndRecomputation {
        taxAdvantageMainPurposeOpt := some true, defeatsStatutoryPurposeOpt := some true,
        validCommercialReasonsOpt := some false, reportedCitDue := 10000,
        reconstructedTotalRevenue := 1000000, reconstructedTotalExpense := 600000,
        reconstructedNonTaxableRevenue := 0, reconstructedNonDeductibleExpense := 100000,
        reconstructedLegalDeductions := 0, priorFiscalLossAvailableArt31 := 400000,
        allowableCitCredits := 4000 };
      r.status = .resolved ∧ r.arrangementDisregarded = some true ∧
      r.art31LossRecovered = some 350000 ∧ r.reconstructedTaxableProfit = some 150000 ∧
      r.finalCitDue = some 20000 ∧ r.additionalCitAdjustment = some 10000) ∧
    -- 2. Art. 40^5(1),(3),(7),(11): CFC inclusion certified even when Art. 39 credit proof is missing!
    (let r := evalArt40s5CfcControlPeriodAndRelief {
        subjectKind := .foreignSubsidiary,
        taxpayerDirectVotingPct := 30, taxpayerIndirectVotingPct := 10, associatedVotingPct := 20,
        taxpayerDirectCapitalPct := 40, taxpayerIndirectCapitalPct := 0, associatedCapitalPct := 0,
        taxpayerDirectProfitPct := 40, taxpayerIndirectProfitPct := 0, associatedProfitPct := 0,
        taxpayerAttributionSharePct := 40,
        cfcActualForeignTaxTotal := 30000, cfcNotionalRoCitTotal := 160000,
        exemptForeignPermanentEstablishmentOfCfcActualTax := 0, exemptForeignPermanentEstablishmentOfCfcNotionalRoCit := 0,
        totalEntityRevenues := 1000000, totalListedPassiveRevenues := 500000,
        isFinancialUndertaking := false, listedRevenuesWithTaxpayerAndAssoc := 0,
        undistributedInterestFinAssets := 300000, undistributedRoyaltiesIp := 200000,
        undistributedDividendsDisposal := 0, undistributedFinancialLeasing := 0,
        undistributedInsuranceBankingFin := 0, undistributedLowValueAddInvoicing := 0,
        locatedInEuOrEea := false, substantiveActivityStaffEquipAssetsPremisesOpt := none,
        taxpayerPeriodStart := { year := 2026, month := 1, day := 1 },
        taxpayerPeriodEnd := { year := 2026, month := 12, day := 31 },
        cfcPeriodStart := { year := 2025, month := 7, day := 1 },
        cfcPeriodEnd := { year := 2026, month := 6, day := 30 },
        foreignPermanentEstablishmentFiscalLoss := 0,
        unrecoveredPriorCfcInclusionBalance := 50000,
        currentPeriodDistributedProfitFromCfc := 30000,
        currentPeriodDisposalProceedsFromCfc := 25000,
        hasApplicableTreatyArt39Opt := some true, hasDocumentaryForeignTaxProofOpt := none,
        art39CreditMethodAndPaymentYearConfirmedOpt := some true };
      r.status = .needsEvidence ∧ r.qualifiesAsCfc = some true ∧
      r.cfcEndsInTaxpayerPeriod = some true ∧
      r.includedPassiveBaseCurrentPeriod = some 200000 ∧
      r.grossRoCitOnCfc = some 32000 ∧
      r.art39CreditStatus = .needsTreatyOrPaymentProof ∧
      r.distributionReliefArt40s5_9 = some 30000 ∧
      r.disposalReliefArt40s5_10 = some 20000 ∧
      r.remainingUnrecoveredCfcBalance = some 0 ∧
      r.needsArt39CreditEvidence = true) ∧
    -- 3. Art. 40^5(8): Qualifying CFC own foreign PE loss routed to Art. 40
    (let r := evalArt40s5CfcControlPeriodAndRelief {
        subjectKind := .ownForeignPermanentEstablishmentExemptInRo,
        taxpayerDirectVotingPct := 0, taxpayerIndirectVotingPct := 0, associatedVotingPct := 0,
        taxpayerDirectCapitalPct := 0, taxpayerIndirectCapitalPct := 0, associatedCapitalPct := 0,
        taxpayerDirectProfitPct := 0, taxpayerIndirectProfitPct := 0, associatedProfitPct := 0,
        taxpayerAttributionSharePct := 100,
        cfcActualForeignTaxTotal := 1000, cfcNotionalRoCitTotal := 16000,
        exemptForeignPermanentEstablishmentOfCfcActualTax := 0, exemptForeignPermanentEstablishmentOfCfcNotionalRoCit := 0,
        totalEntityRevenues := 100000, totalListedPassiveRevenues := 80000,
        isFinancialUndertaking := false, listedRevenuesWithTaxpayerAndAssoc := 0,
        undistributedInterestFinAssets := 0, undistributedRoyaltiesIp := 0,
        undistributedDividendsDisposal := 0, undistributedFinancialLeasing := 0,
        undistributedInsuranceBankingFin := 0, undistributedLowValueAddInvoicing := 0,
        locatedInEuOrEea := false, substantiveActivityStaffEquipAssetsPremisesOpt := none,
        taxpayerPeriodStart := { year := 2026, month := 1, day := 1 },
        taxpayerPeriodEnd := { year := 2026, month := 12, day := 31 },
        cfcPeriodStart := { year := 2026, month := 1, day := 1 },
        cfcPeriodEnd := { year := 2026, month := 12, day := 31 },
        foreignPermanentEstablishmentFiscalLoss := 45000,
        unrecoveredPriorCfcInclusionBalance := 0,
        currentPeriodDistributedProfitFromCfc := 0,
        currentPeriodDisposalProceedsFromCfc := 0,
        hasApplicableTreatyArt39Opt := none, hasDocumentaryForeignTaxProofOpt := none,
        art39CreditMethodAndPaymentYearConfirmedOpt := none };
      r.status = .resolved ∧ r.qualifiesAsCfc = some true ∧
      r.permanentEstablishmentLossRegime = .art40SeparatePerCountryForeignLoss) := by
  decide +kernel

/-- Kernel regressions for `Art. 40^6`, `Art. 40^7`, `Art. 40^9` & `Art. 40^10`. -/
theorem art40s6_40s10_kernel_checks :
    -- 1. Art. 40^6(1)(c): prior unabsorbed 40k + current 60k = 100k pool; 70k dual inclusion -> 70k allowed, 30k carryforward
    (let r := evalArt40s6HybridMismatchesExtended {
        branch := .doubleDeduction_40s6_1, role := .payerOrHybridEntity, amount := 60000,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := some true, priorUnabsorbedDoubleDeduction := 40000,
        currentDualInclusionIncome := 70000, originJurisdictionDeductedOpt := none,
        hybridPattern := .doubleDeduction_11e_ii,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none,
        claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      r.status = .resolved ∧ r.allowedDeductionCurrent = some 70000 ∧
      r.carryforwardForFutureDualInclusion = some 30000) ∧
    -- 2. Art. 40^6(4)(b) & (5): 4-prong banking exclusion applies on 2022-12-31, NOT on 2023-01-01
    (let r2022 := evalArt40s6HybridMismatchesExtended {
        branch := .deductionWithoutInclusion_40s6_2_4_5, role := .payerOrHybridEntity, amount := 50000,
        paymentDate := { year := 2022, month := 12, day := 31 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := some true,
        bankingProng1ConversionBailIn := some true, bankingProng2SoleLossAbsorbingPurpose := some true,
        bankingProng3ParentLinkRequiredLevelNonStructured := some true, bankingProng4GroupNetDeductionNotExceedMarket := some true,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none,
        claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let r2023 := evalArt40s6HybridMismatchesExtended {
        branch := .deductionWithoutInclusion_40s6_2_4_5, role := .payerOrHybridEntity, amount := 50000,
        paymentDate := { year := 2023, month := 1, day := 1 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := some true,
        bankingProng1ConversionBailIn := some true, bankingProng2SoleLossAbsorbingPurpose := some true,
        bankingProng3ParentLinkRequiredLevelNonStructured := some true, bankingProng4GroupNetDeductionNotExceedMarket := some true,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none,
        claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      r2022.exclusion4bBankingApplied = true ∧ r2022.disallowedDeductionCurrent = some 0 ∧
      r2023.exclusion4bBankingApplied = false ∧ r2023.disallowedDeductionCurrent = some 50000) ∧
    -- 3. Art. 40^6(7): multi-party hybrid transfer WHT relief cap (10k * 25k / 100k = 2,500)
    (let r := evalArt40s6HybridMismatchesExtended {
        branch := .hybridTransferWithholdingRelief_40s6_7, role := .payeeOrInvestor, amount := 100000,
        paymentDate := { year := 2026, month := 3, day := 10 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .none,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := some true,
        claimedWithholdingRelief := 10000, netTaxableIncomeFromPayment := 25000 };
      r.status = .resolved ∧ r.allowedWithholdingRelief = some 2500 ∧ r.disallowedDeductionCurrent = none) ∧
    -- 4. Art. 40^7(1)-(2), 40^9 & 40^10: acting-together 35%+20%=55% deemed RO resident taxed at 16% on untaxed share
    (let r := evalArt40s7_9_10ReverseHybridAndAtadFramework {
        queryMode := some .reverseHybridAssessmentArt40s7,
        establishedOrRegisteredInRomaniaOpt := some true, isHybridEntityOpt := some true,
        nonResidentAssociatedDirectIndirectPctOpt := some 35, actingTogetherAddedPct := some 20,
        nonResidentAssociatedCapitalPctOpt := none, actingTogetherCapitalAddedPctOpt := none,
        nonResidentAssociatedProfitPctOpt := none,
        investorJurisdictionTreatsAsTaxpayerOpt := some true,
        entityTotalIncome := some 500000, incomeAlreadyTaxedElsewhere := some 100000,
        isCollectiveInvestmentUndertakingInRoOpt := some false,
        civWidelyHeldOpt := none, civDiversifiedPortfolioOpt := none, civInvestorProtectionRegulatedOpt := none,
        referencedArticle := .art40s7ReverseHybridMismatches };
      r.status = .resolved ∧ r.effectiveAssociatedNonResidentPct = some 55 ∧
      r.deemedRomanianTaxResident = some true ∧ r.taxableIncomeInRomania = some 400000 ∧
      r.estimatedRomanianCitLei = some 64000 ∧
      r.oecdAction2InterpretiveNormsApply = true ∧
      r.transposesAtadDirectives2016_1164And2017_952 = true) := by
  decide +kernel

/-- Kernel regressions for EVERY counterexample raised in the independent ATAD review (Findings 1-8). -/
theorem art40s1_40s10_review_fix_checks :
    -- F1: g25/h25 — 25% votes on pt. 11(a)(ii) stays No regardless of associationScope
    (let rG := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 0, interestAndEquivalentIncome := 0,
        associationScope := .generalChapter_25pct,
        directAndIndirectVotingPct := 25, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .deductionWithoutInclusionPaymentToHybridEntity_11a_ii,
        partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := none,
        regulatedMarketFinancialTraderIncludesAllReceipts := none,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      rG.status = .resolved ∧ rG.qualifiesAsHybridMismatch = some false) ∧
    -- F1: high (115% votes) rejected; separate acting-together capital dimension (25% votes + 25% capital != 50%)
    (let rHigh := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 0, interestAndEquivalentIncome := 0,
        associationScope := .generalChapter_25pct,
        directAndIndirectVotingPct := 90, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 25, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .none, partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := none,
        regulatedMarketFinancialTraderIncludesAllReceipts := none,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      let rSep := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 0, interestAndEquivalentIncome := 0,
        associationScope := .hybridRule_50pct,
        directAndIndirectVotingPct := 25, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 25,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .deductionWithoutInclusionPaymentToHybridEntity_11a_ii,
        partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := none,
        regulatedMarketFinancialTraderIncludesAllReceipts := none,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      rHigh.status = .invalidInput ∧ rSep.isAssociatedEnterprise = false) ∧
    -- F1: structured arrangement cannot claim regulated-market financial-trader carve-out (both),
    --     and non-structured missing trader evidence + failed inclusion asks (needsEvidence)
    (let rBoth := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 0, interestAndEquivalentIncome := 0,
        associationScope := .hybridRule_50pct,
        directAndIndirectVotingPct := 0, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        partyLink := .structuredArrangement,
        payeeIncludesWithin12MonthsOrReasonableArmLength := some false,
        regulatedMarketFinancialTraderIncludesAllReceipts := some true,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      let rAsk := evalArt40s1AtadDefinitions {
        borrowingCostsTotal := 0, interestAndEquivalentIncome := 0,
        associationScope := .hybridRule_50pct,
        directAndIndirectVotingPct := 60, directAndIndirectCapitalPct := 0, directAndIndirectProfitPct := 0,
        actingTogetherAddedPct := 0, actingTogetherCapitalAddedPct := 0,
        sameConsolidatedFinancialGroup := false, significantManagementInfluence := false,
        financialUndertakingKind := .none, hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        partyLink := .associatedEnterprise,
        payeeIncludesWithin12MonthsOrReasonableArmLength := some false,
        regulatedMarketFinancialTraderIncludesAllReceipts := none,
        payerAllowsOffsetAgainstNonDualInclusion := none };
      rBoth.qualifiesAsHybridMismatch = some true ∧ rBoth.regulatedMarketTraderCarveOutApplied = false ∧
      rAsk.status = .needsEvidence ∧ rAsk.needsPayeeInclusionEvidence = true) ∧
    -- F2: infraNeg (failed EU infra: 6m other excess, 1m infra cost, 3m infra income, 3m rev, 7m exp, BNR 5 -> 4m ded, 0 carry)
    (let r := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := false, financialSubcapExemption := .none,
        accountingRevenue := 3000000, accountingExpense := 7000000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 0,
        currentAffiliatedNonAssetEbc := 0, currentOtherEbc := 6000000,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 0,
        pre2018Art27CarryforwardAffiliated := 0, pre2018Art27CarryforwardOther := 0,
        bnrRateEndOfPeriodOpt := some 5, affiliatedShelteredInCapOpt := none,
        infraBorrowingCosts := 1000000, infraInterestIncome := 3000000, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := some false, infraCostsAssetsRevenuesInEu := some true,
        reorganizationKind := .none, reorganizationTransferredAssets := 0, reorganizationRetainedAssets := 0,
        assetRawFiscalValue := 2000000, capitalizedBorrowingCostsInAsset := 150000,
        assetAcquiredOrProducedAfterJan1_2018Opt := some false };
      r.status = .resolved ∧ r.taxEbitda = some 0 ∧ r.totalDeductible = some 4000000 ∧
      r.closingCarryforwardTotal = some 0 ∧ r.adjustedAssetFiscalValueArt40s2_8 = some 2000000 ∧
      r.borrowingCostsExcludedFromAssetValue = some false) ∧
    -- F3/F4: FY2026 Q4/annual -> 2027-06-25, FY2017 -> outsideScope, collateral omitted -> needsEvidence,
    --        disposalPending preserves lapse/grant/tax/deadline, insurance 0.015% -> 2400, Day 91 -> dueImmediately = balance
    (let rQ4 := art40s3Outcome {
        route := .outboundHeadOfficeToForeignPermanentEstablishment, losesRomanianTaxRight := true,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 2000000, fiscalValue := 1000000,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .none,
        establishedReturnMonthsOpt := none, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 4,
        destinationClass := .euMemberState, destEeaHasMutualAssistanceWithRoOrEu := none,
        destEeaEquivalentToDirective2010_24 := none, electFiveYearInstalments := true,
        inBankruptcyOrLiquidation := false, offsettableCpfArt167AtFiling := 0,
        oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := true, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 100, liquidOrBankLetterGuarantee := false,
        qualifyingInsuranceGuarantee := true,
        assetsOrPermanentEstablishmentBusinessDisposed := true, retransferHappened := true,
        retransferTargetClass := .eeaNonEuState,
        retransferEeaHasMutualAssistanceWithRoOrEu := none,
        retransferEeaEquivalentToDirective2010_24 := none,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 0,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := some 0,
        transferringMemberStateExitValueOpt := none, memberStateValueReflectsMarketValueOpt := none };
      rQ4.status = .resolved ∧ rQ4.nominalDeclarationDueDate = some (ymd 2027 6 25) ∧
      rQ4.exitTaxDue = some 160000 ∧ rQ4.instalment5YrGranted = some true ∧
      rQ4.instalmentValidityLost = some true ∧ rQ4.dueImmediately = some 160000 ∧
      rQ4.cpfArt197DailyRate = some (15 / 100000) ∧ rQ4.cpfArt197EstimatedInterest = some 2400) ∧
    -- F5: 40^4 contradictory subtotals rejected (2m > 1m, 800k > 600k)
    (let rBad := evalArt40s4GaarDisregardAndRecomputation {
        taxAdvantageMainPurposeOpt := some true, defeatsStatutoryPurposeOpt := some true,
        validCommercialReasonsOpt := some false, reportedCitDue := 0,
        reconstructedTotalRevenue := 1000000, reconstructedTotalExpense := 600000,
        reconstructedNonTaxableRevenue := 2000000, reconstructedNonDeductibleExpense := 0,
        reconstructedLegalDeductions := 0, priorFiscalLossAvailableArt31 := 0,
        allowableCitCredits := 0 };
      rBad.status = .invalidInput) ∧
    -- F6: share 100% vs own 40% rejected; 2025 CFC year-end -> 0 inclusion without substance question; peNonCfc -> referToArt40
    (let rShare := evalArt40s5CfcControlPeriodAndRelief {
        subjectKind := .foreignSubsidiary,
        taxpayerDirectVotingPct := 40, taxpayerIndirectVotingPct := 0, associatedVotingPct := 20,
        taxpayerDirectCapitalPct := 40, taxpayerIndirectCapitalPct := 0, associatedCapitalPct := 0,
        taxpayerDirectProfitPct := 40, taxpayerIndirectProfitPct := 0, associatedProfitPct := 0,
        taxpayerAttributionSharePct := 100,
        cfcActualForeignTaxTotal := 30000, cfcNotionalRoCitTotal := 160000,
        exemptForeignPermanentEstablishmentOfCfcActualTax := 0, exemptForeignPermanentEstablishmentOfCfcNotionalRoCit := 0,
        totalEntityRevenues := 1000000, totalListedPassiveRevenues := 500000,
        isFinancialUndertaking := false, listedRevenuesWithTaxpayerAndAssoc := 0,
        undistributedInterestFinAssets := 500000, undistributedRoyaltiesIp := 0,
        undistributedDividendsDisposal := 0, undistributedFinancialLeasing := 0,
        undistributedInsuranceBankingFin := 0, undistributedLowValueAddInvoicing := 0,
        locatedInEuOrEea := false, substantiveActivityStaffEquipAssetsPremisesOpt := none,
        taxpayerPeriodStart := { year := 2026, month := 1, day := 1 },
        taxpayerPeriodEnd := { year := 2026, month := 12, day := 31 },
        cfcPeriodStart := { year := 2026, month := 1, day := 1 },
        cfcPeriodEnd := { year := 2026, month := 12, day := 31 },
        foreignPermanentEstablishmentFiscalLoss := 0, unrecoveredPriorCfcInclusionBalance := 0,
        currentPeriodDistributedProfitFromCfc := 0, currentPeriodDisposalProceedsFromCfc := 0,
        hasApplicableTreatyArt39Opt := some true, hasDocumentaryForeignTaxProofOpt := some true,
        art39CreditMethodAndPaymentYearConfirmedOpt := some true };
      rShare.status = .invalidInput) ∧
    -- F7: lost (prior 70, amount 0, dual 0, foreign false -> allowed 0, carry 70);
    --     prior 70, amount 10, dual 5 -> allowed 15, carry 65; imported mismatch 100 financing 30 -> 30 denied / 70 allowed
    (let rLost := evalArt40s6HybridMismatchesExtended {
        branch := .doubleDeduction_40s6_1, role := .payerOrHybridEntity, amount := 0,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := some false, priorUnabsorbedDoubleDeduction := 70,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .doubleDeduction_11e_ii,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none,
        claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rPart := evalArt40s6HybridMismatchesExtended {
        branch := .doubleDeduction_40s6_1, role := .payerOrHybridEntity, amount := 10,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := some false, priorUnabsorbedDoubleDeduction := 70,
        currentDualInclusionIncome := 5, originJurisdictionDeductedOpt := none,
        hybridPattern := .doubleDeduction_11e_ii,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none,
        claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rImp := evalArt40s6HybridMismatchesExtended {
        branch := .importedMismatch_40s6_3, role := .payerOrHybridEntity, amount := 100,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .none,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := some true,
        chainAssociated50PctOrStructuredOpt := some true,
        otherInvolvedStateAdjustedOpt := some false,
        importedMismatchFundedAmountOpt := some 30,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none,
        claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      rLost.allowedDeductionCurrent = some 0 ∧ rLost.carryforwardForFutureDualInclusion = some 70 ∧
      rPart.allowedDeductionCurrent = some 15 ∧ rPart.carryforwardForFutureDualInclusion = some 65 ∧
      rImp.disallowedDeductionCurrent = some 30 ∧ rImp.allowedDeductionCurrent = some 70) ∧
    -- F8: Standalone Art. 40^8 & Art. 40^7 OECD Action 2 queries resolve with ALL entity fields omitted
    (let rOecd8 := evalArt40s7_9_10ReverseHybridAndAtadFramework {
        referencedArticle := .art40s8DualResidenceMismatches };
      let rOecd7 := evalArt40s7_9_10ReverseHybridAndAtadFramework {
        referencedArticle := .art40s7ReverseHybridMismatches };
      rOecd8.status = .resolved ∧ rOecd8.oecdAction2InterpretiveNormsApply = true ∧
      rOecd8.deemedRomanianTaxResident = none ∧ rOecd8.needsReverseHybridEvidence = false ∧
      rOecd7.status = .resolved ∧ rOecd7.oecdAction2InterpretiveNormsApply = true ∧
      rOecd7.deemedRomanianTaxResident = none ∧ rOecd7.needsReverseHybridEvidence = false) := by
  decide +kernel

/-- Final approval kernel regressions for EVERY counterexample in `art_40s1_40s10_5045051d.md` (Items 2-8). -/
theorem art40s1_40s10_final_approval_checks :
    -- Item 2: Art. 40^6 effective date 3 Feb 2020 (OG 6/2020) — 2017, 2020-01-01, 2020-02-02 -> outsideScope; 2020-02-03 banking works
    (let r2017 := evalArt40s6HybridMismatchesExtended {
        branch := .deductionWithoutInclusion_40s6_2_4_5, role := .payerOrHybridEntity, amount := 100,
        paymentDate := { year := 2017, month := 6, day := 1 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := some false,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rJan2020 := evalArt40s6HybridMismatchesExtended {
        branch := .deductionWithoutInclusion_40s6_2_4_5, role := .payerOrHybridEntity, amount := 100,
        paymentDate := { year := 2020, month := 1, day := 1 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := some true,
        bankingProng1ConversionBailIn := some true, bankingProng2SoleLossAbsorbingPurpose := some true,
        bankingProng3ParentLinkRequiredLevelNonStructured := some true, bankingProng4GroupNetDeductionNotExceedMarket := some true,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rFeb2 := evalArt40s6HybridMismatchesExtended {
        branch := .deductionWithoutInclusion_40s6_2_4_5, role := .payerOrHybridEntity, amount := 100,
        paymentDate := { year := 2020, month := 2, day := 2 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := some true,
        bankingProng1ConversionBailIn := some true, bankingProng2SoleLossAbsorbingPurpose := some true,
        bankingProng3ParentLinkRequiredLevelNonStructured := some true, bankingProng4GroupNetDeductionNotExceedMarket := some true,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rFeb3 := evalArt40s6HybridMismatchesExtended {
        branch := .deductionWithoutInclusion_40s6_2_4_5, role := .payerOrHybridEntity, amount := 100,
        paymentDate := { year := 2020, month := 2, day := 3 },
        otherJurisdictionDeductsOpt := none, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := some true,
        bankingProng1ConversionBailIn := some true, bankingProng2SoleLossAbsorbingPurpose := some true,
        bankingProng3ParentLinkRequiredLevelNonStructured := some true, bankingProng4GroupNetDeductionNotExceedMarket := some true,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      r2017.status = .outsideScope ∧ rJan2020.status = .outsideScope ∧ rFeb2.status = .outsideScope ∧
      rFeb3.status = .resolved ∧ rFeb3.exclusion4bBankingApplied = true ∧ rFeb3.disallowedDeductionCurrent = some 0) ∧
    -- Item 3: Art. 40^6(1) separates current denial from closing carryforward & validates doubleDeduction_11e_ii pattern
    (let rCarryOnly := evalArt40s6HybridMismatchesExtended {
        branch := .doubleDeduction_40s6_1, role := .payerOrHybridEntity, amount := 0,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := some true, priorUnabsorbedDoubleDeduction := 70,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .doubleDeduction_11e_ii,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rMix := evalArt40s6HybridMismatchesExtended {
        branch := .doubleDeduction_40s6_1, role := .payerOrHybridEntity, amount := 10,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := some true, priorUnabsorbedDoubleDeduction := 70,
        currentDualInclusionIncome := 5, originJurisdictionDeductedOpt := none,
        hybridPattern := .doubleDeduction_11e_ii,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      let rBadPat := evalArt40s6HybridMismatchesExtended {
        branch := .doubleDeduction_40s6_1, role := .payerOrHybridEntity, amount := 100,
        paymentDate := { year := 2026, month := 5, day := 15 },
        otherJurisdictionDeductsOpt := some true, priorUnabsorbedDoubleDeduction := 0,
        currentDualInclusionIncome := 0, originJurisdictionDeductedOpt := none,
        hybridPattern := .deductionWithoutInclusionFinancialInstrument_11a_i,
        bankingInterestToAssociatedEnterpriseOpt := none,
        bankingProng1ConversionBailIn := none, bankingProng2SoleLossAbsorbingPurpose := none,
        bankingProng3ParentLinkRequiredLevelNonStructured := none, bankingProng4GroupNetDeductionNotExceedMarket := none,
        fundsHybridMismatchDirectlyOrIndirectlyOpt := none, chainAssociated50PctOrStructuredOpt := none,
        otherInvolvedStateAdjustedOpt := none, importedMismatchFundedAmountOpt := none,
        isRomanianTaxResident := none, foreignActivityThroughDisregardedPermanentEstablishment := none,
        incomeOtherwiseUntaxedInRo := none, exemptUnderApplicableTreaty := none,
        hybridTransferMultiPartyWithholdingReliefOpt := none, claimedWithholdingRelief := 0, netTaxableIncomeFromPayment := 0 };
      rCarryOnly.disallowedDeductionCurrent = some 0 ∧ rCarryOnly.allowedDeductionCurrent = some 0 ∧
      rCarryOnly.carryforwardForFutureDualInclusion = some 70 ∧
      rMix.disallowedDeductionCurrent = some 5 ∧ rMix.allowedDeductionCurrent = some 5 ∧
      rMix.carryforwardForFutureDualInclusion = some 75 ∧
      rBadPat.status = .invalidInput) ∧
    -- Item 4: Art. 40^3(6)(c) EEA-origin PE business retransfer -> outsideScope; lapse with paid=32k -> 128k; paid=none -> needsPaidPrincipalEvidence
    (let r6cEea := art40s3Outcome {
        route := .outboundRomanianPermanentEstablishmentBusinessAbroad, losesRomanianTaxRight := true,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 2000000, fiscalValue := 1000000,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .none,
        establishedReturnMonthsOpt := none, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 1,
        destinationClass := .eeaNonEuState,
        destEeaHasMutualAssistanceWithRoOrEu := some true,
        destEeaEquivalentToDirective2010_24 := some true,
        electFiveYearInstalments := true, inBankruptcyOrLiquidation := false,
        offsettableCpfArt167AtFiling := 0, oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := true, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 100, liquidOrBankLetterGuarantee := false,
        qualifyingInsuranceGuarantee := false, assetsOrPermanentEstablishmentBusinessDisposed := false,
        retransferHappened := true, retransferTargetClass := .nonEeaThirdCountry,
        retransferEeaHasMutualAssistanceWithRoOrEu := none,
        retransferEeaEquivalentToDirective2010_24 := none,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 0,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := none,
        transferringMemberStateExitValueOpt := none, memberStateValueReflectsMarketValueOpt := none };
      let rPaid32k := art40s3Outcome {
        route := .outboundHeadOfficeToForeignPermanentEstablishment, losesRomanianTaxRight := true,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 2000000, fiscalValue := 1000000,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .none,
        establishedReturnMonthsOpt := none, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 1,
        destinationClass := .euMemberState, destEeaHasMutualAssistanceWithRoOrEu := none,
        destEeaEquivalentToDirective2010_24 := none, electFiveYearInstalments := true,
        inBankruptcyOrLiquidation := false, offsettableCpfArt167AtFiling := 0,
        oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := true, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 100, liquidOrBankLetterGuarantee := false,
        qualifyingInsuranceGuarantee := false, assetsOrPermanentEstablishmentBusinessDisposed := false,
        retransferHappened := false, retransferTargetClass := .euMemberState,
        retransferEeaHasMutualAssistanceWithRoOrEu := none,
        retransferEeaEquivalentToDirective2010_24 := none,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 91,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := some 32000,
        transferringMemberStateExitValueOpt := none, memberStateValueReflectsMarketValueOpt := none };
      let rPaidNone := art40s3Outcome {
        route := .outboundHeadOfficeToForeignPermanentEstablishment, losesRomanianTaxRight := true,
        assetsRetainedInRomanianPermanentEstablishment := false, marketValue := 2000000, fiscalValue := 1000000,
        priorSameNatureExitLossAvailable := 0, temporaryPurpose := .none,
        establishedReturnMonthsOpt := none, filingCadence := .quarterlyArt41_1,
        fiscalYearStart := { year := 2026, month := 1, day := 1 }, quarterIndex := 1,
        destinationClass := .euMemberState, destEeaHasMutualAssistanceWithRoOrEu := none,
        destEeaEquivalentToDirective2010_24 := none, electFiveYearInstalments := true,
        inBankruptcyOrLiquidation := false, offsettableCpfArt167AtFiling := 0,
        oldestArrearsDays := 0, otherBudgetArrearsExclExitTax := 0,
        isMemberOfCitFiscalGroupArt42_10 := true, guaranteeProvidedWithin10DaysOpt := none,
        instalmentInterestDays := 100, liquidOrBankLetterGuarantee := false,
        qualifyingInsuranceGuarantee := false, assetsOrPermanentEstablishmentBusinessDisposed := false,
        retransferHappened := false, retransferTargetClass := .euMemberState,
        retransferEeaHasMutualAssistanceWithRoOrEu := none,
        retransferEeaEquivalentToDirective2010_24 := none,
        enteredBankruptcyOrLiquidationPostGrant := false, instalmentDaysLate := 91,
        instalmentUnpaidOrPartialAfter90Days := false,
        instalmentPrincipalAlreadyPaidOpt := none,
        transferringMemberStateExitValueOpt := none, memberStateValueReflectsMarketValueOpt := none };
      r6cEea.status = .outsideScope ∧ r6cEea.exitTaxDue = some 160000 ∧
      r6cEea.instalmentValidityLost = none ∧ r6cEea.dueImmediately = none ∧
      rPaid32k.status = .resolved ∧ rPaid32k.instalmentValidityLost = some true ∧
      rPaid32k.dueImmediately = some 128000 ∧
      rPaidNone.status = .needsEvidence ∧ rPaidNone.instalmentValidityLost = some true ∧
      rPaidNone.dueImmediately = none ∧ rPaidNone.needsPaidPrincipalEvidence = true) ∧
    -- Item 5: Art. 40^5 lower-bound attribution (0% and 20% rejected on uniform 40%), pending substance credit status, method/year denial
    (let rLow0 := evalArt40s5CfcControlPeriodAndRelief {
        subjectKind := .foreignSubsidiary,
        taxpayerDirectVotingPct := 40, taxpayerIndirectVotingPct := 0, associatedVotingPct := 20,
        taxpayerDirectCapitalPct := 40, taxpayerIndirectCapitalPct := 0, associatedCapitalPct := 0,
        taxpayerDirectProfitPct := 40, taxpayerIndirectProfitPct := 0, associatedProfitPct := 0,
        taxpayerAttributionSharePct := 0,
        cfcActualForeignTaxTotal := 30000, cfcNotionalRoCitTotal := 160000,
        exemptForeignPermanentEstablishmentOfCfcActualTax := 0, exemptForeignPermanentEstablishmentOfCfcNotionalRoCit := 0,
        totalEntityRevenues := 1000000, totalListedPassiveRevenues := 500000,
        isFinancialUndertaking := false, listedRevenuesWithTaxpayerAndAssoc := 0,
        undistributedInterestFinAssets := 500000, undistributedRoyaltiesIp := 0,
        undistributedDividendsDisposal := 0, undistributedFinancialLeasing := 0,
        undistributedInsuranceBankingFin := 0, undistributedLowValueAddInvoicing := 0,
        locatedInEuOrEea := false, substantiveActivityStaffEquipAssetsPremisesOpt := none,
        taxpayerPeriodStart := { year := 2026, month := 1, day := 1 },
        taxpayerPeriodEnd := { year := 2026, month := 12, day := 31 },
        cfcPeriodStart := { year := 2026, month := 1, day := 1 },
        cfcPeriodEnd := { year := 2026, month := 12, day := 31 },
        foreignPermanentEstablishmentFiscalLoss := 0, unrecoveredPriorCfcInclusionBalance := 0,
        currentPeriodDistributedProfitFromCfc := 0, currentPeriodDisposalProceedsFromCfc := 0,
        hasApplicableTreatyArt39Opt := some true, hasDocumentaryForeignTaxProofOpt := some true,
        art39CreditMethodAndPaymentYearConfirmedOpt := some true };
      let rMethodNo := evalArt40s5CfcControlPeriodAndRelief {
        subjectKind := .foreignSubsidiary,
        taxpayerDirectVotingPct := 40, taxpayerIndirectVotingPct := 0, associatedVotingPct := 20,
        taxpayerDirectCapitalPct := 40, taxpayerIndirectCapitalPct := 0, associatedCapitalPct := 0,
        taxpayerDirectProfitPct := 40, taxpayerIndirectProfitPct := 0, associatedProfitPct := 0,
        taxpayerAttributionSharePct := 40,
        cfcActualForeignTaxTotal := 30000, cfcNotionalRoCitTotal := 160000,
        exemptForeignPermanentEstablishmentOfCfcActualTax := 0, exemptForeignPermanentEstablishmentOfCfcNotionalRoCit := 0,
        totalEntityRevenues := 1000000, totalListedPassiveRevenues := 500000,
        isFinancialUndertaking := false, listedRevenuesWithTaxpayerAndAssoc := 0,
        undistributedInterestFinAssets := 500000, undistributedRoyaltiesIp := 0,
        undistributedDividendsDisposal := 0, undistributedFinancialLeasing := 0,
        undistributedInsuranceBankingFin := 0, undistributedLowValueAddInvoicing := 0,
        locatedInEuOrEea := false, substantiveActivityStaffEquipAssetsPremisesOpt := none,
        taxpayerPeriodStart := { year := 2026, month := 1, day := 1 },
        taxpayerPeriodEnd := { year := 2026, month := 12, day := 31 },
        cfcPeriodStart := { year := 2026, month := 1, day := 1 },
        cfcPeriodEnd := { year := 2026, month := 12, day := 31 },
        foreignPermanentEstablishmentFiscalLoss := 0, unrecoveredPriorCfcInclusionBalance := 0,
        currentPeriodDistributedProfitFromCfc := 0, currentPeriodDisposalProceedsFromCfc := 0,
        hasApplicableTreatyArt39Opt := some true, hasDocumentaryForeignTaxProofOpt := some true,
        art39CreditMethodAndPaymentYearConfirmedOpt := some false };
      let rPendSub := evalArt40s5CfcControlPeriodAndRelief {
        subjectKind := .foreignSubsidiary,
        taxpayerDirectVotingPct := 40, taxpayerIndirectVotingPct := 0, associatedVotingPct := 20,
        taxpayerDirectCapitalPct := 40, taxpayerIndirectCapitalPct := 0, associatedCapitalPct := 0,
        taxpayerDirectProfitPct := 40, taxpayerIndirectProfitPct := 0, associatedProfitPct := 0,
        taxpayerAttributionSharePct := 40,
        cfcActualForeignTaxTotal := 30000, cfcNotionalRoCitTotal := 160000,
        exemptForeignPermanentEstablishmentOfCfcActualTax := 0, exemptForeignPermanentEstablishmentOfCfcNotionalRoCit := 0,
        totalEntityRevenues := 1000000, totalListedPassiveRevenues := 500000,
        isFinancialUndertaking := false, listedRevenuesWithTaxpayerAndAssoc := 0,
        undistributedInterestFinAssets := 500000, undistributedRoyaltiesIp := 0,
        undistributedDividendsDisposal := 0, undistributedFinancialLeasing := 0,
        undistributedInsuranceBankingFin := 0, undistributedLowValueAddInvoicing := 0,
        locatedInEuOrEea := true, substantiveActivityStaffEquipAssetsPremisesOpt := none,
        taxpayerPeriodStart := { year := 2026, month := 1, day := 1 },
        taxpayerPeriodEnd := { year := 2026, month := 12, day := 31 },
        cfcPeriodStart := { year := 2026, month := 1, day := 1 },
        cfcPeriodEnd := { year := 2026, month := 12, day := 31 },
        foreignPermanentEstablishmentFiscalLoss := 0, unrecoveredPriorCfcInclusionBalance := 0,
        currentPeriodDistributedProfitFromCfc := 0, currentPeriodDisposalProceedsFromCfc := 0,
        hasApplicableTreatyArt39Opt := some true, hasDocumentaryForeignTaxProofOpt := some true,
        art39CreditMethodAndPaymentYearConfirmedOpt := some true };
      rLow0.status = .invalidInput ∧
      rMethodNo.art39CreditStatus = .deniedMethodOrPaymentYearNotMet ∧ rMethodNo.art39ForeignTaxCredit = some 0 ∧
      rPendSub.status = .needsEvidence ∧ rPendSub.art39CreditStatus = .pendingSubstanceDecision) ∧
    -- Item 6: Art. 40^7 separate voting/capital/profit axes — explicit complete axes (25,0,0,25,0) stay 25% (<50%);
    --         omitted profit/vote/capital/addition axes MUST return needsEvidence (never false 0% / nonresident!)
    (let rSepAxes := evalArt40s7_9_10ReverseHybridAndAtadFramework {
        queryMode := some .reverseHybridAssessmentArt40s7,
        establishedOrRegisteredInRomaniaOpt := some true, isHybridEntityOpt := some true,
        nonResidentAssociatedDirectIndirectPctOpt := some 25, actingTogetherAddedPct := some 0,
        nonResidentAssociatedCapitalPctOpt := some 0, actingTogetherCapitalAddedPctOpt := some 25,
        nonResidentAssociatedProfitPctOpt := some 0,
        investorJurisdictionTreatsAsTaxpayerOpt := some true,
        entityTotalIncome := some 500000, incomeAlreadyTaxedElsewhere := some 0,
        isCollectiveInvestmentUndertakingInRoOpt := some false,
        civWidelyHeldOpt := none, civDiversifiedPortfolioOpt := none, civInvestorProtectionRegulatedOpt := none,
        referencedArticle := .art40s7ReverseHybridMismatches };
      let rOmitP := evalArt40s7_9_10ReverseHybridAndAtadFramework {
        queryMode := some .reverseHybridAssessmentArt40s7,
        establishedOrRegisteredInRomaniaOpt := some true, isHybridEntityOpt := some true,
        nonResidentAssociatedDirectIndirectPctOpt := some 25, actingTogetherAddedPct := some 0,
        nonResidentAssociatedCapitalPctOpt := some 25, actingTogetherCapitalAddedPctOpt := some 0,
        nonResidentAssociatedProfitPctOpt := none,
        investorJurisdictionTreatsAsTaxpayerOpt := some true,
        entityTotalIncome := some 500000, incomeAlreadyTaxedElsewhere := some 100000,
        isCollectiveInvestmentUndertakingInRoOpt := some false,
        civWidelyHeldOpt := none, civDiversifiedPortfolioOpt := none, civInvestorProtectionRegulatedOpt := none,
        referencedArticle := .art40s7ReverseHybridMismatches };
      let rNoV := evalArt40s7_9_10ReverseHybridAndAtadFramework {
        queryMode := some .reverseHybridAssessmentArt40s7,
        establishedOrRegisteredInRomaniaOpt := some true, isHybridEntityOpt := some true,
        nonResidentAssociatedDirectIndirectPctOpt := none, actingTogetherAddedPct := some 25,
        nonResidentAssociatedCapitalPctOpt := some 20, actingTogetherCapitalAddedPctOpt := some 0,
        nonResidentAssociatedProfitPctOpt := some 0,
        investorJurisdictionTreatsAsTaxpayerOpt := some true,
        entityTotalIncome := some 500000, incomeAlreadyTaxedElsewhere := some 100000,
        isCollectiveInvestmentUndertakingInRoOpt := some false,
        civWidelyHeldOpt := none, civDiversifiedPortfolioOpt := none, civInvestorProtectionRegulatedOpt := none,
        referencedArticle := .art40s7ReverseHybridMismatches };
      rSepAxes.status = .resolved ∧ rSepAxes.effectiveAssociatedNonResidentPct = some 25 ∧
      rSepAxes.deemedRomanianTaxResident = some false ∧
      rOmitP.status = .needsEvidence ∧ rOmitP.needsReverseHybridEvidence = true ∧ rOmitP.deemedRomanianTaxResident = none ∧
      rNoV.status = .needsEvidence ∧ rNoV.needsReverseHybridEvidence = true ∧ rNoV.deemedRomanianTaxResident = none) ∧
    -- Item 8 (P2): Art. 40^2 rejects out-of-range affiliatedShelteredInCapOpt on BOTH positive and empty pools,
    --              while empty pool with 0 or omitted allocation resolves without BNR rate!
    (let rBadAlloc := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := false, financialSubcapExemption := .none,
        accountingRevenue := 20000000, accountingExpense := 10000000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 0,
        currentAffiliatedNonAssetEbc := 3000000, currentOtherEbc := 3000000,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 0,
        pre2018Art27CarryforwardAffiliated := 0, pre2018Art27CarryforwardOther := 0,
        bnrRateEndOfPeriodOpt := some 5, affiliatedShelteredInCapOpt := some 2500001,
        infraBorrowingCosts := 0, infraInterestIncome := 0, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := none, infraCostsAssetsRevenuesInEu := none,
        reorganizationKind := .none, reorganizationTransferredAssets := 0, reorganizationRetainedAssets := 0,
        assetRawFiscalValue := 0, capitalizedBorrowingCostsInAsset := 0,
        assetAcquiredOrProducedAfterJan1_2018Opt := none };
      let rEmptyBad := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := false, financialSubcapExemption := .none,
        accountingRevenue := 1000000, accountingExpense := 500000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 0,
        currentAffiliatedNonAssetEbc := 0, currentOtherEbc := 0,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 0,
        pre2018Art27CarryforwardAffiliated := 0, pre2018Art27CarryforwardOther := 0,
        bnrRateEndOfPeriodOpt := some 5, affiliatedShelteredInCapOpt := some ((1 : Rat) / (100 : Rat)),
        infraBorrowingCosts := 0, infraInterestIncome := 0, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := none, infraCostsAssetsRevenuesInEu := none,
        reorganizationKind := .none, reorganizationTransferredAssets := 0, reorganizationRetainedAssets := 0,
        assetRawFiscalValue := 0, capitalizedBorrowingCostsInAsset := 0,
        assetAcquiredOrProducedAfterJan1_2018Opt := none };
      let rEmptyZero := evalArt40s2BorrowingLimitsAndCarryforward {
        isIndependentEntityArt40s2_5 := false, financialSubcapExemption := .none,
        accountingRevenue := 1000000, accountingExpense := 500000, nonTaxableRevenue := 0,
        citExpense := 0, taxDepreciationArt28 := 0,
        currentAffiliatedNonAssetEbc := 0, currentOtherEbc := 0,
        openingCarryforwardAffiliated := 0, openingCarryforwardOther := 0,
        pre2018Art27CarryforwardAffiliated := 0, pre2018Art27CarryforwardOther := 0,
        bnrRateEndOfPeriodOpt := none, affiliatedShelteredInCapOpt := some 0,
        infraBorrowingCosts := 0, infraInterestIncome := 0, infraProjectIsAffiliated := false,
        infraOperatorRegisteredInEu := none, infraCostsAssetsRevenuesInEu := none,
        reorganizationKind := .none, reorganizationTransferredAssets := 0, reorganizationRetainedAssets := 0,
        assetRawFiscalValue := 0, capitalizedBorrowingCostsInAsset := 0,
        assetAcquiredOrProducedAfterJan1_2018Opt := none };
      rBadAlloc.status = .invalidInput ∧
      rEmptyBad.status = .invalidInput ∧
      rEmptyZero.status = .resolved ∧ rEmptyZero.totalDeductible = some 0) := by
  decide +kernel

end RoFiscal.Articles.Art40s1_40s10_Atad
