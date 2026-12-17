-- ABOUTME: Gold Lean 4 rules for the transitional provisions of Romanian Fiscal Code Article 133, with all 40 active paragraphs pinned.
-- ABOUTME: Decides start dates, historical rates, 2018 bonuses, loss offset, withholding duty and deadlines. Paragraphs (15^1) and (17) only refer to external procedure.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T05
import RoFiscal.L2.Payroll_Gold
import RoFiscal.L2.CapGains_Gold
import RoFiscal.L2.PitSscResidual_Gold
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.Art133_Gold

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L2.Payroll_Gold
open RoFiscal.L2.CapGains_Gold
open RoFiscal.L2.PitSscResidual_Gold
open RoFiscal.L3.CPFBridge

/-!
## 1. Corpus Citation Pinning (10 Dec 2026 Snapshot — `RoFiscal.Generated.CF.T05`)
-/

private def art133Citations : List Cite :=
  [ ⟨13300, 100, 1170334509493522282872985439019952401507867608559704626682369923113403665184⟩
  , ⟨13300, 300, 81898834753227799747821392410823056694687382383520677930743716350400623863723⟩
  , ⟨13300, 400, 8854057007519889911238484365229669942727852367026702254048704038624034152297⟩
  , ⟨13300, 500, 49850848096657518056143586061426054107914702941069294339397092268908095157557⟩
  , ⟨13300, 600, 90904406643698779988313740644454061453246232447402539015236330618471408954994⟩
  , ⟨13300, 800, 28136839898182674240493165342483242325078484391694917586667826196278110294521⟩
  , ⟨13300, 900, 11582469968410895045482411508570945540899614774153325535114706119669661047730⟩
  , ⟨13300, 1000, 12607420941542910352223336461059331829420310102526569693963328975829976101977⟩
  , ⟨13300, 1100, 48807004934268457463525721804468797621625997126089405553261690386899027207254⟩
  , ⟨13300, 1200, 105393900297970824909900371276882713269936661158581488091322968827638214910122⟩
  , ⟨13300, 1300, 100141754934900623674284752484654562732888105105553047048304323986273302598168⟩
  , ⟨13300, 1400, 42931528861762312445782112448845673674068496534198046851236824427071100213729⟩
  , ⟨13300, 1500, 81320804910228046679484104029358259458954890515424596094244358466973838452420⟩
  , ⟨13300, 1501, 39196473014499184689137142483608192184005277093835392123487781682827523120429⟩
  , ⟨13300, 1502, 76957877837481282294113705405709256995131646421136798962383720314231691410304⟩
  , ⟨13300, 1503, 27483473890747498274547109085318189335545902123273892742989956148359147860811⟩
  , ⟨13300, 1504, 25243447523378072450766174809211805414156909125158508314184460659255836469251⟩
  , ⟨13300, 1505, 108786393906834736058113721786080603884835210089250296426982230429445493790596⟩
  , ⟨13300, 1506, 87293314847574810164579353698532613976027603330477053170271483068682064985752⟩
  , ⟨13300, 1507, 68879138622577899625011554000610061851039024194942154650068466477381977124008⟩
  , ⟨13300, 1600, 101693882101969838181231762858407215393926908257237591472526546759980515045509⟩
  , ⟨13300, 1700, 70408001404528127107868251249644371810946321757661073717586395776955963360640⟩
  , ⟨13300, 1800, 68354844373268068634358336482703274309588490337027097434893818326517169516819⟩
  , ⟨13300, 1900, 75641519910034947509063315111402252690576885542757024408594442936208686248331⟩
  , ⟨13300, 2000, 101416673479241483284072194147907246338058077736082852920869915070805548759573⟩
  , ⟨13300, 2100, 100531719775212380807762405016913314042650618945055063292905759497149906318747⟩
  , ⟨13300, 2200, 26337004479905088214851900545062236061444062576042808216966753793252273615159⟩
  , ⟨13300, 2300, 41432319074424152325583799695141285845145943571700774420445683738292311534599⟩
  , ⟨13300, 2400, 75461945866669120651425822443525521595095829058995416263808196759924251554853⟩
  , ⟨13300, 2500, 105119004535755733419076141667992080833238731600743586744886895622712499810576⟩
  , ⟨13300, 2600, 61033332940037946758864706108695150253018715697105548829608954345904200811302⟩
  , ⟨13300, 2700, 19827858566347761059116853974593583599350266067771669655870212092399700301701⟩
  , ⟨13300, 2800, 64284969401010321124622640391587932665635130546541747863437174726518733232722⟩
  , ⟨13300, 2900, 60981425213274341162013925053021043700703087987427555803029323012424616244698⟩
  , ⟨13300, 3000, 65463464203889224703053130300250189532769452885066100942089243222271283678097⟩
  , ⟨13300, 3100, 36215668686326675066177177404523454870559010267154232409695872278933921139302⟩
  , ⟨13300, 3200, 38840394550700700053561718097775356168449613430935600552633525118664125912998⟩
  , ⟨13300, 3300, 7575230826852118062452217505634817130473189442414731693211644470772229409480⟩
  , ⟨13300, 3400, 110655464585109231951153905123319287890635467740318024250348251632215627393382⟩
  , ⟨13300, 3500, 103797499759178158416693625306778210433964864186938319641866679067314877054617⟩
  ]

theorem art133_citations_match_corpus :
    art133Citations.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-!
## 2. Typed Blocker Identifiers, Statutory Cutover Dates & Exact Helpers
-/

private def scopeIdArt133InvalidPartnerBps : Nat := 1330002
private def scopeIdArt133BadLossVintageYear : Nat := 1330003
private def scopeIdArt133InvalidRealOptionYear : Nat := 1330004
private def scopeIdArt133InvalidAnrpDeductedExceedsCost : Nat := 1330005
private def scopeIdArt133InterestBeforeConstitution : Nat := 1330006
private def scopeIdArt133SecuritiesOutsideTransition : Nat := 1330007
private def scopeIdArt133SaleBeforeAcquisition : Nat := 1330008
private def scopeIdArt133LossOffsetBefore2024 : Nat := 1330009
private def scopeIdArt133LeaseObligationBefore2023 : Nat := 1330010
private def scopeIdArt133TouristYearNot2025 : Nat := 1330011
private def scopeIdArt133DismembermentBeforeQ4_2024 : Nat := 1330012
private def missingLeaseRegistrationBefore2025 : Nat := 13329001
private def missingPayerAccountingDuty : Nat := 13332001

private def day2012Jan1 : Day := ymd 2012 1 1
private def day2016Jan1 : Day := ymd 2016 1 1
private def day2018Jan1 : Day := ymd 2018 1 1
private def day2018Jul15 : Day := ymd 2018 7 15
private def day2018Dec15 : Day := ymd 2018 12 15
private def day2019Mar15 : Day := ymd 2019 3 15
private def day2021Jan1 : Day := ymd 2021 1 1
private def day2021Apr15 : Day := ymd 2021 4 15
private def day2023Jan1 : Day := ymd 2023 1 1
private def day2023Jul1 : Day := ymd 2023 7 1
private def day2023Dec31 : Day := ymd 2023 12 31
private def day2024Oct1 : Day := ymd 2024 10 1
private def day2025Jan1 : Day := ymd 2025 1 1
private def day2025Apr25 : Day := ymd 2025 4 25
private def day2026Jan1 : Day := ymd 2026 1 1

private def rate5Pct : Rate := ⟨5, 100, by decide⟩
private def rate70Pct : Rate := ⟨70, 100, by decide⟩

/-!
## 3. Art. 133(1),(3)-(6),(8)-(12) — 2015–2018 Legacy Commencement & Rate Transitions
-/

/-- Facts for one of `Art. 133(1),(3)-(6),(8)-(12)`. Each paragraph reads only its own facts. -/
inductive Art133LegacyScenario where
  | fiscalYear2015Obligations_1 (incomeYear : Nat)
  | titleIV2016Commencement_3 (incomeOrExpenseDay : Day)
  | nonDepreciableAssetArt68_4k_4 (acquisitionDay : Day)
  | fixedAssetArt68_4e_5 (acquisitionDay : Day)
  | lossCarryforwardArt118_3_5_6 (lossRecordedDay : Day)
  | dividend5PctFrom2016_8 (distributionDay : Day) (grossDividendBani : Nat)
  | fiscalYear2017Obligations_9 (incomeYear : Nat)
  | titleIV2018Commencement_10 (incomeOrExpenseDay : Day)
  | pre2018DepositOrLoanInterest10Pct_11 (constitutionDay : Day) (recordedOrPaidDay : Day)
      (grossInterestBani : Nat)
  | salaryOrPensionFromJan2018_12 (incomeYear : Nat)
deriving DecidableEq, Repr

/-- Outcome of `evalArt133Legacy2015_2018Commencement`. -/
inductive Art133LegacyOutcome where
  | governedByNewTransitionalProvision
  | governedByPriorLawInForceAtRealization
  | excludedPreCutoverAssetOrLoss
  | outsideTransitionalParagraph
deriving DecidableEq, Repr

/-- Output of `evalArt133Legacy2015_2018Commencement`. -/
structure Art133Legacy2015_2018Result where
  outcome : Art133LegacyOutcome
  statutoryCutoverDay : Day
  appliedHistoricalRatePct : Option Nat
  computedTaxExactBani : Option Rat
  computedTaxArt66Bani : Option Bani
deriving DecidableEq, Repr

private def legacyOutcome (outcome : Art133LegacyOutcome) (cutover : Day) :
    Verdict Art133Legacy2015_2018Result :=
  .value {
    outcome := outcome
    statutoryCutoverDay := cutover
    appliedHistoricalRatePct := none
    computedTaxExactBani := none
    computedTaxArt66Bani := none }

private def legacyTaxed (ratePct : Nat) (rate : Rate) (grossBani : Nat) (cutover : Day) :
    Verdict Art133Legacy2015_2018Result :=
  let tax : Rat := (grossBani : Rat) * rate.toRat
  .value {
    outcome := .governedByNewTransitionalProvision
    statutoryCutoverDay := cutover
    appliedHistoricalRatePct := some ratePct
    computedTaxExactBani := some tax
    computedTaxArt66Bani := some (roundArt66HalfDownRat tax) }

private def commencement (day cutover : Day) (before : Art133LegacyOutcome) :
    Verdict Art133Legacy2015_2018Result :=
  legacyOutcome (if cutover ≤ day then .governedByNewTransitionalProvision else before) cutover

/-- Public Gold catalog evaluator for `Fiscal Code Art. 133(1),(3),(4),(5),(6),(8),(9),(10),(11),(12)`.
    - `(1)` and `(9)` keep the law in force at realization for income of 2015 and 2017 only. Other years
      fall outside those paragraphs.
    - `(3)`, `(10)` and `(12)` commence Title IV on `2016-01-01`, `2018-01-01` and with January 2018 income.
    - `(4)`, `(5)` and `(6)` exclude assets acquired or losses recorded before their cutover dates.
    - `(8)` taxes dividends distributed from `2016-01-01` at `5%`. `OG 16/2022` replaces the rate for
      dividends distributed after `2023-01-01`, which fall outside the paragraph.
    - `(11)` taxes interest recorded or paid from `2018-01-01` at `10%` when the deposit, instrument or
      loan predates that day. -/
def evalArt133Legacy2015_2018Commencement (inp : Art133LegacyScenario) :
    Verdict Art133Legacy2015_2018Result :=
  match inp with
  | .fiscalYear2015Obligations_1 year =>
      legacyOutcome (if year == 2015 then .governedByPriorLawInForceAtRealization
        else .outsideTransitionalParagraph) day2016Jan1
  | .fiscalYear2017Obligations_9 year =>
      legacyOutcome (if year == 2017 then .governedByPriorLawInForceAtRealization
        else .outsideTransitionalParagraph) day2018Jan1
  | .titleIV2016Commencement_3 day =>
      commencement day day2016Jan1 .governedByPriorLawInForceAtRealization
  | .titleIV2018Commencement_10 day =>
      commencement day day2018Jan1 .governedByPriorLawInForceAtRealization
  | .nonDepreciableAssetArt68_4k_4 day =>
      commencement day day2016Jan1 .excludedPreCutoverAssetOrLoss
  | .fixedAssetArt68_4e_5 day =>
      commencement day day2012Jan1 .excludedPreCutoverAssetOrLoss
  | .lossCarryforwardArt118_3_5_6 day =>
      commencement day day2016Jan1 .excludedPreCutoverAssetOrLoss
  | .salaryOrPensionFromJan2018_12 year =>
      legacyOutcome (if 2018 ≤ year then .governedByNewTransitionalProvision
        else .governedByPriorLawInForceAtRealization) day2018Jan1
  | .dividend5PctFrom2016_8 day gross =>
      if day < day2016Jan1 then
        legacyOutcome .governedByPriorLawInForceAtRealization day2016Jan1
      else if day2023Jan1 < day then
        legacyOutcome .outsideTransitionalParagraph day2016Jan1
      else
        legacyTaxed 5 rate5Pct gross day2016Jan1
  | .pre2018DepositOrLoanInterest10Pct_11 constitution event gross =>
      if event < constitution then
        .blocked (.conflict scopeIdArt133InterestBeforeConstitution 13311)
      else if day2018Jan1 ≤ constitution then
        legacyOutcome .outsideTransitionalParagraph day2018Jan1
      else if event < day2018Jan1 then
        legacyOutcome .governedByPriorLawInForceAtRealization day2018Jan1
      else
        legacyTaxed 10 rate10Pct gross day2018Jan1

/-!
## 4. Art. 133(13)-(16),(18),(19) — 2017/2018 Single Declaration, Dual 5% Bonuses & Source-Specific Relief
-/

/-- Whether a 2018 tax amount was paid in full, and when. Omitting the fact leaves it unknown. -/
inductive Art133FullPayment where
  | paidInFullOn (day : Day)
  | notPaidInFull
deriving DecidableEq, Repr

/-- Facts for one branch of `Art. 133(13)-(16),(18),(19)`. -/
inductive Art133FilingScenario where
  | year2017FilingAndAnafAssessment_13 (d212FilingDay : Day) (sourceNetIncomeBani : Nat)
      (eligibleSourceCarriedLossBani : Nat) (foreignTaxReliefBani : Nat)
  | year2018FilingEstimatedAndBonuses_14_16 (d212FilingDay : Day)
      (filedElectronicallyUnderCpfArt79 : Option Bool) (annualTaxBeforeBonusBani : Nat)
      (annualTaxPayment : Option Art133FullPayment) (estimatedTaxDeclaredBani : Nat)
      (estimatedTaxPayment : Option Art133FullPayment) (requiredOnlyArt120Declaration : Bool)
  | year2018SelfDeterminationWithLossAndDtt_18_19 (sourceNetIncomeBani : Nat)
      (eligibleSourceCarriedLossBani : Nat) (foreignTaxReliefBani : Nat)
deriving DecidableEq, Repr

/-- Entitlement to one 2018 bonus. -/
inductive Art133BonusStatus where
  | granted
  | denied
  | needsEvidence
deriving DecidableEq, Repr

/-- Output of `evalArt133Filing2017_2018AndBonuses`. A branch fills only the fields it decides. -/
structure Art133Filing2017_2018Result where
  statutoryD212DeadlineDay : Option Day
  filedWithinJuly15_2018Deadline : Option Bool
  anafIssuesAssessmentDecisionArt133s13 : Option Bool
  bonusA5PctElectronicStatus : Option Art133BonusStatus
  bonusA5PctElectronicExactBani : Option Rat
  bonusA5PctGrantedByAnafArt133s15c : Option Bool
  bonusB5PctAdvancePaymentStatus : Option Art133BonusStatus
  bonusB5PctAdvancePaymentExactBani : Option Rat
  bothBonusesCumulativeArt133s16 : Option Bool
  totalBonificationExactBani : Option Rat
  netAnnualTaxAfterBonusesExactBani : Option Rat
  sourceTaxableBaseAfterCarriedLossBani : Option Nat
  netSourceTaxAfterDttReliefExactBani : Option Rat
deriving DecidableEq, Repr

private def blankFiling : Art133Filing2017_2018Result :=
  { statutoryD212DeadlineDay := none
    filedWithinJuly15_2018Deadline := none
    anafIssuesAssessmentDecisionArt133s13 := none
    bonusA5PctElectronicStatus := none
    bonusA5PctElectronicExactBani := none
    bonusA5PctGrantedByAnafArt133s15c := none
    bonusB5PctAdvancePaymentStatus := none
    bonusB5PctAdvancePaymentExactBani := none
    bothBonusesCumulativeArt133s16 := none
    totalBonificationExactBani := none
    netAnnualTaxAfterBonusesExactBani := none
    sourceTaxableBaseAfterCarriedLossBani := none
    netSourceTaxAfterDttReliefExactBani := none }

private def paidBy (deadline : Day) : Option Art133FullPayment → Option Bool
  | none => none
  | some .notPaidInFull => some false
  | some (.paidInFullOn day) => some (decide (day ≤ deadline))

/-- One failed condition denies the bonus, even when another condition is still unknown. -/
private def bonusStatus (conditions : List (Option Bool)) : Art133BonusStatus :=
  if conditions.any (· == some false) then .denied
  else if conditions.any (· == none) then .needsEvidence
  else .granted

private def bonusAmount (status : Art133BonusStatus) (taxBani : Nat) : Option Rat :=
  match status with
  | .granted => some ((taxBani : Rat) * rate5Pct.toRat)
  | .denied => some 0
  | .needsEvidence => none

private def sourceDetermination (rate : Rate) (net carriedLoss relief : Nat)
    (result : Art133Filing2017_2018Result) : Art133Filing2017_2018Result :=
  let base : Nat := net - carriedLoss
  let roTax : Rat := (base : Rat) * rate.toRat
  { result with
    sourceTaxableBaseAfterCarriedLossBani := some base
    netSourceTaxAfterDttReliefExactBani := some (roTax - RatUtil.minRat (relief : Rat) roTax) }

/-- Public Gold catalog evaluator for `Fiscal Code Art. 133(13),(14),(15),(16),(18),(19)`.
    - `(13)`: `2018-07-15` D212 deadline for 2017 income and the ANAF assessment under the law in force
      in 2017, at the general `16%` rate that `OUG 79/2017` reduced to `10%` only from `2018-01-01`.
    - `(14)`: `2018-07-15` deadline for the 2018 return and the estimated-tax calculation.
    - `(15)(a)`: `5%` of 2018 annual tax for electronic filing by `2018-07-15` and full payment by
      `2019-03-15`. `(15)(c)`: ANAF grants it when only the Art. 120 return was due.
    - `(15)(b)`: `5%` of declared estimated tax paid in full by `2018-12-15`. `(16)`: both bonuses add up.
    - `(18)-(19)`: 2018 tax per source at `10%` after that source's carried losses and foreign tax relief. -/
def evalArt133Filing2017_2018AndBonuses (inp : Art133FilingScenario) :
    Verdict Art133Filing2017_2018Result :=
  match inp with
  | .year2017FilingAndAnafAssessment_13 filingDay net carriedLoss relief =>
      .value (sourceDetermination rate16Pct net carriedLoss relief
        { blankFiling with
          statutoryD212DeadlineDay := some day2018Jul15
          filedWithinJuly15_2018Deadline := some (decide (filingDay ≤ day2018Jul15))
          anafIssuesAssessmentDecisionArt133s13 := some true })
  | .year2018SelfDeterminationWithLossAndDtt_18_19 net carriedLoss relief =>
      .value (sourceDetermination rate10Pct net carriedLoss relief blankFiling)
  | .year2018FilingEstimatedAndBonuses_14_16 filingDay electronic annualTax annualPayment
      estimatedTax estimatedPayment onlyArt120 =>
      let onTime := decide (filingDay ≤ day2018Jul15)
      let statusA := bonusStatus [electronic, some onTime, paidBy day2019Mar15 annualPayment]
      let statusB := bonusStatus [paidBy day2018Dec15 estimatedPayment]
      let amountA := bonusAmount statusA annualTax
      let amountB := bonusAmount statusB estimatedTax
      let total : Option Rat := match amountA, amountB with
        | some a, some b => some (a + b)
        | _, _ => none
      .value { blankFiling with
        statutoryD212DeadlineDay := some day2018Jul15
        filedWithinJuly15_2018Deadline := some onTime
        bonusA5PctElectronicStatus := some statusA
        bonusA5PctElectronicExactBani := amountA
        bonusA5PctGrantedByAnafArt133s15c :=
          if statusA == .needsEvidence then none else some (statusA == .granted && onlyArt120)
        bonusB5PctAdvancePaymentStatus := some statusB
        bonusB5PctAdvancePaymentExactBani := amountB
        bothBonusesCumulativeArt133s16 :=
          if statusA == .denied || statusB == .denied then some false
          else if statusA == .granted && statusB == .granted then some true
          else none
        totalBonificationExactBani := total
        netAnnualTaxAfterBonusesExactBani :=
          total.map fun t => (annualTax : Rat) - RatUtil.minRat t (annualTax : Rat) }

/-!
## 5. Art. 133(15^2)-(15^7),(20),(21) — 2020–2022 Transitional Rules
-/

/-- Facts for one of `Art. 133(15^2)-(15^7),(20),(21)`. -/
inductive Art133TransitionScenario where
  | art68s7_1OperationsFrom2021_15s2 (operationDay : Day) (ongoingOn2021Jan1 : Bool)
  | touristRooms2021Commencement_15s3_15s4 (incomeDay : Day)
  | art92AndPre2021DerivativeLosses_15s5 (incomeOrOperationDay : Day)
  | cashRegister2020TaxCredit_15s6 (commissioningDay : Day) (annual2020TaxBani : Nat)
      (acquisitionCostBani : Nat)
  | association2021ReturnAndNoticeDeadline_15s7 (returnFilingYear : Nat)
  | anrpAndReceivable2021Costs_20 (incomeDay : Day) (totalAcquisitionCostBani : Nat)
      (alreadyDeductedBefore2021Bani : Nat)
  | touristRooms2022MandatoryNorms_21 (roomsLetIn2021 : Nat) (usedRealSystemIn2021 : Bool)
deriving DecidableEq, Repr

/-- Output of `evalArt133Transition2020_2022`. A branch fills only the fields it decides. -/
structure Art133Transition2020_2022Result where
  transitionalRuleApplies : Bool
  priorLawPreserved : Option Bool
  pre2021DerivativeLossDefinitive : Option Bool
  deductibleCashRegisterCredit2020Bani : Option Nat
  undeductedCashRegisterCost2020Bani : Option Nat
  remainingEligibleAnrpCostFrom2021Bani : Option Nat
  mandatoryIncomeNormsIn2022Art133s21 : Option Bool
  specialDeadlineDay : Option Day
  designatedAssociateMustNotifyMembersBySameDay : Option Bool
deriving DecidableEq, Repr

private def transitionRule (applies : Bool) : Art133Transition2020_2022Result :=
  { transitionalRuleApplies := applies
    priorLawPreserved := none
    pre2021DerivativeLossDefinitive := none
    deductibleCashRegisterCredit2020Bani := none
    undeductedCashRegisterCost2020Bani := none
    remainingEligibleAnrpCostFrom2021Bani := none
    mandatoryIncomeNormsIn2022Art133s21 := none
    specialDeadlineDay := none
    designatedAssociateMustNotifyMembersBySameDay := none }

/-- Public Gold catalog evaluator for `Fiscal Code Art. 133(15^2),(15^3),(15^4),(15^5),(15^6),(15^7),(20),(21)`.
    - `(15^2)`: `Art. 68(7^1)` covers only operations from `2021-01-01`, never those ongoing on that day.
    - `(15^3)-(15^4)`: tourist-room rules start on `2021-01-01`, earlier income keeps the earlier law.
    - `(15^5)`: `Art. 92` starts on `2021-01-01` and losses from earlier derivative operations are definitive.
    - `(15^6)`: the cost of fiscal cash registers commissioned in 2020 reduces 2020 annual tax, up to that
      tax. The rest stays subject to the rules in force in 2020.
    - `(15^7)`: association returns filed in 2021 and the notice to members are due by `2021-04-15`.
    - `(20)`: `Art. 68^2` / `Art. 114(2)(k^1),(l)` from `2021-01-01`, without costs deducted before 2021.
    - `(21)`: 2022 income norms for fewer than 5 tourist rooms let in 2021 under the real system. -/
def evalArt133Transition2020_2022 (inp : Art133TransitionScenario) :
    Verdict Art133Transition2020_2022Result :=
  match inp with
  | .art68s7_1OperationsFrom2021_15s2 day ongoing =>
      let ok := !ongoing && decide (day2021Jan1 ≤ day)
      .value { transitionRule ok with priorLawPreserved := some (!ok) }
  | .touristRooms2021Commencement_15s3_15s4 day =>
      let ok := decide (day2021Jan1 ≤ day)
      .value { transitionRule ok with priorLawPreserved := some (!ok) }
  | .art92AndPre2021DerivativeLosses_15s5 day =>
      let ok := decide (day2021Jan1 ≤ day)
      .value { transitionRule true with
        priorLawPreserved := some (!ok)
        pre2021DerivativeLossDefinitive := some (!ok) }
  | .cashRegister2020TaxCredit_15s6 day tax cost =>
      if (Core.dayToYmd day).1 == 2020 then
        let used := Nat.min cost tax
        .value { transitionRule true with
          deductibleCashRegisterCredit2020Bani := some used
          undeductedCashRegisterCost2020Bani := some (cost - used) }
      else .value (transitionRule false)
  | .association2021ReturnAndNoticeDeadline_15s7 year =>
      if year == 2021 then
        .value { transitionRule true with
          specialDeadlineDay := some day2021Apr15
          designatedAssociateMustNotifyMembersBySameDay := some true }
      else .value (transitionRule false)
  | .anrpAndReceivable2021Costs_20 day total deducted =>
      if total < deducted then
        .blocked (.conflict scopeIdArt133InvalidAnrpDeductedExceedsCost 13320)
      else
        let ok := decide (day2021Jan1 ≤ day)
        .value { transitionRule ok with
          priorLawPreserved := some (!ok)
          remainingEligibleAnrpCostFrom2021Bani := if ok then some (total - deducted) else none }
  | .touristRooms2022MandatoryNorms_21 rooms usedReal =>
      let mustNorm := usedReal && 0 < rooms && rooms < 5
      .value { transitionRule mustNorm with mandatoryIncomeNormsIn2022Art133s21 := some mustNorm }

/-!
## 6. Art. 133(22),(24),(25),(27),(28) — 2022–2024 Securities Reform, Rental/Multi-Vintage Losses, 2023 Cash Registers & 2023 3.5% Redirection
-/

/-- One loss vintage entering the shared `Art. 133(27)` 70% cap pool (pre-2024 7-year vs 2024+ 5-year). -/
structure Art133s27Vintage where
  originYear : Nat
  remainingLossBani : Nat
deriving DecidableEq, Repr

/-- 2023 tax categories whose `3.5%` redirection `Art. 133(28)` keeps for 2023 income. -/
inductive Art133s28TaxCategory where
  | sportsContractArt68s1_7
  | intellectualPropertyArt72_8
  | pensionArt101_12
  | annualTaxArt123_3_4
  | foreignIncomeArt130_7_9
  | otherIncome
deriving DecidableEq, Repr

/-- Facts for one branch of `Art. 133(22),(24),(25),(27),(28)`. -/
inductive Art133SecLossScenario where
  | securitiesResultThrough2022_22ac (incomeYear : Nat) (throughArt96s1Intermediary : Bool)
      (uncompensatedNetResultBani : Int)
  | intermediatedGainOnPre2023Acquisition_22b (acquisitionDay : Day) (saleDay : Day)
      (gainOrLossBani : Int)
  | pre2024RentalAnd2023LossExtinction_24 (incomeYear : Nat) (uncompensatedCarriedLossBani : Nat)
      (year2023LossBani : Nat)
  | cashRegister2023CreditTo2024Expense_25 (commissioned2023CostBani : Nat)
      (partnerParticipationShareBps : Nat) (ownCarriedCostBani : Nat) (annual2023TaxBeforeCreditBani : Nat)
  | multiVintage70PctSharedCap_27 (incomeYear : Nat) (annualNetGainOrIncomeBani : Nat)
      (vintages : List Art133s27Vintage)
  | redirection3_5Pct2023LegacyCategories_28 (incomeYear : Nat) (category : Art133s28TaxCategory)
      (incomeTaxBani : Nat)
deriving DecidableEq, Repr

/-- Output of `evalArt133SecuritiesAndLosses2022_2024`. A branch fills only the fields it decides. -/
structure Art133SecLoss2022_2024Result where
  obligationsInForceAtRealizationPreserved : Option Bool
  lossExtinguishedDefinitive : Option Bool
  lossCanCarryForward : Option Bool
  appliedBrokerRatePctArt133s22 : Option Nat
  brokerWithholdingTaxExactBani : Option Rat
  cashRegisterPartnerShareBani : Option Rat
  cashRegisterCreditUsed2023ExactBani : Option Rat
  cashRegisterExpenseConverted2024ExactBani : Option Rat
  shared70PctCapExactBani : Option Rat
  totalPriorLossOffsetAppliedExactBani : Option Rat
  definitiveLossExactBani : Option Rat
  lossCarriedToNextYearExactBani : Option Rat
  taxableBaseAfter70PctCapExactBani : Option Rat
  legacy2023RedirectionPermittedArt133s28 : Option Bool
  maxLegacy2023Redirection3_5PctExactBani : Option Rat
deriving DecidableEq, Repr

private def blankSecLoss : Art133SecLoss2022_2024Result :=
  { obligationsInForceAtRealizationPreserved := none
    lossExtinguishedDefinitive := none
    lossCanCarryForward := none
    appliedBrokerRatePctArt133s22 := none
    brokerWithholdingTaxExactBani := none
    cashRegisterPartnerShareBani := none
    cashRegisterCreditUsed2023ExactBani := none
    cashRegisterExpenseConverted2024ExactBani := none
    shared70PctCapExactBani := none
    totalPriorLossOffsetAppliedExactBani := none
    definitiveLossExactBani := none
    lossCarriedToNextYearExactBani := none
    taxableBaseAfter70PctCapExactBani := none
    legacy2023RedirectionPermittedArt133s28 := none
    maxLegacy2023Redirection3_5PctExactBani := none }

private def art133s27Horizon (originYear : Nat) : Nat :=
  if originYear ≤ 2023 then 7 else 5

private def art133s27LastYear (originYear : Nat) : Nat :=
  originYear + art133s27Horizon originYear

private def insertVintage (v : Art133s27Vintage) : List Art133s27Vintage → List Art133s27Vintage
  | [] => [v]
  | w :: ws => if v.originYear ≤ w.originYear then v :: w :: ws else w :: insertVintage v ws

private def sortVintages : List Art133s27Vintage → List Art133s27Vintage
  | [] => []
  | v :: vs => insertVintage v (sortVintages vs)

/-- Outcome of one year's oldest-first loss offset under the shared cap. -/
private structure LossYear where
  used : Rat
  definitive : Rat
  carried : Rat

/-- Offset vintages in list order. What a vintage leaves unused after `year` is definitive in its last
    carry-forward year and is carried otherwise. An expired vintage takes nothing from the cap. -/
private def offsetLosses (year : Nat) : Rat → List Art133s27Vintage → LossYear
  | _, [] => ⟨0, 0, 0⟩
  | cap, v :: vs =>
      let loss : Rat := (v.remainingLossBani : Rat)
      let use : Rat := if art133s27LastYear v.originYear < year then 0 else RatUtil.minRat cap loss
      let rest := offsetLosses year (cap - use) vs
      if art133s27LastYear v.originYear ≤ year then
        ⟨use + rest.used, (loss - use) + rest.definitive, rest.carried⟩
      else
        ⟨use + rest.used, rest.definitive, (loss - use) + rest.carried⟩

/-- Public Gold catalog evaluator for `Fiscal Code Art. 133(22),(24),(25),(27),(28)`.
    - `(22)(a),(c)`: 2022 results keep the obligations in force in 2022. Uncompensated losses through an
      `Art. 96^1(1)` intermediary are definitive whatever their year, and a direct 2022 net loss carries forward.
    - `(22)(b)`: `3%` below 365 holding days and `1%` from 365 days for intermediated gains realized in
      2023–2025 on positions acquired before 2023. Losses follow `Art. 97(8^5)`.
    - `(24)`: pre-2024 rental obligations stay, carried and 2023 rental losses are definitive.
    - `(25)`: the 2023 register cost is shared by participation and the member's own carried sums are added in
      full. The part above 2023 annual tax becomes a real-system expense from 2024.
    - `(27)`: from 2024, pre-2024 (7-year) and later (5-year) losses share one `70%` cap, oldest first.
    - `(28)`: the listed `3.5%` redirections survive only for 2023 income. -/
def evalArt133SecuritiesAndLosses2022_2024 (inp : Art133SecLossScenario) :
    Verdict Art133SecLoss2022_2024Result :=
  match inp with
  | .securitiesResultThrough2022_22ac year intermediated result =>
      if 2022 < year || (!intermediated && year != 2022) then
        .blocked (.outOfScope scopeIdArt133SecuritiesOutsideTransition)
      else
        .value { blankSecLoss with
          obligationsInForceAtRealizationPreserved := if year == 2022 then some true else none
          lossExtinguishedDefinitive := some (decide (result < 0) && intermediated)
          lossCanCarryForward := some (decide (result < 0) && !intermediated) }
  | .intermediatedGainOnPre2023Acquisition_22b acquired sold result =>
      if sold < acquired then
        .blocked (.conflict scopeIdArt133SaleBeforeAcquisition 13322)
      else if day2023Jan1 ≤ acquired || sold < day2023Jan1 || day2026Jan1 ≤ sold then
        .blocked (.outOfScope scopeIdArt133SecuritiesOutsideTransition)
      else
        let longTerm := decide (acquired + 365 ≤ sold)
        let rate : Rate := if longTerm then rate1Pct else rate3Pct
        .value { blankSecLoss with
          lossExtinguishedDefinitive := some (decide (result < 0))
          appliedBrokerRatePctArt133s22 := some (if longTerm then 1 else 3)
          brokerWithholdingTaxExactBani := some (if 0 < result then rate.exactBani result else 0) }
  | .pre2024RentalAnd2023LossExtinction_24 year carried loss2023 =>
      let total := carried + loss2023
      .value { blankSecLoss with
        obligationsInForceAtRealizationPreserved := some (decide (year < 2024))
        lossExtinguishedDefinitive := some (decide (0 < total))
        lossCanCarryForward := some false
        definitiveLossExactBani := some (total : Rat) }
  | .cashRegister2023CreditTo2024Expense_25 cost shareBps ownCarried tax =>
      if shareBps == 0 || 10000 < shareBps then
        .blocked (.conflict scopeIdArt133InvalidPartnerBps 13325)
      else
        let share : Rat := (cost : Rat) * (shareBps : Rat) / 10000
        let available : Rat := share + (ownCarried : Rat)
        let used : Rat := RatUtil.minRat available (tax : Rat)
        .value { blankSecLoss with
          cashRegisterPartnerShareBani := some share
          cashRegisterCreditUsed2023ExactBani := some used
          cashRegisterExpenseConverted2024ExactBani := some (available - used) }
  | .multiVintage70PctSharedCap_27 year net vintages =>
      if year < 2024 then
        .blocked (.outOfScope scopeIdArt133LossOffsetBefore2024)
      else if vintages.any (fun v => decide (year ≤ v.originYear)) then
        .blocked (.conflict scopeIdArt133BadLossVintageYear 13327)
      else
        let cap : Rat := (net : Rat) * rate70Pct.toRat
        let offset := offsetLosses year cap (sortVintages vintages)
        .value { blankSecLoss with
          lossExtinguishedDefinitive := some (decide (0 < offset.definitive))
          lossCanCarryForward := some (decide (0 < offset.carried))
          shared70PctCapExactBani := some cap
          totalPriorLossOffsetAppliedExactBani := some offset.used
          definitiveLossExactBani := some offset.definitive
          lossCarriedToNextYearExactBani := some offset.carried
          taxableBaseAfter70PctCapExactBani := some ((net : Rat) - offset.used) }
  | .redirection3_5Pct2023LegacyCategories_28 year category tax =>
      let ok := year == 2023 && category != .otherIncome
      .value { blankSecLoss with
        legacy2023RedirectionPermittedArt133s28 := some ok
        maxLegacy2023Redirection3_5PctExactBani :=
          if ok then some ((tax : Rat) * ((35 : Rat) / 1000)) else none }

/-!
## 7. Art. 133(23),(26),(29),(30) — 2023–2025 Lease Registration, H2-2023 Notaries & Pre-2025 Real-System Option
-/

/-- Facts for one of `Art. 133(23),(26),(29),(30)`. -/
inductive Art133LeaseOptionScenario where
  | leaseOngoing2023_90DayDeadline_23 (ongoingOn2023Jan1 : Bool) (obligationDay : Day)
  | notaryH2_2023Reporting_26 (transferDay : Day)
  | leaseCoOwnerExemptionPre2025_29 (ongoingOn2025Jan1 : Bool) (registeredBefore2025Jan1 : Option Bool)
  | pre2025RealSystemOptionRenewalAndExit_30 (optionStartYear : Nat) (evaluatedYear : Nat)
      (requestsReversionInEvaluatedYear : Bool)
deriving DecidableEq, Repr

/-- Output of `evalArt133LeasesNotariesAndRealOption2023_2025`. A branch fills only the fields it decides. -/
structure Art133LeaseOptionResult where
  special90DayTermAppliesArt133s23 : Option Bool
  special90DayRegistrationNominalDay : Option Day
  preservesDec31_2023NotaryReportingArt133s26 : Option Bool
  exemptFromCoOwnerHolderDesignationArt133s29 : Option Bool
  realSystemAppliesInEvaluatedYearArt133s30 : Option Bool
  realSystemAutoRenewedForTwoYearsArt133s30 : Option Bool
  reversionAllowedInEvaluatedYearArt133s30 : Option Bool
  reversionD212DeadlineDayArt133s30 : Option Day
deriving DecidableEq, Repr

private def blankLeaseOption : Art133LeaseOptionResult :=
  { special90DayTermAppliesArt133s23 := none
    special90DayRegistrationNominalDay := none
    preservesDec31_2023NotaryReportingArt133s26 := none
    exemptFromCoOwnerHolderDesignationArt133s29 := none
    realSystemAppliesInEvaluatedYearArt133s30 := none
    realSystemAutoRenewedForTwoYearsArt133s30 := none
    reversionAllowedInEvaluatedYearArt133s30 := none
    reversionD212DeadlineDayArt133s30 := none }

/-- Public Gold catalog evaluator for `Fiscal Code Art. 133(23),(26),(29),(30)` (+ `Art. 122(3)`, `CPF Art. 75`).
    - `(23)`: day 90 after a registration obligation arising from `2023-01-01` on a lease ongoing that day.
      The day is nominal, because the holiday calendar in the corpus starts in 2025.
    - `(26)`: keeps the notary reporting rules of `2023-12-31` for transfers in the second half of 2023.
    - `(29)`: no co-owner designation for leases ongoing on `2025-01-01` and registered before that day.
    - `(30)`: applies from 2025 income (`OUG 128/2024 Art. II(2)`). A pre-2025 option renews every 2 years
      unless the taxpayer reverts in the first year after a period ends, through the D212 for that year.
      That filing deadline is returned whenever reversion is possible. -/
def evalArt133LeasesNotariesAndRealOption2023_2025 (inp : Art133LeaseOptionScenario) :
    Verdict Art133LeaseOptionResult :=
  match inp with
  | .leaseOngoing2023_90DayDeadline_23 ongoing day =>
      if !ongoing then
        .value { blankLeaseOption with special90DayTermAppliesArt133s23 := some false }
      else if day < day2023Jan1 then
        .blocked (.outOfScope scopeIdArt133LeaseObligationBefore2023)
      else
        .value { blankLeaseOption with
          special90DayTermAppliesArt133s23 := some true
          special90DayRegistrationNominalDay := some (day + 90) }
  | .notaryH2_2023Reporting_26 day =>
      .value { blankLeaseOption with
        preservesDec31_2023NotaryReportingArt133s26 :=
          some (decide (day2023Jul1 ≤ day) && decide (day ≤ day2023Dec31)) }
  | .leaseCoOwnerExemptionPre2025_29 ongoing registered =>
      match ongoing, registered with
      | true, none => .blocked (.missing [.transitionalAct missingLeaseRegistrationBefore2025])
      | _, _ =>
          .value { blankLeaseOption with
            exemptFromCoOwnerHolderDesignationArt133s29 := some (ongoing && registered == some true) }
  | .pre2025RealSystemOptionRenewalAndExit_30 start year requestsReversion =>
      if 2025 ≤ start || year < 2025 then
        .blocked (.conflict scopeIdArt133InvalidRealOptionYear 13330)
      else
        let elapsed : Nat := year - start
        let reverts : Bool := elapsed % 2 == 0 && requestsReversion
        let result : Art133LeaseOptionResult := { blankLeaseOption with
          realSystemAppliesInEvaluatedYearArt133s30 := some (!reverts)
          realSystemAutoRenewedForTwoYearsArt133s30 := some (decide (2 ≤ elapsed) && !reverts)
          reversionAllowedInEvaluatedYearArt133s30 := some (elapsed % 2 == 0) }
        if elapsed % 2 == 0 then
          Core.Verdict.bind (d212AnnualDueDateVerdict (year : Int)) fun due =>
            .value { result with reversionD212DeadlineDayArt133s30 := some due }
        else .value result

/-!
## 8. Art. 133(31)-(35) — OUG 138/2024 Dismemberment Transitions & 2025 Tourist-Room Loss Extinction
-/

/-- Facts for one branch of `Art. 133(31)-(35)`. -/
inductive Art133DismemberTouristScenario where
  | suspensiveDismembermentReceipt_31_33 (receiptDay : Day) (payerKeepsAccounts : Option Bool)
  | independentTouristLetting2025LossExtinction_34 (incomeYear : Nat) (uncompensatedCarriedLossBani : Nat)
      (year2025LossBani : Nat)
  | personalHomeTouristRooms2025LossExtinction_35 (incomeYear : Nat) (year2025LossBani : Nat)
deriving DecidableEq, Repr

/-- Output of `evalArt133DismembermentAndTourist2024_2026`. A branch fills only the fields it decides. -/
structure Art133DismemberTouristResult where
  beneficiaryDeclaresAndPaysArt111_6s1To6s3 : Option Bool
  payerWithholdsArt111_6s4To6s7 : Option Bool
  specialQ4_2024DeclarationAndPaymentDueDay : Option Day
  preserves2025TaxationRules : Option Bool
  totalDefinitiveExtinguishedLossBani : Option Nat
  lossCanCarryForwardTo2026 : Option Bool
deriving DecidableEq, Repr

private def dismembermentDuty (beneficiary payer : Bool) (due : Option Day) :
    Art133DismemberTouristResult :=
  { beneficiaryDeclaresAndPaysArt111_6s1To6s3 := some beneficiary
    payerWithholdsArt111_6s4To6s7 := some payer
    specialQ4_2024DeclarationAndPaymentDueDay := due
    preserves2025TaxationRules := none
    totalDefinitiveExtinguishedLossBani := none
    lossCanCarryForwardTo2026 := none }

private def tourist2025Loss (year lossBani : Nat) : Verdict Art133DismemberTouristResult :=
  if year != 2025 then
    .blocked (.outOfScope scopeIdArt133TouristYearNot2025)
  else
    .value {
      beneficiaryDeclaresAndPaysArt111_6s1To6s3 := none
      payerWithholdsArt111_6s4To6s7 := none
      specialQ4_2024DeclarationAndPaymentDueDay := none
      preserves2025TaxationRules := some true
      totalDefinitiveExtinguishedLossBani := some lossBani
      lossCanCarryForwardTo2026 := some false }

/-- Public Gold catalog evaluator for `Fiscal Code Art. 133(31),(32),(33),(34),(35)` (+ `OUG 138/2024`, `CPF Art. 75`).
    - `(33)`: for suspensive dismemberment income received in Q4 2024 the beneficiary declares and pays
      by `2025-04-25`, whoever pays it.
    - `(31)`: from 2025 the beneficiary keeps the `Art. 111(6^1)-(6^3)` duties when the payer keeps no accounts.
    - `(32)`: a payer that keeps accounts withholds under `Art. 111(6^4)-(6^7)` only for income paid from
      `2025-01-01` (`OUG 138/2024 Art. VII(2)`).
    - `(34)`: 2025 independent tourist letting keeps the 2025 rules. Carried and 2025 losses are definitive.
    - `(35)`: personal-home tourist rooms keep the 2025 rules. The 2025 loss is definitive. -/
def evalArt133DismembermentAndTourist2024_2026 (inp : Art133DismemberTouristScenario) :
    Verdict Art133DismemberTouristResult :=
  match inp with
  | .suspensiveDismembermentReceipt_31_33 day payerKeepsAccounts =>
      if day < day2024Oct1 then
        .blocked (.outOfScope scopeIdArt133DismembermentBeforeQ4_2024)
      else if day < day2025Jan1 then
        Core.Verdict.bind (nextWorkingDayVerdict day2025Apr25) fun due =>
          .value (dismembermentDuty true false (some due))
      else
        match payerKeepsAccounts with
        | none => .blocked (.missing [.transitionalAct missingPayerAccountingDuty])
        | some payer => .value (dismembermentDuty (!payer) payer none)
  | .independentTouristLetting2025LossExtinction_34 year carried loss =>
      tourist2025Loss year (carried + loss)
  | .personalHomeTouristRooms2025LossExtinction_35 year loss =>
      tourist2025Loss year loss

/-!
## 9. Universal Lean Kernel Proofs & Regression Theorems
-/

/-- Universal conservation for `Art. 133(25)`: 2023 cash-register tax credit + 2024 converted deductible
    expense equals the partner's exact available cash-register cost. -/
theorem art133s25_credit_plus_converted_expense_conservation (available tax2023 : Rat) :
    let used := RatUtil.minRat available tax2023
    used + (available - used) = available ∧ used ≤ tax2023 := by
  exact ⟨by rw [Rat.add_comm, Rat.sub_add_cancel], RatUtil.minRat_le_right _ _⟩

/-- Universal `Art. 133(15)-(16)` cumulative bonus bound: when `estimated ≤ annual`, dual 5% bonuses
    never exceed 10% of annual 2018 tax. -/
theorem art133s16_dual_bonus_at_most_10pct (annual est : Nat) (hle : est ≤ annual) :
    (annual : Rat) * rate5Pct.toRat + (est : Rat) * rate5Pct.toRat ≤ (annual : Rat) * rate10Pct.toRat := by
  dsimp [rate5Pct, rate10Pct, Rate.toRat]
  have h : (est : Rat) ≤ (annual : Rat) := by exact_mod_cast hle
  grind

/-- Universal `Art. 133(27)` horizon rule: pre-2024 losses keep 7 years; 2024+ losses use 5 years. -/
theorem art133s27_horizon_split (y : Nat) :
    (y ≤ 2023 → art133s27Horizon y = 7) ∧ (2024 ≤ y → art133s27Horizon y = 5) := by
  constructor
  · intro h; simp [art133s27Horizon, h]
  · intro h
    have hnot : ¬(y ≤ 2023) := by omega
    simp [art133s27Horizon, hnot]

private def totalLoss : List Art133s27Vintage → Rat
  | [] => 0
  | v :: vs => (v.remainingLossBani : Rat) + totalLoss vs

/-- Universal `Art. 133(27)` offset: every leu of loss is used, definitive or carried, and the offset
    never exceeds the shared cap. -/
theorem art133s27_offset_conserves_loss_within_cap (year : Nat) (vs : List Art133s27Vintage) :
    ∀ cap : Rat, 0 ≤ cap →
      (offsetLosses year cap vs).used + (offsetLosses year cap vs).definitive +
          (offsetLosses year cap vs).carried = totalLoss vs ∧
        (offsetLosses year cap vs).used ≤ cap := by
  induction vs with
  | nil => intro cap hcap; simp only [offsetLosses, totalLoss]; grind
  | cons v vs ih =>
      intro cap hcap
      have huse : 0 ≤ cap - (if art133s27LastYear v.originYear < year then 0
          else RatUtil.minRat cap (v.remainingLossBani : Rat)) := by
        apply RatUtil.sub_nonneg_of_le
        split
        · exact hcap
        · exact RatUtil.minRat_le_left _ _
      have h := ih _ huse
      simp only [offsetLosses, totalLoss]
      split <;> grind

private def legacy? (s : Art133LegacyScenario) : Option (Art133LegacyOutcome × Option Bani) :=
  match evalArt133Legacy2015_2018Commencement s with
  | .value r => some (r.outcome, r.computedTaxArt66Bani)
  | _ => none

/-- Paragraph scopes of `Art. 133(1)-(12)`: years outside `(1)`/`(9)`, both ends of the `5%` dividend
    window, and deposits constituted after the 2018 cutover. -/
theorem art133_legacy_regressions :
    legacy? (.fiscalYear2015Obligations_1 2014) = some (.outsideTransitionalParagraph, none) ∧
    legacy? (.fiscalYear2015Obligations_1 2015) = some (.governedByPriorLawInForceAtRealization, none) ∧
    legacy? (.fiscalYear2017Obligations_9 2016) = some (.outsideTransitionalParagraph, none) ∧
    legacy? (.fixedAssetArt68_4e_5 (ymd 2011 12 31)) = some (.excludedPreCutoverAssetOrLoss, none) ∧
    legacy? (.fixedAssetArt68_4e_5 (ymd 2012 1 1)) = some (.governedByNewTransitionalProvision, none) ∧
    legacy? (.dividend5PctFrom2016_8 (ymd 2015 12 31) 1000000) =
      some (.governedByPriorLawInForceAtRealization, none) ∧
    legacy? (.dividend5PctFrom2016_8 (ymd 2016 1 1) 1000000) =
      some (.governedByNewTransitionalProvision, some 50000) ∧
    legacy? (.dividend5PctFrom2016_8 (ymd 2023 1 2) 1000000) = some (.outsideTransitionalParagraph, none) ∧
    legacy? (.pre2018DepositOrLoanInterest10Pct_11 (ymd 2017 12 31) (ymd 2018 1 1) 400000) =
      some (.governedByNewTransitionalProvision, some 40000) ∧
    legacy? (.pre2018DepositOrLoanInterest10Pct_11 (ymd 2018 1 1) (ymd 2018 6 1) 400000) =
      some (.outsideTransitionalParagraph, none) := by
  decide +kernel

private def filing? (s : Art133FilingScenario) (p : Art133Filing2017_2018Result → Bool) : Bool :=
  match evalArt133Filing2017_2018AndBonuses s with
  | .value r => p r
  | _ => false

/-- `Art. 133(13)-(19)`: 2017 income at `16%`, 2018 income at `10%`, cumulative bonuses, and a bonus that
    stays determined when a fact about the other one is unknown. -/
theorem art133_filing_regressions :
    filing? (.year2017FilingAndAnafAssessment_13 (ymd 2018 7 15) 1000000 200000 28000) (fun r =>
      r.filedWithinJuly15_2018Deadline == some true && r.sourceTaxableBaseAfterCarriedLossBani == some 800000 &&
      r.netSourceTaxAfterDttReliefExactBani == some 100000) = true ∧
    filing? (.year2018SelfDeterminationWithLossAndDtt_18_19 1000000 200000 30000) (fun r =>
      r.statutoryD212DeadlineDay == none && r.netSourceTaxAfterDttReliefExactBani == some 50000) = true ∧
    filing? (.year2018FilingEstimatedAndBonuses_14_16 (ymd 2018 7 15) (some true) 1000000
        (some (.paidInFullOn (ymd 2019 3 15))) 1000000 (some (.paidInFullOn (ymd 2018 12 15))) true) (fun r =>
      r.bothBonusesCumulativeArt133s16 == some true && r.bonusA5PctGrantedByAnafArt133s15c == some true &&
      r.totalBonificationExactBani == some 100000 && r.netAnnualTaxAfterBonusesExactBani == some 900000) = true ∧
    filing? (.year2018FilingEstimatedAndBonuses_14_16 (ymd 2018 7 16) none 1000000
        none 1000000 (some (.paidInFullOn (ymd 2018 12 10))) false) (fun r =>
      r.bonusA5PctElectronicStatus == some .denied && r.totalBonificationExactBani == some 50000) = true ∧
    filing? (.year2018FilingEstimatedAndBonuses_14_16 (ymd 2018 7 10) none 1000000
        (some (.paidInFullOn (ymd 2019 3 10))) 1000000 (some (.paidInFullOn (ymd 2018 12 16))) false) (fun r =>
      r.bonusA5PctElectronicStatus == some .needsEvidence &&
      r.bonusB5PctAdvancePaymentStatus == some .denied && r.totalBonificationExactBani == none) = true := by
  decide +kernel

private def transition? (s : Art133TransitionScenario) (p : Art133Transition2020_2022Result → Bool) : Bool :=
  match evalArt133Transition2020_2022 s with
  | .value r => p r
  | _ => false

/-- `Art. 133(15^2)-(15^7),(20),(21)` boundaries. -/
theorem art133_transition_regressions :
    transition? (.art68s7_1OperationsFrom2021_15s2 (ymd 2021 2 1) true) (fun r => !r.transitionalRuleApplies) = true ∧
    transition? (.art92AndPre2021DerivativeLosses_15s5 (ymd 2020 12 31)) (fun r =>
      r.pre2021DerivativeLossDefinitive == some true) = true ∧
    transition? (.cashRegister2020TaxCredit_15s6 (ymd 2020 12 31) 100000 150000) (fun r =>
      r.deductibleCashRegisterCredit2020Bani == some 100000 &&
      r.undeductedCashRegisterCost2020Bani == some 50000) = true ∧
    transition? (.cashRegister2020TaxCredit_15s6 (ymd 2021 1 1) 100000 150000) (fun r =>
      !r.transitionalRuleApplies && r.deductibleCashRegisterCredit2020Bani == none) = true ∧
    transition? (.association2021ReturnAndNoticeDeadline_15s7 2022) (fun r => r.specialDeadlineDay == none) = true ∧
    transition? (.touristRooms2022MandatoryNorms_21 4 true) (fun r =>
      r.mandatoryIncomeNormsIn2022Art133s21 == some true) = true ∧
    transition? (.touristRooms2022MandatoryNorms_21 5 true) (fun r =>
      r.mandatoryIncomeNormsIn2022Art133s21 == some false) = true := by
  decide +kernel

private def secLoss? (s : Art133SecLossScenario) (p : Art133SecLoss2022_2024Result → Bool) : Bool :=
  match evalArt133SecuritiesAndLosses2022_2024 s with
  | .value r => p r
  | _ => false

/-- `Art. 133(22),(24),(25),(27),(28)`: the 365-day boundary, a member's carried register sums kept whole,
    and a 2019 loss whose last offset year is 2026. -/
theorem art133_securities_and_loss_regressions :
    secLoss? (.securitiesResultThrough2022_22ac 2021 true (-500)) (fun r =>
      r.lossExtinguishedDefinitive == some true && r.lossCanCarryForward == some false) = true ∧
    secLoss? (.securitiesResultThrough2022_22ac 2022 false (-500)) (fun r =>
      r.lossExtinguishedDefinitive == some false && r.lossCanCarryForward == some true) = true ∧
    secLoss? (.intermediatedGainOnPre2023Acquisition_22b (ymd 2022 6 1) (ymd 2023 5 31) 1000000) (fun r =>
      r.brokerWithholdingTaxExactBani == some 30000) = true ∧
    secLoss? (.intermediatedGainOnPre2023Acquisition_22b (ymd 2022 6 1) (ymd 2023 6 1) 1000000) (fun r =>
      r.brokerWithholdingTaxExactBani == some 10000) = true ∧
    secLoss? (.cashRegister2023CreditTo2024Expense_25 400000 5000 100000 120000) (fun r =>
      r.cashRegisterPartnerShareBani == some 200000 && r.cashRegisterCreditUsed2023ExactBani == some 120000 &&
      r.cashRegisterExpenseConverted2024ExactBani == some 180000) = true ∧
    secLoss? (.multiVintage70PctSharedCap_27 2026 1000000
        [⟨2024, 400000⟩, ⟨2018, 200000⟩, ⟨2019, 500000⟩]) (fun r =>
      r.shared70PctCapExactBani == some 700000 && r.totalPriorLossOffsetAppliedExactBani == some 700000 &&
      r.definitiveLossExactBani == some 200000 && r.lossCarriedToNextYearExactBani == some 200000 &&
      r.taxableBaseAfter70PctCapExactBani == some 300000) = true ∧
    secLoss? (.multiVintage70PctSharedCap_27 2026 100000 [⟨2019, 500000⟩]) (fun r =>
      r.definitiveLossExactBani == some 430000 && r.lossCanCarryForward == some false) = true ∧
    evalArt133SecuritiesAndLosses2022_2024 (.multiVintage70PctSharedCap_27 2023 1000000 [⟨2020, 500000⟩]) =
      .blocked (.outOfScope scopeIdArt133LossOffsetBefore2024) := by
  decide +kernel

private def leaseOption? (s : Art133LeaseOptionScenario) (p : Art133LeaseOptionResult → Bool) : Bool :=
  match evalArt133LeasesNotariesAndRealOption2023_2025 s with
  | .value r => p r
  | _ => false

/-- `Art. 133(23),(29),(30)`: day 90, no registration question for a lease that had ended, and the
    initial period of an option not reported as a renewal. -/
theorem art133_lease_and_option_regressions :
    leaseOption? (.leaseOngoing2023_90DayDeadline_23 true (ymd 2023 1 1)) (fun r =>
      r.special90DayRegistrationNominalDay == some (ymd 2023 4 1)) = true ∧
    leaseOption? (.leaseCoOwnerExemptionPre2025_29 false none) (fun r =>
      r.exemptFromCoOwnerHolderDesignationArt133s29 == some false) = true ∧
    leaseOption? (.pre2025RealSystemOptionRenewalAndExit_30 2024 2025 true) (fun r =>
      r.realSystemAppliesInEvaluatedYearArt133s30 == some true &&
      r.realSystemAutoRenewedForTwoYearsArt133s30 == some false &&
      r.reversionAllowedInEvaluatedYearArt133s30 == some false) = true ∧
    leaseOption? (.pre2025RealSystemOptionRenewalAndExit_30 2024 2026 true) (fun r =>
      r.realSystemAppliesInEvaluatedYearArt133s30 == some false &&
      r.reversionD212DeadlineDayArt133s30 == some (ymd 2027 5 25)) = true := by
  decide +kernel

private def dismember? (s : Art133DismemberTouristScenario) (p : Art133DismemberTouristResult → Bool) : Bool :=
  match evalArt133DismembermentAndTourist2024_2026 s with
  | .value r => p r
  | _ => false

/-- `Art. 133(31)-(35)`: payer withholding starts on `2025-01-01`, not on `2024-12-05`. -/
theorem art133_dismemberment_and_tourist_regressions :
    dismember? (.suspensiveDismembermentReceipt_31_33 (ymd 2024 12 20) (some true)) (fun r =>
      r.payerWithholdsArt111_6s4To6s7 == some false && r.beneficiaryDeclaresAndPaysArt111_6s1To6s3 == some true &&
      r.specialQ4_2024DeclarationAndPaymentDueDay == some (ymd 2025 4 25)) = true ∧
    dismember? (.suspensiveDismembermentReceipt_31_33 (ymd 2025 1 1) (some true)) (fun r =>
      r.payerWithholdsArt111_6s4To6s7 == some true && r.beneficiaryDeclaresAndPaysArt111_6s1To6s3 == some false &&
      r.specialQ4_2024DeclarationAndPaymentDueDay == none) = true ∧
    dismember? (.independentTouristLetting2025LossExtinction_34 2025 300000 200000) (fun r =>
      r.totalDefinitiveExtinguishedLossBani == some 500000 && r.lossCanCarryForwardTo2026 == some false) = true ∧
    evalArt133DismembermentAndTourist2024_2026 (.personalHomeTouristRooms2025LossExtinction_35 2024 200000) =
      .blocked (.outOfScope scopeIdArt133TouristYearNot2025) := by
  decide +kernel

end RoFiscal.L2.Art133_Gold
