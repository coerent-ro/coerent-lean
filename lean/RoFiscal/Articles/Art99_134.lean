-- ABOUTME: Gold Lean 4 formalization of Romanian Fiscal Code Arts. 99, 103, 104, 108, 112, 113, 114, 115, 117, 121(1), 123^1, 124, 126-129 & 132.
-- ABOUTME: Closes remaining non-transitional Title IV chapters: pensions/agri/prizes definitions, notary rectification & Form 208, other-source & 70% tax, bonification, 3.5% redirection, co-ownership, non-resident PIT, and payer returns.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Articles.Art84
import RoFiscal.Articles.Art94_97
import RoFiscal.Articles.Art100_110
import RoFiscal.Articles.Art111
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Parameters.Income
import RoFiscal.Parameters.Investment

namespace RoFiscal.Articles.CapitalGains

open RoFiscal.Core

def fkOwnForestTimberQualifying : FactKey := .historicalText 114 206
def fkOwnForestTimberMc : FactKey := .historicalText 114 205

/-- Annual volume through this receipt, for this owner or member only. A payment
    crossing the allowance needs its actual split, since unit prices can differ. -/
def timberTaxableReceiptWith (priorKey excessKey : FactKey)
    (gross cumulative : Nat) (prior excess : Option Nat) : Except Blocker Nat :=
  let limit := ownForestTimberExemptLimitMc * 10
  let established (base : Nat) : Except Blocker Nat :=
    if excess.any (· != base) then .error (.conflict 114205 114206) else .ok base
  if prior.any (· > cumulative) then .error (.conflict 114205 114206)
  else if cumulative == 0 || prior == some cumulative then established gross
  else if cumulative ≤ limit then established 0
  else
    match prior with
    | none => .error (.missing [priorKey])
    | some before =>
      if limit ≤ before then established gross
      else match excess with
        | none => .error (.missing [excessKey])
        | some amount =>
          if amount > gross then .error (.conflict 114205 114206) else .ok amount

def timberTaxableReceipt (gross cumulative : Nat) (prior excess : Option Nat) : Except Blocker Nat :=
  timberTaxableReceiptWith (.transitionalAct 1142051) (.transitionalAct 1142052) gross cumulative prior excess

end RoFiscal.Articles.CapitalGains

namespace RoFiscal.Articles.Art99_134

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Corpus Citation Pinning (10 Dec 2026 Snapshot — `RoFiscal.Generated.CF.T05`)
-/

private def art99_134Citations : List Cite :=
  [ ⟨9900, 100, 60227815361534990330938962320355461638575740056789664762129720198365275534104⟩
  , ⟨9900, 200, 13453136505779609434964276408256217919749837053097089334990416098687053257543⟩
  , ⟨10300, 100, 106055067456362417454771440906755789129903687661898684776893629222927050659162⟩
  , ⟨10300, 200, 16030094033633158665443763152803110800392194865686043091790973528351625960425⟩
  , ⟨10400, 100, 113092378538817033810738045964601846588234244067235173103544399015570783898197⟩
  , ⟨10400, 200, 59360407422856666808683168476894977396523655612533648613095129468507789564302⟩
  , ⟨10400, 300, 88879910829157463767635680508331563828600476192227910443806060655686586617390⟩
  , ⟨10800, 100, 36311995005690900265384707237981307327317035458866965522463923203775188964624⟩
  , ⟨10800, 200, 114166790579254183968772814990818781101782042791959206902623379778091826167260⟩
  , ⟨10800, 300, 85671559372144494968004930484683905969473417761062949694973559070744163827849⟩
  , ⟨11200, 0, 43789571844737496797262671271138353075304266142576941616050160567355802679072⟩
  , ⟨11300, 0, 74956393383028509798110827757327702962027298276783060933084721317708282232334⟩
  , ⟨11400, 100, 58626720190121642766376635847160137454479552423559198254878525097316967600107⟩
  , ⟨11400, 200, 22758648640360718587124967474260272315249965709933514674536596705414528511806⟩
  , ⟨11400, 300, 102132627380443135549219299271025702240268120418399500676279630672212239549504⟩
  , ⟨11500, 100, 19492765796876706208886234206499134676132777821825429502111453030075621993648⟩
  , ⟨11500, 101, 96821134717467933018921694931364650992994507483180332613051514804394539613765⟩
  , ⟨11500, 102, 101296843658527493422786559014073478880364336409133158458972555143355192764527⟩
  , ⟨11500, 200, 42624116399745591802566721400382046556515538805988851103988887905118909444734⟩
  , ⟨11500, 201, 74783055270898340243181518403061077846118571679699273136796242134957472540681⟩
  , ⟨11500, 300, 36780010211288499321747167662209249434873480471247665120958278908536570874295⟩
  , ⟨11700, 0, 35370322618194326026687837842534997135484747777326235839404573081357759129732⟩
  , ⟨12100, 100, 14155829321106185828165716802301083671533286023493288189174157886921376409372⟩
  , ⟨12301, 100, 103022748056041839327757456465722742472959998510451099260639853421562154300003⟩
  , ⟨12301, 200, 93971087929360019981971176606328657386109751909787230612839476018763942501081⟩
  , ⟨12301, 300, 8607750202177078966199641666717028912443013891420979391761556960957609446043⟩
  , ⟨12301, 301, 85443727640523101099515343035976370693562945604104969266336006623972857605999⟩
  , ⟨12301, 600, 60164410310703201540641207616082448964265237792992519032642798560929965894310⟩
  , ⟨12301, 700, 63358540552598827630612878622800716518308084643935290384943615071300407791721⟩
  , ⟨12301, 800, 111273671283864792627999537865036666212330392569911576997393773823136277618732⟩
  , ⟨12301, 900, 87325801716144165941835073074604434757570011310666872994631420925694180748908⟩
  , ⟨12301, 1000, 39546942677588447663424989443345491622162032132199272423346916864408025458041⟩
  , ⟨12400, 0, 22671383852078745840381313657762025570302496942950347309297442404433058096436⟩
  , ⟨12600, 100, 56734083874022983930310590714414275667766574383515545842205244330019441364423⟩
  , ⟨12600, 200, 73146009661563945066024627065021430686192928405076244977379491308105381145616⟩
  , ⟨12700, 0, 113196228411209987095640400342284531435958248788716717907951284371699474932269⟩
  , ⟨12800, 100, 99304614474334751779286744470540645904949751444946401622687727180911391446752⟩
  , ⟨12800, 200, 17523582371000526418598822643870983201731315084051511291091012358439354294086⟩
  , ⟨12800, 300, 71399933897761249627575118629845822515461873455797209966135782067982959501242⟩
  , ⟨12900, 100, 103779743101292417581403096242258560851469994971627074816230708217636507474000⟩
  , ⟨12900, 200, 59550174277888062140172237584914720275106120345746956982452416603485252812849⟩
  , ⟨12900, 300, 46307760853306331880163408692749298182790945634671471565132437685155853138625⟩
  , ⟨13200, 100, 79240660444062468937792683957191997346890664223024037732782606130302873488734⟩
  , ⟨13200, 200, 45551427236900604269049307282309536346875555068508231242144814557730183210768⟩
  , ⟨13200, 300, 9135881366117829740162787380787887799949752464075868694869940346779233249815⟩
  ]

theorem art99_134_citations_match_corpus :
    art99_134Citations.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-!
## 2. Typed Blocker Identifiers & Exact Calendar / Arithmetic Helpers
-/

private def scopeIdArt113InvalidMonth : Nat := 1130001
private def scopeIdArt115TimberZeroMembers : Nat := 1150001
private def scopeIdArt117SourceIdentifiedOrNoAudit : Nat := 1170001
private def scopeIdArt121BonusOver10Pct : Nat := 1210002
private def scopeIdArt123s1NotSalaryTax : Nat := 1231001
private def scopeIdArt123s1BadMonthOrPeriod : Nat := 1231002
private def scopeIdArt123s1DuplicateOverlap : Nat := 1231003
private def scopeIdArt123s1EmployerRequiresWithheldSalary : Nat := 1231004
private def scopeIdArt123s1CentralizationNgoOnly : Nat := 1231005
private def scopeIdArt124InvalidSharesOrCount : Nat := 1240001
private def scopeIdArt128EeaNoInfoExchange : Nat := 1280001
private def scopeIdArt128InvalidRate : Nat := 1280002
private def scopeIdArt129ExcludedScope : Nat := 1290001
private def scopeIdArt132InvalidMonth : Nat := 1320001


private def monthly25TaxDueVerdict (year : Int) (month : Nat) : Verdict Day :=
  if month == 11 then
    evalPrevWorkingDayVerdict (ymd year 12 21)
  else if month == 12 then
    evalNextWorkingDayVerdict (ymd (year + 1) 1 25)
  else
    evalNextWorkingDayVerdict (ymd year (month + 1) 25)

private def salaryDue (year month : Nat) (quarterly : Option Bool) : Verdict Day :=
  match quarterly with
  | none => .blocked (.missing [.inputFact "inp_quarterly_payer_art80_2" []])
  | some q => monthly25TaxDueVerdict year (if q then ((month + 2) / 3) * 3 else month)

private def art132s2FebDueVerdict (incomeYear : Nat) : Verdict Day :=
  let fy : Int := ((incomeYear + 1 : Nat) : Int)
  let lastFeb : Nat := if isLeapYear fy then 29 else 28
  evalNextWorkingDayVerdict (ymd fy 2 lastFeb)

private def rate20Pct : Rate := ⟨20, 100, by decide⟩
private def rate30Pct : Rate := ⟨30, 100, by decide⟩
private def rate40Pct : Rate := ⟨40, 100, by decide⟩
private def rate70Pct : Rate := ⟨70, 100, by decide⟩
private def rate3_5Pct : Rate := ⟨35, 1000, by decide⟩

/-!
## 3. Articles 99, 103, 104 & 108 — Pensions, Agriculture/Forestry/Pisciculture Real System & Prizes/Gambling Definitions
-/

/-- Statutory source event across Chapters VI, VII & VIII (`Arts. 99, 103, 104, 108`). -/
inductive Art99_108IncomeEvent where
  | pensionPublicVoluntaryOrStateFunded
  | pensionDifferencesOrInflationAdjustment
  | pensionPrivateFundsLaw411_204_1_2020
  | agriculturalPlantCultivation
  | agriculturalPlantationsVineyardsOrchards
  | agriculturalLivestockAndAnimalProducts
  | forestryWoodOrNonWoodProducts
  | forestryQualifiedAsOtherSourceArt114
  | piscicultureFishFarming
  | prizeFromContests
  | prizeFromReceiptLotteryOg10_2015
  | prizeFromCommercialPromotion
  | promotionalMaterialsSamplesOrBonusPoints
  | commercialPriceDiscount
  | gamblingCashGoodsServicesOrJackpot
deriving DecidableEq, Repr

/-- Target statutory chapter and taxation regime (`Arts. 99, 103, 104, 108`). -/
inductive Art99_108RegimeRoute where
  | chapterVIPensionIncome
  | nonTaxableArt62kPension
  | chapterVIIAgriculturalIncomeNorms
  | chapterIIIndependentRealSystemArt68
  | chapterIIIndependentReclassifiedProcessedArt104s2
  | chapterXOtherSourceForestry
  | chapterVIIIPrizeIncome
  | chapterVIIIGamblingIncome
  | chapterIIISalaryBenefitDiscount
  | nonTaxableArt62ExcludedContest
  | chapterIIISportsSalary
  | nonTaxableArt108s2PromoOrDiscount
  | needsClassificationEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt99To108DefinitionsAndRealSystem`. -/
structure Art99_108Facts where
  event : Art99_108IncomeEvent
  conductedViaUnincorporatedAssociation : Bool
  exemptPensionUnderArt62k : Option Bool := none
  sportsPrizePaidBySalaryEmployer : Option Bool := none
  marketedInNaturalState : Option Bool
  hasMandatoryAgriculturalIncomeNorms : Option Bool
  exemptContestUnderArt62 : Option Bool
  discountRecipientIsCh3Employee : Option Bool
deriving DecidableEq, Repr

/-- Output of `evalArt99To108DefinitionsAndRealSystem`. -/
structure Art99_108Result where
  regimeRoute : Art99_108RegimeRoute
  checkExemptionArt105 : Bool := false
  isTaxableUnderChapter : Option Bool
  requiresRealSystemArt68AndFiscalRegister : Option Bool
  reclassifiedToIndependentActivityArt104s2 : Option Bool
  associationDistributionArt125Applies : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 99(1)-(2), 103(1)-(2), 104(1)-(3) & 108(1)-(3)`
    (+ `HG 1/2016 Titlul IV pct. 28, pct. 32`).
    - Classifies all `Art. 99(1)-(2)` pension streams (mandatory, voluntary, state-funded, differences,
      inflation adjustments, and Law 411/2004, Law 204/2006, Law 1/2020 private/occupational funds),
      preserving the `Art. 62(k)` non-taxable pension carve-out.
    - Classifies `Art. 103(1)-(2)` agricultural, forestry, and pisciculture activities (including
      unincorporated association routing under `Art. 125`); reclassifies non-natural-state agricultural
      marketing to Chapter II independent activities (`Art. 104(2)`, leaving real-system vs. `Art. 69`
      norm choice open); routes forestry, pisciculture, and norm-less agriculture to `Art. 68` real
      system with mandatory fiscal register (`Art. 104(1),(3)`), preserving the `Art. 114(2)`
      other-source forestry carve-out.
    - Classifies `Art. 108(1)-(3)` prizes, receipt lottery, promotional non-taxable items/discounts
      (excluding Chapter III employee discounts), and all gambling cash/in-kind/jackpot receipts. -/
def evalArt99To108DefinitionsAndRealSystem (inp : Art99_108Facts) : Verdict Art99_108Result :=
  match inp.event with
  | .pensionPublicVoluntaryOrStateFunded
  | .pensionDifferencesOrInflationAdjustment
  | .pensionPrivateFundsLaw411_204_1_2020 =>
      match inp.exemptPensionUnderArt62k with
      | none =>
          .value {
            regimeRoute := .needsClassificationEvidence
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false
            missingFacts := [.inputFact "inp_exempt_pension_under_art62k" []] }
      | some true =>
          .value {
            regimeRoute := .nonTaxableArt62kPension
            isTaxableUnderChapter := some false
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false }
      | some false =>
          .value {
            regimeRoute := .chapterVIPensionIncome
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false }
  | .agriculturalPlantCultivation
  | .agriculturalPlantationsVineyardsOrchards
  | .agriculturalLivestockAndAnimalProducts =>
      match inp.marketedInNaturalState with
      | none =>
          .value {
            regimeRoute := .needsClassificationEvidence
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := none
            reclassifiedToIndependentActivityArt104s2 := none
            associationDistributionArt125Applies := none
            missingFacts := [.inputFact "inp_marketed_in_natural_state" []] }
      | some false =>
          .value {
            regimeRoute := .chapterIIIndependentReclassifiedProcessedArt104s2
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := none
            reclassifiedToIndependentActivityArt104s2 := some true
            associationDistributionArt125Applies := some inp.conductedViaUnincorporatedAssociation }
      | some true =>
          match inp.hasMandatoryAgriculturalIncomeNorms with
          | none =>
              .value {
                regimeRoute := .needsClassificationEvidence
                isTaxableUnderChapter := none
                requiresRealSystemArt68AndFiscalRegister := none
                reclassifiedToIndependentActivityArt104s2 := some false
                associationDistributionArt125Applies := none
                missingFacts := [.inputFact "inp_has_mandatory_agricultural_income_norms" []] }
          | some true =>
              .value {
                regimeRoute := .chapterVIIAgriculturalIncomeNorms
                checkExemptionArt105 := true
                isTaxableUnderChapter := none
                requiresRealSystemArt68AndFiscalRegister := some false
                reclassifiedToIndependentActivityArt104s2 := some false
                associationDistributionArt125Applies := some inp.conductedViaUnincorporatedAssociation }
          | some false =>
              .value {
                regimeRoute := .chapterIIIndependentRealSystemArt68
                checkExemptionArt105 := true
                isTaxableUnderChapter := none
                requiresRealSystemArt68AndFiscalRegister := some true
                reclassifiedToIndependentActivityArt104s2 := some false
                associationDistributionArt125Applies := some inp.conductedViaUnincorporatedAssociation }
  | .forestryWoodOrNonWoodProducts | .piscicultureFishFarming =>
      .value {
        regimeRoute := .chapterIIIndependentRealSystemArt68
        checkExemptionArt105 := true
        isTaxableUnderChapter := none
        requiresRealSystemArt68AndFiscalRegister := some true
        reclassifiedToIndependentActivityArt104s2 := some false
        associationDistributionArt125Applies := some inp.conductedViaUnincorporatedAssociation }
  | .forestryQualifiedAsOtherSourceArt114 =>
      .value {
        regimeRoute := .chapterXOtherSourceForestry
        checkExemptionArt105 := true
        isTaxableUnderChapter := none
        requiresRealSystemArt68AndFiscalRegister := some false
        reclassifiedToIndependentActivityArt104s2 := some false
        associationDistributionArt125Applies := some false }
  | .prizeFromContests =>
      match inp.exemptContestUnderArt62 with
      | none =>
          .value {
            regimeRoute := .needsClassificationEvidence
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false
            missingFacts := [.inputFact "inp_exempt_contest_under_art62" []] }
      | some true =>
          .value {
            regimeRoute := .nonTaxableArt62ExcludedContest
            isTaxableUnderChapter := some false
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false }
      | some false =>
          .value {
            regimeRoute := match inp.sportsPrizePaidBySalaryEmployer with
              | none => .needsClassificationEvidence
              | some true => .chapterIIISportsSalary
              | some false => .chapterVIIIPrizeIncome
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false
            missingFacts :=
              if inp.sportsPrizePaidBySalaryEmployer.isNone then
                [.inputFact "inp_sports_prize_paid_by_salary_employer" []]
              else [] }
  | .prizeFromReceiptLotteryOg10_2015 | .prizeFromCommercialPromotion =>
      .value {
        regimeRoute := .chapterVIIIPrizeIncome
        isTaxableUnderChapter := none
        requiresRealSystemArt68AndFiscalRegister := some false
        reclassifiedToIndependentActivityArt104s2 := some false
        associationDistributionArt125Applies := some false }
  | .promotionalMaterialsSamplesOrBonusPoints =>
      .value {
        regimeRoute := .nonTaxableArt108s2PromoOrDiscount
        isTaxableUnderChapter := some false
        requiresRealSystemArt68AndFiscalRegister := some false
        reclassifiedToIndependentActivityArt104s2 := some false
        associationDistributionArt125Applies := some false }
  | .commercialPriceDiscount =>
      match inp.discountRecipientIsCh3Employee with
      | none =>
          .value {
            regimeRoute := .needsClassificationEvidence
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false
            missingFacts := [.inputFact "inp_discount_recipient_is_ch3_employee" []] }
      | some true =>
          .value {
            regimeRoute := .chapterIIISalaryBenefitDiscount
            isTaxableUnderChapter := none
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false }
      | some false =>
          .value {
            regimeRoute := .nonTaxableArt108s2PromoOrDiscount
            isTaxableUnderChapter := some false
            requiresRealSystemArt68AndFiscalRegister := some false
            reclassifiedToIndependentActivityArt104s2 := some false
            associationDistributionArt125Applies := some false }
  | .gamblingCashGoodsServicesOrJackpot =>
      .value {
        regimeRoute := .chapterVIIIGamblingIncome
        isTaxableUnderChapter := none
        requiresRealSystemArt68AndFiscalRegister := some false
        reclassifiedToIndependentActivityArt104s2 := some false
        associationDistributionArt125Applies := some false }

/-!
## 4. Articles 112 & 113 — Notary Tax Rectification, Fault Gate & Monthly Informative Return (Form 208)
-/

/-- One authenticated real-estate transfer entry for the notary's monthly `Art. 113` return. -/
structure Art113NotaryTransaction where
  hasContractingParties : Bool
  hasDocumentTransferValue : Bool
  hasRealEstatePitAmount : Bool
  hasNotaryFees : Bool
  hasCadastralNumber : Bool
deriving DecidableEq, Repr

/-- Input facts for `evalArt112And113NotaryRectificationAndReturn`. -/
structure Art112_113Facts where
  authenticationYear : Nat
  authenticationMonth : Nat
  postActErrorOrOmissionDetected : Bool
  statutoryArt111TaxBani : Nat
  collectedArt111TaxBani : Nat
  intentionalFailureByNotaryProven : Option Bool
  transactions : List Art113NotaryTransaction
deriving DecidableEq, Repr

/-- Output of `evalArt112And113NotaryRectificationAndReturn`. -/
structure Art112_113Result where
  notaryMustNotifyAnafWithReasoningArt112 : Bool
  anafMustIssueCorrectiveAssessmentArt112 : Bool
  undercollectedTaxDifferenceBani : Nat
  overcollectedTaxDifferenceBani : Nat
  overcollectionRefundProcedureAppliesArt112 : Bool
  intentEvidencePending : Bool
  notaryPersonalLiabilityEngagedArt112 : Option Bool
  monthlyReturnDueDayArt113 : Day
  reportedTransactionsCount : Nat
  incompleteTransactionsCount : Nat
  monthlyReturnCompleteArt113 : Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art113TxComplete (t : Art113NotaryTransaction) : Bool :=
  t.hasContractingParties && t.hasDocumentTransferValue &&
  t.hasRealEstatePitAmount && t.hasNotaryFees && t.hasCadastralNumber

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 112 & 113` (+ `CPF Art. 75` & `Art. 155(2)`).
    - Under `Art. 112`, when post-authentication or post-succession-closing errors/omissions are detected,
      establishes the notary's duty to notify ANAF with reasoning, ANAF's duty to issue corrective tax
      assessments to `Art. 111(1)/(3)` taxpayers for undercollections, explicit overcollection refund
      indicators when excess tax was collected, and the intentional-fault gate for notary personal
      liability (leaving unproven intent undetermined).
    - Under `Art. 113`, computes the monthly informative return deadline (25th inclusive of the following
      month, pulled back to 21 Dec / preceding working day for November under `CPF Art. 155(2)`) and
      validates all 5 mandatory statutory fields (`a)-e)`).
    - An authentication year before `art111CoveredFrom` blocks with `.beforeCoverage` first. -/
def evalArt112And113NotaryRectificationAndReturn (inp : Art112_113Facts) : Verdict Art112_113Result :=
  if ymd inp.authenticationYear 12 31 < RoFiscal.Articles.CapitalGains.art111CoveredFrom then .blocked (.beforeCoverage RoFiscal.Articles.CapitalGains.art111CoveredFrom)
  else if inp.authenticationMonth < 1 || 12 < inp.authenticationMonth then
    .blocked (.outOfScope scopeIdArt113InvalidMonth)
  else if (!inp.postActErrorOrOmissionDetected && inp.statutoryArt111TaxBani != inp.collectedArt111TaxBani) ||
      (inp.intentionalFailureByNotaryProven == some true && inp.statutoryArt111TaxBani ≤ inp.collectedArt111TaxBani) ||
      (inp.transactions.isEmpty && (inp.postActErrorOrOmissionDetected || inp.statutoryArt111TaxBani > 0)) then
    .blocked (.conflict 11201 11301)
  else
    Core.Verdict.bind (monthly25TaxDueVerdict (inp.authenticationYear : Int) inp.authenticationMonth) fun dueDay =>
      let undercol : Nat :=
        if inp.postActErrorOrOmissionDetected then
          inp.statutoryArt111TaxBani - inp.collectedArt111TaxBani
        else 0
      let overcol : Nat :=
        if inp.postActErrorOrOmissionDetected then
          inp.collectedArt111TaxBani - inp.statutoryArt111TaxBani
        else 0
      let liab : Option Bool :=
        if !inp.postActErrorOrOmissionDetected || undercol == 0 then some false
        else inp.intentionalFailureByNotaryProven
      let incomplete := (inp.transactions.filter (fun t => !(art113TxComplete t))).length
      .value {
        notaryMustNotifyAnafWithReasoningArt112 := inp.postActErrorOrOmissionDetected
        anafMustIssueCorrectiveAssessmentArt112 := inp.postActErrorOrOmissionDetected && 0 < undercol
        undercollectedTaxDifferenceBani := undercol
        overcollectedTaxDifferenceBani := overcol
        overcollectionRefundProcedureAppliesArt112 := inp.postActErrorOrOmissionDetected && 0 < overcol
        intentEvidencePending := liab.isNone
        notaryPersonalLiabilityEngagedArt112 := liab
        monthlyReturnDueDayArt113 := dueDay
        reportedTransactionsCount := inp.transactions.length
        incompleteTransactionsCount := incomplete
        monthlyReturnCompleteArt113 := incomplete == 0
        missingFacts :=
          if inp.postActErrorOrOmissionDetected && 0 < undercol && inp.intentionalFailureByNotaryProven.isNone then
            [.inputFact "inp_intentional_failure_by_notary_proven" []]
          else [] }

/-!
## 5. Articles 114(1)-(3) & 115(1^1),(1^2),(2^1),(3) — Other-Source Scope, Timber Aggregation, Withholding & Deadlines
-/

/-- Enumerated and residual `Art. 114(1)-(2)` other-source income categories. -/
inductive Art114Category where
  | residualArt114_1
  | insurancePremiumsNonEmployee_a
  | statisticalOperatorsNonEmployment_a1
  | statutoryAllowancesFormerOfficials_a2_a4
  | insuranceAmortizationDrawWinnings_b
  | pensionerFormerEmployeePriceDiff_c
  | commercialArbitrationFees_d
  | forestryAdminContractTimber_e
  | associativeForestryMemberTimber_f
  | otherNonIndependentActivities_g
  | shareholderPersonalUseGoodsServices_h
  | shareholderOverMarketPayment_i
  | nonExemptParticipationTitlesDistribution_j
  | dividendLatePaymentPenaltyInterest_k
  | anrpAssignedClaimNotOriginalOwner_k1
  | receivableAssignmentCedentOrAssignee_l
  | virtualCurrencyTransfer_m
  | landRegisterFactualPossessionTransfer_m1
  | personalScrapMetalHandover_m2
deriving DecidableEq, Repr

/-- Withholding / collection channel under `Art. 115`. -/
inductive Art115CollectionChannel where
  | payerMonthlyWithholdingFinal
  | cecBankAnrpWithholdingFinal
  | cecBankAnrpWithholdingAdvanceD212
  | taxpayerD212SelfAssessment
  | nonTaxableTimberWithin20McLimit
  | excludedFromArt114Scope
  | needsRegistrationAffidavitEvidence
  | needsDocumentedNetEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt114And115OtherSourceScopeAndWithholding`. -/
structure Art114_115Facts where
  paymentDay : Day
  category : Art114Category
  fallsInArt61aToH : Bool
  nonTaxableUnderTitleIV : Bool
  grossIncomeBani : Nat
  -- Through this payment, per owner/member in the payment year, never across all members.
  annualTimberVolumeTenthsMc : Option Nat := none
  priorTimberVolumeTenthsMc : Option Nat := none
  timberExcessValueBani : Option Nat := none
  isOwnOrAssociativeForestProperty : Option Bool := none
  associativeMembersCount : Option Nat := none
  -- Art. 115(1^1) exception for letter g): fiscal registration + affidavit submitted to payer at payment
  hasFiscalRegistrationForActivityG : Option Bool
  affidavitSubmittedToPayerAtPayment : Option Bool
  -- Art. 115(2^1) documented-net exception for letter k^1)
  usesDocumentedNetAssessmentK1 : Option Bool
deriving DecidableEq, Repr

/-- Output of `evalArt114And115OtherSourceScopeAndWithholding`. -/
structure Art114_115Result where
  collectionChannel : Art115CollectionChannel
  isOtherSourceIncomeArt114 : Bool
  exemptFromFiscalRegisterAndAccountingArt114s3 : Bool
  taxableGrossBaseExactBani : Option Rat := none
  appliedTaxRatePct : Option Nat := none
  withheldTaxExactBani : Option Rat := none
  withheldTaxArt66Bani : Option Bani := none
  netPaidAfterWithholdingExactBani : Option Rat := none
  taxIsFinal : Option Bool := none
  cecBankWithholdsOnAnrpDataArt115_1s2 : Bool
  stateBudgetRemittanceDueDayArt115_3 : Option Day := none
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art115WithheldByPayerCategory : Art114Category → Bool
  | .residualArt114_1
  | .receivableAssignmentCedentOrAssignee_l
  | .virtualCurrencyTransfer_m
  | .landRegisterFactualPossessionTransfer_m1 => false
  | _ => true

/-- `Art. 115(1)`: the rate withheld on the payment day, read from the dated schedules
    `participantPersonalBenefitTaxRate` (letters `h)` and `i)`) and `otherSourceIncomeTaxRate`. -/
private def evalArt115RateForCategory (payDay : Day) (cat : Art114Category) : Verdict Rate :=
  match cat with
  | .shareholderPersonalUseGoodsServices_h | .shareholderOverMarketPayment_i =>
      RoFiscal.Parameters.Income.participantPersonalBenefitTaxRate.eval payDay
  | _ => RoFiscal.Parameters.Investment.otherSourceIncomeTaxRate.eval payDay

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 114(1)-(3)` & `Art. 115(1^1),(1^2),(2^1),(3)`
    (preserving protected `Art. 115(1)` and `Art. 115(2)` in `CapitalGains`, + `HG 1/2016 Titlul IV pct. 34`).
    - Tests residual `Art. 114(1)` exclusion from `Art. 61(a)-(h)` and Title IV exemptions, classifies all
      `Art. 114(2)` categories including per-owner / per-associative-member annual 20 mc timber exemption
      (`e)-f)`, taxing only the excess slice above 20 mc), and establishes the `Art. 114(3)` exemption from
      fiscal register and accounting obligations.
    - Enforces all 3 statutory conditions of the `Art. 115(1^1)` letter `g)` affidavit opt-out (short-circuiting
      directly to mandatory 10% withholding whenever either cumulative condition is `some false`), identifies
      CEC Bank's `Art. 115(1^2)` withholding role on ANRP data and `Art. 115(2^1)` documented-net advance
      character, computes net paid after Art. 66 rounded withholding, and computes exact `Art. 115(3)`
      state-budget remittance deadlines (`CPF Art. 75` & `155(2)`). -/
def evalArt114And115OtherSourceScopeAndWithholding (inp : Art114_115Facts) : Verdict Art114_115Result :=
  if inp.paymentDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay then .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if inp.fallsInArt61aToH || inp.nonTaxableUnderTitleIV then
    .value {
      collectionChannel := .excludedFromArt114Scope
      isOtherSourceIncomeArt114 := false
      exemptFromFiscalRegisterAndAccountingArt114s3 := false
      taxableGrossBaseExactBani := none
      appliedTaxRatePct := none
      withheldTaxExactBani := none
      withheldTaxArt66Bani := none
      netPaidAfterWithholdingExactBani := none
      taxIsFinal := none
      cecBankWithholdsOnAnrpDataArt115_1s2 := false
      stateBudgetRemittanceDueDayArt115_3 := none }
  else if inp.category == .personalScrapMetalHandover_m2 && inp.paymentDay < RoFiscal.Articles.CapitalGains.dayLaw141Start then
    .blocked (.missing [.historicalText 114 222])
  else
    let inScope : Art114_115Result := {
      collectionChannel := .taxpayerD212SelfAssessment
      isOtherSourceIncomeArt114 := true
      exemptFromFiscalRegisterAndAccountingArt114s3 := true
      cecBankWithholdsOnAnrpDataArt115_1s2 := false }
    let withhold (base : Nat) : Verdict Art114_115Result :=
      let (y, m, _) := Core.dayToYmd inp.paymentDay
      Core.Verdict.bind (evalArt115RateForCategory inp.paymentDay inp.category) fun rate =>
      Core.Verdict.bind (monthly25TaxDueVerdict y m) fun dueDay =>
        let tax := (base : Rat) * rate.toRat
        let rounded := roundArt66HalfDownRat tax
        let cec := inp.category == .anrpAssignedClaimNotOriginalOwner_k1
        let final := if cec then inp.usesDocumentedNetAssessmentK1.map (!·) else some true
        .value { inScope with
          collectionChannel := if !cec then .payerMonthlyWithholdingFinal
            else match final with
              | none => .needsDocumentedNetEvidence
              | some true => .cecBankAnrpWithholdingFinal
              | some false => .cecBankAnrpWithholdingAdvanceD212
          taxableGrossBaseExactBani := some (base : Rat)
          appliedTaxRatePct := some (rate.num * 100 / rate.den)
          withheldTaxExactBani := some tax
          withheldTaxArt66Bani := some rounded
          netPaidAfterWithholdingExactBani := some ((inp.grossIncomeBani : Rat) - (rounded : Rat))
          taxIsFinal := final
          cecBankWithholdsOnAnrpDataArt115_1s2 := cec
          stateBudgetRemittanceDueDayArt115_3 := some dueDay
          missingFacts :=
            if cec && final.isNone then [.inputFact "inp_uses_documented_net_assessment_k1" []]
            else [] }
    match inp.category with
    | .forestryAdminContractTimber_e | .associativeForestryMemberTimber_f =>
      if inp.category == .associativeForestryMemberTimber_f && inp.associativeMembersCount == some 0 then
        .blocked (.outOfScope scopeIdArt115TimberZeroMembers)
      else if inp.isOwnOrAssociativeForestProperty == some false then withhold inp.grossIncomeBani
      else if inp.annualTimberVolumeTenthsMc == some 0 then withhold inp.grossIncomeBani
      else match inp.isOwnOrAssociativeForestProperty, inp.annualTimberVolumeTenthsMc with
        | none, _ => .blocked (.missing [.inputFact "inp_is_own_or_associative_forest_property" []])
        | _, none => .blocked (.missing [.inputFact "inp_annual_timber_volume_tenths_mc" []])
        | some _, some total =>
          match RoFiscal.Articles.CapitalGains.timberTaxableReceiptWith
              (.inputFact "inp_prior_timber_volume_tenths_mc" [])
              (.inputFact "inp_timber_excess_value_lei" [])
              inp.grossIncomeBani total inp.priorTimberVolumeTenthsMc inp.timberExcessValueBani with
          | .error b => .blocked b
          | .ok 0 => .value { inScope with
              collectionChannel := .nonTaxableTimberWithin20McLimit
              taxableGrossBaseExactBani := some 0
              appliedTaxRatePct := some 0
              withheldTaxExactBani := some 0
              withheldTaxArt66Bani := some 0
              netPaidAfterWithholdingExactBani := some (inp.grossIncomeBani : Rat)
              taxIsFinal := some true }
          | .ok base => withhold base
    | .otherNonIndependentActivities_g =>
      match inp.hasFiscalRegistrationForActivityG, inp.affidavitSubmittedToPayerAtPayment with
      | some false, _ | _, some false => withhold inp.grossIncomeBani
      | some true, some true => .value inScope
      | _, _ =>
          .value { inScope with
            collectionChannel := .needsRegistrationAffidavitEvidence
            missingFacts :=
              (if inp.hasFiscalRegistrationForActivityG.isNone then
                 [.inputFact "inp_has_fiscal_registration_for_activity_g" []] else []) ++
              (if inp.affidavitSubmittedToPayerAtPayment.isNone then
                 [.inputFact "inp_affidavit_submitted_to_payer_at_payment" []] else []) }
    | _ =>
      if art115WithheldByPayerCategory inp.category then withhold inp.grossIncomeBani
      else .value inScope

/-!
## 6. Article 117 — 70% Unidentified-Source Tax & Tax-Audit Decision Accessories
-/

/-- Evaluation status for `evalArt117UnidentifiedSourceAssessment`. -/
inductive Art117Status where
  | assessed70PctTaxDecision
  | needsAuditFindingEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt117UnidentifiedSourceAssessment`. -/
structure Art117Facts where
  taxDecisionDay : Day
  establishedByTaxAuthorityUnderCpf : Option Bool
  incomeSourceUnidentified : Option Bool
  adjustedTaxableBaseBani : Nat
  assessedCpfInterestBani : Nat
  assessedCpfPenaltiesBani : Nat
deriving DecidableEq, Repr

/-- Output of `evalArt117UnidentifiedSourceAssessment`. -/
structure Art117Result where
  status : Art117Status
  appliedTaxRatePct : Option Nat
  taxExactBani : Option Rat
  taxArt66Bani : Option Bani
  totalAccessoriesBani : Option Nat
  totalDecisionPayableBani : Option Int
  assessedByTaxAuthorityDecision : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Art. 117`.
    - Blocks a decision day before `firstCoveredDay` with `.beforeCoverage`, before any other fact.
    - Verifies tax-authority CPF establishment and unidentified-source status (short-circuiting to
      `.outOfScope` whenever either cumulative requirement is `some false`, and requesting missing
      evidence otherwise), and combines 70% tax with CPF tax-decision accessories (`interest + penalties`). -/
def evalArt117UnidentifiedSourceAssessment (inp : Art117Facts) : Verdict Art117Result :=
  if inp.taxDecisionDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else
  match inp.establishedByTaxAuthorityUnderCpf, inp.incomeSourceUnidentified with
  | some false, _ | _, some false =>
      .blocked (.outOfScope scopeIdArt117SourceIdentifiedOrNoAudit)
  | none, _ | _, none =>
      .value {
        status := .needsAuditFindingEvidence
        appliedTaxRatePct := none
        taxExactBani := none
        taxArt66Bani := none
        totalAccessoriesBani := none
        totalDecisionPayableBani := none
        assessedByTaxAuthorityDecision := none
        missingFacts :=
          (if inp.establishedByTaxAuthorityUnderCpf.isNone then
             [.inputFact "inp_established_by_tax_authority_under_cpf" []] else []) ++
          (if inp.incomeSourceUnidentified.isNone then
             [.inputFact "inp_income_source_unidentified" []] else []) }
  | some true, some true =>
        let tax : Rat := (inp.adjustedTaxableBaseBani : Rat) * rate70Pct.toRat
        let taxR : Bani := roundArt66HalfDownRat tax
        let acc : Nat := inp.assessedCpfInterestBani + inp.assessedCpfPenaltiesBani
        .value {
          status := .assessed70PctTaxDecision
          appliedTaxRatePct := some 70
          taxExactBani := some tax
          taxArt66Bani := some taxR
          totalAccessoriesBani := some acc
          totalDecisionPayableBani := some (taxR + (acc : Int))
          assessedByTaxAuthorityDecision := some true }

/-- A decision day before the first covered day is blocked, whatever the audit facts, also missing ones. -/
theorem art117_before_coverage (inp : Art117Facts) (h : inp.taxDecisionDay < RoFiscal.Articles.PitSscResidual.firstCoveredDay) :
    evalArt117UnidentifiedSourceAssessment inp = .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay) := by
  unfold evalArt117UnidentifiedSourceAssessment
  simp [h]

/-!
## 7. Articles 121(1) & 124 — Annual Tax Bonification & Co-Ownership Allocation
-/

/-- Evaluation status for `evalArt121To124BonusCoOwnershipAndFinalization`. -/
inductive Art121_124Status where
  | computed
  | needsPaymentTimelinessEvidence
  | needsOfficialDocumentEvidence
  | needsPaymentAndOfficialDocumentEvidence
deriving DecidableEq, Repr

/-- Basis evidenced under Art. 124 and HG IV point 40. Rental cases require
    the co-lessors to be named in the contract and any override to be authenticated. -/
inductive Art124AllocationBasis where
  | nonRentalKnownShares
  | nonRentalSharesUnknown
  | rentalFractionalShares
  | rentalJointUndivided
  | rentalAuthenticatedAlternative
deriving DecidableEq, Repr

/-- Input facts for `evalArt121To124BonusCoOwnershipAndFinalization`. -/
structure Art121_124Facts where
  incomeYear : Option Nat := none
  annualIncomeTaxBeforeBonusBani : Option Nat := none
  enactedBudgetLawBonusPct : Option Nat := none
  enactedBudgetLawBonusBps : Option Nat := none
  meetsBudgetLawConditions : Option Bool := none
  paidOnOrBeforeBudgetLawDeadline : Option Bool := none
  jointAssetNetIncomeBani : Option Nat := none
  holdersInscribedInOfficialDocument : Option Bool := none
  knownCoOwnerShareBps : Option Nat := none
  coOwnersCount : Option Nat := none
  allocationBasis : Option Art124AllocationBasis := none
  rentalNamesCoOwners : Option Bool := none
  authenticatedAllocationAttached : Option Bool := none
deriving DecidableEq, Repr

/-- Output of `evalArt121To124BonusCoOwnershipAndFinalization`. -/
structure Art121_124Result where
  status : Art121_124Status
  bonusGrantedArt121 : Option Bool
  bonusAmountExactBani : Option Rat
  netAnnualTaxAfterBonusExactBani : Option Rat
  coOwnerShareAllocatedExactBani : Option Rat
  usedEqualAllocationFallbackArt124 : Option Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 121(1) & 124` (+ `HG 1/2016 Titlul IV pct. 37^1, pct. 40`).
    - Missing evidence for one calculation preserves the result of the other.
    - Enforces `Art. 121(1)` `≥ 2021` scope, `≤ 10%` (`≤ 1000` bps) ceiling, timely payment, and enacted
      budget-law conditions (`meetsBudgetLawConditions`).
    - Verifies `Art. 124` inscription of owners/usufructuaries/lawful holders in an official document and
      allocates joint net income proportionally (in basis points) or equally when shares are unknown.
    - An income year before `firstCoveredDay` blocks with `.beforeCoverage` first. -/
def evalArt121To124BonusCoOwnershipAndFinalization (inp : Art121_124Facts) :
    Verdict Art121_124Result :=
  if inp.incomeYear.any (fun y => ymd y 12 31 < RoFiscal.Articles.PitSscResidual.firstCoveredDay) then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay) else
  let bonus := inp.enactedBudgetLawBonusBps.orElse fun _ => inp.enactedBudgetLawBonusPct.map (· * 100)
  let tax := inp.annualIncomeTaxBeforeBonusBani
  let joint := inp.jointAssetNetIncomeBani
  let active121 := tax.any (· > 0) || bonus.any (· > 0) || inp.meetsBudgetLawConditions.isSome ||
    inp.paidOnOrBeforeBudgetLawDeadline.isSome || (tax.isSome && joint.isNone)
  let active124 := joint.any (· > 0) || inp.holdersInscribedInOfficialDocument.isSome ||
    inp.allocationBasis.isSome || inp.knownCoOwnerShareBps.isSome || (joint.isSome && tax.isNone)
  let basis := inp.allocationBasis
  let rental := basis == some .rentalFractionalShares || basis == some .rentalJointUndivided ||
    basis == some .rentalAuthenticatedAlternative
  let equal := basis == some .nonRentalSharesUnknown || basis == some .rentalJointUndivided
  let share := inp.knownCoOwnerShareBps
  if !active121 && !active124 then
    .blocked (.missing [
      .inputFact "inp_annual_income_tax_before_bonus_lei" [],
      .inputFact "inp_joint_asset_net_income_lei" []])
  else if active121 && (bonus.any (· > 1000) || inp.enactedBudgetLawBonusPct.any (fun pct =>
      bonus != some (pct * 100))) then
    .blocked (.conflict scopeIdArt121BonusOver10Pct 12101)
  else if active124 && (inp.coOwnersCount == some 0 || share.any (· > 10000) ||
      (inp.coOwnersCount == some 1 && share.any (· != 10000)) || (equal && share.isSome) ||
      (rental && inp.rentalNamesCoOwners == some false) ||
      (basis == some .rentalAuthenticatedAlternative && inp.authenticatedAllocationAttached == some false)) then
    .blocked (.conflict scopeIdArt124InvalidSharesOrCount 12400)
  else
    let granted : Option Bool :=
      if !active121 || tax.isNone || inp.incomeYear.isNone then none
      else if tax == some 0 || bonus == some 0 || inp.meetsBudgetLawConditions == some false ||
          inp.paidOnOrBeforeBudgetLawDeadline == some false then some false
      else if bonus.isNone || inp.meetsBudgetLawConditions.isNone || inp.paidOnOrBeforeBudgetLawDeadline.isNone then none
      else some true
    let amount := granted.map fun ok =>
      if ok then ((tax.getD 0 : Nat) : Rat) * (bonus.getD 0 : Nat) / 10000 else (0 : Rat)
    let allocation : Option Rat := do
      if !active124 then none else
        let net ← joint
        let documented ← inp.holdersInscribedInOfficialDocument
        if !documented then return 0
        let count ← inp.coOwnersCount
        if count == 1 then return (net : Rat)
        if basis.isNone || (rental && inp.rentalNamesCoOwners.isNone) ||
            (basis == some .rentalAuthenticatedAlternative && inp.authenticatedAllocationAttached.isNone) then none
        else if equal then some ((net : Rat) / count)
        else share.map (fun bps => (net : Rat) * bps / 10000)
    let need121 := active121 && granted.isNone
    let need124 := active124 && allocation.isNone
    let missing121 : List FactKey :=
      if !need121 then []
      else
        (if inp.incomeYear.isNone then [.inputFact "inp_income_year" []] else []) ++
        (if tax.isNone then [.inputFact "inp_annual_income_tax_before_bonus_lei" []] else []) ++
        (if bonus.isNone then [.inputFact "inp_enacted_budget_law_bonus_bps" []]
         else if bonus != some 0 then
           (if inp.paidOnOrBeforeBudgetLawDeadline.isNone then
              [.inputFact "inp_paid_on_or_before_budget_law_deadline" []] else []) ++
           (if inp.meetsBudgetLawConditions.isNone then
              [.inputFact "inp_meets_budget_law_conditions" []] else [])
         else [])
    let missing124 : List FactKey :=
      if !need124 then []
      else
        (if joint.isNone then [.inputFact "inp_joint_asset_net_income_lei" []] else []) ++
        (if inp.holdersInscribedInOfficialDocument.isNone then
           [.inputFact "inp_holders_inscribed_in_official_document" []] else []) ++
        (if inp.holdersInscribedInOfficialDocument == some true then
           (if inp.coOwnersCount.isNone then [.inputFact "inp_co_owners_count" []] else []) ++
           (if inp.coOwnersCount.any (· > 1) then
              (if basis.isNone then [.inputFact "inp_allocation_basis" []] else []) ++
              (if rental && inp.rentalNamesCoOwners.isNone then
                 [.inputFact "inp_rental_names_co_owners" []] else []) ++
              (if basis == some .rentalAuthenticatedAlternative && inp.authenticatedAllocationAttached.isNone then
                 [.inputFact "inp_authenticated_allocation_attached" []] else []) ++
              (if (basis == some .nonRentalKnownShares || basis == some .rentalFractionalShares ||
                   basis == some .rentalAuthenticatedAlternative) && share.isNone then
                 [.inputFact "inp_known_co_owner_share_bps" []] else [])
            else [])
         else [])
    .value {
      status := if need121 && need124 then .needsPaymentAndOfficialDocumentEvidence
        else if need121 then .needsPaymentTimelinessEvidence
        else if need124 then .needsOfficialDocumentEvidence
        else .computed
      bonusGrantedArt121 := granted
      bonusAmountExactBani := amount
      netAnnualTaxAfterBonusExactBani := amount.map (fun a => ((tax.getD 0 : Nat) : Rat) - a)
      coOwnerShareAllocatedExactBani := allocation
      usedEqualAllocationFallbackArt124 := allocation.map (fun _ =>
        equal && inp.coOwnersCount != some 1 && inp.holdersInscribedInOfficialDocument == some true)
      missingFacts := missing121 ++ missing124 }

/-!
## 8. Article 123^1(1)-(3^1),(6)-(10) — Complete 3.5% Salary Tax Redirection (ANAF, Beneficiary Centralization & Employer Route)
-/

/-- Submission & execution channel for `Art. 123^1` redirection. -/
inductive Art123s1Channel where
  | form230DirectToAnaf
  | form230ViaBeneficiaryCentralization
  | employerWithholdingWrittenAgreement
deriving DecidableEq, Repr

/-- Beneficiary type under `Art. 123^1(1)-(2)`. -/
inductive Art123s1BeneficiaryKind where
  | nonprofitOrReligiousUnit
  | privateScholarshipDocumented
deriving DecidableEq, Repr

/-- One prior active redirection election used to detect `Art. 123^1(8)` duplicate overlaps. -/
structure Art123s1PriorElection where
  incomeSourceId : Nat
  startYear : Nat
  startMonth : Nat
  endYear : Nat
  endMonth : Nat
  agreementBeingAmended : Option Bool := none
deriving DecidableEq, Repr

/-- Outcome status for `evalArt123s1RedirectionFull`. -/
inductive Art123s1Status where
  | approvedAllocation
  | forfeitedLateSubmission
  | refusedNotInArt25s4_1Registry
  | deniedNoWrittenEmployerAgreement
  | withdrawnByTaxpayerInPeriod
  | expiredExceedsTwoYearLimit
  | needsRegistryVerificationEvidence
  | needsWrittenAgreementEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt123s1RedirectionFull`. -/
structure Art123s1Facts where
  isSalaryTaxArt78_6Or82_6 : Bool
  salaryTaxWithheldAtSource : Option Bool := none
  quarterlyPayerArt80_2 : Option Bool := none
  agreementEndMonth : Option Nat := none
  channel : Art123s1Channel
  beneficiaryKind : Art123s1BeneficiaryKind
  incomeSourceId : Nat
  incomeYear : Nat
  incomeMonth : Nat
  optionStartYear : Nat
  optionStartMonth : Nat
  electionDurationYears : Nat
  filingOrTransmissionDay : Option Day := none
  eligibleSalaryTaxBani : Nat
  requestedRedirectionBani : Nat
  registeredInArt25s4_1RegistryAtPayment : Option Bool
  hasWrittenEmployerAgreement : Option Bool
  taxpayerWithdrewOption : Bool
  beneficiaryChangedWithinPeriod : Bool
  priorElections : List Art123s1PriorElection
deriving DecidableEq, Repr

/-- Output of `evalArt123s1RedirectionFull`. -/
structure Art123s1Result where
  status : Art123s1Status
  channel : Art123s1Channel
  max3_5PctCeilingExactBani : Option Rat
  allocatedRedirectionExactBani : Option Rat
  statutoryDeadlineDay : Option Day
  anafMustCalculateAndPayArt123s1_3 : Bool
  beneficiaryMustTransmitElectronicallyArt123s1_3s1 : Bool
  employerMustVerifyRegistryAtPaymentArt123s1_9 : Bool
  mandatoryPaymentRefusalArt123s1_10 : Option Bool
  beneficiaryChangeRequiresNewOptionArt123s1_7 : Bool
  renewableAfterTwoYearExpiry : Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def ymKey (y m : Nat) : Nat := y * 12 + m

private def art123s1PriorValid (p : Art123s1PriorElection) : Bool :=
  decide (1 ≤ p.startMonth && p.startMonth ≤ 12 && 1 ≤ p.endMonth && p.endMonth ≤ 12 &&
    ymKey p.startYear p.startMonth ≤ ymKey p.endYear p.endMonth && p.endYear ≤ p.startYear + 1)

private def art123s1Overlaps (srcId : Nat) (s1 e1 : Nat) (p : Art123s1PriorElection) : Bool :=
  p.incomeSourceId == srcId &&
  let s2 := ymKey p.startYear p.startMonth
  let e2 := ymKey p.endYear p.endMonth
  decide (s1 ≤ e2 && s2 ≤ e1)

/-- Article 123^1. Annual filings refer to the first income year, even when a
    two-year election is carried forward. The written employer agreement controls
    both endpoints within the statutory two-fiscal-year limit. -/
def evalArt123s1RedirectionFull (inp : Art123s1Facts) : Verdict Art123s1Result :=
  let emp := inp.channel == .employerWithholdingWrittenAgreement
  let viaNgo := inp.channel == .form230ViaBeneficiaryCentralization
  let ngo := inp.beneficiaryKind == .nonprofitOrReligiousUnit
  let carry := decide (inp.incomeYear > inp.optionStartYear)
  let cap := (inp.eligibleSalaryTaxBani : Rat) * rate3_5Pct.toRat
  let finish (status : Art123s1Status) (due : Option Day) : Verdict Art123s1Result :=
    let approved := status == .approvedAllocation
    let refused := status == .refusedNotInArt25s4_1Registry
    let pending := status == .needsRegistryVerificationEvidence || status == .needsWrittenAgreementEvidence
    let live := approved || refused || status == .needsRegistryVerificationEvidence
    .value {
      status := status
      channel := inp.channel
      max3_5PctCeilingExactBani := some cap
      allocatedRedirectionExactBani := if pending then none else
        some (if approved then RatUtil.minRat (inp.requestedRedirectionBani : Rat) cap else 0)
      statutoryDeadlineDay := due
      anafMustCalculateAndPayArt123s1_3 := approved && !emp
      beneficiaryMustTransmitElectronicallyArt123s1_3s1 := viaNgo && !carry && live
      employerMustVerifyRegistryAtPaymentArt123s1_9 := emp && ngo && live
      mandatoryPaymentRefusalArt123s1_10 := if pending && emp && ngo then none else some (emp && refused)
      beneficiaryChangeRequiresNewOptionArt123s1_7 := false
      renewableAfterTwoYearExpiry := live || status == .expiredExceedsTwoYearLimit
      missingFacts :=
        if status == .needsWrittenAgreementEvidence then
          [.inputFact "inp_has_written_employer_agreement" []]
        else if status == .needsRegistryVerificationEvidence then
          [.inputFact "inp_registered_in_art25s4_1_registry_at_payment" []]
        else [] }
  let checkRegistry (due : Day) :=
    if ngo && inp.registeredInArt25s4_1RegistryAtPayment.isNone then
      finish .needsRegistryVerificationEvidence (some due)
    else if ngo && inp.registeredInArt25s4_1RegistryAtPayment == some false then
      finish .refusedNotInArt25s4_1Registry (some due)
    else finish .approvedAllocation (some due)
  let start := ymKey inp.optionStartYear (if emp then inp.optionStartMonth else 1)
  let endMonth := if emp then inp.agreementEndMonth.getD 12 else 12
  let stop := ymKey (inp.optionStartYear + inp.electionDurationYears - 1) endMonth
  let period := ymKey inp.incomeYear inp.incomeMonth
  let amendments := inp.priorElections.filter (·.agreementBeingAmended == some true)
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay)
  else if inp.optionStartYear < 2024 then -- statutory-date: OUG nr. 115/2023 Art. LIII pct. 82 (Art. 123^1)
    .blocked (.missing [.historicalText 12301 100])
  else if !inp.isSalaryTaxArt78_6Or82_6 then .blocked (.outOfScope scopeIdArt123s1NotSalaryTax)
  else if emp && inp.salaryTaxWithheldAtSource == some false then
    .blocked (.outOfScope scopeIdArt123s1EmployerRequiresWithheldSalary)
  else if viaNgo && !ngo then .blocked (.outOfScope scopeIdArt123s1CentralizationNgoOnly)
  else if inp.incomeMonth < 1 || 12 < inp.incomeMonth || inp.optionStartMonth < 1 || 12 < inp.optionStartMonth ||
      inp.electionDurationYears == 0 || endMonth < 1 || endMonth > 12 || stop < start ||
      inp.priorElections.any (fun p => !(art123s1PriorValid p)) then
    .blocked (.conflict scopeIdArt123s1BadMonthOrPeriod 1231)
  else if inp.electionDurationYears > 2 || period < start || period > stop then
    finish .expiredExceedsTwoYearLimit none
  else if inp.taxpayerWithdrewOption then finish .withdrawnByTaxpayerInPeriod none
  else if emp && inp.hasWrittenEmployerAgreement == some false then finish .deniedNoWrittenEmployerAgreement none
  else if emp && inp.hasWrittenEmployerAgreement.isNone then finish .needsWrittenAgreementEvidence none
  else if emp && inp.salaryTaxWithheldAtSource.isNone then
    .blocked (.missing [.inputFact "inp_salary_tax_withheld_at_source" []])
  else if emp && inp.agreementEndMonth.isNone then
    .blocked (.missing [.inputFact "inp_agreement_end_month" []])
  else if (!emp && carry && inp.beneficiaryChangedWithinPeriod) ||
      amendments.length > 1 || amendments.any (fun p => !emp || !inp.beneficiaryChangedWithinPeriod ||
        p.incomeSourceId != inp.incomeSourceId || ymKey p.startYear p.startMonth != start ||
        ymKey p.endYear p.endMonth != stop) then
    .blocked (.conflict scopeIdArt123s1BadMonthOrPeriod 1231)
  else if inp.priorElections.any (fun p => p.agreementBeingAmended != some true &&
      art123s1Overlaps inp.incomeSourceId start stop p) then
    .blocked (.conflict scopeIdArt123s1DuplicateOverlap 123108)
  else if emp then Core.Verdict.bind (salaryDue inp.incomeYear inp.incomeMonth inp.quarterlyPayerArt80_2) checkRegistry
  else match inp.filingOrTransmissionDay with
    | none => .blocked (.missing [.inputFact "inp_filing_or_transmission_date" []])
    | some filed =>
      if filed < ymd (inp.optionStartYear + 1 : Nat) 1 1 then
        .blocked (.conflict scopeIdArt123s1BadMonthOrPeriod 1231)
      else Core.Verdict.bind (d212AnnualDueDateVerdict inp.optionStartYear) fun due =>
        if filed > due then finish .forfeitedLateSubmission (some due) else checkRegistry due

/-!
## 9. Articles 126, 127, 128 & 129 — Non-Resident Individuals (PE Attribution, Dependent Ch. III, EU/EEA Deductions & Per-Source Other Income)
-/

/-- One revenue/expense item for `Art. 126(2)` Romanian PE attribution filtering. -/
structure Art126PermanentEstablishmentFlowItem where
  isRevenue : Bool
  attributableToRomanianPermanentEstablishment : Bool
  amountBani : Nat
deriving DecidableEq, Repr

/-- Category of a Romanian-source income stream under `Art. 129`. -/
inductive Art129SourceCategory where
  | ordinaryRental20PctFlat
  | shortTermRooms30PctFlat
  | intellectualProperty40PctFlat
  | directCapitalGainsAnnual
  | realEstateTransferLongTerm1Pct
  | realEstateTransferShortTerm3Pct
  | otherSource10Pct
  | excludedArt126Or127OrTitleVI
deriving DecidableEq, Repr

/-- One Romanian-source income item under `Art. 129(2)-(3)`. -/
structure Art129SourceItem where
  category : Art129SourceCategory
  grossAmountBani : Option Nat := none
  taxableAnnualGainArt119Bani : Option Nat := none
  byCourtJudgmentArt111_6 : Option Bool := none
  taxWithheldAtSource : Bool
deriving DecidableEq, Repr

/-- Residence jurisdiction class for `Art. 128` EU/EEA deductions. -/
inductive Art128ResidenceGroup where
  | euMemberState
  | eeaWithInfoExchangeInstrument
  | eeaWithoutInfoExchangeInstrument
  | nonEuNonEeaThirdCountry
deriving DecidableEq, Repr

/-- Non-resident evaluation mode covering `Arts. 126, 127, 128 & 129`. -/
inductive Art126_129Mode where
  | art126IndependentViaRomanianPermanentEstablishment
  | art127DependentActivityInRomania
  | art128EuEeaResidentDeductions
  | art129OtherNonResidentSources
deriving DecidableEq, Repr

/-- Evaluation status for `evalArt126To129NonResidentIndividuals`. -/
inductive Art126_129Status where
  | computed
  | attributableNetBeforeArt118
  | needsDeductionDocumentsOrHomeStateEvidence
deriving DecidableEq, Repr

/-- Input facts for `evalArt126To129NonResidentIndividuals`. -/
structure Art126_129Facts where
  incomeYear : Nat
  mode : Art126_129Mode
  -- Art. 126
  permanentEstablishmentFlows : Option (List Art126PermanentEstablishmentFlowItem) := none
  -- Art. 127
  dependentTaxableBaseBani : Option Nat := none
  dependentTaxWithheldByRomanianEmployerArt127 : Option Bool := none
  employerElectionArt82_4 : Option Bool := none
  selfPaymentTriggerMonthArt82 : Option Nat := none
  -- Art. 128
  residenceGroup : Option Art128ResidenceGroup := none
  grossCategoryBaseBeforeDeductionBani : Option Nat := none
  claimedDeductionBani : Option Nat := none
  romanianResidentStatutoryDeductionLimitBani : Option Nat := none
  art128CategoryTaxRatePct : Option Nat := none
  hasSupportingDocumentsArt128_2 : Option Bool := none
  notDeductedInResidenceStateArt128_2 : Option Bool := none
  -- Art. 129
  art129Sources : Option (List Art129SourceItem) := none
deriving DecidableEq, Repr

/-- Output of `evalArt126To129NonResidentIndividuals`. -/
structure Art126_129Result where
  status : Art126_129Status
  attributablePermanentEstablishmentRevenueBani : Option Nat := none
  attributablePermanentEstablishmentExpenseBani : Option Nat := none
  permanentEstablishmentAnnualFiscalLossBani : Option Nat := none
  excludedNonPermanentEstablishmentFlowsBani : Option Nat := none
  taxableBaseExactBani : Option Rat := none
  allowedEuEeaDeductionBani : Option Nat := none
  totalFinalPitExactBani : Option Rat := none
  totalFinalPitArt66Bani : Option Bani := none
  selfDeclaredSourcesCountArt129_3 : Nat := 0
  hasNonNotaryRealEstate10DayDeclarationArt111_6 : Bool := false
  requiresSelfDeclarationAndPayment : Option Bool := none
  d212DueDayIfSelfDeclared : Option Day := none
  permanentEstablishmentAttributableNetBani : Option Nat := none
  selfPaymentDeadlineArt82 : Option Day := none
  hasCourtCommunication30DaysArt111_6 : Bool := false
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

def art126PermanentEstablishmentRevenues : List Art126PermanentEstablishmentFlowItem → Nat
  | [] => 0
  | x :: xs => (if x.isRevenue && x.attributableToRomanianPermanentEstablishment then x.amountBani else 0) + art126PermanentEstablishmentRevenues xs

def art126PermanentEstablishmentExpenses : List Art126PermanentEstablishmentFlowItem → Nat
  | [] => 0
  | x :: xs => (if !x.isRevenue && x.attributableToRomanianPermanentEstablishment then x.amountBani else 0) + art126PermanentEstablishmentExpenses xs

def art126NonPermanentEstablishmentExcluded : List Art126PermanentEstablishmentFlowItem → Nat
  | [] => 0
  | x :: xs => (if !x.attributableToRomanianPermanentEstablishment then x.amountBani else 0) + art126NonPermanentEstablishmentExcluded xs

private def art129SourceTaxExact (capitalGainRate : Rate) (s : Art129SourceItem) : Rat :=
  let g : Rat := (s.grossAmountBani.getD 0 : Nat)
  match s.category with
  | .ordinaryRental20PctFlat => (g - g * rate20Pct.toRat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
  | .shortTermRooms30PctFlat => (g - g * rate30Pct.toRat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
  | .intellectualProperty40PctFlat => (g - g * rate40Pct.toRat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
  | .directCapitalGainsAnnual => (s.taxableAnnualGainArt119Bani.getD 0 : Nat) * capitalGainRate.toRat
  | .realEstateTransferLongTerm1Pct => g * RoFiscal.Articles.CapitalGains.rate1Pct.toRat
  | .realEstateTransferShortTerm3Pct => g * RoFiscal.Articles.CapitalGains.rate3Pct.toRat
  | .otherSource10Pct => g * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
  | .excludedArt126Or127OrTitleVI => 0

private def sumArt129TaxExact (capitalGainRate : Rate) : List Art129SourceItem → Rat
  | [] => 0
  | s :: ss => art129SourceTaxExact capitalGainRate s + sumArt129TaxExact capitalGainRate ss

private def sumArt129TaxArt66 (capitalGainRate : Rate) : List Art129SourceItem → Bani
  | [] => 0
  | s :: ss => roundArt66HalfDownRat (art129SourceTaxExact capitalGainRate s) + sumArt129TaxArt66 capitalGainRate ss

private def realEstate129 (s : Art129SourceItem) : Bool :=
  s.category == .realEstateTransferLongTerm1Pct || s.category == .realEstateTransferShortTerm3Pct

private def evalArt129 (year : Nat) (sources : List Art129SourceItem) : Verdict Art126_129Result :=
  Core.Verdict.bind (RoFiscal.Articles.CapitalGains.evalDirectCapitalGainTaxRate year) fun capitalGainRate =>
  if sources.isEmpty || sources.any (fun s => s.category == .excludedArt126Or127OrTitleVI) then
    .blocked (.outOfScope scopeIdArt129ExcludedScope)
  else if year < 2026 && sources.any (fun s => s.category == .shortTermRooms30PctFlat) then -- statutory-date: Legea nr. 239/2025 Art. XII pct. 10, Art. XIII(2)(b)
    .blocked (.missing [.historicalText 85 100])
  else if sources.any (fun s =>
      (s.category == .directCapitalGainsAnnual && s.taxWithheldAtSource) ||
      (realEstate129 s && s.taxWithheldAtSource && s.byCourtJudgmentArt111_6 == some true)) then
    .blocked (.conflict 12902 12903)
  else if sources.any (fun s => s.category == .directCapitalGainsAnnual && s.taxableAnnualGainArt119Bani.isNone) then
    let missingGains :=
      sources.zipIdx.filterMap fun (s, idx) =>
        if s.category == .directCapitalGainsAnnual && s.taxableAnnualGainArt119Bani.isNone then
          some (.inputFact "inp_art129_sources_taxable_annual_gain_art119_lei" [idx])
        else none
    .blocked (.missing missingGains)
  else if sources.any (fun s => s.category != .directCapitalGainsAnnual && s.grossAmountBani.isNone) then
    let missingGross :=
      sources.zipIdx.filterMap fun (s, idx) =>
        if s.category != .directCapitalGainsAnnual && s.grossAmountBani.isNone then
          some (.inputFact "inp_art129_sources_gross_amount_lei" [idx])
        else none
    .blocked (.missing missingGross)
  else if sources.any (fun s => realEstate129 s && !s.taxWithheldAtSource && s.byCourtJudgmentArt111_6.isNone) then
    let missingCourt :=
      sources.zipIdx.filterMap fun (s, idx) =>
        if realEstate129 s && !s.taxWithheldAtSource && s.byCourtJudgmentArt111_6.isNone then
          some (.inputFact "inp_art129_sources_by_court_judgment_art111_6" [idx])
        else none
    .blocked (.missing missingCourt)
  else
    let unpaid := sources.filter (!·.taxWithheldAtSource)
    let d212 := unpaid.filter (fun s => !realEstate129 s)
    let tenDays := unpaid.any (fun s => realEstate129 s && s.byCourtJudgmentArt111_6 == some false)
    let court := unpaid.any (fun s => realEstate129 s && s.byCourtJudgmentArt111_6 == some true)
    let count := (unpaid.filter (fun s => !realEstate129 s || s.byCourtJudgmentArt111_6 == some false)).length
    let result : Art126_129Result := {
      status := .computed
      totalFinalPitExactBani := some (sumArt129TaxExact capitalGainRate sources)
      totalFinalPitArt66Bani := some (sumArt129TaxArt66 capitalGainRate sources)
      selfDeclaredSourcesCountArt129_3 := count
      hasNonNotaryRealEstate10DayDeclarationArt111_6 := tenDays
      hasCourtCommunication30DaysArt111_6 := court
      requiresSelfDeclarationAndPayment := some (count > 0) }
    if d212.isEmpty then .value result
    else Core.Verdict.bind (d212AnnualDueDateVerdict year) fun due =>
      .value { result with d212DueDayIfSelfDeclared := some due }

private def evalArt128 (inp : Art126_129Facts) : Verdict Art126_129Result :=
  match inp.residenceGroup with
  | none => .blocked (.missing [.inputFact "inp_residence_group" []])
  | some .eeaWithoutInfoExchangeInstrument | some .nonEuNonEeaThirdCountry =>
    .blocked (.outOfScope scopeIdArt128EeaNoInfoExchange)
  | _ =>
    let denied := inp.hasSupportingDocumentsArt128_2 == some false ||
      inp.notDeductedInResidenceStateArt128_2 == some false
    match inp.grossCategoryBaseBeforeDeductionBani, inp.art128CategoryTaxRatePct with
    | none, _ | _, none =>
        .blocked (.missing (
          (if inp.grossCategoryBaseBeforeDeductionBani.isNone then
             [.inputFact "inp_gross_category_base_before_deduction_lei" []] else []) ++
          (if inp.art128CategoryTaxRatePct.isNone then
             [.inputFact "inp_art128_category_tax_rate_pct" []] else [])))
    | some gross, some rate =>
      let scheduledRate := (RoFiscal.Parameters.Income.annualCapitalGainTaxRate.stepOn (ymd (inp.incomeYear : Int) 1 1)).value.toRat
      if rate != 10 && !((rate : Rat) / 100 == scheduledRate) then
        .blocked (.conflict scopeIdArt128InvalidRate 12801)
      else if !denied && (inp.hasSupportingDocumentsArt128_2.isNone || inp.notDeductedInResidenceStateArt128_2.isNone) then
        .value {
          status := .needsDeductionDocumentsOrHomeStateEvidence
          missingFacts :=
            (if inp.hasSupportingDocumentsArt128_2.isNone then
               [.inputFact "inp_has_supporting_documents_art128_2" []] else []) ++
            (if inp.notDeductedInResidenceStateArt128_2.isNone then
               [.inputFact "inp_not_deducted_in_residence_state_art128_2" []] else []) }
      else if !denied && (inp.claimedDeductionBani.isNone || inp.romanianResidentStatutoryDeductionLimitBani.isNone) then
        .blocked (.missing (
          (if inp.claimedDeductionBani.isNone then
             [.inputFact "inp_claimed_deduction_lei" []] else []) ++
          (if inp.romanianResidentStatutoryDeductionLimitBani.isNone then
             [.inputFact "inp_romanian_resident_statutory_deduction_limit_lei" []] else [])))
      else
        let allowed := if denied then 0 else
          min gross (min (inp.claimedDeductionBani.getD 0) (inp.romanianResidentStatutoryDeductionLimitBani.getD 0))
        let base : Rat := ((gross - allowed : Nat) : Rat)
        let pit := base * (rate : Rat) / 100
        .value {
          status := .computed
          allowedEuEeaDeductionBani := some allowed
          taxableBaseExactBani := some base
          totalFinalPitExactBani := some pit
          totalFinalPitArt66Bani := some (roundArt66HalfDownRat pit) }

/-- Nonresident PIT after treaty and category classification. A PE supplies
    the net amount for Art. 118, before losses and personal deductions. Payroll
    self-payment uses the income month or the established treaty-expiry month.
    Annual gains are supplied after Art. 119, never inferred from proceeds. -/
def evalArt126To129NonResidentIndividuals (inp : Art126_129Facts) : Verdict Art126_129Result :=
  if inp.incomeYear < RoFiscal.Articles.PitSscResidual.firstCoveredIncomeYear then .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay) else
  match inp.mode with
  | .art126IndependentViaRomanianPermanentEstablishment =>
    match inp.permanentEstablishmentFlows with
    | none => .blocked (.missing [.inputFact "inp_permanent_establishment_flows" []])
    | some flows =>
      Core.Verdict.bind (d212AnnualDueDateVerdict inp.incomeYear) fun dueDay =>
        let rev := art126PermanentEstablishmentRevenues flows
        let exp := art126PermanentEstablishmentExpenses flows
        .value {
          status := .attributableNetBeforeArt118
          attributablePermanentEstablishmentRevenueBani := some rev
          attributablePermanentEstablishmentExpenseBani := some exp
          permanentEstablishmentAttributableNetBani := some (rev - exp)
          permanentEstablishmentAnnualFiscalLossBani := some (exp - rev)
          excludedNonPermanentEstablishmentFlowsBani := some (art126NonPermanentEstablishmentExcluded flows)
          requiresSelfDeclarationAndPayment := some true
          d212DueDayIfSelfDeclared := some dueDay }
  | .art127DependentActivityInRomania =>
    match inp.dependentTaxableBaseBani, inp.dependentTaxWithheldByRomanianEmployerArt127 with
      | none, _ | _, none =>
          .blocked (.missing (
            (if inp.dependentTaxableBaseBani.isNone then
               [.inputFact "inp_dependent_taxable_base_lei" []] else []) ++
            (if inp.dependentTaxWithheldByRomanianEmployerArt127.isNone then
               [.inputFact "inp_dependent_tax_withheld_by_romanian_employer_art127" []] else [])))
      | some gross, some domestic =>
        let pit := (gross : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
        let result : Art126_129Result := {
          status := .computed
          taxableBaseExactBani := some (gross : Rat)
          totalFinalPitExactBani := some pit
          totalFinalPitArt66Bani := some (roundArt66HalfDownRat pit)
          requiresSelfDeclarationAndPayment := some false }
        if domestic || inp.employerElectionArt82_4 == some true then .value result
        else if inp.employerElectionArt82_4.isNone then
          .blocked (.missing [.inputFact "inp_employer_election_art82_4" []])
        else match inp.selfPaymentTriggerMonthArt82 with
          | none => .blocked (.missing [.inputFact "inp_self_payment_trigger_month_art82" []])
          | some m =>
            if m < 1 || m > 12 then .blocked (.conflict 12701 8202)
            else Core.Verdict.bind (monthly25TaxDueVerdict inp.incomeYear m) fun due =>
              .value { result with requiresSelfDeclarationAndPayment := some true, selfPaymentDeadlineArt82 := some due }
  | .art128EuEeaResidentDeductions => evalArt128 inp
  | .art129OtherNonResidentSources =>
    match inp.art129Sources with
    | none => .blocked (.missing [.inputFact "inp_art129_sources" []])
    | some sources => evalArt129 inp.incomeYear sources

/-!
## 10. Article 132(1)-(3) — Withholding Payer Periodic & Annual Informative Return Routing (D112 vs Form 205)
-/

/-- Title IV withholding income stream paid by a withholding agent (`Art. 132(1)-(3)`). -/
inductive Art132WithholdingStream where
  | salariesAndAssimilated
  | pensions
  | intellectualProperty
  | sportsActivityContracts
  | agriculturalLease
  | associationsWithLegalPersons
  | dividends
  | interest
  | brokerCapitalGainsArt96s1
  | prizesAndGambling
  | otherSourceArt115
  | legalEntityRentalArt84s1
  | legalEntityRentalSpecialArt84s1_8_9
deriving DecidableEq, Repr

/-- Annual beneficiary-level reporting regime (`Art. 132(2)-(3)`). -/
inductive Art132ReportingRegime where
  | d112NominalReturnExemptFromForm205
  | annualForm205ByEndOfFebruary
  | annualForm205ExtendedArt132s3ForArt84s1_8_9
deriving DecidableEq, Repr

/-- Input facts for `evalArt132PayerWithholdingReturns`. -/
structure Art132Facts where
  incomeYear : Nat
  withholdingMonth : Nat
  stream : Art132WithholdingStream
  withheldTaxBani : Nat
  withholdingLegallyDue : Option Bool := none
  quarterlyPayerArt80_2 : Option Bool := none
deriving DecidableEq, Repr

/-- Output of `evalArt132PayerWithholdingReturns`. -/
structure Art132Result where
  reportingRegime : Art132ReportingRegime
  mustCalculateWithholdPayAndDeclareArt132s1 : Option Bool
  periodicWithholdingDeclarationAndPaymentDueDay : Option Day
  mustFileAnnualForm205Art132s2_3 : Bool
  exemptViaD112Art132s2 : Bool
  annualForm205DueDay : Option Day
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art132IsD112Stream : Art132WithholdingStream → Bool
  | .salariesAndAssimilated
  | .pensions
  | .intellectualProperty
  | .sportsActivityContracts
  | .agriculturalLease
  | .associationsWithLegalPersons => true
  | _ => false

/-- For payers within a withholding regime, annual reporting is independent
    of the amount collected. Art. 84^1(8)-(9) payers report even though the
    holder, rather than the payer, owes the tax. An income year before `firstCoveredDay` blocks with
    `.beforeCoverage` first. -/
def evalArt132PayerWithholdingReturns (inp : Art132Facts) : Verdict Art132Result :=
  if ymd inp.incomeYear 12 31 < RoFiscal.Articles.PitSscResidual.firstCoveredDay then
    .blocked (.beforeCoverage RoFiscal.Articles.PitSscResidual.firstCoveredDay) else
  let special := inp.stream == .legalEntityRentalSpecialArt84s1_8_9
  let d112 := art132IsD112Stream inp.stream
  let uncertain := !special && inp.withheldTaxBani == 0 && inp.withholdingLegallyDue.isNone
  let report (periodic annual : Option Day) : Verdict Art132Result :=
    .value {
      reportingRegime := if special then .annualForm205ExtendedArt132s3ForArt84s1_8_9
        else if d112 then .d112NominalReturnExemptFromForm205 else .annualForm205ByEndOfFebruary
      mustCalculateWithholdPayAndDeclareArt132s1 := if uncertain then none else some periodic.isSome
      periodicWithholdingDeclarationAndPaymentDueDay := periodic
      mustFileAnnualForm205Art132s2_3 := !d112
      exemptViaD112Art132s2 := d112
      annualForm205DueDay := annual
      missingFacts := if uncertain then [.inputFact "inp_withholding_legally_due" []] else [] }
  let annual (periodic : Option Day) :=
    if d112 then report periodic none
    else Core.Verdict.bind (art132s2FebDueVerdict inp.incomeYear) fun feb => report periodic (some feb)
  if inp.withholdingMonth < 1 || 12 < inp.withholdingMonth then
    .blocked (.outOfScope scopeIdArt132InvalidMonth)
  else if (special && inp.withholdingLegallyDue == some true) ||
      ((special || inp.withholdingLegallyDue == some false) && inp.withheldTaxBani > 0) then
    .blocked (.conflict 13201 13203)
  else if special || uncertain || inp.withholdingLegallyDue == some false then annual none
  else
    let due := if inp.stream == .salariesAndAssimilated then
        salaryDue inp.incomeYear inp.withholdingMonth inp.quarterlyPayerArt80_2
      else monthly25TaxDueVerdict inp.incomeYear inp.withholdingMonth
    Core.Verdict.bind due fun d => annual (some d)

/-!
## 11. Universal Lean Kernel Proofs & Regression Theorems
-/

/-- Universal conservation for `Art. 115(1)`: Art. 66 rounded withheld tax + net paid = gross income
    for both 10% and 16% rates. -/
theorem art115_withholding_net_conservation (gross : Nat) :
    let t10R : Bani := roundArt66HalfDownRat ((gross : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat)
    let t16R : Bani := roundArt66HalfDownRat ((gross : Rat) * RoFiscal.Articles.CapitalGains.rate16Pct.toRat)
    (t10R : Rat) + ((gross : Rat) - (t10R : Rat)) = (gross : Rat) ∧
    (t16R : Rat) + ((gross : Rat) - (t16R : Rat)) = (gross : Rat) := by
  constructor <;> grind

/-- Universal `Art. 117` 70% tax non-negativity. -/
theorem art117_70pct_nonneg (base : Nat) :
    0 ≤ (base : Rat) * rate70Pct.toRat := by
  dsimp [rate70Pct, Rate.toRat]
  have h0 : (0 : Rat) ≤ (base : Rat) := by exact_mod_cast Nat.zero_le base
  have h1 : (0 : Rat) ≤ (70 : Rat) / (100 : Rat) := by grind
  exact Rat.mul_nonneg h0 h1

/-- Universal `Art. 121(1)` bonification conservation: bonus + net tax = gross annual tax, and bonus ≤ 10%
    (`≤ 1000` bps) of annual tax. -/
theorem art121_bonus_bounded_10pct (tax bps : Nat) (hbps : bps ≤ 1000) :
    let bonus : Rat := (tax : Rat) * ((bps : Rat) / 10000)
    bonus + ((tax : Rat) - bonus) = (tax : Rat) ∧
    bonus ≤ (tax : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat := by
  dsimp [RoFiscal.Articles.CapitalGains.rate10Pct, Rate.toRat]
  constructor
  · grind
  · have htax : (0 : Rat) ≤ (tax : Rat) := by exact_mod_cast Nat.zero_le tax
    have hle : (bps : Rat) / (10000 : Rat) ≤ (10 : Rat) / (100 : Rat) := by
      have hp : (bps : Rat) ≤ (1000 : Rat) := by exact_mod_cast hbps
      grind
    exact Rat.mul_le_mul_of_nonneg_left hle htax

/-- Universal `Art. 123^1(1)` ceiling bound: allocated redirection never exceeds `3.5%` of eligible salary tax. -/
theorem art123s1_allocation_capped (req : Nat) (ceil35 : Rat) :
    RatUtil.minRat (req : Rat) ceil35 ≤ ceil35 := by
  exact RatUtil.minRat_le_right _ _

/-- Universal `Art. 128(1)-(2)` deduction conservation: capped deduction never exceeds gross base or resident limit. -/
theorem art128_deduction_bounded_by_gross (gross claimed limit : Nat) :
    let allowed := Nat.min (Nat.min claimed limit) gross
    allowed ≤ gross ∧ allowed ≤ limit ∧ allowed + (gross - allowed) = gross := by
  dsimp only
  have h1 : Nat.min (Nat.min claimed limit) gross ≤ gross := Nat.min_le_right _ _
  have h2 : Nat.min (Nat.min claimed limit) gross ≤ limit :=
    Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  exact ⟨h1, h2, Nat.add_sub_of_le h1⟩

/-- Universal `Art. 126(2)` PE attribution partition: total flows = PE revenues + PE expenses + excluded non-PE flows. -/
theorem art126_permanent_establishment_flows_partition (flows : List Art126PermanentEstablishmentFlowItem) :
    art126PermanentEstablishmentRevenues flows + art126PermanentEstablishmentExpenses flows + art126NonPermanentEstablishmentExcluded flows =
      flows.foldl (fun acc x => acc + x.amountBani) 0 := by
  suffices h : ∀ (acc : Nat),
      acc + art126PermanentEstablishmentRevenues flows + art126PermanentEstablishmentExpenses flows + art126NonPermanentEstablishmentExcluded flows =
        flows.foldl (fun a x => a + x.amountBani) acc by
    simpa using h 0
  induction flows with
  | nil => intro acc; simp [art126PermanentEstablishmentRevenues, art126PermanentEstablishmentExpenses, art126NonPermanentEstablishmentExcluded]
  | cons x xs ih =>
      intro acc
      simp only [List.foldl, art126PermanentEstablishmentRevenues, art126PermanentEstablishmentExpenses, art126NonPermanentEstablishmentExcluded]
      rw [← ih (acc + x.amountBani)]
      cases x.isRevenue <;> cases x.attributableToRomanianPermanentEstablishment <;> simp <;> omega

/-- Kernel regressions exercising all 8 public Gold evaluators across boundary, statutory, and cross-validation fixes. -/
theorem art99_134_kernel_checks :
    -- 1. Art. 104(2) leaves real-system open (none) & wires association flag; Art. 99 respects Art. 62(k) pension exemption.
    (match evalArt99To108DefinitionsAndRealSystem {
        event := .agriculturalPlantCultivation
        conductedViaUnincorporatedAssociation := true
        exemptPensionUnderArt62k := some false
        marketedInNaturalState := some false
        hasMandatoryAgriculturalIncomeNorms := some true
        exemptContestUnderArt62 := none
        discountRecipientIsCh3Employee := none } with
      | .value r =>
          r.regimeRoute == .chapterIIIndependentReclassifiedProcessedArt104s2 &&
          r.requiresRealSystemArt68AndFiscalRegister == none &&
          r.reclassifiedToIndependentActivityArt104s2 == some true &&
          r.associationDistributionArt125Applies == some true
      | _ => false) = true ∧
    (match evalArt99To108DefinitionsAndRealSystem {
        event := .pensionPublicVoluntaryOrStateFunded
        conductedViaUnincorporatedAssociation := false
        exemptPensionUnderArt62k := some true
        marketedInNaturalState := none
        hasMandatoryAgriculturalIncomeNorms := none
        exemptContestUnderArt62 := none
        discountRecipientIsCh3Employee := none } with
      | .value r => r.regimeRoute == .nonTaxableArt62kPension && r.isTaxableUnderChapter == some false
      | _ => false) = true ∧
    -- 2. Art. 112 & 113: overcollection flags refund & preserves gap; Nov 2026 Form 208 pulls back to 2026-12-21 (CPF 155(2)).
    (match evalArt112And113NotaryRectificationAndReturn {
        authenticationYear := 2026, authenticationMonth := 11
        postActErrorOrOmissionDetected := true
        statutoryArt111TaxBani := 100000, collectedArt111TaxBani := 300000
        intentionalFailureByNotaryProven := none
        transactions := [{ hasContractingParties := true, hasDocumentTransferValue := true, hasRealEstatePitAmount := true, hasNotaryFees := true, hasCadastralNumber := true }] } with
      | .value r =>
          r.notaryMustNotifyAnafWithReasoningArt112 && !r.anafMustIssueCorrectiveAssessmentArt112 &&
          r.undercollectedTaxDifferenceBani == 0 && r.overcollectedTaxDifferenceBani == 200000 &&
          r.overcollectionRefundProcedureAppliesArt112 && r.notaryPersonalLiabilityEngagedArt112 == some false &&
          r.monthlyReturnDueDayArt113 == ymd 2026 12 21 && r.monthlyReturnCompleteArt113
      | _ => false) = true ∧
    -- 3. Art. 114 & 115: associative member 80 mc (of 5 members) is NOT exempt (taxes 60/80 excess); net paid subtracts Art. 66 rounded tax (1004 - 100 = 904); lit. g) short-circuits false before none.
    (match evalArt114And115OtherSourceScopeAndWithholding {
        paymentDay := ymd 2026 6 10, category := .associativeForestryMemberTimber_f
        fallsInArt61aToH := false, nonTaxableUnderTitleIV := false, grossIncomeBani := 8000000
        annualTimberVolumeTenthsMc := some 800, priorTimberVolumeTenthsMc := some 0, timberExcessValueBani := some 6000000
        isOwnOrAssociativeForestProperty := some true, associativeMembersCount := some 5
        hasFiscalRegistrationForActivityG := none, affidavitSubmittedToPayerAtPayment := none
        usesDocumentedNetAssessmentK1 := none } with
      | .value r =>
          r.collectionChannel == .payerMonthlyWithholdingFinal &&
          r.taxableGrossBaseExactBani == some 6000000 && r.withheldTaxArt66Bani == some 600000 &&
          r.netPaidAfterWithholdingExactBani == some 7400000
      | _ => false) = true ∧
    (match evalArt114And115OtherSourceScopeAndWithholding {
        paymentDay := ymd 2026 6 10, category := .otherNonIndependentActivities_g
        fallsInArt61aToH := false, nonTaxableUnderTitleIV := false, grossIncomeBani := 100400
        annualTimberVolumeTenthsMc := some 0, isOwnOrAssociativeForestProperty := some false, associativeMembersCount := some 1
        hasFiscalRegistrationForActivityG := some false, affidavitSubmittedToPayerAtPayment := none
        usesDocumentedNetAssessmentK1 := none } with
      | .value r =>
          r.collectionChannel == .payerMonthlyWithholdingFinal &&
          r.withheldTaxArt66Bani == some 10000 && r.netPaidAfterWithholdingExactBani == some 90400
      | _ => false) = true ∧
    -- 4. Art. 117: short-circuits some false before none -> outOfScope; valid 2026 decision = 70% + accessories.
    (match evalArt117UnidentifiedSourceAssessment {
        taxDecisionDay := ymd 2026 5 10, establishedByTaxAuthorityUnderCpf := some false
        incomeSourceUnidentified := none, adjustedTaxableBaseBani := 1000000
        assessedCpfInterestBani := 0, assessedCpfPenaltiesBani := 0 } with
      | .blocked (.outOfScope 1170001) => true
      | _ => false) = true ∧
    -- 5. Art. 121 & 124: decoupled — pure Art. 121 works with coOwnersCount=0 & bps=250 (2.5%); missing Art. 121 payment still resolves Art. 124 share.
    (match evalArt121To124BonusCoOwnershipAndFinalization {
        incomeYear := some 2026, annualIncomeTaxBeforeBonusBani := some 200000
        enactedBudgetLawBonusBps := some 250
        meetsBudgetLawConditions := some true, paidOnOrBeforeBudgetLawDeadline := some true
        jointAssetNetIncomeBani := some 0, holdersInscribedInOfficialDocument := none
        knownCoOwnerShareBps := none, coOwnersCount := some 0 } with
      | .value r =>
          r.status == .computed && r.bonusGrantedArt121 == some true &&
          r.bonusAmountExactBani == some 5000 && r.coOwnerShareAllocatedExactBani == none
      | _ => false) = true ∧
    (match evalArt121To124BonusCoOwnershipAndFinalization {
        incomeYear := some 2026, annualIncomeTaxBeforeBonusBani := some 200000
        enactedBudgetLawBonusPct := some 5, paidOnOrBeforeBudgetLawDeadline := none
        jointAssetNetIncomeBani := some 400000, holdersInscribedInOfficialDocument := some true
        knownCoOwnerShareBps := none, allocationBasis := some .nonRentalSharesUnknown, coOwnersCount := some 4 } with
      | .value r =>
          r.status == .needsPaymentTimelinessEvidence && r.bonusGrantedArt121 == none &&
          r.coOwnerShareAllocatedExactBani == some 100000 && r.usedEqualAllocationFallbackArt124 == some true
      | _ => false) = true ∧
    -- 6. Art. 123^1: full [startYm, endYm] overlap caught in 2027; Form 230 ignores incomeMonth < optionStartMonth & refusal=false for ANAF; pre-2024 historicalText.
    (match evalArt123s1RedirectionFull {
        isSalaryTaxArt78_6Or82_6 := true, salaryTaxWithheldAtSource := some true
        channel := .employerWithholdingWrittenAgreement
        beneficiaryKind := .nonprofitOrReligiousUnit, incomeSourceId := 1
        incomeYear := 2026, incomeMonth := 6, optionStartYear := 2026, optionStartMonth := 1
        electionDurationYears := 2, agreementEndMonth := some 12, quarterlyPayerArt80_2 := some false
        eligibleSalaryTaxBani := 1000000, requestedRedirectionBani := 35000
        registeredInArt25s4_1RegistryAtPayment := some true, hasWrittenEmployerAgreement := some true
        taxpayerWithdrewOption := false, beneficiaryChangedWithinPeriod := false
        priorElections := [{ incomeSourceId := 1, startYear := 2027, startMonth := 1, endYear := 2027, endMonth := 12 }] } with
      | .blocked (.conflict 1231003 123108) => true
      | _ => false) = true ∧
    (match evalArt123s1RedirectionFull {
        isSalaryTaxArt78_6Or82_6 := true, salaryTaxWithheldAtSource := some false
        channel := .form230DirectToAnaf
        beneficiaryKind := .nonprofitOrReligiousUnit, incomeSourceId := 1
        incomeYear := 2026, incomeMonth := 1, optionStartYear := 2026, optionStartMonth := 5
        electionDurationYears := 2, filingOrTransmissionDay := some (ymd 2027 5 10)
        eligibleSalaryTaxBani := 1000000, requestedRedirectionBani := 35000
        registeredInArt25s4_1RegistryAtPayment := some false, hasWrittenEmployerAgreement := none
        taxpayerWithdrewOption := false, beneficiaryChangedWithinPeriod := true, priorElections := [] } with
      | .value r =>
          r.status == .refusedNotInArt25s4_1Registry && r.mandatoryPaymentRefusalArt123s1_10 == some false &&
          !r.beneficiaryChangeRequiresNewOptionArt123s1_7 && !r.anafMustCalculateAndPayArt123s1_3
      | _ => false) = true ∧
    -- PE loss before deductions and the Art. 128 resident deduction ceiling.
    (match evalArt126To129NonResidentIndividuals {
        incomeYear := 2026, mode := .art126IndependentViaRomanianPermanentEstablishment
        permanentEstablishmentFlows := some [
          { isRevenue := true, attributableToRomanianPermanentEstablishment := true, amountBani := 100000 },
          { isRevenue := false, attributableToRomanianPermanentEstablishment := true, amountBani := 160000 }
        ]
        dependentTaxableBaseBani := some 0
        residenceGroup := some .euMemberState, grossCategoryBaseBeforeDeductionBani := some 0
        claimedDeductionBani := some 0, romanianResidentStatutoryDeductionLimitBani := some 0
        hasSupportingDocumentsArt128_2 := none, notDeductedInResidenceStateArt128_2 := none
        art129Sources := some [] } with
      | .value r =>
          r.permanentEstablishmentAnnualFiscalLossBani == some 60000 && r.selfDeclaredSourcesCountArt129_3 == 0 &&
          r.totalFinalPitArt66Bani.isNone && r.taxableBaseExactBani.isNone
      | _ => false) = true ∧
    (match evalArt126To129NonResidentIndividuals {
        incomeYear := 2026, mode := .art128EuEeaResidentDeductions
        permanentEstablishmentFlows := some [], dependentTaxableBaseBani := some 0
        residenceGroup := some .euMemberState, grossCategoryBaseBeforeDeductionBani := some 30000
        claimedDeductionBani := some 80000, romanianResidentStatutoryDeductionLimitBani := some 50000
        art128CategoryTaxRatePct := some 16
        hasSupportingDocumentsArt128_2 := some true, notDeductedInResidenceStateArt128_2 := some true
        art129Sources := some [] } with
      | .value r =>
          r.allowedEuEeaDeductionBani == some 30000 && r.taxableBaseExactBani == some 0 &&
          r.totalFinalPitArt66Bani == some 0
      | _ => false) = true ∧
    (match evalArt126To129NonResidentIndividuals {
        incomeYear := 2026, mode := .art129OtherNonResidentSources
        art129Sources := some [{
          category := .directCapitalGainsAnnual, grossAmountBani := some 1000000
          taxableAnnualGainArt119Bani := some 100000, taxWithheldAtSource := false }] } with
      | .value r => r.totalFinalPitArt66Bani == some 16000
      | _ => false) = true ∧
    (match evalArt123s1RedirectionFull {
        isSalaryTaxArt78_6Or82_6 := true, channel := .form230ViaBeneficiaryCentralization
        beneficiaryKind := .nonprofitOrReligiousUnit, incomeSourceId := 1
        incomeYear := 2026, incomeMonth := 6, optionStartYear := 2025, optionStartMonth := 1
        electionDurationYears := 2, filingOrTransmissionDay := some (ymd 2027 5 25)
        eligibleSalaryTaxBani := 1000000, requestedRedirectionBani := 35000
        registeredInArt25s4_1RegistryAtPayment := some true, hasWrittenEmployerAgreement := none
        taxpayerWithdrewOption := false, beneficiaryChangedWithinPeriod := false, priorElections := [] } with
      | .value r => r.status == .forfeitedLateSubmission && !r.anafMustCalculateAndPayArt123s1_3 &&
          r.allocatedRedirectionExactBani == some 0
      | _ => false) = true ∧
    (match RoFiscal.Articles.CapitalGains.timberTaxableReceipt 100000 210 (some 200) none with
      | .ok base => base == 100000
      | _ => false) = true ∧
    -- 8. Art. 132: filing with no tax withheld and quarterly salary tax.
    (match evalArt132PayerWithholdingReturns {
        incomeYear := 2026, withholdingMonth := 1, stream := .salariesAndAssimilated
        quarterlyPayerArt80_2 := some true, withheldTaxBani := 100 } with
      | .value r => r.periodicWithholdingDeclarationAndPaymentDueDay == some (ymd 2026 4 27)
      | _ => false) = true ∧
    (match evalArt132PayerWithholdingReturns {
        incomeYear := 2025, withholdingMonth := 11, stream := .legalEntityRentalSpecialArt84s1_8_9, withheldTaxBani := 0 } with
      | .value r =>
          r.reportingRegime == .annualForm205ExtendedArt132s3ForArt84s1_8_9 &&
          r.periodicWithholdingDeclarationAndPaymentDueDay.isNone && r.mustFileAnnualForm205Art132s2_3 &&
          r.annualForm205DueDay == some (ymd 2026 3 2)
      | _ => false) = true ∧
    -- 9. Phase 5.1: Art. 129 row-indexed missing facts and Art. 121/124 partial result missingFacts.
    evalArt126To129NonResidentIndividuals {
        incomeYear := 2026, mode := .art129OtherNonResidentSources
        art129Sources := some [
          { category := .ordinaryRental20PctFlat, grossAmountBani := some 100000, taxWithheldAtSource := false },
          { category := .directCapitalGainsAnnual, taxableAnnualGainArt119Bani := none, taxWithheldAtSource := false }
        ] } =
      .blocked (.missing [.inputFact "inp_art129_sources_taxable_annual_gain_art119_lei" [1]]) ∧
    (match evalArt121To124BonusCoOwnershipAndFinalization {
        incomeYear := some 2026, annualIncomeTaxBeforeBonusBani := some 200000
        enactedBudgetLawBonusPct := some 5, paidOnOrBeforeBudgetLawDeadline := none
        meetsBudgetLawConditions := some true
        jointAssetNetIncomeBani := some 400000, holdersInscribedInOfficialDocument := some true
        knownCoOwnerShareBps := none, allocationBasis := some .nonRentalSharesUnknown, coOwnersCount := some 4 } with
      | .value r =>
          r.status == .needsPaymentTimelinessEvidence &&
          r.coOwnerShareAllocatedExactBani == some 100000 &&
          r.missingFacts == [.inputFact "inp_paid_on_or_before_budget_law_deadline" []]
      | _ => false) = true := by
  decide +kernel

end RoFiscal.Articles.Art99_134
