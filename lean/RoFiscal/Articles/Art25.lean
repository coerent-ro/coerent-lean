-- ABOUTME: Kernel-verified Gold evaluators for Legea 227/2015 Article 25 (Titlul II - Cheltuieli) covering paragraphs (2) through (14).
-- ABOUTME: Closes deterministic decision gaps across limits, exclusions, ANAF register, special entities, receivables, recapture, FVOCI and IPO listing.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02

namespace RoFiscal.Articles.Art25

open RoFiscal.Core
open RoFiscal.Corpus

/-! ## 1. Provenance Pinning for All 18 Active Paragraphs of Article 25 -/

private def art25_cites : List Cite := [
  { art := 2500, para :=  100, textSha := 0xc278b594c1c9e0116422ab3c88ac2ed71932ed69fe46fb4fbae824f5fe5055ab }, -- Art. 25(1)
  { art := 2500, para :=  200, textSha := 0xa0635f9dddd29b598992012ed106fd2af838051716639a325adbb11fadc30337 }, -- Art. 25(2)
  { art := 2500, para :=  201, textSha := 0x0ba666971d918c23030747e97fe218c34955d4e500d30def3de0d483c6bd1e4b }, -- Art. 25(2^1)
  { art := 2500, para :=  300, textSha := 0x5eb29f3c04598f21f3f5e22e5702f474ead2c5b1cb4c73f5c9b3e882575fb53a }, -- Art. 25(3)
  { art := 2500, para :=  400, textSha := 0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead }, -- Art. 25(4)
  { art := 2500, para :=  401, textSha := 0x27f0356f0f75cabbaec45741f39f4cbfa1cf4c93064eb36cafd6610915fd1a00 }, -- Art. 25(4^1)
  { art := 2500, para :=  500, textSha := 0x912a3a0f27a400a380207d61d405d453b57fd5b79e9daf2c812766add577b578 }, -- Art. 25(5)
  { art := 2500, para :=  600, textSha := 0xf0d2deab0181def39c3c48254e1eb2c11357f12a04ecfdf14394cf7b42271fcf }, -- Art. 25(6)
  { art := 2500, para :=  700, textSha := 0x03ca609a85445b9526b057b5e994ecdea6473e34b5b7f47e52c31efb5e139290 }, -- Art. 25(7)
  { art := 2500, para :=  800, textSha := 0x4e1986617100f8b6cae0640240f35c1f915f5d644e2057c7fe89b96b38be32bf }, -- Art. 25(8)
  { art := 2500, para :=  900, textSha := 0xae38738a15aadabcb5a391cde4e761045d720c6f6a2f91776ca925aee1f8bccd }, -- Art. 25(9)
  { art := 2500, para := 1000, textSha := 0x1552761053f091fca3e934187682273320c2627ba19c0e85dbbc36cfebc79c40 }, -- Art. 25(10)
  { art := 2500, para := 1100, textSha := 0x58ab0ae0f7a5c390b31253af1fcbabe099cd5b3745525fd801e0fea563c06bd0 }, -- Art. 25(11)
  { art := 2500, para := 1200, textSha := 0x9c8ac9bb4968890b0098108a3c085cbff3a8a72659b3db90b8e4cf51a7e15db4 }, -- Art. 25(12)
  { art := 2500, para := 1201, textSha := 0xa0457c7182386559cc102e5db8660e82479dfa0818fae8c61c93ee71bcb91af9 }, -- Art. 25(12^1)
  { art := 2500, para := 1300, textSha := 0x6d8c8f202efeb7e313270280ccd5e6435be9e7ff3506f6a3bdd1ec95b4fdcd77 }, -- Art. 25(13)
  { art := 2500, para := 1400, textSha := 0x4ca6ad0c2cf3b07bc7ac6d132cb96afea107a42762f00cc99ee066e7a5c87fa5 }, -- Art. 25(14)
  { art := 2500, para := 1500, textSha := 0x310d806c706a9e3f63fcd2f8ec483c7d3274b9522442a462508b3314944b5e71 }  -- Art. 25(15)
]

private def citeMatchesT02 (c : Cite) : Bool :=
  match RoFiscal.Generated.CF.T02.tree.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem art25_cites_fresh :
    art25_cites.all citeMatchesT02 = true := by
  decide +kernel

/-! ## 1b. Core Art. 25 Caps, Protocol, Social, Assigned Receivables, NGO Dues & Sponsorship -/

private def eurToLei (eurAmount : Rat) (rate : BnrRate) : Rat :=
  eurAmount * ((rate.ron4 : Rat) / 10000)

private theorem cappedList_le_raw (cap : Rat) : ∀ xs : List Rat,
    (xs.map (fun x => RatUtil.minRat (RatUtil.clampNonneg x) cap)).sum ≤ (xs.map RatUtil.clampNonneg).sum
  | [] => Rat.le_refl
  | x :: rest => by
      simp only [List.map_cons, List.sum_cons]
      have h1 : RatUtil.minRat (RatUtil.clampNonneg x) cap ≤ RatUtil.clampNonneg x := RatUtil.minRat_le_left _ _
      exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr (cappedList_le_raw cap rest))

structure ProtocolResult where
  statutoryBase : Rat
  statutoryCap : Rat
  deductible : Rat
  nonDeductible : Rat
deriving DecidableEq, Repr

/-- `Art. 25(3) lit. a)`: Protocol expenses (`<= 2% * max(0, accountingProfit + citExpense + protocolExpense)`).
    `protocolExpense` includes collected VAT on gifts exceeding 100 lei. -/
def evalProtocol (accountingProfit citExpense protocolExpense : Rat) : ProtocolResult :=
  let base := RatUtil.clampNonneg (accountingProfit + citExpense + protocolExpense)
  let cap := (2 / 100 : Rat) * base
  let raw := RatUtil.clampNonneg protocolExpense
  let ded := RatUtil.minRat raw cap
  { statutoryBase := base
    statutoryCap := cap
    deductible := ded
    nonDeductible := raw - ded }

theorem protocol_conservation_and_bounds (p t e : Rat) :
    let r := evalProtocol p t e
    r.deductible + r.nonDeductible = RatUtil.clampNonneg e ∧
    0 ≤ r.deductible ∧ r.deductible ≤ r.statutoryCap ∧ 0 ≤ r.nonDeductible := by
  dsimp only [evalProtocol]
  refine ⟨by grind, RatUtil.minRat_nonneg (RatUtil.clampNonneg_nonneg _)
    (Rat.mul_nonneg (by decide +kernel) (RatUtil.clampNonneg_nonneg _)), RatUtil.minRat_le_right _ _, ?_⟩
  have h := RatUtil.minRat_le_left (RatUtil.clampNonneg e) ((2 / 100 : Rat) * RatUtil.clampNonneg (p + t + e))
  grind

def earlyEducationChildMonthCapLei : Rat := 1500
def privateScholarshipCapLei : Rat := 1500

structure SocialExpenseFacts where
  salaryExpenseFund : Rat
  otherSocialExpenses : Rat
  earlyEducationPerChildMonths : List Rat
  privateScholarships : List Rat
deriving DecidableEq, Repr

structure SocialExpenseResult where
  socialCap : Rat
  eligibleBefore5PctCap : Rat
  totalOutlay : Rat
  deductible : Rat
  nonDeductible : Rat
deriving DecidableEq, Repr

/-- `Art. 25(3) lit. b)` & `Art. 25(13)`: Combined 5% payroll social expense ceiling with
    per-child-month `1,500 lei` early education cap and per-scholarship `1,500 lei` private scholarship cap. -/
def evalSocialExpenseDeduction (inp : SocialExpenseFacts) : SocialExpenseResult :=
  let cap := (5 / 100 : Rat) * RatUtil.clampNonneg inp.salaryExpenseFund
  let eligEdu := (inp.earlyEducationPerChildMonths.map fun x =>
    RatUtil.minRat (RatUtil.clampNonneg x) earlyEducationChildMonthCapLei).sum
  let eligSch := (inp.privateScholarships.map fun x =>
    RatUtil.minRat (RatUtil.clampNonneg x) privateScholarshipCapLei).sum
  let eligTotal := RatUtil.clampNonneg inp.otherSocialExpenses + eligEdu + eligSch
  let rawTotal := RatUtil.clampNonneg inp.otherSocialExpenses +
                  (inp.earlyEducationPerChildMonths.map RatUtil.clampNonneg).sum +
                  (inp.privateScholarships.map RatUtil.clampNonneg).sum
  let ded := RatUtil.minRat eligTotal cap
  { socialCap := cap
    eligibleBefore5PctCap := eligTotal
    totalOutlay := rawTotal
    deductible := ded
    nonDeductible := rawTotal - ded }

theorem social_conservation_and_bounds (inp : SocialExpenseFacts) :
    let r := evalSocialExpenseDeduction inp
    r.deductible + r.nonDeductible = r.totalOutlay ∧
    r.deductible ≤ r.socialCap ∧
    0 ≤ r.nonDeductible := by
  dsimp only [evalSocialExpenseDeduction]
  refine ⟨by grind, RatUtil.minRat_le_right _ _, ?_⟩
  have hEdu := cappedList_le_raw earlyEducationChildMonthCapLei inp.earlyEducationPerChildMonths
  have hSch := cappedList_le_raw privateScholarshipCapLei inp.privateScholarships
  apply RatUtil.sub_nonneg_of_le
  refine Rat.le_trans (RatUtil.minRat_le_left _ _) ?_
  grind

def assignedReceivableDeductibleLoss (receivableValue assignmentPrice : Rat)
    (isSovereignOrDebtInstrument : Bool) : Rat :=
  let netLoss := RatUtil.clampNonneg (receivableValue - assignmentPrice)
  if isSovereignOrDebtInstrument then netLoss else (30 / 100 : Rat) * netLoss

def ngoDuesDeductible (duesLei : Rat) (bnr : BnrRate) : Rat :=
  RatUtil.minRat (RatUtil.clampNonneg duesLei) (eurToLei 4000 bnr)

/-- Named `FactKey` alias for missing ANAF Register of non-profit/cult entities status at sponsorship
    contract date (`Art. 25(4) lit. i)` & `Art. 25(4^1)`, `T02` node `art = 2500, para = 401`). -/
def fkAnafRegisterAtContractDate : FactKey := .historicalText 2500 401

/-- Verbatim `Art. 25(4) lit. i)` & `lit. ț)` beneficiary classification:
    ANAF Register enrollment at contract date is required ONLY for `.nonProfitOrCult`. -/
inductive SponsorshipBeneficiaryKind where
  | nonProfitOrCult
  | publicInstitutionOrLibraryOrPatronage
  | unicefOrSpecialIntlOrg
deriving DecidableEq, Repr

/-- Single sponsorship outlay (`Art. 25(4) lit. i)` or `lit. ț)`). -/
structure SponsorshipItem where
  sponsorshipAmount : Rat
  beneficiaryKind : SponsorshipBeneficiaryKind
  registeredInAnafAtContract : Option Bool
deriving DecidableEq, Repr

structure SponsorshipFacts where
  sponsorshipAmount : Rat
  turnover : Rat
  citBeforeCredit : Rat
  beneficiaryKind : SponsorshipBeneficiaryKind
  registeredInAnafAtContract : Option Bool
deriving DecidableEq, Repr

structure SponsorshipResult where
  expenseDeductible : Rat
  turnoverCap : Rat
  citCap : Rat
  statutoryCap : Rat
  taxCredit : Rat
  citAfterCredit : Rat
  carryforward : Rat
deriving DecidableEq, Repr

def sponsorshipKnownEligible (it : SponsorshipItem) : Rat :=
  let amt := RatUtil.clampNonneg it.sponsorshipAmount
  match it.beneficiaryKind with
  | .publicInstitutionOrLibraryOrPatronage | .unicefOrSpecialIntlOrg => amt
  | .nonProfitOrCult =>
      match it.registeredInAnafAtContract with
      | some true => amt
      | _ => 0

def sponsorshipUnknownEligible (it : SponsorshipItem) : Rat :=
  let amt := RatUtil.clampNonneg it.sponsorshipAmount
  match it.beneficiaryKind, it.registeredInAnafAtContract with
  | .nonProfitOrCult, none => amt
  | _, _ => 0

private theorem sponsorshipKnownEligible_bounds (it : SponsorshipItem) :
    0 ≤ sponsorshipKnownEligible it ∧ sponsorshipKnownEligible it ≤ RatUtil.clampNonneg it.sponsorshipAmount := by
  unfold sponsorshipKnownEligible
  cases it.beneficiaryKind with
  | publicInstitutionOrLibraryOrPatronage => exact ⟨RatUtil.clampNonneg_nonneg _, Rat.le_refl⟩
  | unicefOrSpecialIntlOrg => exact ⟨RatUtil.clampNonneg_nonneg _, Rat.le_refl⟩
  | nonProfitOrCult =>
      cases it.registeredInAnafAtContract with
      | none => exact ⟨Rat.le_refl, RatUtil.clampNonneg_nonneg _⟩
      | some b =>
          cases b with
          | true => exact ⟨RatUtil.clampNonneg_nonneg _, Rat.le_refl⟩
          | false => exact ⟨Rat.le_refl, RatUtil.clampNonneg_nonneg _⟩

private theorem sponsorshipKnownEligible_sum_bounds : ∀ items : List SponsorshipItem,
    0 ≤ (items.map sponsorshipKnownEligible).sum ∧
    (items.map sponsorshipKnownEligible).sum ≤ (items.map (fun it => RatUtil.clampNonneg it.sponsorshipAmount)).sum
  | [] => ⟨Rat.le_refl, Rat.le_refl⟩
  | it :: rest => by
      simp only [List.map_cons, List.sum_cons]
      have ⟨h0, hle⟩ := sponsorshipKnownEligible_bounds it
      have ⟨hr0, hrle⟩ := sponsorshipKnownEligible_sum_bounds rest
      exact ⟨Rat.add_nonneg h0 hr0,
        Rat.le_trans (Rat.add_le_add_right.mpr hle) (Rat.add_le_add_left.mpr hrle)⟩

/-- `Art. 25(4) lit. i), (4^1), lit. ț)` combined sponsorship tax credit evaluator across a list
    of sponsorships: sums all eligible `lit. i)` (NGO/cult/public/mecenat) and `lit. ț)` (UNICEF /
    special international organizations) outlays before applying the single cap
    `min(0.75% * turnover, 20% * CIT)`. -/
def evalSponsorships (turnover citBeforeCredit : Rat) (items : List SponsorshipItem) :
    Verdict SponsorshipResult :=
  let tCap := (75 / 10000 : Rat) * RatUtil.clampNonneg turnover
  let cCap := (20 / 100 : Rat) * RatUtil.clampNonneg citBeforeCredit
  let cap := RatUtil.minRat tCap cCap
  let knownElig := (items.map sponsorshipKnownEligible).sum
  let unknownElig := (items.map sponsorshipUnknownEligible).sum
  let mkRes (credit : Rat) : SponsorshipResult :=
    { expenseDeductible := 0, turnoverCap := tCap, citCap := cCap, statutoryCap := cap,
      taxCredit := credit, citAfterCredit := RatUtil.clampNonneg citBeforeCredit - credit, carryforward := 0 }
  if cap ≤ knownElig then
    .value (mkRes cap)
  else if 0 < unknownElig then
    .blocked (.missing [fkAnafRegisterAtContractDate])
  else
    .value (mkRes (RatUtil.minRat knownElig cap))

/-- Single-item convenience wrapper delegating to `evalSponsorships`. -/
def evalSponsorship (inp : SponsorshipFacts) : Verdict SponsorshipResult :=
  evalSponsorships inp.turnover inp.citBeforeCredit
    [{ sponsorshipAmount := inp.sponsorshipAmount
       beneficiaryKind := inp.beneficiaryKind
       registeredInAnafAtContract := inp.registeredInAnafAtContract }]

theorem sponsorships_zero_expense_zero_carryforward_and_bounds (turnover citBeforeCredit : Rat)
    (items : List SponsorshipItem) (r : SponsorshipResult)
    (h : evalSponsorships turnover citBeforeCredit items = .value r) :
    r.expenseDeductible = 0 ∧
    r.carryforward = 0 ∧
    r.taxCredit ≤ r.turnoverCap ∧
    r.taxCredit ≤ r.citCap ∧
    r.taxCredit ≤ (items.map (fun it => RatUtil.clampNonneg it.sponsorshipAmount)).sum := by
  have ⟨_, hSumLe⟩ := sponsorshipKnownEligible_sum_bounds items
  unfold evalSponsorships at h
  dsimp only at h
  split at h
  · next hSat =>
      injection h with heq; subst heq
      exact ⟨rfl, rfl, RatUtil.minRat_le_left _ _, RatUtil.minRat_le_right _ _, Rat.le_trans hSat hSumLe⟩
  · split at h
    · contradiction
    · injection h with heq; subst heq
      exact ⟨rfl, rfl,
        Rat.le_trans (RatUtil.minRat_le_right _ _) (RatUtil.minRat_le_left _ _),
        Rat.le_trans (RatUtil.minRat_le_right _ _) (RatUtil.minRat_le_right _ _),
        Rat.le_trans (RatUtil.minRat_le_left _ _) hSumLe⟩

theorem sponsorship_zero_expense_zero_carryforward_and_bounds (inp : SponsorshipFacts)
    (r : SponsorshipResult) (h : evalSponsorship inp = .value r) :
    r.expenseDeductible = 0 ∧
    r.carryforward = 0 ∧
    r.taxCredit ≤ r.turnoverCap ∧
    r.taxCredit ≤ r.citCap ∧
    r.taxCredit ≤ RatUtil.clampNonneg inp.sponsorshipAmount := by
  have hAll := sponsorships_zero_expense_zero_carryforward_and_bounds
    inp.turnover inp.citBeforeCredit
    [{ sponsorshipAmount := inp.sponsorshipAmount
       beneficiaryKind := inp.beneficiaryKind
       registeredInAnafAtContract := inp.registeredInAnafAtContract }] r h
  simpa [Rat.add_zero] using hAll

/-! ## 2. Salaries and Salary-Equivalent Expenses (`Art. 25(2)` & `HG 1/2016 Titlul II pct. 14`) -/

inductive SalaryArt25Exception where
  | none
  | para3SocialOrVouchers
  | para4ShareholderBenefit
  | para4EquitySettled
  | para4CashSettledUntaxedTitleIV
  | otherPara3Or4Rule
  | unknown
deriving DecidableEq, Repr

inductive SalaryExpenseStatus where
  | fullyDeductible
  | governedByPara3Limit
  | nonDeductiblePara4Q
  | nonDeductiblePara4R
  | governedByPara3Or4Exception
  | outsideArt25Para2
  | needsEvidence
deriving DecidableEq, Repr

structure SalaryExpenseFacts where
  definedUnderTitleIV : Option Bool
  individualPitExemptOrReduced : Bool
  art25Exception : SalaryArt25Exception
  expenseLei : Option Rat
deriving DecidableEq, Repr

structure SalaryExpenseResult where
  decision : SalaryExpenseStatus
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(2)` and `HG 1/2016 Titlul II pct. 14`: salary and salary-equivalent expenses defined
    under Title IV are deductible for corporate profit tax regardless of individual PIT treatment,
    except those governed by paragraphs (3) and (4). -/
def evalArt25SalaryExpense (f : SalaryExpenseFacts) : SalaryExpenseResult :=
  match f.definedUnderTitleIV with
  | none => ⟨.needsEvidence, none, none, [.inputFact "f_defined_under_title_iv" []]⟩
  | some false => ⟨.outsideArt25Para2, none, none, []⟩
  | some true =>
      match f.art25Exception with
      | .unknown => ⟨.needsEvidence, none, none, [.inputFact "f_art25_exception" []]⟩
      | .none =>
          ⟨.fullyDeductible, f.expenseLei.map RatUtil.clampNonneg, f.expenseLei.map (fun _ => 0), []⟩
      | .para3SocialOrVouchers => ⟨.governedByPara3Limit, none, none, []⟩
      | .para4EquitySettled =>
          ⟨.nonDeductiblePara4Q, f.expenseLei.map (fun _ => 0), f.expenseLei.map RatUtil.clampNonneg, []⟩
      | .para4CashSettledUntaxedTitleIV =>
          ⟨.nonDeductiblePara4R, f.expenseLei.map (fun _ => 0), f.expenseLei.map RatUtil.clampNonneg, []⟩
      | .para4ShareholderBenefit | .otherPara3Or4Rule =>
          ⟨.governedByPara3Or4Exception, none, none, []⟩

theorem salary_expense_independent_of_individual_pit (f : SalaryExpenseFacts) (b : Bool) :
    evalArt25SalaryExpense { f with individualPitExemptOrReduced := b } =
      evalArt25SalaryExpense f := by
  unfold evalArt25SalaryExpense
  rfl

/-! ## 3. Employer Telework Expenses (`Art. 25(2^1)`) -/

inductive TeleworkExpenseStatus where
  | fullyDeductible
  | outsideArt25Para2s1
  | needsEvidence
deriving DecidableEq, Repr

structure TeleworkExpenseFacts where
  borneByEmployer : Option Bool
  employeeInLegalTeleworkRegime : Option Bool
  relatedToTeleworkActivity : Option Bool
  expenseLei : Option Rat
deriving DecidableEq, Repr

structure TeleworkExpenseResult where
  decision : TeleworkExpenseStatus
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(2^1)`: expenses borne by the employer relating to telework activity for employees
    working under the legal telework regime are deductible for corporate profit tax. -/
def evalArt25TeleworkExpense (f : TeleworkExpenseFacts) : TeleworkExpenseResult :=
  match f.borneByEmployer, f.employeeInLegalTeleworkRegime, f.relatedToTeleworkActivity with
  | some false, _, _ | _, some false, _ | _, _, some false =>
      ⟨.outsideArt25Para2s1, none, none, []⟩
  | some true, some true, some true =>
      ⟨.fullyDeductible, f.expenseLei.map RatUtil.clampNonneg, f.expenseLei.map (fun _ => 0), []⟩
  | _, _, _ =>
      let missing : List FactKey :=
        (if f.borneByEmployer.isNone then [.inputFact "f_borne_by_employer" []] else []) ++
        (if f.employeeInLegalTeleworkRegime.isNone then [.inputFact "f_employee_in_legal_telework_regime" []] else []) ++
        (if f.relatedToTeleworkActivity.isNone then [.inputFact "f_related_to_telework_activity" []] else [])
      ⟨.needsEvidence, none, none, missing⟩

theorem telework_full_deductible_iff (f : TeleworkExpenseFacts) :
    (evalArt25TeleworkExpense f).decision = .fullyDeductible ↔
      f.borneByEmployer = some true ∧
      f.employeeInLegalTeleworkRegime = some true ∧
      f.relatedToTeleworkActivity = some true := by
  unfold evalArt25TeleworkExpense
  cases f.borneByEmployer <;> cases f.employeeInLegalTeleworkRegime <;>
    cases f.relatedToTeleworkActivity <;> simp
  all_goals rename_i a; try cases a
  all_goals try (rename_i b; cases b)
  all_goals try (rename_i c; cases c)
  all_goals simp

/-! ## 4. Social Expense Category & Early-Education Eligibility (`Art. 25(3) lit. b)` & `Art. 25(13)`) -/

inductive SocialExpenseCategory where
  | pct1AidsForEventsOrChildren
  | pct2AdministeredSocialUnits
  | pct3GiftsVouchersHealthTourismMiners
  | pct3s1EarlyEducation
  | pct4OtherCcmOrInternalReg
  | art25s13PrivateScholarship
  | nonSocialExpense
deriving DecidableEq, Repr

inductive SocialEligibilityStatus where
  | eligibleUnder5PctCap
  | ineligibleForSocialCap
  | needsEvidence
deriving DecidableEq, Repr

structure SocialEligibilityFacts where
  category : SocialExpenseCategory
  salaryExpenseFundLei : Rat
  otherEligibleSocialUsedLei : Rat
  itemOutlayLei : Rat
  earlyEduChildMonthOutlaysLei : List Rat
  earlyEduEmployerMonthlyLimitLei : Option Rat
  earlyEduSingleParentSingleEmployer : Option Bool
  earlyEduSwornDeclarationObtained : Option Bool
  earlyEduPaidDirectlyByEmployee : Bool
  earlyEduEmployeeSupportingDocs : Option Bool
  ccmOrInternalRegBasis : Option Bool
  privateScholarshipOutlaysLei : List Rat
deriving DecidableEq, Repr

structure SocialEligibilityResult where
  decision : SocialEligibilityStatus
  socialCap5PctLei : Rat
  itemEligibleBefore5PctLei : Option Rat
  itemDeductibleLei : Option Rat
  itemNonDeductibleLei : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def applyMarginalSocialCap (salaryFund otherUsed itemRaw itemEligible : Rat) :
    Rat × Rat × Rat :=
  let cap := (5 / 100 : Rat) * RatUtil.clampNonneg salaryFund
  let remainingCap := RatUtil.clampNonneg (cap - RatUtil.clampNonneg otherUsed)
  let ded := RatUtil.minRat itemEligible remainingCap
  (cap, ded, itemRaw - ded)

/-- `Art. 25(3) lit. b)` (pct. 1–4, including `pct. 3^1` + `Art. 76(4^1) lit. i)`) and `Art. 25(13)`:
    caps EACH child-month early-education unit individually at `min(employerLimit, 1,500 lei)` and
    EACH private scholarship individually at `1,500 lei` before applying the marginal 5% payroll
    social-expense ceiling. Never pools ceilings across children, months, or scholarships. -/
def evalArt25SocialEligibility (f : SocialEligibilityFacts) : SocialEligibilityResult :=
  let cap := (5 / 100 : Rat) * RatUtil.clampNonneg f.salaryExpenseFundLei
  let raw := RatUtil.clampNonneg f.itemOutlayLei
  match f.category with
  | .nonSocialExpense =>
      ⟨.ineligibleForSocialCap, cap, some 0, some 0, some raw, []⟩
  | .pct1AidsForEventsOrChildren | .pct2AdministeredSocialUnits | .pct3GiftsVouchersHealthTourismMiners =>
      let (_, ded, nonDed) := applyMarginalSocialCap f.salaryExpenseFundLei f.otherEligibleSocialUsedLei raw raw
      ⟨.eligibleUnder5PctCap, cap, some raw, some ded, some nonDed, []⟩
  | .pct4OtherCcmOrInternalReg =>
      match f.ccmOrInternalRegBasis with
      | none => ⟨.needsEvidence, cap, none, none, none, [.inputFact "f_ccm_or_internal_reg_basis" []]⟩
      | some false => ⟨.ineligibleForSocialCap, cap, some 0, some 0, some raw, []⟩
      | some true =>
          let (_, ded, nonDed) := applyMarginalSocialCap f.salaryExpenseFundLei f.otherEligibleSocialUsedLei raw raw
          ⟨.eligibleUnder5PctCap, cap, some raw, some ded, some nonDed, []⟩
  | .pct3s1EarlyEducation =>
      if f.earlyEduChildMonthOutlaysLei.isEmpty then
        ⟨.needsEvidence, cap, none, none, none, [.inputFact "f_early_edu_child_month_outlays_lei" []]⟩
      else
        let eduRaw := (f.earlyEduChildMonthOutlaysLei.map RatUtil.clampNonneg).sum
        let effUnitCap :=
          match f.earlyEduEmployerMonthlyLimitLei with
          | none => earlyEducationChildMonthCapLei
          | some empLim => RatUtil.minRat (RatUtil.clampNonneg empLim) earlyEducationChildMonthCapLei
        let docsOk : Option Bool :=
          if f.earlyEduPaidDirectlyByEmployee then f.earlyEduEmployeeSupportingDocs else some true
        match f.earlyEduSingleParentSingleEmployer, f.earlyEduSwornDeclarationObtained, docsOk with
        | some false, _, _ | _, some false, _ | _, _, some false =>
            ⟨.ineligibleForSocialCap, cap, some 0, some 0, some eduRaw, []⟩
        | some true, some true, some true =>
            let elig := (f.earlyEduChildMonthOutlaysLei.map (fun x => RatUtil.minRat (RatUtil.clampNonneg x) effUnitCap)).sum
            let (_, ded, nonDed) := applyMarginalSocialCap f.salaryExpenseFundLei f.otherEligibleSocialUsedLei eduRaw elig
            ⟨.eligibleUnder5PctCap, cap, some elig, some ded, some nonDed, []⟩
        | _, _, _ =>
            let missing : List FactKey :=
              (if f.earlyEduSingleParentSingleEmployer.isNone then
                [.inputFact "f_early_edu_single_parent_single_employer" []]
              else []) ++
              (if f.earlyEduSwornDeclarationObtained.isNone then
                [.inputFact "f_early_edu_sworn_declaration_obtained" []]
              else []) ++
              (if f.earlyEduPaidDirectlyByEmployee && f.earlyEduEmployeeSupportingDocs.isNone then
                [.inputFact "f_early_edu_employee_supporting_docs" []]
              else [])
            ⟨.needsEvidence, cap, none, none, none, missing⟩
  | .art25s13PrivateScholarship =>
      if f.privateScholarshipOutlaysLei.isEmpty then
        ⟨.needsEvidence, cap, none, none, none, [.inputFact "f_private_scholarship_outlays_lei" []]⟩
      else
        let schRaw := (f.privateScholarshipOutlaysLei.map RatUtil.clampNonneg).sum
        let elig := (f.privateScholarshipOutlaysLei.map (fun x => RatUtil.minRat (RatUtil.clampNonneg x) privateScholarshipCapLei)).sum
        let (_, ded, nonDed) := applyMarginalSocialCap f.salaryExpenseFundLei f.otherEligibleSocialUsedLei schRaw elig
        ⟨.eligibleUnder5PctCap, cap, some elig, some ded, some nonDed, []⟩

/-! ## 5. Limited Protocol Gift VAT, Vouchers, Perishables & Norm-Capped Losses (`Art. 25(3) lit. a), c), d), e), f)`) -/

inductive LimitedNormExpenseCase where
  | litA_protocolWithGiftVat
      (accountingProfitLei : Rat)
      (citExpenseLei : Rat)
      (baseProtocolExpenseLei : Rat)
      (collectedVatOnGiftsOver100Lei : Rat)
  | litC_mealTicketsAndHolidayVouchers
      (expenseLei : Rat)
      (statutoryLawLimitLei : Option Rat)
      (grantedUnderLaw : Option Bool)
  | litD_shrinkagePerishablesHandling
      (actualLossLei : Rat)
      (statutoryNormLimitLei : Option Rat)
  | litE_technologicalLosses
      (actualLossLei : Rat)
      (ownConsumptionNormLimitLei : Option Rat)
  | litF_electricityDistributionTechConsumption
      (isElectricityDistributor : Option Bool)
      (actualConsumptionExpenseLei : Rat)
      (ownTechNormLimitLei : Option Rat)
      (anreApprovedNormLimitLei : Option Rat)
deriving DecidableEq, Repr

inductive LimitedNormStatus where
  | calculated
  | outsideArt25Para3Limit
  | needsEvidence
deriving DecidableEq, Repr

structure LimitedNormResult where
  decision : LimitedNormStatus
  applicableBaseOrOutlayLei : Option Rat
  applicableLimitLei : Option Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(3) lit. a), c), d), e), f)`: evaluates protocol including collected VAT on gifts
    exceeding 100 lei, employer meal tickets and holiday vouchers within statutory limits,
    legal perishability/handling losses, own-norm technological losses, and electricity
    distribution technological consumption (own norm, falling back to ANRE-approved norm). -/
def evalArt25LimitedNormsAndVouchers (c : LimitedNormExpenseCase) : LimitedNormResult :=
  match c with
  | .litA_protocolWithGiftVat profit cit baseProto giftVat =>
      let totalProto := RatUtil.clampNonneg baseProto + RatUtil.clampNonneg giftVat
      let res := evalProtocol profit cit totalProto
      ⟨.calculated, some totalProto, some res.statutoryCap, some res.deductible, some res.nonDeductible, []⟩
  | .litC_mealTicketsAndHolidayVouchers expense limOpt underLaw =>
      let raw := RatUtil.clampNonneg expense
      match underLaw with
      | some false => ⟨.outsideArt25Para3Limit, some raw, none, none, none, []⟩
      | none =>
          ⟨.needsEvidence, some raw, none, none, none,
            [.inputFact "c_lit_c_meal_tickets_and_holiday_vouchers_granted_under_law" []]⟩
      | some true =>
          match limOpt with
          | none =>
              ⟨.needsEvidence, some raw, none, none, none,
                [.inputFact "c_lit_c_meal_tickets_and_holiday_vouchers_statutory_law_limit_lei" []]⟩
          | some lim =>
              let cap := RatUtil.clampNonneg lim
              let ded := RatUtil.minRat raw cap
              ⟨.calculated, some raw, some cap, some ded, some (raw - ded), []⟩
  | .litD_shrinkagePerishablesHandling actual limOpt =>
      let raw := RatUtil.clampNonneg actual
      match limOpt with
      | none =>
          ⟨.needsEvidence, some raw, none, none, none,
            [.inputFact "c_lit_d_shrinkage_perishables_handling_statutory_norm_limit_lei" []]⟩
      | some lim =>
          let cap := RatUtil.clampNonneg lim
          let ded := RatUtil.minRat raw cap
          ⟨.calculated, some raw, some cap, some ded, some (raw - ded), []⟩
  | .litE_technologicalLosses actual normOpt =>
      let raw := RatUtil.clampNonneg actual
      match normOpt with
      | none =>
          ⟨.needsEvidence, some raw, none, none, none,
            [.inputFact "c_lit_e_technological_losses_own_consumption_norm_limit_lei" []]⟩
      | some norm =>
          let cap := RatUtil.clampNonneg norm
          let ded := RatUtil.minRat raw cap
          ⟨.calculated, some raw, some cap, some ded, some (raw - ded), []⟩
  | .litF_electricityDistributionTechConsumption isDistOpt actual ownOpt anreOpt =>
      let raw := RatUtil.clampNonneg actual
      match isDistOpt with
      | some false => ⟨.outsideArt25Para3Limit, some raw, none, none, none, []⟩
      | none =>
          ⟨.needsEvidence, some raw, none, none, none,
            [.inputFact "c_lit_f_electricity_distribution_tech_consumption_is_electricity_distributor" []]⟩
      | some true =>
          match ownOpt, anreOpt with
          | some ownNorm, _ =>
              let cap := RatUtil.clampNonneg ownNorm
              let ded := RatUtil.minRat raw cap
              ⟨.calculated, some raw, some cap, some ded, some (raw - ded), []⟩
          | none, some anreNorm =>
              let cap := RatUtil.clampNonneg anreNorm
              let ded := RatUtil.minRat raw cap
              ⟨.calculated, some raw, some cap, some ded, some (raw - ded), []⟩
          | none, none =>
              ⟨.needsEvidence, some raw, none, none, none,
                [.inputFact "c_lit_f_electricity_distribution_tech_consumption_own_tech_norm_limit_lei" [],
                 .inputFact "c_lit_f_electricity_distribution_tech_consumption_anre_approved_norm_limit_lei" []]⟩

/-! ## 6. Service Housing & Residential Headquarters (`Art. 25(3) lit. j), k), k^1)` & `HG pct. 15(2)-(3)`) -/

inductive PremisesExpenseCase where
  | litJ_serviceHousing
      (expenseLei : Rat)
      (occupiedByEligiblePersonnel : Option Bool)
      (law114BuiltAreaSqm : Option Rat)
      (totalBuiltAreaSqm : Option Rat)
  | litK_headquartersInPersonalResidence
      (expenseLei : Rat)
      (contractedAreaSqm : Option Rat)
      (totalResidenceAreaSqm : Option Rat)
      (alsoUsedPersonally : Option Bool)
      (hasContractAndSupportingDocs : Option Bool)
  | litK1_purchasedResidentialHeadquarters
      (expenseLei : Rat)
      (usedPersonallyByShareholders : Option Bool)
      (usedExclusivelyForBusiness : Option Bool)
deriving DecidableEq, Repr

inductive PremisesExpenseStatus where
  | deductibleUnderRatioOrCap
  | fullyDeductible
  | nonDeductibleShareholderBenefitPara4D
  | outsideServiceHousingScope
  | undocumentedZeroDeduction
  | invalidAreaInput
  | needsEvidence
deriving DecidableEq, Repr

structure PremisesExpenseResult where
  decision : PremisesExpenseStatus
  deductibleShare : Option Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  bareLaw114StatutoryDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(3) lit. j), k), k^1)` and `HG 1/2016 Titlul II pct. 15(2)-(3)`:
    - `lit. j)`: service housing for eligible personnel: computes `deductibleLei` using
      `HG 1/2016 Titlul II pct. 15(2)`'s +10% allowance (`min(1, 1.10 * law114BuiltArea / totalBuiltArea)`)
      and separately reports `bareLaw114StatutoryDeductibleLei` (`min(1, law114BuiltArea / totalBuiltArea)`)
      to surface the norm-vs-statute difference transparently.
    - `lit. k)`: headquarters in individual's residence = `contractedArea / totalArea`, cut by 50% if also used personally.
    - `lit. k^1)`: purchased residential headquarters = 0% if used personally by shareholders (`Art. 25(4)(d)`),
      100% if exclusive business use, 50% if mixed non-shareholder use. -/
def evalArt25HousingAndPremises (c : PremisesExpenseCase) : PremisesExpenseResult :=
  match c with
  | .litJ_serviceHousing expense occOpt law114Opt totalOpt =>
      let raw := RatUtil.clampNonneg expense
      match occOpt with
      | some false => ⟨.outsideServiceHousingScope, some 0, some 0, some raw, some 0, []⟩
      | none =>
          ⟨.needsEvidence, none, none, none, none,
            [.inputFact "c_lit_j_service_housing_occupied_by_eligible_personnel" []]⟩
      | some true =>
          match law114Opt, totalOpt with
          | some lawArea, some totalArea =>
              if lawArea ≤ 0 ∨ totalArea ≤ 0 then
                ⟨.invalidAreaInput, none, none, none, none, []⟩
              else
                let allowed := lawArea * (110 / 100 : Rat)
                let share := RatUtil.minRat 1 (allowed / totalArea)
                let ded := raw * share
                let bareShare := RatUtil.minRat 1 (lawArea / totalArea)
                let bareDed := raw * bareShare
                let dec := if share == 1 then .fullyDeductible else .deductibleUnderRatioOrCap
                ⟨dec, some share, some ded, some (raw - ded), some bareDed, []⟩
          | _, _ =>
              let missing : List FactKey :=
                (if law114Opt.isNone then [.inputFact "c_lit_j_service_housing_law114_built_area_sqm" []] else []) ++
                (if totalOpt.isNone then [.inputFact "c_lit_j_service_housing_total_built_area_sqm" []] else [])
              ⟨.needsEvidence, none, none, none, none, missing⟩
  | .litK_headquartersInPersonalResidence expense contractOpt totalOpt mixedOpt docsOpt =>
      let raw := RatUtil.clampNonneg expense
      match docsOpt with
      | some false => ⟨.undocumentedZeroDeduction, some 0, some 0, some raw, none, []⟩
      | none =>
          ⟨.needsEvidence, none, none, none, none,
            [.inputFact "c_lit_k_headquarters_in_personal_residence_has_contract_and_supporting_docs" []]⟩
      | some true =>
          match contractOpt, totalOpt, mixedOpt with
          | some cArea, some tArea, some isMixed =>
              if cArea < 0 ∨ tArea ≤ 0 ∨ tArea < cArea then
                ⟨.invalidAreaInput, none, none, none, none, []⟩
              else
                let areaShare := cArea / tArea
                let share := if isMixed then areaShare * (1 / 2 : Rat) else areaShare
                let ded := raw * share
                let dec := if share == 1 then .fullyDeductible else .deductibleUnderRatioOrCap
                ⟨dec, some share, some ded, some (raw - ded), none, []⟩
          | _, _, _ =>
              let missing : List FactKey :=
                (if contractOpt.isNone then [.inputFact "c_lit_k_headquarters_in_personal_residence_contracted_area_sqm" []] else []) ++
                (if totalOpt.isNone then [.inputFact "c_lit_k_headquarters_in_personal_residence_total_residence_area_sqm" []] else []) ++
                (if mixedOpt.isNone then [.inputFact "c_lit_k_headquarters_in_personal_residence_also_used_personally" []] else [])
              ⟨.needsEvidence, none, none, none, none, missing⟩
  | .litK1_purchasedResidentialHeadquarters expense shareholderUseOpt exclusiveOpt =>
      let raw := RatUtil.clampNonneg expense
      match shareholderUseOpt with
      | some true =>
          ⟨.nonDeductibleShareholderBenefitPara4D, some 0, some 0, some raw, none, []⟩
      | none =>
          ⟨.needsEvidence, none, none, none, none,
            [.inputFact "c_lit_k1_purchased_residential_headquarters_used_personally_by_shareholders" []]⟩
      | some false =>
          match exclusiveOpt with
          | none =>
              ⟨.needsEvidence, none, none, none, none,
                [.inputFact "c_lit_k1_purchased_residential_headquarters_used_exclusively_for_business" []]⟩
          | some true => ⟨.fullyDeductible, some 1, some raw, some 0, none, []⟩
          | some false =>
              let ded := raw * (1 / 2 : Rat)
              ⟨.deductibleUnderRatioOrCap, some (1 / 2 : Rat), some ded, some (raw - ded), none, []⟩

theorem premises_litK1_shareholder_always_zero (expense : Rat) (ex : Option Bool) :
    evalArt25HousingAndPremises (.litK1_purchasedResidentialHeadquarters expense (some true) ex) =
      ⟨.nonDeductibleShareholderBenefitPara4D, some 0, some 0, some (RatUtil.clampNonneg expense), none, []⟩ := by
  rfl

/-! ## 7. Non-Taxable Revenue Expense Allocation & IFRS FVOCI Reserves (`Art. 25(4) lit. e)` & `Art. 25(12^1)`) -/

inductive CommonExpenseAllocationMethod where
  | proportionalRevenueWeight
  | rationalAllocationShare
deriving DecidableEq, Repr

inductive FvociArt23Status where
  | allExemptArt23LitI
  | allTaxableArt19Para8
  | mixedExemptAndTaxable (exemptPortionLei : Rat)
deriving DecidableEq, Repr

inductive NonTaxableAllocationStatus where
  | directAttribution
  | rationalAllocationApplied
  | proportionalWeightApplied
  | zeroTotalRevenueNeedsAlternativeBasis
  | invalidShareOrRevenues
  | needsEvidence
deriving DecidableEq, Repr

structure NonTaxableAllocationFacts where
  hasDistinctAccounting : Option Bool
  directExpensesForNonTaxableLei : Rat
  allocationMethod : CommonExpenseAllocationMethod
  rationalShare : Option Rate
  commonAndManagementExpensesLei : Rat
  totalBookedRevenuesLei : Rat
  allocableNonTaxableRevenuesLei : Rat
  excludedArt23DEFGLMORevenuesLei : Rat
  ifrsTaxpayer : Bool
  irrevocableFvociParticipationsOption : Bool
  participationsSoldOrAssigned : Bool
  fvociArt23LitIStatus : Option FvociArt23Status
  ifrsFvociReserveCreditOnDisposalLei : Rat
deriving DecidableEq

structure NonTaxableAllocationResult where
  status : NonTaxableAllocationStatus
  includedFvociNumeratorLei : Option Rat
  includedFvociDenominatorLei : Option Rat
  allocationWeight : Option Rat
  nonDeductibleExpenseLei : Option Rat
  deductibleCommonExpenseLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4) lit. e)`, `HG 1/2016 Titlul II pct. 17(4^1)`, `Art. 19(8)`, and `Art. 25(12^1)`:
    allocates expenses related to non-taxable revenues directly when accounting identifies them,
    or allocates management/administration/common expenses by a rational share or exact proportional
    non-taxable revenue weight — excluding `Art. 23 lit. d), e), f), g), l), m), o)` from the
    numerator, including realized IFRS irrevocable-FVOCI participation disposal reserve credits in
    the denominator (and in the numerator ONLY for the exempt `Art. 23 lit. i)` portion; taxable
    `Art. 19(8)` credits enter total revenue only), and requesting an alternative basis when total
    revenue is zero. -/
def evalArt25NonTaxableExpenseAllocation (f : NonTaxableAllocationFacts) :
    NonTaxableAllocationResult :=
  match f.hasDistinctAccounting with
  | none => ⟨.needsEvidence, none, none, none, none, none, [.inputFact "f_has_distinct_accounting" []]⟩
  | some true =>
      ⟨.directAttribution, some 0, some 0, some 1, some (RatUtil.clampNonneg f.directExpensesForNonTaxableLei), some 0, []⟩
  | some false =>
      let common := RatUtil.clampNonneg f.commonAndManagementExpensesLei
      match f.allocationMethod with
      | .rationalAllocationShare =>
          match f.rationalShare with
          | none => ⟨.needsEvidence, none, none, none, none, none, [.inputFact "f_rational_share_pct" []]⟩
          | some r =>
              if r.den < r.num then
                ⟨.invalidShareOrRevenues, none, none, none, none, none, []⟩
              else
                let w := r.toRat
                let nonDed := common * w
                ⟨.rationalAllocationApplied, some 0, some 0, some w, some nonDed, some (common - nonDed), []⟩
      | .proportionalRevenueWeight =>
          let fvociRaw := RatUtil.clampNonneg f.ifrsFvociReserveCreditOnDisposalLei
          let needsFvociCheck :=
            f.ifrsTaxpayer && f.irrevocableFvociParticipationsOption &&
            f.participationsSoldOrAssigned && decide (0 < fvociRaw)
          let fvociRes : Option (Bool × Rat × Rat) :=
            if !needsFvociCheck then some (true, 0, 0)
            else match f.fvociArt23LitIStatus with
              | none => none
              | some .allExemptArt23LitI => some (true, fvociRaw, fvociRaw)
              | some .allTaxableArt19Para8 => some (true, 0, fvociRaw)
              | some (.mixedExemptAndTaxable ex) =>
                  if ex < 0 ∨ fvociRaw < ex then some (false, 0, 0)
                  else some (true, ex, fvociRaw)
          match fvociRes with
          | none => ⟨.needsEvidence, none, none, none, none, none, [.inputFact "f_fvoci_art23_lit_i_status" []]⟩
          | some (false, _, _) => ⟨.invalidShareOrRevenues, none, none, none, none, none, []⟩
          | some (true, fvociNum, fvociDen) =>
              let allocNonTax := RatUtil.clampNonneg f.allocableNonTaxableRevenuesLei
              let totalRev := RatUtil.clampNonneg f.totalBookedRevenuesLei
              let exclRev := RatUtil.clampNonneg f.excludedArt23DEFGLMORevenuesLei
              if totalRev < allocNonTax + exclRev then
                ⟨.invalidShareOrRevenues, some fvociNum, some fvociDen, none, none, none, []⟩
              else
                let num := allocNonTax + fvociNum
                let den := totalRev + fvociDen
                if den == 0 then
                  ⟨.zeroTotalRevenueNeedsAlternativeBasis, some fvociNum, some fvociDen, none, none, none, []⟩
                else
                  let w := num / den
                  let nonDed := common * w
                  ⟨.proportionalWeightApplied, some fvociNum, some fvociDen, some w,
                    some nonDed, some (common - nonDed), []⟩

/-! ## 8. Association & NGO Dues (`Art. 25(4) lit. k)` vs `Art. 25(1)` & Statutory Dues) -/

inductive AssociationDuesRecipientKind where
  | chamberEmployerOrTradeUnionPara1
  | statutoryMandatoryDuesByLaw
  | ngoOrProfessionalAssociation
deriving DecidableEq, Repr

inductive AssociationDuesStatus where
  | fullyDeductiblePara1OrLaw
  | cappedAtEur4000LitK
  | nonDeductibleUnrelatedToActivity
  | needsEvidence
deriving DecidableEq, Repr

structure AssociationDuesResult where
  decision : AssociationDuesStatus
  capLei : Option Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4) lit. k)` and `Art. 25(1)`: separates chambers of commerce, employer organizations,
    trade unions (`Art. 25(1)`) and legally mandated dues (uncapped) from activity-related NGO /
    professional association dues capped at the lei equivalent of EUR 4,000/year. -/
def evalArt25AssociationDues
    (recipient : AssociationDuesRecipientKind)
    (relatedToActivity : Option Bool)
    (duesLei : Rat)
    (bnr : BnrRate) : AssociationDuesResult :=
  let raw := RatUtil.clampNonneg duesLei
  match recipient with
  | .chamberEmployerOrTradeUnionPara1 | .statutoryMandatoryDuesByLaw =>
      ⟨.fullyDeductiblePara1OrLaw, none, some raw, some 0, []⟩
  | .ngoOrProfessionalAssociation =>
      match relatedToActivity with
      | none => ⟨.needsEvidence, none, none, none, [.inputFact "related_to_activity" []]⟩
      | some false => ⟨.nonDeductibleUnrelatedToActivity, some 0, some 0, some raw, []⟩
      | some true =>
          let cap := eurToLei 4000 bnr
          let ded := RatUtil.minRat raw cap
          ⟨.cappedAtEur4000LitK, some cap, some ded, some (raw - ded), []⟩

/-! ## 9. Sponsorship & UNICEF Profit-Tax Redirection (`Art. 25(4) lit. ț)` & `Art. 42(4)`) -/

inductive RedirectionBeneficiaryKind where
  | unicefOrSpecialIntlOrg
  | nonProfitOrCult
  | publicInstitutionOrLibraryOrPatronage
deriving DecidableEq, Repr

inductive RedirectionStatus where
  | redirectionPermitted
  | ineligibleOwesMinimumTurnoverTax
  | ineligibleUnregisteredAtPaymentDate
  | ineligibleMissedAnnualReturnDeadline
  | ineligibleNotFiscalGroupResponsible
  | noUnusedCapRemaining
  | needsEvidence
deriving DecidableEq, Repr

structure SponsorshipRedirectionFacts where
  turnoverLei : Rat
  citDueLei : Rat
  isOg26StateOwnedOperatorOug115 : Option Bool
  owesMinimumTurnoverTaxImcaArt18s1 : Option Bool
  priorCarryforwardAppliedLei : Rat
  directSponsorshipCreditUsedLei : Rat
  priorRedirectionFormsFiledLei : Rat
  requestedRedirectionLei : Rat
  beneficiaryKind : RedirectionBeneficiaryKind
  beneficiaryInAnafRegisterAtPaymentDate : Option Bool
  filedByAnnualCitReturnDeadline : Option Bool
  isFiscalGroupMember : Bool
  filedByResponsibleLegalEntity : Option Bool
deriving DecidableEq, Repr

structure SponsorshipRedirectionResult where
  decision : RedirectionStatus
  statutoryCapLei : Option Rat
  maxRedirectableLei : Option Rat
  allowedRedirectionLei : Option Rat
  anafRegisterRequired : Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4) lit. ț)`, `Art. 42(4)`, `Art. 18^1` (`OPANAF 3562/2024`), and `OUG 115/2023 Art. LX`:
    computes the remaining profit-tax redirection ceiling after prior carryforwards, direct
    sponsorship/UNICEF credits, and prior redirection forms filed for the same fiscal year;
    enforces the 0.15% turnover cap for OG 26/2013 state-owned operators vs 0.75% ordinary cap,
    bars redirection when minimum turnover tax (IMCA) is owed, waives ANAF Register enrollment for
    UNICEF and special-agreement international organizations, and checks deadline and fiscal-group
    responsible entity status. -/
def evalArt25SponsorshipRedirection (f : SponsorshipRedirectionFacts) :
    SponsorshipRedirectionResult :=
  let needReg := f.beneficiaryKind == .nonProfitOrCult
  let groupOk : Option Bool :=
    if f.isFiscalGroupMember then f.filedByResponsibleLegalEntity else some true
  let regOk : Option Bool :=
    if needReg then f.beneficiaryInAnafRegisterAtPaymentDate else some true
  let capAndMax : Option (Rat × Rat) :=
    match f.isOg26StateOwnedOperatorOug115 with
    | none => none
    | some isOg26 =>
        let tRate : Rat := if isOg26 then (15 / 10000 : Rat) else (75 / 10000 : Rat)
        let tCap := tRate * RatUtil.clampNonneg f.turnoverLei
        let cCap := (20 / 100 : Rat) * RatUtil.clampNonneg f.citDueLei
        let cap := RatUtil.minRat tCap cCap
        let used :=
          RatUtil.clampNonneg f.priorCarryforwardAppliedLei +
          RatUtil.clampNonneg f.directSponsorshipCreditUsedLei +
          RatUtil.clampNonneg f.priorRedirectionFormsFiledLei
        some (cap, RatUtil.clampNonneg (cap - used))
  let capOpt := capAndMax.map Prod.fst
  let maxOpt := capAndMax.map Prod.snd
  if f.owesMinimumTurnoverTaxImcaArt18s1 == some true then
    ⟨.ineligibleOwesMinimumTurnoverTax, capOpt, some 0, some 0, needReg, []⟩
  else if groupOk == some false then
    ⟨.ineligibleNotFiscalGroupResponsible, capOpt, maxOpt, some 0, needReg, []⟩
  else if f.filedByAnnualCitReturnDeadline == some false then
    ⟨.ineligibleMissedAnnualReturnDeadline, capOpt, maxOpt, some 0, needReg, []⟩
  else if regOk == some false then
    ⟨.ineligibleUnregisteredAtPaymentDate, capOpt, maxOpt, some 0, needReg, []⟩
  else
    match f.owesMinimumTurnoverTaxImcaArt18s1, capAndMax, groupOk, f.filedByAnnualCitReturnDeadline, regOk with
    | some false, some (cap, maxRedir), some true, some true, some true =>
        if maxRedir == 0 then
          ⟨.noUnusedCapRemaining, some cap, some 0, some 0, needReg, []⟩
        else
          ⟨.redirectionPermitted, some cap, some maxRedir, some (RatUtil.minRat (RatUtil.clampNonneg f.requestedRedirectionLei) maxRedir), needReg, []⟩
    | _, _, _, _, _ =>
        let missing : List FactKey :=
          (if f.isOg26StateOwnedOperatorOug115.isNone then [.inputFact "f_is_og26_state_owned_operator_oug115" []] else []) ++
          (if f.owesMinimumTurnoverTaxImcaArt18s1.isNone then [.inputFact "f_owes_minimum_turnover_tax_imca_art18s1" []] else []) ++
          (if needReg && f.beneficiaryInAnafRegisterAtPaymentDate.isNone then [.inputFact "f_beneficiary_in_anaf_register_at_payment_date" []] else []) ++
          (if f.filedByAnnualCitReturnDeadline.isNone then [.inputFact "f_filed_by_annual_cit_return_deadline" []] else []) ++
          (if f.isFiscalGroupMember && f.filedByResponsibleLegalEntity.isNone then [.inputFact "f_filed_by_responsible_legal_entity" []] else [])
        ⟨.needsEvidence, capOpt, maxOpt, none, needReg, missing⟩

theorem unicef_redirection_never_requires_anaf_register (f : SponsorshipRedirectionFacts)
    (h : f.beneficiaryKind = .unicefOrSpecialIntlOrg) :
    (evalArt25SponsorshipRedirection f).anafRegisterRequired = false ∧
    (evalArt25SponsorshipRedirection f).decision ≠ .ineligibleUnregisteredAtPaymentDate := by
  have hneq : (RedirectionBeneficiaryKind.unicefOrSpecialIntlOrg == .nonProfitOrCult) = false := rfl
  have hreg : (some true == some false) = false := rfl
  unfold evalArt25SponsorshipRedirection
  rw [h, hneq]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hreg]
  repeat (first | split | exact ⟨rfl, by simp⟩)

/-! ## 10. Missing or Degraded Inventory & Depreciable Assets (`Art. 25(4) lit. c)` & `HG pct. 17(2)-(3)`) -/

inductive InventoryLossException where
  | none
  | pct1CalamityOrForceMajeureInAffectedZone
  | pct2InsuredAsset
  | pct3QualitativelyDegradedWithDestructionProof
  | pct4ExpiringFoodTransferredUnderWasteLaw
  | pct5AnimalByProductsDisposedUnderWasteLaw
  | pct6UnfitAgriFoodToCompostBiogasNeutralization
  | pct7OtherGoodsPastStatutoryExpiry
  | unknown
deriving DecidableEq, Repr

inductive InventoryLossStatus where
  | deductibleUnderStatutoryException
  | outsideLitCImputableLoss
  | nonDeductibleLitC
  | needsEvidence
deriving DecidableEq, Repr

structure InventoryLossFacts where
  isImputable : Option Bool
  exception : InventoryLossException
  assetExpenseLei : Rat
  relatedTitleVIIVatDueLei : Rat
deriving DecidableEq, Repr

structure InventoryLossResult where
  decision : InventoryLossStatus
  totalOutlayWithVatLei : Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4) lit. c)` and `HG 1/2016 Titlul II pct. 17(2)-(3)`: non-imputable missing or
    degraded inventory/depreciable fixed assets and related Title VII VAT are non-deductible
    unless one of the seven statutory exceptions (pct. 1–7) is satisfied. -/
def evalArt25InventoryAndAssetLoss (f : InventoryLossFacts) : InventoryLossResult :=
  let total := RatUtil.clampNonneg f.assetExpenseLei + RatUtil.clampNonneg f.relatedTitleVIIVatDueLei
  match f.isImputable with
  | none => ⟨.needsEvidence, total, none, none, [.inputFact "f_is_imputable" []]⟩
  | some true => ⟨.outsideLitCImputableLoss, total, none, none, []⟩
  | some false =>
      match f.exception with
      | .unknown => ⟨.needsEvidence, total, none, none, [.inputFact "f_exception" []]⟩
      | .none => ⟨.nonDeductibleLitC, total, some 0, some total, []⟩
      | .pct1CalamityOrForceMajeureInAffectedZone
      | .pct2InsuredAsset
      | .pct3QualitativelyDegradedWithDestructionProof
      | .pct4ExpiringFoodTransferredUnderWasteLaw
      | .pct5AnimalByProductsDisposedUnderWasteLaw
      | .pct6UnfitAgriFoodToCompostBiogasNeutralization
      | .pct7OtherGoodsPastStatutoryExpiry =>
          ⟨.deductibleUnderStatutoryException, total, some total, some 0, []⟩

/-! ## 11. Receivable Write-Off Losses (`Art. 25(4) lit. h)` & `HG pct. 17(5)`) -/

inductive ReceivableWriteOffException where
  | none
  | pct1ConfirmedReorganizationPlanLaw85
  | pct2ClosedBankruptcyCourtRuling
  | pct3DebtorDeceasedUnrecoverableFromHeirs
  | pct4DebtorDissolvedOrLiquidatedNoSuccessor
  | pct5DebtorMajorFinancialDifficulties
  | pct6InsuredReceivable
  | unknown
deriving DecidableEq, Repr

inductive ReceivableWriteOffStatus where
  | fullyDeductibleCoveredByProvisionOrException
  | partiallyDeductibleProvisionOnly
  | nonDeductibleUncoveredLoss
  | needsEvidence
deriving DecidableEq, Repr

structure ReceivableWriteOffFacts where
  writeOffLossLei : Rat
  art26DeductibleProvisionLei : Rat
  exception : ReceivableWriteOffException
  reorganizationPlanImplemented : Option Bool
deriving DecidableEq, Repr

structure ReceivableWriteOffResult where
  decision : ReceivableWriteOffStatus
  provisionCoveredLei : Rat
  uncoveredLossLei : Rat
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4) lit. h)` and `HG 1/2016 Titlul II pct. 17(5)`: splits a written-off receivable loss
    into the part covered by a deductible Art. 26 provision (deductible) and the uncovered excess,
    which is deductible only when one of statutory cases pct. 1–6 applies; under `pct. 1`, court
    confirmation alone is insufficient — implementation (`punerea în aplicare`) of the confirmed
    reorganization plan is required. -/
def evalArt25ReceivableWriteOff (f : ReceivableWriteOffFacts) : ReceivableWriteOffResult :=
  let loss := RatUtil.clampNonneg f.writeOffLossLei
  let covered := RatUtil.minRat loss (RatUtil.clampNonneg f.art26DeductibleProvisionLei)
  let uncovered := loss - covered
  if uncovered == 0 then
    ⟨.fullyDeductibleCoveredByProvisionOrException, covered, 0, some loss, some 0, []⟩
  else
    match f.exception with
    | .unknown => ⟨.needsEvidence, covered, uncovered, none, none, [.inputFact "f_exception" []]⟩
    | .none =>
        let dec := if covered == 0 then .nonDeductibleUncoveredLoss else .partiallyDeductibleProvisionOnly
        ⟨dec, covered, uncovered, some covered, some uncovered, []⟩
    | .pct1ConfirmedReorganizationPlanLaw85 =>
        match f.reorganizationPlanImplemented with
        | none => ⟨.needsEvidence, covered, uncovered, none, none, [.inputFact "f_reorganization_plan_implemented" []]⟩
        | some false =>
            let dec := if covered == 0 then .nonDeductibleUncoveredLoss else .partiallyDeductibleProvisionOnly
            ⟨dec, covered, uncovered, some covered, some uncovered, []⟩
        | some true =>
            ⟨.fullyDeductibleCoveredByProvisionOrException, covered, uncovered, some loss, some 0, []⟩
    | .pct2ClosedBankruptcyCourtRuling
    | .pct3DebtorDeceasedUnrecoverableFromHeirs
    | .pct4DebtorDissolvedOrLiquidatedNoSuccessor
    | .pct5DebtorMajorFinancialDifficulties
    | .pct6InsuredReceivable =>
        ⟨.fullyDeductibleCoveredByProvisionOrException, covered, uncovered, some loss, some 0, []⟩

theorem writeoff_conservation (f : ReceivableWriteOffFacts) (d n : Rat)
    (h1 : (evalArt25ReceivableWriteOff f).deductibleLei = some d)
    (h2 : (evalArt25ReceivableWriteOff f).nonDeductibleLei = some n) :
    d + n = RatUtil.clampNonneg f.writeOffLossLei := by
  unfold evalArt25ReceivableWriteOff at h1 h2
  dsimp only at h1 h2
  by_cases h0 : (RatUtil.clampNonneg f.writeOffLossLei - RatUtil.minRat (RatUtil.clampNonneg f.writeOffLossLei) (RatUtil.clampNonneg f.art26DeductibleProvisionLei) == 0) = true
  · simp [h0] at h1 h2
    subst h1; subst h2; grind
  · simp [h0] at h1 h2
    cases he : f.exception <;> rw [he] at h1 h2
    · simp at h1 h2; subst h1; subst h2; grind
    · cases hi : f.reorganizationPlanImplemented <;> rw [hi] at h1 h2
      · simp at h1
      · cases ‹Bool› <;> simp at h1 h2 <;> (subst h1; subst h2; grind)
    · simp at h1 h2; subst h1; subst h2; grind
    · simp at h1 h2; subst h1; subst h2; grind
    · simp at h1 h2; subst h1; subst h2; grind
    · simp at h1 h2; subst h1; subst h2; grind
    · simp at h1 h2; subst h1; subst h2; grind
    · simp at h1

/-! ## 12. Remaining Non-Deductible Exclusions (`Art. 25(4) lit. a), b), f), f^1), g), j), l)–s), ș), u), v)`) -/

inductive IfrsOrRevalExclusionKind where
  | litL_fixedOrIntangibleRevaluationDecrease
  | litM_ifrsInvestmentPropertyFairValueDecrease
  | litN_ifrsHeldForSaleToOwnUseTransferDepreciation
  | litO_ifrsBiologicalAssetFairValueDecrease
deriving DecidableEq, Repr

inductive NonDeductibleCategoryCase where
  | litA_ownForeignUnwithheldOrDeferredProfitTax
  | litB_authorityFinesInterestPenalties (arisingFromContractWithAuthority : Option Bool)
  | litF_nonInfoExchangeStateServices (qualifiedArtificialArt11s3 : Option Bool)
  | litF1_euAnnexINonCooperativeJurisdiction
      (transactionOnOrAfter2021 : Option Bool)
      (hasEconomicPurpose : Option Bool)
  | litG_nonActivityInsurancePremium (bankCollateralOrContractualLeaseException : Option Bool)
  | litJ_inactiveSupplierDocument (forcedExecutionOrBankruptcyLaw85Exception : Option Bool)
  | litLtoO_revaluationOrIfrsFairValue (kind : IfrsOrRevalExclusionKind)
  | litP_ifrsDeferredPaymentInterest (appliesArt40s2 : Option Bool)
  | litQ_equitySettledEmployeeBenefits
  | litR_cashSettledEmployeeBenefitsAtGrant (taxedUnderTitleIV : Option Bool)
  | litS_provenCorruptionLinkedExpense
  | litSh_participationRevaluation (art23LitIConditionsMetAtDate : Option Bool)
  | litU_minimumTurnoverTaxImcaArt18s1
  | litV_specificTurnoverTaxIcasArt46s1s2
deriving DecidableEq, Repr

inductive NonDeductibleCategoryStatus where
  | nonDeductible
  | nonDeductibleBookSimilarAtGrantPara4Q
  | excludedFromThisPara4Bar
  | governedByArt40s2NotPara4P
  | needsLegalOrFactualAssessment
  | needsEvidence
deriving DecidableEq, Repr

structure NonDeductibleCategoryResult where
  decision : NonDeductibleCategoryStatus
  deductibleUnderThisTestLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4) lit. a), b), f), f^1), g), j), l)–s), ș), u), v)`: evaluates every remaining
    non-deductible exclusion and its statutory exception, requesting legal/factual assessment
    for open-textured `Art. 11(3)` artificiality (`lit. f)`) and economic purpose (`lit. f^1)`). -/
def evalArt25NonDeductibleCategory (c : NonDeductibleCategoryCase) (expenseLei : Rat) :
    NonDeductibleCategoryResult :=
  let raw := RatUtil.clampNonneg expenseLei
  match c with
  | .litA_ownForeignUnwithheldOrDeferredProfitTax
  | .litLtoO_revaluationOrIfrsFairValue _
  | .litS_provenCorruptionLinkedExpense
  | .litU_minimumTurnoverTaxImcaArt18s1
  | .litV_specificTurnoverTaxIcasArt46s1s2 =>
      ⟨.nonDeductible, some 0, some raw, []⟩
  | .litQ_equitySettledEmployeeBenefits =>
      ⟨.nonDeductibleBookSimilarAtGrantPara4Q, some 0, some raw, []⟩
  | .litB_authorityFinesInterestPenalties fromContract =>
      match fromContract with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_b_authority_fines_interest_penalties_arising_from_contract_with_authority" []]⟩
      | some true => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
      | some false => ⟨.nonDeductible, some 0, some raw, []⟩
  | .litF_nonInfoExchangeStateServices artificialOpt =>
      match artificialOpt with
      | none => ⟨.needsLegalOrFactualAssessment, none, none, []⟩
      | some true => ⟨.nonDeductible, some 0, some raw, []⟩
      | some false => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
  | .litF1_euAnnexINonCooperativeJurisdiction onOrAfter2021Opt econPurposeOpt =>
      match onOrAfter2021Opt with
      | some false => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_f1_eu_annex_i_non_cooperative_jurisdiction_transaction_on_or_after2021" []]⟩
      | some true =>
          match econPurposeOpt with
          | none => ⟨.needsLegalOrFactualAssessment, none, none, []⟩
          | some false => ⟨.nonDeductible, some 0, some raw, []⟩
          | some true => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
  | .litG_nonActivityInsurancePremium exceptionOpt =>
      match exceptionOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_g_non_activity_insurance_premium_bank_collateral_or_contractual_lease_exception" []]⟩
      | some true => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
      | some false => ⟨.nonDeductible, some 0, some raw, []⟩
  | .litJ_inactiveSupplierDocument exceptionOpt =>
      match exceptionOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_j_inactive_supplier_document_forced_execution_or_bankruptcy_law85_exception" []]⟩
      | some true => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
      | some false => ⟨.nonDeductible, some 0, some raw, []⟩
  | .litP_ifrsDeferredPaymentInterest appliesArt40s2Opt =>
      match appliesArt40s2Opt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_p_ifrs_deferred_payment_interest_applies_art40s2" []]⟩
      | some true => ⟨.governedByArt40s2NotPara4P, none, none, []⟩
      | some false => ⟨.nonDeductible, some 0, some raw, []⟩
  | .litR_cashSettledEmployeeBenefitsAtGrant taxedTitleIVOpt =>
      match taxedTitleIVOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_r_cash_settled_employee_benefits_at_grant_taxed_under_title_iv" []]⟩
      | some true => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩
      | some false => ⟨.nonDeductible, some 0, some raw, []⟩
  | .litSh_participationRevaluation art23LitIOpt =>
      match art23LitIOpt with
      | none =>
          ⟨.needsEvidence, none, none,
            [.inputFact "c_lit_sh_participation_revaluation_art23_lit_i_conditions_met_at_date" []]⟩
      | some true => ⟨.nonDeductible, some 0, some raw, []⟩
      | some false => ⟨.excludedFromThisPara4Bar, none, some 0, []⟩

/-! ## 13. ANAF Register of Entities & Religious Units Eligibility (`Art. 25(4^1)`) -/

inductive AnnualFsCompliance where
  | filedAsRequired
  | noLegalObligationToFile
  | notFiledWhenRequired
  | unknown
deriving DecidableEq, Repr

inductive AnafRegisterStatus where
  | eligibleForEnrollment
  | ineligible
  | needsEvidence
deriving DecidableEq, Repr

structure AnafRegisterFacts where
  applicationSubmitted : Option Bool
  isLocalReligiousUnitArt13s2L : Option Bool
  activeInConstitutedFieldWithDeclaration : Option Bool
  nonCitDeclarativeObligationsMet : Option Bool
  annualCitReturnFiled : Option Bool
  oldestOverdueTaxArrearsDays : Option Nat
  annualFinancialStatementsStatus : AnnualFsCompliance
  declaredInactiveCpfArt92 : Option Bool
deriving DecidableEq, Repr

structure AnafRegisterResult where
  decision : AnafRegisterStatus
  citReturnWaivedForLocalCult : Bool
  failedMissingApplication : Bool
  failedLitA : Bool
  failedLitB : Bool
  failedLitC : Bool
  failedLitD : Bool
  failedLitE : Bool
  publicRegistryOnAnafWebsite : Bool
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(4^1)`: evaluates the five cumulative conditions a)–e) for enrollment in the public
    ANAF Register of entities/religious units eligible for fiscal deductions, including the >90-day
    tax arrears cutoff, the `Art. 13(2) lit. l)` local religious unit waiver of the annual CIT
    return requirement, and distinguishing absence of a legal obligation to file annual financial
    statements from failure to file under `lit. d)`. -/
def evalArt25AnafRegisterEligibility (f : AnafRegisterFacts) : AnafRegisterResult :=
  let waived := f.isLocalReligiousUnitArt13s2L == some true
  let failApp := f.applicationSubmitted == some false
  let failA := f.activeInConstitutedFieldWithDeclaration == some false
  let failBCit := f.isLocalReligiousUnitArt13s2L == some false && f.annualCitReturnFiled == some false
  let failB := f.nonCitDeclarativeObligationsMet == some false || failBCit
  let failC := match f.oldestOverdueTaxArrearsDays with
    | some d => decide (90 < d)
    | none => false
  let failD := f.annualFinancialStatementsStatus == .notFiledWhenRequired
  let failE := f.declaredInactiveCpfArt92 == some true
  if failApp || failA || failB || failC || failD || failE then
    ⟨.ineligible, waived, failApp, failA, failB, failC, failD, failE, true, []⟩
  else
    let citResolved :=
      match f.isLocalReligiousUnitArt13s2L with
      | some true => true
      | some false => f.annualCitReturnFiled == some true
      | none => false
    let arrearsResolved :=
      match f.oldestOverdueTaxArrearsDays with
      | some d => decide (d ≤ 90)
      | none => false
    let fsResolved :=
      f.annualFinancialStatementsStatus == .filedAsRequired ||
      f.annualFinancialStatementsStatus == .noLegalObligationToFile
    if f.applicationSubmitted == some true &&
       f.activeInConstitutedFieldWithDeclaration == some true &&
       f.nonCitDeclarativeObligationsMet == some true &&
       citResolved &&
       arrearsResolved &&
       fsResolved &&
       f.declaredInactiveCpfArt92 == some false then
      ⟨.eligibleForEnrollment, waived, false, false, false, false, false, false, true, []⟩
    else
      let missing : List FactKey :=
        (if f.applicationSubmitted.isNone then [.inputFact "f_application_submitted" []] else []) ++
        (if f.isLocalReligiousUnitArt13s2L.isNone then [.inputFact "f_is_local_religious_unit_art13s2_l" []] else []) ++
        (if f.activeInConstitutedFieldWithDeclaration.isNone then [.inputFact "f_active_in_constituted_field_with_declaration" []] else []) ++
        (if f.nonCitDeclarativeObligationsMet.isNone then [.inputFact "f_non_cit_declarative_obligations_met" []] else []) ++
        (if !waived && f.annualCitReturnFiled.isNone then [.inputFact "f_annual_cit_return_filed" []] else []) ++
        (if f.oldestOverdueTaxArrearsDays.isNone then [.inputFact "f_oldest_overdue_tax_arrears_days" []] else []) ++
        (if f.annualFinancialStatementsStatus == .unknown then [.inputFact "f_annual_financial_statements_status" []] else []) ++
        (if f.declaredInactiveCpfArt92.isNone then [.inputFact "f_declared_inactive_cpf_art92" []] else [])
      ⟨.needsEvidence, waived, false, false, false, false, false, false, true, missing⟩

theorem anaf_register_local_cult_waives_cit_return :
    (evalArt25AnafRegisterEligibility {
      applicationSubmitted := some true
      isLocalReligiousUnitArt13s2L := some true
      activeInConstitutedFieldWithDeclaration := some true
      nonCitDeclarativeObligationsMet := some true
      annualCitReturnFiled := none
      oldestOverdueTaxArrearsDays := some 90
      annualFinancialStatementsStatus := .filedAsRequired
      declaredInactiveCpfArt92 := some false
    }).decision = .eligibleForEnrollment := by
  decide +kernel

theorem anaf_register_91_days_arrears_short_circuits :
    (evalArt25AnafRegisterEligibility {
      applicationSubmitted := none
      isLocalReligiousUnitArt13s2L := none
      activeInConstitutedFieldWithDeclaration := none
      nonCitDeclarativeObligationsMet := none
      annualCitReturnFiled := none
      oldestOverdueTaxArrearsDays := some 91
      annualFinancialStatementsStatus := .unknown
      declaredInactiveCpfArt92 := none
    }).decision = .ineligible := by
  decide +kernel

/-! ## 14. Special State Entities: RA-APPS (`Art. 25(5)`) & Imprimeria Nationala (`Art. 25(6)`) -/

inductive RaAppsProtocolExpenseKind where
  | conservationProtectionMaintenanceRepair
  | operationSpecializedTrainingConsolidation
  | otherAdministeredProtocolBaseExpense
  | unrelatedExpense
deriving DecidableEq, Repr

inductive ImprimeriaDocumentKind where
  | litA_foreignResidencePermits
  | litB_idVoterAndProvisionalIdCardsOg69
  | litB1_romanianCitizenshipCards
  | otherDocument
deriving DecidableEq, Repr

inductive SpecialStateEntityCase where
  | para5_raApps
      (isRaApps : Option Bool)
      (assetInRaAppsAdministration : Option Bool)
      (isCurrentOrCapitalExpense : Option Bool)
      (expenseKind : RaAppsProtocolExpenseKind)
  | para6_imprimeriaNationala
      (isImprimeriaNationala : Option Bool)
      (documentKind : ImprimeriaDocumentKind)
      (compliesWithLegalRegimeOrOg69 : Option Bool)
deriving DecidableEq, Repr

inductive SpecialEntityStatus where
  | fullyDeductible
  | outsideArt25Para5Or6
  | needsEvidence
deriving DecidableEq, Repr

structure SpecialEntityResult where
  decision : SpecialEntityStatus
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(5)` (RA-APPS) and `Art. 25(6)` (Imprimeria Nationala S.A. letters a, b, b^1):
    evaluates statutory full deductibility for designated state-entity mandates. -/
def evalArt25SpecialStateEntities (c : SpecialStateEntityCase) (expenseLei : Option Rat) :
    SpecialEntityResult :=
  match c with
  | .para5_raApps isRaOpt inAdminOpt curOrCapOpt kind =>
      if isRaOpt == some false || inAdminOpt == some false ||
         curOrCapOpt == some false || kind == .unrelatedExpense then
        ⟨.outsideArt25Para5Or6, none, none, []⟩
      else if isRaOpt == some true && inAdminOpt == some true && curOrCapOpt == some true then
        ⟨.fullyDeductible, expenseLei.map RatUtil.clampNonneg, expenseLei.map (fun _ => 0), []⟩
      else
        let missing : List FactKey :=
          (if isRaOpt.isNone then [.inputFact "c_para5_ra_apps_is_ra_apps" []] else []) ++
          (if inAdminOpt.isNone then [.inputFact "c_para5_ra_apps_asset_in_ra_apps_administration" []] else []) ++
          (if curOrCapOpt.isNone then [.inputFact "c_para5_ra_apps_is_current_or_capital_expense" []] else [])
        ⟨.needsEvidence, none, none, missing⟩
  | .para6_imprimeriaNationala isImpOpt docKind legalOpt =>
      if isImpOpt == some false || docKind == .otherDocument || legalOpt == some false then
        ⟨.outsideArt25Para5Or6, none, none, []⟩
      else if isImpOpt == some true && legalOpt == some true then
        ⟨.fullyDeductible, expenseLei.map RatUtil.clampNonneg, expenseLei.map (fun _ => 0), []⟩
      else
        let missing : List FactKey :=
          (if isImpOpt.isNone then [.inputFact "c_para6_imprimeria_nationala_is_imprimeria_nationala" []] else []) ++
          (if legalOpt.isNone then [.inputFact "c_para6_imprimeria_nationala_complies_with_legal_regime_or_og69" []] else [])
        ⟨.needsEvidence, none, none, missing⟩

/-! ## 15. Public-Domain Asset Valuation (`Art. 25(7)`) & Land-Book Registration (`Art. 25(8)`) -/

inductive PublicDomainOperationKind where
  | para7_tangibleAssetValuationOrRevaluation
  | para8_publicOwnershipLandBookRegistration
deriving DecidableEq, Repr

inductive PublicDomainOwnerKind where
  | statePublicDomain
  | localAuthorityUatPublicDomain
  | privateOrNonPublicDomain
deriving DecidableEq, Repr

inductive PublicDomainHoldingTitle where
  | administration
  | concession
  | otherOrNone
deriving DecidableEq, Repr

inductive PublicDomainExpenseStatus where
  | fullyDeductible
  | outsideArt25Para7Or8
  | needsEvidence
deriving DecidableEq, Repr

structure PublicDomainExpenseFacts where
  operation : PublicDomainOperationKind
  isEconomicOperator : Option Bool
  isTangibleFixedAsset : Option Bool
  publicOwner : Option PublicDomainOwnerKind
  holdingTitle : Option PublicDomainHoldingTitle
  requestedByOwningInstitutionHead : Option Bool
  expenseLei : Option Rat
deriving DecidableEq, Repr

structure PublicDomainExpenseResult where
  decision : PublicDomainExpenseStatus
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(7)` and `Art. 25(8)`: deductibility for economic operators performing valuation/revaluation
    of state/UAT public-domain tangible fixed assets (`para. 7`) or land-book registration of state/UAT
    public ownership (`para. 8`) on assets received in administration or concession at the request of
    the owning institution's head. -/
def evalArt25PublicDomainAssetExpense (f : PublicDomainExpenseFacts) : PublicDomainExpenseResult :=
  let tangibleCheck : Option Bool :=
    match f.operation with
    | .para7_tangibleAssetValuationOrRevaluation => f.isTangibleFixedAsset
    | .para8_publicOwnershipLandBookRegistration => some true
  let ownerOk : Option Bool :=
    match f.publicOwner with
    | none => none
    | some .privateOrNonPublicDomain => some false
    | some .statePublicDomain | some .localAuthorityUatPublicDomain => some true
  let titleOk : Option Bool :=
    match f.holdingTitle with
    | none => none
    | some .otherOrNone => some false
    | some .administration | some .concession => some true
  if f.isEconomicOperator == some false || tangibleCheck == some false ||
     ownerOk == some false || titleOk == some false ||
     f.requestedByOwningInstitutionHead == some false then
    ⟨.outsideArt25Para7Or8, none, none, []⟩
  else if f.isEconomicOperator == some true && tangibleCheck == some true &&
          ownerOk == some true && titleOk == some true &&
          f.requestedByOwningInstitutionHead == some true then
    ⟨.fullyDeductible, f.expenseLei.map RatUtil.clampNonneg, f.expenseLei.map (fun _ => 0), []⟩
  else
    let missing : List FactKey :=
      (if f.isEconomicOperator.isNone then [.inputFact "f_is_economic_operator" []] else []) ++
      (if tangibleCheck.isNone then [.inputFact "f_is_tangible_fixed_asset" []] else []) ++
      (if f.publicOwner.isNone then [.inputFact "f_public_owner" []] else []) ++
      (if f.holdingTitle.isNone then [.inputFact "f_holding_title" []] else []) ++
      (if f.requestedByOwningInstitutionHead.isNone then [.inputFact "f_requested_by_owning_institution_head" []] else [])
    ⟨.needsEvidence, none, none, missing⟩

/-! ## 16. Vocational, Technical & Dual Education Expenses (`Art. 25(9)`) -/

inductive VocationalEducationKind where
  | vocationalAndTechnical
  | dualPreUniversity
  | dualUniversity
  | otherEducation
deriving DecidableEq, Repr

inductive VocationalEducationStatus where
  | fullyDeductible
  | outsideArt25Para9
  | needsEvidence
deriving DecidableEq, Repr

structure VocationalEducationFacts where
  programKind : VocationalEducationKind
  forOrganizingAndConducting : Option Bool
  compliantWithNationalEducationLaw : Option Bool
  expenseLei : Option Rat
deriving DecidableEq, Repr

structure VocationalEducationResult where
  decision : VocationalEducationStatus
  deductibleLei : Option Rat
  nonDeductibleLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(9)`: expenses incurred for organizing and conducting vocational, technical,
    pre-university dual and university dual education under national education legislation. -/
def evalArt25VocationalDualEducation (f : VocationalEducationFacts) : VocationalEducationResult :=
  if f.programKind == .otherEducation ||
     f.forOrganizingAndConducting == some false ||
     f.compliantWithNationalEducationLaw == some false then
    ⟨.outsideArt25Para9, none, none, []⟩
  else if f.forOrganizingAndConducting == some true &&
          f.compliantWithNationalEducationLaw == some true then
    ⟨.fullyDeductible, f.expenseLei.map RatUtil.clampNonneg, f.expenseLei.map (fun _ => 0), []⟩
  else
    let missing : List FactKey :=
      (if f.forOrganizingAndConducting.isNone then [.inputFact "f_for_organizing_and_conducting" []] else []) ++
      (if f.compliantWithNationalEducationLaw.isNone then [.inputFact "f_compliant_with_national_education_law" []] else [])
    ⟨.needsEvidence, none, none, missing⟩

/-! ## 17. Assigned Receivables & Debt Instruments (`Art. 25(10)` & `Art. 25(11)`) -/

inductive ReceivableInstrumentKind where
  | ordinaryReceivable
  | governmentSecurities
  | bonds
  | otherDebtInstrument
deriving DecidableEq, Repr

inductive ReceivableAssignorRole where
  | originalCreditor
  | subsequentAssignee
deriving DecidableEq, Repr

inductive ReceivableAssignmentStatus where
  | para11FullDebtInstrumentDeduction
  | para10Standard30PctLossCap
  | para10CreditInstitution70PctRevenueLike
  | needsEvidence
deriving DecidableEq, Repr

structure ReceivableAssignmentFacts where
  instrumentKind : ReceivableInstrumentKind
  confersContractualRightToCash : Option Bool
  assignorRole : ReceivableAssignorRole
  isCreditInstitution : Bool
  creditInstCoveredByEclOrOffBalance : Option Bool
  receivableValueLei : Option Rat
  acquisitionCostLei : Option Rat
  assignmentPriceLei : Rat
  otherAssignmentExpensesLei : Rat
deriving DecidableEq, Repr

structure ReceivableAssignmentResult where
  status : ReceivableAssignmentStatus
  basisUsedLei : Option Rat
  netLossLei : Option Rat
  statutoryAlienatedDiffLei : Option Rat
  deductibleLossLei : Option Rat
  nonDeductibleLossLei : Option Rat
  creditInstRevenueLikeLei : Option Rat
  deductibleOtherExpensesLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(10)` and `Art. 25(11)`:
    - `Art. 25(11)`: government securities, bonds, and other debt instruments require explicit
      confirmation of `confersContractualRightToCash` (never silently overriding `false` or `none`);
      when confirmed, full net assignment loss and separate recorded assignment expenses are deductible.
    - `Art. 25(10)` sentence 3 (credit institutions assigning ECL-covered or off-balance-sheet
      receivables): uses `receivableValueLei` (the alienated receivable's value), NEVER acquisition
      cost, to compute the statutory difference (`statutoryAlienatedDiffLei`) and 70% revenue-like
      item (`elemente similare veniturilor`), leaving `netLossLei`, `deductibleLossLei`, and
      `nonDeductibleLossLei` as `none` so a gain is never mislabeled as a loss.
    - `Art. 25(10)` sentences 1–2 (ordinary 30% cap): uses `receivableValueLei` for original
      creditors and `acquisitionCostLei` for subsequent assignees, leaving `statutoryAlienatedDiffLei`
      and `creditInstRevenueLikeLei` as `none`. -/
def evalArt25ReceivableAssignment (f : ReceivableAssignmentFacts) : ReceivableAssignmentResult :=
  let para11Eligible : Option Bool :=
    match f.instrumentKind with
    | .ordinaryReceivable => some false
    | .governmentSecurities | .bonds | .otherDebtInstrument => f.confersContractualRightToCash
  let ordinaryBasisOpt : Option Rat :=
    match f.assignorRole with
    | .originalCreditor => f.receivableValueLei.map RatUtil.clampNonneg
    | .subsequentAssignee => f.acquisitionCostLei.map RatUtil.clampNonneg
  let ordinaryBasisFact : FactKey :=
    match f.assignorRole with
    | .originalCreditor => .inputFact "f_receivable_value_lei" []
    | .subsequentAssignee => .inputFact "f_acquisition_cost_lei" []
  match para11Eligible with
  | none =>
      ⟨.needsEvidence, none, none, none, none, none, none, none,
        [.inputFact "f_confers_contractual_right_to_cash" []]⟩
  | some true =>
      match ordinaryBasisOpt with
      | none => ⟨.needsEvidence, none, none, none, none, none, none, none, [ordinaryBasisFact]⟩
      | some basis =>
          let netLoss := RatUtil.clampNonneg (basis - RatUtil.clampNonneg f.assignmentPriceLei)
          let otherExp := RatUtil.clampNonneg f.otherAssignmentExpensesLei
          ⟨.para11FullDebtInstrumentDeduction, some basis, some netLoss, none,
            some netLoss, some 0, none, some otherExp, []⟩
  | some false =>
      if f.isCreditInstitution then
        match f.creditInstCoveredByEclOrOffBalance with
        | none =>
            ⟨.needsEvidence, none, none, none, none, none, none, none,
              [.inputFact "f_credit_inst_covered_by_ecl_or_off_balance" []]⟩
        | some true =>
            -- Art. 25(10) sentence 3: alienated receivable value; leave netLossLei = none!
            match f.receivableValueLei.map RatUtil.clampNonneg with
            | none =>
                ⟨.needsEvidence, none, none, none, none, none, none, none,
                  [.inputFact "f_receivable_value_lei" []]⟩
            | some alienatedVal =>
                let signedDiff := alienatedVal - RatUtil.clampNonneg f.assignmentPriceLei
                let revLike := (70 / 100 : Rat) * RatUtil.clampNonneg signedDiff
                ⟨.para10CreditInstitution70PctRevenueLike, some alienatedVal, none, some signedDiff,
                  none, none, some revLike, none, []⟩
        | some false =>
            match ordinaryBasisOpt with
            | none => ⟨.needsEvidence, none, none, none, none, none, none, none, [ordinaryBasisFact]⟩
            | some basis =>
                let netLoss := RatUtil.clampNonneg (basis - RatUtil.clampNonneg f.assignmentPriceLei)
                let ded := (30 / 100 : Rat) * netLoss
                ⟨.para10Standard30PctLossCap, some basis, some netLoss, none,
                  some ded, some (netLoss - ded), none, none, []⟩
      else
        match ordinaryBasisOpt with
        | none => ⟨.needsEvidence, none, none, none, none, none, none, none, [ordinaryBasisFact]⟩
        | some basis =>
            let netLoss := RatUtil.clampNonneg (basis - RatUtil.clampNonneg f.assignmentPriceLei)
            let ded := (30 / 100 : Rat) * netLoss
            ⟨.para10Standard30PctLossCap, some basis, some netLoss, none,
              some ded, some (netLoss - ded), none, none, []⟩

theorem receivable_assignment_para10_conservation (f : ReceivableAssignmentFacts)
    (b loss d n : Rat)
    (h : evalArt25ReceivableAssignment f =
      ⟨.para10Standard30PctLossCap, some b, some loss, none, some d, some n, none, none, []⟩) :
    d + n = loss := by
  unfold evalArt25ReceivableAssignment at h
  dsimp only at h
  split at h
  · simp at h
  · split at h <;> simp at h
  · split at h
    · split at h
      · simp at h
      · split at h <;> simp at h
      · split at h
        · simp at h
        · simp at h
          obtain ⟨_, rfl, rfl, rfl⟩ := h
          grind
    · split at h
      · simp at h
      · simp at h
        obtain ⟨_, rfl, rfl, rfl⟩ := h
        grind

/-! ## 18. Sponsorship, Private Scholarship & Patronage Refund Recapture (`Art. 25(12)` & `Art. 45(13)`) -/

inductive SponsorshipRefundGrantKind where
  | sponsorship
  | privateScholarship
  | patronage
deriving DecidableEq, Repr

inductive SponsorshipRefundTreatment where
  | addAsCitDifferenceLaterYear
  | regularizeSameYearQuarters
  | outsideArt25Para12Post2023Scholarship
  | noPriorCreditToRecapture
  | noPriorQuarterDeductionSameQuarter
  | noAdjustmentNotRefunded
  | invalidFiscalYears
  | needsEvidence
deriving DecidableEq, Repr

structure SponsorshipRefundFacts where
  grantKind : SponsorshipRefundGrantKind
  grantDay : Day
  grantInModifiedFiscalYearEnding2024 : Bool
  grantFiscalYear : Nat
  refundFiscalYear : Nat
  grantQuarter : Option Nat
  refundQuarter : Option Nat
  refundedByBeneficiaryUnderLaw : Option Bool
  attributablePriorCreditVerified : Option Bool
  amountRefundedLei : Rat
  creditPreviouslyDeductedLei : Rat
deriving DecidableEq, Repr

structure SponsorshipRefundResult where
  treatment : SponsorshipRefundTreatment
  citDifferenceDueToAddLei : Option Rat
  sameYearRegularizationLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(12)` and `Art. 45(13)`:
    - Under `Art. 45(13)`, private scholarships fall under `Art. 25(12)` ONLY if granted up to
      `2023-12-31` inclusive or up to the end of the modified fiscal year ending in 2024.
    - Zero refunded amount or zero previously deducted credit triggers no recapture.
    - Requires verification of the lawful attributable prior credit (including on partial refunds)
      and, for same-year refunds, verifies that the credit was deducted in a preceding quarter. -/
def evalArt25SponsorshipRefundRecapture (f : SponsorshipRefundFacts) : SponsorshipRefundResult :=
  if f.refundFiscalYear < f.grantFiscalYear then
    ⟨.invalidFiscalYears, none, none, []⟩
  else if f.grantInModifiedFiscalYearEnding2024 &&
          (decide (ymd 2024 12 31 < f.grantDay) || decide (2024 < f.grantFiscalYear)) then -- statutory-date: Codul fiscal Art. 45(13) (OUG nr. 115/2023)
    -- Under Art. 45(13) + Art. 16(5^1)(a), a modified FY ending in 2024 reverting to calendar extends through 2024-12-31 inclusive!
    ⟨.invalidFiscalYears, none, none, []⟩
  else if f.grantKind == .privateScholarship &&
          !(decide (f.grantDay ≤ ymd 2023 12 31) || f.grantInModifiedFiscalYearEnding2024) then
    ⟨.outsideArt25Para12Post2023Scholarship, some 0, some 0, []⟩
  else
    match f.refundedByBeneficiaryUnderLaw with
    | none => ⟨.needsEvidence, none, none, [.inputFact "f_refunded_by_beneficiary_under_law" []]⟩
    | some false => ⟨.noAdjustmentNotRefunded, some 0, some 0, []⟩
    | some true =>
        let ref := RatUtil.clampNonneg f.amountRefundedLei
        let cred := RatUtil.clampNonneg f.creditPreviouslyDeductedLei
        if ref == 0 || cred == 0 then
          ⟨.noPriorCreditToRecapture, some 0, some 0, []⟩
        else
          match f.attributablePriorCreditVerified with
          | some true =>
              let adj := RatUtil.minRat ref cred
              if f.grantFiscalYear < f.refundFiscalYear then
                ⟨.addAsCitDifferenceLaterYear, some adj, some 0, []⟩
              else
                match f.grantQuarter, f.refundQuarter with
                | some gq, some rq =>
                    if gq < 1 || 4 < gq || rq < 1 || 4 < rq || rq < gq then
                      ⟨.invalidFiscalYears, none, none, []⟩
                    else if gq == rq then
                      ⟨.noPriorQuarterDeductionSameQuarter, some 0, some 0, []⟩
                    else
                      ⟨.regularizeSameYearQuarters, some 0, some adj, []⟩
                | _, _ =>
                    let missing : List FactKey :=
                      (if f.grantQuarter.isNone then [.inputFact "f_grant_quarter" []] else []) ++
                      (if f.refundQuarter.isNone then [.inputFact "f_refund_quarter" []] else [])
                    ⟨.needsEvidence, none, none, missing⟩
          | none => ⟨.needsEvidence, none, none, [.inputFact "f_attributable_prior_credit_verified" []]⟩
          | some false => ⟨.needsEvidence, none, none, []⟩

/-! ## 19. Share Listing Admission & First-Year Maintenance Deduction (`Art. 25(14)` & `OMF 804/2026` Gate) -/

inductive ListingVenueKind where
  | regulatedMarket
  | multilateralTradingFacility
  | otherVenue
deriving DecidableEq, Repr

inductive ListingExpenseStage where
  | admissionProcess
  | maintenanceFirstFiscalYearAfterAdmission
  | maintenanceLaterFiscalYear
deriving DecidableEq, Repr

inductive IpoListingStatus where
  | eligible50PctExtraDeduction
  | ineligibleNoExtraDeduction
  | needsEvidence
deriving DecidableEq, Repr

structure IpoListingFacts where
  instrumentIsShares : Option Bool
  venueKind : ListingVenueKind
  venueInRomaniaOrExchangeState : Option Bool
  stage : ListingExpenseStage
  establishedByMofOrderPara15 : Option Bool
  coveredByListingStateAidScheme : Option Bool
  maintenanceWithin12MonthsOfAdmissionApproval : Option Bool
  bookedExpenseLei : Rat
deriving DecidableEq, Repr

structure IpoListingResult where
  decision : IpoListingStatus
  bookedExpenseLei : Rat
  extraDeduction50PctLei : Option Rat
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- `Art. 25(14)` with explicit `Art. 25(15)` (`OMF 804/2026` & `OUG 8/2026`) gates:
    computes ONLY the incremental +50% fiscal incentive (never certifying ordinary `Art. 25(1)`
    deductibility of the base outlay), requiring shares on a qualifying venue, OMF 804/2026
    eligible/documented category (from FY 2026 commencement / ongoing process), exclusion of
    listing-state-aid-eligible costs, and the 12-month OMF window for post-admission maintenance. -/
def evalArt25IpoListingDeduction (f : IpoListingFacts) : IpoListingResult :=
  let booked := RatUtil.clampNonneg f.bookedExpenseLei
  let venueOk := f.venueKind == .regulatedMarket || f.venueKind == .multilateralTradingFacility
  let stageOk :=
    f.stage == .admissionProcess || f.stage == .maintenanceFirstFiscalYearAfterAdmission
  let maintWindowOk : Option Bool :=
    match f.stage with
    | .maintenanceFirstFiscalYearAfterAdmission => f.maintenanceWithin12MonthsOfAdmissionApproval
    | _ => some true
  if f.instrumentIsShares == some false || !venueOk ||
     f.venueInRomaniaOrExchangeState == some false || !stageOk ||
     f.establishedByMofOrderPara15 == some false ||
     f.coveredByListingStateAidScheme == some true ||
     maintWindowOk == some false then
    ⟨.ineligibleNoExtraDeduction, booked, some 0, []⟩
  else if f.instrumentIsShares == some true &&
          f.venueInRomaniaOrExchangeState == some true &&
          f.establishedByMofOrderPara15 == some true &&
          f.coveredByListingStateAidScheme == some false &&
          maintWindowOk == some true then
    let extra := booked / 2
    ⟨.eligible50PctExtraDeduction, booked, some extra, []⟩
  else
    let missing : List FactKey :=
      (if f.instrumentIsShares.isNone then [.inputFact "f_instrument_is_shares" []] else []) ++
      (if f.venueInRomaniaOrExchangeState.isNone then [.inputFact "f_venue_in_romania_or_exchange_state" []] else []) ++
      (if f.establishedByMofOrderPara15.isNone then [.inputFact "f_established_by_mof_order_para15" []] else []) ++
      (if f.coveredByListingStateAidScheme.isNone then [.inputFact "f_covered_by_listing_state_aid_scheme" []] else []) ++
      (if maintWindowOk.isNone then [.inputFact "f_maintenance_within12_months_of_admission_approval" []] else [])
    ⟨.needsEvidence, booked, none, missing⟩

/-! ## 20. Kernel-Verified Boundary & Worked-Example Theorems -/

theorem art25_worked_examples :
    -- Art. 25(2): Title IV salary deductible even if individual is PIT-exempt
    (evalArt25SalaryExpense ⟨some true, true, .none, some 12000⟩) =
      ⟨.fullyDeductible, some 12000, some 0, []⟩ ∧
    -- Art. 25(2^1): telework missing contract evidence -> needsEvidence with exact missing key
    (evalArt25TeleworkExpense ⟨some true, none, some true, some 500⟩) =
      ⟨.needsEvidence, none, none, [.inputFact "f_employee_in_legal_telework_regime" []]⟩ ∧
    -- Art. 25(3)(b) & (13) non-pooling: [2500, 500] scholarships with 2800 used on 100k salaries -> 2000 (total 4800, not 5000)
    (evalArt25SocialEligibility {
      category := .art25s13PrivateScholarship
      salaryExpenseFundLei := 100000
      otherEligibleSocialUsedLei := 2800
      itemOutlayLei := 0
      earlyEduChildMonthOutlaysLei := []
      earlyEduEmployerMonthlyLimitLei := none
      earlyEduSingleParentSingleEmployer := none
      earlyEduSwornDeclarationObtained := none
      earlyEduPaidDirectlyByEmployee := false
      earlyEduEmployeeSupportingDocs := none
      ccmOrInternalRegBasis := none
      privateScholarshipOutlaysLei := [2500, 500]
    }) = ⟨.eligibleUnder5PctCap, 5000, some 2000, some 2000, some 1000, []⟩ ∧
    -- Art. 25(3)(b)(3^1) non-pooling: early education [1800 (child A), 200 (child B)] -> 1700 (not 2000)
    (evalArt25SocialEligibility {
      category := .pct3s1EarlyEducation
      salaryExpenseFundLei := 100000
      otherEligibleSocialUsedLei := 0
      itemOutlayLei := 0
      earlyEduChildMonthOutlaysLei := [1800, 200]
      earlyEduEmployerMonthlyLimitLei := none
      earlyEduSingleParentSingleEmployer := some true
      earlyEduSwornDeclarationObtained := some true
      earlyEduPaidDirectlyByEmployee := false
      earlyEduEmployeeSupportingDocs := none
      ccmOrInternalRegBasis := none
      privateScholarshipOutlaysLei := []
    }) = ⟨.eligibleUnder5PctCap, 5000, some 1700, some 1700, some 300, []⟩ ∧
    -- Art. 25(3)(b) & (13) missing-fact reporting: empty lists, optional employer limit skipped, conditional docs
    (evalArt25SocialEligibility {
      category := .pct3s1EarlyEducation
      salaryExpenseFundLei := 100000
      otherEligibleSocialUsedLei := 0
      itemOutlayLei := 0
      earlyEduChildMonthOutlaysLei := []
      earlyEduEmployerMonthlyLimitLei := none
      earlyEduSingleParentSingleEmployer := some true
      earlyEduSwornDeclarationObtained := some true
      earlyEduPaidDirectlyByEmployee := false
      earlyEduEmployeeSupportingDocs := none
      ccmOrInternalRegBasis := none
      privateScholarshipOutlaysLei := []
    }) = ⟨.needsEvidence, 5000, none, none, none, [.inputFact "f_early_edu_child_month_outlays_lei" []]⟩ ∧
    (evalArt25SocialEligibility {
      category := .art25s13PrivateScholarship
      salaryExpenseFundLei := 100000
      otherEligibleSocialUsedLei := 0
      itemOutlayLei := 0
      earlyEduChildMonthOutlaysLei := []
      earlyEduEmployerMonthlyLimitLei := none
      earlyEduSingleParentSingleEmployer := none
      earlyEduSwornDeclarationObtained := none
      earlyEduPaidDirectlyByEmployee := false
      earlyEduEmployeeSupportingDocs := none
      ccmOrInternalRegBasis := none
      privateScholarshipOutlaysLei := []
    }).missingFacts = [.inputFact "f_private_scholarship_outlays_lei" []] ∧
    (evalArt25SocialEligibility {
      category := .pct3s1EarlyEducation
      salaryExpenseFundLei := 100000
      otherEligibleSocialUsedLei := 0
      itemOutlayLei := 0
      earlyEduChildMonthOutlaysLei := [1200]
      earlyEduEmployerMonthlyLimitLei := none
      earlyEduSingleParentSingleEmployer := none
      earlyEduSwornDeclarationObtained := some true
      earlyEduPaidDirectlyByEmployee := false
      earlyEduEmployeeSupportingDocs := none
      ccmOrInternalRegBasis := none
      privateScholarshipOutlaysLei := []
    }).missingFacts = [.inputFact "f_early_edu_single_parent_single_employer" []] ∧
    -- Art. 25(3)(j): service housing 80/100 sqm on 2000 -> HG II.15(2) 110% gives 1760 AND bare Law 114 gives 1600
    (evalArt25HousingAndPremises (.litJ_serviceHousing 2000 (some true) (some 80) (some 100))) =
      ⟨.deductibleUnderRatioOrCap, some (22 / 25), some 1760, some 240, some 1600, []⟩ ∧
    -- Art. 25(3)(k): personal residence headquarters 30/100 sqm mixed use -> 15% of 2000 = 300
    (evalArt25HousingAndPremises (.litK_headquartersInPersonalResidence 2000 (some 30) (some 100) (some true) (some true))) =
      ⟨.deductibleUnderRatioOrCap, some (3 / 20), some 300, some 1700, none, []⟩ ∧
    -- Art. 25(4)(e) + Art. 19(8) + Art. 25(12^1): taxable FVOCI credit 100 enters denominator ONLY -> 100/1000 * 500 = 50
    (evalArt25NonTaxableExpenseAllocation {
      hasDistinctAccounting := some false
      directExpensesForNonTaxableLei := 0
      allocationMethod := .proportionalRevenueWeight
      rationalShare := none
      commonAndManagementExpensesLei := 500
      totalBookedRevenuesLei := 900
      allocableNonTaxableRevenuesLei := 100
      excludedArt23DEFGLMORevenuesLei := 0
      ifrsTaxpayer := true
      irrevocableFvociParticipationsOption := true
      participationsSoldOrAssigned := true
      fvociArt23LitIStatus := some .allTaxableArt19Para8
      ifrsFvociReserveCreditOnDisposalLei := 100
    }) = ⟨.proportionalWeightApplied, some 0, some 100, some (1 / 10), some 50, some 450, []⟩ ∧
    -- Art. 25(10): subsequent assignee non-bank uses acquisition cost (60000 - 40000 = 20000 -> 30% = 6000)
    (evalArt25ReceivableAssignment {
      instrumentKind := .ordinaryReceivable
      confersContractualRightToCash := none
      assignorRole := .subsequentAssignee
      isCreditInstitution := false
      creditInstCoveredByEclOrOffBalance := none
      receivableValueLei := some 100000
      acquisitionCostLei := some 60000
      assignmentPriceLei := 40000
      otherAssignmentExpensesLei := 0
    }) = ⟨.para10Standard30PctLossCap, some 60000, some 20000, none, some 6000, some 14000, none, none, []⟩ ∧
    -- Art. 25(10) sentence 3: subsequent bank gain (cost 6000, price 8000, alienated 10000) -> netLoss = none, statutoryDiff = 2000, revLike = 1400!
    (evalArt25ReceivableAssignment {
      instrumentKind := .ordinaryReceivable
      confersContractualRightToCash := none
      assignorRole := .subsequentAssignee
      isCreditInstitution := true
      creditInstCoveredByEclOrOffBalance := some true
      receivableValueLei := some 10000
      acquisitionCostLei := some 6000
      assignmentPriceLei := 8000
      otherAssignmentExpensesLei := 0
    }) = ⟨.para10CreditInstitution70PctRevenueLike, some 10000, none, some 2000, none, none, some 1400, none, []⟩ ∧
    -- Art. 25(10): Bank12000 preserves signed difference (-2,000) while flooring 70% revenue-like adjustment at 0!
    (evalArt25ReceivableAssignment {
      instrumentKind := .ordinaryReceivable
      confersContractualRightToCash := none
      assignorRole := .subsequentAssignee
      isCreditInstitution := true
      creditInstCoveredByEclOrOffBalance := some true
      receivableValueLei := some 10000
      acquisitionCostLei := some 6000
      assignmentPriceLei := 12000
      otherAssignmentExpensesLei := 0
    }) = ⟨.para10CreditInstitution70PctRevenueLike, some 10000, none, some (-2000), none, none, some 0, none, []⟩ ∧
    -- Art. 25(11): bonds with confirmed contractual right to cash -> 100% loss + separate fees
    (evalArt25ReceivableAssignment {
      instrumentKind := .bonds
      confersContractualRightToCash := some true
      assignorRole := .originalCreditor
      isCreditInstitution := true
      creditInstCoveredByEclOrOffBalance := some true
      receivableValueLei := some 100000
      acquisitionCostLei := none
      assignmentPriceLei := 90000
      otherAssignmentExpensesLei := 500
    }) = ⟨.para11FullDebtInstrumentDeduction, some 100000, some 10000, none, some 10000, some 0, none, some 500, []⟩ ∧
    -- Art. 25(12) + Art. 45(13) + Art. 16(5^1)(a): Dec31 in reverting modified FY ending 2024 qualifies (1,200)!
    (evalArt25SponsorshipRefundRecapture {
      grantKind := .privateScholarship
      grantDay := ymd 2024 12 31
      grantInModifiedFiscalYearEnding2024 := true
      grantFiscalYear := 2024
      refundFiscalYear := 2026
      grantQuarter := none
      refundQuarter := none
      refundedByBeneficiaryUnderLaw := some true
      attributablePriorCreditVerified := some true
      amountRefundedLei := 10000
      creditPreviouslyDeductedLei := 1200
    }) = ⟨.addAsCitDifferenceLaterYear, some 1200, some 0, []⟩ ∧
    -- Art. 25(12) + Art. 45(13): impossible 2025-01-01 scholarship with grantInModifiedFiscalYearEnding2024=true rejected as invalidFiscalYears!
    (evalArt25SponsorshipRefundRecapture {
      grantKind := .privateScholarship
      grantDay := ymd 2025 1 1
      grantInModifiedFiscalYearEnding2024 := true
      grantFiscalYear := 2025
      refundFiscalYear := 2026
      grantQuarter := none
      refundQuarter := none
      refundedByBeneficiaryUnderLaw := some true
      attributablePriorCreditVerified := some true
      amountRefundedLei := 10000
      creditPreviouslyDeductedLei := 1200
    }) = ⟨.invalidFiscalYears, none, none, []⟩ ∧
    -- Art. 25(12): Q1 -> Q2 2026 sponsorship refund regularizes 700
    (evalArt25SponsorshipRefundRecapture {
      grantKind := .sponsorship
      grantDay := ymd 2026 2 10
      grantInModifiedFiscalYearEnding2024 := false
      grantFiscalYear := 2026
      refundFiscalYear := 2026
      grantQuarter := some 1
      refundQuarter := some 2
      refundedByBeneficiaryUnderLaw := some true
      attributablePriorCreditVerified := some true
      amountRefundedLei := 1000
      creditPreviouslyDeductedLei := 700
    }) = ⟨.regularizeSameYearQuarters, some 0, some 700, []⟩ ∧
    -- Art. 25(14) + OMF 804/2026: wrong venue returns 0 incremental deduction only (no base deductibility claim)
    (evalArt25IpoListingDeduction {
      instrumentIsShares := some true
      venueKind := .otherVenue
      venueInRomaniaOrExchangeState := some true
      stage := .admissionProcess
      establishedByMofOrderPara15 := some true
      coveredByListingStateAidScheme := some false
      maintenanceWithin12MonthsOfAdmissionApproval := none
      bookedExpenseLei := 800
    }) = ⟨.ineligibleNoExtraDeduction, 800, some 0, []⟩ ∧
    -- Art. 25 missing-fact reporting: conditional ANAF register, receivable assignment, and refund quarters
    (evalArt25AnafRegisterEligibility {
      applicationSubmitted := some true
      isLocalReligiousUnitArt13s2L := some true
      activeInConstitutedFieldWithDeclaration := some true
      nonCitDeclarativeObligationsMet := some true
      annualCitReturnFiled := none
      oldestOverdueTaxArrearsDays := some 0
      annualFinancialStatementsStatus := .unknown
      declaredInactiveCpfArt92 := some false
    }).missingFacts = [.inputFact "f_annual_financial_statements_status" []] ∧
    (evalArt25ReceivableAssignment {
      instrumentKind := .bonds
      confersContractualRightToCash := none
      assignorRole := .originalCreditor
      isCreditInstitution := true
      creditInstCoveredByEclOrOffBalance := none
      receivableValueLei := none
      acquisitionCostLei := none
      assignmentPriceLei := 90000
      otherAssignmentExpensesLei := 0
    }).missingFacts = [.inputFact "f_confers_contractual_right_to_cash" []] ∧
    (evalArt25ReceivableAssignment {
      instrumentKind := .ordinaryReceivable
      confersContractualRightToCash := none
      assignorRole := .subsequentAssignee
      isCreditInstitution := true
      creditInstCoveredByEclOrOffBalance := some true
      receivableValueLei := none
      acquisitionCostLei := none
      assignmentPriceLei := 8000
      otherAssignmentExpensesLei := 0
    }).missingFacts = [.inputFact "f_receivable_value_lei" []] ∧
    (evalArt25SponsorshipRefundRecapture {
      grantKind := .sponsorship
      grantDay := ymd 2026 2 10
      grantInModifiedFiscalYearEnding2024 := false
      grantFiscalYear := 2026
      refundFiscalYear := 2026
      grantQuarter := none
      refundQuarter := some 2
      refundedByBeneficiaryUnderLaw := some true
      attributablePriorCreditVerified := some true
      amountRefundedLei := 1000
      creditPreviouslyDeductedLei := 700
    }).missingFacts = [.inputFact "f_grant_quarter" []] := by
  decide +kernel

end RoFiscal.Articles.Art25
