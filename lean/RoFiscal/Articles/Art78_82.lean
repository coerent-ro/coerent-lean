-- ABOUTME: Audited Gold formalization of Fiscal Code Arts. 78, 80, 81, and 82 (Titlul IV — Salary income tax, payment, filing, and foreign/mission self-assessment).
-- ABOUTME: Covers Art. 78(1)-(6), Art. 80(1)-(4), Art. 81(1)-(2), Art. 82(1)-(6), Art. 147(3)-(8),(10)-(11),(17), HG 1/2016 IV pct. 14,16-18, and CPF Arts. 75 & 155(2) deadlines.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Core.RatUtil
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Corpus.CF.T06
import RoFiscal.Parameters.Payroll
import RoFiscal.Articles.Art76
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

open RoFiscal.Core

/-- Statutory `3.5%` annual salary PIT redirection ceiling (`Art. 78(6)` & `Art. 123^1`).
    Kept in `namespace RoFiscal.Articles.PitSscResidual` so public catalog signatures and `exports.tsv`
    keep their stable qualified identifier. -/
def evalNgoRedirectionMaxRate : Rate := { num := 35, den := 1000, den_pos := by omega }

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Calculations.Payslip

open RoFiscal.Core

/-!
## Art. 78-Owned Employee Deductions, CEI-D, and Securities Rules

Kept in `namespace RoFiscal.Calculations.Payslip` so public catalog signatures, wire type names, and
`terms.json` entries keep their stable qualified identifiers while `Art78_82` owns the rules.
-/

def unionDuesCapRate : Rate := { num := 1, den := 100, den_pos := by omega }

def scopeIdInvalidSecuritiesClaim : Nat := 78020600
def clauseSecuritiesPaymentAfterIncomeMonth : Nat := 780206
def clauseCeiFormerEmployerDeductionAbovePaid : Nat := 780207

def factKeySecuritiesIntermediary : FactKey := .transitionalAct 78020601
def factKeySecuritiesStatement : FactKey := .transitionalAct 78020602
def factKeyCeiContributionDocumentation : FactKey := .transitionalAct 78020701
def factKeyCeiFormerEmployerDeduction : FactKey := .transitionalAct 78020702
def factKeyCeiEmployeePaymentDay : FactKey := .transitionalAct 78020703

/-- `OUG 8/2026` securities/ETF acquisition (`Art. 78(2) lit. a) pct. (vi)` & `Art. 10(11)`, `DIV-10`). -/
structure SecuritiesAcquisition where
  debitClaim : AnnualEurClaim
  transactionFeesBani : Nat
  paymentDay : Day
  settledInIncomeMonth : Bool
  intermediaryArt96_1 : Option Bool
  statementComplete : Option Bool
deriving DecidableEq, Repr

/-- Catalog-key mapping for employee `Art. 78(2)(a)(ii)-(vii)` deductions so `art78_monthly_tax`,
    `art82_foreign_and_mission_salary` (monthly & row-indexed retrospective), and `payslip` each emit
    their exact catalog `snake_case` input paths. -/
structure EmployeeArt78FactKeys where
  unionDuesDoc : FactKey
  priorEmployerCert : FactKey
  bnrEurRon4 : FactKey
  voluntaryPensionDocs : FactKey
  voluntaryPensionPrior : FactKey
  privateHealthDocs : FactKey
  privateHealthPrior : FactKey
  sportsDocs : FactKey
  sportsPrior : FactKey
  occupationalPensionPayDay : FactKey
  occupationalPensionDocs : FactKey
  occupationalPensionPrior : FactKey
  peppPayDay : FactKey
  peppDocs : FactKey
  peppPrior : FactKey
  securitiesIntermediary : FactKey
  securitiesStatement : FactKey
  securitiesDocs : FactKey
  securitiesPrior : FactKey
  ceiPayDay : FactKey
  ceiHolderMay : FactKey
  ceiDocs : FactKey
  ceiFormerEmployer : FactKey

/-- Legacy key set preserving historical `factKey*` values for internal callers. -/
def employeeArt78LegacyKeys : EmployeeArt78FactKeys := {
  unionDuesDoc := .transitionalAct 78020101
  priorEmployerCert := .transitionalAct 78020102
  bnrEurRon4 := .bnrFixingCloseFiscalYear
  voluntaryPensionDocs := factKeyAnnualEurDocumentation
  voluntaryPensionPrior := factKeyAnnualEurPriorLedger
  privateHealthDocs := factKeyAnnualEurDocumentation
  privateHealthPrior := factKeyAnnualEurPriorLedger
  sportsDocs := factKeyAnnualEurDocumentation
  sportsPrior := factKeyAnnualEurPriorLedger
  occupationalPensionPayDay := factKeyOug8PaymentDay
  occupationalPensionDocs := factKeyAnnualEurDocumentation
  occupationalPensionPrior := factKeyAnnualEurPriorLedger
  peppPayDay := factKeyOug8PaymentDay
  peppDocs := factKeyAnnualEurDocumentation
  peppPrior := factKeyAnnualEurPriorLedger
  securitiesIntermediary := factKeySecuritiesIntermediary
  securitiesStatement := factKeySecuritiesStatement
  securitiesDocs := factKeyAnnualEurDocumentation
  securitiesPrior := factKeyAnnualEurPriorLedger
  ceiPayDay := factKeyCeiEmployeePaymentDay
  ceiHolderMay := factKeyCeiHolderMayContribute
  ceiDocs := factKeyCeiContributionDocumentation
  ceiFormerEmployer := factKeyCeiFormerEmployerDeduction
}

/-- Evaluate `OUG 8/2026` securities acquisition deduction with caller-supplied missing-evidence keys. -/
def evalSecuritiesDeductionWith
    (keys : EmployeeArt78FactKeys)
    (incomeMonthDay : Day)
    (bnrEurRon4 : Option Nat)
    (s : SecuritiesAcquisition) : Verdict Rat :=
  if s.debitClaim.paidBani == 0 then .value 0
  else if s.settledInIncomeMonth && s.paymentDay > endOfCalendarMonth incomeMonthDay then
    .blocked (.conflict clauseSecuritiesPaymentAfterIncomeMonth clauseSecuritiesPaymentAfterIncomeMonth)
  else if incomeMonthDay < dayOccupationalPensionStart || s.paymentDay < dayOccupationalPensionStart || !s.settledInIncomeMonth then
    .value 0
  else if s.transactionFeesBani > s.debitClaim.paidBani then
    .blocked (.outOfScope scopeIdInvalidSecuritiesClaim)
  else
    match s.intermediaryArt96_1, s.statementComplete with
    | none, _ => .blocked (.missing [keys.securitiesIntermediary])
    | _, none => .blocked (.missing [keys.securitiesStatement])
    | some false, _ | _, some false => .blocked (.outOfScope scopeIdInvalidSecuritiesClaim)
    | some true, some true =>
        let netClaim : AnnualEurClaim :=
          { s.debitClaim with paidBani := s.debitClaim.paidBani - s.transactionFeesBani }
        evalAnnualEurAllowanceWith keys.securitiesDocs keys.securitiesPrior keys.bnrEurRon4 400 bnrEurRon4 netClaim

def evalSecuritiesDeduction
    (incomeMonthDay : Day)
    (bnrEurRon4 : Option Nat)
    (s : SecuritiesAcquisition) : Verdict Rat :=
  evalSecuritiesDeductionWith employeeArt78LegacyKeys incomeMonthDay bnrEurRon4 s

/-- Employee-paid contributions to CEI-D accounts (`Art. 78(2) lit. a) pct. (vii)`), deducted in the month
    of payment on documents from the account administrators. -/
structure CeiContributionClaim where
  paidBani : Nat
  /-- The day the contribution was paid. It is deducted from the income of that month. -/
  paymentDay : Option Day
  qualifyingDocumentation : Option Bool
  /-- `Legea 202/2026 Art. 5(2)`: contributions stop when pension rights open or at age 65. -/
  holderMayContribute : Option Bool
  /-- Pct. (vii), last sentence: the amount a former employer already deducted for the same month, as its
      documents state, for an employee who moved during the month. `some 0` when no former employer
      deducted anything for the month. -/
  deductedByFormerEmployerBani : Option Nat
deriving DecidableEq, Repr

/-- A claim the law refuses whatever its other facts: the account administrator's supporting document is
    known to be absent (`Art. 78(2) lit. a) pct. (vii)`: "pe baza documentelor justificative"), or the
    holder may no longer contribute (`Legea 202/2026 Art. 5(2)`). -/
def CeiContributionClaim.isRefused (c : CeiContributionClaim) : Bool :=
  c.holderMayContribute == some false || c.qualifyingDocumentation == some false

/-- Evaluate the `Art. 78(2) lit. a) pct. (vii)` deduction of CEI-D contributions paid in the income month.
    CEI accounts and the deduction start on `2027-01-01` (`Legea 202/2026 Art. 18, 20`).
    A refused claim deducts nothing, and no further fact is asked for it.
    A contribution paid in another month is refused: it is deducted from the income of that month.
    The provision sets no yearly limit. The deduction is the part of the contribution that a former
    employer has not already deducted for the same month. A former employer cannot have deducted more
    than the employee paid, so such facts contradict each other. -/
def evalArt78CeiDeductionWith (keys : EmployeeArt78FactKeys) (incomeMonthDay : Day) (c : CeiContributionClaim) :
    Verdict Rat :=
  if c.paidBani == 0 then .value 0
  else if incomeMonthDay < dayCeiStart then .blocked (.outOfScope scopeIdCeiBeforeStart)
  else if c.isRefused then .value 0
  else
    Core.Verdict.bind (evalCeiPaidInIncomeMonth incomeMonthDay keys.ceiPayDay c.paymentDay) fun _ =>
      match c.holderMayContribute, c.qualifyingDocumentation with
      | none, _ => .blocked (.missing [keys.ceiHolderMay])
      | some false, _ => .value 0
      | some true, none => .blocked (.missing [keys.ceiDocs])
      | some true, some false => .value 0
      | some true, some true =>
          match c.deductedByFormerEmployerBani with
          | none => .blocked (.missing [keys.ceiFormerEmployer])
          | some deducted =>
              if deducted > c.paidBani then
                .blocked (.conflict clauseCeiFormerEmployerDeductionAbovePaid
                  clauseCeiFormerEmployerDeductionAbovePaid)
              else .value ((c.paidBani - deducted : Nat) : Rat)

def evalArt78CeiDeduction (incomeMonthDay : Day) (c : CeiContributionClaim) : Verdict Rat :=
  evalArt78CeiDeductionWith employeeArt78LegacyKeys incomeMonthDay c

/-- All employee-paid `Art. 78(2) lit. a) pct. (ii)-(vii)` deductions at `funcția de bază`. -/
structure EmployeeArt78Facts where
  unionDuesPaidBani : Nat := 0
  voluntaryPension : AnnualEurClaim := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none }
  occupationalPension : Oug8PensionClaim :=
    { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none, paymentDay := none }
  pepp : Oug8PensionClaim :=
    { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none, paymentDay := none }
  privateHealth : AnnualEurClaim := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none }
  sports : AnnualEurClaim := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none }
  securities : Option SecuritiesAcquisition := none
  ceiDeductibleAccount : CeiContributionClaim :=
    { paidBani := 0, paymentDay := none, qualifyingDocumentation := none, holderMayContribute := none,
      deductedByFormerEmployerBani := none }
deriving DecidableEq, Repr

/-- Evaluate total deductible employee-paid `Art. 78(2)(a)(ii)-(vii)` deductions with caller-supplied keys. -/
def evalEmployeeArt78With
    (keys : EmployeeArt78FactKeys)
    (incomeMonthDay : Day)
    (isBaseFunction : Bool)
    (grossForUnionCapRat : Rat)
    (bnrEurRon4 : Option Nat)
    (e : EmployeeArt78Facts) : Verdict Rat :=
  if !isBaseFunction then .value 0
  else
    let unionCap : Rat := grossForUnionCapRat * unionDuesCapRate.toRat
    let unionDed : Rat := RatUtil.minRat (e.unionDuesPaidBani : Rat) unionCap
    Core.Verdict.bind
      (evalAnnualEurAllowanceWith keys.voluntaryPensionDocs keys.voluntaryPensionPrior keys.bnrEurRon4 400 bnrEurRon4 e.voluntaryPension) fun volPen =>
    Core.Verdict.bind
      (evalAnnualEurAllowanceWith keys.privateHealthDocs keys.privateHealthPrior keys.bnrEurRon4 400 bnrEurRon4 e.privateHealth) fun health =>
    Core.Verdict.bind
      (evalAnnualEurAllowanceWith keys.sportsDocs keys.sportsPrior keys.bnrEurRon4 100 bnrEurRon4 e.sports) fun sport =>
    Core.Verdict.bind
      (evalOug8PensionAllowanceWith keys.occupationalPensionPayDay keys.occupationalPensionDocs keys.occupationalPensionPrior keys.bnrEurRon4 incomeMonthDay bnrEurRon4 e.occupationalPension) fun occPen =>
    Core.Verdict.bind
      (evalOug8PensionAllowanceWith keys.peppPayDay keys.peppDocs keys.peppPrior keys.bnrEurRon4 incomeMonthDay bnrEurRon4 e.pepp) fun peppDed =>
    let secVerdict :=
      match e.securities with
      | none => .value 0
      | some s => evalSecuritiesDeductionWith keys incomeMonthDay bnrEurRon4 s
    Core.Verdict.bind secVerdict fun secDed =>
    Core.Verdict.bind (evalArt78CeiDeductionWith keys incomeMonthDay e.ceiDeductibleAccount) fun ceiDed =>
      .value (unionDed + volPen + health + sport + occPen + peppDed + secDed + ceiDed)

/-- Public `Ask RoFiscal` entrypoint: evaluate total deductible employee-paid `Art. 78(2)(a)(ii)-(vii)`
    deductions (exact `Rat` in bani). Caps union dues at `1% * gross` (`Legea 367/2022 Art. 25`),
    enforces `OUG 8/2026 Art. 10(8),(10)` payment-date gate (`≥ 2026-03-01`) on occupational pension & PEPP,
    deducts CEI-D contributions paid from `2027-01-01` (`Legea 202/2026 Art. 18, 20`),
    and returns `0` outside `funcția de bază` (`Art. 78(2)(b)`). -/
def evalEmployeeArt78
    (incomeMonthDay : Day)
    (isBaseFunction : Bool)
    (grossForUnionCapRat : Rat)
    (bnrEurRon4 : Option Nat)
    (e : EmployeeArt78Facts) : Verdict Rat :=
  evalEmployeeArt78With employeeArt78LegacyKeys incomeMonthDay isBaseFunction grossForUnionCapRat bnrEurRon4 e

end RoFiscal.Calculations.Payslip

namespace RoFiscal.Articles.Art78_82

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-!
## 1. Provenance Citations (Title IV `T05` & Title V `T06` Statutory Nodes)

Every active paragraph of `Art. 78(1)-(6)`, `Art. 80(1)-(4)`, `Art. 81(1)-(2)`, `Art. 82(1)-(6)`,
plus directly referenced `Art. 66`, `Art. 96^1(1)-(2)`, and `Art. 147(3)-(8),(10),(11),(17)`,
is pinned below via its `normalize_v1` SHA-256 digest and kernel-verified against `T05` and `T06`.
-/

private def art78_82_t05_cites : List Cite := [
  { art := 6600, para :=    0, textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66
  { art := 7800, para :=  100, textSha := 0x7ee43f06b2d4779044c1fee61c9d237b6f0f89fc787bd24c45685812ba3942d3 }, -- Art. 78(1)
  { art := 7800, para :=  200, textSha := 0xdc42a7c5726782fd0566ebd6b9511c54e9e855064fe428603a9c5d4e2029141d }, -- Art. 78(2)
  { art := 7800, para :=  201, textSha := 0xf8e3a58b12abf6b09ffad2e410403874a09e7f710e6645846788682284d4346d }, -- Art. 78(2^1)
  { art := 7800, para :=  300, textSha := 0x423ca07063dc2d0c3a5e0b4a22393490fac90427f2a59163d56f73db2e794bfa }, -- Art. 78(3)
  { art := 7800, para :=  400, textSha := 0x23f6b86cc59b814b64699a69b8a828885dbca1072abfaeaa42cf4aefc81426a3 }, -- Art. 78(4)
  { art := 7800, para :=  500, textSha := 0x84282978de5256f7d985580812b579cb61114ebfc97ce80e00ae16a7a7d41846 }, -- Art. 78(5)
  { art := 7800, para :=  600, textSha := 0xf7aaf2d7dd758cd30b56f5f65536bfe85c778c14d9623ae871ef648799319a12 }, -- Art. 78(6)
  { art := 8000, para :=  100, textSha := 0xc9b6b728840e4b2de5f5fb67986a4db51973341550c0f92931d3d21c6423b092 }, -- Art. 80(1)
  { art := 8000, para :=  200, textSha := 0x1085166b9220f8f77f0cbbaaad2cb68d76ea5194ad949ca34508c612bd86dd4a }, -- Art. 80(2)
  { art := 8000, para :=  300, textSha := 0x0514c0341e1581cc95ef8319ed52a3e7aa606a19a98c3486570d9b3473988134 }, -- Art. 80(3)
  { art := 8000, para :=  400, textSha := 0xbbc3e14d2f6d6ac583924500b208a2a23d287b2b12e7ef6ea50d2eb2db88ac7d }, -- Art. 80(4)
  { art := 8100, para :=  100, textSha := 0x661805c6d2ab4cbde2b4de64569fd77530674fab75bd31fe973e0b141a6ddda2 }, -- Art. 81(1)
  { art := 8100, para :=  101, textSha := 0x35e6e771d144d1f0179553e04aa4e42828ece052e467cd722aa72a3746f8ab68 }, -- Art. 81(1^1)
  { art := 8100, para :=  200, textSha := 0xe9f9be0ad920c269624cbe9e75817130cbf5f9b261f8af06a946d42f196a8da9 }, -- Art. 81(2)
  { art := 8200, para :=  100, textSha := 0x3b3f7b57955a2d7e90a489bf18eedff5b4dfadad348516bda2f29101dd1576df }, -- Art. 82(1)
  { art := 8200, para :=  200, textSha := 0x0c972988d89feec5833e5d5af18c974bda950cc683d66495b0e199d9045a982d }, -- Art. 82(2)
  { art := 8200, para :=  201, textSha := 0xdd63188cde47476283403e0ba0e1e1449b6771d1c33f55ad7a2bb9c29e9cf4ef }, -- Art. 82(2^1)
  { art := 8200, para :=  202, textSha := 0x8f9bc9b1cfa242d92916f0034378d85bbebada99a735f23894b3fa29bccfe852 }, -- Art. 82(2^2)
  { art := 8200, para :=  300, textSha := 0x21de176eaa6b914cfffdb825b9bf4efcaeeaddae82f7e705a46ba59be34e5ee4 }, -- Art. 82(3)
  { art := 8200, para :=  400, textSha := 0xf5251a7f48265dc1d1706fcd0ab674314be7e67a4854fe36d1a32daa47fb15e2 }, -- Art. 82(4)
  { art := 8200, para :=  500, textSha := 0x3ed4750eeee21db9421de10a944df40e74d3117f0f319d4117d3e99b3d5c698f }, -- Art. 82(5)
  { art := 8200, para :=  600, textSha := 0x574766591c6e9713e7e98f453a86477e09357cc45889de3677d019548cf0d56c }, -- Art. 82(6)
  { art := 9601, para :=  100, textSha := 0x604ed59e6640f1d15efc12a819da217173ec984f2c25848f41c6f7b45bed8fda }, -- Art. 96^1(1)
  { art := 9601, para :=  200, textSha := 0x19d93ed29da75ec2a1a4438c2715ca8628bddaa0528d1c6d544f668cc82e110a }  -- Art. 96^1(2)
]

private def art78_82_t06_cites : List Cite := [
  { art := 14700, para :=  300, textSha := 0x6299ae1503443e8f5abf89af68327c5925b1baef90a7dd9418490a8429a4e266 }, -- Art. 147(3)
  { art := 14700, para :=  301, textSha := 0x85690006bd9a93bfa0873a07309fe02744ccbb6961f39657627612b24e779824 }, -- Art. 147(3^1)
  { art := 14700, para :=  400, textSha := 0x571436de15cf33967ec9fdc1861cb1ac9d3ea9d208e56164fdc1e9c18e8b4944 }, -- Art. 147(4)
  { art := 14700, para :=  500, textSha := 0xf26c5f2719e547d2bbd1e78db654fd77c3cfe07ff102f4bfa354c850dad25b8a }, -- Art. 147(5)
  { art := 14700, para :=  600, textSha := 0x2758437b74f1dbaec01fd19d90553201d40e54dfd23422c3360f8845759cca11 }, -- Art. 147(6)
  { art := 14700, para :=  700, textSha := 0x525d66d2acdcc11842ae0ad743b10e7e8c5337c8c9a965ddd928de6f7d396252 }, -- Art. 147(7)
  { art := 14700, para :=  800, textSha := 0x9ba8c56358b9884cded6818ccbef7f4a4e87bd72cc6a2cca10c75c6080ae3565 }, -- Art. 147(8)
  { art := 14700, para := 1000, textSha := 0x8088a0fabd09395248f82344e2ae955312b37d4121c3767e32308f397b1681e5 }, -- Art. 147(10)
  { art := 14700, para := 1100, textSha := 0x1edaf0f451055e0eee865906359a3afe7d0a29d29de9a444bb2f29dd9b818981 }, -- Art. 147(11)
  { art := 14700, para := 1700, textSha := 0x4c6733ea1aa65a7533aaceedd970f545fec4bab228a60d4b0c5e85006533513f }  -- Art. 147(17)
]

theorem art78_82_cites_verified :
    art78_82_t05_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true ∧
    art78_82_t06_cites.all (Corpus.citeFresh RoFiscal.Generated.CF.T06.tree) = true := by
  decide +kernel

/-! ## 2. Blocker Keys, Scope IDs & Shared Calendar/Tax Helpers -/

def factKeyArt78UnionDuesDoc        : FactKey := .inputFact "inp_union_dues_doc_provided" []
def factKeyArt78PriorEmployerCert   : FactKey := .inputFact "inp_prior_employer_deduction_cert_provided" []
def factKeyArt78ThirdPartyCadence   : FactKey := .inputFact "inp_third_party_benefit_third_party_quarterly_cadence" []
def factKeyArt78EmployerCadence     : FactKey := .inputFact "inp_third_party_benefit_employer_quarterly_cadence" []
def factKeyArt78ArrearsPriorCas     : FactKey := .inputFact "inp_prior_period_salary_arrears_prior_months_cas_due" []
def factKeyArt78CourtPriorCas       : FactKey := .inputFact "inp_court_awarded_salary_payment_prior_months_cas_due" []
def factKeyArt78ThirdPartyRoTaxable : FactKey :=
  .inputFact "inp_third_party_benefit_taxable_in_romania_under_title_iv_and_treaty" []
def factKeyArt78ThirdPartyOptIn     : FactKey := .inputFact "inp_third_party_benefit_resident_employer_opt_in_art82_2s2" []
def factKeyArt80BnrEurRonRate       : FactKey :=
  .inputFact "inp_employer_category_profit_tax_legal_person_revenue_from_financial_statements_ron_bnr_eur_ron4" []
def factKeyArt80ProfitNewEntityEst  : FactKey :=
  .inputFact "inp_employer_category_profit_tax_legal_person_headcount_newly_founded_in_current_year_declared_estimate_at_fiscal_reg" []
def factKeyArt80MicroNewEntityEst   : FactKey :=
  .inputFact "inp_employer_category_micro_enterprise_legal_person_headcount_newly_founded_in_current_year_declared_estimate_at_fiscal_reg" []
def factKeyArt80PriorReturns        : FactKey := .inputFact "inp_earlier_quarter_returns_filed" []
def factKeyArt82RoTaxability        : FactKey := .inputFact "inp_taxable_in_romania_under_title_iv_and_treaty" []
def factKeyArt82EmployerOptIn       : FactKey :=
  .inputFact "inp_scenario_foreign_third_party_benefit_resident_employer_opt_in" []
def factKeyArt82PayerCadence        : FactKey :=
  .inputFact "inp_scenario_foreign_third_party_benefit_resident_employer_quarterly_cadence" []
def factKeyArt82TreatyExceedDay     : FactKey :=
  .inputFact "inp_scenario_treaty_stay_overrun_threshold_exceeded_date" []
def factKeyArt82OptInCommunicated   : FactKey := .inputFact "inp_institution_opt_in_communicated_to_anaf" []
def factKeyArt82HostOptInComm       : FactKey := .inputFact "inp_host_opt_in_communicated_to_anaf" []

private def art78MonthlyKeys : RoFiscal.Calculations.Payslip.EmployeeArt78FactKeys := {
  unionDuesDoc := factKeyArt78UnionDuesDoc
  priorEmployerCert := factKeyArt78PriorEmployerCert
  bnrEurRon4 := .inputFact "inp_bnr_eur_ron4" []
  voluntaryPensionDocs := .inputFact "inp_emp_art78_deductions_voluntary_pension_qualifying_documentation" []
  voluntaryPensionPrior := .inputFact "inp_emp_art78_deductions_voluntary_pension_prior_used_eur" []
  privateHealthDocs := .inputFact "inp_emp_art78_deductions_private_health_qualifying_documentation" []
  privateHealthPrior := .inputFact "inp_emp_art78_deductions_private_health_prior_used_eur" []
  sportsDocs := .inputFact "inp_emp_art78_deductions_sports_qualifying_documentation" []
  sportsPrior := .inputFact "inp_emp_art78_deductions_sports_prior_used_eur" []
  occupationalPensionPayDay := .inputFact "inp_emp_art78_deductions_occupational_pension_payment_date" []
  occupationalPensionDocs := .inputFact "inp_emp_art78_deductions_occupational_pension_qualifying_documentation" []
  occupationalPensionPrior := .inputFact "inp_emp_art78_deductions_occupational_pension_prior_used_eur" []
  peppPayDay := .inputFact "inp_emp_art78_deductions_pepp_payment_date" []
  peppDocs := .inputFact "inp_emp_art78_deductions_pepp_qualifying_documentation" []
  peppPrior := .inputFact "inp_emp_art78_deductions_pepp_prior_used_eur" []
  securitiesIntermediary := .inputFact "inp_emp_art78_deductions_securities_intermediary_art96_1" []
  securitiesStatement := .inputFact "inp_emp_art78_deductions_securities_statement_complete" []
  securitiesDocs := .inputFact "inp_emp_art78_deductions_securities_debit_claim_qualifying_documentation" []
  securitiesPrior := .inputFact "inp_emp_art78_deductions_securities_debit_claim_prior_used_eur" []
  ceiPayDay := .inputFact "inp_emp_art78_deductions_cei_deductible_account_payment_date" []
  ceiHolderMay := .inputFact "inp_emp_art78_deductions_cei_deductible_account_holder_may_contribute" []
  ceiDocs := .inputFact "inp_emp_art78_deductions_cei_deductible_account_qualifying_documentation" []
  ceiFormerEmployer := .inputFact "inp_emp_art78_deductions_cei_deductible_account_deducted_by_former_employer_lei" []
}

private def art82MonthlyKeys : RoFiscal.Calculations.Payslip.EmployeeArt78FactKeys := {
  unionDuesDoc := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_union_dues_doc_provided" []
  priorEmployerCert := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_prior_employer_deduction_cert_provided" []
  bnrEurRon4 := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_bnr_eur_ron4" []
  voluntaryPensionDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_voluntary_pension_qualifying_documentation" []
  voluntaryPensionPrior := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_voluntary_pension_prior_used_eur" []
  privateHealthDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_private_health_qualifying_documentation" []
  privateHealthPrior := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_private_health_prior_used_eur" []
  sportsDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_sports_qualifying_documentation" []
  sportsPrior := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_sports_prior_used_eur" []
  occupationalPensionPayDay := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_occupational_pension_payment_date" []
  occupationalPensionDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_occupational_pension_qualifying_documentation" []
  occupationalPensionPrior := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_occupational_pension_prior_used_eur" []
  peppPayDay := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_pepp_payment_date" []
  peppDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_pepp_qualifying_documentation" []
  peppPrior := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_pepp_prior_used_eur" []
  securitiesIntermediary := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_securities_intermediary_art96_1" []
  securitiesStatement := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_securities_statement_complete" []
  securitiesDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_securities_debit_claim_qualifying_documentation" []
  securitiesPrior := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_securities_debit_claim_prior_used_eur" []
  ceiPayDay := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_cei_deductible_account_payment_date" []
  ceiHolderMay := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_cei_deductible_account_holder_may_contribute" []
  ceiDocs := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_cei_deductible_account_qualifying_documentation" []
  ceiFormerEmployer := .inputFact "inp_scenario_monthly_salary_or_mission_deductions_emp_art78_deductions_cei_deductible_account_deducted_by_former_employer_lei" []
}

private def art82RetroKeys (idx : Nat) : RoFiscal.Calculations.Payslip.EmployeeArt78FactKeys := {
  unionDuesDoc := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_union_dues_doc_provided" [idx]
  priorEmployerCert := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_prior_employer_deduction_cert_provided" [idx]
  bnrEurRon4 := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_bnr_eur_ron4" [idx]
  voluntaryPensionDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_voluntary_pension_qualifying_documentation" [idx]
  voluntaryPensionPrior := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_voluntary_pension_prior_used_eur" [idx]
  privateHealthDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_private_health_qualifying_documentation" [idx]
  privateHealthPrior := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_private_health_prior_used_eur" [idx]
  sportsDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_sports_qualifying_documentation" [idx]
  sportsPrior := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_sports_prior_used_eur" [idx]
  occupationalPensionPayDay := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_occupational_pension_payment_date" [idx]
  occupationalPensionDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_occupational_pension_qualifying_documentation" [idx]
  occupationalPensionPrior := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_occupational_pension_prior_used_eur" [idx]
  peppPayDay := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_pepp_payment_date" [idx]
  peppDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_pepp_qualifying_documentation" [idx]
  peppPrior := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_pepp_prior_used_eur" [idx]
  securitiesIntermediary := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_securities_intermediary_art96_1" [idx]
  securitiesStatement := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_securities_statement_complete" [idx]
  securitiesDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_securities_debit_claim_qualifying_documentation" [idx]
  securitiesPrior := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_securities_debit_claim_prior_used_eur" [idx]
  ceiPayDay := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_cei_deductible_account_payment_date" [idx]
  ceiHolderMay := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_cei_deductible_account_holder_may_contribute" [idx]
  ceiDocs := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_cei_deductible_account_qualifying_documentation" [idx]
  ceiFormerEmployer := .inputFact "inp_scenario_treaty_stay_overrun_retrospective_months_deductions_emp_art78_deductions_cei_deductible_account_deducted_by_former_employer_lei" [idx]
}

def scopeIdArt78InvalidMonth            : Nat := 780001
def scopeIdArt78ExcessContributions     : Nat := 780003
def scopeIdArt78ForeignBenefitScope     : Nat := 780004
def scopeIdArt78MinimumWageExemptAmount : Nat := 780005
def scopeIdArt78InvalidLedger           : Nat := 780502
def scopeIdArt78NonEnforceableJudgment  : Nat := 780401
def scopeIdArt80InvalidPriorD112        : Nat := 800301
def scopeIdArt80InvalidBnrRate          : Nat := 800302
def scopeIdArt80RevenueSource           : Nat := 800303
def scopeIdArt80PriorReturns            : Nat := 800304
def scopeIdArt82InvalidThreshold        : Nat := 820301

def clauseIdArt78PriorCas               : Nat := 780302
def clauseIdArt78ArrearsChronology      : Nat := 780301
def clauseIdArt78JudgmentChronology     : Nat := 780401
def clauseIdArt78DuplicateMonth         : Nat := 780501
def clauseIdArt82EmployerResidence      : Nat := 820201
def clauseIdArt82HostChronology         : Nat := 820501
def clauseIdArt82RetroMonthDuplicate    : Nat := 820302
def clauseIdArt82RetroAfterOverrun      : Nat := 820303

/-- Following-month 25th due date (`Art. 78(3)-(4)`, `Art. 80(1)`, `Art. 82(2)-(3)`),
    with `CPF Art. 155(2)` Dec 21/preceding working day roll and `CPF Art. 75` next working day roll
    over the verified `2025..2032` Romanian holiday table. -/
def due25FollowingMonthVerdict (refYear refMonth : Nat) : Verdict Day :=
  if refMonth < 1 || refMonth > 12 then
    .blocked (.outOfScope scopeIdArt78InvalidMonth)
  else if refMonth == 11 then
    evalPrevWorkingDayVerdict (ymd (refYear : Int) 12 21)
  else if refMonth == 12 then
    evalNextWorkingDayVerdict (ymd ((refYear + 1 : Nat) : Int) 1 25)
  else
    evalNextWorkingDayVerdict (ymd (refYear : Int) (refMonth + 1) 25)

/-- Following-quarter 25th due date (`Art. 80(2)`, `Art. 147(4)`), with `CPF Art. 75` working-day roll. -/
def due25FollowingQuarterVerdict (refYear refMonth : Nat) : Verdict Day :=
  if refMonth < 1 || refMonth > 12 then
    .blocked (.outOfScope scopeIdArt78InvalidMonth)
  else
    let qEnd := ((refMonth - 1) / 3 + 1) * 3
    if qEnd == 12 then
      evalNextWorkingDayVerdict (ymd ((refYear + 1 : Nat) : Int) 1 25)
    else
      evalNextWorkingDayVerdict (ymd (refYear : Int) (qEnd + 1) 25)

/-- 30-day free-day deadline (`Art. 82(5)` + `CPF Art. 75` + `CPC Art. 181(1) pct. 2` & `(2)`):
    excludes event day and expiry day (`+ 31` days), rolling to the next working day in `2025..2032`. -/
def due30ClearDaysVerdict (eventDay : Day) : Verdict Day :=
  evalNextWorkingDayVerdict (eventDay + 31)

/-- Convert a `Day` to `(year, month)` via `Core.dayToYmd`. -/
private def yearMonthOfDay (d : Day) : Nat × Nat :=
  let (y, m, _) := Core.dayToYmd d
  (y.toNat, m)

/-- The salary income tax rate of `Art. 78(2)` in force on a day, read from its dated schedule. A day
    before the first stored step has no rate: the rule that asks is answered with `beforeCoverage` and
    that step's first day. -/
def evalSalaryTaxRate (day : Day) : Verdict Rate :=
  RoFiscal.Parameters.Payroll.salaryIncomeTaxRate.eval day

/-- The schedule gives `10%` from `2025-01-01`, and no rate before. -/
theorem evalSalaryTaxRate_eq (day : Day) :
    evalSalaryTaxRate day =
      if day < RoFiscal.Calculations.Payslip.dayCoverageStart then .blocked (.beforeCoverage RoFiscal.Calculations.Payslip.dayCoverageStart)
      else .value { num := 1, den := 10, den_pos := by decide } := by
  unfold evalSalaryTaxRate Schedule.eval Schedule.on Schedule.stepOn
  by_cases h : day < ymd 2025 1 1 <;>
    simp [RoFiscal.Parameters.Payroll.salaryIncomeTaxRate, RoFiscal.Calculations.Payslip.dayCoverageStart, h]

/-- Salary income tax at a rate, rounded under `Art. 66` (neglect ≤ 50 bani, round up > 50 bani). -/
def salaryTaxArt66 (rate : Rate) (taxableBaseRat : Rat) : Bani :=
  roundArt66HalfDownRat (RatUtil.clampNonneg taxableBaseRat * rate.toRat)

private def checkedSalaryBase (gross contributions : Nat) : Verdict Nat :=
  if contributions > gross then .blocked (.outOfScope scopeIdArt78ExcessContributions)
  else .value (gross - contributions)

private def hasPositiveEurClaim (e : RoFiscal.Calculations.Payslip.EmployeeArt78Facts) : Bool :=
  (e.voluntaryPension.paidBani > 0 && e.voluntaryPension.qualifyingDocumentation != some false) ||
  (e.occupationalPension.paidBani > 0 && e.occupationalPension.qualifyingDocumentation != some false) ||
  (e.pepp.paidBani > 0 && e.pepp.qualifyingDocumentation != some false) ||
  (e.privateHealth.paidBani > 0 && e.privateHealth.qualifyingDocumentation != some false) ||
  (e.sports.paidBani > 0 && e.sports.qualifyingDocumentation != some false) ||
  match e.securities with
  | none => false
  | some s => s.debitClaim.paidBani > 0 && s.debitClaim.qualifyingDocumentation != some false

private def zeroEurClaims (e : RoFiscal.Calculations.Payslip.EmployeeArt78Facts) : RoFiscal.Calculations.Payslip.EmployeeArt78Facts :=
  { unionDuesPaidBani := e.unionDuesPaidBani
    voluntaryPension := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none }
    occupationalPension := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none, paymentDay := none }
    pepp := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none, paymentDay := none }
    privateHealth := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none }
    sports := { paidBani := 0, priorUsedEurCents := none, qualifyingDocumentation := none }
    securities := none
    ceiDeductibleAccount := e.ceiDeductibleAccount }

/-- `Art. 78(2) lit. a) pct. (vii)`, last sentence: an employee who moves to another base-function employer
    during the month gets the CEI-D deduction there on the former employer's documents for that month.
    Without those documents the new employer deducts nothing. -/
private def zeroCeiClaim (e : RoFiscal.Calculations.Payslip.EmployeeArt78Facts) : RoFiscal.Calculations.Payslip.EmployeeArt78Facts :=
  { e with ceiDeductibleAccount :=
      { paidBani := 0, paymentDay := none, qualifyingDocumentation := none, holderMayContribute := none,
        deductedByFormerEmployerBani := none } }

/-- An employee who did not move during the month has no former employer's deduction for it, so an
    unstated amount counts as nothing deducted. -/
private def withoutMoveCeiClaim (e : RoFiscal.Calculations.Payslip.EmployeeArt78Facts) : RoFiscal.Calculations.Payslip.EmployeeArt78Facts :=
  { e with ceiDeductibleAccount :=
      { e.ceiDeductibleAccount with
        deductedByFormerEmployerBani := some (e.ceiDeductibleAccount.deductedByFormerEmployerBani.getD 0) } }

private def zeroUnionDues (e : RoFiscal.Calculations.Payslip.EmployeeArt78Facts) : RoFiscal.Calculations.Payslip.EmployeeArt78Facts :=
  { e with unionDuesPaidBani := 0 }

/-!
## 3. Entrypoint 1 — `evalArt78MonthlyTax` (`Arts. 78(1), 78(2)` + `HG 1/2016 IV pct. 14, 16(3)-(4)`)
-/

inductive Art78PayerRegime where
  | roResidentPayer
  | foreignEmployerWorkInRo
  | missionOrForeignRepWithOptIn
  | missionOrForeignRepNoOptIn
deriving DecidableEq, Repr

inductive Art78PlaceOfRealization where
  | mainFunctionSingleEmployer
  | mainFunctionDeclaredHere
  | mainFunctionSameMonthTransferSecondEmployer
  | secondaryOrOtherPlace
deriving DecidableEq, Repr

inductive Art78TaxCollectionRegime where
  | payerWithholdsFinalMonthlyTax
  | taxpayerSelfAssessesUnderArt82
deriving DecidableEq, Repr

structure Art78MonthlyTaxFacts where
  incomeYear : Nat
  incomeMonth : Nat
  payerRegime : Art78PayerRegime
  placeOfRealization : Art78PlaceOfRealization
  grossMonthlyBani : Nat
  mandatoryRoSocialContribBani : Nat
  mandatoryIntlSocialContribBani : Nat
  individualStateBudgetContribBani : Nat
  personalDeductionGrantedBani : Nat
  unionDuesPaidDirectlyByEmployee : Bool
  unionDuesDocProvided : Option Bool
  bnrEurRon4 : Option Nat
  empArt78Deductions : RoFiscal.Calculations.Payslip.EmployeeArt78Facts
  changedEmployerMidYear : Bool
  priorEmployerDeductionCertProvided : Option Bool
  intermediateTaxAlreadyWithheldBani : Nat
  /-- The part of a minimum-wage salary that owes no income tax, as the payslip calculation shows it, `0` when the
      conditions are not met (`Art135_150_Cas.statedExemptAmount`). The contributions are stated without it. Outside the
      main function there is none. -/
  minimumWageExemptAmountExactBani : Option Rat := none
deriving DecidableEq, Repr

structure Art78MonthlyTaxResult where
  collectionRegime : Art78TaxCollectionRegime
  art82ExceptionApplies : Bool
  isMainFunctionFormula : Bool
  totalMandatoryContributionsBani : Nat
  netSalaryIncomeBani : Nat
  appliedPersonalDeductionBani : Nat
  appliedUnionDuesExactBani : Rat
  appliedEurCappedDeductionsExactBani : Rat
  eurDeductionsDisallowedNoPriorCert : Bool
  taxableBaseExactBani : Rat
  monthlyTaxDueBani : Bani
  taxToWithholdAtFinalPayBani : Bani
  overwithheldRefundableBani : Bani
deriving DecidableEq, Repr

/-- The part of a gross salary that may lie outside the gross limit of the exempt amount (`OUG 54/2026 Art. 60(1) lit. b)`),
    in exact bani. Meal vouchers owe no CAS (`Art. 142 lit. r)`) and the exempt amount no contribution, so contributions
    on the whole gross leave neither. The two contributions are each rounded to a leu, so they fall short of the full
    rates by more than `1 leu` only when a part of the pay owes less. That part is then taken as the highest value of the
    vouchers of a month, one for each of `23` working days. -/
private def uncountedPay (monthDay : Day) (grossExactBani : Rat) (contributionsBani : Nat) : Rat :=
  let cas := (RoFiscal.Parameters.Payroll.casEmployeeRate.stepOn monthDay).value
  let cass := (RoFiscal.Parameters.Payroll.cassEmployeeRate.stepOn monthDay).value
  if (contributionsBani : Rat) + 100 < grossExactBani * (cas.toRat + cass.toRat) then
    (23 * (RoFiscal.Parameters.Payroll.mealVoucherMaximumValue.stepOn monthDay).value : Nat)
  else 0

/-- Public `Ask RoFiscal` entrypoint: monthly salary income tax under `Art. 78(1)-(2)` and
    `HG 1/2016 Titlul IV pct. 14 & 16(3)-(4)`, including domestic, international social-security,
    and individual state-budget contributions, main vs secondary function deductions, same-month
    job-change personal-deduction exclusion, mid-year prior-employer certificate check, and
    intermediate-payment withholding reconciliation. The tax rate is the one in force on the first day
    of the income month. The exempt part of a minimum-wage salary (`OUG 54/2026 Art. 60(1)` and the acts before it) leaves
    the taxable base at the main function. -/
private def evalArt78MonthlyTaxWith (keys : RoFiscal.Calculations.Payslip.EmployeeArt78FactKeys)
    (exemptAmountKey : FactKey) (inp : Art78MonthlyTaxFacts) : Verdict Art78MonthlyTaxResult :=
  if inp.incomeMonth < 1 || inp.incomeMonth > 12 then
    .blocked (.outOfScope scopeIdArt78InvalidMonth)
  else
    let incomeMonthDay : Day := ymd (inp.incomeYear : Int) inp.incomeMonth 1
    Core.Verdict.bind (evalSalaryTaxRate incomeMonthDay) fun taxRate =>
    let (collectionRegime, art82Ex) : Art78TaxCollectionRegime × Bool :=
      match inp.payerRegime with
      | .roResidentPayer | .missionOrForeignRepWithOptIn =>
          (.payerWithholdsFinalMonthlyTax, false)
      | .foreignEmployerWorkInRo | .missionOrForeignRepNoOptIn =>
          (.taxpayerSelfAssessesUnderArt82, true)
    let isMain : Bool := inp.placeOfRealization != .secondaryOrOtherPlace
    let totalMandatory : Nat :=
      inp.mandatoryRoSocialContribBani +
      inp.mandatoryIntlSocialContribBani +
      inp.individualStateBudgetContribBani
    Core.Verdict.bind (checkedSalaryBase inp.grossMonthlyBani totalMandatory) fun netSalary =>
    let appliedPersonal : Nat :=
      match inp.placeOfRealization with
      | .mainFunctionSingleEmployer | .mainFunctionDeclaredHere =>
          min netSalary inp.personalDeductionGrantedBani
      | .mainFunctionSameMonthTransferSecondEmployer | .secondaryOrOtherPlace => 0
    let assess (union eur : Rat) (noCert : Bool) (exempt : Rat) : Verdict Art78MonthlyTaxResult :=
      let base := RatUtil.clampNonneg ((netSalary : Rat) - exempt - (appliedPersonal : Rat) - union - eur)
      let tax := salaryTaxArt66 taxRate base
      let withheld := (inp.intermediateTaxAlreadyWithheldBani : Int)
      .value {
        collectionRegime := collectionRegime
        art82ExceptionApplies := art82Ex
        isMainFunctionFormula := isMain
        totalMandatoryContributionsBani := totalMandatory
        netSalaryIncomeBani := netSalary
        appliedPersonalDeductionBani := appliedPersonal
        appliedUnionDuesExactBani := union
        appliedEurCappedDeductionsExactBani := eur
        eurDeductionsDisallowedNoPriorCert := noCert
        taxableBaseExactBani := base
        monthlyTaxDueBani := tax
        taxToWithholdAtFinalPayBani := if art82Ex then 0 else max 0 (tax - withheld)
        overwithheldRefundableBani := max 0 (withheld - tax)
      }
    if !isMain then assess 0 0 false 0
    else
      -- Check union dues direct-payment documentation (HG 1/2016 IV pct. 14(8))
      let unionGateVerdict : Verdict RoFiscal.Calculations.Payslip.EmployeeArt78Facts :=
        if inp.empArt78Deductions.unionDuesPaidBani > 0 && inp.unionDuesPaidDirectlyByEmployee then
          match inp.unionDuesDocProvided with
          | none => .blocked (.missing [keys.unionDuesDoc])
          | some false => .value (zeroUnionDues inp.empArt78Deductions)
          | some true => .value inp.empArt78Deductions
        else
          .value inp.empArt78Deductions
      Core.Verdict.bind unionGateVerdict fun empAfterUnion =>
      -- Check mid-year employer-change prior certificate for EUR-capped deductions (Art. 78(2)(a)(vi), HG IV pct. 14(6)(a))
      let isMidYearChange : Bool :=
        inp.changedEmployerMidYear ||
        (inp.placeOfRealization == .mainFunctionSameMonthTransferSecondEmployer)
      let priorCertGateVerdict : Verdict (RoFiscal.Calculations.Payslip.EmployeeArt78Facts × Bool) :=
        if isMidYearChange && hasPositiveEurClaim empAfterUnion then
          match inp.priorEmployerDeductionCertProvided with
          | none => .blocked (.missing [keys.priorEmployerCert])
          | some false => .value (zeroEurClaims empAfterUnion, true)
          | some true => .value (empAfterUnion, false)
        else
          .value (empAfterUnion, false)
      Core.Verdict.bind priorCertGateVerdict fun (empAfterCert, disallowedNoPriorCert) =>
      -- CEI-D after a move in the month (Art. 78(2)(a)(vii), last sentence): the new employer deducts on the
      -- former employer's documents, and only what those documents show as not yet deducted for the month.
      -- A claim the law already refuses deducts nothing, so the former employer's documents are not asked.
      let ceiTransferGateVerdict : Verdict RoFiscal.Calculations.Payslip.EmployeeArt78Facts :=
        if inp.placeOfRealization != .mainFunctionSameMonthTransferSecondEmployer then
          .value (withoutMoveCeiClaim empAfterCert)
        else if empAfterCert.ceiDeductibleAccount.paidBani > 0 &&
            !empAfterCert.ceiDeductibleAccount.isRefused then
          match inp.priorEmployerDeductionCertProvided with
          | none => .blocked (.missing [keys.priorEmployerCert])
          | some false => .value (zeroCeiClaim empAfterCert)
          | some true => .value empAfterCert
        else
          .value empAfterCert
      Core.Verdict.bind ceiTransferGateVerdict fun empReady =>
      let grossRat : Rat := (inp.grossMonthlyBani : Rat)
      let unionCap : Rat := grossRat * RoFiscal.Calculations.Payslip.unionDuesCapRate.toRat
      let appliedUnion : Rat := RatUtil.minRat (empReady.unionDuesPaidBani : Rat) unionCap
      Core.Verdict.bind
        (RoFiscal.Calculations.Payslip.evalEmployeeArt78With keys incomeMonthDay true grossRat inp.bnrEurRon4 (zeroUnionDues empReady)) fun appliedEur =>
      match RoFiscal.Articles.Art135_150_Cas.statedExemptAmount [incomeMonthDay] inp.minimumWageExemptAmountExactBani
          grossRat (uncountedPay incomeMonthDay grossRat totalMandatory) with
      | .needsAmount =>
          -- A base that the deductions already use up owes no tax with or without the exempt amount.
          if (netSalary : Rat) ≤ (appliedPersonal : Rat) + appliedUnion + appliedEur then
            assess appliedUnion appliedEur disallowedNoPriorCert 0
          else .blocked (.missing [exemptAmountKey])
      | .aboveMaximum => .blocked (.outOfScope scopeIdArt78MinimumWageExemptAmount)
      | .applies exempt => assess appliedUnion appliedEur disallowedNoPriorCert exempt

def evalArt78MonthlyTax (inp : Art78MonthlyTaxFacts) : Verdict Art78MonthlyTaxResult :=
  evalArt78MonthlyTaxWith art78MonthlyKeys (.inputFact "inp_minimum_wage_exempt_amount_lei" []) inp

/-!
## 4. Entrypoint 2 — `evalArt78SpecialPayments` (`Arts. 78(2^1), 78(3), 78(4)` + `Arts. 82(2^1)-(2^2)`)
-/

inductive Art78DutyHolder where
  | salaryIncomePayer
  | roResidentEmployer
  | roResidentThirdPartyPayer
  | taxpayerUnderArt82
deriving DecidableEq, Repr

inductive Art78JudgmentStatus where
  | finalAndIrrevocable
  | finalAndEnforceable
  | firstInstanceEnforceableByLaw
  | nonEnforceablePending
deriving DecidableEq, Repr

inductive Art78SpecialCase where
  | thirdPartyBenefit
      (employerIsRoTaxResident : Bool)
      (thirdPartyIsRoTaxResident : Bool)
      (paidThroughEmployer : Bool)
      (residentEmployerOptInArt82_2s2 : Option Bool)
      (employerQuarterlyCadence : Option Bool)
      (thirdPartyQuarterlyCadence : Option Bool)
      (activityPerformedInRomania : Bool)
      (taxableInRomaniaUnderTitleIVAndTreaty : Option Bool)
      (benefitValueBani : Nat)
      (mandatorySocialAndStateContribBani : Nat)
      (receiptDay : Day)
  | priorPeriodSalaryArrears
      (priorPeriodEndDay : Day)
      (paymentDay : Day)
      (grossArrearsBani : Nat)
      (mandatorySocialAndStateContribBani : Nat)
      (priorMonthsCasDue : Option Bool)
  | courtAwardedSalaryPayment
      (judgmentStatus : Art78JudgmentStatus)
      (judgmentDay : Day)
      (paymentDay : Day)
      (principalSalariesBani : Nat)
      (relatedInterestBani : Nat)
      (inflationIndexationBani : Nat)
      (mandatorySocialAndStateContribBani : Nat)
      (priorMonthsCasDue : Option Bool)
deriving DecidableEq, Repr

inductive Art78SpecialLegalBasis where
  | art78_2s1_a_roEmployerMediated
  | art78_2s1_b_roThirdPartyDirect
  | art82_nonResidentEmployerException
  | art82_2s1_foreignThirdPartyTaxpayer
  | art82_2s2_foreignThirdPartyEmployerOptIn
  | art78_3_priorPeriodArrears
  | art78_4_courtAwardedSalaries
deriving DecidableEq, Repr

structure Art78SpecialPaymentResult where
  legalBasis : Art78SpecialLegalBasis
  dutyHolder : Art78DutyHolder
  withholdingAtSourceRequired : Bool
  declarationRequiredByDutyHolder : Bool
  taxedOutsideMainFunctionAtPaymentDate : Bool
  requiresRectificativeD112ForPriorCas : Bool
  taxableGrossBani : Nat
  taxableBaseBani : Nat
  taxDueBani : Bani
  paymentDueDay : Day
deriving DecidableEq, Repr

def evalThirdPartyBenefitDutyWith
    (optInKey : FactKey)
    (employerIsRoTaxResident thirdPartyIsRoTaxResident paidThroughEmployer : Bool)
    (residentEmployerOptIn : Option Bool) : Verdict (Art78SpecialLegalBasis × Art78DutyHolder) :=
  if !employerIsRoTaxResident then
    -- Art. 78(2^1)(b) explicit exception & Art. 82(2^1): non-RO-resident employer -> Art. 82 taxpayer duty
    .value (.art82_nonResidentEmployerException, .taxpayerUnderArt82)
  else if paidThroughEmployer then
    -- Art. 78(2^1)(a): RO resident employer mediating payment
    .value (.art78_2s1_a_roEmployerMediated, .roResidentEmployer)
  else if thirdPartyIsRoTaxResident then
    -- Art. 78(2^1)(b): RO resident third-party payer paying directly
    .value (.art78_2s1_b_roThirdPartyDirect, .roResidentThirdPartyPayer)
  else
    -- Foreign third-party direct benefit with RO resident employer -> Art. 82(2^1) vs Art. 82(2^2) opt-in
    match residentEmployerOptIn with
    | none => .blocked (.missing [optInKey])
    | some true => .value (.art82_2s2_foreignThirdPartyEmployerOptIn, .roResidentEmployer)
    | some false => .value (.art82_2s1_foreignThirdPartyTaxpayer, .taxpayerUnderArt82)

/-- Shared statutory classification of third-party benefits across `Art. 78(2^1)(a)-(b)` and `Art. 82(2^1)-(2^2)`. -/
def evalThirdPartyBenefitDuty
    (employerIsRoTaxResident thirdPartyIsRoTaxResident paidThroughEmployer : Bool)
    (residentEmployerOptIn : Option Bool) : Verdict (Art78SpecialLegalBasis × Art78DutyHolder) :=
  evalThirdPartyBenefitDutyWith factKeyArt82EmployerOptIn employerIsRoTaxResident thirdPartyIsRoTaxResident
    paidThroughEmployer residentEmployerOptIn

-- Art. 147(3)-(3^1) concerns CAS on salary principal allocated to earlier months.
-- A combined contribution total alone cannot identify CAS.
private def salaryPayment (priorCasKey : FactKey) (basis : Art78SpecialLegalBasis) (payDay : Day) (taxRate : Rate)
    (principal gross contributions : Nat) (priorCas : Option Bool) : Verdict Art78SpecialPaymentResult :=
  Core.Verdict.bind (checkedSalaryBase gross contributions) fun base =>
  if priorCas == some true && (principal == 0 || contributions == 0) then
    .blocked (.conflict clauseIdArt78PriorCas clauseIdArt78PriorCas)
  else if principal > 0 && contributions > 0 && priorCas.isNone then
    .blocked (.missing [priorCasKey])
  else
    let (py, pm) := yearMonthOfDay payDay
    Core.Verdict.bind (due25FollowingMonthVerdict py pm) fun dueDay =>
    .value {
      legalBasis := basis
      dutyHolder := .salaryIncomePayer
      withholdingAtSourceRequired := true
      declarationRequiredByDutyHolder := true
      taxedOutsideMainFunctionAtPaymentDate := true
      requiresRectificativeD112ForPriorCas := priorCas == some true
      taxableGrossBani := gross
      taxableBaseBani := base
      taxDueBani := salaryTaxArt66 taxRate (base : Rat)
      paymentDueDay := dueDay
    }

/-- Public `Ask RoFiscal` entrypoint: third-party benefits (`Art. 78(2^1)` & `Art. 82(2^1)-(2^2)`),
    prior-period salary arrears (`Art. 78(3)`), and court-awarded salaries/interest/inflation (`Art. 78(4)`),
    including outside-main-function taxation at the rate in force on the receipt or payment day and
    `CPF Art. 75 / 155(2)` deadlines. -/
def evalArt78SpecialPayments (inp : Art78SpecialCase) : Verdict Art78SpecialPaymentResult :=
  match inp with
  | .thirdPartyBenefit empRo tpRo paidThrough empOptIn empQuarterly tpQuarterly
      workRo taxable valBani contribBani receiptDay =>
      Core.Verdict.bind (evalSalaryTaxRate receiptDay) fun taxRate =>
      if !workRo || taxable == some false then
        .blocked (.outOfScope scopeIdArt78ForeignBenefitScope)
      else if taxable.isNone then
        .blocked (.missing [factKeyArt78ThirdPartyRoTaxable])
      else
        Core.Verdict.bind (checkedSalaryBase valBani contribBani) fun baseBani =>
        Core.Verdict.bind (evalThirdPartyBenefitDutyWith factKeyArt78ThirdPartyOptIn empRo tpRo paidThrough empOptIn) fun (basis, holder) =>
        let (ry, rm) := yearMonthOfDay receiptDay
        let cadence : Verdict Bool :=
          match holder with
          | .roResidentThirdPartyPayer =>
              match tpQuarterly with
              | none => .blocked (.missing [factKeyArt78ThirdPartyCadence])
              | some quarterly => .value quarterly
          | .roResidentEmployer =>
              match empQuarterly with
              | none => .blocked (.missing [factKeyArt78EmployerCadence])
              | some quarterly => .value quarterly
          | _ => .value false
        Core.Verdict.bind cadence fun useQuarterly =>
        let dueV := if useQuarterly then due25FollowingQuarterVerdict ry rm else due25FollowingMonthVerdict ry rm
        Core.Verdict.bind dueV fun dueDay =>
        let taxDue := salaryTaxArt66 taxRate (baseBani : Rat)
        .value {
          legalBasis := basis
          dutyHolder := holder
          withholdingAtSourceRequired := (holder != .taxpayerUnderArt82)
          declarationRequiredByDutyHolder := true
          taxedOutsideMainFunctionAtPaymentDate := (holder != .roResidentEmployer)
          requiresRectificativeD112ForPriorCas := false
          taxableGrossBani := valBani
          taxableBaseBani := baseBani
          taxDueBani := taxDue
          paymentDueDay := dueDay
        }
  | .priorPeriodSalaryArrears priorEndDay payDay grossBani contribBani priorCas =>
      Core.Verdict.bind (evalSalaryTaxRate payDay) fun taxRate =>
      if priorEndDay ≥ payDay || yearMonthOfDay priorEndDay == yearMonthOfDay payDay then
        .blocked (.conflict clauseIdArt78ArrearsChronology clauseIdArt78ArrearsChronology)
      else
        salaryPayment factKeyArt78ArrearsPriorCas .art78_3_priorPeriodArrears payDay taxRate grossBani grossBani contribBani priorCas
  | .courtAwardedSalaryPayment jStatus jDay payDay principalBani interestBani inflationBani contribBani priorCas =>
      Core.Verdict.bind (evalSalaryTaxRate payDay) fun taxRate =>
      if jStatus == .nonEnforceablePending then
        .blocked (.outOfScope scopeIdArt78NonEnforceableJudgment)
      else if payDay < jDay then
        .blocked (.conflict clauseIdArt78JudgmentChronology clauseIdArt78JudgmentChronology)
      else
        salaryPayment factKeyArt78CourtPriorCas .art78_4_courtAwardedSalaries payDay taxRate principalBani
          (principalBani + interestBani + inflationBani) contribBani priorCas

/-!
## 5. Entrypoint 3 — `evalArt78AnnualTaxAndCertificate` (`Arts. 78(5), 78(6), 81(2)` + `HG 1/2016 IV pct. 17(4),(6)-(7)`)
-/

inductive Art78AnnualTaxObligor where
  | incomePayer
  | taxpayerArt82NoPayerOptIn
deriving DecidableEq, Repr

structure Art78MonthlyLedgerEntry where
  month : Nat
  grossIncomeBani : Nat
  personalDeductionGrantedBani : Nat
  monthlyTaxWithheldBani : Nat
  recalculationIncreaseBani : Nat
  recalculationDecreaseBani : Nat
deriving DecidableEq, Repr

structure Art81CertificateChecklist where
  hasTaxpayerIdentification : Bool
  hasAnnualRealizedIncome : Bool
  hasPersonalDeductionsGranted : Bool
  hasTaxCalculatedAndWithheld : Bool
  payerRefusedBecauseNoStandardForm : Bool
deriving DecidableEq, Repr

inductive Art81CertificateCompliance where
  | unverifiedChecklist
  | compliant
  | missingMandatoryElements
  | unlawfulRefusalNoStandardFormRequired
deriving DecidableEq, Repr

structure Art78AnnualTaxFacts where
  fiscalYear : Nat
  art82WithoutPayerOptIn : Bool
  monthlyEntries : List Art78MonthlyLedgerEntry
  taxpayerRequestedCertificate : Bool
  certificateChecklist : Option Art81CertificateChecklist
deriving DecidableEq, Repr

structure Art78AnnualTaxResult where
  fiscalYear : Nat
  annualTaxObligor : Art78AnnualTaxObligor
  monthsWithIncomeCount : Nat
  annualGrossIncomeBani : Nat
  annualPersonalDeductionsBani : Nat
  annualSalaryTaxTotalBani : Bani
  annualOverwithheldCreditBani : Bani
  maxRedirection3_5PctExactBani : Rat
  payerMustIssueArt81_2Certificate : Bool
  certificateIsStandardizedForm : Bool
  certificateCompliance : Option Art81CertificateCompliance
deriving DecidableEq, Repr

private def monthsValidAndUnique (entries : List Art78MonthlyLedgerEntry) : Bool × Bool :=
  let ms := entries.map (·.month)
  let allValid := ms.all (fun m => 1 ≤ m && m ≤ 12)
  let rec noDup : List Nat → List Nat → Bool
    | [], _ => true
    | m :: rest, seen => if seen.contains m then false else noDup rest (m :: seen)
  (allValid, noDup ms [])

-- This is a per-source ledger of final monthly figures, not a reconstruction of payroll.
-- HG IV pct. 17(7) adjustments can relate to earlier months, so may exceed current tax.
private def validSalaryLedgerEntry (taxRate : Rate) (e : Art78MonthlyLedgerEntry) : Bool :=
  e.personalDeductionGrantedBani ≤ e.grossIncomeBani &&
  (e.monthlyTaxWithheldBani : Int) ≤ salaryTaxArt66 taxRate
    ((e.grossIncomeBani : Rat) - (e.personalDeductionGrantedBani : Rat)) &&
  (e.grossIncomeBani > 0 || (e.recalculationIncreaseBani == 0 && e.recalculationDecreaseBani == 0))

/-- The annual ledger check of `evalArt78AnnualTaxAndCertificate` reads one rate for the fiscal year, the
    one in force on 1 January. Every stored step of the rate starts on a 1 January, so that rate holds
    for each month of the year. A step that starts inside a year makes this fail, and the check then
    needs the rate of each month. -/
theorem salary_tax_rate_steps_start_on_1_january :
    RoFiscal.Parameters.Payroll.salaryIncomeTaxRate.steps.all
      (fun step => (Core.dayToYmd step.first).2 == (1, 1)) = true := by
  decide +kernel

/-- Public `Ask RoFiscal` entrypoint: annual salary tax summation (`Art. 78(5)` & `HG pct. 17(4),(6)-(7)`),
    `Art. 78(6)` 3.5% redirection ceiling cross-reference, and `Art. 81(2)` on-request nonstandardized
    income certificate obligation and mandatory minimum elements check. Each ledger month is bounded by
    the tax at the rate of the fiscal year. -/
def evalArt78AnnualTaxAndCertificate (inp : Art78AnnualTaxFacts) : Verdict Art78AnnualTaxResult :=
  let (allValid, unique) := monthsValidAndUnique inp.monthlyEntries
  Core.Verdict.bind (evalSalaryTaxRate (ymd (inp.fiscalYear : Int) 1 1)) fun taxRate =>
  if !inp.monthlyEntries.all (validSalaryLedgerEntry taxRate) then
    .blocked (.outOfScope scopeIdArt78InvalidLedger)
  else if !allValid then
    .blocked (.outOfScope scopeIdArt78InvalidMonth)
  else if !unique then
    .blocked (.conflict clauseIdArt78DuplicateMonth clauseIdArt78DuplicateMonth)
  else
    let obligor : Art78AnnualTaxObligor :=
      if inp.art82WithoutPayerOptIn then .taxpayerArt82NoPayerOptIn else .incomePayer
    let annualGross : Nat :=
      inp.monthlyEntries.foldl (fun acc e => acc + e.grossIncomeBani) 0
    let annualPersonal : Nat :=
      inp.monthlyEntries.foldl (fun acc e => acc + e.personalDeductionGrantedBani) 0
    let rawAnnualTax : Int :=
      inp.monthlyEntries.foldl
        (fun acc e =>
          acc + (e.monthlyTaxWithheldBani : Int) + (e.recalculationIncreaseBani : Int) -
          (e.recalculationDecreaseBani : Int)) 0
    let annualTaxNonNeg : Bani := max 0 rawAnnualTax
    let maxRedir : Rat := (annualTaxNonNeg : Rat) * RoFiscal.Articles.PitSscResidual.evalNgoRedirectionMaxRate.toRat
    let mustIssue := obligor == .incomePayer && annualGross > 0 && inp.taxpayerRequestedCertificate
    let complianceOpt : Option Art81CertificateCompliance :=
      if !mustIssue then none
      else
        match inp.certificateChecklist with
        | none => some .unverifiedChecklist
        | some chk =>
            if chk.payerRefusedBecauseNoStandardForm then
              some .unlawfulRefusalNoStandardFormRequired
            else if chk.hasTaxpayerIdentification &&
                    chk.hasAnnualRealizedIncome &&
                    chk.hasPersonalDeductionsGranted &&
                    chk.hasTaxCalculatedAndWithheld then
              some .compliant
            else
              some .missingMandatoryElements
    .value {
      fiscalYear := inp.fiscalYear
      annualTaxObligor := obligor
      monthsWithIncomeCount := inp.monthlyEntries.countP (·.grossIncomeBani > 0)
      annualGrossIncomeBani := annualGross
      annualPersonalDeductionsBani := annualPersonal
      annualSalaryTaxTotalBani := annualTaxNonNeg
      annualOverwithheldCreditBani := max 0 (-rawAnnualTax)
      maxRedirection3_5PctExactBani := maxRedir
      payerMustIssueArt81_2Certificate := mustIssue
      certificateIsStandardizedForm := false
      certificateCompliance := complianceOpt
    }

/-!
## 6. Entrypoint 4 — `evalArt80PaymentAndD112Cadence` (`Arts. 80(1)-(4), 81(1)-(1^1), 147(4)-(11),(17)` + `HG 1/2016 IV pct. 16-17`)
-/

inductive Art80RevenueMeasurement where
  | noPriorFinancialStatements
  | fromFinancialStatementsRon (totalRevenueBani : Nat) (bnrEurRon4 : Option Nat)
  | fromFinancialStatementsEurCents (totalRevenueEurCents : Nat)
deriving DecidableEq, Repr

inductive Art80PriorHeadcountSource where
  | priorYearD112MonthlyCounts (monthlyEmployeeCounts : List Nat)
  | existingEmployerZeroEmployeesPriorYear
  | newlyFoundedInCurrentYear
      (declaredEstimateAtFiscalReg : Option Bool)
      (estimatedAvgUnder3 : Bool)
      (estimatedRevUpTo100kEur : Bool)
deriving DecidableEq, Repr

inductive Art80EmployerCategory where
  | publicInstitution
  | associationFoundationOrNonProfit
  | profitTaxLegalPerson (revenue : Art80RevenueMeasurement) (headcount : Art80PriorHeadcountSource)
  | microEnterpriseLegalPerson (headcount : Art80PriorHeadcountSource)
  | pfaIndividualEnterpriseLiberalProfOrNaturalEmployer (hasEmployeesUnderEmploymentContract : Bool)
  | otherDomesticPayer
deriving DecidableEq, Repr

inductive Art81DetachmentFilerStatus where
  | notDetached
  | detachedPaidByOriginalEmployer
  | detachedPaidByHostEntity
  | workPerformedAbroadPaidByRoEmployer
deriving DecidableEq, Repr

inductive Art80WithholdingCompliance where
  | compliantWithheldAtLastPayment
  | breachNotWithheldAtPayment
  | unverifiedPaymentWithholding
deriving DecidableEq, Repr

inductive Art81D112FilerEntity where
  | employerOrIncomePayer
  | hostEntityPayingDetachedEmployee
  | noD112SalaryEmployerObligation
deriving DecidableEq, Repr

structure Art80CadenceFacts where
  referenceYear : Nat
  referenceMonth : Nat
  employerCategory : Art80EmployerCategory
  optedMonthlyByJan31Art147_8 : Bool
  midQuarterMedicalLeaveOrInsuranceCessation : Bool
  earlierQuarterReturnsFiled : Option Nat := none
  detachmentStatus : Art81DetachmentFilerStatus
  taxWithheldAtLastPayment : Option Bool
deriving DecidableEq, Repr

structure Art80CadenceResult where
  cadence : Option RoFiscal.Calculations.Payslip.PayrollFilingCadence
  filingCadence : Option RoFiscal.Calculations.Payslip.PayrollFilingCadence
  exactAvgEmployeesPriorYear : Option Rat
  avgEmployeesStrictlyUnderThree : Option Bool
  revenueWithin100kEurCap : Option Bool
  taxPaymentDueDay : Option Day
  d112FilingDueDay : Option Day
  d112ReturnsDueAtThisDeadline : Nat
  remainingQuarterD112DueDay : Option Day
  d112FilerEntity : Art81D112FilerEntity
  d112MustReportForeignActivity : Bool
  d112GovernedByArt147_17JointOrder : Bool
  withholdingAtPaymentCompliance : Art80WithholdingCompliance
deriving DecidableEq, Repr

/-- Exact `Art. 147(6)` test: arithmetic mean of prior-year monthly D112 employee counts is strictly `< 3`. -/
def avgEmployeesUnderThree (counts : List Nat) : Bool :=
  counts.foldl (· + ·) 0 < 3 * counts.length

/-- Exact `Art. 147(6)` rational arithmetic mean (`sum / count`). -/
def avgEmployeesExactRat (counts : List Nat) : Rat :=
  if counts.isEmpty then 0
  else ((counts.foldl (· + ·) 0 : Nat) : Rat) / (counts.length : Rat)

private def evalArt80RevenueWithin100k : Art80RevenueMeasurement → Verdict Bool
  | .noPriorFinancialStatements => .blocked (.outOfScope scopeIdArt80RevenueSource)
  | .fromFinancialStatementsEurCents eurCents =>
      .value (eurCents ≤ 10000000)
  | .fromFinancialStatementsRon revBani rateOpt =>
      match rateOpt with
      | some 0 => .blocked (.outOfScope scopeIdArt80InvalidBnrRate)
      | none => if revBani == 0 then .value true else .blocked (.missing [factKeyArt80BnrEurRonRate])
      | some rate4 =>
          -- 100,000 EUR * (rate4 / 10,000 RON/EUR) * 100 bani/RON = 1,000 * rate4 bani
          .value (revBani ≤ 1000 * rate4)

private def evalArt80Headcount (newEntKey : FactKey) (needsRevCheck : Bool) (revOkOpt : Option Bool) :
    Art80PriorHeadcountSource → Verdict (Bool × Option Rat × Option Bool × Option Bool)
  | .priorYearD112MonthlyCounts counts =>
      if counts.isEmpty || counts.length > 12 then
        .blocked (.outOfScope scopeIdArt80InvalidPriorD112)
      else
        let avgRat := avgEmployeesExactRat counts
        let under3 := avgEmployeesUnderThree counts
        let revPass := if needsRevCheck then revOkOpt.getD false else true
        .value (under3 && revPass, some avgRat, some under3, revOkOpt)
  | .existingEmployerZeroEmployeesPriorYear =>
      let revPass := if needsRevCheck then revOkOpt.getD false else true
      .value (revPass, some 0, some true, revOkOpt)
  | .newlyFoundedInCurrentYear declOpt estUnder3 estRevOk =>
      match declOpt with
      | none => .blocked (.missing [newEntKey])
      | some false =>
          .value (false, none, some estUnder3, if needsRevCheck then some estRevOk else none)
      | some true =>
          let revPass := if needsRevCheck then estRevOk else true
          .value (estUnder3 && revPass, none, some estUnder3, if needsRevCheck then some estRevOk else none)

/-- Public `Ask RoFiscal` entrypoint: salary tax payment deadline (`Art. 80(1)-(4)`), exact `Art. 147(6)-(7)`
    fractional average headcount and revenue ceiling, `Art. 147(8),(10),(11)` opt-in / new-entity /
    mid-quarter rules, `Art. 81(1)-(1^1)` D112 filing responsibility & `CPF Art. 75 / 155(2)` deadlines. -/
def evalArt80PaymentAndD112Cadence (inp : Art80CadenceFacts) : Verdict Art80CadenceResult :=
  if inp.referenceMonth < 1 || inp.referenceMonth > 12 then
    .blocked (.outOfScope scopeIdArt78InvalidMonth)
  else
    let whCompliance : Art80WithholdingCompliance :=
      match inp.taxWithheldAtLastPayment with
      | some true => .compliantWithheldAtLastPayment
      | some false => .breachNotWithheldAtPayment
      | none => .unverifiedPaymentWithholding
    let filerEntity : Art81D112FilerEntity :=
      match inp.detachmentStatus with
      | .detachedPaidByHostEntity => .hostEntityPayingDetachedEmployee
      | .notDetached | .detachedPaidByOriginalEmployer | .workPerformedAbroadPaidByRoEmployer =>
          .employerOrIncomePayer
    let reportForeign : Bool := (inp.detachmentStatus == .workPerformedAbroadPaidByRoEmployer)
    match inp.employerCategory with
    | .pfaIndividualEnterpriseLiberalProfOrNaturalEmployer false =>
        .value {
          cadence := none
          filingCadence := none
          exactAvgEmployeesPriorYear := none
          avgEmployeesStrictlyUnderThree := none
          revenueWithin100kEurCap := none
          taxPaymentDueDay := none
          d112FilingDueDay := none
          d112ReturnsDueAtThisDeadline := 0
          remainingQuarterD112DueDay := none
          d112FilerEntity := .noD112SalaryEmployerObligation
          d112MustReportForeignActivity := false
          d112GovernedByArt147_17JointOrder := false
          withholdingAtPaymentCompliance := whCompliance
        }
    | cat =>
        let qualVerdict : Verdict (Bool × Option Rat × Option Bool × Option Bool) :=
          match cat with
          | .publicInstitution =>
              -- Art. 80(4): public institutions strictly follow Art. 80(1) monthly cadence
              .value (false, none, none, none)
          | .otherDomesticPayer =>
              .value (false, none, none, none)
          | .associationFoundationOrNonProfit =>
              .value (true, none, none, none)
          | .pfaIndividualEnterpriseLiberalProfOrNaturalEmployer true =>
              .value (true, none, none, none)
          | .profitTaxLegalPerson rev hc =>
              match hc with
              | .newlyFoundedInCurrentYear .. =>
                  match rev with
                  | .noPriorFinancialStatements => evalArt80Headcount factKeyArt80ProfitNewEntityEst true none hc
                  | .fromFinancialStatementsRon _ (some 0) => .blocked (.outOfScope scopeIdArt80InvalidBnrRate)
                  | _ => .blocked (.outOfScope scopeIdArt80RevenueSource)
              | _ =>
                  Core.Verdict.bind (evalArt80RevenueWithin100k rev) fun revOk =>
                    evalArt80Headcount factKeyArt80ProfitNewEntityEst true (some revOk) hc
          | .microEnterpriseLegalPerson hc =>
              evalArt80Headcount factKeyArt80MicroNewEntityEst false none hc
          | .pfaIndividualEnterpriseLiberalProfOrNaturalEmployer false =>
              .value (false, none, none, none)
        Core.Verdict.bind qualVerdict fun (qualifiesQuarterly, avgRatOpt, under3Opt, revOkOpt) =>
        -- The Art. 147(8) election concerns filing. Art. 80(2) governs payment.
        let quarterlyFiling := qualifiesQuarterly && !inp.optedMonthlyByJan31Art147_8
        let posInQuarter := (inp.referenceMonth - 1) % 3 + 1
        let filed := inp.earlierQuarterReturnsFiled.getD 0
        if quarterlyFiling && posInQuarter > 1 && inp.earlierQuarterReturnsFiled.isNone then
          .blocked (.missing [factKeyArt80PriorReturns])
        else if quarterlyFiling && filed ≥ posInQuarter then
          .blocked (.outOfScope scopeIdArt80PriorReturns)
        else
          let monthly := due25FollowingMonthVerdict inp.referenceYear inp.referenceMonth
          let quarterly := due25FollowingQuarterVerdict inp.referenceYear inp.referenceMonth
          let early := quarterlyFiling && inp.midQuarterMedicalLeaveOrInsuranceCessation && posInQuarter < 3
          Core.Verdict.bind (if qualifiesQuarterly then quarterly else monthly) fun payment =>
          Core.Verdict.bind (if quarterlyFiling && !early then quarterly else monthly) fun filing =>
          .value {
            cadence := some (if qualifiesQuarterly then .quarterly else .monthly)
            filingCadence := some (if quarterlyFiling then .quarterly else .monthly)
            exactAvgEmployeesPriorYear := avgRatOpt
            avgEmployeesStrictlyUnderThree := under3Opt
            revenueWithin100kEurCap := revOkOpt
            taxPaymentDueDay := some payment
            d112FilingDueDay := some filing
            d112ReturnsDueAtThisDeadline :=
              if quarterlyFiling then (if early then posInQuarter else 3) - filed else 1
            remainingQuarterD112DueDay := if early then some payment else none
            d112FilerEntity := filerEntity
            d112MustReportForeignActivity := reportForeign
            d112GovernedByArt147_17JointOrder := true
            withholdingAtPaymentCompliance := whCompliance
          }

/-!
## 7. Entrypoint 5 — `evalArt82ForeignAndMissionSalary` (`Arts. 82(1), (2), (2^1), (2^2), (3), (4)` + `HG 1/2016 IV pct. 18(1)`)
-/

inductive Art82EmployerInstitutionKind where
  | foreignEmployerWithoutAuthorizedRoRep
  | diplomaticMissionOrConsularPostAccreditedInRo
  | internationalBodyRepAuthorizedInRo
  | foreignCompanyOrEconOrgRepAuthorizedInRo
  | roResidentEmployerWithForeignThirdPartyBenefit
deriving DecidableEq, Repr

def Art82EmployerInstitutionKind.qualifiesForArt82_4OptIn : Art82EmployerInstitutionKind → Bool
  | .diplomaticMissionOrConsularPostAccreditedInRo => true
  | .internationalBodyRepAuthorizedInRo => true
  | .foreignCompanyOrEconOrgRepAuthorizedInRo => true
  | .foreignEmployerWithoutAuthorizedRoRep => false
  | .roResidentEmployerWithForeignThirdPartyBenefit => false

-- Omit the bundle only when there are no other deductions or same-month transfer.
structure Art82DeductionEvidence where
  empArt78Deductions : RoFiscal.Calculations.Payslip.EmployeeArt78Facts := {}
  unionDuesPaidDirectlyByEmployee : Bool := false
  unionDuesDocProvided : Option Bool := none
  bnrEurRon4 : Option Nat := none
  changedEmployerMidYear : Bool := false
  sameMonthTransferSecondEmployer : Bool := false
  priorEmployerDeductionCertProvided : Option Bool := none
deriving DecidableEq, Repr

structure Art82RetroMonthEntry where
  year : Nat
  month : Nat
  grossMonthlyBani : Nat
  mandatoryRoSocialContribBani : Nat
  mandatoryIntlSocialContribBani : Nat
  individualStateBudgetContribBani : Nat
  isMainFunction : Bool
  personalDeductionGrantedBani : Nat
  taxAlreadyDeclaredPaidBani : Nat
  deductions : Option Art82DeductionEvidence := none
  /-- As `Art78MonthlyTaxFacts.minimumWageExemptAmountExactBani`. -/
  minimumWageExemptAmountExactBani : Option Rat := none
deriving DecidableEq, Repr

inductive Art82ScenarioMode where
  | monthlySalaryOrMission
      (incomeYear : Nat)
      (incomeMonth : Nat)
      (grossMonthlyBani : Nat)
      (mandatoryRoSocialContribBani : Nat)
      (mandatoryIntlSocialContribBani : Nat)
      (individualStateBudgetContribBani : Nat)
      (isMainFunction : Bool)
      (personalDeductionGrantedBani : Nat)
      (deductions : Option Art82DeductionEvidence)
      (minimumWageExemptAmountExactBani : Option Rat)
  | foreignThirdPartyBenefit
      (incomeYear : Nat)
      (incomeMonth : Nat)
      (benefitValueBani : Nat)
      (mandatorySocialAndStateContribBani : Nat)
      (paidThroughRoEmployer : Bool)
      (residentEmployerOptIn : Option Bool)
      (residentEmployerQuarterlyCadence : Option Bool)
  | treatyStayOverrun
      (treatyThresholdDays : Nat)
      (stayDaysInReferencePeriod : Nat)
      (thresholdExceededDay : Option Day)
      (retrospectiveMonths : List Art82RetroMonthEntry)
deriving DecidableEq, Repr

structure Art82ForeignSalaryFacts where
  activityPerformedInRomania : Bool
  salaryPaidFromAbroad : Bool
  isRomanianNaturalPerson : Bool
  taxableInRomaniaUnderTitleIVAndTreaty : Option Bool
  employerInstitution : Art82EmployerInstitutionKind
  institutionOptInFormulated : Bool
  institutionOptInCommunicatedToAnaf : Option Bool
  scenario : Art82ScenarioMode
deriving DecidableEq, Repr

inductive Art82ScopeStatus where
  | withinArt82ForeignSalaryWorkInRo
  | withinArt82RomanianMissionEmployee
  | withinArt82ForeignThirdPartyBenefit
  | outsideArt82EmployerMediatedArt78
  | outsideArt82NotTaxableInRo
  | outsideArt82Scope
deriving DecidableEq, Repr

inductive Art82LiableParty where
  | taxpayerSelfAssessment
  | payerWithholdingOptIn
  | taxpayerTreatyReconciliation
  | taxpayerDirectForeignBenefit
  | noneOutsideScope
deriving DecidableEq, Repr

structure Art82ForeignSalaryResult where
  scopeOutcome : Art82ScopeStatus
  inArt82Scope : Bool
  institutionalOptInEffectiveArt82_4 : Bool
  art82_2TaxpayerDutySuspended : Bool
  hostNotificationExemptByArt82_4 : Bool
  liableParty : Art82LiableParty
  treatyOverrunOccurred : Option Bool
  coversWholeActivityPeriod : Bool
  taxableBaseBani : Option Rat
  taxDueBani : Option Bani
  excessTaxPaidBani : Option Bani
  dueDay : Option Day
deriving DecidableEq, Repr

private def retroMonthsValidAndUnique (ms : List Art82RetroMonthEntry) : Bool × Bool :=
  let allValid := ms.all (fun e => 1 ≤ e.month && e.month ≤ 12)
  let rec noDup : List (Nat × Nat) → List (Nat × Nat) → Bool
    | [], _ => true
    | k :: rest, seen => if seen.contains k then false else noDup rest (k :: seen)
  (allValid, noDup (ms.map fun e => (e.year, e.month)) [])

-- Art. 82(2) imports the full Art. 78 formula, including documentary and annual cap gates.
private def art82MonthlyTax (keys : RoFiscal.Calculations.Payslip.EmployeeArt78FactKeys) (exemptAmountKey : FactKey)
    (e : Art82RetroMonthEntry) : Verdict Art78MonthlyTaxResult :=
  let d := e.deductions.getD {}
  evalArt78MonthlyTaxWith keys exemptAmountKey {
    incomeYear := e.year
    incomeMonth := e.month
    payerRegime := .foreignEmployerWorkInRo
    placeOfRealization :=
      if !e.isMainFunction then .secondaryOrOtherPlace
      else if d.sameMonthTransferSecondEmployer then .mainFunctionSameMonthTransferSecondEmployer
      else .mainFunctionDeclaredHere
    grossMonthlyBani := e.grossMonthlyBani
    mandatoryRoSocialContribBani := e.mandatoryRoSocialContribBani
    mandatoryIntlSocialContribBani := e.mandatoryIntlSocialContribBani
    individualStateBudgetContribBani := e.individualStateBudgetContribBani
    personalDeductionGrantedBani := e.personalDeductionGrantedBani
    unionDuesPaidDirectlyByEmployee := d.unionDuesPaidDirectlyByEmployee
    unionDuesDocProvided := d.unionDuesDocProvided
    bnrEurRon4 := d.bnrEurRon4
    empArt78Deductions := d.empArt78Deductions
    changedEmployerMidYear := d.changedEmployerMidYear
    priorEmployerDeductionCertProvided := d.priorEmployerDeductionCertProvided
    intermediateTaxAlreadyWithheldBani := 0
    minimumWageExemptAmountExactBani := e.minimumWageExemptAmountExactBani
  }

private def retroPeriodBalance (months : List Art82RetroMonthEntry) : Verdict (Rat × Bani) :=
  months.zipIdx.foldl (fun acc (e, idx) =>
    Core.Verdict.bind acc fun (base, balance) =>
    Core.Verdict.bind (art82MonthlyTax (art82RetroKeys idx) (.inputFact
      "inp_scenario_treaty_stay_overrun_retrospective_months_minimum_wage_exempt_amount_lei" [idx]) e) fun r =>
    .value (base + r.taxableBaseExactBani,
      balance + r.monthlyTaxDueBani - (e.taxAlreadyDeclaredPaidBani : Int))) (.value (0, 0))

private def outsideArt82 (reason : Art82ScopeStatus) : Verdict Art82ForeignSalaryResult :=
  .value {
    scopeOutcome := reason
    inArt82Scope := false
    institutionalOptInEffectiveArt82_4 := false
    art82_2TaxpayerDutySuspended := false
    hostNotificationExemptByArt82_4 := false
    liableParty := .noneOutsideScope
    treatyOverrunOccurred := none
    coversWholeActivityPeriod := false
    taxableBaseBani := none
    taxDueBani := none
    excessTaxPaidBani := none
    dueDay := none
  }

private def institutionalElection (optInKey : FactKey) (kind : Art82EmployerInstitutionKind)
    (formulated : Bool) (communicated : Option Bool) : Verdict Bool :=
  if kind.qualifiesForArt82_4OptIn && formulated then
    match communicated with
    | none => .blocked (.missing [optInKey])
    | some comm => .value comm
  else .value false

/-- Art. 82(4) suspends the monthly duty in (2). The distinct obligations in (2^1)
    and (3) retain their own obligors. Payments made under an election enter the
    whole-period reconciliation as prior payments. -/
def evalArt82ForeignAndMissionSalary (inp : Art82ForeignSalaryFacts) : Verdict Art82ForeignSalaryResult :=
  let mission := inp.isRomanianNaturalPerson &&
    inp.employerInstitution == .diplomaticMissionOrConsularPostAccreditedInRo
  let benefit := match inp.scenario with
    | .foreignThirdPartyBenefit .. => true
    | _ => false
  if !inp.activityPerformedInRomania || !(benefit || mission || inp.salaryPaidFromAbroad) then
    outsideArt82 .outsideArt82Scope
  else
    match inp.taxableInRomaniaUnderTitleIVAndTreaty with
    | none => .blocked (.missing [factKeyArt82RoTaxability])
    | some false => outsideArt82 .outsideArt82NotTaxableInRo
    | some true =>
        Core.Verdict.bind (institutionalElection factKeyArt82OptInCommunicated inp.employerInstitution inp.institutionOptInFormulated
          inp.institutionOptInCommunicatedToAnaf) fun elected =>
        let salary : Art82ForeignSalaryResult := {
          scopeOutcome := if mission then .withinArt82RomanianMissionEmployee else .withinArt82ForeignSalaryWorkInRo
          inArt82Scope := true
          institutionalOptInEffectiveArt82_4 := elected
          art82_2TaxpayerDutySuspended := elected
          hostNotificationExemptByArt82_4 := elected
          liableParty := if elected then .payerWithholdingOptIn else .taxpayerSelfAssessment
          treatyOverrunOccurred := none
          coversWholeActivityPeriod := false
          taxableBaseBani := none
          taxDueBani := none
          excessTaxPaidBani := none
          dueDay := none
        }
        match inp.scenario with
        | .foreignThirdPartyBenefit y m valBani contribBani paidThrough empOptIn quarterly =>
            let empIsRo := inp.employerInstitution == .roResidentEmployerWithForeignThirdPartyBenefit
            if !empIsRo && (paidThrough || empOptIn == some true) then
              .blocked (.conflict clauseIdArt82EmployerResidence clauseIdArt82EmployerResidence)
            else if paidThrough then
              outsideArt82 .outsideArt82EmployerMediatedArt78
            else if m < 1 || m > 12 then
              .blocked (.outOfScope scopeIdArt78InvalidMonth)
            else
              Core.Verdict.bind (evalSalaryTaxRate (ymd (y : Int) m 1)) fun taxRate =>
              Core.Verdict.bind (checkedSalaryBase valBani contribBani) fun base =>
              Core.Verdict.bind (evalThirdPartyBenefitDuty empIsRo false false empOptIn) fun (_, holder) =>
              let employerPays := holder == .roResidentEmployer
              if employerPays && quarterly.isNone then .blocked (.missing [factKeyArt82PayerCadence])
              else
                let due := if employerPays && quarterly == some true then due25FollowingQuarterVerdict y m
                           else due25FollowingMonthVerdict y m
                Core.Verdict.bind due fun dueDay =>
                .value { salary with
                  scopeOutcome := .withinArt82ForeignThirdPartyBenefit
                  liableParty := if employerPays then .payerWithholdingOptIn
                                 else if elected then .taxpayerDirectForeignBenefit
                                 else .taxpayerSelfAssessment
                  taxableBaseBani := some (base : Rat)
                  taxDueBani := some (salaryTaxArt66 taxRate (base : Rat))
                  dueDay := some dueDay }
        | .monthlySalaryOrMission y m gross ro intl state isMain personal deductions exempt =>
            Core.Verdict.bind (art82MonthlyTax art82MonthlyKeys (.inputFact
              "inp_scenario_monthly_salary_or_mission_minimum_wage_exempt_amount_lei" [])
              ⟨y, m, gross, ro, intl, state, isMain, personal, 0, deductions, exempt⟩) fun r =>
            Core.Verdict.bind (due25FollowingMonthVerdict y m) fun dueDay =>
            .value { salary with
              taxableBaseBani := some r.taxableBaseExactBani
              taxDueBani := some r.monthlyTaxDueBani
              dueDay := some dueDay }
        | .treatyStayOverrun threshDays stayDays exDayOpt retroMonths =>
            if threshDays == 0 then
              .blocked (.outOfScope scopeIdArt82InvalidThreshold)
            else if stayDays ≤ threshDays then
              .value { salary with treatyOverrunOccurred := some false }
            else
              match exDayOpt with
              | none => .blocked (.missing [factKeyArt82TreatyExceedDay])
              | some exDay =>
                  let (validM, uniqueM) := retroMonthsValidAndUnique retroMonths
                  let (ey, em) := yearMonthOfDay exDay
                  let anyAfterOverrun :=
                    retroMonths.any (fun e => e.year > ey || (e.year == ey && e.month > em))
                  if !validM then
                    .blocked (.outOfScope scopeIdArt78InvalidMonth)
                  else if !uniqueM then
                    .blocked (.conflict clauseIdArt82RetroMonthDuplicate clauseIdArt82RetroMonthDuplicate)
                  else if anyAfterOverrun then
                    .blocked (.conflict clauseIdArt82RetroAfterOverrun clauseIdArt82RetroAfterOverrun)
                  else
                    Core.Verdict.bind (due25FollowingMonthVerdict ey em) fun dueDay =>
                    let overrun := { salary with
                      liableParty := .taxpayerTreatyReconciliation
                      treatyOverrunOccurred := some true
                      dueDay := some dueDay }
                    if retroMonths.isEmpty then .value overrun
                    else
                      Core.Verdict.bind (retroPeriodBalance retroMonths) fun (base, balance) =>
                      .value { overrun with
                        coversWholeActivityPeriod := true
                        taxableBaseBani := some base
                        taxDueBani := some (max 0 balance)
                        excessTaxPaidBani := some (max 0 (-balance)) }

/-!
## 8. Entrypoint 6 — `evalArt82HostNotification` (`Art. 82(1), (4), (5)` + `HG 1/2016 IV pct. 18(1)` + `CPF Art. 75`)
-/

inductive Art82HostEventKind where
  | commencementOfActivity
  | cessationOfActivity (originalCommencementDay : Option Day)
deriving DecidableEq, Repr

structure Art82HostNotificationFacts where
  activityPerformedInRomania : Bool
  salaryPaidFromAbroad : Bool
  isRomanianNaturalPerson : Bool
  hostInstitutionKind : Art82EmployerInstitutionKind
  taxableInRomaniaUnderTitleIVAndTreaty : Option Bool
  hostFulfillsArt82_4WithholdingOptIn : Bool
  hostOptInCommunicatedToAnaf : Option Bool
  eventKind : Art82HostEventKind
  eventDay : Day
deriving DecidableEq, Repr

inductive Art82HostNotificationStatus where
  | requiredWithin30ClearDays
  | exemptHostFulfillsArt82_4OptIn
  | notRequiredOutsideArt82_1Scope
deriving DecidableEq, Repr

structure Art82HostNotificationResult where
  status : Art82HostNotificationStatus
  notificationRequired : Bool
  exemptUnderArt82_4OptIn : Bool
  notificationDueDay : Option Day
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint: host-entity 30-day commencement/cessation informative
    declaration (`Art. 82(5)`, `HG 1/2016 IV pct. 18(1)`), `Art. 82(4)` opt-in exemption, and
    `CPF Art. 75` + `CPC Art. 181(1) pct. 2` & `(2)` 30-clear-day deadline. -/
def evalArt82HostNotification (inp : Art82HostNotificationFacts) : Verdict Art82HostNotificationResult :=
  let chronBad : Bool :=
    match inp.eventKind with
    | .commencementOfActivity => false
    | .cessationOfActivity none => false
    | .cessationOfActivity (some startDay) => inp.eventDay < startDay
  if chronBad then
    .blocked (.conflict clauseIdArt82HostChronology clauseIdArt82HostChronology)
  else
    let mission := inp.isRomanianNaturalPerson &&
      inp.hostInstitutionKind == .diplomaticMissionOrConsularPostAccreditedInRo
    if !inp.activityPerformedInRomania || !(mission || inp.salaryPaidFromAbroad) then
      .value {
        status := .notRequiredOutsideArt82_1Scope
        notificationRequired := false
        exemptUnderArt82_4OptIn := false
        notificationDueDay := none
      }
    else
      -- HG IV pct. 18(1) separates the host's information duty from monthly taxation.
      -- Taxability is relevant to the Art. 82(4) exemption only.
      let exemption :=
        if inp.hostInstitutionKind.qualifiesForArt82_4OptIn && inp.hostFulfillsArt82_4WithholdingOptIn then
          match inp.taxableInRomaniaUnderTitleIVAndTreaty with
          | none => .blocked (.missing [factKeyArt82RoTaxability])
          | some false => .value false
          | some true => institutionalElection factKeyArt82HostOptInComm inp.hostInstitutionKind true inp.hostOptInCommunicatedToAnaf
        else .value false
      Core.Verdict.bind exemption fun exempt =>
      if exempt then
        .value {
          status := .exemptHostFulfillsArt82_4OptIn
          notificationRequired := false
          exemptUnderArt82_4OptIn := true
          notificationDueDay := none
        }
      else
        Core.Verdict.bind (due30ClearDaysVerdict inp.eventDay) fun dueDay =>
        .value {
          status := .requiredWithin30ClearDays
          notificationRequired := true
          exemptUnderArt82_4OptIn := false
          notificationDueDay := some dueDay
        }

/-!
## 9. Universal Algebraic & Statutory Invariants
-/

/-- All salary paths reject excess contributions before natural-number subtraction. -/
theorem art78_excess_contributions_blocked (gross contributions : Nat) (h : gross < contributions) :
    checkedSalaryBase gross contributions = .blocked (.outOfScope scopeIdArt78ExcessContributions) := by
  simp [checkedSalaryBase, h]

/-- Universal conservation of intermediate-payment tax withholding (`HG 1/2016 IV pct. 16(3)`):
    for any monthly tax due and intermediate tax already withheld,
    `monthlyTaxDue + overwithheldRefundable = intermediateWithheld + taxToWithholdAtFinalPay`. -/
theorem art78_intermediate_withholding_conservation (taxDue inter : Bani) :
    taxDue + max 0 (inter - taxDue) = inter + max 0 (taxDue - inter) := by
  dsimp [Bani] at *
  omega

/-- Universal secondary-function rule (`Art. 78(2)(b)`): outside `functia de baza`, personal deduction,
    union dues, and EUR-capped deductions are always zero, and the rule never blocks on main-function evidence.
    The income month must be one the stored tax rate covers. -/
theorem art78_secondary_ignores_main_deductions
    (inp : Art78MonthlyTaxFacts)
    (hMonth : 1 ≤ inp.incomeMonth ∧ inp.incomeMonth ≤ 12)
    (hCovered : RoFiscal.Calculations.Payslip.dayCoverageStart ≤ ymd (inp.incomeYear : Int) inp.incomeMonth 1)
    (hContrib : inp.mandatoryRoSocialContribBani + inp.mandatoryIntlSocialContribBani +
        inp.individualStateBudgetContribBani ≤ inp.grossMonthlyBani)
    (hSec : inp.placeOfRealization = .secondaryOrOtherPlace) :
    ∃ r, evalArt78MonthlyTax inp = .value r ∧
      r.isMainFunctionFormula = false ∧
      r.appliedPersonalDeductionBani = 0 ∧
      r.appliedUnionDuesExactBani = 0 ∧
      r.appliedEurCappedDeductionsExactBani = 0 := by
  unfold evalArt78MonthlyTax evalArt78MonthlyTaxWith
  have hm1 : ¬(inp.incomeMonth < 1) := by omega
  have hm2 : ¬(inp.incomeMonth > 12) := by omega
  have hy : ¬(ymd (inp.incomeYear : Int) inp.incomeMonth 1 < RoFiscal.Calculations.Payslip.dayCoverageStart) := Int.not_lt.mpr hCovered
  simp [hm1, hm2, evalSalaryTaxRate_eq, hy, hSec, checkedSalaryBase, Nat.not_lt_of_ge hContrib,
    Core.Verdict.bind]

/-- Before the first stored step of the salary tax rate (`2025-01-01`) the Art. 78 rules compute no tax.
    Each answers `beforeCoverage` with that day: for a valid income month, for a fiscal year, and for a
    receipt or payment day, whatever the other facts are. -/
theorem art78_before_coverage :
    (∀ inp : Art78MonthlyTaxFacts, 1 ≤ inp.incomeMonth → inp.incomeMonth ≤ 12 →
      ymd (inp.incomeYear : Int) inp.incomeMonth 1 < RoFiscal.Calculations.Payslip.dayCoverageStart →
      evalArt78MonthlyTax inp = .blocked (.beforeCoverage RoFiscal.Calculations.Payslip.dayCoverageStart)) ∧
    (∀ inp : Art78AnnualTaxFacts, ymd (inp.fiscalYear : Int) 1 1 < RoFiscal.Calculations.Payslip.dayCoverageStart →
      evalArt78AnnualTaxAndCertificate inp = .blocked (.beforeCoverage RoFiscal.Calculations.Payslip.dayCoverageStart)) ∧
    (∀ (empRo tpRo paidThrough : Bool) (empOptIn empQuarterly tpQuarterly : Option Bool) (workRo : Bool)
        (taxable : Option Bool) (value contributions : Nat) (receiptDay : Day), receiptDay < RoFiscal.Calculations.Payslip.dayCoverageStart →
      evalArt78SpecialPayments (.thirdPartyBenefit empRo tpRo paidThrough empOptIn empQuarterly tpQuarterly
        workRo taxable value contributions receiptDay) = .blocked (.beforeCoverage RoFiscal.Calculations.Payslip.dayCoverageStart)) ∧
    (∀ (priorEndDay payDay : Day) (gross contributions : Nat) (priorCas : Option Bool), payDay < RoFiscal.Calculations.Payslip.dayCoverageStart →
      evalArt78SpecialPayments (.priorPeriodSalaryArrears priorEndDay payDay gross contributions priorCas) =
        .blocked (.beforeCoverage RoFiscal.Calculations.Payslip.dayCoverageStart)) ∧
    (∀ (status : Art78JudgmentStatus) (judgmentDay payDay : Day) (principal interest inflation contributions : Nat)
        (priorCas : Option Bool), payDay < RoFiscal.Calculations.Payslip.dayCoverageStart →
      evalArt78SpecialPayments (.courtAwardedSalaryPayment status judgmentDay payDay principal interest
        inflation contributions priorCas) = .blocked (.beforeCoverage RoFiscal.Calculations.Payslip.dayCoverageStart)) := by
  refine ⟨fun inp hm1 hm2 hbefore => ?_, fun inp hbefore => ?_, ?_, ?_, ?_⟩
  · have h1 : ¬(inp.incomeMonth < 1) := by omega
    have h2 : ¬(inp.incomeMonth > 12) := by omega
    simp [evalArt78MonthlyTax, evalArt78MonthlyTaxWith, h1, h2, evalSalaryTaxRate_eq, hbefore, Core.Verdict.bind]
  · simp [evalArt78AnnualTaxAndCertificate, evalSalaryTaxRate_eq, hbefore, Core.Verdict.bind]
  · intro _ _ _ _ _ _ _ _ _ _ receiptDay hbefore
    simp [evalArt78SpecialPayments, evalSalaryTaxRate_eq, hbefore, Core.Verdict.bind]
  · intro _ payDay _ _ _ hbefore
    simp [evalArt78SpecialPayments, evalSalaryTaxRate_eq, hbefore, Core.Verdict.bind]
  · intro _ _ payDay _ _ _ _ _ hbefore
    simp [evalArt78SpecialPayments, evalSalaryTaxRate_eq, hbefore, Core.Verdict.bind]

/-- Universal `Art. 78(2^1)(b)` foreign-employer exception: whenever the employer is not a Romanian
    tax resident, third-party benefits ALWAYS route to `Art. 82` taxpayer self-assessment regardless
    of third-party tax residency, mediation, or opt-in flag. -/
theorem art78_third_party_nonresident_employer_routes_art82
    (tpRo paidThrough : Bool) (optIn : Option Bool) :
    evalThirdPartyBenefitDuty false tpRo paidThrough optIn =
      .value (.art82_nonResidentEmployerException, .taxpayerUnderArt82) := by
  simp [evalThirdPartyBenefitDuty, evalThirdPartyBenefitDutyWith]

/-- Universal `Art. 80(3)` / `Art. 147(6)` exact fractional employee threshold:
    `avgEmployeesUnderThree counts = true` iff `sum(counts) < 3 * counts.length`. -/
theorem art80_avg_employees_strict_lt_three (counts : List Nat) :
    avgEmployeesUnderThree counts = true ↔ counts.foldl (· + ·) 0 < 3 * counts.length := by
  unfold avgEmployeesUnderThree
  simp

/-- Universal `Art. 80(4)` public-institution cadence: a public institution with a valid reference month
    ALWAYS receives `.monthly` cadence (never `.quarterly`), regardless of opt-in or mid-quarter flags. -/
theorem art80_public_institution_always_monthly
    (inp : Art80CadenceFacts)
    (hPub : inp.employerCategory = .publicInstitution)
    (hMonth : 1 ≤ inp.referenceMonth ∧ inp.referenceMonth ≤ 12)
    (dueDay : Day)
    (hDue : due25FollowingMonthVerdict inp.referenceYear inp.referenceMonth = .value dueDay) :
    ∃ r, evalArt80PaymentAndD112Cadence inp = .value r ∧
      r.cadence = some .monthly ∧
      r.taxPaymentDueDay = some dueDay ∧
      r.d112FilingDueDay = some dueDay := by
  unfold evalArt80PaymentAndD112Cadence
  have hm1 : ¬(inp.referenceMonth < 1) := by omega
  have hm2 : ¬(inp.referenceMonth > 12) := by omega
  simp [hm1, hm2, hPub, hDue, Core.Verdict.bind]

/-- Universal `Art. 82(5)` exemption under `Art. 82(4)`: a qualifying institution fulfilling a
    communicated `Art. 82(4)` opt-in is ALWAYS exempt from the 30-day host notification and has
    no notification deadline (`notificationDueDay = none`). -/
theorem art82_5_opt_in_exempts_host_notification
    (inp : Art82HostNotificationFacts)
    (hEvent : inp.eventKind = .commencementOfActivity)
    (hWork : inp.activityPerformedInRomania = true ∧ inp.salaryPaidFromAbroad = true)
    (hTax : inp.taxableInRomaniaUnderTitleIVAndTreaty = some true)
    (hQual : inp.hostInstitutionKind.qualifiesForArt82_4OptIn = true)
    (hOpt : inp.hostFulfillsArt82_4WithholdingOptIn = true)
    (hComm : inp.hostOptInCommunicatedToAnaf = some true) :
    evalArt82HostNotification inp =
      .value {
        status := .exemptHostFulfillsArt82_4OptIn
        notificationRequired := false
        exemptUnderArt82_4OptIn := true
        notificationDueDay := none
      } := by
  unfold evalArt82HostNotification
  simp [hEvent, hWork.1, hWork.2, hTax, hQual, hOpt, hComm, institutionalElection, Core.Verdict.bind]

/-- Universal `Art. 82(3)` no-overrun theorem: when `stayDays ≤ dttThresholdDays` (with `thresh > 0`),
    no treaty overrun occurs and no retrospective deadline is fabricated (`dueDay = none`). -/
theorem art82_3_no_overrun_no_retro_deadline
    (inp : Art82ForeignSalaryFacts)
    (threshDays stayDays : Nat) (exOpt : Option Day) (retro : List Art82RetroMonthEntry)
    (hScen : inp.scenario = .treatyStayOverrun threshDays stayDays exOpt retro)
    (hWork : inp.activityPerformedInRomania = true ∧ inp.salaryPaidFromAbroad = true)
    (hTax : inp.taxableInRomaniaUnderTitleIVAndTreaty = some true)
    (hNoOpt : inp.institutionOptInFormulated = false)
    (hThresh : 0 < threshDays)
    (hLe : stayDays ≤ threshDays) :
    ∃ r, evalArt82ForeignAndMissionSalary inp = .value r ∧
      r.treatyOverrunOccurred = some false ∧
      r.coversWholeActivityPeriod = false ∧
      r.dueDay = none := by
  unfold evalArt82ForeignAndMissionSalary
  have ht0 : ¬(threshDays == 0) := by
    intro h
    have : threshDays = 0 := beq_iff_eq.mp h
    omega
  simp [hScen, hWork.1, hWork.2, hTax, hNoOpt, ht0, hLe, institutionalElection, Core.Verdict.bind]

/-!
## 10. Kernel-Verified Concrete Statutory Boundary Regressions (`decide +kernel`)
-/

-- An excess annual adjustment survives as credit. An absent checklist leaves compliance unverified.
theorem art78_annual_credit_check :
    Core.Verdict.map (fun r => (r.annualSalaryTaxTotalBani, r.annualOverwithheldCreditBani, r.certificateCompliance))
      (evalArt78AnnualTaxAndCertificate ⟨2026, false, [⟨1, 500000, 0, 50000, 0, 80000⟩], true, none⟩) =
      .value (0, 30000, some .unverifiedChecklist) := by
  decide +kernel

-- Offset the excess in January against February before separating tax due and credit.
theorem art82_period_credit_check :
    Core.Verdict.map (fun r => (r.taxDueBani, r.excessTaxPaidBani, r.liableParty))
      (evalArt82ForeignAndMissionSalary ⟨true, true, false, some true, .internationalBodyRepAuthorizedInRo,
        true, some true, .treatyStayOverrun 183 184 (some (ymd 2026 7 3))
          [⟨2026, 1, 10000, 0, 0, 0, true, 0, 1500, none, some 0⟩,
           ⟨2026, 2, 10000, 0, 0, 0, true, 0, 500, none, some 0⟩]⟩) =
      .value (some 0, some 0, .taxpayerTreatyReconciliation) := by
  decide +kernel

private def plainSalaryMonth (incomeYear incomeMonth : Nat) : Art78MonthlyTaxFacts := {
  incomeYear := incomeYear, incomeMonth := incomeMonth
  payerRegime := .roResidentPayer
  placeOfRealization := .mainFunctionSingleEmployer
  grossMonthlyBani := 1000000
  mandatoryRoSocialContribBani := 150000
  mandatoryIntlSocialContribBani := 0
  individualStateBudgetContribBani := 0
  personalDeductionGrantedBani := 81000
  unionDuesPaidDirectlyByEmployee := false
  unionDuesDocProvided := none
  bnrEurRon4 := none
  empArt78Deductions := {}
  changedEmployerMidYear := false
  priorEmployerDeductionCertProvided := none
  intermediateTaxAlreadyWithheldBani := 0
}

private def ceiClaimMonth (incomeYear incomeMonth : Nat) (place : Art78PlaceOfRealization)
    (priorCert : Option Bool) (deductedByFormerEmployerBani : Option Nat := none) : Art78MonthlyTaxFacts := {
  incomeYear := incomeYear, incomeMonth := incomeMonth
  payerRegime := .roResidentPayer
  placeOfRealization := place
  grossMonthlyBani := 800000
  mandatoryRoSocialContribBani := 280000
  mandatoryIntlSocialContribBani := 0
  individualStateBudgetContribBani := 0
  personalDeductionGrantedBani := 0
  unionDuesPaidDirectlyByEmployee := false
  unionDuesDocProvided := none
  bnrEurRon4 := none
  empArt78Deductions :=
    { ceiDeductibleAccount :=
        ⟨50000, some (ymd (incomeYear : Int) incomeMonth 15), some true, some true,
          deductedByFormerEmployerBani⟩ }
  changedEmployerMidYear := false
  priorEmployerDeductionCertProvided := priorCert
  intermediateTaxAlreadyWithheldBani := 0
}

/-- The January 2027 month of an employee who moved during it, with no statement on the former employer's
    documents and no payment day of the contribution. -/
private def refusedCeiClaimAfterMove (qualifyingDocumentation holderMayContribute : Option Bool) :
    Art78MonthlyTaxFacts :=
  { ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer none with
    empArt78Deductions :=
      { ceiDeductibleAccount := ⟨50000, none, qualifyingDocumentation, holderMayContribute, none⟩ } }

/-- `Art. 78(2) lit. a) pct. (vii)` (`Legea 202/2026`): a documented `500 lei` CEI-D contribution lowers the
    January 2027 tax of an `8,000 lei` salary from `520` to `470 lei`. Stated for December 2026 it is not
    computed, because CEI accounts start on `2027-01-01`.
    After a move to another employer in the same month, the new employer deducts it only on the former
    employer's documents: without them the tax stays `520 lei`, and an unknown status is not computed.
    With them it deducts what the former employer has not deducted for the month: `200 lei` of the
    `500 lei` when `300 lei` was deducted, tax `500 lei`. The documents must state that amount, and an
    amount above the contribution contradicts it.
    A claim with no supporting document from the account administrator, or of a holder who may no longer
    contribute, deducts nothing after a move too, and the former employer's documents are not asked:
    the tax stays `520 lei`. -/
theorem art78_cei_deduction_check :
    Core.Verdict.map (fun r => r.monthlyTaxDueBani)
      (evalArt78MonthlyTax (ceiClaimMonth 2027 1 .mainFunctionSingleEmployer none)) = .value 47000 ∧
    evalArt78MonthlyTax (ceiClaimMonth 2026 12 .mainFunctionSingleEmployer none) =
      .blocked (.outOfScope RoFiscal.Calculations.Payslip.scopeIdCeiBeforeStart) ∧
    Core.Verdict.map (fun r => r.monthlyTaxDueBani)
      (evalArt78MonthlyTax
        (ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer (some true) (some 0))) =
      .value 47000 ∧
    Core.Verdict.map (fun r => r.monthlyTaxDueBani)
      (evalArt78MonthlyTax
        (ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer (some true) (some 30000))) =
      .value 50000 ∧
    evalArt78MonthlyTax
        (ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer (some true) none) =
      .blocked (.missing [.inputFact "inp_emp_art78_deductions_cei_deductible_account_deducted_by_former_employer_lei" []]) ∧
    evalArt78MonthlyTax
        (ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer (some true) (some 50001)) =
      .blocked (.conflict RoFiscal.Calculations.Payslip.clauseCeiFormerEmployerDeductionAbovePaid
        RoFiscal.Calculations.Payslip.clauseCeiFormerEmployerDeductionAbovePaid) ∧
    Core.Verdict.map (fun r => r.monthlyTaxDueBani)
      (evalArt78MonthlyTax (ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer (some false))) =
      .value 52000 ∧
    evalArt78MonthlyTax (ceiClaimMonth 2027 1 .mainFunctionSameMonthTransferSecondEmployer none) =
      .blocked (.missing [factKeyArt78PriorEmployerCert]) ∧
    Core.Verdict.map (fun r => r.monthlyTaxDueBani)
      (evalArt78MonthlyTax (refusedCeiClaimAfterMove (some false) none)) = .value 52000 ∧
    Core.Verdict.map (fun r => r.monthlyTaxDueBani)
      (evalArt78MonthlyTax (refusedCeiClaimAfterMove none (some false))) = .value 52000 := by
  decide +kernel

/-- The month before and the first month of the stored salary tax rate. A `10,000 lei` salary with
    `1,500 lei` of contributions and an `810 lei` personal deduction has no tax for December 2024 and
    `769 lei` for January 2025. `Art. 82` follows: a salary paid from abroad for December 2024, a foreign
    third-party benefit of December 2024, and a treaty reconciliation that reaches back to December 2024
    are before coverage too. -/
theorem art78_82_first_covered_month :
    evalArt78MonthlyTax (plainSalaryMonth 2024 12) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (fun r => r.monthlyTaxDueBani) (evalArt78MonthlyTax (plainSalaryMonth 2025 1)) =
      .value 76900 ∧
    evalArt78AnnualTaxAndCertificate ⟨2024, false, [⟨1, 500000, 0, 50000, 0, 0⟩], false, none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    Core.Verdict.map (fun r => r.annualSalaryTaxTotalBani)
      (evalArt78AnnualTaxAndCertificate ⟨2025, false, [⟨1, 500000, 0, 50000, 0, 0⟩], false, none⟩) =
      .value 50000 ∧
    evalArt82ForeignAndMissionSalary ⟨true, true, false, some true, .foreignEmployerWithoutAuthorizedRoRep,
      false, none, .monthlySalaryOrMission 2024 12 1000000 150000 0 0 true 81000 none none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt82ForeignAndMissionSalary ⟨true, true, false, some true,
      .roResidentEmployerWithForeignThirdPartyBenefit, false, none,
      .foreignThirdPartyBenefit 2024 12 100000 0 false (some false) none⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt82ForeignAndMissionSalary ⟨true, true, false, some true, .foreignEmployerWithoutAuthorizedRoRep,
      false, none, .treatyStayOverrun 183 184 (some (ymd 2025 2 3))
        [⟨2024, 12, 1000000, 150000, 0, 0, true, 81000, 0, none, none⟩]⟩ =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- A full-time minimum-wage salary of `4,325 lei` at the main function, with a personal deduction of `865 lei`:
    - in February 2027 `200 lei` of it owe nothing (`OUG 54/2026 Art. 60(1)`), so the contributions are `1,444 lei` on `4,125 lei`
      and the tax is `182 lei` on `1,816 lei`. Without the exempt part it is `202 lei`;
    - the amount is asked up to a gross of `4,600 lei` and refused above `200 lei`. From January 2028 nothing is asked;
    - `400 lei` of meal vouchers raise the gross to `4,725 lei` and not the pay that is measured against the limit. With
      contributions of `1,484 lei` and a deduction of `692 lei` the amount is asked, and `200 lei` leave a tax of `235 lei`
      on `2,349 lei`. Contributions of `1,654 lei` on the whole `4,725 lei` leave no room for vouchers, so nothing is asked;
    - `10` of the `23` working days of March 2027 exempt `2,000/23 lei` of `1,886.96 lei`, and the tax of `30.5003 lei` rounds
      to `31 lei`. Rounded to `86.96 lei` first, the exempt amount would leave `30 lei`;
    - a base that the deductions use up is not asked about: `865 - 289 - 576 lei`;
    - a second job has no exempt part. `Art. 82(2)` follows the same formula. -/
theorem art78_minimum_wage_exempt_amount :
    let month (year month gross : Nat) (place : Art78PlaceOfRealization) (exempt : Option Rat)
        (contributions deduction : Nat := 0) :=
      Core.Verdict.map (fun r => (r.taxableBaseExactBani, r.monthlyTaxDueBani))
        (evalArt78MonthlyTax { plainSalaryMonth year month with
          placeOfRealization := place, grossMonthlyBani := gross
          mandatoryRoSocialContribBani := if contributions == 0 then 144400 else contributions
          personalDeductionGrantedBani := if deduction == 0 then 86500 else deduction
          minimumWageExemptAmountExactBani := exempt })
    let main := Art78PlaceOfRealization.mainFunctionSingleEmployer
    let abroad (exempt : Option Rat) :=
      Core.Verdict.map (·.taxDueBani) (evalArt82ForeignAndMissionSalary ⟨true, true, false, some true,
        .foreignEmployerWithoutAuthorizedRoRep, false, none,
        .monthlySalaryOrMission 2027 2 432500 144400 0 0 true 86500 none exempt⟩)
    month 2027 2 432500 main (some 20000) = .value (181600, 18200) ∧
    month 2027 2 432500 main (some 0) = .value (201600, 20200) ∧
    month 2027 2 432500 main none = .blocked (.missing [.inputFact "inp_minimum_wage_exempt_amount_lei" []]) ∧
    month 2027 2 460000 main none 161000 = .blocked (.missing [.inputFact "inp_minimum_wage_exempt_amount_lei" []]) ∧
    month 2027 2 460001 main none 161000 = .value (212501, 21300) ∧
    month 2027 2 432500 main (some 20001) = .blocked (.outOfScope scopeIdArt78MinimumWageExemptAmount) ∧
    month 2028 1 432500 main none = .value (201600, 20200) ∧
    month 2027 2 472500 main none 148400 69200 =
      .blocked (.missing [.inputFact "inp_minimum_wage_exempt_amount_lei" []]) ∧
    month 2027 2 472500 main (some 20000) 148400 69200 = .value (234900, 23500) ∧
    month 2027 2 472500 main none 165400 69200 = .value (237900, 23800) ∧
    month 2027 2 563500 main none 100000 69200 =
      .blocked (.missing [.inputFact "inp_minimum_wage_exempt_amount_lei" []]) ∧
    month 2027 2 563600 main none 100000 69200 = .value (394400, 39400) ∧
    month 2027 3 188696 main (some (200000 / 23)) 63000 = .value (701508 / 23, 3100) ∧
    month 2027 3 188696 main (some 8696) 63000 = .value (30500, 3000) ∧
    month 2027 2 86500 main none 28900 57600 = .value (0, 0) ∧
    month 2027 2 86500 main none 28900 57599 =
      .blocked (.missing [.inputFact "inp_minimum_wage_exempt_amount_lei" []]) ∧
    month 2027 2 432500 .secondaryOrOtherPlace none = .value (288100, 28800) ∧
    abroad (some 20000) = .value (some 18200) ∧
    abroad none = .blocked (.missing [.inputFact
      "inp_scenario_monthly_salary_or_mission_minimum_wage_exempt_amount_lei" []]) := by
  decide +kernel

theorem art78_82_checks :
    -- 1. Art. 78(2) main job with international SSC (1,000 lei) + state budget contrib (500 lei) + personal deduction (810 lei)
    Core.Verdict.map (fun r => (r.netSalaryIncomeBani, r.monthlyTaxDueBani, r.taxToWithholdAtFinalPayBani))
      (evalArt78MonthlyTax {
        incomeYear := 2026, incomeMonth := 5
        payerRegime := .roResidentPayer
        placeOfRealization := .mainFunctionSingleEmployer
        grossMonthlyBani := 1000000
        mandatoryRoSocialContribBani := 0
        mandatoryIntlSocialContribBani := 100000
        individualStateBudgetContribBani := 50000
        personalDeductionGrantedBani := 81000
        unionDuesPaidDirectlyByEmployee := false
        unionDuesDocProvided := none
        bnrEurRon4 := none
        empArt78Deductions := {}
        changedEmployerMidYear := false
        priorEmployerDeductionCertProvided := none
        intermediateTaxAlreadyWithheldBani := 20000
      }) =
      .value (850000, 76900, 56900) ∧
    -- 2. HG IV pct. 16(4) same-month job change at second employer -> personal deduction = 0
    Core.Verdict.map (fun r => (r.appliedPersonalDeductionBani, r.monthlyTaxDueBani))
      (evalArt78MonthlyTax {
        incomeYear := 2026, incomeMonth := 5
        payerRegime := .roResidentPayer
        placeOfRealization := .mainFunctionSameMonthTransferSecondEmployer
        grossMonthlyBani := 600000
        mandatoryRoSocialContribBani := 210000
        mandatoryIntlSocialContribBani := 0
        individualStateBudgetContribBani := 0
        personalDeductionGrantedBani := 81000
        unionDuesPaidDirectlyByEmployee := false
        unionDuesDocProvided := none
        bnrEurRon4 := none
        empArt78Deductions := {}
        changedEmployerMidYear := false
        priorEmployerDeductionCertProvided := none
        intermediateTaxAlreadyWithheldBani := 0
      }) =
      .value (0, 39000) ∧
    -- 3. Art. 78(3) November 2025 arrears payment -> CPF Art. 155(2) Dec 19, 2025 (Friday, since Dec 21 is Sunday!)
    Core.Verdict.map (fun r => (r.taxDueBani, r.paymentDueDay))
      (evalArt78SpecialPayments (.priorPeriodSalaryArrears (ymd 2025 8 31) (ymd 2025 11 10) 500000 175000 (some true))) =
      .value (32500, ymd 2025 12 19) ∧
    -- 4. Art. 78(4) November 2026 court-awarded salaries + interest + inflation -> CPF Art. 155(2) Dec 21, 2026 (Monday!)
    Core.Verdict.map (fun r => (r.taxableGrossBani, r.taxDueBani, r.paymentDueDay))
      (evalArt78SpecialPayments (.courtAwardedSalaryPayment .firstInstanceEnforceableByLaw (ymd 2026 10 15) (ymd 2026 11 20) 800000 50000 150000 280000 (some true))) =
      .value (1000000, 72000, ymd 2026 12 21) ∧
    -- 5. Art. 80(2)(b) + Art. 80(3) / Art. 147(6)-(7): 35/12 = 2.916... < 3 AND 100,000.00 EUR -> quarterly
    Core.Verdict.map (fun r => (r.cadence, r.avgEmployeesStrictlyUnderThree, r.revenueWithin100kEurCap, r.taxPaymentDueDay))
      (evalArt80PaymentAndD112Cadence {
        referenceYear := 2026, referenceMonth := 2
        employerCategory := .profitTaxLegalPerson
          (.fromFinancialStatementsRon 50000000 (some 50000))
          (.priorYearD112MonthlyCounts [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2])
        optedMonthlyByJan31Art147_8 := false
        earlierQuarterReturnsFiled := some 0
        midQuarterMedicalLeaveOrInsuranceCessation := false
        detachmentStatus := .notDetached
        taxWithheldAtLastPayment := some true
      }) =
      .value (some .quarterly, some true, some true, some (ymd 2026 4 27)) ∧
    -- 6. Art. 80(2)(b) + Art. 80(3): 36/12 = 3.0 (NOT < 3) -> monthly!
    Core.Verdict.map (fun r => (r.cadence, r.avgEmployeesStrictlyUnderThree))
      (evalArt80PaymentAndD112Cadence {
        referenceYear := 2026, referenceMonth := 2
        employerCategory := .profitTaxLegalPerson
          (.fromFinancialStatementsRon 50000000 (some 50000))
          (.priorYearD112MonthlyCounts [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
        optedMonthlyByJan31Art147_8 := false
        earlierQuarterReturnsFiled := some 0
        midQuarterMedicalLeaveOrInsuranceCessation := false
        detachmentStatus := .notDetached
        taxWithheldAtLastPayment := some true
      }) =
      .value (some .monthly, some false) ∧
    -- 7. Art. 147(11) mid-quarter event in November (month 2 of Q4 2025) -> 2 early D112s due Dec 19, 2025!
    Core.Verdict.map (fun r => (r.d112FilingDueDay, r.d112ReturnsDueAtThisDeadline, r.remainingQuarterD112DueDay))
      (evalArt80PaymentAndD112Cadence {
        referenceYear := 2025, referenceMonth := 11
        employerCategory := .associationFoundationOrNonProfit
        optedMonthlyByJan31Art147_8 := false
        earlierQuarterReturnsFiled := some 0
        midQuarterMedicalLeaveOrInsuranceCessation := true
        detachmentStatus := .notDetached
        taxWithheldAtLastPayment := some true
      }) =
      .value (some (ymd 2025 12 19), 2, some (ymd 2026 1 26)) ∧
    -- 8. Art. 82(5) 30 clear days from 2026-04-01 -> +31 = 2026-05-02 (Saturday) -> rolls to Monday 2026-05-04!
    (evalArt82HostNotification {
      activityPerformedInRomania := true
      salaryPaidFromAbroad := true
      isRomanianNaturalPerson := false
      hostInstitutionKind := .foreignEmployerWithoutAuthorizedRoRep
      taxableInRomaniaUnderTitleIVAndTreaty := some true
      hostFulfillsArt82_4WithholdingOptIn := false
      hostOptInCommunicatedToAnaf := none
      eventKind := .commencementOfActivity
      eventDay := ymd 2026 4 1
    }) =
      .value {
        status := .requiredWithin30ClearDays
        notificationRequired := true
        exemptUnderArt82_4OptIn := false
        notificationDueDay := some (ymd 2026 5 4)
      } := by
  decide +kernel

end RoFiscal.Articles.Art78_82
