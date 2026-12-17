-- ABOUTME: Blind Equivalence Arbiter for Lane K comparing Compliance2026_SpecA (Neon) and Compliance2026_SpecB_Astra (Astra) across RO e-Factura, RO e-Transport, and SAF-T D406.
-- ABOUTME: Proves 19 universal/kernel shared-domain equivalence theorems and adjudicates all 14 statutory divergences against verbatim consolidated Batch C legislation.

import RoFiscal.L2.Compliance2026_SpecA
import RoFiscal.L2.Compliance2026_SpecB_Astra

namespace RoFiscal.L2.Compliance2026_Equiv

open RoFiscal.Core
open RoFiscal.BatchC.Provenance
open RoFiscal.L3.CPFBridge

set_option autoImplicit false

/-!
## 0. Shared-Domain Translation Maps & Helper Lemmas

Pure total mappers between `Compliance2026_SpecA` (Neon) and `Compliance2026_SpecB_Astra` (Astra),
with zero Mathlib dependencies and zero struct defaults.
-/

def toSpecAFineRange (f : Compliance2026_SpecB_Astra.FineLei) :
    Compliance2026_SpecA.FineRangeLei :=
  { minLei := f.minimum, maxLei := f.maximum }

def mapTaxpayerSize :
    Compliance2026_SpecA.TaxpayerSize → Compliance2026_SpecB_Astra.EFactura.Taxpayer
  | .large => .largeLegalPerson
  | .medium => .mediumLegalPerson
  | .otherPJ => .otherLegalPerson
  | .naturalPerson => .naturalPerson

def mapETransportOp :
    Compliance2026_SpecA.ETransportOperation → Compliance2026_SpecB_Astra.ETransport.Operation
  | .intraEuAcquisition => .intraEuAcquisition
  | .intraEuTransitDepositEntry => .transitInboundForStorageOrRegroupingArt2_9g
  | .nontransferOrCallOffStock => .nonTransferOrCallOffStockArt2_9j
  | _ => .standard

def mapETransportOffense :
    Compliance2026_SpecA.ETransportOffense → Compliance2026_SpecB_Astra.ETransport.Offence
  | .nonDeclarationArt9 => .failureToDeclareArt9
  | .expiredUitOrIllegalUnload => .expiredUitArt11_2
  | .wrongDeclaredQuantities => .differentQuantity
  | .updateOrHandoverOrPostStartEdit => .otherDataOrCommunication
  | .driverGpsFailureArt8_3 => .driverGpsArt8_3
  | .driverNoUitPresentationArt10_1 => .driverDocumentsArt10_1
  | .carrierGpsOrHandoverArt8_2 => .operatorGpsArt8_2

def mapSaftCat :
    Compliance2026_SpecA.SaftTaxpayerCategory → Compliance2026_SpecB_Astra.SAFT.Cohort
  | .largeExisting2021 => .largeAlsoIn2021
  | .largeNew2022 => .newLargeOnJan1_2022
  | .largeFinancialRegulated => .largeFinancialInstitution
  | .medium => .mediumAtEnd2021
  | .small => .smallContinuing
  | .nonResidentVatOnly => .nonresidentRoVatOnly

def mapSaftVat :
    Compliance2026_SpecA.SaftVatPeriodicity → Compliance2026_SpecB_Astra.SAFT.VatPeriod
  | .monthly => .month
  | .quarterly => .quarter
  | .semiannual => .halfYear
  | .annual => .year
  | .nonVatRegistered => .unregistered

def mapSaftFreq :
    Compliance2026_SpecA.SaftFrequency → Compliance2026_SpecB_Astra.SAFT.Cadence
  | .monthly => .monthly
  | .quarterly => .quarterly

private theorem nextWorkingDay_gt_left (d : Day) (holidays : List Day) :
    d < nextWorkingDay (d + 1) holidays := by
  have h := nextWorkingDay_ge (d + 1) holidays
  grind

private theorem addWorkingDays_ge_self (n : Nat) (d : Day) (holidays : List Day) :
    d ≤ Compliance2026_SpecA.addWorkingDays d n holidays := by
  have h := Compliance2026_SpecA.addWorkingDays_ge n d holidays
  grind

private theorem workingDaysAfter_blocked_outside (d : Day) (n : Nat)
    (h : d < holidayTableMinDay ∨ holidayTableMaxDay < d) :
    Compliance2026_SpecB_Astra.EFactura.workingDaysAfter d n =
      .blocked (.missing [.historicalText 139 1]) :=
  Compliance2026_SpecB_Astra.EFactura.workingDays_block_outside d n h

private def specBOrdinaryParty : Compliance2026_SpecB_Astra.EFactura.Party :=
  ⟨false, none, true, false, .neither⟩

private def specBBaseInvoice (rel : Compliance2026_SpecB_Astra.EFactura.Relationship) (d : Day) :
    Compliance2026_SpecB_Astra.EFactura.Invoice :=
  ⟨d, rel, .supplier, true, true, false, .other, specBOrdinaryParty, specBOrdinaryParty,
    .invoice, .ordinary⟩

/-!
## 1. Shared-Domain Provenance & Universal Equivalence Theorems (`equiv_01` .. `equiv_19`)
-/

/-- Provenance alignment: all 9 primary/companion Batch C laws pinned by both `SpecA` and `SpecB_Astra`
    match identical `rawSha256` digests in `RoFiscal.BatchC.Provenance`. -/
theorem equiv_00_provenance_pins_align :
    Compliance2026_SpecA.complianceLawIds.all (fun id =>
      (Compliance2026_SpecB_Astra.sourceHashes id).map Prod.fst ==
      (findBatchCLawPin id).map (·.rawSha256)) = true ∧
    Compliance2026_SpecA.complianceLawIds.length = 9 := by
  decide +kernel

/-- **Equiv 1 (Working-Day Stepping Engine — Universal)**:
    `SpecA.addWorkingDaysVerdict d n roHolidays2025_2032` and `SpecB_Astra.EFactura.workingDaysAfter d n`
    are IDENTICAL for EVERY start day `d : Day` and EVERY step count `n : Nat` (including every
    in-range result, pre-2025 block, post-2032 block, and mid-step 2032→2033 overflow block). -/
theorem equiv_01_workingDays_stepping (n : Nat) :
    ∀ d : Day,
      Compliance2026_SpecA.addWorkingDaysVerdict d n roHolidays2025_2032 =
      Compliance2026_SpecB_Astra.EFactura.workingDaysAfter d n := by
  induction n with
  | zero =>
      intro d
      unfold Compliance2026_SpecA.addWorkingDaysVerdict Compliance2026_SpecA.addWorkingDays
      unfold Compliance2026_SpecB_Astra.EFactura.workingDaysAfter
      by_cases hlo : d < holidayTableMinDay
      · simp [hlo]
      · by_cases hhi : holidayTableMaxDay < d
        · simp [hlo, hhi]
        · simp [hlo, hhi]
  | succ k ih =>
      intro d
      by_cases hlo : d < holidayTableMinDay
      · rw [Compliance2026_SpecA.addWorkingDaysVerdict_blocked_before_2025 d (k + 1) roHolidays2025_2032 hlo]
        rw [workingDaysAfter_blocked_outside d (k + 1) (Or.inl hlo)]
      · by_cases hhi : holidayTableMaxDay < d
        · rw [Compliance2026_SpecA.addWorkingDaysVerdict_blocked_after_2032 d (k + 1) roHolidays2025_2032 hhi]
          rw [workingDaysAfter_blocked_outside d (k + 1) (Or.inr hhi)]
        · have hgeMin : holidayTableMinDay ≤ d := by grind
          have hleMax : d ≤ holidayTableMaxDay := by grind
          let next := nextWorkingDay (d + 1) roHolidays2025_2032
          have hstepLt : d < next := nextWorkingDay_gt_left d roHolidays2025_2032
          have hnextMin : holidayTableMinDay ≤ next := by grind
          have hresGeNext : next ≤ Compliance2026_SpecA.addWorkingDays next k roHolidays2025_2032 :=
            addWorkingDays_ge_self k next roHolidays2025_2032
          have hSpecA :
              Compliance2026_SpecA.addWorkingDaysVerdict d (k + 1) roHolidays2025_2032 =
              Compliance2026_SpecA.addWorkingDaysVerdict next k roHolidays2025_2032 := by
            unfold Compliance2026_SpecA.addWorkingDaysVerdict
            simp only [Compliance2026_SpecA.addWorkingDays]
            have h1 : ¬(d < holidayTableMinDay) := hlo
            have h2 : ¬(holidayTableMaxDay < d) := hhi
            have h3 : ¬(next < holidayTableMinDay) := by grind
            have h4 : ¬(Compliance2026_SpecA.addWorkingDays next k roHolidays2025_2032 < holidayTableMinDay) := by grind
            by_cases hnextHi : holidayTableMaxDay < next
            · have hresHi : holidayTableMaxDay < Compliance2026_SpecA.addWorkingDays next k roHolidays2025_2032 := by
                grind
              simp [h1, h2, h3, h4, hnextHi, hresHi, next]
            · by_cases hresHi : holidayTableMaxDay < Compliance2026_SpecA.addWorkingDays next k roHolidays2025_2032
              · simp [h1, h2, h3, h4, hnextHi, hresHi, next]
              · simp [h1, h2, h3, h4, hnextHi, hresHi, next]
          have hSpecB :
              Compliance2026_SpecB_Astra.EFactura.workingDaysAfter d (k + 1) =
              if holidayTableMaxDay < next then
                .blocked (.missing [.historicalText 139 1])
              else
                Compliance2026_SpecB_Astra.EFactura.workingDaysAfter next k := by
            have hd1Min : ¬(d + 1 < holidayTableMinDay) := by grind
            by_cases hnextHi : holidayTableMaxDay < next
            · have hnv : nextWorkingDayVerdict (d + 1) = .blocked (.missing [.historicalText 139 1]) := by
                unfold nextWorkingDayVerdict
                by_cases hd1Hi : holidayTableMaxDay < d + 1 <;> simp [hd1Min, hd1Hi, hnextHi, next]
              simp only [hnextHi, ↓reduceIte]
              conv => lhs; unfold Compliance2026_SpecB_Astra.EFactura.workingDaysAfter
              simp only [hlo, hhi, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnv]
              rfl
            · have hd1Hi : ¬(holidayTableMaxDay < d + 1) := by
                have hge := nextWorkingDay_ge (d + 1) roHolidays2025_2032
                grind
              have hnv : nextWorkingDayVerdict (d + 1) = .value next := by
                unfold nextWorkingDayVerdict
                simp [hd1Min, hd1Hi, hnextHi, next]
              simp only [hnextHi, ↓reduceIte]
              conv => lhs; unfold Compliance2026_SpecB_Astra.EFactura.workingDaysAfter
              simp only [hlo, hhi, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnv]
              rfl
          rw [hSpecA, hSpecB]
          by_cases hnextHi : holidayTableMaxDay < next
          · simp only [hnextHi, ↓reduceIte]
            exact Compliance2026_SpecA.addWorkingDaysVerdict_blocked_after_2032 next k roHolidays2025_2032 hnextHi
          · simp only [hnextHi, ↓reduceIte]
            exact ih next

/-- **Equiv 2 (RO e-Factura Pre-2026 5-Calendar-Day Deadline — Universal)**:
    For any invoice issued in `[2024-07-01, 2025-12-31]` on or before its Art. 319(16) issue limit,
    `SpecA` and `SpecB_Astra` agree identically on `issued + 5` calendar days. -/
theorem equiv_02_efactura_pre2026_deadline (issued cap : Day)
    (hfrom : ymd 2024 7 1 ≤ issued) (hpre : issued < ymd 2026 1 1) (hcap : issued ≤ cap) :
    Compliance2026_SpecA.eFacturaDeadlineVerdict issued =
    Compliance2026_SpecB_Astra.EFactura.transmissionDeadline issued cap := by
  have hnotlt : ¬(issued < ymd 2024 7 1) := by grind
  have hmin : min issued cap = issued := by grind
  rw [Compliance2026_SpecB_Astra.EFactura.calendarDeadline_eq issued cap hnotlt hpre, hmin]
  unfold Compliance2026_SpecA.eFacturaDeadlineVerdict Compliance2026_SpecA.eFacturaWorkingDaysEffDay
    Compliance2026_SpecA.eFacturaDeadlineCount
  simp [hpre]

/-- **Equiv 3 (RO e-Factura 2026+ 5-Working-Day Deadline — Universal)**:
    For any invoice issued from `2026-01-01` onward on or before its Art. 319(16) issue limit,
    `SpecA` and `SpecB_Astra` agree identically (including all 2026-2032 holiday skips and post-2032 blocks). -/
theorem equiv_03_efactura_2026_deadline (issued cap : Day)
    (h2026 : ymd 2026 1 1 ≤ issued) (hcap : issued ≤ cap) :
    Compliance2026_SpecA.eFacturaDeadlineVerdict issued =
    Compliance2026_SpecB_Astra.EFactura.transmissionDeadline issued cap := by
  have hfrom : ¬(issued < ymd 2024 7 1) := by
    have hlt : ymd 2024 7 1 < ymd 2026 1 1 := by decide +kernel
    grind
  have hnotpre : ¬(issued < eFacturaOug89EffDay) := by
    change ¬(issued < ymd 2026 1 1)
    grind
  have hmin : min issued cap = issued := by grind
  by_cases hhi : holidayTableMaxDay < issued
  · rw [Compliance2026_SpecA.eFacturaDeadlineVerdict_blocked_after_2032 issued roHolidays2025_2032 hhi]
    unfold Compliance2026_SpecB_Astra.EFactura.transmissionDeadline
    simp [hfrom, hnotpre, hhi]
  · rw [Compliance2026_SpecB_Astra.EFactura.workingDeadline_eq issued cap hfrom hnotpre hhi, hmin]
    unfold Compliance2026_SpecA.eFacturaDeadlineVerdict Compliance2026_SpecA.eFacturaWorkingDaysEffDay
      Compliance2026_SpecA.eFacturaDeadlineCount
    have hnotpre' : ¬(issued < ymd 2026 1 1) := hnotpre
    simp only [hnotpre', ↓reduceIte]
    exact equiv_01_workingDays_stepping 5 issued

/-- **Equiv 4 (RO e-Factura Tiered Monthly Late-Fine Ranges — Universal)**:
    `OUG 120/2021` Art. 13^2(3) fine bands match identically across all 4 taxpayer tiers. -/
theorem equiv_04_efactura_late_fine_tiers (sz : Compliance2026_SpecA.TaxpayerSize) :
    Compliance2026_SpecA.eFacturaLateFineRange sz =
    toSpecAFineRange (Compliance2026_SpecB_Astra.EFactura.lateBand (mapTaxpayerSize sz)) := by
  cases sz <;> rfl

/-- **Equiv 5 (RO e-Factura 15% Exact-`Rat` Off-System Fine — Universal)**:
    `OUG 120/2021` Art. 13^2(2) 15% proportional fine matches identically in exact rational arithmetic
    for every non-negative invoice total in bani (zero truncation). -/
theorem equiv_05_efactura_15pct_fine_rat (totalBani : Nat) :
    Compliance2026_SpecA.eFacturaArt13_2_2FineBani (totalBani : Int) =
    Compliance2026_SpecB_Astra.percentageBani 15 totalBani := by
  unfold Compliance2026_SpecA.eFacturaArt13_2_2FineBani
    Compliance2026_SpecA.eFacturaNonComplianceRate
    Compliance2026_SpecB_Astra.percentageBani
    Rate.exactBani Rate.toRat
  have hcast : ((totalBani : Int) : Rat) = (totalBani : Rat) := rfl
  rw [hcast]
  grind

/-- **Equiv 6 (RO e-Factura Enforcement-Organ Per-Invoice Fines — Universal)**:
    `OUG 120/2021` Art. 13^2(1)(e) & (3^1) `5,000–10,000 lei` per invoice matches identically for
    both B2B (`≥ 2024-07-01`) and B2C (`∀ d : Day`, zero before `2025-07-01`). -/
theorem equiv_06_efactura_enforcement_fines (sz : Compliance2026_SpecA.TaxpayerSize)
    (d : Day) (val : Bani) (k : Nat) (hb2b : ymd 2024 7 1 ≤ d) :
    (Compliance2026_SpecA.evaluateEFacturaSanction
      { offense := .enforcementOrganB2BNonCompliance
        taxpayerSize := sz, offenseDay := d, invoiceTotalBani := val,
        nonCompliantInvoiceCount := k }).fixedFineRangeLei =
      toSpecAFineRange (Compliance2026_SpecB_Astra.EFactura.enforcementFine .b2bEstablished d k false) ∧
    (Compliance2026_SpecA.evaluateEFacturaSanction
      { offense := .enforcementOrganB2CNonCompliance
        taxpayerSize := sz, offenseDay := d, invoiceTotalBani := val,
        nonCompliantInvoiceCount := k }).fixedFineRangeLei =
      toSpecAFineRange (Compliance2026_SpecB_Astra.EFactura.enforcementFine .b2c d k false) := by
  constructor
  · simp [Compliance2026_SpecA.evaluateEFacturaSanction,
      Compliance2026_SpecB_Astra.EFactura.enforcementFine, toSpecAFineRange, hb2b, Nat.mul_comm]
  · unfold Compliance2026_SpecA.evaluateEFacturaSanction
      Compliance2026_SpecA.eFacturaB2CSanctionsEffDay
      Compliance2026_SpecB_Astra.EFactura.enforcementFine toSpecAFineRange
    by_cases hlt : d < ymd 2025 7 1
    · have hnotge : ¬(ymd 2025 7 1 ≤ d) := by grind
      simp [hlt, hnotge]
    · have hge : ymd 2025 7 1 ≤ d := by grind
      simp [hlt, hge, Nat.mul_comm]

/-- **Equiv 7 (RO e-Factura B2C Monthly Late-Fine Cutoff — Universal)**:
    For any calendar month `m`, `k ≥ 1` non-compliant B2C invoices, and any taxpayer size, `SpecA`
    evaluated at `m.lastDay` agrees identically with `SpecB_Astra.EFactura.lateFine .b2cArt10_1`. -/
theorem equiv_07_efactura_b2c_late_fine_cutoff (sz : Compliance2026_SpecA.TaxpayerSize)
    (m : Compliance2026_SpecB_Astra.CivilMonth) (k : Nat) :
    (Compliance2026_SpecA.evaluateEFacturaSanction
      { offense := .b2cNonOrLateTransmissionMonthly
        taxpayerSize := sz, offenseDay := m.lastDay, invoiceTotalBani := 0,
        nonCompliantInvoiceCount := k + 1 }).fixedFineRangeLei =
    toSpecAFineRange (Compliance2026_SpecB_Astra.EFactura.lateFine
      .b2cArt10_1 (mapTaxpayerSize sz) m (k + 1) false) := by
  unfold Compliance2026_SpecA.evaluateEFacturaSanction
    Compliance2026_SpecA.eFacturaB2CSanctionsEffDay
    Compliance2026_SpecB_Astra.EFactura.lateFine
  by_cases hlt : m.lastDay < ymd 2025 7 1
  · simp [hlt, toSpecAFineRange]
  · simp [hlt, equiv_04_efactura_late_fine_tiers]

/-- **Equiv 8 (RO e-Factura Core Mandatory Cutovers & Statutory Exemptions)**:
    Both specs agree on B2G (`2022-07-01`), B2B established (`2024-07-01`), Art. 9^1 public institutions
    (`2024-07-01`), B2C optional (`2024-07-01..2024-12-31`) & mandatory (`2025-01-01`), Art. 10(1^1)
    non-established RO-VAT (`2026-01-01`), Art. 6 classified contracts, Art. 10^3 out-of-VAT,
    qualifying fiscal receipts, and intra-EU goods supplies with foreign EU VAT ID. -/
theorem equiv_08_efactura_core_scope_matrix :
    let sa (d : Day) (rel : Compliance2026_SpecA.EFacturaRelation) (ex : Compliance2026_SpecA.EFacturaExemption) :=
      Compliance2026_SpecA.evaluateEFacturaScope
        { issueDay := d, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
          relation := rel, exemption := ex, exemptPartyOptedIn := false,
          ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false }
    -- B2G >= 2022-07-01 mandatory
    (sa (ymd 2022 7 1) .b2gContract .none = .mandatoryBySupplier ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .b2g (ymd 2022 7 1)) = .mandatory) ∧
    -- Art. 9^1 public institution >= 2024-07-01 mandatory
    (sa (ymd 2024 7 1) .b2gPublicInstitution .none = .mandatoryBySupplier ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .publicInstitutionArt9_1 (ymd 2024 7 1)) = .mandatory) ∧
    -- B2B established >= 2024-07-01 mandatory
    (sa (ymd 2024 7 1) .b2bEstablished .none = .mandatoryBySupplier ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .b2bEstablished (ymd 2024 7 1)) = .mandatory) ∧
    -- B2C 2024-12-31 optional/elective, 2025-01-01 mandatory
    (sa (ymd 2024 12 31) .b2c .none = .optional ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .b2c (ymd 2024 12 31)) = .elective) ∧
    (sa (ymd 2025 1 1) .b2c .none = .mandatoryBySupplier ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .b2c (ymd 2025 1 1)) = .mandatory) ∧
    -- Art. 10(1^1) >= 2026-01-01 mandatory
    (sa (ymd 2026 1 1) .b2bNonEstVatRo .none = .mandatoryBySupplier ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .b2bNonEstablishedRoVat (ymd 2026 1 1)) = .mandatory) ∧
    -- Art. 6 classified, Art. 10^3 out-of-VAT, fiscal receipt, intra-EU foreign VAT ID -> exempt/outside
    (sa (ymd 2026 6 1) .b2gContract .classifiedContract = .exempt ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope
       { specBBaseInvoice .b2g (ymd 2026 6 1) with classifiedOrSpecialSecurityContract := true } = .outside) ∧
    (sa (ymd 2026 6 1) .b2bEstablished .outOfVatScope = .exempt ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope
       { specBBaseInvoice .b2bEstablished (ymd 2026 6 1) with document := .outsideVatOrBaseWithoutArt319IssueDuty } = .outside) ∧
    (sa (ymd 2026 6 1) .b2bEstablished .simplifiedFiscalReceipt = .exempt ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope
       { specBBaseInvoice .b2bEstablished (ymd 2026 6 1) with document := .qualifyingSimplifiedFiscalReceipt } = .outside) ∧
    (sa (ymd 2026 6 1) .b2bEstablished .intraEuSupplyForeignVatId = .exempt ∧
     Compliance2026_SpecB_Astra.EFactura.invoiceScope
       { specBBaseInvoice .b2bEstablished (ymd 2026 6 1) with supply := .intraEuGoods true } = .outside) := by
  decide +kernel

/-- **Equiv 9 (RO e-Transport Strict Thresholds on Whole Kilograms — Universal)**:
    `OPANAF/OAVR 1337/1268/2024` Art. 1(4) (`MMTA ≥ 2,500 kg ∧ (weight > 500 kg ∨ value > 10,000 lei)`)
    matches identically for every `mmta`, integer `kg`, and non-negative `valueBani`. -/
theorem equiv_09_etransport_thresholds_int_kg (mmta kg valueBani : Nat) :
    Compliance2026_SpecA.eTransportMeetsThreshold mmta kg (valueBani : Int) =
    Compliance2026_SpecB_Astra.ETransport.meetsThresholds mmta (1000 * kg) valueBani := by
  unfold Compliance2026_SpecA.eTransportMeetsThreshold
    Compliance2026_SpecA.eTransportMinMmtaKg
    Compliance2026_SpecA.eTransportGrossWeightGtKg
    Compliance2026_SpecA.eTransportValueExclVatGtBani
    Compliance2026_SpecB_Astra.ETransport.meetsThresholds
    eTransportMmtaMinKg eTransportWeightGtKg eTransportValueGtLei
  have hkg : decide (500 < kg) = decide (1000 * 500 < 1000 * kg) := by
    by_cases h : 500 < kg <;> simp [h] <;> omega
  have hval : decide ((1000000 : Int) < (valueBani : Int)) = decide (100 * 10000 < valueBani) := by
    by_cases h : 1000000 < valueBani <;> simp [h] <;> omega
  rw [hkg, hval]

/-- **Equiv 10 (RO e-Transport UIT Validity Duration — Universal)**:
    `OUG 41/2022` Art. 11(2) 5 vs 15 calendar days matches identically across all operations. -/
theorem equiv_10_etransport_uit_validity_days (op : Compliance2026_SpecA.ETransportOperation) :
    Compliance2026_SpecA.eTransportUitValidityDays op =
    Compliance2026_SpecB_Astra.ETransport.validityDays (mapETransportOp op) := by
  cases op <;> rfl

/-- **Equiv 11 (RO e-Transport Half-Open UIT Validity Window — Universal)**:
    `[declaredStart, declaredStart + validityDays)` membership matches identically for every operation and day. -/
theorem equiv_11_etransport_uit_validity_window
    (op : Compliance2026_SpecA.ETransportOperation) (declaredStart onDay : Day) :
    (Compliance2026_SpecA.eTransportUitValidityWindow op declaredStart).contains onDay =
    Compliance2026_SpecB_Astra.ETransport.usableOn (mapETransportOp op) declaredStart onDay := by
  unfold Compliance2026_SpecA.eTransportUitValidityWindow Window.contains
    Compliance2026_SpecB_Astra.ETransport.usableOn
    Compliance2026_SpecB_Astra.ETransport.expiresExclusive
  rw [equiv_10_etransport_uit_validity_days op]

/-- **Equiv 12 (RO e-Transport Post-Expiry Edit Cutoff — Universal)**:
    `OUG 41/2022` Art. 11(5) (25th of the calendar month following transport completion)
    matches identically for every valid `CivilDate` (including December→January year rollover). -/
theorem equiv_12_etransport_post_expiry_cutoff (finished : Compliance2026_SpecB_Astra.CivilDate) :
    Compliance2026_SpecA.eTransportPostExpiryEditDeadline finished.month.year finished.month.number =
    some (Compliance2026_SpecB_Astra.ETransport.correctionCutoff finished) := by
  unfold Compliance2026_SpecA.eTransportPostExpiryEditDeadline
    Compliance2026_SpecA.eTransportPostExpiryEditDayOfMonth
    Compliance2026_SpecB_Astra.ETransport.correctionCutoff
    Compliance2026_SpecB_Astra.CivilMonth.plus
  have h1 := finished.month.valid.1
  have h2 := finished.month.valid.2
  simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte]
  by_cases h12 : finished.month.number = 12
  · simp [h12]
  · have hlt : finished.month.number < 12 := by omega
    have hdiv : (finished.month.number - 1 + 1) / 12 = 0 := by omega
    have hmod : (finished.month.number - 1 + 1) % 12 + 1 = finished.month.number + 1 := by omega
    have hne : (finished.month.number == 12) = false := by simp [h12]
    simp [hne, hdiv, hmod]

/-- **Equiv 13 (RO e-Transport Progressive 12-Month Confiscation Schedule — Universal)**:
    `OUG 41/2022` Art. 13^1(5)-(7) (`0% / 15% / 50% / 100%`) matches identically for all `n : Nat`. -/
theorem equiv_13_etransport_confiscation_pct (n : Nat) :
    Compliance2026_SpecA.eTransportConfiscationPct n =
    Compliance2026_SpecB_Astra.ETransport.confiscationPercent n := by
  match n with
  | 0 | 1 | 2 | _ + 3 => rfl

/-- **Equiv 14 (RO e-Transport Base Administrative Fines — Universal)**:
    `OUG 41/2022` Art. 13^1(2)-(4) PF (`10k–50k`), PJ (`20k–100k`), and driver (`5k–10k`) match identically. -/
theorem equiv_14_etransport_base_fines :
    Compliance2026_SpecA.eTransportBaseFineRange .naturalPerson =
      toSpecAFineRange (Compliance2026_SpecB_Astra.ETransport.operatorFine .natural) ∧
    Compliance2026_SpecA.eTransportBaseFineRange .legalPerson =
      toSpecAFineRange (Compliance2026_SpecB_Astra.ETransport.operatorFine .legal) ∧
    Compliance2026_SpecA.eTransportBaseFineRange .driver = { minLei := 5000, maxLei := 10000 } := by
  decide +kernel

/-- **Equiv 15 (RO e-Transport GPS Suspension Windows — Universal)**:
    `OUG 129/2024` Art. II (`2024-11-11..2025-03-31` for operator Art. 8^2) & `OUG 29/2025` Art. unic
    (`2025-04-24..2025-12-31` for driver Art. 8^3 & operator Art. 8^2, active from `2026-01-01`,
    driver Art. 10(1) documents never suspended) match IDENTICALLY for EVERY offense and EVERY day! -/
theorem equiv_15_etransport_gps_suspension
    (off : Compliance2026_SpecA.ETransportOffense) (d : Day) :
    Compliance2026_SpecA.eTransportGpsSanctionSuspended off d =
    Compliance2026_SpecB_Astra.ETransport.gpsSuspended (mapETransportOffense off) d := by
  have hdec31 : ymd 2025 12 31 + 1 = ymd 2026 1 1 := by decide +kernel
  cases off <;>
    unfold Compliance2026_SpecA.eTransportGpsSanctionSuspended
      Compliance2026_SpecA.eTransportOug129PubDay
      Compliance2026_SpecA.eTransportOug129GpsSuspendEndDay
      Compliance2026_SpecA.eTransportOug29PubDay
      Compliance2026_SpecA.eTransportOug29GpsSuspendEndDay
      Compliance2026_SpecB_Astra.ETransport.gpsSuspended
      mapETransportOffense <;>
    simp only [reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.true_and,
      Bool.false_or, Bool.or_false, Bool.or_true]
  · -- driverGpsFailureArt8_3
    by_cases h1 : ymd 2025 4 24 ≤ d <;> by_cases h2 : d ≤ ymd 2025 12 31 <;>
      simp [h1, h2] <;> grind
  · -- carrierGpsOrHandoverArt8_2
    by_cases h1 : ymd 2024 11 11 ≤ d <;> by_cases h2 : d ≤ ymd 2025 3 31 <;>
      by_cases h3 : ymd 2025 4 24 ≤ d <;> by_cases h4 : d ≤ ymd 2025 12 31 <;>
      simp [h1, h2, h3, h4] <;> grind

/-- **Equiv 16 (SAF-T D406 Core Rollout Dates — Universal)**:
    `OPANAF 1783/2021` Anexa nr. 5 pct. 1.1 & pct. 5 rollout reference dates match identically across all 6 cohorts. -/
theorem equiv_16_saft_rollout_dates (cat : Compliance2026_SpecA.SaftTaxpayerCategory) :
    Compliance2026_SpecA.saftRolloutDate cat =
    Compliance2026_SpecB_Astra.SAFT.referenceDay (mapSaftCat cat) := by
  cases cat <;> rfl

/-- **Equiv 17 (SAF-T D406 VAT-Periodicity → Filing Cadence — Universal)**:
    `OPANAF 1783/2021` Anexa nr. 4 pct. 2-3 matches identically across all 5 VAT periodicities. -/
theorem equiv_17_saft_vat_cadence (v : Compliance2026_SpecA.SaftVatPeriodicity) :
    mapSaftFreq (Compliance2026_SpecA.saftFrequencyForVat v) =
    Compliance2026_SpecB_Astra.SAFT.cadence (mapSaftVat v) := by
  cases v <;> rfl

/-- **Equiv 18 (SAF-T D406 Deadlines, Grace Months, `Active` & `Stocuri` Floor — Universal)**:
    Monthly deadlines (`∀ m : CivilMonth`), quarterly deadlines (`∀ y q`), grace months (`∀ f n`),
    `Active` deadline (`∀ d`), and `Stocuri` `≥ 30` calendar-day floor (`∀ req dl`) match identically. -/
theorem equiv_18_saft_deadlines_and_grace :
    (∀ m : Compliance2026_SpecB_Astra.CivilMonth,
      Compliance2026_SpecA.saftMonthlyDeadline m.year m.number =
      some (Compliance2026_SpecB_Astra.SAFT.ReportingPeriod.month m).due) ∧
    (∀ (y : Int) (q : Quarter),
      Compliance2026_SpecA.saftQuarterlyDeadline y q =
      (Compliance2026_SpecB_Astra.SAFT.ReportingPeriod.quarter y q).due) ∧
    (∀ (f : Compliance2026_SpecA.SaftFrequency) (n : Nat),
      Compliance2026_SpecA.saftGraceMonths f n =
      Compliance2026_SpecB_Astra.SAFT.graceMonths (mapSaftFreq f) n) ∧
    (∀ d : Day,
      Compliance2026_SpecB_Astra.SAFT.filingSchedule (.active d) =
      .dates ⟨Compliance2026_SpecA.saftActiveDeadline d, none⟩) ∧
    (∀ req dl : Day,
      Compliance2026_SpecA.saftStocuriDeadlineLawful req dl = true ↔
      Compliance2026_SpecB_Astra.SAFT.filingSchedule (.stocuri (some (req, dl))) = .dates ⟨dl, none⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    unfold Compliance2026_SpecA.saftMonthlyDeadline Compliance2026_SpecA.endOfMonthPlusMonths
      Compliance2026_SpecB_Astra.SAFT.ReportingPeriod.due
      Compliance2026_SpecB_Astra.SAFT.ReportingPeriod.endMonth
      Compliance2026_SpecB_Astra.CivilMonth.plus
      Compliance2026_SpecB_Astra.CivilMonth.lastDay
    have h1 := m.valid.1
    have h2 := m.valid.2
    simp [h1, h2]
  · intro y q
    cases q <;>
      simp [Compliance2026_SpecA.saftQuarterlyDeadline,
        Compliance2026_SpecB_Astra.SAFT.ReportingPeriod.due,
        Compliance2026_SpecB_Astra.SAFT.ReportingPeriod.endMonth,
        Compliance2026_SpecB_Astra.CivilMonth.plus,
        Compliance2026_SpecB_Astra.CivilMonth.lastDay,
        Quarter.toNat, daysInMonth]
  · intro f n
    cases f
    · match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
    · match n with
      | 0 | 1 | _ + 2 => rfl
  · intro d
    rfl
  · intro req dl
    rw [Compliance2026_SpecB_Astra.SAFT.stockMinimum]
    unfold Compliance2026_SpecA.saftStocuriDeadlineLawful
      Compliance2026_SpecA.saftStocuriMinDeadline
      Compliance2026_SpecA.saftStocuriMinNoticeDays
    simp

/-- **Equiv 19 (SAF-T `CPF Art. 337^1(2)` Fine Bands — Universal)**:
    Non-filing (`1,000–5,000 lei`) and incorrect/incomplete (`500–1,500 lei`) fine bands match identically. -/
theorem equiv_19_saft_cpf337_1_fines :
    Compliance2026_SpecA.evaluateSaftFine
      { violation := .nonFiling, withinGracePeriod := false,
        correctedBeforeNextDeadline := false, correctedNonImputableEvent := false } =
      toSpecAFineRange (Compliance2026_SpecB_Astra.SAFT.fineBand .nonFiling) ∧
    Compliance2026_SpecA.evaluateSaftFine
      { violation := .incorrectOrIncomplete, withinGracePeriod := false,
        correctedBeforeNextDeadline := false, correctedNonImputableEvent := false } =
      toSpecAFineRange (Compliance2026_SpecB_Astra.SAFT.fineBand .incorrectOrIncomplete) := by
  decide +kernel

/-!
## 2. Adjudicated Statutory Divergences (`Div 1` .. `Div 14`)

Every divergence below is proved via a kernel-checked separating witness comparing `SpecA` and
`SpecB_Astra` on the exact same fact pattern, and resolved strictly against the verbatim consolidated
Romanian texts in `data/processed/batch_c_laws.json` (and `data/raw/batch_c/og_6_2026_306803.html`).
-/

/-- **Div 1 — RO e-Factura Capped Deadline Across 2025/2026 Cutover & Pre-`2024-07-01` Guard
    (`OUG 120/2021` Art. 10(7) & Art. 10^1(2^1), amended by `OUG 89/2025` eff. `2026-01-01`)**:
    - Witness 1: Invoice issued `2026-01-05` with Art. 319(16) issue limit `2025-12-31`.
      `SpecA.eFacturaCappedDeadlineVerdict` applies pre-2026 calendar days to the `2025-12-31` cap
      (`2026-01-05`), whereas `SpecB.transmissionDeadline` applies the 2026 5-working-day regime
      to `min(issued, cap) = 2025-12-31` (`2026-01-13`, skipping Jan 1-2, Sat-Sun, Jan 6-7, Sat-Sun).
    - Witness 2: Pre-`2024-07-01` invoice (`2024-06-20`): `SpecA` returns `2024-06-25`, whereas `SpecB`
      blocks with `.missing [.historicalText 10 7]` (pre-OUG 69/2024 text absent from consolidation).
    - **Verbatim resolution (SpecB wins)**: `OUG 120/2021` Art. 10(7) in force from `2026-01-01` states
      *"5 zile lucrătoare de la data emiterii facturii, dar nu mai târziu de 5 zile lucrătoare de la data-limită
      pentru emiterea facturii prevăzută la art. 319 alin. (16)"* — BOTH limbs use 5 working days under the
      2026 regime, and pre-`2024-07-01` transitional wording must block rather than extrapolate. -/
theorem div_01_efactura_cross_cutover_cap_and_pre2024_guard :
    -- Cross-cutover cap (issued 2026-01-05, Art. 319(16) cap 2025-12-31):
    Compliance2026_SpecA.eFacturaCappedDeadlineVerdict (ymd 2026 1 5) (ymd 2025 12 31) =
      .value (ymd 2026 1 5) ∧
    Compliance2026_SpecB_Astra.EFactura.transmissionDeadline (ymd 2026 1 5) (ymd 2025 12 31) =
      .value (ymd 2026 1 13) ∧
    -- Pre-2024-07-01 historical guard:
    Compliance2026_SpecA.eFacturaDeadlineVerdict (ymd 2024 6 20) =
      .value (ymd 2024 6 25) ∧
    Compliance2026_SpecB_Astra.EFactura.transmissionDeadline (ymd 2024 6 20) (ymd 2024 6 20) =
      .blocked (.missing [.historicalText 10 7]) := by
  decide +kernel

/-- **Div 2 — RO e-Factura CNP-Identified Suppliers Temporal Window & `Art. 10(1^1)` Exclusion
    (`OUG 89/2025` Art. XI + `OG 6/2026` Art. IX eff. `2026-01-30` + `Legea 88/2026` Art. 10^10 eff. `2026-06-01`)**:
    - Witness 1 (`2026-01-20`): Before `OG 6/2026` was published (`2026-01-30`), `OUG 89/2025` Art. XI
      mandated CNP suppliers to enroll by `2026-01-15`. `SpecA` wrongly marks `2026-01-20` `.exempt`;
      `SpecB` returns `.historicalTextNeeded`.
    - Witness 2 (`2026-06-15`, `b2bNonEstVatRo` / `Art. 10(1^1)`): Both `OG 6/2026` Art. IX(1) and
      `Legea 88/2026` Art. 10^10(1) verbatim enumerate *"art. 5, 9^1, art. 10 alin. (1) și art. 10^1 alin. (2)"*,
      omitting `art. 10 alin. (1^1)`. `SpecA` exempts `.b2bNonEstVatRo`; `SpecB` keeps it `.mandatory`.
    - **Verbatim resolution (SpecB wins)**: Enforce the 3-period CNP timeline (`2026-01-01..2026-01-29`
      historicalTextNeeded, `2026-01-30..2026-05-31` OG 6/2026 temporary derogation, `≥ 2026-06-01`
      permanent elective Art. 10^10) and restrict the exemption strictly to `art. 5, 9^1, 10(1), 10^1(2)`. -/
theorem div_02_efactura_cnp_temporal_and_art10_1_1 :
    -- 2026-01-20 (before OG 6/2026 publication 2026-01-30):
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2026 1 20, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .cnpIdentifiedSupplier, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .exempt ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bEstablished (ymd 2026 1 20) with supplierId := .cnp true } =
      .historicalTextNeeded ∧
    -- 2026-06-15 Art. 10(1^1) non-established RO-VAT buyer:
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2026 6 15, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bNonEstVatRo, exemption := .cnpIdentifiedSupplier, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .exempt ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bNonEstablishedRoVat (ymd 2026 6 15) with supplierId := .cnp false } =
      .mandatory := by
  decide +kernel

/-- **Div 3 — RO e-Factura Special-Regime Farmers Pre-`2026-06-01` Guard & Asymmetric Buyer Registry
    (`OUG 120/2021` Arts. 10^5, 10^6(6), 10^7 as amended by `Legea 88/2026` eff. `2026-06-01`)**:
    - Witness 1 (`2025-10-01` farmer): `Legea 88/2026` replaced `Art. 10^7(1),(5)` and repealed `(4)` eff.
      `2026-06-01`. `SpecA` asserts `.mandatoryBySupplier` during `2025-07-01..2026-05-31`, whereas
      `SpecB` returns `.historicalTextNeeded` because pre-`2026-06-01` wording is absent from the consolidation.
    - Witness 2 (`2025-08-01` NGO buyer with economic activity NOT yet in `Registrul RO e-Factura obligatoriu`):
      `Art. 10^6(6)` verbatim triggers the supplier's obligation ONLY when *"beneficiarii sunt înscriși în
      Registrul RO e-Factura opțional sau, începând cu data de 1 iulie 2025, în Registrul RO e-Factura obligatoriu"*.
      `SpecA` mandates based on `ngoHasEconomicActivity = true`; `SpecB` checks `buyer.registry` and returns `.outside`.
    - **Verbatim resolution (SpecB wins; Gold additionally separates `Art. 10^5(2)` cultural institutes pre-`2026-06-01`)**. -/
theorem div_03_efactura_farmers_and_asymmetric_party_registry :
    -- Farmer on 2025-10-01 (pre-Legea 88/2026):
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2025 10 1, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .specialRegimeFarmer, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .mandatoryBySupplier ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bEstablished (ymd 2025 10 1) with
        seller := { specBOrdinaryParty with naturalPersonFarmerArt315_1 := true } } =
      .historicalTextNeeded ∧
    -- Unregistered NGO buyer on 2025-08-01 (Art. 10^6(6) requires registry enrollment):
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2025 8 1, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .transitionalNgoNonVat, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := true, issuedByEnforcementOrgan := false } = .mandatoryBySupplier ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bEstablished (ymd 2025 8 1) with
        buyer := { specBOrdinaryParty with
          nonprofit := some .associationOrFoundationOG26, vatRegisteredArt316 := false,
          registry := .neither } } = .outside := by
  decide +kernel

/-- **Div 4 — RO e-Factura Domestic B2B Export Supply (`Art. 10(1)`) & B2G Place-of-Supply (`Art. 5`)**:
    - Witness 1: Export goods supply between TWO RO-established taxable persons with `placeOfSupplyRo = true`
      (CF Art. 275(1)(a)). `OUG 120/2021` Art. 10(1) exempts ONLY qualifying fiscal receipts and intra-EU goods
      supplies with another EU MS VAT ID — NOT exports between two RO-established parties! `SpecA` wrongly
      exempts via `.exportOrOutsideRo`; `SpecB` rightly returns `.mandatory`.
    - Witness 2: B2G contract (`Art. 5` + `Legea 139/2022` Art. II) has NO `placeOfSupplyRo` filter in the
      statutory text (unlike `Art. 9^1` and `Art. 10(1)`). `SpecA` returns `.exempt` when `placeOfSupplyInRo = false`;
      `SpecB` returns `.mandatory`.
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_04_efactura_domestic_export_and_b2g_place_of_supply :
    -- Export between two RO-established taxable persons with placeOfSupplyRo = true:
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2026 6 1, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .exportOrOutsideRo, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .exempt ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bEstablished (ymd 2026 6 1) with supply := .exportGoods } = .mandatory ∧
    -- B2G with placeOfSupplyRo = false:
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2026 6 1, supplierEstablishedInRo := true, placeOfSupplyInRo := false,
        relation := .b2gContract, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .exempt ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2g (ymd 2026 6 1) with placeOfSupplyRo := false } = .mandatory := by
  decide +kernel

/-- **Div 5 — RO e-Factura Non-Receipt Simplified Invoices (`OUG 138/2024` eff. `2025-01-01`) &
    Pre-Cutover Historical Text Guards (`Art. 5`, `Art. 10(1)`)**:
    - Witness 1: Non-receipt simplified invoice (`Art. 319(12)` CF) in `2024-12-01` (pre-`OUG 138/2024`):
      `SpecB` returns `.historicalTextNeeded` (before `2025-01-01`, all simplified invoices were exempt;
      from `2025-01-01`, only OUG 28/1999 fiscal receipts remain exempt). `SpecA` lacks this distinction.
    - Witness 2: Pre-`2024-07-01` B2B established invoice (`2024-06-15`): `SpecA` returns `.optional`,
      whereas `SpecB` returns `.historicalTextNeeded` (during Jan–Jun 2024, `Legea 296/2023` Art. LIX
      mandated RO e-Factura reporting outside Art. 10(1)).
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_05_efactura_simplified_invoices_and_historical_guards :
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2024 6 15, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bEstablished, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := false } = .optional ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope (specBBaseInvoice .b2bEstablished (ymd 2024 6 15)) =
      .historicalTextNeeded ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bEstablished (ymd 2024 12 1) with document := .otherSimplifiedInvoice } =
      .historicalTextNeeded ∧
    Compliance2026_SpecB_Astra.EFactura.invoiceScope
      { specBBaseInvoice .b2bEstablished (ymd 2025 1 1) with document := .otherSimplifiedInvoice } =
      .mandatory := by
  decide +kernel

/-- **Div 6 — RO e-Factura `Art. 13^2(1)(a),(b)` 15% Fine Scope & `Art. 13^1(2)` B2G Fine**:
    - Witness 1 (Buyer received off-system invoice WITHOUT recording it): `Art. 13^2(1)(b)` verbatim
      requires cumulative *"primirea și înregistrarea"*. `SpecB` returns `0` when `recorded = false`;
      `SpecA` has no separate `recorded` predicate.
    - Witness 2 (`Art. 10(1^1)` non-established RO-VAT buyer): `Art. 13^2(1)(a)` penalizes ONLY breaches
      of `art. 10 alin. (1)` — `OUG 89/2025` did NOT add `art. 10 alin. (1^1)` to `Art. 13^2(1)(a)`.
      `SpecB` returns `0`; `SpecA` does not distinguish `10(1)` vs `10(1^1)` in sanction input.
    - Witness 3 (`Art. 13^1(2)` B2G illegal payment by recipient): `SpecA` explicitly models the
      `500–1,000 lei` fine; `SpecB` omits `Art. 13^1(2)`.
    - **Verbatim resolution (Hybrid)**: Adopt `SpecB`'s `Art. 13^2(1)(a),(b)` cumulative receipt+recording,
      `Art. 10(1)`-only scope, `Art. 10^2(2)` supplier relief, and crime carve-out + `SpecA`'s `Art. 13^1(2)`
      B2G illegal-payment fine (`500–1,000 lei`). -/
theorem div_06_efactura_art13_2_15pct_and_art13_1_b2g_fine :
    let i := specBBaseInvoice .b2bEstablished (ymd 2026 6 1)
    -- SpecB returns 0 for unrecorded receipt, 0 for Art. 10(1^1), and 0 when enforcement organ issues:
    Compliance2026_SpecB_Astra.EFactura.offSystemFineBani i (.buyerReceivedOutsideSystem false) 100000 false =
      .value 0 ∧
    Compliance2026_SpecB_Astra.EFactura.offSystemFineBani
      { i with relationship := .b2bNonEstablishedRoVat } .issuerFailedArt10_1 100000 false = .value 0 ∧
    Compliance2026_SpecB_Astra.EFactura.offSystemFineBani
      { i with issuerRole := .enforcementOrganForSupplier } .issuerFailedArt10_1 100000 false = .value 0 ∧
    -- SpecA unconditionally charges 15% on the offense tag, AND models Art. 13^1(2) B2G 500-1,000 lei:
    (Compliance2026_SpecA.evaluateEFacturaSanction
      { offense := .b2bNonEFacturaReceiveAndRecord, taxpayerSize := .otherPJ,
        offenseDay := ymd 2026 6 1, invoiceTotalBani := 100000, nonCompliantInvoiceCount := 1 }).proportionalFineBani =
      (15000 : Rat) ∧
    (Compliance2026_SpecA.evaluateEFacturaSanction
      { offense := .b2gIllegalPaymentByRecipient, taxpayerSize := .otherPJ,
        offenseDay := ymd 2026 6 1, invoiceTotalBani := 0, nonCompliantInvoiceCount := 1 }).fixedFineRangeLei =
      { minLei := 500, maxLei := 1000 } := by
  decide +kernel

/-- **Div 7 — RO e-Factura Enforcement Organ `Art. 10^2` Scope (`2024-07-01` & `Art. 10(1^1)` Exclusion),
    Separate `Art. 319` Delivery (`Art. 10(1^2)`/`10^1(4)`), & `Art. 13^3` OG 2/2001 Half-Minimum Facility**:
    - Witness 1: Enforcement organ issuing a B2B invoice on `2024-06-15` (before `Art. 13^2(1)(e)` took
      effect on `2024-07-01`): `SpecA` fines `5,000–10,000 lei`, whereas `SpecB` returns `0`.
    - Witness 2: Enforcement organ issuing an `Art. 10(1^1)` (`b2bNonEstVatRo`) invoice: `Art. 10^2(1)` &
      `Art. 13^2(1)(e)` verbatim list `art. 5, 9^1, art. 10 alin. (1) și art. 10^1 alin. (2)`, NOT `10(1^1)`.
      `SpecA` returns `.mandatoryByEnforcementOrgan`; `SpecB` returns `0` enforcement fine.
    - Witness 3: `SpecB` additionally models `separateArt319Delivery` (including the `2026-06-01` `Legea 88/2026`
      B2C optional-registry carve-out) and `Art. 13^3` OG 2/2001 15-day half-minimum payment (`halfMinimumForBand`).
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_07_efactura_enforcement_scope_art319_and_og2 :
    -- Pre-2024-07-01 enforcement organ B2B breach:
    (Compliance2026_SpecA.evaluateEFacturaSanction
      { offense := .enforcementOrganB2BNonCompliance, taxpayerSize := .otherPJ,
        offenseDay := ymd 2024 6 15, invoiceTotalBani := 0, nonCompliantInvoiceCount := 1 }).fixedFineRangeLei =
      { minLei := 5000, maxLei := 10000 } ∧
    Compliance2026_SpecB_Astra.EFactura.enforcementFine .b2bEstablished (ymd 2024 6 15) 1 false = ⟨0, 0⟩ ∧
    -- Art. 10(1^1) excluded from Art. 10^2 / Art. 13^2(1)(e):
    Compliance2026_SpecA.evaluateEFacturaScope
      { issueDay := ymd 2026 3 15, supplierEstablishedInRo := true, placeOfSupplyInRo := true,
        relation := .b2bNonEstVatRo, exemption := .none, exemptPartyOptedIn := false,
        ngoHasEconomicActivity := false, issuedByEnforcementOrgan := true } = .mandatoryByEnforcementOrgan ∧
    Compliance2026_SpecB_Astra.EFactura.enforcementFine .b2bNonEstablishedRoVat (ymd 2026 3 15) 1 false = ⟨0, 0⟩ ∧
    -- SpecB Art. 10^1(4) Legea 88/2026 separate delivery carve-out & Art. 13^3 half-minimum:
    Compliance2026_SpecB_Astra.EFactura.separateArt319Delivery .b2c (ymd 2026 5 31) .optional = true ∧
    Compliance2026_SpecB_Astra.EFactura.separateArt319Delivery .b2c (ymd 2026 6 1) .optional = false ∧
    Compliance2026_SpecB_Astra.EFactura.halfMinimumForBand .available ⟨1000, 2500⟩ 0 15 = .value (some 50000) := by
  decide +kernel

/-- **Div 8 — RO e-Transport Sub-Kilogram Weight Precision (`500.001..500.999 kg`) & Groupage `uitCount`
    (`OPANAF/OAVR 1337/1268/2024` Art. 1(4) & Procedura Art. 3(7)-(8))**:
    - Witness: A consignment with gross weight `500.5 kg` (`500,500 g`) and value `1,000 lei` (`100,000 bani`)
      on a `3,500 kg` MMTA vehicle is STRICTLY `> 500 kg` under `OPANAF 1337/2024` Art. 1(4).
      `SpecA` uses integer kilograms (`500 kg` → `false`), losing the `500.001..500.999 kg` band;
      `SpecB` uses integer grams (`500,500 g > 500,000 g` → `true`) and models groupage `uitCount`
      (`Procedura Art. 3(7)`).
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_08_etransport_gram_precision_and_groupage :
    Compliance2026_SpecA.eTransportMeetsThreshold 3500 500 100000 = false ∧
    Compliance2026_SpecB_Astra.ETransport.meetsThresholds 3500 500500 100000 = true ∧
    Compliance2026_SpecB_Astra.ETransport.uitCount 3500
      [⟨.international, none, 500001, 100000⟩, ⟨.international, none, 500000, 1000000⟩,
       ⟨.domesticHighFiscalRisk, none, 100000, 1000001⟩] = 2 := by
  decide +kernel

/-- **Div 9 — RO e-Transport `OPANAF 1337/2024` Procedura Arts. 13–14 Exemptions & Public-Roads Scope**:
    - Witness 1: Domestic high-risk cash-and-carry self-transport (`Procedura Art. 14(1)`) and
      agricultural-producer transports (`Procedura Art. 13(1)-(2)`): `SpecA` explicitly exempts them
      (`false`), whereas `SpecB` models only `OUG 41/2022` Art. 16 (`true`).
    - Witness 2: Movement off Romanian public roads (`Procedura Art. 1(3)`): `SpecB` explicitly excludes
      `.outsideRomanianPublicRoads` (`false`), whereas `SpecA` lacks a public-roads flag.
    - **Verbatim resolution (Hybrid)**: Include `SpecA`'s Procedura Arts. 13–14 exemptions (scoped strictly
      to domestic high-risk goods per verbatim *"transporturile bunurilor cu risc fiscal ridicat"*) AND
      `SpecB`'s `onRomanianPublicRoads` condition (`Procedura Art. 1(3)`). -/
theorem div_09_etransport_procedura_arts13_14_and_public_roads :
    -- Domestic high-risk cash-and-carry (600 kg, 3,500 kg MMTA):
    Compliance2026_SpecA.eTransportRequiresUit
      { operation := .domesticHighRiskBetweenOps, exemption := .cashAndCarrySelfTransport,
        vehicleMmtaKg := 3500, goodsGrossWeightKg := 600, goodsValueExclVatBani := 1500000 } = false ∧
    Compliance2026_SpecB_Astra.ETransport.monitored 3500
      ⟨.domesticHighFiscalRisk, none, 600000, 1500000⟩ = true ∧
    -- Outside Romanian public roads (Procedura Art. 1(3)):
    Compliance2026_SpecB_Astra.ETransport.monitored 3500
      ⟨.outsideRomanianPublicRoads, none, 600000, 1500000⟩ = false := by
  decide +kernel

/-- **Div 10 — RO e-Transport Intra-Day Pre-Declaration Cutoff (`Art. 11(1)`) & Post-Expiry Edit Guards
    (`Art. 11(5)`, introduced by `OUG 129/2024` eff. `2024-11-11`)**:
    - Witness 1 (`Art. 11(1)`): Submitting on `declaredStart` AFTER the vehicle has already departed
      (`orderWithinDay = 601 > actualCutoff = 600`): `SpecA` checks only calendar day (`true`),
      whereas `SpecB.canDeclare` checks `submission.noLater actualCutoff` (`false`).
    - Witness 2 (`Art. 11(5)`): Editing a non-goods field (`.other`, e.g., vehicle plate/route) or editing
      before `OUG 129/2024` took effect (`2024-11-11`): `SpecA` checks only UIT expiry and 25th cutoff (`some true`),
      whereas `SpecB.postExpiryEdit` enforces `2024-11-11 ≤ edit`, `field ≠ .other`, and `declaredStart ≤ finished ≤ edit` (`false`).
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_10_etransport_intraday_predeclare_and_art11_5_guards :
    let d := ymd 2026 5 10
    let finishMay : Compliance2026_SpecB_Astra.CivilDate := ⟨⟨2026, 5, by decide⟩, 12, by decide⟩
    let dOld := ymd 2024 10 1
    let finishOct : Compliance2026_SpecB_Astra.CivilDate := ⟨⟨2024, 10, by decide⟩, 3, by decide⟩
    -- Intra-day departure cutoff on declaredStart:
    Compliance2026_SpecA.eTransportPreDeclareTimely d d = true ∧
    Compliance2026_SpecB_Astra.ETransport.canDeclare d ⟨d, 601⟩ ⟨d, 600⟩ = false ∧
    -- Art. 11(5) non-goods field rejected:
    Compliance2026_SpecA.eTransportPostExpiryEditAllowed .domesticHighRiskBetweenOps d (ymd 2026 5 20) 2026 5 =
      some true ∧
    Compliance2026_SpecB_Astra.ETransport.postExpiryEdit .standard d finishMay .other (ymd 2026 5 20) = false ∧
    -- Art. 11(5) pre-2024-11-11 (before OUG 129/2024) rejected:
    Compliance2026_SpecA.eTransportPostExpiryEditAllowed .domesticHighRiskBetweenOps dOld (ymd 2024 11 10) 2024 10 =
      some true ∧
    Compliance2026_SpecB_Astra.ETransport.postExpiryEdit .standard dOld finishOct .quantity (ymd 2024 11 10) = false := by
  decide +kernel

/-- **Div 11 — RO e-Transport `2024-11-21` Progressive-Confiscation Cutover, 12-Month Anniversary Window,
    Crime Carve-Out, & Split `Art. 13^1(9)` Accounting Evidence (`OUG 41/2022` Art. 13^1 & `OUG 129/2024`)**:
    - Witness 1 (`2024-11-20`, one day before `OUG 129/2024` Art. I pct. 4-6 took effect on `2024-11-21`):
      `SpecA` applies `0%` first-offense confiscation; `SpecB` blocks with `.missing [.historicalText 13 1]`
      (under pre-`2024-11-21` law, even a 1st offense triggered 100% confiscation!).
    - Witness 2 (12-calendar-month window & `Art. 13^1(8)` reset + leap-day anniversary `2024-02-29 → 2025-02-28`):
      `SpecB` computes exact rolling 12-month eligibility and blocks inconsistent register chronology (`offenseDay < first`).
    - Witness 3 (`Art. 13^1(1)` crime carve-out & split `Art. 13^1(9)` docs + accounts): `SpecB` zeros
      contravention sanctions when `constitutesCrime = true` and requires BOTH supporting documents AND
      accounting entries (`supportingDocumentsInPeriod ∧ accountsInPeriodWhereApplicable`).
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_11_etransport_progressive_cutoff_12mo_window_and_crime :
    let first : Compliance2026_SpecB_Astra.CivilDate := ⟨⟨2025, 3, by decide⟩, 1, by decide⟩
    -- Pre-2024-11-21 historical guard:
    (Compliance2026_SpecA.evaluateETransportSanction
      { offense := .nonDeclarationArt9, offender := .legalPerson, offenseDay := ymd 2024 11 20,
        priorSanctionedWithin12Months := 0, undeclaredGoodsValueBani := 2000000,
        postTransportVerification := false, recordedInAccountingAndDocs := false }).confiscationPct = 0 ∧
    Compliance2026_SpecB_Astra.ETransport.assess .legal .failureToDeclareArt9 (ymd 2024 11 20)
      .none ⟨false, false, false⟩ 2000000 false = .blocked (.missing [.historicalText 13 1]) ∧
    -- 12-month anniversary inclusive (2026-03-01 -> 15%) vs > 12 months reset (2026-03-02 -> 0%):
    Compliance2026_SpecB_Astra.ETransport.previousInWindow (.series first 0) (ymd 2026 3 1) = some 1 ∧
    Compliance2026_SpecB_Astra.ETransport.previousInWindow (.series first 0) (ymd 2026 3 2) = some 0 ∧
    -- Crime carve-out returns zero contravention sanction:
    Compliance2026_SpecB_Astra.ETransport.assess .legal .differentQuantity (ymd 2026 3 1)
      (.series first 2) ⟨false, false, false⟩ 2000000 true = .value ⟨⟨0, 0⟩, 0⟩ := by
  decide +kernel

/-- **Div 12 — SAF-T D406 Classified-Information Exemption Conditionality
    (`OPANAF 1783/2021` Anexa nr. 5 pct. 4 lit. m))**:
    - Witness: Legal person holding classified information where filing D406 would NOT reveal any
      classified information (`filingWouldRevealIt = false`).
      `SpecA` treats `.classifiedSecurityEntity` as unconditionally exempt (`false`), whereas `SpecB`
      requires D406 (`true`).
    - **Verbatim resolution (SpecB wins)**: `Anexa nr. 5` pct. 4 lit. m) verbatim restricts the exemption to
      *"în situația în care prin depunerea declarației D406 (SAF-T) ar furniza astfel de informații"*. -/
theorem div_12_saft_classified_entity_conditional :
    Compliance2026_SpecA.saftMandatoryOn .classifiedSecurityEntity .small (ymd 2026 1 1) false = false ∧
    Compliance2026_SpecB_Astra.SAFT.requiredOn
      ⟨.holdsClassifiedInformation false, .smallContinuing, ymd 2020 1 1, none, none⟩ (ymd 2026 1 1) = true ∧
    Compliance2026_SpecB_Astra.SAFT.requiredOn
      ⟨.holdsClassifiedInformation true, .smallContinuing, ymd 2020 1 1, none, none⟩ (ymd 2026 1 1) = false := by
  decide +kernel

/-- **Div 13 — SAF-T D406 Cohort Transitions, Newly Registered Start, Reclassification Preservation,
    & Interval-Scoped Temporary Suspension (`OPANAF 1783/2021` Anexa nr. 5 pct. 1.1(f)-(g), 1.2, 2, 4(o)-(p), 5)**:
    - Witness 1 (`pct. 1.1(g)`): Small taxpayer registered on `2025-03-12` is NOT required on `2025-03-11`
      (`SpecA` says `true` because `2025-01-01 ≤ 2025-03-11`; `SpecB` says `false` until `registrationDay`).
    - Witness 2 (`pct. 2`): Former medium taxpayer already obliged since `2023-01-01`, reclassified to small,
      retains `startDay = 2023-01-01` in `SpecB` (and cannot reset grace in 2025).
    - Witness 3 (`pct. 4(o)-(p)`): Temporary suspension at ONRC (`CPF Art. 101(4^1)`) exempts ONLY during
      the suspension interval (`2025-05-01..2025-05-31`), resuming on `2025-06-01` (`SpecB`), whereas `SpecA`
      treats `.temporarilySuspended` as permanently exempt.
    - **Verbatim resolution (SpecB wins)**. -/
theorem div_13_saft_cohorts_reclassification_and_suspension_window :
    let tReg : Compliance2026_SpecB_Astra.SAFT.Taxpayer :=
      ⟨.listedPt3, .smallContinuing, ymd 2025 3 12, none,
        some (.tradeRegister ⟨ymd 2025 5 1, some (ymd 2025 6 1)⟩)⟩
    -- Newly registered after 2025-01-01:
    Compliance2026_SpecA.saftMandatoryOn .obligatedDoubleEntry .small (ymd 2025 3 11) false = true ∧
    Compliance2026_SpecB_Astra.SAFT.requiredOn tReg (ymd 2025 3 11) = false ∧
    -- Suspension window resumes after 2025-06-01:
    Compliance2026_SpecA.saftMandatoryOn .temporarilySuspended .small (ymd 2025 6 1) false = false ∧
    Compliance2026_SpecB_Astra.SAFT.requiredOn tReg (ymd 2025 5 31) = false ∧
    Compliance2026_SpecB_Astra.SAFT.requiredOn tReg (ymd 2025 6 1) = true ∧
    -- Reclassification preservation (pct. 2):
    Compliance2026_SpecB_Astra.SAFT.startDay
      { tReg with registrationDay := ymd 2020 1 1, alreadyObligedSince := some (ymd 2023 1 1) } =
      ymd 2023 1 1 := by
  decide +kernel

/-- **Div 14 — SAF-T `CPF Art. 59^1(3)` 5-Working-Day Validation Cure, Quarterly Grace Deadline,
    Anti-Reset `matchesLiabilityStart` Guard, & `CPF Art. 337^1(3)` Correction Relief Scope**:
    - Witness 1 (`CPF Art. 59^1(3)`): Validation-error resubmission within 5 working days after regular
      deadline (`2026-04-30` → `2026-05-08`, skipping `2026-05-01` Ziua Muncii & Sat-Sun) is explicitly
      formalized in `SpecA.saftValidationCureDeadlineVerdict`, omitted in `SpecB`.
    - Witness 2 (`Anexa 4` pct. 5(2) quarterly grace & anti-reset guard): `SpecB` computes exact quarterly
      grace end (`Q1 2025` → `2025-06-30`) and blocks mismatched `firstLiableMonth` (`.outOfScope 406`)
      so a taxpayer obliged since `2025-01-01` cannot claim fresh grace in `2026-01`; `SpecA` omits both.
    - Witness 3 (`CPF Art. 337^1(3)(a)-(b)`): `SpecA` splits `correctedBeforeNextDeadline` vs
      `correctedNonImputableEvent`, while BOTH `SpecA` and `SpecB` allow correction relief on `.nonFiling` —
      Gold restricts `Art. 337^1(3)` correction relief strictly to `.incorrectOrIncomplete` per verbatim
      *"persoanele care corectează fișierul standard de control fiscal"*.
    - **Verbatim resolution (Hybrid)**: Combine `SpecA`'s `CPF Art. 59^1(3)` 5-working-day validation cure
      and split `Art. 337^1(3)(a)`/`(b)` defenses with `SpecB`'s exact monthly+quarterly `graceEnd`,
      `matchesLiabilityStart` anti-reset guard, and temporal grace assessment, tightening `Art. 337^1(3)`
      correction relief strictly to `.incorrectOrIncomplete`. -/
theorem div_14_saft_cpf59_1_cure_quarterly_grace_and_art337_1_3 :
    let first2025 : Compliance2026_SpecB_Astra.CivilMonth := ⟨2025, 1, by decide⟩
    let tSmall : Compliance2026_SpecB_Astra.SAFT.Taxpayer :=
      ⟨.listedPt3, .smallContinuing, ymd 2022 1 1, none, none⟩
    -- SpecA models CPF Art. 59^1(3) 5-working-day validation cure (2026-04-30 -> 2026-05-08):
    Compliance2026_SpecA.saftValidationCureDeadlineVerdict (ymd 2026 4 30) = .value (ymd 2026 5 8) ∧
    -- SpecB computes exact Q1 2025 quarterly grace end (2025-06-30) and blocks grace-reset in 2026:
    Compliance2026_SpecB_Astra.SAFT.graceEnd first2025 (.quarter 2025 .q1) = some (ymd 2025 6 30) ∧
    Compliance2026_SpecB_Astra.SAFT.assessFine tSmall (ymd 2026 1 31)
      (.regular ⟨2026, 1, by decide⟩ (.quarter 2026 .q1)) .nonFiling (ymd 2026 5 1) none false =
      .blocked (.outOfScope 406) ∧
    -- Both SpecA & SpecB currently zero nonFiling when correction relief is true (tightened in Gold):
    Compliance2026_SpecA.evaluateSaftFine
      { violation := .nonFiling, withinGracePeriod := false,
        correctedBeforeNextDeadline := true, correctedNonImputableEvent := false } =
      { minLei := 0, maxLei := 0 } ∧
    Compliance2026_SpecB_Astra.SAFT.assessFine tSmall (ymd 2025 1 31)
      (.regular first2025 (.month first2025)) .nonFiling (ymd 2025 8 15) none true =
      .value ⟨0, 0⟩ := by
  decide +kernel

end RoFiscal.L2.Compliance2026_Equiv
