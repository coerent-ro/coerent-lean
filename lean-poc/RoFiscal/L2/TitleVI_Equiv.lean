-- ABOUTME: Blind Equivalence Arbiter comparing Title VI Spec A (Neon) and Spec B (Astra).
-- ABOUTME: Proves universal shared-domain equivalences and kernel-checked separating witnesses for all 15 statutory divergences.

import RoFiscal.L2.TitleVI_SpecA
import RoFiscal.L2.TitleVI_SpecB_Astra

namespace RoFiscal.L2.TitleVI_Equiv

open RoFiscal.Core
open RoFiscal.L2.TitleVI_SpecA
open RoFiscal.BlindTitleVIAstra

/-!
## 0. Shared-Domain Canonical Bridges & Exact `Rat` Helper Lemmas (Zero Mathlib)
-/

/-- Canonical mapping from Spec B's `Kind` to Spec A's corresponding Title VI Cap. I `IncomeKind`. -/
def kindToSpecA : Kind → IncomeKind
  | .dividend    => .dividends
  | .interest    => .interestResident
  | .royalty     => .royaltiesResident
  | .commission  => .commissionsResident
  | .performance => .sportsEntertainment
  | .management  => .managementConsultancy
  | .board       => .foreignLegalPersonDirector
  | .service     => .servicesInRomania
  | .independent => .independentProfessionsInRomania
  | .prize       => .prizesContestsInRomania
  | .liquidation => .liquidationProceeds
  | .fiduciary   => .fiduciaryTransfer

/-- Canonical mapping from Spec B's `Payee` to Spec A's `BeneficiaryKind`. -/
def payeeToSpecA : Payee → BeneficiaryKind
  | .individual  => .naturalPerson
  | .legalEntity => .legalPerson

/-- Canonical mapping from Spec B's `Home` to Spec A's `ResidencyZone`. -/
def homeToSpecA : Home → ResidencyZone
  | .eu           => .euMemberState
  | .eeaOutsideEu => .eeaNonEU
  | .other        => .thirdCountry

/-- Exact `Rat` equivalent of basis points `bps / 10000`. -/
def bpsToRat (bps : Nat) : Rat :=
  (bps : Rat) / 10000

/-- Canonical `Civil` date `2026-07-01` used in shared-domain theorems & witnesses. -/
def jul2026 : Civil := ⟨2026, 7, 1, by decide⟩

/-- Canonical `Civil` date `2026-01-01`. -/
def jan2026 : Civil := ⟨2026, 1, 1, by decide⟩

/-- Canonical valid 2026 `ResidentDoc` presented on `2026-01-01` covering `[2026-01-01, 2027-01-01)`. -/
def validCert2026 : ResidentDoc :=
  ⟨true, ⟨jan2026.serial, some (ymd 2027 1 1)⟩, jan2026, false⟩

private theorem rat_one_sub_pos {r : Rat} (hr : r < 1) : (0 : Rat) < 1 - r := by
  have h : r + (-r) < 1 + (-r) := Rat.add_lt_add_right.mpr hr
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
  exact h

private theorem rat_ne_zero_of_pos {a : Rat} (ha : (0 : Rat) < a) : a ≠ 0 := by
  intro h; rw [h] at ha; exact absurd ha (by decide +kernel)

private theorem bpsToRat_lt_one {bps : Nat} (h : bps < 10000) : bpsToRat bps < 1 := by
  unfold bpsToRat
  have hlt : (bps : Rat) < (10000 : Rat) := Rat.natCast_lt_natCast.mpr h
  have hpos : (0 : Rat) < ((10000 : Rat)⁻¹) := by decide +kernel
  have hmul : (bps : Rat) * (10000 : Rat)⁻¹ < (10000 : Rat) * (10000 : Rat)⁻¹ :=
    Rat.mul_lt_mul_of_pos_right hlt hpos
  have h1 : (10000 : Rat) * (10000 : Rat)⁻¹ = 1 := by decide +kernel
  rw [h1, ← Rat.div_def] at hmul
  exact hmul

private theorem rat_sub_self_mul (x r : Rat) : x - x * r = x * (1 - r) := by
  have h1 : x = x * 1 := (Rat.mul_one x).symm
  conv => lhs; arg 1; rw [h1]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.mul_neg, ← Rat.mul_add]

private theorem buildResult_ron_gross (f : TitleVIFacts) (reg : AppliedRegime) (rate : Rat)
    (hcur : f.paymentCurrency = .RON) (hbear : f.payerBearsTax = false)
    (hr : (0 ≤ rate && rate < 1) = true) :
    ∃ r, buildResult f reg rate 0 = .value r ∧
      r.effectiveRate = rate ∧
      r.taxRonExactBani = (f.agreedAmountMinor : Rat) * rate := by
  unfold buildResult
  simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbear, hcur,
             Nat.zero_min, Nat.sub_zero]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem buildResult_ron_full_exempt (f : TitleVIFacts) (reg : AppliedRegime)
    (hcur : f.paymentCurrency = .RON) (hbear : f.payerBearsTax = false) :
    ∃ r, buildResult f reg rate0Pct f.agreedAmountMinor = .value r ∧
      r.effectiveRate = 0 ∧
      r.taxRonExactBani = 0 := by
  unfold buildResult rate0Pct
  have h0 : (0 ≤ (0 : Rat) && (0 : Rat) < 1) = true := by decide +kernel
  simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbear, hcur,
             Nat.min_self, Nat.sub_self]
  refine ⟨_, rfl, rfl, ?_⟩
  exact Rat.mul_zero _

/-!
## 1. Universal Equivalence Theorems on the Shared Domain
-/

/-- E1: Universal equivalence of `Art. 223(1)(o)` liquidation/capital-reduction taxable excess. -/
theorem equiv_liquidation_taxable_excess (dist contrib : Nat) :
    liquidationTaxableExcessMinor dist contrib = liquidationTaxable dist contrib := rfl

/-- E2: Universal equivalence of `Art. 224(4)(c)` 50% anti-haven income scope across all 12 Title VI kinds. -/
theorem equiv_exposed_to_50pct_scope (k : Kind) :
    (kindToSpecA k).eligibleFor50PctAntiHaven = exposedToFifty k := by
  cases k <;> rfl

/-- E3: Universal equivalence of `Art. 224(4)(c^1)` 10% EU/DTT individual income scope across all 12 Title VI kinds. -/
theorem equiv_individual_10pct_scope (k : Kind) :
    (kindToSpecA k).eligibleFor10PctIndividualEUOrDTT = individualTen k := by
  cases k <;> rfl

/-- E4: Universal equivalence of `Art. 224(5)` monthly D100 declaration/payment deadline for all valid civil dates. -/
theorem equiv_monthly_d100_deadline (c : Civil) (_hm1 : 1 ≤ c.month) (hm12 : c.month ≤ 12) :
    d100DeadlinePaid (c.year : Int) c.month = monthlyDue c := by
  unfold d100DeadlinePaid monthlyDue
  by_cases h12 : c.month = 12
  · rw [h12]
    simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
    have hcast : ((c.year : Int) + 1) = ((c.year + 1 : Nat) : Int) := by omega
    rw [hcast]
  · have hlt : c.month < 12 := Nat.lt_of_le_of_ne hm12 h12
    have hne : (c.month == 12) = false := beq_false_of_ne h12
    simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true]

/-- E5: Universal equivalence of `Art. 231(1)` annual D207 informative return deadline for every income year. -/
theorem equiv_annual_d207_deadline (y : Nat) :
    some (d207AnnualDeadline (y : Int)) = annualReturn231 y true false := by
  unfold d207AnnualDeadline annualReturn231
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
  have hcast : ((y : Int) + 1) = ((y + 1 : Nat) : Int) := by omega
  rw [hcast]

/-- E6: Universal algebraic equivalence of exact `Rat` gross-up (`payerBearsTax` / `Basis.netGuaranteed`):
    for EVERY contractual net `net : Rat` and EVERY rate `r = bps / 10000 < 1`,
    Spec A's `grossUpTax net r = net * r / (1 - r)` and `grossUpGross net r = net + tax`
    equal Spec B's `g = net / (1 - r)`, `tax = g * r`, `paid = g - g * r = net`,
    and satisfy `tax / (net + tax) = r` for all `net > 0`! -/
theorem equiv_grossUp_algebraic_universal (net : Rat) (bps : Nat) (hbps : bps < 10000) :
    let r := bpsToRat bps
    let gB := net / (1 - r)
    grossUpTax net r = gB * r ∧
    grossUpGross net r = gB ∧
    gB - gB * r = net ∧
    (0 < net → grossUpTax net r / (net + grossUpTax net r) = r) := by
  intro r gB
  have hr1 : r < 1 := bpsToRat_lt_one hbps
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos (rat_one_sub_pos hr1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold grossUpTax
    change net * r / (1 - r) = (net / (1 - r)) * r
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm r (1 - r)⁻¹, ← Rat.mul_assoc]
  · exact grossUp_gross_eq_net_div_one_minus_rate net r hr1
  · change (net / (1 - r)) - (net / (1 - r)) * r = net
    rw [rat_sub_self_mul, Rat.div_mul_cancel h1r_ne]
  · intro hnet
    exact grossUp_tax_over_total_eq_rate net r hnet hr1

/-- E7: Universal equivalence of exact BNR FX conversion (`Art. 224(5)`) for 1-unit currency quotes:
    Spec A's `convertFcyMinorToRonBani (major * 100) bnr` equals Spec B's `inBani` output identically! -/
theorem equiv_bnr_fx_conversion_universal (major : Rat) (hNonNeg : 0 ≤ major)
    (bnr : BnrRate) (d : Day) (curr : Nat) :
    inBani d (.foreign curr major (some ⟨curr, d, 1, bnr⟩)) =
      .value (convertFcyMinorToRonBani (major * 100) bnr) := by
  unfold inBani convertFcyMinorToRonBani
  have hNotLt : ¬ (major < 0) := Rat.not_lt.mpr hNonNeg
  have h1ne0 : ((1 : Nat) == 0) = false := by decide +kernel
  simp only [hNotLt, decide_false, h1ne0, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  have h100mul1 : (100 : Rat) * ((1 : Nat) : Rat) = 100 := by decide +kernel
  rw [h100mul1]
  have hfrac : (100 : Rat) * (10000 : Rat)⁻¹ = (100 : Rat)⁻¹ := by decide +kernel
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc major 100 (bnr.ron4 : Rat),
      Rat.mul_comm (100 : Rat) (bnr.ron4 : Rat), ← Rat.mul_assoc major (bnr.ron4 : Rat) 100,
      Rat.mul_assoc (major * (bnr.ron4 : Rat)) 100 (10000 : Rat)⁻¹, hfrac]

/-- E8: Universal equivalence on standard 16% WHT (`Art. 224(4)(d)`):
    for ANY `amountMinor : Nat` and ANY non-dividend Title VI `Kind` paid to a third-country legal entity
    without DTT/EU/anti-haven in 2026 RON (gross basis), Spec A and Spec B produce the EXACT same
    16% rate and exact RON tax `amountMinor * 16 / 100`! -/
theorem equiv_standard_16pct_wht_universal (amountMinor : Nat) (k : Kind) (hk : k ≠ .dividend) :
    let fA : TitleVIFacts := {
      incomeKind := kindToSpecA k
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      hasDTTWithRomania := false
      paymentAccountHasEOI := true
      isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON
      agreedAmountMinor := amountMinor
      payerBearsTax := false
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .other
      residentStateHasDTT := false, accountStateExchanges := some true
      artificialArt11 := some false, certificate := .absent
      treaty := .noApplicableBenefit, eu := .none, declarationMet := some false
      currentDividendCohort := true
    }
    ∃ rA cB,
      evalTitleVI fA = .value rA ∧
      assess fB (.gross k) .gross (.ron amountMinor) = .value cB ∧
      rA.effectiveRate = bpsToRat cB.rateBps ∧
      rA.taxRonExactBani = cB.taxBani ∧
      rA.taxRonExactBani = (amountMinor : Rat) * rate16Pct := by
  have h16eq : rate16Pct = ((1600 : Rat) / 10000) := by decide +kernel
  have h16v : (0 ≤ rate16Pct && rate16Pct < 1) = true := by decide +kernel
  intro fA fB
  have hA_step : evalTitleVI fA = buildResult fA .domesticStandard16PctArt224_4_d rate16Pct 0 := by
    cases k with
    | dividend => exact absurd rfl hk
    | interest | royalty | commission | performance | management | board
    | service | independent | prize | liquidation | fiduciary => rfl
  have hB : assess fB (.gross k) .gross (.ron amountMinor) =
      .value ⟨(amountMinor : Rat), 1600,
              (amountMinor : Rat) * ((1600 : Rat) / 10000),
              (amountMinor : Rat) - (amountMinor : Rat) * ((1600 : Rat) / 10000)⟩ := by
    dsimp only [fB]
    cases k with
    | dividend => exact absurd rfl hk
    | interest | royalty | commission | performance | management | board
    | service | independent | prize | liquidation | fiduciary => rfl
  obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_gross fA .domesticStandard16PctArt224_4_d rate16Pct rfl rfl h16v
  refine ⟨rA, _, hA_step.trans hrA, hB, ?_, ?_, hTax⟩
  · rw [hRate]; exact h16eq
  · rw [hTax, h16eq]

/-- E9: Universal equivalence on 2026 current-cohort dividend WHT (`Art. 224(4)(b)` = 16%):
    for ANY `amountMinor : Nat` paid in 2026 RON (calendar FY, non-interim, no DTT/EU),
    Spec A and Spec B produce the EXACT same 16% rate and exact RON tax `amountMinor * 16 / 100`! -/
theorem equiv_2026_dividend_16pct_universal (amountMinor : Nat) :
    let fA : TitleVIFacts := {
      incomeKind := .dividends
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      hasDTTWithRomania := false
      paymentAccountHasEOI := true
      isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON
      agreedAmountMinor := amountMinor
      payerBearsTax := false
      dividendTiming := { distributionDay := jul2026.serial, payerFY := calendarFY 2026 }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .other
      residentStateHasDTT := false, accountStateExchanges := some true
      artificialArt11 := some false, certificate := .absent
      treaty := .noApplicableBenefit, eu := .none, declarationMet := some false
      currentDividendCohort := true
    }
    ∃ rA cB,
      evalTitleVI fA = .value rA ∧
      assess fB (.gross .dividend) .gross (.ron amountMinor) = .value cB ∧
      rA.effectiveRate = bpsToRat cB.rateBps ∧
      rA.taxRonExactBani = cB.taxBani ∧
      rA.taxRonExactBani = (amountMinor : Rat) * rate16Pct := by
  have h16eq : rate16Pct = ((1600 : Rat) / 10000) := by decide +kernel
  have h16v : (0 ≤ rate16Pct && rate16Pct < 1) = true := by decide +kernel
  intro fA fB
  have hB : assess fB (.gross .dividend) .gross (.ron amountMinor) =
    .value ⟨(amountMinor : Rat), 1600,
            (amountMinor : Rat) * ((1600 : Rat) / 10000),
            (amountMinor : Rat) - (amountMinor : Rat) * ((1600 : Rat) / 10000)⟩ := by
    dsimp only [fB]; rfl
  have hDivRate : dividendDomesticRate { distributionDay := jul2026.serial, payerFY := calendarFY 2026 } = .value rate16Pct := by
    decide +kernel
  have hA_step : evalTitleVI fA = buildResult fA .domesticDividendArt224_4_b rate16Pct 0 := by
    dsimp only [fA]
    unfold evalTitleVI evalNormalTitleVI evalDomesticRate applyDTT
    simp only [IncomeKind.scope, IncomeKind.eligibleFor50PctAntiHaven, SpecificArt229Exemption.applies, hDivRate,
               beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_gross fA .domesticDividendArt224_4_b rate16Pct rfl rfl h16v
  refine ⟨rA, _, hA_step.trans hrA, hB, ?_, ?_, hTax⟩
  · rw [hRate]; exact h16eq
  · rw [hTax, h16eq]

/-- E10: Universal equivalence on 10% EU/DTT individual rate (`Art. 224(4)(c^1)`) with valid Tax Residency Certificate:
    for ANY `amountMinor : Nat` and ANY `Kind` eligible for 10% (`k ≠ .dividend ∧ k ≠ .board`),
    Spec A and Spec B produce the EXACT same 10% rate and exact RON tax `amountMinor * 10 / 100`! -/
theorem equiv_eu_individual_10pct_with_cert_universal (amountMinor : Nat) (k : Kind)
    (hk : individualTen k = true) :
    let fA : TitleVIFacts := {
      incomeKind := kindToSpecA k
      beneficiaryKind := .naturalPerson
      residencyZone := .euMemberState
      hasDTTWithRomania := true
      paymentAccountHasEOI := true
      isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON
      agreedAmountMinor := amountMinor
      payerBearsTax := false
      taxResidencyCert := { presented := some true, certYear := some 2026 }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .individual, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true
      artificialArt11 := some false, certificate := .document validCert2026
      treaty := .noApplicableBenefit, eu := .none, declarationMet := some true
      currentDividendCohort := true
    }
    ∃ rA cB,
      evalTitleVI fA = .value rA ∧
      assess fB (.gross k) .gross (.ron amountMinor) = .value cB ∧
      rA.effectiveRate = bpsToRat cB.rateBps ∧
      rA.taxRonExactBani = cB.taxBani ∧
      rA.taxRonExactBani = (amountMinor : Rat) * rate10Pct := by
  have h10eq : rate10Pct = ((1000 : Rat) / 10000) := by decide +kernel
  have h10v : (0 ≤ rate10Pct && rate10Pct < 1) = true := by decide +kernel
  have hcert : ({ presented := some true, certYear := some 2026 : TaxResidencyEvidence }).validOn 2026 jul2026.serial = some true := by
    decide +kernel
  intro fA fB
  have hB : assess fB (.gross k) .gross (.ron amountMinor) =
      .value ⟨(amountMinor : Rat), 1000,
              (amountMinor : Rat) * ((1000 : Rat) / 10000),
              (amountMinor : Rat) - (amountMinor : Rat) * ((1000 : Rat) / 10000)⟩ := by
    dsimp only [fB]
    cases k with
    | dividend | board => simp [individualTen] at hk
    | interest | royalty | commission | performance | management
    | service | independent | prize | liquidation | fiduciary => rfl
  have hA_step : evalTitleVI fA = buildResult fA .domesticIndividual10PctArt224_4_c1 rate10Pct 0 := by
    cases k with
    | dividend | board => simp [individualTen] at hk
    | interest | royalty | commission | performance | management
    | service | independent | prize | liquidation | fiduciary =>
      dsimp only [fA]
      unfold evalTitleVI evalNormalTitleVI evalDomesticRate applyDTT
      simp only [kindToSpecA, IncomeKind.scope, IncomeKind.eligibleFor50PctAntiHaven,
                 IncomeKind.eligibleFor10PctIndividualEUOrDTT, SpecificArt229Exemption.applies,
                 IncomeKind.isInterestOrRoyalty, IncomeKind.isInterest, IncomeKind.isRoyalty,
                 hcert, Bool.not_true, Bool.and_false, Bool.true_or, Bool.and_true,
                 Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rfl
  obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_gross fA .domesticIndividual10PctArt224_4_c1 rate10Pct rfl rfl h10v
  refine ⟨rA, _, hA_step.trans hrA, hB, ?_, ?_, hTax⟩
  · rw [hRate]; exact h10eq
  · rw [hTax, h10eq]

/-- E11a: Universal equivalence on DTT `min(domestic, treaty)` (`Art. 230(1)-(2)`) for EVERY integer
    treaty rate `0% ≤ pct < 100%` (`Fin 100`): Spec A and Spec B produce the EXACT same effective rate
    `min(16%, pct%)` and identical RON tax! -/
theorem equiv_dtt_min_rate_all_integer_pcts (pct : Fin 100) :
    let capBps : Bps := ⟨pct.val * 100, by omega⟩
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON, agreedAmountMinor := 1000000, payerBearsTax := false
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := some (bpsToRat capBps.val)
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .other
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .verifiedCap capBps
      eu := .none, declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA, assess fB (.gross .royalty) .gross (.ron 1000000) with
     | .value rA, .value cB =>
         rA.effectiveRate == bpsToRat cB.rateBps &&
         rA.taxRonExactBani == cB.taxBani &&
         cB.rateBps == min 1600 capBps.val
     | _, _ => false) = true := by
  decide +kernel +revert

/-- E11b: Universal equivalence on DTT `min(domestic, treaty)` across ANY `amountMinor : Nat`
    for representative DTT caps below, equal to, and above 16% (including 0%, 5%, 10%, 12.5%, 16%, 20%):
    Spec A and Spec B produce the EXACT same effective rate and exact RON tax for EVERY payment amount! -/
theorem equiv_dtt_min_rate_any_amount_universal (amountMinor : Nat) :
    let checkCap (capBps : Nat) (hcap : capBps ≤ 10000) : Prop :=
      let fA : TitleVIFacts := {
        incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
        hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
        paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
        paymentCurrency := .RON, agreedAmountMinor := amountMinor, payerBearsTax := false
        taxResidencyCert := { presented := some true, certYear := some 2026 }
        treatyRate := some (bpsToRat capBps)
      }
      let fB : Facts := {
        eventId := 1, date := jul2026, payee := .legalEntity, home := .other
        residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
        certificate := .document validCert2026, treaty := .verifiedCap ⟨capBps, hcap⟩
        eu := .none, declarationMet := some true, currentDividendCohort := true
      }
      ∃ rA cB,
        evalTitleVI fA = .value rA ∧
        assess fB (.gross .royalty) .gross (.ron amountMinor) = .value cB ∧
        rA.effectiveRate = bpsToRat cB.rateBps ∧
        rA.taxRonExactBani = cB.taxBani ∧
        cB.rateBps = min 1600 capBps
    checkCap 0 (by omega) ∧
    checkCap 500 (by omega) ∧
    checkCap 1000 (by omega) ∧
    checkCap 1250 (by omega) ∧
    checkCap 1600 (by omega) ∧
    checkCap 2000 (by omega) := by
  have hcert : ({ presented := some true, certYear := some 2026 : TaxResidencyEvidence }).validOn 2026 jul2026.serial = some true := by
    decide +kernel
  have hNotDiv : (IncomeKind.royaltiesResident == IncomeKind.dividends) = false := by decide +kernel
  have hNotNat : (BeneficiaryKind.legalPerson == BeneficiaryKind.naturalPerson) = false := by decide +kernel
  have hStep : ∀ (capBps : Nat) (reg : AppliedRegime) (effBps : Nat),
      applyDTT {
        incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
        hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
        paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
        paymentCurrency := .RON, agreedAmountMinor := 0, payerBearsTax := false
        taxResidencyCert := { presented := some true, certYear := some 2026 }
        treatyRate := some (bpsToRat capBps)
      } (some true) .domesticStandard16PctArt224_4_d rate16Pct = .value (reg, bpsToRat effBps) →
      (0 ≤ bpsToRat effBps && bpsToRat effBps < 1) = true →
      ∃ rA, evalTitleVI {
        incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
        hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
        paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
        paymentCurrency := .RON, agreedAmountMinor := amountMinor, payerBearsTax := false
        taxResidencyCert := { presented := some true, certYear := some 2026 }
        treatyRate := some (bpsToRat capBps)
      } = .value rA ∧ rA.effectiveRate = bpsToRat effBps ∧
        rA.taxRonExactBani = (amountMinor : Rat) * bpsToRat effBps := by
    intro capBps reg effBps hDtt hEffValid
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON, agreedAmountMinor := amountMinor, payerBearsTax := false
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := some (bpsToRat capBps)
    }
    have hDtt' : applyDTT fA (some true) .domesticStandard16PctArt224_4_d rate16Pct = .value (reg, bpsToRat effBps) := hDtt
    have hA_step : evalTitleVI fA = buildResult fA reg (bpsToRat effBps) 0 := by
      dsimp only [fA]
      unfold evalTitleVI evalNormalTitleVI evalDomesticRate
      simp only [IncomeKind.scope, IncomeKind.eligibleFor50PctAntiHaven, SpecificArt229Exemption.applies,
                 IncomeKind.isInterestOrRoyalty, IncomeKind.isInterest, IncomeKind.isRoyalty,
                 hcert, hNotDiv, hNotNat, Bool.not_true, Bool.and_false, Bool.false_and,
                 Bool.false_eq_true, ↓reduceIte]
      change (match applyDTT fA (some true) .domesticStandard16PctArt224_4_d rate16Pct with
              | .blocked b => .blocked b
              | .ask _ _ _ => .blocked (.disputed 230)
              | .value (finalReg, finalRate) => buildResult fA finalReg finalRate 0) =
             buildResult fA reg (bpsToRat effBps) 0
      rw [hDtt']
    obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_gross fA reg (bpsToRat effBps) rfl rfl hEffValid
    exact ⟨rA, hA_step.trans hrA, hRate, hTax⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨rA, hrA, hRate, hTax⟩ := hStep 0 .dttMostFavorableArt230 0 (by decide +kernel) (by decide +kernel)
    exact ⟨rA, _, hrA, rfl, hRate, hTax, rfl⟩
  · obtain ⟨rA, hrA, hRate, hTax⟩ := hStep 500 .dttMostFavorableArt230 500 (by decide +kernel) (by decide +kernel)
    exact ⟨rA, _, hrA, rfl, hRate, hTax, rfl⟩
  · obtain ⟨rA, hrA, hRate, hTax⟩ := hStep 1000 .dttMostFavorableArt230 1000 (by decide +kernel) (by decide +kernel)
    exact ⟨rA, _, hrA, rfl, hRate, hTax, rfl⟩
  · obtain ⟨rA, hrA, hRate, hTax⟩ := hStep 1250 .dttMostFavorableArt230 1250 (by decide +kernel) (by decide +kernel)
    exact ⟨rA, _, hrA, rfl, hRate, hTax, rfl⟩
  · obtain ⟨rA, hrA, hRate, hTax⟩ := hStep 1600 .domesticStandard16PctArt224_4_d 1600 (by decide +kernel) (by decide +kernel)
    exact ⟨rA, _, hrA, rfl, hRate, hTax, rfl⟩
  · obtain ⟨rA, hrA, hRate, hTax⟩ := hStep 2000 .domesticStandard16PctArt224_4_d 1600 (by decide +kernel) (by decide +kernel)
    exact ⟨rA, _, hrA, rfl, hRate, hTax, rfl⟩

/-- E12: Universal equivalence on EU Parent-Subsidiary 0% Dividend Exemption (`Art. 229(1)(c)`):
    for ANY `amountMinor : Nat`, qualifying EU parent holding ≥ 10% for ≥ 1 full year
    (`2025-07-01` to `2026-07-01` = 365 days = exact 1-year anniversary), valid cert & declaration,
    Spec A and Spec B BOTH yield `0` tax! -/
theorem equiv_eu_parent_subsidiary_zero_universal (amountMinor : Nat) :
    let oneYrAgo : Civil := ⟨2025, 7, 1, by decide⟩
    let fA : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON, agreedAmountMinor := amountMinor, payerBearsTax := false
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      dividendTiming := { distributionDay := jul2026.serial, payerFY := calendarFY 2026 }
      parentSub := {
        claimed := true, shareNum := 10, shareDen := 100, continuousHoldingDays := some 365
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, payerSubjectToProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .noApplicableBenefit
      eu := .parent ⟨true, true, true, true, some ⟨⟨1000, by decide⟩, oneYrAgo⟩⟩
      declarationMet := some true, currentDividendCohort := true
    }
    ∃ rA cB,
      evalTitleVI fA = .value rA ∧
      assess fB (.gross .dividend) .gross (.ron amountMinor) = .value cB ∧
      rA.effectiveRate = 0 ∧ cB.rateBps = 0 ∧
      rA.taxRonExactBani = 0 ∧ cB.taxBani = 0 := by
  intro oneYrAgo fA fB
  have hB : assess fB (.gross .dividend) .gross (.ron amountMinor) =
    .value ⟨(amountMinor : Rat), 0, (amountMinor : Rat) * ((0 : Rat) / 10000),
            (amountMinor : Rat) - (amountMinor : Rat) * ((0 : Rat) / 10000)⟩ := by
    dsimp only [fB, oneYrAgo]; rfl
  have hPS : evalParentSubExempt .dividends .legalPerson .euMemberState
      (({ presented := some true, certYear := some 2026 : TaxResidencyEvidence }).validOn 2026 jul2026.serial)
      { claimed := true, shareNum := 10, shareDen := 100, continuousHoldingDays := some 365
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, payerSubjectToProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true } 1 = .value true := by
    decide +kernel
  have hNotEea : (ResidencyZone.euMemberState == ResidencyZone.eeaNonEU) = false := by decide +kernel
  have hA_step : evalTitleVI fA = buildResult fA .exemptParentSubArt229_1_c rate0Pct amountMinor := by
    dsimp only [fA]
    unfold evalTitleVI evalNormalTitleVI
    simp only [IncomeKind.scope, IncomeKind.eligibleFor50PctAntiHaven, SpecificArt229Exemption.applies,
               hPS, hNotEea, beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_full_exempt fA .exemptParentSubArt229_1_c rfl rfl
  refine ⟨rA, _, hA_step.trans hrA, hB, hRate, rfl, hTax, ?_⟩
  rw [show ((0 : Rat) / 10000) = 0 by decide +kernel, Rat.mul_zero]

/-- E13: Universal equivalence on EU Interest & Royalties Directive 0% Exemption (`Art. 229(1)(g)` & `Cap. V`):
    for ANY `amountMinor : Nat`, qualifying EU associated company holding ≥ 25% direct for ≥ 2 full years
    (`2024-07-01` to `2026-07-01` = 730 days = exact 2-year anniversary), valid cert, attestation & declaration,
    Spec A and Spec B BOTH yield `0` tax! -/
theorem equiv_eu_interest_royalties_zero_universal (amountMinor : Nat) :
    let twoYrsAgo : Civil := ⟨2024, 7, 1, by decide⟩
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON, agreedAmountMinor := amountMinor, payerBearsTax := false
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      interestRoyalties := {
        claimed := true, directShareNum := 25, directShareDen := 100
        direction := .beneficiaryHoldsPayer, continuousHoldingDays := some 730
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true
        noThirdStatePEInvolved := true, attestationValidAtPayment := some true
        excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true
      }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .noApplicableBenefit
      eu := .interestRoyalty ⟨true, true, true, true, true,
              some (.recipientOwnsPayer ⟨⟨2500, by decide⟩, twoYrsAgo⟩), some true⟩
      declarationMet := some true, currentDividendCohort := true
    }
    ∃ rA cB,
      evalTitleVI fA = .value rA ∧
      assess fB (.gross .royalty) .gross (.ron amountMinor) = .value cB ∧
      rA.effectiveRate = 0 ∧ cB.rateBps = 0 ∧
      rA.taxRonExactBani = 0 ∧ cB.taxBani = 0 := by
  intro twoYrsAgo fA fB
  have hB : assess fB (.gross .royalty) .gross (.ron amountMinor) =
    .value ⟨(amountMinor : Rat), 0, (amountMinor : Rat) * ((0 : Rat) / 10000),
            (amountMinor : Rat) - (amountMinor : Rat) * ((0 : Rat) / 10000)⟩ := by
    dsimp only [fB, twoYrsAgo]; rfl
  have hIR : evalInterestRoyaltiesExempt .royaltiesResident .legalPerson .euMemberState
      (({ presented := some true, certYear := some 2026 : TaxResidencyEvidence }).validOn 2026 jul2026.serial)
      { claimed := true, directShareNum := 25, directShareDen := 100
        direction := .beneficiaryHoldsPayer, continuousHoldingDays := some 730
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true
        noThirdStatePEInvolved := true, attestationValidAtPayment := some true
        excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true } 1 = .value true := by
    decide +kernel
  have hNotDiv : (IncomeKind.royaltiesResident == IncomeKind.dividends) = false := by decide +kernel
  have hA_step : evalTitleVI fA = buildResult fA .exemptInterestRoyaltiesCapV rate0Pct amountMinor := by
    dsimp only [fA]
    unfold evalTitleVI evalNormalTitleVI
    simp only [IncomeKind.scope, IncomeKind.eligibleFor50PctAntiHaven, SpecificArt229Exemption.applies,
               IncomeKind.isInterestOrRoyalty, IncomeKind.isInterest, IncomeKind.isRoyalty, hIR, hNotDiv,
               Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_full_exempt fA .exemptInterestRoyaltiesCapV rfl rfl
  refine ⟨rA, _, hA_step.trans hrA, hB, hRate, rfl, hTax, ?_⟩
  rw [show ((0 : Rat) / 10000) = 0 by decide +kernel, Rat.mul_zero]

/-- E14: Universal equivalence on 50% anti-haven WHT (`Art. 224(4)(c)`) when no DTT/EU conflict applies:
    for ANY `amountMinor : Nat` and ANY `Kind` exposed to 50% (`exposedToFifty k = true`),
    Spec A and Spec B BOTH yield exact 50% (`amountMinor * 50 / 100`)! -/
theorem equiv_anti_haven_50pct_no_dtt_universal (amountMinor : Nat) (k : Kind)
    (hk : exposedToFifty k = true) :
    let fA : TitleVIFacts := {
      incomeKind := kindToSpecA k
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      hasDTTWithRomania := false
      paymentAccountHasEOI := false
      isArtificialTxn := some true
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON
      agreedAmountMinor := amountMinor
      payerBearsTax := false
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .other
      residentStateHasDTT := false, accountStateExchanges := some false
      artificialArt11 := some true, certificate := .absent
      treaty := .noApplicableBenefit, eu := .none, declarationMet := some false
      currentDividendCohort := true
    }
    ∃ rA cB,
      evalTitleVI fA = .value rA ∧
      assess fB (.gross k) .gross (.ron amountMinor) = .value cB ∧
      rA.effectiveRate = bpsToRat cB.rateBps ∧
      rA.taxRonExactBani = cB.taxBani ∧
      rA.taxRonExactBani = (amountMinor : Rat) * rate50Pct := by
  have h50eq : rate50Pct = ((5000 : Rat) / 10000) := by decide +kernel
  have h50v : (0 ≤ rate50Pct && rate50Pct < 1) = true := by decide +kernel
  intro fA fB
  have hB : assess fB (.gross k) .gross (.ron amountMinor) =
      .value ⟨(amountMinor : Rat), 5000,
              (amountMinor : Rat) * ((5000 : Rat) / 10000),
              (amountMinor : Rat) - (amountMinor : Rat) * ((5000 : Rat) / 10000)⟩ := by
    dsimp only [fB]
    cases k with
    | dividend | performance | board | prize | fiduciary => simp [exposedToFifty] at hk
    | interest | royalty | commission | management | service | independent | liquidation => rfl
  have hA_step : evalTitleVI fA = buildResult fA .antiHaven50PctArt224_4_c rate50Pct 0 := by
    cases k with
    | dividend | performance | board | prize | fiduciary => simp [exposedToFifty] at hk
    | interest | royalty | commission | management | service | independent | liquidation => rfl
  obtain ⟨rA, hrA, hRate, hTax⟩ := buildResult_ron_gross fA .antiHaven50PctArt224_4_c rate50Pct rfl rfl h50v
  refine ⟨rA, _, hA_step.trans hrA, hB, ?_, ?_, hTax⟩
  · rw [hRate]; exact h50eq
  · rw [hTax, h50eq]

/-- E15: Universal equivalence on `Arts. 225–227` net-regularization eligibility on the shared domain
    (non-Chapter-V interest, residence-state EOI passed cleanly): Spec A's `canOptForNetRegularization`
    matches Spec B's `regulariseNet` admissibility across ALL `(Kind, Payee, Home, hasDTT, homeEOI)` combinations! -/
theorem equiv_net_regularization_shared_domain (k : Kind) (p : Payee) (h : Home)
    (hasDTT homeEOI : Bool) :
    let e : ElectionFacts := ⟨k, p, h, hasDTT, homeEOI, some true, false, true⟩
    let title : NetTitle := if p == .legalEntity then .profitII else .incomeIV
    canOptForNetRegularization (kindToSpecA k) (payeeToSpecA p) (homeToSpecA h) hasDTT homeEOI =
      (match regulariseNet e title 1000 1600 with | .value _ => true | _ => false) := by
  cases k <;> cases p <;> cases h <;> cases hasDTT <;> cases homeEOI <;> decide +kernel

/-!
## 2. Concrete Separating Divergence Witnesses (`D1`–`D15`), Adjudicated Against Verbatim Law

Every theorem below exhibits a concrete statutory scenario where `TitleVI_SpecA` (Neon) and
`RoFiscal.BlindTitleVIAstra` (Astra) produce STRICTLY DIFFERENT verdicts, with the exact verbatim
statutory citation (`fiscal_code_official.json` / `hg_1_2016_norme.json` / `batch_a_acts.json`)
establishing which model is legally right!
-/

/-- **D1 [ASTRA SpecB RIGHT — `HG 1/2016 Titlul VI pct. 18(5)`]**:
    Payer-borne tax (`payerBearsTax = true` / `Basis.netGuaranteed`) with a valid 5% DTT certificate!
    - Verbatim `HG 1/2016 Titlul VI pct. 18(5)`: Title VI domestic rates apply *"atunci când impozitul
      datorat de nerezident este suportat de către plătitorul de venit"* — DTT reduction does NOT apply!
    - Spec A BUG: applies 5% DTT on gross-up (`8400 * 5/95 = 8400/19` bani).
    - Spec B RIGHT: disallows DTT under `pct. 18(5)` and applies domestic 16% gross-up (`8400 * 16/84 = 1600` bani)! -/
theorem div_D1_payer_borne_tax_disallows_dtt :
    let fA : TitleVIFacts := {
      incomeKind := .commissionsResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON, agreedAmountMinor := 8400, payerBearsTax := true
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := some ((5 : Rat) / 100)
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .verifiedCap ⟨500, by decide⟩
      eu := .none, declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == (5 : Rat) / 100 && r.taxRonExactBani == (8400 : Rat) / 19 | _ => false) = true ∧
    (match assess fB (.gross .commission) .netGuaranteed (.ron 8400) with | .value c => c.rateBps == 1600 && c.taxBani == 1600 | _ => false) = true := by
  decide +kernel

/-- **D2 [NEON SpecA RIGHT — `Art. 224(4)(c)` & `HG 1/2016 Titlul VI pct. 9(1)`]**:
    50% anti-haven rate on an artificial transaction paid to a non-EOI account when beneficiary has a valid 5% DTT!
    - Verbatim `HG 1/2016 pct. 9(1)`: 50% applies *"indiferent dacă rezidența persoanei beneficiare ... este
      într-un stat cu care România are încheiată convenție pentru evitarea dublei impuneri sau nu"*.
    - Spec A RIGHT: applies 50% (`5000` bani on `10000` bani), overriding the 5% DTT!
    - Spec B OVER-BLOCKS: returns `.blocked (.disputed 2300102)` (`need .treatyAbusePriority`). -/
theorem div_D2_antiHaven_50pct_overrides_dtt :
    let fA : TitleVIFacts := {
      incomeKind := .managementConsultancy, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentAccountHasEOI := false, isArtificialTxn := some true
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .RON, agreedAmountMinor := 10000, payerBearsTax := false
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := some ((5 : Rat) / 100)
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some false, artificialArt11 := some true
      certificate := .document validCert2026, treaty := .verifiedCap ⟨500, by decide⟩
      eu := .none, declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == rate50Pct && r.taxRonExactBani == 5000 | _ => false) = true ∧
    assess fB (.gross .management) .gross (.ron 10000) = need .treatyAbusePriority := by
  decide +kernel

/-- **D3 [ASTRA SpecB RIGHT — `Art. 224(4)(c)` Missing Bank-Account EOI Status]**:
    When `isArtificialTxn = some true` on an exposed income kind (management), what if it is UNKNOWN
    whether the receiving bank account's jurisdiction has an EOI instrument with Romania?
    - Spec A BUG: `paymentAccountHasEOI` is a plain `Bool` defaulting to `true` -> silently returns 16%!
    - Spec B RIGHT: `accountStateExchanges = none` blocks `need .accountExchange` (`2240403`)! -/
theorem div_D3_unknown_account_eoi_must_block :
    let fA : TitleVIFacts := {
      incomeKind := .managementConsultancy, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      isArtificialTxn := some true, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .other
      residentStateHasDTT := false, accountStateExchanges := none, artificialArt11 := some true
      certificate := .absent, treaty := .noApplicableBenefit, eu := .none
      declarationMet := some false, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == rate16Pct | _ => false) = true ∧
    assess fB (.gross .management) .gross (.ron 10000) = need .accountExchange := by
  decide +kernel

/-- **D4 [NEON SpecA RIGHT — `Art. 224(4)(c^1)`, `Art. 230(2)`, `HG 1/2016 pct. 10(1)-(2)`]**:
    EU/DTT individual receiving royalties WITHOUT presenting a Tax Residency Certificate (`absent`).
    - Verbatim `HG 1/2016 pct. 10(1)-(2)`: 16% (`Art. 224(4)(d)`) applies when *"beneficiarul sumelor
      nu face dovada rezidenței fiscale"*.
    - Spec A RIGHT: without a certificate, falls back to 16% (`1600` bani on `10000` bani)!
    - Spec B BUG: `ordinaryRate` ignores `certificate := .absent` and still grants 10% (`1000` bani)! -/
theorem div_D4_individual_10pct_requires_residency_cert :
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .naturalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentAccountHasEOI := true, isArtificialTxn := some false
      paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := some false }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .individual, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .absent, treaty := .noApplicableBenefit, eu := .none
      declarationMet := some false, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600 | _ => false) = true ∧
    (match assess fB (.gross .royalty) .gross (.ron 10000) with | .value c => c.rateBps == 1000 && c.taxBani == 1000 | _ => false) = true := by
  decide +kernel

/-- **D5 [NEON SpecA RIGHT — `OUG 156/2024 Art. LXV` & `Legea 141/2025 Art. VII(1)(h),(2)`]**:
    2025 dividend (10%), 2025 interim dividend regularized in 2026 (10%), and 2026 modified-FY pre-cutoff dividend (10%)!
    - Verbatim `Legea 141/2025 Art. VII(1)(h),(2)` & `OUG 156/2024 Art. LXV(4)-(5)`: exact statutory 10% rate!
    - Spec A RIGHT: computes exact 10% (`1000` bani on `10000` bani) in ALL three cases!
    - Spec B LIMITATION: blocks 2025 as `.outOfScope 2026` and blocks 2026 non-current cohort as `need .priorDividendRegime`! -/
theorem div_D5_dividend_transitional_regimes_2025_interim_modFY :
    let d2025 : Civil := ⟨2025, 6, 15, by decide⟩
    let mod25 := modifiedFY 2025 7 1 2026 7 1
    let fA_2025 : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentYear := 2025, paymentMonth := 6, paymentDay := d2025.serial
      agreedAmountMinor := 10000, dividendTiming := { distributionDay := d2025.serial, payerFY := calendarFY 2025 }
    }
    let fA_interim25 : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      paymentYear := 2026, paymentMonth := 4, paymentDay := ymd 2026 4 15
      agreedAmountMinor := 10000
      dividendTiming := { distributionDay := ymd 2026 4 15, payerFY := mod25,
                          isInterimDistribution := true, interimFYStartYear := some 2025 }
    }
    let fB_2025 : Facts := {
      eventId := 1, date := d2025, payee := .legalEntity, home := .other
      residentStateHasDTT := false, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .absent, treaty := .noApplicableBenefit, eu := .none
      declarationMet := some false, currentDividendCohort := true
    }
    let fB_interim25 : Facts := {
      fB_2025 with date := ⟨2026, 4, 15, by decide⟩, currentDividendCohort := false
    }
    (match evalTitleVI fA_2025 with | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 1000 | _ => false) = true ∧
    (match evalTitleVI fA_interim25 with | .value r => r.effectiveRate == rate10Pct && r.taxRonExactBani == 1000 | _ => false) = true ∧
    assess fB_2025 (.gross .dividend) .gross (.ron 10000) = .blocked (.outOfScope 2026) ∧
    assess fB_interim25 (.gross .dividend) .gross (.ron 10000) = need .priorDividendRegime := by
  decide +kernel

/-- **D6 [ASTRA SpecB RIGHT — `Art. 229(1)(c)(1)(iv)`, `Art. 255(10)`, Civil Code Art. 2552]**:
    Leap-year holding period: acquiring ≥ 25% on `2024-02-01` and receiving royalties on `2026-01-31`
    is **730 days** (`366 + 364`), which is **1 day SHORT** of the 2-year calendar anniversary `2026-02-01`!
    - Verbatim `Art. 255(10)`: *"o perioadă neîntreruptă de cel puțin 2 ani"* (calendar anniversary, NOT 730 days!).
    - Spec A BUG: `730 < 730` is false -> wrongly grants 0% EU exemption!
    - Spec B RIGHT: `anniversary 2024-02-01 2 = 2026-02-01 > 2026-01-31` -> denies exemption (16%)! -/
theorem div_D6_leap_year_calendar_anniversary_vs_fixed_days :
    let payDay : Civil := ⟨2026, 1, 31, by decide⟩
    let acqDay : Civil := ⟨2024, 2, 1, by decide⟩
    let elapsedDays : Int := payDay.serial - acqDay.serial
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentYear := 2026, paymentMonth := 1, paymentDay := payDay.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      interestRoyalties := {
        claimed := true, directShareNum := 25, directShareDen := 100, continuousHoldingDays := some 730
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true, noThirdStatePEInvolved := true
        attestationValidAtPayment := some true, excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true
      }
    }
    let fB : Facts := {
      eventId := 1, date := payDay, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .noApplicableBenefit
      eu := .interestRoyalty ⟨true, true, true, true, true,
              some (.recipientOwnsPayer ⟨⟨2500, by decide⟩, acqDay⟩), some true⟩
      declarationMet := some true, currentDividendCohort := true
    }
    elapsedDays = 730 ∧
    (match evalTitleVI fA with | .value r => r.effectiveRate == 0 | _ => false) = true ∧
    (match assess fB (.gross .royalty) .gross (.ron 10000) with | .value c => c.rateBps == 1600 | _ => false) = true := by
  decide +kernel

/-- **D7 [ASTRA SpecB RIGHT — `Art. 230(2)` & `Art. 230(4)` Late Certificate Presentation]**:
    Certificate covering 2026 is presented on `2026-08-01` (ONE MONTH AFTER the `2026-07-01` payment!).
    - Verbatim `Art. 230(2)`: certificate must be presented *"în momentul plății venitului"*; otherwise
      domestic WHT (16%) applies at source, and late presentation triggers `Art. 230(4)` refund within prescription!
    - Spec A BUG: lacks presentation-date tracking -> wrongly applies 5% DTT at source!
    - Spec B RIGHT: withholds 16% (`1600` bani) at source AND computes exact `-1100` bani refund via `regulariseTreaty`! -/
theorem div_D7_late_cert_presentation_and_reassessment :
    let aug2026 : Civil := ⟨2026, 8, 1, by decide⟩
    let lateCert : ResidentDoc := { validCert2026 with presented := aug2026 }
    let fA : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := some ((5 : Rat) / 100)
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document lateCert, treaty := .verifiedCap ⟨500, by decide⟩
      eu := .none, declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == (5 : Rat) / 100 && r.taxRonExactBani == 500 | _ => false) = true ∧
    (match assess fB (.gross .interest) .gross (.ron 10000) .atSource with | .value c => c.rateBps == 1600 && c.taxBani == 1600 | _ => false) = true ∧
    regulariseTreaty fB .interest .gross (.ron 10000) aug2026.serial (some true) 1600 = .value (-1100) := by
  decide +kernel

/-- **D8 [NEON SpecA RIGHT (when limit known) — `Art. 259(2)` Partial Arm's-Length Exemption]**:
    100,000 RON EU associated-company royalty with an established 80,000 RON arm's-length value and 5% DTT!
    - Verbatim `Art. 259(2)`: Chapter V exemption applies ONLY to the arm's-length amount (80,000 RON -> 0%);
      the RON 20,000 excess bears domestic withholding of RON 3,200 absent separate relief.
    - Spec B LIMITATION: lacks numeric limit, unconditionally blocks `need .armLengthSplit` (`2590002`)! -/
theorem div_D8_art259_2_partial_arms_length_cap :
    let twoYrsAgo : Civil := ⟨2024, 7, 1, by decide⟩
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := some ((5 : Rat) / 100)
      interestRoyalties := {
        claimed := true, directShareNum := 25, directShareDen := 100, continuousHoldingDays := some 730
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true, noThirdStatePEInvolved := true
        attestationValidAtPayment := some true, excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true
        armsLengthLimitMinor := some 8000000
      }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .verifiedCap ⟨500, by decide⟩
      eu := .interestRoyalty ⟨true, true, true, true, false,
              some (.recipientOwnsPayer ⟨⟨2500, by decide⟩, twoYrsAgo⟩), some true⟩
      declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.appliedRegime == .partialInterestRoyaltiesArmsLengthCap && r.taxRonExactBani == 320000 | _ => false) = true ∧
    assess fB (.gross .royalty) .gross (.ron 10000000) = need .armLengthSplit := by
  decide +kernel

/-- **D9 [NEON SpecA RIGHT — Independent Disqualifier Short-Circuiting (`Art. 229(1)(c)`)]**:
    EU parent company claims Parent-Subsidiary exemption with only **5% shareholding** (`< 10%` hard disqualifier),
    no DTT relief claimed, and `certificate = unknown` (`none`).
    - Spec A RIGHT: hard disqualifier `< 10%` short-circuits missing certificate -> deterministic 16% domestic!
    - Spec B BUG: checks certificate BEFORE checking `< 10%` -> unnecessarily blocks `need .residence`! -/
theorem div_D9_disqualifier_short_circuits_unknown_cert :
    let oneYrAgo : Civil := ⟨2025, 7, 1, by decide⟩
    let fA : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := false, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := none }
      dividendTiming := { distributionDay := jul2026.serial, payerFY := calendarFY 2026 }
      parentSub := {
        claimed := true, shareNum := 5, shareDen := 100, continuousHoldingDays := some 365
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, payerSubjectToProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := false, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .unknown, treaty := .noApplicableBenefit
      eu := .parent ⟨true, true, true, true, some ⟨⟨500, by decide⟩, oneYrAgo⟩⟩
      declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600 | _ => false) = true ∧
    assess fB (.gross .dividend) .gross (.ron 10000) = need .residence := by
  decide +kernel

/-- **D10 [ASTRA SpecB RIGHT — `Art. 230(1)` Unknown Treaty Cap Must Block]**:
    Payee is resident in a DTT state (`hasDTT = true`), presents a valid Tax Residency Certificate,
    but the applicable treaty cap rate has NOT yet been verified (`Treaty.termsUnknown` vs `treatyRate = none`).
    - Spec A BUG: `treatyRate = none` conflates "no benefit" with "unknown treaty rate" -> silently charges 16%!
    - Spec B RIGHT: `Treaty.termsUnknown` blocks `need .treatyTerms` (`2300101`)! -/
theorem div_D10_unknown_treaty_terms_must_block :
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .thirdCountry
      hasDTTWithRomania := true, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      treatyRate := none
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .other
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .termsUnknown, eu := .none
      declarationMet := some true, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == rate16Pct | _ => false) = true ∧
    assess fB (.gross .royalty) .gross (.ron 10000) = need .treatyTerms := by
  decide +kernel

/-- **D11 [ASTRA SpecB RIGHT — `Art. 225(1),(4)` Chapter V Exclusion & Residence-State EOI]**:
    Two statutory errors in Spec A's `canOptForNetRegularization` caught by Spec B:
    1. Verbatim `Art. 225(1)` explicitly excludes Chapter V interest (*"cu excepția dobânzilor care intră
       sub incidența prevederilor cap. V"*): Spec A allows net regularization; Spec B blocks `.outOfScope 225`!
    2. Verbatim `Art. 225(4)` tests EOI of the **state of residence** (NOT the receiving bank account):
       an EEA legal person without DTT whose residence state has NO EOI (`homeEOI = false`) but whose
       receiving bank account IS in an EOI state (`paymentAccountHasEOI = true`): Spec A wrongly returns `canRegularizeNet = true`;
       Spec B rightly returns `.blocked (.outOfScope 225)`! -/
theorem div_D11_net_regularization_capV_and_residence_eoi :
    let fA_eea : TitleVIFacts := {
      incomeKind := .interestResident, beneficiaryKind := .legalPerson, residencyZone := .eeaNonEU
      hasDTTWithRomania := false, paymentAccountHasEOI := true, agreedAmountMinor := 10000
    }
    let eB_capV : ElectionFacts := ⟨.interest, .legalEntity, .eu, true, true, some true, true, true⟩
    let eB_noHomeEOI : ElectionFacts := ⟨.interest, .legalEntity, .eeaOutsideEu, false, false, some true, false, true⟩
    (match evalTitleVI fA_eea with | .value r => r.canRegularizeNet | _ => false) = true ∧
    canOptForNetRegularization .interestResident .legalPerson .euMemberState true true = true ∧
    regulariseNet eB_capV .profitII 900 1600 = .blocked (.outOfScope 225) ∧
    regulariseNet eB_noHomeEOI .profitII 900 1600 = .blocked (.outOfScope 225) := by
  decide +kernel

/-- **D12 [SPLIT: NEON SpecA RIGHT on 0-tax FCY short-circuit; ASTRA SpecB RIGHT on multi-unit BNR & day check]**:
    1. On a 0%-exempt EUR dividend without a BNR fixing (`quote = none`), `0 * rate = 0` unconditionally:
       Spec A short-circuits to `0` RON tax; Spec B blocks `need .fixing` (`2240501`)!
    2. On a JPY quote (`units = 100`, `100 JPY = 3.1200 RON` -> `ron4 = 31200`) or wrong fixing day:
       Spec B handles `units = 100` accurately and rejects mismatched `effectiveDay` with `.conflict 2245 2245`,
       whereas Spec A assumes `units = 1` and cannot check `effectiveDay`! -/
theorem div_D12_fx_zero_short_circuit_and_multi_unit_bnr :
    let oneYrAgo : Civil := ⟨2025, 7, 1, by decide⟩
    let fA_zeroEur : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      paymentCurrency := .EUR, agreedAmountMinor := 1000000, bnrRatePrevDayRon4 := none
      taxResidencyCert := { presented := some true, certYear := some 2026 }
      dividendTiming := { distributionDay := jul2026.serial, payerFY := calendarFY 2026 }
      parentSub := {
        claimed := true, shareNum := 10, shareDen := 100, continuousHoldingDays := some 365
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, payerSubjectToProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
    }
    let fB_zeroEur : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .noApplicableBenefit
      eu := .parent ⟨true, true, true, true, some ⟨⟨1000, by decide⟩, oneYrAgo⟩⟩
      declarationMet := some true, currentDividendCohort := true
    }
    let jpyQuote : Fixing := ⟨392, jul2026.serial, 100, ⟨31200, by decide⟩⟩
    (match evalTitleVI fA_zeroEur with | .value r => r.taxRonExactBani == 0 | _ => false) = true ∧
    assess fB_zeroEur (.gross .dividend) .gross (.foreign 978 10000 none) = need .fixing ∧
    inBani jul2026.serial (.foreign 392 1000 (some jpyQuote)) = .value 3120 ∧
    inBani jul2026.serial (.foreign 392 1000 (some { jpyQuote with effectiveDay := jul2026.serial - 1 })) =
      .blocked (.conflict 2245 2245) := by
  decide +kernel

/-- **D13 [NEON SpecA RIGHT — Open-Textured `Art. 229(2)` GAAR & `Art. 260` Abuse `Verdict.ask`]**:
    When an EU Parent-Subsidiary dividend meets all mechanical criteria but genuineness under `Art. 229(2)`
    is undetermined (`isGenuineArrangement = none`):
    - Spec A RIGHT: returns `Verdict.ask (.artificialTransaction 55)` branching between 16% and 0%!
    - Spec B LIMITATION: `genuineArrangement : Bool` cannot represent an open-textured GAAR judgment! -/
theorem div_D13_art229_2_open_textured_gaar_ask :
    let fA : TitleVIFacts := {
      txnId := 55, incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := false, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      dividendTiming := { distributionDay := jul2026.serial, payerFY := calendarFY 2026 }
      parentSub := {
        claimed := true, shareNum := 10, shareDen := 100, continuousHoldingDays := some 365
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, payerSubjectToProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := none
      }
    }
    (evalTitleVI fA).questions = [.artificialTransaction 55] := by
  decide +kernel

/-- **D14 [NEON SpecA RIGHT — `Art. 255(11)-(12)` Contract Attestation vs Separate `Art. 230(2)` Declaration]**:
    For EU Interest & Royalties (`Cap. V`), when a valid Tax Residency Certificate AND the complete `Art. 255(12)`
    contract attestation are presented (`attestedForThisAssessment = some true`), `Art. 255(12)` ALREADY contains
    all 5 statutory declarations (residency, beneficial ownership, tax status, ≥25% holding, 2-year period).
    - Spec A RIGHT: grants 0% exemption without requiring a redundant second self-declaration!
    - Spec B OVER-GATES: blocks `need .euDeclaration` when `declarationMet = none`! -/
theorem div_D14_capV_attestation_suffices_without_extra_declaration :
    let twoYrsAgo : Civil := ⟨2024, 7, 1, by decide⟩
    let fA : TitleVIFacts := {
      incomeKind := .royaltiesResident, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      hasDTTWithRomania := true, paymentYear := 2026, paymentMonth := 7, paymentDay := jul2026.serial
      agreedAmountMinor := 10000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      interestRoyalties := {
        claimed := true, directShareNum := 25, directShareDen := 100, continuousHoldingDays := some 730
        isBeneficialOwner := true, bothEUCompaniesAnnexFormAndTax := true, noThirdStatePEInvolved := true
        attestationValidAtPayment := some true, excludedHybridOrOver50Yr := false, noFraudOrAbuse := some true
      }
    }
    let fB : Facts := {
      eventId := 1, date := jul2026, payee := .legalEntity, home := .eu
      residentStateHasDTT := true, accountStateExchanges := some true, artificialArt11 := some false
      certificate := .document validCert2026, treaty := .noApplicableBenefit
      eu := .interestRoyalty ⟨true, true, true, true, true,
              some (.recipientOwnsPayer ⟨⟨2500, by decide⟩, twoYrsAgo⟩), some true⟩
      declarationMet := none, currentDividendCohort := true
    }
    (match evalTitleVI fA with | .value r => r.effectiveRate == 0 && r.taxRonExactBani == 0 | _ => false) = true ∧
    assess fB (.gross .royalty) .gross (.ron 10000) = need .euDeclaration := by
  decide +kernel

/-- **D15 [ASTRA SpecB RIGHT — `Art. 224(5)` Sentence 4 Exempt Unpaid Dividend & Cap. II `Arts. 235–237`]**:
    1. When an unpaid dividend meets `Art. 229(1)(c)/(c^1)` on the last day of the fiscal year, verbatim
       `Art. 224(5)` sentence 4 states *"Impozitul nu se calculează, nu se reține și nu se plătește"*:
       Spec B returns `.value none` (NO payment/D100 due date!), whereas Spec A still attaches `ymd 2027 1 25`!
    2. Spec B also formalizes Cap. II Representative Office Tax (`Arts. 235–237`: `18,000 RON/yr` = `150,000 bani/mo`
       proportional to active months, annual Feb 28/29 due date, 30-day establishment/dissolution rule), omitted in Spec A! -/
theorem div_D15_unpaid_dividend_no_due_date_and_rep_office_tax :
    let nextFY : Civil := ⟨2027, 1, 1, by decide⟩
    let fA_exempt : TitleVIFacts := {
      incomeKind := .dividends, beneficiaryKind := .legalPerson, residencyZone := .euMemberState
      agreedAmountMinor := 5000000, taxResidencyCert := { presented := some true, certYear := some 2026 }
      dividendTiming := { distributionDay := ymd 2026 3 1 }
      parentSub := {
        claimed := true, shareNum := 10, shareDen := 100, continuousHoldingDays := some 365
        qualifyingLegalForm := true, beneficiarySubjectToCorpTax := true
        beneficiaryNotThirdStateResident := true, payerSubjectToProfitTax := true
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
    }
    evalUnpaidDividendYearEnd fA_exempt (calendarFY 2026) 0 0 = .value (0, ymd 2027 1 25) ∧
    unpaidDividendDue nextFY (some true) = .value none ∧
    officeTax 1 12 = .value 1800000 ∧
    officeTax 7 9 = .value 450000 := by
  decide +kernel

end RoFiscal.L2.TitleVI_Equiv
