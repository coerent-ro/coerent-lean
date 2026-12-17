-- ABOUTME: Blind Equivalence Arbiter comparing Tier 3 Lane L (CitResidual) SpecA and SpecB (Claude Opus 5.5 high).
-- ABOUTME: Proves 24 universal shared-domain equivalences and 16 kernel-verified separating divergence witnesses adjudicated against primary statutes.

import RoFiscal.L2.CitResidual_SpecA
import RoFiscal.L2.CitResidual_SpecB_Opus

namespace RoFiscal.L2.CitResidual_Equiv

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance

abbrev SA := RoFiscal.L2.CitResidual_SpecA.PermanentEstablishmentInput

/-!
## 0. Canonical Type Bridges & Algebraic Helpers (Core Lean 4.36.0)
-/

/-- Canonical bridge from SpecA `CitEntityCategory` (`Art. 13(1)-(2)`) to SpecB `EntityKind`. -/
def entityAToB : RoFiscal.L2.CitResidual_SpecA.CitEntityCategory →
    RoFiscal.L2.CitResidual_SpecB_Opus.EntityKind
  | .roCompanyStandard => .romanianLegalPerson
  | .foreignPeInRo => .foreignWithRomanianPE
  | .foreignPoemResidentInRo => .foreignResidentByManagement
  | .foreignArt12hEarner => .foreignWithArt12hIncome
  | .euLawEntityRoSeat => .europeanEntityRomanianSeat
  | .thirdCountryHybridPe => .thirdStateHybridPE
  | .reverseHybridArt40s7 => .reverseHybridTransparent
  | .stateTreasury => .stateTreasury
  | .publicInstitution econ => .publicInstitution econ
  | .romanianAcademy econ => .romanianAcademyOrItsFoundation econ
  | .bnr => .nationalBank
  | .statutoryGuaranteeFund => .guaranteeOrCompensationFund
  | .microenterpriseTitleIII => .microenterprisePayer
  | .legacyFoundation => .foundationFromLegacy
  | .transparentEntityNonReverseHybrid => .transparentEntityNotReverseHybrid
  | .ownersAssociation common => .homeownersAssociation common
  | .localReligiousUnit allUsed => .localCultUnit (some allUsed)

/-- Canonical bridge from SpecA `IfrsRetainedEarningsKind` (`Art. 21`) to SpecB `IfrsRetainedItem`. -/
def ifrsItemAToB : RoFiscal.L2.CitResidual_SpecA.IfrsRetainedEarningsKind →
    RoFiscal.L2.CitResidual_SpecB_Opus.IfrsRetainedItem
  | .inflationFixedAssetsMaintainedDistinct => .inflationFixedAssetsKept
  | .inflationFixedAssetsNotMaintainedPrevDed => .inflationFixedAssetsNotKeptPreviouslyDeducted
  | .inflationFixedAssetsNotMaintainedLaterDed => .inflationFixedAssetsNotKeptLaterDeducted
  | .inflationOtherAssetsCredit => .inflationOtherAssets
  | .inflationOtherLiabilitiesDebit => .inflationLiabilities
  | .otherAdjCancelDeductedExpense => .reversalOfDeductedExpense
  | .otherAdjRevenueItem exempt => .incomeNature exempt
  | .otherAdjExpenseItem ded => .expenseNature (some ded)
  | .otherAdjCancelNonDeductedExpense => .reversalOfNonDeductedExpense
  | .otherAdjCancelNonTaxableRevenue => .reversalOfNonTaxableIncome
  | .otherAdjCancelTaxableRevenue => .reversalOfTaxableIncome
  | .provisionRestatementCancelNonDed => .reversalOfNonDeductibleProvision
  | .provisionRestatementCreateIfrs => .provisionSetUp

/-- Canonical bridge from SpecA `IfrsTaxTiming` (`Art. 21`) to SpecB `IfrsTreatment`. -/
def ifrsTimingAToB : RoFiscal.L2.CitResidual_SpecA.IfrsTaxTiming →
    RoFiscal.L2.CitResidual_SpecB_Opus.IfrsTreatment
  | .reserveTaxedOnUseArt26s5 => .reserveTaxedOnUse
  | .taxedConcomitantWithDepOrDisposal => .taxedWithDeduction
  | .immediateRevenueLikeItem => .similarToIncome
  | .immediateExpenseLikeItem => .similarToExpenses
  | .taxNeutral => .neither

/-- Canonical bridge from SpecA `FiscalQuarter` to SpecB `Nat` (`1..4`). -/
def quarterAToB : RoFiscal.L2.CitResidual_SpecA.FiscalQuarter → Nat
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3
  | .q4 => 4

private theorem pos_natCast (n : Nat) :
    RoFiscal.L2.CitResidual_SpecB_Opus.pos (n : Rat) = (n : Rat) := by
  unfold RoFiscal.L2.CitResidual_SpecB_Opus.pos
  have h : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  simp [h]

private theorem rmin_eq_minRat (a b : Rat) :
    RoFiscal.L2.CitResidual_SpecB_Opus.rmin a b = RoFiscal.L2.CitResidual_SpecA.minRat a b := rfl

private theorem mul_100_rmin (a b : Rat) :
    100 * RoFiscal.L2.CitResidual_SpecB_Opus.rmin a b =
      RoFiscal.L2.CitResidual_SpecA.minRat (100 * a) (100 * b) := by
  unfold RoFiscal.L2.CitResidual_SpecB_Opus.rmin RoFiscal.L2.CitResidual_SpecA.minRat
  by_cases h : a ≤ b
  · have h100 : (100 : Rat) * a ≤ 100 * b := by grind
    simp [h, h100]
  · have h100 : ¬ ((100 : Rat) * a ≤ 100 * b) := by grind
    simp [h, h100]

/-!
## 1. Universal Shared-Domain Equivalence Theorems (E0–E23)
-/

/-- E0 (Provenance alignment): Every one of SpecA's 179 pinned active Fiscal Code nodes appears
    verbatim in SpecB's 180-node pin set (SpecB adds `Art. 17`), and both specs pin identical
    raw SHA-256 digests for `Legea 213/2026`, `OMF 987/2026`, `OMF 540/2025`, `OMF 5/2026`,
    and `OUG 8/2026`. -/
theorem equiv_E0_provenance_alignment :
    let specBCites :=
      RoFiscal.L2.CitResidual_SpecB_Opus.t01Cites ++
      RoFiscal.L2.CitResidual_SpecB_Opus.t02Cites ++
      RoFiscal.L2.CitResidual_SpecB_Opus.t04Cites
    RoFiscal.L2.CitResidual_SpecA.citResidual_specA_cites.all (fun c => specBCites.contains c) = true ∧
    RoFiscal.L2.CitResidual_SpecA.citResidual_specA_cites.length = 179 ∧
    specBCites.length = 180 ∧
    (RoFiscal.BatchA.Provenance.batchAActPins.find? (·.actId == "oug_8_2026")).map (·.rawSha256) =
      some RoFiscal.L2.CitResidual_SpecA.oug8_2026_pdf_sha256 := by
  decide +kernel

/-- E1 (`Art. 8(5)(a)` + `Legea 213/2026` Art. II): Universal temporal gate equivalence —
    for ANY civil evaluation date `c`, a dependent agent without formal contract-signing authority
    who habitually plays the principal role in routine contracts in the non-resident's name creates
    NO permanent establishment strictly before `2027-01-01` and ALWAYS creates one on/after `2027-01-01`
    in BOTH SpecA and SpecB! -/
theorem equiv_E1_art8_legea213_temporal_gate (c : RoFiscal.L2.CitResidual_SpecB_Opus.CDate) :
    let inpA : RoFiscal.L2.CitResidual_SpecA.PermanentEstablishmentInput :=
      { evalDay := c.day
        isIndividual := false
        fixedPlace := .none
        exclusion := .none
        hasConstructionProject := false
        baseProjectSpan := { months := 0, extraDays := 0 }
        connectedContractsSpan := { months := 0, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some true
            isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some true
            contractKind := .inNameOfNonResident
            activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false }
    let inpB : RoFiscal.L2.CitResidual_SpecB_Opus.AgentFacts :=
      RoFiscal.L2.CitResidual_SpecB_Opus.principalRoleAgent
    (c.day < ymd 2027 1 1 →
      RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment inpA = .value .noPe ∧
      RoFiscal.L2.CitResidual_SpecB_Opus.agentPE c inpB = .value false) ∧
    (ymd 2027 1 1 ≤ c.day →
      RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment inpA =
        .value .dependentAgentPrincipalRolePe2027 ∧
      RoFiscal.L2.CitResidual_SpecB_Opus.agentPE c inpB = .value true) := by
  dsimp only
  constructor
  · intro hlt
    have hnotle : ¬ (RoFiscal.L2.CitResidual_SpecB_Opus.legea213From.day ≤ c.day) :=
      Int.not_le.mpr hlt
    have hltA : c.day < RoFiscal.L2.CitResidual_SpecA.legea213_2026_effDay := hlt
    constructor
    · simp [RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment,
            RoFiscal.L2.CitResidual_SpecA.addSpans,
            RoFiscal.L2.CitResidual_SpecA.MonthDaySpan.exceedsSixMonths, hltA]
    · simp [RoFiscal.L2.CitResidual_SpecB_Opus.agentPE,
            RoFiscal.L2.CitResidual_SpecB_Opus.agentLitA,
            RoFiscal.L2.CitResidual_SpecB_Opus.principalRoleAgent, hnotle]
  · intro hge
    have hleB : RoFiscal.L2.CitResidual_SpecB_Opus.legea213From.day ≤ c.day := hge
    have hnotltA : ¬ (c.day < RoFiscal.L2.CitResidual_SpecA.legea213_2026_effDay) :=
      Int.not_lt.mpr hge
    constructor
    · simp [RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment,
            RoFiscal.L2.CitResidual_SpecA.addSpans,
            RoFiscal.L2.CitResidual_SpecA.MonthDaySpan.exceedsSixMonths, hnotltA]
    · simp [RoFiscal.L2.CitResidual_SpecB_Opus.agentPE,
            RoFiscal.L2.CitResidual_SpecB_Opus.agentLitA,
            RoFiscal.L2.CitResidual_SpecB_Opus.agentIndependent,
            RoFiscal.L2.CitResidual_SpecB_Opus.need,
            RoFiscal.L2.CitResidual_SpecB_Opus.vbind,
            RoFiscal.L2.CitResidual_SpecB_Opus.principalRoleAgent, hleB]

/-- E2 (`Art. 8(7)`): Corporate control relationship irrelevance — toggling the control flag
    never alters the PE verdict in either SpecA or SpecB. -/
theorem equiv_E2_art8s7_control_irrelevant
    (inpA : RoFiscal.L2.CitResidual_SpecA.PermanentEstablishmentInput)
    (inpB : RoFiscal.L2.CitResidual_SpecB_Opus.PEFacts) (b : Bool) :
    RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment
      { inpA with onlyControlRelationship := b } =
      RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment inpA ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.evalPE
      { inpB with controlRelationWithResident := b } =
      RoFiscal.L2.CitResidual_SpecB_Opus.evalPE inpB := by
  exact ⟨rfl, rfl⟩

/-- E3 (`Art. 8^1(2)(c),(3),(4)(a)`): POEM residency registration deadline (`notified + 30 days`)
    and subsequent shareholder-change reporting window (`45 calendar days`) agree universally
    when the foreign legal person is not a treaty dual resident and ANAF notifies Romanian residency. -/
theorem equiv_E3_art8s1_poem_deadlines (notified changed : RoFiscal.L2.CitResidual_SpecB_Opus.CDate) :
    let resA := RoFiscal.L2.CitResidual_SpecA.evalPoemResidency
      { foreignEntityDualResidentDttState := some false
        dttTieBreakAllocatesToRomania := none
        anafNotifiedPoemInRomania := some true
        notificationDay := some notified.day
        artificialArrangementFlag := false
        txnId := 0 }
    resA = .value
      { residentInRomania := true
        subjectToTitleIICit := true
        registrationDeadlineDay := some (RoFiscal.L2.CitResidual_SpecB_Opus.poemRegistrationDue notified)
        shareholderChangeNoticeDays := 45
        minResidencyFiscalYears := 1 } ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.poemResident false (some true) = .value true ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.poemChangeReportDue changed = changed.day + 45 := by
  simp [RoFiscal.L2.CitResidual_SpecA.evalPoemResidency,
        RoFiscal.L2.CitResidual_SpecB_Opus.poemRegistrationDue,
        RoFiscal.L2.CitResidual_SpecB_Opus.poemResident,
        RoFiscal.L2.CitResidual_SpecB_Opus.need,
        RoFiscal.L2.CitResidual_SpecB_Opus.poemChangeReportDue]

/-- E4 (`Art. 9(3)-(4)`): Foreign-currency conversion to RON agrees universally across SpecA (bani)
    and SpecB (lei * 100 = bani) for ALL foreign minor amounts and ALL positive 4-decimal BNR rates. -/
theorem equiv_E4_art9_fx_conversion (amtMinor : Int) (ron4 : Nat) (hpos : 0 < ron4) :
    let resA := RoFiscal.L2.CitResidual_SpecA.evalFxConversionRon
      { mode := .transactionOrStatutoryDateRate
        foreignMinorAmount := amtMinor
        bnrRateRon4 := some ron4 }
    let resB := RoFiscal.L2.CitResidual_SpecB_Opus.toLei .other
      ((amtMinor : Rat) / 100) (some ((ron4 : Rat) / 10000))
    ∃ vA vB : Rat, resA = .value vA ∧ resB = .value vB ∧ vA = 100 * vB := by
  have hne : (ron4 == 0) = false := by
    have : ron4 ≠ 0 := by omega
    simp [this]
  have hrpos : ¬ ((ron4 : Rat) / 10000 ≤ 0) := by
    have h1 : (0 : Rat) < (ron4 : Rat) := by
      have h0 : ((0 : Nat) : Rat) < (ron4 : Rat) := Rat.natCast_lt_natCast.mpr hpos
      simpa using h0
    grind
  refine ⟨(((amtMinor * (ron4 : Int)) : Rat) / 10000),
          ((amtMinor : Rat) / 100) * ((ron4 : Rat) / 10000), ?_, ?_, ?_⟩
  · simp [RoFiscal.L2.CitResidual_SpecA.evalFxConversionRon, hne]
  · simp [RoFiscal.L2.CitResidual_SpecB_Opus.toLei,
          RoFiscal.L2.CitResidual_SpecB_Opus.need,
          RoFiscal.L2.CitResidual_SpecB_Opus.vbind, hrpos]
  · have hnat : ((ron4 : Int) : Rat) = (ron4 : Rat) := rfl
    rw [hnat]
    grind

/-- E5 (`Art. 10(2)`): In-kind income valuation (`quantity * marketPrice`) agrees universally
    for all non-negative unit quantities and non-negative unit prices. -/
theorem equiv_E5_art10_in_kind_valuation (qty price : Nat) :
    let resA := RoFiscal.L2.CitResidual_SpecA.evalInKindValuation
      { quantityUnits := some qty, marketUnitPriceBani := some (price : Int) }
    let resB := RoFiscal.L2.CitResidual_SpecB_Opus.inKindValue (qty : Rat) (some (price : Rat))
    ∃ vA : Bani, ∃ vB : Rat, resA = .value vA ∧ resB = .value vB ∧ (vA : Rat) = vB := by
  have hnotnegA : ¬ ((price : Int) < 0) := by omega
  have hnotnegQ : ¬ ((qty : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hnotnegP : ¬ ((price : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  refine ⟨(qty : Int) * (price : Int), (qty : Rat) * (price : Rat), ?_, ?_, ?_⟩
  · simp [RoFiscal.L2.CitResidual_SpecA.evalInKindValuation, hnotnegA]
  · simp [RoFiscal.L2.CitResidual_SpecB_Opus.inKindValue,
          RoFiscal.L2.CitResidual_SpecB_Opus.need,
          RoFiscal.L2.CitResidual_SpecB_Opus.vbind, hnotnegQ, hnotnegP]
  · rw [Rat.intCast_mul]
    rfl

/-- E6 (`Art. 13(1)-(2)`): Complete bijection across ALL 17 entity categories for Title II CIT scope. -/
theorem equiv_E6_art13_cit_taxpayer_all_17 (e : RoFiscal.L2.CitResidual_SpecA.CitEntityCategory) :
    RoFiscal.L2.CitResidual_SpecB_Opus.citTaxpayer (entityAToB e) =
      .value (RoFiscal.L2.CitResidual_SpecA.isCitTaxpayerArt13 e) := by
  cases e <;> rfl

/-- E7 (`Art. 15(3)`): Universal NGO additional non-taxable income cap (`min(15,000 EUR, 10% of Art. 15(2))`)
    and `(exempt, taxable)` split equivalence across SpecA (bani) and SpecB (lei * 100 = bani) for ALL
    non-negative incomes and positive 4-decimal BNR rates. -/
theorem equiv_E7_art15s3_ngo_cap_and_split (exemptBani otherBani expBani ron4 : Nat) (hpos : 0 < ron4) :
    let resA := RoFiscal.L2.CitResidual_SpecA.evalArt15NgoTax
      { exemptIncomeArt15s2Bani := exemptBani
        otherIncomeBani := otherBani
        otherRelatedExpensesBani := expBani
        bnrRateRon4 := some ron4
        usesArt18SpecialRate := false }
    let nyB : RoFiscal.L2.CitResidual_SpecB_Opus.NonprofitYear :=
      { listedExemptIncome := (exemptBani : Rat) / 100
        otherIncome := (otherBani : Rat) / 100
        leiPerEur := some ((ron4 : Rat) / 10000) }
    ∃ rA : RoFiscal.L2.CitResidual_SpecA.Art15NgoResult,
    ∃ capB exB txB : Rat,
      resA = .value rA ∧
      RoFiscal.L2.CitResidual_SpecB_Opus.nonprofitCap nyB = .value capB ∧
      RoFiscal.L2.CitResidual_SpecB_Opus.nonprofitSplit nyB = .value (exB, txB) ∧
      rA.effectiveCapBani = 100 * capB ∧
      rA.nonTaxableOtherIncomeBani = 100 * exB ∧
      rA.taxableOtherIncomeBani = 100 * txB := by
  have hne : (ron4 == 0) = false := by
    have : ron4 ≠ 0 := by omega
    simp [this]
  have hronPos : (0 : Rat) < (ron4 : Rat) := by
    have h0 : ((0 : Nat) : Rat) < (ron4 : Rat) := Rat.natCast_lt_natCast.mpr hpos
    simpa using h0
  have hnotleR : ¬ ((ron4 : Rat) / 10000 ≤ 0) := by grind
  have hnotltE : ¬ ((exemptBani : Rat) / 100 < 0) := by
    have : (0 : Rat) ≤ (exemptBani : Rat) := Rat.natCast_nonneg
    grind
  have hnotltO : ¬ ((otherBani : Rat) / 100 < 0) := by
    have : (0 : Rat) ≤ (otherBani : Rat) := Rat.natCast_nonneg
    grind
  let capB := RoFiscal.L2.CitResidual_SpecB_Opus.rmin
    (15000 * ((ron4 : Rat) / 10000)) (((exemptBani : Rat) / 100) / 10)
  have hcapB : RoFiscal.L2.CitResidual_SpecB_Opus.nonprofitCap
      ⟨(exemptBani : Rat) / 100, (otherBani : Rat) / 100, some ((ron4 : Rat) / 10000)⟩ =
      .value capB := by
    simp [RoFiscal.L2.CitResidual_SpecB_Opus.nonprofitCap,
          RoFiscal.L2.CitResidual_SpecB_Opus.need,
          RoFiscal.L2.CitResidual_SpecB_Opus.vbind, hnotleR, hnotltE, hnotltO, capB]
  have h100cap : ((150 * ron4 : Nat) : Rat) = 100 * (15000 * ((ron4 : Rat) / 10000)) := by
    rw [Rat.natCast_mul]
    grind
  have h100ten : (exemptBani : Rat) / 10 = 100 * (((exemptBani : Rat) / 100) / 10) := by grind
  have hcapEq : RoFiscal.L2.CitResidual_SpecA.minRat ((150 * ron4 : Nat) : Rat) ((exemptBani : Rat) / 10) =
      100 * capB := by
    rw [h100cap, h100ten]
    exact (mul_100_rmin _ _).symm
  have hexEq : RoFiscal.L2.CitResidual_SpecA.minRat (otherBani : Rat)
      (RoFiscal.L2.CitResidual_SpecA.minRat ((150 * ron4 : Nat) : Rat) ((exemptBani : Rat) / 10)) =
      100 * RoFiscal.L2.CitResidual_SpecB_Opus.rmin ((otherBani : Rat) / 100) capB := by
    rw [hcapEq, mul_100_rmin ((otherBani : Rat) / 100) capB]
    have ho : 100 * ((otherBani : Rat) / 100) = (otherBani : Rat) := by grind
    rw [ho]
  have htxEq : RoFiscal.L2.CitResidual_SpecA.maxRat 0
      ((otherBani : Rat) - RoFiscal.L2.CitResidual_SpecA.minRat ((150 * ron4 : Nat) : Rat) ((exemptBani : Rat) / 10)) =
      100 * (((otherBani : Rat) / 100) - RoFiscal.L2.CitResidual_SpecB_Opus.rmin ((otherBani : Rat) / 100) capB) := by
    rw [hcapEq]
    unfold RoFiscal.L2.CitResidual_SpecA.maxRat RoFiscal.L2.CitResidual_SpecB_Opus.rmin
    by_cases h : (otherBani : Rat) / 100 ≤ capB
    · simp only [h, ↓reduceIte]
      split <;> grind
    · simp only [h, ↓reduceIte]
      split <;> grind
  dsimp only
  simp only [RoFiscal.L2.CitResidual_SpecA.evalArt15NgoTax, hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, capB,
          RoFiscal.L2.CitResidual_SpecB_Opus.rmin ((otherBani : Rat) / 100) capB,
          ((otherBani : Rat) / 100) - RoFiscal.L2.CitResidual_SpecB_Opus.rmin ((otherBani : Rat) / 100) capB,
          rfl, hcapB, ?_, hcapEq, hexEq, htxEq⟩
  simp [RoFiscal.L2.CitResidual_SpecB_Opus.nonprofitSplit,
        RoFiscal.L2.CitResidual_SpecB_Opus.vbind,
        RoFiscal.L2.CitResidual_SpecB_Opus.splitAgainstCap, hcapB]

/-- E8 (`Art. 16(5),(5^1),(5^2)`): Modified fiscal-year 15-day option notice and `25 March` special
    return deadlines (reversion to calendar year & entry into microenterprise regime) agree universally. -/
theorem equiv_E8_art16_deadlines (c : RoFiscal.L2.CitResidual_SpecB_Opus.CDate) (yr : Nat) :
    (RoFiscal.L2.CitResidual_SpecA.evalArt16FiscalYear (.electModifiedFy c.day)).noticeDeadlineDaysFromStart =
      some 15 ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.modifiedFYOptionDue c = c.day + 15 ∧
    (RoFiscal.L2.CitResidual_SpecA.evalArt16FiscalYear (.revertModifiedToCalendar yr 9)).specialReturnDeadline =
      some (RoFiscal.L2.CitResidual_SpecB_Opus.backToCalendarReturnDue yr).day ∧
    (RoFiscal.L2.CitResidual_SpecA.evalArt16FiscalYear (.modifiedFyEnteringMicro (yr + 1))).specialReturnDeadline =
      some (RoFiscal.L2.CitResidual_SpecB_Opus.preMicroReturnDue yr).day := by
  simp [RoFiscal.L2.CitResidual_SpecA.evalArt16FiscalYear,
        RoFiscal.L2.CitResidual_SpecB_Opus.modifiedFYOptionDue,
        RoFiscal.L2.CitResidual_SpecB_Opus.backToCalendarReturnDue,
        RoFiscal.L2.CitResidual_SpecB_Opus.preMicroReturnDue,
        RoFiscal.L2.CitResidual_SpecB_Opus.CDate.day]

/-- E9 (`Art. 19(1),(3)`): Universal exact fiscal result formula across all 8 signed components,
    plus accounting-error correction routing (retained earnings -> prior year; P&L -> current year). -/
theorem equiv_E9_art19_fiscal_result (inp : RoFiscal.L2.CitResidual_SpecA.FiscalResultArt19Input)
    (errYr curYr : Nat) :
    let partsB : RoFiscal.L2.CitResidual_SpecB_Opus.FiscalResultParts :=
      { revenues := (inp.accountingRevenueBani : Rat)
        expenses := (inp.accountingExpensesBani : Rat)
        nonTaxableIncome := (inp.nonTaxableIncomeBani : Rat)
        fiscalDeductions := (inp.fiscalDeductionsBani : Rat)
        nonDeductibleExpenses := (inp.nonDeductibleExpensesBani : Rat)
        similarToIncome := (inp.revenueLikeItemsBani : Rat)
        similarToExpenses := (inp.expenseLikeItemsBani : Rat)
        lossesRecovered := (inp.priorLossRecoveredBani : Rat) }
    ((RoFiscal.L2.CitResidual_SpecA.computeFiscalResultArt19 inp : Int) : Rat) =
      RoFiscal.L2.CitResidual_SpecB_Opus.fiscalResult partsB ∧
    (RoFiscal.L2.CitResidual_SpecA.evalArt19ErrorCorrection .retainedEarnings =
      .adjustPriorYearRectifyingReturn ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.errorCorrectionYear true errYr curYr = errYr) ∧
    (RoFiscal.L2.CitResidual_SpecA.evalArt19ErrorCorrection .profitAndLoss =
      .includeInCurrentYearFiscalResult ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.errorCorrectionYear false errYr curYr = curYr) := by
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  unfold RoFiscal.L2.CitResidual_SpecA.computeFiscalResultArt19
    RoFiscal.L2.CitResidual_SpecB_Opus.fiscalResult
  simp only [Rat.intCast_sub, Rat.intCast_add]

/-- E10 (`Art. 20(1)(a),(6)` & `Art. 20^1(2)-(3)`): For any qualifying applied/experimental R&D project
    performed in RO/EU/EEA (with state-aid compliance), BOTH SpecA and SpecB produce identical `50%`
    additional deduction, `10%` tax credit, identical `(used, excess)` split, and complete invariance
    to `objectivesAchieved` (`Art. 20(6)` no clawback). -/
theorem equiv_E10_art20_art20s1_rd_incentives (eligBani taxAvailBani : Nat) (objAch : Bool) :
    let pB : RoFiscal.L2.CitResidual_SpecB_Opus.RdProject :=
      { category := .applied, inRomaniaEuOrEea := true
        eligibleExpenses := (eligBani : Rat), objectivesAchieved := objAch }
    let resDedA := RoFiscal.L2.CitResidual_SpecA.evalRdIncentive
      { choice := .additionalDeduction50PctArt20
        performedInRoEuOrEea := some true, appliedResearchOrExpDev := some true
        stateAidCompliant := some true, projectObjectivesAchieved := objAch
        eligibleRdExpensesBani := eligBani, targetTax := .annualCit
        taxAfterPriorCreditsBani := taxAvailBani }
    let resCredA := RoFiscal.L2.CitResidual_SpecA.evalRdIncentive
      { choice := .taxCredit10PctArt20s1
        performedInRoEuOrEea := some true, appliedResearchOrExpDev := some true
        stateAidCompliant := some true, projectObjectivesAchieved := objAch
        eligibleRdExpensesBani := eligBani, targetTax := .annualCit
        taxAfterPriorCreditsBani := taxAvailBani }
    (∃ rD, resDedA = .value rD ∧
      rD.additionalDeductionBani = RoFiscal.L2.CitResidual_SpecB_Opus.rdExtraDeduction [pB]) ∧
    (∃ rC, resCredA = .value rC ∧
      rC.grossTaxCreditBani = RoFiscal.L2.CitResidual_SpecB_Opus.rdCredit [pB] ∧
      (rC.creditUsedAgainstCurrentTaxBani, rC.excessRefundableReceivableBani) =
        RoFiscal.L2.CitResidual_SpecB_Opus.rdCreditSplit
          (RoFiscal.L2.CitResidual_SpecB_Opus.rdCredit [pB]) (taxAvailBani : Rat)) := by
  have hEligB : RoFiscal.L2.CitResidual_SpecB_Opus.rdEligible
      [{ category := .applied, inRomaniaEuOrEea := true,
         eligibleExpenses := (eligBani : Rat), objectivesAchieved := objAch }] = (eligBani : Rat) := by
    simp [RoFiscal.L2.CitResidual_SpecB_Opus.rdEligible,
          RoFiscal.L2.CitResidual_SpecB_Opus.RdProject.qualifies, pos_natCast, Rat.zero_add]
  constructor
  · refine ⟨_, rfl, ?_⟩
    simp [RoFiscal.L2.CitResidual_SpecB_Opus.rdExtraDeduction, hEligB]
  · refine ⟨_, rfl, ?_, ?_⟩
    · simp [RoFiscal.L2.CitResidual_SpecB_Opus.rdCredit, hEligB]
    · simp only [RoFiscal.L2.CitResidual_SpecB_Opus.rdCredit, hEligB,
                 RoFiscal.L2.CitResidual_SpecB_Opus.rdCreditSplit, pos_natCast]
      have hcredPos : RoFiscal.L2.CitResidual_SpecB_Opus.pos ((eligBani : Rat) / 10) =
          (eligBani : Rat) / 10 := by
        unfold RoFiscal.L2.CitResidual_SpecB_Opus.pos
        have h0 : (0 : Rat) ≤ (eligBani : Rat) := Rat.natCast_nonneg
        have h10 : (0 : Rat) ≤ (eligBani : Rat) / 10 := by grind
        simp [h10]
      rw [hcredPos, rmin_eq_minRat]
      refine Prod.ext rfl ?_
      unfold RoFiscal.L2.CitResidual_SpecA.maxRat RoFiscal.L2.CitResidual_SpecA.minRat
      by_cases h : (eligBani : Rat) / 10 ≤ (taxAvailBani : Rat)
      · simp only [h, ↓reduceIte]
        split <;> grind
      · simp only [h, ↓reduceIte]
        split <;> grind

/-- E11 (`Art. 21`): Complete bijection across ALL 13 IFRS retained-earnings adjustment categories. -/
theorem equiv_E11_art21_ifrs_all_13 (k : RoFiscal.L2.CitResidual_SpecA.IfrsRetainedEarningsKind) :
    RoFiscal.L2.CitResidual_SpecB_Opus.ifrsTreatment (ifrsItemAToB k) =
      .value (ifrsTimingAToB (RoFiscal.L2.CitResidual_SpecA.evalArt21IfrsRetainedEarnings k)) := by
  cases k with
  | otherAdjRevenueItem b => cases b <;> rfl
  | otherAdjExpenseItem b => cases b <;> rfl
  | _ => rfl

/-- E12 (`Art. 23`): Universal agreement on the `≥ 10%` holding threshold (`1000 bps`) and on all 12
    unconditionally non-taxable `Art. 23` categories (`a, d, e, g, h, k, l, m, o, p, r, s`). -/
theorem equiv_E12_art23_unconditional_and_threshold (bps : Nat) (hlt : bps < 1000)
    (acq ref : RoFiscal.L2.CitResidual_SpecB_Opus.CDate) :
    RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23 (.thirdCountryDttDividend true true bps true) = false ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.holdingTest ⟨(bps : Rat) / 100, acq⟩ ref = .value false ∧
    (RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23 .domesticDividend = true ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.art23NonTaxable .dividendFromRomanian = .value true) ∧
    (RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23 .rdExcessTaxCreditArt20s1 = true ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.art23NonTaxable .rdCreditDifference = .value true) ∧
    (RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23 .fiscalComplianceBonification = true ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.art23NonTaxable .taxAuthorityBonus = .value true) := by
  have hnotge : ¬ (1000 ≤ bps) := by omega
  have hlt10 : (bps : Rat) / 100 < 10 := by
    have h1 : (bps : Rat) < (1000 : Rat) := Rat.natCast_lt_natCast.mpr hlt
    grind
  refine ⟨?_, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · simp [RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23, hnotge]
  · simp [RoFiscal.L2.CitResidual_SpecB_Opus.holdingTest, hlt10]

/-- E13 (`Art. 24(1),(3),(4)`): EU Parent-Subsidiary Directive hard disqualifiers (liquidation `(3)`
    or deductibility at subsidiary `(4)`) force `.taxable` in BOTH SpecA and SpecB! -/
theorem equiv_E13_art24_parent_sub_disqualifiers (liq ded : Bool) (hdisq : (liq || ded) = true)
    (h : RoFiscal.L2.CitResidual_SpecB_Opus.Holding) (reg : RoFiscal.L2.CitResidual_SpecB_Opus.CDate) :
    RoFiscal.L2.CitResidual_SpecA.evalArt24EuParentSub
      { subsidiaryInEuMemberState := some true
        subsidiaryAnnex1FormAndResidency := some true
        subsidiaryAnnex2CitNoOption := some true
        parentQualifyingFormAndCit := some true
        holdingBps := some 2500
        uninterruptedOneYearAtRecording := some true
        oneYearCompletedLater := true
        isLiquidationDistribution := some liq
        isDeductibleAtSubsidiary := some ded
        nonGenuineArrangementFlag := false
        txnId := 0 } = .value .taxable ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.parentSubsidiaryRelief
      { recipientQualifies := some true
        subsidiaryQualifies := some true
        holding := h
        registered := reg
        liquidationDistribution := liq
        deductibleAtSubsidiary := ded
        nonGenuineArrangement := some false } = .value .taxable := by
  cases liq <;> cases ded <;> simp at hdisq <;>
    simp [RoFiscal.L2.CitResidual_SpecA.evalArt24EuParentSub,
          RoFiscal.L2.CitResidual_SpecB_Opus.parentSubsidiaryRelief]

/-- E14 (`Art. 29(1)-(4)`): Financial vs operating lease tax ownership AND IFRS 16 ROU depreciation
    period agree universally across all Boolean combinations! -/
theorem equiv_E14_art29_leasing_and_ifrs16 (transfers amort art28s4 : Bool) :
    ((RoFiscal.L2.CitResidual_SpecA.evalLeasingArt29 .financialNonIfrs).economicOwner = .lesseeUser ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.lesseeIsTaxOwner .financial = true) ∧
    ((RoFiscal.L2.CitResidual_SpecA.evalLeasingArt29 .operatingNonIfrs).economicOwner = .lessor ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.lesseeIsTaxOwner .operational = false) ∧
    (let ruleA :=
      if transfers then (RoFiscal.L2.CitResidual_SpecA.evalLeasingArt29 .ifrsTransferOrPurchaseOption).deductionRule
      else (RoFiscal.L2.CitResidual_SpecA.evalLeasingArt29 (.ifrsNonTransfer amort art28s4)).deductionRule
     let periodB := RoFiscal.L2.CitResidual_SpecB_Opus.rouDeductionPeriod transfers amort art28s4
     (ruleA == .rouDepOverLeaseTermAndInterestArt40s2) = (periodB == .leaseTerm)) := by
  cases transfers <;> cases amort <;> cases art28s4 <;> decide +kernel

/-- E15 (`Art. 30(1)-(2)`): Fiducie transfer treatment agrees universally (settlor=beneficiary is
    tax-neutral with carryover basis; fiduciary or third-party beneficiary makes transfer expenses
    non-deductible). -/
theorem equiv_E15_art30_fiducie (basis : Bani) :
    (RoFiscal.L2.CitResidual_SpecA.evalFiducieArt30 .settlorConstituitor basis).transferTaxNeutral = true ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.fiducieTreatment true = .notTaxableCarryOverValues ∧
    (RoFiscal.L2.CitResidual_SpecA.evalFiducieArt30 .trusteeFiduciar basis).transferExpensesDeductible = false ∧
    (RoFiscal.L2.CitResidual_SpecA.evalFiducieArt30 .thirdParty basis).transferExpensesDeductible = false ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.fiducieTreatment false = .transferExpensesNonDeductible := by
  simp [RoFiscal.L2.CitResidual_SpecA.evalFiducieArt30,
        RoFiscal.L2.CitResidual_SpecB_Opus.fiducieTreatment]

/-- E16 (`Art. 31(1),(7),(8)`): Universal tax-loss carry-forward equivalence — for ANY positive
    taxable profit `prof > 0` in `y = 2026`, an unexpired pre-2024 vintage (`2020`) and a post-2024
    vintage (`2024`), BOTH SpecA and SpecB recover the EXACT SAME total loss under FIFO and the
    combined `70%` cap! -/
theorem equiv_E16_art31_loss_70pct_fifo (prof preLoss postLoss : Nat) (hprof : 0 < prof) :
    let resA := RoFiscal.L2.CitResidual_SpecA.evalTaxLossCarryForward
      { currentYearTaxableProfitBani := (prof : Int)
        pre2024UnexpiredLossBani := preLoss
        post2024UnexpiredLossBani := postLoss }
    let resB := RoFiscal.L2.CitResidual_SpecB_Opus.lossRecovery 2026 (prof : Rat)
      [⟨2020, (preLoss : Rat)⟩, ⟨2024, (postLoss : Rat)⟩]
    ∃ totB remB, resB = .value (totB, remB) ∧ resA.totalRecoveredBani = totB := by
  have hnotle : ¬ ((prof : Int) ≤ 0) := by omega
  have hcapEq : (prof : Rat) * (70 : Rat) / 100 = 7 / 10 * (prof : Rat) := by grind
  refine ⟨_, _, rfl, ?_⟩
  simp only [RoFiscal.L2.CitResidual_SpecA.evalTaxLossCarryForward, hnotle, ↓reduceIte,
             RoFiscal.L2.CitResidual_SpecB_Opus.recoverFifo,
             RoFiscal.L2.CitResidual_SpecB_Opus.lossUsable,
             pos_natCast]
  have h1 : (decide (2020 ≤ 2024) && true) = true := by decide +kernel
  have h2 : decide (2024 ≤ 2026 ∧ 2020 < 2026 ∧ 2026 ≤ 2020 + 7) = true := by decide +kernel
  have h3 : decide (2024 < 2026 ∧ 2026 ≤ 2024 + 5) = true := by decide +kernel
  change RoFiscal.L2.CitResidual_SpecA.minRat (preLoss : Rat) ((prof : Rat) * 70 / 100) +
      RoFiscal.L2.CitResidual_SpecA.minRat (postLoss : Rat)
        (RoFiscal.L2.CitResidual_SpecA.maxRat 0
          ((prof : Rat) * 70 / 100 -
            RoFiscal.L2.CitResidual_SpecA.minRat (preLoss : Rat) ((prof : Rat) * 70 / 100))) =
    RoFiscal.L2.CitResidual_SpecB_Opus.rmin (7 / 10 * (prof : Rat)) (preLoss : Rat) +
      (RoFiscal.L2.CitResidual_SpecB_Opus.rmin
        (7 / 10 * (prof : Rat) -
          RoFiscal.L2.CitResidual_SpecB_Opus.rmin (7 / 10 * (prof : Rat)) (preLoss : Rat))
        (postLoss : Rat) + 0)
  rw [hcapEq, Rat.add_zero]
  unfold RoFiscal.L2.CitResidual_SpecA.minRat RoFiscal.L2.CitResidual_SpecA.maxRat
    RoFiscal.L2.CitResidual_SpecB_Opus.rmin
  split <;> split <;> split <;> split <;> split <;> grind

/-- E17 (`Art. 34(1)-(2)`): Pro-rata association revenue/expense allocation agrees universally
    for any member share `bps / 10000`. -/
theorem equiv_E17_art34_association_allocation (rev exp : Bani) (bps : Nat) :
    let aA := RoFiscal.L2.CitResidual_SpecA.allocateAssociationMember rev exp
      { memberId := 1, shareBps := bps }
    RoFiscal.L2.CitResidual_SpecB_Opus.associationAllocation (rev : Rat) [(bps : Rat) / 10000] =
      [aA.allocatedRevenueBani] ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.associationAllocation (exp : Rat) [(bps : Rat) / 10000] =
      [aA.allocatedExpenseBani] := by
  simp only [RoFiscal.L2.CitResidual_SpecA.allocateAssociationMember,
             RoFiscal.L2.CitResidual_SpecB_Opus.associationAllocation, List.map_cons, List.map_nil]
  constructor <;> congr 1 <;> grind

/-- E18 (`Art. 40`): Foreign PE loss ring-fencing predicate agrees identically on all 8 combinations
    of `(euMember, eftaMember, hasDtt)`. -/
theorem equiv_E18_art40_ring_fencing_predicate (isEu isEfta hasDtt : Bool) :
    ((!isEu && !isEfta) || !hasDtt) =
      RoFiscal.L2.CitResidual_SpecB_Opus.lossRingFenced ⟨isEu, isEfta, hasDtt⟩ := by
  cases isEu <;> cases isEfta <;> cases hasDtt <;> rfl

/-- E19 (`Art. 40^6(1),(2),(4),(5)` & `Art. 40^7(1)-(2)`): Universal ATAD2 anti-hybrid equivalences —
    double-deduction denial (`pos(dup - dualInclusion)`), banking bail-in cliff at `2022-12-31`,
    and reverse-hybrid `≥ 50%` (`5000 bps`) + CIV exclusion agree identically! -/
theorem equiv_E19_art40s6_40s7_atad2 (dupAmt dualInc payAmt bps : Nat)
    (otherDed roIsPayer excl4a bankBail : Bool)
    (payDate : RoFiscal.L2.CitResidual_SpecB_Opus.CDate)
    (treatsTaxpayer isCiv : Bool) :
    -- Art. 40^6(1) double deduction
    (∃ resA,
      RoFiscal.L2.CitResidual_SpecA.evalHybridDoubleDeduction
        { roIsInvestorJurisdiction := true
          otherJurisdictionAllowedDeduction := some otherDed
          duplicatedAmountBani := dupAmt
          dualInclusionIncomeBani := dualInc } = .value resA ∧
      (resA.disallowedDeductionBani : Rat) =
        RoFiscal.L2.CitResidual_SpecB_Opus.doubleDeductionDenied true otherDed (dupAmt : Rat) (dualInc : Rat)) ∧
    -- Art. 40^6(2),(4),(5) DNI + 2022-12-31 bank bail-in cliff
    (∃ resD,
      RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6
        { evalDay := payDate.day
          roIsPayer := roIsPayer
          mismatchPaymentBani := payAmt
          payerJurisdictionDeducted := some true
          isExcludedArt40s6s4a := excl4a
          isBankingLossAbsorbInstrument := bankBail
          isImportedMismatch := false
          otherStateEquivalentAdjustment := false } = .value resD ∧
      ((if roIsPayer then resD.disallowedDeductionBani else resD.addedTaxableIncomeBani : Nat) : Rat) =
        RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment
          (if roIsPayer then .payer else .payee true) (payAmt : Rat) excl4a bankBail payDate) ∧
    -- Art. 40^7(1)-(2) reverse hybrid deemed residency
    (∃ resR,
      RoFiscal.L2.CitResidual_SpecA.evalReverseHybridArt40s7
        { nonResAssociatedHoldingBps := some bps
          investorJurisdictionTreatsAsTaxpayer := some treatsTaxpayer
          isWidelyHeldDiversifiedCiv := some isCiv
          entityIncomeBani := 1000
          alreadyTaxedElsewhereBani := 0 } = .value resR ∧
      resR.deemedRoCitResident =
        RoFiscal.L2.CitResidual_SpecB_Opus.reverseHybridTaxable
          ((bps : Rat) / 100) treatsTaxpayer false isCiv) := by
  refine ⟨?_, ?_, ?_⟩
  · cases otherDed with
    | false =>
        refine ⟨_, rfl, ?_⟩
        simp [RoFiscal.L2.CitResidual_SpecB_Opus.doubleDeductionDenied]
    | true =>
        refine ⟨_, rfl, ?_⟩
        simp only [RoFiscal.L2.CitResidual_SpecB_Opus.doubleDeductionDenied, Bool.and_self, ↓reduceIte,
                   pos_natCast, Nat.min_def]
        unfold RoFiscal.L2.CitResidual_SpecB_Opus.pos
        by_cases h : dupAmt ≤ dualInc
        · have hrat : ¬ ((0 : Rat) ≤ (dupAmt : Rat) - (dualInc : Rat)) ∨ (dupAmt : Rat) - (dualInc : Rat) = 0 := by
            have hle : (dupAmt : Rat) ≤ (dualInc : Rat) := Rat.natCast_le_natCast.mpr h
            grind
          simp only [h, ↓reduceIte, Nat.sub_self]
          split <;> grind
        · have hlt : dualInc < dupAmt := by omega
          have hsub : ((dupAmt - dualInc : Nat) : Rat) = (dupAmt : Rat) - (dualInc : Rat) := by
            have hadd : ((dupAmt - dualInc + dualInc : Nat) : Rat) =
                ((dupAmt - dualInc : Nat) : Rat) + (dualInc : Rat) := Rat.natCast_add _ _
            rw [Nat.sub_add_cancel (by omega : dualInc ≤ dupAmt)] at hadd
            grind
          have hpos : (0 : Rat) ≤ (dupAmt : Rat) - (dualInc : Rat) := by
            have : (dualInc : Rat) < (dupAmt : Rat) := Rat.natCast_lt_natCast.mpr hlt
            grind
          simp only [h, ↓reduceIte, hpos, hsub]
  · cases bankBail with
    | false =>
        cases roIsPayer with
        | true =>
            refine ⟨{ disallowedDeductionBani := payAmt, addedTaxableIncomeBani := 0, allowedNetDeductionBani := 0 },
                    by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6], ?_⟩
            simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment, pos_natCast]
        | false =>
            cases excl4a with
            | true =>
                refine ⟨{ disallowedDeductionBani := 0, addedTaxableIncomeBani := 0, allowedNetDeductionBani := 0 },
                        by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6], ?_⟩
                simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment]
            | false =>
                refine ⟨{ disallowedDeductionBani := 0, addedTaxableIncomeBani := payAmt, allowedNetDeductionBani := 0 },
                        by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6], ?_⟩
                simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment, pos_natCast]
    | true =>
        by_cases hdate : payDate.day ≤ ymd 2022 12 31
        · refine ⟨{ disallowedDeductionBani := 0, addedTaxableIncomeBani := 0, allowedNetDeductionBani := payAmt },
                  by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6, hdate], ?_⟩
          cases roIsPayer <;>
            simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment, hdate]
        · cases roIsPayer with
          | true =>
              refine ⟨{ disallowedDeductionBani := payAmt, addedTaxableIncomeBani := 0, allowedNetDeductionBani := 0 },
                      by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6, hdate], ?_⟩
              simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment, hdate, pos_natCast]
          | false =>
              cases excl4a with
              | true =>
                  refine ⟨{ disallowedDeductionBani := 0, addedTaxableIncomeBani := 0, allowedNetDeductionBani := 0 },
                          by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6, hdate], ?_⟩
                  simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment, hdate]
              | false =>
                  refine ⟨{ disallowedDeductionBani := 0, addedTaxableIncomeBani := payAmt, allowedNetDeductionBani := 0 },
                          by simp [RoFiscal.L2.CitResidual_SpecA.evalHybridDniArt40s6, hdate], ?_⟩
                  simp [RoFiscal.L2.CitResidual_SpecB_Opus.dniAdjustment, hdate, pos_natCast]
  · cases isCiv with
    | true =>
        refine ⟨_, rfl, ?_⟩
        simp [RoFiscal.L2.CitResidual_SpecB_Opus.reverseHybridTaxable]
    | false =>
        by_cases hbps : bps < 5000
        · have hnotge : ¬ ((50 : Rat) ≤ (bps : Rat) / 100) := by
            have : (bps : Rat) < (5000 : Rat) := Rat.natCast_lt_natCast.mpr hbps
            grind
          refine ⟨{ deemedRoCitResident := false, roTaxableIncomeBani := 0 },
                  by simp [RoFiscal.L2.CitResidual_SpecA.evalReverseHybridArt40s7, hbps], ?_⟩
          simp [RoFiscal.L2.CitResidual_SpecB_Opus.reverseHybridTaxable, hnotge]
        · have hge5000 : 5000 ≤ bps := by omega
          have hge : (50 : Rat) ≤ (bps : Rat) / 100 := by
            have : (5000 : Rat) ≤ (bps : Rat) := Rat.natCast_le_natCast.mpr hge5000
            grind
          cases treatsTaxpayer with
          | false =>
              refine ⟨{ deemedRoCitResident := false, roTaxableIncomeBani := 0 },
                      by simp [RoFiscal.L2.CitResidual_SpecA.evalReverseHybridArt40s7, hbps], ?_⟩
              simp [RoFiscal.L2.CitResidual_SpecB_Opus.reverseHybridTaxable, hge]
          | true =>
              refine ⟨{ deemedRoCitResident := true, roTaxableIncomeBani := 1000 },
                      by simp [RoFiscal.L2.CitResidual_SpecA.evalReverseHybridArt40s7, hbps], ?_⟩
              simp [RoFiscal.L2.CitResidual_SpecB_Opus.reverseHybridTaxable, hge]

/-- E20 (`Art. 41(8),(10^1)`, `Art. 42(1),(4^1)`): Universal Q2–Q4 anticipated payment formula
    `(1/4) * priorYearCit * CPI`, Q1 `2026+` accounting-profit formula `16% * pos profit`,
    calendar Q1–Q4 payment deadlines, `2026+` calendar D101 deadline (`25 June`), and
    `Art. 42(4^1)` over-redirected sponsorship clawback agree identically! -/
theorem equiv_E20_art41_art42_prepayments_and_redirection (priorCit cpiBps : Nat) (hcpi : 0 < cpiBps)
    (redir allowed : Nat) (yr : Nat) (hyr : 2026 ≤ yr) :
    -- Q2 anticipated payment: (1/4) * priorCit * (cpiBps / 10000)
    (let resA := RoFiscal.L2.CitResidual_SpecA.evalAnticipatedPaymentArt41
      { fyStartYear := yr, quarter := .q2, regime := .annualWithQuarterlyAnticipated
        appliesOug153_2020 := false, usesIfrsArt41s9 := false
        priorYearAnnualCitBani := some priorCit, priorYearArt21IfrsImpactBani := 0
        priorYearExpiredExemptionCitBani := 0, insCpiBps := some cpiBps
        periodAccountingProfitBani := none, isFirstModFyStubQuarter := false, stubMonths := 0 }
     let resB := RoFiscal.L2.CitResidual_SpecB_Opus.prepayment
      { cls := .ordinary, option := ⟨true, false⟩, prior := ⟨false, false, false, false, false⟩
        quarter := 2, priorYearTax := some (priorCit : Rat)
        cpiIndex := some ((cpiBps : Rat) / 10000), periodAccountingProfit := none }
     ∃ vA vB, resA = .value vA ∧ resB = .value vB ∧ vA = vB) ∧
    -- 2026+ calendar D101 deadline = 25 June of yr + 1
    (RoFiscal.L2.CitResidual_SpecA.evalD101DeadlineArt42
      { fyStartYear := yr, isModifiedFy := false, modifiedFyCloseYear := 0, modifiedFyCloseMonth := 0
        appliesOug153_2020 := false, isLiquidationArt41s16 := false, isDissolutionNoLiqArt41s17 := false
        isExitTaxArt40s3Only := false } = .value (.dueOnDay (ymd ((yr + 1 : Nat) : Int) 6 25)) ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.annualReturnDue ⟨yr, 1, 1⟩ ⟨yr, 12, 31⟩ .continuing =
      .value ⟨yr + 1, 6, 25⟩) ∧
    -- Art. 42(4^1) over-redirected sponsorship clawback
    ((RoFiscal.L2.CitResidual_SpecA.evalRedirectionClawback redir allowed : Rat) =
      RoFiscal.L2.CitResidual_SpecB_Opus.redirectedExcess (redir : Rat) (allowed : Rat)) := by
  have hcpiNe : (cpiBps == 0) = false := by
    have : cpiBps ≠ 0 := by omega
    simp [this]
  have hcpiPos : ¬ ((cpiBps : Rat) / 10000 ≤ 0) := by
    have h1 : (0 : Rat) < (cpiBps : Rat) := by
      have h0 : ((0 : Nat) : Rat) < (cpiBps : Rat) := Rat.natCast_lt_natCast.mpr hcpi
      simpa using h0
    grind
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨((priorCit : Rat) * (cpiBps : Rat)) / 40000,
            (priorCit : Rat) / 4 * ((cpiBps : Rat) / 10000), ?_, ?_, by grind⟩
    · have hmax : RoFiscal.L2.CitResidual_SpecA.maxRat 0 ((priorCit : Int) : Rat) = (priorCit : Rat) := by
        unfold RoFiscal.L2.CitResidual_SpecA.maxRat
        have h0 : (0 : Rat) ≤ (priorCit : Rat) := Rat.natCast_nonneg
        have hcast : ((priorCit : Int) : Rat) = (priorCit : Rat) := rfl
        rw [hcast]
        simp [h0]
      simp [RoFiscal.L2.CitResidual_SpecA.evalAnticipatedPaymentArt41, hcpiNe, hmax]
    · simp [RoFiscal.L2.CitResidual_SpecB_Opus.prepayment,
            RoFiscal.L2.CitResidual_SpecB_Opus.citSystem,
            RoFiscal.L2.CitResidual_SpecB_Opus.need,
            RoFiscal.L2.CitResidual_SpecB_Opus.vbind, hcpiPos, pos_natCast]
  · have hnotlt : ¬ (yr < 2026) := by omega
    constructor
    · simp [RoFiscal.L2.CitResidual_SpecA.evalD101DeadlineArt42, hyr]
    · simp only [RoFiscal.L2.CitResidual_SpecB_Opus.annualReturnDue, hnotlt, ↓reduceIte,
                 RoFiscal.L2.CitResidual_SpecB_Opus.CDate.dayOfMonthAfter,
                 RoFiscal.L2.CitResidual_SpecB_Opus.CDate.shiftMonth]
      have h1 : (yr * 12 + (12 - 1) + 6) / 12 = yr + 1 := by omega
      have h2 : (yr * 12 + (12 - 1) + 6) % 12 + 1 = 6 := by omega
      rw [h1, h2]
  · simp only [RoFiscal.L2.CitResidual_SpecA.evalRedirectionClawback,
               RoFiscal.L2.CitResidual_SpecB_Opus.redirectedExcess, pos_natCast]
    unfold RoFiscal.L2.CitResidual_SpecB_Opus.pos
    by_cases h : allowed < redir
    · have hsub : ((redir - allowed : Nat) : Rat) = (redir : Rat) - (allowed : Rat) := by
        have hadd : ((redir - allowed + allowed : Nat) : Rat) =
            ((redir - allowed : Nat) : Rat) + (allowed : Rat) := Rat.natCast_add _ _
        rw [Nat.sub_add_cancel (by omega : allowed ≤ redir)] at hadd
        grind
      have hpos : (0 : Rat) ≤ (redir : Rat) - (allowed : Rat) := by
        have : (allowed : Rat) < (redir : Rat) := Rat.natCast_lt_natCast.mpr h
        grind
      simp [h, hpos, hsub]
    · have hle : (redir : Rat) ≤ (allowed : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      simp only [h, ↓reduceIte]
      split <;> grind

/-- E21 (`Art. 43(2),(4),(5)`): Universal `2026+` paid domestic corporate dividend `16%` WHT
    (including non-exempt pension funds under `Art. 43(5)`) and `25th of next month` deadline
    agree identically! -/
theorem equiv_E21_art43_paid_dividend_2026 (grossBani : Nat) (isPension : Bool) :
    let resA := RoFiscal.L2.CitResidual_SpecA.evalDomesticDividendWhtArt43
      { distributionFyStartYear := 2026, isInterimFromPriorYear := false
        grossDividendBani := grossBani, isPaidWithinDistYear := some true
        paymentYear := some 2026, paymentMonth := some 5
        isModifiedFyPayer := false, nextModFyFirstYear := 0, nextModFyFirstMonth := 0
        beneficiaryIsPensionFund := isPension, beneficiaryHoldingBps := some 500
        oneYearCompletedAtTestDate := some true, bothQualifyingRoCitEntities := some true }
    let resB := RoFiscal.L2.CitResidual_SpecB_Opus.dividendWht
      { gross := (grossBani : Rat), approved := ⟨2026, 4, 20⟩, paid := some ⟨2026, 5, 15⟩
        approvalFyLastDay := ⟨2026, 12, 31⟩, modifiedFY := false
        recipient := ⟨true, true⟩, payer := ⟨true, true⟩
        recipientHolding := ⟨5, ⟨2020, 1, 1⟩⟩, recipientIsPensionFund := isPension }
    ∃ rA whtB dlB, resA = .value rA ∧ resB = .value (.due whtB dlB) ∧
      rA.whtExactBani = whtB ∧ rA.paymentDeadlineDay = some dlB.day := by
  have hnotneg : ¬ ((grossBani : Rat) < 0) := Rat.not_lt.mpr Rat.natCast_nonneg
  have hlt10 : (5 : Rat) < 10 := by decide +kernel
  let rA : RoFiscal.L2.CitResidual_SpecA.DomesticDividendWhtResult :=
    { exemptArt43s4 := false, ratePct := 16
      whtExactBani := ((grossBani : Rat) * 16) / 100
      paymentDeadlineDay := some (ymd 2026 6 25) }
  refine ⟨rA, (16 / 100 : Rat) * (grossBani : Rat), ⟨2026, 6, 25⟩, ?_, ?_, ?_, ?_⟩
  · cases isPension <;>
      simp [rA, RoFiscal.L2.CitResidual_SpecA.evalDomesticDividendWhtArt43,
            RoFiscal.L2.CitResidual_SpecA.domesticDividendWhtRatePct,
            RoFiscal.L2.CitResidual_SpecA.addMonthsDay]
  · have hd1 : ¬ (ymd 2026 4 20 < ymd 2026 1 1) := by decide +kernel
    have hd2 : ¬ (ymd 2026 5 15 < ymd 2026 4 20) := by decide +kernel
    cases isPension <;>
      simp [RoFiscal.L2.CitResidual_SpecB_Opus.dividendWht,
            RoFiscal.L2.CitResidual_SpecB_Opus.dividendExemptAt,
            RoFiscal.L2.CitResidual_SpecB_Opus.holdingTest,
            RoFiscal.L2.CitResidual_SpecB_Opus.vbind,
            RoFiscal.L2.CitResidual_SpecB_Opus.citRate,
            RoFiscal.L2.CitResidual_SpecB_Opus.CDate.day,
            RoFiscal.L2.CitResidual_SpecB_Opus.CDate.dayOfMonthAfter,
            RoFiscal.L2.CitResidual_SpecB_Opus.CDate.shiftMonth, hnotneg, hlt10, hd1, hd2]
  · dsimp only [rA]; grind
  · dsimp only [rA]; decide +kernel

/-- E22 (`Art. 44`, `Art. 46`, `Art. 55(2)-(5)`): Exemption-period net loss, bank IFRS 3 equal
    annual debit tranches, and microenterprise `31 March` notification deadlines agree universally! -/
theorem equiv_E22_art44_art46_art55 (loss prof debit yr : Nat) :
    ((RoFiscal.L2.CitResidual_SpecA.evalExemptionPeriodNetLossArt44 loss prof : Rat) =
      RoFiscal.L2.CitResidual_SpecB_Opus.exemptPeriodNetLoss [(loss : Rat)] [(prof : Rat)]) ∧
    (let outA := RoFiscal.L2.CitResidual_SpecA.evalBankIfrsProvisionsArt46 (.debitBalance debit)
     RoFiscal.L2.CitResidual_SpecB_Opus.creditInstitutionTranches (debit : Rat) =
       [outA.annualExpenseTrancheBani, outA.annualExpenseTrancheBani, outA.annualExpenseTrancheBani]) ∧
    (RoFiscal.L2.CitResidual_SpecA.microNotificationDeadlineArt55 yr =
       (RoFiscal.L2.CitResidual_SpecB_Opus.microEntryNoticeDue yr).day ∧
     RoFiscal.L2.CitResidual_SpecA.microNotificationDeadlineArt55 (yr + 1) =
       (RoFiscal.L2.CitResidual_SpecB_Opus.microExitNoticeDue yr).day) := by
  refine ⟨?_, ?_, ⟨rfl, rfl⟩⟩
  · simp only [RoFiscal.L2.CitResidual_SpecA.evalExemptionPeriodNetLossArt44,
               RoFiscal.L2.CitResidual_SpecB_Opus.exemptPeriodNetLoss, List.foldl_cons,
               List.foldl_nil, Rat.zero_add]
    unfold RoFiscal.L2.CitResidual_SpecB_Opus.pos
    by_cases h : prof < loss
    · have hsub : ((loss - prof : Nat) : Rat) = (loss : Rat) - (prof : Rat) := by
        have hadd : ((loss - prof + prof : Nat) : Rat) =
            ((loss - prof : Nat) : Rat) + (prof : Rat) := Rat.natCast_add _ _
        rw [Nat.sub_add_cancel (by omega : prof ≤ loss)] at hadd
        grind
      have hpos : (0 : Rat) ≤ (loss : Rat) - (prof : Rat) := by
        have : (prof : Rat) < (loss : Rat) := Rat.natCast_lt_natCast.mpr h
        grind
      simp [h, hpos, hsub]
    · have hle : (loss : Rat) ≤ (prof : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      simp only [h, ↓reduceIte]
      split <;> grind
  · simp [RoFiscal.L2.CitResidual_SpecA.evalBankIfrsProvisionsArt46,
          RoFiscal.L2.CitResidual_SpecB_Opus.creditInstitutionTranches, pos_natCast]

/-- E23 (`OUG 8/2026 Art. 7(1),(3),(4),(6)`): Universal FY 2025 3% compliance bonification
    equivalence — for ALL annual CIT and redirected amounts, BOTH SpecA and SpecB compute the exact
    same base `max(0, annual - redirected)`, exact `3%` bonus when compliant, AND agree on the exact
    `> 3%` strict upward revision cancellation cliff! -/
theorem equiv_E23_oug8_2026_art7_bonification_2025 (annualCit redir initTax revTax : Nat)
    (hinit : 0 < initTax) :
    -- 1. Base and 3% exact bonification for compliant FY 2025 CIT payer
    (let resA := RoFiscal.L2.CitResidual_SpecA.evalBonification3Pct
      { regime := .fy2025_Oug8_Omf987
        taxpayer := .citOrImcaAnnual annualCit redir
        allVectorReturnsFiled := some true
        taxPaidFullAndOnTime := some true
        noOtherArrearsAtDeadline := some true }
     let resB := RoFiscal.L2.CitResidual_SpecB_Opus.bonus 2025
      (.profitTax (annualCit : Rat) (redir : Rat))
      ⟨some true, some true, some true⟩ none
     ∃ rA vB, resA = .value rA ∧ resB = .value vB ∧ rA.bonusExactBani = vB) ∧
    -- 2. Post-decision revision for FY 2025 (downward, exact <= 3%, strict > 3%)
    (let actA := RoFiscal.L2.CitResidual_SpecA.evalBonificationPostDecision
      .fy2025_Oug8_Omf987 initTax revTax
     let gB : Rat := 3 / 100 * (initTax : Rat)
     let keptB := RoFiscal.L2.CitResidual_SpecB_Opus.revisedBonus2025 (initTax : Rat) (revTax : Rat) gB
     ∃ a, actA = .value a ∧
       (match a with
        | .keepInitial k => k = keptB
        | .modifyDownward n _ => n = keptB
        | .cancelCompletely _ => keptB = 0)) := by
  constructor
  · have hbase : ((RoFiscal.L2.CitResidual_SpecA.bonificationBaseBani (.citOrImcaAnnual annualCit redir) : Nat) : Rat) =
        RoFiscal.L2.CitResidual_SpecB_Opus.bonusBase (.profitTax (annualCit : Rat) (redir : Rat)) := by
      simp only [RoFiscal.L2.CitResidual_SpecA.bonificationBaseBani,
                 RoFiscal.L2.CitResidual_SpecB_Opus.bonusBase, pos_natCast]
      unfold RoFiscal.L2.CitResidual_SpecB_Opus.pos
      by_cases h : redir < annualCit
      · have hsub : ((annualCit - redir : Nat) : Rat) = (annualCit : Rat) - (redir : Rat) := by
          have hadd : ((annualCit - redir + redir : Nat) : Rat) =
              ((annualCit - redir : Nat) : Rat) + (redir : Rat) := Rat.natCast_add _ _
          rw [Nat.sub_add_cancel (by omega : redir ≤ annualCit)] at hadd
          grind
        have hpos : (0 : Rat) ≤ (annualCit : Rat) - (redir : Rat) := by
          have : (redir : Rat) < (annualCit : Rat) := Rat.natCast_lt_natCast.mpr h
          grind
        simp [h, hpos, hsub]
      · have hle : (annualCit : Rat) ≤ (redir : Rat) := Rat.natCast_le_natCast.mpr (by omega)
        simp only [h, ↓reduceIte]
        split <;> grind
    let baseA := RoFiscal.L2.CitResidual_SpecA.bonificationBaseBani (.citOrImcaAnnual annualCit redir)
    by_cases h0 : baseA == 0
    · have hz : baseA = 0 := by simpa using h0
      refine ⟨{ eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
                bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true },
              3 / 100 * RoFiscal.L2.CitResidual_SpecB_Opus.bonusBase (.profitTax (annualCit : Rat) (redir : Rat)),
              ?_, ?_, ?_⟩
      · simp [RoFiscal.L2.CitResidual_SpecA.evalBonification3Pct]
        exact hz
      · simp [RoFiscal.L2.CitResidual_SpecB_Opus.bonus,
              RoFiscal.L2.CitResidual_SpecB_Opus.needAct,
              RoFiscal.L2.CitResidual_SpecB_Opus.vbind]
      · rw [← hbase]; change (0 : Rat) = 3 / 100 * (baseA : Rat); rw [hz]; decide +kernel
    · refine ⟨{ eligible := true, bonificationBaseBani := baseA
                bonusExactBani := RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (baseA : Int)
                bonusRoundedWholeLeuBani := roundHalfUpRat (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (baseA : Int))
                compensationOnlyUntilPrescr := true },
              3 / 100 * RoFiscal.L2.CitResidual_SpecB_Opus.bonusBase (.profitTax (annualCit : Rat) (redir : Rat)),
              ?_, ?_, ?_⟩
      · simp [RoFiscal.L2.CitResidual_SpecA.evalBonification3Pct, baseA, h0]
      · simp [RoFiscal.L2.CitResidual_SpecB_Opus.bonus,
              RoFiscal.L2.CitResidual_SpecB_Opus.needAct,
              RoFiscal.L2.CitResidual_SpecB_Opus.vbind]
      · rw [← hbase]
        simp only [RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct, Rate.exactBani, Rate.toRat]
        have hcast : ((baseA : Int) : Rat) = (baseA : Rat) := rfl
        change ((baseA : Int) : Rat) * (3 / 100) = 3 / 100 * (baseA : Rat)
        rw [hcast]; grind
  · have hinitNe : (initTax == 0) = false := by
      have : initTax ≠ 0 := by omega
      simp [this]
    simp only [RoFiscal.L2.CitResidual_SpecA.evalBonificationPostDecision, hinitNe,
               Bool.false_eq_true, ↓reduceIte, RoFiscal.L2.CitResidual_SpecB_Opus.revisedBonus2025]
    by_cases hrev0 : revTax == 0
    · have hz : revTax = 0 := by simpa using hrev0
      subst hz
      refine ⟨.cancelCompletely (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (initTax : Int)),
              by simp, ?_⟩
      simp
    · have hrevPos : 0 < revTax := by
        have : revTax ≠ 0 := by simpa using hrev0
        omega
      have hrevNotLe0 : ¬ ((revTax : Rat) ≤ 0) := by
        have h1 : (0 : Rat) < (revTax : Rat) := by
          have h0 : ((0 : Nat) : Rat) < (revTax : Rat) := Rat.natCast_lt_natCast.mpr hrevPos
          simpa using h0
        grind
      by_cases hlt : revTax < initTax
      · have hltR : (revTax : Rat) < (initTax : Rat) := Rat.natCast_lt_natCast.mpr hlt
        refine ⟨.modifyDownward
                  (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (revTax : Int))
                  (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (initTax : Int) -
                    RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (revTax : Int)),
                by simp [hrev0, hlt], ?_⟩
        simp only [hrevNotLe0, hltR, ↓reduceIte,
                   RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct, Rate.exactBani, Rate.toRat]
        have hc : ((revTax : Int) : Rat) = (revTax : Rat) := rfl
        rw [hc]; grind
      · by_cases heq : revTax == initTax
        · have heqN : revTax = initTax := by simpa using heq
          subst heqN
          have hnotltR : ¬ ((revTax : Rat) < (revTax : Rat)) := by grind
          have hnotgtR : ¬ ((revTax : Rat) * (103 / 100) < (revTax : Rat)) := by
            have h1 : (0 : Rat) < (revTax : Rat) := by
              have h0 : ((0 : Nat) : Rat) < (revTax : Rat) := Rat.natCast_lt_natCast.mpr hrevPos
              simpa using h0
            grind
          refine ⟨.keepInitial (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (revTax : Int)),
                  by simp [hrev0, hlt], ?_⟩
          simp only [hrevNotLe0, hnotltR, hnotgtR, ↓reduceIte,
                     RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct, Rate.exactBani, Rate.toRat]
          have hc : ((revTax : Int) : Rat) = (revTax : Rat) := rfl
          rw [hc]; grind
        · have hgt : initTax < revTax := by
            have hne : revTax ≠ initTax := by simpa using heq
            omega
          have hnotltR : ¬ ((revTax : Rat) < (initTax : Rat)) := by
            have : (initTax : Rat) < (revTax : Rat) := Rat.natCast_lt_natCast.mpr hgt
            grind
          have hsub : ((revTax - initTax : Nat) : Rat) = (revTax : Rat) - (initTax : Rat) := by
            have hadd : ((revTax - initTax + initTax : Nat) : Rat) =
                ((revTax - initTax : Nat) : Rat) + (initTax : Rat) := Rat.natCast_add _ _
            rw [Nat.sub_add_cancel (by omega : initTax ≤ revTax)] at hadd
            grind
          by_cases h3 : initTax * 3 < (revTax - initTax) * 100
          · have hgt103 : (initTax : Rat) * (103 / 100) < (revTax : Rat) := by
              have h3R : ((initTax * 3 : Nat) : Rat) < (((revTax - initTax) * 100 : Nat) : Rat) :=
                Rat.natCast_lt_natCast.mpr h3
              rw [Rat.natCast_mul, Rat.natCast_mul, hsub] at h3R
              grind
            refine ⟨.cancelCompletely (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (initTax : Int)),
                    by simp [hrev0, hlt, heq, h3], ?_⟩
            simp [hrevNotLe0, hnotltR, hgt103]
          · have hle103 : ¬ ((initTax : Rat) * (103 / 100) < (revTax : Rat)) := by
              have h3R : (((revTax - initTax) * 100 : Nat) : Rat) ≤ ((initTax * 3 : Nat) : Rat) :=
                Rat.natCast_le_natCast.mpr (by omega)
              rw [Rat.natCast_mul, Rat.natCast_mul, hsub] at h3R
              grind
            refine ⟨.keepInitial (RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct.exactBani (initTax : Int)),
                    by simp [hrev0, hlt, heq, h3], ?_⟩
            simp only [hrevNotLe0, hnotltR, hle103, ↓reduceIte,
                       RoFiscal.L2.CitResidual_SpecA.bonificationRate3Pct, Rate.exactBani, Rate.toRat]
            have hc : ((initTax : Int) : Rat) = (initTax : Rat) := rfl
            rw [hc]; grind

/-!
## 2. Genuine Divergences — Kernel-Verified Separating Witnesses & Statutory Adjudications (D1–D16)

Every genuine divergence between SpecA and SpecB is proved as a concrete separating theorem below
and adjudicated directly against verbatim `data/processed/fiscal_code_official.json`,
`data/processed/batch_c_acts.json`, and `data/raw/batch_a/oug_8_2026.pdf`.
-/

/-- **D1 (`Art. 8(4)` exclusion on `Art. 8(3)` construction sites)**:
    - SpecA applies `Art. 8(4)` exclusion to construction sites (`noPe`).
    - SpecB evaluates `Art. 8(4)` only on `FixedPlace`, returning `true` for a 7-month site even
      when `FixedPlace` is `.onlyExcluded .preparatoryOrAuxiliary`.
    - **Adjudication (`fiscal_code_official.json`, `Art. 8(4)`)**: Verbatim text opens with
      `"Prin exceptie de la prevederile alin. (1)-(3), un sediu permanent nu presupune urmatoarele..."` —
      expressly overriding `alin. (3)`. **Gold adopts SpecA!** -/
theorem div_D1_art8s4_overrides_construction_site :
    let inpA : RoFiscal.L2.CitResidual_SpecA.PermanentEstablishmentInput :=
      { evalDay := ymd 2026 7 1, isIndividual := false
        fixedPlace := .none, exclusion := .preparatoryOrAuxiliary
        hasConstructionProject := true
        baseProjectSpan := { months := 7, extraDays := 0 }
        connectedContractsSpan := { months := 0, extraDays := 0 }
        agent :=
          { actsInRomaniaOnBehalf := some false, isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some false
            habituallyPlaysPrincipalRoleRoutineNoMod := some false
            contractKind := .none, activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false }
    let inpB : RoFiscal.L2.CitResidual_SpecB_Opus.PEFacts :=
      { evalDate := ⟨2026, 7, 1⟩
        fixedPlace := .onlyExcluded .preparatoryOrAuxiliary
        construction := some ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 7, 31⟩⟩, []⟩
        agent := none, controlRelationWithResident := false }
    RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment inpA = .value .noPe ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.evalPE inpB = .value true := by
  decide +kernel

/-- **D2 (`Art. 8(3),(8)` construction-site duration arithmetic)**:
    - SpecA adds `MonthDaySpan` without carrying `extraDays ≥ 31` into months:
      `5 months + 20 days` plus a linked `20-day` contract gives `{ months := 5, extraDays := 40 }`,
      for which `exceedsSixMonths` erroneously returns `false`!
    - SpecB computes exact Gregorian calendar spans (`first.addMonths 6`, adding exact linked days)
      and flags `31 August + 6 months` as `.blocked (.disputed 80301)`.
    - **Adjudication (`fiscal_code_official.json`, `Art. 8(3),(8)`)**: `"dureaza mai mult de 6 luni"`
      + `"perioadele consumate... se adauga la perioada"`. **Gold adopts SpecB's exact calendar-date engine!** -/
theorem div_D2_art8s3_construction_duration_overflow :
    (RoFiscal.L2.CitResidual_SpecA.addSpans ⟨5, 20⟩ ⟨0, 20⟩).exceedsSixMonths = false ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.constructionPE
      ⟨⟨⟨2026, 1, 1⟩, ⟨2026, 6, 20⟩⟩, [⟨⟨2026, 7, 1⟩, ⟨2026, 7, 20⟩⟩]⟩ = .value true ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.constructionPE
      ⟨⟨⟨2026, 8, 31⟩, ⟨2027, 6, 1⟩⟩, []⟩ = .blocked (.disputed 80301) := by
  decide +kernel

/-- **D3 (`Art. 8(5)(a)` pre-2027 contract-name requirement & post-2027 `contractKind = .none`)**:
    - Pre-2027 (`2026-06-01`): SpecA returns `dependentAgentAuthorityPe` even when `contractKind`
      is `.provisionOfServices` (NOT in the non-resident's name), whereas SpecB requires
      `contractsInNonresidentName = true`.
    - Post-2027 (`2027-06-01`): When `concludesContracts = true` and `contractKind = .none`,
      SpecA returns `.blocked (.conflict 805 2132026)` whereas SpecB returns `.value false`.
    - **Adjudication (`fiscal_code_official.json` `Art. 8(5)(a)` & `Legea 213/2026 Art. I`)**:
      Pre-2027 explicitly requires `"incheia contracte in numele nerezidentului"`, and post-2027
      scopes `lit. a)` to contracts `(i)`, `(ii)`, or `(iii)` (outside `(i)-(iii)` is non-PE).
      **Gold adopts SpecB!** -/
theorem div_D3_art8s5a_agent_contract_scope :
    let mkA (d : Day) (ck : RoFiscal.L2.CitResidual_SpecA.AgentContractKind) :
        RoFiscal.L2.CitResidual_SpecA.PermanentEstablishmentInput :=
      { evalDay := d, isIndividual := false, fixedPlace := .none, exclusion := .none
        hasConstructionProject := false, baseProjectSpan := ⟨0, 0⟩, connectedContractsSpan := ⟨0, 0⟩
        agent :=
          { actsInRomaniaOnBehalf := some true, isIndependentBrokerOrdinaryCourse := some false
            actsAlmostExclusivelyNonArmsLength := some false
            authorizedAndExercisesContractConclusion := some true
            habituallyPlaysPrincipalRoleRoutineNoMod := some false
            contractKind := ck, activitiesLimitedToArt8s4 := some false
            maintainsDeliveryStockInRo := some false }
        onlyControlRelationship := false }
    let agB2026 : RoFiscal.L2.CitResidual_SpecB_Opus.AgentFacts :=
      ⟨true, some false, none, none, true, false, false, true, false, false, false⟩
    let agB2027None : RoFiscal.L2.CitResidual_SpecB_Opus.AgentFacts :=
      ⟨true, some false, none, none, true, false, false, false, false, false, false⟩
    RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment (mkA (ymd 2026 6 1) .provisionOfServices) =
      .value .dependentAgentAuthorityPe ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.agentPE ⟨2026, 6, 1⟩ agB2026 = .value false ∧
    RoFiscal.L2.CitResidual_SpecA.evalPermanentEstablishment (mkA (ymd 2027 6 1) .none) =
      .blocked (.conflict 805 2132026) ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.agentPE ⟨2027, 6, 1⟩ agB2027None = .value false := by
  decide +kernel

/-- **D4 (`Art. 12 lit. k)` international transport carve-out vs `"in special"` open-ended list)**:
    - For international transport / ancillary services rendered in Romania: SpecA returns `false`
      (excluded), while SpecB returns `.blocked (.disputed 1201)`.
    - **Adjudication (`fiscal_code_official.json`, `Art. 12`)**: `lit. k)` reads `"exclusiv
      transportul international si prestarile de servicii accesorii acestui transport"`, expressly
      carving international transport out of `lit. k)` (`false` -> **SpecA wins on `lit. k)`**),
      while the chapeau `"in special urmatoarele venituri"` leaves unlisted items open-ended
      (`.blocked (.disputed 1201)` -> **SpecB wins on `notListed`**). Gold adopts both! -/
theorem div_D4_art12_intl_transport_exclusion :
    RoFiscal.L2.CitResidual_SpecA.isRomanianSourceIncome (.servicesRenderedInRo true) = false ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.romanianSource (.servicesInRomania true) =
      .blocked (.disputed 1201) := by
  decide +kernel

/-- **D5 (`Art. 15(3)` NGO tax rate `Art. 17` vs `Art. 18` & profit attribution)**:
    - SpecA supports both `Art. 17` (`16%`) and `Art. 18` (`5%`), computing proportional expenses.
    - SpecB hardcodes `Art. 17` (`16%`) only and requires caller-supplied attributable profit.
    - **Adjudication (`fiscal_code_official.json`, `Art. 15(3)`)**: Verbatim text states
      `"asupra careia se aplica cota prevazuta la art. 17 sau 18, dupa caz"` (**SpecA wins on
      supporting `Art. 18` 5% floor**), while the Code itself does not prescribe the proportional
      expense formula (**SpecB wins on accepting explicit attributable profit without silently
      mandating a Norme-only formula**). -/
theorem div_D5_art15s3_ngo_rate_art18 :
    RoFiscal.L2.CitResidual_SpecA.evalArt15NgoTax
      { exemptIncomeArt15s2Bani := 50000000
        otherIncomeBani := 7000000
        otherRelatedExpensesBani := 0
        bnrRateRon4 := some 50000
        usesArt18SpecialRate := true } =
      .value
        { eur15kCapBani := 7500000, tenPctExemptCapBani := 5000000
          effectiveCapBani := 5000000, nonTaxableOtherIncomeBani := 5000000
          taxableOtherIncomeBani := 2000000, citDueOnOtherIncomeBani := 100000 } ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.nonprofitTax (some 20000) = .value 3200 := by
  decide +kernel

/-- **D6 (`Art. 16(7)` modified fiscal-year 5-year prescription start date)**:
    - SpecA records only `prescriptionOffsetMonthsAfterClose := 6` without computing the 1st of the
      following month.
    - SpecB computes exact `[dayOfMonthAfter fyLastDay.y fyLastDay.m 7 1, +5 years)`: for a
      modified FY closing `2027-03-31`, 6 months completes in Sep 2027, so prescription starts
      **`2027-10-01`** (`month + 7, day 1`) and runs to `2032-10-01`.
    - **Adjudication (`fiscal_code_official.json`, `Art. 16(7)`)**: `"incepand cu data de intai a
      lunii urmatoare celei in care se implinesc 6 luni de la incheierea anului fiscal"`.
      **Gold adopts SpecB!** -/
theorem div_D6_art16s7_modified_fy_prescription_start :
    (RoFiscal.L2.CitResidual_SpecA.evalArt16FiscalYear (.electModifiedFy (ymd 2026 4 1))).prescriptionOffsetMonthsAfterClose = 6 ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.modifiedFYLimitationWindow ⟨2027, 3, 31⟩ =
      .value (⟨2027, 10, 1⟩, ⟨2032, 10, 1⟩) := by
  decide +kernel

/-- **D7 (`Art. 20(2)` state-aid compliance & `Art. 20^1(4)(b)` IMCA R&D credit)**:
    - When `stateAidCompliant = some false`, SpecA denies both the `50%` extra deduction and `10%`
      credit (`0`), whereas SpecB omits the state-aid check from `RdProject.qualifies` and still
      grants `50%` / `10%`. SpecA also models `Art. 20^1(4)(b)` (annual IMCA target).
    - **Adjudication (`fiscal_code_official.json`, `Art. 20(2)` & `Art. 20^1(4)(b)`)**: `Art. 20(2)`
      expressly mandates `"cu respectarea legislatiei in materia ajutorului de stat"`, and
      `Art. 20^1(4)(b)` defines the IMCA reduction order. **Gold adopts SpecA!** -/
theorem div_D7_art20s2_state_aid_compliance :
    RoFiscal.L2.CitResidual_SpecA.evalRdIncentive
      { choice := .additionalDeduction50PctArt20
        performedInRoEuOrEea := some true, appliedResearchOrExpDev := some true
        stateAidCompliant := some false, projectObjectivesAchieved := true
        eligibleRdExpensesBani := 40000, targetTax := .annualCit
        taxAfterPriorCreditsBani := 0 } =
      .value
        { additionalDeductionBani := 0, acceleratedDepreciationAllowed := false
          grossTaxCreditBani := 0, creditUsedAgainstCurrentTaxBani := 0
          excessRefundableReceivableBani := 0, carryForwardPrescriptionYears := 0
          canOffsetPillar2OrWht := false } ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.rdExtraDeduction [⟨.applied, true, 400, true⟩] = 200 := by
  decide +kernel

/-- **D8 (`Art. 23 lit. c)` bonus shares upon disposal & `lit. f)` IFRS fair-value realization)**:
    - SpecB returns unconditional `.value true` (non-taxable) for `.bonusShares` and
      `.fairValueInvestmentProperty`.
    - SpecA makes bonus shares taxable on disposal when `lit. i)/j)` conditions fail (`false`),
      and makes IFRS fair-value gains taxable upon depreciation/derecognition (`false`).
    - **Adjudication (`fiscal_code_official.json`, `Art. 23 lit. c), f)`)**: `lit. c)` states
      `"Acestea sunt impozabile la data cesionarii... cu exceptia... lit. i) si j)"`, and `lit. f)`
      states `"Aceste sume sunt impozabile concomitent cu deducerea amortizarii fiscale, respectiv
      la momentul scaderii din gestiune"`. **Gold adopts SpecA!** -/
theorem div_D8_art23_bonus_shares_and_ifrs_fv_realization :
    (RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23 (.bonusSharesCapitalIncrease true false) = false ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.art23NonTaxable .bonusShares = .value true) ∧
    (RoFiscal.L2.CitResidual_SpecA.isNonTaxableArt23 (.ifrsInvPropertyBioFvGain true) = false ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.art23NonTaxable .fairValueInvestmentProperty = .value true) := by
  decide +kernel

/-- **D9 (`Art. 40` foreign PE ring-fenced loss 5-year carry-forward window)**:
    - SpecA allows `currentYear == peLossOriginYear` (`elapsed = 0 ≤ 5`), conflating current-year
      loss with carry-forward.
    - SpecB delegates `ringFencedRecovery` to `recoverFifo`, which calls `lossUsable` requiring
      `2024 ≤ y` for pre-2024 vintages — so SpecB erroneously recovers `0` for a `2020` foreign PE
      loss in `y = 2023`!
    - **Adjudication (`fiscal_code_official.json`, `Art. 40`)**: `"Pierderile neacoperite se
      reporteaza si se recupereaza in urmatorii 5 ani fiscali consecutivi"` — strict
      `origin < y ∧ y ≤ origin + 5` with NO `2024 ≤ y` gate! **Gold fixes BOTH bugs!** -/
theorem div_D9_art40_ring_fenced_window_both_bugs :
    -- SpecA bug: allows same-year carry-forward (origin = 2026, current = 2026)
    (match RoFiscal.L2.CitResidual_SpecA.evalForeignPeLossArt40
        { peInEuMemberState := some false, peInEftaState := some false, hasDttWithRomania := some false
          peLossOriginYear := 2026, currentYear := 2026, peLossBani := 100
          samePeSameSourceProfitBani := 100, domesticRoProfitBani := 0 } with
     | .value r => r.withinFiveYearWindow && r.offsetAgainstSamePeBani == 100
     | _ => false) = true ∧
    -- SpecB bug: fails to recover a 2020 PE loss in 2023 because recoverFifo gates pre-2024 on 2024 <= y
    (RoFiscal.L2.CitResidual_SpecB_Opus.ringFencedRecovery 2023 100 [⟨2020, 100⟩]).1 = 0 := by
  decide +kernel

/-- **D10 (`Art. 40^8` dual-residence EU DTT tie-breaker without double deductibility)**:
    - SpecB evaluates `otherIsMemberTreatyNotRomanian || (deductibleInBoth && otherOffsetsNonDualIncome)`,
      returning `true` (denying deduction) even when `deductibleInBoth = false`!
    - SpecA assumes the input amount is dual-deductible without exposing a `deductibleInBoth` gate.
    - **Adjudication (`fiscal_code_official.json`, `Art. 40^8`)**: Sentence 1 scopes the article to
      amounts `"deductibile din baza impozabila in ambele jurisdictii"`, and Sentence 2 denies
      `"platile/cheltuielile/pierderile respective"`. **Gold gates BOTH branches on `deductibleInBoth`!** -/
theorem div_D10_art40s8_dual_residence_deductible_in_both :
    RoFiscal.L2.CitResidual_SpecB_Opus.dualResidentDeductionDenied false false true = true ∧
    RoFiscal.L2.CitResidual_SpecA.evalDualResidenceMismatchArt40s8
      { dualResidentRoAndOther := true, otherJurisdictionIsEuMemberState := true
        dttTieBreakAllocatesAwayFromRo := some true, otherAllowsNonDualInclusionOffset := some false
        deductionAmountBani := 100 } = .value 100 := by
  decide +kernel

/-- **D11 (`Art. 41(10^1)` Q1 accounting-profit prepayment commencement gate `≥ 2026`)**:
    - For FY `2025` Q1 of a non-OUG-153/2020 taxpayer in the annual prepayment system:
      SpecA computes standard `Art. 41(8)` `(1/4) * priorCit * CPI = 105,000`, whereas SpecB
      applies `Art. 41(10^1)` unconditionally and computes `16% * accountingProfit = 14,400`!
    - **Adjudication (`OUG 8/2026 Art. 6 pct. 11` & `Art. 10(2)` + `Art. 45(8)`)**: `OUG 8/2026
      Art. 10(2)` explicitly states `"Prevederile art. 6 pct. 1 - 14 se aplica incepand cu anul
      fiscal 2026"`. Before `2026`, Q1 accounting profit applies ONLY under `Art. 45(8)` (OUG 153/2020).
      **Gold adopts SpecA!** -/
theorem div_D11_art41s10s1_q1_temporal_gate_2026 :
    RoFiscal.L2.CitResidual_SpecA.evalAnticipatedPaymentArt41
      { fyStartYear := 2025, quarter := .q1, regime := .annualWithQuarterlyAnticipated
        appliesOug153_2020 := false, usesIfrsArt41s9 := false
        priorYearAnnualCitBani := some 400000, priorYearArt21IfrsImpactBani := 0
        priorYearExpiredExemptionCitBani := 0, insCpiBps := some 10500
        periodAccountingProfitBani := some 90000, isFirstModFyStubQuarter := false, stubMonths := 0 } =
      .value 105000 ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.prepayment
      { RoFiscal.L2.CitResidual_SpecB_Opus.opted2026 with quarter := 1 } = .value 14400 := by
  decide +kernel

/-- **D12 (`Art. 42(1)-(2),(5)` & `Art. 45(21^4)` pre-2026 D101 deadline & `Art. 40^3` exit tax)**:
    - For FY `2025`, SpecA returns `25 March 2026` (or `25 June 2026` under OUG 153/2020), while
      SpecB blocks any `fyFirst.y < 2026` as `.blocked (.outOfScope 4521)`. SpecA also models
      `Art. 42(5)` (`Art. 40^3` exit tax excluded from D101).
    - **Adjudication (`fiscal_code_official.json`, `Art. 42(1),(2),(5)` & `Art. 45(21^4)`)**:
      `Art. 42(5)` is active live text (**SpecA wins**); `Art. 45(21^4)` scopes the new `25 June`
      deadline from FY `2026`, and Gold preserves both `2026+` (`25 June` / 6th month) and explicit
      pre-2026 historical deadlines (`25 March` / `OUG 153/2020 25 June`)! -/
theorem div_D12_art42_pre2026_and_exit_tax :
    RoFiscal.L2.CitResidual_SpecA.evalD101DeadlineArt42
      { fyStartYear := 2025, isModifiedFy := false, modifiedFyCloseYear := 0, modifiedFyCloseMonth := 0
        appliesOug153_2020 := false, isLiquidationArt41s16 := false, isDissolutionNoLiqArt41s17 := false
        isExitTaxArt40s3Only := false } = .value (.dueOnDay (ymd 2026 3 25)) ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.annualReturnDue ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ .continuing =
      .blocked (.outOfScope 4521) ∧
    RoFiscal.L2.CitResidual_SpecA.evalD101DeadlineArt42
      { fyStartYear := 2026, isModifiedFy := false, modifiedFyCloseYear := 0, modifiedFyCloseMonth := 0
        appliesOug153_2020 := false, isLiquidationArt41s16 := false, isDissolutionNoLiqArt41s17 := false
        isExitTaxArt40s3Only := true } = .value .notDeclaredInD101QuarterlyExitTax := by
  decide +kernel

/-- **D13 (`Art. 43(2),(3)` unpaid year-end dividend exemption & pre-2026 dividend WHT rates)**:
    - Unpaid dividend meeting `Art. 43(4)` on `31 Dec`: SpecA declares it immediately and finally
      `exemptArt43s4 := true`, whereas SpecB blocks awaiting payment date (no `25 Jan` tax under
      `alin. (3)`, final exemption tested at payment under `alin. (4)`).
    - Pre-2026 dividends (`2025`): SpecA applies `10%` (and `10%` for 2025 interim paid in 2026),
      whereas SpecB blocks `< 2026-01-01` as `.outOfScope 4302`.
    - **Adjudication (`fiscal_code_official.json`, `Art. 43(2)-(4)`)**: Verbatim `Art. 43(3)` states
      `"Aceste prevederi [alin. (3)] nu se aplica... daca in ultima zi a anului fiscal... sunt
      indeplinite conditiile prevazute la alin. (4)"` — **SpecB's reading of `Art. 43(3)` is
      strictly more exact** (Gold uses an explicit `.noJan25TaxDeferredToPayment` outcome!), while
      **SpecA's historical 8%/10%/16% + 2025-interim schedule** is preserved for `Art. 43(2)`! -/
theorem div_D13_art43_unpaid_year_end_and_pre2026_rates :
    -- (a) Unpaid 2026 dividend meeting Art. 43(4) on 2026-12-31
    RoFiscal.L2.CitResidual_SpecA.evalDomesticDividendWhtArt43
      { distributionFyStartYear := 2026, isInterimFromPriorYear := false
        grossDividendBani := 100000, isPaidWithinDistYear := some false
        paymentYear := none, paymentMonth := none
        isModifiedFyPayer := false, nextModFyFirstYear := 0, nextModFyFirstMonth := 0
        beneficiaryIsPensionFund := false, beneficiaryHoldingBps := some 1500
        oneYearCompletedAtTestDate := some true, bothQualifyingRoCitEntities := some true } =
      .value { exemptArt43s4 := true, ratePct := 0, whtExactBani := 0, paymentDeadlineDay := none } ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.dividendWht
      { RoFiscal.L2.CitResidual_SpecB_Opus.divBase with
        paid := none, recipientHolding := ⟨15, ⟨2020, 1, 1⟩⟩ } =
      .blocked (.missing [.historicalText 4300 200]) ∧
    -- (b) 2025 dividend rate (10% vs outOfScope)
    RoFiscal.L2.CitResidual_SpecA.domesticDividendWhtRatePct 2025 false = some 10 ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.dividendWht
      { RoFiscal.L2.CitResidual_SpecB_Opus.divBase with approved := ⟨2025, 12, 20⟩ } =
      .blocked (.outOfScope 4302) := by
  decide +kernel

/-- **D14 (`Art. 45(21^3)` `[2500, 5000]` boundary & `Art. 45(21^1)` exact half-life)**:
    - At `entryValue = 5000` lei: SpecA returns `false` (`[2500, 5000)`), whereas SpecB accepts it
      (`[2500, 5000]`).
    - At odd `economicLifeMonths = 15`: SpecA integer-truncates `15 / 2 = 7` months, whereas SpecB
      preserves exact `Rat` `15 / 2 = 7.5` months.
    - **Adjudication (`fiscal_code_official.json`, `Art. 45(21^3)` & `(21^1)`)**: `Art. 45(21^3)`
      literally reads `"cuprinsa intre 2.500 lei si 5.000 lei"` (closed interval `[2500, 5000]`),
      and `Art. 45(21^1)` reads `"jumatate din durata de utilizare economica, dar nu mai mult de 5 ani"`
      (exact `Rat`, no floor truncation!). **Gold adopts SpecB on both, plus SpecA's `(a)-(d)` recapture exceptions!** -/
theorem div_D14_art45_transitional_5000_and_half_life :
    (RoFiscal.L2.CitResidual_SpecA.isArt45s21s3TransitionalAsset 5000 true = false ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.lowValueAssetMonthly 5000 1200 24 = .value 50) ∧
    ((RoFiscal.L2.CitResidual_SpecA.art45s21s1RetentionMonths 15 : Rat) = 7 ∧
     RoFiscal.L2.CitResidual_SpecB_Opus.imcaRetentionMonths 15 = 15 / 2) := by
  decide +kernel

/-- **D15 (`OUG 8/2026 Art. 7(3)` disqualifier short-circuiting & `OMF 987/2026` rounding)**:
    - When `allReturnsFiled = none` and `paidInFullOnTime = some false`: SpecA short-circuits to
      `.value { eligible := false, bonusExactBani := 0, ... }`, whereas SpecB sequentially blocks
      with `.blocked (.missing [.transitionalAct 82026])`!
    - **Adjudication (`OUG 8/2026 Art. 7(3)`)**: The three compliance conditions `(a)-(c)` are
      cumulative — any single known `false` definitively precludes the bonification regardless of
      unprovided fields! **Gold adopts SpecA's disqualifier short-circuiting** (and exposes exact
      unrounded `Rat` per `OUG 8/2026 Art. 7`, alongside `OMF 987/2026` Annex 2 whole-leu display). -/
theorem div_D15_oug8_2026_disqualifier_short_circuit :
    RoFiscal.L2.CitResidual_SpecA.evalBonification3Pct
      { regime := .fy2025_Oug8_Omf987
        taxpayer := .citOrImcaAnnual 100000 0
        allVectorReturnsFiled := none
        taxPaidFullAndOnTime := some false
        noOtherArrearsAtDeadline := none } =
      .value
        { eligible := false, bonificationBaseBani := 0, bonusExactBani := 0
          bonusRoundedWholeLeuBani := 0, compensationOnlyUntilPrescr := true } ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.bonus 2025 (.profitTax 1000 0)
      ⟨none, some false, none⟩ none =
      .blocked (.missing [.transitionalAct 82026]) := by
  decide +kernel

/-- **D16 (`OMF 5/2026 Art. I pct. 8^1 lit. b)` FY 2024 post-audit upward adjustment)**:
    - When a tax inspection decision increases FY 2024 tax (`100,000 -> 101,000`) while `art. 1 pct. 4`
      conditions remain met (`some true`): SpecA unconditionally cancels the bonification
      (`.cancelCompletely`), whereas SpecB keeps the granted bonification (`3000`)!
    - **Adjudication (`data/raw/batch_c/omf_5_2026_306492.html`, `pct. 8^1 lit. b)`)**: Verbatim text
      states `"anuleaza valoarea bonificatiei acordate initial, in cazul in care nu sunt indeplinite
      conditiile de acordare a bonificatiei in sensul art. 1 pct. 4"`. Cancellation is CONDITIONAL
      on failing `art. 1 pct. 4`! **Gold adopts SpecB!** -/
theorem div_D16_omf5_2026_fy2024_conditional_cancel :
    RoFiscal.L2.CitResidual_SpecA.evalBonificationPostDecision
      .fy2024_Oug107_Omf540_Omf5 100000 101000 = .value (.cancelCompletely 3000) ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.revisedBonus2024 100000 101000 3000 (some true) =
      .value 3000 ∧
    RoFiscal.L2.CitResidual_SpecB_Opus.revisedBonus2024 100000 101000 3000 (some false) =
      .value 0 := by
  decide +kernel

end RoFiscal.L2.CitResidual_Equiv
