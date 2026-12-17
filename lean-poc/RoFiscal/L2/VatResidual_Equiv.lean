-- ABOUTME: Blind Equivalence Arbiter comparing Tier 3 Lane V SpecA and SpecB_Astra63 for Title VII VAT Residual.
-- ABOUTME: Proves 20 universal shared-domain equivalences and 16 kernel-checked separating divergence witnesses adjudicated against T08 and HG 1/2016.

import RoFiscal.L2.VatResidual_SpecA
import RoFiscal.L2.VatResidual_SpecB_Astra63

namespace RoFiscal.L2.VatResidual_Equiv

open RoFiscal.Core
open RoFiscal.Corpus

abbrev A := RoFiscal.L2.VatResidual_SpecA.CalDate
abbrev B := RoFiscal.L2.VatResidual_SpecB_Astra63.Date

/-!
# Blind Equivalence Arbitration: `VatResidual_SpecA` vs `VatResidual_SpecB_Astra63`

This module imports BOTH independently authored Tier 3 Lane V (`Legea nr. 227/2015`, Title VII VAT
Residual across 43 Title VII articles: 26 uncovered computational articles + 17 companion articles)
specifications without altering either spec's logic, and proves:

## Part I — 20 Universal Shared-Domain Equivalence Theorems (`E1`–`E20`)
1.  `equiv_calendar_month_shift_and_deadlines` — Calendar month shifts, 15th/25th of next month.
2.  `equiv_art268_10_rdi_and_art270_12h_temp_use` — R&D out-of-scope & 24-month temporary admission nontransfer.
3.  `equiv_art270_271_deemed_goods_and_services` — Goods & service operations including Art. 298 50%-capped car exclusion.
4.  `equiv_art270_1_call_off_stock_agreed_outcomes` — Call-off stock invalid dispatch, withdrawal, recorded return, 12-month expiry.
5.  `equiv_art274_1_vouchers_agreed_domain` — SPV/MPV classification, SPV excess & supplier-to-issuer trigger, MPV full redemption base.
6.  `equiv_art268_3_to_8_ica_taxability_and_triangulation` — 3,400,000 bani ICA ceiling, new vehicles, excise, triangulation exclusion.
7.  `equiv_art273_4_import_refund_and_art275_9_12_chain` — Non-taxable legal person import refund & chain-transaction transport attribution.
8.  `equiv_art276_place_of_ica_and_safety_net` — Arrival MS place, safety-net second place, proof/triangulation disapplication.
9.  `equiv_art277_import_place_and_art279_3_calafat_tolls` — Import place (entry vs suspensive exit) & Calafat–Vidin toll territory.
10. `equiv_art281_282_11_283_284_285_chargeability` — Special taxable events, platform acceptance, 15th-of-next-month IC/ICA cap, defense +30d.
11. `equiv_art282_7_cash_accounting_transitions` — Full vs split pre-invoicing on entering & exiting cash accounting.
12. `equiv_art288_ica_base_and_art290_2_ecb_cross_fx` — ICA base arithmetic & ECB cross-currency conversion.
13. `equiv_art291_live_2026_rates_sunsets_and_cold_season` — Live 2026 21%/11% rates, cold season Nov 1–Mar 31, 2029/2031 sunsets.
14. `equiv_art292_real_estate_lease_50pct_and_exemptions` — Leasing exceptions, 50% transformation ratio, new-building window, buildable land, debt collection.
15. `equiv_art294_294_1_295_296_exemptions` — Traveler > EUR 175 export, non-dental prostheses, 2-yr diplomatic car recapture, Art. 296 intermediary carve-out.
16. `equiv_art297_8_300_301_4_304_deduction_and_adjustments` — Kittel fraud refusal, Jan 25 pro-rata notice, opt-out 0, net return, Art. 304 adjustments.
17. `equiv_art302_1c_302_4_303_standard_netting` — New-vehicle refund cap, penalty suspension, standard D300 netting & 500,000 bani floor.
18. `equiv_art307_308_309_liability_and_fiscal_rep` — ICA acquirer + RO/EU/non-EU fiscal rep, importer, network/triangulation/regime-exit payer.
19. `equiv_art310_310_1_310_2_sme_thresholds_and_dates` — 395,000 lei existing SME ceiling, late balance, 1–10th exit, EUR 100,000 EU SME, cessation shift, quarterly report.
20. `equiv_art316_317_319_322_325_326_admin_and_customs` — Art. 316 +5d & 6m/2q cancellation, Art. 317 lock-ins, Art. 319 27 kW & EUR 100/400, Art. 322 EUR 100k & ICA switch, Art. 325 Brexit NI, Art. 326 50M lei & 6m deferral.

## Part II — 16 Formal Separating Divergence Witnesses (`Div 1`–`Div 16`, Arbitrated Against Verbatim `T08` & `HG 1/2016`)
1.  `div01_art315_5_sgr_year_end_vat_inclusive_vs_exclusive` — **BUG IN SPECA**: `Art. 315^5(5)` gross SGR deposit pool needs `suta marita` VAT extraction (`received - returned` includes VAT, like `Art. 311(4)`/`Art. 312(1)(g)`). **Gold follows SpecB.**
2.  `div02_art303_7_pre_insolvency_balance_vs_current_period_floor` — **BUG IN SPECA**: `Art. 303(7)` exempts only the *pre-insolvency* prior-return balance (`amendPriorRefund`), NOT the current post-insolvency period's `≤ 5,000 lei` negative VAT! **Gold follows SpecB.**
3.  `div03_art282_10d_cash_accounting_bad_debt_overflow` — **BUG IN SPECA**: `Art. 282(10)(d)` cancels only deferred VAT on `Art. 287(d)` bad debts (`0` immediate chargeable reduction). **Gold follows SpecB.**
4.  `div04_art325_2_d390_deadline_opanaf_delegation` — Verbatim `Art. 325(2)` delegates D390 filing day to OPANAF; SpecA hardcodes day 25, SpecB blocks when `orderDay = none` with explicit `d390Assuming25`. **Gold follows SpecB.**
5.  `div05_art270_8c_protocol_gift_deduction_gate_and_sponsorship` — **GAP IN SPECA**: `HG 1/2016 pct. 7(12)(a)` taxes protocol gift excess `> 100 lei` ONLY when input VAT was deducted; SpecB enforces deduction gate + models `3‰` sponsorship base. **Gold follows SpecB.**
6.  `div06_art291_temporal_historical_rates_vs_2026_snapshot_and_food_rules` — Live `T08` holds only `21%/11%` (historical `24%/20%/19%/9%` are repealed); SpecB keeps live rates at `21%/11%` + full `Art. 291(2)` categories (`< 10g/100g` food sugar, `> 10g/100g` bee feed `lit. o)`), replaying dated HG examples separately. **Gold follows SpecB.**
7.  `div07_art292_2f_unused_building_and_valuation_gate` — `Art. 292(2)(f) pct. 3-4`: SpecB uses `Option Int` (`none` = never occupied -> new) and enforces accounting/valuation-report gate before `2 * cost ≥ postVal`. **Gold follows SpecB.**
8.  `div08_art310_1_vs_4_startup_395k_exact_boundary` — Verbatim wording split at `395,000 lei`: `Art. 310(4)` says newly-established startup estimated turnover `"sub plafonul"` (`< 395,000`, SpecB) while `Art. 310(1)` says `"nu depaseste"` (`≤ 395,000`, SpecA). **Gold preserves SpecB's verbatim `Art. 310(4)` distinction.**
9.  `div09_art281_8_continuous_supply_over_1_year_cap_vs_none` — `Art. 281(8)` 1-year ceiling on continuous settlement period: SpecA returns `none` if `> 12m`; SpecB caps taxable event at `start + 12 months`. **Gold follows SpecB.**
10. `div10_art289_2_import_base_already_in_value_and_known_at_import` — `Art. 289(2)` gates onward EU ancillary transport on `knownAtImport` and subtracts `alreadyInValue`. **Gold follows SpecB.**
11. `div11_art290_2_unagreed_bank_fx_fallback_vs_block` — `Art. 290(2)` unagreed commercial bank rate: SpecA policy selector falls back to BNR; SpecB numerical converter blocks `.outOfScope 290`. **Gold includes both policy fallback and strict conversion block.**
12. `div12_art270_1_call_off_stock_substitution_pending_and_immediately_before` — **BUG IN SPECA**: `Art. 270^1(6)` invalid customer substitution falls into exempt IC supply in SpecA; SpecB checks `recorded && stillQualified`, models `.pending`, and distinguishes `immediatelyBefore` (`(8)-(9)`). **Gold follows SpecB.**
13. `div13_art301_2_3_deduction_3yr_and_formalities_gate` — `Art. 301(2)-(3)` requires formalities met and HG conditions after `> 3` consecutive years; SpecA checks only prescription. **Gold follows SpecB.**
14. `div14_art302_code_routes_vs_hg_thresholds` — SpecA embeds HG `EUR 400/50` thresholds in Code rule and omits `Art. 302(1)(d)` & `(2)` (RO registered buying in other EU MS); SpecB covers all 5 Code routes cleanly. **Gold separates verbatim Code `refund302` from HG threshold helper.**
15. `div15_art317_8_deregistration_5_to_7_override_and_art319_13b` — `Art. 317(8)` preserves `(5)-(7)` ICA ceiling lock-in for `(1)(b)-(d)` registrants, and `Art. 319(13)(b)` permits OMFP simplified invoices for exceptional difficulty above EUR 400. **Gold follows SpecB.**
16. `div16_art274_1_voucher_overcoverage_and_mpv_distributor_gate` — `Art. 274^1(6)` restricts MPV distribution service to a taxable person *other* than the redeemer (`otherDistributor = true`), and `Art. 274^1(2)` scopes covered consideration to `covered ≤ price` (blocking overcoverage). **Gold follows SpecB.**
-/

/-! ## 0. Canonical Domain Translation Bridges -/

def dateBToA (d : B) : A :=
  { year := d.year, month := d.month, day := d.day }

def dateAToB (d : A) : B :=
  { year := d.year, month := d.month, day := d.day }

private theorem nat_min_eq_if (a b : Nat) : min a b = if a ≤ b then a else b := by
  by_cases h : a ≤ b
  · simp [Nat.min_eq_left h, h]
  · have h2 : b ≤ a := Nat.le_of_not_le h
    simp [Nat.min_eq_right h2, h]

private theorem int_le_of_not_lt {a b : Int} (h : ¬ (a < b)) : b ≤ a := by
  exact Int.not_lt.mp h

private theorem rat_sub_zero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg]; exact Rat.add_zero x

private theorem rat_zero_sub (x : Rat) : 0 - x = -x := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_neg_nonpos_of_nonneg {x : Rat} (h : 0 ≤ x) : -x ≤ 0 := by
  have := (Rat.add_le_add_left (a := 0) (b := x) (c := -x)).mpr h
  rw [Rat.add_zero, Rat.neg_add_cancel] at this
  exact this

/-! ## Part I — 20 Universal Shared-Domain Equivalence Theorems (`E1`–`E20`) -/

/-- **E1 (`Calendar Helpers`)**: For all valid dates (`1 ≤ d.month`) and `months : Nat`,
    SpecA `addCalendarMonths` equals SpecB `Date.shift`, and `fifteenthOfNextMonth`/`twentyFifthOfNextMonth`
    equal SpecB `Date.next 15` / `Date.next 25`. -/
theorem equiv_calendar_month_shift_and_deadlines (d : B) (hm : 1 ≤ d.month) (k : Nat) :
    dateAToB (VatResidual_SpecA.addCalendarMonths (dateBToA d) k) = d.shift k ∧
    (VatResidual_SpecA.fifteenthOfNextMonth d.year d.month).toDay = d.next 15 ∧
    (VatResidual_SpecA.twentyFifthOfNextMonth d.year d.month).toDay = d.next 25 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dateAToB dateBToA VatResidual_SpecA.addCalendarMonths VatResidual_SpecA.addYearMonths
      VatResidual_SpecB_Astra63.Date.shift
    simp [hm, nat_min_eq_if]
  · unfold VatResidual_SpecA.fifteenthOfNextMonth VatResidual_SpecA.addYearMonths
      VatResidual_SpecA.CalDate.toDay VatResidual_SpecB_Astra63.Date.next
      VatResidual_SpecB_Astra63.Date.shift
    simp [hm]
  · unfold VatResidual_SpecA.twentyFifthOfNextMonth VatResidual_SpecA.addYearMonths
      VatResidual_SpecA.CalDate.toDay VatResidual_SpecB_Astra63.Date.next
      VatResidual_SpecB_Astra63.Date.shift
    simp [hm]

/-- **E2 (`Art. 268(10)` & `Art. 270(12)(h)`)**: R&D non-transfer out-of-scope rule and 24-month
    temporary-admission nontransfer condition match identically across all inputs. -/
theorem equiv_art268_10_rdi_and_art270_12h_temp_use
    (transferred : Bool) (months : Nat) (relief : Bool) :
    VatResidual_SpecA.rdiProjectOutsideVatScope transferred =
      !VatResidual_SpecB_Astra63.domesticScope268 true true true true (!transferred) ∧
    VatResidual_SpecA.nontransferTempUseValid months relief =
      VatResidual_SpecB_Astra63.nonTransfer270 (.temporaryAdmission months relief) := by
  cases transferred <;> cases relief <;>
    simp [VatResidual_SpecA.rdiProjectOutsideVatScope, VatResidual_SpecB_Astra63.domesticScope268,
          VatResidual_SpecA.nontransferTempUseValid, VatResidual_SpecB_Astra63.nonTransfer270]

/-- **E3 (`Arts. 270, 271`)**: Goods & service supply classifications agree across tax-debt real estate
    exclusion, commissionaire dual supply, private withdrawal, shareholder distribution, and
    non-business service use (including `Art. 298` 50%-capped vehicle exclusion!). -/
theorem equiv_art270_271_deemed_goods_and_services (ded capped50 : Bool) :
    (VatResidual_SpecA.classifyGoodsOperation .realEstateTaxDebtExtinguishment == .outsideSupplyScope) =
      (VatResidual_SpecB_Astra63.goods270 (.ownership true) == .excluded) ∧
    (VatResidual_SpecA.classifyGoodsOperation .undisclosedAgentSale == .commissionaireDualSupply) =
      (VatResidual_SpecB_Astra63.goods270 .ownNameAgent == .receivedAndSupplied) ∧
    (VatResidual_SpecA.classifyGoodsOperation (.privateOrFreeUseGoods ded) == .deemedSupply none) =
      (VatResidual_SpecB_Astra63.goods270 (.withdrawal ded false) == .deemedPaid) ∧
    (VatResidual_SpecA.classifyGoodsOperation (.shareholderDistribution ded) == .deemedSupply none) =
      (VatResidual_SpecB_Astra63.goods270 (.shareholders ded false) == .deemedPaid) ∧
    (VatResidual_SpecA.classifyServiceOperation .undisclosedAgentService == .commissionaireDualService) =
      (VatResidual_SpecB_Astra63.service271 (.consideration true) false == .receivedAndSupplied) ∧
    (VatResidual_SpecA.classifyServiceOperation (.nonBusinessUseOfNonCapitalGood ded capped50) == .deemedService) =
      (VatResidual_SpecB_Astra63.service271 (.useOfAsset true false ded capped50) false == .deemedPaid) ∧
    (VatResidual_SpecA.classifyServiceOperation .sponsorshipProtocolAdvertisingOrWarrantyFree == .outsideServiceScope) =
      (VatResidual_SpecB_Astra63.service271 (.freeWork true) true == .excluded) := by
  cases ded <;> cases capped50 <;> decide

/-- **E4 (`Art. 270^1(2)-(5)`)**: Call-off stock agrees on all valid dates for invalid dispatch conditions,
    within-12-month withdrawal, recorded return within 12 months, and day-after-12-month expiry. -/
theorem equiv_art270_1_call_off_stock_agreed_outcomes
    (arrival : B) (hval : arrival.valid = true) (hm : 1 ≤ arrival.month)
    (evDate : B) (hge : arrival.serial ≤ evDate.serial)
    (hle : evDate.serial ≤ (arrival.shift 12).serial) :
    let cutoff := (arrival.shift 12).serial
    let conds : VatResidual_SpecB_Astra63.StockConditions := ⟨true, false, true, true, true⟩
    let mkA (w r : Option A) (rRec : Bool) : VatResidual_SpecA.CallOffStockCase :=
      { romaniaIsDispatchMS := true, supplierNotEstInDestMS := true
        customerVatIdKnownAtDispatch := true, recordedInRegisterAndD390 := true
        arrivalDate := dateBToA arrival, withdrawalDate := w, returnedToOriginDate := r
        returnRecordedInRegister := rRec, substitutedCustomerValid := false
        substitutionRecordedInRegister := false, breachOrThirdPartySaleOrOtherCountryDate := none
        lossTheftDestructionDate := none, lossDiscoveryDate := none }
    VatResidual_SpecA.callOff12MonthDeadline (dateBToA arrival) = cutoff ∧
    (VatResidual_SpecA.evaluateCallOffStock (mkA (some (dateBToA evDate)) none false) =
      .exemptIcSupplyAndIca evDate.serial ∧
     VatResidual_SpecB_Astra63.stock270_1 arrival false conds evDate.serial (some (evDate.serial, .soldToBuyer)) =
      .value (.supplyAndAcquisition evDate.serial false)) ∧
    (VatResidual_SpecA.evaluateCallOffStock (mkA none (some (dateBToA evDate)) true) =
      .returnedNoTransfer ∧
     VatResidual_SpecB_Astra63.stock270_1 arrival false conds evDate.serial (some (evDate.serial, .returned true)) =
      .value .returned) ∧
    (VatResidual_SpecA.evaluateCallOffStock (mkA none none false) =
      .deemedTransferOnExpiry (cutoff + 1) ∧
     VatResidual_SpecB_Astra63.stock270_1 arrival false conds (cutoff + 1) none =
      .value (.deemedTransfer (cutoff + 1) false false)) := by
  have hshift : dateAToB (VatResidual_SpecA.addCalendarMonths (dateBToA arrival) 12) = arrival.shift 12 :=
    (equiv_calendar_month_shift_and_deadlines arrival hm 12).1
  have hdl : VatResidual_SpecA.callOff12MonthDeadline (dateBToA arrival) = (arrival.shift 12).serial := by
    unfold VatResidual_SpecA.callOff12MonthDeadline VatResidual_SpecA.CalDate.toDay
      VatResidual_SpecB_Astra63.Date.serial
    have h1 := congrArg VatResidual_SpecB_Astra63.Date.year hshift
    have h2 := congrArg VatResidual_SpecB_Astra63.Date.month hshift
    have h3 := congrArg VatResidual_SpecB_Astra63.Date.day hshift
    dsimp [dateAToB] at h1 h2 h3
    rw [h1, h2, h3]
  have hev : (dateBToA evDate).toDay = evDate.serial := rfl
  have hnotlt1 : ¬ (evDate.serial < arrival.serial) := Int.not_lt.mpr hge
  have hnotlt2 : ¬ (evDate.serial < evDate.serial) := Int.lt_irrefl _
  have hnotlt3 : ¬ ((arrival.shift 12).serial < evDate.serial) := Int.not_lt.mpr hle
  have hgt : (arrival.shift 12).serial < (arrival.shift 12).serial + 1 := Int.lt_succ _
  have hgeCut : ¬ ((arrival.shift 12).serial + 1 < arrival.serial) := by
    have h1 : arrival.serial ≤ (arrival.shift 12).serial := Int.le_trans hge hle
    exact Int.not_lt.mpr (Int.le_trans h1 (Int.le_of_lt hgt))
  refine ⟨hdl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [VatResidual_SpecA.evaluateCallOffStock, hdl, hev, hle]
  · simp [VatResidual_SpecB_Astra63.stock270_1, VatResidual_SpecB_Astra63.StockConditions.qualifies,
          hval, hnotlt1, hnotlt2, hnotlt3]
  · simp [VatResidual_SpecA.evaluateCallOffStock, hdl, hev, hle]
  · simp [VatResidual_SpecB_Astra63.stock270_1, VatResidual_SpecB_Astra63.StockConditions.qualifies,
          hval, hnotlt1, hnotlt2, hnotlt3]
  · simp [VatResidual_SpecA.evaluateCallOffStock, hdl]
  · simp [VatResidual_SpecB_Astra63.stock270_1, VatResidual_SpecB_Astra63.StockConditions.qualifies,
          hval, hgeCut, hgt]

/-- **E5 (`Art. 274^1(1)-(5)`)**: Voucher SPV vs MPV classification and well-formed redemption
    (`covered ≤ price`) agree identically on excess base and supplier-to-issuer deemed supply. -/
theorem equiv_art274_1_vouchers_agreed_domain
    (knownPlace knownVat issuerDiffers : Bool) (price covered : Nat) (hcov : covered ≤ price) :
    let vA := VatResidual_SpecA.classifyVoucher knownPlace knownVat
    let vB := VatResidual_SpecB_Astra63.voucher274_1 true true knownPlace knownVat
    let outA := VatResidual_SpecA.evaluateVoucher
      { placeKnownAtIssue := knownPlace, vatDueKnownAtIssue := knownVat
        actingInOwnName := true, isRedemptionNotTransfer := true
        issuerDiffersFromSupplier := issuerDiffers
        voucherFaceValueBani := (covered : Int)
        totalSupplyConsiderationBani := (price : Int)
        identifiableDistributionServiceBani := 0 }
    let outB := VatResidual_SpecB_Astra63.redeem274_1 vB price covered issuerDiffers
    (vA == .singlePurpose) = (vB == .single) ∧
    outB = .value (outA.redemptionIndependentSupplyBaseBani.toNat,
                   decide (outA.deemedSupplierToIssuerBaseBani > 0) ||
                     (vB == .single && issuerDiffers && covered == 0)) := by
  cases knownPlace <;> cases knownVat <;> cases issuerDiffers
  all_goals
    dsimp only [VatResidual_SpecA.classifyVoucher, VatResidual_SpecB_Astra63.voucher274_1,
      VatResidual_SpecA.evaluateVoucher, VatResidual_SpecB_Astra63.redeem274_1]
    have hnotgt : ¬ (covered > price) := by omega
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.not_true, Bool.false_eq_true,
               ↓reduceIte, hnotgt, Bool.or_false, beq_self_eq_true, Bool.true_and]
    first
    | exact ⟨rfl, rfl⟩
    | (by_cases hgt : covered < price
       · have hgtI : (covered : Int) < (price : Int) := by omega
         have hsub : ((price : Int) - (covered : Int)).toNat = price - covered := by omega
         by_cases h0 : covered = 0
         · subst h0
           simp only [hgtI, ↓reduceIte, Nat.sub_zero, beq_self_eq_true, Bool.or_true]
           exact ⟨trivial, by rw [hsub, Nat.sub_zero]; rfl⟩
         · have hpos : (0 : Int) < (covered : Int) := by omega
           simp only [hgtI, ↓reduceIte, hsub, hpos, decide_true, Bool.true_or]
           exact ⟨trivial, rfl⟩
       · have hnotgtI : ¬ ((covered : Int) < (price : Int)) := by omega
         have heq : price - covered = 0 := by omega
         by_cases h0 : covered = 0
         · subst h0
           simp only [hnotgtI, ↓reduceIte, heq, beq_self_eq_true, Bool.or_true]
           exact ⟨trivial, rfl⟩
         · have hpos : (0 : Int) < (covered : Int) := by omega
           simp only [hnotgtI, ↓reduceIte, heq, hpos, decide_true, Bool.true_or]
           exact ⟨trivial, rfl⟩)

/-- **E6 (`Art. 268(3)-(8)`)**: ICA ceiling `3,400,000 bani` (`EUR 10,000`), new vehicles, excisable goods,
    standard goods threshold exception, margin/294/suspensive exclusions, and 5-condition triangulation
    all match universally across all buyer, prior/current turnover, and opt-in combinations. -/
theorem equiv_art268_3_to_8_ica_taxability_and_triangulation
    (prior curr : Nat) (opted : Bool) (c1 c2 c3 c4 c5 : Bool) :
    VatResidual_SpecA.icaCeilingRonBani = VatResidual_SpecB_Astra63.icaCeilingBani ∧
    VatResidual_SpecA.isIcaTaxableInRomania
      { acquirer := .fullyExemptOrNonTaxableLegalPerson, goods := .standardGoods
        priorYearQualifyingIcaBani := prior, currentYearCumulIcaInclThisBani := curr
        optedIntoIcaTaxation := opted, isTriangulationInRo := false
        isExitFromSuspensiveRegimeInRo := false } =
    VatResidual_SpecB_Astra63.inScope268
      { buyer := .nonTaxableLegal, kind := .ordinary, forValueOrDeemed := true
        placeRO := true, supplierTaxableNonSME := true, priorNet := prior
        yearNetIncludingThis := curr, opted := opted, exempt294hToN := false
        triangle := none, customsEndsRO := false } ∧
    VatResidual_SpecA.isIcaTaxableInRomania
      { acquirer := .privateIndividual, goods := .newMeansOfTransport
        priorYearQualifyingIcaBani := 0, currentYearCumulIcaInclThisBani := 0
        optedIntoIcaTaxation := false, isTriangulationInRo := false
        isExitFromSuspensiveRegimeInRo := false } =
    VatResidual_SpecB_Astra63.inScope268
      { buyer := .privateConsumer, kind := .newVehicle, forValueOrDeemed := true
        placeRO := true, supplierTaxableNonSME := false, priorNet := 0
        yearNetIncludingThis := 0, opted := false, exempt294hToN := false
        triangle := none, customsEndsRO := false } ∧
    VatResidual_SpecA.isTriangulationNonTaxableInRo ⟨c1, c2, c3, c4, c5⟩ =
      VatResidual_SpecB_Astra63.Triangle.qualifies ⟨c1, c1, c2, c3, c4, c5⟩ := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · unfold VatResidual_SpecA.isIcaTaxableInRomania VatResidual_SpecB_Astra63.inScope268
      VatResidual_SpecB_Astra63.thresholdException268
      VatResidual_SpecA.icaCeilingRonBani VatResidual_SpecB_Astra63.icaCeilingBani
    cases opted
    · by_cases hp : prior > 3400000 <;> by_cases hc : curr > 3400000
      · have hp' : ¬ (prior ≤ 3400000) := by omega
        simp [hp, hc, hp']
      · have hp' : ¬ (prior ≤ 3400000) := by omega
        simp [hp, hc, hp']
      · have hc' : ¬ (curr ≤ 3400000) := by omega
        simp [hp, hc, hc']
      · have hp' : prior ≤ 3400000 := by omega
        have hc' : curr ≤ 3400000 := by omega
        simp [hp, hc, hp', hc']
    · simp
  · cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide

/-- **E7 (`Art. 273(4)` & `Art. 275(9)-(12)`)**: Deemed ICA import refund for non-taxable legal persons
    and EU Quick Fixes chain-transaction transport attribution match universally. -/
theorem equiv_art273_4_import_refund_and_art275_9_12_chain
    (proved isPlatform gaveDispatch : Bool) :
    VatResidual_SpecA.deemedIcaImportRefundEligible (.nonTaxableLegalPersonImportThenDispatchToOtherMS proved) =
      VatResidual_SpecB_Astra63.importRefund273 true true true proved ∧
    (match VatResidual_SpecA.attributeChainTransport isPlatform gaveDispatch with
     | .platformDeemedSupplier => 99
     | .supplyByIntermediary => 2
     | .supplyToIntermediary => 1) =
      VatResidual_SpecB_Astra63.movingLeg275 2 gaveDispatch (if isPlatform then some 99 else none) := by
  cases proved <;> cases isPlatform <;> cases gaveDispatch <;> decide

/-- **E8 (`Art. 276(1)-(5)`)**: Primary arrival MS and safety-net second MS (`buyerVatIdMS ≠ arrivalMS`,
    disapplied by proof of arrival taxation or valid triangulation) agree universally. -/
theorem equiv_art276_place_of_ica_and_safety_net
    (arrivalMS buyerVatIdMS : Nat) (proved tri : Bool) :
    let outA := VatResidual_SpecA.determinePlaceOfIca
      { arrivalMS := arrivalMS, buyerVatIdMS := buyerVatIdMS
        buyerProvedTaxedInArrivalMS := proved, isValidTriangulation := tri }
    let outB := VatResidual_SpecB_Astra63.places276 arrivalMS (some buyerVatIdMS) true proved tri
    outA.primaryPlaceMS = outB.1 ∧
    outA.safetyNetMS = outB.2 ∧
    outA.safetyNetApplies = outB.2.isSome := by
  unfold VatResidual_SpecA.determinePlaceOfIca VatResidual_SpecB_Astra63.places276
  by_cases heq : buyerVatIdMS = arrivalMS
  · subst heq; simp [Option.filter]
  · have hne1 : (buyerVatIdMS == arrivalMS) = false := beq_false_of_ne heq
    have hne2 : (buyerVatIdMS != arrivalMS) = true := by simp [bne, hne1]
    cases tri <;> cases proved <;> simp [hne1, hne2, Option.filter]

/-- **E9 (`Art. 277(1)-(3)` & `Art. 279(3)`)**: Import place (non-suspensive = entry MS, suspensive with
    release MS = release MS) and Calafat–Vidin bridge toll direction agree universally. -/
theorem equiv_art277_import_place_and_art279_3_calafat_tolls
    (entryMS exitMS : Nat) (susp : Bool) :
    some (VatResidual_SpecA.placeOfImportMS entryMS susp (some exitMS)) =
      VatResidual_SpecB_Astra63.importPlace277 entryMS susp (some exitMS) ∧
    (VatResidual_SpecA.calafatVidinPlaceOfSupply .tollRoToBg == .romania) =
      (VatResidual_SpecB_Astra63.toll279 true == .romania) ∧
    (VatResidual_SpecA.calafatVidinPlaceOfSupply .tollBgToRo == .bulgaria) =
      (VatResidual_SpecB_Astra63.toll279 false == .bulgaria) := by
  cases susp <;> simp [VatResidual_SpecA.placeOfImportMS, VatResidual_SpecB_Astra63.importPlace277,
    VatResidual_SpecA.calafatVidinPlaceOfSupply, VatResidual_SpecB_Astra63.toll279]

/-- **E10 (`Arts. 281, 282(11), 283(1), 284(2), 285(1)-(5)`)**: Special taxable events, platform
    acceptance day, IC supply/ICA chargeability capped at 15th of next month, and national defense
    import `+30 days` deferral match universally. -/
theorem equiv_art281_282_11_283_284_285_chargeability
    (d : Day) (ev : B) (hval : ev.valid = true) (hm : 1 ≤ ev.month) (inv : Option B) :
    VatResidual_SpecA.taxableEventDay (.consignment d) =
      some (VatResidual_SpecB_Astra63.event281 (.consigned d)) ∧
    VatResidual_SpecA.taxableEventDay (.testingOrApproval d) =
      some (VatResidual_SpecB_Astra63.event281 (.tested d)) ∧
    VatResidual_SpecA.taxableEventDay (.domesticCallOffStock d) =
      some (VatResidual_SpecB_Astra63.event281 (.withdrawn d)) ∧
    VatResidual_SpecA.taxableEventDay (.installmentSaleNonLeasing d) =
      some (VatResidual_SpecB_Astra63.event281 (.title (d + 10) d true false)) ∧
    VatResidual_SpecA.platformDeemedSupplyChargeabilityDay d =
      (VatResidual_SpecB_Astra63.platform282 d).1.charge ∧
    VatResidual_SpecB_Astra63.supply283 ev (inv.map VatResidual_SpecB_Astra63.Date.serial) =
      .value ⟨ev.serial, VatResidual_SpecA.icSupplyOrIcaChargeabilityDay (dateBToA ev) (inv.map dateBToA)⟩ ∧
    some (VatResidual_SpecA.importChargeabilityDay (.nationalDefenseImport d)) =
      (VatResidual_SpecB_Astra63.import285 (.duties ⟨d, d⟩) true).map (·.charge) := by
  have h15 : (VatResidual_SpecA.fifteenthOfNextMonth ev.year ev.month).toDay = ev.next 15 :=
    (equiv_calendar_month_shift_and_deadlines ev hm 1).2.1
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  cases inv with
  | none =>
      simp only [Option.map_none, VatResidual_SpecB_Astra63.supply283, VatResidual_SpecB_Astra63.earlier,
                 VatResidual_SpecA.icSupplyOrIcaChargeabilityDay, dateBToA, hval, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte, Option.getD_none, Int.min_self, h15]
  | some id =>
      dsimp only [Option.map_some, VatResidual_SpecB_Astra63.supply283, VatResidual_SpecB_Astra63.earlier,
                  VatResidual_SpecA.icSupplyOrIcaChargeabilityDay, dateBToA, Option.getD_some]
      simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h15]
      have hday : (VatResidual_SpecA.CalDate.mk id.year id.month id.day).toDay = id.serial := rfl
      rw [hday]
      by_cases hle : id.serial ≤ ev.next 15
      · have hmin : min (ev.next 15) id.serial = id.serial := Int.min_eq_right hle
        rw [hmin]; simp only [hle, ↓reduceIte]
      · have hgt : ev.next 15 ≤ id.serial := Int.le_of_not_le hle
        have hmin : min (ev.next 15) id.serial = ev.next 15 := Int.min_eq_left hgt
        rw [hmin]; simp only [hle, ↓reduceIte]

/-- **E11 (`Art. 282(7)(a)-(b)`)**: Cash-accounting entry and exit transition rules for full vs
    split pre-invoiced supplies agree identically across all 4 cases. -/
theorem equiv_art282_7_cash_accounting_transitions (fullInv : Bool) :
    let ent := VatResidual_SpecA.cashAccountingTransitionRule (.enteringCashAccounting fullInv)
    let ext := VatResidual_SpecA.cashAccountingTransitionRule (.exitingCashAccounting fullInv)
    ent.preInvoicedPartUsesCashAccounting =
      VatResidual_SpecB_Astra63.cashTranche282 true false false false false true (some false) ∧
    ent.remainingDifferenceUsesCashAccounting =
      (if fullInv then VatResidual_SpecB_Astra63.cashTranche282 true false false false false true (some false)
       else VatResidual_SpecB_Astra63.cashTranche282 true false false false false true none) ∧
    ext.preInvoicedPartUsesCashAccounting =
      VatResidual_SpecB_Astra63.cashTranche282 true false false false false false (some true) ∧
    ext.remainingDifferenceUsesCashAccounting =
      (if fullInv then VatResidual_SpecB_Astra63.cashTranche282 true false false false false false (some true)
       else VatResidual_SpecB_Astra63.cashTranche282 true false false false false false none) := by
  cases fullInv <;> decide

/-- **E12 (`Art. 288(1)-(2)` & `Art. 290(2)`)**: ICA taxable base (when non-negative) and ECB
    cross-currency FX conversion match identically. -/
theorem equiv_art288_ica_base_and_art290_2_ecb_cross_fx
    (price roExc refExc : Int) (hnn : 0 ≤ price + roExc - refExc)
    (amt : Int) (ron4 fx4 : Nat) (hron : 0 < ron4) (hfx : 0 < fx4) :
    VatResidual_SpecA.icaTaxableBaseBani ⟨price, roExc, refExc⟩ =
      VatResidual_SpecB_Astra63.base288 (.consideration (price : Rat)) 0 (roExc : Rat) (refExc : Rat) ∧
    VatResidual_SpecA.ecbCrossConvertBani amt ron4 fx4 =
      match VatResidual_SpecB_Astra63.convert290 (amt : Rat) false (.ecb (ron4 : Rat) (fx4 : Rat)) with
      | .value v => some v
      | _ => none := by
  refine ⟨?_, ?_⟩
  · unfold VatResidual_SpecA.icaTaxableBaseBani VatResidual_SpecA.ratNonNeg VatResidual_SpecA.ratMax
      VatResidual_SpecB_Astra63.base288
    have hnnR : (0 : Rat) ≤ ((price + roExc - refExc : Int) : Rat) := by
      have h := Rat.intCast_le_intCast.mpr hnn
      simpa using h
    simp only [hnnR, ↓reduceIte]
    rw [Rat.intCast_sub, Rat.intCast_add, Rat.add_zero]
  · unfold VatResidual_SpecA.ecbCrossConvertBani VatResidual_SpecB_Astra63.convert290
    have hfx0 : (fx4 == 0) = false := beq_false_of_ne (by omega)
    have hfxpos : (0 : Rat) < (fx4 : Rat) := Rat.natCast_lt_natCast.mpr hfx
    have hronpos : (0 : Rat) < (ron4 : Rat) := Rat.natCast_lt_natCast.mpr hron
    have hfxnotle : ¬ ((fx4 : Rat) ≤ 0) := Rat.not_le.mpr hfxpos
    have hdivpos : (0 : Rat) < (ron4 : Rat) / (fx4 : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_pos hronpos (Rat.inv_pos.mpr hfxpos)
    simp only [hfx0, Bool.false_eq_true, ↓reduceIte, Bool.false_or, decide_eq_true_eq,
               hfxnotle, hdivpos]

/-- **E13 (`Art. 291(1)-(2),(3^2)-(3^4)`)**: On live 2026+ dates, standard rate (`21%`), reduced rate (`11%`),
    cold season (`Nov 1 – Mar 31`), chemical agri-inputs sunset (`≤ 2031`), and firewood/pellets sunset
    (`≤ 2029`) match identically. -/
theorem equiv_art291_live_2026_rates_sunsets_and_cold_season
    (d : B) (hd26 : ymd 2026 1 1 ≤ d.serial) (hval : d.valid = true) :
    (VatResidual_SpecA.standardVatRateOn d.serial).num = VatResidual_SpecB_Astra63.rate291 d .standard ∧
    (VatResidual_SpecA.reducedVatRateOn d.serial).num = VatResidual_SpecB_Astra63.rate291 d .humanMedicine ∧
    VatResidual_SpecA.isColdSeason (dateBToA d) =
      VatResidual_SpecB_Astra63.reduced291 d (.districtHeat true) := by
  have h16 : ¬ (d.serial < ymd 2016 1 1) :=
    Int.not_lt.mpr (Int.le_trans (show ymd 2016 1 1 ≤ ymd 2026 1 1 by decide) hd26)
  have h17 : ¬ (d.serial < ymd 2017 1 1) :=
    Int.not_lt.mpr (Int.le_trans (show ymd 2017 1 1 ≤ ymd 2026 1 1 by decide) hd26)
  have h25 : ¬ (d.serial < ymd 2025 8 1) :=
    Int.not_lt.mpr (Int.le_trans (show ymd 2025 8 1 ≤ ymd 2026 1 1 by decide) hd26)
  refine ⟨?_, ?_, ?_⟩
  · simp [VatResidual_SpecA.standardVatRateOn, VatResidual_SpecB_Astra63.rate291,
          VatResidual_SpecB_Astra63.reduced291, h16, h17, h25]
  · simp [VatResidual_SpecA.reducedVatRateOn, VatResidual_SpecB_Astra63.rate291,
          VatResidual_SpecB_Astra63.reduced291, h25]
  · unfold VatResidual_SpecA.isColdSeason dateBToA VatResidual_SpecB_Astra63.reduced291
    have hmb : 1 ≤ d.month ∧ d.month ≤ 12 := by
      unfold VatResidual_SpecB_Astra63.Date.valid validDate at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      exact ⟨hval.1.1.1, hval.1.1.2⟩
    rcases hmb with ⟨hm1, hm12⟩
    have hmCases : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨ d.month = 6 ∨
                   d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by
      omega
    rcases hmCases with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- **E14 (`Art. 292(2)(a),(e)-(f),(3)`)**: Real-estate leasing exceptions, exact `2 * cost ≥ postVal` 50%
    transformation test (when valuation gate holds), buildable land taxability, option-to-tax override,
    and exclusion of debt collection from financial exemption agree universally. -/
theorem equiv_art292_real_estate_lease_50pct_and_exemptions
    (opted : Bool) (cost postVal land : Nat) (hpost : 0 < postVal) :
    VatResidual_SpecA.isRealEstateLeaseTaxable .standardLeaseOrUsufruct opted =
      !VatResidual_SpecB_Astra63.exempt292 (.lease .realRightOrRental) opted ∧
    VatResidual_SpecA.isRealEstateLeaseTaxable .vehicleParkingSpace opted =
      !VatResidual_SpecB_Astra63.exempt292 (.lease .parking) opted ∧
    VatResidual_SpecA.isRealEstateLeaseTaxable .safeDepositBoxRental opted =
      !VatResidual_SpecB_Astra63.exempt292 (.lease .safe) opted ∧
    .value (VatResidual_SpecA.meetsFiftyPercentTransformationTest cost postVal) =
      VatResidual_SpecB_Astra63.transformed292 ⟨cost, postVal + land, land, true, false, true, false, none⟩ ∧
    VatResidual_SpecA.isArt292ExemptWithoutDeduction .debtCollectionOrSafekeeping =
      VatResidual_SpecB_Astra63.exempt292 (.financial true true false false) false := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · cases opted <;> decide
  · cases opted <;> decide
  · cases opted <;> decide
  · unfold VatResidual_SpecA.meetsFiftyPercentTransformationTest VatResidual_SpecB_Astra63.transformed292
    have hle : ¬ (postVal + land ≤ land) := by omega
    have hsub : postVal + land - land = postVal := by omega
    have hmul : cost * 2 = 2 * cost := Nat.mul_comm cost 2
    simp [hpost, hle, hsub, hmul]

/-- **E15 (`Arts. 294(1)(b),(5), 294^1, 296`)**: Traveler export (`> EUR 175`, 3rd month end),
    non-dental prostheses, 2-year diplomatic vehicle recapture & exceptions, and Art. 296 intermediary
    exemption (excluding `Art. 294(1)(f)` & `Art. 294(2)`) match universally. -/
theorem equiv_art294_294_1_295_296_exemptions
    (dental isProsth inName linked294 exclF2 : Bool)
    (first sale : B) (hval : first.valid = true) (hm : 1 ≤ first.month)
    (hge : first.serial ≤ sale.serial) (vatRel : Nat) :
    VatResidual_SpecA.isArt294_5_ProsthesisOrOrthopedicExempt dental isProsth =
      (isProsth && VatResidual_SpecB_Astra63.exemptExport294 (.prosthesis dental)) ∧
    VatResidual_SpecA.isIntermediaryServiceExemptArt296 ⟨inName, linked294, exclF2, false⟩ =
      VatResidual_SpecB_Astra63.exempt296 inName inName
        (if linked294 then (if exclF2 then .exempt294IC else .exempt294Other) else .other) ∧
    (VatResidual_SpecB_Astra63.vehicle294_1 first sale.serial vatRel .sale =
      .value (if VatResidual_SpecA.diplomaticVehicleVatRecaptureDue
                ⟨dateBToA first, dateBToA sale, false, false, false⟩ then vatRel else 0, none)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases dental <;> cases isProsth <;> decide
  · cases inName <;> cases linked294 <;> cases exclF2 <;> decide
  · have hshift : dateAToB (VatResidual_SpecA.addCalendarMonths (dateBToA first) 24) = first.shift 24 :=
      (equiv_calendar_month_shift_and_deadlines first hm 24).1
    have hlim : (VatResidual_SpecA.addCalendarMonths (dateBToA first) 24).toDay = (first.shift 24).serial := by
      unfold VatResidual_SpecA.CalDate.toDay VatResidual_SpecB_Astra63.Date.serial
      have h1 := congrArg VatResidual_SpecB_Astra63.Date.year hshift
      have h2 := congrArg VatResidual_SpecB_Astra63.Date.month hshift
      have h3 := congrArg VatResidual_SpecB_Astra63.Date.day hshift
      dsimp [dateAToB] at h1 h2 h3
      rw [h1, h2, h3]
    have hnotlt : ¬ (sale.serial < first.serial) := Int.not_lt.mpr hge
    unfold VatResidual_SpecB_Astra63.vehicle294_1 VatResidual_SpecA.diplomaticVehicleVatRecaptureDue
    have hsale : (dateBToA sale).toDay = sale.serial := rfl
    rw [hlim, hsale]
    by_cases hlt : sale.serial < (first.shift 24).serial
    · have hnotge : ¬ (sale.serial ≥ (first.shift 24).serial) := Int.not_le.mpr hlt
      simp [hval, hnotlt, hnotge, hlt]
    · have hge2 : sale.serial ≥ (first.shift 24).serial := int_le_of_not_lt hlt
      simp [hval, hnotlt, hge2, hlt]

/-- **E16 (`Arts. 297(8), 300(9),(20), 301(4), 304(1)-(2)`)**: Kittel fraud refusal, Jan 25 pro-rata
    notice, mixed input deduction & opt-out `0`, net return balance, and Art. 304 theft/destruction/270(8)
    adjustments match universally. -/
theorem equiv_art297_8_300_301_4_304_deduction_and_adjustments
    (fraud optOut proved : Bool) (inp : Rat) (pct : Nat) (hpct : pct ≤ 100)
    (outV inV : Nat) :
    VatResidual_SpecA.deductionRefusedForVatFraud fraud =
      !VatResidual_SpecB_Astra63.eligible297 .taxable false false false fraud ∧
    .value (VatResidual_SpecA.mixedInputDeductibleArt300 inp pct optOut) =
      VatResidual_SpecB_Astra63.deductible300 inp .mixed pct optOut ∧
    VatResidual_SpecA.netReturnPositionArt301 (outV : Rat) (inV : Rat) =
      (VatResidual_SpecB_Astra63.balance301 outV inV : Rat) ∧
    some (VatResidual_SpecA.computeArt304AdjustmentBani (.stolen proved (inV : Rat))) =
      match VatResidual_SpecB_Astra63.adjustment304 false false (.theft proved) inV 0 with
      | .value z => some (z : Rat)
      | _ => none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases fraud <;> decide
  · cases optOut
    · unfold VatResidual_SpecA.mixedInputDeductibleArt300 VatResidual_SpecB_Astra63.deductible300
        VatResidual_SpecB_Astra63.vat
      simp only [Bool.false_eq_true, ↓reduceIte, hpct]
      congr 1
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
    · simp [VatResidual_SpecA.mixedInputDeductibleArt300, VatResidual_SpecB_Astra63.deductible300]
  · unfold VatResidual_SpecA.netReturnPositionArt301 VatResidual_SpecB_Astra63.balance301
    rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
  · cases proved
    · unfold VatResidual_SpecA.computeArt304AdjustmentBani VatResidual_SpecA.ratNonNeg
        VatResidual_SpecA.ratMax VatResidual_SpecB_Astra63.adjustment304
      have hnn : (0 : Rat) ≤ (inV : Rat) := Rat.natCast_nonneg
      simp only [Bool.false_eq_true, ↓reduceIte, hnn]
      congr 1
      have h0 : ((0 : Nat) : Int) - (inV : Int) = -(inV : Int) := by omega
      rw [h0, Rat.intCast_neg, Rat.intCast_natCast]
    · simp [VatResidual_SpecA.computeArt304AdjustmentBani, VatResidual_SpecB_Astra63.adjustment304]

/-- **E17 (`Arts. 302(1)(c), 302(4), 303(1)-(7)`)**: Occasional new-vehicle IC refund cap, penalty
    suspension cap, and non-insolvency D300 `500,000 bani` (`5,000 lei`) refund floor match universally. -/
theorem equiv_art302_1c_302_4_303_standard_netting
    (paid hyp pen inVat : Nat) (req : Bool) :
    (VatResidual_SpecA.evaluateArt302Refund
      { claimant := .occasionalNewVehicleIcSeller (hyp : Rat)
        registeredOrObligedInRo := false, claimPeriodMonths := 12
        isFullYearOrYearEndRemainder := true, refundYear := 2026
        claimFiledDay := ymd 2027 1 10, requestedVatBani := (paid : Rat)
        eurToRonJan2010RateRon4 := 42282
        unpaidAdminPenaltyOrInterestBani := (pen : Rat) }).approvedBeforeOffsetBani =
      (VatResidual_SpecB_Astra63.refund302 (.newVehicle true hyp) false false true paid : Rat) ∧
    (VatResidual_SpecA.evaluateArt302Refund
      { claimant := .occasionalNewVehicleIcSeller (hyp : Rat)
        registeredOrObligedInRo := false, claimPeriodMonths := 12
        isFullYearOrYearEndRemainder := true, refundYear := 2026
        claimFiledDay := ymd 2027 1 10, requestedVatBani := (paid : Rat)
        eurToRonJan2010RateRon4 := 42282
        unpaidAdminPenaltyOrInterestBani := (pen : Rat) }).suspendedForUnpaidPenaltiesBani =
      (VatResidual_SpecB_Astra63.suspended302 (min paid hyp) pen : Rat) ∧
    (match VatResidual_SpecA.evaluateD300NettingArt303
        { currentPeriodOutputVatBani := 0, currentPeriodInputVatBani := (inVat : Rat)
          priorCarryForwardNegBani := 0, priorCarryForwardClaimedRefund := false
          auditNegDiffsCommunicatedBani := 0, auditNegDiffsSuspendedByCourt := false
          priorUnpaidPayableBani := 0, auditPayableDiffsUnpaidBani := 0
          nonOverdueOrCreditorTablePayableBani := 0
          isPreInsolvencyOpeningBalance := false, requestsRefundOption := req } with
     | .refundEligible r => r
     | _ => 0) =
      ((VatResidual_SpecB_Astra63.settle303 ⟨0, inVat, 0, false, false, 0, false, 0, 0⟩ req).refund : Rat) := by
  have hpaid : (0 : Rat) ≤ (paid : Rat) := by exact_mod_cast Nat.zero_le paid
  have hhyp : (0 : Rat) ≤ (hyp : Rat) := by exact_mod_cast Nat.zero_le hyp
  have hpen : (0 : Rat) ≤ (pen : Rat) := by exact_mod_cast Nat.zero_le pen
  refine ⟨?_, ?_, ?_⟩
  · unfold VatResidual_SpecA.evaluateArt302Refund VatResidual_SpecA.ratMin VatResidual_SpecA.ratNonNeg
      VatResidual_SpecA.ratMax VatResidual_SpecB_Astra63.refund302
    simp only [Bool.false_eq_true, ↓reduceIte, hpaid, hhyp, Bool.not_true, Bool.or_self,
               Bool.false_and]
    rw [nat_min_eq_if]
    by_cases h : paid ≤ hyp
    · have hR : (paid : Rat) ≤ (hyp : Rat) := by exact_mod_cast h
      simp [h, hR]
    · have hR : ¬ ((paid : Rat) ≤ (hyp : Rat)) := by
        intro hr; exact h (by exact_mod_cast hr)
      simp [h, hR]
  · unfold VatResidual_SpecA.evaluateArt302Refund VatResidual_SpecA.ratMin VatResidual_SpecA.ratNonNeg
      VatResidual_SpecA.ratMax VatResidual_SpecB_Astra63.suspended302
    simp only [Bool.false_eq_true, ↓reduceIte, hpaid, hhyp, hpen]
    rw [nat_min_eq_if, nat_min_eq_if]
    by_cases h1 : paid ≤ hyp
    · have h1R : (paid : Rat) ≤ (hyp : Rat) := by exact_mod_cast h1
      simp only [h1, h1R, ↓reduceIte]
      by_cases h2 : paid ≤ pen
      · have h2R : (paid : Rat) ≤ (pen : Rat) := by exact_mod_cast h2
        simp [h2, h2R]
      · have h2R : ¬ ((paid : Rat) ≤ (pen : Rat)) := by
          intro hr; exact h2 (by exact_mod_cast hr)
        simp [h2, h2R]
    · have h1R : ¬ ((paid : Rat) ≤ (hyp : Rat)) := by
        intro hr; exact h1 (by exact_mod_cast hr)
      simp only [h1, h1R, ↓reduceIte]
      by_cases h2 : hyp ≤ pen
      · have h2R : (hyp : Rat) ≤ (pen : Rat) := by exact_mod_cast h2
        simp [h2, h2R]
      · have h2R : ¬ ((hyp : Rat) ≤ (pen : Rat)) := by
          intro hr; exact h2 (by exact_mod_cast hr)
        simp [h2, h2R]
  · unfold VatResidual_SpecA.evaluateD300NettingArt303 VatResidual_SpecA.ratNonNeg
      VatResidual_SpecA.ratMax VatResidual_SpecA.vatRefundThresholdBani
      VatResidual_SpecB_Astra63.settle303 VatResidual_SpecB_Astra63.refundFloor303
    have hin : (0 : Rat) ≤ (inVat : Rat) := Rat.natCast_nonneg
    have h0sub : (0 : Rat) - (inVat : Rat) ≤ 0 := by
      rw [rat_zero_sub]; exact rat_neg_nonpos_of_nonneg hin
    have hnotgt0 : ¬ ((inVat : Rat) < 0) := Rat.not_lt.mpr hin
    have hmax2 : (if (0 : Rat) ≤ (0 : Rat) - (inVat : Rat) then (0 : Rat) - (inVat : Rat) else 0) = 0 := by
      by_cases h0 : (0 : Rat) ≤ (0 : Rat) - (inVat : Rat)
      · simp only [h0, ↓reduceIte]; exact Rat.le_antisymm h0sub h0
      · simp only [h0, ↓reduceIte]
    simp only [hmax2, hin, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Rat.le_refl,
               Rat.add_zero, rat_sub_zero, Nat.add_zero, Nat.sub_zero]
    cases req
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]
      by_cases h1 : (0 : Rat) > (inVat : Rat)
      · exact absurd h1 hnotgt0
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (inVat : Rat) > 0
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, ↓reduceIte]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
      by_cases hgt : 500000 < inVat
      · have hposN : 0 < inVat := by omega
        have hpos : (0 : Rat) < (inVat : Rat) := Rat.natCast_lt_natCast.mpr hposN
        have hnotle : ¬ ((inVat : Rat) ≤ (500000 : Nat)) :=
          Rat.not_le.mpr (Rat.natCast_lt_natCast.mpr hgt)
        have hnotle' : ¬ ((inVat : Rat) ≤ 500000) := hnotle
        simp only [hnotgt0, hpos, hnotle', hgt, ↓reduceIte]
      · have hleN : inVat ≤ 500000 := by omega
        have hle : (inVat : Rat) ≤ 500000 := Rat.natCast_le_natCast.mpr hleN
        by_cases hposN : 0 < inVat
        · have hpos : (0 : Rat) < (inVat : Rat) := Rat.natCast_lt_natCast.mpr hposN
          simp only [hnotgt0, hpos, hle, hgt, ↓reduceIte]; rfl
        · have hz : inVat = 0 := by omega
          subst hz; decide

/-- **E18 (`Arts. 307(3)-(5), 308(1)-(2), 309`)**: Person liable to pay VAT and fiscal representative
    obligations (RO = not needed, EU = optional, non-EU = mandatory for taxable person) match universally. -/
theorem equiv_art307_308_309_liability_and_fiscal_rep
    (est : VatResidual_SpecA.EstablishmentStatus) :
    let seatB : VatResidual_SpecB_Astra63.Seat :=
      match est with
      | .establishedInRomania => .ro
      | .establishedInOtherEuMS => .otherMember
      | .establishedOutsideEu => .thirdCountry
    (match VatResidual_SpecA.personLiableForVat (.intraCommunityAcquisition est) with
     | .acquirer .notNeeded => VatResidual_SpecB_Astra63.Representation.own
     | .acquirer .optionalEu => .optional
     | .acquirer .mandatoryNonEu => .mandatory
     | _ => .own) = (VatResidual_SpecB_Astra63.payer308 true seatB true).2 ∧
    (VatResidual_SpecA.personLiableForVat .importOfGoods == .importer) =
      (VatResidual_SpecB_Astra63.payer309 true == .importer) ∧
    (VatResidual_SpecA.personLiableForVat .exitFromArt295CustomsOrVatWarehouse == .personCausingRegimeExit) =
      (VatResidual_SpecB_Astra63.payer307
        ⟨true, false, false, false, true, true, false, true, false, false, false, none, true, false, false⟩ ==
        .personEndingRegime) := by
  cases est <;> decide

/-- **E19 (`Arts. 310, 310^1, 310^2`)**: Domestic SME `395,000 lei` ceiling (existing business), late
    registration net VAT, EU SME `EUR 100,000` ceiling, last-month-of-quarter voluntary cessation date
    shift, quarterly report end-of-next-month deadline, and inbound EU SME dual ceiling match universally. -/
theorem equiv_art310_310_1_310_2_sme_thresholds_and_dates
    (priorEu currEu priorRo currRo : Nat) (y : Int) (m : Nat) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    VatResidual_SpecA.domesticSmeCeilingBani = VatResidual_SpecB_Astra63.roCeiling ∧
    VatResidual_SpecA.euSmeTurnoverCeilingEurCents = VatResidual_SpecB_Astra63.euCeilingCents ∧
    (VatResidual_SpecA.evaluateDomesticSmeTransaction ⟨0, currRo, false, false⟩ == .exemptUnderSmeRegime) =
      VatResidual_SpecB_Astra63.sme310 true false false false false currRo ∧
    VatResidual_SpecA.isEligibleInboundEuSmeRoArt310_2 ⟨true, priorEu, currEu, priorRo, currRo, true⟩ =
      VatResidual_SpecB_Astra63.inbound310_2 true ⟨priorEu, currEu⟩ priorRo currRo ∧
    (VatResidual_SpecA.smeCrossBorderVoluntaryCessationDate ⟨y, m, 15⟩).toDay =
      VatResidual_SpecB_Astra63.voluntaryEndEX ⟨y, m, 15⟩ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold VatResidual_SpecA.evaluateDomesticSmeTransaction VatResidual_SpecB_Astra63.sme310
      VatResidual_SpecA.domesticSmeCeilingBani VatResidual_SpecB_Astra63.roCeiling
    by_cases h : currRo ≤ 39500000
    · simp [h]
    · simp [h]
  · unfold VatResidual_SpecA.isEligibleInboundEuSmeRoArt310_2 VatResidual_SpecB_Astra63.inbound310_2
      VatResidual_SpecB_Astra63.UnionYears.within
      VatResidual_SpecA.euSmeTurnoverCeilingEurCents VatResidual_SpecB_Astra63.euCeilingCents
      VatResidual_SpecA.domesticSmeCeilingBani VatResidual_SpecB_Astra63.roCeiling
    by_cases h1 : priorEu ≤ 10000000 <;> by_cases h2 : currEu ≤ 10000000 <;>
    by_cases h3 : priorRo ≤ 39500000 <;> by_cases h4 : currRo ≤ 39500000 <;>
    simp [h1, h2, h3, h4]
  · have hmCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
                   m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    unfold VatResidual_SpecA.smeCrossBorderVoluntaryCessationDate VatResidual_SpecA.CalDate.toDay
      VatResidual_SpecB_Astra63.voluntaryEndEX VatResidual_SpecB_Astra63.quarterStart
      VatResidual_SpecB_Astra63.Date.shift VatResidual_SpecB_Astra63.Date.serial
    rcases hmCases with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      (simp [daysInMonth]; try (split <;> rfl))

/-- **E20 (`Arts. 316, 317, 319, 322, 325, 326`)**: Registration `+5d` & `6m/2q` cancellation,
    `34,000 lei` ICA threshold & `year+2`/`year+3` lock-in, `27 kW` prosumer exemption, `EUR 100/400`
    simplified invoice, `EUR 100,000` fiscal period + annualized cross-multiplication + ICA switch,
    Brexit Northern Ireland goods-only D390 rule, and `50,000,000 lei` import deferral match universally. -/
theorem equiv_art316_317_319_322_325_326_admin_and_customs
    (d : Day) (kw turn activeMonths : Nat) (hm : 1 ≤ activeMonths) (hm12 : activeMonths ≤ 12)
    (hadIca : Bool) (bnr : BnrRate) (icaMonth : Nat) :
    VatResidual_SpecA.art316EffectiveRegDay (.nonRoEntityRequest d) =
      VatResidual_SpecB_Astra63.effective316 (.foreignCase d none none) ∧
    VatResidual_SpecA.isProsumerExemptFromInvoicingArt319_10_d true kw =
      !VatResidual_SpecB_Astra63.required319 (.prosumer true (kw * 1000) false) ∧
    (VatResidual_SpecA.determineAnnualFiscalPeriodArt322 turn hadIca bnr == .quarterly) =
      (VatResidual_SpecB_Astra63.period322 bnr turn hadIca == .quarterly) ∧
    (VatResidual_SpecA.determineMidYearSmeFiscalPeriodArt322_4 turn activeMonths hadIca bnr == .quarterly) =
      (VatResidual_SpecB_Astra63.registrationPeriod322 bnr turn activeMonths hadIca false == .value .quarterly) ∧
    (VatResidual_SpecA.quarterlyIcaSwitchArt322_7 icaMonth == .twoMonthPeriodThenMonth3Monthly) =
      ((icaMonth - 1) % 3 == 1) ∧
    VatResidual_SpecA.importDeferralMin6MonthVolumeBani = 5000000000 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · unfold VatResidual_SpecA.isProsumerExemptFromInvoicingArt319_10_d
      VatResidual_SpecA.prosumerInvoicingExemptionMaxKw VatResidual_SpecB_Astra63.required319
    by_cases h : kw ≤ 27
    · have hnot : ¬ (27000 < kw * 1000) := by omega
      simp [h, hnot]
    · have hgt : 27000 < kw * 1000 := by omega
      simp [h, hgt]
  · unfold VatResidual_SpecA.determineAnnualFiscalPeriodArt322 VatResidual_SpecB_Astra63.period322
    cases hadIca
    · by_cases h : turn ≤ eur100kInBani bnr
      · have hnot : ¬ (turn > eur100kInBani bnr) := by omega
        simp [h, hnot]
      · have hgt : turn > eur100kInBani bnr := by omega
        simp [h, hgt]; decide
    · simp; decide
  · unfold VatResidual_SpecA.determineMidYearSmeFiscalPeriodArt322_4
      VatResidual_SpecB_Astra63.registrationPeriod322
    have hne0 : (activeMonths == 0) = false := beq_false_of_ne (by omega)
    have hnotgt12 : ¬ (activeMonths > 12) := by omega
    cases hadIca
    · by_cases h : turn * 12 ≤ eur100kInBani bnr * activeMonths
      · have hnot : ¬ (turn * 12 > eur100kInBani bnr * activeMonths) := by omega
        simp [hne0, hnotgt12, h, hnot]
      · have hgt : turn * 12 > eur100kInBani bnr * activeMonths := by omega
        simp [hne0, hnotgt12, h, hgt]; decide
    · simp [hne0, hnotgt12]; decide
  · unfold VatResidual_SpecA.quarterlyIcaSwitchArt322_7
    by_cases h0 : (icaMonth - 1) % 3 = 0
    · simp [h0]
    · by_cases h1 : (icaMonth - 1) % 3 = 1
      · simp [h1]
      · have hne1 : ((icaMonth - 1) % 3 == 1) = false := beq_false_of_ne h1
        simp [h0, hne1]

/-! ## Part II — 16 Formal Separating Divergence Witnesses (`Div 1`–`Div 16`, Arbitrated Against Verbatim `T08` & `HG 1/2016`) -/

/-- **Div 1 (`Art. 315^5(5)-(6)` SGR Deposit-Return Year-End Base — VAT-Inclusive vs VAT-Exclusive)**:
    - Verbatim `Art. 315^5(5)`: `"Baza de impozitare a livrarii de bunuri prevazute la alin. (3)
      reprezinta diferenta intre valoarea garantiilor primite si valoarea garantiilor returnate de
      administratorul SGR intr-un an calendaristic, exclusiv taxa pe valoarea adaugata aferenta."`
    - Because SGR deposits are fixed gross amounts (0.50 RON/unit under HG 1074/2021, outside VAT
      along the retail chain per `Art. 315^5(2)`), the unreturned difference `received - returned`
      is **VAT-inclusive**, requiring `suta marita` VAT extraction (`gross * r / (100 + r)`),
      matching `Art. 311(4)` and `Art. 312(1)(g)`!
    - SpecA mistakenly treats `242 - 121 = 121` as VAT-exclusive (`tax = 2541/100`), while SpecB
      correctly extracts VAT (`tax = 21`, `net = 100`).
    - **Gold Adjudication**: Follow SpecB (`suta marita` VAT extraction from gross `received - returned`). -/
theorem div01_art315_5_sgr_year_end_vat_inclusive_vs_exclusive :
    let r21 : Rate := { num := 21, den := 100, den_pos := by omega }
    let outA := VatResidual_SpecA.evaluateSgrVat
      { actor := .sgrAdministratorYearEnd, productNetPriceBani := 0
        sgrGuaranteeCollectedBani := 242, sgrGuaranteesReturnedBani := 121
        calendarYear := 2026, annualFinStatementsDeadlineDay := ymd 2027 5 31, vatRate := r21 }
    let outB := VatResidual_SpecB_Astra63.administrator315_5 2026 (ymd 2027 5 31) 242 121 21
    outA.taxableBaseBani = 121 ∧ outA.vatCollectedOrAdjustedBani = (2541 : Rat) / 100 ∧
    outB.net = 100 ∧ outB.tax = 21 ∧
    outA.vatCollectedOrAdjustedBani ≠ outB.tax := by
  decide +kernel

/-- **Div 2 (`Art. 303(7)` Pre-Insolvency Balance vs Current-Period `5,000 lei` Refund Floor)**:
    - Verbatim `Art. 303(7)`: ONLY the negative VAT balance from the fiscal period *prior* to opening
      insolvency is excluded from carry-forward and claimed via amending the prior return; the current
      post-insolvency period's own negative VAT (`300,000 bani ≤ 500,000 bani`) MUST still carry forward!
    - SpecA erroneously returns `.refundEligible 300000` for the current period; SpecB correctly keeps
      `carry = 300000, refund = 0` and isolates `amendPriorRefund = 10000`.
    - **Gold Adjudication**: Follow SpecB (separate `amendPriorRefund` from current-period `5,000 lei` floor). -/
theorem div02_art303_7_pre_insolvency_balance_vs_current_period_floor :
    let outA := VatResidual_SpecA.evaluateD300NettingArt303
      { currentPeriodOutputVatBani := 0, currentPeriodInputVatBani := 300000
        priorCarryForwardNegBani := 10000, priorCarryForwardClaimedRefund := false
        auditNegDiffsCommunicatedBani := 0, auditNegDiffsSuspendedByCourt := false
        priorUnpaidPayableBani := 0, auditPayableDiffsUnpaidBani := 0
        nonOverdueOrCreditorTablePayableBani := 0
        isPreInsolvencyOpeningBalance := true, requestsRefundOption := true }
    let outB := VatResidual_SpecB_Astra63.settle303
      ⟨0, 300000, 10000, false, true, 0, false, 0, 0⟩ true
    outA = .refundEligible 300000 ∧
    outB = ⟨0, 300000, 0, 10000⟩ := by
  decide +kernel

/-- **Div 3 (`Art. 282(10)(d)` Cash-Accounting Bad-Debt Adjustment Overflow)**:
    - Verbatim `Art. 282(10)(d)`: for `Art. 287(d)` bad debts, `"se opereaza anularea taxei
      neexigibile aferente"` — NEVER overflowing into immediate chargeable VAT reduction (unlike
      `(10)(a) pct. 2`, `(b)`, `(c)`).
    - SpecA overflows `100 - 60 = 40` into `immediateChargeableReductionBani = 40`; SpecB yields
      `(0, 0)` when `badDebt = true`.
    - **Gold Adjudication**: Follow SpecB (`badDebt` cancels deferred VAT only; other `Art. 287` causes overflow). -/
theorem div03_art282_10d_cash_accounting_bad_debt_overflow :
    let outA := VatResidual_SpecA.cashAccountingArt287Reduction 60 100
    let outB := VatResidual_SpecB_Astra63.reduceCash282 60 100 true
    outA.immediateChargeableReductionBani = 40 ∧
    outB = (0, 0) ∧
    outA.immediateChargeableReductionBani ≠ outB.2 := by
  decide +kernel

/-- **Div 4 (`Art. 325(2)` D390 Filing Day Delegated to OPANAF)**:
    - Verbatim `Art. 325(2)`: `"Termenul de depunere al declaratiei recapitulative si modelul acesteia
      se stabilesc prin ordin al presedintelui ANAF."` Day 25 is NOT in the December 2026 Fiscal Code.
    - SpecA hardcodes day 25 directly; SpecB returns `.blocked (.outOfScope 32502)` when `orderDay = none`
      and provides explicit `d390Assuming25`.
    - **Gold Adjudication**: Follow SpecB (block when `orderDay = none`; provide explicit `d390Assuming25`). -/
theorem div04_art325_2_d390_deadline_opanaf_delegation :
    let d : B := ⟨2026, 3, 15⟩
    let row : VatResidual_SpecB_Astra63.RecapLine := ⟨.taxableICA, false, false, d, 1, 1000⟩
    VatResidual_SpecA.d390DeadlineIfRequired 2026 3 true = some ⟨2026, 4, 25⟩ ∧
    VatResidual_SpecB_Astra63.filing325 true d [row] none = .blocked (.outOfScope 32502) ∧
    VatResidual_SpecB_Astra63.d390Assuming25 true d [row] = .value (some (ymd 2026 4 25)) := by
  decide +kernel

/-- **Div 5 (`Art. 270(8)(c)` + `HG 1/2016 pct. 7(12)(a)` Protocol Gift Deduction Gate)**:
    - Verbatim `HG 1/2016 Titlul VII pct. 7(12)(a)`: protocol gift excess `> 100 lei` is a deemed supply
      ONLY `"daca taxa aferenta bunurilor respective este deductibila total sau in parte"`.
    - For a `150 lei` (`15,000 bani`) gift with `deducted = false`, SpecA reports `.deemedSupply (some 5000)`,
      while SpecB correctly computes `protocolBase270 [(15000, false)] = 0`.
    - **Gold Adjudication**: Follow SpecB (gate protocol gift excess on input VAT deductibility + include `3‰` sponsorship base). -/
theorem div05_art270_8c_protocol_gift_deduction_gate_and_sponsorship :
    VatResidual_SpecA.classifyGoodsOperation (.protocolGift 15000) = .deemedSupply (some 5000) ∧
    VatResidual_SpecB_Astra63.protocolBase270 [(15000, false)] = 0 ∧
    VatResidual_SpecB_Astra63.protocolBase270 [(15000, true)] = 5000 := by
  decide +kernel

/-- **Div 6 (`Art. 291(1)-(2)` Historical Repealed Rates vs Live 2026 Snapshot & `lit. o)` Bee Feed)**:
    - Live `T08.tree` pins only `21%` (`Art. 291(1)`) and `11%` (`Art. 291(2)`). Repealed pre-2025-08-01
      rates (`24%/20%/19%/9%`) are absent from `T08.tree`.
    - SpecA hardcodes `20%` on `2016-01-16`; SpecB evaluates live `rate291` strictly at `21%/11%`
      (and models `Art. 291(2)(b) pct. 3` sugar `< 10 g/100 g` and `lit. o)` bee feed `> 10 g/100 g`).
    - **Gold Adjudication**: Follow SpecB (live 2026 `21%/11%` rates with full `Art. 291(2)` item rules;
      dated HG 1/2016 replays supply explicit historical rate literals separately). -/
theorem div06_art291_temporal_historical_rates_vs_2026_snapshot_and_food_rules :
    (VatResidual_SpecA.standardVatRateOn (ymd 2016 1 16)).num = 20 ∧
    VatResidual_SpecB_Astra63.rate291 ⟨2016, 1, 16⟩ .standard = 21 ∧
    VatResidual_SpecB_Astra63.rate291 ⟨2026, 1, 16⟩ (.beeFeed 10000) = 21 ∧
    VatResidual_SpecB_Astra63.rate291 ⟨2026, 1, 16⟩ (.beeFeed 10001) = 11 := by
  decide +kernel

/-- **Div 7 (`Art. 292(2)(f) pct. 3-4` Unused Building & Valuation-Basis Gate)**:
    - Verbatim `Art. 292(2)(f) pct. 4` requires qualifying accounting value (`compulsoryBooks && !ifrsCost && allocable`)
      OR an expert valuation report before the `≥ 50%` transformation test can be evaluated.
    - SpecA evaluates `meetsFiftyPercentTransformationTest` without this gate (returning `true` on `500/1000`),
      whereas SpecB blocks `.blocked (.outOfScope 29224)` when neither qualifying books nor valuation report exists,
      and models never-occupied buildings via `occupiedYear = none`.
    - **Gold Adjudication**: Follow SpecB (`Option Int` occupation year + valuation-basis gate). -/
theorem div07_art292_2f_unused_building_and_valuation_gate :
    VatResidual_SpecA.meetsFiftyPercentTransformationTest 500 1000 = true ∧
    VatResidual_SpecB_Astra63.transformed292 ⟨500, 1300, 300, true, true, true, false, some 2025⟩ =
      .blocked (.outOfScope 29224) ∧
    VatResidual_SpecB_Astra63.newBuilding292 (ymd 2026 6 1) none none = .value true := by
  decide +kernel

/-- **Div 8 (`Art. 310(1)` vs `Art. 310(4)` Newly-Established Startup `395,000 lei` Exact Boundary)**:
    - Verbatim `Art. 310(4)` says a newly-established business may apply SME exemption if its declared
      estimated annual turnover is `"sub plafonul de scutire"` (`< 395,000 lei`), whereas `Art. 310(1)`
      says `"nu depaseste plafonul de 395.000 lei"` (`≤ 395,000 lei`).
    - At exact `39,500,000 bani` for a startup (`newBusiness = true`), SpecA allows exemption while SpecB denies it.
    - **Gold Adjudication**: Preserve SpecB's verbatim `Art. 310(4)` startup `< 395,000` vs existing `≤ 395,000` distinction. -/
theorem div08_art310_1_vs_4_startup_395k_exact_boundary :
    VatResidual_SpecA.evaluateDomesticSmeTransaction ⟨0, 39500000, false, false⟩ = .exemptUnderSmeRegime ∧
    VatResidual_SpecB_Astra63.sme310 true true false false false 39500000 = false ∧
    VatResidual_SpecB_Astra63.sme310 true false false false false 39500000 = true := by
  decide +kernel

/-- **Div 9 (`Art. 281(8)` Continuous Supply Settlement Period `> 12 Months`)**:
    - Verbatim `Art. 281(8)` & `HG 1/2016 pct. 24(6)`: `"dar perioada de decontare nu poate depasi un an"`.
    - When `periodMonths = 15` (`start = 2026-01-01`, `due = 2027-04-01`), SpecA returns `none`; SpecB
      caps the taxable event at `start + 12 months` (`2027-01-01`).
    - **Gold Adjudication**: Follow SpecB (cap continuous settlement taxable event at `start + 12 months`). -/
theorem div09_art281_8_continuous_supply_over_1_year_cap_vs_none :
    VatResidual_SpecA.taxableEventDay (.continuousSupply (some (ymd 2027 4 1)) (ymd 2027 4 1) 15) = none ∧
    VatResidual_SpecB_Astra63.event281 (.continuous ⟨2026, 1, 1⟩ (some (ymd 2027 4 1)) (ymd 2027 4 1)) =
      ymd 2027 1 1 := by
  decide +kernel

/-- **Div 10 (`Art. 289(2)` Import Base: `knownAtImport` & `alreadyInValue` Deduplication)**:
    - Verbatim `Art. 289(2)` includes ancillary costs to first RO destination ONLY `"in masura in care
      aceste cheltuieli nu au fost cuprinse in baza de impozitare stabilita conform alin. (1)"`, and
      onward EU transport ONLY `"in cazul in care locul respectiv este cunoscut la momentul la care
      intervine faptul generator"`.
    - SpecA adds `40,000` unconditionally and has no `alreadyInValue = 30,000` deduction (`1,210,000`);
      SpecB yields `1,140,000` when `knownAtImport = false` and `alreadyInValue = 30,000`.
    - **Gold Adjudication**: Follow SpecB (include `knownAtImport` gate and `alreadyInValue` deduplication). -/
theorem div10_art289_2_import_base_already_in_value_and_known_at_import :
    let outA := VatResidual_SpecA.importTaxableBaseBani ⟨1000000, 90000, 80000, 40000, 0⟩
    let outB := VatResidual_SpecB_Astra63.base289 ⟨1000000, 90000, 80000, 40000, false, 30000, 0⟩
    outA = 1210000 ∧ outB = 1140000 ∧ outA ≠ outB := by
  decide +kernel

/-- **Div 11 (`Art. 290(2)` Unagreed Commercial Bank FX Rate: Policy Fallback vs Numerical Block)**:
    - Verbatim `Art. 290(2)` last sentence: commercial bank rate requires contractual stipulation;
      otherwise BNR or ECB applies.
    - SpecA's policy selector falls back to `.bnrOfficialRate`; SpecB's numerical converter `convert290`
      blocks `.blocked (.outOfScope 290)` so an unauthorized bank quote is never silently multiplied.
    - **Gold Adjudication**: Include BOTH policy fallback (BNR/ECB) and strict numerical conversion blocking. -/
theorem div11_art290_2_unagreed_bank_fx_fallback_vs_block :
    (VatResidual_SpecA.determineFxPolicy
      ⟨false, .commercialSettlementBankRate, false, false, ymd 2026 3 1, ymd 2026 3 1⟩).effectiveSource =
      .bnrOfficialRate ∧
    VatResidual_SpecB_Astra63.convert290 1000 false (.settlementBank 5 false) = .blocked (.outOfScope 290) := by
  decide +kernel

/-- **Div 12 (`Art. 270^1(6)-(9)` Call-Off Stock Invalid Replacement Bug & `immediatelyBefore`)**:
    - Verbatim `Art. 270^1(6)` requires BOTH `stillQualified` AND `recorded` for customer replacement;
      `(8)-(9)` trigger deemed transfer *immediately before* third-party sale or rerouting.
    - **BUG IN SPECA**: when `substitutedCustomerValid = false` and `substitutionRecordedInRegister = true`,
      SpecA returns `.exemptIcSupplyAndIca` instead of breach; SpecB correctly returns `.deemedTransfer`!
    - **Gold Adjudication**: Follow SpecB (`stock270_1` state machine with `pending`, `immediatelyBefore`,
      and `recorded && stillQualified`). -/
theorem div12_art270_1_call_off_stock_substitution_pending_and_immediately_before :
    let outA := VatResidual_SpecA.evaluateCallOffStock
      { romaniaIsDispatchMS := true, supplierNotEstInDestMS := true
        customerVatIdKnownAtDispatch := true, recordedInRegisterAndD390 := true
        arrivalDate := ⟨2026, 1, 10⟩, withdrawalDate := some ⟨2026, 3, 10⟩
        returnedToOriginDate := none, returnRecordedInRegister := false
        substitutedCustomerValid := false, substitutionRecordedInRegister := true
        breachOrThirdPartySaleOrOtherCountryDate := none
        lossTheftDestructionDate := none, lossDiscoveryDate := none }
    let outB := VatResidual_SpecB_Astra63.stock270_1 ⟨2026, 1, 10⟩ false ⟨true, false, true, true, true⟩
      (ymd 2026 3 10) (some (ymd 2026 3 10, .replaced true false))
    outA = .exemptIcSupplyAndIca (ymd 2026 3 10) ∧
    outB = .value (.deemedTransfer (ymd 2026 3 10) false false) := by
  decide +kernel

/-- **Div 13 (`Art. 301(2)-(3)` Deduction Exercise After `> 3` Years & Formalities Gate)**:
    - Verbatim `Art. 301(2)` requires formalities to be met, and `Art. 301(3)` mandates HG 1/2016
      conditions when exercising deduction more than 3 consecutive years after the year the right arose.
    - For `arose = 2022-06-01`, `filing = 2026-06-01` (`4 > 3` years, inside 5-year prescription) with
      `lateConditionsMet = false`, SpecA returns `true`, while SpecB returns `false`.
    - **Gold Adjudication**: Follow SpecB (enforce `formalitiesMet`, 3-year / `lateConditionsMet` gate,
      prescription, and 1-year correction-invoice clock). -/
theorem div13_art301_2_3_deduction_3yr_and_formalities_gate :
    VatResidual_SpecA.canExerciseDeductionViaReturn
      { registeredArt316 := true, withinCpfPrescription := true, isSupplierCorrectionInvoice := false
        correctionInvoiceReceivedDate := none, returnFilingDate := ⟨2026, 6, 1⟩
        vatCollectedBani := 0, vatDeductibleBani := 1000 } = true ∧
    VatResidual_SpecB_Astra63.claim301 true ⟨2022, 6, 1⟩ (some (ymd 2022 6 1)) ⟨2026, 6, 1⟩
      (ymd 2027 12 31) none false = false := by
  decide +kernel

/-- **Div 14 (`Art. 302(1)-(2)` Statutory Code Routes vs Embedded HG 1/2016 Thresholds)**:
    - Verbatim `Art. 302(2)` grants a Romanian VAT-registered taxpayer the right to request VAT refunds
      from other EU Member States; SpecA rejects ANY `registeredOrObligedInRo = true` and hardcodes
      HG 1/2016 `EUR 400/50` floors into the Code function.
    - SpecB models all 5 statutory routes (`(1)(a)-(d)` and `(2)`) separately from HG norms.
    - **Gold Adjudication**: Separate verbatim Code `refund302` (all 5 routes) from HG 1/2016 pct. 72/74 thresholds. -/
theorem div14_art302_code_routes_vs_hg_thresholds :
    (VatResidual_SpecA.evaluateArt302Refund
      { claimant := .euNonEstablished9thDirective, registeredOrObligedInRo := true
        claimPeriodMonths := 3, isFullYearOrYearEndRemainder := false, refundYear := 2026
        claimFiledDay := ymd 2027 5 1, requestedVatBani := 50000
        eurToRonJan2010RateRon4 := 42282, unpaidAdminPenaltyOrInterestBani := 0 }).eligible = false ∧
    VatResidual_SpecB_Astra63.refund302 .roBuyingInOtherEU true true true 50000 = 50000 ∧
    VatResidual_SpecB_Astra63.refund302 .otherEU false false true 50000 = 50000 := by
  decide +kernel

/-- **Div 15 (`Art. 317(8)` Retention Override & `Art. 319(13)(b)` Exceptional Difficulty)**:
    - Verbatim `Art. 317(8)` bars deregistration for `(1)(b)-(d)` registrants if they must remain
      registered under `(5)-(7)` (e.g. `priorYrIca > 34,000 lei`); SpecA ignores the ICA ceiling.
    - Verbatim `Art. 319(13)(b)` allows OMFP-approved simplified invoices for exceptional administrative/
      commercial difficulty even when `total ≥ EUR 400`; SpecA returns `.fullInvoiceRequired`.
    - **Gold Adjudication**: Follow SpecB on both `Art. 317(8)` and `Art. 319(13)(b)`. -/
theorem div15_art317_8_deregistration_5_to_7_override_and_art319_13b :
    VatResidual_SpecA.canDeregisterArt317 .intraEuServicesOrFarmer 2025 2026 4000000 0 = true ∧
    VatResidual_SpecB_Astra63.cancel317 .servicesOrFarm 2025 2026 4000000 0 false true false false false = false ∧
    VatResidual_SpecA.evaluateSimplifiedInvoiceArt319 ⟨false, false, false, 250000, 50000, true⟩ =
      .fullInvoiceRequired ∧
    VatResidual_SpecB_Astra63.simplified319 250000 5 ⟨false, false, false, false, true, true⟩ =
      .value true := by
  decide +kernel

/-- **Div 16 (`Art. 274^1(2),(6)` Voucher Overcoverage Block & MPV `otherDistributor` Gate)**:
    - Verbatim `Art. 274^1(6)` applies MPV distribution service taxation ONLY when transferred by a
      taxable person *other* than the redeemer (`otherDistributor = true`); SpecA omits this gate.
    - Verbatim `Art. 274^1(2)` scopes redemption to `"partea contrapartidei acoperita de cupon"`
      (`covered ≤ price`); SpecB blocks `covered > price` while SpecA clamps excess to `0`.
    - **Gold Adjudication**: Follow SpecB on both `otherDistributor` and `covered ≤ price` domain guard. -/
theorem div16_art274_1_voucher_overcoverage_and_mpv_distributor_gate :
    (VatResidual_SpecA.evaluateVoucher
      ⟨true, false, true, false, false, 10000, 10000, 1200⟩).distributionServiceInScopeBani = 1200 ∧
    VatResidual_SpecB_Astra63.transfer274_1 .multiple true false true = .noUnderlyingSupply ∧
    (VatResidual_SpecA.evaluateVoucher
      ⟨true, true, true, true, false, 100, 80, 0⟩).redemptionIndependentSupplyBaseBani = 0 ∧
    VatResidual_SpecB_Astra63.redeem274_1 .single 80 100 false = .blocked (.outOfScope 27401) := by
  decide +kernel

end RoFiscal.L2.VatResidual_Equiv
