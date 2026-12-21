-- ABOUTME: Implements Fiscal Code Articles 466 and 471 (Titlul IX — Land Tax/Fee Declarations & Means-of-Transport Declarations, Registration, Deregistration and Liability).
-- ABOUTME: Covers Art. 466(1)-(12) decision logic and Art. 471(1)-(7), (1^1), (4^1) decision logic with CPF Art. 75 2025-2032 rolled deadlines, leasing attribution, OCPI/exemption invariants, and universal Lean kernel proofs.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art455_465
import RoFiscal.Articles.Art478
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art466_471

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Articles.Art478 (BucharestSector)
open RoFiscal.Procedure.CpfBridge (civilFromDays evalNextWorkingDayVerdict freeDaysDeadline)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — All 31 Paragraphs of Arts. 466 & 471)
-/

private def art466_471SourcePins : List Cite := [
  { art := 46600, para :=  100, textSha := 0xd00e990cb3f964700214c0bee1c88c17ef3bb82d0c8fd6fb72db1487ce69426a }, -- Art. 466(1)
  { art := 46600, para :=  200, textSha := 0x765702c357258ac6aefc838b109ef2c6dd2b0fc75f6c9e101c1f5e4158703142 }, -- Art. 466(2)
  { art := 46600, para :=  300, textSha := 0x6f69f3d67705b9dcaf0dc85d818d38e2478669191e989a5c594550720a915bc5 }, -- Art. 466(3)
  { art := 46600, para :=  400, textSha := 0x8c1c4dba5250d5fa48f703a5426922fbece7bec617bb974196fded111c8a0f83 }, -- Art. 466(4)
  { art := 46600, para :=  500, textSha := 0x8a825b7e6eac708aaf673c4357f349c942b1338ead7ebf9eb980b4dfb7428558 }, -- Art. 466(5)
  { art := 46600, para :=  600, textSha := 0x0ed8dff39a4582185511b3aa7a79655275bfcbb066903d122f100eb3e597a140 }, -- Art. 466(6)
  { art := 46600, para :=  700, textSha := 0x8c2e9dfd728ae36c4c3b007205c8a0a4a844fc46c229010adc06965a88d11988 }, -- Art. 466(7)
  { art := 46600, para :=  800, textSha := 0x51494736b7dfe44e0451009df8ade92b731543c99e920f6cdf2759969e29033b }, -- Art. 466(8)
  { art := 46600, para :=  900, textSha := 0x2b8d874c1d600226cf35d73f7a8321880b14f1b27ca53f96f88c9bb7aea8a6f4 }, -- Art. 466(9)
  { art := 46600, para :=  901, textSha := 0xd3ba59409615565a6122423fbbf39a6e9133d97a3a6301e37387f060ceb11d48 }, -- Art. 466(9^1)
  { art := 46600, para := 1000, textSha := 0x8ccd813624f41df28abca5c4b95f831b8d938a58e90766e159eb1f2e0cd673a5 }, -- Art. 466(10)
  { art := 46600, para := 1100, textSha := 0x5d7ec3adbbc8826fd4457dfc87c12281bb2ab4554488271c81cb8060de0b5076 }, -- Art. 466(11)
  { art := 46600, para := 1200, textSha := 0x594dfc62ead20234a3b689a40a4d4d12116e5d9d3e1bbea2cc3fc527c45a0803 }, -- Art. 466(12)
  { art := 47100, para :=  100, textSha := 0x4394be08b7dc14ac70128b03888a277b31a0435352ab6ac51a8b9591c4c0eac4 }, -- Art. 471(1)
  { art := 47100, para :=  101, textSha := 0x9a3dc01167b33f599561122ad915c579ef74a79a4ad6aca675b55ba48ff712ec }, -- Art. 471(1^1)
  { art := 47100, para :=  200, textSha := 0x843871ae5d3479315b3a70ae2688ea372348aa18360de9e3b43af8e2bea96e68 }, -- Art. 471(2)
  { art := 47100, para :=  300, textSha := 0xcedf01e166d5f1bcd24c06e07c999fe0a9bc2eef7307e8f59ac2b7c9e9f06351 }, -- Art. 471(3)
  { art := 47100, para :=  400, textSha := 0xb79d211c5df2487f93ce6a21a4c08856426d98d4cf603cfd2d4faf96bd768fef }, -- Art. 471(4)
  { art := 47100, para :=  401, textSha := 0xac2f216f3ba48b7b8421541a4d6b13718ec12c8c007fb55b11fe16859efa02b0 }, -- Art. 471(4^1)
  { art := 47100, para :=  500, textSha := 0x707a97ab47a48c1b48b1988ccefedf6928631cb4c1409729d349fd7e080a2091 }, -- Art. 471(5)
  { art := 47100, para :=  600, textSha := 0x5cdaf62a9f931414d84b0df53f4eaa645e2b2313f3807dee7090dd55b3c2d742 }, -- Art. 471(6)
  { art := 47100, para :=  700, textSha := 0x73c4759563c1255026fa8c58a0662dfbe4c7f7558e66b6b6bec4531f654d9d1b }, -- Art. 471(7)
  { art := 47100, para :=  800, textSha := 0x6f912ed8d163e3bd839aaced331c1766fdabc8ba14f2f731e62b54162224801f }, -- Art. 471(8)
  { art := 47100, para :=  900, textSha := 0x1791238a57824feb3ae59e51313df92ae3b6cad66379a90a368d4cf5005931cc }, -- Art. 471(9)
  { art := 47100, para := 1000, textSha := 0x4467c9ec1d80b6e151d03ca22f0f81f57a127a8a3c406078ade739e2ea9da023 }, -- Art. 471(10)
  { art := 47100, para := 1100, textSha := 0x38e91446aa8ba8548080c07667fbba6a16c4d69ca12711fa2c552bb200d53b1f }, -- Art. 471(11)
  { art := 47100, para := 1200, textSha := 0xc8b6f3f530cb79e00a6c5d37af03a63f35c34f063f135e873e6cd39e399556f5 }, -- Art. 471(12)
  { art := 47100, para := 1300, textSha := 0xd885a2aa87fd3dd81b172a1b3b46f37b527ea0ce9bc432ba75a927d28e01e913 }, -- Art. 471(13)
  { art := 47100, para := 1400, textSha := 0x7566c3e5e9b64f90c9c4109ac86addef1196fee6206fc12db763f74e9e05196d }, -- Art. 471(14)
  { art := 47100, para := 1500, textSha := 0xa25982cffc336c2d62f975ad49cc523c8f2e04de277122c65aceb9df8217843a }, -- Art. 471(15)
  { art := 47100, para := 1600, textSha := 0xe87d31d7edc60887577a1b64698ea83e0b1406286ed87b4420556faf6e573816 }  -- Art. 471(16)
]

theorem art466_471_source_pins_verified :
    art466_471SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-!
## 2. Shared Territory, Tax Office, Budget & Contract Duration Helpers (`Art. 463(3)`, `Art. 466`, `Art. 471`)
-/

/-- Administrative-territorial unit or Bucharest sector (location of land under `Art. 466` or
    taxpayer's domicile/seat/place of business under `Art. 471`). -/
inductive LocalTaxTerritory466_471 where
  | commune (uatId : Nat)
  | town (uatId : Nat)
  | municipality (uatId : Nat)
  | bucharestSector (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Competent local tax office where land or vehicle fiscal declarations are filed. -/
inductive LocalTaxOffice466_471 where
  | communeTaxOffice (uatId : Nat)
  | townTaxOffice (uatId : Nat)
  | municipalityTaxOffice (uatId : Nat)
  | bucharestSectorTaxOffice (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Destination local budget for land tax/fee or means-of-transport tax. -/
inductive LocalBudget466_471 where
  | communeLocalBudget (uatId : Nat)
  | townLocalBudget (uatId : Nat)
  | municipalityLocalBudget (uatId : Nat)
  | bucharestSectorLocalBudget (sector : BucharestSector)
deriving DecidableEq, Repr

/-- Type of contractual right over state or UAT public/private-domain land (`Art. 463(2)`, `Art. 466(8)–(9^1)`). -/
inductive LandFeeContractKind466 where
  | concession
  | lease
  | administration
  | useRight
deriving DecidableEq, Repr

/-- Exact duration classification relative to `Art. 466(8)` (`> 1 month`), `(9)` (`< 1 month`), and `(9^1)` (`> 1 year`). -/
inductive Art466ContractDurationClass where
  | shorterThanOneMonth
  | exactlyOneMonth
  | overOneMonthUpToOneYear
  | overOneYear
deriving DecidableEq, Repr

private def routeOffice466_471 : LocalTaxTerritory466_471 → LocalTaxOffice466_471
  | .commune u => .communeTaxOffice u
  | .town u => .townTaxOffice u
  | .municipality u => .municipalityTaxOffice u
  | .bucharestSector s => .bucharestSectorTaxOffice s

private def routeBudget466_471 : LocalTaxTerritory466_471 → LocalBudget466_471
  | .commune u => .communeLocalBudget u
  | .town u => .townLocalBudget u
  | .municipality u => .municipalityLocalBudget u
  | .bucharestSector s => .bucharestSectorLocalBudget s

/-- Entry into force of `Art. 471(1^1)`, the debt-clearance sentence of `(4)` and `(4^1)` (`OUG 7/2026 Art. V pct. 7-9`). -/
private def oug7_2026EffectiveDay : Day := ymd 2026 2 25

private def statutory25thFollowingMonth (y : Int) (m : Nat) : Day :=
  if m < 12 then ymd y (m + 1) 25
  else ymd (y + 1) 1 25

/-- Classify inclusive contract interval `[startDay, endDay]` against exact Romanian calendar month
    and calendar year boundaries (`Codul civil Art. 2552`). -/
private def evalArt466ContractDuration (startDay endDay : Day) : Verdict Art466ContractDurationClass :=
  if endDay < startDay then
    .blocked (.conflict 46608 46609)
  else
    let (sy, sm, sd) := civilFromDays startDay
    let (nmY, nmM) := if sm == 12 then (sy + 1, 1) else (sy, sm + 1)
    let nmDays := daysInMonth nmY nmM
    let oneMonthEnd : Day :=
      if sd > nmDays then ymd nmY nmM nmDays
      else ymd nmY nmM sd - 1
    let nyDays := daysInMonth (sy + 1) sm
    let oneYearEnd : Day :=
      if sd > nyDays then ymd (sy + 1) sm nyDays
      else ymd (sy + 1) sm sd - 1
    if endDay < oneMonthEnd then .value .shorterThanOneMonth
    else if endDay == oneMonthEnd then .value .exactlyOneMonth
    else if endDay ≤ oneYearEnd then .value .overOneMonthUpToOneYear
    else .value .overOneYear

/-!
## 3. Article 466 — Annual Land Tax Liability, Rank/Zone Changes, Cadastral Area & Financial Leasing
   (`Art. 466(1), (3), (4), (6), (7)(a)–(b)`)
-/

/-- Party owing annual land tax (`impozitul pe teren`) for the assessed fiscal year. -/
inductive Art466LiableParty where
  | noneNotLiableForFiscalYear
  | ownerOnDec31PriorYear
  | priorDec31SellerDespiteInYearTransfer
  | financialLeasingLessee
  | financialLeasingLessor
deriving DecidableEq, Repr

/-- Scenario evaluated for annual land tax liability under `Art. 466(1), (3), (4), (6), (7)(a)–(b)`. -/
inductive Art466LiabilityScenario where
  /-- `Art. 466(1)` & `(3)`: ownership on 31 Dec of prior year, optionally with an in-year transfer during `fiscalYear`. -/
  | ordinaryOwnership
      (ownedInterval : Option Window)
      (inYearTransferDay : Option Day)
  /-- `Art. 466(4)`: locality rank/zone change or other tax-modifying event during the year takes effect 1 Jan next year. -/
  | rankZoneOrOtherEventChangeArt466_4 (eventDay : Day)
  /-- `Art. 466(6)`: discrepancy between deed area and Law 7/1996 cadastral measured area (cadastral area prevails from 1 Jan following OCPI registration). -/
  | cadastralAreaDiscrepancyArt466_6
      (deedAreaSqm : Rat)
      (cadastralMeasuredAreaSqm : Rat)
      (law7_1996Compliant : Option Bool)
      (ocpiRegistrationDay : Option Day)
  /-- `Art. 466(7)(a)–(b)`: financial leasing of land — lessee owes from 1 Jan post-contract while the contract lasts; upon
      non-maturity termination (rescission), lessor owes from 1 Jan following handover-repossession protocol. Before the
      lessee's first year and after maturity, the 31 December owner owes under `Art. 466(1)`. -/
  | financialLeasingArt466_7
      (contractConcludedDay : Day)
      (endedAtMaturityDay : Option Day)
      (terminatedByRescissionHandoverDay : Option Day)
deriving DecidableEq, Repr

/-- Certified annual land tax liability & effective date result (`Art. 466(1), (3), (4), (6), (7)(a)–(b)`). -/
structure Art466OwnershipLiabilityResult where
  fiscalYear : Nat
  targetBudget : LocalBudget466_471
  liableInFiscalYear : Bool
  liableParty : Art466LiableParty
  effectiveTaxStartOrChangeDay : Option Day
  newSituationAppliesInFiscalYear : Bool
  cadastralAreaPrevails : Bool
  effectiveTaxableAreaSqm : Option Rat
  requiredFiscalAgriculturalLandBookUpdates : Bool
deriving DecidableEq, Repr

/-- Determine annual land tax liability, liable party, effective 1 January date, and cadastral area precedence
    for `fiscalYear` (`2025–2032`) under `Art. 466(1), (3), (4), (6), (7)(a)–(b)`. -/
def evalArt466LandOwnershipAndEventLiability
    (fiscalYear : Nat)
    (landTerritory : LocalTaxTerritory466_471)
    (scenario : Art466LiabilityScenario) : Verdict Art466OwnershipLiabilityResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else
    let fy : Int := (fiscalYear : Int)
    let budget := routeBudget466_471 landTerritory
    let dec31Prior : Day := ymd (fy - 1) 12 31
    let dec31Curr : Day := ymd fy 12 31
    let jan1Curr : Day := ymd fy 1 1
    let jan1Next : Day := ymd (fy + 1) 1 1
    match scenario with
    | .ordinaryOwnership ownedOpt transferOpt =>
        match ownedOpt with
        | none => .blocked (.missing [FactKey.inputFact "scenario_ordinary_ownership_owned_interval_first_date" []])
        | some w =>
            if !w.wellFormed then
              .blocked (.conflict 46601 46601)
            else
              let ownedPriorDec31 := w.contains dec31Prior
              match transferOpt with
              | none =>
                  let ownedCurrDec31 := w.contains dec31Curr
                  if ownedPriorDec31 then
                    .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some jan1Curr, true, false, none, false⟩
                  else
                    .value ⟨fiscalYear, budget, false, .noneNotLiableForFiscalYear,
                      (if ownedCurrDec31 then some jan1Next else none), false, false, none, false⟩
              | some tDay =>
                  -- A transfer day after the start of an open-ended ownership period closes that period.
                  let stop := if w.stop.isNone && decide (w.first < tDay) then some tDay else w.stop
                  let ownedCurrDec31 := (Window.mk w.first stop).contains dec31Curr
                  if tDay < jan1Curr || dec31Curr < tDay || (tDay != w.first && stop != some tDay) then
                    .blocked (.conflict 46603 46603)
                  else if ownedPriorDec31 then
                    .value ⟨fiscalYear, budget, true, .priorDec31SellerDespiteInYearTransfer,
                      some jan1Curr, true, false, none, false⟩
                  else
                    .value ⟨fiscalYear, budget, false, .priorDec31SellerDespiteInYearTransfer,
                      (if ownedCurrDec31 then some jan1Next else none), false, false, none, false⟩
    | .rankZoneOrOtherEventChangeArt466_4 eventDay =>
        let (eY, _, _) := civilFromDays eventDay
        let effDay := ymd (eY + 1) 1 1
        let applies := decide (fy ≥ eY + 1)
        .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some effDay, applies, false, none, false⟩
    | .cadastralAreaDiscrepancyArt466_6 deedArea cadArea law7Opt ocpiDayOpt =>
        if deedArea ≤ 0 || cadArea ≤ 0 then
          .blocked (.conflict 46606 46606)
        else
          match law7Opt with
          | none => .blocked (.missing [FactKey.inputFact "scenario_cadastral_area_discrepancy_art466_6_law7_1996_compliant" []])
          | some false =>
              .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, none, false, false, some deedArea, false⟩
          | some true =>
              match ocpiDayOpt with
              | none => .blocked (.missing [FactKey.inputFact "scenario_cadastral_area_discrepancy_art466_6_ocpi_registration_date" []])
              | some regDay =>
                  let (rY, _, _) := civilFromDays regDay
                  let effDay := ymd (rY + 1) 1 1
                  let applies := decide (fy ≥ rY + 1)
                  let areaNow := if applies then cadArea else deedArea
                  .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some effDay, applies, applies, some areaNow, true⟩
    | .financialLeasingArt466_7 contractDay maturityOpt rescissionHandoverOpt =>
        let (cY, _, _) := civilFromDays contractDay
        let precedesContract : Option Day → Bool := fun d => d.any fun day => decide (day < contractDay)
        if (maturityOpt.isSome && rescissionHandoverOpt.isSome) ||
            precedesContract maturityOpt || precedesContract rescissionHandoverOpt then
          .blocked (.conflict 46607 46607)
        else if fy ≤ cY then
          .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some (ymd (cY + 1) 1 1), false, false, none, false⟩
        else
          let lesseeYear : Verdict Art466OwnershipLiabilityResult :=
            .value ⟨fiscalYear, budget, true, .financialLeasingLessee, some (ymd (cY + 1) 1 1), true, false, none, false⟩
          match maturityOpt, rescissionHandoverOpt with
          | some mDay, _ =>
              let (mY, _, _) := civilFromDays mDay
              if fy ≤ mY then lesseeYear
              else .value ⟨fiscalYear, budget, true, .ownerOnDec31PriorYear, some (ymd (mY + 1) 1 1), true, false, none, false⟩
          | none, some hDay =>
              let (hY, _, _) := civilFromDays hDay
              if fy ≤ hY then lesseeYear
              else .value ⟨fiscalYear, budget, true, .financialLeasingLessor, some (ymd (hY + 1) 1 1), true, false, none, false⟩
          | none, none => lesseeYear

/-!
## 4. Article 466 — Land Tax 30-Day Declarations (`Art. 466(2), (5), (7)(c), (11), (12)`)
-/

/-- Triggering event for a 30-free-day land tax declaration under `Art. 466(2), (5), (7)(c)`. -/
inductive Art466LandTaxDeclarationEvent where
  /-- `Art. 466(2)` & `HG pct. 90(1)`: acquisition (or disposal) of land during the year. -/
  | landAcquisitionOrTransferArt466_2 (eventDay : Day)
  /-- `Art. 466(5)`: change in land use category (`categorie de folosinta`). -/
  | landUseCategoryChangeArt466_5 (changeDay : Day)
  /-- `Art. 466(7)(c)`: completion or rescission handover of a land financial leasing contract (both parties file). -/
  | landFinancialLeasingEndOrHandoverArt466_7_c (eventDay : Day)
deriving DecidableEq, Repr

/-- Certified 30-free-day land tax declaration result (`Art. 466(2), (5), (7)(c), (11), (12)`). -/
structure Art466LandTaxDeclarationResult where
  declarationRequired : Bool
  filingOffice : LocalTaxOffice466_471
  bothLessorAndLesseeMustDeclare : Bool
  supportingDocumentCopyRequired : Bool
  triggerDay : Day
  statutory30DayUnrolledDay : Day
  effectiveDeclarationDeadlineDay : Day
  taxStartOrChangeDay : Day
  ocpiRegistrationRequiredForDeclaration : Bool
  declarationWaivedByExemptionOrReduction : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 466(2), (5), (7)(c), (11), (12)` land tax 30-free-day declaration deadline
    (rolled via `CPF Art. 75` 2025–2032 holiday calendar), competent local tax office, next-year
    1 January effective date, and unconditional OCPI/exemption invariants. -/
def evalArt466LandTaxDeclaration
    (landTerritory : LocalTaxTerritory466_471)
    (event : Art466LandTaxDeclarationEvent)
    (registeredWithOcpi : Option Bool)
    (exemptOrReducedUnderTitleIX : Bool) : Verdict Art466LandTaxDeclarationResult :=
  let office := routeOffice466_471 landTerritory
  let _ := (registeredWithOcpi, exemptOrReducedUnderTitleIX)
  let (tDay, bothParties) : Day × Bool :=
    match event with
    | .landAcquisitionOrTransferArt466_2 d => (d, false)
    | .landUseCategoryChangeArt466_5 d => (d, false)
    | .landFinancialLeasingEndOrHandoverArt466_7_c d => (d, true)
  let raw30 : Day := tDay + 31
  Core.Verdict.bind (freeDaysDeadline tDay 30) fun effDue =>
    let (tY, _, _) := civilFromDays tDay
    let jan1Next : Day := ymd (tY + 1) 1 1
    -- Copies of the title, use-change or leasing documents accompany the declaration (`HG pct. 89(2)`, `Art. 466(7)(c)`).
    .value ⟨true, office, bothParties, true, tDay, raw30, effDue, jan1Next, false, false⟩

/-!
## 5. Article 466 — Land Fee (`taxa pe teren`) Declarations (`Art. 466(8), (9), (9^1), (10), (11), (12)`)
-/

/-- Party obliged to file the land fee declaration (`Art. 466(8)–(10)`, `HG pct. 92`). -/
inductive Art466FeeDeclarant where
  | noneNotLandFee
  | nonPublicLawContractHolder
  | grantingPublicLawEntity
  | firstPrivateHolderNotSubtransferee
  | personOwingLandFee
deriving DecidableEq, Repr

/-- Land fee declaration event (`Art. 466(8), (9), (9^1), (10)`). -/
inductive Art466LandFeeDeclarationEvent where
  | newLandFeeContract
      (contractKind : LandFeeContractKind466)
      (isPublicOrPrivateDomainOfStateOrUat : Option Bool)
      (holderIsPublicLawEntity : Option Bool)
      (isSubsequentPrivateSubtransfer : Option Bool)
      (contractStartDay contractEndDay : Day)
  | landFeeModificationEventArt466_10
      (modificationDay : Day)
      (contractSubjectToLandFee : Option Bool)
deriving DecidableEq, Repr

/-- Certified land fee declaration obligation & deadline (`Art. 466(8)–(12)`, `HG pct. 92`). -/
structure Art466LandFeeDeclarationResult where
  declarationRequired : Bool
  declarant : Art466FeeDeclarant
  filingOffice : LocalTaxOffice466_471
  durationClass : Option Art466ContractDurationClass
  statutoryDeadlineDay : Option Day
  effectiveDeadlineDay : Option Day
  feeCommencementOrChangeDay : Option Day
  contractCopyRequired : Bool
  centralizedContractSummaryRequired : Bool
  ocpiRegistrationRequiredForDeclaration : Bool
  declarationWaivedByExemptionOrReduction : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 466(8), (9), (9^1), (10), (11), (12)` land fee declaration party, rolled deadline
    (25th of following month for `≤ 1 year` or modifications; 30 free days + 1 Jan next year for `> 1 year`),
    required annexes, and unconditional OCPI/exemption invariants. -/
def evalArt466LandFeeDeclaration
    (landTerritory : LocalTaxTerritory466_471)
    (event : Art466LandFeeDeclarationEvent)
    (registeredWithOcpi : Option Bool)
    (exemptOrReducedUnderTitleIX : Bool) : Verdict Art466LandFeeDeclarationResult :=
  let office := routeOffice466_471 landTerritory
  let _ := (registeredWithOcpi, exemptOrReducedUnderTitleIX)
  match event with
  | .newLandFeeContract _ domainOpt pubHolderOpt subtransferOpt startDay endDay =>
      Core.Verdict.bind (evalArt466ContractDuration startDay endDay) fun durClass =>
        -- Decisive exclusions come first, so an irrelevant unknown never blocks them.
        match domainOpt, pubHolderOpt, subtransferOpt with
        | some false, _, _ | _, some true, _ =>
            .value ⟨false, .noneNotLandFee, office, some durClass, none, none, none, false, false, false, false⟩
        | none, _, _ | _, none, _ =>
            let missing : List FactKey :=
              (if domainOpt.isNone then [FactKey.inputFact "event_new_land_fee_contract_is_public_or_private_domain_of_state_or_uat" []] else []) ++
              (if pubHolderOpt.isNone then [FactKey.inputFact "event_new_land_fee_contract_holder_is_public_law_entity" []] else [])
            .blocked (.missing missing)
        | some true, some false, none =>
            .blocked (.missing [FactKey.inputFact "event_new_land_fee_contract_is_subsequent_private_subtransfer" []])
        | some true, some false, some true =>
            -- `Art. 463(2)`, `HG pct. 66(3), 92(2)`: the first private counterparty keeps the duty after an onward transfer.
            .value ⟨false, .firstPrivateHolderNotSubtransferee, office, some durClass, none, none, none, false, false, false, false⟩
        | some true, some false, some false =>
                let (sY, sM, _) := civilFromDays startDay
                match durClass with
                | .shorterThanOneMonth =>
                    let statDue := statutory25thFollowingMonth sY sM
                    Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                      .value ⟨true, .grantingPublicLawEntity, office, some durClass,
                        some statDue, some effDue, some startDay, true, true, false, false⟩
                | .exactlyOneMonth =>
                    .blocked (.disputed 46608)
                | .overOneMonthUpToOneYear =>
                    let statDue := statutory25thFollowingMonth sY sM
                    Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
                      .value ⟨true, .nonPublicLawContractHolder, office, some durClass,
                        some statDue, some effDue, some startDay, true, false, false, false⟩
                | .overOneYear =>
                    let raw30 := startDay + 31
                    Core.Verdict.bind (freeDaysDeadline startDay 30) fun effDue =>
                      .value ⟨true, .nonPublicLawContractHolder, office, some durClass,
                        some raw30, some effDue, some (ymd (sY + 1) 1 1), true, false, false, false⟩
  | .landFeeModificationEventArt466_10 modDay subjOpt =>
      match subjOpt with
      | none => .blocked (.missing [FactKey.inputFact "event_land_fee_modification_event_art466_10_contract_subject_to_land_fee" []])
      | some false =>
          .value ⟨false, .noneNotLandFee, office, none, none, none, none, false, false, false, false⟩
      | some true =>
          let (mY, mM, _) := civilFromDays modDay
          let statDue := statutory25thFollowingMonth mY mM
          -- `(10)` sets only the filing deadline, not the day from which the changed fee is owed.
          Core.Verdict.bind (evalNextWorkingDayVerdict statDue) fun effDue =>
            .value ⟨true, .personOwingLandFee, office, none,
              some statDue, some effDue, none, true, false, false, false⟩

/-!
## 6. Article 471 — Annual Means-of-Transport Tax Liability (`Art. 471(1), (1^1), (4^1), (6)(a)`)
-/

/-- Party owing annual vehicle tax (`impozitul pe mijloacele de transport`) for the assessed fiscal year. -/
inductive Art471LiableParty where
  | noneNotLiableForFiscalYear
  | ownerRegisteredInRoOnDec31PriorYear
  | sameYearBuyerSellerArt471_1_1
  | reregisteringTaxpayerArt471_4_1
  | financialLeasingLessee
deriving DecidableEq, Repr

/-- Scenario evaluated for annual vehicle tax liability under `Art. 471(1), (1^1), (4^1), (6)(a)`. -/
inductive Art471LiabilityScenario where
  /-- `Art. 471(1)` & `HG pct. 127, 131`: ownership & Romanian registration/recording on 31 Dec of prior year
      (unregistered owes 0; in-repair/unused on Dec 31 still owes). -/
  | ordinaryOwnershipAndRegistration
      (ownedInterval : Option Window)
      (registeredOrRecordedInRoOnDec31Prior : Option Bool)
      (inRepairOrUnusedOnDec31 : Bool)
  /-- `Art. 471(1^1)`: vehicle acquired, registered in Romania, AND sold within the same calendar year
      (effective from `2026-02-25` — single due date on transfer/sale date). -/
  | sameYearAcquireRegisterAndSellArt471_1_1
      (acquiredDay : Day)
      (registeredInRoDay : Day)
      (soldDay : Day)
      (annualTaxExactLei : Rat)
  /-- `Art. 471(4^1)`: voluntary deregistration on request in year `y` followed by re-registration in year `y + 1`
      triggers full-year vehicle tax in `y + 1` (by exception from `(1)`). -/
  | voluntaryDeregistrationThenReregistrationArt471_4_1
      (voluntaryDeregistrationOnRequest : Option Bool)
      (deregistrationDay : Day)
      (reregistrationDay : Day)
  /-- `Art. 471(6)(a)`: financial leasing — lessee owes vehicle tax from 1 Jan following contract conclusion
      through the end of the year in which the financial leasing contract terminates. Other years follow `Art. 471(1)`. -/
  | financialLeasingArt471_6_a
      (contractConcludedDay : Day)
      (contractTerminationDay : Option Day)
deriving DecidableEq, Repr

/-- Certified annual vehicle tax liability result (`Art. 471(1), (1^1), (4^1), (6)(a)`). -/
structure Art471AnnualLiabilityResult where
  fiscalYear : Nat
  targetBudget : LocalBudget466_471
  liableInFiscalYear : Bool
  liableParty : Art471LiableParty
  singleTransferPaymentDueDay : Option Day
  singleTransferPaymentAmountLei : Option Int
  effectiveTaxStartDay : Option Day
  fullYearLiabilityApplies : Bool
deriving DecidableEq, Repr

/-- Determine annual means-of-transport tax liability across `2025–2032` under `Art. 471(1), (1^1), (4^1), (6)(a)`
    and `HG 1/2016 Titlul IX pct. 127, 131, 135`. -/
def evalArt471VehicleAnnualLiability
    (fiscalYear : Nat)
    (taxpayerDomicileOrSeatTerritory : LocalTaxTerritory466_471)
    (scenario : Art471LiabilityScenario) : Verdict Art471AnnualLiabilityResult :=
  if (fiscalYear : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear 1 1))
  else if RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fiscalYear : Int) 1 1 then
    .blocked (.outOfScope fiscalYear)
  else
    let fy : Int := (fiscalYear : Int)
    let budget := routeBudget466_471 taxpayerDomicileOrSeatTerritory
    let dec31Prior : Day := ymd (fy - 1) 12 31
    let jan1Curr : Day := ymd fy 1 1
    match scenario with
    | .ordinaryOwnershipAndRegistration ownedOpt regOpt _ =>
        let notLiable : Verdict Art471AnnualLiabilityResult :=
          .value ⟨fiscalYear, budget, false, .noneNotLiableForFiscalYear, none, none, none, false⟩
        if ownedOpt.any fun w => !w.wellFormed then
          .blocked (.conflict 47101 47101)
        else
          -- Either missing condition alone excludes liability, whatever the other one is.
          match ownedOpt.map (·.contains dec31Prior), regOpt with
          | some false, _ | _, some false => notLiable
          | none, _ | _, none =>
              let missing : List FactKey :=
                (if ownedOpt.isNone then [FactKey.inputFact "scenario_ordinary_ownership_and_registration_owned_interval_first_date" []] else []) ++
                (if regOpt.isNone then [FactKey.inputFact "scenario_ordinary_ownership_and_registration_registered_or_recorded_in_ro_on_dec31_prior" []] else [])
              .blocked (.missing missing)
          | some true, some true =>
              .value ⟨fiscalYear, budget, true, .ownerRegisteredInRoOnDec31PriorYear, none, none, some jan1Curr, true⟩
    | .sameYearAcquireRegisterAndSellArt471_1_1 acqDay regDay soldDay annualTax =>
        if annualTax < 0 || regDay < acqDay || soldDay < regDay then
          .blocked (.conflict 4711 471101)
        else
          let (aY, _, _) := civilFromDays acqDay
          let (rY, _, _) := civilFromDays regDay
          let (sY, _, _) := civilFromDays soldDay
          if aY != fy || rY != fy || sY != fy then
            .blocked (.conflict 4711 471101)
          else if soldDay < oug7_2026EffectiveDay then
            .blocked (.outOfScope 471101)
          else
            .value ⟨fiscalYear, budget, true, .sameYearBuyerSellerArt471_1_1,
              some soldDay, some (RoFiscal.Articles.TitleIX_X.roundHalfUpLei annualTax), some soldDay, true⟩
    | .voluntaryDeregistrationThenReregistrationArt471_4_1 volOpt deregDay reregDay =>
        if reregDay < deregDay then
          .blocked (.conflict 47141 47141)
        else
          let (dY, _, _) := civilFromDays deregDay
          let (rrY, _, _) := civilFromDays reregDay
          let ordinaryStart := ymd (rrY + 1) 1 1
          let notLiable : Verdict Art471AnnualLiabilityResult :=
            .value ⟨fiscalYear, budget, false, .noneNotLiableForFiscalYear, none, none, some ordinaryStart, false⟩
          if fy ≤ dY || rrY < fy then
            -- Registration on 31 December of the prior year decides these years (`Art. 471(1)`), not this scenario.
            .blocked (.outOfScope 471401)
          else if rrY == dY + 1 && decide (oug7_2026EffectiveDay ≤ reregDay) then
            match volOpt with
            | none => .blocked (.missing [FactKey.inputFact "scenario_voluntary_deregistration_then_reregistration_art471_4_1_voluntary_deregistration_on_request" []])
            | some true =>
                .value ⟨fiscalYear, budget, true, .reregisteringTaxpayerArt471_4_1, none, none, some jan1Curr, true⟩
            | some false => notLiable
          else
            notLiable
    | .financialLeasingArt471_6_a contractDay termOpt =>
        let (cY, _, _) := civilFromDays contractDay
        if termOpt.any fun tDay => decide (tDay < contractDay) then
          .blocked (.conflict 47106 47106)
        else if fy ≤ cY || (termOpt.any fun tDay => decide ((civilFromDays tDay).1 < fy)) then
          .blocked (.outOfScope 471601)
        else
          .value ⟨fiscalYear, budget, true, .financialLeasingLessee, none, none, some (ymd (cY + 1) 1 1), true⟩

/-!
## 7. Article 471 — Means-of-Transport 30-Day Declarations (`Art. 471(2), (3), (4), (5), (6)(b)–(c), (7)`)
-/

/-- Reason for vehicle deregistration under `Art. 471(4)` & `HG pct. 126`. All reasons of `pct. 126(1)(a)–(d)`
    are at the owner's request; only `pct. 126(5)` is ex officio. -/
inductive VehicleDeregistrationReason where
  | voluntaryWithdrawalStorage
  | scrappingOrDismantling
  | permanentExportFromRomania
  | theft
  | exOfficioAbandoned
deriving DecidableEq, Repr

/-- Triggering event for a 30-free-day vehicle tax declaration under `Art. 471(2)–(6)`. -/
inductive Art471DeclarationEvent where
  /-- `Art. 471(2)`: domestic vehicle acquisition (declare within 30 days of acquisition; tax from 1 Jan after the owner
      holds a vehicle registered in Romania, which may have been registered before the purchase). -/
  | domesticAcquisitionArt471_2
      (acquisitionDay : Day)
      (registeredInRoDay : Option Day)
  /-- `Art. 471(3)`: foreign vehicle acquisition (declare within 30 days of RAR CIV issuance; tax from 1 Jan post-Ro registration). -/
  | foreignAcquisitionArt471_3
      (acquisitionDay : Day)
      (rarCivIssuedDay : Day)
      (registeredInRoDay : Option Day)
  /-- `Art. 471(4)`: deregistration from circulation (declare within 30 days; ceases 1 Jan next year; from 25 Feb 2026, deregistration on request requires full local debt clearance). -/
  | deregistrationArt471_4
      (deregistrationDay : Day)
      (reason : VehicleDeregistrationReason)
      (allLocalBudgetDebtsClearedByDeregistration : Option Bool)
  /-- `Art. 471(5)` & `HG pct. 133–134`: tax-modifying circumstance or change of domicile/seat/place of business. -/
  | taxModifyingChangeArt471_5
      (changeDay : Day)
      (isDomicileSeatOrWorkplaceChange : Bool)
      (onlyChassisChangeNoEngineCcChange : Bool)
  /-- `Art. 471(6)(b)`: financial leasing handover into lessee possession (lessee files within 30 days + document copy). -/
  | financialLeasingLesseeHandoverArt471_6_b
      (contractConcludedDay : Day)
      (handoverProtocolDay : Day)
  /-- `Art. 471(6)(c)`: financial leasing termination / repossession handover (BOTH lessee and lessor file within 30 days + copy). -/
  | financialLeasingTerminationHandoverArt471_6_c
      (contractTerminationDay : Day)
      (handoverProtocolDay : Day)
deriving DecidableEq, Repr

/-- Certified vehicle tax declaration & deadline result (`Art. 471(2)–(7)`). -/
structure Art471VehicleDeclarationResult where
  declarationRequired : Bool
  filingOffice : LocalTaxOffice466_471
  bothLessorAndLesseeMustDeclare : Bool
  supportingDocumentCopyRequired : Bool
  triggerDay : Day
  statutory30DayUnrolledDay : Option Day
  effectiveDeclarationDeadlineDay : Option Day
  taxStartOrChangeDay : Option Day
  taxCessationDay : Option Day
  localDebtsClearanceRequiredForDeregistration : Bool
  voluntaryDeregistrationBlockedByUnpaidDebts : Bool
  oldOffice15DayFileTransferRequired : Bool
  declarationWaivedByExemptionOrReduction : Bool
deriving DecidableEq, Repr

/-- Evaluate `Art. 471(2), (3), (4), (5), (6)(b)–(c), (7)` vehicle declaration obligations,
    rolled 30-free-day deadlines (30 days inclusive under `(5)`; `CPF Art. 75` 2025–2032 holiday table), next-year 1 January
    start/change/cessation dates, voluntary deregistration local-debt clearance, and `Art. 471(7)`
    continuing declaration obligation despite exemptions/reductions. -/
def evalArt471VehicleDeclaration
    (taxpayerDomicileOrSeatTerritory : LocalTaxTerritory466_471)
    (event : Art471DeclarationEvent)
    (exemptOrReducedUnderTitleIX : Bool) : Verdict Art471VehicleDeclarationResult :=
  let office := routeOffice466_471 taxpayerDomicileOrSeatTerritory
  let _ := exemptOrReducedUnderTitleIX
  match event with
  | .domesticAcquisitionArt471_2 acqDay regOpt =>
      match regOpt with
      | some rDay =>
          let raw30 := acqDay + 31
          Core.Verdict.bind (freeDaysDeadline acqDay 30) fun effDue =>
            let (y, _, _) := civilFromDays (if rDay < acqDay then acqDay else rDay)
            .value ⟨true, office, false, true, acqDay, some raw30, some effDue,
              some (ymd (y + 1) 1 1), none, false, false, false, false⟩
      | none =>
          let raw30 := acqDay + 31
          Core.Verdict.bind (freeDaysDeadline acqDay 30) fun effDue =>
            .value ⟨true, office, false, true, acqDay, some raw30, some effDue,
              none, none, false, false, false, false⟩
  | .foreignAcquisitionArt471_3 acqDay civDay regOpt =>
      if civDay < acqDay then
        .blocked (.conflict 47103 47103)
      else
        match regOpt with
        | some rDay =>
            if rDay < civDay then .blocked (.conflict 47103 47103)
            else
              let raw30 := civDay + 31
              Core.Verdict.bind (freeDaysDeadline civDay 30) fun effDue =>
                let (rY, _, _) := civilFromDays rDay
                .value ⟨true, office, false, true, civDay, some raw30, some effDue,
                  some (ymd (rY + 1) 1 1), none, false, false, false, false⟩
        | none =>
            let raw30 := civDay + 31
            Core.Verdict.bind (freeDaysDeadline civDay 30) fun effDue =>
              .value ⟨true, office, false, true, civDay, some raw30, some effDue,
                none, none, false, false, false, false⟩
  | .deregistrationArt471_4 deregDay reason debtsClearedOpt =>
      if reason != .exOfficioAbandoned && decide (oug7_2026EffectiveDay ≤ deregDay) then
        match debtsClearedOpt with
        | none => .blocked (.missing [FactKey.inputFact "event_deregistration_art471_4_all_local_budget_debts_cleared_by_deregistration" []])
        | some cleared =>
            let raw30 := deregDay + 31
            Core.Verdict.bind (freeDaysDeadline deregDay 30) fun effDue =>
              let (dY, _, _) := civilFromDays deregDay
              .value ⟨true, office, false, true, deregDay, some raw30, some effDue,
                none, (if cleared then some (ymd (dY + 1) 1 1) else none),
                true, !cleared, false, false⟩
      else
        let raw30 := deregDay + 31
        Core.Verdict.bind (freeDaysDeadline deregDay 30) fun effDue =>
          let (dY, _, _) := civilFromDays deregDay
          .value ⟨true, office, false, true, deregDay, some raw30, some effDue,
            none, some (ymd (dY + 1) 1 1), false, false, false, false⟩
  | .taxModifyingChangeArt471_5 changeDay isDomicileChange onlyChassis =>
      if onlyChassis && !isDomicileChange then
        -- HG pct. 133: changing car body without engine displacement change does not trigger a new tax!
        .value ⟨false, office, false, false, changeDay, none, none, none, none, false, false, false, false⟩
      else
        -- `(5)` counts "30 de zile, inclusiv": the 30th day itself is the deadline, with no free day added.
        let raw30 := changeDay + 30
        Core.Verdict.bind (evalNextWorkingDayVerdict raw30) fun effDue =>
          let (cY, _, _) := civilFromDays changeDay
          .value ⟨true, office, false, true, changeDay, some raw30, some effDue,
            some (ymd (cY + 1) 1 1), none, false, false, isDomicileChange, false⟩
  | .financialLeasingLesseeHandoverArt471_6_b contractDay handoverDay =>
      if handoverDay < contractDay then .blocked (.conflict 47106 47106)
      else
        let raw30 := handoverDay + 31
        Core.Verdict.bind (freeDaysDeadline handoverDay 30) fun effDue =>
          -- The lessee's liability runs from the contract year (`(6)(a)`), not from the handover year.
          let (cY, _, _) := civilFromDays contractDay
          .value ⟨true, office, false, true, handoverDay, some raw30, some effDue,
            some (ymd (cY + 1) 1 1), none, false, false, false, false⟩
  | .financialLeasingTerminationHandoverArt471_6_c terminationDay handoverDay =>
      let raw30 := handoverDay + 31
      Core.Verdict.bind (freeDaysDeadline handoverDay 30) fun effDue =>
        -- The lessee owes to the end of the termination year (`(6)(a)`), whenever the vehicle is returned.
        let (tY, _, _) := civilFromDays terminationDay
        .value ⟨true, office, true, true, handoverDay, some raw30, some effDue,
          some (ymd (tY + 1) 1 1), none, false, false, false, false⟩

/-!
## 8. Universal Kernel-Verified Invariants & Concrete Boundary Theorems
-/

/-- **U1 (`Art. 466(1)–(3)` & `Art. 471(1)` Jan 1 Ownership Cutoff)**:
    Any ownership window starting strictly after `dec31Prior` never contains `dec31Prior`. -/
theorem art466_471_jan1_ownership_cutoff (dec31Prior startDay : Day) (stopOpt : Option Day)
    (hAfter : dec31Prior < startDay) :
    (Window.mk startDay stopOpt).contains dec31Prior = false := by
  cases stopOpt with
  | none =>
      simp only [Window.contains, Bool.and_true, decide_eq_false_iff_not]
      dsimp [Day] at hAfter ⊢
      omega
  | some stopDay =>
      simp only [Window.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      dsimp [Day] at hAfter ⊢
      omega

/-- **U2 (`Art. 466(2),(5),(7)(c),(9^1)` & `Art. 471(2)–(6)` 30-Free-Day Filing Deadline Lower Bound)**:
    Whenever `freeDaysDeadline eventDay 30` certifies a working-day deadline `dueDay`,
    `dueDay` is always at least `eventDay + 31`. -/
theorem art466_471_30day_deadline_lower_bound (eventDay dueDay : Day)
    (h : freeDaysDeadline eventDay 30 = .value dueDay) :
    eventDay + 31 ≤ dueDay := by
  have hAux : ∀ (fuel : Nat) (d : Day) (hs : List Day),
      d ≤ RoFiscal.Procedure.CpfBridge.nextWorkingDayAux fuel d hs := by
    intro fuel
    induction fuel with
    | zero =>
        intro d hs
        simp [RoFiscal.Procedure.CpfBridge.nextWorkingDayAux]
    | succ f ih =>
        intro d hs
        simp only [RoFiscal.Procedure.CpfBridge.nextWorkingDayAux]
        split
        · have hstep := ih (d + 1) hs
          dsimp [Day] at hstep ⊢
          omega
        · dsimp [Day]
          omega
  unfold freeDaysDeadline at h
  unfold RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict at h
  dsimp only at h
  split at h
  · cases h
  · injection h with hEq
    rw [← hEq]
    unfold RoFiscal.Procedure.CpfBridge.nextWorkingDay
    exact hAux _ _ _

/-- **U3 (`Art. 471(6)(a)` Financial Leasing Lessee Attribution)**:
    For any financial leasing contract concluded on `cDay` (in year `cY`) with no termination yet,
    for every in-scope fiscal year `fy ∈ [2025, 2032]` strictly after `cY`, the lessee is liable. -/
theorem art471_leasing_lessee_attribution
    (fy : Nat) (terr : LocalTaxTerritory466_471) (cDay : Day)
    (hLo : 2025 ≤ fy) (hHi : fy ≤ 2032)
    (hAfter : (civilFromDays cDay).1 + 1 ≤ (fy : Int)) :
    evalArt471VehicleAnnualLiability fy terr (.financialLeasingArt471_6_a cDay none) =
      .value ⟨fy, routeBudget466_471 terr, true, .financialLeasingLessee, none, none,
        some (ymd ((civilFromDays cDay).1 + 1) 1 1), true⟩ := by
  have hNotLo : ¬ ((fy : Int) < RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear) := by
    unfold RoFiscal.Articles.TitleIX_X.instalmentsFirstCoveredYear; omega
  have hNotHi : ¬ (RoFiscal.Procedure.CpfBridge.holidayTableMaxDay < ymd (fy : Int) 1 1) := by
    have hLe : ymd (fy : Int) 1 1 ≤ ymd 2032 1 1 := ymd_jan1_le (by omega)
    have hMax : ymd 2032 1 1 ≤ RoFiscal.Procedure.CpfBridge.holidayTableMaxDay := by decide +kernel
    exact Int.not_lt.mpr (Int.le_trans hLe hMax)
  have hLater : (civilFromDays cDay).1 < (fy : Int) := by omega
  unfold evalArt471VehicleAnnualLiability
  simp [hNotLo, hNotHi, hLater]

/-- **U4 (`Art. 466(11)–(12)` Unconditional OCPI & Exemption Non-Waiver)**:
    Every certified land tax declaration (`Art. 466(11)–(12)`) certifies `ocpiRegistrationRequiredForDeclaration = false`
    and `declarationWaivedByExemptionOrReduction = false`. -/
theorem art466_ocpi_and_exemption_never_waive_declaration
    (terr : LocalTaxTerritory466_471) (ev : Art466LandTaxDeclarationEvent)
    (ocpi : Option Bool) (ex : Bool) (res : Art466LandTaxDeclarationResult)
    (h : evalArt466LandTaxDeclaration terr ev ocpi ex = .value res) :
    res.declarationRequired = true ∧
    res.ocpiRegistrationRequiredForDeclaration = false ∧
    res.declarationWaivedByExemptionOrReduction = false := by
  unfold evalArt466LandTaxDeclaration at h
  cases ev with
  | landAcquisitionOrTransferArt466_2 d | landUseCategoryChangeArt466_5 d | landFinancialLeasingEndOrHandoverArt466_7_c d =>
      dsimp only at h
      cases hd : freeDaysDeadline d 30 with
      | blocked b => rw [hd] at h; simp [Core.Verdict.bind] at h
      | ask q => rw [hd] at h; simp [Core.Verdict.bind] at h
      | value due =>
          rw [hd] at h
          simp [Core.Verdict.bind] at h
          subst h
          exact ⟨rfl, rfl, rfl⟩

private theorem bindV_value {α β : Type} {v : Verdict α} {f : α → Verdict β} {r : β}
    (h : Core.Verdict.bind v f = .value r) : ∃ a, v = .value a ∧ f a = .value r := by
  cases v with
  | value a => exact ⟨a, rfl, h⟩
  | blocked b => simp [Core.Verdict.bind] at h
  | ask q => simp [Core.Verdict.bind] at h

/-- **U5 (`Art. 466(11)–(12)` for the land fee)**: no certified land fee result depends on OCPI registration
    or treats an exemption or reduction as a waiver of the declaration. -/
theorem art466_fee_ocpi_and_exemption_never_waive_declaration
    (terr : LocalTaxTerritory466_471) (ev : Art466LandFeeDeclarationEvent)
    (ocpi : Option Bool) (ex : Bool) (res : Art466LandFeeDeclarationResult)
    (h : evalArt466LandFeeDeclaration terr ev ocpi ex = .value res) :
    res.ocpiRegistrationRequiredForDeclaration = false ∧
    res.declarationWaivedByExemptionOrReduction = false := by
  unfold evalArt466LandFeeDeclaration at h
  cases ev with
  | newLandFeeContract kind domain holder onward first last =>
      obtain ⟨_, _, h⟩ := bindV_value h
      dsimp only at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨rfl, rfl⟩)
        | (obtain ⟨_, _, h⟩ := bindV_value h; cases h; exact ⟨rfl, rfl⟩)
  | landFeeModificationEventArt466_10 day subject =>
      dsimp only at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨rfl, rfl⟩)
        | (obtain ⟨_, _, h⟩ := bindV_value h; cases h; exact ⟨rfl, rfl⟩)

/-- **U6 (`Art. 471(7)`)**: the exemption or reduction flag never changes a certified vehicle declaration result
    and is never reported as a waiver. -/
theorem art471_exemption_never_waives_declaration
    (terr : LocalTaxTerritory466_471) (ev : Art471DeclarationEvent) (ex : Bool)
    (res : Art471VehicleDeclarationResult)
    (h : evalArt471VehicleDeclaration terr ev ex = .value res) :
    evalArt471VehicleDeclaration terr ev (!ex) = .value res ∧
    res.declarationWaivedByExemptionOrReduction = false := by
  refine ⟨h, ?_⟩
  unfold evalArt471VehicleDeclaration at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)
    | (obtain ⟨_, _, h⟩ := bindV_value h; cases h; rfl)

/-- **T1 (`Art. 466(1), (3), (4), (6), (7)`)**: Concrete kernel checks for land ownership, in-year transfer,
    rank/zone change, cadastral area precedence, and financial leasing rescission. -/
theorem art466_ownership_and_events_verified :
    (match evalArt466LandOwnershipAndEventLiability 2026 (.municipality 1)
        (.ordinaryOwnership (some ⟨ymd 2020 1 1, some (ymd 2026 5 10)⟩) (some (ymd 2026 5 10))) with
     | .value r => r.liableInFiscalYear && r.liableParty == .priorDec31SellerDespiteInYearTransfer
     | _ => false) = true ∧
    (match evalArt466LandOwnershipAndEventLiability 2026 (.town 2)
        (.rankZoneOrOtherEventChangeArt466_4 (ymd 2026 4 1)) with
     | .value r => r.newSituationAppliesInFiscalYear == false && r.effectiveTaxStartOrChangeDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    (match evalArt466LandOwnershipAndEventLiability 2026 (.commune 3)
        (.cadastralAreaDiscrepancyArt466_6 1000 1250 (some true) (some (ymd 2025 9 15))) with
     | .value r => r.cadastralAreaPrevails && r.effectiveTaxableAreaSqm == some 1250 && r.requiredFiscalAgriculturalLandBookUpdates
     | _ => false) = true ∧
    (match evalArt466LandOwnershipAndEventLiability 2026 (.municipality 1)
        (.financialLeasingArt466_7 (ymd 2025 3 10) none (some (ymd 2026 7 1))) with
     | .value r => r.liableParty == .financialLeasingLessee
     | _ => false) = true ∧
    (match evalArt466LandOwnershipAndEventLiability 2027 (.municipality 1)
        (.financialLeasingArt466_7 (ymd 2025 3 10) none (some (ymd 2026 7 1))) with
     | .value r => r.liableParty == .financialLeasingLessor
     | _ => false) = true := by
  decide +kernel

/-- **T2 (`Art. 466(2), (5), (7)(c), (8)–(12)`)**: Concrete kernel checks for land tax & land fee declarations. -/
theorem art466_declarations_verified :
    (match evalArt466LandTaxDeclaration (.commune 5) (.landUseCategoryChangeArt466_5 (ymd 2026 4 10)) (some false) true with
     | .value r => r.declarationRequired && r.effectiveDeclarationDeadlineDay == ymd 2026 5 11 &&
         r.taxStartOrChangeDay == ymd 2027 1 1 && !r.ocpiRegistrationRequiredForDeclaration && !r.declarationWaivedByExemptionOrReduction
     | _ => false) = true ∧
    (match evalArt466LandFeeDeclaration (.bucharestSector .sector1)
        (.newLandFeeContract .lease (some true) (some false) (some false) (ymd 2026 5 1) (ymd 2026 5 20)) none false with
     | .value r => r.declarant == .grantingPublicLawEntity && r.centralizedContractSummaryRequired &&
         r.statutoryDeadlineDay == some (ymd 2026 6 25)
     | _ => false) = true ∧
    (evalArt466LandFeeDeclaration (.municipality 1)
        (.newLandFeeContract .lease (some true) (some false) (some false) (ymd 2026 5 1) (ymd 2026 5 31)) none false =
      .blocked (.disputed 46608)) ∧
    (match evalArt466LandFeeDeclaration (.municipality 1)
        (.newLandFeeContract .concession (some true) (some false) (some false) (ymd 2026 5 1) (ymd 2028 5 1)) none true with
     | .value r => r.declarant == .nonPublicLawContractHolder &&
         r.feeCommencementOrChangeDay == some (ymd 2027 1 1) &&
         !r.declarationWaivedByExemptionOrReduction
     | _ => false) = true ∧
    (match evalArt466LandFeeDeclaration (.municipality 1)
        (.landFeeModificationEventArt466_10 (ymd 2026 12 10) (some true)) none false with
     | .value r => r.declarant == .personOwingLandFee && r.statutoryDeadlineDay == some (ymd 2027 1 25)
     | _ => false) = true := by
  decide +kernel

/-- **T3 (`Art. 471(1), (1^1), (4^1), (6)(a)`)**: Concrete kernel checks for vehicle liability,
    same-year acquire/register/sell, voluntary deregistration + next-year re-registration, and leasing. -/
theorem art471_liability_verified :
    -- 1. Registered in RO on 2025-12-31 even if in repair -> liable 2026; unregistered -> not liable!
    (match evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.ordinaryOwnershipAndRegistration (some ⟨ymd 2024 1 1, none⟩) (some true) true) with
     | .value r => r.liableInFiscalYear == true
     | _ => false) = true ∧
    (match evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.ordinaryOwnershipAndRegistration (some ⟨ymd 2024 1 1, none⟩) (some false) false) with
     | .value r => r.liableInFiscalYear == false
     | _ => false) = true ∧
    -- 2. Same-year acquire/register/sell on 2026-06-15 -> single payment due 2026-06-15 (Art. 471(1^1))
    (match evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.sameYearAcquireRegisterAndSellArt471_1_1 (ymd 2026 3 1) (ymd 2026 3 15) (ymd 2026 6 15) 450) with
     | .value r => r.liableInFiscalYear && r.singleTransferPaymentDueDay == some (ymd 2026 6 15) &&
         r.singleTransferPaymentAmountLei == some 450
     | _ => false) = true ∧
    -- 3. Voluntary deregistration 2025-11-10 + re-registration 2026-03-01 -> full-year 2026 tax (Art. 471(4^1))!
    (match evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.voluntaryDeregistrationThenReregistrationArt471_4_1 (some true) (ymd 2025 11 10) (ymd 2026 3 1)) with
     | .value r => r.liableInFiscalYear && r.liableParty == .reregisteringTaxpayerArt471_4_1
     | _ => false) = true ∧
    -- 4. Financial leasing concluded 2025-05-01, terminates 2027-05-01 -> lessee owes 2026 & 2027; 2025 & 2028 follow (1)!
    (match evalArt471VehicleAnnualLiability 2027 (.municipality 1)
        (.financialLeasingArt471_6_a (ymd 2025 5 1) (some (ymd 2027 5 1))) with
     | .value r => r.liableParty == .financialLeasingLessee
     | _ => false) = true ∧
    evalArt471VehicleAnnualLiability 2025 (.municipality 1)
        (.financialLeasingArt471_6_a (ymd 2025 5 1) (some (ymd 2027 5 1))) = .blocked (.outOfScope 471601) ∧
    evalArt471VehicleAnnualLiability 2028 (.municipality 1)
        (.financialLeasingArt471_6_a (ymd 2025 5 1) (some (ymd 2027 5 1))) = .blocked (.outOfScope 471601) := by
  decide +kernel

/-- **T4 (`Art. 471(2)–(7)`)**: Concrete kernel checks for domestic/foreign acquisition, voluntary deregistration
    debt clearance, domicile change 15-day file transfer, chassis-only no-tax rule, and leasing handover filings. -/
theorem art471_declarations_verified :
    (match evalArt471VehicleDeclaration (.bucharestSector .sector2)
        (.foreignAcquisitionArt471_3 (ymd 2026 3 1) (ymd 2026 3 20) (some (ymd 2026 4 5))) true with
     | .value r => r.declarationRequired && r.triggerDay == ymd 2026 3 20 &&
         r.taxStartOrChangeDay == some (ymd 2027 1 1) && !r.declarationWaivedByExemptionOrReduction
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.deregistrationArt471_4 (ymd 2026 6 10) .voluntaryWithdrawalStorage (some false)) false with
     | .value r => r.localDebtsClearanceRequiredForDeregistration && r.voluntaryDeregistrationBlockedByUnpaidDebts &&
         r.taxCessationDay == none
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.deregistrationArt471_4 (ymd 2026 6 10) .scrappingOrDismantling (some true)) false with
     | .value r => r.localDebtsClearanceRequiredForDeregistration && !r.voluntaryDeregistrationBlockedByUnpaidDebts &&
         r.taxCessationDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.taxModifyingChangeArt471_5 (ymd 2026 4 10) true false) false with
     | .value r => r.declarationRequired && r.oldOffice15DayFileTransferRequired && r.taxStartOrChangeDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.taxModifyingChangeArt471_5 (ymd 2026 4 10) false true) false with
     | .value r => r.declarationRequired == false
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.financialLeasingTerminationHandoverArt471_6_c (ymd 2026 5 10) (ymd 2026 5 10)) false with
     | .value r => r.declarationRequired && r.bothLessorAndLesseeMustDeclare && r.supportingDocumentCopyRequired
     | _ => false) = true := by
  decide +kernel

/-- **T5 (audited boundaries)**: years before a land lease and after its maturity fall back to the 31 December owner,
    an onward private transfer never shifts the fee declaration, and known exclusions never ask for irrelevant facts. -/
theorem art466_lease_period_and_fee_holder_boundaries_verified :
    (match evalArt466LandOwnershipAndEventLiability 2025 (.municipality 1)
        (.financialLeasingArt466_7 (ymd 2025 3 10) none none) with
     | .value r => r.liableParty == .ownerOnDec31PriorYear && !r.newSituationAppliesInFiscalYear
     | _ => false) = true ∧
    (match evalArt466LandOwnershipAndEventLiability 2028 (.municipality 1)
        (.financialLeasingArt466_7 (ymd 2025 3 10) (some (ymd 2027 3 10)) none) with
     | .value r => r.liableParty == .ownerOnDec31PriorYear && r.effectiveTaxStartOrChangeDay == some (ymd 2028 1 1)
     | _ => false) = true ∧
    evalArt466LandOwnershipAndEventLiability 2026 (.municipality 1)
        (.ordinaryOwnership (some ⟨ymd 2020 1 1, some (ymd 2025 6 1)⟩) (some (ymd 2026 6 15))) =
      .blocked (.conflict 46603 46603) ∧
    (match evalArt466LandFeeDeclaration (.municipality 1)
        (.newLandFeeContract .lease none (some true) none (ymd 2026 5 1) (ymd 2026 9 1)) none false with
     | .value r => r.declarant == .noneNotLandFee
     | _ => false) = true ∧
    evalArt466LandFeeDeclaration (.municipality 1)
        (.newLandFeeContract .lease (some true) (some false) none (ymd 2026 5 1) (ymd 2026 9 1)) none false =
      .blocked (.missing [FactKey.inputFact "event_new_land_fee_contract_is_subsequent_private_subtransfer" []]) ∧
    (match evalArt466LandFeeDeclaration (.municipality 1)
        (.newLandFeeContract .lease (some true) (some false) (some true) (ymd 2026 5 1) (ymd 2026 9 1)) none false with
     | .value r => !r.declarationRequired && r.declarant == .firstPrivateHolderNotSubtransferee
     | _ => false) = true := by
  decide +kernel

/-- **T6 (audited boundaries)**: `Art. 471(4^1)` and the debt-clearance condition start on 25 February 2026,
    `(5)` counts 30 days inclusively, and leasing tax dates follow the contract rather than the handover. -/
theorem art471_effective_dates_and_leasing_boundaries_verified :
    (match evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.voluntaryDeregistrationThenReregistrationArt471_4_1 (some true) (ymd 2025 11 10) (ymd 2026 2 24)) with
     | .value r => r.liableInFiscalYear == false && r.effectiveTaxStartDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    (match evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.voluntaryDeregistrationThenReregistrationArt471_4_1 (some true) (ymd 2025 11 10) (ymd 2026 2 25)) with
     | .value r => r.liableInFiscalYear
     | _ => false) = true ∧
    evalArt471VehicleAnnualLiability 2025 (.municipality 1)
        (.voluntaryDeregistrationThenReregistrationArt471_4_1 (some true) (ymd 2025 11 10) (ymd 2026 3 1)) =
      .blocked (.outOfScope 471401) ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.deregistrationArt471_4 (ymd 2026 2 24) .theft none) false with
     | .value r => !r.localDebtsClearanceRequiredForDeregistration && r.taxCessationDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    evalArt471VehicleDeclaration (.municipality 1)
        (.deregistrationArt471_4 (ymd 2026 2 25) .theft none) false =
      .blocked (.missing [FactKey.inputFact "event_deregistration_art471_4_all_local_budget_debts_cleared_by_deregistration" []]) ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.taxModifyingChangeArt471_5 (ymd 2026 3 2) true false) false with
     | .value r => r.effectiveDeclarationDeadlineDay == some (ymd 2026 4 1)
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.financialLeasingLesseeHandoverArt471_6_b (ymd 2025 12 10) (ymd 2026 1 15)) false with
     | .value r => r.taxStartOrChangeDay == some (ymd 2026 1 1)
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.financialLeasingTerminationHandoverArt471_6_c (ymd 2026 12 20) (ymd 2027 1 11)) false with
     | .value r => r.taxStartOrChangeDay == some (ymd 2027 1 1)
     | _ => false) = true ∧
    (match evalArt471VehicleDeclaration (.municipality 1)
        (.domesticAcquisitionArt471_2 (ymd 2026 5 10) (some (ymd 2019 3 1))) false with
     | .value r => r.taxStartOrChangeDay == some (ymd 2027 1 1)
     | _ => false) = true := by
  decide +kernel

theorem art466_471_missing_facts_checks :
    (evalArt466LandOwnershipAndEventLiability 2026 (.municipality 1) (.ordinaryOwnership none none)
      = .blocked (.missing [FactKey.inputFact "scenario_ordinary_ownership_owned_interval_first_date" []])) ∧
    (evalArt466LandOwnershipAndEventLiability 2026 (.municipality 1)
        (.cadastralAreaDiscrepancyArt466_6 100 120 (some true) none)
      = .blocked (.missing [FactKey.inputFact "scenario_cadastral_area_discrepancy_art466_6_ocpi_registration_date" []])) ∧
    (evalArt466LandFeeDeclaration (.municipality 1)
        (.newLandFeeContract .lease none none none (ymd 2026 5 1) (ymd 2026 9 1)) none false
      = .blocked (.missing [
          FactKey.inputFact "event_new_land_fee_contract_is_public_or_private_domain_of_state_or_uat" [],
          FactKey.inputFact "event_new_land_fee_contract_holder_is_public_law_entity" []])) ∧
    (evalArt466LandFeeDeclaration (.municipality 1)
        (.landFeeModificationEventArt466_10 (ymd 2026 5 1) none) none false
      = .blocked (.missing [FactKey.inputFact "event_land_fee_modification_event_art466_10_contract_subject_to_land_fee" []])) ∧
    (evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.ordinaryOwnershipAndRegistration none none false)
      = .blocked (.missing [
          FactKey.inputFact "scenario_ordinary_ownership_and_registration_owned_interval_first_date" [],
          FactKey.inputFact "scenario_ordinary_ownership_and_registration_registered_or_recorded_in_ro_on_dec31_prior" []])) ∧
    (evalArt471VehicleAnnualLiability 2026 (.municipality 1)
        (.voluntaryDeregistrationThenReregistrationArt471_4_1 none (ymd 2025 11 10) (ymd 2026 2 25))
      = .blocked (.missing [FactKey.inputFact "scenario_voluntary_deregistration_then_reregistration_art471_4_1_voluntary_deregistration_on_request" []])) := by
  decide +kernel

end RoFiscal.Articles.Art466_471
