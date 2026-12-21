-- ABOUTME: Implements Fiscal Code Title VIII Section 15 Articles 394 and 396-400 (exceptions, duty-free, alcohol, tobacco, energy exemptions, and refunds/remissions).
-- ABOUTME: Encodes deterministic statutory gates, HG 1/2016 Title VIII Section 15 norms, Art. 337 third-territory boundaries, and Art. 400(5) refund cap invariants.

import RoFiscal.Core.Verdict
import RoFiscal.Resolve.Resolve
import RoFiscal.Corpus.CF.T09

namespace RoFiscal.Articles.Art394_400

open RoFiscal.Core (FactKey)

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

/-!
# Fiscal Code Title VIII Section 15 — Articles 394 & 396–400

Primary statutory sources (Law 227/2015, 10 Dec 2026 snapshot):
- Art. 394(1)–(5), Art. 355(2) & HG 1/2016 Title VIII pts. 68–73 (energy/electricity exceptions,
  Art. 355(2) control scope, non-production rules, specific-use mixing waiver, Annex 23 notification).
- Art. 396(1)–(5) & Art. 337(1)–(3) (duty-free and onboard air/sea exemptions for travellers to
  third countries and Art. 337(1)-(2) third territories; HG 1/2016 has no active implementing point
  for Art. 396(5), so external duty-free authorization/procedures are flagged honestly).
- Art. 397(1)–(6), Art. 335(2)(a) & HG 1/2016 Title VIII pts. 78–83, 89–90 (ethyl alcohol and
  alcoholic product exemptions (a)-(j), outside-warehouse processing and denaturation bans, direct
  vs indirect channels, Art. 397(5) duty-paid and Art. 397(6) Section 16 movement regimes).
- Art. 398(1)–(2) & HG 1/2016 Title VIII pt. 91 (manufactured tobacco scientific/quality testing
  exemption, 200,000 cigarettes/semester cap, exclusion of market testing and commercial sale).
- Art. 399(1)–(2) & HG 1/2016 Title VIII pts. 92–115 (all 14 energy and electricity exemptions
  (a)-(n), including all six Art. 399(1)(n) electricity sources, bioethanol denaturation, renewable
  direct-consumer & household rules, and Art. 428 navigation diesel marking).
- Art. 400(1)–(5), (7) & HG 1/2016 Title VIII pts. 119–123 (excise refunds and Art. 400(7) remissions
  strictly for (2) and (4), Art. 400(5) cap at amount actually paid to the state budget, and
  customs prior-notice working-day minimums; Art. 400(6) prescription remains handled by
  `RoFiscal.Procedure.ProcSanctions`).
-/

/-- Statutory text this module implements, pinned by digest against the generated Title VIII corpus.
    The corpus digest of paragraph 397(1) stops at letter (i), so the digest of the whole article
    pins letter (j), added by OG 4/2022. -/
def art394_400_cites : List RoFiscal.Corpus.Cite := [
  { art := 33500, para :=  200, textSha := 0x68375d929df560afad41731009315ae53707a561473e6a7b554606fe5eb0e8ea }, -- Art. 335(2)
  { art := 33700, para :=  100, textSha := 0xcf43226aa2c4d3a9f411cfb8948960b83186381977feb4856c1e2fd5a3262751 }, -- Art. 337(1)
  { art := 33700, para :=  200, textSha := 0x7621068cd0645606add936f72f25bcd31b4d75b2e5e72c14763b6191fa863d84 }, -- Art. 337(2)
  { art := 33700, para :=  300, textSha := 0xcc9e6658636a5d8649c267ad3df065e2a34d90af20577e2d3a9b716c25577f9a }, -- Art. 337(3)
  { art := 34000, para :=  400, textSha := 0x45eddc0db2b941437436364717ceed5709c4d4ff008915db640d6c03584ea94a }, -- Art. 340(4)
  { art := 35400, para :=  100, textSha := 0x718753641c9b0347ed9d45f5c62df5e6bc7cc17a23ce6f25252796b95f82619d }, -- Art. 354(1)
  { art := 35500, para :=  200, textSha := 0x9fea19de2af057426189fac74013344e9ffd4d620f5fba7163672c94ad066e0b }, -- Art. 355(2)
  { art := 35500, para :=  300, textSha := 0x1f31a4c06080f54344b03f5d4338908b6dfe492b9a6769d0f2cc55a80b2b9b4e }, -- Art. 355(3)
  { art := 39400, para :=  100, textSha := 0x08df06f699ea7e5790f5f775bbc4b6cdcb8618d4587e411bdc0520fda61f3f45 }, -- Art. 394(1)
  { art := 39400, para :=  200, textSha := 0x98f2794c2fd2bc6529aeab1f52cf0dde491a3a7a51defc4c692d186e988a0766 }, -- Art. 394(2)
  { art := 39400, para :=  300, textSha := 0x9528f78be4d770c8bf229f0f9259e93fa220364f0faf88da318a28f43dd6b082 }, -- Art. 394(3)
  { art := 39400, para :=  400, textSha := 0x36ed7e4173b2ad7ae6bad9a33cff6e7b82e9679aad810a9a5aab174c05902d7b }, -- Art. 394(4)
  { art := 39400, para :=  500, textSha := 0xf149f630d328696b83a93b481dd155dcf4580914798cd862a4eeaadb46d5fe8d }, -- Art. 394(5)
  { art := 39600, para :=  100, textSha := 0xb171b33636c1a593d6ef8e96b685a1d8d1e9f280981c74a8dadd56bc8d264be4 }, -- Art. 396(1)
  { art := 39600, para :=  200, textSha := 0x0924b74bee1192f904505997bd6d73b51a305a2d30ffb3af6af5138b1b4cd2a7 }, -- Art. 396(2)
  { art := 39600, para :=  300, textSha := 0x3a1f6a1bbb9d21455c6f8ad69081d0f75a5af29815d60d3f35d18baed20fc684 }, -- Art. 396(3)
  { art := 39600, para :=  400, textSha := 0x063b6d2a8b5a2d4245e44898037a1a3ef424293835701cdb9eebd21002b15731 }, -- Art. 396(4)
  { art := 39600, para :=  500, textSha := 0xa1bc1b7e6a11f5bfc27fcdff55fd730ed5a652d402cf834fe048eb87dfaf0bcc }, -- Art. 396(5)
  { art := 39700, para :=    0, textSha := 0x6769e514c8b7f8ff42fb14208b2f6ad4bdf1513af449bf8f195818d9c3a5c336 }, -- Art. 397 in full, including paragraph (1)(j)
  { art := 39700, para :=  100, textSha := 0x456e91e33543eb29eef5ffaa63e723ed7a6f1c4cfd7ab59f88eb51fe4140439e }, -- Art. 397(1)
  { art := 39700, para :=  200, textSha := 0x08b6eaa48e5b1f4284486c602c167174726c220873cc9594f17241ba089e9e03 }, -- Art. 397(2)
  { art := 39700, para :=  300, textSha := 0xce01070064a0c553700a0bfa833d4df6b5c371fef9c811d4ced0396362f1d196 }, -- Art. 397(3)
  { art := 39700, para :=  400, textSha := 0x1075348976a2c5d56ef83844304bd205d38e1e7ac55fca733ef02e9b82f634f3 }, -- Art. 397(4)
  { art := 39700, para :=  500, textSha := 0x8bcb9a8e5bb7e1f1642714ce4a9758cc844dded430782067cb1c0fb37fbaa5a4 }, -- Art. 397(5)
  { art := 39700, para :=  600, textSha := 0xc78794063d0aac9ef6080b146ea778dafe31b4ec98e4fc348966a9b48d5c3db9 }, -- Art. 397(6)
  { art := 39800, para :=  100, textSha := 0xe9fe883805c1abc885a5f150e9fb8cef930f3ac4222a647cce6d4a3c0ba2888a }, -- Art. 398(1)
  { art := 39800, para :=  200, textSha := 0x670b9be1dcc6cee3e69afe270c1964fc5824d781051d46b4c8b61aecab145a13 }, -- Art. 398(2)
  { art := 39900, para :=  100, textSha := 0xbd822ab055fee4dc65a5ae6689d5da0d0c889621236af4bfd75e10f84c10447d }, -- Art. 399(1)
  { art := 39900, para :=  200, textSha := 0x670b9be1dcc6cee3e69afe270c1964fc5824d781051d46b4c8b61aecab145a13 }, -- Art. 399(2)
  { art := 40000, para :=  100, textSha := 0xfb8e374c84aaa97192b7a54ad1f152155a3b45c988459c77ae330c90d0341ffa }, -- Art. 400(1)
  { art := 40000, para :=  200, textSha := 0xf780a0efcf89cf56723b6bd4ca47750a0046ebe5e02cbdf9db6a2d2cfa0a393a }, -- Art. 400(2)
  { art := 40000, para :=  300, textSha := 0x34a5fb4bfbde42a7acc2307a7d84d5c85f4d14275f5e7ec447a0b69a5e24c577 }, -- Art. 400(3)
  { art := 40000, para :=  400, textSha := 0xbf8e04577f98b6a28e2fd9b74dda0f3e2ee3385c862414943190308230328605 }, -- Art. 400(4)
  { art := 40000, para :=  500, textSha := 0x389fe68152d8ba2971c1863ecae0c87522bb08fa72e2863ec2179f008442b788 }, -- Art. 400(5)
  { art := 40000, para :=  600, textSha := 0x304e2a9a9c4da23cae5eec95d990273823ee2ac16a0629c1ca4eecffcd7fe180 }, -- Art. 400(6)
  { art := 40000, para :=  700, textSha := 0x83fa89053526969f1905a568a85a3111a4c0b620fc6474abcffbab25cf2849a6 }, -- Art. 400(7)
  { art := 42800, para :=  100, textSha := 0x775ffca38619e864f7bb8c64cb00a8476869e45c75bf7e5e65465a2efb3621ea } -- Art. 428(1)
]

/-- Every pinned provision is in force and its text is unchanged in the generated corpus. -/
theorem art394_400_cites_fresh :
    art394_400_cites.length = 37 ∧
    art394_400_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

/-- Changing one bit of any pinned digest breaks the freshness check. -/
theorem art394_400_cites_catch_one_bit_change :
    art394_400_cites.all (fun c =>
      !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-! ## 1. Art. 394(1), (2), (5) & HG 1/2016 pts. 68–73 — Energy & Electricity Exceptions -/

inductive Art394ProductKind where
  | woodOrCharcoalCn4401_4402
  | downstreamHeatFromCn4401_4402
  | energyProductListedInArt355_2
  | energyProductArt355_2_2710_11_21_25_or_19_29
  | coalCokeOrNaturalGasArt355_3
  | otherEnergyProductNotArt355_2
  | electricity
deriving DecidableEq, Repr

inductive Art394UseClaim where
  | cn4401_4402OrDownstreamHeat
  | nonMotorNonHeatingUse
  | dualUseHeatingPlusNonFuelOrChemElecMet
  | electricityChemicalElectrolyticMetallurgical (usedPrincipallyInProcess : Option Bool)
  | electricityOver50PctProductCost (electricityCostLei : Rat) (totalProductCostLei : Rat)
  | mineralogicalProcessesCaenDiv23
  | ordinaryMotorOrHeatingOrOtherUse
deriving DecidableEq, Repr

structure Art394ExceptionFacts where
  productKind : Art394ProductKind
  useClaim : Art394UseClaim
  divertedFromDeclaredPurpose : Option Bool
  isCommercialBulkMovement : Option Bool
  ownImportOrIca : Option Bool
deriving DecidableEq, Repr

inductive Art394ExceptionStatus where
  | excludedFromExciseRegime
  | chargeableDivertedFromDeclaredUseArt340_4
  | notExcludedSubjectToExciseRegime
  | productUseMismatch
  | electricityCostNotOver50Pct
  | invalidCostInputs
  | needsEvidence
deriving DecidableEq, Repr

inductive Art394ControlRegime where
  | section9And16ApplyArt355_2
  | section9AppliesSection16BulkOnlyArt355_2_c
  | notSubjectToArt355_2
  | needsEvidence
  | notApplicable
deriving DecidableEq, Repr

inductive Art394NotificationProcedure where
  | annex23NotifyAndSendCopyToSupplierPt72
  | annex23NotifyNoSupplierCopyOwnImportOrIcaPt72_4
  | annex23NotifyCheckSupplierCopyPt72
  | noPt72NotificationRequired
  | notApplicable
deriving DecidableEq, Repr

structure Art394ExceptionResult where
  status : Art394ExceptionStatus
  art355_2ControlRegime : Art394ControlRegime
  notificationProcedurePt72 : Art394NotificationProcedure
  notificationRegistrationWorkingDays : Option Nat
  notificationValidityYears : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

def isArt394Electricity : Art394ProductKind → Bool
  | .electricity => true
  | _ => false

def isArt394EnergyFuelOrHydrocarbon : Art394ProductKind → Bool
  | .energyProductListedInArt355_2 => true
  | .energyProductArt355_2_2710_11_21_25_or_19_29 => true
  | .coalCokeOrNaturalGasArt355_3 => true
  | .otherEnergyProductNotArt355_2 => true
  | _ => false

def requiresPt72Notification : Art394ProductKind → Bool
  | .coalCokeOrNaturalGasArt355_3 => true
  | .electricity => true
  | _ => false

def deriveArt394ControlRegime (p : Art394ProductKind) (bulk : Option Bool) : Art394ControlRegime :=
  match p with
  | .energyProductListedInArt355_2 => .section9And16ApplyArt355_2
  | .energyProductArt355_2_2710_11_21_25_or_19_29 =>
      match bulk with
      | some true => .section9And16ApplyArt355_2
      | some false => .section9AppliesSection16BulkOnlyArt355_2_c
      | none => .needsEvidence
  | _ => .notSubjectToArt355_2

def derivePt72Procedure (p : Art394ProductKind) (ownImpOrIca : Option Bool) :
    Art394NotificationProcedure × Option Nat × Option Nat :=
  if requiresPt72Notification p then
    match ownImpOrIca with
    | some true => (.annex23NotifyNoSupplierCopyOwnImportOrIcaPt72_4, some 5, some 1)
    | some false => (.annex23NotifyAndSendCopyToSupplierPt72, some 5, some 1)
    | none => (.annex23NotifyCheckSupplierCopyPt72, some 5, some 1)
  else
    (.noPt72NotificationRequired, none, none)

/-- Public evaluator for Fiscal Code Art. 394(1), (2), (5) and HG 1/2016 Title VIII pts. 68–73.
    Tests NC 4401/4402 & downstream heat, non-motor/non-heating, dual use, electrolytic/metallurgical
    electricity, exact >50% average unit product cost, and mineralogical processes, plus Art. 355(2)
    control scope and pt. 72 Annex 23 notification mechanics. Art. 394(1)(1) excludes the product
    itself, so only the use-based exclusions of Art. 394(1)(2) need evidence that the declared
    purpose was kept (Art. 340(4), pt. 73). -/
def evalArt394EnergyException (f : Art394ExceptionFacts) : Art394ExceptionResult :=
  let excluded : Art394ExceptionResult :=
    let ctrl := deriveArt394ControlRegime f.productKind f.isCommercialBulkMovement
    let (proc, regDays, valYrs) := derivePt72Procedure f.productKind f.ownImportOrIca
    ⟨.excludedFromExciseRegime, ctrl, proc, regDays, valYrs, []⟩
  let res : Art394ExceptionResult :=
    match f.useClaim with
    | .cn4401_4402OrDownstreamHeat =>
        match f.productKind with
        | .woodOrCharcoalCn4401_4402 | .downstreamHeatFromCn4401_4402 => excluded
        | _ => ⟨.productUseMismatch, .notApplicable, .notApplicable, none, none, []⟩
    | _ =>
    if f.divertedFromDeclaredPurpose = some true then
      ⟨.chargeableDivertedFromDeclaredUseArt340_4, .notApplicable, .notApplicable, none, none, []⟩
    else
      let okRes : Art394ExceptionResult :=
        if f.divertedFromDeclaredPurpose = some false then excluded
        else ⟨.needsEvidence, .notApplicable, .notApplicable, none, none, []⟩
      match f.useClaim with
      | .nonMotorNonHeatingUse | .dualUseHeatingPlusNonFuelOrChemElecMet =>
          if isArt394EnergyFuelOrHydrocarbon f.productKind then okRes
          else ⟨.productUseMismatch, .notApplicable, .notApplicable, none, none, []⟩
      | .electricityChemicalElectrolyticMetallurgical princ =>
          if !isArt394Electricity f.productKind then
            ⟨.productUseMismatch, .notApplicable, .notApplicable, none, none, []⟩
          else match princ with
          | some true => okRes
          | some false => ⟨.notExcludedSubjectToExciseRegime, .notApplicable, .notApplicable, none, none, []⟩
          | none => ⟨.needsEvidence, .notApplicable, .notApplicable, none, none, []⟩
      | .electricityOver50PctProductCost elecCost totalCost =>
          if !isArt394Electricity f.productKind then
            ⟨.productUseMismatch, .notApplicable, .notApplicable, none, none, []⟩
          else if elecCost < 0 ∨ totalCost ≤ 0 ∨ elecCost > totalCost then
            ⟨.invalidCostInputs, .notApplicable, .notApplicable, none, none, []⟩
          else if totalCost < 2 * elecCost then
            okRes
          else
            ⟨.electricityCostNotOver50Pct, .notApplicable, .notApplicable, none, none, []⟩
      | .mineralogicalProcessesCaenDiv23 =>
          if isArt394EnergyFuelOrHydrocarbon f.productKind ∨ isArt394Electricity f.productKind then okRes
          else ⟨.productUseMismatch, .notApplicable, .notApplicable, none, none, []⟩
      | .ordinaryMotorOrHeatingOrOtherUse | .cn4401_4402OrDownstreamHeat =>
          ⟨.notExcludedSubjectToExciseRegime, .notApplicable, .notApplicable, none, none, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence ||
         res.art355_2ControlRegime == .needsEvidence ||
         res.notificationProcedurePt72 == .annex23NotifyCheckSupplierCopyPt72 then
        (match f.useClaim with
         | .electricityChemicalElectrolyticMetallurgical princ =>
             missingIfNone (.inputFact "f_use_claim_electricity_chemical_electrolytic_metallurgical_used_principally_in_process" []) princ
         | _ => []) ++
        missingIfNone (.inputFact "f_diverted_from_declared_purpose" []) f.divertedFromDeclaredPurpose ++
        (if f.productKind == .energyProductArt355_2_2710_11_21_25_or_19_29 then
          missingIfNone (.inputFact "f_is_commercial_bulk_movement" []) f.isCommercialBulkMovement
        else []) ++
        (if f.productKind == .coalCokeOrNaturalGasArt355_3 || f.productKind == .electricity then
          missingIfNone (.inputFact "f_own_import_or_ica" []) f.ownImportOrIca
        else [])
      else [] }

/-! ## 2. Art. 394(3)–(4) — Operations Not Considered Energy-Product Production -/

inductive Art394NonProductionOperation where
  | accidentalOutputArt394_3_a
  | internalEnterpriseReuseArt394_3_b
      (exciseAlreadyPaidLei : Rat)
      (hypotheticalExciseOnReusedLei : Rat)
  | outsideSiteMixingArt394_3_c
      (outsideProductionPlaceAndWarehouse : Option Bool)
      (mixtureExemptForSpecificUse : Option Bool)
      (componentExcisesPaidPreviously : Option Bool)
      (componentExcisePaidLei : Rat)
      (hypotheticalMixtureExciseLei : Rat)
deriving DecidableEq, Repr

inductive Art394NonProductionStatus where
  | notProductionOfEnergyProducts
  | notProductionSpecificUseWaiverArt394_4
  | treatedAsProductionExciseShortfall
  | treatedAsProductionComponentExciseUnpaid
  | outsideArt394_3_cInsideWarehouseOrProductionPlace
  | invalidNegativeExciseAmount
  | needsEvidence
deriving DecidableEq, Repr

structure Art394NonProductionResult where
  status : Art394NonProductionStatus
  art394_4PriorPaymentWaiverApplied : Option Bool
  exciseShortfallLei : Option Rat
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 394(3)(a)-(c) and Art. 394(4).
    Determines whether accidental energy outputs, internal enterprise reuse, or outside-site mixing
    are excluded from energy-product production. Art. 394(4) waives the prior component payment of
    Art. 394(3)(c)(1) for a mixture exempt for a specific use. No excise applies to that mixture, so
    the Art. 394(3)(c)(2) comparison is met by any amount paid. -/
def evalArt394EnergyNonProduction (op : Art394NonProductionOperation) : Art394NonProductionResult :=
  let res : Art394NonProductionResult :=
    match op with
    | .accidentalOutputArt394_3_a =>
        ⟨.notProductionOfEnergyProducts, none, none, []⟩
    | .internalEnterpriseReuseArt394_3_b paid hyp =>
        if paid < 0 ∨ hyp < 0 then
          ⟨.invalidNegativeExciseAmount, none, none, []⟩
        else if paid ≥ hyp then
          ⟨.notProductionOfEnergyProducts, none, some 0, []⟩
        else
          ⟨.treatedAsProductionExciseShortfall, none, some (hyp - paid), []⟩
    | .outsideSiteMixingArt394_3_c outsideSite exemptSpec paidPrev paidSum hypMix =>
        if paidSum < 0 ∨ hypMix < 0 then
          ⟨.invalidNegativeExciseAmount, none, none, []⟩
        else match outsideSite with
        | some false => ⟨.outsideArt394_3_cInsideWarehouseOrProductionPlace, none, none, []⟩
        | none => ⟨.needsEvidence, none, none, []⟩
        | some true =>
            match exemptSpec, paidPrev with
            | some true, _ => ⟨.notProductionSpecificUseWaiverArt394_4, some true, some 0, []⟩
            | some false, some false => ⟨.treatedAsProductionComponentExciseUnpaid, some false, none, []⟩
            | some false, none => ⟨.needsEvidence, none, none, []⟩
            | some false, some true =>
                if paidSum ≥ hypMix then
                  ⟨.notProductionOfEnergyProducts, some false, some 0, []⟩
                else
                  ⟨.treatedAsProductionExciseShortfall, some false, some (hypMix - paidSum), []⟩
            | none, _ =>
                -- With both Art. 394(3)(c) conditions met, the waiver is not needed.
                if paidPrev = some true ∧ paidSum ≥ hypMix then
                  ⟨.notProductionOfEnergyProducts, some false, some 0, []⟩
                else
                  ⟨.needsEvidence, none, none, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        match op with
        | .outsideSiteMixingArt394_3_c outsideSite exemptSpec paidPrev _ _ =>
            missingIfNone (.inputFact "op_outside_site_mixing_art394_3_c_outside_production_place_and_warehouse" []) outsideSite ++
            missingIfNone (.inputFact "op_outside_site_mixing_art394_3_c_mixture_exempt_for_specific_use" []) exemptSpec ++
            (if exemptSpec == some true then []
             else missingIfNone (.inputFact "op_outside_site_mixing_art394_3_c_component_excises_paid_previously" []) paidPrev)
        | _ => []
      else [] }

/-! ## 3. Art. 396(1)–(5) & Art. 337 — Duty-Free & Onboard Exemptions for Third-Country/Territory Travellers -/

inductive Art396SupplyChannel where
  | airportOrPortDutyFreeShop
  | onboardAircraftOrShipDuringJourney
  | offAirportOrOffPortDutyFreeShopInRo
  | otherRetailChannel
deriving DecidableEq, Repr

inductive Art396TransportMode where
  | air
  | sea
  | landOrRailOrOther
deriving DecidableEq, Repr

inductive Art396DestinationTerritory where
  | thirdCountryOutsideEu
  | thirdTerritoryArt337_1_or_2
  | euMemberState
  | deemedEuMemberStateRouteArt337_3
deriving DecidableEq, Repr

structure Art396DutyFreeFacts where
  isExcisableProduct : Option Bool
  channel : Art396SupplyChannel
  transportMode : Option Art396TransportMode
  destinationTerritory : Option Art396DestinationTerritory
  holdsAirOrSeaTransportDocToFinalAirportOrPort : Option Bool
  carriedInPersonalLuggage : Option Bool
  offSiteShopAuthorizedInRomania : Option Bool
deriving DecidableEq, Repr

inductive Art396Status where
  | exemptSubjectToExternalProcedureArt396_5
  | notExemptNotExcisable
  | notExemptNonQualifyingChannel
  | notExemptNotAirOrSeaTransport
  | notExemptEuOrDeemedEuDestination
  | notExemptMissingFinalAirportOrPortTransportDoc
  | notExemptNotInPersonalLuggage
  | notExemptOffSiteShopNotAuthorizedInRomania
  | needsEvidence
deriving DecidableEq, Repr

inductive Art396Paragraph where
  | art396_1AirportOrPortDutyFree
  | art396_2OnboardAircraftOrShip
  | art396_3OffSiteAuthorizedRoDutyFree
  | notApplicable
deriving DecidableEq, Repr

inductive Art396ExternalNormsNote where
  | externalDutyFreeProcedureRequiredNoActiveHg1_2016Point
  | notApplicable
deriving DecidableEq, Repr

structure Art396DutyFreeResult where
  status : Art396Status
  applicableParagraph : Art396Paragraph
  externalNormsNote : Art396ExternalNormsNote
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 396(1)–(4) (with Art. 337 third-territory boundaries
    and explicit Art. 396(5) external-norms notice, as HG 1/2016 contains no active Art. 396 point). -/
def evalArt396TravellerDutyFreeExemption (f : Art396DutyFreeFacts) : Art396DutyFreeResult :=
  let res : Art396DutyFreeResult :=
    if f.isExcisableProduct = some false then
      ⟨.notExemptNotExcisable, .notApplicable, .notApplicable, []⟩
    else if f.channel = .otherRetailChannel then
      ⟨.notExemptNonQualifyingChannel, .notApplicable, .notApplicable, []⟩
    else if f.transportMode = some .landOrRailOrOther then
      ⟨.notExemptNotAirOrSeaTransport, .notApplicable, .notApplicable, []⟩
    else if f.destinationTerritory = some .euMemberState ∨
            f.destinationTerritory = some .deemedEuMemberStateRouteArt337_3 then
      ⟨.notExemptEuOrDeemedEuDestination, .notApplicable, .notApplicable, []⟩
    else if f.holdsAirOrSeaTransportDocToFinalAirportOrPort = some false then
      ⟨.notExemptMissingFinalAirportOrPortTransportDoc, .notApplicable, .notApplicable, []⟩
    else if f.channel = .offAirportOrOffPortDutyFreeShopInRo ∧
            f.offSiteShopAuthorizedInRomania = some false then
      ⟨.notExemptOffSiteShopNotAuthorizedInRomania, .notApplicable, .notApplicable, []⟩
    else if (f.channel = .airportOrPortDutyFreeShop ∨ f.channel = .offAirportOrOffPortDutyFreeShopInRo) ∧
            f.carriedInPersonalLuggage = some false then
      ⟨.notExemptNotInPersonalLuggage, .notApplicable, .notApplicable, []⟩
    else
      let baseKnown : Bool :=
        f.isExcisableProduct = some true ∧
        (f.transportMode = some .air ∨ f.transportMode = some .sea) ∧
        (f.destinationTerritory = some .thirdCountryOutsideEu ∨
         f.destinationTerritory = some .thirdTerritoryArt337_1_or_2) ∧
        f.holdsAirOrSeaTransportDocToFinalAirportOrPort = some true
      match f.channel with
      | .airportOrPortDutyFreeShop =>
          if baseKnown ∧ f.carriedInPersonalLuggage = some true then
            ⟨.exemptSubjectToExternalProcedureArt396_5, .art396_1AirportOrPortDutyFree,
             .externalDutyFreeProcedureRequiredNoActiveHg1_2016Point, []⟩
          else
            ⟨.needsEvidence, .notApplicable, .notApplicable, []⟩
      | .onboardAircraftOrShipDuringJourney =>
          if baseKnown then
            ⟨.exemptSubjectToExternalProcedureArt396_5, .art396_2OnboardAircraftOrShip,
             .externalDutyFreeProcedureRequiredNoActiveHg1_2016Point, []⟩
          else
            ⟨.needsEvidence, .notApplicable, .notApplicable, []⟩
      | .offAirportOrOffPortDutyFreeShopInRo =>
          if baseKnown ∧ f.carriedInPersonalLuggage = some true ∧ f.offSiteShopAuthorizedInRomania = some true then
            ⟨.exemptSubjectToExternalProcedureArt396_5, .art396_3OffSiteAuthorizedRoDutyFree,
             .externalDutyFreeProcedureRequiredNoActiveHg1_2016Point, []⟩
          else
            ⟨.needsEvidence, .notApplicable, .notApplicable, []⟩
      | .otherRetailChannel =>
          ⟨.notExemptNonQualifyingChannel, .notApplicable, .notApplicable, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        missingIfNone (.inputFact "f_is_excisable_product" []) f.isExcisableProduct ++
        missingIfNone (.inputFact "f_transport_mode" []) f.transportMode ++
        missingIfNone (.inputFact "f_destination_territory" []) f.destinationTerritory ++
        missingIfNone (.inputFact "f_holds_air_or_sea_transport_doc_to_final_airport_or_port" []) f.holdsAirOrSeaTransportDocToFinalAirportOrPort ++
        (if f.channel == .onboardAircraftOrShipDuringJourney then []
         else missingIfNone (.inputFact "f_carried_in_personal_luggage" []) f.carriedInPersonalLuggage) ++
        (if f.channel == .offAirportOrOffPortDutyFreeShopInRo then
          missingIfNone (.inputFact "f_off_site_shop_authorized_in_romania" []) f.offSiteShopAuthorizedInRomania
         else [])
      else [] }

/-! ## 4. Art. 397(1), (4) & HG 1/2016 pts. 78–83, 89–90 — Ethyl Alcohol & Alcoholic Products Exemptions -/

inductive Art397ExemptionGround where
  | completelyDenaturedLitA
      (denaturedPerEuReg2018_1880 : Option Bool)
  | nonHumanConsumptionDenaturedLitB
      (denaturedPerMsOrRoNorms : Option Bool)
      (incorporatedOrEquipmentCleaning : Option Bool)
      (isRubbingAlcoholSanitar : Option Bool)
  | vinegarCn2209LitC
      (integratedSystemWarehouse : Option Bool)
  | medicinesDirectives2001_82_83LitD
  | foodAromasLitE
      (finishedBevAbvPct : Rat)
      (forFoodOrNonAlcoholicBev : Option Bool)
      (deliveredToAuthorizedFoodOrBevEndUser : Option Bool)
  | medicalHospitalsPharmaciesLitF
  | foodstuffsLitG
      (isChocolateProduct : Option Bool)
      (pureAlcoholLitresPer100Kg : Rat)
  | manufacturingZeroAlcoholFinishedLitH
      (finishedProductContainsAlcohol : Option Bool)
  | samplesAnalysisTestsScientificLitI
  | foodSupplementsLitJ
      (isDirective2002_46Supplement : Option Bool)
      (marketedUnderDirectiveArt10 : Option Bool)
      (unitPackLitres : Rat)
  | otherNonQualifyingUse
deriving DecidableEq, Repr

/-- Where the user of the alcohol is supplied from (HG 1/2016 pts. 81 and 90(3)). -/
inductive Art397SupplyRoute where
  | fiscalWarehouse
  | registeredConsignee
  | ownIcaAsRegisteredConsignee
  | ownImport
  | pharmaceuticalWarehousePt90_3
  | otherSupplier
deriving DecidableEq, Repr

structure Art397ExemptionFacts where
  isArt335_2_aAlcoholProduct : Option Bool
  divertedToNonExemptPurpose : Option Bool
  suppliedByAlcoholProdWarehouseNoFurtherMod : Option Bool
  supplyRoute : Option Art397SupplyRoute
  ground : Art397ExemptionGround
deriving DecidableEq, Repr

inductive Art397ExemptionStatus where
  | exemptDirectChannel
  | exemptIndirectRefundChannel
  | exemptChannelNeedsEvidence
  | groundMetNoGrantingChannelInNorms
  | prohibitedDivertedToNonExemptPurposeArt397_3
  | notExemptOutsideArt335_2_a
  | notExemptDenaturationNotCompliant
  | notExemptNotIncorporatedOrEquipmentCleaning
  | notExemptAromaAbvExceeds1_2Pct
  | notExemptAromaNotForFoodOrNonAlcoholicBev
  | notExemptFoodAlcoholExceedsLimit
  | notExemptFinishedProductContainsAlcohol
  | notExemptNotDirective2002_46Supplement
  | notExemptSupplementNotMarketedUnderArt10
  | notExemptSupplementPackExceeds0_15L
  | notExemptNonQualifyingUse
  | invalidNegativeMeasure
  | invalidSupplementPackVolume
  | needsEvidence
deriving DecidableEq, Repr

inductive Art397GrantingMode where
  | directWithEndUserAuthPt82
  | indirectByRefundPt90
  | channelNeedsEvidence
  | noGrantingChannelInNorms
  | notApplicable
deriving DecidableEq, Repr

structure Art397ExemptionResult where
  status : Art397ExemptionStatus
  grantingModePt82_90 : Art397GrantingMode
  endUserAuthValidityYears : Option Nat
  endUserAuthIssuanceDays : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

def directArt397Result : Art397ExemptionResult :=
  ⟨.exemptDirectChannel, .directWithEndUserAuthPt82, some 1, some 30, []⟩

def indirectArt397Result : Art397ExemptionResult :=
  ⟨.exemptIndirectRefundChannel, .indirectByRefundPt90, none, none, []⟩

def channelPendingArt397Result : Art397ExemptionResult :=
  ⟨.exemptChannelNeedsEvidence, .channelNeedsEvidence, none, none, []⟩

/-- The Art. 397(1) conditions are met, but neither pt. 82 nor pt. 90 grants the exemption. -/
def noChannelArt397Result : Art397ExemptionResult :=
  ⟨.groundMetNoGrantingChannelInNorms, .noGrantingChannelInNorms, none, none, []⟩

/-- Pt. 81(1): direct exemption needs supply from a fiscal warehouse, an own intra-EU acquisition or
    an own import. Pt. 90(3) adds pharmaceutical warehouses for hospitals and pharmacies. -/
def directBySupplyRoutePt81_1 (hospitalOrPharmacy : Bool) : Option Art397SupplyRoute → Art397ExemptionResult
  | none => channelPendingArt397Result
  | some .fiscalWarehouse | some .ownIcaAsRegisteredConsignee | some .ownImport =>
      directArt397Result
  | some .pharmaceuticalWarehousePt90_3 =>
      if hospitalOrPharmacy then directArt397Result else noChannelArt397Result
  | some .registeredConsignee | some .otherSupplier => noChannelArt397Result

/-- Pt. 81(2)-(4): the refund needs supply from a fiscal warehouse or a registered consignee, an own
    import, or an own intra-EU acquisition by a user who is a registered consignee. -/
def indirectBySupplyRoutePt81_2 : Option Art397SupplyRoute → Art397ExemptionResult
  | none => channelPendingArt397Result
  | some .fiscalWarehouse | some .registeredConsignee
  | some .ownIcaAsRegisteredConsignee | some .ownImport => indirectArt397Result
  | some .pharmaceuticalWarehousePt90_3 | some .otherSupplier => noChannelArt397Result

/-- Public evaluator for Fiscal Code Art. 397(1)(a)–(j), Art. 397(3) diversion ban, and
    HG 1/2016 Title VIII pts. 81–83, 89–90 direct vs indirect exemption channels. The norms give no
    channel for letter (j), nor for letter (a) or sanitary alcohol outside pt. 82(1^1). -/
def evalArt397AlcoholExemption (f : Art397ExemptionFacts) : Art397ExemptionResult :=
  let refused (s : Art397ExemptionStatus) : Art397ExemptionResult := ⟨s, .notApplicable, none, none, []⟩
  let res : Art397ExemptionResult :=
    if f.isArt335_2_aAlcoholProduct = some false then
      refused .notExemptOutsideArt335_2_a
    else if f.divertedToNonExemptPurpose = some true then
      refused .prohibitedDivertedToNonExemptPurposeArt397_3
    else
      let byUserRefund := indirectBySupplyRoutePt81_2 f.supplyRoute
      let warehousekeeperOnlyPt82_1_1 : Art397ExemptionResult :=
        match f.suppliedByAlcoholProdWarehouseNoFurtherMod with
        | some true => directArt397Result
        | some false => noChannelArt397Result
        | none => channelPendingArt397Result
      let evalSubstantive : Art397ExemptionResult :=
        match f.ground with
        | .completelyDenaturedLitA denOk =>
            match denOk with
            | some false => refused .notExemptDenaturationNotCompliant
            | none => refused .needsEvidence
            | some true => warehousekeeperOnlyPt82_1_1
        | .nonHumanConsumptionDenaturedLitB denOk incOrClean sanitar =>
            if denOk = some false then
              refused .notExemptDenaturationNotCompliant
            else if incOrClean = some false then
              refused .notExemptNotIncorporatedOrEquipmentCleaning
            else if denOk = some true ∧ incOrClean = some true then
              match sanitar with
              | some true => warehousekeeperOnlyPt82_1_1
              | some false => byUserRefund
              | none => channelPendingArt397Result
            else
              refused .needsEvidence
        | .vinegarCn2209LitC integrated =>
            match integrated with
            | some true => directArt397Result
            | some false => byUserRefund
            | none => channelPendingArt397Result
        | .medicinesDirectives2001_82_83LitD =>
            directBySupplyRoutePt81_1 false f.supplyRoute
        | .foodAromasLitE abvPct forFoodBev toAuthEndUser =>
            if abvPct < 0 then
              refused .invalidNegativeMeasure
            else if forFoodBev = some false then
              refused .notExemptAromaNotForFoodOrNonAlcoholicBev
            else if abvPct > (12 : Rat) / 10 then
              refused .notExemptAromaAbvExceeds1_2Pct
            else if forFoodBev = none then
              refused .needsEvidence
            else
              match f.suppliedByAlcoholProdWarehouseNoFurtherMod, toAuthEndUser with
              | some true, some true => directArt397Result
              | some false, _ => byUserRefund
              | _, some false => byUserRefund
              | _, _ => channelPendingArt397Result
        | .medicalHospitalsPharmaciesLitF =>
            directBySupplyRoutePt81_1 true f.supplyRoute
        | .foodstuffsLitG isChoc litresPer100Kg =>
            if litresPer100Kg < 0 then
              refused .invalidNegativeMeasure
            else match isChoc with
            | none =>
                if litresPer100Kg ≤ 5 then byUserRefund
                else if litresPer100Kg ≤ (85 : Rat) / 10 then refused .needsEvidence
                else refused .notExemptFoodAlcoholExceedsLimit
            | some true =>
                if litresPer100Kg ≤ (85 : Rat) / 10 then byUserRefund
                else refused .notExemptFoodAlcoholExceedsLimit
            | some false =>
                if litresPer100Kg ≤ 5 then byUserRefund
                else refused .notExemptFoodAlcoholExceedsLimit
        | .manufacturingZeroAlcoholFinishedLitH containsAlc =>
            match containsAlc with
            | some true => refused .notExemptFinishedProductContainsAlcohol
            | some false => byUserRefund
            | none => refused .needsEvidence
        | .samplesAnalysisTestsScientificLitI => byUserRefund
        | .foodSupplementsLitJ isSupplement underArt10 packLitres =>
            if packLitres ≤ 0 then
              refused .invalidSupplementPackVolume
            else if isSupplement = some false then
              refused .notExemptNotDirective2002_46Supplement
            else if packLitres > (15 : Rat) / 100 then
              refused .notExemptSupplementPackExceeds0_15L
            else if underArt10 = some false then
              refused .notExemptSupplementNotMarketedUnderArt10
            else if isSupplement = some true ∧ underArt10 = some true then
              noChannelArt397Result
            else
              refused .needsEvidence
        | .otherNonQualifyingUse => refused .notExemptNonQualifyingUse
      match evalSubstantive.status with
      | .exemptDirectChannel | .exemptIndirectRefundChannel | .exemptChannelNeedsEvidence
      | .groundMetNoGrantingChannelInNorms =>
          if f.isArt335_2_aAlcoholProduct = some true ∧ f.divertedToNonExemptPurpose = some false then
            evalSubstantive
          else
            refused .needsEvidence
      | _ => evalSubstantive
  { res with
    missingFacts :=
      if res.status == .needsEvidence || res.status == .exemptChannelNeedsEvidence then
        let needFromProd : Bool :=
          match f.ground with
          | .completelyDenaturedLitA _ | .foodAromasLitE _ _ _ => true
          | .nonHumanConsumptionDenaturedLitB _ _ (some true) => true
          | _ => false
        let needSupplyRoute : Bool :=
          match f.ground with
          | .medicinesDirectives2001_82_83LitD | .medicalHospitalsPharmaciesLitF
          | .foodstuffsLitG _ _ | .manufacturingZeroAlcoholFinishedLitH _
          | .samplesAnalysisTestsScientificLitI => true
          | .nonHumanConsumptionDenaturedLitB _ _ (some false) => true
          | .vinegarCn2209LitC (some false) => true
          | .foodAromasLitE _ _ toAuth =>
              f.suppliedByAlcoholProdWarehouseNoFurtherMod == some false || toAuth == some false
          | _ => false
        let groundMissing : List FactKey :=
          match f.ground with
          | .completelyDenaturedLitA denOk =>
              missingIfNone (.inputFact "f_ground_completely_denatured_lit_a_denatured_per_eu_reg2018_1880" []) denOk
          | .nonHumanConsumptionDenaturedLitB denOk incOrClean sanitar =>
              missingIfNone (.inputFact "f_ground_non_human_consumption_denatured_lit_b_denatured_per_ms_or_ro_norms" []) denOk ++
              missingIfNone (.inputFact "f_ground_non_human_consumption_denatured_lit_b_incorporated_or_equipment_cleaning" []) incOrClean ++
              missingIfNone (.inputFact "f_ground_non_human_consumption_denatured_lit_b_is_rubbing_alcohol_sanitar" []) sanitar
          | .vinegarCn2209LitC integrated =>
              missingIfNone (.inputFact "f_ground_vinegar_cn2209_lit_c_integrated_system_warehouse" []) integrated
          | .foodAromasLitE _ forFoodBev toAuthEndUser =>
              missingIfNone (.inputFact "f_ground_food_aromas_lit_e_for_food_or_non_alcoholic_bev" []) forFoodBev ++
              missingIfNone (.inputFact "f_ground_food_aromas_lit_e_delivered_to_authorized_food_or_bev_end_user" []) toAuthEndUser
          | .foodstuffsLitG isChoc _ =>
              missingIfNone (.inputFact "f_ground_foodstuffs_lit_g_is_chocolate_product" []) isChoc
          | .manufacturingZeroAlcoholFinishedLitH containsAlc =>
              missingIfNone (.inputFact "f_ground_manufacturing_zero_alcohol_finished_lit_h_finished_product_contains_alcohol" []) containsAlc
          | .foodSupplementsLitJ isSupplement underArt10 _ =>
              missingIfNone (.inputFact "f_ground_food_supplements_lit_j_is_directive2002_46_supplement" []) isSupplement ++
              missingIfNone (.inputFact "f_ground_food_supplements_lit_j_marketed_under_directive_art10" []) underArt10
          | _ => []
        missingIfNone (.inputFact "f_is_art335_2_a_alcohol_product" []) f.isArt335_2_aAlcoholProduct ++
        missingIfNone (.inputFact "f_diverted_to_non_exempt_purpose" []) f.divertedToNonExemptPurpose ++
        (if needFromProd then
          missingIfNone (.inputFact "f_supplied_by_alcohol_prod_warehouse_no_further_mod" []) f.suppliedByAlcoholProdWarehouseNoFurtherMod
        else []) ++
        (if needSupplyRoute then
          missingIfNone (.inputFact "f_supply_route" []) f.supplyRoute
        else []) ++
        groundMissing
      else [] }

/-! ## 5. Art. 397(2), (3), (5), (6) & HG 1/2016 pt. 79 — Operations, Denaturation & Movement Regimes -/

inductive Art397OperationKind where
  | denaturationOperation
      (insideAuthorizedProductionWarehouse : Option Bool)
  | processingOrUseOutsideWarehouse
      (forArt397_1ExemptPurpose : Option Bool)
      (excisePreviouslyCollected : Option Bool)
      (divertedFromExemptPurpose : Option Bool)
  | movementCompletelyDenaturedArt397_1_a
      (denaturedPerEuReg2018_1880 : Option Bool)
  | movementDenaturedArt397_1_b
      (denaturedPerMsOrRoNorms : Option Bool)
      (alreadyIncorporatedInNonHumanProduct : Option Bool)
      (intendedForProductionEquipmentCleaning : Option Bool)
deriving DecidableEq, Repr

inductive Art397OpsStatus where
  | permittedOutsideWarehouseExciseCollectedArt397_2
  | permittedDenaturationInFiscalWarehousePt79
  | prohibitedOutsideWarehouseExciseNotCollectedArt397_2
  | prohibitedOutsideWarehouseDenaturationArt397_3
  | prohibitedDiversionFromExemptPurposeArt397_3
  | dutyPaidMovementAndReceiptRegimeArt397_5
  | section16DutySuspensionRegimeArt397_6
  | outsideArt397_6AlreadyIncorporatedNotCleaning
  | denaturationNotCompliant
  | outsideArt397_2NotExemptPurpose
  | needsEvidence
deriving DecidableEq, Repr

inductive Art397MovementRegime where
  | dutyPaidMovementAndReceiptRules
  | section16DutySuspensionRules
  | outsideArt397SpecialMovementRules
  | notApplicable
deriving DecidableEq, Repr

structure Art397OpsResult where
  status : Art397OpsStatus
  movementRegime : Art397MovementRegime
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Public evaluator for Fiscal Code Art. 397(2), (3), (5), (6) and HG 1/2016 Title VIII pt. 79. -/
def evalArt397AlcoholOperationsAndMovement (op : Art397OperationKind) : Art397OpsResult :=
  let res : Art397OpsResult :=
    match op with
    | .denaturationOperation inWh =>
        match inWh with
        | some true => ⟨.permittedDenaturationInFiscalWarehousePt79, .notApplicable, []⟩
        | some false => ⟨.prohibitedOutsideWarehouseDenaturationArt397_3, .notApplicable, []⟩
        | none => ⟨.needsEvidence, .notApplicable, []⟩
    | .processingOrUseOutsideWarehouse forExempt collected diverted =>
        if diverted = some true then
          ⟨.prohibitedDiversionFromExemptPurposeArt397_3, .notApplicable, []⟩
        else if forExempt = some false then
          ⟨.outsideArt397_2NotExemptPurpose, .notApplicable, []⟩
        else if collected = some false then
          ⟨.prohibitedOutsideWarehouseExciseNotCollectedArt397_2, .notApplicable, []⟩
        else if forExempt = some true ∧ collected = some true ∧ diverted = some false then
          ⟨.permittedOutsideWarehouseExciseCollectedArt397_2, .notApplicable, []⟩
        else
          ⟨.needsEvidence, .notApplicable, []⟩
    | .movementCompletelyDenaturedArt397_1_a denOk =>
        match denOk with
        | some true => ⟨.dutyPaidMovementAndReceiptRegimeArt397_5, .dutyPaidMovementAndReceiptRules, []⟩
        | some false => ⟨.denaturationNotCompliant, .outsideArt397SpecialMovementRules, []⟩
        | none => ⟨.needsEvidence, .notApplicable, []⟩
    | .movementDenaturedArt397_1_b denOk incorporated forCleaning =>
        if denOk = some false then
          ⟨.denaturationNotCompliant, .outsideArt397SpecialMovementRules, []⟩
        else if denOk = none then
          ⟨.needsEvidence, .notApplicable, []⟩
        else if forCleaning = some true ∨ incorporated = some false then
          ⟨.section16DutySuspensionRegimeArt397_6, .section16DutySuspensionRules, []⟩
        else if incorporated = some true ∧ forCleaning = some false then
          ⟨.outsideArt397_6AlreadyIncorporatedNotCleaning, .outsideArt397SpecialMovementRules, []⟩
        else
          ⟨.needsEvidence, .notApplicable, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        match op with
        | .denaturationOperation inWh =>
            missingIfNone (.inputFact "op_denaturation_operation_inside_authorized_production_warehouse" []) inWh
        | .processingOrUseOutsideWarehouse forExempt collected diverted =>
            missingIfNone (.inputFact "op_processing_or_use_outside_warehouse_for_art397_1_exempt_purpose" []) forExempt ++
            missingIfNone (.inputFact "op_processing_or_use_outside_warehouse_excise_previously_collected" []) collected ++
            missingIfNone (.inputFact "op_processing_or_use_outside_warehouse_diverted_from_exempt_purpose" []) diverted
        | .movementCompletelyDenaturedArt397_1_a denOk =>
            missingIfNone (.inputFact "op_movement_completely_denatured_art397_1_a_denatured_per_eu_reg2018_1880" []) denOk
        | .movementDenaturedArt397_1_b denOk incorporated forCleaning =>
            missingIfNone (.inputFact "op_movement_denatured_art397_1_b_denatured_per_ms_or_ro_norms" []) denOk ++
            missingIfNone (.inputFact "op_movement_denatured_art397_1_b_already_incorporated_in_non_human_product" []) incorporated ++
            missingIfNone (.inputFact "op_movement_denatured_art397_1_b_intended_for_production_equipment_cleaning" []) forCleaning
      else [] }

/-! ## 6. Art. 398(1)–(2) & HG 1/2016 pt. 91 — Manufactured Tobacco Scientific & Quality Testing -/

inductive Art398TobaccoKind where
  | cigarettes
  | otherManufacturedTobacco
deriving DecidableEq, Repr

inductive Art398TestingPurpose where
  | scientificOrProductQualityTestingOnly
  | marketTestingForPromotion
  | mixedCommercialAndTesting
  | otherPurpose
deriving DecidableEq, Repr

inductive Art398TestingPerformer where
  | directByProducerWarehousekeeper
  | specializedTestingCompany
  | otherThirdParty
deriving DecidableEq, Repr

structure Art398TobaccoFacts where
  isManufacturedTobaccoArt354 : Option Bool
  tobaccoKind : Art398TobaccoKind
  testingPurpose : Option Art398TestingPurpose
  testedViaCommercialSale : Option Bool
  testingPerformer : Option Art398TestingPerformer
  isAuthorizedCigaretteProductionWarehousekeeper : Option Bool
  priorSemesterExemptCigarettes : Option Nat
  currentBatchCigarettes : Option Nat
deriving DecidableEq, Repr

inductive Art398Status where
  | exemptArt398_1
  | exemptCigarettesWithin200kSemesterCap
  | partiallyOrFullyExceeds200kSemesterCapPt91_2
  | priorSemesterUseAlreadyExceeds200kCapPt91_2
  | notExemptNotManufacturedTobacco
  | notExemptMarketPromotionTestingPt91_3
  | notExemptNotExclusiveScientificOrQualityTesting
  | notExemptTestedByCommercialSalePt91_1
  | notExemptNotAuthorizedCigaretteWarehousekeeperPt91_2
  | notExemptNonQualifyingTesterPt91_2
  | needsEvidence
deriving DecidableEq, Repr

inductive Art398AccompanyingDoc where
  | deliveryNoteRequiredPt91_4
  | noExternalTransferDocumentRequired
  | notApplicable
deriving DecidableEq, Repr

structure Art398TobaccoResult where
  status : Art398Status
  exemptCigarettesCount : Option Nat
  excessTaxableCigarettesCount : Option Nat
  accompanyingDocPt91_4 : Art398AccompanyingDoc
  missingFacts : List FactKey
deriving DecidableEq, Repr

def cigarettesSemesterCapPt91_2 : Nat := 200000

/-- Splits a cigarette batch against what is left of the semester ceiling. Exemptions already used
    above the ceiling leave nothing for the batch and are reported as their own status. -/
def semesterCapResultPt91_2 (prior batch : Nat) (doc : Art398AccompanyingDoc) : Art398TobaccoResult :=
  if prior > cigarettesSemesterCapPt91_2 then
    ⟨.priorSemesterUseAlreadyExceeds200kCapPt91_2, some 0, some batch, doc, []⟩
  else if prior + batch ≤ cigarettesSemesterCapPt91_2 then
    ⟨.exemptCigarettesWithin200kSemesterCap, some batch, some 0, doc, []⟩
  else
    ⟨.partiallyOrFullyExceeds200kSemesterCapPt91_2, some (cigarettesSemesterCapPt91_2 - prior),
     some (prior + batch - cigarettesSemesterCapPt91_2), doc, []⟩

/-- Public evaluator for Fiscal Code Art. 398(1)–(2) and HG 1/2016 Title VIII pt. 91.
    Enforces exclusivity for scientific/quality testing, excludes market-promotion tests and
    commercial sales, and applies the 200,000 cigarettes/semester cap and delivery-note requirement
    for cigarettes tested by authorized production warehousekeepers. Pt. 91(1)-(2) covers cigarettes
    only. For other tobacco a commercial sale still breaks the exclusive purpose of Art. 398(1). -/
def evalArt398TobaccoTestingExemption (f : Art398TobaccoFacts) : Art398TobaccoResult :=
  let without (s : Art398Status) : Art398TobaccoResult := ⟨s, none, none, .notApplicable, []⟩
  let res : Art398TobaccoResult :=
    if f.isManufacturedTobaccoArt354 = some false then
      without .notExemptNotManufacturedTobacco
    else match f.testingPurpose with
    | some .marketTestingForPromotion => without .notExemptMarketPromotionTestingPt91_3
    | some .mixedCommercialAndTesting | some .otherPurpose =>
        without .notExemptNotExclusiveScientificOrQualityTesting
    | none => without .needsEvidence
    | some .scientificOrProductQualityTestingOnly =>
        match f.tobaccoKind with
        | .otherManufacturedTobacco =>
            if f.testedViaCommercialSale = some true then
              without .notExemptNotExclusiveScientificOrQualityTesting
            else if f.isManufacturedTobaccoArt354 = none ∨ f.testedViaCommercialSale = none then
              without .needsEvidence
            else without .exemptArt398_1
        | .cigarettes =>
            if f.testedViaCommercialSale = some true then
              without .notExemptTestedByCommercialSalePt91_1
            else if f.isAuthorizedCigaretteProductionWarehousekeeper = some false then
              without .notExemptNotAuthorizedCigaretteWarehousekeeperPt91_2
            else if f.testingPerformer = some .otherThirdParty then
              without .notExemptNonQualifyingTesterPt91_2
            else if f.isManufacturedTobaccoArt354 = none ∨ f.testedViaCommercialSale = none ∨
                    f.isAuthorizedCigaretteProductionWarehousekeeper = none then
              without .needsEvidence
            else match f.testingPerformer, f.priorSemesterExemptCigarettes, f.currentBatchCigarettes with
            | some .directByProducerWarehousekeeper, some prior, some batch =>
                semesterCapResultPt91_2 prior batch .noExternalTransferDocumentRequired
            | some .specializedTestingCompany, some prior, some batch =>
                semesterCapResultPt91_2 prior batch .deliveryNoteRequiredPt91_4
            | _, _, _ => without .needsEvidence
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        missingIfNone (.inputFact "f_is_manufactured_tobacco_art354" []) f.isManufacturedTobaccoArt354 ++
        missingIfNone (.inputFact "f_testing_purpose" []) f.testingPurpose ++
        missingIfNone (.inputFact "f_tested_via_commercial_sale" []) f.testedViaCommercialSale ++
        (if f.tobaccoKind == .otherManufacturedTobacco then []
         else
          missingIfNone (.inputFact "f_testing_performer" []) f.testingPerformer ++
          missingIfNone (.inputFact "f_is_authorized_cigarette_production_warehousekeeper" []) f.isAuthorizedCigaretteProductionWarehousekeeper ++
          missingIfNone (.inputFact "f_prior_semester_exempt_cigarettes" []) f.priorSemesterExemptCigarettes ++
          missingIfNone (.inputFact "f_current_batch_cigarettes" []) f.currentBatchCigarettes)
      else [] }

/-! ## 7. Art. 399(1)(a)–(n), (2) & HG 1/2016 pts. 92–115 — Energy Products & Electricity Exemptions -/

inductive Art399ProductKind where
  | motorFuelDiesel
  | motorFuelOtherEnergyProduct
  | heatingFuelEnergyProduct
  | naturalGasArt355_3_f
  | coalCokeSolidFuelArt355_3_h
  | biofuelBiomassEnergyProduct (isBioethanol : Bool) (bioethanolDenaturedPt78 : Option Bool)
  | otherEnergyProductOutsideArt355_2
  | electricity
deriving DecidableEq, Repr

inductive Art399LitLCnGroup where
  | cn1507To1518
  | cn3824_90BiomassComponent
  | cn2207_20_or_2905_11NonSynthetic
  | biomassIncludingCn4401_4402
  | syntheticOrNonBiomass
deriving DecidableEq, Repr

inductive Art399LitNElectricitySource where
  | electricAccumulators
  | mobileGeneratorSets
  | vehicleElectricalInstallations
  | stationaryDcSources
  | offGridTerritorialSeaInstallations
  | installedActivePowerKw (activePowerKw : Rat)
deriving DecidableEq, Repr

inductive Art399ExemptionClaim where
  | aviationFuelLitA
      (isPrivatePleasureFlying : Option Bool)
      (suppliedViaPt92Route : Option Bool)
  | navigationFuelLitB
      (isPrivatePleasureCraft : Option Bool)
      (inCommunityOrInlandWatersOrFishing : Option Bool)
      (dieselMarkedAndColoredArt428 : Option Bool)
      (suppliedViaPt93Route : Option Bool)
  | onboardVesselElectricityLitB
  | electricityGenerationOrMaintenanceLitC
      (fromAnreOrAuthorizedSupplier : Option Bool)
  | combinedHeatAndPowerChpLitD
      (fromAnreOrAuthorizedSupplier : Option Bool)
  | householdOrCharityGasCoalSolidLitE
      (isCharitableOrganization : Option Bool)
  | aircraftVesselMfgDevTestMaintLitF
      (roundTripToMaintenanceCentre : Option Bool)
      (suppliedViaPt103Route : Option Bool)
  | waterwayOrPortDredgingLitG
      (suppliedViaPt103Route : Option Bool)
  | furnaceChemicalReductionAdditiveLitH
      (fromAnreOrAuthorizedSupplier : Option Bool)
  | standardVehicleTankOrSpecialContainerLitI
      (enteringRoFromMsOrThirdCountry : Option Bool)
      (inStandardManufacturerTankOrSpecialContainer : Option Bool)
  | stateOrMobilizationReserveHumanitarianAidLitJ
      (grantedFreeForHumanitarianAid : Option Bool)
  | hospitalSchoolSocialCareWorshipHeatingLitK
      (usedAsHeatingFuel : Option Bool)
      (suppliedFromFiscalWarehouse : Option Bool)
  | biomassOriginEnergyProductLitL
      (cnGroup : Art399LitLCnGroup)
      (isArt435_4RegisteredRetailer : Option Bool)
  | renewableElectricityLitM
      (suppliedDirectlyToFinalConsumer : Option Bool)
      (isHouseholdProducerConsumer : Option Bool)
  | offGridOrSmallElectricityLitN
      (sourceKind : Art399LitNElectricitySource)
  | otherNonQualifyingUse
deriving DecidableEq, Repr

structure Art399ExemptionFacts where
  productKind : Art399ProductKind
  claim : Art399ExemptionClaim
deriving DecidableEq, Repr

inductive Art399Status where
  | exemptDirect
  | exemptIndirectQuarterlyRefundPt103
  | exemptIndirectRefund
  | exemptChannelNeedsEvidence
  | groundMetSupplyRouteOutsideNorms
  | notExemptPrivatePleasureAviation
  | notExemptPrivatePleasureCraft
  | notExemptOutsideCommunityOrInlandNavigation
  | notExemptDieselNotMarkedArt428
  | notExemptProductCategoryMismatch
  | notExemptBioethanolNotDenaturedPt78
  | notExemptSyntheticOrNonBiomass
  | notExemptNotDirectlySuppliedToFinalConsumerPt114
  | notExemptInstalledPowerAtLeast250Kw
  | notExemptNotEnteringInStandardTank
  | notExemptRoundTripToMaintenanceCentrePt103_8
  | notExemptNotFreeHumanitarianReserve
  | notExemptNotHeatingFuel
  | notExemptNonQualifyingUse
  | invalidNegativePower
  | needsEvidence
deriving DecidableEq, Repr

inductive Art399GrantingMode where
  | directExemption
  | directWithEndUserAuth
  | directWithAnnex23Notification
  | directNoNotificationHouseholdPt114
  | directWithOwnDeclarationPt113_15
  | indirectRefundQuarterly25thPt103
  | indirectRefund
  | channelNeedsEvidence
  | notApplicable
deriving DecidableEq, Repr

structure Art399ExemptionResult where
  status : Art399Status
  grantingMode : Art399GrantingMode
  missingFacts : List FactKey
deriving DecidableEq, Repr

def isArt399Electricity : Art399ProductKind → Bool
  | .electricity => true
  | _ => false

def isArt399MotorFuel : Art399ProductKind → Bool
  | .motorFuelDiesel => true
  | .motorFuelOtherEnergyProduct => true
  | .biofuelBiomassEnergyProduct _ _ => true
  | _ => false

/-- Art. 399(1)(a) and (i): electricity and solid fuels cannot fuel an aircraft or fill a vehicle tank. -/
def isArt399TankFuel : Art399ProductKind → Bool
  | .electricity => false
  | .coalCokeSolidFuelArt355_3_h => false
  | _ => true

def supplyRouteOutsideNormsArt399 : Art399ExemptionResult :=
  ⟨.groundMetSupplyRouteOutsideNorms, .notApplicable, []⟩

/-- Direct vs indirect route for Art. 399(1)(c), (d) and (h) under HG 1/2016 pt. 94. Electricity and
    natural gas are notified (pt. 94(3)), other products need an end-user authorization (pt. 94(2)),
    and only coal and coke have a refund route when bought elsewhere (pt. 94(1^1)). -/
def pt94Route (p : Art399ProductKind) (authorizedSupplier : Option Bool) : Art399ExemptionResult :=
  match p, authorizedSupplier with
  | .otherEnergyProductOutsideArt355_2, _ => ⟨.exemptDirect, .directWithAnnex23Notification, []⟩
  | .electricity, some true | .naturalGasArt355_3_f, some true =>
      ⟨.exemptDirect, .directWithAnnex23Notification, []⟩
  | _, some true => ⟨.exemptDirect, .directWithEndUserAuth, []⟩
  | .coalCokeSolidFuelArt355_3_h, some false => ⟨.exemptIndirectRefund, .indirectRefund, []⟩
  | .coalCokeSolidFuelArt355_3_h, none => ⟨.exemptChannelNeedsEvidence, .channelNeedsEvidence, []⟩
  | _, some false => supplyRouteOutsideNormsArt399
  | _, none => ⟨.needsEvidence, .notApplicable, []⟩

/-- Quarterly refund for Art. 399(1)(f)-(g), only for fuel from a fiscal warehouse, an own intra-EU
    operation or an own import (HG 1/2016 pt. 103(1)). -/
def pt103Route : Option Bool → Art399ExemptionResult
  | some true => ⟨.exemptIndirectQuarterlyRefundPt103, .indirectRefundQuarterly25thPt103, []⟩
  | some false => supplyRouteOutsideNormsArt399
  | none => ⟨.needsEvidence, .notApplicable, []⟩

/-- Public evaluator for Fiscal Code Art. 399(1)(a)–(n) and HG 1/2016 Title VIII pts. 92–115.
    Enforces product-category compatibility, commercial-vs-private aviation/navigation rules,
    Art. 428 diesel marking, bioethanol denaturation, renewable direct-supply & household rules,
    all six Art. 399(1)(n) electricity sources, and direct vs indirect refund channels. -/
def evalArt399EnergyAndElectricityExemption (f : Art399ExemptionFacts) : Art399ExemptionResult :=
  let res : Art399ExemptionResult :=
    match f.claim with
    | .aviationFuelLitA isPrivate suppliedPt92 =>
        if !isArt399TankFuel f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else if isPrivate = some true then
          ⟨.notExemptPrivatePleasureAviation, .notApplicable, []⟩
        else if isPrivate = none then
          ⟨.needsEvidence, .notApplicable, []⟩
        else match suppliedPt92 with
        | some true => ⟨.exemptDirect, .directExemption, []⟩
        | some false => supplyRouteOutsideNormsArt399
        | none => ⟨.needsEvidence, .notApplicable, []⟩
    | .navigationFuelLitB isPrivate inWaters marked suppliedPt93 =>
        if isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else if isPrivate = some true then
          ⟨.notExemptPrivatePleasureCraft, .notApplicable, []⟩
        else if inWaters = some false then
          ⟨.notExemptOutsideCommunityOrInlandNavigation, .notApplicable, []⟩
        else if f.productKind = .motorFuelDiesel ∧ marked = some false then
          ⟨.notExemptDieselNotMarkedArt428, .notApplicable, []⟩
        else if isPrivate = none ∨ inWaters = none ∨
                (f.productKind = .motorFuelDiesel ∧ marked = none) then
          ⟨.needsEvidence, .notApplicable, []⟩
        else match suppliedPt93 with
        | some true => ⟨.exemptDirect, .directExemption, []⟩
        | some false => supplyRouteOutsideNormsArt399
        | none => ⟨.needsEvidence, .notApplicable, []⟩
    | .onboardVesselElectricityLitB =>
        if isArt399Electricity f.productKind then
          ⟨.exemptDirect, .directExemption, []⟩
        else
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
    | .electricityGenerationOrMaintenanceLitC authSup
    | .combinedHeatAndPowerChpLitD authSup =>
        pt94Route f.productKind authSup
    | .householdOrCharityGasCoalSolidLitE isCharity =>
        match f.productKind, isCharity with
        | .naturalGasArt355_3_f, some true => ⟨.exemptDirect, .directWithAnnex23Notification, []⟩
        | .coalCokeSolidFuelArt355_3_h, some true => ⟨.exemptDirect, .directWithEndUserAuth, []⟩
        | .naturalGasArt355_3_f, some false | .coalCokeSolidFuelArt355_3_h, some false =>
            ⟨.exemptDirect, .directExemption, []⟩
        | .naturalGasArt355_3_f, none | .coalCokeSolidFuelArt355_3_h, none =>
            ⟨.exemptChannelNeedsEvidence, .channelNeedsEvidence, []⟩
        | _, _ => ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
    | .aircraftVesselMfgDevTestMaintLitF roundTrip suppliedPt103 =>
        if !isArt399MotorFuel f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else match roundTrip with
        | some true => ⟨.notExemptRoundTripToMaintenanceCentrePt103_8, .notApplicable, []⟩
        | some false => pt103Route suppliedPt103
        | none => ⟨.needsEvidence, .notApplicable, []⟩
    | .waterwayOrPortDredgingLitG suppliedPt103 =>
        if isArt399MotorFuel f.productKind then pt103Route suppliedPt103
        else ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
    | .furnaceChemicalReductionAdditiveLitH authSup =>
        if isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else pt94Route f.productKind authSup
    | .standardVehicleTankOrSpecialContainerLitI entering inStdTank =>
        if !isArt399TankFuel f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else if entering = some false ∨ inStdTank = some false then
          ⟨.notExemptNotEnteringInStandardTank, .notApplicable, []⟩
        else if entering = some true ∧ inStdTank = some true then
          ⟨.exemptDirect, .directExemption, []⟩
        else
          ⟨.needsEvidence, .notApplicable, []⟩
    | .stateOrMobilizationReserveHumanitarianAidLitJ freeAid =>
        if isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else match freeAid with
        | some true => ⟨.exemptDirect, .directExemption, []⟩
        | some false => ⟨.notExemptNotFreeHumanitarianReserve, .notApplicable, []⟩
        | none => ⟨.needsEvidence, .notApplicable, []⟩
    | .hospitalSchoolSocialCareWorshipHeatingLitK isHeating fromWh =>
        if isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else if isHeating = some false then
          ⟨.notExemptNotHeatingFuel, .notApplicable, []⟩
        else if isHeating = none then
          ⟨.needsEvidence, .notApplicable, []⟩
        else if f.productKind = .naturalGasArt355_3_f then
          ⟨.exemptDirect, .directWithAnnex23Notification, []⟩
        else match fromWh with
        | some true => ⟨.exemptDirect, .directWithEndUserAuth, []⟩
        | some false => ⟨.exemptIndirectRefund, .indirectRefund, []⟩
        | none => ⟨.exemptChannelNeedsEvidence, .channelNeedsEvidence, []⟩
    | .biomassOriginEnergyProductLitL ncGroup retailer =>
        if isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else if ncGroup = .syntheticOrNonBiomass then
          ⟨.notExemptSyntheticOrNonBiomass, .notApplicable, []⟩
        else match f.productKind with
        | .biofuelBiomassEnergyProduct true (some false) =>
            ⟨.notExemptBioethanolNotDenaturedPt78, .notApplicable, []⟩
        | .biofuelBiomassEnergyProduct true none =>
            ⟨.needsEvidence, .notApplicable, []⟩
        | .biofuelBiomassEnergyProduct _ _ =>
            match retailer with
            | some true => ⟨.exemptDirect, .directWithOwnDeclarationPt113_15, []⟩
            | some false => ⟨.exemptDirect, .directWithAnnex23Notification, []⟩
            | none => ⟨.exemptChannelNeedsEvidence, .channelNeedsEvidence, []⟩
        | _ =>
            ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
    | .renewableElectricityLitM directToFinal isHousehold =>
        if !isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else if directToFinal = some false then
          ⟨.notExemptNotDirectlySuppliedToFinalConsumerPt114, .notApplicable, []⟩
        else if directToFinal = none then
          ⟨.needsEvidence, .notApplicable, []⟩
        else match isHousehold with
        | some true => ⟨.exemptDirect, .directNoNotificationHouseholdPt114, []⟩
        | some false => ⟨.exemptDirect, .directWithAnnex23Notification, []⟩
        | none => ⟨.exemptChannelNeedsEvidence, .channelNeedsEvidence, []⟩
    | .offGridOrSmallElectricityLitN src =>
        if !isArt399Electricity f.productKind then
          ⟨.notExemptProductCategoryMismatch, .notApplicable, []⟩
        else match src with
        | .electricAccumulators | .mobileGeneratorSets | .vehicleElectricalInstallations
        | .stationaryDcSources | .offGridTerritorialSeaInstallations =>
            ⟨.exemptDirect, .directExemption, []⟩
        | .installedActivePowerKw kw =>
            if kw < 0 then ⟨.invalidNegativePower, .notApplicable, []⟩
            else if kw < 250 then ⟨.exemptDirect, .directExemption, []⟩
            else ⟨.notExemptInstalledPowerAtLeast250Kw, .notApplicable, []⟩
    | .otherNonQualifyingUse =>
        ⟨.notExemptNonQualifyingUse, .notApplicable, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence || res.status == .exemptChannelNeedsEvidence then
        let prodMissing : List FactKey :=
          match f.productKind, f.claim with
          | .biofuelBiomassEnergyProduct true den, .biomassOriginEnergyProductLitL _ _ =>
              missingIfNone (.inputFact "f_product_kind_biofuel_biomass_energy_product_bioethanol_denatured_pt78" []) den
          | _, _ => []
        let claimMissing : List FactKey :=
          match f.claim with
          | .aviationFuelLitA isPriv sup =>
              missingIfNone (.inputFact "f_claim_aviation_fuel_lit_a_is_private_pleasure_flying" []) isPriv ++
              missingIfNone (.inputFact "f_claim_aviation_fuel_lit_a_supplied_via_pt92_route" []) sup
          | .navigationFuelLitB isPriv inW marked sup =>
              missingIfNone (.inputFact "f_claim_navigation_fuel_lit_b_is_private_pleasure_craft" []) isPriv ++
              missingIfNone (.inputFact "f_claim_navigation_fuel_lit_b_in_community_or_inland_waters_or_fishing" []) inW ++
              (if f.productKind == .motorFuelDiesel then
                missingIfNone (.inputFact "f_claim_navigation_fuel_lit_b_diesel_marked_and_colored_art428" []) marked
              else []) ++
              missingIfNone (.inputFact "f_claim_navigation_fuel_lit_b_supplied_via_pt93_route" []) sup
          | .electricityGenerationOrMaintenanceLitC authSup =>
              missingIfNone (.inputFact "f_claim_electricity_generation_or_maintenance_lit_c_from_anre_or_authorized_supplier" []) authSup
          | .combinedHeatAndPowerChpLitD authSup =>
              missingIfNone (.inputFact "f_claim_combined_heat_and_power_chp_lit_d_from_anre_or_authorized_supplier" []) authSup
          | .householdOrCharityGasCoalSolidLitE isCh =>
              missingIfNone (.inputFact "f_claim_household_or_charity_gas_coal_solid_lit_e_is_charitable_organization" []) isCh
          | .aircraftVesselMfgDevTestMaintLitF rt sup =>
              missingIfNone (.inputFact "f_claim_aircraft_vessel_mfg_dev_test_maint_lit_f_round_trip_to_maintenance_centre" []) rt ++
              missingIfNone (.inputFact "f_claim_aircraft_vessel_mfg_dev_test_maint_lit_f_supplied_via_pt103_route" []) sup
          | .waterwayOrPortDredgingLitG sup =>
              missingIfNone (.inputFact "f_claim_waterway_or_port_dredging_lit_g_supplied_via_pt103_route" []) sup
          | .furnaceChemicalReductionAdditiveLitH authSup =>
              missingIfNone (.inputFact "f_claim_furnace_chemical_reduction_additive_lit_h_from_anre_or_authorized_supplier" []) authSup
          | .standardVehicleTankOrSpecialContainerLitI ent std =>
              missingIfNone (.inputFact "f_claim_standard_vehicle_tank_or_special_container_lit_i_entering_ro_from_ms_or_third_country" []) ent ++
              missingIfNone (.inputFact "f_claim_standard_vehicle_tank_or_special_container_lit_i_in_standard_manufacturer_tank_or_special_container" []) std
          | .stateOrMobilizationReserveHumanitarianAidLitJ free =>
              missingIfNone (.inputFact "f_claim_state_or_mobilization_reserve_humanitarian_aid_lit_j_granted_free_for_humanitarian_aid" []) free
          | .hospitalSchoolSocialCareWorshipHeatingLitK heat wh =>
              missingIfNone (.inputFact "f_claim_hospital_school_social_care_worship_heating_lit_k_used_as_heating_fuel" []) heat ++
              (if f.productKind == .naturalGasArt355_3_f then []
               else missingIfNone (.inputFact "f_claim_hospital_school_social_care_worship_heating_lit_k_supplied_from_fiscal_warehouse" []) wh)
          | .biomassOriginEnergyProductLitL _ ret =>
              missingIfNone (.inputFact "f_claim_biomass_origin_energy_product_lit_l_is_art435_4_registered_retailer" []) ret
          | .renewableElectricityLitM dir hh =>
              missingIfNone (.inputFact "f_claim_renewable_electricity_lit_m_supplied_directly_to_final_consumer" []) dir ++
              missingIfNone (.inputFact "f_claim_renewable_electricity_lit_m_is_household_producer_consumer" []) hh
          | _ => []
        prodMissing ++ claimMissing
      else [] }

/-! ## 8. Art. 400(1)–(5), (7) & HG 1/2016 pts. 119–123 — Excise Refunds & Remissions -/

inductive Art400ReliefRequest where
  | refund
  | remission
deriving DecidableEq, Repr

/-- Fiscal marks on the goods. Pts. 120(4)(c), 121(4), 122(4) and 123(4) require customs-endorsed
    minutes of their removal. -/
inductive Art400FiscalMarks where
  | unmarked
  | markedRemovalMinutesEndorsed
  | markedRemovalMinutesMissing
deriving DecidableEq, Repr

inductive Art400WithdrawnGoodsProcedure where
  | recyclingOrReconditioning
  | destruction
deriving DecidableEq, Repr

inductive Art400PriorCustomsNotice where
  | noPriorWrittenNotice
  | writtenNotice (workingDaysBefore : Nat)
deriving DecidableEq, Repr

inductive Art400Scenario where
  | energyProductReturnedForRecyclingArt400_1
      (contaminatedMixedUnsuitableOrDegraded : Option Bool)
      (returnedToRoFiscalWarehouse : Option Bool)
  | alcoholOrTobaccoWithdrawnUnfitArt400_2
      (unfitForConsumptionOrNonCompliantMarketing : Option Bool)
      (withdrawnGoodsProcedure : Option Art400WithdrawnGoodsProcedure)
      (fiscalMarks : Option Art400FiscalMarks)
  | exportOfDutyPaidProductsArt400_3
      (paidInRomania : Option Bool)
      (euExitProofCertified : Option Bool)
      (fiscalMarks : Option Art400FiscalMarks)
  | intraEuDeliveryOfDutyPaidProductsArt400_3
      (paidInRomania : Option Bool)
      (accompaniedByArt416Document : Option Bool)
      (excisePaidInDestinationMsProof : Option Bool)
      (fiscalMarks : Option Art400FiscalMarks)
  | warehouseReintroductionOtherCaseArt400_4
      (reintroducedIntoRoFiscalWarehouse : Option Bool)
      (fiscalMarks : Option Art400FiscalMarks)
deriving DecidableEq, Repr

structure Art400RefundFacts where
  reliefRequest : Art400ReliefRequest
  scenario : Art400Scenario
  operatorRequestedRelief : Option Bool
  withinCpfPrescriptionTermArt400_6 : Option Bool
  claimedExciseLei : Rat
  actuallyPaidToStateBudgetLei : Rat
  priorCustomsNotice : Option Art400PriorCustomsNotice
  remissionRequestWorkingDaysBeforePaymentDeadline : Option Nat
deriving DecidableEq, Repr

inductive Art400Status where
  | eligibleRefundFullClaim
  | eligibleRefundCappedAtActuallyPaidArt400_5
  | eligibleRemissionArt400_7
  | remissionNotAvailableOnlyForArt400_2And4
  | remissionNotAvailableExciseAlreadyPaid
  | remissionRequestTooLateBeforePaymentDeadline
  | barredByCpfPrescriptionArt400_6
  | ineligibleNoOperatorRequest
  | ineligibleNothingPaidToStateBudget
  | ineligibleStatutoryConditionNotMet
  | ineligibleMissingExitOrDestinationProof
  | missingStampRemovalMinutes
  | missingPriorWrittenCustomsNotice
  | insufficientPriorCustomsNoticeDays
  | invalidClaimOrPaidAmount
  | needsEvidence
deriving DecidableEq, Repr

structure Art400RefundResult where
  status : Art400Status
  approvedMaxExciseLei : Option Rat
  excessOverPaidCappedLei : Option Rat
  requiredPriorCustomsNoticeWorkingDays : Option Nat
  stampRemovalMinutesRequired : Option Bool
  customsViewpointDeadlineWorkingDays : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

def allowsRemissionArt400_7 : Art400Scenario → Bool
  | .alcoholOrTobaccoWithdrawnUnfitArt400_2 _ _ _ => true
  | .warehouseReintroductionOtherCaseArt400_4 _ _ => true
  | _ => false

def marksNeedRemovalMinutes : Option Art400FiscalMarks → Option Bool
  | none => none
  | some .unmarked => some false
  | some _ => some true

/-- Whether customs-endorsed minutes of stamp removal are required. Goods withdrawn for destruction
    are covered by the certified destruction document instead (pt. 120(4)(b)). -/
def stampRemovalMinutesRequiredArt400 : Art400Scenario → Option Bool
  | .energyProductReturnedForRecyclingArt400_1 _ _ => some false
  | .alcoholOrTobaccoWithdrawnUnfitArt400_2 _ (some .destruction) _ => some false
  | .alcoholOrTobaccoWithdrawnUnfitArt400_2 _ (some .recyclingOrReconditioning) marks =>
      marksNeedRemovalMinutes marks
  | .alcoholOrTobaccoWithdrawnUnfitArt400_2 _ none marks =>
      if marks = some .unmarked then some false else none
  | .exportOfDutyPaidProductsArt400_3 _ _ marks => marksNeedRemovalMinutes marks
  | .intraEuDeliveryOfDutyPaidProductsArt400_3 _ _ _ marks => marksNeedRemovalMinutes marks
  | .warehouseReintroductionOtherCaseArt400_4 _ marks => marksNeedRemovalMinutes marks

/-- Required prior written customs notice in working days per HG 1/2016 pts. 119(2), 120(2), 121(2), 122(2), 123(2).
    For unmarked exports (pt. 121(2)), prior written notice is required without a fixed working-day minimum (`some 0`). -/
def requiredNoticeDaysArt400 : Art400Scenario → Option Nat
  | .energyProductReturnedForRecyclingArt400_1 _ _ => some 2
  | .alcoholOrTobaccoWithdrawnUnfitArt400_2 _ _ _ => some 7
  | .exportOfDutyPaidProductsArt400_3 _ _ marks =>
      marks.map fun m => if m = .unmarked then 0 else 7
  | .intraEuDeliveryOfDutyPaidProductsArt400_3 _ _ _ _ => some 2
  | .warehouseReintroductionOtherCaseArt400_4 _ _ => some 2

/-- Outcome of one Art. 400 condition. -/
inductive Art400Check where
  | met
  | pending
  | failed (s : Art400Status)
deriving DecidableEq, Repr

def checkArt400 (failure : Art400Status) : Option Bool → Art400Check
  | some true => .met
  | some false => .failed failure
  | none => .pending

/-- The first failed condition decides. Otherwise any missing fact leaves the claim open. -/
def firstFailureOrPending : List Art400Check → Art400Check
  | [] => .met
  | .failed s :: _ => .failed s
  | .met :: rest => firstFailureOrPending rest
  | .pending :: rest =>
      match firstFailureOrPending rest with
      | .failed s => .failed s
      | _ => .pending

def checkStampRemoval (s : Art400Scenario) (marks : Option Art400FiscalMarks) : Art400Check :=
  match stampRemovalMinutesRequiredArt400 s, marks with
  | some false, _ => .met
  | some true, some .markedRemovalMinutesEndorsed => .met
  | some true, some .markedRemovalMinutesMissing => .failed .missingStampRemovalMinutes
  | _, _ => .pending

def scenarioChecksArt400 (s : Art400Scenario) : List Art400Check :=
  match s with
  | .energyProductReturnedForRecyclingArt400_1 degraded returnedWh =>
      [checkArt400 .ineligibleStatutoryConditionNotMet degraded,
       checkArt400 .ineligibleStatutoryConditionNotMet returnedWh]
  | .alcoholOrTobaccoWithdrawnUnfitArt400_2 unfit _ marks =>
      [checkArt400 .ineligibleStatutoryConditionNotMet unfit, checkStampRemoval s marks]
  | .exportOfDutyPaidProductsArt400_3 paidRo exitProof marks =>
      [checkArt400 .ineligibleStatutoryConditionNotMet paidRo,
       checkArt400 .ineligibleMissingExitOrDestinationProof exitProof, checkStampRemoval s marks]
  | .intraEuDeliveryOfDutyPaidProductsArt400_3 paidRo has416 destPaid marks =>
      [checkArt400 .ineligibleStatutoryConditionNotMet paidRo,
       checkArt400 .ineligibleMissingExitOrDestinationProof has416,
       checkArt400 .ineligibleMissingExitOrDestinationProof destPaid, checkStampRemoval s marks]
  | .warehouseReintroductionOtherCaseArt400_4 reintro marks =>
      [checkArt400 .ineligibleStatutoryConditionNotMet reintro, checkStampRemoval s marks]

def checkPriorNoticeArt400 (required : Option Nat) : Option Art400PriorCustomsNotice → Art400Check
  | none => .pending
  | some .noPriorWrittenNotice => .failed .missingPriorWrittenCustomsNotice
  | some (.writtenNotice days) =>
      match required with
      | none => .pending
      | some minimum => if days < minimum then .failed .insufficientPriorCustomsNoticeDays else .met

/-- Art. 400(6) limits refund claims only. A remission request under Art. 400(2) is filed at least
    10 working days before the excise payment deadline (pt. 120(6^1)). Under Art. 400(4) the decision
    comes before that deadline (pt. 123(8^1)), so the request cannot be filed on or after it. -/
def checkClaimTimingArt400 (f : Art400RefundFacts) : Art400Check :=
  match f.reliefRequest with
  | .refund => checkArt400 .barredByCpfPrescriptionArt400_6 f.withinCpfPrescriptionTermArt400_6
  | .remission =>
      let minimum := match f.scenario with
        | .alcoholOrTobaccoWithdrawnUnfitArt400_2 _ _ _ => 10
        | _ => 1
      match f.remissionRequestWorkingDaysBeforePaymentDeadline with
      | none => .pending
      | some days => if days < minimum then .failed .remissionRequestTooLateBeforePaymentDeadline else .met

/-- Public evaluator for Fiscal Code Art. 400(1)–(5), (7) and HG 1/2016 Title VIII pts. 119–123.
    Restricts Art. 400(7) remission to unpaid excise under Art. 400(2) and (4), caps every refund at
    the amount actually paid to the state budget under Art. 400(5), and enforces the stamp-removal
    minutes, the customs prior-notice lead times, the Art. 400(6) refund prescription and the
    remission filing deadline. -/
def evalArt400ExciseRefundOrRemission (f : Art400RefundFacts) : Art400RefundResult :=
  let notice := requiredNoticeDaysArt400 f.scenario
  let minutes := stampRemovalMinutesRequiredArt400 f.scenario
  let claimed := f.claimedExciseLei
  let paid := f.actuallyPaidToStateBudgetLei
  let without (s : Art400Status) : Art400RefundResult := ⟨s, none, none, notice, minutes, none, []⟩
  let res : Art400RefundResult :=
    if claimed ≤ 0 ∨ paid < 0 then without .invalidClaimOrPaidAmount
    else if f.reliefRequest = .remission ∧ allowsRemissionArt400_7 f.scenario = false then
      without .remissionNotAvailableOnlyForArt400_2And4
    else if f.reliefRequest = .remission ∧ 0 < paid then
      without .remissionNotAvailableExciseAlreadyPaid
    else if f.reliefRequest = .refund ∧ paid = 0 then
      without .ineligibleNothingPaidToStateBudget
    else
      match firstFailureOrPending
          (checkClaimTimingArt400 f ::
           checkArt400 .ineligibleNoOperatorRequest f.operatorRequestedRelief ::
           scenarioChecksArt400 f.scenario ++ [checkPriorNoticeArt400 notice f.priorCustomsNotice]) with
      | .failed s => without s
      | .pending => without .needsEvidence
      | .met =>
          match f.reliefRequest with
          | .remission =>
              ⟨.eligibleRemissionArt400_7, some claimed, none, notice, minutes, some 5, []⟩
          | .refund =>
              if claimed ≤ paid then
                ⟨.eligibleRefundFullClaim, some claimed, some 0, notice, minutes, some 5, []⟩
              else
                ⟨.eligibleRefundCappedAtActuallyPaidArt400_5, some paid, some (claimed - paid),
                 notice, minutes, some 5, []⟩
  { res with
    missingFacts :=
      if res.status == .needsEvidence then
        let scenarioMissing : List FactKey :=
          match f.scenario with
          | .energyProductReturnedForRecyclingArt400_1 deg ret =>
              missingIfNone (.inputFact "f_scenario_energy_product_returned_for_recycling_art400_1_contaminated_mixed_unsuitable_or_degraded" []) deg ++
              missingIfNone (.inputFact "f_scenario_energy_product_returned_for_recycling_art400_1_returned_to_ro_fiscal_warehouse" []) ret
          | .alcoholOrTobaccoWithdrawnUnfitArt400_2 unfit proc marks =>
              missingIfNone (.inputFact "f_scenario_alcohol_or_tobacco_withdrawn_unfit_art400_2_unfit_for_consumption_or_non_compliant_marketing" []) unfit ++
              (if marks == some .unmarked then []
               else missingIfNone (.inputFact "f_scenario_alcohol_or_tobacco_withdrawn_unfit_art400_2_withdrawn_goods_procedure" []) proc) ++
              (if proc == some .destruction then []
               else missingIfNone (.inputFact "f_scenario_alcohol_or_tobacco_withdrawn_unfit_art400_2_fiscal_marks" []) marks)
          | .exportOfDutyPaidProductsArt400_3 paidRo exitP marks =>
              missingIfNone (.inputFact "f_scenario_export_of_duty_paid_products_art400_3_paid_in_romania" []) paidRo ++
              missingIfNone (.inputFact "f_scenario_export_of_duty_paid_products_art400_3_eu_exit_proof_certified" []) exitP ++
              missingIfNone (.inputFact "f_scenario_export_of_duty_paid_products_art400_3_fiscal_marks" []) marks
          | .intraEuDeliveryOfDutyPaidProductsArt400_3 paidRo h416 destP marks =>
              missingIfNone (.inputFact "f_scenario_intra_eu_delivery_of_duty_paid_products_art400_3_paid_in_romania" []) paidRo ++
              missingIfNone (.inputFact "f_scenario_intra_eu_delivery_of_duty_paid_products_art400_3_accompanied_by_art416_document" []) h416 ++
              missingIfNone (.inputFact "f_scenario_intra_eu_delivery_of_duty_paid_products_art400_3_excise_paid_in_destination_ms_proof" []) destP ++
              missingIfNone (.inputFact "f_scenario_intra_eu_delivery_of_duty_paid_products_art400_3_fiscal_marks" []) marks
          | .warehouseReintroductionOtherCaseArt400_4 reintro marks =>
              missingIfNone (.inputFact "f_scenario_warehouse_reintroduction_other_case_art400_4_reintroduced_into_ro_fiscal_warehouse" []) reintro ++
              missingIfNone (.inputFact "f_scenario_warehouse_reintroduction_other_case_art400_4_fiscal_marks" []) marks
        scenarioMissing ++
        missingIfNone (.inputFact "f_operator_requested_relief" []) f.operatorRequestedRelief ++
        (if f.reliefRequest == .remission then []
         else missingIfNone (.inputFact "f_within_cpf_prescription_term_art400_6" []) f.withinCpfPrescriptionTermArt400_6) ++
        missingIfNone (.inputFact "f_prior_customs_notice" []) f.priorCustomsNotice ++
        (if f.reliefRequest == .remission then
          missingIfNone (.inputFact "f_remission_request_working_days_before_payment_deadline" []) f.remissionRequestWorkingDaysBeforePaymentDeadline
        else [])
      else [] }

/-! ## Kernel-Verified Invariants & Statutory Theorems -/

/-- Art. 394(1)(2)(d) boundary: electricity costing exactly 50% of product cost is NOT excluded (>50% strictly required). -/
theorem art394_electricity_exact_50pct_not_excluded (c : Rat)
    (h1 : ¬(c < 0)) (h2 : ¬(2 * c ≤ 0)) (h3 : ¬(c > 2 * c)) :
    (evalArt394EnergyException
      ⟨.electricity, .electricityOver50PctProductCost c (2 * c), some false, none, some false⟩).status =
      .electricityCostNotOver50Pct := by
  have hnotstrict : ¬(2 * c < 2 * c) := fun h => Rat.lt_irrefl h
  simp [evalArt394EnergyException, isArt394Electricity, h1, h2, h3, hnotstrict]

/-- Art. 340(4): a use-based Art. 394(1)(2) exclusion is certified only when diversion is ruled out. -/
theorem art394_use_exclusion_requires_no_diversion (f : Art394ExceptionFacts)
    (huse : f.useClaim ≠ .cn4401_4402OrDownstreamHeat)
    (hex : (evalArt394EnergyException f).status = .excludedFromExciseRegime) :
    f.divertedFromDeclaredPurpose = some false := by
  obtain ⟨p, u, d, b, o⟩ := f
  cases d with
  | none => cases u <;> simp_all [evalArt394EnergyException] <;> (repeat' split at hex) <;> simp_all
  | some v => cases v with
    | false => rfl
    | true => cases u <;> simp_all [evalArt394EnergyException]

/-- Art. 396 + Art. 337 invariant: third territories under Art. 337(1)-(2) (e.g. Canary Islands / Heligoland)
    qualify for air/sea duty-free exemption, while Art. 337(3) deemed-EU routes (e.g. Monaco) are rejected. -/
theorem art396_third_territory_vs_deemed_eu :
    (evalArt396TravellerDutyFreeExemption
      ⟨some true, .airportOrPortDutyFreeShop, some .air, some .thirdTerritoryArt337_1_or_2,
       some true, some true, none⟩).status = .exemptSubjectToExternalProcedureArt396_5 ∧
    (evalArt396TravellerDutyFreeExemption
      ⟨some true, .airportOrPortDutyFreeShop, some .air, some .deemedEuMemberStateRouteArt337_3,
       some true, some true, none⟩).status = .notExemptEuOrDeemedEuDestination := by
  decide +kernel

/-- Art. 397(3) prohibition invariant: denaturation outside an authorized production warehouse is ALWAYS prohibited. -/
theorem art397_3_outside_denaturation_always_prohibited :
    evalArt397AlcoholOperationsAndMovement (.denaturationOperation (some false)) =
      ⟨.prohibitedOutsideWarehouseDenaturationArt397_3, .notApplicable, []⟩ := by
  rfl

/-- Art. 398 + HG 1/2016 pt. 91(2) cap invariant: a batch is exempt only for what is left of the
    200,000 ceiling, and every cigarette of the batch is either exempt or excess. -/
theorem art398_semester_cap_split (prior batch : Nat) (doc : Art398AccompanyingDoc) :
    ∃ exempt excess,
      (semesterCapResultPt91_2 prior batch doc).exemptCigarettesCount = some exempt ∧
      (semesterCapResultPt91_2 prior batch doc).excessTaxableCigarettesCount = some excess ∧
      exempt + excess = batch ∧ exempt ≤ cigarettesSemesterCapPt91_2 - prior := by
  unfold semesterCapResultPt91_2
  split
  · exact ⟨0, batch, rfl, rfl, by omega, by omega⟩
  · split
    · exact ⟨batch, 0, rfl, rfl, by omega, by omega⟩
    · exact ⟨_, _, rfl, rfl, by omega, by omega⟩

/-- Earlier exemptions above the ceiling are never certified as within it. -/
theorem art398_prior_overuse_never_within_cap (f : Art398TobaccoFacts) (prior : Nat)
    (hprior : f.priorSemesterExemptCigarettes = some prior)
    (hover : cigarettesSemesterCapPt91_2 < prior) :
    (evalArt398TobaccoTestingExemption f).status ≠ .exemptCigarettesWithin200kSemesterCap := by
  simp only [evalArt398TobaccoTestingExemption, semesterCapResultPt91_2, hprior]
  (repeat' split) <;> simp_all <;> omega

/-- Art. 400(7) remission scope invariant: remission is NEVER granted for Art. 400(1) or Art. 400(3) scenarios. -/
theorem art400_7_remission_blocked_for_art400_1_and_3
    (f : Art400RefundFacts)
    (hrem : f.reliefRequest = .remission)
    (hnot : allowsRemissionArt400_7 f.scenario = false)
    (hvalid : ¬(f.claimedExciseLei ≤ 0 ∨ f.actuallyPaidToStateBudgetLei < 0)) :
    (evalArt400ExciseRefundOrRemission f).status = .remissionNotAvailableOnlyForArt400_2And4 := by
  simp [evalArt400ExciseRefundOrRemission, hrem, hnot, hvalid]

/-- Art. 400(7): no amount is remitted once any of the excise has been paid. -/
theorem art400_7_remission_never_on_paid_excise (f : Art400RefundFacts)
    (hrem : f.reliefRequest = .remission) (hpaid : 0 < f.actuallyPaidToStateBudgetLei) :
    (evalArt400ExciseRefundOrRemission f).approvedMaxExciseLei = none := by
  simp only [evalArt400ExciseRefundOrRemission, hrem]
  (repeat' split) <;> simp_all

/-- Art. 400(5) refund cap invariant: a refund NEVER approves more than actually paid. -/
theorem art400_5_refund_never_exceeds_paid (f : Art400RefundFacts)
    (href : f.reliefRequest = .refund) (val : Rat)
    (hval : (evalArt400ExciseRefundOrRemission f).approvedMaxExciseLei = some val) :
    val ≤ f.actuallyPaidToStateBudgetLei := by
  simp only [evalArt400ExciseRefundOrRemission, href] at hval
  (repeat' split at hval) <;> simp_all
  all_goals first
    | (subst hval; assumption)
    | (subst hval; exact Rat.le_refl)

/-- Kernel-verified concrete examples covering all 6 articles (Arts. 394, 396, 397, 398, 399, 400). -/
theorem art394_400_examples :
    -- 1. Art. 394(1)(1): downstream heat from NC 4401 wood -> excluded, no Art. 355(2) control
    evalArt394EnergyException
      ⟨.downstreamHeatFromCn4401_4402, .cn4401_4402OrDownstreamHeat, some false, none, none⟩ =
      ⟨.excludedFromExciseRegime, .notSubjectToArt355_2, .noPt72NotificationRequired, none, none, []⟩ ∧
    -- 2. Art. 394(1)(2)(d) + pt. 72: electricity 600 / 1000 (>50%) -> excluded + Annex 23 (5 days, 1 yr)
    evalArt394EnergyException
      ⟨.electricity, .electricityOver50PctProductCost 600 1000, some false, none, some false⟩ =
      ⟨.excludedFromExciseRegime, .notSubjectToArt355_2, .annex23NotifyAndSendCopyToSupplierPt72, some 5, some 1, []⟩ ∧
    -- 3. Art. 394(2): Art. 355(2) energy product in dual use -> excluded AND Section 9+16 control applies
    (evalArt394EnergyException
      ⟨.energyProductListedInArt355_2, .dualUseHeatingPlusNonFuelOrChemElecMet, some false, none, none⟩).art355_2ControlRegime =
      .section9And16ApplyArt355_2 ∧
    -- 4. Art. 394(3)(c) + Art. 394(4): outside-site mixing of specific-use exempt mixture waives prior component payment
    evalArt394EnergyNonProduction
      (.outsideSiteMixingArt394_3_c (some true) (some true) (some false) 0 500) =
      ⟨.notProductionSpecificUseWaiverArt394_4, some true, some 0, []⟩ ∧
    -- 5. Art. 396(2)+(4): onboard aircraft supply to third country (no personal luggage needed) -> exempt (external Art. 396(5))
    evalArt396TravellerDutyFreeExemption
      ⟨some true, .onboardAircraftOrShipDuringJourney, some .air, some .thirdCountryOutsideEu, some true, none, none⟩ =
      ⟨.exemptSubjectToExternalProcedureArt396_5, .art396_2OnboardAircraftOrShip,
       .externalDutyFreeProcedureRequiredNoActiveHg1_2016Point, []⟩ ∧
    -- 6. Art. 397(1)(g): chocolate with 8.5 L/100 kg pure alcohol -> exempt indirect; non-chocolate with 6 L/100 kg -> not exempt
    (evalArt397AlcoholExemption
      ⟨some true, some false, none, some .fiscalWarehouse, .foodstuffsLitG (some true) ((85 : Rat) / 10)⟩).status =
      .exemptIndirectRefundChannel ∧
    (evalArt397AlcoholExemption
      ⟨some true, some false, none, none, .foodstuffsLitG (some false) 6⟩).status =
      .notExemptFoodAlcoholExceedsLimit ∧
    -- 6b. Art. 397(1)(j): a 0.15 L food-supplement pack meets the ground, 0.16 L does not. No pt. 82/90 channel exists
    evalArt397AlcoholExemption
      ⟨some true, some false, none, none, .foodSupplementsLitJ (some true) (some true) ((15 : Rat) / 100)⟩ =
      noChannelArt397Result ∧
    (evalArt397AlcoholExemption
      ⟨some true, some false, none, none, .foodSupplementsLitJ (some true) (some true) ((16 : Rat) / 100)⟩).status =
      .notExemptSupplementPackExceeds0_15L ∧
    -- 6c. Pt. 90(1)(c) excludes sanitary alcohol from the refund route
    evalArt397AlcoholExemption
      ⟨some true, some false, some false, some .fiscalWarehouse,
       .nonHumanConsumptionDenaturedLitB (some true) (some true) (some true)⟩ = noChannelArt397Result ∧
    -- 7. Art. 397(5)-(6): completely denatured -> duty-paid movement; unincorporated lit. b -> Section 16 suspension
    evalArt397AlcoholOperationsAndMovement (.movementCompletelyDenaturedArt397_1_a (some true)) =
      ⟨.dutyPaidMovementAndReceiptRegimeArt397_5, .dutyPaidMovementAndReceiptRules, []⟩ ∧
    evalArt397AlcoholOperationsAndMovement (.movementDenaturedArt397_1_b (some true) (some false) (some false)) =
      ⟨.section16DutySuspensionRegimeArt397_6, .section16DutySuspensionRules, []⟩ ∧
    -- 8. Art. 398 + pt. 91(2): 180k prior + 50k batch -> 20k exempt, 30k excess taxable, delivery note required
    evalArt398TobaccoTestingExemption
      ⟨some true, .cigarettes, some .scientificOrProductQualityTestingOnly, some false,
       some .specializedTestingCompany, some true, some 180000, some 50000⟩ =
      ⟨.partiallyOrFullyExceeds200kSemesterCapPt91_2, some 20000, some 30000,
       .deliveryNoteRequiredPt91_4, []⟩ ∧
    -- 9. Art. 399(1)(n): stationary DC source exempt without needing <250 kW; 250 kW generator rejected
    evalArt399EnergyAndElectricityExemption
      ⟨.electricity, .offGridOrSmallElectricityLitN .stationaryDcSources⟩ =
      ⟨.exemptDirect, .directExemption, []⟩ ∧
    evalArt399EnergyAndElectricityExemption
      ⟨.electricity, .offGridOrSmallElectricityLitN (.installedActivePowerKw 250)⟩ =
      ⟨.notExemptInstalledPowerAtLeast250Kw, .notApplicable, []⟩ ∧
    -- 9b. Pts. 94(3) and 107(1): natural gas is notified, not covered by an end-user authorization
    evalArt399EnergyAndElectricityExemption
      ⟨.naturalGasArt355_3_f, .hospitalSchoolSocialCareWorshipHeatingLitK (some true) none⟩ =
      ⟨.exemptDirect, .directWithAnnex23Notification, []⟩ ∧
    evalArt399EnergyAndElectricityExemption
      ⟨.naturalGasArt355_3_f, .combinedHeatAndPowerChpLitD (some true)⟩ =
      ⟨.exemptDirect, .directWithAnnex23Notification, []⟩ ∧
    -- 10. Art. 400(1)+(5): claimed 1200 lei, actually paid 1000 lei, 2 working days notice -> capped at 1000 lei (200 excess)
    evalArt400ExciseRefundOrRemission
      ⟨.refund, .energyProductReturnedForRecyclingArt400_1 (some true) (some true),
       some true, some true, 1200, 1000, some (.writtenNotice 2), none⟩ =
      ⟨.eligibleRefundCappedAtActuallyPaidArt400_5, some 1000, some 200, some 2, some false, some 5, []⟩ ∧
    -- 11. Art. 400(2)+(7): withdrawn unfit alcohol, 7 working days notice, request 10 working days before the deadline -> remission
    evalArt400ExciseRefundOrRemission
      ⟨.remission, .alcoholOrTobaccoWithdrawnUnfitArt400_2 (some true) (some .destruction) none,
       some true, none, 5000, 0, some (.writtenNotice 7), some 10⟩ =
      ⟨.eligibleRemissionArt400_7, some 5000, none, some 7, some false, some 5, []⟩ := by
  decide +kernel

theorem art394_400_missing_facts_checks :
    (evalArt394EnergyException
      ⟨.electricity, .electricityOver50PctProductCost 600 1000, some false, none, none⟩).missingFacts =
      [.inputFact "f_own_import_or_ica" []] ∧
    (evalArt396TravellerDutyFreeExemption
      ⟨some true, .onboardAircraftOrShipDuringJourney, none, some .thirdCountryOutsideEu, some true, none, none⟩).missingFacts =
      [.inputFact "f_transport_mode" []] ∧
    (evalArt398TobaccoTestingExemption
      ⟨none, .otherManufacturedTobacco, some .scientificOrProductQualityTestingOnly, some false, none, none, none, none⟩).missingFacts =
      [.inputFact "f_is_manufactured_tobacco_art354" []] ∧
    (evalArt400ExciseRefundOrRemission
      ⟨.remission, .alcoholOrTobaccoWithdrawnUnfitArt400_2 (some true) (some .destruction) none,
       some true, none, 5000, 0, some (.writtenNotice 7), none⟩).missingFacts =
      [.inputFact "f_remission_request_working_days_before_payment_deadline" []] := by
  decide +kernel

end RoFiscal.Articles.Art394_400
