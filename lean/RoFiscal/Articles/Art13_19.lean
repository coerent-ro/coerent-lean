-- ABOUTME: Implements Fiscal Code Title II Arts. 13, 14, 15, 18, 18^1, and 19 (CIT taxpayers & territorial scope, Art. 15 special nonprofit rules, standalone Art. 18 night-venue/casino 5% floor, Art. 18^1 IMCA 2026 0.5% rate/modified-FY sunset/credits/ANRE >95% exclusion/I&A asset retention, and Art. 19 cumulative YTD result, error correction, inventory methods, fiscal register & IFRS FVOCI recycling).
-- ABOUTME: Pins all 35 active T02 leaves against RoFiscal.Generated.CF.T02.tree with explicit pendingEvidence/notApplicable outcomes, universal Lean proofs, and zero regressions to protected fiscal_code:18^1(2), 18^1(4), 18^1(13) or legacy TitleII_III/CitResidual paths.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Resolve.Resolve
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.ExchangeRates
import RoFiscal.Parameters.Profit

namespace RoFiscal.Articles.Art13_19

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T02.tree`)

All 35 active leaves across Fiscal Code Arts. 13, 14, 15, 18, 18^1, and 19 (Legea 227/2015, 10 Dec 2026 snapshot)
pinned and kernel-verified against `RoFiscal.Generated.CF.T02.tree`.
-/

private def art13_19Cites : List Cite := [
  { art := 1300, para :=  100, textSha := 0xc6ebddd618395e931f11b7dfe807630576fbb98ee6f11098a50be30a1b4d2475 }, -- 13(1)
  { art := 1300, para :=  200, textSha := 0x7433f308c2424ebe0290debb5e4e483dea11866069432d58401f973967abeb63 }, -- 13(2)
  { art := 1400, para :=    0, textSha := 0xa6009f96df0be3d194c660668d014509a23e96c7ad1bf2bc643964b552d4d9a7 }, -- 14
  { art := 1500, para :=  100, textSha := 0x21f1e0dd238efd626e821a981345f161960d9c3d534d23979828b2b75bc6267e }, -- 15(1)
  { art := 1500, para :=  200, textSha := 0x169cd67b2292d532632e45e0334d02b6024b67c3a913c126736aa4fefb6bfd14 }, -- 15(2)
  { art := 1500, para :=  300, textSha := 0x8b31e2bbadbb471bdbf4d533038ee3f39a37a0299f3e1e48bef56d62a8f1abee }, -- 15(3)
  { art := 1500, para :=  400, textSha := 0x133f230b0cdf96c2361a4cd7d61ad8eb2f733964d56314fd377cd09525325788 }, -- 15(4)
  { art := 1500, para :=  500, textSha := 0x32b066e091e29847a4e24eb12eb3e67b2e30e1b7b20f590fbae13a66e76a3917 }, -- 15(5)
  { art := 1800, para :=    0, textSha := 0xfe00b4265afa6672d4a6fd716a51f9da8f760f2592523f1639a0910f866a6052 }, -- 18
  { art := 1801, para :=  100, textSha := 0x435e699766308f4b6309cc663507c933123714184881c9bd24c74c91f879d98c }, -- 18^1(1)
  { art := 1801, para :=  200, textSha := 0xa0eaa4876da3119fe1c1c5571442c10dc7dbbff11a74e3eba4b7f6065aa269b4 }, -- 18^1(2) [protected]
  { art := 1801, para :=  300, textSha := 0x09d999c17263163b4ec98761f04069efeaf9d6b744e3bcec059eb64309375acf }, -- 18^1(3)
  { art := 1801, para :=  400, textSha := 0xd69e2e8fccd26bde2165b46774aec9cbf915059171b8ea4320c5b8d6726af8ce }, -- 18^1(4) [protected]
  { art := 1801, para :=  500, textSha := 0xad709429ce26a0619918c0c53e39bf8c28221785ab7c4c282c2d11be416d896e }, -- 18^1(5)
  { art := 1801, para :=  600, textSha := 0x5795664631e0972784dbbe499d6c23dad139e522aeb07f800421510f0128a8f8 }, -- 18^1(6)
  { art := 1801, para :=  700, textSha := 0x589db1184f949e46cbb5b192a946ae08fb4fff386e83032b6f6edda3b0a6c4c8 }, -- 18^1(7)
  { art := 1801, para :=  800, textSha := 0x9672e3d409b494035ec6450d26773d1fdaa434db9a4c3a36fc3f9de8fd86b0bd }, -- 18^1(8)
  { art := 1801, para :=  900, textSha := 0x5d758bf3c7aa19f041d7a8fe7e9fef4307fc726bc322663506f6082c016770d9 }, -- 18^1(9)
  { art := 1801, para := 1000, textSha := 0xad7a8f5dae9cfd8ccf24970c4ebe2b2b3ec5d51afa3401ac0621b1358fe9950b }, -- 18^1(10)
  { art := 1801, para := 1100, textSha := 0xe3fe9e380ebacfe9ac52fee21d366fcff6fa7d2983d355370636a92ea0d68d5b }, -- 18^1(11)
  { art := 1801, para := 1101, textSha := 0xb94c568a9bbca7b32397ec05f55e9b306fd71cbfc4bc7a44aabbb6ae3966de53 }, -- 18^1(11^1)
  { art := 1801, para := 1200, textSha := 0x298dd89273fff83ff404d134e9b8f3ebf08b8775e9e016f6f2135fbfae8c1708 }, -- 18^1(12)
  { art := 1801, para := 1300, textSha := 0x5e6fad7d8732f0f56aa32015b1a1c539efdc092cebfe3343c3bb5e32c7b9725f }, -- 18^1(13) [protected]
  { art := 1801, para := 1400, textSha := 0x7fcb0b8faa296eb1a09b7ba33a02b55c5cfc91df23e50eddd5b4bd461a5445e4 }, -- 18^1(14)
  { art := 1801, para := 1500, textSha := 0xee0d0f3d5f37d8d11d559ae9dfcc7554d817dc2cf9cfaa6de35fc7af6b5b14e4 }, -- 18^1(15)
  { art := 1801, para := 1600, textSha := 0x5b744f34b7cfedac851fef4ad2bd2871960c44dc3b8c2f70ebb8c97a04faff5b }, -- 18^1(16)
  { art := 1801, para := 1700, textSha := 0xf24a10348147cc147329ad0b2d9842c591c2cbace8b2d96b82d8fb55775e4002 }, -- 18^1(17)
  { art := 1900, para :=  100, textSha := 0x7ab98f8d3d96ea9c681521a195bf4c365e93228d8c07215735cee88123c0911a }, -- 19(1)
  { art := 1900, para :=  200, textSha := 0xc03e225a1ce6cdf36b1084bf373cca095b15312859ccaa300ccdcfc62772534a }, -- 19(2)
  { art := 1900, para :=  300, textSha := 0x960fc8c229ea0211c596c57ee6abc19f38c522fb7bb773814f8b8bcefec05640 }, -- 19(3)
  { art := 1900, para :=  400, textSha := 0x9fef0605d1bf7182f959d587ddcd86a6d0d53cb7ab32e7f2243f3b72d1aeaf08 }, -- 19(4)
  { art := 1900, para :=  500, textSha := 0x9996b7f1f3654fec866d5b0aae7c888dee38bfc2328d389fb1dfb755f7d1bff8 }, -- 19(5)
  { art := 1900, para :=  600, textSha := 0xb72dafcae8025f2c8554369385dfa0de6fe4a730c78545a9cb11ed34a5905f71 }, -- 19(6)
  { art := 1900, para :=  700, textSha := 0x7399f9482187c6593ea87f7fe5f910cace8d9da1c1206dc3016749ea52bb661a }, -- 19(7)
  { art := 1900, para :=  800, textSha := 0x40fd61738ea1ffc891e350b11b2fd6399a71fb8acb8c356c63e90b0a58dfe6af }  -- 19(8)
]

theorem art13_19_cites_count : art13_19Cites.length = 35 := by
  decide +kernel

theorem art13_19_cites_fresh :
    art13_19Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree) = true := by
  decide +kernel

theorem art13_19_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T02.tree
      { art := 1400, para := 0, textSha := 0 } = false := by
  decide +kernel

/-!
## 2. Shared Outcome Types & Helpers
-/

inductive Art13_19BoolStatus where
  | yes
  | partly
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art13_19AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

/-!
## 3. CIT Taxpayers, Statutory Exclusions & Territorial Scope (`Arts. 13(1)-(2), 14`)
-/

inductive Art13EntityKind where
  | romanianLegalPersonOrdinary_13_1_a
  | foreignEntityWithRomanianPermanentEstablishment_13_1_b
  | foreignEntityEffectiveManagementRo_13_1_c
  | foreignEntityArt12LitHIncome_13_1_d
  | europeanLegalEntitySeatInRo_13_1_e
  | thirdStateHybridPermanentEstablishmentEntity_13_1_f
  | reverseHybridTransparentEntity_13_1_g
  | stateTreasuryBnrOrGuaranteeFund_13_2_a_d_g1
  | publicInstitutionOrRomanianAcademy_13_2_bc
  | microEnterpriseTaxpayer_13_2_h
  | legacyFoundation_13_2_i
  | nonHybridTransparentLegalPerson_13_2_j
  | ownersAssociation_13_2_k
  | localCultUnitArt7Pct48_13_2_l
deriving DecidableEq, Repr

inductive Art14TerritorialScope where
  | worldwideProfitArt14_a
  | permanentEstablishmentAttributableOrDesignatedPermanentEstablishmentProfitArt14_b
  | art12LitHIncomeProfitArt14_c
  | chapterIII1HybridOrReverseHybridScope
  | economicActivityOnlyArt13_2_bc
  | commonPropertyOnlyArt13_2_k
  | nonStatutoryCultUseOnlyArt13_2_l
  | reverseHybridUntaxedIncomeArt40_7
  | excludedFromTitleII
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art13_14Status where
  | subjectToCit
  | excludedFromCit
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art13_14ScopeFacts where
  entityKind : Art13EntityKind
  performsEconomicActivityArt13_2_bc : Option Bool
  earnsCommonPropertyExploitationIncomeArt13_2_k : Option Bool
  cultIncomeUsedForStatutoryReligiousOrSocialPurposesArt13_2_l : Option Bool
  worldwideTaxableProfitLei : Option Rat
  permanentEstablishmentOrDesignatedPermanentEstablishmentTaxableProfitLei : Option Rat
  art12LitHTaxableProfitLei : Option Rat
  economicActivityTaxableProfitLei : Option Rat := none
  commonPropertyTaxableProfitLei : Option Rat := none
  nonStatutoryCultUseTaxableProfitLei : Option Rat := none
  reverseHybridOtherwiseUntaxedProfitLei : Option Rat := none
deriving DecidableEq, Repr

structure Art13_14ScopeResult where
  status : Art13_14Status
  isCitTaxpayerArt13 : Art13_19BoolStatus
  territorialScopeArt14 : Art14TerritorialScope
  taxableBaseInScopeLei : Art13_19AmountStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

/-- Evaluates `Art. 13(1)-(2)` taxpayer status & exclusions (including public-institution/Academy
    economic activities, owners' association common-property exploitation, and local cult unit
    Law 489/2006 statutory uses under `(2)(l)`) and `Art. 14(a)-(c)` territorial profit scope
    (worldwide, PE-attributable / designated PE, or Art. 12(h) profit). -/
def evalArt13And14CitTaxpayerAndTerritorialScope (f : Art13_14ScopeFacts) : Art13_14ScopeResult :=
  let mkSubj (sc : Art14TerritorialScope) (baseOpt : Option Rat) : Art13_14ScopeResult :=
    let baseOut : Art13_19AmountStatus :=
      match baseOpt with
      | some b => .determined b
      | none => .pendingEvidence
    { status := .subjectToCit
    , isCitTaxpayerArt13 := .yes
    , territorialScopeArt14 := sc
    , taxableBaseInScopeLei := baseOut }
  let mkExcl : Art13_14ScopeResult :=
    { status := .excludedFromCit
    , isCitTaxpayerArt13 := .no
    , territorialScopeArt14 := .excludedFromTitleII
    , taxableBaseInScopeLei := .notApplicable }
  let mkNeed (k : String) : Art13_14ScopeResult :=
    { status := .needsEvidence
    , isCitTaxpayerArt13 := .pendingEvidence
    , territorialScopeArt14 := .pendingEvidence
    , taxableBaseInScopeLei := .pendingEvidence
    , missingFacts := [.inputFact k []] }
  match f.entityKind with
  | .romanianLegalPersonOrdinary_13_1_a
  | .foreignEntityEffectiveManagementRo_13_1_c
  | .europeanLegalEntitySeatInRo_13_1_e =>
      mkSubj .worldwideProfitArt14_a f.worldwideTaxableProfitLei
  | .foreignEntityWithRomanianPermanentEstablishment_13_1_b =>
      mkSubj .permanentEstablishmentAttributableOrDesignatedPermanentEstablishmentProfitArt14_b f.permanentEstablishmentOrDesignatedPermanentEstablishmentTaxableProfitLei
  | .foreignEntityArt12LitHIncome_13_1_d =>
      mkSubj .art12LitHIncomeProfitArt14_c f.art12LitHTaxableProfitLei
  | .reverseHybridTransparentEntity_13_1_g =>
      mkSubj .reverseHybridUntaxedIncomeArt40_7 f.reverseHybridOtherwiseUntaxedProfitLei
  | .thirdStateHybridPermanentEstablishmentEntity_13_1_f =>
      mkSubj .chapterIII1HybridOrReverseHybridScope f.permanentEstablishmentOrDesignatedPermanentEstablishmentTaxableProfitLei
  | .stateTreasuryBnrOrGuaranteeFund_13_2_a_d_g1
  | .microEnterpriseTaxpayer_13_2_h
  | .legacyFoundation_13_2_i
  | .nonHybridTransparentLegalPerson_13_2_j =>
      mkExcl
  | .publicInstitutionOrRomanianAcademy_13_2_bc =>
      match f.performsEconomicActivityArt13_2_bc with
      | some true => mkSubj .economicActivityOnlyArt13_2_bc f.economicActivityTaxableProfitLei
      | some false => mkExcl
      | none => mkNeed "f_performs_economic_activity_art13_2_bc"
  | .ownersAssociation_13_2_k =>
      match f.earnsCommonPropertyExploitationIncomeArt13_2_k with
      | some true => mkSubj .commonPropertyOnlyArt13_2_k f.commonPropertyTaxableProfitLei
      | some false => mkExcl
      | none => mkNeed "f_earns_common_property_exploitation_income_art13_2_k"
  | .localCultUnitArt7Pct48_13_2_l =>
      match f.cultIncomeUsedForStatutoryReligiousOrSocialPurposesArt13_2_l with
      | some true => mkExcl
      | some false => mkSubj .nonStatutoryCultUseOnlyArt13_2_l f.nonStatutoryCultUseTaxableProfitLei
      | none => mkNeed "f_cult_income_used_for_statutory_religious_or_social_purposes_art13_2_l"

/-!
## 4. Art. 15 Special Nonprofit Rules & Standalone Art. 18 Night-Venue / Casino 5% Floor (`Arts. 15(1)-(5), 18`)
-/

inductive Art15_18CheckKind where
  | specificEntityExemptionArt15_1
  | nonprofitListedRevenueArt15_2
  | nonprofitOtherIncomeCapAndForestAssocArt15_3_4
  | nightVenueOrCasinoFloorArt18
deriving DecidableEq, Repr

inductive Art15_1EntityKind where
  | religiousCultArt15_1_a
  | accreditedOrAuthorizedPrivateEducationArt15_1_b
  | ownersAssociationArt15_1_c
  | romanianRedCrossArt15_1_d
deriving DecidableEq, Repr

inductive Art15_2RevenueCategory where
  | membershipDuesFeesOrContributions_ab
  | statutoryRegFeesOrSportsPenalties_cd
  | donationsSponsorshipOrPatronage_e
  | passiveDividendsInterestFxOrCarLoans_fg
  | entertainmentTaxedOrPublicFunds_hi
  | occasionalFundraisingSocialOrProf_j
  | disposalNonEconomicTangibleAssets_k
  | publicUtilityOrgAdvertisingNonIntermediation_l
  | returnedDonationUsedForPurpose_m
  | insuranceIndemnityNonEconomicAssets_n
  | pitRedirectionOrWasteCollective_op
  | otherEconomicRevenueNotListed
deriving DecidableEq, Repr

inductive Art15_18Status where
  | exemptNonTaxable
  | taxableOrFloorApplied
  | outsideArt18ReferGeneralRegime
  | notListedReviewOtherIncomeCap
  | partiallyExemptArt15_3
  | blockedStateAidNonComplianceArt15_5
  | forestAssocWithoutLegalPersonalityExcludedArt15_4
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art15_18Facts where
  checkKind : Art15_18CheckKind
  -- Art. 15(5) state aid gate
  stateAidCompliantArt15_5 : Option Bool
  -- Art. 15(1)
  art15_1Entity : Option Art15_1EntityKind
  revenueUsedForStatutoryArt15_1Purpose : Option Bool
  -- Art. 15(2)
  art15_2Category : Option Art15_2RevenueCategory
  art15_2ConditionSatisfied : Option Bool
  -- Art. 15(3)-(4)
  isForestPastureOrHayfieldAssociationArt15_4 : Option Bool
  associationHasLegalPersonalityArt15_4 : Option Bool
  totalListedExemptRevenuesArt15_2Lei : Option Rat
  otherEconomicRevenuesLei : Option Rat
  eurToRonExchangeRate : Option Rat
  -- Pct. 3(1)(d)-(f). The cap is determinable even before the separate profit calculation.
  otherTitleIIExclusionsOnExcessLei : Option Rat := none
  allocatedDeductibleExpensesOnExcessLei : Option Rat := none
  netFiscalAdjustmentsOnExcessLei : Option Rat := none
  -- Art. 18 standalone night-venue / casino (including joint-venture contract)
  isNightBarClubDiscoOrCasinoActivityArt18 : Option Bool
  realizedViaJointVentureContractArt18 : Option Bool
  art18ActivityRevenuesLei : Option Rat
  art18ActivityTaxableProfitLei : Option Rat
deriving DecidableEq, Repr

structure Art15_18Result where
  status : Art15_18Status
  revenueExemptUnderArt15 : Art13_19BoolStatus := .notApplicable
  exemptOtherIncomeCapArt15_3Lei : Art13_19AmountStatus := .notApplicable
  exemptOtherIncomeAppliedArt15_3Lei : Art13_19AmountStatus := .notApplicable
  taxableOtherIncomeExcessArt15_3Lei : Art13_19AmountStatus := .notApplicable
  taxableProfitArt15_3Lei : Art13_19AmountStatus := .notApplicable
  art18TaxDueLei : Art13_19AmountStatus := .notApplicable
  art18FivePctFloorBinding : Art13_19BoolStatus := .notApplicable
  jointVentureIncludedArt18 : Art13_19BoolStatus := .notApplicable
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art15Decision (status : Art15_18Status) (eligible : Art13_19BoolStatus)
    (missing : List FactKey := []) : Art15_18Result :=
  { status, revenueExemptUnderArt15 := eligible, missingFacts := missing }

private def art15Exempt (aid : Option Bool) : Art15_18Result :=
  match aid with
  | some false => art15Decision .blockedStateAidNonComplianceArt15_5 .no
  | none => art15Decision .needsEvidence .pendingEvidence [.inputFact "f_state_aid_compliant_art15_5" []]
  | some true => art15Decision .exemptNonTaxable .yes

private def art15Cap (f : Art15_18Facts) : Art15_18Result :=
  match f.totalListedExemptRevenuesArt15_2Lei, f.otherEconomicRevenuesLei, f.eurToRonExchangeRate with
  | some listed, some other, some fx =>
      let cap := RatUtil.minRat (15000 * fx) (listed / 10)
      let applied := RatUtil.minRat cap other
      let excess := other - applied
      let (profit, missingProfit) : Art13_19AmountStatus × List FactKey :=
        if excess == 0 then (.notApplicable, [])
        else match f.otherTitleIIExclusionsOnExcessLei, f.allocatedDeductibleExpensesOnExcessLei,
                   f.netFiscalAdjustmentsOnExcessLei with
        | some exclusions, some costs, some adj =>
            (.determined (RatUtil.clampNonneg (excess - exclusions - costs + adj)), [])
        | _, _, _ =>
            let m : List FactKey :=
              (if f.otherTitleIIExclusionsOnExcessLei.isNone then [.inputFact "f_other_title_ii_exclusions_on_excess_lei" []] else []) ++
              (if f.allocatedDeductibleExpensesOnExcessLei.isNone then [.inputFact "f_allocated_deductible_expenses_on_excess_lei" []] else []) ++
              (if f.netFiscalAdjustmentsOnExcessLei.isNone then [.inputFact "f_net_fiscal_adjustments_on_excess_lei" []] else [])
            (.pendingEvidence, m)
      if listed < 0 || other < 0 || fx ≤ 0 ||
          (excess > 0 && (f.otherTitleIIExclusionsOnExcessLei.any (fun x => x < 0 || x > excess) ||
          f.allocatedDeductibleExpensesOnExcessLei.any (· < 0))) then
        { status := .invalidInput }
      else
        { status := if excess == 0 then .exemptNonTaxable
                    else if applied == 0 then .taxableOrFloorApplied else .partiallyExemptArt15_3
          revenueExemptUnderArt15 := if excess == 0 then .yes else if applied == 0 then .no else .partly
          exemptOtherIncomeCapArt15_3Lei := .determined cap
          exemptOtherIncomeAppliedArt15_3Lei := .determined applied
          taxableOtherIncomeExcessArt15_3Lei := .determined excess
          taxableProfitArt15_3Lei := profit
          missingFacts := missingProfit }
  | _, _, _ =>
      let mCap : List FactKey :=
        (if f.totalListedExemptRevenuesArt15_2Lei.isNone then [.inputFact "f_total_listed_exempt_revenues_art15_2_lei" []] else []) ++
        (if f.otherEconomicRevenuesLei.isNone then [.inputFact "f_other_economic_revenues_lei" []] else []) ++
        (if f.eurToRonExchangeRate.isNone then [.inputFact "f_eur_to_ron_exchange_rate" []] else [])
      art15Decision .needsEvidence .pendingEvidence mCap

/-- Art. 15 conditions apply to the selected source and use. Art. 18 is a separate
    activity-level comparison, including the taxpayer's share under an association contract. -/
def evalArt15SpecialNonprofitRulesAndArt18NightVenues (f : Art15_18Facts) : Art15_18Result :=
  let need (m : List FactKey) := art15Decision .needsEvidence .pendingEvidence m
  let aid := art15Exempt f.stateAidCompliantArt15_5
  match f.checkKind with
  | .nightVenueOrCasinoFloorArt18 =>
      match f.isNightBarClubDiscoOrCasinoActivityArt18 with
      | none =>
          { status := .needsEvidence, art18TaxDueLei := .pendingEvidence
            art18FivePctFloorBinding := .pendingEvidence
            missingFacts := [.inputFact "f_is_night_bar_club_disco_or_casino_activity_art18" []] }
      | some false => { status := .outsideArt18ReferGeneralRegime }
      | some true =>
          match f.art18ActivityRevenuesLei, f.art18ActivityTaxableProfitLei with
          | some rev, some prof =>
              if rev < 0 then { status := .invalidInput }
              else
                let ordCit := RatUtil.clampNonneg prof * 16 / 100
                let floor5 := rev * 5 / 100
                { status := .taxableOrFloorApplied
                  art18TaxDueLei := .determined (RatUtil.maxRat ordCit floor5)
                  art18FivePctFloorBinding := if ordCit < floor5 then .yes else .no
                  jointVentureIncludedArt18 := match f.realizedViaJointVentureContractArt18 with
                    | some true => .yes
                    | some false => .no
                    | none => .pendingEvidence }
          | _, _ =>
              let mArt18 : List FactKey :=
                (if f.art18ActivityRevenuesLei.isNone then [.inputFact "f_art18_activity_revenues_lei" []] else []) ++
                (if f.art18ActivityTaxableProfitLei.isNone then [.inputFact "f_art18_activity_taxable_profit_lei" []] else [])
              { status := .needsEvidence, art18TaxDueLei := .pendingEvidence
                art18FivePctFloorBinding := .pendingEvidence, missingFacts := mArt18 }
  | .specificEntityExemptionArt15_1 =>
      if f.stateAidCompliantArt15_5 == some false then aid
      else match f.art15_1Entity, f.revenueUsedForStatutoryArt15_1Purpose with
      | some _, some true => aid
      | some _, some false => art15Decision .taxableOrFloorApplied .no
      | _, _ =>
          let mSpec : List FactKey :=
            (if f.art15_1Entity.isNone then [.inputFact "f_art15_1_entity" []] else []) ++
            (if f.revenueUsedForStatutoryArt15_1Purpose.isNone then [.inputFact "f_revenue_used_for_statutory_art15_1_purpose" []] else []) ++
            (if f.revenueUsedForStatutoryArt15_1Purpose == some true && f.stateAidCompliantArt15_5.isNone then
              [.inputFact "f_state_aid_compliant_art15_5" []] else [])
          need mSpec
  | .nonprofitListedRevenueArt15_2 | .nonprofitOtherIncomeCapAndForestAssocArt15_3_4 =>
      let listed := f.checkKind == .nonprofitListedRevenueArt15_2
      -- Failure under (2) leaves (3) open. Paragraph (4) extends both tests.
      if listed && (f.art15_2Category == some .otherEconomicRevenueNotListed ||
          f.art15_2ConditionSatisfied == some false) then
        art15Decision .notListedReviewOtherIncomeCap .no
      else if f.isForestPastureOrHayfieldAssociationArt15_4 == some true &&
          f.associationHasLegalPersonalityArt15_4 == some false then
        art15Decision .forestAssocWithoutLegalPersonalityExcludedArt15_4 .no
      else if f.stateAidCompliantArt15_5 == some false then aid
      else if f.isForestPastureOrHayfieldAssociationArt15_4.isNone then
        need [.inputFact "f_is_forest_pasture_or_hayfield_association_art15_4" []]
      else if f.isForestPastureOrHayfieldAssociationArt15_4 == some true &&
          f.associationHasLegalPersonalityArt15_4.isNone then
        need [.inputFact "f_association_has_legal_personality_art15_4" []]
      else if listed then
        if f.art15_2Category.isNone then
          need [.inputFact "f_art15_2_category" []]
        else if f.art15_2ConditionSatisfied.isNone then
          need [.inputFact "f_art15_2_condition_satisfied" []]
        else aid
      else if f.stateAidCompliantArt15_5.isNone then
        need [.inputFact "f_state_aid_compliant_art15_5" []]
      else art15Cap f

/-!
## 5. IMCA 2026 0.5% Rate, Modified-FY Sunset, Credits, Sponsorship/R&D & Fiscal Groups (`Arts. 18^1(1),(3),(5)-(11^1),(16),(17)`)
-/

inductive Art18s1PaymentMode where
  | quarterlySystemArt18s1_1_8_a
  | annualWithAdvancesQ1ToQ3Art18s1_6_8_b
  | annualSettlementQuarterlySystemArt18s1_8_a
  | annualSettlementAfterAdvancesArt18s1_6
  | annualWithoutAdvancesArt18s1_7_8_c
deriving DecidableEq, Repr

inductive Art18s1Status where
  | imcaBindingDue
  | ordinaryCitOrAdvanceExceedsImca
  | outsideImcaTurnoverBelow50MEurOrArt15
  | imcaRepealedAfterSunsetArt18s1_17
  | excludedFromImcaUnderAnreArt18s1_14
  | excludedAsBankOrOilGasTurnoverTaxpayerArt45_21
  | missingGroupCommunicationArt18s1_8
  | advanceComparisonImcaHigher
  | advanceComparisonAdvancesAtLeastImca
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

/-- Member figures communicated under Art. 18^1(8) and Art. 42^5(4)-(4^1).
    Sponsorship is the individually eligible, limited amount, including the registry test. `subjectToArt46s1Or46s2` says
    whether the member owes the bank or the oil and gas turnover tax (Art. 45(21)-(22)); it is asked when the minimum
    tax of the group is due. -/
structure Art18s1Member where
  priorTurnoverLei : Rat
  regulatedAnreReceiptsLei : Rat
  vtLei : Rat
  vsLei : Rat
  iLei : Rat
  aLei : Rat
  eligibleSponsorshipLei : Rat
  rdDeductionExpensesLei : Rat
  annualRdCreditLei : Rat
  subjectToArt46s1Or46s2 : Option Bool := none
deriving DecidableEq, Repr

structure Art18s1ImcaFacts where
  isModifiedFiscalYear : Bool
  fiscalYearStartYear : Nat
  fiscalYearEndYear : Nat
  isArt15ExcludedEntity : Bool
  isFiscalGroup : Bool
  paymentMode : Art18s1PaymentMode
  priorYearTurnoverVtMinusVsLei : Option Rat
  priorFiscalYearClosingEurRate : Option Rat
  regulatedOrLicensedByAnreArt18s1_14 : Option Bool := none
  priorYearAnreEnergyReceiptsLei : Option Rat := none
  allGroupMembersCommunicatedIndividualImcaArt18s1_8 : Option Bool
  members : Option (List Art18s1Member) := none
  ytdVtLei : Option Rat
  ytdVsTotalLei : Option Rat
  ytdILei : Option Rat
  ytdALei : Option Rat
  grossOrdinaryCitBeforeCreditsLei : Option Rat
  comparisonSponsorshipAndPatronageLeiArt18s1_5 : Option Rat
  comparisonSpecialLawDeductionsLeiArt18s1_5 : Option Rat
  cumulativeAdvancesPaidQ1ToQ3LeiArt18s1_6 : Option Rat
  currentQuarterAdvanceLei : Option Rat := none
  priorQuartersTaxDueLei : Option Rat := none
  foreignTaxCreditArt39Lei : Option Rat := none
  reinvestedProfitExemptionArt22Lei : Option Rat := none
  agriculturalExemptionLaw566Lei : Option Rat := none
  oug153ReductionLeiArt18s1_9 : Option Rat
  accountingTurnoverForImcaSponsorshipLei : Option Rat
  imcaSponsorshipOrPatronageAmountLei : Option Rat
  sponsorshipBeneficiaryIsNonProfitOrCult : Option Bool
  beneficiaryInAnafRegistryAtContractDateArt18s1_11 : Option Bool
  eligibleRdProjectExpensesArt20Lei : Option Rat
  annualRdCreditArt20s1Lei : Option Rat := none
  subjectToArt46s1Or46s2 : Option Bool := none
deriving DecidableEq, Repr

structure Art18s1ImcaResult where
  status : Art18s1Status
  appliedImcaRatePct : Option Rat := none
  grossImcaBeforeCreditsLei : Art13_19AmountStatus := .notApplicable
  comparisonTaxOrAdvancesLei : Art13_19AmountStatus := .notApplicable
  imcaSponsorshipCreditLeiArt18s1_10 : Art13_19AmountStatus := .notApplicable
  imcaRdCreditLeiArt18s1_11_1 : Art13_19AmountStatus := .notApplicable
  netTaxDueAfterImcaCreditsLei : Art13_19AmountStatus := .notApplicable
  advanceQuarterTaxDueLei : Art13_19AmountStatus := .notApplicable
  oug153AndArt22BarredAgainstImcaArt18s1_9 : Art13_19BoolStatus := .notApplicable
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def outsideImca (st : Art18s1Status) : Art18s1ImcaResult :=
  { status := st, appliedImcaRatePct := some 0, grossImcaBeforeCreditsLei := .determined 0 }

private def anreExcluded (energy total : Rat) : Bool :=
  decide (energy * 100 > total * 95)

private def imcaFloor (rate vt vs i a : Rat) : Rat :=
  RatUtil.clampNonneg (vt - vs - i - a) * rate / 100

/-- Art. 45(21)-(22): the exemption of the taxpayers of Arts. 46^1 and 46^2 is judged for each member. -/
private def isUnderArt46 (m : Art18s1Member) : Bool :=
  m.subjectToArt46s1Or46s2 == some true

private def memberFloor (rate : Rat) (m : Art18s1Member) : Rat :=
  if isUnderArt46 m || anreExcluded m.regulatedAnreReceiptsLei m.priorTurnoverLei then 0
  else imcaFloor rate m.vtLei m.vsLei m.iLei m.aLei

private def invalidMember (m : Art18s1Member) : Bool :=
  m.regulatedAnreReceiptsLei > m.priorTurnoverLei ||
  [m.priorTurnoverLei, m.regulatedAnreReceiptsLei, m.vtLei, m.vsLei, m.iLei, m.aLei,
    m.eligibleSponsorshipLei, m.rdDeductionExpensesLei, m.annualRdCreditLei].any (· < 0) ||
  (m.rdDeductionExpensesLei > 0 && m.annualRdCreditLei > 0)

/-- The exemption facts of Art. 45(21)-(22) that are still unknown and can lower the minimum tax: the one of the company,
    or the one of each member with a floor above zero. -/
private def unknownExemptions (f : Art18s1ImcaFacts) (members : List Art18s1Member) (rate : Rat) : List FactKey :=
  if f.isFiscalGroup then
    (members.zipIdx.filter fun (m, _) => m.subjectToArt46s1Or46s2.isNone && memberFloor rate m > 0).map
      fun (_, idx) => .inputFact "f_members_subject_to_art46s1_or46s2" [idx]
  else if f.subjectToArt46s1Or46s2.isNone then [.inputFact "f_subject_to_art46s1_or46s2" []]
  else []

/-- HG 1/2016 Titlul II pct. 4^1(2), example 3. A winning advance is this quarter's
    instalment. A winning cumulative minimum is reduced by prior tax due, not scheduled advances, and needs the
    `exemptions` of Art. 45(21)-(22) first. -/
private def compareAdvances (f : Art18s1ImcaFacts) (gross : Rat) (exemptions : List FactKey)
    (base : Art18s1ImcaResult) : Art18s1ImcaResult := Id.run do
  let some payments := f.cumulativeAdvancesPaidQ1ToQ3LeiArt18s1_6
    | return { base with missingFacts := [.inputFact "f_cumulative_advances_paid_q1_to_q3_lei_art18s1_6_lei" []] }
  let binding := decide (payments < gross)
  let period := if binding then f.priorQuartersTaxDueLei else f.currentQuarterAdvanceLei
  if payments < 0 || period.any (fun x => x < 0 || (!binding && x > payments)) then
    return { status := .invalidInput }
  if binding && !exemptions.isEmpty then
    return { base with
      grossImcaBeforeCreditsLei := .pendingEvidence
      comparisonTaxOrAdvancesLei := .determined payments
      missingFacts := exemptions ++ (if period.isNone then [.inputFact "f_prior_quarters_tax_due_lei" []] else []) }
  return { base with
    status := if binding then .advanceComparisonImcaHigher else .advanceComparisonAdvancesAtLeastImca
    comparisonTaxOrAdvancesLei := .determined payments
    netTaxDueAfterImcaCreditsLei := .notApplicable
    advanceQuarterTaxDueLei := match period with
      | none => .pendingEvidence
      | some amount => .determined (if binding then gross - amount else amount)
    missingFacts := match period with
      | none => [if binding then .inputFact "f_prior_quarters_tax_due_lei" [] else .inputFact "f_current_quarter_advance_lei" []]
      | some _ => [] }

private def imcaSponsorship (f : Art18s1ImcaFacts) (cit : Rat) : Option Rat := do
  let claimed ← f.imcaSponsorshipOrPatronageAmountLei
  if claimed == 0 then return 0
  if ← f.sponsorshipBeneficiaryIsNonProfitOrCult then
    if !(← f.beneficiaryInAnafRegistryAtContractDateArt18s1_11) then return 0
  let turnover ← f.accountingTurnoverForImcaSponsorshipLei
  return RatUtil.minRat claimed (RatUtil.minRat (turnover * 75 / 10000) (cit / 5))

private def annualRdCreditArt20s1Window : Window :=
  { first := ymd 2026 1 1, stop := none }

private def oug153ReductionWindow : Window :=
  { first := ymd 2021 1 1, stop := some (ymd 2026 1 1) }

/-- OUG 153/2020 Art. I(12)(a), Art. VI: "ultimul an fiscal modificat pentru care se aplică reducerile este anul care se
    încheie în anul 2026". A year from April 2025 to January 2027 has no reduction. -/
private def oug153LastClosingYear : Nat := 2026

/-- Art. 18^1(5),(9)-(11^1) and pct. 4^1(1)(e),(g),(h). After comparison,
    reductions never reopen it. The separate annual Art. 20^1 credit is applied last. A minimum tax that is due needs the
    `exemptions` of Art. 45(21)-(22) first; ordinary profit tax is the same with and without them. -/
private def compareCit (f : Art18s1ImcaFacts) (members : List Art18s1Member)
    (gross : Rat) (exemptions : List FactKey) (base : Art18s1ImcaResult) : Art18s1ImcaResult := Id.run do
  let invalid : Art18s1ImcaResult := { status := .invalidInput }
  let missingComp : List FactKey :=
    (if f.grossOrdinaryCitBeforeCreditsLei.isNone then [.inputFact "f_gross_ordinary_cit_before_credits_lei" []] else []) ++
    (if f.comparisonSpecialLawDeductionsLeiArt18s1_5.isNone then [.inputFact "f_comparison_special_law_deductions_lei_art18s1_5_lei" []] else []) ++
    (if !f.isFiscalGroup && f.comparisonSponsorshipAndPatronageLeiArt18s1_5.isNone then
      [.inputFact "f_comparison_sponsorship_and_patronage_lei_art18s1_5_lei" []] else [])
  let some cit := f.grossOrdinaryCitBeforeCreditsLei | return { base with missingFacts := missingComp }
  let some special := f.comparisonSpecialLawDeductionsLeiArt18s1_5 | return { base with missingFacts := missingComp }
  let groupSponsor := (members.map (·.eligibleSponsorshipLei)).sum
  let some sponsor := if f.isFiscalGroup then some groupSponsor
      else f.comparisonSponsorshipAndPatronageLeiArt18s1_5 | return { base with missingFacts := missingComp }
  if cit < 0 || special < 0 || sponsor < 0 then return invalid
  let comparison := RatUtil.clampNonneg (cit - sponsor - special)
  let binding := decide (comparison < gross)
  let annual := f.paymentMode != .quarterlySystemArt18s1_1_8_a
  let fyFirstDay := ymd (f.fiscalYearStartYear : Int) 1 1
  let rdAvailable := annual && annualRdCreditArt20s1Window.contains fyFirstDay
  let ougAvailable := annual && oug153ReductionWindow.contains fyFirstDay && f.fiscalYearEndYear ≤ oug153LastClosingYear
  let missingSettle : List FactKey :=
    (if binding then exemptions else []) ++
    (if f.foreignTaxCreditArt39Lei.isNone then [.inputFact "f_foreign_tax_credit_art39_lei" []] else []) ++
    (if rdAvailable && !f.isFiscalGroup && f.annualRdCreditArt20s1Lei.isNone then
      [.inputFact "f_annual_rd_credit_art20s1_lei" []] else []) ++
    (if !binding then
      (if f.reinvestedProfitExemptionArt22Lei.isNone then [.inputFact "f_reinvested_profit_exemption_art22_lei" []] else []) ++
      (if f.agriculturalExemptionLaw566Lei.isNone then [.inputFact "f_agricultural_exemption_law566_lei" []] else []) ++
      (if ougAvailable && f.oug153ReductionLeiArt18s1_9.isNone then [.inputFact "f_oug153_reduction_lei_art18s1_9_lei" []] else [])
     else if !f.isFiscalGroup then
      (if f.imcaSponsorshipOrPatronageAmountLei.isNone then [.inputFact "f_imca_sponsorship_or_patronage_amount_lei" []] else []) ++
      (if f.eligibleRdProjectExpensesArt20Lei.isNone then [.inputFact "f_eligible_rd_project_expenses_art20_lei" []] else []) ++
      (if f.imcaSponsorshipOrPatronageAmountLei.any (· > 0) then
        if f.sponsorshipBeneficiaryIsNonProfitOrCult.isNone then
          [.inputFact "f_sponsorship_beneficiary_is_non_profit_or_cult" []]
        else if f.sponsorshipBeneficiaryIsNonProfitOrCult == some true &&
                f.beneficiaryInAnafRegistryAtContractDateArt18s1_11.isNone then
          [.inputFact "f_beneficiary_in_anaf_registry_at_contract_date_art18s1_11" []]
        else if (f.sponsorshipBeneficiaryIsNonProfitOrCult == some false ||
                 f.beneficiaryInAnafRegistryAtContractDateArt18s1_11 == some true) &&
                f.accountingTurnoverForImcaSponsorshipLei.isNone then
          [.inputFact "f_accounting_turnover_for_imca_sponsorship_lei" []]
        else []
       else [])
     else [])
  let pending := { base with
    grossImcaBeforeCreditsLei := if binding && !exemptions.isEmpty then .pendingEvidence else .determined gross
    comparisonTaxOrAdvancesLei := .determined comparison
    oug153AndArt22BarredAgainstImcaArt18s1_9 := if binding then .yes else .no
    imcaSponsorshipCreditLeiArt18s1_10 := if binding then .pendingEvidence else .notApplicable
    imcaRdCreditLeiArt18s1_11_1 := if binding then .pendingEvidence else .notApplicable
    missingFacts := missingSettle }
  let some foreign := f.foreignTaxCreditArt39Lei | return pending
  -- OUG 8/2026 Art. 6 pct. 2, Art. 10(2) and Art. 20^1(1),(3): annual election starting with FY 2026.
  let rdClaim := if f.isFiscalGroup then some (members.map (·.annualRdCreditLei)).sum
                 else f.annualRdCreditArt20s1Lei
  if !rdAvailable && rdClaim.any (· != 0) then return invalid
  let some annualRd := if rdAvailable then rdClaim else some 0 | return pending
  if foreign < 0 || annualRd < 0 || (!f.isFiscalGroup && annualRd > 0 &&
      f.eligibleRdProjectExpensesArt20Lei.any (· > 0)) then return invalid
  if !binding then
    let some reinvested := f.reinvestedProfitExemptionArt22Lei | return pending
    let some coop := f.agriculturalExemptionLaw566Lei | return pending
    -- OUG 153/2020 Art. I(11)-(12), Art. VI: applies through FY 2025 (or modified FY ending in 2026).
    if !ougAvailable && f.oug153ReductionLeiArt18s1_9.any (· != 0) then return invalid
    let some reduction := if ougAvailable then f.oug153ReductionLeiArt18s1_9 else some 0 | return pending
    if reinvested < 0 || coop < 0 || reduction < 0 then return invalid
    return { pending with
      status := .ordinaryCitOrAdvanceExceedsImca
      netTaxDueAfterImcaCreditsLei :=
        .determined (RatUtil.clampNonneg (comparison - foreign - reinvested - coop - annualRd - reduction))
      missingFacts := [] }
  let some eligible := if f.isFiscalGroup then some groupSponsor else imcaSponsorship f cit
      | return pending
  let some expenses := if f.isFiscalGroup then some (members.map (·.rdDeductionExpensesLei)).sum
      else f.eligibleRdProjectExpensesArt20Lei | return pending
  if eligible < 0 || expenses < 0 then return invalid
  if !exemptions.isEmpty then return pending
  let afterForeign := RatUtil.clampNonneg (gross - foreign)
  let allowed := RatUtil.minRat eligible afterForeign
  let afterSponsor := afterForeign - allowed
  let rd := RatUtil.minRat (expenses * 50 / 100 * 16 / 100) afterSponsor
  return { pending with
    status := .imcaBindingDue
    imcaSponsorshipCreditLeiArt18s1_10 := .determined allowed
    imcaRdCreditLeiArt18s1_11_1 := .determined rd
    netTaxDueAfterImcaCreditsLei := .determined (RatUtil.clampNonneg (afterSponsor - rd - annualRd))
    missingFacts := [] }

private def inScopeImca (f : Art18s1ImcaFacts) (prior rate : Rat) : Art18s1ImcaResult := Id.run do
  let invalid : Art18s1ImcaResult := { status := .invalidInput }
  let need (m : List FactKey := []) : Art18s1ImcaResult :=
    { status := .needsEvidence, appliedImcaRatePct := some rate
      grossImcaBeforeCreditsLei := .pendingEvidence, comparisonTaxOrAdvancesLei := .pendingEvidence
      netTaxDueAfterImcaCreditsLei := .pendingEvidence, missingFacts := m }
  let settle := fun (gross : Rat) (members : List Art18s1Member) =>
    let base := { need [] with grossImcaBeforeCreditsLei := .determined gross }
    let exemptions := unknownExemptions f members rate
    if f.paymentMode == .annualWithAdvancesQ1ToQ3Art18s1_6_8_b then compareAdvances f gross exemptions base
    else compareCit f members gross exemptions base
  if f.isFiscalGroup then
    let isIncoherent := fun (members : List Art18s1Member) =>
      members.length < 2 || members.any invalidMember || (members.map (·.priorTurnoverLei)).sum != prior
    -- Art. 45(21)-(22): a group of exempt members has no individual minimum tax to communicate under Art. 18^1(8).
    if f.members.any fun members => !isIncoherent members && members.all isUnderArt46 then
      return outsideImca .excludedAsBankOrOilGasTurnoverTaxpayerArt45_21
    let some communicated := f.allGroupMembersCommunicatedIndividualImcaArt18s1_8
      | return need [.inputFact "f_all_group_members_communicated_individual_imca_art18s1_8" []]
    if !communicated then return { status := .missingGroupCommunicationArt18s1_8 }
    let some members := f.members | return need [.inputFact "f_members" []]
    if isIncoherent members then return invalid
    if members.all (fun m => isUnderArt46 m || anreExcluded m.regulatedAnreReceiptsLei m.priorTurnoverLei) then
      return outsideImca (if members.any isUnderArt46 then .excludedAsBankOrOilGasTurnoverTaxpayerArt45_21
        else .excludedFromImcaUnderAnreArt18s1_14)
    return settle (members.map (memberFloor rate)).sum members
  let some regulated := f.regulatedOrLicensedByAnreArt18s1_14
    | return need [.inputFact "f_regulated_or_licensed_by_anre_art18s1_14" []]
  if regulated then
    let some energy := f.priorYearAnreEnergyReceiptsLei
      | return need [.inputFact "f_prior_year_anre_energy_receipts_lei" []]
    if energy < 0 || energy > prior then return invalid
    if anreExcluded energy prior then return outsideImca .excludedFromImcaUnderAnreArt18s1_14
  let missingInd : List FactKey :=
    (if f.ytdVtLei.isNone then [.inputFact "f_ytd_vt_lei" []] else []) ++
    (if f.ytdVsTotalLei.isNone then [.inputFact "f_ytd_vs_total_lei" []] else []) ++
    (if f.ytdILei.isNone then [.inputFact "f_ytd_i_lei" []] else []) ++
    (if f.ytdALei.isNone then [.inputFact "f_ytd_a_lei" []] else [])
  let some vt := f.ytdVtLei | return need missingInd
  let some vs := f.ytdVsTotalLei | return need missingInd
  let some i := f.ytdILei | return need missingInd
  let some a := f.ytdALei | return need missingInd
  if vt < 0 || vs < 0 || i < 0 || a < 0 then return invalid
  return settle (imcaFloor rate vt vs i a) []

/-- First fiscal year whose `Art. 18^1` wording the corpus holds. An earlier fiscal year is answered with
    `beforeCoverage`. -/
def imcaFirstCoveredYear : Nat := 2025

/-- Last calendar year in which a modified fiscal year with a minimum turnover tax can end: "ultima zi a anului fiscal
    modificat care se încheie în anul 2027 inclusiv" (`Art. 18^1(17)`). -/
def imcaLastModifiedClosingYear : Nat := 2027

/-- The closing year fits the start year: the same year for a calendar fiscal year, one of the next two for a modified
    one, because `Art. 16(5^1) lit. b)` joins the months up to a new cycle to the first year of that cycle
    (1 April 2025 to 31 January 2027). -/
private def isClosingYearPossible (f : Art18s1ImcaFacts) : Bool :=
  if f.isModifiedFiscalYear then
    decide (f.fiscalYearStartYear + 1 ≤ f.fiscalYearEndYear ∧ f.fiscalYearEndYear ≤ f.fiscalYearStartYear + 2)
  else f.fiscalYearEndYear == f.fiscalYearStartYear

/-- Art. 18^1(1),(8),(13)-(17). Check the period and threshold before any member reports.
    The closing exchange rate and prior turnover concern the entire preceding financial year.
    A fiscal year before `imcaFirstCoveredYear` is before coverage, whatever the other facts say. The rate
    (`minimumTurnoverTaxRate`, in percent here) and the euro scope amount (`minimumTurnoverTaxScopeTurnover`)
    are those in force on 1 January of the start year: 1% for 2025 and 0.5% for 2026 (`Art. 18^1(16)`).
    The exchange rate is the one "valabil la închiderea exercițiului financiar în care s-au înregistrat
    veniturile" (`Art. 18^1(1)`): for a calendar fiscal year the stored BNR rate of the day before it starts,
    which a given rate never replaces; for a modified fiscal year the rate the caller gives.
    A taxpayer of Art. 46^1 or Art. 46^2 is exempt while those articles apply (`Art. 45(21)`). A fiscal group is judged
    member by member (`Art. 45(22)`), so the fact is stated for each member and refused for the group. While it is
    unknown, no minimum tax is answered as due. -/
def evalArt18s1ImcaRateScopeCreditsAndGroup (f : Art18s1ImcaFacts) : Verdict Art18s1ImcaResult :=
  if f.fiscalYearStartYear < imcaFirstCoveredYear then
    .blocked (.beforeCoverage (ymd imcaFirstCoveredYear 1 1))
  else if !isClosingYearPossible f || (f.isFiscalGroup && f.subjectToArt46s1Or46s2 == some true) then
    .value { status := .invalidInput }
  else if imcaLastModifiedClosingYear < f.fiscalYearEndYear then
    .value (outsideImca .imcaRepealedAfterSunsetArt18s1_17)
  else
    let firstDay := ymd f.fiscalYearStartYear 1 1
    match Parameters.Companies.minimumTurnoverTaxRate.on firstDay,
      Parameters.Companies.minimumTurnoverTaxScopeTurnover.on firstDay with
    | .inForce (some rate) _, .inForce (some scopeEur) _ =>
        if f.isArt15ExcludedEntity then .value (outsideImca .outsideImcaTurnoverBelow50MEurOrArt15)
        else if f.subjectToArt46s1Or46s2 == some true then
          .value (outsideImca .excludedAsBankOrOilGasTurnoverTaxpayerArt45_21)
        else
          let closingFx : Verdict (Option Rat) :=
            if f.isModifiedFiscalYear then .value f.priorFiscalYearClosingEurRate
            else (Parameters.ExchangeRates.bnrYearEndEurRate.eval (firstDay - 1)).map
              fun (ron4 : Nat) => some ((ron4 : Rat) / 10000)
          closingFx.bind fun fx? =>
          match f.priorYearTurnoverVtMinusVsLei, fx? with
          | some prior, some fx =>
              if prior < 0 || fx ≤ 0 then .value { status := .invalidInput }
              else if prior ≤ (scopeEur : Rat) * fx then .value (outsideImca .outsideImcaTurnoverBelow50MEurOrArt15)
              else .value (inScopeImca f prior (rate.toRat * 100))
          | _, _ =>
              let missingThresh : List FactKey :=
                (if f.priorYearTurnoverVtMinusVsLei.isNone then [.inputFact "f_prior_year_turnover_vt_minus_vs_lei" []] else []) ++
                (if fx?.isNone then [.inputFact "f_prior_fiscal_year_closing_eur_rate" []] else [])
              .value { status := .needsEvidence, grossImcaBeforeCreditsLei := .pendingEvidence
                       comparisonTaxOrAdvancesLei := .pendingEvidence, netTaxDueAfterImcaCreditsLei := .pendingEvidence
                       missingFacts := missingThresh }
    | _, _ => .value (outsideImca .imcaRepealedAfterSunsetArt18s1_17)

/-!
## 6. IMCA OMFP Asset Eligibility, ANRE >95% Energy Exclusion & I/A Asset Retention (`Arts. 18^1(12), (14), (15)`)
-/

inductive Art18s1SpecialCheckKind where
  | omfpAssetCategoryEligibilityArt18s1_12
  | anreEnergyExclusionArt18s1_14
  | assetRetentionRecalculationArt18s1_15
deriving DecidableEq, Repr

inductive Art18s1RetentionException where
  | noneEarlyVoluntaryDisposal
  | reorganizationTransfer_a
  | liquidationOrBankruptcyDisposal_b
  | destroyedLostOrDefectiveAndReplaced_c
  | stolen_c
  | statutoryObligationRemoval_d
deriving DecidableEq, Repr

inductive Art18s1SpecialStatus where
  | eligibleOrCompliantNoRecalc
  | excludedFromImcaUnderAnreArt18s1_14
  | ineligibleAssetOrSubjectToImca
  | earlyDisposalRecalcAccessoriesAndRectifyingReturnRequired
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art18s1SpecialFacts where
  checkKind : Art18s1SpecialCheckKind
  -- Art. 18^1(12)
  assetInOmfpEligibleCategoryLinkedToActivityArt18s1_12 : Option Bool
  -- Art. 18^1(14)
  regulatedOrLicensedByAnreArt18s1_14 : Option Bool
  priorYearAnreEnergyReceiptsLei : Option Rat
  priorYearTotalVtMinusVsLei : Option Rat
  -- Art. 18^1(15)
  economicUsefulLifeMonths : Option Nat
  monthsRetainedInPatrimony : Option Rat
  disposalException : Option Art18s1RetentionException
  theftJudicialProofHeldIfStolen : Option Bool
  nonTheftEventConfirmedArt18s1_15_c : Option Bool := none
deriving DecidableEq, Repr

structure Art18s1SpecialResult where
  status : Art18s1SpecialStatus
  anreEnergySharePct : Option Rat := none
  requiredMinimumRetentionMonthsArt18s1_15 : Option Rat := none
  imcaRecalculationAndRectifyingReturnRequired : Art13_19BoolStatus := .notApplicable
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def retentionDecision (months : Rat) (exempt : Option Bool)
    (missing : List FactKey := []) : Art18s1SpecialResult :=
  { status := match exempt with
      | none => .needsEvidence
      | some true => .eligibleOrCompliantNoRecalc
      | some false => .earlyDisposalRecalcAccessoriesAndRectifyingReturnRequired
    requiredMinimumRetentionMonthsArt18s1_15 := some months
    imcaRecalculationAndRectifyingReturnRequired := match exempt with
      | none => .pendingEvidence
      | some true => .no
      | some false => .yes
    missingFacts := match exempt with | none => missing | some _ => [] }

/-- Only theft requires documents from the judicial authorities. Other events under
    (15)(c) require appropriate taxpayer evidence. The retention result is local to (15): the period is "cel puțin o
    perioadă egală cu jumătate din durata de utilizare economică [...] dar nu mai mult de 5 ani", so 7.5 months for a
    useful life of 15. -/
def evalArt18s1AnreExclusionAndAssetRetention (f : Art18s1SpecialFacts) : Art18s1SpecialResult :=
  match f.checkKind with
  | .omfpAssetCategoryEligibilityArt18s1_12 =>
      match f.assetInOmfpEligibleCategoryLinkedToActivityArt18s1_12 with
      | some true => { status := .eligibleOrCompliantNoRecalc }
      | some false => { status := .ineligibleAssetOrSubjectToImca }
      | none => { status := .needsEvidence, missingFacts := [.inputFact "f_asset_in_omfp_eligible_category_linked_to_activity_art18s1_12" []] }
  | .anreEnergyExclusionArt18s1_14 =>
      match f.regulatedOrLicensedByAnreArt18s1_14 with
      | some false => { status := .ineligibleAssetOrSubjectToImca }
      | none => { status := .needsEvidence, missingFacts := [.inputFact "f_regulated_or_licensed_by_anre_art18s1_14" []] }
      | some true =>
          match f.priorYearAnreEnergyReceiptsLei, f.priorYearTotalVtMinusVsLei with
          | some energy, some total =>
              if energy < 0 || total < energy then { status := .invalidInput }
              else if total == 0 then { status := .ineligibleAssetOrSubjectToImca }
              else
                { status := if anreExcluded energy total then .excludedFromImcaUnderAnreArt18s1_14
                            else .ineligibleAssetOrSubjectToImca
                  anreEnergySharePct := some (energy * 100 / total) }
          | _, _ =>
              let mAnre : List FactKey :=
                (if f.priorYearAnreEnergyReceiptsLei.isNone then [.inputFact "f_prior_year_anre_energy_receipts_lei" []] else []) ++
                (if f.priorYearTotalVtMinusVsLei.isNone then [.inputFact "f_prior_year_total_vt_minus_vs_lei" []] else [])
              { status := .needsEvidence, missingFacts := mAnre }
  | .assetRetentionRecalculationArt18s1_15 =>
      match f.economicUsefulLifeMonths, f.monthsRetainedInPatrimony with
      | some 0, _ => { status := .invalidInput }
      | some life, some held =>
          let required := RatUtil.minRat ((life : Rat) / 2) 60
          if held < 0 then { status := .invalidInput }
          else if held ≥ required then retentionDecision required (some true)
          else
            let (exempt, mRet) : Option Bool × List FactKey :=
              match f.disposalException with
              | none => (none, [.inputFact "f_disposal_exception" []])
              | some .noneEarlyVoluntaryDisposal => (some false, [])
              | some .reorganizationTransfer_a | some .liquidationOrBankruptcyDisposal_b
              | some .statutoryObligationRemoval_d => (some true, [])
              | some .stolen_c => (f.theftJudicialProofHeldIfStolen, [.inputFact "f_theft_judicial_proof_held_if_stolen" []])
              | some .destroyedLostOrDefectiveAndReplaced_c => (f.nonTheftEventConfirmedArt18s1_15_c, [.inputFact "f_non_theft_event_confirmed_art18s1_15_c" []])
            retentionDecision required exempt mRet
      | _, _ =>
          let mLife : List FactKey :=
            (if f.economicUsefulLifeMonths.isNone then [.inputFact "f_economic_useful_life_months" []] else []) ++
            (if f.monthsRetainedInPatrimony.isNone then [.inputFact "f_months_retained_in_patrimony" []] else [])
          { status := .needsEvidence, imcaRecalculationAndRectifyingReturnRequired := .pendingEvidence
            missingFacts := mLife }

/-!
## 7. General Fiscal Result, Cumulative YTD, Error Corrections, Inventory, Conventions, Register & IFRS FVOCI (`Arts. 19(1)-(8)`)
-/

inductive Art19CheckKind where
  | cumulativeYtdFiscalResultAndRegisterArt19_1_2_7
  | accountingErrorCorrectionArt19_3
  | inventoryDisposalMethodArt19_4
  | internationalServicesConventionArt19_5
  | affiliateCorrespondingAdjustmentArt19_6
  | ifrsFvociDisposalRecyclingArt19_8
deriving DecidableEq, Repr

inductive Art19ErrorAccountingChannel where
  | retainedEarningsArt19_3_a
  | profitAndLossArt19_3_b
deriving DecidableEq, Repr

inductive Art19InventoryMethod where
  | fifoStatutory
  | lifoStatutory
  | weightedAverageCmpStatutory
  | specificIdentificationStatutory
  | otherNonStatutoryMethod
deriving DecidableEq, Repr

inductive Art19Status where
  | computedOrRecognized
  | adjustErrorYearAndFileRectifyingReturnArt19_3_a
  | referInternationalConventionSpecialNormsArt19_5
  | referAffiliateTransferPricingArt19_6
  | nonCompliantOrUnrecognized
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art19FiscalResultFacts where
  checkKind : Art19CheckKind
  -- Art. 19(1)-(2), (7)
  ytdAccountingRevenuesLei : Option Rat
  ytdAccountingExpensesLei : Option Rat
  ytdNonTaxableRevenuesLei : Option Rat
  ytdFiscalDeductionsLei : Option Rat
  ytdNonDeductibleExpensesLei : Option Rat
  ytdRevenueLikeItemsLei : Option Rat
  ytdExpenseLikeItemsLei : Option Rat
  ytdRecoveredPriorLossLei : Option Rat
  recordedInFiscalEvidenceRegisterArt19_7 : Option Bool
  -- Art. 19(3)
  errorChannelArt19_3 : Option Art19ErrorAccountingChannel
  errorYear : Option Nat
  correctionYear : Option Nat
  -- Art. 19(4)
  inventoryMethodArt19_4 : Option Art19InventoryMethod
  -- Art. 19(5)
  performsIntlServicesUnderRatifiedConventionArt19_5 : Option Bool
  -- Art. 19(6), CPF Art. 283 and Titlul II pct. 7
  hasRomanianAffiliateAdjustmentDecision : Option Bool := none
  transactionFiscalYear : Option Nat := none
  otherAffiliateRevenueIncreased : Option Bool := none
  additionalAmountInDecisionLei : Option Rat := none
  originalTaxableOrDeductiblePct : Option Rat := none
  -- Art. 19(8)
  appliesIfrsWithIrrevocableFvociOptionArt19_8 : Option Bool
  participationSaleOrAssignmentOccurredArt19_8 : Option Bool
  art23LitIExemptionMetAtSaleDateArt19_8 : Option Bool
  fvociCreditReserveBalanceLei : Option Rat
  fvociDebitReserveBalanceLei : Option Rat
deriving DecidableEq, Repr

structure Art19FiscalResult where
  status : Art19Status
  adjustmentYearArt19_6 : Option Nat := none
  priorLossAppliedArt31Lei : Art13_19AmountStatus := .notApplicable
  fiscalResultOrRecycledAdjustmentLei : Art13_19AmountStatus
  applicableAdjustmentYearArt19_3 : Option Nat
  cpfRectifyingReturnRequiredArt19_3_a : Art13_19BoolStatus
  methodOrRegisterCompliant : Art13_19BoolStatus
  missingFacts : List FactKey := []
deriving DecidableEq, Repr

private def art19Result (st : Art19Status) (missing : List FactKey := []) : Art19FiscalResult :=
  { status := st
  , fiscalResultOrRecycledAdjustmentLei := if st == .needsEvidence then .pendingEvidence else .notApplicable
  , applicableAdjustmentYearArt19_3 := none
  , cpfRectifyingReturnRequiredArt19_3_a := .notApplicable
  , methodOrRegisterCompliant := .notApplicable
  , missingFacts := missing }

/-- Evaluates `Art. 19(1)-(8)`:
    - `(1)+(2)+(7)`: Cumulative YTD fiscal result (`rev - exp - nonTax - ded + nonDed + revLike - expLike - recLoss`)
      plus mandatory fiscal-evidence-register compliance check under `(7)`.
    - `(3)`: Retained earnings error -> adjust error year AND file CPF rectifying return (`(3)(a)`);
      P&L error -> adjust correction year with NO rectifying return (`(3)(b)`).
    - `(4)`: Recognizes statutory inventory disposal methods (`FIFO`, `LIFO`, `CMP`, specific ID).
    - `(5)`: Routes international services under conventions to which Romania is a party to convention special norms.
    - `(6)`: Applies the opposite adjustment in the transaction period using original tax treatment.
    - `(8)`: Recycles IFRS FVOCI credit reserve as revenue-like item and debit reserve as expense-like item upon
      disposal ONLY when Art. 23(i) participation exemption is NOT met at the sale/assignment date. -/
private def art19Outcome (f : Art19FiscalResultFacts) : Art19FiscalResult :=
  let invalid := art19Result .invalidInput
  let need (m : List FactKey) := art19Result .needsEvidence m
  let done := art19Result .computedOrRecognized
  match f.checkKind with
  | .cumulativeYtdFiscalResultAndRegisterArt19_1_2_7 => Id.run do
      let missingYtd : List FactKey :=
        (if f.ytdAccountingRevenuesLei.isNone then [.inputFact "f_ytd_accounting_revenues_lei" []] else []) ++
        (if f.ytdAccountingExpensesLei.isNone then [.inputFact "f_ytd_accounting_expenses_lei" []] else []) ++
        (if f.ytdNonTaxableRevenuesLei.isNone then [.inputFact "f_ytd_non_taxable_revenues_lei" []] else []) ++
        (if f.ytdFiscalDeductionsLei.isNone then [.inputFact "f_ytd_fiscal_deductions_lei" []] else []) ++
        (if f.ytdNonDeductibleExpensesLei.isNone then [.inputFact "f_ytd_non_deductible_expenses_lei" []] else []) ++
        (if f.ytdRevenueLikeItemsLei.isNone then [.inputFact "f_ytd_revenue_like_items_lei" []] else []) ++
        (if f.ytdExpenseLikeItemsLei.isNone then [.inputFact "f_ytd_expense_like_items_lei" []] else []) ++
        (if f.ytdRecoveredPriorLossLei.isNone then [.inputFact "f_ytd_recovered_prior_loss_lei" []] else []) ++
        (if f.recordedInFiscalEvidenceRegisterArt19_7.isNone then [.inputFact "f_recorded_in_fiscal_evidence_register_art19_7" []] else [])
      let some rev := f.ytdAccountingRevenuesLei | return need missingYtd
      let some exp := f.ytdAccountingExpensesLei | return need missingYtd
      let some nonTax := f.ytdNonTaxableRevenuesLei | return need missingYtd
      let some ded := f.ytdFiscalDeductionsLei | return need missingYtd
      let some nonDed := f.ytdNonDeductibleExpensesLei | return need missingYtd
      let some revLike := f.ytdRevenueLikeItemsLei | return need missingYtd
      let some expLike := f.ytdExpenseLikeItemsLei | return need missingYtd
      let some recLoss := f.ytdRecoveredPriorLossLei | return need missingYtd
      let some regOk := f.recordedInFiscalEvidenceRegisterArt19_7 | return need missingYtd
      if [rev, exp, nonTax, ded, nonDed, revLike, expLike, recLoss].any (· < 0) then return invalid
      let beforeLoss := rev - exp - nonTax - ded + nonDed + revLike - expLike
      -- Art. 31(1),(7)-(8) caps the combined eligible losses for fiscal years starting in 2024+.
      let applied := RatUtil.minRat recLoss (RatUtil.clampNonneg beforeLoss * 70 / 100)
      return { done with
        status := if regOk then .computedOrRecognized else .nonCompliantOrUnrecognized
        fiscalResultOrRecycledAdjustmentLei := .determined (beforeLoss - applied)
        priorLossAppliedArt31Lei := .determined applied
        methodOrRegisterCompliant := if regOk then .yes else .no }
  | .accountingErrorCorrectionArt19_3 =>
      match f.errorChannelArt19_3, f.correctionYear with
      | some channel, some year =>
          if year < 2016 || f.errorYear.any (fun y => y < 2016 || y > year) then invalid
          else match channel, f.errorYear with
          | .retainedEarningsArt19_3_a, none => need [.inputFact "f_error_year" []]
          | .retainedEarningsArt19_3_a, some err =>
              if err == year then invalid
              else { done with
                status := .adjustErrorYearAndFileRectifyingReturnArt19_3_a
                applicableAdjustmentYearArt19_3 := some err
                cpfRectifyingReturnRequiredArt19_3_a := .yes }
          | .profitAndLossArt19_3_b, _ =>
              { done with
                applicableAdjustmentYearArt19_3 := some year
                cpfRectifyingReturnRequiredArt19_3_a := .no }
      | _, _ =>
          let missingErr : List FactKey :=
            (if f.errorChannelArt19_3.isNone then [.inputFact "f_error_channel_art19_3" []] else []) ++
            (if f.correctionYear.isNone then [.inputFact "f_correction_year" []] else []) ++
            (if f.errorChannelArt19_3 == some .retainedEarningsArt19_3_a && f.errorYear.isNone then
              [.inputFact "f_error_year" []] else [])
          need missingErr
  | .inventoryDisposalMethodArt19_4 =>
      match f.inventoryMethodArt19_4 with
      | none =>
          { need [.inputFact "f_inventory_method_art19_4" []] with
            fiscalResultOrRecycledAdjustmentLei := .notApplicable
            methodOrRegisterCompliant := .pendingEvidence }
      | some .otherNonStatutoryMethod =>
          { done with status := .nonCompliantOrUnrecognized, methodOrRegisterCompliant := .no }
      | some _ => { done with methodOrRegisterCompliant := .yes }
  | .internationalServicesConventionArt19_5 =>
      match f.performsIntlServicesUnderRatifiedConventionArt19_5 with
      | some true => art19Result .referInternationalConventionSpecialNormsArt19_5
      | some false => done
      | none =>
          { need [.inputFact "f_performs_intl_services_under_ratified_convention_art19_5" []] with
            fiscalResultOrRecycledAdjustmentLei := .notApplicable }
  | .affiliateCorrespondingAdjustmentArt19_6 =>
      match f.hasRomanianAffiliateAdjustmentDecision with
      | none => need [.inputFact "f_has_romanian_affiliate_adjustment_decision" []]
      | some false => art19Result .referAffiliateTransferPricingArt19_6
      | some true =>
          match f.transactionFiscalYear, f.otherAffiliateRevenueIncreased,
              f.additionalAmountInDecisionLei, f.originalTaxableOrDeductiblePct with
          | some year, some revenue, some amount, some pct =>
              if year < 2016 || amount < 0 || pct < 0 || pct > 100 then invalid
              else
                let taxable := amount * pct / 100
                { done with
                  adjustmentYearArt19_6 := some year
                  fiscalResultOrRecycledAdjustmentLei := .determined (if revenue then -taxable else taxable) }
          | _, _, _, _ =>
              let missingAff : List FactKey :=
                (if f.transactionFiscalYear.isNone then [.inputFact "f_transaction_fiscal_year" []] else []) ++
                (if f.otherAffiliateRevenueIncreased.isNone then [.inputFact "f_other_affiliate_revenue_increased" []] else []) ++
                (if f.additionalAmountInDecisionLei.isNone then [.inputFact "f_additional_amount_in_decision_lei" []] else []) ++
                (if f.originalTaxableOrDeductiblePct.isNone then [.inputFact "f_original_taxable_or_deductible_pct" []] else [])
              need missingAff
  | .ifrsFvociDisposalRecyclingArt19_8 =>
      let zero := { done with fiscalResultOrRecycledAdjustmentLei := .determined 0 }
      match f.appliesIfrsWithIrrevocableFvociOptionArt19_8, f.participationSaleOrAssignmentOccurredArt19_8 with
      | some false, _ | _, some false => zero
      | some true, some true =>
          match f.art23LitIExemptionMetAtSaleDateArt19_8 with
          | some true => zero
          | none => need [.inputFact "f_art23_lit_i_exemption_met_at_sale_date_art19_8" []]
          | some false =>
              -- One disposal has one reserve side. An explicit opposite zero is harmless.
              let credit := f.fvociCreditReserveBalanceLei
              let debit := f.fvociDebitReserveBalanceLei
              if credit.any (· < 0) || debit.any (· < 0) ||
                  (credit.any (· > 0) && debit.any (· > 0)) then invalid
              else match credit, debit with
              | none, none => need [.inputFact "f_fvoci_credit_reserve_balance_lei" [], .inputFact "f_fvoci_debit_reserve_balance_lei" []]
              | some cr, some dr => { done with fiscalResultOrRecycledAdjustmentLei := .determined (cr - dr) }
              | none, some dr => { done with fiscalResultOrRecycledAdjustmentLei := .determined (-dr) }
              | some cr, none => { done with fiscalResultOrRecycledAdjustmentLei := .determined cr }
      | _, _ =>
          let missingFvoci : List FactKey :=
            (if f.appliesIfrsWithIrrevocableFvociOptionArt19_8.isNone then
              [.inputFact "f_applies_ifrs_with_irrevocable_fvoci_option_art19_8" []] else []) ++
            (if f.participationSaleOrAssignmentOccurredArt19_8.isNone then
              [.inputFact "f_participation_sale_or_assignment_occurred_art19_8" []] else [])
          need missingFvoci

/-- `Art. 19(3)` and `(6)`: a correction made "în anul în care se efectuează corectarea" before the first stored
    profit tax rate, or a transfer pricing adjustment of a transaction year before it, is before coverage, whatever
    the other facts say. Every other case is `art19Outcome`. -/
def evalArt19FiscalResultErrorsInventoryRegisterAndFvoci (f : Art19FiscalResultFacts) :
    Verdict Art19FiscalResult :=
  let coveredFrom := Parameters.Profit.standardProfitTaxRate.earliest.first
  let year : Option Nat :=
    match f.checkKind with
    | .accountingErrorCorrectionArt19_3 => f.correctionYear
    | .affiliateCorrespondingAdjustmentArt19_6 => f.transactionFiscalYear
    | _ => none
  match year with
  | some y => if ymd y 1 1 < coveredFrom then .blocked (.beforeCoverage coveredFrom) else .value (art19Outcome f)
  | none => .value (art19Outcome f)

/-!
## 8. Universal Kernel-Checked Proofs & Concrete Regressions
-/

/-- Art. 18^1(17): IMCA is ALWAYS repealed for calendar years > 2026 and modified fiscal years ending > 2027, whatever
    the length of a modified year is. -/
theorem art18s1_17_repealed_after_sunset
    (f : Art18s1ImcaFacts)
    (hCovered : 2025 ≤ f.fiscalYearStartYear)
    (hCalendar : f.isModifiedFiscalYear = false → f.fiscalYearEndYear = f.fiscalYearStartYear)
    (hModified : f.isModifiedFiscalYear = true →
      f.fiscalYearStartYear + 1 ≤ f.fiscalYearEndYear ∧ f.fiscalYearEndYear ≤ f.fiscalYearStartYear + 2)
    (hMember : f.isFiscalGroup = true → f.subjectToArt46s1Or46s2 ≠ some true)
    (hGt : (f.isModifiedFiscalYear = false ∧ 2026 < f.fiscalYearEndYear) ∨ 2027 < f.fiscalYearEndYear) :
    evalArt18s1ImcaRateScopeCreditsAndGroup f = .value (outsideImca .imcaRepealedAfterSunsetArt18s1_17) := by
  have hNotBefore : ¬ f.fiscalYearStartYear < imcaFirstCoveredYear := by unfold imcaFirstCoveredYear; omega
  have hFits : isClosingYearPossible f = true := by
    unfold isClosingYearPossible
    cases h : f.isModifiedFiscalYear with
    | false => simp [hCalendar h]
    | true => simp [hModified h]
  have hGroup : (f.isFiscalGroup && f.subjectToArt46s1Or46s2 == some true) = false := by
    cases h : f.isFiscalGroup with
    | false => rfl
    | true => simp [hMember h]
  unfold evalArt18s1ImcaRateScopeCreditsAndGroup
  simp only [hNotBefore, hFits, hGroup, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hAfter : imcaLastModifiedClosingYear < f.fiscalYearEndYear
  · simp only [hAfter, ↓reduceIte]
  · have hLast : f.fiscalYearStartYear = 2027 := by
      unfold imcaLastModifiedClosingYear at hAfter
      rcases hGt with ⟨hCal, h⟩ | h
      · have := hCalendar hCal; omega
      · omega
    have hRate : Parameters.Companies.minimumTurnoverTaxRate.on (ymd ((2027 : Nat) : Int) 1 1) =
        .inForce none { act := "OUG nr. 89/2025", provision := "art. I pct. 1, art. 18^1 alin. (17)" } := by
      decide +kernel
    simp only [hAfter, ↓reduceIte, hLast, hRate]

/-- A fiscal year that starts before 2025 is before coverage, whatever the other facts say. -/
theorem art18s1_before_2025_is_before_coverage (f : Art18s1ImcaFacts) (hBefore : f.fiscalYearStartYear < 2025) :
    evalArt18s1ImcaRateScopeCreditsAndGroup f = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  have h : f.fiscalYearStartYear < imcaFirstCoveredYear := hBefore
  unfold evalArt18s1ImcaRateScopeCreditsAndGroup
  simp only [h, ↓reduceIte]
  rfl

/-- Art. 15(5) blocks the specific entity exemption regardless of unrelated amounts. -/
theorem art15_5_state_aid_noncompliance_blocks_art15
    (f : Art15_18Facts)
    (hChk : f.checkKind = .specificEntityExemptionArt15_1)
    (hSa : f.stateAidCompliantArt15_5 = some false) :
    (evalArt15SpecialNonprofitRulesAndArt18NightVenues f).status = .blockedStateAidNonComplianceArt15_5 := by
  simp [evalArt15SpecialNonprofitRulesAndArt18NightVenues, hChk, hSa, art15Exempt, art15Decision]

/-- Art. 18: for qualifying night-venue/casino activities, tax due is ALWAYS at least 5% of registered revenues. -/
theorem art18_tax_at_least_five_pct_of_revenues
    (rev prof : Rat) (hRev : ¬ (rev < 0)) :
    let r := evalArt15SpecialNonprofitRulesAndArt18NightVenues {
      checkKind := .nightVenueOrCasinoFloorArt18
      stateAidCompliantArt15_5 := none, art15_1Entity := none
      revenueUsedForStatutoryArt15_1Purpose := none, art15_2Category := none
      art15_2ConditionSatisfied := none, isForestPastureOrHayfieldAssociationArt15_4 := none
      associationHasLegalPersonalityArt15_4 := none, totalListedExemptRevenuesArt15_2Lei := none
      otherEconomicRevenuesLei := none, eurToRonExchangeRate := none
      isNightBarClubDiscoOrCasinoActivityArt18 := some true
      realizedViaJointVentureContractArt18 := some false
      art18ActivityRevenuesLei := some rev
      art18ActivityTaxableProfitLei := some prof
    }
    r.art18TaxDueLei = .determined (RatUtil.maxRat (RatUtil.clampNonneg prof * (16 : Rat) / 100) (rev * (5 : Rat) / 100)) := by
  simp [evalArt15SpecialNonprofitRulesAndArt18NightVenues, hRev]

/-- Concrete kernel-checked regressions across all 5 evaluators. -/
theorem art13_19_concrete_checks :
    -- 1. Art. 13(2)(l) + Art. 14: local cult unit using income for statutory purposes -> excluded
    let cultEx := evalArt13And14CitTaxpayerAndTerritorialScope {
      entityKind := .localCultUnitArt7Pct48_13_2_l
      performsEconomicActivityArt13_2_bc := none
      earnsCommonPropertyExploitationIncomeArt13_2_k := none
      cultIncomeUsedForStatutoryReligiousOrSocialPurposesArt13_2_l := some true
      worldwideTaxableProfitLei := none, permanentEstablishmentOrDesignatedPermanentEstablishmentTaxableProfitLei := none
      art12LitHTaxableProfitLei := none
    }
    -- 2. Art. 18: casino revenue 1,000,000 lei, profit 100,000 lei (16k CIT < 50k 5% floor) -> 50,000 lei
    let casino := evalArt15SpecialNonprofitRulesAndArt18NightVenues {
      checkKind := .nightVenueOrCasinoFloorArt18
      stateAidCompliantArt15_5 := none, art15_1Entity := none
      revenueUsedForStatutoryArt15_1Purpose := none, art15_2Category := none
      art15_2ConditionSatisfied := none, isForestPastureOrHayfieldAssociationArt15_4 := none
      associationHasLegalPersonalityArt15_4 := none, totalListedExemptRevenuesArt15_2Lei := none
      otherEconomicRevenuesLei := none, eurToRonExchangeRate := none
      isNightBarClubDiscoOrCasinoActivityArt18 := some true
      realizedViaJointVentureContractArt18 := some true
      art18ActivityRevenuesLei := some 1000000
      art18ActivityTaxableProfitLei := some 100000
    }
    -- 3. Art. 18^1(16)+(11^1): Modified FY 2026-2027 uses 0.5% rate; base 400M -> 2M IMCA; R&D 5M -> 400k credit -> 1.6M net
    let imca26 := match evalArt18s1ImcaRateScopeCreditsAndGroup {
      isModifiedFiscalYear := true, fiscalYearStartYear := 2026, fiscalYearEndYear := 2027
      isArt15ExcludedEntity := false, isFiscalGroup := false
      regulatedOrLicensedByAnreArt18s1_14 := some false
      foreignTaxCreditArt39Lei := some 0, annualRdCreditArt20s1Lei := some 0
      paymentMode := .quarterlySystemArt18s1_1_8_a
      subjectToArt46s1Or46s2 := some false
      priorYearTurnoverVtMinusVsLei := some 300000000, priorFiscalYearClosingEurRate := some 5
      ytdVtLei := some 500000000, ytdVsTotalLei := some 50000000
      ytdILei := some 30000000, ytdALei := some 20000000
      grossOrdinaryCitBeforeCreditsLei := some 500000
      comparisonSponsorshipAndPatronageLeiArt18s1_5 := some 0
      comparisonSpecialLawDeductionsLeiArt18s1_5 := some 0
      cumulativeAdvancesPaidQ1ToQ3LeiArt18s1_6 := none
      oug153ReductionLeiArt18s1_9 := some 100000
      accountingTurnoverForImcaSponsorshipLei := some 450000000
      imcaSponsorshipOrPatronageAmountLei := some 0
      sponsorshipBeneficiaryIsNonProfitOrCult := none
      beneficiaryInAnafRegistryAtContractDateArt18s1_11 := none
      eligibleRdProjectExpensesArt20Lei := some 5000000
      allGroupMembersCommunicatedIndividualImcaArt18s1_8 := none
    } with
      | .value r => r
      | _ => { status := .invalidInput }
    -- 4. Art. 18^1(14): ANRE operator 96M / 100M = 96% (> 95%) -> excluded from IMCA
    let anre := evalArt18s1AnreExclusionAndAssetRetention {
      checkKind := .anreEnergyExclusionArt18s1_14
      assetInOmfpEligibleCategoryLinkedToActivityArt18s1_12 := none
      regulatedOrLicensedByAnreArt18s1_14 := some true
      priorYearAnreEnergyReceiptsLei := some 96000000
      priorYearTotalVtMinusVsLei := some 100000000
      economicUsefulLifeMonths := none, monthsRetainedInPatrimony := none
      disposalException := none, theftJudicialProofHeldIfStolen := none
    }
    -- 5. Art. 18^1(15): 16-year (192 mo) asset -> cap at 60 mo (5 yr); sold at 48 mo voluntarily -> recalc required
    let ret := evalArt18s1AnreExclusionAndAssetRetention {
      checkKind := .assetRetentionRecalculationArt18s1_15
      assetInOmfpEligibleCategoryLinkedToActivityArt18s1_12 := none
      regulatedOrLicensedByAnreArt18s1_14 := none
      priorYearAnreEnergyReceiptsLei := none, priorYearTotalVtMinusVsLei := none
      economicUsefulLifeMonths := some 192, monthsRetainedInPatrimony := some 48
      disposalException := some .noneEarlyVoluntaryDisposal
      theftJudicialProofHeldIfStolen := none
    }
    -- 6. Art. 19(3)(a): retained earnings error -> adjust error year 2024 + file CPF rectifying return
    let err19 := art19Outcome {
      checkKind := .accountingErrorCorrectionArt19_3
      ytdAccountingRevenuesLei := none, ytdAccountingExpensesLei := none
      ytdNonTaxableRevenuesLei := none, ytdFiscalDeductionsLei := none
      ytdNonDeductibleExpensesLei := none, ytdRevenueLikeItemsLei := none
      ytdExpenseLikeItemsLei := none, ytdRecoveredPriorLossLei := none
      recordedInFiscalEvidenceRegisterArt19_7 := none
      errorChannelArt19_3 := some .retainedEarningsArt19_3_a
      errorYear := some 2024, correctionYear := some 2026
      inventoryMethodArt19_4 := none, performsIntlServicesUnderRatifiedConventionArt19_5 := none
      appliesIfrsWithIrrevocableFvociOptionArt19_8 := none
      participationSaleOrAssignmentOccurredArt19_8 := none
      art23LitIExemptionMetAtSaleDateArt19_8 := none
      fvociCreditReserveBalanceLei := none, fvociDebitReserveBalanceLei := none
    }
    cultEx.status = .excludedFromCit ∧
    casino.art18TaxDueLei = .determined 50000 ∧
    casino.art18FivePctFloorBinding = .yes ∧
    imca26.appliedImcaRatePct = some ((1 : Rat) / 2) ∧
    imca26.grossImcaBeforeCreditsLei = .determined 2000000 ∧
    imca26.imcaRdCreditLeiArt18s1_11_1 = .determined 400000 ∧
    imca26.netTaxDueAfterImcaCreditsLei = .determined 1600000 ∧
    imca26.oug153AndArt22BarredAgainstImcaArt18s1_9 = .yes ∧
    anre.status = .excludedFromImcaUnderAnreArt18s1_14 ∧
    ret.requiredMinimumRetentionMonthsArt18s1_15 = some 60 ∧
    ret.imcaRecalculationAndRectifyingReturnRequired = .yes ∧
    err19.applicableAdjustmentYearArt19_3 = some 2024 ∧
    err19.cpfRectifyingReturnRequiredArt19_3_a = .yes := by
  decide +kernel

/-- `Art. 18^1(1)`: for a calendar fiscal year the scope reads the stored BNR rate of 31 December of the year
    before (4.9741 lei for 2025), and a given rate does not replace it. A FY2025 taxpayer with a previous
    turnover of 250,000,000 lei is above the 248,705,000 lei scope, with or without a given rate of 5. -/
theorem imca_scope_reads_the_stored_rate :
    let f (fx : Option Rat) : Art18s1ImcaFacts := {
      isModifiedFiscalYear := false, fiscalYearStartYear := 2025, fiscalYearEndYear := 2025
      isArt15ExcludedEntity := false, isFiscalGroup := false, paymentMode := .quarterlySystemArt18s1_1_8_a
      priorYearTurnoverVtMinusVsLei := some 250000000, priorFiscalYearClosingEurRate := fx
      regulatedOrLicensedByAnreArt18s1_14 := some false, subjectToArt46s1Or46s2 := some false
      allGroupMembersCommunicatedIndividualImcaArt18s1_8 := none
      ytdVtLei := some 100000000, ytdVsTotalLei := some 0, ytdILei := some 0, ytdALei := some 0
      grossOrdinaryCitBeforeCreditsLei := some 0, comparisonSponsorshipAndPatronageLeiArt18s1_5 := some 0
      comparisonSpecialLawDeductionsLeiArt18s1_5 := some 0, cumulativeAdvancesPaidQ1ToQ3LeiArt18s1_6 := none
      oug153ReductionLeiArt18s1_9 := some 0, accountingTurnoverForImcaSponsorshipLei := some 0
      imcaSponsorshipOrPatronageAmountLei := some 0, sponsorshipBeneficiaryIsNonProfitOrCult := none
      beneficiaryInAnafRegistryAtContractDateArt18s1_11 := none, eligibleRdProjectExpensesArt20Lei := some 0 }
    (evalArt18s1ImcaRateScopeCreditsAndGroup (f (some 5))).map (·.grossImcaBeforeCreditsLei) =
      .value (.determined 1000000) ∧
    (evalArt18s1ImcaRateScopeCreditsAndGroup (f none)).map (·.grossImcaBeforeCreditsLei) =
      .value (.determined 1000000) := by
  decide +kernel

/-- Facts of a company with the fiscal year July 2026-June 2027, 100,000,000 lei of turnover and no other amount. -/
private def companyWithoutProfit : Art18s1ImcaFacts := {
  isModifiedFiscalYear := true, fiscalYearStartYear := 2026, fiscalYearEndYear := 2027
  isArt15ExcludedEntity := false, isFiscalGroup := false, paymentMode := .annualWithoutAdvancesArt18s1_7_8_c
  priorYearTurnoverVtMinusVsLei := some 300000000, priorFiscalYearClosingEurRate := some 5
  regulatedOrLicensedByAnreArt18s1_14 := some false
  allGroupMembersCommunicatedIndividualImcaArt18s1_8 := some true
  ytdVtLei := some 100000000, ytdVsTotalLei := some 0, ytdILei := some 0, ytdALei := some 0
  grossOrdinaryCitBeforeCreditsLei := some 0, comparisonSponsorshipAndPatronageLeiArt18s1_5 := some 0
  comparisonSpecialLawDeductionsLeiArt18s1_5 := some 0, cumulativeAdvancesPaidQ1ToQ3LeiArt18s1_6 := none
  foreignTaxCreditArt39Lei := some 0, reinvestedProfitExemptionArt22Lei := some 0
  agriculturalExemptionLaw566Lei := some 0, oug153ReductionLeiArt18s1_9 := some 0
  accountingTurnoverForImcaSponsorshipLei := some 0, imcaSponsorshipOrPatronageAmountLei := some 0
  sponsorshipBeneficiaryIsNonProfitOrCult := none, beneficiaryInAnafRegistryAtContractDateArt18s1_11 := none
  eligibleRdProjectExpensesArt20Lei := some 0, annualRdCreditArt20s1Lei := some 0 }

/-- `Art. 45(21)` in the minimum turnover tax. A company that does not say whether it owes the tax of `Art. 46^1` or
    `Art. 46^2` gets the question and no amount. It owes 500,000 lei when it does not, and nothing when it does. The
    question is left out when the profit tax or the advance payment is at least the minimum tax, and when there is no
    turnover, because the tax is then the same. -/
theorem imca_asks_a_company_for_the_sector_tax :
    let exempt := fun (fact : Option Bool) => { companyWithoutProfit with subjectToArt46s1Or46s2 := fact }
    let advances := fun (paid : Rat) (fact : Option Bool) =>
      { exempt fact with paymentMode := .annualWithAdvancesQ1ToQ3Art18s1_6_8_b
                         cumulativeAdvancesPaidQ1ToQ3LeiArt18s1_6 := some paid
                         currentQuarterAdvanceLei := some paid, priorQuartersTaxDueLei := some 0 }
    let profitTax := fun (cit : Rat) => { exempt none with grossOrdinaryCitBeforeCreditsLei := some cit }
    let answer := fun f => (evalArt18s1ImcaRateScopeCreditsAndGroup f).map fun r =>
      (r.status, r.grossImcaBeforeCreditsLei, r.netTaxDueAfterImcaCreditsLei, r.missingFacts)
    let asked := Verdict.value (Art18s1Status.needsEvidence, Art13_19AmountStatus.pendingEvidence,
      Art13_19AmountStatus.pendingEvidence, [FactKey.inputFact "f_subject_to_art46s1_or46s2" []])
    [exempt none, exempt (some false), exempt (some true), profitTax 499999, profitTax 500000,
      { exempt none with ytdVtLei := some 0 }, advances 400000 none, advances 400000 (some false),
      advances 500000 none].map answer =
    [asked,
      .value (.imcaBindingDue, .determined 500000, .determined 500000, []),
      .value (.excludedAsBankOrOilGasTurnoverTaxpayerArt45_21, .determined 0, .notApplicable, []),
      asked,
      .value (.ordinaryCitOrAdvanceExceedsImca, .determined 500000, .determined 500000, []),
      .value (.ordinaryCitOrAdvanceExceedsImca, .determined 0, .determined 0, []),
      asked,
      .value (.advanceComparisonImcaHigher, .determined 500000, .notApplicable, []),
      .value (.advanceComparisonAdvancesAtLeastImca, .determined 500000, .notApplicable, [])] := by
  decide +kernel

/-- `Art. 45(22)` in the minimum turnover tax: the exempt member of a group counts in the 50,000,000 euro limit and has no
    floor, the question names each member with a floor, and a group of exempt members needs no communications of
    `Art. 18^1(8)`. The fact is refused for the group itself. -/
theorem imca_judges_the_sector_tax_for_each_group_member :
    let member := fun (fact : Option Bool) (vt : Rat) => ({
      priorTurnoverLei := 150000000, regulatedAnreReceiptsLei := 0, vtLei := vt, vsLei := 0, iLei := 0, aLei := 0
      eligibleSponsorshipLei := 0, rdDeductionExpensesLei := 0, annualRdCreditLei := 0
      subjectToArt46s1Or46s2 := fact } : Art18s1Member)
    let group := fun (first second : Option Bool) (communicated : Option Bool) =>
      { companyWithoutProfit with
        isFiscalGroup := true, members := some [member first 50000000, member second 50000000]
        allGroupMembersCommunicatedIndividualImcaArt18s1_8 := communicated }
    let answer := fun f => (evalArt18s1ImcaRateScopeCreditsAndGroup f).map fun r =>
      (r.status, r.grossImcaBeforeCreditsLei, r.missingFacts)
    let asked := fun (members : List Nat) => Verdict.value (Art18s1Status.needsEvidence,
      Art13_19AmountStatus.pendingEvidence, members.map fun n => FactKey.inputFact "f_members_subject_to_art46s1_or46s2" [n])
    let exempt := Verdict.value (Art18s1Status.excludedAsBankOrOilGasTurnoverTaxpayerArt45_21,
      Art13_19AmountStatus.determined 0, ([] : List FactKey))
    [group none none (some true),
      { group none none (some true) with members := some [member none 50000000, member none 0] },
      group (some true) none (some true), group (some true) (some false) (some true),
      group (some false) (some false) (some true), group (some true) (some true) (some true),
      group (some true) (some true) (some false), group (some true) (some true) none,
      group (some true) (some false) (some false),
      { group (some false) (some false) (some true) with subjectToArt46s1Or46s2 := some true }].map answer =
    [asked [0, 1], asked [0], asked [1], .value (.imcaBindingDue, .determined 250000, []),
      .value (.imcaBindingDue, .determined 500000, []), exempt, exempt, exempt,
      .value (.missingGroupCommunicationArt18s1_8, .notApplicable, []),
      .value (.invalidInput, .notApplicable, [])] := by
  decide +kernel

/-- `Art. 16(5^1) lit. b)` in the minimum turnover tax: the year 1 April 2025-31 January 2027 is valid and pays the 1% of
    its start year, a year that ends in 2028 is after the last day of `Art. 18^1(17)`, and one that would end three years
    after its start is refused. The reductions of `OUG nr. 153/2020` end with the modified year that closes in 2026: a
    year from 2025 to 2026 asks for them and takes 400 lei off 20,000 lei of profit tax, one from 2025 to 2027 owes the
    20,000 lei without the question and refuses the reduction. -/
theorem imca_extended_fiscal_years_and_the_last_oug153_reduction :
    let years := fun (start close : Nat) =>
      { companyWithoutProfit with
        fiscalYearStartYear := start, fiscalYearEndYear := close, ytdVtLei := some 1000000
        subjectToArt46s1Or46s2 := some false }
    let reduced := fun (close : Nat) (reduction : Option Rat) =>
      { years 2025 close with grossOrdinaryCitBeforeCreditsLei := some 20000, oug153ReductionLeiArt18s1_9 := reduction }
    let run := evalArt18s1ImcaRateScopeCreditsAndGroup
    let answer := fun f => (run f).map fun r => (r.status, r.grossImcaBeforeCreditsLei)
    let net := fun f => (run f).map fun r => (r.netTaxDueAfterImcaCreditsLei, r.missingFacts)
    answer (years 2025 2027) = .value (.imcaBindingDue, .determined 10000) ∧
    answer (years 2026 2028) = .value (.imcaRepealedAfterSunsetArt18s1_17, .determined 0) ∧
    answer (years 2025 2028) = .value (.invalidInput, .notApplicable) ∧
    net (reduced 2026 (some 400)) = .value (.determined 19600, []) ∧
    net (reduced 2026 none) = .value (.pendingEvidence, [.inputFact "f_oug153_reduction_lei_art18s1_9_lei" []]) ∧
    net (reduced 2027 none) = .value (.determined 20000, []) ∧
    net (reduced 2027 (some 0)) = .value (.determined 20000, []) ∧
    answer (reduced 2027 (some 400)) = .value (.invalidInput, .notApplicable) := by
  decide +kernel

/-- `Art. 18^1(15)`: half of an odd useful life is not rounded, and the asset may leave exactly then. -/
theorem imca_retention_half_of_odd_useful_life :
    let sale := fun (held : Rat) => evalArt18s1AnreExclusionAndAssetRetention {
      checkKind := .assetRetentionRecalculationArt18s1_15
      assetInOmfpEligibleCategoryLinkedToActivityArt18s1_12 := none
      regulatedOrLicensedByAnreArt18s1_14 := none
      priorYearAnreEnergyReceiptsLei := none, priorYearTotalVtMinusVsLei := none
      economicUsefulLifeMonths := some 15, monthsRetainedInPatrimony := some held
      disposalException := some .noneEarlyVoluntaryDisposal, theftJudicialProofHeldIfStolen := none }
    (sale 7).requiredMinimumRetentionMonthsArt18s1_15 = some (15 / 2) ∧
    (sale 7).status = .earlyDisposalRecalcAccessoriesAndRectifyingReturnRequired ∧
    (sale (15 / 2)).status = .eligibleOrCompliantNoRecalc ∧
    (sale 8).status = .eligibleOrCompliantNoRecalc ∧
    (sale (-1)).status = .invalidInput := by
  decide +kernel

/-- `Art. 19(3)`: a correction made in 2024 is before coverage, whatever the other facts say, while one made in
    2026 of a 2023 error is adjusted in the error year with a rectifying return. -/
theorem art19_correction_follows_coverage :
    let f (correction : Nat) : Art19FiscalResultFacts := {
      checkKind := .accountingErrorCorrectionArt19_3
      ytdAccountingRevenuesLei := none, ytdAccountingExpensesLei := none
      ytdNonTaxableRevenuesLei := none, ytdFiscalDeductionsLei := none
      ytdNonDeductibleExpensesLei := none, ytdRevenueLikeItemsLei := none
      ytdExpenseLikeItemsLei := none, ytdRecoveredPriorLossLei := none
      recordedInFiscalEvidenceRegisterArt19_7 := none
      errorChannelArt19_3 := some .retainedEarningsArt19_3_a
      errorYear := some 2023, correctionYear := some correction
      inventoryMethodArt19_4 := none, performsIntlServicesUnderRatifiedConventionArt19_5 := none
      appliesIfrsWithIrrevocableFvociOptionArt19_8 := none
      participationSaleOrAssignmentOccurredArt19_8 := none
      art23LitIExemptionMetAtSaleDateArt19_8 := none
      fvociCreditReserveBalanceLei := none, fvociDebitReserveBalanceLei := none }
    (evalArt19FiscalResultErrorsInventoryRegisterAndFvoci (f 2024)).map (·.status) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (evalArt19FiscalResultErrorsInventoryRegisterAndFvoci (f 2026)).map (·.applicableAdjustmentYearArt19_3) =
      .value (some 2023) := by
  decide +kernel

theorem art13_19_missing_facts_examples :
    (evalArt13And14CitTaxpayerAndTerritorialScope {
      entityKind := .ownersAssociation_13_2_k
      performsEconomicActivityArt13_2_bc := none, earnsCommonPropertyExploitationIncomeArt13_2_k := none
      cultIncomeUsedForStatutoryReligiousOrSocialPurposesArt13_2_l := none
      worldwideTaxableProfitLei := none
      permanentEstablishmentOrDesignatedPermanentEstablishmentTaxableProfitLei := none
      art12LitHTaxableProfitLei := none
    }).missingFacts = [.inputFact "f_earns_common_property_exploitation_income_art13_2_k" []] ∧
    (evalArt15SpecialNonprofitRulesAndArt18NightVenues {
      checkKind := .nightVenueOrCasinoFloorArt18
      stateAidCompliantArt15_5 := none, art15_1Entity := none
      revenueUsedForStatutoryArt15_1Purpose := none, art15_2Category := none
      art15_2ConditionSatisfied := none, isForestPastureOrHayfieldAssociationArt15_4 := none
      associationHasLegalPersonalityArt15_4 := none, totalListedExemptRevenuesArt15_2Lei := none
      otherEconomicRevenuesLei := none, eurToRonExchangeRate := none
      isNightBarClubDiscoOrCasinoActivityArt18 := none
      realizedViaJointVentureContractArt18 := none
      art18ActivityRevenuesLei := none, art18ActivityTaxableProfitLei := none
    }).missingFacts = [.inputFact "f_is_night_bar_club_disco_or_casino_activity_art18" []] ∧
    (evalArt18s1AnreExclusionAndAssetRetention {
      checkKind := .assetRetentionRecalculationArt18s1_15
      assetInOmfpEligibleCategoryLinkedToActivityArt18s1_12 := none
      regulatedOrLicensedByAnreArt18s1_14 := none
      priorYearAnreEnergyReceiptsLei := none, priorYearTotalVtMinusVsLei := none
      economicUsefulLifeMonths := some 120, monthsRetainedInPatrimony := some 10
      disposalException := some .stolen_c, theftJudicialProofHeldIfStolen := none
    }).missingFacts = [.inputFact "f_theft_judicial_proof_held_if_stolen" []] ∧
    (evalArt19FiscalResultErrorsInventoryRegisterAndFvoci {
      checkKind := .inventoryDisposalMethodArt19_4
      ytdAccountingRevenuesLei := none, ytdAccountingExpensesLei := none
      ytdNonTaxableRevenuesLei := none, ytdFiscalDeductionsLei := none
      ytdNonDeductibleExpensesLei := none, ytdRevenueLikeItemsLei := none
      ytdExpenseLikeItemsLei := none, ytdRecoveredPriorLossLei := none
      recordedInFiscalEvidenceRegisterArt19_7 := none
      errorChannelArt19_3 := none, errorYear := none, correctionYear := none
      inventoryMethodArt19_4 := none, performsIntlServicesUnderRatifiedConventionArt19_5 := none
      appliesIfrsWithIrrevocableFvociOptionArt19_8 := none
      participationSaleOrAssignmentOccurredArt19_8 := none
      art23LitIExemptionMetAtSaleDateArt19_8 := none
      fvociCreditReserveBalanceLei := none, fvociDebitReserveBalanceLei := none
    }).map (·.missingFacts) = .value [.inputFact "f_inventory_method_art19_4" []] := by
  decide +kernel

end RoFiscal.Articles.Art13_19
