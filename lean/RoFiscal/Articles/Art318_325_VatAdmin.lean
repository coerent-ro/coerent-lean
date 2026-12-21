-- ABOUTME: Verified Fiscal Code Title VII VAT administration, other documents, VAT ledgers, platform registers, VAT return D300, and D390 recapitulative statement (Arts. 318, 320, 321, 321^1, 323, 325).
-- ABOUTME: Pins every modeled leaf, leaves the D390 day to the ANAF order (Art. 325(2)) and the registration waivers to the norms (Art. 318(3)), and guards deadlines by the 2025-2032 holiday table.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T08
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art318_325_VatAdmin

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (following25WorkingDay)

/-!
## 0. Pinned Statutory Leaves & Shared Deadline Helpers
-/

/-- The 39 leaves of Arts. 318, 320, 321, 321^1, 323 and 325, then the leaves they decide by reference. -/
def art318_325_cites : List Cite := [
  { art := 31800, para :=  100, textSha := 0x4264c9543d09c0e09a9f422d2c956ea7ddfdf39e8d44bd0c74c64e43029f22c7 }, -- Art. 318(1)
  { art := 31800, para :=  200, textSha := 0x5a55b2369d534b15900de2d0d92ea7200dd8383c6b19b6a672df08d9d49b790c }, -- Art. 318(2)
  { art := 31800, para :=  300, textSha := 0xa0a7ece5ec4dcf62ce76a18ae76e5a41f4243abfc12a882ae99a37ab69bea2d5 }, -- Art. 318(3)
  { art := 31800, para :=  400, textSha := 0x007832053c2827d5e6884f22538560fbc8886eb8a9e5fad26a63b451abb62031 }, -- Art. 318(4)
  { art := 32000, para :=  100, textSha := 0xf90501a1487c5b947f08bb37017a041321d052515864b2983adce5747e6b7b97 }, -- Art. 320(1)
  { art := 32000, para :=  200, textSha := 0xb0213e8ece50380f3ee5f5d22729f194ac5dd53706f66587cb3d36f3ecb67cb7 }, -- Art. 320(2)
  { art := 32000, para :=  300, textSha := 0xddce870c1313903897d335b3a7a4c2b6503762f1325f0225bddf94db663a9c4f }, -- Art. 320(3)
  { art := 32000, para :=  400, textSha := 0xc641745d77741158534c4c360a996dd07cacc8766722dabb3dc5fb20ec0fc1e2 }, -- Art. 320(4)
  { art := 32000, para :=  500, textSha := 0x038a2002ec8e2dffc9025155f8517d2979246d730d1bcac9904a0bc4c6f07fff }, -- Art. 320(5)
  { art := 32000, para :=  600, textSha := 0x59d6f693e3b69fb405d1112bce9b0a36f648d5252ddfef90f0ce9bf074002b49 }, -- Art. 320(6)
  { art := 32000, para :=  700, textSha := 0xb04b1cc784a3ce50d4a36cb0b9429851d2a35730ff647ef1953c20b51b2126ae }, -- Art. 320(7)
  { art := 32000, para :=  800, textSha := 0x5e1069ce51f196db198844083d7aa4b2212952e8d6691bbf6d2c382a24f82c6c }, -- Art. 320(8)
  { art := 32000, para :=  900, textSha := 0xa2b87f4eac8c1281de04e5c24ffe67ef10dbb31b14aa9d2ede16e5206e7964b2 }, -- Art. 320(9)
  { art := 32000, para := 1000, textSha := 0xb3db087f53bd714c290f6288466326e9f41c459cbefa85f76fc27eece3cff77c }, -- Art. 320(10)
  { art := 32000, para := 1100, textSha := 0xd1b5ce9836a2b9c5ff67ef3f2f4f21cf5e590df867327a0b02944252fe027abf }, -- Art. 320(11)
  { art := 32000, para := 1200, textSha := 0x90cf5fd66fc37f9f7ac1546a56acae49764ba366e9704244ac9b0a86400215b6 }, -- Art. 320(12)
  { art := 32100, para :=  100, textSha := 0xf7a269aee66b0ea7e3e0cf56db66aec404099b24c2322df4eca138cdb1793f2a }, -- Art. 321(1)
  { art := 32100, para :=  101, textSha := 0xaa21fdb43e18d63b545c8c889b198afa467b41cb268a4cecac7685b99c26cc8a }, -- Art. 321(1^1)
  { art := 32100, para :=  200, textSha := 0x7480a3283e3d0b92efd12efe079066130de503a41f50d5b4f4dd4cca8a7d8a14 }, -- Art. 321(2)
  { art := 32100, para :=  300, textSha := 0x1a0e706d62765f8ebe7d9b9982d756e83d4246f814402e3fdd212730adfb8b6f }, -- Art. 321(3)
  { art := 32100, para :=  400, textSha := 0x9806b21dafbc32273df780b3eebfaa976054ab28afa56f897506daff94f427b7 }, -- Art. 321(4)
  { art := 32100, para :=  500, textSha := 0x77b2dbf2f9c5b86d43166100a4200194084772c48a6dd458c78ca37f63264f46 }, -- Art. 321(5)
  { art := 32100, para :=  600, textSha := 0x37a384ce0ac9c152f927e2219e192cfb5ed2b48adbff05ca8470c2b450fc1172 }, -- Art. 321(6)
  { art := 32100, para :=  700, textSha := 0x0396c45481394c5a756c16de0d2cabcb673d67b8054c0098f470d703e1ef900d }, -- Art. 321(7)
  { art := 32101, para :=  100, textSha := 0xd851b58223630af263e71880edd5219876177da9183a70ebf096d67354700ce1 }, -- Art. 321^1(1)
  { art := 32101, para :=  200, textSha := 0x254aec21aa16aca5fb58dff7fbb00cb6d13b887ab8726b5b8ff5c4f38b8447b5 }, -- Art. 321^1(2)
  { art := 32101, para :=  300, textSha := 0x3a4bae8c588ca5f142ebb0320b534dce6e87c4ef467e7b072b900f26a9cdcd39 }, -- Art. 321^1(3)
  { art := 32101, para :=  400, textSha := 0x1b9f13a1ae8a1ec996adc9966c97fad2f46887ffaac7348f5147ac020048149b }, -- Art. 321^1(4)
  { art := 32300, para :=  100, textSha := 0xe887e72d58efbde1435849a253f7badcb52559f2ee0554acadaf505233f25aae }, -- Art. 323(1)
  { art := 32300, para :=  200, textSha := 0x015060d8a75814742d1956730e8cccf3552814359d8979fd6c2f72caac6ec698 }, -- Art. 323(2)
  { art := 32300, para :=  300, textSha := 0x87050a01bf58c4f64c6343cccdf4aada522ce5c773a39347860a834cd630c8c0 }, -- Art. 323(3)
  { art := 32300, para :=  400, textSha := 0xdcd1b36ff629d920aa63aa1d362af2e413ffab625d2cfc5a37d12d27211d8cf9 }, -- Art. 323(4)
  { art := 32500, para :=  100, textSha := 0x129c815ae33ffaa1dcaf939fb859cf1cb83e5ce1d298fd1a4b54ea2deec9f1b8 }, -- Art. 325(1)
  { art := 32500, para :=  101, textSha := 0x845562a81639b5c9b289f9ceef2a0e686a0a73267dddf0cc484fa487613c6eb7 }, -- Art. 325(1^1)
  { art := 32500, para :=  102, textSha := 0x9613154c6c47add9ff7f93a897398cb9e0537979dbe1f6c0682aec5a5c95247a }, -- Art. 325(1^2)
  { art := 32500, para :=  200, textSha := 0x5087dbf75cd83931237841873808615e761f2aebd542212af28757abdbc0ed43 }, -- Art. 325(2)
  { art := 32500, para :=  201, textSha := 0x347d83c9641a91523d42ea9b965f85034c9ef1e30083a3b2b782ad21dc4c33a0 }, -- Art. 325(2^1)
  { art := 32500, para :=  300, textSha := 0x5d91fba28dbc90a882b3e958f93525a2e6577e11afbcfbbe178b9dfc064b1fae }, -- Art. 325(3)
  { art := 32500, para :=  400, textSha := 0xab2b181f408675ac57328aa337d020bc211053f48d46de87f5ea7b78abafbd1f }, -- Art. 325(4)
  { art := 27000, para :=  700, textSha := 0x874888f3f0a142d2cddc5022df716be86f8dafb6147f94135ab34fdd309e3053 }, -- Art. 270(7)
  { art := 27001, para :=  100, textSha := 0x091511ef219a584e40c833b3ed5a63ce12a85bfbcd0a24f4a8afb85b4ffa1881 }, -- Art. 270^1(1)
  { art := 27001, para :=  200, textSha := 0xa244c1c9803c1df9b773bd16511b09cc81258d3f617a70853d4c8a43928cbc5b }, -- Art. 270^1(2)
  { art := 27100, para :=  600, textSha := 0x67e7e5a3c719798610e20952db51e35675e6adfecd967077acc90df3ba5376e2 }, -- Art. 271(6)
  { art := 28700, para :=    0, textSha := 0xf795d39941f15c5c3096a2506a5da39f2b1de3b354b216f4e5415718accff77b }, -- Art. 287
  { art := 30100, para :=  200, textSha := 0x74c59cc5a2f3d93adb9b552f98c187fbb12f4892b8dc85625b85ac4ed33c0295 }, -- Art. 301(2)
  { art := 30700, para :=  200, textSha := 0x496f438804db50d333220cf43ce0d5e0aa03223d451ae9010bc2dddeecec4bed }, -- Art. 307(2)
  { art := 30700, para :=  300, textSha := 0x48bfd64c93900ac562d28bfb1fbab237bdcb4c22f4c2c0dd1f0a1ec539676a55 }, -- Art. 307(3)
  { art := 30700, para :=  400, textSha := 0xcf3234cf7b8105a28946b4d0525505d59287a33b5b7cf79f8058fda2c846c85a }, -- Art. 307(4)
  { art := 30700, para :=  500, textSha := 0x25198227722bc49c5bec84091ce213fc187fefbc04ea71d0d5a5d285ce7d01cf }, -- Art. 307(5)
  { art := 30700, para :=  600, textSha := 0xbcb60543874e6b2bef1597deeb5a0476608868688651743cbb47a06106b5a77e }, -- Art. 307(6)
  { art := 30800, para :=  100, textSha := 0x21c21f77f6df3d23cb962329c0fe1bbb943aa0f8f37ec62428ed215282ffcd35 }, -- Art. 308(1)
  { art := 31000, para :=  602, textSha := 0xe75d3cd7c49c0a8b59b21a8cdd438dab971de47ce7bdd555e02afa5440d2ea6f }, -- Art. 310(6^2)
  { art := 31000, para :=  603, textSha := 0x253b1cd0e203bac32c1f6f3d086ca610c70f8e931267067886b3cfe41134d45b }, -- Art. 310(6^3)
  { art := 31900, para :=  900, textSha := 0xefaab57b93ed070880207a979d654e30c1719c116ee435683bbbe4c74f4a0f59 }, -- Art. 319(9)
  { art := 33000, para :=  200, textSha := 0xc24953b2448395a196ced3cbbe34e6fec08667b25e2f4644ea1fd25ad1d935ae }  -- Art. 330(2)
]

theorem art318_325_cites_fresh :
    art318_325_cites.length = 55 ∧
    art318_325_cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    (art318_325_cites.map (fun c => (c.art, c.para))).Nodup := by
  decide +kernel

/-- Flipping the lowest bit of any pinned digest makes that citation stale. -/
theorem art318_325_cites_catch_mutation :
    art318_325_cites.all (fun c =>
      !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-- Conjunction over facts that may be unstated: one refuted condition settles it. -/
private def both (a b : Option Bool) : Option Bool :=
  if a == some false || b == some false then some false
  else if a == some true && b == some true then some true
  else none

/-- Disjunction over facts that may be unstated: one established condition settles it. -/
private def either (a b : Option Bool) : Option Bool :=
  if a == some true || b == some true then some true
  else if a == some false && b == some false then some false
  else none

private def invalidPeriod (year month : Option Nat) : Bool :=
  year == some 0 || month.any (fun m => m < 1 || m > 12)

private def invalidPeriodBlocker : Blocker := .outOfScope 32001

/-- A day of the month after `year`-`month`, moved to the next working day (CPF Art. 75, CPC Art. 181(2)). -/
def followingMonthWorkingDay (year month day : Nat) : Verdict Day :=
  let nextYear : Int := if month == 12 then (year : Int) + 1 else year
  let nextMonth : Nat := if month == 12 then 1 else month + 1
  if invalidPeriod (some year) (some month) then .blocked invalidPeriodBlocker
  else if !validDate nextYear nextMonth day then .blocked (.outOfScope 32503)
  else RoFiscal.Procedure.CpfBridge.evalNextWorkingDayVerdict (ymd nextYear nextMonth day)

/-- Why a deadline date is or is not given. -/
inductive VatDeadlineStatus where
  | determined
  | setByAnafOrderDayNotSuppliedArt325_2
  | outsideHolidayTable2025To2032
  | notApplicable
  | undeterminedNeedsEvidence
  deriving Repr, DecidableEq

/-- Adds a deadline to a finding. A date beyond the holiday table keeps the finding without a date. -/
private def withDeadline {α : Type} (deadline : Verdict Day)
    (result : Option Day → VatDeadlineStatus → α) : Verdict α :=
  match deadline with
  | .value day => .value (result (some day) .determined)
  | .blocked (.missing _) => .value (result none .outsideHolidayTable2025To2032)
  | .blocked why => .blocked why
  | .ask q yes no => .ask q (withDeadline yes result) (withDeadline no result)

/-!
## 1. Article 318(1), (2), (4) — VAT ID Prefixes, Post-Deregistration Liability & VAT Code Communication
(`fiscal_code:318(3)` is a pure delegation to methodological norms and remains honestly `unimplemented`.)
-/

inductive Art318VatPrefix where
  | roRomaniaIso3166Art318_1
  | standardOtherEuMemberStateIso3166
  | elGreeceAlternativeArt318_1
  | xiNorthernIrelandGoodsArt318_1
  | gbUnitedKingdomNonEu
  | otherNonEuOrInvalidPrefix
  deriving Repr, DecidableEq

inductive Art318RegistrationRegime where
  | normalArt316Registrant
  | specialArt317Registrant
  | unregistered
  deriving Repr, DecidableEq

inductive Art318CounterpartyScenario where
  | supplierWhereRecipientLiableUnderArt307_2_to_6Or308
  | euTaxableCustomerReverseChargeServicesArt307_2Equiv
  | otherTransactionOutsideArt318_4_b
  deriving Repr, DecidableEq

inductive Art318Track where
  | vatPrefixValidationArt318_1
      (vatPrefix : Option Art318VatPrefix)
  | deregistrationLiabilityAndReregistrationArt318_2
      (vatRegistrationWasCancelled : Option Bool)
      (actionOccurredBeforeCancellationDate : Option Bool)
      (statutoryRegistrationConditionsSubsequentlyMet : Option Bool)
  | vatCodeCommunicationDutyArt318_4
      (registrationRegime : Option Art318RegistrationRegime)
      (counterpartyScenario : Option Art318CounterpartyScenario)
  deriving Repr, DecidableEq

structure Art318Facts where
  track : Art318Track
  deriving Repr, DecidableEq

inductive Art318OutcomeStatus where
  | validRomaniaRoPrefixArt318_1
  | validEuMemberStateElOrXiPrefixArt318_1
  | invalidOrNonEuVatPrefixArt318_1
  | liabilityForPriorActsSurvivesCancellationArt318_2
  | mustRequestRegistrationDespiteCancellationArt318_2
  | liabilityForPriorActsSurvivesAndMustRequestRegistrationArt318_2
  | noPriorActAndRegistrationConditionsNotMetArt318_2
  | notCancelledNoArt318_2Trigger
  | mustCommunicateVatCodeToAllPartnersArt318_4_a
  | mustCommunicateArt317VatCodeForSpecifiedCrossBorderOrLiabilityArt318_4_b
  | noArt318_4DutyToCommunicateVatCode
  | needsEvidence
  deriving Repr, DecidableEq

structure Art318Result where
  outcomeStatus : Art318OutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art318MissingFacts (f : Art318Facts) : List FactKey :=
  match f.track with
  | .vatPrefixValidationArt318_1 vatPrefix =>
      if vatPrefix.isNone then [.inputFact "f_track_vat_prefix_validation_art318_1_vat_prefix" []] else []
  | .deregistrationLiabilityAndReregistrationArt318_2 cancelled priorAct mustRegister =>
      (if cancelled.isNone then [.inputFact "f_track_deregistration_liability_and_reregistration_art318_2_vat_registration_was_cancelled" []] else []) ++
      (if priorAct.isNone then [.inputFact "f_track_deregistration_liability_and_reregistration_art318_2_action_occurred_before_cancellation_date" []] else []) ++
      (if mustRegister.isNone then [.inputFact "f_track_deregistration_liability_and_reregistration_art318_2_statutory_registration_conditions_subsequently_met" []] else [])
  | .vatCodeCommunicationDutyArt318_4 regime scenario =>
      (if regime.isNone then [.inputFact "f_track_vat_code_communication_duty_art318_4_registration_regime" []] else []) ++
      (if regime == some .specialArt317Registrant && scenario.isNone then
        [.inputFact "f_track_vat_code_communication_duty_art318_4_counterparty_scenario" []]
       else [])

/-- Evaluates Art. 318(1) VAT ID prefixes (`RO`, ISO 3166-1 alpha-2 EU codes, Greek `EL`, Northern Ireland `XI`),
    Art. 318(2) survival of liability for pre-cancellation acts and of the duty to request registration, and
    Art. 318(4)(a)-(b) VAT code communication. An Art. 316 registrant communicates the code to every partner. -/
def evalArt318VatPrefixDeregistrationAndCodeCommunication (f : Art318Facts) :
    Verdict Art318Result :=
  match f.track with
  | .vatPrefixValidationArt318_1 none => .value ⟨.needsEvidence, art318MissingFacts f⟩
  | .vatPrefixValidationArt318_1 (some pfx) =>
      match pfx with
      | .roRomaniaIso3166Art318_1 => .value ⟨.validRomaniaRoPrefixArt318_1, []⟩
      | .standardOtherEuMemberStateIso3166
      | .elGreeceAlternativeArt318_1
      | .xiNorthernIrelandGoodsArt318_1 => .value ⟨.validEuMemberStateElOrXiPrefixArt318_1, []⟩
      | .gbUnitedKingdomNonEu | .otherNonEuOrInvalidPrefix =>
          .value ⟨.invalidOrNonEuVatPrefixArt318_1, []⟩
  | .deregistrationLiabilityAndReregistrationArt318_2 cancelled priorAct mustRegister =>
      match cancelled, priorAct, mustRegister with
      | some false, _, _ => .value ⟨.notCancelledNoArt318_2Trigger, []⟩
      | some true, some true, some true =>
          .value ⟨.liabilityForPriorActsSurvivesAndMustRequestRegistrationArt318_2, []⟩
      | some true, some true, some false => .value ⟨.liabilityForPriorActsSurvivesCancellationArt318_2, []⟩
      | some true, some false, some true => .value ⟨.mustRequestRegistrationDespiteCancellationArt318_2, []⟩
      | some true, some false, some false => .value ⟨.noPriorActAndRegistrationConditionsNotMetArt318_2, []⟩
      | _, _, _ => .value ⟨.needsEvidence, art318MissingFacts f⟩
  | .vatCodeCommunicationDutyArt318_4 regime scenario =>
      match regime, scenario with
      | some .unregistered, _ => .value ⟨.noArt318_4DutyToCommunicateVatCode, []⟩
      | some .normalArt316Registrant, _ => .value ⟨.mustCommunicateVatCodeToAllPartnersArt318_4_a, []⟩
      | some .specialArt317Registrant, some .supplierWhereRecipientLiableUnderArt307_2_to_6Or308
      | some .specialArt317Registrant, some .euTaxableCustomerReverseChargeServicesArt307_2Equiv =>
          .value ⟨.mustCommunicateArt317VatCodeForSpecifiedCrossBorderOrLiabilityArt318_4_b, []⟩
      | some .specialArt317Registrant, some .otherTransactionOutsideArt318_4_b =>
          .value ⟨.noArt318_4DutyToCommunicateVatCode, []⟩
      | _, _ => .value ⟨.needsEvidence, art318MissingFacts f⟩

/-!
## 2. Article 320(1)–(4) — Recipient Self-Invoicing for Missing Invoices, Advances, Base Adjustments & Cross-References
-/

inductive Art320SelfInvoiceTrack where
  | missingSupplierInvoiceOrAdvanceArt320_1_2_4
      (liableUnderArt307_2_to_4_6 : Option Bool)
      (liableUnderArt308Ica : Option Bool)
      (inPossessionOfSupplierInvoice : Option Bool)
      (isAdvancePaymentNotFinalEvent : Option Bool)
      (chargeableEventOccurredInSameMonthAsAdvance : Option Bool)
      (eventOrAdvanceYear : Option Nat)
      (eventOrAdvanceMonth : Option Nat)
      (supplierInvoiceLaterReceived : Option Bool)
      (reciprocalCrossReferencesRecordedArt320_4 : Option Bool)
  | correctiveSelfInvoiceForBaseAdjustmentArt320_3
      (isArt287_a_b_c_or_eAdjustmentEvent : Option Bool)
      (liableUnderArt307_2_to_4_6OrArt331 : Option Bool)
      (supplierIssuedArt330_2CorrectionInvoice : Option Bool)
      (adjustmentEventYear : Option Nat)
      (adjustmentEventMonth : Option Nat)
  deriving Repr, DecidableEq

structure Art320SelfInvoiceFacts where
  track : Art320SelfInvoiceTrack
  deriving Repr, DecidableEq

inductive Art320SelfInvoiceOutcomeStatus where
  | mustSelfInvoiceBy15thOfFollowingMonthArt320_1
  | mustSelfInvoiceAdvanceBy15thOfFollowingMonthArt320_2
  | advanceSameMonthExceptionGovernedByArt320_1
  | mustIssueCorrectiveSelfInvoiceForBaseAndVatAdjustmentArt320_3
  | noSelfInvoiceRequiredSupplierInvoiceHeldOrOutsideScope
  | missingReciprocalCrossReferencesOnInvoiceAndSelfInvoiceArt320_4
  | crossReferencesCompliantArt320_4
  | needsEvidence
  deriving Repr, DecidableEq

structure Art320SelfInvoiceResult where
  outcomeStatus : Art320SelfInvoiceOutcomeStatus
  selfInvoiceDeadline : Option Day
  selfInvoiceDeadlineStatus : VatDeadlineStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art320SelfInvoiceMissingFacts (f : Art320SelfInvoiceFacts) : List FactKey :=
  match f.track with
  | .missingSupplierInvoiceOrAdvanceArt320_1_2_4 liable307 liable308 held advance sameMonth year month later xref =>
      (if held.isNone then [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_in_possession_of_supplier_invoice" []] else []) ++
      (if held == some true && later.isNone then
        [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_supplier_invoice_later_received" []]
       else []) ++
      (if held == some false || later == some true then
        (if (held == some false || liable307 != some true) && advance.isNone then
          [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_is_advance_payment_not_final_event" []]
         else []) ++
        (if liable307.isNone then
          [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_liable_under_art307_2_to_4_6" []]
         else []) ++
        (if advance == some false && liable307 != some true && liable308.isNone then
          [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_liable_under_art308_ica" []]
         else [])
       else []) ++
      (if held == some true && later == some true then
        if xref.isNone then [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_reciprocal_cross_references_recorded_art320_4" []] else []
       else if held == some false then
        (if advance == some true && sameMonth.isNone then
          [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_chargeable_event_occurred_in_same_month_as_advance" []]
         else []) ++
        (if year.isNone then [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_event_or_advance_year" []] else []) ++
        (if month.isNone then [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_event_or_advance_month" []] else [])
       else [])
  | .correctiveSelfInvoiceForBaseAdjustmentArt320_3 adjustment liable correctionHeld year month =>
      (if adjustment.isNone then [.inputFact "f_track_corrective_self_invoice_for_base_adjustment_art320_3_is_art287_a_b_c_or_e_adjustment_event" []] else []) ++
      (if liable.isNone then [.inputFact "f_track_corrective_self_invoice_for_base_adjustment_art320_3_liable_under_art307_2_to_4_6_or_art331" []] else []) ++
      (if correctionHeld.isNone then [.inputFact "f_track_corrective_self_invoice_for_base_adjustment_art320_3_supplier_issued_art330_2_correction_invoice" []] else []) ++
      (if year.isNone then [.inputFact "f_track_corrective_self_invoice_for_base_adjustment_art320_3_adjustment_event_year" []] else []) ++
      (if month.isNone then [.inputFact "f_track_corrective_self_invoice_for_base_adjustment_art320_3_adjustment_event_month" []] else [])

private def selfInvoiceBy15th (status : Art320SelfInvoiceOutcomeStatus) (year month : Option Nat)
    (missing : List FactKey) :
    Verdict Art320SelfInvoiceResult :=
  match year, month with
  | some y, some m => withDeadline (followingMonthWorkingDay y m 15) (fun day why => ⟨status, day, why, []⟩)
  | _, _ => .value ⟨.needsEvidence, none, .undeterminedNeedsEvidence, missing⟩

/-- Evaluates Art. 320(1) missing-invoice self-invoicing, Art. 320(2) advance self-invoicing with the
    same-month chargeable-event exception, Art. 320(3) corrective self-invoicing for Art. 287(a)-(c),(e)
    adjustments, and Art. 320(4) reciprocal cross-referencing upon later receipt of the supplier invoice.
    Advances on intra-Community acquisitions (Art. 308) fall outside Art. 320(2). -/
def evalArt320SelfInvoicingAndAdjustmentDeadlines (f : Art320SelfInvoiceFacts) :
    Verdict Art320SelfInvoiceResult :=
  let needs : Verdict Art320SelfInvoiceResult :=
    .value ⟨.needsEvidence, none, .undeterminedNeedsEvidence, art320SelfInvoiceMissingFacts f⟩
  let noDuty : Verdict Art320SelfInvoiceResult :=
    .value ⟨.noSelfInvoiceRequiredSupplierInvoiceHeldOrOutsideScope, none, .notApplicable, []⟩
  match f.track with
  | .missingSupplierInvoiceOrAdvanceArt320_1_2_4 liable307 liable308 held advance sameMonth year month later xref =>
      let finalLiability := either liable307 liable308
      let liable :=
        match advance with
        | some true => liable307
        | some false => finalLiability
        | none => if finalLiability == liable307 then liable307 else none
      if invalidPeriod year month then .blocked invalidPeriodBlocker
      else if held == some false && later == some true then .blocked (.conflict 32004 32004)
      else if liable == some false then noDuty
      else
        match held, later with
        | none, _ | some true, none => needs
        | some true, some false => noDuty
        | some true, some true =>
            match liable, xref with
            | some true, some true => .value ⟨.crossReferencesCompliantArt320_4, none, .notApplicable, []⟩
            | some true, some false =>
                .value ⟨.missingReciprocalCrossReferencesOnInvoiceAndSelfInvoiceArt320_4, none, .notApplicable, []⟩
            | _, _ => needs
        | some false, _ =>
            match liable, advance, sameMonth with
            | some true, some false, _ =>
                selfInvoiceBy15th .mustSelfInvoiceBy15thOfFollowingMonthArt320_1 year month (art320SelfInvoiceMissingFacts f)
            | some true, some true, some true =>
                selfInvoiceBy15th .advanceSameMonthExceptionGovernedByArt320_1 year month (art320SelfInvoiceMissingFacts f)
            | some true, some true, some false =>
                selfInvoiceBy15th .mustSelfInvoiceAdvanceBy15thOfFollowingMonthArt320_2 year month (art320SelfInvoiceMissingFacts f)
            | _, _, _ => needs
  | .correctiveSelfInvoiceForBaseAdjustmentArt320_3 adjustment liable correctionHeld year month =>
      if invalidPeriod year month then .blocked invalidPeriodBlocker
      else
        match both (both adjustment liable) (correctionHeld.map not) with
        | some false => noDuty
        | none => needs
        | some true =>
            selfInvoiceBy15th .mustIssueCorrectiveSelfInvoiceForBaseAndVatAdjustmentArt320_3 year month (art320SelfInvoiceMissingFacts f)

/-!
## 3. Article 320(5)–(12) — Testing/Conformity/Consignment/Call-Off Documents & Art. 320(12) Asset Transfer Document
-/

inductive Art320SpecialStockKind where
  | testingOrConformityCheck
  | consignmentOrCallOffStock
  deriving Repr, DecidableEq

inductive Art320SpecialDocTrack where
  | testingConsignmentOrCallOffArt320_5_to_11
      (stockKind : Option Art320SpecialStockKind)
      (supplierEstablishedInRomania : Option Bool)
      (dispatchedFromRomaniaToOtherEuMs : Option Bool)
      (simplificationMeasuresApply : Option Bool)
      (recipientIsTaxablePersonReceivingInRomania : Option Bool)
      (movementDocumentCompleteArt320_5_9 : Option Bool)
      (goodsReturnedPartiallyOrFully : Option Bool)
      (returnDocumentCompleteArt320_6_10 : Option Bool)
      (ownershipTransferredToRecipient : Option Bool)
      (invoiceReferencesDocumentsArt320_7_10 : Option Bool)
  | assetTransferDocumentArt320_12
      (isArt270_7OrArt271_6AssetTransfer : Option Bool)
      (eachPartyReceivesCopy : Option Bool)
      (hasSequentialNumberIssueAndTransferDatesArt320_12_a_b : Option Bool)
      (hasPartyDetailsAndArt316VatIdsArt320_12_c : Option Bool)
      (hasExactDescriptionAndTransferValueArt320_12_d_e : Option Bool)
  deriving Repr, DecidableEq

structure Art320SpecialDocFacts where
  track : Art320SpecialDocTrack
  deriving Repr, DecidableEq

inductive Art320SpecialDocOutcomeStatus where
  | exemptDocsMustSelfInvoiceTransferUnderArt319_9Art320_8
  | supplierDocumentsCompliantArt320_5_6_7
  | supplierDocumentsNonCompliantArt320_5_6_7
  | roRecipientDocumentsCompliantArt320_9_10
  | roRecipientDocumentsCompliantUnderSimplificationArt320_9_10_11
  | roRecipientDocumentsNonCompliantArt320_9_10
  | nonEstablishedSupplierExemptNoRoRecipientArt320_9
  | noRoRecipientDocDutyNoSimplificationAppliesArt320_11
  | assetTransferDocumentCompleteArt320_12
  | assetTransferDocumentIncompleteOrMissingCopyArt320_12
  | notAnArt270_7Or271_6AssetTransfer
  | needsEvidence
  deriving Repr, DecidableEq

structure Art320SpecialDocResult where
  outcomeStatus : Art320SpecialDocOutcomeStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art320SpecialDocMissingFacts (f : Art320SpecialDocFacts) : List FactKey :=
  match f.track with
  | .testingConsignmentOrCallOffArt320_5_to_11 kind established toOtherEu simplified roRecipient
      movementDoc returned returnDoc owned invoiceRefs =>
      (if kind.isNone then [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_stock_kind" []] else []) ++
      (if established.isNone then [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_supplier_established_in_romania" []] else []) ++
      (if kind == some .consignmentOrCallOffStock then
        (if toOtherEu.isNone then [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_dispatched_from_romania_to_other_eu_ms" []] else []) ++
        (if (toOtherEu == some true || established == some false) && simplified.isNone then
          [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_simplification_measures_apply" []]
         else [])
       else []) ++
      (if established == some false && roRecipient.isNone then
        [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_recipient_is_taxable_person_receiving_in_romania" []]
       else []) ++
      (if established.isSome then
        (if movementDoc.isNone then [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_movement_document_complete_art320_5_9" []] else []) ++
        (if returnDoc != some true && returned.isNone then
          [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_goods_returned_partially_or_fully" []]
         else []) ++
        (if returned == some true && returnDoc.isNone then
          [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_return_document_complete_art320_6_10" []]
         else []) ++
        (if invoiceRefs != some true && owned.isNone then
          [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_ownership_transferred_to_recipient" []]
         else []) ++
        (if owned == some true && invoiceRefs.isNone then
          [.inputFact "f_track_testing_consignment_or_call_off_art320_5_to_11_invoice_references_documents_art320_7_10" []]
         else [])
       else [])
  | .assetTransferDocumentArt320_12 isTransfer copies numberAndDates parties descriptionAndValue =>
      (if isTransfer.isNone then [.inputFact "f_track_asset_transfer_document_art320_12_is_art270_7_or_art271_6_asset_transfer" []] else []) ++
      (if copies.isNone then [.inputFact "f_track_asset_transfer_document_art320_12_each_party_receives_copy" []] else []) ++
      (if numberAndDates.isNone then [.inputFact "f_track_asset_transfer_document_art320_12_has_sequential_number_issue_and_transfer_dates_art320_12_a_b" []] else []) ++
      (if parties.isNone then [.inputFact "f_track_asset_transfer_document_art320_12_has_party_details_and_art316_vat_ids_art320_12_c" []] else []) ++
      (if descriptionAndValue.isNone then [.inputFact "f_track_asset_transfer_document_art320_12_has_exact_description_and_transfer_value_art320_12_d_e" []] else [])

/-- Evaluates Art. 320(5)-(11) and Art. 320(12). Consignment or call-off goods sent from Romania to a Member
    State without simplification need a transfer self-invoice instead of documents (Art. 320(8)), whoever the
    supplier is. Otherwise an established supplier documents the movement, any return, and the ownership
    invoice (Art. 320(5)-(7)). A supplier not established in Romania is exempt, and the Romanian taxable
    recipient documents them instead (Art. 320(9)-(10)), for consignment or call-off stock only under
    simplification measures (Art. 320(11)). -/
def evalArt320SpecialStockAndAssetTransferDocuments (f : Art320SpecialDocFacts) :
    Verdict Art320SpecialDocResult :=
  match f.track with
  | .testingConsignmentOrCallOffArt320_5_to_11 none _ _ _ _ _ _ _ _ _ => .value ⟨.needsEvidence, art320SpecialDocMissingFacts f⟩
  | .testingConsignmentOrCallOffArt320_5_to_11 (some kind) established toOtherEu simplified roRecipient
      movementDoc returned returnDoc owned invoiceRefs =>
      let isStock := kind == .consignmentOrCallOffStock
      let documents :=
        both movementDoc (both (either (returned.map not) returnDoc) (either (owned.map not) invoiceRefs))
      let judge (compliant nonCompliant : Art320SpecialDocOutcomeStatus) : Verdict Art320SpecialDocResult :=
        match documents with
        | some true => .value ⟨compliant, []⟩
        | some false => .value ⟨nonCompliant, []⟩
        | none => .value ⟨.needsEvidence, art320SpecialDocMissingFacts f⟩
      if toOtherEu == some true && roRecipient == some true then .blocked (.conflict 32009 32009)
      else
        match (if isStock then both toOtherEu (simplified.map not) else some false), established with
        | some true, _ => .value ⟨.exemptDocsMustSelfInvoiceTransferUnderArt319_9Art320_8, []⟩
        | none, _ | some false, none => .value ⟨.needsEvidence, art320SpecialDocMissingFacts f⟩
        | some false, some true =>
            judge .supplierDocumentsCompliantArt320_5_6_7 .supplierDocumentsNonCompliantArt320_5_6_7
        | some false, some false =>
            if roRecipient == some false then .value ⟨.nonEstablishedSupplierExemptNoRoRecipientArt320_9, []⟩
            else if isStock && simplified == some false then
              .value ⟨.noRoRecipientDocDutyNoSimplificationAppliesArt320_11, []⟩
            else if roRecipient.isNone || (isStock && simplified.isNone) then .value ⟨.needsEvidence, art320SpecialDocMissingFacts f⟩
            else
              judge
                (if isStock then .roRecipientDocumentsCompliantUnderSimplificationArt320_9_10_11
                 else .roRecipientDocumentsCompliantArt320_9_10)
                .roRecipientDocumentsNonCompliantArt320_9_10
  | .assetTransferDocumentArt320_12 isTransfer copies numberAndDates parties descriptionAndValue =>
      match isTransfer, both (both copies numberAndDates) (both parties descriptionAndValue) with
      | some false, _ => .value ⟨.notAnArt270_7Or271_6AssetTransfer, []⟩
      | some true, some true => .value ⟨.assetTransferDocumentCompleteArt320_12, []⟩
      | some true, some false => .value ⟨.assetTransferDocumentIncompleteOrMissingCopyArt320_12, []⟩
      | _, _ => .value ⟨.needsEvidence, art320SpecialDocMissingFacts f⟩

/-!
## 4. Articles 321(1)–(7) & 321^1(1)–(4) — VAT Ledgers, 27 kW Prosumer Exception, Joint Venture, Call-Off & Platform 10-Year Registers
-/

inductive Art321CallOffRole where
  | transferorArt321_6
  | recipientArt321_7
  deriving Repr, DecidableEq

inductive Art321Track where
  | generalLedgersAndProsumerExceptionArt321_1_to_4
      (isIndividualProsumerOutsideOug44_2008 : Option Bool)
      (suppliesContractedElectricityProvider : Option Bool)
      (installedRenewablePowerTenthsOfKw : Option Nat)
      (taxablePersonEstablishedInRomaniaArt321_1 : Option Bool)
      (vatLiableRegisteredOrIcaAcquirerArt321_2_3 : Option Bool)
      (keepsCompleteRecordsInclNontransferAndReceivedGoodsRegisters : Option Bool)
  | jointVentureArt321_5
      (isNonTaxableJointVentureArt321_5 : Option Bool)
      (isAssociateAccountingForIncomeAndExpenses : Option Bool)
  | callOffStockRegisterArt321_6_7
      (participatesInArt270_1CallOffStock : Option Bool)
      (callOffRole : Option Art321CallOffRole)
      (keepsReg282Art54aCallOffRegister : Option Bool)
  | electronicInterfaceFacilitatorRegisterArt321_1_1_to_4
      (facilitatesEuB2cSupplyTaxableInRoArt321_1_1 : Option Bool)
      (operationYear : Option Nat)
      (keepsReg282Art54cRegisterAndElectronicAvailabilityOnRequest : Option Bool)
  deriving Repr, DecidableEq

structure Art321Facts where
  track : Art321Track
  deriving Repr, DecidableEq

inductive Art321OutcomeStatus where
  | exemptIndividualProsumerUpTo27KwArt321_1_1
  | vatLedgersAndSpecialRegistersCompliantArt321_1_to_4
  | vatLedgersOrRegistersNonCompliantArt321_1_to_4
  | jvVatRightsAndObligationsRestWithAccountingAssociateArt321_5
  | jvOtherAssociateNotVatObligorArt321_5
  | callOffTransferorRegisterCompliantReg282Art54a_1Art321_6
  | callOffTransferorRegisterMissingOrIncompleteArt321_6
  | callOffRecipientRegisterCompliantReg282Art54a_2Art321_7
  | callOffRecipientRegisterMissingOrIncompleteArt321_7
  | platformRegisterRequiredWith10YearRetentionArt321_1
  | platformRegisterNonCompliantArt321_1
  | outsideArt321Or321_1RegisterScope
  | needsEvidence
  deriving Repr, DecidableEq

structure Art321Result where
  outcomeStatus : Art321OutcomeStatus
  platformRegisterRetentionEndDateArt321_1_3 : Option Day
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art321MissingFacts (f : Art321Facts) : List FactKey :=
  match f.track with
  | .generalLedgersAndProsumerExceptionArt321_1_to_4 prosumer contracted power10 established otherDuty records =>
      (if otherDuty.isNone then [.inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_vat_liable_registered_or_ica_acquirer_art321_2_3" []] else []) ++
      (if otherDuty != some true then
        (if established.isNone then [.inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_taxable_person_established_in_romania_art321_1" []] else []) ++
        (if prosumer != some false && contracted != some false then
          (if prosumer.isNone then [.inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_is_individual_prosumer_outside_oug44_2008" []] else []) ++
          (if contracted.isNone then [.inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_supplies_contracted_electricity_provider" []] else []) ++
          (if power10.isNone then [.inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_installed_renewable_power_tenths_of_kw" []] else [])
         else [])
       else []) ++
      (if records.isNone then [.inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_keeps_complete_records_incl_nontransfer_and_received_goods_registers" []] else [])
  | .jointVentureArt321_5 nonTaxableVenture accountingAssociate =>
      (if nonTaxableVenture.isNone then [.inputFact "f_track_joint_venture_art321_5_is_non_taxable_joint_venture_art321_5" []] else []) ++
      (if accountingAssociate.isNone then [.inputFact "f_track_joint_venture_art321_5_is_associate_accounting_for_income_and_expenses" []] else [])
  | .callOffStockRegisterArt321_6_7 participates role register =>
      (if participates.isNone then [.inputFact "f_track_call_off_stock_register_art321_6_7_participates_in_art270_1_call_off_stock" []] else []) ++
      (if role.isNone then [.inputFact "f_track_call_off_stock_register_art321_6_7_call_off_role" []] else []) ++
      (if register.isNone then [.inputFact "f_track_call_off_stock_register_art321_6_7_keeps_reg282_art54a_call_off_register" []] else [])
  | .electronicInterfaceFacilitatorRegisterArt321_1_1_to_4 facilitates year register =>
      (if facilitates.isNone then [.inputFact "f_track_electronic_interface_facilitator_register_art321_1_1_to_4_facilitates_eu_b2c_supply_taxable_in_ro_art321_1_1" []] else []) ++
      (if year.isNone then [.inputFact "f_track_electronic_interface_facilitator_register_art321_1_1_to_4_operation_year" []] else []) ++
      (if register.isNone then [.inputFact "f_track_electronic_interface_facilitator_register_art321_1_1_to_4_keeps_reg282_art54c_register_and_electronic_availability_on_request" []] else [])

/-- Evaluates Art. 321(1)-(4) VAT recordkeeping and the Art. 321(1^1) 27-kilowatt individual prosumer
    exception, Art. 321(5) joint-venture VAT associate allocation, Art. 321(6)-(7) call-off stock
    registers (Reg. (EU) 282/2011 Art. 54a(1)-(2)), and Art. 321^1(1)-(4) electronic-interface
    facilitator registers (Reg. 282/2011 Art. 54b/54c, electronic availability, 10-year retention).
    The prosumer exception derogates from Art. 321(1) only, so Art. 321(2)-(3) records stay due. -/
def evalArt321And321_1VatLedgersProsumerJvCallOffAndPlatforms (f : Art321Facts) :
    Verdict Art321Result :=
  let finding (status : Art321OutcomeStatus) : Verdict Art321Result := .value ⟨status, none, []⟩
  let needs : Verdict Art321Result := .value ⟨.needsEvidence, none, art321MissingFacts f⟩
  match f.track with
  | .generalLedgersAndProsumerExceptionArt321_1_to_4 prosumer contracted power10 established otherDuty records =>
      let exempt := both (both prosumer contracted) (power10.map (fun p => decide (p ≤ 270)))
      let dutyUnder1 := both established (exempt.map not)
      let judge :=
        match records with
        | some true => finding .vatLedgersAndSpecialRegistersCompliantArt321_1_to_4
        | some false => finding .vatLedgersOrRegistersNonCompliantArt321_1_to_4
        | none => needs
      if power10 == some 0 then .blocked (.outOfScope 32102)
      else
        match either dutyUnder1 otherDuty with
        | some true => judge
        | some false =>
            if exempt == some true then finding .exemptIndividualProsumerUpTo27KwArt321_1_1
            else finding .outsideArt321Or321_1RegisterScope
        | none => needs
  | .jointVentureArt321_5 nonTaxableVenture accountingAssociate =>
      match nonTaxableVenture, accountingAssociate with
      | some false, _ => finding .outsideArt321Or321_1RegisterScope
      | some true, some true => finding .jvVatRightsAndObligationsRestWithAccountingAssociateArt321_5
      | some true, some false => finding .jvOtherAssociateNotVatObligorArt321_5
      | _, _ => needs
  | .callOffStockRegisterArt321_6_7 participates role register =>
      match participates, role, register with
      | some false, _, _ => finding .outsideArt321Or321_1RegisterScope
      | some true, some .transferorArt321_6, some true =>
          finding .callOffTransferorRegisterCompliantReg282Art54a_1Art321_6
      | some true, some .transferorArt321_6, some false =>
          finding .callOffTransferorRegisterMissingOrIncompleteArt321_6
      | some true, some .recipientArt321_7, some true =>
          finding .callOffRecipientRegisterCompliantReg282Art54a_2Art321_7
      | some true, some .recipientArt321_7, some false =>
          finding .callOffRecipientRegisterMissingOrIncompleteArt321_7
      | _, _, _ => needs
  | .electronicInterfaceFacilitatorRegisterArt321_1_1_to_4 facilitates year register =>
      match facilitates, year, register with
      | some false, _, _ => finding .outsideArt321Or321_1RegisterScope
      | some true, some 0, _ => .blocked invalidPeriodBlocker
      | some true, some y, some kept =>
          .value ⟨if kept then .platformRegisterRequiredWith10YearRetentionArt321_1
                  else .platformRegisterNonCompliantArt321_1, some (ymd ((y : Int) + 10) 12 31), []⟩
      | _, _, _ => needs

/-!
## 5. Article 323(1)–(4) — VAT Return (D300) Filing Deadline (CPF Art. 75 & Art. 155(2)), Contents, Regularization & Art. 310(6^2) Exemption
-/

structure Art323VatReturnFacts where
  registeredUnderArt316 : Option Bool
  coveredByArt310_6_2ExemptionArt323_4 : Option Bool
  periodEndYear : Option Nat
  periodEndMonth : Option Nat
  includesRequiredDeductibleAndCollectedVatArt323_2 : Option Bool
  hasPriorPeriodErrorsToCorrectArt323_3 : Option Bool
  deriving Repr, DecidableEq

inductive Art323OutcomeStatus where
  | exemptFromFilingD300UnderArt323_4ApplyArt310_6_3
  | notRegisteredUnderArt316NoD300Duty
  | mustFileD300CompleteByDeadlineArt323_1_2
  | mustFileD300PriorErrorsMayUseRegularizationRowsArt323_3
  | d300IncompleteMissingArt323_2Elements
  | needsEvidence
  deriving Repr, DecidableEq

structure Art323VatReturnResult where
  outcomeStatus : Art323OutcomeStatus
  d300FilingDeadline : Option Day
  d300FilingDeadlineStatus : VatDeadlineStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art323MissingFacts (f : Art323VatReturnFacts) : List FactKey :=
  (if f.registeredUnderArt316.isNone then [.inputFact "f_registered_under_art316" []] else []) ++
  (if f.coveredByArt310_6_2ExemptionArt323_4.isNone then [.inputFact "f_covered_by_art310_6_2_exemption_art323_4" []] else []) ++
  (if f.periodEndYear.isNone then [.inputFact "f_period_end_year" []] else []) ++
  (if f.periodEndMonth.isNone then [.inputFact "f_period_end_month" []] else []) ++
  (if f.includesRequiredDeductibleAndCollectedVatArt323_2.isNone then [.inputFact "f_includes_required_deductible_and_collected_vat_art323_2" []] else []) ++
  (if f.includesRequiredDeductibleAndCollectedVatArt323_2 != some false && f.hasPriorPeriodErrorsToCorrectArt323_3.isNone then
    [.inputFact "f_has_prior_period_errors_to_correct_art323_3" []]
   else [])

/-- Evaluates Art. 323(1)-(4): Art. 310(6^2) filing exemption (Art. 323(4)), D300 filing deadline on the
    25th of the following month with CPF Art. 75 rollover and CPF Art. 155(2) Dec 21/19 pullback for
    November periods (Art. 323(1)), mandatory D300 contents (Art. 323(2)), and the option to correct
    earlier returns on the regularization rows of a later one (Art. 323(3)). -/
def evalArt323VatReturnFilingDeadlineContentsAndCorrection (f : Art323VatReturnFacts) :
    Verdict Art323VatReturnResult :=
  let needs : Verdict Art323VatReturnResult := .value ⟨.needsEvidence, none, .undeterminedNeedsEvidence, art323MissingFacts f⟩
  if f.coveredByArt310_6_2ExemptionArt323_4 == some true then
    .value ⟨.exemptFromFilingD300UnderArt323_4ApplyArt310_6_3, none, .notApplicable, []⟩
  else if f.registeredUnderArt316 == some false then
    .value ⟨.notRegisteredUnderArt316NoD300Duty, none, .notApplicable, []⟩
  else if invalidPeriod f.periodEndYear f.periodEndMonth then .blocked invalidPeriodBlocker
  else if f.registeredUnderArt316.isNone || f.coveredByArt310_6_2ExemptionArt323_4.isNone then needs
  else
    match f.periodEndYear, f.periodEndMonth, f.includesRequiredDeductibleAndCollectedVatArt323_2,
        f.hasPriorPeriodErrorsToCorrectArt323_3 with
    | some y, some m, some false, _ =>
        withDeadline (following25WorkingDay y m) (⟨.d300IncompleteMissingArt323_2Elements, ·, ·, []⟩)
    | some y, some m, some true, some true =>
        withDeadline (following25WorkingDay y m)
          (⟨.mustFileD300PriorErrorsMayUseRegularizationRowsArt323_3, ·, ·, []⟩)
    | some y, some m, some true, some false =>
        withDeadline (following25WorkingDay y m) (⟨.mustFileD300CompleteByDeadlineArt323_1_2, ·, ·, []⟩)
    | _, _, _, _ => needs

/-!
## 6. Article 325(1)–(4) — D390 Recapitulative Statement Scope, Call-Off Stock, UK/Northern Ireland Rule, Contents & Monthly Deadline
-/

inductive Art325CounterpartyTerritory where
  | euMemberStateOtherThanRo
  | unitedKingdomGreatBritainNonNi
  | northernIrelandGoodsTransportXiArt325_1_2_2_1
  | northernIrelandServicesNonGoods
  | otherNonEuThirdCountry
  deriving Repr, DecidableEq

structure Art325D390Facts where
  registeredUnderArt316Or317 : Option Bool
  reportingYear : Option Nat
  reportingMonth : Option Nat
  counterpartyTerritory : Option Art325CounterpartyTerritory
  hasReportableArt325_1OperationInMonth : Option Bool
  hasArt270_1CallOffDispatchOrIdChangeInMonthArt325_1_1 : Option Bool
  hasArt287_288AdjustmentCommunicatedInMonthArt325_3_k : Option Bool
  includesAllRequiredArt325_3VatIdsAndTotals : Option Bool
  anafOrderFilingDayArt325_2 : Option Nat
  deriving Repr, DecidableEq

inductive Art325OutcomeStatus where
  | mustFileCompleteD390Art325
  | d390RequiredButMissingArt325_3VatIdsOrTotals
  | excludedUkOperationOutsideNorthernIrelandGoodsArt325_1_2_2_1
  | thirdCountryOperationOutsideD390ScopeArt325_1
  | noD390RequiredNoReportableMonthlyEventsArt325_4
  | notRegisteredUnderArt316Or317NoD390Duty
  | needsEvidence
  deriving Repr, DecidableEq

structure Art325D390Result where
  outcomeStatus : Art325OutcomeStatus
  d390FilingDeadline : Option Day
  d390FilingDeadlineStatus : VatDeadlineStatus
  missingFacts : List FactKey
  deriving Repr, DecidableEq

private def art325MissingFacts (f : Art325D390Facts) : List FactKey :=
  let base : List FactKey :=
    (if f.registeredUnderArt316Or317.isNone then [.inputFact "f_registered_under_art316_or317" []] else []) ++
    (if f.counterpartyTerritory.isNone then [.inputFact "f_counterparty_territory" []] else [])
  match f.counterpartyTerritory with
  | some .euMemberStateOtherThanRo | some .northernIrelandGoodsTransportXiArt325_1_2_2_1 =>
      let anyEventTrue :=
        f.hasReportableArt325_1OperationInMonth == some true ||
        f.hasArt270_1CallOffDispatchOrIdChangeInMonthArt325_1_1 == some true ||
        f.hasArt287_288AdjustmentCommunicatedInMonthArt325_3_k == some true
      base ++
      (if !anyEventTrue then
        (if f.hasReportableArt325_1OperationInMonth.isNone then [.inputFact "f_has_reportable_art325_1_operation_in_month" []] else []) ++
        (if f.hasArt270_1CallOffDispatchOrIdChangeInMonthArt325_1_1.isNone then [.inputFact "f_has_art270_1_call_off_dispatch_or_id_change_in_month_art325_1_1" []] else []) ++
        (if f.hasArt287_288AdjustmentCommunicatedInMonthArt325_3_k.isNone then [.inputFact "f_has_art287_288_adjustment_communicated_in_month_art325_3_k" []] else [])
       else []) ++
      (if f.reportingYear.isNone then [.inputFact "f_reporting_year" []] else []) ++
      (if f.reportingMonth.isNone then [.inputFact "f_reporting_month" []] else []) ++
      (if f.includesAllRequiredArt325_3VatIdsAndTotals.isNone then [.inputFact "f_includes_all_required_art325_3_vat_ids_and_totals" []] else [])
  | _ => base

/-- Evaluates Art. 325(1), (1^1), (1^2), (2), (2^1), (3), and (4): Art. 316/317 scope, UK/Northern Ireland
    goods-only exception, third-country operations outside the statement, reportable Art. 325(1)(a)-(f) /
    Art. 325(1^1) call-off / Art. 325(3)(k) communicated adjustment triggers, Art. 325(4) no-activity
    suppression, and Art. 325(3) content check. Art. 325(2) leaves the filing day to an order of the ANAF
    president, so a date needs that day. It then moves to the next working day under CPF Art. 75. The
    21 December rule of CPF Art. 155(2) covers fiscal claims, and the statement declares none. -/
def evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline (f : Art325D390Facts) :
    Verdict Art325D390Result :=
  let needs : Verdict Art325D390Result := .value ⟨.needsEvidence, none, .undeterminedNeedsEvidence, art325MissingFacts f⟩
  let noStatement (status : Art325OutcomeStatus) : Verdict Art325D390Result :=
    .value ⟨status, none, .notApplicable, []⟩
  match f.registeredUnderArt316Or317, f.counterpartyTerritory with
  | some false, _ => noStatement .notRegisteredUnderArt316Or317NoD390Duty
  | none, _ | some true, none => needs
  | some true, some .unitedKingdomGreatBritainNonNi
  | some true, some .northernIrelandServicesNonGoods =>
      noStatement .excludedUkOperationOutsideNorthernIrelandGoodsArt325_1_2_2_1
  | some true, some .otherNonEuThirdCountry =>
      noStatement .thirdCountryOperationOutsideD390ScopeArt325_1
  | some true, some .euMemberStateOtherThanRo
  | some true, some .northernIrelandGoodsTransportXiArt325_1_2_2_1 =>
      let event := either f.hasReportableArt325_1OperationInMonth
        (either f.hasArt270_1CallOffDispatchOrIdChangeInMonthArt325_1_1
          f.hasArt287_288AdjustmentCommunicatedInMonthArt325_3_k)
      if invalidPeriod f.reportingYear f.reportingMonth then .blocked invalidPeriodBlocker
      else
        match event, f.reportingYear, f.reportingMonth, f.includesAllRequiredArt325_3VatIdsAndTotals with
        | some false, _, _, _ => noStatement .noD390RequiredNoReportableMonthlyEventsArt325_4
        | some true, some y, some m, some complete =>
            let status : Art325OutcomeStatus :=
              if complete then .mustFileCompleteD390Art325 else .d390RequiredButMissingArt325_3VatIdsOrTotals
            match f.anafOrderFilingDayArt325_2 with
            | none => .value ⟨status, none, .setByAnafOrderDayNotSuppliedArt325_2, [.inputFact "f_anaf_order_filing_day_art325_2" []]⟩
            | some day => withDeadline (followingMonthWorkingDay y m day) (⟨status, ·, ·, []⟩)
        | _, _, _, _ => needs

/-!
## 7. Universal Lean Proofs & Kernel Regressions
-/

theorem art318_2_prior_act_liability_always_survives (rereg : Bool) :
    evalArt318VatPrefixDeregistrationAndCodeCommunication
      ⟨.deregistrationLiabilityAndReregistrationArt318_2 (some true) (some true) (some rereg)⟩ =
    .value ⟨if rereg then .liabilityForPriorActsSurvivesAndMustRequestRegistrationArt318_2
            else .liabilityForPriorActsSurvivesCancellationArt318_2, []⟩ := by
  cases rereg <;> rfl

theorem art318_4_a_art316_registrant_always_communicates (scenario : Option Art318CounterpartyScenario) :
    evalArt318VatPrefixDeregistrationAndCodeCommunication
      ⟨.vatCodeCommunicationDutyArt318_4 (some .normalArt316Registrant) scenario⟩ =
    .value ⟨.mustCommunicateVatCodeToAllPartnersArt318_4_a, []⟩ := by
  rfl

/-- Holding the invoice settles nothing until it is known whether it arrived after a self-invoice. -/
theorem art320_4_unstated_later_receipt_never_settled
    (l307 advance sameMonth xref : Option Bool) (h : l307 ≠ some false) :
    evalArt320SelfInvoicingAndAdjustmentDeadlines
      ⟨.missingSupplierInvoiceOrAdvanceArt320_1_2_4 l307 none (some true) advance sameMonth none none none xref⟩ =
    .value ⟨.needsEvidence, none, .undeterminedNeedsEvidence,
            [.inputFact "f_track_missing_supplier_invoice_or_advance_art320_1_2_4_supplier_invoice_later_received" []]⟩ := by
  revert h
  rcases l307 with _ | _ | _ <;> rcases advance with _ | _ | _ <;> intro h <;> first | rfl | exact absurd rfl h

theorem art320_8_no_simplification_eu_stock_always_requires_transfer_self_invoice
    (established movement returned returnDoc owned refs : Option Bool) :
    evalArt320SpecialStockAndAssetTransferDocuments
      ⟨.testingConsignmentOrCallOffArt320_5_to_11 (some .consignmentOrCallOffStock) established
        (some true) (some false) none movement returned returnDoc owned refs⟩ =
    .value ⟨.exemptDocsMustSelfInvoiceTransferUnderArt319_9Art320_8, []⟩ := by
  rfl

theorem art321_1_1_prosumer_up_to_27kw_exempt_without_other_duty
    (p10 : Nat) (h0 : p10 ≠ 0) (hp : p10 ≤ 270) (established records : Option Bool) :
    evalArt321And321_1VatLedgersProsumerJvCallOffAndPlatforms
      ⟨.generalLedgersAndProsumerExceptionArt321_1_to_4
        (some true) (some true) (some p10) established (some false) records⟩ =
    .value ⟨.exemptIndividualProsumerUpTo27KwArt321_1_1, none, []⟩ := by
  rcases established with _ | _ | _ <;>
    simp [evalArt321And321_1VatLedgersProsumerJvCallOffAndPlatforms, both, either, h0, hp]

theorem art321_1_3_platform_retention_always_10_years_year_end (y : Nat) (kept : Bool) :
    evalArt321And321_1VatLedgersProsumerJvCallOffAndPlatforms
      ⟨.electronicInterfaceFacilitatorRegisterArt321_1_1_to_4 (some true) (some (y + 1)) (some kept)⟩ =
    .value ⟨if kept then .platformRegisterRequiredWith10YearRetentionArt321_1
            else .platformRegisterNonCompliantArt321_1, some (ymd (((y + 1 : Nat) : Int) + 10) 12 31), []⟩ := by
  rfl

theorem art323_4_art310_6_2_always_exempt_from_d300
    (reg : Option Bool) (y m : Option Nat) (c e : Option Bool) :
    evalArt323VatReturnFilingDeadlineContentsAndCorrection
      ⟨reg, some true, y, m, c, e⟩ =
    .value ⟨.exemptFromFilingD300UnderArt323_4ApplyArt310_6_3, none, .notApplicable, []⟩ := by
  rfl

theorem art325_uk_non_ni_goods_never_reportable_in_d390
    (y m day : Option Nat) (o c a t : Option Bool) :
    evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline
      ⟨some true, y, m, some .unitedKingdomGreatBritainNonNi, o, c, a, t, day⟩ =
    .value ⟨.excludedUkOperationOutsideNorthernIrelandGoodsArt325_1_2_2_1, none, .notApplicable, []⟩ := by
  rfl

/-- Art. 325(2): without the day set by the ANAF order no D390 date is ever given. -/
theorem art325_2_no_order_day_no_date (f : Art325D390Facts) (r : Art325D390Result)
    (h : f.anafOrderFilingDayArt325_2 = none)
    (hr : evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline f = .value r) :
    r.d390FilingDeadline = none := by
  revert hr
  simp only [evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline, h]
  repeat' split
  all_goals first | (intro hr; cases hr; rfl) | (intro hr; cases hr)

-- Kernel regressions: CPF Art. 155(2) applies to the D300 and not to the D390, CPF Art. 75 rollover applies to both.
example : following25WorkingDay 2025 11 = .value (ymd 2025 12 19) := by decide +kernel
example : following25WorkingDay 2026 11 = .value (ymd 2026 12 21) := by decide +kernel
example : following25WorkingDay 2026 12 = .value (ymd 2027 1 25) := by decide +kernel
example : followingMonthWorkingDay 2026 12 15 = .value (ymd 2027 1 15) := by decide +kernel
example : followingMonthWorkingDay 2025 11 25 = .value (ymd 2025 12 29) := by decide +kernel
example : followingMonthWorkingDay 2026 13 15 = .blocked (.outOfScope 32001) := by decide +kernel
example : followingMonthWorkingDay 2026 1 30 = .blocked (.outOfScope 32503) := by decide +kernel
example : evalArt323VatReturnFilingDeadlineContentsAndCorrection
            ⟨some true, some false, some 2025, some 11, some true, some false⟩ =
          .value ⟨.mustFileD300CompleteByDeadlineArt323_1_2, some (ymd 2025 12 19), .determined, []⟩ := by
  decide +kernel
example : evalArt323VatReturnFilingDeadlineContentsAndCorrection
            ⟨some true, some false, some 2026, some 3, some true, none⟩ =
          .value ⟨.needsEvidence, none, .undeterminedNeedsEvidence,
                  [.inputFact "f_has_prior_period_errors_to_correct_art323_3" []]⟩ := by decide +kernel
example : evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline
            ⟨some true, some 2025, some 11, some .northernIrelandGoodsTransportXiArt325_1_2_2_1,
             some true, some false, some false, some true, some 25⟩ =
          .value ⟨.mustFileCompleteD390Art325, some (ymd 2025 12 29), .determined, []⟩ := by decide +kernel
example : evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline
            ⟨some true, some 2025, some 11, some .northernIrelandGoodsTransportXiArt325_1_2_2_1,
             some true, some false, some false, some true, none⟩ =
          .value ⟨.mustFileCompleteD390Art325, none, .setByAnafOrderDayNotSuppliedArt325_2,
                  [.inputFact "f_anaf_order_filing_day_art325_2" []]⟩ := by decide +kernel
example : evalArt325D390RecapitulativeStatementScopeUkRuleAndDeadline
            ⟨some true, none, none, some .otherNonEuThirdCountry, none, none, none, none, none⟩ =
          .value ⟨.thirdCountryOperationOutsideD390ScopeArt325_1, none, .notApplicable, []⟩ := by decide +kernel
example : evalArt321And321_1VatLedgersProsumerJvCallOffAndPlatforms
            ⟨.generalLedgersAndProsumerExceptionArt321_1_to_4 none none none (some true) none (some false)⟩ =
          .value ⟨.needsEvidence, none, [
            .inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_vat_liable_registered_or_ica_acquirer_art321_2_3" [],
            .inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_is_individual_prosumer_outside_oug44_2008" [],
            .inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_supplies_contracted_electricity_provider" [],
            .inputFact "f_track_general_ledgers_and_prosumer_exception_art321_1_to_4_installed_renewable_power_tenths_of_kw" []
          ]⟩ := by decide +kernel
example : evalArt321And321_1VatLedgersProsumerJvCallOffAndPlatforms
            ⟨.generalLedgersAndProsumerExceptionArt321_1_to_4
              (some true) (some true) (some 280) (some false) (some false) (some false)⟩ =
          .value ⟨.outsideArt321Or321_1RegisterScope, none, []⟩ := by decide +kernel

end RoFiscal.Articles.Art318_325_VatAdmin
