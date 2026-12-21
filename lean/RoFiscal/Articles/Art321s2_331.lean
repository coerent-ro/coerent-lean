-- ABOUTME: Evaluates Fiscal Code Arts. 321^2, 327, 328, 330 and 331 on payment records, VAT responsibility, invoice corrections and domestic reverse charge.
-- ABOUTME: Returns typed outcomes, exact amounts and the specific facts still missing, and reuses the reviewed Art. 331 evaluator for the final reverse-charge test.

import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.OtherActs.VatDirectiveBridge
import RoFiscal.Parameters.Vat
import RoFiscal.Corpus.CF.T08
import RoFiscal.Corpus.CF.T09

namespace RoFiscal.Articles.TitleVII

open RoFiscal.Core
open RoFiscal.OtherActs.VatDirectiveBridge

def fkTraderAnreList           : FactKey := .transitionalAct 33102
def fkTraderAnreLicence        : FactKey := .transitionalAct 33103
def fkTraderSellerDeclaration         : FactKey := .transitionalAct 33104

def art331ElectronicsThresholdBani : Nat := 2250000

/-- Last day of Art. 331(2)(c)-(f) and (i)-(l) as Art. 331(6) in force on `d` states it, read from the dated
    schedule `reverseChargeArt331TemporaryEndDay`. The caller tests coverage first. -/
def art331SunsetDayOn (d : Day) : Day :=
  (RoFiscal.Parameters.Vat.reverseChargeArt331TemporaryEndDay.stepOn d).value

/-- OUG nr. 52/2026 took effect before the earlier end day, so no day falls between the two texts:
    a day is past the end day of its own text exactly when it is past 31 December 2030. -/
theorem art331_sunset_has_no_gap (d : Day) : art331SunsetDayOn d < d ↔ ymd 2030 12 31 < d := by
  unfold art331SunsetDayOn Schedule.stepOn
  simp only [RoFiscal.Parameters.Vat.reverseChargeArt331TemporaryEndDay, List.foldl]
  by_cases h : ymd 2026 12 11 ≤ d
  · simp [h]
  · have h' : d < ymd 2026 12 11 := Int.not_le.mp h
    have hEarlier : ¬ ymd 2026 12 31 < d :=
      Int.not_lt.mpr (Int.le_of_lt (Int.lt_trans h' (by decide +kernel)))
    have hLater : ¬ ymd 2030 12 31 < d :=
      Int.not_lt.mpr (Int.le_of_lt (Int.lt_trans h' (by decide +kernel)))
    simp [h, hEarlier, hLater]

inductive ReverseChargeCategory where
  | scrapWaste
  | timber
  | cerealsTechPlants
  | co2Allowances
  | electricityTrader
  | greenCertificates
  | taxedRealEstate
  | investmentGold
  | mobilePhones
  | integratedCircuits
  | consolesTabletsLaptops
  | naturalGasTrader
deriving DecidableEq, Repr

def ReverseChargeCategory.hasArt331Sunset : ReverseChargeCategory → Bool
  | .scrapWaste | .timber | .taxedRealEstate | .investmentGold => false
  | .cerealsTechPlants | .co2Allowances | .electricityTrader | .greenCertificates
  | .mobilePhones | .integratedCircuits | .consolesTabletsLaptops | .naturalGasTrader => true

def ReverseChargeCategory.requires22500Threshold : ReverseChargeCategory → Bool
  | .mobilePhones | .integratedCircuits | .consolesTabletsLaptops => true
  | _ => false

def ReverseChargeCategory.requiresAnafTraderList : ReverseChargeCategory → Bool
  | .electricityTrader | .naturalGasTrader => true
  | _ => false

/-- Evidence route for electricity (`Art. 331(2)(e)`) and natural gas (`Art. 331(2)(l)`) traders:
    - `annualAnafTraderList`: existing licensed trader subject to the Dec 10 / Jan 20 ANAF annual list;
    - `marketOperatorOrSingleAcquirer`: `Art. 331(2)(e)` ONLY (ANRE-licensed organized electricity market
      operator DAM/IDM or centralized electricity single acquirer);
    - `gasCentralizedMarketOperatorCounterparty`: `Art. 331(2)(l)` ONLY (ANRE-licensed centralized
      natural-gas market operator acting as counterparty);
    - `firstYearLicenceSellerDeclaration`: buyer acquiring an ANRE license in the current calendar year who sends
      the negligible-own-consumption self-declaration directly to the seller (`Art. 331(2)(e),(l)` final sentence). -/
inductive EnergyTraderRoute where
  | annualAnafTraderList
  | marketOperatorOrSingleAcquirer
  | gasCentralizedMarketOperatorCounterparty
  | firstYearLicenceSellerDeclaration (hasValidAnreLicence : Option Bool) (buyerSentSellerDeclaration : Option Bool)
deriving DecidableEq, Repr

structure DomesticReverseChargeFacts where
  chargeabilityDay : Day
  placeInRomania : Bool
  isTaxableOp : Bool
  supplierRegisteredArt316 : Bool
  buyerRegisteredArt316 : Bool
  category : Option ReverseChargeCategory
  invoiceQualifyingBaseBani : Nat
  buyerOnAnafTraderList : Option Bool
  energyTraderRoute : EnergyTraderRoute := .annualAnafTraderList
deriving DecidableEq, Repr

def evalDomesticReverseCharge (f : DomesticReverseChargeFacts) : Verdict Bool :=
  if f.chargeabilityDay < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else if !f.placeInRomania || !f.isTaxableOp || !f.supplierRegisteredArt316 || !f.buyerRegisteredArt316 then
    .value false
  else match f.category with
    | none => .value false
    | some cat =>
        if cat.hasArt331Sunset && decide (art331SunsetDayOn f.chargeabilityDay < f.chargeabilityDay) then
          .value false
        else if cat.requires22500Threshold && decide (f.invoiceQualifyingBaseBani < art331ElectronicsThresholdBani) then
          .value false
        else if cat.requiresAnafTraderList then
          match f.energyTraderRoute with
          | .marketOperatorOrSingleAcquirer =>
              -- Art. 331(2)(e) ONLY (electricity); never qualifies natural gas under Art. 331(2)(l)!
              .value (cat == .electricityTrader)
          | .gasCentralizedMarketOperatorCounterparty =>
              -- Art. 331(2)(l) ONLY (natural gas centralized market operator acting as counterparty)!
              .value (cat == .naturalGasTrader)
          | .firstYearLicenceSellerDeclaration hasLic hasDecl =>
              match hasLic, hasDecl with
              | some false, _ | _, some false => .value false
              | some true, some true => .value true
              | none, none => .blocked (.missing [fkTraderAnreLicence, fkTraderSellerDeclaration])
              | none, some true => .blocked (.missing [fkTraderAnreLicence])
              | some true, none => .blocked (.missing [fkTraderSellerDeclaration])
          | .annualAnafTraderList =>
              match f.buyerOnAnafTraderList with
              | some true => .value true
              | some false => .value false
              | none => .blocked (.missing [fkTraderAnreList])
        else .value true

end RoFiscal.Articles.TitleVII

namespace RoFiscal.Articles.Art321s2_331

open RoFiscal.Core RoFiscal.Corpus RoFiscal.Articles.TitleVII
open RoFiscal.Procedure.CpfBridge (centralBudgetEffectiveDeadline evalNextWorkingDayVerdict)
open RoFiscal.OtherActs.VatDirectiveBridge (vatRateMinValidDay)

/-! ## 1. Source pins (10 December 2026 snapshot) -/

/-- All 27 active leaves of the five articles. -/
private def articlePins : List Cite := [
  { art := 32102, para := 100, textSha := 0x0079c22ac7fc54c02192452cc0d921ef79fb73ab4f02bd00004149f5ce2366e5 }, -- Art. 321^2(1)
  { art := 32102, para := 200, textSha := 0x956ae9b3b35ed88753fbd798bed744e47cc8bc90266eac42e28bc3a618dc9939 }, -- Art. 321^2(2)
  { art := 32102, para := 300, textSha := 0x861ef0b9a39ded13e5d72ab5bc8789c081d924115ff3fc6b1a32936a07dbee4f }, -- Art. 321^2(3)
  { art := 32102, para := 400, textSha := 0xd93e554137db32e1d3e79fd0b2600f4c12c713128d36c084ffa1717d5c5af2fa }, -- Art. 321^2(4)
  { art := 32102, para := 500, textSha := 0x460ff0c8c203f035ce97214d99c8adacb2d39976a091d96e1c9ab29350d1db3d }, -- Art. 321^2(5)
  { art := 32102, para := 600, textSha := 0xa731d937a8ea8c4aa3582b345866bccad7d055296a8548e43a2362feab2a6d0d }, -- Art. 321^2(6)
  { art := 32102, para := 700, textSha := 0xc8b0882c921e528d0b1b4a4e71c07fe895e7603922232f7be598fe30e0133ba8 }, -- Art. 321^2(7)
  { art := 32102, para := 800, textSha := 0xa5428a9c2df9a67425d7f8ea712f7edec201763cdaa646341f1ff75e260d99d8 }, -- Art. 321^2(8)
  { art := 32102, para := 900, textSha := 0x932d7c44dd847ef1176871e9981f57bb6b7372a12a1722a14aa4c2bbe7b62fb7 }, -- Art. 321^2(9)
  { art := 32102, para := 1000, textSha := 0x7f1bf716a54e43df2217fa40d3c3c429a79aa8293fa738ca5d32a619f2feab38 }, -- Art. 321^2(10)
  { art := 32102, para := 1100, textSha := 0x9f140ad9c1561d5611626bbb2be33d98066dc5583db58c2e747fc1955144eb84 }, -- Art. 321^2(11)
  { art := 32102, para := 1200, textSha := 0x882ce7e07895c3d93c654bace84054a8325e0c86b26387f4461e5e7aede53690 }, -- Art. 321^2(12)
  { art := 32700, para := 0, textSha := 0x2ebd27867efa128e6ae5bdb8d93b2daa1babfcb9dbf41af64dfe73c066a53c13 }, -- Art. 327
  { art := 32800, para := 0, textSha := 0x0f61e2080fb0857856deb4ad365323dfa8e2711ae22899c6c35f6d4ca113733c }, -- Art. 328
  { art := 33000, para := 100, textSha := 0x0b978dbea067e92c1a4d924aa00e9e36f93b8b6f7d188ac9fd9f0ceeb7689a7e }, -- Art. 330(1)
  { art := 33000, para := 200, textSha := 0xc24953b2448395a196ced3cbbe34e6fec08667b25e2f4644ea1fd25ad1d935ae }, -- Art. 330(2)
  { art := 33000, para := 201, textSha := 0xfa548e433b34dbcd4527ec4635539feb3bbc2262eb4933ec4528774e77f7776e }, -- Art. 330(2^1)
  { art := 33000, para := 300, textSha := 0x8aaf92b8e746132e254b9d800418bac48934f17c1d3e50eb3eb936045a44271a }, -- Art. 330(3)
  { art := 33000, para := 301, textSha := 0x7778837fef9f9ce681da452b5a7bd0a405a0cb41aa2600be971ec2e2cd3d29ce }, -- Art. 330(3^1)
  { art := 33000, para := 400, textSha := 0x0682c5bdda5add4fcb4717b01a9f4db29b4a785667d4b45cdae57abeaa94804e }, -- Art. 330(4)
  { art := 33100, para := 100, textSha := 0x7c8ca79124e69080c690d19940250ed888ba9a7cef95d439ed40a3f2c8110dd2 }, -- Art. 331(1)
  { art := 33100, para := 200, textSha := 0xd21bb771b154663e082c15b647bdf1b63f076eb1056e761e960198fb9bd9f231 }, -- Art. 331(2)
  { art := 33100, para := 300, textSha := 0x88dba4fb4a98b109043a04e6dcd9bf53e56c0c0fb0d61ee02aaae16f61e05472 }, -- Art. 331(3)
  { art := 33100, para := 400, textSha := 0xd3cf03013ef6ff1116ecd519e7e41dab32cccf648fe6208cbc5f8e233ff766d9 }, -- Art. 331(4)
  { art := 33100, para := 500, textSha := 0x0e23c4a8e23c46c209abb523b3b191615f89feff9860ce3ae5950e65e3eba30b }, -- Art. 331(5)
  { art := 33100, para := 600, textSha := 0x6dcf6e25736ff34ef59060bcc9acabdceb80d1745c441577c94d591726629e93 }, -- Art. 331(6)
  { art := 33100, para := 700, textSha := 0x958d3fa2b865c3a27a9566065b27b96639d0d6b832fa44a2ddd6fec4f43b93af }  -- Art. 331(7)
]

/-- Texts outside the five articles whose deadlines, grounds or limits the evaluators apply. -/
private def crossReferencePins : List Cite := [
  { art := 28700, para := 0, textSha := 0xf795d39941f15c5c3096a2506a5da39f2b1de3b354b216f4e5415718accff77b },    -- Art. 287
  { art := 30100, para := 200, textSha := 0x74c59cc5a2f3d93adb9b552f98c187fbb12f4892b8dc85625b85ac4ed33c0295 },  -- Art. 301(2)
  { art := 31000, para := 602, textSha := 0xe75d3cd7c49c0a8b59b21a8cdd438dab971de47ce7bdd555e02afa5440d2ea6f },  -- Art. 310(6^2)
  { art := 31900, para := 200, textSha := 0x7d63e59c1719952eef100121a1b1f2c59acc3967ced5b2ec5e6a66f4a103a270 },  -- Art. 319(2)
  { art := 31900, para := 2000, textSha := 0x77fc18fde2e34ca6a1a646fa81cf0fd933f9d1bf4c7fbdf19ae6ea73162b5b08 }, -- Art. 319(20)
  { art := 32300, para := 100, textSha := 0xe887e72d58efbde1435849a253f7badcb52559f2ee0554acadaf505233f25aae },  -- Art. 323(1)
  { art := 32400, para := 200, textSha := 0x4f82f9af1139a35aff991553a68d69122c17f043aa4cb92ea695c6c0571c2665 },  -- Art. 324(2)
  { art := 32500, para := 200, textSha := 0x5087dbf75cd83931237841873808615e761f2aebd542212af28757abdbc0ed43 },  -- Art. 325(2)
  { art := 32600, para := 100, textSha := 0x92ecf7d01934b774bce9c0b7c4431e68151fd7dfc2418f34f02b7948e3300077 }   -- Art. 326(1)
]

/-- Excise texts that name the codes of natural gas and electricity. -/
private def energyCodePins : List Cite := [
  { art := 35500, para := 300, textSha := 0x1f31a4c06080f54344b03f5d4338908b6dfe492b9a6769d0f2cc55a80b2b9b4e },  -- Art. 355(3)
  { art := 35800, para := 100, textSha := 0xe2c970ee1bda2f96b5b39b1bcc43665e2d189a817134781c6714e92a42088238 }   -- Art. 358(1)
]

theorem art321s2_331_pins_verified :
    articlePins.length = 27 ∧
    articlePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    crossReferencePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true ∧
    energyCodePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

/-- Facts an evaluator can still need. Each constructor is named after the optional input it asks for. -/
inductive MissingFact where
  | payerLocatorCountry
  | payerProviderCountry
  | payeeLocatorCountry
  | payeeProviderCountry
  | anotherPayeeProviderInMemberState
  | identifiersBelongToSamePayee
  | romaniaRole
  | correctVatLei
  | declaredVatLei
  | paidByDeadlineLei
  | recapitulativeDueDay
  | filingDay
  | filedWithCompetentAuthority
  | transmittedToRecipient
  | selfInvoiceWhollyCancelled
  | taxRegimeChanges
  | originalNumberAndDateStated
  | negativeValuesMarked
  | originalInformationRestated
  | correctInformationStated
  | issuedConcurrently
  | discountGrantedDirectlyToCustomer
  | vatAssessedAndPayable
  | assessmentDay
  | annotatedAfterInspection
  | operationDay
  | thresholdExceededDay
  | normalRegimeAppliedFromDay
  | registrationCompletedDay
  | placeInRomania
  | taxableOperation
  | supplierRegisteredArt316
  | buyerRegisteredArt316
  | cnCode
  | cropIntendedForFinalConsumers
  | ingotOnlyFromListedMetalWaste
  | buyerEnvironmentalPermitCopyHeld
  | acquiredForDismantlingOrTreatment
  | realEstateTaxed
  | supplierOptedToTaxGold
  | goldFinenessPerMille
  | phoneSupplyForm
  | soldBeforeIntegration
  | invoiceElectronicsBaseLei
  | buyerEstablishedInRomania
  | energyBuyerRoute
  | buyerHoldsAnreLicence
  | buyerHoldsMarketAdministrationLicence
  | soldOnDayAheadOrIntradayMarket
  | buyerIsTransactionCounterparty
  | buyerOnAnafList
  | buyerDeclarationReceived
  | invoiceShowsCollectedVat
  | invoiceStatesReverseCharge
  | correctedUnderArt330
  | deductedVatLei
  | sellerReceivedEstimateDeclaration
  | declarationFiled
  | declarationDay
  | conditionMetFromDay
deriving DecidableEq, Repr

private def yearOf (d : Day) : Int := (Core.dayToYmd d).1

/-- Coverage starts on 1 January, so a quarter is covered exactly when its year is. -/
theorem coverage_starts_on_the_first_of_january : ymd (yearOf vatRateMinValidDay) 1 1 = vatRateMinValidDay := by
  decide +kernel
private def monthOf (d : Day) : Nat := (Core.dayToYmd d).2.1

/-- Last calendar day of month `m` in year `y`. -/
private def monthEnd (y : Int) (m : Nat) : Day := ymd y m (daysInMonth y m)

private def valueDay : Verdict Day → Option Day
  | .value d => some d
  | _ => none

/-- Forward roll under CPF Art. 75 and CPC Art. 181(2), only inside the 2025-2032 holiday table. -/
private def rollForward (d : Day) : Option Day := valueDay (evalNextWorkingDayVerdict d)

/-- CPF Art. 155(2) moves a 25 December due date to 21 December, or to the working day before it. -/
private def rollCentralBudget (d : Day) : Option Day :=
  valueDay (centralBudgetEffectiveDeadline d)

private def positivePart (a : Rat) : Rat := if 0 ≤ a then a else 0

private theorem positivePart_nonneg (a : Rat) : 0 ≤ positivePart a := by
  unfold positivePart; split
  · assumption
  · exact Rat.le_refl

/-- Facts absent from the input, in the order they should be asked. -/
private def absentFacts : List (Bool × MissingFact) → List MissingFact
  | [] => []
  | (known, fact) :: rest => if known then absentFacts rest else fact :: absentFacts rest

/-! ## 2. One payment: definitions, location and the payer-side exemption (Art. 321^2(1), (3), (6), (9), (10)) -/

/-- Provider category by the letter of Law 209/2019 Art. 2 to which Art. 321^2(1)(a) refers. -/
inductive PaymentProviderCategory where
  | law209Art2LitA
  | law209Art2LitB
  | law209Art2LitC
  | law209Art2LitD
  | outsideLitAToD
deriving DecidableEq, Repr

/-- Service by the letter of Law 209/2019 Art. 7(1) to which Art. 321^2(1)(b) refers. -/
inductive PaymentServiceKind where
  | law209Art7LitC
  | law209Art7LitD
  | law209Art7LitE
  | law209Art7LitF
  | outsideLitCToF
deriving DecidableEq, Repr

inductive PaymentOperationKind where
  | paymentTransaction
  | moneyRemittance
  | excludedByLaw209Art4Or105
deriving DecidableEq, Repr

inductive PaymentProviderRole where
  | actsForPayer
  | actsForPayee
  | actsForPayerAndPayee
deriving DecidableEq, Repr

structure CrossBorderPaymentFacts where
  providerCategory : PaymentProviderCategory
  service : PaymentServiceKind
  operation : PaymentOperationKind
  providerRole : PaymentProviderRole
  payerLocatorCountry : Option String
  payerProviderCountry : Option String
  payeeLocatorCountry : Option String
  payeeProviderCountry : Option String
  anotherPayeeProviderInMemberState : Option Bool
deriving DecidableEq, Repr

inductive CrossBorderPaymentStatus where
  | recordableIfThresholdExceeded
  | countedButExemptForPayerProvider
  | domesticPayment
  | payerOutsideMemberStates
  | outsidePaymentDefinitions
  | countryCodeNotRecognised
  | needsEvidence
deriving DecidableEq, Repr

structure CrossBorderPaymentResult where
  status : CrossBorderPaymentStatus
  payerCountry : Option String
  payeeCountry : Option String
  crossBorder : Option Bool
  countsTowardThreshold : Option Bool
  recordableOnceThresholdExceeded : Option Bool
  missingFacts : List MissingFact
deriving DecidableEq, Repr

/-- Codes are read without regard to case. `EL` and `UK` are the codes the Union uses for Greece and the
    United Kingdom. Monaco is part of France for VAT (Art. 267(4)(a)). -/
private def vatCountry (code : String) : String :=
  let upper := String.ofList (code.toList.map Char.toUpper)
  if upper == "EL" then "GR" else if upper == "UK" then "GB" else if upper == "MC" then "FR" else upper

private def memberStateCodes : List String :=
  ["AT", "BE", "BG", "CY", "CZ", "DE", "DK", "EE", "ES", "FI", "FR", "GR", "HR", "HU",
   "IE", "IT", "LT", "LU", "LV", "MT", "NL", "PL", "PT", "RO", "SE", "SI", "SK"]

private def isMemberState (code : String) : Bool := memberStateCodes.contains (vatCountry code)

/-- Assigned ISO 3166-1 codes outside the Member States, with `XK`, which account numbers use for Kosovo. -/
private def otherCountryCodes : List String :=
  ["AD", "AE", "AF", "AG", "AI", "AL", "AM", "AO", "AQ", "AR", "AS", "AU", "AW", "AX", "AZ", "BA", "BB",
   "BD", "BF", "BH", "BI", "BJ", "BL", "BM", "BN", "BO", "BQ", "BR", "BS", "BT", "BV", "BW", "BY", "BZ",
   "CA", "CC", "CD", "CF", "CG", "CH", "CI", "CK", "CL", "CM", "CN", "CO", "CR", "CU", "CV", "CW", "CX",
   "DJ", "DM", "DO", "DZ", "EC", "EG", "EH", "ER", "ET", "FJ", "FK", "FM", "FO", "GA", "GB", "GD", "GE",
   "GF", "GG", "GH", "GI", "GL", "GM", "GN", "GP", "GQ", "GS", "GT", "GU", "GW", "GY", "HK", "HM", "HN",
   "HT", "ID", "IL", "IM", "IN", "IO", "IQ", "IR", "IS", "JE", "JM", "JO", "JP", "KE", "KG", "KH", "KI",
   "KM", "KN", "KP", "KR", "KW", "KY", "KZ", "LA", "LB", "LC", "LI", "LK", "LR", "LS", "LY", "MA", "MD",
   "ME", "MF", "MG", "MH", "MK", "ML", "MM", "MN", "MO", "MP", "MQ", "MR", "MS", "MU", "MV", "MW", "MX",
   "MY", "MZ", "NA", "NC", "NE", "NF", "NG", "NI", "NO", "NP", "NR", "NU", "NZ", "OM", "PA", "PE", "PF",
   "PG", "PH", "PK", "PM", "PN", "PR", "PS", "PW", "PY", "QA", "RE", "RS", "RU", "RW", "SA", "SB", "SC",
   "SD", "SG", "SH", "SJ", "SL", "SM", "SN", "SO", "SR", "SS", "ST", "SV", "SX", "SY", "SZ", "TC", "TD",
   "TF", "TG", "TH", "TJ", "TK", "TL", "TM", "TN", "TO", "TR", "TT", "TV", "TW", "TZ", "UA", "UG", "UM",
   "US", "UY", "UZ", "VA", "VC", "VE", "VG", "VI", "VN", "VU", "WF", "WS", "YE", "YT", "ZA", "ZM", "ZW",
   "XK"]

/-- Reserved and unassigned codes, such as `ZZ` and `XX`, locate nobody. -/
private def isCountryCode (code : String) : Bool :=
  memberStateCodes.contains (vatCountry code) || otherCountryCodes.contains (vatCountry code)

/-- Art. 321^2(9) and (10): the account or personal locator decides, and the provider's code is only a fallback. -/
private def locate (locator provider : Option String) : Option String :=
  (locator.orElse fun _ => provider).map vatCountry

/-- Art. 321^2(6): at least one provider of the payee is in a Member State. -/
private def payeeProviderInMemberState (code : Option String) (another : Option Bool) : Option Bool :=
  if code.any isMemberState || another == some true then some true
  else if code.any isCountryCode && another == some false then some false
  else none

/-- A code that is not assigned to a country leaves the location open. It is never read as a third country. -/
def evalArt321s2PaymentScope (f : CrossBorderPaymentFacts) : CrossBorderPaymentResult :=
  let payer := locate f.payerLocatorCountry f.payerProviderCountry
  let payee := locate f.payeeLocatorCountry f.payeeProviderCountry
  if f.providerCategory == .outsideLitAToD || f.service == .outsideLitCToF ||
      f.operation == .excludedByLaw209Art4Or105 then
    ⟨.outsidePaymentDefinitions, payer, payee, none, some false, some false, []⟩
  else if payer.any (!isCountryCode ·) then
    ⟨.countryCodeNotRecognised, payer, payee, none, none, none, []⟩
  else if payer.any (!isMemberState ·) then
    ⟨.payerOutsideMemberStates, payer, payee, some false, some false, some false, []⟩
  else if payee.any (!isCountryCode ·) then
    ⟨.countryCodeNotRecognised, payer, payee, none, none, none, []⟩
  else match payer, payee with
    | some a, some b =>
        if a == b then ⟨.domesticPayment, payer, payee, some false, some false, some false, []⟩
        else if f.providerRole != .actsForPayer then
          ⟨.recordableIfThresholdExceeded, payer, payee, some true, some true, some true, []⟩
        else match payeeProviderInMemberState f.payeeProviderCountry f.anotherPayeeProviderInMemberState with
          | some true =>
              ⟨.countedButExemptForPayerProvider, payer, payee, some true, some true, some false, []⟩
          | some false =>
              ⟨.recordableIfThresholdExceeded, payer, payee, some true, some true, some true, []⟩
          | none =>
              if f.payeeProviderCountry.any (!isCountryCode ·) then
                ⟨.countryCodeNotRecognised, payer, payee, some true, some true, none, []⟩
              else ⟨.needsEvidence, payer, payee, some true, some true, none,
                if f.payeeProviderCountry.isNone then [.payeeProviderCountry]
                else [.anotherPayeeProviderInMemberState]⟩
    | _, _ =>
        ⟨.needsEvidence, payer, payee, none, none, none,
          (if payer.isNone then [.payerLocatorCountry, .payerProviderCountry] else []) ++
          (if payee.isNone then [.payeeLocatorCountry, .payeeProviderCountry] else [])⟩

/-! ## 3. Quarterly threshold (Art. 321^2(2), (4), (5), (6)) -/

structure PaymentCountLine where
  serviceMemberState : String
  payeeIdentifierNumber : Nat
  crossBorderPayments : Nat
  exemptForPayerProvider : Nat
deriving DecidableEq, Repr

structure QuarterlyPaymentFacts where
  year : Nat
  quarter : Nat
  lines : List PaymentCountLine
  identifiersBelongToSamePayee : Option Bool
deriving DecidableEq, Repr

inductive QuarterlyThresholdStatus where
  | recordDutyApplies
  | thresholdExceededOnlyByExemptPayments
  | thresholdNotExceeded
  | dependsOnAggregationAcrossMemberStates
  | noRecordsWhileThresholdDependsOnAggregation
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure QuarterlyThresholdResult where
  status : QuarterlyThresholdStatus
  thresholdExceeded : Option Bool
  largestCountInOneMemberState : Option Nat
  countAcrossMemberStates : Option Nat
  recordablePayments : Option Nat
  recordablePaymentsAcrossMemberStates : Option Nat
  missingFacts : List FactKey
deriving DecidableEq, Repr

def art321s2PaymentThreshold : Nat := 25

private def sumLines (g : PaymentCountLine → Nat) (ls : List PaymentCountLine) : Nat :=
  ls.foldl (fun acc l => acc + g l) 0

private def countedPayments (ls : List PaymentCountLine) : Nat := sumLines (·.crossBorderPayments) ls

private def recordableInLines (ls : List PaymentCountLine) : Nat :=
  sumLines (fun l => l.crossBorderPayments - l.exemptForPayerProvider) ls

/-- Lines of the same Member State, or of the same Member State and payee identifier. -/
private def countGroups (byIdentifier : Bool) (ls : List PaymentCountLine) : List (List PaymentCountLine) :=
  let key (l : PaymentCountLine) : String × Nat :=
    (vatCountry l.serviceMemberState, if byIdentifier then l.payeeIdentifierNumber else 0)
  (ls.map key).eraseDups.map fun k => ls.filter fun l => key l == k

private def largestCount (groups : List (List PaymentCountLine)) : Nat :=
  groups.foldl (fun acc g => max acc (countedPayments g)) 0

private def recordableAbove (groups : List (List PaymentCountLine)) : Nat :=
  (groups.filter fun g => decide (art321s2PaymentThreshold < countedPayments g)).foldl
    (fun acc g => acc + recordableInLines g) 0

private def quarterlyThreshold (f : QuarterlyPaymentFacts) : QuarterlyThresholdResult :=
  let badLine (l : PaymentCountLine) : Bool :=
    !isMemberState l.serviceMemberState || decide (l.crossBorderPayments < l.exemptForPayerProvider)
  if f.quarter < 1 || 4 < f.quarter then ⟨.invalidInput, none, none, none, none, none, []⟩
  else if f.lines.isEmpty || f.lines.any badLine then ⟨.invalidInput, none, none, none, none, none, []⟩
  else
    let separate := countGroups true f.lines
    let perState := countGroups false f.lines
    let across := countedPayments f.lines
    let severalIdentifiers := decide (1 < (f.lines.map (·.payeeIdentifierNumber)).eraseDups.length)
    let decided (groups : List (List PaymentCountLine)) (acrossRecordable : Option Nat) :
        QuarterlyThresholdResult :=
      let top := largestCount groups
      let recordable := recordableAbove groups
      if top ≤ art321s2PaymentThreshold then
        ⟨.thresholdNotExceeded, some false, some top, some across, some 0, acrossRecordable, []⟩
      else if recordable == 0 then
        ⟨.thresholdExceededOnlyByExemptPayments, some true, some top, some across, some 0, acrossRecordable, []⟩
      else ⟨.recordDutyApplies, some true, some top, some across, some recordable, acrossRecordable, []⟩
    let counted (samePayee : Bool) : QuarterlyThresholdResult :=
      if !samePayee then decided separate none
      else
        let allRecordable := if across ≤ art321s2PaymentThreshold then 0 else recordableInLines f.lines
        let withinStates := decided perState
          (if allRecordable == recordableAbove perState then none else some allRecordable)
        let exceeded := withinStates.thresholdExceeded == some true
        if withinStates.status == .recordDutyApplies then withinStates
        else if allRecordable == 0 then
          if exceeded || across ≤ art321s2PaymentThreshold then withinStates
          else
            ⟨.noRecordsWhileThresholdDependsOnAggregation, none, some (largestCount perState), some across,
              some 0, some 0, []⟩
        else
          ⟨.dependsOnAggregationAcrossMemberStates, if exceeded then some true else none,
            some (largestCount perState), some across, some 0, some allRecordable, []⟩
    if !severalIdentifiers then decided separate none
    else match f.identifiersBelongToSamePayee with
      | some samePayee => counted samePayee
      | none =>
          let apart := counted false
          let joined := counted true
          let top := if apart.largestCountInOneMemberState == joined.largestCountInOneMemberState then
              apart.largestCountInOneMemberState
            else none
          if { apart with largestCountInOneMemberState := top } ==
              { joined with largestCountInOneMemberState := top } then
            { joined with largestCountInOneMemberState := top }
          else
            ⟨.needsEvidence, if apart.thresholdExceeded == some true then some true else none,
              apart.largestCountInOneMemberState, some across, none, none,
              [.inputFact "f_identifiers_belong_to_same_payee" none]⟩

/-- Art. 321^2(4)-(6). The duty needs more than 25 payments. Payments exempt for the payer's provider
    stay in the count and leave only the recordable total. Identifiers are counted separately unless the
    provider knows they belong to one payee. Paragraph (5) does not say whether that per-payee count also
    crosses Member States, so the duty stays open when only that count makes a payment recordable. When the
    duty is certain and only its extent depends on that reading, both recordable totals are returned. When
    every payment is exempt there is nothing to record, but the threshold itself stays open if only the count
    across Member States exceeds it. The payee link is requested only when the threshold, the duty or the
    recordable total changes with it. -/
def evalArt321s2QuarterlyThreshold (f : QuarterlyPaymentFacts) : Verdict QuarterlyThresholdResult :=
  if (f.year : Int) < yearOf vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (quarterlyThreshold f)

/-! ## 4. Retention and reporting (Art. 321^2(7)) -/

inductive RomaniaPaymentRole where
  | homeMemberState
  | hostMemberState
  | neitherHomeNorHost
deriving DecidableEq, Repr

structure PaymentRecordDutyFacts where
  paymentDay : Day
  recordDutyApplies : Bool
  romaniaRole : Option RomaniaPaymentRole
  keptElectronically : Option Bool
  standardFormUsed : Option Bool
  madeAvailableDay : Option Day
deriving DecidableEq, Repr

inductive PaymentRecordDutyStatus where
  | reportToRomanianAuthority
  | retainWithoutRomanianReporting
  | noRecordDuty
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

inductive PaymentRecordBreach where
  | notKeptElectronically
  | standardFormNotUsed
  | madeAvailableLate
deriving DecidableEq, Repr

structure PaymentRecordDutyResult where
  status : PaymentRecordDutyStatus
  retainThroughDay : Option Day
  reportingDeadlineDay : Option Day
  breaches : List PaymentRecordBreach
  missingFacts : List MissingFact
deriving DecidableEq, Repr

private def quarterOf (d : Day) : Nat := (monthOf d + 2) / 3

/-- Art. 321^2(7)(b): the last calendar day of the month after the quarter, without any working-day extension. -/
private def reportingDeadline (y : Int) (quarter : Nat) : Day :=
  if quarter == 4 then monthEnd (y + 1) 1 else monthEnd y (3 * quarter + 1)

private def recordDuty (f : PaymentRecordDutyFacts) : PaymentRecordDutyResult :=
  let y := yearOf f.paymentDay
  let quarter := quarterOf f.paymentDay
  if f.madeAvailableDay.any (fun d => decide (d < f.paymentDay)) then
    ⟨.invalidInput, none, none, [], []⟩
  else if !f.recordDutyApplies then ⟨.noRecordDuty, none, none, [], []⟩
  else
    let retain := ymd (y + 3) 12 31
    let formatBreach := if f.keptElectronically == some false then [PaymentRecordBreach.notKeptElectronically] else []
    match f.romaniaRole with
    | none => ⟨.needsEvidence, some retain, none, formatBreach, [.romaniaRole]⟩
    | some .neitherHomeNorHost => ⟨.retainWithoutRomanianReporting, some retain, none, formatBreach, []⟩
    | some _ =>
        let due := reportingDeadline y quarter
        ⟨.reportToRomanianAuthority, some retain, some due,
          formatBreach ++
          (if f.standardFormUsed == some false then [.standardFormNotUsed] else []) ++
          (if f.madeAvailableDay.any (fun d => decide (due < d)) then [.madeAvailableLate] else []), []⟩

def evalArt321s2RetentionAndReporting (f : PaymentRecordDutyFacts) : Verdict PaymentRecordDutyResult :=
  if f.paymentDay < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (recordDuty f)

/-! ## 5. Content of the records (Art. 321^2(11), (12)) -/

/-- Items the law requires only when available or applicable. -/
inductive ConditionalRecordItem where
  | recorded
  | requiredButMissing
  | notAvailableOrNotApplicable
deriving DecidableEq, Repr

inductive RecordedOperationKind where
  | crossBorderPayment
  | linkedRefund
deriving DecidableEq, Repr

structure RecordedOperation where
  kind : RecordedOperationKind
  dateAndTimeRecorded : Bool
  amountAndCurrencyRecorded : Bool
  memberStateRecorded : Bool
  locationEvidenceRecorded : Bool
  uniqueReferenceRecorded : Bool
  merchantPremisesInitiation : ConditionalRecordItem
deriving DecidableEq, Repr

structure PaymentRecordContentFacts where
  providerIdentifierRecorded : Bool
  payeeNameRecorded : Bool
  payeeTaxNumber : ConditionalRecordItem
  payeeAccountOrLocatorRecorded : Bool
  accountlessPayeeProviderIdentifier : ConditionalRecordItem
  payeeAddress : ConditionalRecordItem
  operations : List RecordedOperation
  linkedRefundLeftOut : Bool
deriving DecidableEq, Repr

inductive RecordContentGap where
  | litAProviderIdentifier
  | litBPayeeName
  | litCTaxNumber
  | litDAccountOrLocator
  | litEAccountlessPayeeProvider
  | litFAddress
  | litGCrossBorderPayments
  | litHLinkedRefunds
  | par12OperationDetails
deriving DecidableEq, Repr

inductive RecordContentStatus where
  | listedContentComplete
  | listedContentIncomplete
deriving DecidableEq, Repr

structure PaymentRecordContentResult where
  status : RecordContentStatus
  gaps : List RecordContentGap
  incompleteOperationNumbers : List Nat
deriving DecidableEq, Repr

private def RecordedOperation.complete (o : RecordedOperation) : Bool :=
  o.dateAndTimeRecorded && o.amountAndCurrencyRecorded && o.memberStateRecorded &&
  o.locationEvidenceRecorded && o.uniqueReferenceRecorded &&
  o.merchantPremisesInitiation != .requiredButMissing

private def incompleteNumbers (i : Nat) : List RecordedOperation → List Nat
  | [] => []
  | o :: rest => if o.complete then incompleteNumbers (i + 1) rest else i :: incompleteNumbers (i + 1) rest

private def gapsWhen : List (Bool × RecordContentGap) → List RecordContentGap
  | [] => []
  | (open_, gap) :: rest => if open_ then gap :: gapsWhen rest else gapsWhen rest

def evalArt321s2RecordContent (f : PaymentRecordContentFacts) : PaymentRecordContentResult :=
  let incomplete := incompleteNumbers 1 f.operations
  let gaps := gapsWhen [
    (!f.providerIdentifierRecorded, .litAProviderIdentifier),
    (!f.payeeNameRecorded, .litBPayeeName),
    (f.payeeTaxNumber == .requiredButMissing, .litCTaxNumber),
    (!f.payeeAccountOrLocatorRecorded, .litDAccountOrLocator),
    (f.accountlessPayeeProviderIdentifier == .requiredButMissing, .litEAccountlessPayeeProvider),
    (f.payeeAddress == .requiredButMissing, .litFAddress),
    (!f.operations.any (·.kind == .crossBorderPayment), .litGCrossBorderPayments),
    (f.linkedRefundLeftOut, .litHLinkedRefunds),
    (!incomplete.isEmpty, .par12OperationDetails)]
  ⟨if gaps.isEmpty then .listedContentComplete else .listedContentIncomplete, gaps, incomplete⟩

/-! ## 6. Responsibility of the person owing VAT (Art. 327, with Arts. 323-326) -/

inductive VatFilingKind where
  | vatReturn323
  | specialVatReturn324
  | recapitulativeStatement325
deriving DecidableEq, Repr

structure VatResponsibilityFacts where
  obligedToPayVat : Bool
  filingKind : VatFilingKind
  periodYear : Nat
  periodMonth : Nat
  checkDay : Day
  returnFiled : Bool
  filingDay : Option Day
  filedWithCompetentAuthority : Option Bool
  recapitulativeDueDay : Option Day
  correctVatLei : Option Rat
  declaredVatLei : Option Rat
  paidByDeadlineLei : Option Rat
deriving DecidableEq, Repr

inductive VatResponsibilityBreach where
  | vatCalculatedIncorrectly
  | vatNotPaidByDeadline
  | filedAfterDeadline
  | notFiledByDeadline
  | filedWithWrongAuthority
deriving DecidableEq, Repr

inductive VatResponsibilityStatus where
  | breachesFound
  | noBreachOnSuppliedFacts
  | deadlineStillOpen
  | outsideNotObligedToPayVat
  | deadlineOutsideHolidayCalendar
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure VatResponsibilityResult where
  status : VatResponsibilityStatus
  breaches : List VatResponsibilityBreach
  nominalDueDay : Option Day
  effectiveDueDay : Option Day
  vatDifferenceLei : Option Rat
  unpaidAtDeadlineLei : Option Rat
  missingFacts : List FactKey
  uncheckedFacts : List FactKey
deriving DecidableEq, Repr

/-- The 25th of the month after month `m` (Arts. 323(1), 324(2)). -/
private def twentyFifthAfter (y : Nat) (m : Nat) : Day :=
  if m == 12 then ymd ((y : Int) + 1) 1 25 else ymd y (m + 1) 25

private def vatUnpaid (correct paid : Rat) : Rat := positivePart (positivePart correct - paid)

private def breachWhen : List (Bool × VatResponsibilityBreach) → List VatResponsibilityBreach
  | [] => []
  | (found, breach) :: rest => if found then breach :: breachWhen rest else breachWhen rest

private def vatResponsibility (f : VatResponsibilityFacts) : VatResponsibilityResult :=
  let hasTax := f.filingKind != .recapitulativeStatement325
  let nominal : Option Day :=
    if hasTax then some (twentyFifthAfter f.periodYear f.periodMonth) else f.recapitulativeDueDay
  let badDates := f.filingDay.any (fun d => decide (f.checkDay < d)) ||
    (!f.returnFiled && f.filingDay.isSome) ||
    f.filingDay.any (fun d => decide (d < ymd f.periodYear f.periodMonth 1)) ||
    (!hasTax && f.recapitulativeDueDay.any fun d => decide (d ≤ monthEnd f.periodYear f.periodMonth)) ||
    f.paidByDeadlineLei.any (fun p => decide (p < 0))
  if f.periodMonth < 1 || 12 < f.periodMonth then ⟨.invalidInput, [], none, none, none, none, [], []⟩
  else if badDates then ⟨.invalidInput, [], none, none, none, none, [], []⟩
  else if !f.obligedToPayVat then ⟨.outsideNotObligedToPayVat, [], none, none, none, none, [], []⟩
  else
    let effective := nominal.bind fun d => if hasTax then rollCentralBudget d else rollForward d
    let passed := effective.any fun due => decide (due < f.checkDay)
    let vatDue := f.correctVatLei.any fun c => decide (0 < c)
    let openFacts : List FactKey :=
      (if hasTax || f.recapitulativeDueDay.isSome then [] else [.inputFact "f_recapitulative_due_date" none]) ++
      (if !hasTax || !(f.returnFiled || passed) || f.correctVatLei.isSome then [] else [.inputFact "f_correct_vat_lei" none]) ++
      (if !hasTax || !f.returnFiled || f.declaredVatLei.isSome then [] else [.inputFact "f_declared_vat_lei" none]) ++
      (if !hasTax || !passed || !vatDue || f.paidByDeadlineLei.isSome then [] else [.inputFact "f_paid_by_deadline_lei" none]) ++
      (if !f.returnFiled || f.filingDay.isSome then [] else [.inputFact "f_filing_date" none]) ++
      (if !f.returnFiled || f.filedWithCompetentAuthority.isSome then [] else [.inputFact "f_filed_with_competent_authority" none])
    let difference := if hasTax && f.returnFiled then
        f.correctVatLei.bind fun c => f.declaredVatLei.map fun d => c - d
      else none
    let unpaid := if hasTax && passed then
        f.correctVatLei.bind fun c => if c ≤ 0 then some 0 else f.paidByDeadlineLei.map (vatUnpaid c)
      else none
    let breaches := breachWhen [
      (difference.any (fun x => x != 0), .vatCalculatedIncorrectly),
      (unpaid.any (fun x => decide (0 < x)), .vatNotPaidByDeadline),
      (effective.any (fun due => f.filingDay.any fun d => decide (due < d)), .filedAfterDeadline),
      (!f.returnFiled && passed, .notFiledByDeadline),
      (f.returnFiled && f.filedWithCompetentAuthority == some false, .filedWithWrongAuthority)]
    let status : VatResponsibilityStatus :=
      if !breaches.isEmpty then .breachesFound
      else if !openFacts.isEmpty then .needsEvidence
      else if effective.isNone then .deadlineOutsideHolidayCalendar
      else if !passed then .deadlineStillOpen
      else .noBreachOnSuppliedFacts
    let missing := if status == .needsEvidence then openFacts else []
    let unchecked := if status == .breachesFound then openFacts else []
    ⟨status, breaches, nominal, effective, difference, unpaid, missing, unchecked⟩

/-- The deadline is the 25th of the next month. The earlier deadline of Art. 324(2) for means of transport,
    before their registration in Romania, is outside this evaluator. VAT amounts are requested only when
    they can matter: the correct VAT after filing or after the deadline, and the payment after the deadline
    when VAT is due. A proven breach is reported even while other facts are missing. A filing dated before the last
    month of the period began, or a recapitulative deadline that falls before that month ended, cannot belong to
    the period and is rejected. -/
def evalArt327TaxpayerResponsibility (f : VatResponsibilityFacts) : Verdict VatResponsibilityResult :=
  if ymd f.periodYear 12 31 < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (vatResponsibility f)

/-! ## 7. The ministry's database (Art. 328) -/

inductive VatDatabaseStatus where
  | withinDatabaseScope
  | outsidePersonNotTaxable
  | outsidePersonNotVatRegistered
deriving DecidableEq, Repr

inductive VatDatabaseAuthority where
  | ministryOfPublicFinance
deriving DecidableEq, Repr

structure VatDatabaseResult where
  status : VatDatabaseStatus
  responsibleAuthority : VatDatabaseAuthority
  createsTaxpayerFilingDuty : Bool
deriving DecidableEq, Repr

/-- Art. 328 covers operations of taxable persons registered for VAT. The duty to create the database
    rests with the ministry, and the article itself imposes no filing on the registered person. -/
def evalArt328DatabaseScope (taxablePerson registeredForVat : Bool) : VatDatabaseResult :=
  ⟨if !taxablePerson then .outsidePersonNotTaxable
   else if !registeredForVat then .outsidePersonNotVatRegistered
   else .withinDatabaseScope, .ministryOfPublicFinance, false⟩

/-! ## 8. Correcting an invoice or a self-invoice (Art. 330(1), (4), HG 1/2016 Title VII point 108) -/

inductive CorrectedDocument where
  | invoiceOrEquivalentDocument
  | selfInvoice
deriving DecidableEq, Repr

inductive CorrectionIssuer where
  | registeredForVatInRomania
  | notRegisteredAndNotObliged
  | notRegisteredButObliged
deriving DecidableEq, Repr

inductive CorrectionForm where
  | singleCombinedDocument
  | correctDocumentPlusNegativeDocument
  | negativeDocumentOnly
deriving DecidableEq, Repr

structure InvoiceCorrectionFacts where
  document : CorrectedDocument
  issuer : CorrectionIssuer
  transmittedToRecipient : Option Bool
  selfInvoiceWhollyCancelled : Option Bool
  originalBaseLei : Rat
  originalVatLei : Rat
  correctBaseLei : Rat
  correctVatLei : Rat
  taxRegimeChanges : Option Bool
  formUsed : Option CorrectionForm
  originalNumberAndDateStated : Option Bool
  negativeValuesMarked : Option Bool
  originalInformationRestated : Option Bool
  correctInformationStated : Option Bool
  issuedConcurrently : Option Bool
deriving DecidableEq, Repr

inductive CorrectionRoute where
  | cancelAndIssueNewInvoice
  | combinedOrConcurrentCorrection
  | negativeSelfInvoiceOnly
  | amendingDocumentArt319Par2
deriving DecidableEq, Repr

inductive CorrectionDefect where
  | formDoesNotMatchRoute
  | originalNumberOrDateNotStated
  | negativeValuesNotMarked
  | originalInformationNotRestated
  | correctInformationNotStated
  | documentsNotConcurrent
deriving DecidableEq, Repr

inductive InvoiceCorrectionStatus where
  | routeDetermined
  | documentMeetsCheckedRequirements
  | documentDefective
  | unregisteredButObligedNeedsReview
  | negativeValuesNeedReview
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure InvoiceCorrectionResult where
  status : InvoiceCorrectionStatus
  route : Option CorrectionRoute
  reversalBaseLei : Option Rat
  reversalVatLei : Option Rat
  baseChangeLei : Option Rat
  vatChangeLei : Option Rat
  changesVatReturn : Option Bool
  defects : List CorrectionDefect
  missingFacts : List MissingFact
deriving DecidableEq, Repr

private def defectWhen : List (Bool × CorrectionDefect) → List CorrectionDefect
  | [] => []
  | (found, defect) :: rest => if found then defect :: defectWhen rest else defectWhen rest

/-- Checks the correction document against its route. Only facts the chosen form needs are requested. -/
private def checkCorrection (f : InvoiceCorrectionFacts) (route : CorrectionRoute) (form : CorrectionForm) :
    List CorrectionDefect × List MissingFact :=
  let onlyNegative := route == .negativeSelfInvoiceOnly
  if (form == .negativeDocumentOnly) != onlyNegative then ([.formDoesNotMatchRoute], [])
  else
    let combined := form == .singleCombinedDocument
    let paired := form == .correctDocumentPlusNegativeDocument
    (defectWhen [
      (f.originalNumberAndDateStated == some false, .originalNumberOrDateNotStated),
      (f.negativeValuesMarked == some false, .negativeValuesNotMarked),
      (combined && f.originalInformationRestated == some false, .originalInformationNotRestated),
      (!onlyNegative && f.correctInformationStated == some false, .correctInformationNotStated),
      (paired && f.issuedConcurrently == some false, .documentsNotConcurrent)],
     absentFacts [
      (f.originalNumberAndDateStated.isSome, .originalNumberAndDateStated),
      (f.negativeValuesMarked.isSome, .negativeValuesMarked),
      (!combined || f.originalInformationRestated.isSome, .originalInformationRestated),
      (onlyNegative || f.correctInformationStated.isSome, .correctInformationStated),
      (!paired || f.issuedConcurrently.isSome, .issuedConcurrently)])

def evalArt330InvoiceCorrection (f : InvoiceCorrectionFacts) : InvoiceCorrectionResult :=
  let baseChange := f.correctBaseLei - f.originalBaseLei
  let vatChange := f.correctVatLei - f.originalVatLei
  let sameAmounts := baseChange == 0 && vatChange == 0
  let stop (s : InvoiceCorrectionStatus) (missing : List MissingFact) : InvoiceCorrectionResult :=
    ⟨s, none, none, none, none, none, none, [], missing⟩
  let corrected (route : CorrectionRoute) : InvoiceCorrectionResult :=
    let askRegime := f.document == .invoiceOrEquivalentDocument && sameAmounts
    let changesReturn : Option Bool :=
      if !sameAmounts then some true
      else if askRegime then f.taxRegimeChanges
      else none
    let regimeMissing := absentFacts [(!askRegime || f.taxRegimeChanges.isSome, .taxRegimeChanges)]
    let (defects, formMissing) := match f.formUsed with
      | none => ([], [])
      | some form => checkCorrection f route form
    let missing := regimeMissing ++ formMissing
    let status : InvoiceCorrectionStatus :=
      if !defects.isEmpty then .documentDefective
      else if !missing.isEmpty then .needsEvidence
      else if f.formUsed.isNone then .routeDetermined
      else .documentMeetsCheckedRequirements
    ⟨status, some route, some (-f.originalBaseLei), some (-f.originalVatLei),
      some baseChange, some vatChange, changesReturn, defects, missing⟩
  match f.issuer with
  | .notRegisteredAndNotObliged =>
      ⟨.routeDetermined, some .amendingDocumentArt319Par2, none, none, some baseChange, some vatChange, none, [], []⟩
  | .notRegisteredButObliged => stop .unregisteredButObligedNeedsReview []
  | .registeredForVatInRomania =>
      if f.originalBaseLei < 0 || f.originalVatLei < 0 || f.correctBaseLei < 0 || f.correctVatLei < 0 then stop .negativeValuesNeedReview []
      else match f.document with
        | .invoiceOrEquivalentDocument =>
            match f.transmittedToRecipient with
            | none => stop .needsEvidence [.transmittedToRecipient]
            | some false =>
                ⟨.routeDetermined, some .cancelAndIssueNewInvoice, none, none,
                  some baseChange, some vatChange, none, [], []⟩
            | some true => corrected .combinedOrConcurrentCorrection
        | .selfInvoice =>
            match f.selfInvoiceWhollyCancelled with
            | none => stop .needsEvidence [.selfInvoiceWhollyCancelled]
            | some true =>
                if f.correctBaseLei != 0 || f.correctVatLei != 0 then stop .invalidInput []
                else corrected .negativeSelfInvoiceOnly
            | some false => corrected .combinedOrConcurrentCorrection

/-! ## 9. Documents for an adjusted taxable amount (Art. 330(2), (2^1) with Art. 287) -/

inductive AdjustmentGround287 where
  | litACancelledBeforeSupply
  | litBRefusalOrCancelledContract
  | litCLaterPriceReduction
  | litDBankruptcyOrReorganization
  | litEReturnedPackaging
  | litFUnpaidByIndividual
deriving DecidableEq, Repr

inductive TaxableAmountDirection where
  | reduces
  | increases
deriving DecidableEq, Repr

structure TaxableAmountAdjustmentFacts where
  eventDay : Day
  ground : AdjustmentGround287
  direction : TaxableAmountDirection
  adjustmentLei : Rat
  discountGrantedDirectlyToCustomer : Option Bool
deriving DecidableEq, Repr

inductive AdjustmentDocument where
  | adjustmentInvoice
  | summaryDocumentPerFiscalPeriod
deriving DecidableEq, Repr

inductive AdjustmentDocumentStatus where
  | documentDetermined
  | increaseNotProvidedByArt287
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure AdjustmentDocumentResult where
  status : AdjustmentDocumentStatus
  document : Option AdjustmentDocument
  invoiceValueLei : Option Rat
  negativeValueOrMentionRequired : Option Bool
  sendToRecipient : Option Bool
  missingFacts : List MissingFact
deriving DecidableEq, Repr

/-- Only letters d) and f) of Art. 287 provide for undoing an earlier adjustment, for example when the
    claim is collected later. The other letters only reduce the taxable amount. -/
private def AdjustmentGround287.allowsIncrease (g : AdjustmentGround287) : Bool :=
  g == .litDBankruptcyOrReorganization || g == .litFUnpaidByIndividual

private def adjustmentDocument (f : TaxableAmountAdjustmentFacts) : AdjustmentDocumentResult :=
  let reduces := f.direction == .reduces
  let signed := if reduces then -f.adjustmentLei else f.adjustmentLei
  let invoice : AdjustmentDocumentResult :=
    ⟨.documentDetermined, some .adjustmentInvoice, some signed, some reduces,
      some (f.ground != .litDBankruptcyOrReorganization), []⟩
  let stop (s : AdjustmentDocumentStatus) (missing : List MissingFact) : AdjustmentDocumentResult :=
    ⟨s, none, none, none, none, missing⟩
  if f.adjustmentLei ≤ 0 then stop .invalidInput []
  else if !reduces && !f.ground.allowsIncrease then stop .increaseNotProvidedByArt287 []
  else if f.ground != .litCLaterPriceReduction then invoice
  else match f.discountGrantedDirectlyToCustomer with
    | none => stop .needsEvidence [.discountGrantedDirectlyToCustomer]
    | some true => invoice
    | some false =>
        ⟨.documentDetermined, some .summaryDocumentPerFiscalPeriod, none, none, none, []⟩

def evalArt330AdjustmentDocument (f : TaxableAmountAdjustmentFacts) : Verdict AdjustmentDocumentResult :=
  if f.eventDay < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (adjustmentDocument f)

/-! ## 10. Correction invoices after an inspection or a late registration (Art. 330(3), (3^1)) -/

inductive LaterCorrectionBasis where
  | vatAssessedByInspection
  | unregisteredSmallBusinessAssessed
  | ownCorrectionOfLateRegistration
deriving DecidableEq, Repr

structure LaterCorrectionFacts where
  basis : LaterCorrectionBasis
  correctionInvoiceDay : Day
  vatAssessedAndPayable : Option Bool
  assessmentDay : Option Day
  annotatedAfterInspection : Option Bool
  operationDay : Option Day
  thresholdExceededDay : Option Day
  normalRegimeAppliedFromDay : Option Day
  registrationCompletedDay : Option Day
  recipientReceiptDay : Option Day
deriving DecidableEq, Repr

inductive LaterCorrectionStatus where
  | checkedConditionsMet
  | inspectionMentionMissing
  | notAllowedNoAssessedVat
  | notAllowedBeforeAssessment
  | notAllowedBeforeRegistration
  | sameDayOrderNeedsReview
  | operationOutsideEligiblePeriod
  | historicalRegistrationRulesNeeded
  | beforeArt330Par3s1
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure LaterCorrectionResult where
  status : LaterCorrectionStatus
  separateReturnHeading : Option Bool
  supplierCollectsInvoicedVatAgain : Option Bool
  recipientDeductionWithinArt297Limits : Option Bool
  oneYearDeductionNominalDay : Option Day
  oneYearDeductionLimitDay : Option Day
  normalRegimeDueFromDay : Option Day
  missingFacts : List MissingFact
deriving DecidableEq, Repr

/-- OG 22/2025 inserted Art. 330(3^1) and Art. 310(6^2). -/
private def par3s1EffectiveDay : Day := ymd 2025 9 1

/-- The day from which a person over the threshold owed the normal regime. From 1 September 2025 it is the day the
    threshold was exceeded (Art. 310(6)). OG 22/2025 Art. III(1) moves it to 10 September 2025 when 395,000 lei was
    exceeded in August 2025. Art. III(5) keeps the earlier registration rules for earlier months. -/
private def normalRegimeDueFrom (exceeded : Day) : Option Day :=
  if exceeded < ymd 2025 8 1 then none
  else if exceeded < par3s1EffectiveDay then some (ymd 2025 9 10)
  else some exceeded

/-- One year after `d`, with 29 February ending on 28 February (CPC Art. 181(1) point 3). -/
private def oneYearAfter (d : Day) : Day :=
  let (y, m, dd) := Core.dayToYmd d
  ymd (y + 1) m (min dd (daysInMonth (y + 1) m))

private def laterCorrection (f : LaterCorrectionFacts) : LaterCorrectionResult :=
  let nominal := f.recipientReceiptDay.map oneYearAfter
  let limit := nominal.bind rollForward
  let stop (s : LaterCorrectionStatus) (missing : List MissingFact) : LaterCorrectionResult :=
    ⟨s, none, none, none, none, none, none, missing⟩
  if f.recipientReceiptDay.any (fun d => decide (d < f.correctionInvoiceDay)) then stop .invalidInput []
  else match f.basis with
    | .ownCorrectionOfLateRegistration =>
        let order (a b : Option Day) : Bool := a.any fun x => b.any fun y => decide (y < x)
        let correction := some f.correctionInvoiceDay
        let due := f.thresholdExceededDay.bind normalRegimeDueFrom
        if f.correctionInvoiceDay < par3s1EffectiveDay then stop .beforeArt330Par3s1 []
        else if order f.thresholdExceededDay f.normalRegimeAppliedFromDay ||
            order f.thresholdExceededDay f.registrationCompletedDay || order f.thresholdExceededDay correction ||
            order f.operationDay correction || order f.normalRegimeAppliedFromDay correction then
          stop .invalidInput []
        else if f.thresholdExceededDay.isSome && due.isNone then stop .historicalRegistrationRulesNeeded []
        else if order due f.operationDay ||
            f.operationDay.any (fun o => f.normalRegimeAppliedFromDay.any fun n => decide (n ≤ o)) then
          { stop .operationOutsideEligiblePeriod [] with normalRegimeDueFromDay := due }
        else if f.registrationCompletedDay.any (fun r => decide (f.correctionInvoiceDay < r)) then
          stop .notAllowedBeforeRegistration []
        else
          let missing := absentFacts [
            (f.thresholdExceededDay.isSome, .thresholdExceededDay),
            (f.normalRegimeAppliedFromDay.isSome, .normalRegimeAppliedFromDay),
            (f.registrationCompletedDay.isSome, .registrationCompletedDay),
            (f.operationDay.isSome, .operationDay)]
          if !missing.isEmpty then stop .needsEvidence missing
          else if f.registrationCompletedDay == some f.correctionInvoiceDay then stop .sameDayOrderNeedsReview []
          else ⟨.checkedConditionsMet, none, none, some true, nominal, limit, due, []⟩
    | .vatAssessedByInspection | .unregisteredSmallBusinessAssessed =>
        if f.vatAssessedAndPayable == some false then stop .notAllowedNoAssessedVat []
        else if f.assessmentDay.any (fun a => decide (f.correctionInvoiceDay < a)) then
          stop .notAllowedBeforeAssessment []
        else if f.annotatedAfterInspection == some false then stop .inspectionMentionMissing []
        else
          let missing := absentFacts [
            (f.vatAssessedAndPayable.isSome, .vatAssessedAndPayable),
            (f.assessmentDay.isSome, .assessmentDay),
            (f.annotatedAfterInspection.isSome, .annotatedAfterInspection)]
          if !missing.isEmpty then stop .needsEvidence missing
          else ⟨.checkedConditionsMet, some true, some false, some true, nominal, limit, none, []⟩

/-- Art. 330(3), (3^1) with HG point 108(4)-(5). The result covers the assessment or registration, the dates and the
    inspection mention. Without the mention no deduction or return entry is confirmed. The one-year limit of Art. 301(2)
    moves to the next working day. The result does not decide whether the issue period that point 108(4) takes from
    Art. 301(2) has expired. An operation, or a start of the normal regime, after the correction invoice is rejected,
    because the invoice corrects operations from a period that has already ended. -/
def evalArt330LaterCorrection (f : LaterCorrectionFacts) : Verdict LaterCorrectionResult :=
  if f.correctionInvoiceDay < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (laterCorrection f)

/-! ## 11. Domestic reverse-charge scope (Art. 331(1), (2), (5)-(7), HG 1/2016 Title VII point 109) -/

inductive ReverseChargeItem where
  | litA1FerrousAndNonFerrousScrap
  | litA2MetalResidues
  | litA3RecyclableMaterials
  | litA4ProcessedRecyclables
  | litA4Ingots
  | assetForDismantlingOrElectronicWaste
  | litBTimber
  | litCCerealsAndTechnicalCrops
  | litDEmissionAllowances
  | litEElectricity
  | litFGreenCertificates
  | litGBuildingsAndLand
  | litHInvestmentGold
  | litHRawOrSemiFinishedGold
  | litIMobilePhones
  | litJIntegratedCircuits
  | litKConsolesTabletsLaptops
  | litLNaturalGas
  | notListed
deriving DecidableEq, Repr

inductive PhoneSupplyForm where
  | voiceCapableDevice
  | deviceWithAccessoriesInOnePackage
  | accessoriesSoldSeparately
  | dataOnlyDevice
deriving DecidableEq, Repr

inductive EnergyBuyerRoute where
  | annualDeclarationAndAnafList
  | electricityMarketOperator
  | electricitySinglePurchaser
  | gasMarketOperator
  | licenceObtainedInDeliveryYear
deriving DecidableEq, Repr

structure ReverseChargeScopeFacts where
  chargeabilityDay : Day
  item : ReverseChargeItem
  placeInRomania : Option Bool
  taxableOperation : Option Bool
  supplierRegisteredArt316 : Option Bool
  buyerRegisteredArt316 : Option Bool
  cnCode : Option Nat
  cropIntendedForFinalConsumers : Option Bool
  ingotOnlyFromListedMetalWaste : Option Bool
  buyerEnvironmentalPermitCopyHeld : Option Bool
  acquiredForDismantlingOrTreatment : Option Bool
  realEstateTaxed : Option Bool
  supplierOptedToTaxGold : Option Bool
  goldFinenessPerMille : Option Rat
  phoneSupplyForm : Option PhoneSupplyForm
  soldBeforeIntegration : Option Bool
  invoiceElectronicsBaseLei : Option Rat
  buyerEstablishedInRomania : Option Bool
  energyBuyerRoute : Option EnergyBuyerRoute
  buyerHoldsAnreLicence : Option Bool
  buyerHoldsMarketAdministrationLicence : Option Bool
  soldOnDayAheadOrIntradayMarket : Option Bool
  buyerIsTransactionCounterparty : Option Bool
  buyerOnAnafList : Option Bool
  buyerDeclarationReceived : Option Bool
deriving DecidableEq, Repr

inductive ReverseChargeFailure where
  | itemNotListed
  | placeOutsideRomania
  | operationNotTaxable
  | supplierNotRegisteredArt316
  | buyerNotRegisteredArt316
  | temporaryMeasureExpired
  | nomenclatureCodeNotListed
  | cropForFinalConsumers
  | ingotCompositionNotEligible
  | environmentalPermitMissing
  | notAcquiredForDismantlingOrTreatment
  | realEstateExempt
  | goldNotTaxedByOption
  | goldBelow325PerMille
  | notVoiceCapablePhone
  | circuitAlreadyIntegrated
  | electronicsBelow22500Lei
  | energyBuyerNotEstablishedInRomania
  | energyBuyerWithoutLicence
  | energyBuyerWithoutMarketAdministrationLicence
  | notSoldOnDayAheadOrIntradayMarket
  | energyBuyerNotCounterparty
  | energyBuyerNotOnAnafList
  | energyBuyerDeclarationMissing
deriving DecidableEq, Repr

inductive ReverseChargeScopeStatus where
  | reverseChargeApplies
  | reverseChargeDoesNotApply
  | classificationConflict
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure ReverseChargeScopeResult where
  status : ReverseChargeScopeStatus
  buyerLiableForVat : Option Bool
  failedCondition : Option ReverseChargeFailure
  temporaryMeasureEndDay : Option Day
  missingFacts : List MissingFact
deriving DecidableEq, Repr

private def ReverseChargeItem.category : ReverseChargeItem → Option RoFiscal.Articles.TitleVII.ReverseChargeCategory
  | .litA1FerrousAndNonFerrousScrap | .litA2MetalResidues | .litA3RecyclableMaterials
  | .litA4ProcessedRecyclables | .litA4Ingots | .assetForDismantlingOrElectronicWaste => some .scrapWaste
  | .litBTimber => some .timber
  | .litCCerealsAndTechnicalCrops => some .cerealsTechPlants
  | .litDEmissionAllowances => some .co2Allowances
  | .litEElectricity => some .electricityTrader
  | .litFGreenCertificates => some .greenCertificates
  | .litGBuildingsAndLand => some .taxedRealEstate
  | .litHInvestmentGold | .litHRawOrSemiFinishedGold => some .investmentGold
  | .litIMobilePhones => some .mobilePhones
  | .litJIntegratedCircuits => some .integratedCircuits
  | .litKConsolesTabletsLaptops => some .consolesTabletsLaptops
  | .litLNaturalGas => some .naturalGasTrader
  | .notListed => none

/-- Eight-digit codes inside the headings of HG 1/2016 Title VII point 109(7). -/
private def listedCropCode (code : Nat) : Bool :=
  [1001, 1002, 1003, 1004, 1005, 1201, 1205].contains (code / 10000) ||
  [120400, 120600, 121291].contains (code / 100) || code == 10086000

/-- Integrated circuits (HG point 109(12)). -/
private def circuitCode (code : Nat) : Bool := code / 10000 == 8542

/-- Game consoles, and tablets and laptops (HG point 109(16)). -/
private def consoleOrPortableComputerCode (code : Nat) : Bool := code == 95045000 || code == 84713000

/-- The code named for mobile phones in HG point 109(9). -/
private def mobilePhoneCode (code : Nat) : Bool := code == 85171200

/-- Natural gas (Art. 355(3) letter f). -/
private def naturalGasCode (code : Nat) : Bool := code == 27111100 || code == 27112100

/-- Electricity (Art. 358(1)). -/
private def electricityCode (code : Nat) : Bool := code / 10000 == 2716

/-- The listed item that a code names by itself, where the Fiscal Code or HG point 109 defines the item by code. -/
private def itemNamedByCode (code : Nat) : Option ReverseChargeItem :=
  if listedCropCode code then some .litCCerealsAndTechnicalCrops
  else if circuitCode code then some .litJIntegratedCircuits
  else if consoleOrPortableComputerCode code then some .litKConsolesTabletsLaptops
  else if mobilePhoneCode code then some .litIMobilePhones
  else if naturalGasCode code then some .litLNaturalGas
  else if electricityCode code then some .litEElectricity
  else none

/-- Whether a supplied code can describe the selected item. A code that names one listed item contradicts every other
    selection, with three exceptions. Point 109(9) admits multifunction phones classified as portable computers or
    consoles. Point 109(5) covers fixed assets and electronic equipment sold for dismantling or treatment, which keep
    the code of the equipment. Gas and electricity sold to a buyer who is not a trader are not listed. A code that
    names no listed item contradicts only the items that are defined entirely by their codes. An unlisted crop code
    is a failed condition of letter c), not a contradiction. -/
private def ReverseChargeItem.agreesWithCode (item : ReverseChargeItem) (code : Nat) : Bool :=
  match itemNamedByCode code with
  | some named =>
      named == item ||
      (item == .litIMobilePhones && named == .litKConsolesTabletsLaptops) ||
      (item == .assetForDismantlingOrElectronicWaste &&
        (named == .litKConsolesTabletsLaptops || named == .litIMobilePhones)) ||
      (item == .notListed && (named == .litLNaturalGas || named == .litEElectricity))
  | none =>
      !(item == .litJIntegratedCircuits || item == .litKConsolesTabletsLaptops ||
        item == .litEElectricity || item == .litLNaturalGas)

/-- The market operator and single purchaser routes belong to one kind of energy each. -/
private def EnergyBuyerRoute.fits (item : ReverseChargeItem) : EnergyBuyerRoute → Bool
  | .electricityMarketOperator | .electricitySinglePurchaser => item != .litLNaturalGas
  | .gasMarketOperator => item != .litEElectricity
  | .annualDeclarationAndAnafList | .licenceObtainedInDeliveryYear => true

private def validCnCode (code : Nat) : Bool := decide (1000000 ≤ code ∧ code ≤ 99999999)

/-- A condition of the regime: its known outcome, the input that settles it and the reason when it fails. -/
private structure ReverseChargeCondition where
  met : Option Bool
  fact : MissingFact
  failure : ReverseChargeFailure

private def electronicsConditions (f : ReverseChargeScopeFacts) : List ReverseChargeCondition :=
  [⟨f.invoiceElectronicsBaseLei.map (fun b => decide (22500 ≤ b)), .invoiceElectronicsBaseLei, .electronicsBelow22500Lei⟩]

/-- Letters e) and l) treat four buyers as traders: the licensed operator of the electricity markets for day-ahead and
    intraday transactions, the single purchaser of electricity, the licensed operator of the gas markets where it is
    the counterparty, and a licensed trader with its declaration. A trading licence does not replace the licence to
    administer the market. -/
private def energyConditions (f : ReverseChargeScopeFacts) : List ReverseChargeCondition :=
  let established : ReverseChargeCondition :=
    ⟨f.buyerEstablishedInRomania, .buyerEstablishedInRomania, .energyBuyerNotEstablishedInRomania⟩
  let licence : ReverseChargeCondition :=
    ⟨f.buyerHoldsAnreLicence, .buyerHoldsAnreLicence, .energyBuyerWithoutLicence⟩
  let marketLicence : ReverseChargeCondition :=
    ⟨f.buyerHoldsMarketAdministrationLicence, .buyerHoldsMarketAdministrationLicence,
      .energyBuyerWithoutMarketAdministrationLicence⟩
  match f.energyBuyerRoute with
  | none => [established, ⟨none, .energyBuyerRoute, .energyBuyerNotOnAnafList⟩]
  | some .electricityMarketOperator =>
      [established, marketLicence,
        ⟨f.soldOnDayAheadOrIntradayMarket, .soldOnDayAheadOrIntradayMarket, .notSoldOnDayAheadOrIntradayMarket⟩]
  | some .electricitySinglePurchaser => [established]
  | some .gasMarketOperator =>
      [established, marketLicence,
        ⟨f.buyerIsTransactionCounterparty, .buyerIsTransactionCounterparty, .energyBuyerNotCounterparty⟩]
  | some .annualDeclarationAndAnafList =>
      [established, licence, ⟨f.buyerOnAnafList, .buyerOnAnafList, .energyBuyerNotOnAnafList⟩]
  | some .licenceObtainedInDeliveryYear =>
      [established, licence, ⟨f.buyerDeclarationReceived, .buyerDeclarationReceived, .energyBuyerDeclarationMissing⟩]

private def itemConditions (f : ReverseChargeScopeFacts) : List ReverseChargeCondition :=
  match f.item with
  | .litA4Ingots =>
      [⟨f.ingotOnlyFromListedMetalWaste, .ingotOnlyFromListedMetalWaste, .ingotCompositionNotEligible⟩]
  | .assetForDismantlingOrElectronicWaste =>
      [⟨f.buyerEnvironmentalPermitCopyHeld, .buyerEnvironmentalPermitCopyHeld, .environmentalPermitMissing⟩,
       ⟨f.acquiredForDismantlingOrTreatment, .acquiredForDismantlingOrTreatment, .notAcquiredForDismantlingOrTreatment⟩]
  | .litCCerealsAndTechnicalCrops =>
      [⟨f.cnCode.map listedCropCode, .cnCode, .nomenclatureCodeNotListed⟩,
       ⟨f.cropIntendedForFinalConsumers.map (!·), .cropIntendedForFinalConsumers, .cropForFinalConsumers⟩]
  | .litGBuildingsAndLand => [⟨f.realEstateTaxed, .realEstateTaxed, .realEstateExempt⟩]
  | .litHInvestmentGold => [⟨f.supplierOptedToTaxGold, .supplierOptedToTaxGold, .goldNotTaxedByOption⟩]
  | .litHRawOrSemiFinishedGold =>
      [⟨f.goldFinenessPerMille.map (fun g => decide (325 ≤ g)), .goldFinenessPerMille, .goldBelow325PerMille⟩]
  | .litIMobilePhones =>
      ⟨f.phoneSupplyForm.map (fun p => p == .voiceCapableDevice || p == .deviceWithAccessoriesInOnePackage),
        .phoneSupplyForm, .notVoiceCapablePhone⟩ :: electronicsConditions f
  | .litJIntegratedCircuits =>
      ⟨f.soldBeforeIntegration, .soldBeforeIntegration, .circuitAlreadyIntegrated⟩ :: electronicsConditions f
  | .litKConsolesTabletsLaptops => electronicsConditions f
  | .litEElectricity | .litLNaturalGas => energyConditions f
  | _ => []

private def commonConditions (f : ReverseChargeScopeFacts) : List ReverseChargeCondition :=
  [⟨f.placeInRomania, .placeInRomania, .placeOutsideRomania⟩,
   ⟨f.taxableOperation, .taxableOperation, .operationNotTaxable⟩,
   ⟨f.supplierRegisteredArt316, .supplierRegisteredArt316, .supplierNotRegisteredArt316⟩,
   ⟨f.buyerRegisteredArt316, .buyerRegisteredArt316, .buyerNotRegisteredArt316⟩]

/-- The facts as the reviewed `evalDomesticReverseCharge` takes them. An unknown yes/no fact is passed as no. -/
private def reviewedFacts (f : ReverseChargeScopeFacts) : RoFiscal.Articles.TitleVII.DomesticReverseChargeFacts :=
  { chargeabilityDay := f.chargeabilityDay
    placeInRomania := f.placeInRomania == some true
    isTaxableOp := f.taxableOperation == some true
    supplierRegisteredArt316 := f.supplierRegisteredArt316 == some true
    buyerRegisteredArt316 := f.buyerRegisteredArt316 == some true
    category := f.item.category
    invoiceQualifyingBaseBani := ((f.invoiceElectronicsBaseLei.getD 0) * 100).floor.toNat
    buyerOnAnafTraderList := f.buyerOnAnafList
    energyTraderRoute := match f.energyBuyerRoute with
      | some .electricityMarketOperator | some .electricitySinglePurchaser => .marketOperatorOrSingleAcquirer
      | some .gasMarketOperator => .gasCentralizedMarketOperatorCounterparty
      | some .licenceObtainedInDeliveryYear =>
          .firstYearLicenceSellerDeclaration f.buyerHoldsAnreLicence f.buyerDeclarationReceived
      | _ => .annualAnafTraderList }

private def reverseChargeScope (f : ReverseChargeScopeFacts) : ReverseChargeScopeResult :=
  let temporary := f.item.category.any RoFiscal.Articles.TitleVII.ReverseChargeCategory.hasArt331Sunset
  let endDay := if temporary then some (RoFiscal.Articles.TitleVII.art331SunsetDayOn f.chargeabilityDay) else none
  let fails (r : ReverseChargeFailure) : ReverseChargeScopeResult :=
    ⟨.reverseChargeDoesNotApply, some false, some r, endDay, []⟩
  if f.cnCode.any (!validCnCode ·) ||
      f.invoiceElectronicsBaseLei.any (fun b => decide (b < 0)) ||
      f.goldFinenessPerMille.any (fun g => decide (g < 0 ∨ 1000 < g)) ||
      f.energyBuyerRoute.any (!EnergyBuyerRoute.fits f.item ·) then
    ⟨.invalidInput, none, none, none, []⟩
  else if f.cnCode.any (!f.item.agreesWithCode ·) then
    match (commonConditions f).find? (·.met == some false) with
    | some c => ⟨.reverseChargeDoesNotApply, some false, some c.failure, none, []⟩
    | none => ⟨.classificationConflict, none, none, none, []⟩
  else if f.item == .notListed then fails .itemNotListed
  else if temporary && decide (RoFiscal.Articles.TitleVII.art331SunsetDayOn f.chargeabilityDay < f.chargeabilityDay) then fails .temporaryMeasureExpired
  else
    let conditions := commonConditions f ++ itemConditions f
    match conditions.find? (·.met == some false) with
    | some c => fails c.failure
    | none =>
        match conditions.filter (·.met == none) with
        | [] =>
            match RoFiscal.Articles.TitleVII.evalDomesticReverseCharge (reviewedFacts f) with
            | .value true => ⟨.reverseChargeApplies, some true, none, endDay, []⟩
            | _ => ⟨.invalidInput, none, none, none, []⟩
        | open_ => ⟨.needsEvidence, none, none, endDay, open_.map (·.fact)⟩

/-- Art. 331(1), (2), (5)-(7). One failed condition settles the answer and no further fact is requested.
    When the code and the selected item contradict each other, only the conditions common to all items can settle it.
    The regime applies only when the reviewed evaluator also returns yes. The end date of letters c)-f)
    and i)-l), reported with the answer and tested for expiry, is the end day of Art. 331(6) in force on the
    chargeability day: 31 December 2026 until 10 December 2026, 31 December 2030 under OUG 52/2026. -/
def evalArt331ReverseChargeScope (f : ReverseChargeScopeFacts) : Verdict ReverseChargeScopeResult :=
  if f.chargeabilityDay < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (reverseChargeScope f)

/-! ## 12. Invoice and VAT return entries (Art. 331(3), HG point 109(1)-(2)) -/

structure ReverseChargeEntryFacts where
  reverseChargeApplies : Bool
  taxableBaseLei : Rat
  vatRate : Rat
  deductibleShare : Rat
  invoiceShowsCollectedVat : Option Bool
  invoiceStatesReverseCharge : Option Bool
deriving DecidableEq, Repr

inductive ReverseChargeInvoiceDefect where
  | supplierShowedCollectedVat
  | reverseChargeMentionMissing
deriving DecidableEq, Repr

inductive ReverseChargeEntryStatus where
  | entriesAndInvoiceDetermined
  | invoiceNeedsCorrection
  | outsideReverseCharge
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure ReverseChargeEntryResult where
  status : ReverseChargeEntryStatus
  collectedVatLei : Option Rat
  deductibleVatLei : Option Rat
  netVatPayableLei : Option Rat
  invoiceDefects : List ReverseChargeInvoiceDefect
  missingFacts : List MissingFact
deriving DecidableEq, Repr

/-- Romanian VAT rates from 2023, when the covered wording of Art. 331(2)(e) starts. -/
private def knownVatRates : List Rat := [5 / 100, 9 / 100, 11 / 100, 19 / 100, 21 / 100]

/-- The buyer owes the VAT whatever the invoice shows (Art. 331(1)). The deduction also needs an invoice without
    charged VAT and with the mention (Art. 331(3), HG point 109(1), (4)), so the deductible and net amounts are
    returned only for such an invoice. -/
def evalArt331InvoiceAndReturn (f : ReverseChargeEntryFacts) : ReverseChargeEntryResult :=
  if !f.reverseChargeApplies then ⟨.outsideReverseCharge, none, none, none, [], []⟩
  else if f.taxableBaseLei < 0 || !knownVatRates.contains f.vatRate ||
      f.deductibleShare < 0 || 1 < f.deductibleShare then ⟨.invalidInput, none, none, none, [], []⟩
  else
    let collected := f.taxableBaseLei * f.vatRate
    let deductible := collected * f.deductibleShare
    let defects : List ReverseChargeInvoiceDefect :=
      (if f.invoiceShowsCollectedVat == some true then [.supplierShowedCollectedVat] else []) ++
      (if f.invoiceStatesReverseCharge == some false then [.reverseChargeMentionMissing] else [])
    let missing := absentFacts [
      (f.invoiceShowsCollectedVat.isSome, .invoiceShowsCollectedVat),
      (f.invoiceStatesReverseCharge.isSome, .invoiceStatesReverseCharge)]
    let status : ReverseChargeEntryStatus :=
      if !defects.isEmpty then .invoiceNeedsCorrection
      else if !missing.isEmpty then .needsEvidence
      else .entriesAndInvoiceDetermined
    let sound := status == .entriesAndInvoiceDetermined
    ⟨status, some collected, if sound then some deductible else none,
      if sound then some (collected - deductible) else none, defects, missing⟩

/-! ## 13. Reverse charge left out (Art. 331(4), HG point 109(4)) -/

structure OmittedReverseChargeFacts where
  reverseChargeWasRequired : Bool
  supplierChargedVat : Bool
  invoiceStatesReverseCharge : Bool
  buyerDeductedChargedVat : Bool
  chargedVatLei : Rat
  deductedVatLei : Option Rat
  correctedUnderArt330 : Option Bool
deriving DecidableEq, Repr

inductive OmittedReverseChargeStatus where
  | buyerLosesDeduction
  | chargedVatNotDeductedCorrectionOpen
  | correctedReverseChargeEntriesApply
  | contradictoryInvoiceNeedsReview
  | onlyMentionMissing
  | reverseChargeNotOmitted
  | outsideReverseCharge
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

inductive ReverseChargeResponsibility where
  | supplierAndBuyer
deriving DecidableEq, Repr

structure OmittedReverseChargeResult where
  status : OmittedReverseChargeStatus
  responsibleParties : Option ReverseChargeResponsibility
  deductionRightDenied : Option Bool
  deductionToReverseLei : Option Rat
  invoiceCorrectionNeeded : Option Bool
  missingFacts : List MissingFact
deriving DecidableEq, Repr

/-- Art. 331(4) makes both parties responsible. HG point 109(4) denies the deduction right when the supplier
    charged VAT without the mention and the buyer deducted it, also when bankruptcy prevents a correction. The
    right is denied for the whole purchase, while the amount to reverse is only the VAT actually deducted. -/
def evalArt331OmittedReverseCharge (f : OmittedReverseChargeFacts) : OmittedReverseChargeResult :=
  let badDeduction := f.deductedVatLei.any fun d =>
    if f.buyerDeductedChargedVat then decide (d ≤ 0 ∨ f.chargedVatLei < d) else d != 0
  if f.chargedVatLei < 0 || (!f.supplierChargedVat && (f.chargedVatLei != 0 || f.buyerDeductedChargedVat)) ||
      (f.supplierChargedVat && f.chargedVatLei == 0) || badDeduction then
    ⟨.invalidInput, none, none, none, none, []⟩
  else if !f.reverseChargeWasRequired then ⟨.outsideReverseCharge, none, none, none, none, []⟩
  else if !f.supplierChargedVat then
    if f.invoiceStatesReverseCharge then
      ⟨.reverseChargeNotOmitted, some .supplierAndBuyer, some false, some 0, some false, []⟩
    else ⟨.onlyMentionMissing, some .supplierAndBuyer, some false, some 0, some true, []⟩
  else match f.correctedUnderArt330 with
    | none => ⟨.needsEvidence, some .supplierAndBuyer, none, none, none, [.correctedUnderArt330]⟩
    | some true => ⟨.correctedReverseChargeEntriesApply, some .supplierAndBuyer, none, none, some false, []⟩
    | some false =>
        if f.invoiceStatesReverseCharge then
          ⟨.contradictoryInvoiceNeedsReview, some .supplierAndBuyer, none, none, some true, []⟩
        else if f.buyerDeductedChargedVat then
          match f.deductedVatLei with
          | none => ⟨.needsEvidence, some .supplierAndBuyer, some true, none, some true, [.deductedVatLei]⟩
          | some deducted => ⟨.buyerLosesDeduction, some .supplierAndBuyer, some true, some deducted, some true, []⟩
        else ⟨.chargedVatNotDeductedCorrectionOpen, some .supplierAndBuyer, none, some 0, some true, []⟩

/-! ## 14. Energy trader declarations (Art. 331(2)(e), (l)) -/

structure EnergyTraderFacts where
  deliveryDay : Day
  licenceValidFromDay : Day
  mainlyResellsPurchasedEnergy : Bool
  ownConsumptionQuantity : Rat
  purchasedQuantity : Rat
  sellerReceivedEstimateDeclaration : Option Bool
  buyerOnAnafList : Option Bool
  declarationFiled : Option Bool
  declarationDay : Option Day
  conditionMetFromDay : Option Day
deriving DecidableEq, Repr

inductive EnergyDeclarationRoute where
  | annualDeclarationBy10December
  | decemberLicenceDeclarationBy20January
  | estimateSentToSeller
deriving DecidableEq, Repr

inductive EnergyTraderStatus where
  | supplierAppliesReverseCharge
  | supplierChargesVatCorrectionAllowed
  | supplierChargesVatNoCorrectionGround
  | supplierChargesVatDeclarationTimingOpen
  | supplierChargesVatCorrectionWindowUnclear
  | declarationYearNeedsReview
  | buyerIsNotTrader
  | buyerNotLicensedAtDelivery
  | temporaryMeasureExpired
  | invalidInput
  | needsEvidence
deriving DecidableEq, Repr

structure EnergyTraderResult where
  status : EnergyTraderStatus
  declarationRoute : Option EnergyDeclarationRoute
  referencePeriodStartDay : Option Day
  referencePeriodEndDay : Option Day
  declarationNominalDueDay : Option Day
  declarationWorkingDueDay : Option Day
  anafListPublicationDay : Option Day
  ownConsumptionShare : Option Rat
  missingFacts : List MissingFact
deriving DecidableEq, Repr

/-- Whether a filing on `filed` was late. Without a working-day date only an early filing is certain. -/
private def filedLate (nominal : Day) (working : Option Day) (filed : Day) : Option Bool :=
  match working with
  | some due => some (decide (due < filed))
  | none => if filed ≤ nominal then some false else none

private def energyTraderDeclaration (f : EnergyTraderFacts) : EnergyTraderResult :=
  let stop (s : EnergyTraderStatus) : EnergyTraderResult := ⟨s, none, none, none, none, none, none, none, []⟩
  let y := yearOf f.deliveryDay
  let ly := yearOf f.licenceValidFromDay
  if !decide (ymd 1990 1 1 ≤ f.licenceValidFromDay) ||
      f.purchasedQuantity ≤ 0 || f.ownConsumptionQuantity < 0 ||
      f.purchasedQuantity < f.ownConsumptionQuantity ||
      (f.declarationFiled == some false && f.declarationDay.isSome) then stop .invalidInput
  else if RoFiscal.Articles.TitleVII.art331SunsetDayOn f.deliveryDay < f.deliveryDay then stop .temporaryMeasureExpired
  else if f.deliveryDay < f.licenceValidFromDay then stop .buyerNotLicensedAtDelivery
  else
    let share := f.ownConsumptionQuantity / f.purchasedQuantity
    let isTrader := f.mainlyResellsPurchasedEnergy && decide (share ≤ 1 / 100)
    if ly == y then
      let answer (s : EnergyTraderStatus) (missing : List MissingFact) : EnergyTraderResult :=
        ⟨s, some .estimateSentToSeller, some f.licenceValidFromDay, some (ymd y 12 31),
          none, none, none, some share, missing⟩
      if !isTrader then answer .buyerIsNotTrader []
      else match f.sellerReceivedEstimateDeclaration with
        | none => answer .needsEvidence [.sellerReceivedEstimateDeclaration]
        | some true => answer .supplierAppliesReverseCharge []
        | some false => answer .supplierChargesVatNoCorrectionGround []
    else
      let december := ly + 1 == y && monthOf f.licenceValidFromDay == 12
      let nominal := if december then ymd y 1 20 else ymd (y - 1) 12 10
      let working := rollForward nominal
      let periodEnd := if december then ymd (y - 1) 12 31 else ymd (y - 1) 11 30
      let answer (s : EnergyTraderStatus) (missing : List MissingFact) : EnergyTraderResult :=
        ⟨s, some (if december then .decemberLicenceDeclarationBy20January else .annualDeclarationBy10December),
          some (if december then f.licenceValidFromDay else ymd (y - 1) 1 1),
          some periodEnd,
          some nominal, working,
          some (if december then ymd y 1 31 else ymd (y - 1) 12 31), some share, missing⟩
      let listedWithoutDeclaration := f.buyerOnAnafList == some true &&
        (f.declarationFiled == some false || f.declarationDay.any (fun filed => decide (f.deliveryDay < filed)) ||
          f.conditionMetFromDay.any fun start => decide (f.deliveryDay < start))
      let impossibleStart := f.conditionMetFromDay.any fun start => decide (start < f.licenceValidFromDay) ||
        f.declarationDay.any fun filed => filedLate nominal working filed != some false && decide (filed < start)
      if f.declarationDay.any (fun filed => decide (filed ≤ periodEnd)) || listedWithoutDeclaration ||
          impossibleStart then
        stop .invalidInput
      else if !isTrader then answer .buyerIsNotTrader []
      else if f.declarationDay.any (fun filed => decide (ymd y 12 1 ≤ filed)) then
        answer .declarationYearNeedsReview []
      else match f.buyerOnAnafList with
        | none => answer .needsEvidence [.buyerOnAnafList]
        | some true => answer .supplierAppliesReverseCharge []
        | some false =>
            match f.declarationFiled, f.declarationDay with
            | some false, _ => answer .supplierChargesVatNoCorrectionGround []
            | none, none => answer .needsEvidence [.declarationFiled]
            | some true, none => answer .needsEvidence [.declarationDay]
            | _, some filed =>
                match filedLate nominal working filed with
                | none => answer .supplierChargesVatDeclarationTimingOpen []
                | some false =>
                    answer (if december then .supplierChargesVatCorrectionAllowed
                      else .supplierChargesVatNoCorrectionGround) []
                | some true =>
                    if filed < f.deliveryDay then answer .supplierChargesVatCorrectionWindowUnclear []
                    else match f.conditionMetFromDay with
                      | none => answer .needsEvidence [.conditionMetFromDay]
                      | some start =>
                          if start ≤ f.deliveryDay then answer .supplierChargesVatCorrectionAllowed []
                          else answer .supplierChargesVatNoCorrectionGround []

/-- Art. 331(2)(e) point 2 and (l) point 2. The route follows the year the licence became valid. A buyer
    missing from the ANAF list at delivery is charged VAT. Correction invoices are allowed for a December
    licence declared by 20 January and for any late declaration covering the delivery day. The text does not
    settle whether a late filer also gets corrections for deliveries between the filing and the listing, so
    that stays open. A declaration cannot be filed before the period it covers has ended. The list names buyers who
    have filed, so a listed buyer who did not file, or filed after the delivery, is a contradiction. The stated start
    cannot precede the first licence, and in a late declaration it cannot follow the filing. From 1 December of the delivery year a declaration may
    already concern the next year, so the year it covers needs review. -/
def evalArt331EnergyTraderDeclaration (f : EnergyTraderFacts) : Verdict EnergyTraderResult :=
  if f.deliveryDay < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
  else .value (energyTraderDeclaration f)

/-! ## 15. Properties that hold for every input -/

/-- The duty starts above 25 payments, never at 25 (Art. 321^2(4)), whatever the state, identifier or quarter. -/
theorem threshold_is_strictly_above_25 (ms : String) (id n year q : Nat) (known : Option Bool)
    (hms : isMemberState ms = true) (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    (quarterlyThreshold ⟨year, q, [⟨ms, id, n, 0⟩], known⟩).thresholdExceeded =
      some (decide (25 < n)) := by
  have h1 : ¬ q < 1 := by omega
  have h2 : ¬ 4 < q := by omega
  by_cases hn : n ≤ 25
  · have hn' : ¬ 25 < n := by omega
    simp [quarterlyThreshold, hms, h1, h2, hn', countGroups, largestCount,
      countedPayments, sumLines, art321s2PaymentThreshold, hn, List.eraseDups_cons]
  · have hn' : 25 < n := by omega
    have hn0 : ¬ n = 0 := by omega
    simp [quarterlyThreshold, hms, h1, h2, hn', countGroups, largestCount,
      countedPayments, recordableInLines, recordableAbove, sumLines, art321s2PaymentThreshold, hn, hn0,
      List.eraseDups_cons]

/-- Reverse charge is confirmed only when the reviewed evaluator confirms it on the same facts. -/
theorem reverse_charge_agrees_with_reviewed_rule (f : ReverseChargeScopeFacts)
    (h : (reverseChargeScope f).status = .reverseChargeApplies) :
    RoFiscal.Articles.TitleVII.evalDomesticReverseCharge (reviewedFacts f) = .value true := by
  by_cases hv : RoFiscal.Articles.TitleVII.evalDomesticReverseCharge (reviewedFacts f) = .value true
  · exact hv
  · exfalso
    unfold reverseChargeScope at h
    dsimp only at h
    repeat' (first | split at h | (simp at h; done) | contradiction)

/-- The buyer is never made liable on a code that contradicts the selected item. -/
theorem reverse_charge_needs_matching_code (f : ReverseChargeScopeFacts)
    (h : (reverseChargeScope f).buyerLiableForVat = some true) :
    f.cnCode.any (!f.item.agreesWithCode ·) = false := by
  by_cases hc : f.cnCode.any (!f.item.agreesWithCode ·) = true
  · exfalso
    unfold reverseChargeScope at h
    simp only [hc] at h
    repeat' (first | split at h | (simp at h; done) | contradiction)
  · simpa using hc

/-- Both Art. 316 registrations, a taxable operation and a place in Romania are always needed (Art. 331(1), (5)). -/
theorem reverse_charge_needs_all_common_conditions (f : ReverseChargeScopeFacts)
    (h : (reverseChargeScope f).status = .reverseChargeApplies) :
    f.placeInRomania = some true ∧ f.taxableOperation = some true ∧
    f.supplierRegisteredArt316 = some true ∧ f.buyerRegisteredArt316 = some true := by
  have hv := reverse_charge_agrees_with_reviewed_rule f h
  unfold RoFiscal.Articles.TitleVII.evalDomesticReverseCharge at hv
  split at hv
  · simp at hv
  · split at hv
    · simp at hv
    · next hc =>
        simp only [reviewedFacts, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
          beq_iff_eq] at hc
        exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- A buyer with full deduction and a correct invoice owes nothing net for any valid base and rate. -/
theorem full_deduction_is_neutral (base rate : Rat)
    (hb : 0 ≤ base) (hr : knownVatRates.contains rate = true) :
    (evalArt331InvoiceAndReturn ⟨true, base, rate, 1, some false, some true⟩).netVatPayableLei = some 0 := by
  have h1 : ¬ base < 0 := Rat.not_lt.mpr hb
  have h2 : ¬ (1 : Rat) < 0 := by decide
  have h3 : ¬ (1 : Rat) < 1 := by decide
  have hr' : rate ∈ knownVatRates := by simpa using hr
  simp [evalArt331InvoiceAndReturn, absentFacts, h1, h2, h3, hr', Rat.mul_one, Rat.sub_self]

/-- A deductible amount is stated only for an invoice known to charge no VAT and to contain the mention. -/
theorem deduction_stated_only_for_correct_invoice (f : ReverseChargeEntryFacts) (amount : Rat)
    (h : (evalArt331InvoiceAndReturn f).deductibleVatLei = some amount) :
    f.invoiceShowsCollectedVat = some false ∧ f.invoiceStatesReverseCharge = some true := by
  rcases f with ⟨applies, base, rate, share, shown, stated⟩
  unfold evalArt331InvoiceAndReturn at h
  rcases shown with _ | _ | _ <;> rcases stated with _ | _ | _ <;>
    simp [absentFacts] at h ⊢ <;> repeat' (first | split at h | (simp at h; done))

/-- The right is lost only when a required reverse charge was replaced by charged VAT that the buyer deducted
    without any correction. The amount to reverse is the VAT actually deducted. -/
theorem deduction_lost_only_for_uncorrected_charged_vat (f : OmittedReverseChargeFacts)
    (h : (evalArt331OmittedReverseCharge f).status = .buyerLosesDeduction) :
    f.reverseChargeWasRequired = true ∧ f.supplierChargedVat = true ∧ f.buyerDeductedChargedVat = true ∧
    f.correctedUnderArt330 = some false ∧ f.invoiceStatesReverseCharge = false ∧
    (evalArt331OmittedReverseCharge f).deductionToReverseLei = f.deductedVatLei := by
  rcases f with ⟨required, charged, stated, deducted, vat, claimed, corrected⟩
  unfold evalArt331OmittedReverseCharge at h ⊢
  cases required <;> cases charged <;> cases stated <;> cases deducted <;>
    rcases corrected with _ | _ | _ <;> rcases claimed with _ | claimed <;> simp at h ⊢ <;> split at h <;> simp_all

/-- The reversal line and the correct line add up to the change of the original invoice. -/
theorem correction_lines_reconcile (f : InvoiceCorrectionFacts) (reversal change : Rat)
    (hr : (evalArt330InvoiceCorrection f).reversalVatLei = some reversal)
    (hc : (evalArt330InvoiceCorrection f).vatChangeLei = some change) :
    reversal + f.correctVatLei = change := by
  have key : -f.originalVatLei + f.correctVatLei = f.correctVatLei - f.originalVatLei := by
    rw [Rat.sub_eq_add_neg, Rat.add_comm]
  rcases f with ⟨document, issuer, sent, whole, ob, ov, cb, cv, regime, form, a1, a2, a3, a4, a5⟩
  unfold evalArt330InvoiceCorrection at hr hc
  dsimp only at hr hc key ⊢
  cases issuer <;> simp only [reduceCtorEq] at hr
  split at hr
  · simp at hr
  · next hn =>
      simp only [ite_eq_right hn] at hc
      cases document <;> rcases sent with _ | _ | _ <;> rcases whole with _ | _ | _ <;>
        simp only [reduceCtorEq, Option.some.injEq] at hr hc <;>
        first
          | (subst hr; subst hc; exact key)
          | (split at hr
             · simp at hr
             · next hz =>
                 simp only [ite_eq_right hz, Option.some.injEq] at hr hc
                 subst hr; subst hc; exact key)

/-- An invoice that never reached the recipient is cancelled and replaced, whatever the amounts. -/
theorem untransmitted_invoice_is_cancelled (f : InvoiceCorrectionFacts)
    (hd : f.document = .invoiceOrEquivalentDocument) (hi : f.issuer = .registeredForVatInRomania)
    (ht : f.transmittedToRecipient = some false)
    (h1 : 0 ≤ f.originalBaseLei) (h2 : 0 ≤ f.originalVatLei)
    (h3 : 0 ≤ f.correctBaseLei) (h4 : 0 ≤ f.correctVatLei) :
    (evalArt330InvoiceCorrection f).route = some .cancelAndIssueNewInvoice := by
  simp [evalArt330InvoiceCorrection, hd, hi, ht, Rat.not_lt.mpr h1, Rat.not_lt.mpr h2,
    Rat.not_lt.mpr h3, Rat.not_lt.mpr h4]

/-- Only the insolvency ground releases the supplier from sending an adjustment invoice (Art. 330(2)). -/
theorem only_insolvency_ground_is_not_sent (f : TaxableAmountAdjustmentFacts) (sent : Bool)
    (h : (adjustmentDocument f).sendToRecipient = some sent) :
    sent = (f.ground != .litDBankruptcyOrReorganization) := by
  unfold adjustmentDocument at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; exact h.symm)

/-- A supplier correcting after an inspection never collects the invoiced VAT a second time (HG point 108(4)). -/
theorem inspection_correction_never_collects_again (f : LaterCorrectionFacts) (again : Bool)
    (h : (laterCorrection f).supplierCollectsInvoicedVatAgain = some again) : again = false := by
  unfold laterCorrection at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; exact h.symm)

/-- The VAT left unpaid at the deadline is never negative, also for a refund position. -/
theorem unpaid_vat_nonnegative (correct paid : Rat) : 0 ≤ vatUnpaid correct paid :=
  positivePart_nonneg _

/-! ## 16. Boundary examples checked by the kernel -/

private def count (ms : String) (id n exempt : Nat) : PaymentCountLine := ⟨ms, id, n, exempt⟩
private def quarter (ls : List PaymentCountLine) (known : Option Bool) : QuarterlyThresholdResult :=
  quarterlyThreshold ⟨2026, 3, ls, known⟩

theorem quarterly_threshold_examples :
    (quarter [count "RO" 1 25 0] none).status = .thresholdNotExceeded ∧
    (quarter [count "RO" 1 26 0] none).recordablePayments = some 26 ∧
    -- Exempt payments count toward the threshold and leave only the recordable total.
    (quarter [count "RO" 1 30 10] none).recordablePayments = some 20 ∧
    (quarter [count "RO" 1 30 30] none).status = .thresholdExceededOnlyByExemptPayments ∧
    -- Two identifiers are added together only when they are known to belong to one payee.
    (quarter [count "RO" 1 20 0, count "RO" 2 6 0] (some false)).status = .thresholdNotExceeded ∧
    (quarter [count "RO" 1 20 0, count "RO" 2 6 0] (some true)).recordablePayments = some 26 ∧
    (quarter [count "RO" 1 20 0, count "RO" 2 6 0] none).missingFacts =
      [.inputFact "f_identifiers_belong_to_same_payee" none] ∧
    (quarter [count "RO" 1 20 0, count "RO" 2 5 0] none).missingFacts = [] ∧
    -- Counts of one identifier in two Member States are never added together.
    (quarter [count "RO" 1 20 0, count "BG" 1 20 0] none).status = .thresholdNotExceeded ∧
    (quarter [count "RO" 1 20 0, count "BG" 2 20 0] (some true)).status = .dependsOnAggregationAcrossMemberStates ∧
    -- Ten Bulgarian payments become recordable only if the count crosses Member States.
    quarter [count "RO" 1 30 30, count "BG" 2 10 0] (some true) =
      ⟨.dependsOnAggregationAcrossMemberStates, some true, some 30, some 40, some 0, some 10, []⟩ ∧
    (quarter [count "RO" 1 30 30, count "BG" 2 10 10] (some true)).status = .thresholdExceededOnlyByExemptPayments ∧
    -- The payee link is not requested when both identifiers exceed the threshold on their own.
    quarter [count "RO" 1 26 0, count "ro" 2 26 0] none =
      ⟨.recordDutyApplies, some true, none, some 52, some 52, none, []⟩ ∧
    (quarter [count "RO" 1 30 0, count "RO" 2 5 0] none).missingFacts =
      [.inputFact "f_identifiers_belong_to_same_payee" none] ∧
    -- Identifiers of one payee are added together below the threshold too.
    (quarter [count "RO" 1 10 0, count "RO" 2 10 0] (some true)).largestCountInOneMemberState = some 20 ∧
    (quarter [count "RO" 1 10 0, count "RO" 2 10 0] (some false)).largestCountInOneMemberState = some 10 ∧
    quarter [count "RO" 1 10 0, count "BG" 2 10 0] (some true) =
      ⟨.thresholdNotExceeded, some false, some 10, some 20, some 0, none, []⟩ ∧
    -- The duty is certain for the 26 Romanian payments. Only the 13 Bulgarian payments depend on the reading.
    quarter [count "RO" 1 26 0, count "BG" 2 13 0] (some true) =
      ⟨.recordDutyApplies, some true, some 26, some 39, some 26, some 39, []⟩ ∧
    -- Nothing is recordable, but 26 payments exceed the threshold only if the count crosses Member States.
    quarter [count "RO" 1 13 13, count "BG" 2 13 13] (some true) =
      ⟨.noRecordsWhileThresholdDependsOnAggregation, none, some 13, some 26, some 0, some 0, []⟩ ∧
    quarter [count "RO" 1 13 13, count "BG" 2 13 13] none =
      ⟨.needsEvidence, none, some 13, some 26, none, none,
        [.inputFact "f_identifiers_belong_to_same_payee" none]⟩ ∧
    (quarter [count "RO" 1 13 13, count "BG" 2 13 13] (some false)).thresholdExceeded = some false ∧
    (quarter [count "RO" 1 13 13, count "BG" 2 12 12] none).thresholdExceeded = some false ∧
    (quarter [count "RO" 1 13 13, count "BG" 2 13 12] (some true)).status =
      .dependsOnAggregationAcrossMemberStates := by
  decide +kernel

/-- The threshold is certified as not exceeded only when no reading of paragraph (5) exceeds it, unless the provider
    states that the identifiers belong to different payees or supplies a single identifier. -/
theorem threshold_not_exceeded_under_both_readings (f : QuarterlyPaymentFacts)
    (hSame : f.identifiersBelongToSamePayee ≠ some false)
    (hIds : 1 < (f.lines.map (·.payeeIdentifierNumber)).eraseDups.length)
    (h : (quarterlyThreshold f).thresholdExceeded = some false) :
    countedPayments f.lines ≤ art321s2PaymentThreshold := by
  by_cases hc : countedPayments f.lines ≤ art321s2PaymentThreshold
  · exact hc
  · exfalso
    unfold quarterlyThreshold at h
    rcases hk : f.identifiersBelongToSamePayee with _ | _ | _
    · by_cases hp : largestCount (countGroups false f.lines) ≤ art321s2PaymentThreshold <;>
      by_cases ha : recordableAbove (countGroups false f.lines) = 0 <;>
      by_cases hr : recordableInLines f.lines = 0 <;>
      by_cases hs : largestCount (countGroups true f.lines) ≤ art321s2PaymentThreshold <;>
      by_cases ht : recordableAbove (countGroups true f.lines) = 0 <;>
      simp [hk, hIds, hc, hp, ha, hr, hs, ht, -List.any_eq_true] at h <;>
      (repeat' (first | split at h | (simp_all; done)))
    · exact hSame hk
    · by_cases hp : largestCount (countGroups false f.lines) ≤ art321s2PaymentThreshold <;>
      by_cases ha : recordableAbove (countGroups false f.lines) = 0 <;>
      by_cases hr : recordableInLines f.lines = 0 <;>
      simp [hk, hIds, hc, hp, ha, hr, -List.any_eq_true] at h <;>
      (repeat' (first | split at h | (simp_all; done)))

private def payment (payer payee payeeProvider : String) (another : Option Bool) : CrossBorderPaymentResult :=
  evalArt321s2PaymentScope ⟨.law209Art2LitA, .law209Art7LitC, .paymentTransaction, .actsForPayer, some payer, none,
    some payee, some payeeProvider, another⟩

theorem payment_location_examples :
    (payment "ZZ" "FR" "FR" (some false)).status = .countryCodeNotRecognised ∧
    (payment "RO" "XX" "US" (some false)).status = .countryCodeNotRecognised ∧
    (payment "RO" "US" "AA" (some false)).status = .countryCodeNotRecognised ∧
    (payment "RO" "US" "AA" (some true)).status = .countedButExemptForPayerProvider ∧
    (payment "RO" "US" "CH" (some false)).status = .recordableIfThresholdExceeded ∧
    (payment "uk" "XX" "US" (some false)).status = .payerOutsideMemberStates ∧
    (payment "RO" "el" "gr" none).status = .countedButExemptForPayerProvider := by
  decide +kernel

theorem retention_and_reporting_examples :
    -- A Sunday, 31 January 2027, stays the deadline for the fourth quarter of 2026.
    recordDuty ⟨ymd 2026 12 31, true, some .homeMemberState, none, none, some (ymd 2027 2 1)⟩ =
      ⟨.reportToRomanianAuthority, some (ymd 2029 12 31), some (ymd 2027 1 31),
        [.madeAvailableLate], []⟩ ∧
    (recordDuty ⟨ymd 2026 1 1, true, some .hostMemberState, none, none, some (ymd 2026 4 30)⟩).breaches = [] ∧
    (recordDuty ⟨ymd 2026 1 1, true, none, none, none, none⟩).retainThroughDay = some (ymd 2029 12 31) := by
  decide +kernel

private def november (paid : Rat) (filed : Day) : VatResponsibilityFacts :=
  ⟨true, .vatReturn323, 2026, 11, ymd 2027 1 15, true, some filed, some true, none, some 1000, some 1000, some paid⟩

theorem vat_responsibility_examples :
    -- The November return falls due on 25 December, which CPF Art. 155(2) moves to 21 December.
    (vatResponsibility (november 1000 (ymd 2026 12 21))).status = .noBreachOnSuppliedFacts ∧
    (vatResponsibility (november 1000 (ymd 2026 12 22))).breaches = [.filedAfterDeadline] ∧
    (vatResponsibility (november 999 (ymd 2026 12 21))).unpaidAtDeadlineLei = some 1 ∧
    (vatResponsibility
      ⟨true, .vatReturn323, 2026, 11, ymd 2026 12 21, false, none, none, none, some 1000, none, none⟩).status =
      .deadlineStillOpen ∧
    -- A refund position leaves nothing unpaid, so the payment is not requested.
    vatResponsibility { november 0 (ymd 2026 12 21) with
      correctVatLei := some (-500), declaredVatLei := some (-500), paidByDeadlineLei := none } =
      ⟨.noBreachOnSuppliedFacts, [], some (ymd 2026 12 25), some (ymd 2026 12 21), some 0, some 0, [], []⟩ ∧
    -- A proven breach preserves unchecked facts without requesting follow-up clarification.
    (let r := vatResponsibility { november 0 (ymd 2026 12 22) with paidByDeadlineLei := none }
     r.status = .breachesFound ∧ r.breaches = [.filedAfterDeadline] ∧
     r.missingFacts = [] ∧ r.uncheckedFacts = [.inputFact "f_paid_by_deadline_lei" none]) ∧
    -- Without a proven breach, an omitted payment after the deadline requests `f_paid_by_deadline_lei`.
    (let r := vatResponsibility { november 0 (ymd 2026 12 21) with paidByDeadlineLei := none }
     r.status = .needsEvidence ∧ r.missingFacts = [.inputFact "f_paid_by_deadline_lei" none] ∧ r.uncheckedFacts = []) ∧
    -- A filing or a deadline from before the period cannot belong to it.
    (vatResponsibility (november 1000 (ymd 2026 10 31))).status = .invalidInput ∧
    (vatResponsibility (november 1000 (ymd 2026 11 1))).status = .noBreachOnSuppliedFacts ∧
    (vatResponsibility { november 0 (ymd 2026 12 23) with
      filingKind := .recapitulativeStatement325, recapitulativeDueDay := some (ymd 2026 11 30) }).status =
      .invalidInput ∧
    (vatResponsibility { november 0 (ymd 2026 12 23) with
      filingKind := .recapitulativeStatement325, recapitulativeDueDay := some (ymd 2026 12 25) }).status =
      .noBreachOnSuppliedFacts := by
  decide +kernel

private def inspected (receipt : Day) (mention : Option Bool) : LaterCorrectionFacts :=
  ⟨.vatAssessedByInspection, ymd 2025 5 1, some true, some (ymd 2025 4 1), mention, none, none, none, none, some receipt⟩

theorem later_correction_examples :
    -- 10 May 2026 is a Sunday. 1 May 2027 opens the Easter weekend that ends on Monday, 3 May.
    (laterCorrection (inspected (ymd 2025 5 10) (some true))).oneYearDeductionLimitDay = some (ymd 2026 5 11) ∧
    (laterCorrection (inspected (ymd 2026 5 1) (some true))).oneYearDeductionLimitDay = some (ymd 2027 5 4) ∧
    laterCorrection (inspected (ymd 2025 5 10) (some false)) =
      ⟨.inspectionMentionMissing, none, none, none, none, none, none, []⟩ := by
  decide +kernel

private def lateRegistrant (exceeded operation applied registered : Day) : LaterCorrectionResult :=
  laterCorrection ⟨.ownCorrectionOfLateRegistration, ymd 2025 10 3, none, none, none, some operation,
    some exceeded, some applied, some registered, none⟩

theorem late_registration_transition_examples :
    -- Over 395,000 lei in August 2025: the normal regime is due from 10 September 2025.
    (lateRegistrant (ymd 2025 8 25) (ymd 2025 8 29) (ymd 2025 10 1) (ymd 2025 10 1)).status =
      .operationOutsideEligiblePeriod ∧
    (lateRegistrant (ymd 2025 8 31) (ymd 2025 9 9) (ymd 2025 10 1) (ymd 2025 10 1)).status =
      .operationOutsideEligiblePeriod ∧
    (lateRegistrant (ymd 2025 8 1) (ymd 2025 9 10) (ymd 2025 10 1) (ymd 2025 10 1)) =
      ⟨.checkedConditionsMet, none, none, some true, none, none, some (ymd 2025 9 10), []⟩ ∧
    -- From 1 September 2025 the day of the excess counts, and before August 2025 the earlier rules apply.
    (lateRegistrant (ymd 2025 9 1) (ymd 2025 9 1) (ymd 2025 10 1) (ymd 2025 10 1)).status = .checkedConditionsMet ∧
    (lateRegistrant (ymd 2025 7 31) (ymd 2025 9 10) (ymd 2025 10 1) (ymd 2025 10 1)).status =
      .historicalRegistrationRulesNeeded ∧
    -- A correction cannot cover an operation or a regime start that has not happened yet.
    (lateRegistrant (ymd 2025 9 1) (ymd 2025 10 4) (ymd 2025 10 5) (ymd 2025 10 1)).status = .invalidInput ∧
    (lateRegistrant (ymd 2025 9 1) (ymd 2025 9 2) (ymd 2025 10 5) (ymd 2025 10 1)).status = .invalidInput := by
  decide +kernel

/-- No deduction is confirmed for an operation dated after the correction invoice. -/
theorem later_correction_never_covers_future_operation (f : LaterCorrectionFacts) (o : Day)
    (hb : f.basis = .ownCorrectionOfLateRegistration) (ho : f.operationDay = some o)
    (hf : f.correctionInvoiceDay < o) :
    (laterCorrection f).recipientDeductionWithinArt297Limits = none := by
  unfold laterCorrection
  simp only [hb, ho]
  repeat' split
  all_goals simp_all

/-- An increase is documented only under letters d) and f) of Art. 287. -/
theorem increase_only_under_letters_d_and_f (f : TaxableAmountAdjustmentFacts) (h : f.direction = .increases)
    (hd : (adjustmentDocument f).status = .documentDetermined) :
    f.ground = .litDBankruptcyOrReorganization ∨ f.ground = .litFUnpaidByIndividual := by
  rcases f with ⟨day, ground, direction, amount, direct⟩
  cases ground <;> simp_all [adjustmentDocument, AdjustmentGround287.allowsIncrease] <;>
    repeat' (split at hd <;> simp_all)

private def scope (day : Day) (item : ReverseChargeItem) : ReverseChargeScopeFacts :=
  { chargeabilityDay := day, item := item, placeInRomania := some true, taxableOperation := some true,
    supplierRegisteredArt316 := some true, buyerRegisteredArt316 := some true,
    cnCode := match item with
      | .litCCerealsAndTechnicalCrops => some 10059000
      | .litJIntegratedCircuits => some 85423190
      | .litKConsolesTabletsLaptops => some 84713000
      | _ => none,
    cropIntendedForFinalConsumers := some false,
    ingotOnlyFromListedMetalWaste := some true, buyerEnvironmentalPermitCopyHeld := some true,
    acquiredForDismantlingOrTreatment := some true, realEstateTaxed := some true,
    supplierOptedToTaxGold := some true, goldFinenessPerMille := some 325,
    phoneSupplyForm := some .voiceCapableDevice, soldBeforeIntegration := some true,
    invoiceElectronicsBaseLei := some 22500, buyerEstablishedInRomania := some true,
    energyBuyerRoute := some .annualDeclarationAndAnafList, buyerHoldsAnreLicence := some true,
    buyerHoldsMarketAdministrationLicence := none, soldOnDayAheadOrIntradayMarket := none,
    buyerIsTransactionCounterparty := none, buyerOnAnafList := some true, buyerDeclarationReceived := some true }

private def permanentItems : List ReverseChargeItem :=
  [.litA1FerrousAndNonFerrousScrap, .litA2MetalResidues, .litA3RecyclableMaterials, .litA4ProcessedRecyclables,
   .litA4Ingots, .assetForDismantlingOrElectronicWaste, .litBTimber, .litGBuildingsAndLand,
   .litHInvestmentGold, .litHRawOrSemiFinishedGold]

private def temporaryItems : List ReverseChargeItem :=
  [.litCCerealsAndTechnicalCrops, .litDEmissionAllowances, .litEElectricity, .litFGreenCertificates,
   .litIMobilePhones, .litJIntegratedCircuits, .litKConsolesTabletsLaptops, .litLNaturalGas]

/-- Every listed item qualifies on 31 December 2030. The next day only letters a), b), g) and h) remain. -/
theorem temporary_letters_end_with_2030 :
    (permanentItems ++ temporaryItems).all (fun i =>
      (reverseChargeScope (scope (ymd 2030 12 31) i)).status == .reverseChargeApplies) = true ∧
    permanentItems.all (fun i =>
      (reverseChargeScope (scope (ymd 2031 1 1) i)).status == .reverseChargeApplies) = true ∧
    temporaryItems.all (fun i =>
      (reverseChargeScope (scope (ymd 2031 1 1) i)).failedCondition == some .temporaryMeasureExpired) = true := by
  decide +kernel

/-- The end day reported with the answer is the one of Art. 331(6) in force on the chargeability day. -/
theorem temporary_letters_report_the_end_day_of_their_day :
    (reverseChargeScope (scope (ymd 2025 6 2) .litKConsolesTabletsLaptops)).temporaryMeasureEndDay =
      some (ymd 2026 12 31) ∧
    (reverseChargeScope (scope (ymd 2026 12 10) .litKConsolesTabletsLaptops)).temporaryMeasureEndDay =
      some (ymd 2026 12 31) ∧
    (reverseChargeScope (scope (ymd 2026 12 11) .litKConsolesTabletsLaptops)).temporaryMeasureEndDay =
      some (ymd 2030 12 31) := by
  decide +kernel

theorem reverse_charge_scope_examples :
    (reverseChargeScope { scope (ymd 2026 12 15) .litKConsolesTabletsLaptops with
      invoiceElectronicsBaseLei := some (2249999 / 100) }).failedCondition = some .electronicsBelow22500Lei ∧
    (reverseChargeScope { scope (ymd 2026 12 15) .litHRawOrSemiFinishedGold with
      goldFinenessPerMille := some (3249 / 10) }).failedCondition = some .goldBelow325PerMille ∧
    -- Rice (NC 1006) is not among the listed cereals. Triticale is listed only under NC 1008 60 00.
    (reverseChargeScope { scope (ymd 2026 12 15) .litCCerealsAndTechnicalCrops with
      cnCode := some 10063000 }).failedCondition = some .nomenclatureCodeNotListed ∧
    (reverseChargeScope { scope (ymd 2026 12 15) .litCCerealsAndTechnicalCrops with
      cnCode := some 10086000 }).status = .reverseChargeApplies ∧
    -- A known failure settles the answer without asking for the missing base.
    (reverseChargeScope { scope (ymd 2026 12 15) .litIMobilePhones with
      buyerRegisteredArt316 := some false, invoiceElectronicsBaseLei := none }).missingFacts = [] ∧
    (reverseChargeScope { scope (ymd 2026 12 15) .litIMobilePhones with
      invoiceElectronicsBaseLei := none }).missingFacts = [.invoiceElectronicsBaseLei] := by
  decide +kernel

private def coded (item : ReverseChargeItem) (code : Nat) : ReverseChargeScopeStatus :=
  (reverseChargeScope { scope (ymd 2026 12 15) item with cnCode := some code }).status

theorem nomenclature_code_examples :
    coded .litJIntegratedCircuits 85423190 = .reverseChargeApplies ∧
    coded .litJIntegratedCircuits 84713000 = .classificationConflict ∧
    coded .litJIntegratedCircuits 10086000 = .classificationConflict ∧
    coded .litKConsolesTabletsLaptops 95045000 = .reverseChargeApplies ∧
    coded .litKConsolesTabletsLaptops 85423190 = .classificationConflict ∧
    coded .litKConsolesTabletsLaptops 10086000 = .classificationConflict ∧
    coded .litIMobilePhones 85171200 = .reverseChargeApplies ∧
    -- A tablet that carries voice over a mobile network is a phone even under another code.
    coded .litIMobilePhones 84713000 = .reverseChargeApplies ∧
    coded .litIMobilePhones 10086000 = .classificationConflict ∧
    coded .notListed 84713000 = .classificationConflict ∧
    -- Timber, electricity and gas are none of the goods that these codes name.
    [.litBTimber, .litEElectricity, .litLNaturalGas].all (fun i =>
      [85423190, 84713000, 95045000, 85171200, 10059000].all (coded i · == .classificationConflict)) = true ∧
    coded .litEElectricity 27160000 = .reverseChargeApplies ∧
    coded .litLNaturalGas 27112100 = .reverseChargeApplies ∧
    coded .litEElectricity 27112100 = .classificationConflict ∧
    coded .litLNaturalGas 27160000 = .classificationConflict ∧
    coded .litBTimber 44071110 = .reverseChargeApplies ∧
    coded .litEElectricity 44071110 = .classificationConflict ∧
    coded .litLNaturalGas 44071110 = .classificationConflict ∧
    coded .notListed 27160000 = .reverseChargeDoesNotApply ∧
    -- A laptop sold for dismantling keeps its own code.
    coded .assetForDismantlingOrElectronicWaste 84713000 = .reverseChargeApplies ∧
    coded .assetForDismantlingOrElectronicWaste 85423190 = .classificationConflict ∧
    (reverseChargeScope { scope (ymd 2026 12 15) .litBTimber with
      cnCode := some 85423190 }).buyerLiableForVat = none ∧
    -- A buyer outside Art. 316 settles the answer whatever the goods are.
    (reverseChargeScope { scope (ymd 2026 12 15) .litJIntegratedCircuits with
      cnCode := some 84713000, buyerRegisteredArt316 := some false }).failedCondition =
      some .buyerNotRegisteredArt316 := by
  decide +kernel

private def energy (item : ReverseChargeItem) (route : EnergyBuyerRoute) (licence capacity : Option Bool) :
    ReverseChargeScopeResult :=
  reverseChargeScope { scope (ymd 2026 12 15) item with
    energyBuyerRoute := some route, buyerHoldsMarketAdministrationLicence := licence,
    soldOnDayAheadOrIntradayMarket := capacity, buyerIsTransactionCounterparty := capacity }

theorem energy_market_route_examples :
    (energy .litLNaturalGas .gasMarketOperator (some true) (some true)).status = .reverseChargeApplies ∧
    -- The trading licence in these facts does not stand in for the market administration licence.
    (energy .litLNaturalGas .gasMarketOperator none none).missingFacts =
      [.buyerHoldsMarketAdministrationLicence, .buyerIsTransactionCounterparty] ∧
    (energy .litLNaturalGas .gasMarketOperator (some false) none).failedCondition =
      some .energyBuyerWithoutMarketAdministrationLicence ∧
    (energy .litLNaturalGas .gasMarketOperator (some true) (some false)).failedCondition =
      some .energyBuyerNotCounterparty ∧
    (energy .litEElectricity .electricityMarketOperator (some true) (some true)).status = .reverseChargeApplies ∧
    (energy .litEElectricity .electricityMarketOperator (some true) (some false)).failedCondition =
      some .notSoldOnDayAheadOrIntradayMarket ∧
    (energy .litEElectricity .electricitySinglePurchaser none none).status = .reverseChargeApplies ∧
    (energy .litLNaturalGas .electricitySinglePurchaser none none).status = .invalidInput ∧
    (energy .litEElectricity .gasMarketOperator (some true) (some true)).status = .invalidInput ∧
    -- A route for the other kind of energy is rejected before any further fact is requested.
    (energy .litLNaturalGas .electricityMarketOperator none none).status = .invalidInput := by
  decide +kernel

private def trader (delivery licence : Day) (own : Rat) (filed start : Option Day) : EnergyTraderFacts :=
  ⟨delivery, licence, true, own, 100, some true, some false, some true, filed, start⟩

theorem energy_trader_examples :
    -- One percent own consumption is negligible and anything above it is not.
    (energyTraderDeclaration { trader (ymd 2027 3 1) (ymd 2020 1 1) 1 none none with
      buyerOnAnafList := some true }).status = .supplierAppliesReverseCharge ∧
    (energyTraderDeclaration (trader (ymd 2027 3 1) (ymd 2020 1 1) (101 / 100) none none)).status =
      .buyerIsNotTrader ∧
    -- A late annual declaration allows corrections from the stated date until the filing date.
    (energyTraderDeclaration (trader (ymd 2027 3 1) (ymd 2020 1 1) 1
      (some (ymd 2027 3 10)) (some (ymd 2027 1 1)))).status = .supplierChargesVatCorrectionAllowed ∧
    (energyTraderDeclaration (trader (ymd 2027 3 11) (ymd 2020 1 1) 1
      (some (ymd 2027 3 10)) (some (ymd 2027 1 1)))).status = .supplierChargesVatCorrectionWindowUnclear ∧
    (energyTraderDeclaration (trader (ymd 2027 3 1) (ymd 2020 1 1) 1
      (some (ymd 2027 3 10)) (some (ymd 2027 3 2)))).status = .supplierChargesVatNoCorrectionGround ∧
    (energyTraderDeclaration (trader (ymd 2027 1 5) (ymd 2026 12 1) 1
      (some (ymd 2027 1 20)) none)).declarationNominalDueDay = some (ymd 2027 1 20) ∧
    (energyTraderDeclaration (trader (ymd 2027 1 5) (ymd 2026 11 30) 1
      (some (ymd 2026 12 10)) none)).declarationNominalDueDay = some (ymd 2026 12 10) ∧
    -- A December licence gives corrections on its own only when declared by 20 January.
    (energyTraderDeclaration (trader (ymd 2027 1 25) (ymd 2026 12 1) 1
      (some (ymd 2027 1 20)) none)).status = .supplierChargesVatCorrectionAllowed ∧
    (energyTraderDeclaration (trader (ymd 2027 4 15) (ymd 2026 12 1) 1
      (some (ymd 2027 4 10)) none)).status = .supplierChargesVatCorrectionWindowUnclear ∧
    (energyTraderDeclaration (trader (ymd 2027 2 1) (ymd 2026 12 1) 1
      (some (ymd 2027 4 10)) (some (ymd 2027 3 1)))).status = .supplierChargesVatNoCorrectionGround ∧
    (energyTraderDeclaration (trader (ymd 2027 2 1) (ymd 2026 12 1) 1
      (some (ymd 2026 12 31)) none)).status = .invalidInput := by
  decide +kernel

private def listed (filed : Option Bool) (filedOn start : Option Day) : EnergyTraderStatus :=
  (energyTraderDeclaration { trader (ymd 2027 3 1) (ymd 2020 1 1) 1 filedOn start with
    buyerOnAnafList := some true, declarationFiled := filed }).status

theorem declaration_evidence_examples :
    listed none none none = .supplierAppliesReverseCharge ∧
    listed (some true) (some (ymd 2026 12 10)) none = .supplierAppliesReverseCharge ∧
    listed (some true) (some (ymd 2027 3 1)) (some (ymd 2027 1 1)) = .supplierAppliesReverseCharge ∧
    -- A listed buyer has filed, not later than the delivery, with a start that is not in the future.
    listed (some false) none none = .invalidInput ∧
    listed (some true) (some (ymd 2027 3 2)) none = .invalidInput ∧
    listed (some true) (some (ymd 2027 2 1)) (some (ymd 2027 4 1)) = .invalidInput ∧
    listed (some true) none (some (ymd 2027 4 1)) = .invalidInput ∧
    -- The stated start cannot precede the first licence.
    (energyTraderDeclaration (trader (ymd 2027 1 10) (ymd 2026 12 1) 1
      (some (ymd 2027 1 21)) (some (ymd 1900 1 1)))).status = .invalidInput ∧
    (energyTraderDeclaration (trader (ymd 2027 1 10) (ymd 2026 12 1) 1
      (some (ymd 2027 1 21)) (some (ymd 2027 1 1)))).status = .supplierChargesVatCorrectionAllowed ∧
    -- A timely declaration may state that it applies from the start of the next year.
    (energyTraderDeclaration (trader (ymd 2027 1 5) (ymd 2026 11 30) 1
      (some (ymd 2026 12 10)) (some (ymd 2027 1 1)))).status = .supplierChargesVatNoCorrectionGround ∧
    -- A declaration from 1 December 2027 on may concern 2028.
    (energyTraderDeclaration (trader (ymd 2027 1 10) (ymd 2026 12 1) 1
      (some (ymd 2028 1 1)) (some (ymd 2027 1 1)))).status = .declarationYearNeedsReview ∧
    (energyTraderDeclaration (trader (ymd 2027 1 10) (ymd 2020 1 1) 1
      (some (ymd 2027 11 30)) (some (ymd 2027 1 1)))).status = .supplierChargesVatCorrectionAllowed := by
  decide +kernel

private def omitted (deducted : Bool) (amount : Option Rat) : OmittedReverseChargeResult :=
  evalArt331OmittedReverseCharge ⟨true, true, false, deducted, 6300, amount, some false⟩

theorem omitted_reverse_charge_examples :
    -- A buyer who deducted 60% reverses that part, although the right is denied for the whole purchase.
    omitted true (some 3780) =
      ⟨.buyerLosesDeduction, some .supplierAndBuyer, some true, some 3780, some true, []⟩ ∧
    omitted true none =
      ⟨.needsEvidence, some .supplierAndBuyer, some true, none, some true, [.deductedVatLei]⟩ ∧
    (omitted true (some 6301)).status = .invalidInput ∧ (omitted false (some 1)).status = .invalidInput ∧
    (omitted false none).deductionToReverseLei = some 0 := by
  decide +kernel

/-- A day before coverage is the `beforeCoverage` blocker, not a status of the answer. -/
example :
    evalArt331ReverseChargeScope (scope (ymd 2024 12 31) .litCCerealsAndTechnicalCrops) =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (match evalArt331ReverseChargeScope (scope (ymd 2025 1 1) .litCCerealsAndTechnicalCrops) with
      | .value _ => true
      | _ => false) = true ∧
    evalArt321s2QuarterlyThreshold ⟨2024, 4, [], none⟩ = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

end RoFiscal.Articles.Art321s2_331
