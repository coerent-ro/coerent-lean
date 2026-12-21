-- ABOUTME: Gold verified Lean 4 module for Fiscal Code Arts. 58, 59, 61, 62, 63, 64, 65, 66, 67, 67^1, 68^2, 69^1, 69^2, 69^3, 70, 71, and 72^1 (Title IV).
-- ABOUTME: Covers Title IV taxpayers & residence scope, income categories, non-taxable exclusions, fiducie, rates/rounding/death-year period, independent & IP definitions/sourcing, ANRP 7-criteria advances, and norm option & payment.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T05
import RoFiscal.Articles.Art68s1_73
import RoFiscal.Articles.Art94_97
import RoFiscal.Parameters.Income
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.PitSscResidual

open RoFiscal.Core

namespace BlockId
def outOfScopeArt85RoomsRange : Nat := 8501
/-- `Art. 83(5)` as worded in 2025: rooms that passed five in an earlier fiscal year are taxed in the real
    system under chapter II, not on the norm of `Art. 85`. -/
def outOfScopeArt83_5RoomLimitPassedEarlier : Nat := 8305
end BlockId

/-- Income of 2025: whether the rooms let passed five in a fiscal year before the income year. -/
def factKeyArt83RoomLimitPassedEarlier : FactKey := .transitionalAct 8305001

end RoFiscal.Articles.PitSscResidual

namespace RoFiscal.Articles.Art58_72s1

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge

/-! ## 1. Pinned 2026-12-10 Statutory Leaf Citations (`T05` SHA-256 Verified) -/

private def art58_72s1Citations : List Cite := [
  { art :=  5800, para :=    0, textSha := 0xfab9a67886a1ffb2f863d43e1d03513d58b6c629662d24a544f14cf5eca92b79 }, -- Art. 58
  { art :=  5900, para :=  100, textSha := 0xc86c7ac11db2cfb7e3b68ea36b7ddf84de0d8d3e8496011b60ee44ca507bef29 }, -- Art. 59(1)
  { art :=  5900, para :=  200, textSha := 0xdfd1700d9a93cb581a86ab59b9e38a0d13f1ab7d779de76320d9b59a772970fa }, -- Art. 59(2)
  { art :=  5900, para :=  201, textSha := 0x173bc54a27733caed2f550db76b02c23328b69ba5b8ed3d1a12b83e50f3c9a53 }, -- Art. 59(2^1)
  { art :=  5900, para :=  300, textSha := 0xeea3de68d176e32e3ae41dc3bb2ad446eed3776fd1403628738cd1f4489b1dee }, -- Art. 59(3)
  { art :=  5900, para :=  400, textSha := 0x3486ff0b1012eb7d197fcfd778a58e90400128996dad7ab936c6c558f3b82851 }, -- Art. 59(4)
  { art :=  5900, para :=  500, textSha := 0x17de3780eec044d20647e6906a18b7fb4eeff739a660d81f807b5ac5ae42d7c8 }, -- Art. 59(5)
  { art :=  5900, para :=  600, textSha := 0x7381e68f9a08a14ec2a9fad5e5febd60373defad139d7ea3795e6dec53f449c8 }, -- Art. 59(6)
  { art :=  5900, para :=  700, textSha := 0x9a0974306103958a1598576dd8601e9f86553305a04793079376d1516d684f03 }, -- Art. 59(7)
  { art :=  6100, para :=    0, textSha := 0x68ee5777b68ae539ec3fc00c9b125548fc72abfe32fba212368d547f9112e675 }, -- Art. 61
  { art :=  6200, para :=    0, textSha := 0xae736f539bd8e83ddec9e701feb1a52dd131fdb575d91dfd7410a460091dc37d }, -- Art. 62
  { art :=  6300, para :=  100, textSha := 0x5f2899d71d955c91fac11585cb23f9c90100c80d6b6faa9f67c8edb622d57121 }, -- Art. 63(1)
  { art :=  6300, para :=  200, textSha := 0xe27643974964934096ddbf691445b137732b6ab52af62f49a102c5cc7e6601c1 }, -- Art. 63(2)
  { art :=  6300, para :=  300, textSha := 0x82c88de734d630c999f85dace6c7166f94c2e4e5529984ba186aa6c6c838f019 }, -- Art. 63(3)
  { art :=  6300, para :=  400, textSha := 0x07ea0c7c7f32e1db206bb41afee4e010a802cccef4c74fc3a04d6259b607e4f4 }, -- Art. 63(4)
  { art :=  6400, para :=  100, textSha := 0xc608a857bd46fcf2688c272affcbb390ca997a4db1c384f1414ff89e023b9bde }, -- Art. 64(1)
  { art :=  6400, para :=  200, textSha := 0x76902e36c8cc8fb70e4754beb799b67fd6853a52b5165e8d5b022e9a5f055230 }, -- Art. 64(2)
  { art :=  6500, para :=  100, textSha := 0xae188086594d31e9aa7bc0198a5d912d3dfd71036edabd07d261a14d1132edc2 }, -- Art. 65(1)
  { art :=  6500, para :=  200, textSha := 0x089ad592863aa858ef2d5eb39837c4632ef70752085e41b85d507b60fbdc81d5 }, -- Art. 65(2)
  { art :=  6600, para :=    0, textSha := 0xebc6590b0298d28a7b3da41d26d2c419c56987a5889ed14ebf17c02e39606aa8 }, -- Art. 66
  { art :=  6700, para :=  100, textSha := 0x0c33775ca3c5bae93f9e967aa112f97e66e6c53f46d38de1925410f34d8c943d }, -- Art. 67(1)
  { art :=  6700, para :=  101, textSha := 0xbff8e6af6894e0785f8f484b6a22e69e0799967cc26b6e1e051db9e3679725d3 }, -- Art. 67(1^1)
  { art :=  6700, para :=  200, textSha := 0xa2ab4ca0741d1d8f2878035116744b0e87a616bf6b11645087c3ac80900f7ed5 }, -- Art. 67(2)
  { art :=  6701, para :=    0, textSha := 0x244af0574ace8aee60a899e70e5d6a8c210fd4a6def7bce2faff11ea5128c771 }, -- Art. 67^1
  { art :=  6802, para :=  100, textSha := 0x12d7e2c5091afb5aa46e498e2feea96b8024eef6d4f96feff823435426edde25 }, -- Art. 68^2(1)
  { art :=  6802, para :=  200, textSha := 0x3601240372833b14251aef52b444dec9cdeb702ae6ff4db3288429dfc559f7ec }, -- Art. 68^2(2)
  { art :=  6802, para :=  300, textSha := 0xf4cf3c09ba8536b2ef636136869a49df3a485fe1195a37fcd53ca39b6e48eed3 }, -- Art. 68^2(3)
  { art :=  6802, para :=  400, textSha := 0xc61ef0f8cdbc6059ee00abd2ee76270359afc173b61d8258f624191874a4073d }, -- Art. 68^2(4)
  { art :=  6802, para :=  500, textSha := 0x74a29740623dada5f1f0955866fd93f4599aeb3cdda6730b7dad2b2317f7288c }, -- Art. 68^2(5)
  { art :=  6901, para :=  100, textSha := 0xfa6f39e42c0d8c41de2985aa3e497a2c0895ddb30112127ef859f0452ce44e2e }, -- Art. 69^1(1)
  { art :=  6901, para :=  200, textSha := 0xa099a68419c50cfd67d08f68ca7963741a1b920aabc1756f429961ba334797b4 }, -- Art. 69^1(2)
  { art :=  6901, para :=  300, textSha := 0xbc5ed3072987c1d030951084ad22ca0457f62ed1e322d0213c596bb6921b9e7c }, -- Art. 69^1(3)
  { art :=  6902, para :=  100, textSha := 0x3148d016ec713b576096142ab91fc397eff9164d6fd60171814242790f3195a9 }, -- Art. 69^2(1)
  { art :=  6902, para :=  200, textSha := 0x5fdbb0c925a762fcc7434d3dad28cfdf7ca08aaf91f56c3ca53b8db836152d5b }, -- Art. 69^2(2)
  { art :=  6903, para :=    0, textSha := 0xbd3264bafa4d4bbc60768e18c2aa2b83d2a06ccf3a4f1e5b22919dc9c031298f }, -- Art. 69^3
  { art :=  7000, para :=    0, textSha := 0x22280b445fc079990ad6b3e5f5493d4031488d0cbcf876457a25e66b51b9fe4d }, -- Art. 70
  { art :=  7100, para :=    0, textSha := 0x5036ac3d7db3a8c5bf31342614c8f38dbea3019ef88cf12920e28b55018f4196 }, -- Art. 71
  { art :=  7201, para :=  100, textSha := 0x50cf32c70d9d72fab525ed7adf19b68995f97f2200631a90c9f213b0b87549e2 }, -- Art. 72^1(1)
  { art :=  7201, para :=  200, textSha := 0xca9f53e33f9048800b7f8cb776e77555627986ed6727b9c5769f7bf0addd98c4 }, -- Art. 72^1(2)
  { art :=  7201, para :=  300, textSha := 0xd095fe6971c6d99b808de97eb499467e70bad9221c40bad1d3af523d34ce05bb }, -- Art. 72^1(3)
  { art :=  7201, para :=  400, textSha := 0x1a0c2487974c39291151068e5249033ebce840cf73e355ef1e76e17d6a0997cc }  -- Art. 72^1(4)
]

theorem art58_72s1_cites_verified :
    art58_72s1Citations.all (Corpus.citeFresh RoFiscal.Generated.CF.T05.tree) = true := by
  decide +kernel

/-! ## 2. Shared Blocker IDs & Helpers -/

def factKeyArt67LiberalSpecialLaw : FactKey :=
  .inputFact "inp_activity_kind_liberal_profession_has_special_profession_legislation" []
def factKeyArt69s1OptionFiledDay  : FactKey := .inputFact "inp_option_d212_filed_date" []
def factKeyArt69s1RevertFiledDay  : FactKey := .inputFact "inp_reversion_d212_filed_date" []
def factKeyArt69s1OptionStartYear : FactKey := .inputFact "inp_option_start_year" []

def scopeIdArt63NonTitleIVFiduciary : Nat := 630201

def clauseIdArt59MismatchedDepartureScenario : Nat := 590401
def clauseIdArt59InvalidCertYears            : Nat := 590601
def clauseIdArt64InvalidCategoryRateYear     : Nat := 640201
def clauseIdArt65DeathOutsideYear            : Nat := 650201
def clauseIdArt69s1InvalidReversionCycle     : Nat := 690101
def clauseIdArt69s1EvalBeforeStart           : Nat := 690102

/-- Exact `Art. 66` rounding to 1 leu (`100 bani`): drop fractions `≤ 50` bani, round up `> 50` bani. -/
def roundArt66NatBani (amountBani : Nat) : Nat :=
  roundArt66HalfDownBani amountBani

/-! ## 3. Entrypoint 1 — `evalArt58And59TaxpayerAndResidenceScope` (`Arts. 58 & 59(1)-(7)`) -/

/-- Taxpayer classification under `Art. 58(a)-(d)`. -/
inductive Art58TaxpayerCategory where
  | residentRomanianDomicileArt58a_59_1a
  | residentOtherArt58a_59_1b (residenceStartDay : Day)
  | nonResidentIndependentViaRoPermanentEstablishmentArt58b
  | nonResidentDependentInRoArt58c
  | nonResidentArt129IncomeArt58d
  | nonResidentNoRoTaxableNexus
deriving DecidableEq, Repr

/-- Foreign residence certificate issuer & covered years (`Art. 59(6)`). -/
inductive Art59ResidenceCertIssuer where
  | foreignTaxAuthority
  | otherEmpoweredForeignAuthority
  | unauthorizedIssuer
  | noneProvided
deriving DecidableEq, Repr

structure Art59ForeignCertificate where
  issuer : Art59ResidenceCertIssuer
  validFromYear : Nat
  validToYear : Nat
  targetStateHasRoTreaty : Bool
deriving DecidableEq, Repr

/-- Departure / residence-change scenario (`Art. 59(4),(5),(7)`). -/
inductive Art59DepartureScenario where
  | notDeparting
  | departingForeignResidentArt59_4 (departureDay : Day) (plannedAbsenceDaysIn12m : Nat)
  | departingRomanianDomicileArt59_5_7 (departureDay : Day) (residenceChangeDay : Day) (plannedAbsenceDaysIn12m : Nat)
deriving DecidableEq, Repr

inductive Art59TaxScopeResultKind where
  | treatyGovernsArt59_3
  | presenceTreatyReviewArt59_2s1
  | worldwideFromAllSources
  | worldwideUntilDateThenNonResident
  | roPermanentEstablishmentNetOnly
  | roDependentNetSalaryOnly
  | roCategorySpecificArt129Only
  | outsideTitleIVScope
deriving DecidableEq, Repr

structure Art58_59Facts where
  evaluatedDay : Day
  taxpayerCategory : Art58TaxpayerCategory
  foreignCert : Art59ForeignCertificate
  departure : Art59DepartureScenario
  vitalInterestsBasisArt59_2 : Option Bool := none
deriving DecidableEq, Repr

structure Art58_59Result where
  isTitleIVTaxpayerArt58 : Bool
  foreignCertificateValidArt59_6 : Bool
  taxScope : Art59TaxScopeResultKind
  worldwideTaxableOnEvaluatedDay : Option Bool
  worldwideEndDay : Option Day
  departureFormArt230_7Required : Bool
  departureFormDueDay : Option Day
  mustProveForeignResidenceChange : Bool
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 58 & 59(1)-(7)`. -/
def evalArt58And59TaxpayerAndResidenceScope (inp : Art58_59Facts) : Verdict Art58_59Result :=
  if inp.evaluatedDay < ymd 2025 1 1 then .blocked (.beforeCoverage (ymd 2025 1 1)) else
  let (evalYInt, _, _) := Core.dayToYmd inp.evaluatedDay
  let evalY : Nat := evalYInt.toNat
  let certHasBounds : Bool :=
    match inp.foreignCert.issuer with
    | .foreignTaxAuthority | .otherEmpoweredForeignAuthority => true
    | _ => false
  if certHasBounds && inp.foreignCert.validToYear < inp.foreignCert.validFromYear then
    .blocked (.conflict clauseIdArt59InvalidCertYears clauseIdArt59InvalidCertYears)
  else
    let certValidFor (yr : Nat) : Bool :=
      certHasBounds &&
      decide (inp.foreignCert.validFromYear ≤ yr && yr ≤ inp.foreignCert.validToYear)
    let certValidEval : Bool := certValidFor evalY
    let depMismatch : Bool :=
      match inp.taxpayerCategory, inp.departure with
      | .residentOtherArt58a_59_1b _, .departingRomanianDomicileArt59_5_7 _ _ _ => true
      | .residentRomanianDomicileArt58a_59_1a, .departingForeignResidentArt59_4 _ _ => true
      | .nonResidentNoRoTaxableNexus, .notDeparting => false
      | .nonResidentIndependentViaRoPermanentEstablishmentArt58b, .notDeparting => false
      | .nonResidentDependentInRoArt58c, .notDeparting => false
      | .nonResidentArt129IncomeArt58d, .notDeparting => false
      | .residentOtherArt58a_59_1b _, _ => false
      | .residentRomanianDomicileArt58a_59_1a, _ => false
      | _, _ => true
    let invalidDeparture := match inp.taxpayerCategory, inp.departure with
      | .residentOtherArt58a_59_1b startDay, .departingForeignResidentArt59_4 dep absDays =>
          decide (dep < startDay ∨ 366 < absDays)
      | _, .departingRomanianDomicileArt59_5_7 dep change absDays =>
          decide (change < dep ∨ 366 < absDays)
      | _, _ => false
    if invalidDeparture then
      .blocked (.conflict 590402 590402)
    else if depMismatch then
      .blocked (.conflict clauseIdArt59MismatchedDepartureScenario clauseIdArt59MismatchedDepartureScenario)
    else
      match inp.taxpayerCategory with
      | .nonResidentNoRoTaxableNexus =>
          .value {
            isTitleIVTaxpayerArt58 := false
            foreignCertificateValidArt59_6 := certValidEval
            taxScope := .outsideTitleIVScope
            worldwideTaxableOnEvaluatedDay := some false
            worldwideEndDay := none
            departureFormArt230_7Required := false
            departureFormDueDay := none
            mustProveForeignResidenceChange := false
          }
      | .nonResidentIndependentViaRoPermanentEstablishmentArt58b =>
          .value {
            isTitleIVTaxpayerArt58 := true
            foreignCertificateValidArt59_6 := certValidEval
            taxScope := .roPermanentEstablishmentNetOnly
            worldwideTaxableOnEvaluatedDay := some false
            worldwideEndDay := none
            departureFormArt230_7Required := false
            departureFormDueDay := none
            mustProveForeignResidenceChange := false
          }
      | .nonResidentDependentInRoArt58c =>
          .value {
            isTitleIVTaxpayerArt58 := true
            foreignCertificateValidArt59_6 := certValidEval
            taxScope := .roDependentNetSalaryOnly
            worldwideTaxableOnEvaluatedDay := some false
            worldwideEndDay := none
            departureFormArt230_7Required := false
            departureFormDueDay := none
            mustProveForeignResidenceChange := false
          }
      | .nonResidentArt129IncomeArt58d =>
          .value {
            isTitleIVTaxpayerArt58 := true
            foreignCertificateValidArt59_6 := certValidEval
            taxScope := .roCategorySpecificArt129Only
            worldwideTaxableOnEvaluatedDay := some false
            worldwideEndDay := none
            departureFormArt230_7Required := false
            departureFormDueDay := none
            mustProveForeignResidenceChange := false
          }
      | .residentOtherArt58a_59_1b startDay =>
          let (endDay, formDue) : Option Day × Option Day := match inp.departure with
            | .departingForeignResidentArt59_4 dep absDays =>
                (some dep, if 183 < absDays then some (dep - 30) else none)
            | _ => (none, none)
          let active := decide (startDay ≤ inp.evaluatedDay) &&
            endDay.all (fun dep => decide (inp.evaluatedDay ≤ dep))
          -- Art. 59(3) names (2) only. Presence under (2^1) needs separate treaty review.
          let treaty := active && certValidEval && inp.foreignCert.targetStateHasRoTreaty
          if treaty && inp.vitalInterestsBasisArt59_2.isNone then
            .blocked (.missing [.inputFact "inp_vital_interests_basis_art59_2" []])
          else
            .value {
              isTitleIVTaxpayerArt58 := true
              foreignCertificateValidArt59_6 := certValidEval
              taxScope := if treaty then
                  if inp.vitalInterestsBasisArt59_2 == some true then .treatyGovernsArt59_3
                  else .presenceTreatyReviewArt59_2s1
                else if endDay.isSome then .worldwideUntilDateThenNonResident
                else .worldwideFromAllSources
              worldwideTaxableOnEvaluatedDay := if treaty then none else some active
              worldwideEndDay := if treaty then none else endDay
              departureFormArt230_7Required := formDue.isSome
              departureFormDueDay := formDue
              mustProveForeignResidenceChange := false
            }
      | .residentRomanianDomicileArt58a_59_1a =>
          match inp.departure with
          | .departingRomanianDomicileArt59_5_7 depDay changeDay absDays =>
              let formReq : Bool := decide (183 < absDays)
              let formDue : Option Day := if formReq then some (depDay - 30) else none
              let (chY, _, _) := Core.dayToYmd changeDay
              let changeY : Nat := chY.toNat
              -- Art. 59(5)-(7): prove foreign residence change for the residence-change year (not evalY!)
              let certValidForChange : Bool := certValidFor changeY
              if certValidForChange && inp.foreignCert.targetStateHasRoTreaty then
                -- Art. 59(5): worldwide until residence-change date
                .value {
                  isTitleIVTaxpayerArt58 := true
                  foreignCertificateValidArt59_6 := true
                  taxScope := .worldwideUntilDateThenNonResident
                  worldwideTaxableOnEvaluatedDay := some (decide (inp.evaluatedDay ≤ changeDay))
                  worldwideEndDay := some changeDay
                  departureFormArt230_7Required := formReq
                  departureFormDueDay := formDue
                  mustProveForeignResidenceChange := true
                }
              else if certValidForChange && !inp.foreignCert.targetStateHasRoTreaty then
                -- Art. 59(7): non-DTT state -> worldwide through Dec 31 of changeYear + 3
                let endDay : Day := ymd (chY + 3) 12 31
                .value {
                  isTitleIVTaxpayerArt58 := true
                  foreignCertificateValidArt59_6 := true
                  taxScope := .worldwideUntilDateThenNonResident
                  worldwideTaxableOnEvaluatedDay := some (decide (inp.evaluatedDay ≤ endDay))
                  worldwideEndDay := some endDay
                  departureFormArt230_7Required := formReq
                  departureFormDueDay := formDue
                  mustProveForeignResidenceChange := true
                }
              else
                -- Without valid foreign residence proof covering changeY, Romanian domicile remains worldwide taxable
                .value {
                  isTitleIVTaxpayerArt58 := true
                  foreignCertificateValidArt59_6 := false
                  taxScope := .worldwideFromAllSources
                  worldwideTaxableOnEvaluatedDay := some true
                  worldwideEndDay := none
                  departureFormArt230_7Required := formReq
                  departureFormDueDay := formDue
                  mustProveForeignResidenceChange := true
                }
          | _ =>
              .value {
                isTitleIVTaxpayerArt58 := true
                foreignCertificateValidArt59_6 := certValidEval
                taxScope := .worldwideFromAllSources
                worldwideTaxableOnEvaluatedDay := some true
                worldwideEndDay := none
                departureFormArt230_7Required := false
                departureFormDueDay := none
                mustProveForeignResidenceChange := false
              }

/-! ## 4. Entrypoint 2 — `evalArt61To66TitleIVGeneralRules` (`Arts. 61, 62, 63(2),(4), 64(1)-(2), 65(2), 66`) -/

/-- All 10 Title IV income categories under `Art. 61(a)-(i)`. -/
inductive Art61IncomeCategory where
  | independentActivitiesArt67
  | intellectualPropertyArt70
  | salariesArt76
  | rentalArt83
  | investmentsArt91
  | pensionsArt99
  | agricultureForestryPiscicultureArt103
  | prizesAndGamblingArt108
  | realEstateTransferArt111
  | otherSourcesArt114_117
deriving DecidableEq, Repr

/-- Express Title IV rate selection under `Art. 64(1)-(2)`. -/
inductive Art64RateRule where
  | general10PctArt64_1
  | dividend8Pct2024
  | dividend10Pct2025
  | dividend16Pct2026Plus
  | brokerCapitalGain1PctOver365dPre2026
  | brokerCapitalGain3PctShortPre2026OrLong2026
  | brokerCapitalGain6PctShort2026Plus
  | directCapitalGainOrVirtualCurrency16Pct2026Plus
  | realEstate1PctOver3Yr
  | realEstate3PctUpTo3Yr
  | otherSources16PctArt115_1b
  | unidentifiedSource70PctArt117
deriving DecidableEq, Repr

/-- Non-taxable income test under `Art. 62(a)-(z)`. -/
inductive Art62NonTaxableCase where
  | notClaimingArt62
  | litASpecialPublicOrNgoSupport
  | litBTempIncapacity (earnsSalaryIncome : Bool)
  | litCMaternityOrChildOrOncologyLeave
  | litDPublicRewards
  | litENationalScrapProgram
  | litFPersonalWaste (isFerrousOrNonFerrousMetalScrap : Bool)
  | litGInsuranceProceeds (isAmortizationDrawWinnings : Bool)
  | litHMaterialOrMoralDamages
  | litIExpropriation
  | litJCalamityInvalidityDeathIndemnity
  | litKWarOrServiceInvalidityOrCarePension
  | litKOtherResidualPension (isMandatoryVoluntaryOccupationalPeppOrStateBudget : Bool)
  | litLSponsorshipOrPatronage
  | litMPersonalAssetTransfer (isSecuritiesGoldOrRealEstate : Bool)
  | litNMilitaryOrPoliceRights
  | litOScholarshipOrDualEducation
  | litPInheritanceOrDonation (isRealEstateRoutedToArt111 : Bool)
  | litQDiplomaticConsular (hasReciprocityOrAgreement : Bool)
  | litRRomanianDiplomatsAbroadFx
  | litSIntlOrgOfficial (confirmedByMae : Bool)
  | litSCommaForeignConsultantsGrant
  | litTForeignPressCorrespondent (hasReciprocity : Bool) (confirmedByMae : Bool)
  | litTCommaSubsidizedInterestDiff
  | litUSubsidiesForAssetPurchase
  | litVDisabledOrVeteranStatutoryAdvantages
  | litWHighPerformanceSportsMedalsOrPrizes
  | litXStudentCompetitionPrizes
  | litYBausparStatePremiumOug99
  | litZOtherCategorySpecificNonTaxable
deriving DecidableEq, Repr

/-- Fiducie (trust) sub-case (`Art. 63(2),(4)`). -/
inductive Art63FiducieCase where
  | noneNotFiducie
  | fiduciaryRemunerationArt63_2 (isTitleIVTaxpayer : Bool) (isNotaryOrLawyer : Bool) (professionalIncomeBani : Nat) (remunerationBani : Nat)
  | beneficiaryTransferArt63_4 (beneficiaryIsSettlor : Bool) (appraisedTransferValueBani : Nat)
deriving DecidableEq, Repr

structure Art61_66Facts where
  taxYear : Nat
  deathDayInYear : Option Day
  category : Art61IncomeCategory
  rateRule : Art64RateRule
  art62Case : Art62NonTaxableCase
  fiducieCase : Art63FiducieCase
  taxableOrFixedAmountBani : Nat
  isGamblingArt108 : Option Bool := none
  taxDecisionDayArt117 : Option Day := none
deriving DecidableEq, Repr

structure Art61_66Result where
  statutoryDefinitionArticle : Nat
  isNonTaxableUnderArt62 : Bool
  routedToArt111RealEstate : Bool
  fiducieRemunerationCombinedChIIArt63_2 : Bool
  fiducieCombinedIncomeBani : Nat
  fiducieBeneficiaryTaxableChXArt63_4 : Bool
  fiducieFiduciaryMustAppraiseAtPlaceAndDateArt63_4 : Bool
  fiducieLossesDefinitiveNonDeductible : Bool
  isExceptionRateArt64_2 : Option Bool
  appliedRatePct : Option Nat
  computedTaxExactBani : Option Rat
  art66RoundedAmountBani : Option Nat
  taxPeriodStartDay : Day
  taxPeriodEndDay : Day
  isShortenedPeriodDueToDeathArt65_2 : Bool
deriving DecidableEq, Repr

def art61DefArticle : Art61IncomeCategory → Nat
  | .independentActivitiesArt67 => 67
  | .intellectualPropertyArt70 => 70
  | .salariesArt76 => 76
  | .rentalArt83 => 83
  | .investmentsArt91 => 91
  | .pensionsArt99 => 99
  | .agricultureForestryPiscicultureArt103 => 103
  | .prizesAndGamblingArt108 => 108
  | .realEstateTransferArt111 => 111
  | .otherSourcesArt114_117 => 114

def art64RatePct : Art64RateRule → Nat
  | .general10PctArt64_1 => 10
  | .dividend8Pct2024 => 8
  | .dividend10Pct2025 => 10
  | .dividend16Pct2026Plus => 16
  | .brokerCapitalGain1PctOver365dPre2026 => 1
  | .brokerCapitalGain3PctShortPre2026OrLong2026 => 3
  | .brokerCapitalGain6PctShort2026Plus => 6
  | .directCapitalGainOrVirtualCurrency16Pct2026Plus => 16
  | .realEstate1PctOver3Yr => 1
  | .realEstate3PctUpTo3Yr => 3
  | .otherSources16PctArt115_1b => 16
  | .unidentifiedSource70PctArt117 => 70

private abbrev firstCoveredTaxYear58 : Nat := 2025

private def isArt64CategoryRateYearValid (cat : Art61IncomeCategory) (rr : Art64RateRule) (yr : Nat) : Bool :=
  let jan1 := ymd (yr : Int) 1 1
  match rr with
  | .general10PctArt64_1 => cat != .realEstateTransferArt111
  | .dividend8Pct2024 =>
      cat == .investmentsArt91 &&
      match RoFiscal.Parameters.Income.interimDividendTaxRate.on jan1 with
      | .inForce (some r) _ => r.toRat == (2 / 25 : Rat)
      | _ => false
  | .dividend10Pct2025 =>
      cat == .investmentsArt91 &&
      match RoFiscal.Parameters.Income.dividendTaxRate.on jan1 with
      | .inForce r _ => r.toRat == (1 / 10 : Rat)
      | _ => false
  | .dividend16Pct2026Plus =>
      cat == .investmentsArt91 &&
      match RoFiscal.Parameters.Income.dividendTaxRate.on jan1 with
      | .inForce r _ => r.toRat == (4 / 25 : Rat)
      | _ => false
  | .brokerCapitalGain1PctOver365dPre2026 =>
      cat == .investmentsArt91 && decide (2023 ≤ yr) &&
      (RoFiscal.Parameters.Income.intermediaryLongHoldingGainTaxRate.stepOn jan1).value.toRat == (1 / 100 : Rat)
  | .brokerCapitalGain3PctShortPre2026OrLong2026 => cat == .investmentsArt91 && decide (2023 ≤ yr)
  | .brokerCapitalGain6PctShort2026Plus =>
      cat == .investmentsArt91 &&
      match RoFiscal.Parameters.Income.intermediaryShortHoldingGainTaxRate.on jan1 with
      | .inForce r _ => r.toRat == (3 / 50 : Rat)
      | _ => false
  | .directCapitalGainOrVirtualCurrency16Pct2026Plus =>
      (cat == .investmentsArt91 || cat == .otherSourcesArt114_117) &&
      match RoFiscal.Parameters.Income.annualCapitalGainTaxRate.on jan1 with
      | .inForce r _ => r.toRat == (4 / 25 : Rat)
      | _ => false
  | .realEstate1PctOver3Yr | .realEstate3PctUpTo3Yr =>
      cat == .realEstateTransferArt111 && decide (2023 ≤ yr)
  | .otherSources16PctArt115_1b =>
      cat == .otherSourcesArt114_117 &&
      match RoFiscal.Parameters.Income.participantPersonalBenefitTaxRate.on jan1 with
      | .inForce r _ => r.toRat == (4 / 25 : Rat)
      | _ => false
  | .unidentifiedSource70PctArt117 => cat == .otherSourcesArt114_117

def evalArt62Case : Art62NonTaxableCase → Bool × Bool
  -- (isNonTaxable, routedToArt111)
  | .notClaimingArt62 => (false, false)
  | .litASpecialPublicOrNgoSupport => (true, false)
  | .litBTempIncapacity earnsSal => (!earnsSal, false)
  | .litCMaternityOrChildOrOncologyLeave => (true, false)
  | .litDPublicRewards => (true, false)
  | .litENationalScrapProgram => (true, false)
  | .litFPersonalWaste isMetal => (!isMetal, false)
  | .litGInsuranceProceeds isDraw => (!isDraw, false)
  | .litHMaterialOrMoralDamages => (true, false)
  | .litIExpropriation => (true, false)
  | .litJCalamityInvalidityDeathIndemnity => (true, false)
  | .litKWarOrServiceInvalidityOrCarePension => (true, false)
  | .litKOtherResidualPension isStd => (!isStd, false)
  | .litLSponsorshipOrPatronage => (true, false)
  | .litMPersonalAssetTransfer isSecOrRe => (!isSecOrRe, false)
  | .litNMilitaryOrPoliceRights => (true, false)
  | .litOScholarshipOrDualEducation => (true, false)
  | .litPInheritanceOrDonation isRe => (!isRe, isRe)
  | .litQDiplomaticConsular rec => (rec, false)
  | .litRRomanianDiplomatsAbroadFx => (true, false)
  | .litSIntlOrgOfficial mae => (mae, false)
  | .litSCommaForeignConsultantsGrant => (true, false)
  | .litTForeignPressCorrespondent rec mae => (rec && mae, false)
  | .litTCommaSubsidizedInterestDiff => (true, false)
  | .litUSubsidiesForAssetPurchase => (true, false)
  | .litVDisabledOrVeteranStatutoryAdvantages => (true, false)
  | .litWHighPerformanceSportsMedalsOrPrizes => (true, false)
  | .litXStudentCompetitionPrizes => (true, false)
  | .litYBausparStatePremiumOug99 => (true, false)
  | .litZOtherCategorySpecificNonTaxable => (true, false)

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 61, 62, 63(2),(4), 64(1)-(2), 65(2), 66`. -/
def evalArt61To66TitleIVGeneralRules (inp : Art61_66Facts) : Verdict Art61_66Result :=
  if inp.taxYear < firstCoveredTaxYear58 then .blocked (.beforeCoverage (ymd firstCoveredTaxYear58 1 1)) else
  let (nonTax, to111) := evalArt62Case inp.art62Case
  let fidGate : Verdict Unit := match inp.fiducieCase with
    | .noneNotFiducie => .value ()
    | .fiduciaryRemunerationArt63_2 false _ _ _ => .blocked (.outOfScope scopeIdArt63NonTitleIVFiduciary)
    | .fiduciaryRemunerationArt63_2 true false _ _ => .blocked (.outOfScope 630202)
    | fid =>
        let category := match fid with
          | .beneficiaryTransferArt63_4 .. => Art61IncomeCategory.otherSourcesArt114_117
          | _ => .independentActivitiesArt67
        if inp.category != category || inp.rateRule != .general10PctArt64_1 ||
            inp.art62Case != .notClaimingArt62 || inp.taxableOrFixedAmountBani != 0 then
          .blocked (.conflict 630401 630401)
        else .value ()
  Core.Verdict.bind fidGate fun _ =>
  let prizeOrGambling := inp.category == .prizesAndGamblingArt108 && !nonTax && !to111
  let unidentified := inp.rateRule == .unidentifiedSource70PctArt117 && !to111 && !nonTax
  if !to111 && !isArt64CategoryRateYearValid inp.category inp.rateRule inp.taxYear then
    .blocked (.conflict clauseIdArt64InvalidCategoryRateYear clauseIdArt64InvalidCategoryRateYear)
  else if prizeOrGambling && inp.isGamblingArt108.isNone then
    .blocked (.missing [.inputFact "inp_is_gambling_art108" []])
  else if prizeOrGambling && inp.isGamblingArt108 == some true then
    .blocked (.outOfScope 110201)
  -- Art. 117 is dated by the assessment decision, which can follow the income year.
  else if unidentified && inp.taxDecisionDayArt117.any (fun d => decide (d < ymd inp.taxYear 1 1)) then
    .blocked (.conflict 117001 117001)
  else
    let yStart : Day := ymd (inp.taxYear : Int) 1 1
    let yEnd : Day := ymd (inp.taxYear : Int) 12 31
    let periodV : Verdict (Day × Bool) :=
      match inp.deathDayInYear with
      | none => .value (yEnd, false)
      | some dd =>
          if dd < yStart || yEnd < dd then
            .blocked (.conflict clauseIdArt65DeathOutsideYear clauseIdArt65DeathOutsideYear)
          else
            .value (dd, true)
    Core.Verdict.bind periodV fun (endDay, shortened) =>
    let (fidChII, fidComb, fidBenChX, fidAppraise, fidLossDef) : Bool × Nat × Bool × Bool × Bool :=
      match inp.fiducieCase with
      | .noneNotFiducie => (false, 0, false, false, false)
      | .fiduciaryRemunerationArt63_2 _ _ prof rem => (true, prof + rem, false, false, false)
      | .beneficiaryTransferArt63_4 isSettlor val =>
          if isSettlor then (false, 0, false, false, true)
          else (false, val, true, true, true)
    let rPct : Nat := art64RatePct inp.rateRule
    let isExcRate : Bool := inp.rateRule != .general10PctArt64_1
    let effectiveBase : Nat :=
      if nonTax then 0
      else match inp.fiducieCase with
        | .noneNotFiducie => inp.taxableOrFixedAmountBani
        | _ => fidComb
    -- HG 1/2016 Title IV pt. 4 rounds annual/monthly bases before applying the rate.
    let base := if inp.rateRule == .general10PctArt64_1 && !prizeOrGambling then
        roundArt66NatBani effectiveBase
      else effectiveBase
    let taxExact : Rat := (base : Rat) * ((rPct : Rat) / 100)
    let roundedAmt : Nat := (roundArt66HalfDownRat taxExact).toNat
    .value {
      statutoryDefinitionArticle := if to111 then 111 else art61DefArticle inp.category
      isNonTaxableUnderArt62 := nonTax
      routedToArt111RealEstate := to111
      fiducieRemunerationCombinedChIIArt63_2 := fidChII
      fiducieCombinedIncomeBani := fidComb
      fiducieBeneficiaryTaxableChXArt63_4 := fidBenChX
      fiducieFiduciaryMustAppraiseAtPlaceAndDateArt63_4 := fidAppraise
      fiducieLossesDefinitiveNonDeductible := fidLossDef
      isExceptionRateArt64_2 := if to111 then none else some isExcRate
      appliedRatePct := if to111 then none else some rPct
      computedTaxExactBani := if to111 then none else some taxExact
      art66RoundedAmountBani := if to111 then none else some roundedAmt
      taxPeriodStartDay := yStart
      taxPeriodEndDay := endDay
      isShortenedPeriodDueToDeathArt65_2 := shortened
    }

/-! ## 5. Entrypoint 3 — `evalArt67And67s1IndependentDefAndSource` (`Arts. 67(1),(1^1),(2), 67^1 & 69^3`) -/

inductive Art67ActivityKind where
  | production
  | commerce
  | services
  | liberalProfession (hasSpecialProfessionLegislation : Option Bool)
  | accommodationServicesArt67_1s1
  | shortTermPersonalDwellingRoomsArt67_1s1 (roomsCount : Nat)
  | nonIndependentActivity
deriving DecidableEq, Repr

inductive Art67TaxRegimeRoute where
  | chapterIIRealSystemThenChapterXIArt69_3
  | incomeNormEligibilityUnresolvedArt69
  | chapterIIAccommodationArt68_3
  | chapterIVRentalArt85ShortTerm
  | outsideChapterII
deriving DecidableEq, Repr

structure Art67_67s1Facts where
  incomeYear : Nat := 2026
  activityKind : Art67ActivityKind
  carriedOnInAssociation : Bool
  includesAdjacentActivity : Bool
  usesRealSystemAccounting : Bool
  activityCarriedOnInRomaniaUnderLaw : Bool
  paymentReceivedFromAbroad : Bool
  /-- Income of 2025 only: the rooms let to tourists passed five in a fiscal year before the income
      year, which moves them to the real system of chapter II under `Art. 83(5)` as worded in 2025. -/
  roomLimitPassedEarlier : Option Bool := none
deriving DecidableEq, Repr

structure Art67_67s1Result where
  isIndependentActivityArt67 : Bool
  isLiberalProfessionArt67_2 : Bool
  isAccommodationArt67_1s1 : Bool
  isRomanianSourceArt67s1 : Bool
  foreignPayerDoesNotNegateRomanianSourceArt67s1 : Bool
  associationDistributionRulesArt125Apply : Bool
  adjacentActivityIncludedInChapterII : Bool
  routedToChapterXIArt69_3 : Bool
  regimeRoute : Art67TaxRegimeRoute
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 67(1), (1^1), (2), 67^1 & 69^3`.
    Income of 2025 follows the wording of 2025 (`fiscal_code_dated_articles.json`): `Art. 67` has no
    paragraph `(1^1)`, so accommodation services are "prestări de servicii" of `Art. 67(1)`, and rooms
    let to tourists by their owner are "venituri din cedarea folosinței bunurilor" (`Art. 83(2^1)`) up to
    the most rooms of `touristRoomsRentalMaximum`. More rooms in 2025 move to `cap. II` only "începând cu
    anul fiscal următor" the year the count was first exceeded (`Art. 83(4)-(5)`), a year the facts do
    not give, so they are out of scope (`8501`). From 2026 more rooms than the maximum are accommodation
    of `Art. 67(1^1)`. -/
def evalArt67And67s1IndependentDefAndSource (inp : Art67_67s1Facts) : Verdict Art67_67s1Result :=
  if inp.incomeYear < firstCoveredTaxYear58 then
    .blocked (.beforeCoverage (ymd firstCoveredTaxYear58 1 1))
  else
  let wordingOf2025 : Bool := decide (ymd inp.incomeYear 1 1 < RoFiscal.Articles.PitSscResidual.law239WordingFirstDay)
  let kind : Art67ActivityKind :=
    match inp.activityKind with
    | .accommodationServicesArt67_1s1 => if wordingOf2025 then .services else .accommodationServicesArt67_1s1
    | other => other
  match kind with
  | .liberalProfession none => .blocked (.missing [factKeyArt67LiberalSpecialLaw])
  | .liberalProfession (some hasLaw) =>
      -- Art. 67(2): special profession legislation -> liberal profession (real system);
      -- without special legislation -> still ordinary independent services under Art. 67(1)!
      let roSrc : Bool := inp.activityCarriedOnInRomaniaUnderLaw
      let useReal : Bool := hasLaw || inp.usesRealSystemAccounting
      .value {
        isIndependentActivityArt67 := true
        isLiberalProfessionArt67_2 := hasLaw
        isAccommodationArt67_1s1 := false
        isRomanianSourceArt67s1 := roSrc
        foreignPayerDoesNotNegateRomanianSourceArt67s1 := roSrc && inp.paymentReceivedFromAbroad
        associationDistributionRulesArt125Apply := inp.carriedOnInAssociation
        adjacentActivityIncludedInChapterII := inp.includesAdjacentActivity
        routedToChapterXIArt69_3 := useReal
        regimeRoute := if useReal then .chapterIIRealSystemThenChapterXIArt69_3 else .incomeNormEligibilityUnresolvedArt69
      }
  | .production | .commerce | .services =>
      let roSrc : Bool := inp.activityCarriedOnInRomaniaUnderLaw
      let route : Art67TaxRegimeRoute :=
        if inp.usesRealSystemAccounting then .chapterIIRealSystemThenChapterXIArt69_3
        else .incomeNormEligibilityUnresolvedArt69
      .value {
        isIndependentActivityArt67 := true
        isLiberalProfessionArt67_2 := false
        isAccommodationArt67_1s1 := false
        isRomanianSourceArt67s1 := roSrc
        foreignPayerDoesNotNegateRomanianSourceArt67s1 := roSrc && inp.paymentReceivedFromAbroad
        associationDistributionRulesArt125Apply := inp.carriedOnInAssociation
        adjacentActivityIncludedInChapterII := inp.includesAdjacentActivity
        routedToChapterXIArt69_3 := inp.usesRealSystemAccounting
        regimeRoute := route
      }
  | .accommodationServicesArt67_1s1 =>
        let roSrc : Bool := inp.activityCarriedOnInRomaniaUnderLaw
        .value {
          isIndependentActivityArt67 := true
          isLiberalProfessionArt67_2 := false
          isAccommodationArt67_1s1 := true
          isRomanianSourceArt67s1 := roSrc
          foreignPayerDoesNotNegateRomanianSourceArt67s1 := roSrc && inp.paymentReceivedFromAbroad
          associationDistributionRulesArt125Apply := inp.carriedOnInAssociation
          adjacentActivityIncludedInChapterII := inp.includesAdjacentActivity
          routedToChapterXIArt69_3 := false
          regimeRoute := .chapterIIAccommodationArt68_3
        }
  | .shortTermPersonalDwellingRoomsArt67_1s1 rooms =>
      if rooms == 0 then
        .value {
          isIndependentActivityArt67 := false
          isLiberalProfessionArt67_2 := false
          isAccommodationArt67_1s1 := false
          isRomanianSourceArt67s1 := false
          foreignPayerDoesNotNegateRomanianSourceArt67s1 := false
          associationDistributionRulesArt125Apply := false
          adjacentActivityIncludedInChapterII := false
          routedToChapterXIArt69_3 := false
          regimeRoute := .outsideChapterII
        }
      else
      (RoFiscal.Parameters.Income.touristRoomsRentalMaximum.eval (ymd inp.incomeYear 1 1)).bind fun maxRooms =>
      if wordingOf2025 && maxRooms < rooms then
        .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeArt85RoomsRange)
      else if wordingOf2025 && inp.roomLimitPassedEarlier == some true then
        .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeArt83_5RoomLimitPassedEarlier)
      else if wordingOf2025 && inp.roomLimitPassedEarlier.isNone then
        .blocked (.missing [.inputFact "inp_room_limit_passed_earlier" []])
      else
        let aboveRentalMaximum : Bool := !wordingOf2025 && decide (maxRooms < rooms)
        let roSrc : Bool := aboveRentalMaximum && inp.activityCarriedOnInRomaniaUnderLaw
        .value {
          isIndependentActivityArt67 := aboveRentalMaximum
          isLiberalProfessionArt67_2 := false
          isAccommodationArt67_1s1 := aboveRentalMaximum
          isRomanianSourceArt67s1 := roSrc
          foreignPayerDoesNotNegateRomanianSourceArt67s1 := roSrc && inp.paymentReceivedFromAbroad
          associationDistributionRulesArt125Apply := aboveRentalMaximum && inp.carriedOnInAssociation
          adjacentActivityIncludedInChapterII := aboveRentalMaximum && inp.includesAdjacentActivity
          routedToChapterXIArt69_3 := false
          regimeRoute := if aboveRentalMaximum then .chapterIIAccommodationArt68_3 else .chapterIVRentalArt85ShortTerm
        }
  | .nonIndependentActivity =>
      .value {
        isIndependentActivityArt67 := false
        isLiberalProfessionArt67_2 := false
        isAccommodationArt67_1s1 := false
        isRomanianSourceArt67s1 := false
        foreignPayerDoesNotNegateRomanianSourceArt67s1 := false
        associationDistributionRulesArt125Apply := false
        adjacentActivityIncludedInChapterII := false
        routedToChapterXIArt69_3 := false
        regimeRoute := .outsideChapterII
      }

/-- Income of 2025 under the wording of 2025: accommodation services are services of `Art. 67(1)`
    on the norm route without accounts, three rooms let to tourists are rental income of `Art. 85` when
    they never passed five before, real-system income of chapter II when they did (`Art. 83(5)`), a
    question when that is not known, and six rooms are out of scope. A rule that blocks 2025 or reads the limit of 2026 makes this false. -/
theorem art67_income_of_2025_follows_its_wording :
    let facts (kind : Art67ActivityKind) : Art67_67s1Facts := {
      incomeYear := 2025, activityKind := kind, carriedOnInAssociation := false
      includesAdjacentActivity := false, usesRealSystemAccounting := false
      activityCarriedOnInRomaniaUnderLaw := true, paymentReceivedFromAbroad := false }
    (match evalArt67And67s1IndependentDefAndSource (facts .accommodationServicesArt67_1s1) with
     | .value r => r.isIndependentActivityArt67 && !r.isAccommodationArt67_1s1 &&
         r.regimeRoute == .incomeNormEligibilityUnresolvedArt69
     | _ => false) = true ∧
    (match evalArt67And67s1IndependentDefAndSource
        { facts (.shortTermPersonalDwellingRoomsArt67_1s1 3) with roomLimitPassedEarlier := some false } with
     | .value r => !r.isIndependentActivityArt67 && r.regimeRoute == .chapterIVRentalArt85ShortTerm
     | _ => false) = true ∧
    evalArt67And67s1IndependentDefAndSource (facts (.shortTermPersonalDwellingRoomsArt67_1s1 3)) =
      .blocked (.missing [.inputFact "inp_room_limit_passed_earlier" []]) ∧
    evalArt67And67s1IndependentDefAndSource
        { facts (.shortTermPersonalDwellingRoomsArt67_1s1 3) with roomLimitPassedEarlier := some true } =
      .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeArt83_5RoomLimitPassedEarlier) ∧
    evalArt67And67s1IndependentDefAndSource (facts (.shortTermPersonalDwellingRoomsArt67_1s1 6)) =
      .blocked (.outOfScope RoFiscal.Articles.PitSscResidual.BlockId.outOfScopeArt85RoomsRange) := by
  decide +kernel

/-! ## 6. Entrypoint 4 — `evalArt68s2AnrpIndependentAdvance` (`Art. 68^2(1)-(5)`) -/

/-- All 7 individual `Art. 7 pct. 3` independence criteria evaluated for `Art. 68^2(1)`. -/
structure Art7Pct3Criteria where
  c1FreedomPlaceModeSchedule : Bool
  c2FreedomMultipleClients : Bool
  c3RisksInherentToActivity : Bool
  c4UsesOwnAssets : Bool
  c5UsesOwnIntellectualPhysicalCapacity : Bool
  c6MemberOfProfessionalBody : Bool
  c7FreedomDirectOrWithStaff : Bool
deriving DecidableEq, Repr

def countArt7Pct3Criteria (c : Art7Pct3Criteria) : Nat :=
  (if c.c1FreedomPlaceModeSchedule then 1 else 0) +
  (if c.c2FreedomMultipleClients then 1 else 0) +
  (if c.c3RisksInherentToActivity then 1 else 0) +
  (if c.c4UsesOwnAssets then 1 else 0) +
  (if c.c5UsesOwnIntellectualPhysicalCapacity then 1 else 0) +
  (if c.c6MemberOfProfessionalBody then 1 else 0) +
  (if c.c7FreedomDirectOrWithStaff then 1 else 0)

structure Art68s2PaymentRow where
  paymentDay : Day
  grossPaymentBani : Nat
  withheldByCecBankOnAnrpData : Bool
deriving DecidableEq, Repr

structure Art68s2AnrpFacts where
  incomeYear : Nat
  isInitialOwnerOrHeir : Bool
  criteria : Art7Pct3Criteria
  realizedInAssociation : Bool
  usesRealSystemAccounting : Bool
  payments : List Art68s2PaymentRow
  annualRealSystemPitDueBani : Nat
deriving DecidableEq, Repr

structure Art68s2AnrpResult where
  criteriaMetCount : Nat
  qualifiedAsIndependentActivityArt68s2_1 : Bool
  associationDistributionRulesArt125Apply : Bool
  advancePaymentRequiredArt68s2_2 : Bool
  allPaymentsWithheldByCecBankArt68s2_3 : Option Bool
  totalGrossPaymentsBani : Nat
  otherSourcesCecWithholdingArt115_1s2Bani : Option Bani
  totalCecAdvanceWithheldExactBani : Option Rat
  totalCecAdvanceArt66Bani : Option Bani
  latestCecRemittanceDueDayArt68s2_4 : Option Day
  annualD212FinalizationDueDayArt68s2_5 : Option Day
  regularizationDeltaPayableOrRefundExactBani : Option Rat
deriving DecidableEq, Repr

private def maxRemitDueArt68s2 : List Art68s2PaymentRow → Verdict (Option Day)
  | [] => .value none
  | p :: ps =>
      let (y, m, _) := Core.dayToYmd p.paymentDay
      Core.Verdict.bind (d100DueDateForRegimeVerdict .monthlyWithholding y m) fun dOpt =>
      Core.Verdict.bind (maxRemitDueArt68s2 ps) fun restOpt =>
      match dOpt, restOpt with
      | none, r => .value r
      | d, none => .value d
      | some d1, some d2 => .value (some (if d1 ≤ d2 then d2 else d1))

/-- Public Gold catalog evaluator for `Fiscal Code Art. 68^2(1)-(5)` (ANRP Law 165/2013 assigned claims). -/
def evalArt68s2AnrpIndependentAdvance (inp : Art68s2AnrpFacts) : Verdict Art68s2AnrpResult :=
  if inp.incomeYear < firstCoveredTaxYear58 then .blocked (.beforeCoverage (ymd firstCoveredTaxYear58 1 1)) else
  let cnt : Nat := countArt7Pct3Criteria inp.criteria
  let qualIndep : Bool := !inp.isInitialOwnerOrHeir && decide (4 ≤ cnt)
  let assocRules : Bool := qualIndep && inp.realizedInAssociation
  let advReq : Bool := qualIndep && inp.usesRealSystemAccounting
  let totGross : Nat := inp.payments.foldl (fun a p => a + p.grossPaymentBani) 0
  let withheldPayments := inp.payments.filter (·.withheldByCecBankOnAnrpData)
  -- Both Arts. 68^2(3) and 115(1^2) withhold at each payment. Only the former is an advance.
  let (withheldExact, withheldRounded) : Rat × Bani :=
    withheldPayments.foldl (fun (exAcc, r66Acc) p =>
      let tax := (p.grossPaymentBani : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
      (exAcc + tax, r66Acc + roundArt66HalfDownRat tax)) (0, 0)
  let otherSources := !inp.isInitialOwnerOrHeir && !qualIndep
  if inp.payments.any (fun p => decide (p.paymentDay < ymd inp.incomeYear 1 1 ∨
      ymd inp.incomeYear 12 31 < p.paymentDay)) then
    .blocked (.conflict 680501 680501)
  else if !advReq && !otherSources && !withheldPayments.isEmpty then
    .blocked (.outOfScope 680201)
  else if !advReq then
    .value {
      criteriaMetCount := cnt
      qualifiedAsIndependentActivityArt68s2_1 := qualIndep
      associationDistributionRulesArt125Apply := assocRules
      advancePaymentRequiredArt68s2_2 := false
      allPaymentsWithheldByCecBankArt68s2_3 := none
      totalGrossPaymentsBani := totGross
      otherSourcesCecWithholdingArt115_1s2Bani := if otherSources then some withheldRounded else none
      totalCecAdvanceWithheldExactBani := none
      totalCecAdvanceArt66Bani := none
      latestCecRemittanceDueDayArt68s2_4 := none
      annualD212FinalizationDueDayArt68s2_5 := none
      regularizationDeltaPayableOrRefundExactBani := none
    }
  else
    Core.Verdict.bind (maxRemitDueArt68s2 withheldPayments) fun latestRemit =>
    let needsD212 : Bool := !inp.payments.isEmpty || inp.annualRealSystemPitDueBani > 0
    let d212V : Verdict (Option Day) :=
      if needsD212 then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun d => .value (some d)
      else .value none
    Core.Verdict.bind d212V fun d212Opt =>
    let allCec : Bool := !inp.payments.isEmpty && inp.payments.all (·.withheldByCecBankOnAnrpData)
    let delta : Rat := (inp.annualRealSystemPitDueBani : Rat) - (withheldRounded : Rat)
    .value {
      criteriaMetCount := cnt
      qualifiedAsIndependentActivityArt68s2_1 := true
      associationDistributionRulesArt125Apply := assocRules
      advancePaymentRequiredArt68s2_2 := true
      allPaymentsWithheldByCecBankArt68s2_3 := some allCec
      totalGrossPaymentsBani := totGross
      otherSourcesCecWithholdingArt115_1s2Bani := none
      totalCecAdvanceWithheldExactBani := some withheldExact
      totalCecAdvanceArt66Bani := some withheldRounded
      latestCecRemittanceDueDayArt68s2_4 := latestRemit
      annualD212FinalizationDueDayArt68s2_5 := d212Opt
      regularizationDeltaPayableOrRefundExactBani := some delta
    }

/-! ## 7. Entrypoint 5 — `evalArt69s1_69s2NormOptionAndTax` (`Arts. 69^1(1)-(3) & 69^2(1)-(2)`) -/

inductive Art69s1OptionStatus where
  | ineligibleForNormsMandatoryRealSystem
  | noRealSystemOptionNormApplies
  | initialTwoYearRealSystemCycle
  | autoRenewedRealSystemCycle
  | revertedToIncomeNorms
  | optionNotEffectiveLateFiling
deriving DecidableEq, Repr

structure Art69s1_69s2Facts where
  evalYear : Nat
  eligibleForIncomeNormsArt69 : Bool
  optedRealSystemArt69s1 : Bool
  optionStartYear : Option Nat
  startedActivityMidYear : Bool
  optionD212FiledDay : Option Day
  requestedReversionYear : Option Nat
  reversionD212FiledDay : Option Day
  adjustedAnnualIncomeNormBani : Nat
deriving DecidableEq, Repr

structure Art69s1_69s2Result where
  optionStatus : Art69s1OptionStatus
  realSystemAppliesInEvalYear : Bool
  normTaxAppliesInEvalYear : Bool
  midYearStarterUsesSameArt122_3DeadlineArt69s1_3 : Bool
  optionDeadlineDay : Option Day
  reversionDeadlineDay : Option Day
  annualNormPit10PctExactBani : Rat
  annualNormPitArt66Bani : Bani
  mustPayNormTaxToStateBudgetArt69s2_2 : Bool
  d212FilingAndPaymentDueDay : Day
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 69^1(1)-(3) & 69^2(1)-(2)`. -/
def evalArt69s1_69s2NormOptionAndTax (inp : Art69s1_69s2Facts) : Verdict Art69s1_69s2Result :=
  -- OUG 128/2024 applies to income from 2025. The annual D212 reports a completed year.
  let beforeAnnualReturn (year : Option Nat) (filed : Option Day) : Bool :=
    year.any fun y => filed.any fun d => decide (d < ymd ((y : Int) + 1) 1 1)
  let optionFacts := inp.optionStartYear.isSome || inp.optionD212FiledDay.isSome ||
    inp.requestedReversionYear.isSome || inp.reversionD212FiledDay.isSome
  if inp.evalYear < firstCoveredTaxYear58 then
    .blocked (.beforeCoverage (ymd firstCoveredTaxYear58 1 1))
  else if inp.optionStartYear.any (· < firstCoveredTaxYear58) then
    .blocked (.beforeCoverage (ymd firstCoveredTaxYear58 1 1))
  else if (!inp.optedRealSystemArt69s1 && optionFacts) ||
      (!inp.eligibleForIncomeNormsArt69 && inp.optedRealSystemArt69s1) ||
      (inp.requestedReversionYear.isNone && inp.reversionD212FiledDay.isSome) then
    .blocked (.conflict 690103 690103)
  else if beforeAnnualReturn inp.optionStartYear inp.optionD212FiledDay ||
      beforeAnnualReturn inp.requestedReversionYear inp.reversionD212FiledDay then
    .blocked (.conflict 690104 690104)
  else
  Core.Verdict.bind (d212AnnualDueDateVerdict (inp.evalYear : Int)) fun evalD212Due =>
  let normPit : Rat := (roundArt66NatBani inp.adjustedAnnualIncomeNormBani : Rat) * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
  let normPit66 : Bani := roundArt66HalfDownRat normPit
  if !inp.eligibleForIncomeNormsArt69 then
    .value {
      optionStatus := .ineligibleForNormsMandatoryRealSystem
      realSystemAppliesInEvalYear := true
      normTaxAppliesInEvalYear := false
      midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := false
      optionDeadlineDay := none
      reversionDeadlineDay := none
      annualNormPit10PctExactBani := 0
      annualNormPitArt66Bani := 0
      mustPayNormTaxToStateBudgetArt69s2_2 := false
      d212FilingAndPaymentDueDay := evalD212Due
    }
  else if !inp.optedRealSystemArt69s1 then
    .value {
      optionStatus := .noRealSystemOptionNormApplies
      realSystemAppliesInEvalYear := false
      normTaxAppliesInEvalYear := true
      midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := false
      optionDeadlineDay := none
      reversionDeadlineDay := none
      annualNormPit10PctExactBani := normPit
      annualNormPitArt66Bani := normPit66
      mustPayNormTaxToStateBudgetArt69s2_2 := 0 < normPit66
      d212FilingAndPaymentDueDay := evalD212Due
    }
  else
    match inp.optionStartYear with
    | none => .blocked (.missing [factKeyArt69s1OptionStartYear])
    | some startY =>
      if inp.evalYear < startY then
        .blocked (.conflict clauseIdArt69s1EvalBeforeStart clauseIdArt69s1EvalBeforeStart)
      else
        match inp.optionD212FiledDay with
        | none => .blocked (.missing [factKeyArt69s1OptionFiledDay])
        | some optFiled =>
            -- Art. 69^1(3): D212 for startY (including mid-year starters) is due by Art. 122(3) (May 25 of startY + 1)
            Core.Verdict.bind (d212AnnualDueDateVerdict (startY : Int)) fun optDue =>
            let midYearFlag : Bool := inp.startedActivityMidYear
            if optDue < optFiled then
              .value {
                optionStatus := .optionNotEffectiveLateFiling
                realSystemAppliesInEvalYear := false
                normTaxAppliesInEvalYear := true
                midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := midYearFlag
                optionDeadlineDay := some optDue
                reversionDeadlineDay := none
                annualNormPit10PctExactBani := normPit
                annualNormPitArt66Bani := normPit66
                mustPayNormTaxToStateBudgetArt69s2_2 := 0 < normPit66
                d212FilingAndPaymentDueDay := evalD212Due
              }
            else
              let yearsElapsed : Nat := inp.evalYear - startY
              let activeSt : Art69s1OptionStatus :=
                if yearsElapsed < 2 then .initialTwoYearRealSystemCycle
                else .autoRenewedRealSystemCycle
              match inp.requestedReversionYear with
              | none =>
                  .value {
                    optionStatus := activeSt
                    realSystemAppliesInEvalYear := true
                    normTaxAppliesInEvalYear := false
                    midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := midYearFlag
                    optionDeadlineDay := some optDue
                    reversionDeadlineDay := none
                    annualNormPit10PctExactBani := 0
                    annualNormPitArt66Bani := 0
                    mustPayNormTaxToStateBudgetArt69s2_2 := false
                    d212FilingAndPaymentDueDay := evalD212Due
                  }
              | some revY =>
                  if revY < startY + 2 || (revY - startY) % 2 != 0 then
                    .blocked (.conflict clauseIdArt69s1InvalidReversionCycle clauseIdArt69s1InvalidReversionCycle)
                  else if inp.evalYear < revY then
                    -- Future-cycle reversion year does not affect evalYear; do not demand future D212 filing date yet!
                    .value {
                      optionStatus := activeSt
                      realSystemAppliesInEvalYear := true
                      normTaxAppliesInEvalYear := false
                      midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := midYearFlag
                      optionDeadlineDay := some optDue
                      reversionDeadlineDay := none
                      annualNormPit10PctExactBani := 0
                      annualNormPitArt66Bani := 0
                      mustPayNormTaxToStateBudgetArt69s2_2 := false
                      d212FilingAndPaymentDueDay := evalD212Due
                    }
                  else
                    match inp.reversionD212FiledDay with
                    | none => .blocked (.missing [factKeyArt69s1RevertFiledDay])
                    | some revFiled =>
                        Core.Verdict.bind (d212AnnualDueDateVerdict (revY : Int)) fun revDue =>
                        if revFiled ≤ revDue then
                          .value {
                            optionStatus := .revertedToIncomeNorms
                            realSystemAppliesInEvalYear := false
                            normTaxAppliesInEvalYear := true
                            midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := midYearFlag
                            optionDeadlineDay := some optDue
                            reversionDeadlineDay := some revDue
                            annualNormPit10PctExactBani := normPit
                            annualNormPitArt66Bani := normPit66
                            mustPayNormTaxToStateBudgetArt69s2_2 := 0 < normPit66
                            d212FilingAndPaymentDueDay := evalD212Due
                          }
                        else
                          .value {
                            optionStatus := activeSt
                            realSystemAppliesInEvalYear := true
                            normTaxAppliesInEvalYear := false
                            midYearStarterUsesSameArt122_3DeadlineArt69s1_3 := midYearFlag
                            optionDeadlineDay := some optDue
                            reversionDeadlineDay := some revDue
                            annualNormPit10PctExactBani := 0
                            annualNormPitArt66Bani := 0
                            mustPayNormTaxToStateBudgetArt69s2_2 := false
                            d212FilingAndPaymentDueDay := evalD212Due
                          }

/-! ## 8. Entrypoint 6 — `evalArt70To72s1IntellectualProperty` (`Arts. 70, 71 & 72^1(1)-(4)`) -/

inductive Art70IpRightKind where
  | copyrightAndRelatedRights
  | monumentalArtwork
  | patents
  | designsAndModels
  | trademarksAndGeoIndications
  | semiconductorTopographies
  | otherSimilarIpRight
  | notIntellectualProperty
deriving DecidableEq, Repr

inductive Art72s1TaxationMode where
  | standardCreator40PctArt72s1_1
  | heirsResaleOrPrivateCopyArt72s1_2 (ogcDeductionsBani : Nat) (otherStatutoryPayersDeductionsBani : Nat)
deriving DecidableEq, Repr

structure Art70_72s1Facts where
  incomeYear : Nat
  recipientResidentInRomania : Option Bool := none
  ipRightKind : Art70IpRightKind
  payerIsRomanianResident : Bool
  paidThroughNonResidentRoPermanentEstablishment : Bool
  isArt72_2WithholdingPayer : Bool := false
  mode : Art72s1TaxationMode
  grossIncomeBani : Nat
deriving DecidableEq, Repr

structure Art70_72s1Result where
  isIpIncomeArt70 : Bool
  isRomanianSourceArt71 : Bool
  routedToArt72SourceWithholding : Bool
  flat40PctApplied : Bool
  deductedAmountExactBani : Rat
  netAnnualIpIncomeExactBani : Rat
  annualPit10PctExactBani : Rat
  annualPitArt66Bani : Bani
  mayCompleteIncomeSectionOnlyOfFiscalRegisterArt72s1_3 : Bool
  filingObligationsFollowRealSystemArt72s1_4 : Bool
  d212FilingDueDay : Option Day
deriving DecidableEq, Repr

/-- Public Gold catalog evaluator for `Fiscal Code Arts. 70, 71 & 72^1(1)-(4)`. -/
def evalArt70To72s1IntellectualProperty (inp : Art70_72s1Facts) : Verdict Art70_72s1Result :=
  let isIp := inp.ipRightKind != .notIntellectualProperty
  if inp.incomeYear < firstCoveredTaxYear58 then
    .blocked (.beforeCoverage (ymd firstCoveredTaxYear58 1 1))
  else if isIp && inp.recipientResidentInRomania.isNone then
    .blocked (.missing [.inputFact "inp_recipient_resident_in_romania" []])
  else if isIp && inp.recipientResidentInRomania == some false then
    .blocked (.outOfScope (if inp.payerIsRomanianResident || inp.paidThroughNonResidentRoPermanentEstablishment then 710001 else 710002))
  else
  let roSrc : Bool := isIp && (inp.payerIsRomanianResident || inp.paidThroughNonResidentRoPermanentEstablishment)
  if !isIp then
    .value {
      isIpIncomeArt70 := false
      isRomanianSourceArt71 := false
      routedToArt72SourceWithholding := false
      flat40PctApplied := false
      deductedAmountExactBani := 0
      netAnnualIpIncomeExactBani := 0
      annualPit10PctExactBani := 0
      annualPitArt66Bani := 0
      mayCompleteIncomeSectionOnlyOfFiscalRegisterArt72s1_3 := false
      filingObligationsFollowRealSystemArt72s1_4 := false
      d212FilingDueDay := none
    }
  else
    -- Art. 72^1(1) applies ONLY to payers other than Art. 72(2) withholding entities;
    -- a Romanian PE of a non-resident keeps Romanian accounting records and is an Art. 72(2) withholding payer.
    let art72Withholding : Bool := inp.isArt72_2WithholdingPayer || inp.paidThroughNonResidentRoPermanentEstablishment
    let grossR : Rat := (inp.grossIncomeBani : Rat)
    let (flat40, ded, net) : Bool × Rat × Rat :=
      match inp.mode with
      | .standardCreator40PctArt72s1_1 =>
          let d := grossR * ((40 : Rat) / 100)
          (true, d, grossR - d)
      | .heirsResaleOrPrivateCopyArt72s1_2 ogc otherPayers =>
          let d := ((ogc + otherPayers : Nat) : Rat)
          (false, d, RatUtil.subNonneg grossR d)
    -- Art. 72 withholding is per payment. HG Title IV pt. 4 rounds the annual self-assessed base.
    let taxBase := if art72Withholding then net else (roundArt66HalfDownRat net : Rat)
    let pit : Rat := taxBase * RoFiscal.Articles.CapitalGains.rate10Pct.toRat
    if art72Withholding then
      .value {
        isIpIncomeArt70 := true
        isRomanianSourceArt71 := roSrc
        routedToArt72SourceWithholding := true
        flat40PctApplied := flat40
        deductedAmountExactBani := ded
        netAnnualIpIncomeExactBani := net
        annualPit10PctExactBani := pit
        annualPitArt66Bani := roundArt66HalfDownRat pit
        mayCompleteIncomeSectionOnlyOfFiscalRegisterArt72s1_3 := false
        filingObligationsFollowRealSystemArt72s1_4 := false
        d212FilingDueDay := none
      }
    else
      let hasGross : Bool := 0 < inp.grossIncomeBani
      let d212V : Verdict (Option Day) :=
        if hasGross then Core.Verdict.bind (d212AnnualDueDateVerdict (inp.incomeYear : Int)) fun d => .value (some d)
        else .value none
      Core.Verdict.bind d212V fun d212Opt =>
      .value {
        isIpIncomeArt70 := true
        isRomanianSourceArt71 := roSrc
        routedToArt72SourceWithholding := false
        flat40PctApplied := flat40
        deductedAmountExactBani := ded
        netAnnualIpIncomeExactBani := net
        annualPit10PctExactBani := pit
        annualPitArt66Bani := roundArt66HalfDownRat pit
        mayCompleteIncomeSectionOnlyOfFiscalRegisterArt72s1_3 := true
        filingObligationsFollowRealSystemArt72s1_4 := hasGross
        d212FilingDueDay := d212Opt
      }

/-! ## 9. Universal Formal Proofs & Kernel Regressions -/

/-- `Art. 66`: `roundArt66HalfDownBani` matches subtracting `n % 100` and adding `100` when the
    remainder exceeds `50` bani. -/
theorem art66_round_nat_eq_whole_leu_formula (n : Nat) :
    (let rem := n % 100
     let whole := n - rem
     if rem ≤ 50 then whole else whole + 100) = roundArt66HalfDownBani n := by
  unfold roundArt66HalfDownBani
  dsimp only
  split <;> omega

/-- T1 (`Art. 66`): For every natural amount in bani, `roundArt66NatBani` is a multiple of 100 bani
    that drops remainders `≤ 50` and rounds up remainders `> 50`. -/
theorem art66_round_exact_multiple_of_100 (n : Nat) :
    roundArt66NatBani n % 100 = 0 ∧
    (n % 100 ≤ 50 → roundArt66NatBani n ≤ n) ∧
    (50 < n % 100 → n < roundArt66NatBani n) := by
  unfold roundArt66NatBani roundArt66HalfDownBani
  by_cases h : n % 100 ≤ 50 <;> simp [h] <;> omega

/-- T2 (`Art. 67^1`): Independent production, commerce, or services carried on in Romania are
    Romanian-source regardless of whether paid from Romania or from abroad. -/
theorem art67s1_ro_independent_source_invariant_to_foreign_payment
    (yr : Nat) (assoc adj real : Bool) (fromAbroad : Bool) (hyr : 2025 ≤ yr) :
    evalArt67And67s1IndependentDefAndSource {
      incomeYear := yr
      activityKind := .services
      carriedOnInAssociation := assoc
      includesAdjacentActivity := adj
      usesRealSystemAccounting := real
      activityCarriedOnInRomaniaUnderLaw := true
      paymentReceivedFromAbroad := fromAbroad
    } = .value {
      isIndependentActivityArt67 := true
      isLiberalProfessionArt67_2 := false
      isAccommodationArt67_1s1 := false
      isRomanianSourceArt67s1 := true
      foreignPayerDoesNotNegateRomanianSourceArt67s1 := fromAbroad
      associationDistributionRulesArt125Apply := assoc
      adjacentActivityIncludedInChapterII := adj
      routedToChapterXIArt69_3 := real
      regimeRoute := if real then .chapterIIRealSystemThenChapterXIArt69_3 else .incomeNormEligibilityUnresolvedArt69
    } := by
  have hcov : ¬ (yr < 2025) := by omega
  unfold evalArt67And67s1IndependentDefAndSource
  simp only [hcov, ↓reduceIte]
  rfl

/-- T3 (`Art. 71`): Any qualifying IP right is Romanian-source iff received from a Romanian resident
    payer or through a non-resident's Romanian permanent establishment. -/
theorem art71_ip_ro_source_iff_ro_payer_or_ro_permanent_establishment
    (inp : Art70_72s1Facts) (res : Art70_72s1Result)
    (h : evalArt70To72s1IntellectualProperty inp = .value res)
    (hip : inp.ipRightKind ≠ .notIntellectualProperty) :
    res.isRomanianSourceArt71 = (inp.payerIsRomanianResident || inp.paidThroughNonResidentRoPermanentEstablishment) := by
  unfold evalArt70To72s1IntellectualProperty at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  have hisIp : (inp.ipRightKind != Art70IpRightKind.notIntellectualProperty) = true := by
    simp [hip]
  rw [hisIp] at h
  simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hwh : (inp.isArt72_2WithholdingPayer || inp.paidThroughNonResidentRoPermanentEstablishment) = true
  · rw [hwh] at h
    simp only [↓reduceIte] at h
    cases h
    rfl
  · simp only [hwh] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hg : 0 < inp.grossIncomeBani
    · simp only [hg, decide_true, ↓reduceIte] at h
      unfold Core.Verdict.bind at h
      cases hd : d212AnnualDueDateVerdict (inp.incomeYear : Int) with
      | blocked b => rw [hd] at h; cases h
      | ask q y n => rw [hd] at h; cases h
      | value d => rw [hd] at h; cases h; rfl
    · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, Core.Verdict.bind] at h
      cases h
      rfl

/-- T4 (`Art. 72^1(1),(3)-(4)`): Qualifying positive IP income paid by a non-Art. 72(2) payer permits
    income-only Fiscal Record Register entries and applies real-system independent-activity filing rules. -/
theorem art72s1_3_4_ip_register_and_filing_rules
    (inp : Art70_72s1Facts) (res : Art70_72s1Result)
    (h : evalArt70To72s1IntellectualProperty inp = .value res)
    (hip : inp.ipRightKind ≠ .notIntellectualProperty)
    (hNoWh : inp.isArt72_2WithholdingPayer = false)
    (hNoPe : inp.paidThroughNonResidentRoPermanentEstablishment = false)
    (hGross : 0 < inp.grossIncomeBani) :
    res.mayCompleteIncomeSectionOnlyOfFiscalRegisterArt72s1_3 = true ∧
    res.filingObligationsFollowRealSystemArt72s1_4 = true := by
  unfold evalArt70To72s1IntellectualProperty at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  have hisIp : (inp.ipRightKind != Art70IpRightKind.notIntellectualProperty) = true := by
    simp [hip]
  rw [hisIp, hNoWh, hNoPe] at h
  simp only [Bool.not_true, Bool.false_eq_true, Bool.or_false, ↓reduceIte, hGross, decide_true] at h
  unfold Core.Verdict.bind at h
  cases hd : d212AnnualDueDateVerdict (inp.incomeYear : Int) with
  | blocked b => rw [hd] at h; cases h
  | ask q y n => rw [hd] at h; cases h
  | value d => rw [hd] at h; cases h; simp

/-- Kernel regressions across all six evaluators (`Arts. 58–72^1`). -/
theorem art58_72s1_checks :
    -- 1. Art. 59(6)+(7): Romanian domicile moving to non-DTT state with 2026 proof -> worldwide through 2029-12-31, non-resident on 2030-06-01!
    (match evalArt58And59TaxpayerAndResidenceScope {
       evaluatedDay := ymd 2030 6 1
       taxpayerCategory := .residentRomanianDomicileArt58a_59_1a
       foreignCert := { issuer := .otherEmpoweredForeignAuthority, validFromYear := 2026, validToYear := 2026, targetStateHasRoTreaty := false }
       departure := .departingRomanianDomicileArt59_5_7 (ymd 2026 3 15) (ymd 2026 4 1) 200
     } with
     | .value r =>
         r.isTitleIVTaxpayerArt58 &&
         r.foreignCertificateValidArt59_6 &&
         r.worldwideTaxableOnEvaluatedDay == some false &&
         r.worldwideEndDay == some (ymd 2029 12 31) &&
         r.departureFormArt230_7Required &&
         r.departureFormDueDay == some (ymd 2026 2 13)
     | _ => false) = true ∧
    -- 2. Art. 63(2) & Art. 66: Notary fiduciary remuneration combined with professional income -> 600 lei exact & 600 lei Art. 66 rounded
    (match evalArt61To66TitleIVGeneralRules {
       taxYear := 2026
       deathDayInYear := none
       category := .independentActivitiesArt67
       rateRule := .general10PctArt64_1
       art62Case := .notClaimingArt62
       fiducieCase := .fiduciaryRemunerationArt63_2 true true 500000 100000
       taxableOrFixedAmountBani := 0
     } with
     | .value r =>
         r.fiducieRemunerationCombinedChIIArt63_2 &&
         r.fiducieCombinedIncomeBani == 600000 &&
         r.computedTaxExactBani == some (60000 : Rat) &&
         r.art66RoundedAmountBani == some 60000
     | _ => false) = true ∧
    -- 3. Art. 67(1^1): 8 short-term rooms in 2026 -> independent activity Art. 68^3; 0 rooms -> outsideChapterII
    (match evalArt67And67s1IndependentDefAndSource {
       incomeYear := 2026
       activityKind := .shortTermPersonalDwellingRoomsArt67_1s1 8
       carriedOnInAssociation := false, includesAdjacentActivity := false, usesRealSystemAccounting := false
       activityCarriedOnInRomaniaUnderLaw := true, paymentReceivedFromAbroad := true
     } with
     | .value r =>
         r.isIndependentActivityArt67 && r.isAccommodationArt67_1s1 &&
         r.foreignPayerDoesNotNegateRomanianSourceArt67s1 && r.regimeRoute == .chapterIIAccommodationArt68_3
     | _ => false) = true ∧
    -- 4. Art. 68^2(1)-(5): 4/7 criteria met, non-owner/heir, 10,000 lei gross withheld by CEC -> 1,000 advance, Dec 21 2026 due
    (match evalArt68s2AnrpIndependentAdvance {
       incomeYear := 2026, isInitialOwnerOrHeir := false
       criteria := {
         c1FreedomPlaceModeSchedule := true, c2FreedomMultipleClients := true,
         c3RisksInherentToActivity := true, c4UsesOwnAssets := true,
         c5UsesOwnIntellectualPhysicalCapacity := false, c6MemberOfProfessionalBody := false,
         c7FreedomDirectOrWithStaff := false
       }
       realizedInAssociation := false, usesRealSystemAccounting := true
       payments := [{ paymentDay := ymd 2026 11 10, grossPaymentBani := 1000000, withheldByCecBankOnAnrpData := true }]
       annualRealSystemPitDueBani := 70000
     } with
     | .value r =>
         r.criteriaMetCount == 4 &&
         r.qualifiedAsIndependentActivityArt68s2_1 &&
         r.totalCecAdvanceArt66Bani == some 100000 &&
         r.latestCecRemittanceDueDayArt68s2_4 == some (ymd 2026 12 21) &&
         r.regularizationDeltaPayableOrRefundExactBani == some (-30000 : Rat)
     | _ => false) = true ∧
    -- 5. Art. 70-72^1(2)-(4): Heirs IP paid by non-Art. 72(2) Romanian individual -> D212 self-assessment, 8,500 net, 850 PIT
    (match evalArt70To72s1IntellectualProperty {
       incomeYear := 2026, recipientResidentInRomania := some true, ipRightKind := .copyrightAndRelatedRights
       payerIsRomanianResident := true, paidThroughNonResidentRoPermanentEstablishment := false, isArt72_2WithholdingPayer := false
       mode := .heirsResaleOrPrivateCopyArt72s1_2 100000 50000
       grossIncomeBani := 1000000
     } with
     | .value r =>
         r.isIpIncomeArt70 && r.isRomanianSourceArt71 && !r.routedToArt72SourceWithholding && !r.flat40PctApplied &&
         r.netAnnualIpIncomeExactBani == 850000 && r.annualPitArt66Bani == 85000 &&
         r.mayCompleteIncomeSectionOnlyOfFiscalRegisterArt72s1_3 && r.filingObligationsFollowRealSystemArt72s1_4
     | _ => false) = true := by
  decide +kernel

/-- A treaty certificate changes the scope without cancelling a departure form under Art. 59(4),
    and omitting the Art. 59(2) vital-interests basis on an active treaty resident requests that input. -/
theorem art59_treaty_and_departure :
    let base : Art58_59Facts := {
      evaluatedDay := ymd 2026 6 1
      taxpayerCategory := .residentOtherArt58a_59_1b (ymd 2026 2 1)
      vitalInterestsBasisArt59_2 := some true
      foreignCert := ⟨.foreignTaxAuthority, 2026, 2026, true⟩
      departure := .departingForeignResidentArt59_4 (ymd 2026 6 30) 184
    }
    (match evalArt58And59TaxpayerAndResidenceScope base with
    | .value r => r.taxScope == .treatyGovernsArt59_3 && r.worldwideTaxableOnEvaluatedDay.isNone &&
        r.departureFormDueDay == some (ymd 2026 5 31)
    | _ => false) = true ∧
    evalArt58And59TaxpayerAndResidenceScope { base with vitalInterestsBasisArt59_2 := none } =
      .blocked (.missing [.inputFact "inp_vital_interests_basis_art59_2" []]) ∧
    (match evalArt58And59TaxpayerAndResidenceScope { base with vitalInterestsBasisArt59_2 := some false } with
    | .value r => r.taxScope == .presenceTreatyReviewArt59_2s1 && r.worldwideTaxableOnEvaluatedDay.isNone
    | _ => false) = true ∧
    (match evalArt58And59TaxpayerAndResidenceScope
      { base with foreignCert := ⟨.foreignTaxAuthority, 2026, 2026, false⟩, vitalInterestsBasisArt59_2 := none } with
    | .value r => r.taxScope == .worldwideUntilDateThenNonResident && r.worldwideTaxableOnEvaluatedDay == some true
    | _ => false) = true := by
  decide +kernel

/-- Art. 110 governs gambling. For a monthly salary, round the base first and the tax second. -/
theorem art64_gambling_and_monthly_rounding :
    let salary : Art61_66Facts := {
      taxYear := 2026, deathDayInYear := none, category := .salariesArt76
      rateRule := .general10PctArt64_1, art62Case := .notClaimingArt62
      fiducieCase := .noneNotFiducie, taxableOrFixedAmountBani := 100540 }
    (match evalArt61To66TitleIVGeneralRules salary with
    | .value r => r.computedTaxExactBani == some 10050 && r.art66RoundedAmountBani == some 10000
    | _ => false) = true ∧
    (match evalArt61To66TitleIVGeneralRules { salary with
        category := .prizesAndGamblingArt108, isGamblingArt108 := some true } with
    | .blocked (.outOfScope 110201) => true
    | _ => false) = true := by
  decide +kernel

/-- The residence rule, the CEC Bank advance rule and the general rules of Title IV test the day or
    year first: before 2025, the first year of the stored law text, they are before coverage. -/
theorem title_iv_rules_before_2025_are_before_coverage
    (res : Art58_59Facts) (hres : res.evaluatedDay < ymd 2025 1 1)
    (anrp : Art68s2AnrpFacts) (hanrp : anrp.incomeYear < 2025)
    (gen : Art61_66Facts) (hgen : gen.taxYear < 2025) :
    evalArt58And59TaxpayerAndResidenceScope res = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt68s2AnrpIndependentAdvance anrp = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalArt61To66TitleIVGeneralRules gen = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  exact ⟨by simp [evalArt58And59TaxpayerAndResidenceScope, hres],
    by simp [evalArt68s2AnrpIndependentAdvance, hanrp], by simp [evalArt61To66TitleIVGeneralRules, hgen]⟩

/-!
## 10. Art. 64 & Art. 66 Exact-Rat Title IV Tax Rounding Evaluator and Proofs
-/

/-- Art. 64: 10% Title IV income tax rate. -/
def incomeTaxRate : Rate := { num := 10, den := 100, den_pos := by omega }

/-- Art. 66 specification theorem over integer bani: result is whole lei (multiple of 100 bani),
    and differs from input by at most +49 / -50 bani (strictly half-down at 50 bani). -/
theorem art66_half_down_spec (b : Nat) :
    roundArt66HalfDownBani b % 100 = 0 ∧
    roundArt66HalfDownBani b ≤ b + 49 ∧
    b ≤ roundArt66HalfDownBani b + 50 := by
  unfold roundArt66HalfDownBani
  dsimp only
  split <;> omega

/-- Exact-Rat evaluator for a Titlul IV 10% tax line when Art. 66 scope over computed tax is an open question.
    Clamps fiscal losses (`netTaxableBani ≤ 0`) to `0` and never truncates `Rate.exactBani` before rounding. -/
def evalTitleIVTaxRounded (netTaxableBani : Bani) : Verdict Int :=
  let posBase : Bani := max 0 netTaxableBani
  let taxExactBani : Rat := incomeTaxRate.exactBani posBase
  let vArt66 := roundArt66HalfDownRat taxExactBani
  let vHalfUp := roundHalfUpRat taxExactBani
  (Verdict.ask .roundingScopeArt66 (.value vArt66) (.value vHalfUp)).collapse

/-- The Art. 66 D212 trap vector and exact-Rat regressions (501 bani & 1,234,505 bani). -/
theorem d212_trap_vector_and_exact_rat_checks :
    roundArt66HalfDownRat (incomeTaxRate.exactBani 1234500) = 123400 ∧
    roundHalfUpRat (incomeTaxRate.exactBani 1234500) = 123500 ∧
    evalTitleIVTaxRounded 1234500 = .ask .roundingScopeArt66 (.value 123400) (.value 123500) ∧
    evalTitleIVTaxRounded 1234505 = .value 123500 ∧
    evalTitleIVTaxRounded 501 = .value 100 ∧
    evalTitleIVTaxRounded 1234000 = .value 123400 := by
  decide +kernel

/-- Magnitude symmetry on negative rationals for both exact-Rat rounders, plus fiscal-loss zero-tax clamping. -/
theorem art66_negative_symmetry_and_loss_zero :
    roundArt66HalfDownRat 50 = 0 ∧
    roundArt66HalfDownRat (-50) = 0 ∧
    roundHalfUpRat 50 = 100 ∧
    roundHalfUpRat (-50) = -100 ∧
    evalTitleIVTaxRounded (-1234500) = .value 0 := by
  decide +kernel

end RoFiscal.Articles.Art58_72s1
