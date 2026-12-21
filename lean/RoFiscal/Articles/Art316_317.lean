-- ABOUTME: Implements Fiscal Code Articles 316 and 317 (Titlul VII — Normal and Special VAT Registration, Cancellation, Restoration, Error Correction and Scope).
-- ABOUTME: Covers Art. 316(1)-(20), Art. 317(1)-(11), HG 1/2016 pct. 3/88/90, CPF Arts. 75 & 155(2) and CPC Art. 181 deadlines with universal Lean kernel proofs.

import RoFiscal.Corpus.CF.T08
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge

namespace RoFiscal.Articles.Art316_317

open RoFiscal.Core RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (civilFromDays freeDaysDeadline evalNextWorkingDayVerdict evalPrevWorkingDayVerdict)

/-!
## 1. Source Text Pins (10 Dec 2026 Official Snapshot — All Active Paragraphs of Arts. 316 & 317)
-/

private def art316_317SourcePins : List Cite := [
  { art := 31600, para :=  100, textSha := 0x26a5a7ba9c558bda7a299af9b15acd4b1fbc4acfafd405a05d0453edd53b07d8 }, -- Art. 316(1)
  { art := 31600, para :=  101, textSha := 0x570d3e4ef65bceb21872db93152042782d5106844209f1ad4a2b326e4d564786 }, -- Art. 316(1^1)
  { art := 31600, para :=  200, textSha := 0xcd984c21f501d2b1da38c5fdb306ccaa4f735af73ea1b83ab5ce9047fbfe5951 }, -- Art. 316(2)
  { art := 31600, para :=  201, textSha := 0x23af76651e396bd31ae817af22a7a34f02b5c23b0c909f4cc92d4ad6cc3422c6 }, -- Art. 316(2^1)
  { art := 31600, para :=  202, textSha := 0xd60c3d7de1e9556f208ccaafc5ee7c655d9a36cef5d054b3adc7ed7ddccab078 }, -- Art. 316(2^2)
  { art := 31600, para :=  300, textSha := 0x461f28e08549c0c5cd0ec699f25c175ad76fee555bf1237db2e2eaccb8a45d99 }, -- Art. 316(3)
  { art := 31600, para :=  400, textSha := 0xf22b341ba06e0dcd541cbb08c7c8865214cf143b1ecd0d35cc331ef8bcddfdc0 }, -- Art. 316(4)
  { art := 31600, para :=  500, textSha := 0x9bc7d7aa34a153f85f7f1ae97e9f780b361c02689615b18904561c50b07b6779 }, -- Art. 316(5)
  { art := 31600, para :=  600, textSha := 0x3069c90cfd21c1cfea1826f1ccd6ce9629fd3409150d33da1a4233794f1e8deb }, -- Art. 316(6)
  { art := 31600, para :=  700, textSha := 0xa6cea49ba8aebe3a2797198c91e7cf8dffeba78237f7d37bb5c0f53986a0d9cb }, -- Art. 316(7)
  { art := 31600, para :=  800, textSha := 0xd3712728a9c4bdef53dd0db6cde6958742703182333f1808338297afa3c1ef07 }, -- Art. 316(8)
  { art := 31600, para :=  900, textSha := 0x85c7739c5a8b47708f3173b22010a41054880a680345039fe445e732ebbdc63b }, -- Art. 316(9)
  { art := 31600, para := 1000, textSha := 0xae6f245e21149c062c6b7be219073888f1ef8b4450ffb876ae0cceffb4933c5b }, -- Art. 316(10)
  { art := 31600, para := 1100, textSha := 0xbeedae0c9f21ac33f487a63b96edaaf780a9eab19628c5428255f64005336ed2 }, -- Art. 316(11)
  { art := 31600, para := 1200, textSha := 0x5ad9ebc86063daf54a12d4980e486427d4cf33baeb7614a9c70489e6d0bd3fc7 }, -- Art. 316(12)
  { art := 31600, para := 1300, textSha := 0xf1c5a8fd4b128799b0dca6e39972564d8f52a6441d3700d0106ec7956e7265e9 }, -- Art. 316(13)
  { art := 31600, para := 1400, textSha := 0x4ace72489261487ca1e5f10dafad6ab3dbfd26feeb0bf12fed86f736655c0878 }, -- Art. 316(14)
  { art := 31600, para := 1500, textSha := 0xc7ef43f200e8c27ef4255ba3bc2226c4c488ee6d7f20c1124ff4c2e755196465 }, -- Art. 316(15)
  { art := 31600, para := 1600, textSha := 0x9e57b7ce67757bd90cb3172596fc0f0c910ed8266c2050508d79f81ce1b27291 }, -- Art. 316(16)
  { art := 31600, para := 1700, textSha := 0x6aca126731c09e39afc7fc02381be5e4b2c9cc5d653becf5282786592a10e86d }, -- Art. 316(17)
  { art := 31600, para := 1800, textSha := 0xf79a4e5f87af327f354a0367d8f4ee0414415f4aedc1f8e2c41a0b349108e3a7 }, -- Art. 316(18)
  { art := 31600, para := 2000, textSha := 0x66779443e10dd2a22a70633b06489d30d04f9d98b43ef403f3d932d80fca43fe }, -- Art. 316(20)
  { art := 31700, para :=  100, textSha := 0x24a116fdb0a435ee61e932f500d842dec07373545b95bb8e2bb5116f36b46808 }, -- Art. 317(1)
  { art := 31700, para :=  200, textSha := 0xd618dfbcff66a7ed50d5948932e3218282d0f0f8c725dbdc42d4b8664ad41790 }, -- Art. 317(2)
  { art := 31700, para :=  201, textSha := 0x1ef47ab3a11a4386d055959876badcefde47d9d652028b2aba1a58643494aba4 }, -- Art. 317(2^1)
  { art := 31700, para :=  300, textSha := 0x0b0368bbbb4c2d6d26fef919206716fad15b8f9d3146a925de2dae48020e3863 }, -- Art. 317(3)
  { art := 31700, para :=  400, textSha := 0x3a2a07ae2c64f4e73ba19e0f9811d6a224c1e27774817b44432520f0c61e9624 }, -- Art. 317(4)
  { art := 31700, para :=  500, textSha := 0xc4716c486cd531b9043bb813a19504a3545745e7c350d7b6705065cea0feba89 }, -- Art. 317(5)
  { art := 31700, para :=  600, textSha := 0x8ab0fc5f68d0f7fc7834b623007677d889149459c3a63be56c7d52fe410465a1 }, -- Art. 317(6)
  { art := 31700, para :=  700, textSha := 0xbe8e0919d8f26919b90690a2d0ab9710b6b8034c194ec72b54da9588d5d1f46a }, -- Art. 317(7)
  { art := 31700, para :=  800, textSha := 0xa2dcc1bb8e97df6182418e32dfa0b9b46ea84861beefcaca81de2150f5294f5b }, -- Art. 317(8)
  { art := 31700, para :=  900, textSha := 0xb1083650a19ac47c8ca9b58ff92662e71fa9e65fc6bad2d701cd491f9aa1f4a5 }, -- Art. 317(9)
  { art := 31700, para := 1000, textSha := 0x1b56fde4bd5d9f87c1ce9b05ae33a1026a6794486730b89205ce94b05992f5dd }, -- Art. 317(10)
  { art := 31700, para := 1100, textSha := 0x717efc2a987179b36d8e220ee02253fd608dd580c7f740d7a5faf4fc37d7443d }  -- Art. 317(11)
]

theorem art316_317_source_pins_verified :
    art316_317SourcePins.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T08.tree) = true := by
  decide +kernel

/-!
## 2. Shared Statutory Thresholds & Calendar Helpers
-/

/-- Statutory Romanian SME VAT exemption ceiling (`Art. 310(1)`, 10 Dec 2026 snapshot): 395,000 lei. -/
def roSmallEnterpriseCeilingLei : Rat := 395000

/-- Statutory Romanian intra-Community acquisition (ICA) threshold (`Art. 268(4)(b)` / HG pct. 3(5) & 90(2)): 34,000 lei (10,000 EUR). -/
def icaCeilingLei : Rat := 34000

private def firstOfFollowingMonth316 (d : Day) : Day :=
  let (y, m, _) := civilFromDays d
  if m < 12 then ymd y (m + 1) 1
  else ymd (y + 1) 1 1

/-- Final D300 central ANAF filing deadline (`HG pct. 88(16)` + `CPF Art. 75` + `CPF Art. 155(2)`):
    for December, nominal 25 December pulls BACKWARD to 21 December (or last preceding working day, e.g. 2025-12-19, 2026-12-21);
    for months 1-11, nominal 25th rolls forward to the next working day within `2025-2032`. -/
private def centralD300DueDay (y : Int) (m : Nat) : Verdict Day :=
  if m == 12 then
    evalPrevWorkingDayVerdict (ymd y 12 21)
  else
    evalNextWorkingDayVerdict (ymd y m 25)

/-!
## 3. Article 316 — Normal VAT Registration Obligation, Fixed Establishments, Non-Established,
   Fiscal Representation & Ex Officio Duty (`Art. 316(1), (2), (2^1), (2^2), (3), (4), (5), (6), (7), (8), (9), (10)`)
-/

/-- Registration status under Article 316. -/
inductive Art316RegistrationRequirement where
  | alreadyRegistered
  | notRequired
  | optionalRegistrationAllowed
  | mandatoryBeforeOperations
  | mandatoryByThresholdCrossingDate
  | mandatoryOnElection
deriving DecidableEq, Repr

/-- Exact statutory ground or exclusion under Article 316. -/
inductive Art316StatutoryGround where
  | alreadyRegisteredArt316
  | art316_1_a_1_projectedAboveCeiling
  | art316_1_a_2_projectedBelowCeilingOptNormal
  | art316_1_b_crossedCeilingInYear
  | art316_1_c_actualBelowCeilingOptNormal
  | art316_1_d_optTaxExemptOpsArt292_3
  | art316_2_a_feReceivesEuReverseChargeServices
  | art316_2_b_feSuppliesEuB2bServices
  | art316_2_c_feEconomicActivityInRo
  | art316_2_1_feElectsArt315OssScheme
  | art316_4_mandatoryNonEstablishedOps
  | art316_4_optionalImportsPropertyOrExemptTransport
  | art316_6_nonEstablishedIntraEuOps
  | excludedArt316_2_2_feAppliesArt310_2SmallEnterprise
  | excludedArt316_3_occasionalNewTransportOnly
  | excludedArt316_4_buyerLiableArt307
  | excludedArt316_4_6_appliesArt310_2SmallEnterprise
  | excludedArt316_5_otherMsSpecialScheme
  | belowOrAtSmallEnterpriseCeilingArt310
  | noTriggeringOperation
deriving DecidableEq, Repr

/-- Fiscal representative requirement for non-established taxable persons (`Art. 316(7)`, `HG pct. 88(7)`),
    scoped strictly to cases where Art. 316 registration is required, active, or optionally elected. -/
inductive Art316FiscalRepRule where
  | notApplicableEstablishedInRo
  | notApplicableNoArt316Registration
  | optionalEuDirectOrFiscalRep
  | mandatoryFiscalRepNonEu
  | optionalEuDirectOrFiscalRepIfOptionExercised
  | mandatoryFiscalRepNonEuIfOptionExercised
deriving DecidableEq, Repr

/-- Establishment profile and operation triggers for Article 316 registration assessment. -/
inductive Art316TaxpayerProfile where
  /-- `Art. 316(1)` & `(3)` & `(8)-(10)`: business seat in Romania. -/
  | domesticSeatRo
      (alreadyRegisteredArt316 : Bool)
      (occasionalNewTransportOnly : Bool)
      (performsQualifyingRoOps : Bool)
      (isStartingActivity : Bool)
      (turnoverLei : Rat)
      (optsForNormalRegime : Bool)
      (performsExemptOpsAndOptsTaxationArt292_3 : Bool)
      (isLaw31Company : Option Bool)
      (alreadyRequestedRegistration : Bool)
      (existingRegistrationUnderArt316_1 : Option Bool := none)
  /-- `Art. 316(2), (2^1), (2^2)`: seat abroad, fixed establishment in Romania (`Art. 266(2)(b)`). -/
  | foreignWithRoFixedEstablishment
      (alreadyRegisteredArt316 : Bool)
      (appliesArt310_2SmallEnterpriseExemption : Bool)
      (businessSeatOutsideEu : Option Bool := none)
      (receivesReverseChargeServicesFromOtherMsArt307_2 : Bool)
      (suppliesB2bServicesArt278_2ToOtherMsTaxable : Bool)
      (performsFeGoodsSupplyTaxableOrExemptWithDeduction : Bool)
      (performsFeOtherServicesTaxableOrExemptWithDeduction : Bool)
      (performsFeExemptOpsAndOptsTaxationArt292_3 : Bool)
      (performsFeTaxableIca : Bool)
      (optsForArt315OssScheme : Bool)
      (alreadyRequestedRegistration : Bool)
  /-- `Art. 316(4), (5), (6), (7)` & `HG pct. 88(6)`: neither business seat nor fixed establishment in Romania. -/
  | nonEstablishedNoRoFe
      (establishedInEuMemberState : Bool)
      (alreadyRegisteredArt316 : Bool)
      (appliesArt310_2SmallEnterpriseExemption : Bool)
      (registeredOtherMsSpecialSchemeArt314_315_315_2 : Bool)
      (allRoOpsCoveredByOtherMsSpecialScheme : Bool)
      (performsOtherNonOptionalRoOpsWithDeductionRight : Bool)
      (performsExemptTransportOrAncillaryArt294_295_296 : Bool)
      (buyerLiableForTaxArt307_2_to_6 : Bool)
      (performsRoImports : Bool)
      (performsRoRealEstateArt292_2_e_OptTax : Bool)
      (performsRoRealEstateArt292_2_f_TaxableOrOpt : Bool)
      (intendsTaxableIcaLiableArt308 : Bool)
      (intendsExemptIcSupplyOfGoods : Bool)
      (intendsIntraEuDistanceSalesFromRoOptArt315 : Bool)
      (alreadyRequestedRegistration : Bool)
deriving DecidableEq, Repr

/-- Certified Article 316 registration obligation result. -/
structure Art316RegistrationResult where
  requirement : Art316RegistrationRequirement
  statutoryGround : Art316StatutoryGround
  fiscalRepresentativeRule : Art316FiscalRepRule
  anafRegistrationDutyArt316_8 : Bool
  exOfficioRegistrationDutyArt316_10 : Bool
  postRegistrationRiskAnalysisArt316_9 : Option Bool
deriving DecidableEq, Repr

/-- Evaluate normal VAT registration obligations under `Art. 316(1)-(10)`, `Art. 315(1)-(2)` & `HG pct. 88(6)-(7)`:
    - Prioritizes compulsory threshold-crossing registration (`(1)(a)(1)` / `(1)(b)`) and ex officio duty (`(10)`) ahead of optional `(1)(d)` property election (`dplusproperty`).
    - Surfaces `Art. 316(9)` post-registration risk analysis for Law 31/1990 companies after actual Art. 316(1) registration (`drisk`).
    - Reconciles `Art. 310^2` other-EU-seat prerequisite against `Art. 315(1)-(2)` non-EU-seat prerequisite for Romania as OSS identification state (`fe8-True`) and rejects non-EU `Art. 310^2` claims (`usSmeIca`).
    - Separates ordinary mandatory `Art. 316(4)` operations from optional `HG pct. 88(6)` imports/exempt transport/real estate operations (`property`), and scopes `Art. 316(7)` fiscal representation strictly to active, mandatory, or optionally elected registrations (`usReverse`, `empty`). -/
def evalArt316RegistrationObligation (profile : Art316TaxpayerProfile) : Verdict Art316RegistrationResult :=
  match profile with
  | .domesticSeatRo alreadyReg occasionalOnly qualifyingOps starting turnover optNormal opt292_3 law31Opt requested existingReg316_1Opt =>
      if turnover < 0 || (!alreadyReg && existingReg316_1Opt == some true) then
        .blocked (.conflict 31601 31601)
      else if alreadyReg then
        -- Art. 316(9): post-registration risk analysis applies to Law 31/1990 companies registered under Art. 316(1).
        -- Only certify `some true` when BOTH Law 31 status AND Art. 316(1) registration basis are established.
        let risk9Opt : Option Bool :=
          match law31Opt, existingReg316_1Opt with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
        .value ⟨.alreadyRegistered, .alreadyRegisteredArt316, .notApplicableEstablishedInRo, false, false, risk9Opt⟩
      else if occasionalOnly then
        .value ⟨.notRequired, .excludedArt316_3_occasionalNewTransportOnly, .notApplicableEstablishedInRo, false, false, some false⟩
      else if qualifyingOps && turnover > roSmallEnterpriseCeilingLei then
        -- Compulsory threshold-crossing registration (1)(a)(1)/(1)(b) takes priority over optional (1)(d) election!
        if starting then
          .value ⟨.mandatoryBeforeOperations, .art316_1_a_1_projectedAboveCeiling, .notApplicableEstablishedInRo,
            requested, false, law31Opt⟩
        else
          .value ⟨.mandatoryByThresholdCrossingDate, .art316_1_b_crossedCeilingInYear, .notApplicableEstablishedInRo,
            requested, !requested, law31Opt⟩
      else if opt292_3 then
        .value ⟨.mandatoryOnElection, .art316_1_d_optTaxExemptOpsArt292_3, .notApplicableEstablishedInRo,
          requested, false, law31Opt⟩
      else if !qualifyingOps then
        .value ⟨.notRequired, .noTriggeringOperation, .notApplicableEstablishedInRo, false, false, some false⟩
      else if turnover < roSmallEnterpriseCeilingLei then
        if optNormal then
          if starting then
            .value ⟨.mandatoryBeforeOperations, .art316_1_a_2_projectedBelowCeilingOptNormal, .notApplicableEstablishedInRo,
              requested, false, law31Opt⟩
          else
            .value ⟨.mandatoryOnElection, .art316_1_c_actualBelowCeilingOptNormal, .notApplicableEstablishedInRo,
              requested, false, law31Opt⟩
        else
          .value ⟨.notRequired, .belowOrAtSmallEnterpriseCeilingArt310, .notApplicableEstablishedInRo, false, false, some false⟩
      else
        -- turnover == 395,000 lei exactly
        if optNormal then
          -- Statutory tension: Art. 316(1)(a)(2)/(c) require strictly "< 395,000" ("inferioara plafonului"),
          -- while Art. 310(1)+(3) allow normal-regime election at "<= 395,000" ("nu depaseste plafonul").
          .blocked (.disputed 31601)
        else
          .value ⟨.notRequired, .belowOrAtSmallEnterpriseCeilingArt310, .notApplicableEstablishedInRo, false, false, some false⟩
  | .foreignWithRoFixedEstablishment alreadyReg sme310_2 seatOutEuOpt recSvc supSvc feGoods feOtherSvc feOpt292 feIca opt315 requested =>
      -- Reconcile Art. 310^2 (requires business seat in another EU MS) with Art. 315(1)(b)-(2)
      -- (RO fixed establishment can elect Romania as OSS Member State of identification ONLY if seat is outside the EU),
      -- and with Art. 310^2(7) / Art. 316(11)(i) (active normal Art. 316 registration cannot coexist with effective Art. 310^2 exemption).
      if sme310_2 && (opt315 || seatOutEuOpt == some true) then
        .blocked (.conflict 316021 316022)
      else if alreadyReg && sme310_2 then
        .blocked (.conflict 316119 316119)
      else if alreadyReg then
        .value ⟨.alreadyRegistered, .alreadyRegisteredArt316, .notApplicableEstablishedInRo, false, false, some false⟩
      else if sme310_2 then
        -- Art. 316(2^2): Art. 316(2) does not apply to a taxable person applying Art. 310^2 in Romania.
        .value ⟨.notRequired, .excludedArt316_2_2_feAppliesArt310_2SmallEnterprise, .notApplicableEstablishedInRo,
          false, false, some false⟩
      else if recSvc then
        .value ⟨.mandatoryBeforeOperations, .art316_2_a_feReceivesEuReverseChargeServices, .notApplicableEstablishedInRo,
          requested, !requested, some false⟩
      else if supSvc then
        .value ⟨.mandatoryBeforeOperations, .art316_2_b_feSuppliesEuB2bServices, .notApplicableEstablishedInRo,
          requested, !requested, some false⟩
      else if feGoods || feOtherSvc || feOpt292 || feIca then
        .value ⟨.mandatoryBeforeOperations, .art316_2_c_feEconomicActivityInRo, .notApplicableEstablishedInRo,
          requested, !requested, some false⟩
      else if opt315 then
        match seatOutEuOpt with
        | none => .blocked (.missing [.inputFact "profile_foreign_with_ro_fixed_establishment_business_seat_outside_eu" []])
        | some false => .blocked (.conflict 316021 316022)
        | some true =>
            -- Art. 316(8) lists strictly compulsory (1), (2), (4) and (6); Art. 316(2^1) OSS request is NOT an Art. 316(8) duty.
            .value ⟨.mandatoryOnElection, .art316_2_1_feElectsArt315OssScheme, .notApplicableEstablishedInRo,
              false, false, some false⟩
      else
        .value ⟨.notRequired, .noTriggeringOperation, .notApplicableEstablishedInRo, false, false, some false⟩
  | .nonEstablishedNoRoFe euEst alreadyReg sme310_2 otherMsScheme allCoveredByOtherMs otherMandatoryRoOps
      exemptTransp buyerLiable imports realEstE realEstF intendsIca intendsIcSup intendsDist315 requested =>
      if !euEst && sme310_2 then
        -- Art. 310^2(1) requires establishment in another EU Member State.
        .blocked (.conflict 31604 31604)
      else if alreadyReg && sme310_2 then
        -- Art. 310^2(7) & Art. 316(11)(i): effective Art. 310^2 exemption cancels normal Art. 316 registration.
        .blocked (.conflict 316119 316119)
      else
        let hasArt316_6Trigger := intendsIca || intendsIcSup || intendsDist315
        let coveredByArt316_5 := otherMsScheme && allCoveredByOtherMs
        let hasOptionalArt316_4 :=
          imports || realEstE || realEstF || exemptTransp
        let (req, ground, duty8, duty10) :
            Art316RegistrationRequirement × Art316StatutoryGround × Bool × Bool :=
          if alreadyReg then
            (.alreadyRegistered, .alreadyRegisteredArt316, false, false)
          else if !sme310_2 && hasArt316_6Trigger then
            (.mandatoryBeforeOperations, .art316_6_nonEstablishedIntraEuOps, requested, !requested)
          else if otherMandatoryRoOps && !buyerLiable && !sme310_2 && !coveredByArt316_5 then
            (.mandatoryBeforeOperations, .art316_4_mandatoryNonEstablishedOps, requested, !requested)
          else if hasOptionalArt316_4 then
            -- Art. 316(8) applies strictly to compulsory registrations; optional HG pct. 88(6) requests do NOT trigger Art. 316(8).
            (.optionalRegistrationAllowed, .art316_4_optionalImportsPropertyOrExemptTransport, false, false)
          else if coveredByArt316_5 then
            (.notRequired, .excludedArt316_5_otherMsSpecialScheme, false, false)
          else if sme310_2 && (hasArt316_6Trigger || otherMandatoryRoOps) then
            (.notRequired, .excludedArt316_4_6_appliesArt310_2SmallEnterprise, false, false)
          else if otherMandatoryRoOps && buyerLiable then
            (.notRequired, .excludedArt316_4_buyerLiableArt307, false, false)
          else
            (.notRequired, .noTriggeringOperation, false, false)
        let repRule : Art316FiscalRepRule :=
          match req with
          | .notRequired => .notApplicableNoArt316Registration
          | .optionalRegistrationAllowed =>
              if euEst then .optionalEuDirectOrFiscalRepIfOptionExercised else .mandatoryFiscalRepNonEuIfOptionExercised
          | .alreadyRegistered | .mandatoryBeforeOperations | .mandatoryByThresholdCrossingDate | .mandatoryOnElection =>
              if euEst then .optionalEuDirectOrFiscalRep else .mandatoryFiscalRepNonEu
        .value ⟨req, ground, repRule, duty8, duty10, some false⟩

/-!
## 4. Article 316 — Cancellation, Restoration, Art. 316(14) Bar & Public Registers
   (`Art. 316(11), (12), (14), (15)`, `Art. 11(6)-(9)`, `CPF Art. 75`, `CPC Art. 181`, `HG pct. 88(17)-(22)`)
-/

/-- Reporting period for `Art. 316(11)(d)-(e)`. -/
inductive Art316ReportingPeriod where
  | monthly
  | quarterly
  | halfYearly
  | annual
deriving DecidableEq, Repr

/-- Entity structure for `Art. 316(11)(c)` fiscal record checks (`HG pct. 88(18)` `≥ 50%` majority threshold). -/
inductive Art316CompanyForm where
  | law31ShareCompanySaOrSca
  | law31OtherCompanySrlEtc
  | nonLaw31Entity
deriving DecidableEq, Repr

/-- Applicable `Art. 11(6)-(9)` regime scope for a cancelled VAT registration (incorporating establishment and `HG pct. 88(22)` court suspension). -/
inductive Art316Art11RegimeScope where
  | notApplicableOutsideArt11_6_9
  | suspendedByCourtOrderHg88_22
  | art11_6_7InactivityRegimeRoEstablished
  | art11_8_9CancelledVatRegimeRoEstablished
deriving DecidableEq, Repr

/-- Cancellation or restoration scenario under `Art. 316(11), (12), (14), (15)`. -/
inductive Art316LifecycleScenario where
  /-- `Art. 316(11)(a)`: declared inactive under the Fiscal Procedure Code. -/
  | cancelInactiveArt316_11_a
      (inactivityDeclarationDay : Day)
      (decisionCommunicationDay : Option Day)
      (actualRegisterEntryDay : Option Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(11)(c)` + `HG pct. 88(18)`: offences in fiscal record of entity, directors, or qualifying associates. -/
  | cancelFiscalRecordArt316_11_c
      (companyForm : Art316CompanyForm)
      (entityOrDirectorHasOffence : Bool)
      (anyAssociateHasOffence : Bool)
      (offendingAssociateSharePct : Option Rat)
      (decisionCommunicationDay : Day)
      (actualRegisterEntryDay : Option Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(11)(d)`: 6 consecutive missed monthly or 2 consecutive missed quarterly D300 returns,
      subject to express `Art. 316(11)(a)` inactivity precedence. -/
  | cancelNonFilingArt316_11_d
      (declaredInactiveArt316_11_a : Option Bool)
      (inactivityDeclarationDayIfInactive : Option Day)
      (period : Art316ReportingPeriod)
      (consecutiveMissedReturns : Nat)
      (thresholdReturnDueDay : Day)
      (decisionCommunicationDay : Option Day)
      (actualRegisterEntryDay : Option Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(11)(e)`: 6 consecutive monthly or 2 consecutive quarterly empty D300 returns. -/
  | cancelEmptyReturnsArt316_11_e
      (period : Art316ReportingPeriod)
      (consecutiveEmptyReturns : Nat)
      (thresholdReturnDueDay : Day)
      (decisionCommunicationDay : Option Day)
      (actualRegisterEntryDay : Option Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(11)(f)` + `HG pct. 88(17)`: taxpayer was neither obliged nor entitled to register under Art. 316 (outside Art. 316(14) & Art. 11(6)-(9)). -/
  | cancelNotEntitledArt316_11_f
      (notObligedAndNotEntitled : Bool)
      (decisionCommunicationDay : Day)
      (actualRegisterEntryDay : Option Day)
  /-- `Art. 316(11)(g)`: supplied deregistration effective day for voluntary exit to Art. 310 SME or Art. 315^1 farmer scheme (outside Art. 316(14)). -/
  | cancelVoluntaryExitSmallEnterpriseOrFarmerArt316_11_g
      (suppliedDecisionOrEffectiveDay : Day)
  /-- `Art. 316(11)(h)` + `HG pct. 88(21)`: high fiscal risk Law 31/1990 company registered with Trade Registry. -/
  | cancelHighFiscalRiskArt316_11_h
      (isLaw31CompanyRegisteredWithTradeRegistry : Bool)
      (highFiscalRiskAssessedUnderAnnex6 : Option Bool)
      (decisionCommunicationDay : Day)
      (actualRegisterEntryDay : Option Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(11)(i)`: supplied cancellation effective day under Art. 310^2(7) (outside Art. 316(14); substantive Art. 310^2 eligibility evaluated separately). -/
  | cancelCrossBorderSmallEnterpriseArt316_11_i
      (suppliedEffectiveCancellationDay : Day)
  /-- `Art. 316(12)(a)`: restoration after inactivity under (11)(a). -/
  | restoreAfterInactivityArt316_12_a
      (inactivityCeased : Option Bool)
      (restorationDecisionCommunicationDay : Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(12)(b)` + `HG pct. 88(18)`: restoration after fiscal record cancellation under (11)(c);
      Law 31/1990 `< 50%` exception applies ONLY when no uncleared entity/director offence remains and all remaining offending associates hold `< 50%`. -/
  | restoreAfterFiscalRecordArt316_12_b
      (fiscalRecordCleared : Bool)
      (isLaw31Company : Bool)
      (remainingOffenceConfinedToAssociatesOnly : Option Bool := none)
      (offendingAssociateSharePctAtRequest : Option Rat)
      (restorationDecisionCommunicationDay : Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(12)(c)`: restoration after non-filing under (11)(d). -/
  | restoreAfterNonFilingArt316_12_c
      (allUnfiledReturnsSubmitted : Bool)
      (reasonedCommitmentRequestFiled : Bool)
      (restorationDecisionCommunicationDay : Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(12)(d)`: restoration after empty returns under (11)(e). -/
  | restoreAfterEmptyReturnsArt316_12_d
      (swornEconomicActivityDeclarationFiled : Bool)
      (restorationDecisionCommunicationDay : Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
  /-- `Art. 316(12)(e)`: restoration after high fiscal risk under (11)(h). -/
  | restoreAfterHighRiskArt316_12_e
      (highFiscalRiskCeasedUnderAnnex5_6 : Option Bool)
      (restorationDecisionCommunicationDay : Day)
      (supplierEstablishedInRo : Bool := true)
      (courtSuspendedCancellationHg88_22 : Bool := false)
deriving DecidableEq, Repr

/-- Certified Article 316(11), (12), (14), (15) lifecycle result. -/
structure Art316LifecycleResult where
  cancellationTriggered : Bool
  inactivityPrecedenceApplied : Bool
  cancellationEffectiveDay : Option Day
  restorationEligible : Option Bool
  restorationEffectiveDay : Option Day
  originalVatCodePreserved : Bool
  art316_14BarOnArt310SmallEnterpriseApplies : Bool
  mustApplyArt11_6_8WhileCancelled : Bool
  art11RegimeScope : Art316Art11RegimeScope
  maxCancelledRegisterEntryDay : Option Day
  registerEntryWithin3FreeDays : Option Bool
  supplierArt11_6_8EffectiveDay : Option Day
  beneficiaryArt11_7_9EffectiveDay : Option Day
deriving DecidableEq, Repr

private def buildCancelResult316
    (cancelDay : Day) (minEventDayOpt : Option Day)
    (commOpt regEntryOpt : Option Day)
    (inactPrec : Bool) (isInactivityGround : Bool) (subjectToArt316_14 : Bool)
    (estRo : Bool) (courtSuspended : Bool) : Verdict Art316LifecycleResult :=
  -- Reject impossible histories: communication or register entry before the triggering event/due date, or entry before communication.
  let minConflict : Bool :=
    match minEventDayOpt with
    | none => false
    | some minDay =>
        (commOpt.any (fun c => decide (c < minDay))) ||
        (regEntryOpt.any (fun e => decide (e < minDay)))
  if minConflict then
    .blocked (.conflict 316114 316114)
  else
    let entryBeforeComm : Bool :=
      match commOpt, regEntryOpt with
      | some c, some e => decide (e < c)
      | _, _ => false
    if entryBeforeComm then
      .blocked (.conflict 31615 31615)
    else
      let maxEntryV : Verdict (Option Day) :=
        match commOpt with
        | none => .value none
        | some commDay =>
            -- Art. 316(15) + CPF Art. 75 + CPC Art. 181: 3 free days rolled forward past weekends/holidays!
            Core.Verdict.bind (freeDaysDeadline commDay 3) fun d => .value (some d)
      Core.Verdict.bind maxEntryV fun maxEntryOpt =>
        let withinOpt : Option Bool :=
          match maxEntryOpt, regEntryOpt with
          | some mDay, some eDay => some (decide (eDay ≤ mDay))
          | _, _ => none
        let art11Scope : Art316Art11RegimeScope :=
          if !subjectToArt316_14 || !estRo then .notApplicableOutsideArt11_6_9
          else if courtSuspended then .suspendedByCourtOrderHg88_22
          else if isInactivityGround then .art11_6_7InactivityRegimeRoEstablished
          else .art11_8_9CancelledVatRegimeRoEstablished
        let art11Active :=
          art11Scope == .art11_6_7InactivityRegimeRoEstablished ||
          art11Scope == .art11_8_9CancelledVatRegimeRoEstablished
        let supArt11Day : Option Day := if art11Active then some cancelDay else none
        let buyArt11Day : Option Day :=
          if art11Active then regEntryOpt.map (fun e => e + 1) else none
        let bar310 := subjectToArt316_14 && !courtSuspended
        .value ⟨true, inactPrec, some cancelDay, none, none, false,
          bar310, art11Active, art11Scope,
          maxEntryOpt, withinOpt, supArt11Day, buyArt11Day⟩

private def noCancelResult316 : Art316LifecycleResult :=
  ⟨false, false, none, none, none, false, false, false, .notApplicableOutsideArt11_6_9, none, none, none, none⟩

private def buildRestoreResult316
    (eligible : Bool) (commDay : Day) (isInactivity : Bool)
    (estRo : Bool) (courtSuspended : Bool) : Art316LifecycleResult :=
  let art11Scope : Art316Art11RegimeScope :=
    if !estRo then .notApplicableOutsideArt11_6_9
    else if courtSuspended then .suspendedByCourtOrderHg88_22
    else if isInactivity then .art11_6_7InactivityRegimeRoEstablished
    else .art11_8_9CancelledVatRegimeRoEstablished
  let art11Active :=
    art11Scope == .art11_6_7InactivityRegimeRoEstablished ||
    art11Scope == .art11_8_9CancelledVatRegimeRoEstablished
  let bar310 := !courtSuspended
  ⟨false, false, none, some eligible, if eligible then some commDay else none, eligible,
    bar310, art11Active, art11Scope, none, none, none, none⟩

/-- Evaluate `Art. 316(11), (12), (14), (15)`, `Art. 11(6)-(9)` and `HG pct. 88(17)-(22)`:
    - Computes the 3-free-day Cancelled VAT Register deadline via `freeDaysDeadline` (`CPF Art. 75` + `CPC Art. 181`), keeping buyer effect at actual entry + 1.
    - Rejects impossible chronologies (e.g. communication/entry before the 6th missed return due day `nonfuture`).
    - Excludes `(11)(f)`, `(11)(g)`, and `(11)(i)` from `Art. 316(14)` and `Art. 11(6)-(9)`, and reports `art316_14BarOnArt310SmallEnterpriseApplies` without granting domestic Art. 310 to foreign Art. 310^2 entrants (`toEX`).
    - Scopes `Art. 11(6)-(9)` to Romanian-established suppliers and respects `HG pct. 88(22)` court suspension.
    - Confines `(12)(b)` `< 50%` Law 31/1990 restoration strictly to associate-only remaining causes, and splits inactivity status (`316111`) from inactivity date (`316112`) for `missNone`. -/
def evalArt316CancellationAndRestoration (scenario : Art316LifecycleScenario) : Verdict Art316LifecycleResult :=
  match scenario with
  | .cancelInactiveArt316_11_a inactDay commOpt entryOpt estRo courtSusp =>
      buildCancelResult316 inactDay (some inactDay) commOpt entryOpt false true true estRo courtSusp
  | .cancelFiscalRecordArt316_11_c form entDir anyAssoc sharePctOpt commDay entryOpt estRo courtSusp =>
      if entDir then
        buildCancelResult316 commDay none (some commDay) entryOpt false false true estRo courtSusp
      else
        match form with
        | .law31ShareCompanySaOrSca => .value noCancelResult316
        | .nonLaw31Entity =>
            if anyAssoc then buildCancelResult316 commDay none (some commDay) entryOpt false false true estRo courtSusp
            else .value noCancelResult316
        | .law31OtherCompanySrlEtc =>
            if !anyAssoc then .value noCancelResult316
            else
              match sharePctOpt with
              | none => .blocked (.missing [.inputFact "scenario_cancel_fiscal_record_art316_11_c_offending_associate_share_pct" []])
              | some pct =>
                  if pct < 0 || pct > 100 then .blocked (.conflict 316113 316113)
                  else if pct ≥ 50 then buildCancelResult316 commDay none (some commDay) entryOpt false false true estRo courtSusp
                  else .value noCancelResult316
  | .cancelNonFilingArt316_11_d inactiveOpt inactDayOpt period missed dueDay commOpt entryOpt estRo courtSusp =>
      match inactiveOpt with
      | none => .blocked (.missing [.inputFact "scenario_cancel_non_filing_art316_11_d_declared_inactive_art316_11_a" []])  -- Ask inactivity status FIRST before date (missNone)
      | some true =>
          match inactDayOpt with
          | none => .blocked (.missing [.inputFact "scenario_cancel_non_filing_art316_11_d_inactivity_declaration_day_if_inactive_date" []])
          | some inactDay => buildCancelResult316 inactDay (some inactDay) commOpt entryOpt true true true estRo courtSusp
      | some false =>
          let triggered :=
            (period == .monthly && decide (missed ≥ 6)) ||
            (period == .quarterly && decide (missed ≥ 2))
          if triggered then
            buildCancelResult316 (firstOfFollowingMonth316 dueDay) (some dueDay) commOpt entryOpt false false true estRo courtSusp
          else
            .value noCancelResult316
  | .cancelEmptyReturnsArt316_11_e period emptyCount dueDay commOpt entryOpt estRo courtSusp =>
      let triggered :=
        (period == .monthly && decide (emptyCount ≥ 6)) ||
        (period == .quarterly && decide (emptyCount ≥ 2))
      if triggered then
        buildCancelResult316 (firstOfFollowingMonth316 dueDay) (some dueDay) commOpt entryOpt false false true estRo courtSusp
      else
        .value noCancelResult316
  | .cancelNotEntitledArt316_11_f notEntitled commDay entryOpt =>
      if notEntitled then
        -- Art. 316(11)(f) is OUTSIDE Art. 316(14) and Art. 11(6)-(9): no Art. 11 supplier/buyer dates!
        buildCancelResult316 commDay none (some commDay) entryOpt false false false true false
      else
        .value noCancelResult316
  | .cancelVoluntaryExitSmallEnterpriseOrFarmerArt316_11_g effDay =>
      .value ⟨true, false, some effDay, none, none, false, false, false, .notApplicableOutsideArt11_6_9, none, none, none, none⟩
  | .cancelHighFiscalRiskArt316_11_h isLaw31 riskOpt commDay entryOpt estRo courtSusp =>
      -- Art. 316(11)(h) applies strictly to Law 31/1990 companies with business seat in Romania registered with ONRC.
      if isLaw31 && !estRo then .blocked (.conflict 316118 316118)
      else if !isLaw31 then .value noCancelResult316
      else
        match riskOpt with
        | none => .blocked (.missing [.inputFact "scenario_cancel_high_fiscal_risk_art316_11_h_high_fiscal_risk_assessed_under_annex6" []])
        | some true => buildCancelResult316 commDay none (some commDay) entryOpt false false true estRo courtSusp
        | some false => .value noCancelResult316
  | .cancelCrossBorderSmallEnterpriseArt316_11_i effDay =>
      .value ⟨true, false, some effDay, none, none, false, false, false, .notApplicableOutsideArt11_6_9, none, none, none, none⟩
  | .restoreAfterInactivityArt316_12_a ceasedOpt commDay estRo courtSusp =>
      match ceasedOpt with
      | none => .blocked (.missing [.inputFact "scenario_restore_after_inactivity_art316_12_a_inactivity_ceased" []])
      | some true => .value (buildRestoreResult316 true commDay true estRo courtSusp)
      | some false => .value (buildRestoreResult316 false commDay true estRo courtSusp)
  | .restoreAfterFiscalRecordArt316_12_b cleared isLaw31 assocOnlyOpt sharePctOpt commDay estRo courtSusp =>
      if isLaw31 && !estRo then
        .blocked (.conflict 316118 316118)
      else if cleared then
        .value (buildRestoreResult316 true commDay false estRo courtSusp)
      else if !isLaw31 then
        .value (buildRestoreResult316 false commDay false estRo courtSusp)
      else
        match assocOnlyOpt with
        | none => .blocked (.missing [.inputFact "scenario_restore_after_fiscal_record_art316_12_b_remaining_offence_confined_to_associates_only" []])
        | some false => .value (buildRestoreResult316 false commDay false estRo courtSusp)
        | some true =>
            match sharePctOpt with
            | none => .blocked (.missing [.inputFact "scenario_restore_after_fiscal_record_art316_12_b_offending_associate_share_pct_at_request_pct" []])
            | some pct =>
                if pct < 0 || pct > 100 then .blocked (.conflict 316122 316122)
                else if pct < 50 then .value (buildRestoreResult316 true commDay false estRo courtSusp)
                else .value (buildRestoreResult316 false commDay false estRo courtSusp)
  | .restoreAfterNonFilingArt316_12_c submitted committed commDay estRo courtSusp =>
      .value (buildRestoreResult316 (submitted && committed) commDay false estRo courtSusp)
  | .restoreAfterEmptyReturnsArt316_12_d swornDecl commDay estRo courtSusp =>
      .value (buildRestoreResult316 swornDecl commDay false estRo courtSusp)
  | .restoreAfterHighRiskArt316_12_e riskCeasedOpt commDay estRo courtSusp =>
      if !estRo then .blocked (.conflict 316118 316118)
      else
        match riskCeasedOpt with
        | none => .blocked (.missing [.inputFact "scenario_restore_after_high_risk_art316_12_e_high_fiscal_risk_ceased_under_annex5_6" []])
        | some b => .value (buildRestoreResult316 b commDay false estRo courtSusp)

/-!
## 5. Article 316 — Error Corrections (`Art. 316(16)` & `Art. 316(17)`)
-/

/-- Error-correction scenario under `Art. 316(16)` or `Art. 316(17)`. -/
inductive Art316ErrorCorrectionScenario where
  /-- `Art. 316(16)`: erroneous VAT registration cancelled from correction-decision date;
      when generated by the tax authority, separates the statutory permission to apply Art. 310 SME from taxpayer exercise. -/
  | erroneousRegistrationArt316_16
      (errorGeneratedByTaxAuthority : Bool)
      (taxpayerElectsArt310SmallEnterpriseForInterim : Option Bool := none)
      (originalRegistrationDay : Day)
      (correctionDecisionDay : Day)
  /-- `Art. 316(17)`: erroneous ex officio VAT cancellation reversed with continuous status. -/
  | erroneousExOfficioCancellationArt316_17
      (originalRegistrationDay : Day)
      (erroneousCancellationDay : Day)
      (restorationDecisionDay : Day)
deriving DecidableEq, Repr

/-- Certified result for `Art. 316(16)` and `Art. 316(17)` error corrections. -/
structure Art316ErrorCorrectionResult where
  registrationCancelledFromDay : Option Day
  continuousVatRegistrationPreserved : Bool
  preservedOriginalRegistrationDay : Option Day
  interimActsAsVatRegistered : Option Bool
  interimMayElectArt310SmallEnterpriseExemption : Bool
  beneficiaryDeductionSubjectToArt297_301Limits : Bool
deriving DecidableEq, Repr

/-- Evaluate erroneous VAT registration (`Art. 316(16)`) or erroneous ex officio cancellation (`Art. 316(17)`). -/
def evalArt316ErrorCorrection (scenario : Art316ErrorCorrectionScenario) : Verdict Art316ErrorCorrectionResult :=
  match scenario with
  | .erroneousRegistrationArt316_16 authError electSmeOpt regDay corrDay =>
      if corrDay < regDay then
        .blocked (.conflict 31616 31617)
      else if !authError then
        .value ⟨some corrDay, false, none, some true, false, true⟩
      else
        -- Authority error grants PERMISSION to apply Art. 310 SME; interim conduct depends on taxpayer election!
        let interimVatRegOpt : Option Bool :=
          match electSmeOpt with
          | none => none
          | some true => some false
          | some false => some true
        .value ⟨some corrDay, false, none, interimVatRegOpt, true, true⟩
  | .erroneousExOfficioCancellationArt316_17 regDay cancelDay restoreDay =>
      if cancelDay < regDay || restoreDay < cancelDay then
        .blocked (.conflict 31616 31617)
      else
        .value ⟨none, true, some regDay, some true, false, true⟩

/-!
## 6. Article 316 — 15-Day Written Change & Cessation Notices (`Art. 316(18)` & `Art. 316(20)`, `HG pct. 88(10)-(16)`, `CPF Art. 155(2)`)
-/

/-- Written-notice event under `Art. 316(18)` or `Art. 316(20)`. -/
inductive Art316NoticeEvent where
  /-- `Art. 316(18)`: change in registration data or registration certificate within 15 free days. -/
  | registrationDataOrCertificateChangeArt316_18
      (eventDay : Day)
  /-- `Art. 316(20)` + `HG pct. 88(10)-(11), (16)`: switch to exclusively non-deductible operations. -/
  | exclusivelyNonDeductibleOpsArt316_20
      (monthYear : Int)
      (month : Nat)
      (deregistrationRequestDay : Option Day)
  /-- `Art. 316(20)` + `HG pct. 88(12), (15)-(16)`: cessation of economic activity.
      For Romanian-established taxpayers, `cessationDocumentDay` starts the 15-day notice clock while
      `actualCessationDay` governs deregistration effectiveness and the final D300 month. -/
  | cessationOfEconomicActivityArt316_20
      (cessationDocumentDay : Day)
      (establishedInRomania : Bool)
      (actualCessationDay : Option Day := none)
      (cessationDeclarationDay : Option Day := none)
deriving DecidableEq, Repr

/-- Certified 15-day notice deadline and deregistration timing under `Art. 316(18)` & `(20)`. -/
structure Art316NoticeResult where
  writtenNoticeRequired : Bool
  triggerBaseDay : Day
  statutory15DayUnrolledDay : Day
  effective15DayNoticeDeadlineDay : Day
  deregistrationEffectiveDay : Option Day
  finalD300ReturnDueDay : Option Day
  finalD300PrecedesDeregistrationDayAnomaly : Bool
deriving DecidableEq, Repr

/-- Evaluate 15-free-day written notification deadlines (rolled via `CPF Art. 75` within `2025-2032`),
    `HG pct. 88(10)-(16)` deregistration dates (separating documentary vs actual cessation date),
    and final D300 deadlines with `CPF Art. 155(2)` December 21/19 pullback across all three paths,
    flagging the `HG pct. 88(12)+(16)` past-due anomaly when the 25th precedes late-month cessation (`roLate`). -/
def evalArt316ChangeAndCessationNotice (event : Art316NoticeEvent) : Verdict Art316NoticeResult :=
  match event with
  | .registrationDataOrCertificateChangeArt316_18 evDay =>
      let unrolled := evDay + 16
      Core.Verdict.bind (freeDaysDeadline evDay 15) fun effDay =>
        .value ⟨true, evDay, unrolled, effDay, none, none, false⟩
  | .exclusivelyNonDeductibleOpsArt316_20 y m reqOpt =>
      if m < 1 || m > 12 then
        .blocked (.conflict 31620 31620)
      else
        let monthEnd := ymd y m (daysInMonth y m)
        let unrolled := monthEnd + 16
        Core.Verdict.bind (freeDaysDeadline monthEnd 15) fun effDay =>
          match reqOpt with
          | none => .value ⟨true, monthEnd, unrolled, effDay, none, none, false⟩
          | some rDay =>
              if rDay < monthEnd then
                .blocked (.conflict 31620 31620)
              else
                let cancelDay := firstOfFollowingMonth316 rDay
                let (cy, cm, _) := civilFromDays cancelDay
                Core.Verdict.bind (centralD300DueDay cy cm) fun finalDue =>
                  .value ⟨true, monthEnd, unrolled, effDay, some cancelDay, some finalDue, decide (finalDue < cancelDay)⟩
  | .cessationOfEconomicActivityArt316_20 docDay estRo actCessOpt declOpt =>
      let unrolled := docDay + 16
      Core.Verdict.bind (freeDaysDeadline docDay 15) fun effDay =>
        if estRo then
          match actCessOpt with
          | none => .blocked (.missing [.inputFact "event_cessation_of_economic_activity_art316_20_actual_cessation_date" []])
          | some actDay =>
              let (cy, cm, _) := civilFromDays actDay
              Core.Verdict.bind (centralD300DueDay cy cm) fun finalDue =>
                .value ⟨true, docDay, unrolled, effDay, some actDay, some finalDue, decide (finalDue < actDay)⟩
        else
          match declOpt with
          | none => .value ⟨true, docDay, unrolled, effDay, none, none, false⟩
          | some declDay =>
              if declDay < docDay then
                .blocked (.conflict 31620 31620)
              else
                let cancelDay := firstOfFollowingMonth316 declDay
                let (cy, cm, _) := civilFromDays cancelDay
                Core.Verdict.bind (centralD300DueDay cy cm) fun finalDue =>
                  .value ⟨true, docDay, unrolled, effDay, some cancelDay, some finalDue, decide (finalDue < cancelDay)⟩

/-!
## 7. Article 317 — Special VAT Registration, Duties & Strict Code Scope
   (`Art. 317(1), (2), (2^1), (3), (4), (9)(a), (10)`, `Art. 315^1(14)`, `HG pct. 3 & 90`)
-/

/-- Applicant status for special VAT registration under Article 317 (separating actual Art. 316 registration from Art. 316 obligation). -/
structure Art317ApplicantProfile where
  actuallyRegisteredUnderArt316 : Bool
  obligedToRegisterUnderArt316 : Bool
  alreadyRegisteredUnderArt317 : Bool
  hasBusinessSeatInRo : Bool
  isRoNonTaxableLegalPerson : Bool
  appliesInboundSmallEnterpriseArt310_2 : Bool
  hasRoFixedEstablishment : Bool
  appliesFarmerSchemeArt315_1 : Bool
  alreadyRequestedArt317 : Bool
deriving DecidableEq, Repr

/-- Intended operation tested under `Art. 317(1)-(2^1), (10)`. -/
inductive Art317Operation where
  /-- `Art. 317(1)(a)` & `(2)` + `HG pct. 90(3),(8)-(9)`: intra-Community acquisition of goods. -/
  | icaOfGoods
      (isQualifyingTaxableIcaWithPlaceInRo : Bool := true)
      (priorYearIcaLei : Rat)
      (currentYearIcaInclThisLei : Rat)
      (isExciseGoodsOrNewMeansOfTransport : Bool)
      (optsGeneralIcaRegimeArt268_6Or315_1_10 : Bool)
  /-- `Art. 317(1)(b)` + `HG pct. 90(4)`: supply of B2B services under Art. 278(2) to another EU Member State. -/
  | supplyEuB2bServiceArt278_2
      (isTaxablePersonApplicant : Bool := true)
      (customerEstablishedInOtherEuMs : Bool)
      (customerLiableForVatInOtherMs : Bool := true)
      (serviceIsExempt : Bool)
      (suppliedFromRoFixedEstablishment : Bool)
  /-- `Art. 317(1)(c)` + `HG pct. 90(4)`: receipt of B2B services from another EU Member State under Art. 307(2). -/
  | receiveEuB2bServiceArt307_2
      (isTaxablePersonApplicant : Bool := true)
      (supplierEstablishedInOtherEuMs : Bool)
      (placeOfServiceInRoAndApplicantLiableArt307_2 : Bool := true)
      (serviceIsExempt : Bool)
  /-- `Art. 317(1)(d)` + `Art. 315^1(14)`: flat-rate farmer intra-Community supply of goods under Art. 315^1(8)(c)-(d). -/
  | farmerIcSupplyArt315_1_8_c_d
  /-- `Art. 317(2^1)`: Romanian seat electing Art. 315 OSS special scheme. -/
  | electArt315OssScheme
  /-- `Art. 317(10)` + `HG pct. 90(7)`: ordinary domestic supply or non-EU operation (outside Art. 317 code scope). -/
  | ordinaryDomesticOrNonEuOperation
deriving DecidableEq, Repr

/-- Registration obligation class under Article 317. -/
inductive Art317RegistrationStatus where
  | notRequiredUseArt316Code
  | mustResolveArt316NormalRegistrationFirstNoArt317
  | alreadyRegisteredArt317
  | notRequiredWithholdArt317CodeToKeepIcaExemptionHg90_3
  | mandatoryBeforeOperation
  | optionalRegistrationAllowed
  | notRequiredOrExcluded
deriving DecidableEq, Repr

/-- Certified Article 317(1), (2), (2^1), (3), (4), (10) result. -/
structure Art317SpecialRegistrationResult where
  outcome : Art317RegistrationStatus
  anafRegistrationDutyArt317_3 : Bool
  exOfficioRegistrationDutyArt317_4 : Bool
  grantsNormalArt316Status : Bool
  art317CodePermittedForOperation : Bool
deriving DecidableEq, Repr

/-- Reconcile statutory applicant-profile contradictions BEFORE routing under `Art. 317`:
    - `Art. 310^2(7)` & `Art. 316(11)(i)`: active normal `Art. 316` registration cannot coexist with an already-effective inbound `Art. 310^2` SME exemption (`two-goods-01`, `two-receive-11`).
    - `Art. 310^2(1)`: inbound `Art. 310^2` SME exemption applies strictly to a taxable person established in another EU Member State, not a Romanian business seat or Romanian non-taxable legal person (`oss-cross`).
    - `Arts. 315^1(1)(b)` & `317(1)(d)`: flat-rate farmer scheme requires a qualifying taxable farmer with a business seat in Romania (`farmer-legal-11`, `farmer-seat`). -/
def art317ApplicantProfileConflict (a : Art317ApplicantProfile) : Option Blocker :=
  if a.appliesInboundSmallEnterpriseArt310_2 && a.actuallyRegisteredUnderArt316 then
    some (.conflict 316119 316119)
  else if a.appliesInboundSmallEnterpriseArt310_2 && (a.hasBusinessSeatInRo || a.isRoNonTaxableLegalPerson) then
    some (.conflict 31702 31702)
  else if a.appliesFarmerSchemeArt315_1 && (a.isRoNonTaxableLegalPerson || !a.hasBusinessSeatInRo) then
    some (.conflict 31703 31703)
  else
    none

/-- Evaluate special VAT registration under `Art. 317(1), (2), (2^1), (3), (4), (9)(a), (10)`, `Art. 315^1(14)` & `HG pct. 90`:
    - Reconciles applicant-profile statutory conflicts (`art317ApplicantProfileConflict`) BEFORE routing any operation.
    - Separates actual Art. 316 registration (`notRequiredUseArt316Code`) from an unfulfilled Art. 316 obligation (`mustResolveArt316NormalRegistrationFirstNoArt317`), never instructing unregistered applicants to use a code they do not hold (`farmerOblTrue`, `no316*`).
    - Enforces taxable-person status for `Art. 317(2^1)` OSS registration (`notTaxableOSSrequest` excluded) while preserving the non-taxable legal person ICA acquisition route (`nontax-ica`).
    - Enforces `HG pct. 90(3)` on below-threshold ICAs without election (`lowheld` -> `art317CodePermittedForOperation = false`).
    - Validates qualifying ICA with place in RO, taxable-person applicant, service place and customer/applicant liability separately from annual totals. -/
def evalArt317SpecialRegistrationAndScope (a : Art317ApplicantProfile) (op : Art317Operation) :
    Verdict Art317SpecialRegistrationResult :=
  match art317ApplicantProfileConflict a with
  | some b => .blocked b
  | none =>
      match op with
  | .ordinaryDomesticOrNonEuOperation =>
      .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
  | .farmerIcSupplyArt315_1_8_c_d =>
      -- Art. 315^1(14) & Art. 317(9)(a): actual Art. 316 holder uses Art. 316 code; unregistered person obliged under Art. 316 must resolve that normal registration obligation first.
      if a.actuallyRegisteredUnderArt316 then
        .value ⟨.notRequiredUseArt316Code, false, false, false, false⟩
      else if a.obligedToRegisterUnderArt316 then
        .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩
      else if !a.appliesFarmerSchemeArt315_1 then
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if a.alreadyRegisteredUnderArt317 then
        .value ⟨.alreadyRegisteredArt317, false, false, false, true⟩
      else
        .value ⟨.mandatoryBeforeOperation, a.alreadyRequestedArt317, !a.alreadyRequestedArt317, false, true⟩
  | .icaOfGoods qualifyingIca priorIca currIca exciseOrNewVeh optGeneral =>
      if priorIca < 0 || currIca < 0 then
        .blocked (.conflict 31701 31701)
      else if a.actuallyRegisteredUnderArt316 then
        .value ⟨.notRequiredUseArt316Code, false, false, false, false⟩
      else if a.obligedToRegisterUnderArt316 then
        .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩
      else if !qualifyingIca || exciseOrNewVeh then
        -- HG pct. 90(8)-(9): no Art. 317 registration required for non-qualifying, excise goods or new means of transport ICAs.
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if !(a.hasBusinessSeatInRo || a.isRoNonTaxableLegalPerson || a.appliesInboundSmallEnterpriseArt310_2 || a.appliesFarmerSchemeArt315_1) then
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else
        let exceedsThreshold :=
          (priorIca > icaCeilingLei || currIca > icaCeilingLei) &&
          (a.hasBusinessSeatInRo || a.isRoNonTaxableLegalPerson || a.appliesInboundSmallEnterpriseArt310_2)
        if exceedsThreshold then
          if a.alreadyRegisteredUnderArt317 then
            .value ⟨.alreadyRegisteredArt317, false, false, false, true⟩
          else
            .value ⟨.mandatoryBeforeOperation, a.alreadyRequestedArt317, !a.alreadyRequestedArt317, false, true⟩
        else if optGeneral then
          if a.alreadyRegisteredUnderArt317 then
            .value ⟨.alreadyRegisteredArt317, false, false, false, true⟩
          else
            .value ⟨.optionalRegistrationAllowed, a.alreadyRequestedArt317, false, false, true⟩
        else if a.alreadyRegisteredUnderArt317 then
          -- HG pct. 90(3): below threshold without opting in -> must WITHHOLD existing Art. 317 code to keep ICA exemption!
          .value ⟨.notRequiredWithholdArt317CodeToKeepIcaExemptionHg90_3, false, false, false, false⟩
        else
          .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
  | .supplyEuB2bServiceArt278_2 isTaxable euCust custLiable exemptSvc fromRoFe =>
      if a.isRoNonTaxableLegalPerson && isTaxable then
        .blocked (.conflict 31701 31701)
      else if a.actuallyRegisteredUnderArt316 then
        .value ⟨.notRequiredUseArt316Code, false, false, false, false⟩
      else if a.obligedToRegisterUnderArt316 then
        .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩
      else if !isTaxable || !euCust || !custLiable || exemptSvc then
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if !(a.hasBusinessSeatInRo || (a.appliesInboundSmallEnterpriseArt310_2 && a.hasRoFixedEstablishment && fromRoFe)) then
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if a.alreadyRegisteredUnderArt317 then
        .value ⟨.alreadyRegisteredArt317, false, false, false, true⟩
      else
        .value ⟨.mandatoryBeforeOperation, a.alreadyRequestedArt317, !a.alreadyRequestedArt317, false, true⟩
  | .receiveEuB2bServiceArt307_2 isTaxable euSup roPlaceAndLiable exemptSvc =>
      if a.isRoNonTaxableLegalPerson && isTaxable then
        .blocked (.conflict 31701 31701)
      else if a.actuallyRegisteredUnderArt316 then
        .value ⟨.notRequiredUseArt316Code, false, false, false, false⟩
      else if a.obligedToRegisterUnderArt316 then
        .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩
      else if !isTaxable || !euSup || !roPlaceAndLiable || exemptSvc then
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if !(a.hasBusinessSeatInRo || a.appliesInboundSmallEnterpriseArt310_2) then
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if a.alreadyRegisteredUnderArt317 then
        .value ⟨.alreadyRegisteredArt317, false, false, false, true⟩
      else
        .value ⟨.mandatoryBeforeOperation, a.alreadyRequestedArt317, !a.alreadyRequestedArt317, false, true⟩
  | .electArt315OssScheme =>
      if a.actuallyRegisteredUnderArt316 then
        .value ⟨.notRequiredUseArt316Code, false, false, false, false⟩
      else if a.obligedToRegisterUnderArt316 then
        .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩
      else if !a.hasBusinessSeatInRo || a.isRoNonTaxableLegalPerson then
        -- Art. 317(2^1), (3), (10): OSS special registration requires an eligible taxable person with business seat in Romania.
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩
      else if a.alreadyRegisteredUnderArt317 then
        .value ⟨.alreadyRegisteredArt317, false, false, false, true⟩
      else
        .value ⟨.optionalRegistrationAllowed, a.alreadyRequestedArt317, false, false, true⟩

/-!
## 8. Article 317 — Deemed Election, Cancellation & Inactivity Restoration
   (`Art. 317(5), (6), (7), (8), (9), (11)`, `HG pct. 3(8)-(12)`, `HG pct. 90(6)`)
-/

/-- Original registration basis under Article 317 for lock-in and cancellation calculations. -/
inductive Art317InitialBasis where
  | thresholdIcaArt317_1_a
  | electedIcaArt317_2
  | servicesOrFarmerArt317_1_b_to_d
  | ossSchemeArt317_2_1
deriving DecidableEq, Repr

/-- Scenario under `Art. 317(5)-(9)` or `Art. 317(11)`. -/
inductive Art317ExitOrInactivityScenario where
  /-- `Art. 317(5)-(9)` + `HG pct. 3(8)-(12), 90(6)`: waiting periods, compulsory threshold holds vs `Art. 317(7)` voluntary deemed election,
      and `(9)` automatic/requested cancellation grounds. -/
  | cancellationOrDeemedElection
      (initialBasis : Art317InitialBasis)
      (registrationYear : Int)
      (requestYear : Int)
      (priorYearIcaLei : Rat)
      (requestYearIcaLei : Rat)
      (usedArt317CodeForIcaAfterLockout : Option Bool := none)
      (postLockoutIcaUsingArt317Year : Option Int)
      (postLockoutIcaYearTotalLei : Option Rat)
      (yearBeforePostLockoutExceededIcaCeiling : Option Bool := none)
      (registeredUnderArt316 : Bool)
      (ceasedEconomicActivity : Bool)
      (taxpayerRequestsCancellation : Bool)
  /-- `Art. 317(11)` -> `Art. 316(11)(a)`: ex officio cancellation upon CPF inactivity declaration. -/
  | cancelInactiveArt317_11
      (inactivityDeclarationDay : Day)
  /-- `Art. 317(11)` -> `Art. 316(11)(f)`: cancellation when taxpayer was neither obliged nor entitled. -/
  | cancelNotEntitledArt317_11
      (decisionCommunicationDay : Day)
  /-- `Art. 317(11)` -> `Art. 316(12)(a)`: restoration upon request when inactivity ceases. -/
  | restoreAfterInactivityArt317_11
      (inactivityCeased : Option Bool)
      (restorationDecisionCommunicationDay : Day)
deriving DecidableEq, Repr

/-- Certified Article 317(5)-(9), (11) cancellation, deemed-election and restoration result. -/
structure Art317ExitResult where
  deemedOptionArt268_6Triggered : Bool
  ceilingExceptionArt317_7Applies : Bool
  earliestEligibleRequestExitYear : Option Int
  cancellationEligibleOnRequest : Bool
  cancellationAllowedOrRequired : Bool
  anafCancellationDutyArt317_9 : Bool
  effectiveCancellationDay : Option Day
  restorationEligibleArt317_11 : Option Bool
  restorationEffectiveDay : Option Day
deriving DecidableEq, Repr

/-- Evaluate `Art. 317(5)-(9), (11)` and `HG pct. 3(8)-(12), 90(6)`:
    - Resolves automatic `(9)(a)` (Art. 316 registration) and `(9)(c)` (cessation of activity) BEFORE missing post-lockout data (`alreadyDuty`, `ceasedDuty`).
    - Recomputes earliest exit from ALL compulsory holds (initial lock-in, prior-year breach -> `reqYear + 1`, request-year breach -> `reqYear + 2`: `highM0-34000.01`).
    - Applies `HG pct. 3(9)-(10),(12)`: code use while compulsorily bound by a prior-year threshold breach is compulsory, NOT a deemed `Art. 268(6)` election (`forceM35000-10000` -> 2027; elected 2024 with 2026 breach -> 2028).
    - Reconciles duplicate annual totals (`clash`), out-of-range years (`inverse`), and totals without year (`noYear`), requires explicit post-lockout use evidence when voluntary deemed election is possible, and separates eligibility from actual request (`noreq`). -/
def evalArt317DeemedElectionCancellationAndInactivity (scenario : Art317ExitOrInactivityScenario) :
    Verdict Art317ExitResult :=
  match scenario with
  | .cancellationOrDeemedElection basis regYear reqYear priorIca reqIca usedPostOpt postYearOpt postTotalOpt prevBreachOpt reg316 ceased requested =>
      if reqYear < regYear || priorIca < 0 || reqIca < 0 then
        .blocked (.conflict 31705 31708)
      else if reg316 || ceased then
        -- Art. 317(9)(a) & (c): automatic cancellation resolves immediately before unrelated post-lockout evidence!
        .value ⟨false, false, none, false, true, true, none, none, none⟩
      else
        let baseExitOpt : Option Int :=
          match basis with
          | .thresholdIcaArt317_1_a => some (regYear + 2)
          | .electedIcaArt317_2 => some (regYear + 3)
          | .servicesOrFarmerArt317_1_b_to_d => some (regYear + 1)
          | .ossSchemeArt317_2_1 => none
        let holdFromPrior : Int := if priorIca > icaCeilingLei then reqYear + 1 else 0
        let holdFromReq : Int := if reqIca > icaCeilingLei then reqYear + 2 else 0
        let compulsoryExitOpt : Option Int :=
          baseExitOpt.map (fun b => max b (max holdFromPrior holdFromReq))
        let postCheck : Verdict (Bool × Bool × Option Int) :=
          match postYearOpt with
          | none =>
              if postTotalOpt.isSome then
                -- noYear: supplied post-lockout total without specifying which year!
                .blocked (.conflict 31707 31707)
              else if usedPostOpt == some true then
                .blocked (.missing [.inputFact "scenario_cancellation_or_deemed_election_post_lockout_ica_using_art317_year" []])
              else
                match baseExitOpt with
                | none => .value (false, false, none)
                | some bExit =>
                    let needsPostUseEvidence :=
                      usedPostOpt.isNone &&
                      decide (reqYear ≥ bExit) &&
                      !(reqYear == bExit && (priorIca > icaCeilingLei || reqIca > icaCeilingLei || reqIca == 0))
                    if needsPostUseEvidence then
                      .blocked (.missing [.inputFact "scenario_cancellation_or_deemed_election_used_art317_code_for_ica_after_lockout" []])
                    else
                      .value (false, false, compulsoryExitOpt)
          | some pYear =>
              if usedPostOpt == some false then
                .blocked (.conflict 31707 31707)
              else if pYear < regYear || pYear > reqYear then
                -- inverse: post-lockout year outside [regYear, reqYear]
                .blocked (.conflict 31707 31707)
              else
                -- Derive matching-year totals from requestYearIcaLei / priorYearIcaLei (noPostTotal, dueIn2027)
                -- and reject contradictions in both directions (clash).
                let derivedTotalOpt : Option Rat :=
                  if pYear == reqYear then some reqIca
                  else if pYear == reqYear - 1 then some priorIca
                  else none
                let pTotalV : Verdict Rat :=
                  match postTotalOpt, derivedTotalOpt with
                  | some pTotal, some dTotal =>
                      if pTotal < 0 || pTotal != dTotal then .blocked (.conflict 31707 31707)
                      else .value pTotal
                  | some pTotal, none =>
                      if pTotal < 0 then .blocked (.conflict 31707 31707)
                      else .value pTotal
                  | none, some dTotal => .value dTotal
                  | none, none => .blocked (.missing [.inputFact "scenario_cancellation_or_deemed_election_post_lockout_ica_year_total_lei" []])
                Core.Verdict.bind pTotalV fun pTotal =>
                  -- Reconcile duplicate prior-year breach evidence in BOTH directions when pYear == reqYear (dupPriorTrue)!
                  let prevMismatch : Bool :=
                    pYear == reqYear &&
                    match prevBreachOpt with
                    | some suppliedB => suppliedB != decide (priorIca > icaCeilingLei)
                    | none => false
                  if prevMismatch then
                    .blocked (.conflict 31707 31707)
                  else
                    match baseExitOpt with
                    | none => .value (false, false, none)
                    | some bExit =>
                        let compExit := compulsoryExitOpt.getD bExit
                        if pYear < bExit then
                          -- Still within initial lock-in: code use is compulsory, no renewal; preserve any breach hold from pYear / pYear-1!
                          let holdFromP :=
                            if pTotal > icaCeilingLei then pYear + 2
                            else if prevBreachOpt == some true then pYear + 1
                            else 0
                          .value (false, false, some (max compExit holdFromP))
                        else if pTotal > icaCeilingLei then
                          -- Art. 317(7) express ceiling exception (hist-over-priorUnknown):
                          -- once explicit contradictions (`prevMismatch`) are checked, pTotal > 34,000 yields
                          -- `(false, true, some (max compExit (pYear + 2)))` identically under BOTH prevBreach=true and prevBreach=false!
                          .value (false, true, some (max compExit (pYear + 2)))
                        else
                          let prevBreachV : Verdict Bool :=
                            if pYear == reqYear then
                              .value (decide (priorIca > icaCeilingLei))
                            else
                              match prevBreachOpt with
                              | none => .blocked (.missing [.inputFact "scenario_cancellation_or_deemed_election_year_before_post_lockout_exceeded_ica_ceiling" []])
                              | some b => .value b
                          Core.Verdict.bind prevBreachV fun prevBreach =>
                            if prevBreach then
                              -- HG pct. 3(8)-(12), 90(6): breach in (pYear - 1) compulsorily binds pYear (earliest exit >= pYear + 1)
                              .value (false, true, some (max compExit (pYear + 1)))
                            else
                              -- Art. 317(7) voluntary post-lockout code use -> deemed Art. 268(6) option (new 2 full years -> pYear + 3)
                              .value (true, false, some (max compExit (pYear + 3)))
        Core.Verdict.bind postCheck fun (deemedOpt, ceilExc, effExitOpt) =>
          let ceilingOk := decide (priorIca ≤ icaCeilingLei ∧ reqIca ≤ icaCeilingLei)
          let waitMet := effExitOpt.any (fun y => decide (y ≤ reqYear))
          let eligibleOnReq := waitMet && ceilingOk
          let reqTriggered := requested && eligibleOnReq
          let effCancelDay : Option Day :=
            if reqTriggered then some (ymd reqYear 1 1) else none
          .value ⟨deemedOpt, ceilExc, effExitOpt, eligibleOnReq, eligibleOnReq, reqTriggered, effCancelDay, none, none⟩
  | .cancelInactiveArt317_11 inactDay =>
      .value ⟨false, false, none, false, true, true, some inactDay, none, none⟩
  | .cancelNotEntitledArt317_11 commDay =>
      .value ⟨false, false, none, false, true, true, some commDay, none, none⟩
  | .restoreAfterInactivityArt317_11 ceasedOpt commDay =>
      match ceasedOpt with
      | none => .blocked (.missing [.inputFact "scenario_restore_after_inactivity_art317_11_inactivity_ceased" []])
      | some true =>
          .value ⟨false, false, none, false, false, false, none, some true, some commDay⟩
      | some false =>
          .value ⟨false, false, none, false, false, false, none, some false, none⟩

/-!
## 9. Universal Lean Kernel Proofs
-/

/-- **U1 (`Art. 316(7)`)**: Scoped fiscal representation for every valid non-established taxable person:
    - When registration is `.notRequired`, fiscal representation is `.notApplicableNoArt316Registration`.
    - When registration is `.optionalRegistrationAllowed`, representation applies ONLY if the option is exercised.
    - When registration is mandatory or already active, non-EU taxpayers face mandatory fiscal representation and EU taxpayers have optional direct/fiscal representation. -/
theorem art316_7_fiscal_representative_rule_scoped
    (euEst alreadyReg sme310_2 otherMs allCov otherMand exemptTransp buyerLiab imp reE reF ica icSup dist req : Bool)
    (r : Art316RegistrationResult)
    (h : evalArt316RegistrationObligation
      (.nonEstablishedNoRoFe euEst alreadyReg sme310_2 otherMs allCov otherMand exemptTransp buyerLiab imp reE reF ica icSup dist req) = .value r) :
    r.fiscalRepresentativeRule =
      match r.requirement with
      | .notRequired => .notApplicableNoArt316Registration
      | .optionalRegistrationAllowed =>
          if euEst then .optionalEuDirectOrFiscalRepIfOptionExercised else .mandatoryFiscalRepNonEuIfOptionExercised
      | _ =>
          if euEst then .optionalEuDirectOrFiscalRep else .mandatoryFiscalRepNonEu := by
  unfold evalArt316RegistrationObligation at h
  by_cases hConf : (!euEst && sme310_2) = true
  · simp [hConf] at h
  · by_cases hSmeAct : (alreadyReg && sme310_2) = true
    · simp [hConf, hSmeAct] at h
    · simp only [hConf, hSmeAct, Bool.false_eq_true, ↓reduceIte, Verdict.value.injEq] at h
      rw [← h]
      dsimp only
      generalize (if alreadyReg then
          (Art316RegistrationRequirement.alreadyRegistered, Art316StatutoryGround.alreadyRegisteredArt316, false, false)
        else if !sme310_2 && (ica || icSup || dist) then
          (.mandatoryBeforeOperations, .art316_6_nonEstablishedIntraEuOps, req, !req)
        else if otherMand && !buyerLiab && !sme310_2 && !(otherMs && allCov) then
          (.mandatoryBeforeOperations, .art316_4_mandatoryNonEstablishedOps, req, !req)
        else if imp || reE || reF || exemptTransp then
          (.optionalRegistrationAllowed, .art316_4_optionalImportsPropertyOrExemptTransport, false, false)
        else if otherMs && allCov then
          (.notRequired, .excludedArt316_5_otherMsSpecialScheme, false, false)
        else if sme310_2 && ((ica || icSup || dist) || otherMand) then
          (.notRequired, .excludedArt316_4_6_appliesArt310_2SmallEnterprise, false, false)
        else if otherMand && buyerLiab then
          (.notRequired, .excludedArt316_4_buyerLiableArt307, false, false)
        else
          (.notRequired, .noTriggeringOperation, false, false)).1 = q
      cases q <;> rfl

private theorem ite_art317_false {p : Prop} [Decidable p]
    {t e : Verdict Art317SpecialRegistrationResult} {r : Art317SpecialRegistrationResult}
    (ht : t = .value r → r.grantsNormalArt316Status = false)
    (he : e = .value r → r.grantsNormalArt316Status = false)
    (h : (if p then t else e) = .value r) : r.grantsNormalArt316Status = false := by
  by_cases hp : p
  · simp [hp] at h; exact ht h
  · simp [hp] at h; exact he h

/-- **U2 (`Art. 317(10)`)**: Special VAT registration under Article 317 NEVER confers normal
    `Art. 316` VAT registration status (`grantsNormalArt316Status = false`) for ANY applicant and ANY operation,
    and for every consistent applicant profile NEVER permits use of the Art. 317 code for ordinary domestic or non-EU operations. -/
theorem art317_10_never_grants_normal_status_and_blocks_domestic
    (a : Art317ApplicantProfile) :
    (∀ op r, evalArt317SpecialRegistrationAndScope a op = .value r → r.grantsNormalArt316Status = false) ∧
    (art317ApplicantProfileConflict a = none →
      evalArt317SpecialRegistrationAndScope a .ordinaryDomesticOrNonEuOperation =
        .value ⟨.notRequiredOrExcluded, false, false, false, false⟩) := by
  refine ⟨?_, ?_⟩
  · intro op r h
    unfold evalArt317SpecialRegistrationAndScope at h
    cases hProf : art317ApplicantProfileConflict a with
    | some _ => rw [hProf] at h; cases h
    | none =>
        rw [hProf] at h
        cases op <;> dsimp only at h <;> revert h
        repeat
          any_goals
            first
            | (intro h; cases h; rfl)
            | (intro h; cases h)
            | (refine ite_art317_false ?_ ?_)
  · intro hProf
    simp [evalArt317SpecialRegistrationAndScope, hProf]

/-- **U3 (`Art. 316(17)`)**: Reversal of an erroneous ex officio cancellation ALWAYS preserves
    continuous VAT registration and the original registration day whenever
    `originalRegistrationDay ≤ erroneousCancellationDay ≤ restorationDecisionDay`
    (with buyer deduction remaining subject to Arts. 297-301 limits). -/
theorem art316_17_erroneous_cancellation_preserves_continuity
    (regDay cancelDay restoreDay : Day)
    (h1 : ¬(cancelDay < regDay)) (h2 : ¬(restoreDay < cancelDay)) :
    evalArt316ErrorCorrection (.erroneousExOfficioCancellationArt316_17 regDay cancelDay restoreDay) =
      .value ⟨none, true, some regDay, some true, false, true⟩ := by
  simp [evalArt316ErrorCorrection, h1, h2]

/-- **U4 (`Art. 316(14)`, `Art. 11(6)-(9)` & `HG pct. 88(22)`)**: For every taxpayer awaiting VAT restoration under
    `Art. 316(12)(c)` AND `(12)(d)`:
    - The `Art. 316(14)` SME bar applies unless suspended by court order (`!courtSusp`), independently of RO establishment.
    - `Art. 11(6)/(8)` applies strictly iff the supplier is established in Romania AND cancellation is not court-suspended (`estRo && !courtSusp`). -/
theorem art316_14_blocks_small_enterprise_while_awaiting_restoration
    (submitted committed swornDecl estRo courtSusp : Bool) (commDay : Day) :
    (match evalArt316CancellationAndRestoration (.restoreAfterNonFilingArt316_12_c submitted committed commDay estRo courtSusp) with
     | .value r => r.art316_14BarOnArt310SmallEnterpriseApplies = !courtSusp ∧ r.mustApplyArt11_6_8WhileCancelled = (estRo && !courtSusp)
     | _ => False) ∧
    (match evalArt316CancellationAndRestoration (.restoreAfterEmptyReturnsArt316_12_d swornDecl commDay estRo courtSusp) with
     | .value r => r.art316_14BarOnArt310SmallEnterpriseApplies = !courtSusp ∧ r.mustApplyArt11_6_8WhileCancelled = (estRo && !courtSusp)
     | _ => False) := by
  constructor
  · cases submitted <;> cases committed <;> cases estRo <;> cases courtSusp <;> exact ⟨rfl, rfl⟩
  · cases swornDecl <;> cases estRo <;> cases courtSusp <;> exact ⟨rfl, rfl⟩

/-!
## 10. Concrete Kernel Verification Suites (`T1`–`T6`, Covering Every Review Counterexample)
-/

theorem art316_317_suite_T1_compulsory_priority_foreign_rep_and_fe :
    -- dplusproperty: 420,000 lei + unfiled + opt292_3 -> compulsory (1)(b) & ex officio (10) preserved!
    (evalArt316RegistrationObligation (.domesticSeatRo false false true false 420000 false true (some true) false none) =
      .value ⟨.mandatoryByThresholdCrossingDate, .art316_1_b_crossedCeilingInYear, .notApplicableEstablishedInRo, false, true, some true⟩) ∧
    -- drisk: Law 31 company already registered under Art. 316(1) -> postRegistrationRiskAnalysisArt316_9 = some true; omitted (1) basis -> none!
    (evalArt316RegistrationObligation (.domesticSeatRo true false true false 100000 false false (some true) false (some true)) =
      .value ⟨.alreadyRegistered, .alreadyRegisteredArt316, .notApplicableEstablishedInRo, false, false, some true⟩) ∧
    (evalArt316RegistrationObligation (.domesticSeatRo true false true false 100000 false false (some true) false none) =
      .value ⟨.alreadyRegistered, .alreadyRegisteredArt316, .notApplicableEstablishedInRo, false, false, none⟩) ∧
    -- property / optForeignReq: optional rent -> optionalRegistrationAllowed, anafRegistrationDutyArt316_8 = false!
    (evalArt316RegistrationObligation (.nonEstablishedNoRoFe false false false false false false false false false true false false false false true) =
      .value ⟨.optionalRegistrationAllowed, .art316_4_optionalImportsPropertyOrExemptTransport, .mandatoryFiscalRepNonEuIfOptionExercised, false, false, some false⟩) ∧
    -- ossRequestOnly: non-EU seat with RO FE electing Art. 315 OSS -> (2^1), anafRegistrationDutyArt316_8 = false!
    (evalArt316RegistrationObligation (.foreignWithRoFixedEstablishment false false (some true) false false false false false false true true) =
      .value ⟨.mandatoryOnElection, .art316_2_1_feElectsArt315OssScheme, .notApplicableEstablishedInRo, false, false, some false⟩) ∧
    -- feRegular: positive control for Art. 316(8) on compulsory Art. 316(2)(a)!
    (evalArt316RegistrationObligation (.foreignWithRoFixedEstablishment false false (some false) true false false false false false false true) =
      .value ⟨.mandatoryBeforeOperations, .art316_2_a_feReceivesEuReverseChargeServices, .notApplicableEstablishedInRo, true, false, some false⟩) ∧
    -- smeFEactive & smeForeignActive: active Art. 316 + effective Art. 310^2 -> conflict 316119!
    (evalArt316RegistrationObligation (.foreignWithRoFixedEstablishment true true (some false) false false false false false false false false) =
      .blocked (.conflict 316119 316119)) ∧
    (evalArt316RegistrationObligation (.nonEstablishedNoRoFe true true true false false false false false false false false false false false false) =
      .blocked (.conflict 316119 316119)) ∧
    -- usReverse & empty: registration notRequired -> fiscalRepresentativeRule = notApplicableNoArt316Registration!
    (evalArt316RegistrationObligation (.nonEstablishedNoRoFe false false false false false true false true false false false false false false false) =
      .value ⟨.notRequired, .excludedArt316_4_buyerLiableArt307, .notApplicableNoArt316Registration, false, false, some false⟩) ∧
    (evalArt316RegistrationObligation (.nonEstablishedNoRoFe false false false false false false false false false false false false false false false) =
      .value ⟨.notRequired, .noTriggeringOperation, .notApplicableNoArt316Registration, false, false, some false⟩) ∧
    -- usSmeIca: non-EU + Art. 310^2 -> conflict 31604!
    (evalArt316RegistrationObligation (.nonEstablishedNoRoFe false false true false false false false false false false false true false false false) =
      .blocked (.conflict 31604 31604)) ∧
    -- fe8-True: Art. 310^2 + Art. 315 OSS via RO FE -> conflict 316021/316022!
    (evalArt316RegistrationObligation (.foreignWithRoFixedEstablishment false true none false false false false false false true false) =
      .blocked (.conflict 316021 316022)) := by
  decide +kernel

theorem art316_317_suite_T2_registers_free_days_nonfuture_notEntitled_and_restoration :
    -- 3 free days + CPF 75 / CPC 181: Mar 12 -> Mar 16 (on time!), Apr 20 -> Apr 24, Apr 27 -> May 4!
    (match evalArt316CancellationAndRestoration
        (.cancelInactiveArt316_11_a (ymd 2026 3 10) (some (ymd 2026 3 12)) (some (ymd 2026 3 16)) true false),
      evalArt316CancellationAndRestoration
        (.cancelInactiveArt316_11_a (ymd 2026 4 20) (some (ymd 2026 4 20)) none true false),
      evalArt316CancellationAndRestoration
        (.cancelInactiveArt316_11_a (ymd 2026 4 27) (some (ymd 2026 4 27)) none true false) with
     | .value rMar, .value rApr20, .value rApr27 =>
         rMar.maxCancelledRegisterEntryDay == some (ymd 2026 3 16) && rMar.registerEntryWithin3FreeDays == some true &&
         rMar.beneficiaryArt11_7_9EffectiveDay == some (ymd 2026 3 17) &&
         rApr20.maxCancelledRegisterEntryDay == some (ymd 2026 4 24) &&
         rApr27.maxCancelledRegisterEntryDay == some (ymd 2026 5 4)
     | _, _, _ => false) = true ∧
    -- nonfuture: March communication before July 27 6th missed return due day -> conflict 316114!
    (evalArt316CancellationAndRestoration
      (.cancelNonFilingArt316_11_d (some false) none .monthly 6 (ymd 2026 7 27) (some (ymd 2026 3 12)) (some (ymd 2026 3 16)) true false) =
      .blocked (.conflict 316114 316114)) ∧
    -- notEntitledTrue: (11)(f) gives NO Art. 11 dates and art316_14BarOnArt310SmallEnterpriseApplies = false!
    (match evalArt316CancellationAndRestoration (.cancelNotEntitledArt316_11_f true (ymd 2026 4 10) (some (ymd 2026 4 12))) with
     | .value r => r.art316_14BarOnArt310SmallEnterpriseApplies == false && r.mustApplyArt11_6_8WhileCancelled == false &&
         r.supplierArt11_6_8EffectiveDay == none && r.beneficiaryArt11_7_9EffectiveDay == none
     | _ => false) = true ∧
    -- Associate-only restoration confinement & foreignPending/foreignRestore/foreignHighFalse!
    (match evalArt316CancellationAndRestoration (.restoreAfterFiscalRecordArt316_12_b false true (some false) (some 40) (ymd 2026 7 1) true false),
      evalArt316CancellationAndRestoration (.restoreAfterFiscalRecordArt316_12_b false true (some true) (some (4999 / 100)) (ymd 2026 7 1) true false),
      evalArt316CancellationAndRestoration (.restoreAfterFiscalRecordArt316_12_b false true (some true) (some 50) (ymd 2026 7 1) true false),
      evalArt316CancellationAndRestoration (.restoreAfterNonFilingArt316_12_c false false (ymd 2026 7 1) false false),
      evalArt316CancellationAndRestoration (.restoreAfterNonFilingArt316_12_c true true (ymd 2026 7 1) false false),
      evalArt316CancellationAndRestoration (.cancelHighFiscalRiskArt316_11_h true (some true) (ymd 2026 7 1) none false false) with
     | .value rDirFail, .value r4999, .value r50, .value rForPend, .value rForRest, .blocked (.conflict 316118 316118) =>
         rDirFail.restorationEligible == some false &&
         r4999.restorationEligible == some true &&
         r50.restorationEligible == some false &&
         rForPend.restorationEligible == some false && rForPend.art316_14BarOnArt310SmallEnterpriseApplies == true &&
         rForPend.mustApplyArt11_6_8WhileCancelled == false && rForPend.art11RegimeScope == .notApplicableOutsideArt11_6_9 &&
         rForRest.restorationEligible == some true && rForRest.mustApplyArt11_6_8WhileCancelled == false
     | _, _, _, _, _, _ => false) = true := by
  decide +kernel

theorem art316_317_suite_T3_error_correction_cpf155_2_and_hg88_12 :
    -- errorTrue-2026-03-01 without election -> interimMayElectArt310SmallEnterpriseExemption = true, interimActsAsVatRegistered = none!
    (evalArt316ErrorCorrection (.erroneousRegistrationArt316_16 true none (ymd 2026 1 10) (ymd 2026 3 1)) =
      .value ⟨some (ymd 2026 3 1), false, none, none, true, true⟩) ∧
    -- CPF Art. 155(2) Dec 21/19 pullback across ALL 3 final D300 paths (only10, novNonRo, decRo, dec2025)!
    (match evalArt316ChangeAndCessationNotice (.exclusivelyNonDeductibleOpsArt316_20 2026 10 (some (ymd 2026 11 10))),
      evalArt316ChangeAndCessationNotice (.cessationOfEconomicActivityArt316_20 (ymd 2026 11 5) false none (some (ymd 2026 11 10))),
      evalArt316ChangeAndCessationNotice (.cessationOfEconomicActivityArt316_20 (ymd 2026 12 10) true (some (ymd 2026 12 10)) none),
      evalArt316ChangeAndCessationNotice (.cessationOfEconomicActivityArt316_20 (ymd 2025 12 10) true (some (ymd 2025 12 10)) none) with
     | .value rOnly10, .value rNovNonRo, .value rDecRo, .value rDec25 =>
         rOnly10.finalD300ReturnDueDay == some (ymd 2026 12 21) &&
         rNovNonRo.finalD300ReturnDueDay == some (ymd 2026 12 21) &&
         rDecRo.finalD300ReturnDueDay == some (ymd 2026 12 21) &&
         rDec25.finalD300ReturnDueDay == some (ymd 2025 12 19)
     | _, _, _, _ => false) = true ∧
    -- HG pct. 88(12) April 30 cessation documented May 4 -> deregisters Apr 30 (Apr D300 Apr 27) & flags anomaly;
    -- roLate: Aug 31 cessation -> Aug 25 D300 with finalD300PrecedesDeregistrationDayAnomaly = true!
    (match evalArt316ChangeAndCessationNotice (.cessationOfEconomicActivityArt316_20 (ymd 2026 5 4) true (some (ymd 2026 4 30)) none),
      evalArt316ChangeAndCessationNotice (.cessationOfEconomicActivityArt316_20 (ymd 2026 8 31) true (some (ymd 2026 8 31)) none) with
     | .value rApr30, .value rRoLate =>
         rApr30.deregistrationEffectiveDay == some (ymd 2026 4 30) &&
         rApr30.finalD300ReturnDueDay == some (ymd 2026 4 27) &&
         rApr30.finalD300PrecedesDeregistrationDayAnomaly == true &&
         rRoLate.finalD300ReturnDueDay == some (ymd 2026 8 25) &&
         rRoLate.finalD300PrecedesDeregistrationDayAnomaly == true
     | _, _ => false) = true := by
  decide +kernel

theorem art316_317_suite_T4_art317_hg90_3_farmer_and_compulsory_holds :
    -- lowheld: already registered under Art. 317 (for services), 0 prior / 5,000 curr, no opt -> must WITHHOLD code!
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, true, true, false, false, false, false, false⟩
      (.icaOfGoods true 0 5000 false false) =
      .value ⟨.notRequiredWithholdArt317CodeToKeepIcaExemptionHg90_3, false, false, false, false⟩) ∧
    -- farmer316farm (actual holder -> notRequiredUseArt316Code) vs farmerOblTrue & no316* (obliged but unregistered -> mustResolveArt316NormalRegistrationFirstNoArt317)!
    (evalArt317SpecialRegistrationAndScope
      ⟨true, false, false, true, false, false, false, true, false⟩
      .farmerIcSupplyArt315_1_8_c_d =
      .value ⟨.notRequiredUseArt316Code, false, false, false, false⟩) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, true, false, true, false, false, false, true, false⟩
      .farmerIcSupplyArt315_1_8_c_d =
      .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, true, false, true, false, false, false, false, false⟩
      .electArt315OssScheme =
      .value ⟨.mustResolveArt316NormalRegistrationFirstNoArt317, false, false, false, false⟩) ∧
    -- notTaxableOSSrequest: non-taxable legal person excluded from Art. 317(2^1) OSS!
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, true, true, false, false, false, true⟩
      .electArt315OssScheme =
      .value ⟨.notRequiredOrExcluded, false, false, false, false⟩) ∧
    -- forceCarry2026..2028, carryV/heldHistTrue, carryB, dupPriorTrue, noPostTotal, dueIn2027!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 35000 10000 (some true) (some 2026) (some 10000) none false false true) =
      .value ⟨false, true, some 2027, false, false, false, none, none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2027 10000 0 (some true) (some 2026) (some 10000) (some true) false false true) =
      .value ⟨false, true, some 2027, true, true, true, some (ymd 2027 1 1), none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2028 0 0 (some true) (some 2026) (some 10000) (some true) false false true) =
      .value ⟨false, true, some 2027, true, true, true, some (ymd 2028 1 1), none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .electedIcaArt317_2 2024 2028 10000 0 (some true) (some 2027) (some 10000) (some true) false false true) =
      .value ⟨false, true, some 2028, true, true, true, some (ymd 2028 1 1), none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .servicesOrFarmerArt317_1_b_to_d 2024 2026 10000 0 (some true) (some 2025) (some 10000) (some true) false false true) =
      .value ⟨false, true, some 2026, true, true, true, some (ymd 2026 1 1), none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 0 10000 (some true) (some 2026) (some 10000) (some true) false false true) =
      .blocked (.conflict 31707 31707)) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2027 10000 0 (some true) (some 2026) none (some true) false false true) =
      .value ⟨false, true, some 2027, true, true, true, some (ymd 2027 1 1), none, none⟩) ∧
    -- Elected 2024 with 2026 breach (35,000) and 2027 code use (10,000) -> compulsory hold under HG 3(12), exit 2028 (NOT 2030)!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .electedIcaArt317_2 2024 2027 35000 10000 (some true) (some 2027) (some 10000) none false false true) =
      .value ⟨false, true, some 2028, false, false, false, none, none, none⟩) ∧
    -- highM0-34000.01: 2026 breach -> earliest exit 2028 (NOT 2026)!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 0 (3400001 / 100) none none none none false false true) =
      .value ⟨false, false, some 2028, false, false, false, none, none, none⟩) ∧
    -- noreq: eligible on request (true) & allowed (true), ANAF duty (false) until requested!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 5000 (some false) none none none false false false) =
      .value ⟨false, false, some 2026, true, true, false, none, none, none⟩) ∧
    -- alreadyDuty & ceasedDuty resolve BEFORE missing post-lockout total!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 5000 none (some 2026) none none true false false) =
      .value ⟨false, false, none, false, true, true, none, none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 5000 none (some 2026) none none false true false) =
      .value ⟨false, false, none, false, true, true, none, none, none⟩) ∧
    -- clash, inverse, noYear all block cleanly!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 5000 (some true) (some 2026) (some 9000) none false false true) =
      .blocked (.conflict 31707 31707)) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 5000 (some true) (some 2027) (some 5000) none false false true) =
      .blocked (.conflict 31707 31707)) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 5000 none none (some 5000) none false false true) =
      .blocked (.conflict 31707 31707)) ∧
    -- Exact 34,000 voluntary renewal -> deemed option & 2029!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2026 10000 34000 (some true) (some 2026) (some 34000) none false false true) =
      .value ⟨true, false, some 2029, false, false, false, none, none, none⟩) ∧
    -- Item 1 (P1): two-goods-01 & two-receive-11 -> conflict 316119; oss-cross -> conflict 31702; oss-seat & valid inbound SME preserved!
    (evalArt317SpecialRegistrationAndScope
      ⟨true, false, false, false, false, true, false, false, false⟩
      (.icaOfGoods true 0 35000 false false) =
      .blocked (.conflict 316119 316119)) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨true, false, false, false, false, true, true, false, false⟩
      (.receiveEuB2bServiceArt307_2 true true true false) =
      .blocked (.conflict 316119 316119)) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, true, false, true, false, false, true⟩
      .electArt315OssScheme =
      .blocked (.conflict 31702 31702)) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, true, false, false, false, false, true⟩
      .electArt315OssScheme =
      .value ⟨.optionalRegistrationAllowed, true, false, false, true⟩) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, false, false, true, false, false, false⟩
      (.icaOfGoods true 0 35000 false false) =
      .value ⟨.mandatoryBeforeOperation, false, true, false, true⟩) ∧
    -- Item 2 (P1): farmer-legal-11 & farmer-seat -> conflict 31703; nontax-ica preserved!
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, true, true, false, false, true, true⟩
      .farmerIcSupplyArt315_1_8_c_d =
      .blocked (.conflict 31703 31703)) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, false, false, false, false, true, false⟩
      .farmerIcSupplyArt315_1_8_c_d =
      .blocked (.conflict 31703 31703)) ∧
    (evalArt317SpecialRegistrationAndScope
      ⟨false, false, false, false, true, false, false, false, false⟩
      (.icaOfGoods true 0 35000 false false) =
      .value ⟨.mandatoryBeforeOperation, false, true, false, true⟩) ∧
    -- Item 3 (P2): hist-over-priorUnknown settles without 317071; exact 34,000 still asks 317071!
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2028 0 0 (some true) (some 2026) (some (3400001 / 100)) none false false true) =
      .value ⟨false, true, some 2028, true, true, true, some (ymd 2028 1 1), none, none⟩) ∧
    (evalArt317DeemedElectionCancellationAndInactivity
      (.cancellationOrDeemedElection .thresholdIcaArt317_1_a 2024 2028 0 0 (some true) (some 2026) (some 34000) none false false true) =
      .blocked (.missing [.inputFact "scenario_cancellation_or_deemed_election_year_before_post_lockout_exceeded_ica_ceiling" []])) := by
  decide +kernel

end RoFiscal.Articles.Art316_317
