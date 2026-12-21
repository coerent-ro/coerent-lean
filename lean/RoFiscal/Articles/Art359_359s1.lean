-- ABOUTME: Implements Fiscal Code Arts. 359 and 359^1 (Titlul VIII: general authorization competence of the ANAF Commission vs territorial customs authority, Commission mandatory seats and secretariat, and information/document/meeting powers under Arts. 359-359^1 and HG 1/2016 Title VIII pct. 17^1-17^2).
-- ABOUTME: Pins all 10 active statutory leaves against RoFiscal.Generated.CF.T09.tree with explicit pendingEvidence vs notApplicable outcomes, pure-delegation boundaries (Arts. 359(2) and 359^1(6)), and universal kernel-checked Lean proofs.

import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T09
import RoFiscal.Resolve.Resolve

namespace RoFiscal.Articles.Art359_359s1

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T09.tree`)

All 10 active leaves of Fiscal Code Arts. 359 (4) and 359^1 (6) from the 10 Dec 2026 snapshot
pinned and kernel-verified against `RoFiscal.Generated.CF.T09.tree`.
-/

private def art359_359s1Cites : List Cite := [
  -- Art. 359 (4 active leaves)
  { art := 35900, para := 100, textSha := 0x89bd1c7cc67cdda2e83fa30ae10b93a0588091018063aa665facf4daaa1c24fb }, -- Art. 359(1)
  { art := 35900, para := 200, textSha := 0x6779369f6c16510591598a640e7a5d38e7d6a9da32c15d4926cb7ecbd2c6d91c }, -- Art. 359(2)
  { art := 35900, para := 300, textSha := 0x7548554981d24c5fd9e006ba877f560d81762cfee37f335e762c603252d182b7 }, -- Art. 359(3)
  { art := 35900, para := 400, textSha := 0x5181f7ed4222d58a940eb28a45fce8269febf1df5df13aaf2d4b11200a586a8a }, -- Art. 359(4)
  -- Art. 359^1 (6 active leaves)
  { art := 35901, para := 100, textSha := 0xe65075b816e26e93fcfb07f1b9968f1c84c823df750f6548cc0be4dc65fa251f }, -- Art. 359^1(1)
  { art := 35901, para := 200, textSha := 0xb6a59606b765b4456ab9dd80b68f21b753125618469bf34bb14583afb328daa0 }, -- Art. 359^1(2)
  { art := 35901, para := 300, textSha := 0x818263e532bdaa322d7fc3e821ed13070dd92d6f10309a689a6b093951f2ea3c }, -- Art. 359^1(3)
  { art := 35901, para := 400, textSha := 0x1c3cc78d3ac75ac452407f9b327d7cce6bc61f408c55a78ccdf4cb940ca85415 }, -- Art. 359^1(4)
  { art := 35901, para := 500, textSha := 0xbac586fdb3203233499b67aa27cb57cf35091cd9a3f383d2d19565bf5721086c }, -- Art. 359^1(5)
  { art := 35901, para := 600, textSha := 0x12e594c316b1eae78bc9b3b7bb52daef71d23a97cfa69e80ba9dc458c6f09361 }  -- Art. 359^1(6)
]

theorem art359_359s1_cites_count : art359_359s1Cites.length = 10 := by
  decide +kernel

theorem art359_359s1_cites_fresh :
    art359_359s1Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree) = true := by
  decide +kernel

/-- Flipping the low bit of each pinned paragraph digest must invalidate that citation. -/
theorem art359_359s1_cites_catch_mutation :
    art359_359s1Cites.all (fun c =>
      !RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T09.tree
        { c with textSha := c.textSha ^^^ 1 }) = true := by
  decide +kernel

/-!
## 2. Shared Helper Enums
-/

/-- Compliance status separating verified compliance, verified breach, and unresolved evidence. -/
inductive Art359ComplianceStatus where
  | compliant
  | nonCompliant
  | pendingEvidence
  deriving DecidableEq, Repr

/-!
## 3. Rule 1: Competent Authorizing Authority, Filing Channel & Tax/Fiscal Record Lookup
(Fiscal Code Art. 359(1), Art. 359(4), HG 1/2016 Titlul VIII pct. 17^1(1)-(4), pct. 17^2(2)-(4))
-/

/-- Excise operator category subject to Art. 359 authorization competence allocation. -/
inductive Art359OperatorCategory where
  | taxWarehouse
  | registeredConsignee
  | occasionalRegisteredConsignee
  | registeredConsignor
  | authorizedImporter
  deriving DecidableEq, Repr

/-- Activity profile of a tax warehouse for Art. 359(1) vs Art. 359(4) competence routing. -/
inductive Art359WarehouseProfile where
  | exclusiveWineProduction
  | smallDistilleryArt353
  | smallIndependentBreweryArt349
  | otherTaxWarehouse
  deriving DecidableEq, Repr

/-- Taxpayer size classification relevant to the Art. 359(4) exclusive wine production exception. -/
inductive Art359TaxpayerSize where
  | otherSmallTaxpayer
  | mediumTaxpayer
  | largeTaxpayer
  deriving DecidableEq, Repr

/-- Authorizing authority competent to issue the excise operator authorization. -/
inductive Art359AuthorizingAuthority where
  | anafAuthorizationCommission
  | territorialCustomsAuthority
  | pendingEvidence
  deriving DecidableEq, Repr

/-- Status of the Art. 359(4) territorial customs authorization exception. -/
inductive Art359s4ExceptionStatus where
  | territorialCustomsExceptionApplies
  | commissionGeneralRuleApplies
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

/-- Application filing authority under HG 1/2016 Title VIII pct. 17^1(4). -/
inductive Art359FilingChannel where
  | territorialCustomsAuthority
  deriving DecidableEq, Repr

/-- Authorities obtaining the tax attestation certificate and fiscal record under HG pct. 17^2(2)-(4). -/
inductive Art359RecordLookupChannel where
  | territorialCustomsAndAnafCommissionSecretariat
  | territorialCustomsAndAuthorizingCustomsAuthority
  | pendingEvidence
  deriving DecidableEq, Repr

/-- External ministerial order governing the authorization procedure (Arts. 359(2) and 359(4)). -/
inductive Art359ProcedureOrderRef where
  | mfOrderProposedByAnafPresidentArt359_2
  | mfOrderProposedByAvrPresidentArt359_4
  | pendingEvidence
  deriving DecidableEq, Repr

/-- HG 1/2016 Title VIII pct. 17^1(1) concerns operation of a tax warehouse only. -/
inductive Art359OperationStatus where
  | validAuthorizationHeld
  | cannotOperateWithoutValidAuthorization
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art359CompetentAuthorityFacts where
  operatorCategory : Art359OperatorCategory
  warehouseProfile : Option Art359WarehouseProfile
  taxpayerSizeCategory : Option Art359TaxpayerSize
  meetsArt353SmallDistilleryCriteria : Option Bool
  meetsArt349SmallBreweryCriteria : Option Bool
  applicationFiledAtTerritorialCustoms : Option Bool
  holdsValidAuthorization : Option Bool
  deriving DecidableEq, Repr

private def missingIfNone {α : Type} (key : FactKey) (v : Option α) : List FactKey :=
  if v.isNone then [key] else []

structure Art359CompetentAuthorityResult where
  authorizingAuthority : Art359AuthorizingAuthority
  art359_4ExceptionStatus : Art359s4ExceptionStatus
  applicationFilingChannel : Art359FilingChannel
  filingComplianceStatus : Art359ComplianceStatus
  operationAuthorizationStatus : Art359OperationStatus
  taxCertificateAndFiscalRecordChannel : Art359RecordLookupChannel
  governingProcedureOrder : Art359ProcedureOrderRef
  missingFacts : List FactKey
  deriving DecidableEq, Repr

/--
Evaluates Fiscal Code Art. 359(1) & (4) and HG 1/2016 Title VIII pct. 17^1(1)-(4), pct. 17^2(2)-(4):
- General rule (`Art. 359(1)` + `HG pct. 17^1(2)-(3)`): the ANAF Authorization Commission authorizes
  tax warehouses (outside Art. 359(4)), registered consignees (including occasional registered
  consignees under Art. 371(2)), registered consignors, and authorized importers.
- Exception (`Art. 359(4)`): territorial customs authorizes tax warehouses strictly for
  (a) exclusive wine production by taxpayers other than large or medium taxpayers,
  (b) Art. 353 small distilleries, and
  (c) Art. 349 small independent breweries,
  under the procedure set by Minister of Finance order proposed by the AVR President.
- Filing (`HG pct. 17^1(4)`): applicants file the authorization request at territorial customs in all
  cases; tax attestation certificate and fiscal record retrieval follow `HG pct. 17^2(2)-(4)`.
-/
def evalArt359CompetentAuthorizingAuthority
    (f : Art359CompetentAuthorityFacts) : Art359CompetentAuthorityResult :=
  let filingStatus : Art359ComplianceStatus :=
    match f.applicationFiledAtTerritorialCustoms with
    | some true => .compliant
    | some false => .nonCompliant
    | none => .pendingEvidence
  match f.operatorCategory with
  | .registeredConsignee
  | .occasionalRegisteredConsignee
  | .registeredConsignor
  | .authorizedImporter =>
      { authorizingAuthority := .anafAuthorizationCommission
      , art359_4ExceptionStatus := .notApplicable
      , applicationFilingChannel := .territorialCustomsAuthority
      , filingComplianceStatus := filingStatus
      , operationAuthorizationStatus := .notApplicable
      , taxCertificateAndFiscalRecordChannel := .territorialCustomsAndAnafCommissionSecretariat
      , governingProcedureOrder := .mfOrderProposedByAnafPresidentArt359_2
      , missingFacts := [] }
  | .taxWarehouse =>
      let opStatus : Art359OperationStatus :=
        match f.holdsValidAuthorization with
        | some true => .validAuthorizationHeld
        | some false => .cannotOperateWithoutValidAuthorization
        | none => .pendingEvidence
      let (auth, excStatus, lookup, procOrder) :=
        match f.warehouseProfile with
        | none =>
            ( Art359AuthorizingAuthority.pendingEvidence
            , Art359s4ExceptionStatus.pendingEvidence
            , Art359RecordLookupChannel.pendingEvidence
            , Art359ProcedureOrderRef.pendingEvidence )
        | some .otherTaxWarehouse =>
            ( .anafAuthorizationCommission
            , .commissionGeneralRuleApplies
            , .territorialCustomsAndAnafCommissionSecretariat
            , .mfOrderProposedByAnafPresidentArt359_2 )
        | some .exclusiveWineProduction =>
            match f.taxpayerSizeCategory with
            | some .otherSmallTaxpayer =>
                ( .territorialCustomsAuthority
                , .territorialCustomsExceptionApplies
                , .territorialCustomsAndAuthorizingCustomsAuthority
                , .mfOrderProposedByAvrPresidentArt359_4 )
            | some .mediumTaxpayer | some .largeTaxpayer =>
                ( .anafAuthorizationCommission
                , .commissionGeneralRuleApplies
                , .territorialCustomsAndAnafCommissionSecretariat
                , .mfOrderProposedByAnafPresidentArt359_2 )
            | none =>
                ( .pendingEvidence
                , .pendingEvidence
                , .pendingEvidence
                , .pendingEvidence )
        | some .smallDistilleryArt353 =>
            match f.meetsArt353SmallDistilleryCriteria with
            | some true =>
                ( .territorialCustomsAuthority
                , .territorialCustomsExceptionApplies
                , .territorialCustomsAndAuthorizingCustomsAuthority
                , .mfOrderProposedByAvrPresidentArt359_4 )
            | some false =>
                ( .anafAuthorizationCommission
                , .commissionGeneralRuleApplies
                , .territorialCustomsAndAnafCommissionSecretariat
                , .mfOrderProposedByAnafPresidentArt359_2 )
            | none =>
                ( .pendingEvidence
                , .pendingEvidence
                , .pendingEvidence
                , .pendingEvidence )
        | some .smallIndependentBreweryArt349 =>
            match f.meetsArt349SmallBreweryCriteria with
            | some true =>
                ( .territorialCustomsAuthority
                , .territorialCustomsExceptionApplies
                , .territorialCustomsAndAuthorizingCustomsAuthority
                , .mfOrderProposedByAvrPresidentArt359_4 )
            | some false =>
                ( .anafAuthorizationCommission
                , .commissionGeneralRuleApplies
                , .territorialCustomsAndAnafCommissionSecretariat
                , .mfOrderProposedByAnafPresidentArt359_2 )
            | none =>
                ( .pendingEvidence
                , .pendingEvidence
                , .pendingEvidence
                , .pendingEvidence )
      let missingFacts : List FactKey :=
        if auth != .pendingEvidence then []
        else match f.warehouseProfile with
        | none => [.inputFact "f_warehouse_profile" []]
        | some .exclusiveWineProduction =>
            missingIfNone (.inputFact "f_taxpayer_size_category" []) f.taxpayerSizeCategory
        | some .smallDistilleryArt353 =>
            missingIfNone (.inputFact "f_meets_art353_small_distillery_criteria" [])
              f.meetsArt353SmallDistilleryCriteria
        | some .smallIndependentBreweryArt349 =>
            missingIfNone (.inputFact "f_meets_art349_small_brewery_criteria" [])
              f.meetsArt349SmallBreweryCriteria
        | some .otherTaxWarehouse => []
      { authorizingAuthority := auth
      , art359_4ExceptionStatus := excStatus
      , applicationFilingChannel := .territorialCustomsAuthority
      , filingComplianceStatus := filingStatus
      , operationAuthorizationStatus := opStatus
      , taxCertificateAndFiscalRecordChannel := lookup
      , governingProcedureOrder := procOrder
      , missingFacts := missingFacts }

/-!
## 4. Rule 2: Commission Mandatory Statutory Composition & Secretariat
(Fiscal Code Art. 359(3), Art. 359^1(4), Art. 359^1(6) delegation boundary)
-/

/-- Representation level of the Romanian Customs Authority (AVR) inside the Commission. -/
inductive Art359AvrRepresentativeLevel where
  | centralStructure
  | territorialStructureOnly
  | noAvrRepresentative
  deriving DecidableEq, Repr

/-- Channel executing day-to-day/current activities of the Commission (`Art. 359^1(4)`). -/
inductive Art359CurrentActivityChannel where
  | anafSpecializedDirectorateSecretariat
  | otherBodyOrChannel
  deriving DecidableEq, Repr

/-- Statutory check of the two mandatory Commission seats required by Fiscal Code Art. 359(3). -/
inductive Art359MandatorySeatsStatus where
  | mandatoryStatutorySeatsPresent
  | missingOnpcsbRepresentative
  | missingAvrCentralRepresentative
  | missingBothMandatorySeats
  | pendingEvidence
  deriving DecidableEq, Repr

/-- Statutory body operating the Commission's current activities (`Art. 359^1(4)`). -/
inductive Art359SecretariatOwner where
  | anafSpecializedDirectorateSecretariat
  deriving DecidableEq, Repr

/-- Delegated act setting full Commission powers, composition, and operating rules (`Art. 359^1(6)`). -/
inductive Art359DelegatedRulesRef where
  | anafPresidentOrderArt359s1_6
  deriving DecidableEq, Repr

structure Art359CommissionCompositionFacts where
  hasOnpcsbRepresentative : Option Bool
  avrRepresentativeLevel : Option Art359AvrRepresentativeLevel
  currentActivityChannel : Option Art359CurrentActivityChannel
  deriving DecidableEq, Repr

structure Art359CommissionCompositionResult where
  statutoryMandatorySeatsStatus : Art359MandatorySeatsStatus
  statutorySecretariatOwner : Art359SecretariatOwner
  currentActivityCompliance : Art359ComplianceStatus
  fullCompositionAndOperatingRulesAct : Art359DelegatedRulesRef
  missingFacts : List FactKey
  deriving DecidableEq, Repr

/--
Evaluates Fiscal Code Art. 359(3) and Art. 359^1(4):
- `Art. 359(3)`: the Commission MUST include a representative of ONPCSB and a representative of
  the central structure of the Romanian Customs Authority (a territorial customs representative alone
  does not satisfy the statutory central-structure requirement).
- `Art. 359^1(4)`: the Commission's current activities are carried out through the secretariat
  operating within ANAF's specialized directorate.
- `Art. 359^1(6)` boundary: overall Commission powers, full composition, and organizational/operating
  regulations remain delegated to an ANAF President order outside this corpus.
-/
def evalArt359CommissionCompositionAndSecretariat
    (f : Art359CommissionCompositionFacts) : Art359CommissionCompositionResult :=
  let onpcsbMissing : Bool := f.hasOnpcsbRepresentative == some false
  let avrCentralMissing : Bool :=
    match f.avrRepresentativeLevel with
    | some .territorialStructureOnly | some .noAvrRepresentative => true
    | _ => false
  let seatsStatus : Art359MandatorySeatsStatus :=
    if onpcsbMissing && avrCentralMissing then
      .missingBothMandatorySeats
    else if onpcsbMissing then
      .missingOnpcsbRepresentative
    else if avrCentralMissing then
      .missingAvrCentralRepresentative
    else
      match f.hasOnpcsbRepresentative, f.avrRepresentativeLevel with
      | some true, some .centralStructure => .mandatoryStatutorySeatsPresent
      | _, _ => .pendingEvidence
  let activityCompliance : Art359ComplianceStatus :=
    match f.currentActivityChannel with
    | some .anafSpecializedDirectorateSecretariat => .compliant
    | some .otherBodyOrChannel => .nonCompliant
    | none => .pendingEvidence
  let missingFacts : List FactKey :=
    if seatsStatus == .pendingEvidence then
      missingIfNone (.inputFact "f_has_onpcsb_representative" []) f.hasOnpcsbRepresentative ++
      missingIfNone (.inputFact "f_avr_representative_level" []) f.avrRepresentativeLevel
    else if seatsStatus == .mandatoryStatutorySeatsPresent && activityCompliance == .pendingEvidence then
      missingIfNone (.inputFact "f_current_activity_channel" []) f.currentActivityChannel
    else []
  { statutoryMandatorySeatsStatus := seatsStatus
  , statutorySecretariatOwner := .anafSpecializedDirectorateSecretariat
  , currentActivityCompliance := activityCompliance
  , fullCompositionAndOperatingRulesAct := .anafPresidentOrderArt359s1_6
  , missingFacts := missingFacts }

/-!
## 5. Rule 3: Commission & Specialized Directorate Information, Document & Meeting Powers
(Fiscal Code Art. 359^1(1)-(3), (5); HG 1/2016 Titlul VIII pct. 17^2(1))
-/

/-- Type of procedural request exercised during application resolution (`Art. 359^1`). -/
inductive Art359s1RequestKind where
  | informationAndDocuments
  | meetingParticipation
  deriving DecidableEq, Repr

/-- For HG pct. 17^2(1), the directorate acts for the central fiscal authority in Commission
cases and territorial customs acts in cases within its own authorization competence. -/
inductive Art359s1RequestingBody where
  | authorizationCommission
  | anafSpecializedDirectorate
  | authorizingTerritorialCustoms
  deriving DecidableEq, Repr

/-- Target institution or person to whom an information/document request is addressed. -/
inductive Art359s1InfoAddressee where
  | ministryOfFinanceStructure
  | anafStructure
  | romanianCustomsAuthority
  | onpcsb
  | otherStateInstitution
  | proposedAuthorizedWarehousekeeper
  | otherPrivateThirdParty
  deriving DecidableEq, Repr

/-- Person or authority requested to participate in a Commission meeting (`Art. 359^1(3)`). -/
inductive Art359s1MeetingParticipant where
  | inspectingAuthorityAuthorOfControlActs
  | inspectingAuthorityNotAuthor
  | operatorLegalRepresentative
  | otherUnauthorizedPerson
  deriving DecidableEq, Repr

/-- Authorization status of an information/document request (`Art. 359^1(1)/(5)`, `HG pct. 17^2(1)`). -/
inductive Art359s1InfoRequestStatus where
  | authorizedUnderArt359s1_1
  | authorizedUnderArt359s1_5
  | authorizedUnderHg17s2_1
  | notAuthorizedForAddressee
  | notAuthorizedOutsideHg17s2Scope
  | notAuthorizedMissingStatutoryCondition
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

/-- Statutory mandatory character under Fiscal Code Art. 359^1(2). -/
inductive Art359s1MandatoryCharacter where
  | mandatoryUnderArt359s1_2
  | notMandatoryUnderArt359s1_2
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

/-- Authorization status of a meeting participation request (`Art. 359^1(3)`). -/
inductive Art359s1MeetingSummonsStatus where
  | authorizedDiscretionaryUnderArt359s1_3
  | notAuthorizedOnlyCommissionMayRequest
  | notAuthorizedParticipantOutsideArt359s1_3
  | notApplicable
  | pendingEvidence
  deriving DecidableEq, Repr

structure Art359s1PowersFacts where
  requestType : Art359s1RequestKind
  requestingBody : Art359s1RequestingBody
  informationAddressee : Option Art359s1InfoAddressee
  registeredApplicationPending : Option Bool
  deemedNecessaryForResolution : Option Bool
  withinHg17s2WarehouseScope : Option Bool
  meetingParticipant : Option Art359s1MeetingParticipant
  deriving DecidableEq, Repr

structure Art359s1PowersResult where
  infoRequestPowerStatus : Art359s1InfoRequestStatus
  art359s1_2MandatoryCharacter : Art359s1MandatoryCharacter
  meetingSummonsAuthority : Art359s1MeetingSummonsStatus
  missingFacts : List FactKey
  deriving DecidableEq, Repr

private def isCoreFourAuthority : Art359s1InfoAddressee → Bool
  | .ministryOfFinanceStructure => true
  | .anafStructure => true
  | .romanianCustomsAuthority => true
  | .onpcsb => true
  | _ => false

/--
Evaluates Fiscal Code Art. 359^1(1)-(3), (5) and HG 1/2016 Title VIII pct. 17^2(1):
- `Art. 359^1(1)`: the Commission may request any info/documents it considers necessary to resolve
  registered applications from MF, ANAF, AVR, ONPCSB, and other state institutions.
- `Art. 359^1(2)`: Commission requests addressed to MF, ANAF, AVR, or ONPCSB are statutorily mandatory
  (`obligatorie`); requests to other state institutions or requests not issued by the Commission do
  not carry `Art. 359^1(2)` statutory mandatory force.
- `Art. 359^1(5)`: ANAF's specialized directorate may request necessary info/documents for resolving
  registered applications from central and territorial structures of MF, ANAF, AVR, and ONPCSB (not
  from other state institutions outside those four bodies).
- `HG pct. 17^2(1)`: the central fiscal authority through the ANAF directorate or competent
  authorizing customs may request necessary information from a proposed warehousekeeper on
  warehouse location/nature, product types/physico-chemical characteristics/quantities, and
  guarantee capacity. This separate power has no registered-application prerequisite.
- `Art. 359^1(3)`: the Commission (alone) may discretionarily request meeting participation by
  inspecting authorities who drew up the control acts and the legal representative of the economic
  operator concerned.
-/
def evalArt359s1CommissionInfoAndMeetingPowers
    (f : Art359s1PowersFacts) : Art359s1PowersResult :=
  match f.requestType with
  | .meetingParticipation =>
      let summons : Art359s1MeetingSummonsStatus :=
        match f.requestingBody with
        | .authorizationCommission =>
            match f.meetingParticipant with
            | some .inspectingAuthorityAuthorOfControlActs
            | some .operatorLegalRepresentative =>
                .authorizedDiscretionaryUnderArt359s1_3
            | some .inspectingAuthorityNotAuthor
            | some .otherUnauthorizedPerson =>
                .notAuthorizedParticipantOutsideArt359s1_3
            | none =>
                .pendingEvidence
        | .anafSpecializedDirectorate | .authorizingTerritorialCustoms =>
            .notAuthorizedOnlyCommissionMayRequest
      { infoRequestPowerStatus := .notApplicable
      , art359s1_2MandatoryCharacter := .notApplicable
      , meetingSummonsAuthority := summons
      , missingFacts :=
          if summons == .pendingEvidence then
            missingIfNone (.inputFact "f_meeting_participant" []) f.meetingParticipant
          else [] }
  | .informationAndDocuments =>
      let missingCoreCondition : Bool :=
        f.registeredApplicationPending == some false || f.deemedNecessaryForResolution == some false
      let coreConditionVerified : Bool :=
        f.registeredApplicationPending == some true && f.deemedNecessaryForResolution == some true
      let (powerStatus, mandatoryStatus) : Art359s1InfoRequestStatus × Art359s1MandatoryCharacter :=
        match f.informationAddressee with
        | none =>
            -- Ask for a recipient only if at least one request power is still possible.
            if f.deemedNecessaryForResolution == some false then
              (.notAuthorizedMissingStatutoryCondition, .notApplicable)
            else
              match f.requestingBody with
              | .authorizationCommission =>
                  if missingCoreCondition then (.notAuthorizedMissingStatutoryCondition, .notApplicable)
                  else (.pendingEvidence, .pendingEvidence)
              | .anafSpecializedDirectorate =>
                  if missingCoreCondition && f.withinHg17s2WarehouseScope == some false then
                    (.notAuthorizedMissingStatutoryCondition, .notApplicable)
                  else (.pendingEvidence, .notApplicable)
              | .authorizingTerritorialCustoms =>
                  if f.withinHg17s2WarehouseScope == some false then
                    (.notAuthorizedOutsideHg17s2Scope, .notApplicable)
                  else (.pendingEvidence, .notApplicable)
        | some .otherPrivateThirdParty =>
            (.notAuthorizedForAddressee, .notApplicable)
        | some .proposedAuthorizedWarehousekeeper =>
            let power : Art359s1InfoRequestStatus :=
              match f.requestingBody with
              | .authorizationCommission => .notAuthorizedForAddressee
              | .anafSpecializedDirectorate | .authorizingTerritorialCustoms =>
                  match f.withinHg17s2WarehouseScope, f.deemedNecessaryForResolution with
                  | some false, _ => .notAuthorizedOutsideHg17s2Scope
                  | _, some false => .notAuthorizedMissingStatutoryCondition
                  | some true, some true => .authorizedUnderHg17s2_1
                  | _, _ => .pendingEvidence
            (power, .notApplicable)
        | some addr =>
            match f.requestingBody with
            | .authorizationCommission =>
                if isCoreFourAuthority addr then
                  if missingCoreCondition then
                    (.notAuthorizedMissingStatutoryCondition, .notApplicable)
                  else if coreConditionVerified then
                    (.authorizedUnderArt359s1_1, .mandatoryUnderArt359s1_2)
                  else
                    (.pendingEvidence, .pendingEvidence)
                else
                  -- addr = .otherStateInstitution
                  if missingCoreCondition then
                    (.notAuthorizedMissingStatutoryCondition, .notApplicable)
                  else if coreConditionVerified then
                    (.authorizedUnderArt359s1_1, .notMandatoryUnderArt359s1_2)
                  else
                    (.pendingEvidence, .notMandatoryUnderArt359s1_2)
            | .anafSpecializedDirectorate =>
                if isCoreFourAuthority addr then
                  if missingCoreCondition then
                    (.notAuthorizedMissingStatutoryCondition, .notApplicable)
                  else if coreConditionVerified then
                    (.authorizedUnderArt359s1_5, .notMandatoryUnderArt359s1_2)
                  else
                    (.pendingEvidence, .notMandatoryUnderArt359s1_2)
                else
                  -- Art. 359^1(5) omits "alte institutii ale statului"
                  (.notAuthorizedForAddressee, .notApplicable)
            | .authorizingTerritorialCustoms =>
                -- Art. 359^1(1) & (5) empower the Commission / ANAF directorate, not territorial customs
                (.notAuthorizedForAddressee, .notApplicable)
      let missingFacts : List FactKey :=
        if powerStatus != .pendingEvidence then []
        else match f.informationAddressee with
        | none => [.inputFact "f_information_addressee" []]
        | some .proposedAuthorizedWarehousekeeper =>
            missingIfNone (.inputFact "f_within_hg17s2_warehouse_scope" []) f.withinHg17s2WarehouseScope ++
            missingIfNone (.inputFact "f_deemed_necessary_for_resolution" []) f.deemedNecessaryForResolution
        | some _ =>
            missingIfNone (.inputFact "f_registered_application_pending" []) f.registeredApplicationPending ++
            missingIfNone (.inputFact "f_deemed_necessary_for_resolution" []) f.deemedNecessaryForResolution
      { infoRequestPowerStatus := powerStatus
      , art359s1_2MandatoryCharacter := mandatoryStatus
      , meetingSummonsAuthority := .notApplicable
      , missingFacts := missingFacts }

/-!
## 6. Universal Kernel-Checked Lean Proofs
-/

/-- Art. 359(1) + HG pct. 17^1(2)-(3): registered consignees (including occasional), registered
consignors, and authorized importers ALWAYS route to the ANAF Authorization Commission, never to
territorial customs under Art. 359(4). -/
theorem art359_1_non_warehouse_operators_always_commission
    (f : Art359CompetentAuthorityFacts)
    (h : f.operatorCategory ≠ .taxWarehouse) :
    (evalArt359CompetentAuthorizingAuthority f).authorizingAuthority = .anafAuthorizationCommission ∧
    (evalArt359CompetentAuthorizingAuthority f).art359_4ExceptionStatus = .notApplicable ∧
    (evalArt359CompetentAuthorizingAuthority f).operationAuthorizationStatus = .notApplicable := by
  cases hCat : f.operatorCategory with
  | taxWarehouse => exact absurd hCat h
  | registeredConsignee =>
      simp [evalArt359CompetentAuthorizingAuthority, hCat]
  | occasionalRegisteredConsignee =>
      simp [evalArt359CompetentAuthorizingAuthority, hCat]
  | registeredConsignor =>
      simp [evalArt359CompetentAuthorizingAuthority, hCat]
  | authorizedImporter =>
      simp [evalArt359CompetentAuthorizingAuthority, hCat]

/-- HG 1/2016 Title VIII pct. 17^1(4): the application filing channel is always the territorial
customs authority for every Art. 359 operator category. -/
theorem art359_filing_channel_always_territorial_customs
    (f : Art359CompetentAuthorityFacts) :
    (evalArt359CompetentAuthorizingAuthority f).applicationFilingChannel =
      .territorialCustomsAuthority := by
  cases f.operatorCategory <;> rfl

/-- Art. 359(4): exclusive wine production by a large or medium taxpayer does NOT qualify for the
territorial customs exception and remains within the ANAF Commission's competence. -/
theorem art359_4_large_or_medium_wine_producer_stays_with_commission
    (f : Art359CompetentAuthorityFacts)
    (hCat : f.operatorCategory = .taxWarehouse)
    (hProf : f.warehouseProfile = some .exclusiveWineProduction)
    (hSize : f.taxpayerSizeCategory = some .mediumTaxpayer ∨
             f.taxpayerSizeCategory = some .largeTaxpayer) :
    (evalArt359CompetentAuthorizingAuthority f).authorizingAuthority = .anafAuthorizationCommission ∧
    (evalArt359CompetentAuthorizingAuthority f).art359_4ExceptionStatus =
      .commissionGeneralRuleApplies := by
  rcases hSize with hMed | hLarge
  · simp [evalArt359CompetentAuthorizingAuthority, hCat, hProf, hMed]
  · simp [evalArt359CompetentAuthorizingAuthority, hCat, hProf, hLarge]

/-- Art. 359(4): exclusive wine production by a non-large/non-medium taxpayer routes to territorial
customs under the MF order proposed by the AVR President. -/
theorem art359_4_small_exclusive_wine_routes_to_territorial_customs
    (f : Art359CompetentAuthorityFacts)
    (hCat : f.operatorCategory = .taxWarehouse)
    (hProf : f.warehouseProfile = some .exclusiveWineProduction)
    (hSize : f.taxpayerSizeCategory = some .otherSmallTaxpayer) :
    (evalArt359CompetentAuthorizingAuthority f).authorizingAuthority = .territorialCustomsAuthority ∧
    (evalArt359CompetentAuthorizingAuthority f).governingProcedureOrder =
      .mfOrderProposedByAvrPresidentArt359_4 := by
  simp [evalArt359CompetentAuthorizingAuthority, hCat, hProf, hSize]

/-- Art. 359(3): absence of an ONPCSB representative or absence of a central-structure AVR
representative (including presence of only a territorial AVR representative) always fails the
mandatory statutory seats check. -/
theorem art359_3_missing_onpcsb_or_non_central_avr_fails_mandatory_seats
    (f : Art359CommissionCompositionFacts)
    (hFail : f.hasOnpcsbRepresentative = some false ∨
             f.avrRepresentativeLevel = some .territorialStructureOnly ∨
             f.avrRepresentativeLevel = some .noAvrRepresentative) :
    (evalArt359CommissionCompositionAndSecretariat f).statutoryMandatorySeatsStatus ≠
      .mandatoryStatutorySeatsPresent := by
  rcases hFail with hOnpcsb | hTerr | hNoAvr
  · cases hAvr : f.avrRepresentativeLevel with
    | none => simp [evalArt359CommissionCompositionAndSecretariat, hOnpcsb, hAvr]
    | some lvl =>
        cases lvl <;> simp [evalArt359CommissionCompositionAndSecretariat, hOnpcsb, hAvr]
  · cases hOnp : f.hasOnpcsbRepresentative with
    | none => simp [evalArt359CommissionCompositionAndSecretariat, hTerr, hOnp]
    | some b =>
        cases b <;> simp [evalArt359CommissionCompositionAndSecretariat, hTerr, hOnp]
  · cases hOnp : f.hasOnpcsbRepresentative with
    | none => simp [evalArt359CommissionCompositionAndSecretariat, hNoAvr, hOnp]
    | some b =>
        cases b <;> simp [evalArt359CommissionCompositionAndSecretariat, hNoAvr, hOnp]

/-- Art. 359^1(4): current activities of the Commission are always performed through the secretariat
operating within ANAF's specialized directorate. -/
theorem art359s1_4_secretariat_always_anaf_specialized_directorate
    (f : Art359CommissionCompositionFacts) :
    (evalArt359CommissionCompositionAndSecretariat f).statutorySecretariatOwner =
      .anafSpecializedDirectorateSecretariat := by
  rfl

/-- Art. 359^1(1)-(2): every valid Commission information/document request addressed to MF, ANAF,
AVR, or ONPCSB is authorized and statutorily mandatory (`obligatorie`). -/
theorem art359s1_2_commission_request_to_core_authorities_always_mandatory
    (f : Art359s1PowersFacts)
    (hType : f.requestType = .informationAndDocuments)
    (hBody : f.requestingBody = .authorizationCommission)
    (hReg : f.registeredApplicationPending = some true)
    (hNec : f.deemedNecessaryForResolution = some true)
    (hAddr : f.informationAddressee = some .ministryOfFinanceStructure ∨
             f.informationAddressee = some .anafStructure ∨
             f.informationAddressee = some .romanianCustomsAuthority ∨
             f.informationAddressee = some .onpcsb) :
    (evalArt359s1CommissionInfoAndMeetingPowers f).infoRequestPowerStatus =
      .authorizedUnderArt359s1_1 ∧
    (evalArt359s1CommissionInfoAndMeetingPowers f).art359s1_2MandatoryCharacter =
      .mandatoryUnderArt359s1_2 := by
  rcases hAddr with hMf | hAnaf | hAvr | hOnpcsb
  · simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority,
          hType, hBody, hReg, hNec, hMf]
  · simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority,
          hType, hBody, hReg, hNec, hAnaf]
  · simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority,
          hType, hBody, hReg, hNec, hAvr]
  · simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority,
          hType, hBody, hReg, hNec, hOnpcsb]

/-- Art. 359^1(2) & (5): requests addressed to other state institutions never receive statutory
mandatory force under Art. 359^1(2), and the ANAF specialized directorate is not authorized under
Art. 359^1(5) to request documents from other state institutions outside MF/ANAF/AVR/ONPCSB. -/
theorem art359s1_other_state_institution_boundaries
    (f : Art359s1PowersFacts)
    (hType : f.requestType = .informationAndDocuments)
    (hAddr : f.informationAddressee = some .otherStateInstitution) :
    (evalArt359s1CommissionInfoAndMeetingPowers f).art359s1_2MandatoryCharacter ≠
      .mandatoryUnderArt359s1_2 ∧
    (f.requestingBody = .anafSpecializedDirectorate →
      (evalArt359s1CommissionInfoAndMeetingPowers f).infoRequestPowerStatus =
        .notAuthorizedForAddressee) := by
  constructor
  · cases hBody : f.requestingBody with
    | authorizationCommission =>
        cases hReg : f.registeredApplicationPending with
        | none =>
            cases hNec : f.deemedNecessaryForResolution with
            | none => simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority, hType, hAddr, hBody, hReg, hNec]
            | some b => cases b <;> simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority, hType, hAddr, hBody, hReg, hNec]
        | some r =>
            cases r <;> cases hNec : f.deemedNecessaryForResolution with
            | none => simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority, hType, hAddr, hBody, hReg, hNec]
            | some b => cases b <;> simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority, hType, hAddr, hBody, hReg, hNec]
    | anafSpecializedDirectorate =>
        simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority, hType, hAddr, hBody]
    | authorizingTerritorialCustoms =>
        simp [evalArt359s1CommissionInfoAndMeetingPowers, hType, hAddr, hBody]
  · intro hDir
    simp [evalArt359s1CommissionInfoAndMeetingPowers, isCoreFourAuthority, hType, hAddr, hDir]

/-- The Commission itself has no HG pct. 17^2(1) power to approach the proposed warehousekeeper. -/
theorem art359s1_commission_cannot_request_from_proposed_warehousekeeper
    (f : Art359s1PowersFacts)
    (hType : f.requestType = .informationAndDocuments)
    (hBody : f.requestingBody = .authorizationCommission)
    (hAddr : f.informationAddressee = some .proposedAuthorizedWarehousekeeper) :
    (evalArt359s1CommissionInfoAndMeetingPowers f).infoRequestPowerStatus =
      .notAuthorizedForAddressee := by
  simp [evalArt359s1CommissionInfoAndMeetingPowers, hType, hBody, hAddr]

/-- HG pct. 17^2(1) applies independently of the registration evidence in Art. 359^1(1) and (5). -/
theorem art359s1_warehouse_request_authorized
    (f : Art359s1PowersFacts)
    (hType : f.requestType = .informationAndDocuments)
    (hBody : f.requestingBody = .anafSpecializedDirectorate ∨
             f.requestingBody = .authorizingTerritorialCustoms)
    (hAddr : f.informationAddressee = some .proposedAuthorizedWarehousekeeper)
    (hScope : f.withinHg17s2WarehouseScope = some true)
    (hNec : f.deemedNecessaryForResolution = some true) :
    (evalArt359s1CommissionInfoAndMeetingPowers f).infoRequestPowerStatus =
      .authorizedUnderHg17s2_1 ∧
    (evalArt359s1CommissionInfoAndMeetingPowers f).art359s1_2MandatoryCharacter =
      .notApplicable := by
  rcases hBody with h | h <;>
    simp [evalArt359s1CommissionInfoAndMeetingPowers, hType, h, hAddr, hScope, hNec]

/-- Art. 359^1(3): only the Commission may request meeting participation; requests issued by the
ANAF specialized directorate or territorial customs are outside Art. 359^1(3). -/
theorem art359s1_3_only_commission_may_summon_meeting_participants
    (f : Art359s1PowersFacts)
    (hType : f.requestType = .meetingParticipation)
    (hNotComm : f.requestingBody ≠ .authorizationCommission) :
    (evalArt359s1CommissionInfoAndMeetingPowers f).meetingSummonsAuthority =
      .notAuthorizedOnlyCommissionMayRequest := by
  cases hBody : f.requestingBody with
  | authorizationCommission => exact absurd hBody hNotComm
  | anafSpecializedDirectorate =>
      simp [evalArt359s1CommissionInfoAndMeetingPowers, hType, hBody]
  | authorizingTerritorialCustoms =>
      simp [evalArt359s1CommissionInfoAndMeetingPowers, hType, hBody]

/-!
## 7. Kernel-Checked Concrete Regressions
-/

example :
    (evalArt359CompetentAuthorizingAuthority
      { operatorCategory := .taxWarehouse
      , warehouseProfile := some .exclusiveWineProduction
      , taxpayerSizeCategory := some .otherSmallTaxpayer
      , meetsArt353SmallDistilleryCriteria := none
      , meetsArt349SmallBreweryCriteria := none
      , applicationFiledAtTerritorialCustoms := some true
      , holdsValidAuthorization := some true }).authorizingAuthority =
    .territorialCustomsAuthority := by
  decide +kernel

example :
    (evalArt359CompetentAuthorizingAuthority
      { operatorCategory := .taxWarehouse
      , warehouseProfile := some .exclusiveWineProduction
      , taxpayerSizeCategory := some .largeTaxpayer
      , meetsArt353SmallDistilleryCriteria := none
      , meetsArt349SmallBreweryCriteria := none
      , applicationFiledAtTerritorialCustoms := some true
      , holdsValidAuthorization := some false }).authorizingAuthority =
    .anafAuthorizationCommission := by
  decide +kernel

example :
    (evalArt359CompetentAuthorizingAuthority
      { operatorCategory := .occasionalRegisteredConsignee
      , warehouseProfile := none
      , taxpayerSizeCategory := none
      , meetsArt353SmallDistilleryCriteria := none
      , meetsArt349SmallBreweryCriteria := none
      , applicationFiledAtTerritorialCustoms := some true
      , holdsValidAuthorization := some true }).authorizingAuthority =
    .anafAuthorizationCommission := by
  decide +kernel

example :
    (evalArt359CommissionCompositionAndSecretariat
      { hasOnpcsbRepresentative := some true
      , avrRepresentativeLevel := some .territorialStructureOnly
      , currentActivityChannel := some .anafSpecializedDirectorateSecretariat }).statutoryMandatorySeatsStatus =
    .missingAvrCentralRepresentative := by
  decide +kernel

example :
    (evalArt359s1CommissionInfoAndMeetingPowers
      { requestType := .informationAndDocuments
      , requestingBody := .authorizationCommission
      , informationAddressee := some .romanianCustomsAuthority
      , registeredApplicationPending := some true
      , deemedNecessaryForResolution := some true
      , withinHg17s2WarehouseScope := none
      , meetingParticipant := none }).art359s1_2MandatoryCharacter =
    .mandatoryUnderArt359s1_2 := by
  decide +kernel

example :
    (evalArt359s1CommissionInfoAndMeetingPowers
      { requestType := .meetingParticipation
      , requestingBody := .authorizationCommission
      , informationAddressee := none
      , registeredApplicationPending := none
      , deemedNecessaryForResolution := none
      , withinHg17s2WarehouseScope := none
      , meetingParticipant := some .inspectingAuthorityAuthorOfControlActs }).meetingSummonsAuthority =
    .authorizedDiscretionaryUnderArt359s1_3 := by
  decide +kernel

theorem art359_359s1_missing_facts_branches :
    (evalArt359CompetentAuthorizingAuthority {
      operatorCategory := .taxWarehouse
      warehouseProfile := none
      taxpayerSizeCategory := none
      meetsArt353SmallDistilleryCriteria := none
      meetsArt349SmallBreweryCriteria := none
      applicationFiledAtTerritorialCustoms := none
      holdsValidAuthorization := none
    }).missingFacts = [.inputFact "f_warehouse_profile" []] ∧
    (evalArt359s1CommissionInfoAndMeetingPowers {
      requestType := .meetingParticipation
      requestingBody := .authorizationCommission
      informationAddressee := none
      registeredApplicationPending := none
      deemedNecessaryForResolution := none
      withinHg17s2WarehouseScope := none
      meetingParticipant := none
    }).missingFacts = [.inputFact "f_meeting_participant" []] := by
  decide +kernel

end RoFiscal.Articles.Art359_359s1
