-- ABOUTME: Implements Fiscal Code Title IX Arts. 453, 454, 468, 469, 470, 472, 473, 474, 475, and 476 (definitions, vehicle liability/payment, heavy-freight & watercraft tables, annual disability proration, and urbanism/drilling/HORECA/permit governance).
-- ABOUTME: Pins all 52 active statutory leaves against RoFiscal.Generated.CF.T10.tree with explicit pendingEvidence/notApplicable outcomes, universal Lean proofs, and zero regressions to the 18 protected supported Title IX rows.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T10
import RoFiscal.Resolve.Resolve
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Articles.Art489_495s2
import RoFiscal.Articles.Art461_462

namespace RoFiscal.Articles.TitleIX_Rem

open RoFiscal.Core

/-!
## Chapter V Documents, `Art. 476` Relief, `Art. 474(10)` Drilling & `Art. 475(3)–(5)` HoReCa Fees

Owned by `Art453_476`, kept in `namespace RoFiscal.Articles.TitleIX_Rem` to preserve wire and catalog names.
-/

/-- `Art. 473`: All Chapter V document categories (`Norme pct. 138(a)–(l)` & `Art. 475(1)–(3)`). -/
inductive ChapterVDocument where
  | urbanismCert | urbanismExtension | urbanismEndorsement
  | buildingPermit | buildingPermitExtension | demolitionPermit | drillingPermit
  | siteOrganizationPermit | campingPermit | publicSpacePlacement | utilityConnection
  | streetAddressCert
  | sanitaryPermit | producerCert | horecaAuthorization
deriving DecidableEq, Repr

def ChapterVDocument.all : List ChapterVDocument :=
  [.urbanismCert, .urbanismExtension, .urbanismEndorsement, .buildingPermit, .buildingPermitExtension,
   .demolitionPermit, .drillingPermit, .siteOrganizationPermit, .campingPermit, .publicSpacePlacement,
   .utilityConnection, .streetAddressCert, .sanitaryPermit, .producerCert, .horecaAuthorization]

/-- `Art. 473`: Chapter V fees are ALWAYS paid before the certificate, endorsement, or authorization is issued. -/
def isFeeDueBeforeIssue (_ : ChapterVDocument) : Bool := true

/-- Mandatory `Art. 476(1)(a)–(k)` exemption grounds. -/
inductive MandatoryExemptionArt476 where
  | warVeteranOrWidowArt476_1_a                        -- Exempts ALL certificates, endorsements & auths
  | persecutedDL118OrOg105Art476_1_b                   -- Exempts ALL certificates, endorsements & auths
  | placeOfWorshipOrAnnexArt476_1_c                    -- Urbanism cert & building permit (+ extensions) ONLY
  | statePublicTransportInfraArt476_1_d                -- Urbanism cert & building permit (+ extensions) ONLY
  | publicInterestWorksArt476_1_e                      -- Urbanism cert & building permit (+ extensions) ONLY
  | publicInstitutionBeneficiaryArt476_1_f             -- Urbanism cert & building permit (+ extensions) ONLY
  | concessionMotorwayOrRailwayArt476_1_g              -- Building permit (+ extension) ONLY (NOT urbanism cert!)
  | educationOrYouthSportsUnitArt476_1_h               -- Urbanism cert & building permit (+ extensions) ONLY
  | testamentaryCulturalFoundationArt476_1_i           -- Urbanism cert & building permit (+ extensions) ONLY
  | freeSocialServicesNgoArt476_1_j                    -- Urbanism cert & building permit (+ extensions) ONLY
  | naturalDisasterArt476_1_k                          -- Urbanism cert & building permit (+ extensions) ONLY
deriving DecidableEq, Repr

def MandatoryExemptionArt476.all : List MandatoryExemptionArt476 :=
  [.warVeteranOrWidowArt476_1_a, .persecutedDL118OrOg105Art476_1_b, .placeOfWorshipOrAnnexArt476_1_c,
   .statePublicTransportInfraArt476_1_d, .publicInterestWorksArt476_1_e, .publicInstitutionBeneficiaryArt476_1_f,
   .concessionMotorwayOrRailwayArt476_1_g, .educationOrYouthSportsUnitArt476_1_h,
   .testamentaryCulturalFoundationArt476_1_i, .freeSocialServicesNgoArt476_1_j, .naturalDisasterArt476_1_k]

def isUrbanismOrBuildingDoc : ChapterVDocument → Bool
  | .urbanismCert | .urbanismExtension | .buildingPermit | .buildingPermitExtension => true
  | _ => false

def isBuildingPermitDoc : ChapterVDocument → Bool
  | .buildingPermit | .buildingPermitExtension => true
  | _ => false

/-- Exact `Art. 476(1)` letter-by-letter document scope. -/
def MandatoryExemptionArt476.covers : MandatoryExemptionArt476 → ChapterVDocument → Bool
  | .warVeteranOrWidowArt476_1_a, _ => true
  | .persecutedDL118OrOg105Art476_1_b, _ => true
  | .concessionMotorwayOrRailwayArt476_1_g, doc => isBuildingPermitDoc doc
  | _, doc => isUrbanismOrBuildingDoc doc

/-- Discretionary `Art. 476(2)(a)–(d)` HCL relief grounds (`Norme pct. 148(1)–(2)`, `BUG 4`, `BUG 5`):
    - `(a)` Historical monuments: requires `ownerIsNaturalPerson = some true` (`Art. 476(2)(a)` verbatim
      "proprietarii persoane fizice") AND `cultureEndorsementOk = some true` (`Norme pct. 148(2)`).
    - `(b)` Monument protection zone: requires `cultureEndorsementOk = some true` (`Norme pct. 148(2)`).
    - `(c)` Seismic risk (`OG 20/1994`) & `(d)` Urban regeneration (`Legea 350/2001`): HCL reduction in `[0, 1]`,
      PLUS `Norme pct. 148(2)` protected-monument/site check (`isProtectedMonumentOrSite` +
      `hasCultureDirectorateEndorsement`) so protected monuments/sites lacking Culture Directorate endorsement
      can NEVER receive relief! -/
inductive DiscretionaryReliefArt476 where
  | hclHistoricalMonumentOwnerArt476_2_a
      (hclReductionFraction : Option Rat := none)
      (cultureEndorsementOk : Option Bool := none)
      (ownerIsNaturalPerson : Option Bool := none)
  | hclMonumentProtectionZoneArt476_2_b
      (hclReductionFraction : Option Rat := none)
      (cultureEndorsementOk : Option Bool := none)
  | hclSeismicRiskOg20_1994Art476_2_c
      (hclReductionFraction : Option Rat := none)
      (isProtectedMonumentOrSite : Option Bool := none)
      (hasCultureDirectorateEndorsement : Option Bool := none)
  | hclUrbanRegenerationArt476_2_d
      (hclReductionFraction : Option Rat := none)
      (isProtectedMonumentOrSite : Option Bool := none)
      (hasCultureDirectorateEndorsement : Option Bool := none)
deriving DecidableEq, Repr

/-- Combined Chapter V relief context: mandatory `Art. 476(1)` list takes precedence over discretionary `Art. 476(2)`. -/
structure ChapterVRelief where
  mandatory : List MandatoryExemptionArt476 := []
  discretionary : Option DiscretionaryReliefArt476 := none
deriving DecidableEq, Repr

def ChapterVRelief.none : ChapterVRelief := {}

/-- Explicit no-relief marker (`Art. 476(1)–(2)`): caller certifies neither mandatory nor discretionary relief applies. -/
def ChapterVRelief.noRelief : ChapterVRelief := {}

/-- Blocker returned when `Art. 476(1)–(2)` permit relief status is omitted (`none`) rather than explicitly stated
    (`G16` closure: never silently assume no relief when an eligible veteran/exempt owner might owe `0`). -/
def blockerMissingArt476Relief : Blocker := .missing [.transitionalAct 47601]

/-- Evaluate the payable multiplier `m ∈ [0, 1]` after `Art. 476(1)–(2)` & `Norme pct. 148(1)–(2)` (`BUG 4`, `BUG 5`):
    - Mandatory `Art. 476(1)` exemptions ALWAYS take priority over discretionary `Art. 476(2)` relief.
    - Dispositive disqualifiers (e.g. legal person claiming `(a)`, lacking Culture Directorate endorsement on a
      protected monument/site across ALL `(a)–(d)`) resolve immediately to `.value 1` without blocking on
      immaterial unknowns! -/
def evalChapterVPayableMultiplier (doc : ChapterVDocument) (rel : ChapterVRelief) : Verdict Rat :=
  if rel.mandatory.any (fun e => e.covers doc) then .value 0
  else match rel.discretionary with
  | none => .value 1
  | some (.hclHistoricalMonumentOwnerArt476_2_a redOpt cultOpt natPersonOpt) =>
      if natPersonOpt == some false || cultOpt == some false then .value 1
      else match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else if r == 0 then .value 1
          else match natPersonOpt, cultOpt with
          | some true, some true => .value (1 - r)
          | _, _ => .blocked (.disputed 47602)
  | some (.hclMonumentProtectionZoneArt476_2_b redOpt cultOpt) =>
      if cultOpt == some false then .value 1
      else match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else if r == 0 then .value 1
          else match cultOpt with
          | some true => .value (1 - r)
          | _ => .blocked (.disputed 47602)
  | some (.hclSeismicRiskOg20_1994Art476_2_c redOpt protOpt cultOpt)
  | some (.hclUrbanRegenerationArt476_2_d redOpt protOpt cultOpt) =>
      if protOpt == some true && cultOpt == some false then .value 1
      else match redOpt with
      | none => .blocked (.disputed 47602)
      | some r =>
          if r < 0 || 1 < r then .blocked (.conflict 47602 47602)
          else if r == 0 then .value 1
          else match protOpt, cultOpt with
          | some false, _ => .value (1 - r)
          | _, some true => .value (1 - r)
          | _, _ => .blocked (.disputed 47602)

/-- Exact `Art. 474(10)`: Drilling & excavation permit (`0–15 lei/mp`, indexed under `Art. 491(1)`). -/
def evalDrillingExcavationFeeExact (affectedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if affectedAreaSqm < 0 then .blocked (.conflict 47410 47410)
  else if affectedAreaSqm == 0 then .value 0
  else Core.Verdict.bind (evalChapterVPayableMultiplier .drillingPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47410 15 ctx hclRateOpt) fun rate =>
      .value (affectedAreaSqm * rate * mult)

/-- Canonical whole-leu `Art. 474(10)` drilling & excavation permit fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalDrillingExcavationFee (affectedAreaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if affectedAreaSqm < 0 then .blocked (.conflict 47410 47410)
  else if affectedAreaSqm == 0 then .value 0
  else Core.Verdict.bind (evalChapterVPayableMultiplier .drillingPermit rel) fun mult =>
    if mult == 0 then .value 0
    else Core.Verdict.bind (evalIndexedCappedRate 47410 15 ctx hclRateOpt) fun rate =>
      .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx (affectedAreaSqm * rate)) mult)

/-- Whether a 3-digit CAEN group falls under `Art. 475(3)` (`561` Restaurants, `563` Bars, `932` Recreation). -/
def isHorecaCaenGroupArt475 (caenGroup3Digit : Nat) : Bool :=
  caenGroup3Digit == 561 || caenGroup3Digit == 563 || caenGroup3Digit == 932

/-- Exact `Art. 475(3)–(5)`: Annual HoReCa / recreation operating authorization & visa fee (`DIV-09` synthesized):
    - Checks negative area first (`areaSqm < 0` invalid -> block).
    - Non-listed CAEN groups (`∉ {561, 563, 932}`): `0` (out of `Art. 475(3)` scope, even if `areaSqm = 0`).
    - Listed HoReCa CAEN (`561`/`563`/`932`): requires `areaSqm > 0` (`areaSqm = 0` blocks `.conflict 47503 47503`);
      `≤ 500 mp -> ≤ 4,000 lei`, `> 500 mp -> ≤ 8,000 lei` (indexed under `Art. 491(1)`, `+Art. 489` allowed). -/
def evalHorecaOperatingVisaFeeExact (caenGroup3Digit : Nat) (areaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Rat :=
  inLocalFeeYear ctx.fiscalYear <|
  if areaSqm < 0 then .blocked (.conflict 47503 47503)
  else if !isHorecaCaenGroupArt475 caenGroup3Digit then .value 0
  else if areaSqm ≤ 0 then .blocked (.conflict 47503 47503)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .horecaAuthorization rel) fun mult =>
    if mult == 0 then .value 0
    else
      let baseCap : Rat := if areaSqm ≤ 500 then 4000 else 8000
      Core.Verdict.bind (evalIndexedCappedRate 47503 baseCap ctx hclRateOpt) fun rate =>
        .value (rate * mult)

/-- Canonical whole-leu `Art. 475(3)–(5)` HoReCa operating authorization & visa fee (`HG 1/2016 pct. 11 lit. n) (iii)–(iv)`). -/
def evalHorecaOperatingVisaFee (caenGroup3Digit : Nat) (areaSqm : Rat) (ctx : LocalTaxContext)
    (hclRateOpt : Option Rat := none) (rel : ChapterVRelief := .none) : Verdict Int :=
  inLocalFeeYear ctx.fiscalYear <|
  if areaSqm < 0 then .blocked (.conflict 47503 47503)
  else if !isHorecaCaenGroupArt475 caenGroup3Digit then .value 0
  else if areaSqm ≤ 0 then .blocked (.conflict 47503 47503)
  else Core.Verdict.bind (evalChapterVPayableMultiplier .horecaAuthorization rel) fun mult =>
    if mult == 0 then .value 0
    else
      let baseCap : Rat := if areaSqm ≤ 500 then 4000 else 8000
      Core.Verdict.bind (evalIndexedCappedRate 47503 baseCap ctx hclRateOpt) fun rate =>
        .value (roundClaimWithRelief (applyIntermediateArt489OnRate ctx rate) mult)

end RoFiscal.Articles.TitleIX_Rem

namespace RoFiscal.Articles.Art453_476

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Procedure.CpfBridge (nextWorkingDay roHolidaysFullSpan holidayTableMinDay holidayTableMaxDay)

/-!
## 1. Pinned Statutory Citations (`RoFiscal.Generated.CF.T10.tree`)

All 52 active leaves across Fiscal Code Arts. 453, 454, 468, 469, 470, 472, 473, 474, 475, and 476
(Legea 227/2015, 10 Dec 2026 snapshot) pinned and kernel-verified against `RoFiscal.Generated.CF.T10.tree`.
-/

private def art453_476Cites : List Cite := [
  { art := 45300, para :=    0, textSha := 0x2593f6ad0b9c141816428130f6a59c71a6023ed1a92ca11b843df6fa5dcd6653 }, -- 453
  { art := 45400, para :=    0, textSha := 0xb634b81c24583252e3f5ec02b1d13aee0f4f2012c96e7bdd8a798b205d6d0aad }, -- 454
  { art := 46800, para :=  100, textSha := 0x3f49153e94d33b965df2d0aca3e3c4e690d3d9eba293b279b35b753202517c76 }, -- 468(1)
  { art := 46800, para :=  200, textSha := 0xf0fc084c2ba09ef1aa018a7726b0cebd0d495f91a4febd06750b816df944135c }, -- 468(2)
  { art := 46800, para :=  300, textSha := 0xd07c66ccecefeba5eaa89b07332d9f5ff1fc59669983d2ccba6ea1a311d62f1d }, -- 468(3)
  { art := 46800, para :=  400, textSha := 0x771dbcb01e000b7d8eb17d1884a417153ba8659c212b7cdc79633918d10380e5 }, -- 468(4)
  { art := 46900, para :=  100, textSha := 0x014ea364b5eb37780e49bcae2a26a5415989b4ad8c0d31af4f386349a31cfb0f }, -- 469(1)
  { art := 46900, para :=  200, textSha := 0x9811ac964d01eb605b5e7e66e893b60253011d87f258a2beeea908bace8b284c }, -- 469(2)
  { art := 46900, para :=  201, textSha := 0x13f93b5956c0fa1c933de9db1fd5316b1ee4ae38850c98077042e333392a315a }, -- 469(2^1)
  { art := 46900, para :=  202, textSha := 0x0d91420579763c0e681e8503f3c128ddef6c65d50f1ad27484fe98d9b5adccd6 }, -- 469(2^2)
  { art := 46900, para :=  203, textSha := 0x2c1758cc940a0e83482d10ad4a93082858e66940025da511fde05c30343c1dc8 }, -- 469(2^3)
  { art := 46900, para :=  300, textSha := 0x087d6a0b468e2ec8db62a01fd143978a4f144eab2746b29f3ff268381667f965 }, -- 469(3)
  { art := 46900, para :=  800, textSha := 0xc6e5814007f50d933e43dfb696a265a5b5218cc66c774baf28375e83cabbbaa9 }, -- 469(8)
  { art := 47000, para :=  100, textSha := 0x9ba41fc65a2ef0733ee24deaab84b9d7fa355a4e4e7bf73ab6f95f22048ebaad }, -- 470(1)
  { art := 47000, para :=  200, textSha := 0x7174db1766f1c1af06f2265c077222d4c5e282b570447010df3593887f4e0553 }, -- 470(2)
  { art := 47000, para :=  201, textSha := 0xba86512267376f5aa1a5de232e4826417a61343846c53aace7766b6409720a35 }, -- 470(2^1)
  { art := 47000, para :=  202, textSha := 0x0fc0140ed6f80099f6827e6ef04a73a7f77207581688d70ed2d8b88bbb7f26ee }, -- 470(2^2)
  { art := 47000, para :=  300, textSha := 0x5ba773ad6a34500b1c18632d73a69c518422c563ba892f4b56907a5f8de2e1e3 }, -- 470(3)
  { art := 47000, para :=  301, textSha := 0x26acd88aa2bf64a7d24c8cb69ba2f2f43874a4edf92899949bed51fa171d6f67 }, -- 470(3^1)
  { art := 47000, para :=  400, textSha := 0x9df52b5a4726d89345e855cc9a57f6b74895e22572e6570e5d1d2f466b0cca74 }, -- 470(4)
  { art := 47000, para :=  500, textSha := 0xc07eacc6eac7663f16012cbd5ea24fe459692015311b7b30afdf2c1bd73293a5 }, -- 470(5)
  { art := 47000, para :=  600, textSha := 0x4b9b3c286cfc1d3f9a9c66211afecb70b83ee6d84fd8f72f73987d8834787a15 }, -- 470(6)
  { art := 47000, para :=  700, textSha := 0xb86bf3f8305cdbadac04f656c6de55a5c05b9c05cbee200db46278e5a0609073 }, -- 470(7)
  { art := 47000, para :=  800, textSha := 0x2b5a48a869401f95fbfaf1781a15c4932a7a676ef692795e0fa3ba5f3050103a }, -- 470(8)
  { art := 47000, para :=  900, textSha := 0x37e570f9a15e880d2f4043aec6f1f612c5c21c2aedb69c01e25473188b8e8137 }, -- 470(9)
  { art := 47200, para :=  100, textSha := 0x2dae3ace9aa0b0fc817d7243ee29624b47eadd4a1563ca581257b0bd746eebc5 }, -- 472(1)
  { art := 47200, para :=  200, textSha := 0xee8d03f931453d9e7225a5396fe4dd5506c8ea36263aa7157d3f635f4a57d0d0 }, -- 472(2)
  { art := 47200, para :=  300, textSha := 0xebde407b17ecc7693f958cf6f0d15170f2fe26e296343ec2205ea4c1ed57fbd1 }, -- 472(3)
  { art := 47300, para :=    0, textSha := 0x33e5798c108035e8c5327876161f0adf0e359ebb1292364a27ba4c304ea60083 }, -- 473
  { art := 47400, para :=  100, textSha := 0xb277115870d3fe36bf73bc4bbdad169a77cb336de300130b435be4c692e75263 }, -- 474(1)
  { art := 47400, para :=  200, textSha := 0x6897b42e1a0a0a66e64e100529c0daa98b83f08ec90db8f67b944511a553215c }, -- 474(2)
  { art := 47400, para :=  300, textSha := 0x1969e30ed963fff923c8b67960869246b8f926d38af21992086d68c36e479e76 }, -- 474(3)
  { art := 47400, para :=  400, textSha := 0x49522fce9ff9a53713fe6555802771d8b94c595f82ee58d18da0db3cdc33781b }, -- 474(4)
  { art := 47400, para :=  500, textSha := 0x8c6e8e0ebbcbc373b419a413941c3aa9be9676455e6f25027ba69d7bca80f1dc }, -- 474(5)
  { art := 47400, para :=  600, textSha := 0x312aa8d0b46db6fdd0be3db8bc61c113c8f1bacdc20bde9453670820b8652469 }, -- 474(6)
  { art := 47400, para :=  700, textSha := 0x295999261c6a9f76714df7e8b690b0830fdda6b5187ab380fb65a0adda70894e }, -- 474(7)
  { art := 47400, para :=  800, textSha := 0x93f392135a14730d79eb36bbeb78e7f682ce6edeaf04047255b1596f77c8d1fe }, -- 474(8)
  { art := 47400, para :=  900, textSha := 0xb581ed94a9313d01ce71d511c95273ac0d33743c4070d8235d0e8135f7471cd0 }, -- 474(9)
  { art := 47400, para := 1000, textSha := 0x4dc45dd354f4c0728efab90ae3816248797de323a6e24c829e5515eaaab7be54 }, -- 474(10)
  { art := 47400, para := 1100, textSha := 0x88edeb9a7cb5d71489b83e4134c008491f892bced062649a527b04fe8ff33454 }, -- 474(11)
  { art := 47400, para := 1200, textSha := 0x63dd30ade53e660fa063490e595f5954550acf6661eb58593e68816238944274 }, -- 474(12)
  { art := 47400, para := 1300, textSha := 0x264dd9fbb71d10d046ef1aa2a7d4a577404e75c8530f6f73e78f469a73e2cd03 }, -- 474(13)
  { art := 47400, para := 1400, textSha := 0x46138a728fcd3fa0ada5b379e6bc3884513b8bc856762f96f06a97e7ebafb750 }, -- 474(14)
  { art := 47400, para := 1500, textSha := 0x285db049a7e59962593d0eee08479e86ccdd058f05bf470194e19ec94e4c3d5d }, -- 474(15)
  { art := 47400, para := 1600, textSha := 0x47193d10bb704d441e2f318453c70a6510bed6a185df4e2d07a2853ba0b1f270 }, -- 474(16)
  { art := 47500, para :=  100, textSha := 0xc10379cb3d70c39a248e6b39d15f423c3d80dae31b77f981b1e3e3995a66a65f }, -- 475(1)
  { art := 47500, para :=  200, textSha := 0xf3c2fe72e170c984691cc567c2824f16da170fc923be98887300db96eb58ab9f }, -- 475(2)
  { art := 47500, para :=  300, textSha := 0x9752db43430486e70e718f7bf807c8ad72f650ca47b18588372655369b0a77b0 }, -- 475(3)
  { art := 47500, para :=  400, textSha := 0x7939cd8b614d8d74fbdaa2b4247108e163424c080ea5632c9f58cea9f1bb547f }, -- 475(4)
  { art := 47500, para :=  500, textSha := 0xb9a25aa68ead4aabd8f91a8b2fed6feed6d35e091519968e909127e660427157 }, -- 475(5)
  { art := 47600, para :=  100, textSha := 0x9198ab2254d5e929ecd53a30928588fe587af4269ca7e97f5fac498e40801460 }, -- 476(1)
  { art := 47600, para :=  200, textSha := 0x0d0767e3f2b9e99f3d11b0a1ef7586dd75b77b485d6d942c9ca993670f52ebc6 }  -- 476(2)
]

theorem art453_476_cites_count : art453_476Cites.length = 52 := by
  decide +kernel

theorem art453_476_cites_fresh :
    art453_476Cites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

theorem art453_476_cites_catch_mutation :
    RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree
      { art := 45300, para := 0, textSha := 0 } = false := by
  decide +kernel

/-- Paragraphs outside the ten articles that decide the tax year, the indexed amounts, the additional
    percentage and the council relief. -/
private def supportingCites : List Cite := [
  { art := 47100, para :=  100, textSha := 0x4394be08b7dc14ac70128b03888a277b31a0435352ab6ac51a8b9591c4c0eac4 }, -- 471(1)
  { art := 47100, para :=  600, textSha := 0x5cdaf62a9f931414d84b0df53f4eaa645e2b2313f3807dee7090dd55b3c2d742 }, -- 471(6)
  { art := 48900, para :=  200, textSha := 0xe0b5277cf343c796d52669d7b264b364042b7116569ed52b12512f3cddd9b96e }, -- 489(2)
  { art := 48901, para :=  100, textSha := 0xfda7253d3b43f511c6d0621b29c838e9d324d91b702e4129716384e435e15eca }, -- 489^1(1)
  { art := 48901, para :=  300, textSha := 0x10f5e5db281a264e1f0a32dde08fea844324336e02572875a7daabddf9b663f0 }, -- 489^1(3)
  { art := 48901, para :=  400, textSha := 0x8c42bf488af87a0654fe23dccd29b25a381ee64fd4b341af89e9f6a34abef527 }, -- 489^1(4)
  { art := 49100, para :=  100, textSha := 0x1d3a142ef557524509ee5e8e9903dc7337f7e3ee2272503fd0d039972f761aaa }, -- 491(1)
  { art := 49100, para :=  200, textSha := 0xde555f24bf96e43a446e0dfcc6a78b22d1d0d5b084dcb5b273752697631a12a8 }, -- 491(2)
  { art := 49100, para :=  300, textSha := 0x78e4e1edea79ec183dcf45cb8b39077d8ec03ef21e815a269ef30d94949fe0b3 }  -- 491(3)
]

theorem supporting_cites_fresh :
    supportingCites.all (RoFiscal.Resolve.citeFresh RoFiscal.Generated.CF.T10.tree) = true := by
  decide +kernel

/-!
## 2. Shared Outcomes & CPF Art. 75 Holiday-Guarded Deadlines
-/

inductive Art453BoolStatus where
  | yes
  | no
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art453AmountStatus where
  | determined (amountLei : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art453RatioStatus where
  | determined (ratio : Rat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art453DateStatus where
  | determined (day : Day)
  | outside2025_2032HolidayTable
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art453YearStatus where
  | determined (year : Nat)
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

private def cpfAdjustedDateOutcome (nominalDay : Day) : Art453DateStatus :=
  if decide (holidayTableMinDay ≤ nominalDay) && decide (nominalDay ≤ holidayTableMaxDay) then
    let adj := nextWorkingDay nominalDay roHolidaysFullSpan
    if decide (adj ≤ holidayTableMaxDay) then .determined adj
    else .outside2025_2032HolidayTable
  else
    .outside2025_2032HolidayTable

/-- `CPC Art. 181(1) pct. 2` free days: neither the starting day nor the last day counts. -/
private def freeDaysDateOutcome (eventDay : Day) (days : Int) : Art453DateStatus :=
  cpfAdjustedDateOutcome (eventDay + days + 1)

/-- One refuted condition settles the question, whatever is still unknown. -/
private def anyRefuted (conditions : List (Option Bool)) : Bool := conditions.any (· == some false)

private def anyUnknown (conditions : List (Option Bool)) : Bool := conditions.any (·.isNone)

/-- Outcome of a council fee bounded by a ceiling indexed under `Art. 491(1)`. -/
private inductive LocalFeeStep where
  | due (lei : Rat)
  | aboveIndexedCeiling
  | needsEvidence
  | outsideReviewedTaxYears
  | invalidFact

/-- Reads the Title IX council-fee engine. `clause` is the fee whose ceiling is tested. -/
private def localFeeStep (clause : Nat) : Verdict Int → LocalFeeStep
  | .value lei => .due (lei : Rat)
  | .blocked (.outOfScope _) | .blocked (.beforeCoverage _) => .outsideReviewedTaxYears
  | .blocked (.missing _) | .blocked (.disputed _) => .needsEvidence
  | .blocked (.conflict broken bound) =>
      if broken == clause && bound == 48902 then .aboveIndexedCeiling else .invalidFact
  | _ => .invalidFact

/-- Legal ceiling indexed for the year, with the `Art. 489` additional percentage when one is given. The indexed
    level is cut to hundredths where `OUG nr. 52/2026 art. II alin. (2)` says so (`indexedLevel`). -/
private def indexedCeiling (baseLei : Rat) (ctx : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) : Art453AmountStatus :=
  match RoFiscal.Articles.TitleIX_Rem.evalArt491Factor ctx with
  | .value factor =>
      .determined (RoFiscal.Articles.TitleIX_Rem.indexedLevel ctx.fiscalYear (baseLei * factor) * (1 + ctx.hclAdditionalQuotaRate.getD 0))
  | .blocked (.missing _) => .pendingEvidence
  | _ => .notApplicable

private def optFact {α : Type} (v : Option α) (key : FactKey) : List FactKey :=
  if v.isNone then [key] else []

private def indexedCouncilAmountMissing (taxYear : Option Nat) (factor : Option Rat)
    (indexed : Option Bool) (amount : Option Rat) (quota : Option Rat) (amountKey : FactKey) : List FactKey :=
  match taxYear with
  | none =>
      optFact taxYear (FactKey.inputFact "f_tax_year" []) ++ optFact amount amountKey
  | some y =>
      let needed :=
        (if y > 2016 then
          optFact factor (FactKey.inputFact "f_cumulative_index_factor_art491_1" []) ++
          optFact indexed (FactKey.inputFact "f_council_adopted_indexation_art491_1" [])
        else []) ++
        (if indexed != some false then optFact amount amountKey else [])
      if !needed.isEmpty then needed
      else optFact quota (FactKey.inputFact "f_additional_quota_pct_art489_pct" [])

/-!
## 3. Title IX Definitions & Local Tax Catalogue (`Arts. 453, 454`)
-/

inductive Art453_454QueryKind where
  | buildingDefinitionAndUseArt453
  | economicActivityOrDomicileLandArt453
  | localTaxCatalogueArt454
deriving DecidableEq, Repr

inductive Art453BuildingUseCategory where
  | residentialBuildingArt453_f
  | nonResidentialBuildingArt453_e
  | mixedUseBuildingArt453_d
  | annexBuildingArt453_c
  | windTurbineTowerOrFoundationArt453_b
  | notABuildingUnderArt453_b
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

/-- Destination stated by the building permit. It decides the use of a building without any activity
    (`HG 1/2016 Titlul IX pct. 5(4)`, `6(2)`). -/
inductive Art453PermitDestination where
  | residential
  | nonResidential
  | mixed
deriving DecidableEq, Repr

inductive Art454TaxCategory where
  | buildingTaxOrFee_a
  | landTaxOrFee_b
  | vehicleTax_c
  | certificatesEndorsementsPermitsFee_d
  | advertisingFee_e
  | spectacleTax_f
  | specialFees_g
  | otherLocalFees_h
deriving DecidableEq, Repr

inductive Art454GoverningChapter where
  | chapterIIBuildingsArts455_462
  | chapterIIILandArts463_467
  | chapterIVVehiclesArts468_472
  | chapterVCertificatesPermitsArts473_476
  | chapterVIAdvertisingArts477_479
  | chapterVIISpectaclesArts480_483
  | chapterVIIISpecialFeesArt484
  | chapterIXOtherLocalFeesArt486
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art453_454Status where
  | classified
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art453_454DefinitionFacts where
  queryKind : Art453_454QueryKind
  hasWallsAndRoofArt453_b : Option Bool
  hasRoomServingForShelterArt453_b : Option Bool
  keptOnSiteAtLeastOneYearPct2 : Option Bool
  isWindTurbineTowerOrFoundationArt453_b : Option Bool
  locatedOutsideDwellingAsAnnexArt453_c : Option Bool
  usedForResidentialLivingArt453_f : Option Bool
  usedForNonResidentialPurposeArt453_de : Option Bool
  vacantBuildingPermitDestinationPct5_6 : Option Art453PermitDestination
  suppliesGoodsServicesOrWorksOnMarketArt453_a : Option Bool
  publicInstitutionCoreActivityPct1 : Option Bool
  landMatchesDomicileStreetAndPostalNumberArt453_h1 : Option Bool
  localTaxCategoryArt454 : Option Art454TaxCategory
deriving DecidableEq, Repr

structure Art453_454DefinitionResult where
  status : Art453_454Status
  qualifiesAsBuildingArt453_b : Art453BoolStatus
  buildingCategoryArt453 : Art453BuildingUseCategory
  isEconomicActivityArt453_a : Art453BoolStatus
  isDomicileLandArt453_h1 : Art453BoolStatus
  governingTitleIXChapterArt454 : Art454GoverningChapter
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art453_454MissingFacts (f : Art453_454DefinitionFacts) : List FactKey :=
  match f.queryKind with
  | .localTaxCatalogueArt454 =>
      optFact f.localTaxCategoryArt454 (FactKey.inputFact "f_local_tax_category_art454" [])
  | .economicActivityOrDomicileLandArt453 =>
      if f.suppliesGoodsServicesOrWorksOnMarketArt453_a.isSome || f.publicInstitutionCoreActivityPct1.isSome then
        optFact f.suppliesGoodsServicesOrWorksOnMarketArt453_a (FactKey.inputFact "f_supplies_goods_services_or_works_on_market_art453_a" []) ++
        optFact f.publicInstitutionCoreActivityPct1 (FactKey.inputFact "f_public_institution_core_activity_pct1" [])
      else
        optFact f.suppliesGoodsServicesOrWorksOnMarketArt453_a (FactKey.inputFact "f_supplies_goods_services_or_works_on_market_art453_a" []) ++
        optFact f.landMatchesDomicileStreetAndPostalNumberArt453_h1 (FactKey.inputFact "f_land_matches_domicile_street_and_postal_number_art453_h1" [])
  | .buildingDefinitionAndUseArt453 =>
      let conditions := [f.hasWallsAndRoofArt453_b, f.hasRoomServingForShelterArt453_b, f.keptOnSiteAtLeastOneYearPct2]
      if anyRefuted conditions then
        optFact f.isWindTurbineTowerOrFoundationArt453_b (FactKey.inputFact "f_is_wind_turbine_tower_or_foundation_art453_b" [])
      else if anyUnknown conditions then
        optFact f.hasWallsAndRoofArt453_b (FactKey.inputFact "f_has_walls_and_roof_art453_b" []) ++
        optFact f.hasRoomServingForShelterArt453_b (FactKey.inputFact "f_has_room_serving_for_shelter_art453_b" []) ++
        optFact f.keptOnSiteAtLeastOneYearPct2 (FactKey.inputFact "f_kept_on_site_at_least_one_year_pct2" [])
      else if f.locatedOutsideDwellingAsAnnexArt453_c == some true && f.usedForNonResidentialPurposeArt453_de.isNone then
        [FactKey.inputFact "f_used_for_non_residential_purpose_art453_de" []]
      else if f.usedForResidentialLivingArt453_f.isNone || f.usedForNonResidentialPurposeArt453_de.isNone then
        optFact f.usedForResidentialLivingArt453_f (FactKey.inputFact "f_used_for_residential_living_art453_f" []) ++
        optFact f.usedForNonResidentialPurposeArt453_de (FactKey.inputFact "f_used_for_non_residential_purpose_art453_de" [])
      else if f.locatedOutsideDwellingAsAnnexArt453_c.isSome then
        optFact f.vacantBuildingPermitDestinationPct5_6 (FactKey.inputFact "f_vacant_building_permit_destination_pct5_6" [])
      else
        [FactKey.inputFact "f_located_outside_dwelling_as_annex_art453_c" []]

private def buildingAnswer (st : Art453_454Status) (qualifies : Art453BoolStatus)
    (category : Art453BuildingUseCategory) (mf : List FactKey := []) : Art453_454DefinitionResult :=
  { status := st
  , qualifiesAsBuildingArt453_b := qualifies
  , buildingCategoryArt453 := category
  , isEconomicActivityArt453_a := .notApplicable
  , isDomicileLandArt453_h1 := .notApplicable
  , governingTitleIXChapterArt454 :=
      match qualifies with
      | .yes => .chapterIIBuildingsArts455_462
      | .pendingEvidence => .pendingEvidence
      | .no | .notApplicable => .notApplicable
  , missingFacts := mf }

/-- Use of a structure that is a building (`Art. 453(c)-(f)`, `HG 1/2016 Titlul IX pct. 3-6`).
    An annex used for an economic activity is not an annex (pct. 3(2)). A building without any
    activity takes the destination stated by its building permit (pct. 5(4), 6(2)). -/
private def buildingUse (f : Art453_454DefinitionFacts) : Art453BuildingUseCategory :=
  match f.locatedOutsideDwellingAsAnnexArt453_c, f.usedForNonResidentialPurposeArt453_de, f.usedForResidentialLivingArt453_f with
  | some true, some false, _ => .annexBuildingArt453_c
  | some true, none, _ => .pendingEvidence
  | _, some true, some true => .mixedUseBuildingArt453_d
  | _, some true, some false => .nonResidentialBuildingArt453_e
  | _, some false, some true => .residentialBuildingArt453_f
  | some false, some false, some false =>
      match f.vacantBuildingPermitDestinationPct5_6 with
      | some .residential => .residentialBuildingArt453_f
      | some .nonResidential => .nonResidentialBuildingArt453_e
      | some .mixed => .mixedUseBuildingArt453_d
      | none => .pendingEvidence
  | _, _, _ => .pendingEvidence

/-- Evaluates Title IX definitions (`Art. 453(a)-(i)`) and the complete 8-item local tax/fee
    catalogue (`Art. 454(a)-(h)`). A wind turbine tower or its foundation is a building under
    `Art. 453(b)` without walls, roof or rooms, so a structure that lacks them is refused only when
    it is known not to be one. Any other structure must also stay on the same site for at least one
    calendar year (`HG 1/2016 Titlul IX pct. 2`). Activities that serve the purpose of a public
    institution are not economic (`pct. 1(1)`). -/
def evalArt453And454TitleIXDefinitionsAndScope (f : Art453_454DefinitionFacts) : Art453_454DefinitionResult :=
  match f.queryKind with
  | .buildingDefinitionAndUseArt453 =>
      if f.isWindTurbineTowerOrFoundationArt453_b == some true then
        buildingAnswer .classified .yes .windTurbineTowerOrFoundationArt453_b
      else
        let conditions := [f.hasWallsAndRoofArt453_b, f.hasRoomServingForShelterArt453_b, f.keptOnSiteAtLeastOneYearPct2]
        if anyRefuted conditions then
          if f.isWindTurbineTowerOrFoundationArt453_b == some false then
            buildingAnswer .classified .no .notABuildingUnderArt453_b
          else
            buildingAnswer .needsEvidence .pendingEvidence .pendingEvidence (art453_454MissingFacts f)
        else if anyUnknown conditions then
          buildingAnswer .needsEvidence .pendingEvidence .pendingEvidence (art453_454MissingFacts f)
        else
          let category := buildingUse f
          let st := if category == .pendingEvidence then .needsEvidence else .classified
          buildingAnswer st .yes category (if st == .needsEvidence then art453_454MissingFacts f else [])
  | .economicActivityOrDomicileLandArt453 =>
      let economic : Art453BoolStatus :=
        match f.suppliesGoodsServicesOrWorksOnMarketArt453_a, f.publicInstitutionCoreActivityPct1 with
        | some false, _ | _, some true => .no
        | some true, some false => .yes
        | none, none => if f.landMatchesDomicileStreetAndPostalNumberArt453_h1.isSome then .notApplicable else .pendingEvidence
        | _, _ => .pendingEvidence
      let domicile : Art453BoolStatus :=
        match f.landMatchesDomicileStreetAndPostalNumberArt453_h1 with
        | some true => .yes
        | some false => .no
        | none => if economic == .pendingEvidence then .pendingEvidence else .notApplicable
      let st := if economic == .pendingEvidence then .needsEvidence else .classified
      { status := st
      , qualifiesAsBuildingArt453_b := .notApplicable
      , buildingCategoryArt453 := .notApplicable
      , isEconomicActivityArt453_a := economic
      , isDomicileLandArt453_h1 := domicile
      , governingTitleIXChapterArt454 := .notApplicable
      , missingFacts := if st == .needsEvidence then art453_454MissingFacts f else [] }
  | .localTaxCatalogueArt454 =>
      let chapter : Art454GoverningChapter :=
        match f.localTaxCategoryArt454 with
        | none => .pendingEvidence
        | some .buildingTaxOrFee_a => .chapterIIBuildingsArts455_462
        | some .landTaxOrFee_b => .chapterIIILandArts463_467
        | some .vehicleTax_c => .chapterIVVehiclesArts468_472
        | some .certificatesEndorsementsPermitsFee_d => .chapterVCertificatesPermitsArts473_476
        | some .advertisingFee_e => .chapterVIAdvertisingArts477_479
        | some .spectacleTax_f => .chapterVIISpectaclesArts480_483
        | some .specialFees_g => .chapterVIIISpecialFeesArt484
        | some .otherLocalFees_h => .chapterIXOtherLocalFeesArt486
      let st := if f.localTaxCategoryArt454.isNone then .needsEvidence else .classified
      { status := st
      , qualifiesAsBuildingArt453_b := .notApplicable
      , buildingCategoryArt453 := .notApplicable
      , isEconomicActivityArt453_a := .notApplicable
      , isDomicileLandArt453_h1 := .notApplicable
      , governingTitleIXChapterArt454 := chapter
      , missingFacts := if st == .needsEvidence then art453_454MissingFacts f else [] }

/-!
## 4. Vehicle Tax General Rules, Financial Leasing, Budget & Payment Schedule (`Arts. 468 & 472`)
-/

inductive Art468TaxpayerLocationBasis where
  | naturalPersonDomicile
  | legalPersonRegisteredOffice
  | businessEstablishmentWorkPoint
deriving DecidableEq, Repr

inductive Art468BudgetDestination where
  | localBudgetOfDomicile
  | localBudgetOfRegisteredOffice
  | localBudgetOfBusinessEstablishment
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art468DebtorKind where
  | vehicleOwner
  | financialLeasingLesseeArt468_4
  | noneOutsideScopeOrUnregistered
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art472BonusAuthority where
  | localCouncilOutsideBucharest
  | bucharestGeneralCouncilCgmb
  | bucharestSectorCouncil
  | otherAuthority
deriving DecidableEq, Repr

/-- The local council decides outside Bucharest and the General Council decides in Bucharest
    (`Arts. 472(2), 475(4)`). Sector councils and other authorities never qualify. -/
private def councilOrCgmbCompetent (authority : Option Art472BonusAuthority) (inBucharest : Option Bool) : Option Bool :=
  match authority with
  | some .otherAuthority | some .bucharestSectorCouncil => some false
  | some .bucharestGeneralCouncilCgmb => inBucharest
  | some .localCouncilOutsideBucharest => inBucharest.map (!·)
  | none => none

inductive Art468_472Status where
  | singlePaymentDueMarch31Art472_3
  | twoEqualInstalmentsDueArt472_1
  | advancePaymentBonusAppliedArt472_2
  | paidInFullWithoutBonusArt472_2
  | noPaymentDueZeroTax
  | noVehicleTaxDueArt468_1_2
  | invalidBonusAuthorityOrRateArt472_2
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art468_472VehicleGeneralAndPaymentFacts where
  taxYear : Nat
  mustBeRegisteredInRomaniaArt468_1 : Option Bool
  registeredInRomaniaOnPriorDec31Art471_1 : Option Bool
  underFinancialLeasingContractArt468_4 : Option Bool
  taxpayerLocationBasisArt468_3 : Option Art468TaxpayerLocationBasis
  isBucharestMunicipality : Option Bool
  cumulativeSameBudgetVehicleTaxLei : Option Rat
  paidInFullByMarch31 : Option Bool
  councilBonusRatePct : Option Rat
  bonusAdoptingAuthorityArt472_2 : Option Art472BonusAuthority
deriving DecidableEq, Repr

structure Art468_472VehicleGeneralAndPaymentResult where
  status : Art468_472Status
  liableDebtorArt468 : Art468DebtorKind
  budgetDestinationArt468_3 : Art468BudgetDestination
  firstPaymentDeadline : Art453DateStatus
  secondPaymentDeadline : Art453DateStatus
  firstInstalmentOrFullPayableLei : Art453AmountStatus
  secondInstalmentPayableLei : Art453AmountStatus
  bonusDiscountLei : Art453AmountStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art468_472MissingFacts (f : Art468_472VehicleGeneralAndPaymentFacts) : List FactKey :=
  let g1 :=
    optFact f.mustBeRegisteredInRomaniaArt468_1 (FactKey.inputFact "f_must_be_registered_in_romania_art468_1" []) ++
    optFact f.registeredInRomaniaOnPriorDec31Art471_1 (FactKey.inputFact "f_registered_in_romania_on_prior_dec31_art471_1" [])
  if !g1.isEmpty then g1
  else
    let g2 :=
      optFact f.underFinancialLeasingContractArt468_4 (FactKey.inputFact "f_under_financial_leasing_contract_art468_4" []) ++
      optFact f.taxpayerLocationBasisArt468_3 (FactKey.inputFact "f_taxpayer_location_basis_art468_3" []) ++
      optFact f.cumulativeSameBudgetVehicleTaxLei (FactKey.inputFact "f_cumulative_same_budget_vehicle_tax_lei" [])
    if !g2.isEmpty then g2
    else
      let g3 :=
        optFact f.paidInFullByMarch31 (FactKey.inputFact "f_paid_in_full_by_march31" []) ++
        optFact f.councilBonusRatePct (FactKey.inputFact "f_council_bonus_rate_pct" [])
      if !g3.isEmpty then g3
      else
        optFact f.isBucharestMunicipality (FactKey.inputFact "f_is_bucharest_municipality" []) ++
        optFact f.bonusAdoptingAuthorityArt472_2 (FactKey.inputFact "f_bonus_adopting_authority_art472_2" [])

private def noVehiclePayment (st : Art468_472Status) (debtor : Art468DebtorKind)
    (amount : Art453AmountStatus) (mf : List FactKey := []) : Art468_472VehicleGeneralAndPaymentResult :=
  { status := st
  , liableDebtorArt468 := debtor
  , budgetDestinationArt468_3 := .notApplicable
  , firstPaymentDeadline := .notApplicable
  , secondPaymentDeadline := .notApplicable
  , firstInstalmentOrFullPayableLei := amount
  , secondInstalmentPayableLei := amount
  , bonusDiscountLei := .notApplicable
  , missingFacts := mf }

/-- Evaluates `Art. 468(1)-(4)` and `Art. 472(1)-(3)` for one tax year. The owner or lessee on
    31 December of the previous year owes the whole year (`Art. 471(1), (6)(a)`,
    `HG 1/2016 Titlul IX pct. 94`). The tax, the bonus and the instalments are whole lei and a bonus
    above 10% after rounding is rounded down (`pct. 11 lit. n)`). A zero tax has no payment date.
    The bonus facts are needed only when the year is paid in full by the first deadline. `Arts. 468, 472` keep
    their wording through 2025, so a year before `TitleIX_Rem.storedTextFirstYear` is before coverage. -/
def evalArt468To472VehicleTaxLiabilityBudgetAndPayment
    (f : Art468_472VehicleGeneralAndPaymentFacts) : Verdict Art468_472VehicleGeneralAndPaymentResult :=
  if f.taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1)) else
  .value <|
  let negativeTax : Bool :=
    match f.cumulativeSameBudgetVehicleTaxLei with
    | some t => decide (t < 0)
    | none => false
  let annualLei : Option Int := f.cumulativeSameBudgetVehicleTaxLei.map RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei
  if negativeTax then
    noVehiclePayment .invalidInput .notApplicable .notApplicable
  else match f.mustBeRegisteredInRomaniaArt468_1, f.registeredInRomaniaOnPriorDec31Art471_1 with
  | some false, _ | _, some false =>
      noVehiclePayment .noVehicleTaxDueArt468_1_2 .noneOutsideScopeOrUnregistered (.determined 0)
  | some true, some true =>
      if annualLei == some 0 then
        noVehiclePayment .noPaymentDueZeroTax .notApplicable (.determined 0)
      else
        let debtor : Art468DebtorKind :=
          match f.underFinancialLeasingContractArt468_4 with
          | some true => .financialLeasingLesseeArt468_4
          | some false => .vehicleOwner
          | none => .pendingEvidence
        let budget : Art468BudgetDestination :=
          match f.taxpayerLocationBasisArt468_3 with
          | some .naturalPersonDomicile => .localBudgetOfDomicile
          | some .legalPersonRegisteredOffice => .localBudgetOfRegisteredOffice
          | some .businessEstablishmentWorkPoint => .localBudgetOfBusinessEstablishment
          | none => .pendingEvidence
        let answer (st : Art468_472Status) (second : Art453DateStatus)
            (payFirst paySecond bonus : Art453AmountStatus) (mf : List FactKey := []) : Art468_472VehicleGeneralAndPaymentResult :=
          { status := st
          , liableDebtorArt468 := debtor
          , budgetDestinationArt468_3 := budget
          , firstPaymentDeadline := cpfAdjustedDateOutcome (ymd (f.taxYear : Int) 3 31)
          , secondPaymentDeadline := second
          , firstInstalmentOrFullPayableLei := payFirst
          , secondInstalmentPayableLei := paySecond
          , bonusDiscountLei := bonus
          , missingFacts := mf }
        let needs := answer .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence .pendingEvidence (art468_472MissingFacts f)
        let refusedBonus := answer .invalidBonusAuthorityOrRateArt472_2 .notApplicable .notApplicable .notApplicable .notApplicable
        match f.underFinancialLeasingContractArt468_4, f.taxpayerLocationBasisArt468_3, annualLei with
        | some _, some _, some total =>
            let full (st : Art468_472Status) (bonus : Int) :=
              answer st .notApplicable (.determined ((total - bonus : Int) : Rat)) (.determined 0) (.determined (bonus : Rat))
            let schedule :=
              if total ≤ 50 then full .singlePaymentDueMarch31Art472_3 0
              else
                answer .twoEqualInstalmentsDueArt472_1 (cpfAdjustedDateOutcome (ymd (f.taxYear : Int) 9 30))
                  (.determined (((total + 1) / 2 : Int) : Rat)) (.determined ((total / 2 : Int) : Rat)) (.determined 0)
            match f.paidInFullByMarch31, f.councilBonusRatePct with
            | some false, _ | none, none => schedule
            | none, some rate => if rate == 0 then schedule else needs
            | some true, none => needs
            | some true, some rate =>
                if rate < 0 || 10 < rate then refusedBonus
                else if rate == 0 then full .paidInFullWithoutBonusArt472_2 0
                else match councilOrCgmbCompetent f.bonusAdoptingAuthorityArt472_2 f.isBucharestMunicipality with
                | some true => full .advancePaymentBonusAppliedArt472_2 (RoFiscal.Articles.TitleIX_X.bonusLei total (rate / 100))
                | some false => refusedBonus
                | none => needs
        | _, _, _ => needs
  | _, _ =>
      { noVehiclePayment .needsEvidence .pendingEvidence .pendingEvidence (art468_472MissingFacts f) with
        budgetDestinationArt468_3 := .pendingEvidence
        firstPaymentDeadline := .pendingEvidence
        secondPaymentDeadline := .pendingEvidence
        bonusDiscountLei := .pendingEvidence }

/-!
## 5. Heavy Freight Vehicles (`Art. 470(5)`) & Articulated / Road-Train Combinations (`Art. 470(6)`) + Doc Basis (`Art. 470(9)`)
-/

inductive Art470HeavyConfig where
  | rigid2AxlesArt470_5
  | rigid3AxlesArt470_5
  | rigid4AxlesArt470_5
  | combo2Plus1AxlesArt470_6
  | combo2Plus2AxlesArt470_6
  | combo2Plus3AxlesArt470_6
  | combo3Plus2AxlesArt470_6
  | combo3Plus3AxlesArt470_6
deriving DecidableEq, Repr

/-- Suspension of the driving axles. Without a document that proves it, the vehicle is taxed in the
    column for other systems (`HG 1/2016 Titlul IX pct. 117`). -/
inductive Art470DrivingAxleSuspension where
  | pneumaticOrRecognizedEquivalent
  | otherSuspensionSystem
  | noSuspensionDocumentPct117
deriving DecidableEq, Repr

inductive Art470DocBasis where
  | vehicleIdentityCardCiv
  | purchaseInvoice
  | otherSimilarDocument
  | missingDocument
deriving DecidableEq, Repr

inductive Art470TableStatus where
  | statutoryBaseTaxDetermined
  | indexedAnnualTaxDetermined
  | massBelowConfigurationMinimum
  | missingStatutoryDocumentArt470_9
  | outsideReviewedTaxYears
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art470HeavyFreightFacts where
  axleConfiguration : Art470HeavyConfig
  grossAuthorizedMassTonnes : Rat
  drivingAxleSuspension : Option Art470DrivingAxleSuspension
  massSupportingDocumentArt470_9 : Option Art470DocBasis
  taxYear : Option Nat
  councilIndexedTableAmountLeiArt491_3 : Option Rat
  additionalQuotaPctArt489 : Option Rat
deriving DecidableEq, Repr

structure Art470HeavyFreightResult where
  status : Art470TableStatus
  statutoryBaseAnnualTaxLei : Art453AmountStatus
  indexedAnnualTaxLei : Art453AmountStatus
  documentBasisVerifiedArt470_9 : Art453BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Exact statutory base table lookup for `Art. 470(5)` and `Art. 470(6)` returning `(pneumatic, other)` in lei/year. -/
private def heavyFreightTableLei (cfg : Art470HeavyConfig) (m : Rat) : Option (Rat × Rat) :=
  match cfg with
  | .rigid2AxlesArt470_5 =>
      if m < 12 then none
      else if m < 13 then some (0, 142)
      else if m < 14 then some (142, 395)
      else if m < 15 then some (395, 555)
      else some (555, 1257)
  | .rigid3AxlesArt470_5 =>
      if m < 15 then none
      else if m < 17 then some (142, 248)
      else if m < 19 then some (248, 509)
      else if m < 21 then some (509, 661)
      else if m < 23 then some (661, 1019)
      else some (1019, 1583)
  | .rigid4AxlesArt470_5 =>
      if m < 23 then none
      else if m < 25 then some (661, 670)
      else if m < 27 then some (670, 1046)
      else if m < 29 then some (1046, 1661)
      else some (1661, 2464)
  | .combo2Plus1AxlesArt470_6 =>
      if m < 12 then none
      else if m < 16 then some (0, 0)
      else if m < 18 then some (0, 64)
      else if m < 20 then some (64, 147)
      else if m < 22 then some (147, 344)
      else if m < 23 then some (344, 445)
      else if m < 25 then some (445, 803)
      else some (803, 1408)
  | .combo2Plus2AxlesArt470_6 =>
      if m < 23 then none
      else if m < 25 then some (138, 321)
      else if m < 26 then some (321, 528)
      else if m < 28 then some (528, 775)
      else if m < 29 then some (775, 936)
      else if m < 31 then some (936, 1537)
      else if m < 33 then some (1537, 2133)
      else some (2133, 3239)
  | .combo2Plus3AxlesArt470_6 =>
      if m < 36 then none
      else if m < 38 then some (1698, 2363)
      else some (2363, 3211)
  | .combo3Plus2AxlesArt470_6 =>
      if m < 36 then none
      else if m < 38 then some (1500, 2083)
      else if m < 40 then some (2083, 2881)
      else some (2881, 4262)
  | .combo3Plus3AxlesArt470_6 =>
      if m < 36 then none
      else if m < 38 then some (853, 1032)
      else if m < 40 then some (1032, 1542)
      else some (1542, 2454)

/-- Annual tax after the `Art. 489` additional percentage, in whole lei (`HG 1/2016 Titlul IX
    pct. 11 lit. n)`). `none` marks a percentage outside the limit of that year. -/
private def withAdditionalQuota (amountLei : Rat) (quotaPct : Option Rat) (year : Nat) : Option Rat :=
  if quotaPct.getD 0 == 0 then some (RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei amountLei : Rat)
  else match RoFiscal.Articles.TitleIX_Rem.evalArt489SurchargePayable amountLei (quotaPct.getD 0 / 100) year with
  | .value claim => some (claim.payableLei : Rat)
  | _ => none

/-- Evaluates `Art. 470(5)` (rigid heavy freight), `Art. 470(6)` (articulated and road-train
    combinations) and `Art. 470(9)` documentary establishment of the authorized gross mass.
    Without a tax year it returns the amount printed in the Code. With a tax year it returns the tax
    of that year from the row amount that the council approved after the euro indexation
    (`Art. 491(2)-(3)`). A row of 0 lei stays 0 lei. -/
private def art470HeavyMissingFacts (f : Art470HeavyFreightFacts) : List FactKey :=
  let g1 :=
    optFact f.massSupportingDocumentArt470_9 (FactKey.inputFact "f_mass_supporting_document_art470_9" []) ++
    optFact f.drivingAxleSuspension (FactKey.inputFact "f_driving_axle_suspension" [])
  if !g1.isEmpty then g1
  else optFact f.councilIndexedTableAmountLeiArt491_3 (FactKey.inputFact "f_council_indexed_table_amount_lei_art491_3_lei" [])

private def assessHeavyFreight (f : Art470HeavyFreightFacts) : Art470HeavyFreightResult :=
  let answer (st : Art470TableStatus) (base indexed : Art453AmountStatus) (doc : Art453BoolStatus)
      (mf : List FactKey := []) : Art470HeavyFreightResult :=
    { status := st, statutoryBaseAnnualTaxLei := base, indexedAnnualTaxLei := indexed,
      documentBasisVerifiedArt470_9 := doc, missingFacts := mf }
  if f.grossAuthorizedMassTonnes ≤ 0 then
    answer .invalidInput .notApplicable .notApplicable .notApplicable
  else match heavyFreightTableLei f.axleConfiguration f.grossAuthorizedMassTonnes with
  | none => answer .massBelowConfigurationMinimum .notApplicable .notApplicable .notApplicable
  | some (pneumatic, other) =>
      let base : Option Rat :=
        if pneumatic == other then some other
        else match f.drivingAxleSuspension with
        | some .pneumaticOrRecognizedEquivalent => some pneumatic
        | some .otherSuspensionSystem | some .noSuspensionDocumentPct117 => some other
        | none => none
      match f.massSupportingDocumentArt470_9, base with
      | some .missingDocument, _ => answer .missingStatutoryDocumentArt470_9 .notApplicable .notApplicable .no
      | none, _ => answer .needsEvidence .pendingEvidence .pendingEvidence .pendingEvidence (art470HeavyMissingFacts f)
      | some _, none => answer .needsEvidence .pendingEvidence .pendingEvidence .yes (art470HeavyMissingFacts f)
      | some _, some lei =>
          match f.taxYear with
          | none => answer .statutoryBaseTaxDetermined (.determined lei) .notApplicable .yes
          | some year =>
              if lei == 0 then answer .indexedAnnualTaxDetermined (.determined 0) (.determined 0) .yes
              else match f.councilIndexedTableAmountLeiArt491_3 with
              | none => answer .needsEvidence (.determined lei) .pendingEvidence .yes (art470HeavyMissingFacts f)
              | some approved =>
                  match if approved ≤ 0 then none else withAdditionalQuota approved f.additionalQuotaPctArt489 year with
                  | some due => answer .indexedAnnualTaxDetermined (.determined lei) (.determined due) .yes
                  | none => answer .invalidInput .notApplicable .notApplicable .notApplicable

/-- The heavy freight tax of `Art. 470(5), (6)` for a tax year. The tables are in force from 1 January 2018
    (`OUG nr. 79/2017 art. I pct. 94-95`) and the corpus from `TitleIX_Rem.storedTextFirstYear`, so an
    earlier year is before coverage. An additional percentage is capped by `TitleIX_Rem.art489MaxQuotaForYear`. -/
def evalArt470HeavyFreightAndCombinationsTax (f : Art470HeavyFreightFacts) : Verdict Art470HeavyFreightResult :=
  match f.taxYear with
  | some year =>
      if year < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear then
        .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1))
      else .value (assessHeavyFreight f)
  | none => .value (assessHeavyFreight f)

/-!
## 6. Watercraft Tax (`Art. 470(8)`) & Documentary Basis (`Art. 470(9)`)
-/

inductive Art470WatercraftCategory where
  | fishingOrPersonalRowboat_1
  | otherNonMotorizedBoat_2
  | motorBoat_3
  | sportAndLeisureVessel_4
  | personalWatercraftJetSki_5
  | tugOrPusherByHorsepower_6
  | shipPer1000Tdw_7
  | fluvialBargeOrScowByCapacity_8
deriving DecidableEq, Repr

structure Art470WatercraftFacts where
  watercraftCategory : Art470WatercraftCategory
  adoptedSportVesselTaxLei : Option Rat
  horsepowerCp : Option Nat
  deadweightTonnesTdw : Option Nat
  loadingCapacityTonnes : Option Rat
  supportingDocumentArt470_9 : Option Art470DocBasis
  taxYear : Option Nat
  cumulativeIndexFactorArt491_1 : Option Rat
  councilAdoptedIndexationArt491_1 : Option Bool
  additionalQuotaPctArt489 : Option Rat
deriving DecidableEq, Repr

structure Art470WatercraftResult where
  status : Art470TableStatus
  statutoryBaseAnnualTaxLei : Art453AmountStatus
  indexedAnnualTaxLei : Art453AmountStatus
  documentBasisVerifiedArt470_9 : Art453BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art470WatercraftMissingFacts (f : Art470WatercraftFacts) : List FactKey :=
  let sizeMissing : Option (List FactKey) :=
    match f.watercraftCategory with
    | .tugOrPusherByHorsepower_6 =>
        if f.horsepowerCp.isNone || f.supportingDocumentArt470_9.isNone then
          some (optFact f.horsepowerCp (FactKey.inputFact "f_horsepower_cp" []) ++
            optFact f.supportingDocumentArt470_9 (FactKey.inputFact "f_supporting_document_art470_9" []))
        else none
    | .shipPer1000Tdw_7 =>
        if f.deadweightTonnesTdw.isNone || f.supportingDocumentArt470_9.isNone then
          some (optFact f.deadweightTonnesTdw (FactKey.inputFact "f_deadweight_tonnes_tdw" []) ++
            optFact f.supportingDocumentArt470_9 (FactKey.inputFact "f_supporting_document_art470_9" []))
        else none
    | .fluvialBargeOrScowByCapacity_8 =>
        if f.loadingCapacityTonnes.isNone || f.supportingDocumentArt470_9.isNone then
          some (optFact f.loadingCapacityTonnes (FactKey.inputFact "f_loading_capacity_tonnes" []) ++
            optFact f.supportingDocumentArt470_9 (FactKey.inputFact "f_supporting_document_art470_9" []))
        else none
    | _ => none
  match sizeMissing with
  | some ms => ms
  | none =>
      if f.watercraftCategory == .sportAndLeisureVessel_4 then
        indexedCouncilAmountMissing f.taxYear f.cumulativeIndexFactorArt491_1
          f.councilAdoptedIndexationArt491_1 f.adoptedSportVesselTaxLei f.additionalQuotaPctArt489
          (FactKey.inputFact "f_adopted_sport_vessel_tax_lei" [])
      else
        optFact f.cumulativeIndexFactorArt491_1 (FactKey.inputFact "f_cumulative_index_factor_art491_1" [])

/-- Row of the `Art. 470(8)` table for one vessel. -/
private inductive WatercraftRow where
  | fixed (lei : Rat)
  | councilBand
  | unknownSize
  | invalidSize

private def watercraftRow (f : Art470WatercraftFacts) : WatercraftRow :=
  match f.watercraftCategory with
  | .fishingOrPersonalRowboat_1 => .fixed 21
  | .otherNonMotorizedBoat_2 => .fixed 56
  | .motorBoat_3 | .personalWatercraftJetSki_5 => .fixed 210
  | .sportAndLeisureVessel_4 => .councilBand
  | .tugOrPusherByHorsepower_6 =>
      match f.horsepowerCp with
      | none => .unknownSize
      | some cp =>
          if cp == 0 then .invalidSize
          else .fixed (if cp ≤ 500 then 559 else if cp ≤ 2000 then 909 else if cp ≤ 4000 then 1398 else 2237)
  | .shipPer1000Tdw_7 =>
      match f.deadweightTonnesTdw with
      | none => .unknownSize
      | some tdw => if tdw == 0 then .invalidSize else .fixed ((((tdw + 999) / 1000 : Nat) : Rat) * 182)
  | .fluvialBargeOrScowByCapacity_8 =>
      match f.loadingCapacityTonnes with
      | none => .unknownSize
      | some cap =>
          if cap ≤ 0 then .invalidSize
          else .fixed (if cap ≤ 1500 then 182 else if cap ≤ 3000 then 280 else 490)

/-- Evaluates all 8 watercraft rows of `Art. 470(8)`. Rows 6-8 depend on power or capacity and need
    the document that states it (`Art. 470(9)`); rows 1-5 do not. Without a tax year the fixed rows
    return the amount printed in the Code. With a tax year the amounts and the `0-1,119 lei` band are
    indexed with the cumulative factor of `Art. 491(1)` (2016 is the base year). River passenger
    vessels follow row 7 (`HG 1/2016 Titlul IX pct. 98`). A tax year before
    `TitleIX_Rem.storedTextFirstYear` is before coverage, tested first. -/
def evalArt470WatercraftAndDocBasisTax (f : Art470WatercraftFacts) : Verdict Art470WatercraftResult :=
  if f.taxYear.any (· < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear) then .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear 1 1)) else
  .value <|
  let answer (st : Art470TableStatus) (base indexed : Art453AmountStatus) (doc : Art453BoolStatus)
      (mf : List FactKey := []) : Art470WatercraftResult :=
    { status := st, statutoryBaseAnnualTaxLei := base, indexedAnnualTaxLei := indexed,
      documentBasisVerifiedArt470_9 := doc, missingFacts := mf }
  let sized : Bool :=
    match f.watercraftCategory with
    | .tugOrPusherByHorsepower_6 | .shipPer1000Tdw_7 | .fluvialBargeOrScowByCapacity_8 => true
    | _ => false
  let doc : Art453BoolStatus :=
    if !sized then .notApplicable
    else match f.supportingDocumentArt470_9 with
    | none => .pendingEvidence
    | some .missingDocument => .no
    | some _ => .yes
  let context (year : Nat) : RoFiscal.Articles.TitleIX_Rem.LocalTaxContext :=
    { fiscalYear := year
    , cumulativeIndexFactor := f.cumulativeIndexFactorArt491_1
    , hclAdoptedIndexation := f.councilAdoptedIndexationArt491_1
    , hclAdditionalQuotaRate := f.additionalQuotaPctArt489.map (· / 100) }
  if doc == .no then answer .missingStatutoryDocumentArt470_9 .notApplicable .notApplicable .no
  else match watercraftRow f, doc with
  | .invalidSize, _ => answer .invalidInput .notApplicable .notApplicable .notApplicable
  | .unknownSize, _ | _, .pendingEvidence => answer .needsEvidence .pendingEvidence .pendingEvidence doc (art470WatercraftMissingFacts f)
  | .councilBand, _ =>
      match f.taxYear with
      | none => answer .needsEvidence .notApplicable .pendingEvidence doc (art470WatercraftMissingFacts f)
      | some year =>
          match localFeeStep 47080 (RoFiscal.Articles.TitleIX_Rem.roundFinalClaimLei
              (RoFiscal.Articles.TitleIX_Rem.evalIndexedCappedRate 47080 1119 (context year) f.adoptedSportVesselTaxLei)) with
          | .due lei => answer .indexedAnnualTaxDetermined .notApplicable (.determined lei) doc
          | .needsEvidence => answer .needsEvidence .notApplicable .pendingEvidence doc (art470WatercraftMissingFacts f)
          | .outsideReviewedTaxYears => answer .outsideReviewedTaxYears .notApplicable .notApplicable doc
          | .aboveIndexedCeiling | .invalidFact => answer .invalidInput .notApplicable .notApplicable doc
  | .fixed lei, _ =>
      match f.taxYear with
      | none => answer .statutoryBaseTaxDetermined (.determined lei) .notApplicable doc
      | some year =>
          match RoFiscal.Articles.TitleIX_Rem.evalArt491Factor (context year) with
          | .value factor =>
              match withAdditionalQuota (RoFiscal.Articles.TitleIX_Rem.indexedLevel year (lei * factor)) f.additionalQuotaPctArt489 year with
              | some due => answer .indexedAnnualTaxDetermined (.determined lei) (.determined due) doc
              | none => answer .invalidInput .notApplicable .notApplicable doc
          | .blocked (.missing _) => answer .needsEvidence (.determined lei) .pendingEvidence doc (art470WatercraftMissingFacts f)
          | .blocked (.outOfScope _) | .blocked (.beforeCoverage _) =>
              answer .outsideReviewedTaxYears .notApplicable .notApplicable doc
          | _ => answer .invalidInput .notApplicable .notApplicable doc

/-!
## 7. Vehicle Exemptions & Annual Disability Month-Proration (`Arts. 469(1),(2),(2^1)-(2^3),(3)`)
-/

inductive Art469Route where
  | publicPassengerTransportArt469_1_b
  | disabilityAnnualUnder2000CmcArt469_2_1To2_3
  | optionalLocalCouncilArt469_2_3
deriving DecidableEq, Repr

inductive Art469DisabilityGrade where
  | severe50PctArt469_2_1
  | accentuated25PctArt469_2_2
deriving DecidableEq, Repr

inductive Art469OptionalGround where
  | agriculturalVehicle_a
  | deltaOrIslandPassengerVesselMax50Pct_b
  | testamentaryCulturalFoundation_c
  | freeSocialServicesOrg_d
deriving DecidableEq, Repr

inductive Art469Status where
  | fullExemption
  | reductionApplied
  | reliefNotApplicableOrDenied
  | noCylinderCapacityReliefUnsettled
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

/-- `documentFiling` is asked for the exemption of `Art. 469(1)(b)` from 2027 only (`Art. 469(1^1)`). -/
structure Art469VehicleExemptionFacts where
  route : Art469Route
  taxYear : Nat
  isLegalPersonOwner : Option Bool
  usedForUrbanOrSuburbanPublicTransport : Option Bool
  extraUrbanPublicTariffApplies : Option Bool
  disabilityGrade : Option Art469DisabilityGrade
  engineCapacityCmc : Option Nat
  isChosenSingleVehicle : Option Bool
  ownedByDisabledOrActiveLegalRep : Option Bool
  validDocsOnPriorDec31 : Option Bool
  firstFilingMonthInCurrentYear : Option Nat
  optionalGround : Option Art469OptionalGround
  councilResolutionAdopted : Option Bool
  councilResolutionYear : Option Nat
  councilReductionRatePct : Option Rat
  supportingDocsFiledTimely : Option Bool
  priorYearTaxPaidTimely : Option Bool
  stateAidCompliantIfLegalPerson : Option Bool
  costBenefitAnalysisAndCriteriaArt489_1_1 : Option Bool
  councilReliefDurationYearsArt489_1_1 : Option Nat
  secondYearReliefMaintainedArt489_1_1 : Option Bool
  withinFivePercentCapOrExemptArt489_1_3_4 : Option Bool
  documentFiling : Option RoFiscal.Articles.TitleIX_X.ExemptionDocumentFilingKind := none
deriving DecidableEq, Repr

structure Art469VehicleExemptionResult where
  status : Art469Status
  annualTaxableMultiplier : Art453RatioStatus
  eligibleMonthsInTaxYear : Option Nat
  effectiveFromYear : Art453YearStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

/-- Whether `Art. 469(1^1)` governs the documents of the tax year. -/
private def isGovernedByArt469_1_1 (f : Art469VehicleExemptionFacts) : Bool :=
  decide (RoFiscal.Articles.TitleIX_X.exemptionDocumentsFirstYear ≤ f.taxYear)

/-- `Art. 469(1^1)`, second sentence: no documents are filed for the year by a person exempt before on documents
    still valid, or where the law asks for none. -/
private def isExemptWithoutFiling (f : Art469VehicleExemptionFacts) : Bool :=
  isGovernedByArt469_1_1 f && f.documentFiling.any (fun filing => filing == .coveredByEarlierExemption || filing == .notRequiredByLaw)

/-- `Art. 469(1^1)`, first sentence: the owner filed no documents valid for the year by the first payment term. -/
private def hasNoValidDocuments (f : Art469VehicleExemptionFacts) : Bool :=
  isGovernedByArt469_1_1 f && f.documentFiling == some .noValidDocumentsFiled

private def art469MissingFacts (f : Art469VehicleExemptionFacts) : List FactKey :=
  match f.route with
  | .publicPassengerTransportArt469_1_b =>
      if f.isLegalPersonOwner.isNone || (f.usedForUrbanOrSuburbanPublicTransport.isNone && f.extraUrbanPublicTariffApplies != some true) then
        optFact f.isLegalPersonOwner (FactKey.inputFact "f_is_legal_person_owner" []) ++
        (if f.extraUrbanPublicTariffApplies == some true then [] else optFact f.usedForUrbanOrSuburbanPublicTransport (FactKey.inputFact "f_used_for_urban_or_suburban_public_transport" []))
      else if f.usedForUrbanOrSuburbanPublicTransport != some true && f.extraUrbanPublicTariffApplies.isNone then
        [FactKey.inputFact "f_extra_urban_public_tariff_applies" []]
      else if isExemptWithoutFiling f || hasNoValidDocuments f then []
      else
        (if isGovernedByArt469_1_1 f then
          optFact f.documentFiling (FactKey.inputFact "f_document_filing" [])
        else []) ++
        optFact f.validDocsOnPriorDec31 (FactKey.inputFact "f_valid_docs_on_prior_dec31" []) ++
        optFact f.supportingDocsFiledTimely (FactKey.inputFact "f_supporting_docs_filed_timely" [])
  | .disabilityAnnualUnder2000CmcArt469_2_1To2_3 =>
      let g1 :=
        optFact f.disabilityGrade (FactKey.inputFact "f_disability_grade" []) ++
        optFact f.engineCapacityCmc (FactKey.inputFact "f_engine_capacity_cmc" []) ++
        optFact f.isChosenSingleVehicle (FactKey.inputFact "f_is_chosen_single_vehicle" []) ++
        optFact f.ownedByDisabledOrActiveLegalRep (FactKey.inputFact "f_owned_by_disabled_or_active_legal_rep" [])
      if !g1.isEmpty then g1
      else if f.validDocsOnPriorDec31.isSome then
        optFact f.firstFilingMonthInCurrentYear (FactKey.inputFact "f_first_filing_month_in_current_year" [])
      else
        [FactKey.inputFact "f_valid_docs_on_prior_dec31" []]
  | .optionalLocalCouncilArt469_2_3 =>
      let g1 :=
        optFact f.optionalGround (FactKey.inputFact "f_optional_ground" []) ++
        optFact f.councilResolutionAdopted (FactKey.inputFact "f_council_resolution_adopted" [])
      if !g1.isEmpty then g1
      else
        let g2 :=
          optFact f.councilResolutionYear (FactKey.inputFact "f_council_resolution_year" []) ++
          optFact f.councilReductionRatePct (FactKey.inputFact "f_council_reduction_rate_pct" []) ++
          optFact f.supportingDocsFiledTimely (FactKey.inputFact "f_supporting_docs_filed_timely" []) ++
          optFact f.priorYearTaxPaidTimely (FactKey.inputFact "f_prior_year_tax_paid_timely" []) ++
          optFact f.validDocsOnPriorDec31 (FactKey.inputFact "f_valid_docs_on_prior_dec31" []) ++
          (if f.optionalGround == some .agriculturalVehicle_a then
            optFact f.isLegalPersonOwner (FactKey.inputFact "f_is_legal_person_owner" []) ++
            (if f.isLegalPersonOwner == some true then optFact f.stateAidCompliantIfLegalPerson (FactKey.inputFact "f_state_aid_compliant_if_legal_person" []) else [])
          else [])
        if !g2.isEmpty then g2
        else
          optFact f.costBenefitAnalysisAndCriteriaArt489_1_1 (FactKey.inputFact "f_cost_benefit_analysis_and_criteria_art489_1_1" []) ++
          optFact f.councilReliefDurationYearsArt489_1_1 (FactKey.inputFact "f_council_relief_duration_years_art489_1_1" []) ++
          optFact f.withinFivePercentCapOrExemptArt489_1_3_4 (FactKey.inputFact "f_within_five_percent_cap_or_exempt_art489_1_3_4" []) ++
          (if f.councilResolutionYear.map (· + 2) == some f.taxYear then
            optFact f.secondYearReliefMaintainedArt489_1_1 (FactKey.inputFact "f_second_year_relief_maintained_art489_1_1" [])
          else [])

private def withoutVehicleRelief (st : Art469Status) : Art469VehicleExemptionResult :=
  { status := st, annualTaxableMultiplier := .notApplicable, eligibleMonthsInTaxYear := none,
    effectiveFromYear := .notApplicable, missingFacts := [] }

private def vehicleReliefDenied (effective : Art453YearStatus := .notApplicable) : Art469VehicleExemptionResult :=
  { status := .reliefNotApplicableOrDenied, annualTaxableMultiplier := .determined 1,
    eligibleMonthsInTaxYear := some 0, effectiveFromYear := effective, missingFacts := [] }

private def vehicleReliefPending (mf : List FactKey) (effective : Art453YearStatus := .pendingEvidence) : Art469VehicleExemptionResult :=
  { status := .needsEvidence, annualTaxableMultiplier := .pendingEvidence,
    eligibleMonthsInTaxYear := none, effectiveFromYear := effective, missingFacts := mf }

/-- Relief of `reduction` (`1` = exemption) for `months` of the tax year. -/
private def vehicleReliefFor (reduction : Rat) (months effectiveYear : Nat) : Art469VehicleExemptionResult :=
  let multiplier : Rat := 1 - reduction * ((months : Rat) / 12)
  { status := if multiplier == 0 then .fullExemption else .reductionApplied
  , annualTaxableMultiplier := .determined multiplier
  , eligibleMonthsInTaxYear := some months
  , effectiveFromYear := .determined effectiveYear
  , missingFacts := [] }

/-- The first tax year of the stored reliefs. `Legea nr. 239/2025 art. XII pct. 40-42` rewrote
    `Art. 469(1)-(3)` from 1 January 2026, and `OUG nr. 9/2026 art. VII pct. 5` added `Art. 469(2^1)-(2^3)`. -/
def vehicleReliefFirstCoveredYear : Nat := 2026

/-- For a tax year from `vehicleReliefFirstCoveredYear`: `Art. 469(1)(b)` public passenger transport, the
    disability reduction of `Art. 469(2^1)-(2^3)` (OUG 9/2026) and the council relief of `Art. 469(2)-(3)`.
    - Public transport needs documents valid on the previous 31 December and filed in time: during
      the previous year for 2026 (`HG 1/2016 Titlul IX pct. 102, 104`), by the first payment date from
      2027, unless they need not be filed for the year (`Art. 469(1^1)`, OUG 54/2026).
    - The disability reduction tests a cylinder capacity below 2,000 cmc. The text does not settle a
      vehicle without cylinders, so 0 cmc has its own outcome.
    - Council relief starts on 1 January after the year of the decision, lasts at most 2 years, needs
      the cost-benefit analysis, criteria and 5% limit of `Art. 489^1`, and continues in the second
      year only when the interim review maintains it. -/
private def vehicleReliefOfCoveredYear (f : Art469VehicleExemptionFacts) : Art469VehicleExemptionResult :=
  let badRate : Bool :=
    match f.councilReductionRatePct with
    | some r => decide (r ≤ 0) || decide (100 < r) ||
        (f.optionalGround == some .deltaOrIslandPassengerVesselMax50Pct_b && decide (50 < r))
    | none => false
  let badMonth : Bool :=
    match f.firstFilingMonthInCurrentYear with
    | some m => m == 0 || m > 12
    | none => false
  let badResolution : Bool :=
    (match f.councilResolutionYear with | some y => decide (y < 2016) | none => false) ||
    (match f.councilReliefDurationYearsArt489_1_1 with | some d => d == 0 || d > 2 | none => false)
  if badRate || badMonth || badResolution then withoutVehicleRelief .invalidInput
  else match f.route with
  | .publicPassengerTransportArt469_1_b =>
      let publicTransport : Option Bool :=
        match f.usedForUrbanOrSuburbanPublicTransport, f.extraUrbanPublicTariffApplies with
        | some true, _ | _, some true => some true
        | some false, some false => some false
        | _, _ => none
      let documents :=
        if isExemptWithoutFiling f then [] else if hasNoValidDocuments f then [some false]
        else [f.validDocsOnPriorDec31, f.supportingDocsFiledTimely]
      let conditions := [f.isLegalPersonOwner, publicTransport] ++ documents
      if anyRefuted [f.isLegalPersonOwner, publicTransport] then vehicleReliefDenied
      else if anyRefuted documents then
        if isGovernedByArt469_1_1 f && f.documentFiling.isNone then vehicleReliefPending (art469MissingFacts f)
        else vehicleReliefDenied
      else if anyUnknown conditions then vehicleReliefPending (art469MissingFacts f)
      else vehicleReliefFor 1 12 f.taxYear
  | .disabilityAnnualUnder2000CmcArt469_2_1To2_3 =>
      let belowCapacity : Option Bool := f.engineCapacityCmc.map fun cmc => decide (cmc < 2000)
      if anyRefuted [belowCapacity, f.isChosenSingleVehicle, f.ownedByDisabledOrActiveLegalRep] then vehicleReliefDenied
      else if f.engineCapacityCmc == some 0 then withoutVehicleRelief .noCylinderCapacityReliefUnsettled
      else match f.disabilityGrade, f.engineCapacityCmc, f.isChosenSingleVehicle, f.ownedByDisabledOrActiveLegalRep with
      | some grade, some _, some _, some _ =>
          let reduction : Rat := match grade with | .severe50PctArt469_2_1 => (1 : Rat) / 2 | .accentuated25PctArt469_2_2 => (1 : Rat) / 4
          match f.firstFilingMonthInCurrentYear, f.validDocsOnPriorDec31 with
          | some m, _ =>
              if m == 12 then vehicleReliefDenied (.determined (f.taxYear + 1))
              else vehicleReliefFor reduction (12 - m) f.taxYear
          | none, some true => vehicleReliefFor reduction 12 f.taxYear
          | none, _ => vehicleReliefPending (art469MissingFacts f)
      | _, _, _, _ => vehicleReliefPending (art469MissingFacts f)
  | .optionalLocalCouncilArt469_2_3 =>
      let firstYear : Option Nat := f.councilResolutionYear.map (· + 1)
      let effective : Art453YearStatus := match firstYear with | some y => .determined y | none => .notApplicable
      let withinPeriod : Option Bool :=
        match firstYear, f.councilReliefDurationYearsArt489_1_1 with
        | some y, some d => some (decide (y ≤ f.taxYear) && decide (f.taxYear < y + d))
        | some y, none => if f.taxYear < y || y + 2 ≤ f.taxYear then some false else none
        | none, _ => none
      let secondYear : Option Bool :=
        if firstYear.map (· + 1) == some f.taxYear then f.secondYearReliefMaintainedArt489_1_1 else some true
      let stateAid : Option Bool :=
        if f.optionalGround == some .agriculturalVehicle_a then
          match f.isLegalPersonOwner with
          | some false => some true
          | some true => f.stateAidCompliantIfLegalPerson
          | none => none
        else some true
      let conditions := [f.councilResolutionAdopted, withinPeriod, f.supportingDocsFiledTimely, f.priorYearTaxPaidTimely,
        f.validDocsOnPriorDec31, f.costBenefitAnalysisAndCriteriaArt489_1_1, f.withinFivePercentCapOrExemptArt489_1_3_4,
        secondYear, stateAid]
      if anyRefuted conditions then vehicleReliefDenied effective
      else if anyUnknown conditions then vehicleReliefPending (art469MissingFacts f)
      else match f.optionalGround, f.councilReductionRatePct, firstYear with
      | some _, some rate, some y => vehicleReliefFor (rate / 100) 12 y
      | _, _, _ => vehicleReliefPending (art469MissingFacts f)

/-- The vehicle tax relief of a tax year (`Art. 469`). A year before `vehicleReliefFirstCoveredYear` is before
    coverage. -/
def evalArt469VehicleExemptionsAndDisabilityAnnual (f : Art469VehicleExemptionFacts) :
    Verdict Art469VehicleExemptionResult :=
  if f.taxYear < vehicleReliefFirstCoveredYear then
    .blocked (.beforeCoverage (ymd vehicleReliefFirstCoveredYear 1 1))
  else .value (vehicleReliefOfCoveredYear f)

/-!
## 8. Certificates, Permits, Drilling/Excavation, HORECA Governance & Exemptions (`Arts. 473–476`)
-/

inductive Art473_476CheckKind where
  | buildingPermit1PctAndDeadlinesArt473_474_6_7
  | drillingExcavationInitialAndRegArt474_10_11
  | horecaGovernanceAndMayorArt475_3To5
  | permitExemptionsArt476_1_2
deriving DecidableEq, Repr

inductive Art474DeadlineBasis where
  | valueDeclarationByPermitHolderArt474_7_c
  | feeAssessmentByLocalAuthorityArt474_7_d
  | differencePaymentOrRefundArt474_7_e
  | affectedAreaDeclarationArt474_11
  | notApplicable
deriving DecidableEq, Repr

inductive Art475HorecaCaenGroup where
  | caen561Restaurants
  | caen563BarsAndBeverages
  | caen932AmusementAndRecreation
  | otherCaenOutsideArt475_3
deriving DecidableEq, Repr

inductive Art475BudgetDestination where
  | localBudgetCommuneTownOrMunicipalityOfActivity
  | localBudgetBucharestSectorOfActivity
  | notApplicable
  | pendingEvidence
deriving DecidableEq, Repr

inductive Art475IssuingMayor where
  | mayorOfRegisteredOfficeOrWorkPoint
  | otherAuthority
deriving DecidableEq, Repr

inductive Art476DocumentKind where
  | urbanismCertificate
  | buildingPermit
  | otherCertificateEndorsementOrPermit
deriving DecidableEq, Repr

inductive Art476ExemptionGround where
  | mandatoryVeteransOrPersecuted_1ab
  | mandatoryWorshipInfraPublicEduFoundationSocialCalamity_1cToF_hToK
  | mandatoryConcessionedMotorwayOrRailway_1g
  | optionalCouncilMonumentOrProtectionZone_2ab
  | optionalCouncilSeismicOrRegeneration_2cd
deriving DecidableEq, Repr

inductive Art473_476Status where
  | feeOrGovernanceCompliant
  | exemptOrReducedArt476
  | notEligibleOrNonCompliant
  | outsideReviewedTaxYears
  | needsEvidence
  | invalidInput
deriving DecidableEq, Repr

structure Art473_476PermitAndGovernanceFacts where
  checkKind : Art473_476CheckKind
  -- Arts. 489, 491: amounts and ceilings of the year
  taxYear : Option Nat
  cumulativeIndexFactorArt491_1 : Option Rat
  councilAdoptedIndexationArt491_1 : Option Bool
  additionalQuotaPctArt489 : Option Rat
  -- Art. 473 + 474(6)-(7)
  paidBeforeIssuanceToLocalDeptArt473 : Option Bool
  authorizedWorksValueLei : Option Rat
  worksValueIncludesInstallationsArt474_6 : Option Bool
  worksCompletedDayArt474_7_c : Option Day
  permitExpiryDayArt474_7_c : Option Day
  finalValueFiledDayArt474_7_d : Option Day
  authorityAssessmentCommunicatedDayArt474_7_e : Option Day
  -- Art. 474(10)-(11)
  isProspectingOrExplorationHolderArt474_10 : Option Bool
  authorizedAreaSqmArt474_10 : Option Rat
  actualAffectedAreaSqmArt474_11 : Option Rat
  drillingTariffLeiPerSqm : Option Rat
  researchPhaseCompletedDayArt474_11 : Option Day
  -- Art. 475(3)-(5)
  caenGroupArt475_3 : Option Art475HorecaCaenGroup
  activityAreaSqmArt475_3 : Option Rat
  adoptedHorecaFeeLei : Option Rat
  isBucharestMunicipality : Option Bool
  decidingAuthorityArt475_4_476_2 : Option Art472BonusAuthority
  issuingMayorArt475_5 : Option Art475IssuingMayor
  legalConditionsMetArt475_5 : Option Bool
  -- Art. 476(1)-(2)
  documentKindArt476 : Option Art476DocumentKind
  exemptionGroundArt476 : Option Art476ExemptionGround
  beneficiaryAndWorksQualifyArt476 : Option Bool
  councilResolutionAdoptedArt476_2 : Option Bool
  councilReductionRatePctArt476_2 : Option Rat
  feeBeforeReliefLeiArt476_2 : Option Rat
  cgmbFrameworkProcedureAdoptedPct148_1 : Option Bool
  protectedSitePct148_2 : Option Bool
  cultureDirectorateOpinionRespectedPct148_2 : Option Bool
  art489_1ConditionsMetArt476_2 : Option Bool
deriving DecidableEq, Repr

structure Art473_476PermitAndGovernanceResult where
  status : Art473_476Status
  feeLei : Art453AmountStatus
  regularizationDifferenceLei : Art453AmountStatus
  indexedLegalCeilingLei : Art453AmountStatus
  applicableDeadline : Art453DateStatus
  deadlineBasisArt474 : Art474DeadlineBasis
  budgetDestinationArt475 : Art475BudgetDestination
  authorityCompetenceVerified : Art453BoolStatus
  missingFacts : List FactKey
deriving DecidableEq, Repr

private def art473_476MissingFacts (f : Art473_476PermitAndGovernanceFacts) : List FactKey :=
  match f.checkKind with
  | .buildingPermit1PctAndDeadlinesArt473_474_6_7 =>
      let g1 :=
        optFact f.paidBeforeIssuanceToLocalDeptArt473 (FactKey.inputFact "f_paid_before_issuance_to_local_dept_art473" []) ++
        optFact f.authorizedWorksValueLei (FactKey.inputFact "f_authorized_works_value_lei" []) ++
        optFact f.worksValueIncludesInstallationsArt474_6 (FactKey.inputFact "f_works_value_includes_installations_art474_6" [])
      if !g1.isEmpty then g1
      else optFact f.permitExpiryDayArt474_7_c (FactKey.inputFact "f_permit_expiry_day_art474_7_c_date" [])
  | .drillingExcavationInitialAndRegArt474_10_11 =>
      let facts :=
        optFact f.isProspectingOrExplorationHolderArt474_10 (FactKey.inputFact "f_is_prospecting_or_exploration_holder_art474_10" []) ++
        optFact f.authorizedAreaSqmArt474_10 (FactKey.inputFact "f_authorized_area_sqm_art474_10" [])
      let amounts :=
        indexedCouncilAmountMissing f.taxYear f.cumulativeIndexFactorArt491_1
          f.councilAdoptedIndexationArt491_1 f.drillingTariffLeiPerSqm f.additionalQuotaPctArt489
          (FactKey.inputFact "f_drilling_tariff_lei_per_sqm" [])
      if !facts.isEmpty && amounts == [FactKey.inputFact "f_additional_quota_pct_art489_pct" []] then facts
      else (facts ++ amounts).eraseDups
  | .horecaGovernanceAndMayorArt475_3To5 =>
      if f.caenGroupArt475_3.isNone then
        [FactKey.inputFact "f_caen_group_art475_3" []]
      else
        let facts :=
          optFact f.activityAreaSqmArt475_3 (FactKey.inputFact "f_activity_area_sqm_art475_3" []) ++
          optFact f.isBucharestMunicipality (FactKey.inputFact "f_is_bucharest_municipality" []) ++
          optFact f.issuingMayorArt475_5 (FactKey.inputFact "f_issuing_mayor_art475_5" []) ++
          optFact f.legalConditionsMetArt475_5 (FactKey.inputFact "f_legal_conditions_met_art475_5" []) ++
          (if f.councilAdoptedIndexationArt491_1 != some false then
            optFact f.decidingAuthorityArt475_4_476_2 (FactKey.inputFact "f_deciding_authority_art475_4_476_2" [])
          else [])
        let amounts :=
          indexedCouncilAmountMissing f.taxYear f.cumulativeIndexFactorArt491_1
            f.councilAdoptedIndexationArt491_1 f.adoptedHorecaFeeLei f.additionalQuotaPctArt489
            (FactKey.inputFact "f_adopted_horeca_fee_lei" [])
        if !facts.isEmpty && amounts == [FactKey.inputFact "f_additional_quota_pct_art489_pct" []] then facts
        else (facts ++ amounts).eraseDups
  | .permitExemptionsArt476_1_2 =>
      let needDoc : Bool :=
        match f.exemptionGroundArt476 with
        | none | some .mandatoryWorshipInfraPublicEduFoundationSocialCalamity_1cToF_hToK
        | some .mandatoryConcessionedMotorwayOrRailway_1g => true
        | some _ => false
      let g1 :=
        optFact f.exemptionGroundArt476 (FactKey.inputFact "f_exemption_ground_art476" []) ++
        optFact f.beneficiaryAndWorksQualifyArt476 (FactKey.inputFact "f_beneficiary_and_works_qualify_art476" []) ++
        (if needDoc then optFact f.documentKindArt476 (FactKey.inputFact "f_document_kind_art476" []) else [])
      if !g1.isEmpty then g1
      else
        optFact f.councilResolutionAdoptedArt476_2 (FactKey.inputFact "f_council_resolution_adopted_art476_2" []) ++
        optFact f.councilReductionRatePctArt476_2 (FactKey.inputFact "f_council_reduction_rate_pct_art476_2_pct" []) ++
        optFact f.isBucharestMunicipality (FactKey.inputFact "f_is_bucharest_municipality" []) ++
        optFact f.decidingAuthorityArt475_4_476_2 (FactKey.inputFact "f_deciding_authority_art475_4_476_2" []) ++
        optFact f.art489_1ConditionsMetArt476_2 (FactKey.inputFact "f_art489_1_conditions_met_art476_2" []) ++
        (if f.decidingAuthorityArt475_4_476_2 == some .bucharestSectorCouncil && f.isBucharestMunicipality == some true then
          optFact f.cgmbFrameworkProcedureAdoptedPct148_1 (FactKey.inputFact "f_cgmb_framework_procedure_adopted_pct148_1" [])
        else []) ++
        (if f.exemptionGroundArt476 == some .optionalCouncilSeismicOrRegeneration_2cd && f.cultureDirectorateOpinionRespectedPct148_2.isNone then
          optFact f.protectedSitePct148_2 (FactKey.inputFact "f_protected_site_pct148_2" [])
        else []) ++
        (if f.exemptionGroundArt476 == some .optionalCouncilMonumentOrProtectionZone_2ab || f.protectedSitePct148_2 == some true then
          optFact f.cultureDirectorateOpinionRespectedPct148_2 (FactKey.inputFact "f_culture_directorate_opinion_respected_pct148_2" [])
        else []) ++
        (match f.councilReductionRatePctArt476_2 with
        | some rate => if rate < 100 then optFact f.feeBeforeReliefLeiArt476_2 (FactKey.inputFact "f_fee_before_relief_lei_art476_2_lei" []) else []
        | none => [])

private def permitAnswer (st : Art473_476Status) (fee : Art453AmountStatus := .notApplicable)
    (mf : List FactKey := []) : Art473_476PermitAndGovernanceResult :=
  { status := st
  , feeLei := fee
  , regularizationDifferenceLei := .notApplicable
  , indexedLegalCeilingLei := .notApplicable
  , applicableDeadline := .notApplicable
  , deadlineBasisArt474 := .notApplicable
  , budgetDestinationArt475 := .notApplicable
  , authorityCompetenceVerified := .notApplicable
  , missingFacts := mf }

private def Art453BoolStatus.ofKnown : Option Bool → Art453BoolStatus
  | some true => .yes
  | some false => .no
  | none => .pendingEvidence

private def inOrder (earlier later : Option Day) : Bool :=
  match earlier, later with
  | some a, some b => decide (a ≤ b)
  | _, _ => true

/-- Deadline of the latest known `Art. 474(7)` event. Declaring the value has 15 free days from the
    earlier of completion and permit expiry (lit. c). Assessment and settlement run to the 15th day
    inclusive (lit. d-e). `none` means that the permit expiry date is still needed. -/
private def art474_7Deadline (f : Art473_476PermitAndGovernanceFacts) : Option (Art453DateStatus × Art474DeadlineBasis) :=
  match f.authorityAssessmentCommunicatedDayArt474_7_e, f.finalValueFiledDayArt474_7_d,
      f.permitExpiryDayArt474_7_c, f.worksCompletedDayArt474_7_c with
  | some d, _, _, _ => some (cpfAdjustedDateOutcome (d + 15), .differencePaymentOrRefundArt474_7_e)
  | none, some d, _, _ => some (cpfAdjustedDateOutcome (d + 15), .feeAssessmentByLocalAuthorityArt474_7_d)
  | none, none, some expiry, completed =>
      some (freeDaysDateOutcome (min (completed.getD expiry) expiry) 15, .valueDeclarationByPermitHolderArt474_7_c)
  | none, none, none, some _ => none
  | none, none, none, none => some (.notApplicable, .notApplicable)

/-- `Arts. 473, 474(6)-(7)`: payment before issue and the 1% fee on the authorized value without VAT
    and with installations. An unpaid fee or an incomplete value settles the check at once. -/
private def buildingPermitCheck (f : Art473_476PermitAndGovernanceFacts) : Art473_476PermitAndGovernanceResult :=
  let negativeValue : Bool :=
    match f.authorizedWorksValueLei with
    | some v => decide (v < 0)
    | none => false
  let datesInOrder : Bool :=
    inOrder f.worksCompletedDayArt474_7_c f.finalValueFiledDayArt474_7_d &&
    inOrder f.finalValueFiledDayArt474_7_d f.authorityAssessmentCommunicatedDayArt474_7_e &&
    inOrder f.worksCompletedDayArt474_7_c f.authorityAssessmentCommunicatedDayArt474_7_e
  if negativeValue || !datesInOrder then permitAnswer .invalidInput
  else if anyRefuted [f.paidBeforeIssuanceToLocalDeptArt473, f.worksValueIncludesInstallationsArt474_6] then
    { permitAnswer .notEligibleOrNonCompliant with
      authorityCompetenceVerified := .ofKnown f.paidBeforeIssuanceToLocalDeptArt473 }
  else match f.paidBeforeIssuanceToLocalDeptArt473, f.worksValueIncludesInstallationsArt474_6, f.authorizedWorksValueLei with
  | some _, some _, some value =>
      let fee : Art453AmountStatus := .determined ((RoFiscal.Articles.TitleIX_Rem.roundHalfUpLei (value / 100) : Int) : Rat)
      match art474_7Deadline f with
      | some (day, basis) =>
          { permitAnswer .feeOrGovernanceCompliant fee with
            applicableDeadline := day
            deadlineBasisArt474 := basis
            authorityCompetenceVerified := .yes }
      | none =>
          { permitAnswer .needsEvidence fee (art473_476MissingFacts f) with
            applicableDeadline := .pendingEvidence
            deadlineBasisArt474 := .valueDeclarationByPermitHolderArt474_7_c
            authorityCompetenceVerified := .yes }
  | _, _, _ =>
      { permitAnswer .needsEvidence .pendingEvidence (art473_476MissingFacts f) with authorityCompetenceVerified := .pendingEvidence }

/-- `Art. 474(10)-(11)`: fee for the authorized area and the difference after the area actually
    affected is declared, within 30 free days from the end of the works. -/
private def drillingCheck (f : Art473_476PermitAndGovernanceFacts) (ctx : Option RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) : Art473_476PermitAndGovernanceResult :=
  let needs := permitAnswer .needsEvidence .pendingEvidence (art473_476MissingFacts f)
  if f.isProspectingOrExplorationHolderArt474_10 == some false then permitAnswer .notEligibleOrNonCompliant
  else match ctx, f.isProspectingOrExplorationHolderArt474_10, f.authorizedAreaSqmArt474_10 with
  | some ctx, some _, some authorized =>
      let ceiling := indexedCeiling 15 ctx
      let fee (area : Rat) := localFeeStep 47410 (RoFiscal.Articles.TitleIX_Rem.evalDrillingExcavationFee area ctx f.drillingTariffLeiPerSqm)
      match fee authorized, fee (f.actualAffectedAreaSqmArt474_11.getD authorized) with
      | .due initial, .due final =>
          { permitAnswer .feeOrGovernanceCompliant (.determined initial) with
            regularizationDifferenceLei :=
              if f.actualAffectedAreaSqmArt474_11.isSome then .determined (final - initial) else .notApplicable
            indexedLegalCeilingLei := ceiling
            applicableDeadline :=
              match f.researchPhaseCompletedDayArt474_11 with
              | some d => freeDaysDateOutcome d 30
              | none => .notApplicable
            deadlineBasisArt474 :=
              if f.researchPhaseCompletedDayArt474_11.isSome then .affectedAreaDeclarationArt474_11 else .notApplicable }
      | .aboveIndexedCeiling, _ => { permitAnswer .notEligibleOrNonCompliant with indexedLegalCeilingLei := ceiling }
      | .needsEvidence, _ => { needs with indexedLegalCeilingLei := ceiling }
      | .outsideReviewedTaxYears, _ => permitAnswer .outsideReviewedTaxYears
      | _, _ => permitAnswer .invalidInput
  | _, _, _ => needs

/-- `Art. 475(3)-(5)`: the fee against the indexed `4,000` / `8,000 lei` ceiling, the deciding
    council, the issuing mayor and the local budget. When the council did not index the amounts of the
    year, the indexed ceiling applies by law: `Art. 491(1)` for 2026, `OUG nr. 52/2026 art. II alin. (3)` for
    2027 and `Art. 491(1^1)` after it, and `Art. 491(3)` in the 2025 wording (`TitleIX_Rem.localFeeFirstCoveredYear`). -/
private def horecaCheck (f : Art473_476PermitAndGovernanceFacts) (ctx : Option RoFiscal.Articles.TitleIX_Rem.LocalTaxContext) : Art473_476PermitAndGovernanceResult :=
  let legalFallback : Bool :=
    f.taxYear.any (RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear ≤ ·) && f.councilAdoptedIndexationArt491_1 == some false
  let councilOk : Option Bool :=
    if legalFallback then some true else councilOrCgmbCompetent f.decidingAuthorityArt475_4_476_2 f.isBucharestMunicipality
  let mayorOk : Option Bool := f.issuingMayorArt475_5.map (· == .mayorOfRegisteredOfficeOrWorkPoint)
  let competence : Art453BoolStatus :=
    if anyRefuted [councilOk, mayorOk] then .no else if anyUnknown [councilOk, mayorOk] then .pendingEvidence else .yes
  let budget : Art475BudgetDestination :=
    match f.isBucharestMunicipality with
    | some true => .localBudgetBucharestSectorOfActivity
    | some false => .localBudgetCommuneTownOrMunicipalityOfActivity
    | none => .pendingEvidence
  let badFacts : Bool :=
    (match f.activityAreaSqmArt475_3 with | some a => decide (a ≤ 0) | none => false) ||
    (match f.adoptedHorecaFeeLei with | some a => decide (a < 0) | none => false)
  if f.caenGroupArt475_3 == some .otherCaenOutsideArt475_3 then permitAnswer .notEligibleOrNonCompliant
  else if badFacts then permitAnswer .invalidInput
  else if anyRefuted [councilOk, mayorOk, f.legalConditionsMetArt475_5] then
    { permitAnswer .notEligibleOrNonCompliant with authorityCompetenceVerified := competence }
  else
    let needs :=
      { permitAnswer .needsEvidence .pendingEvidence (art473_476MissingFacts f) with
        indexedLegalCeilingLei := .pendingEvidence
        budgetDestinationArt475 := budget
        authorityCompetenceVerified := competence }
    match ctx, f.caenGroupArt475_3, f.activityAreaSqmArt475_3 with
    | some ctx, some _, some area =>
        let ceiling := indexedCeiling (if area ≤ 500 then 4000 else 8000) ctx
        match localFeeStep 47503 (RoFiscal.Articles.TitleIX_Rem.evalHorecaOperatingVisaFee 561 area ctx f.adoptedHorecaFeeLei) with
        | .due fee =>
            if anyUnknown [councilOk, mayorOk, f.legalConditionsMetArt475_5, f.isBucharestMunicipality] then
              { needs with indexedLegalCeilingLei := ceiling }
            else
              { permitAnswer .feeOrGovernanceCompliant (.determined fee) with
                indexedLegalCeilingLei := ceiling
                budgetDestinationArt475 := budget
                authorityCompetenceVerified := competence }
        | .aboveIndexedCeiling =>
            { permitAnswer .notEligibleOrNonCompliant with
              indexedLegalCeilingLei := ceiling
              budgetDestinationArt475 := budget
              authorityCompetenceVerified := competence }
        | .needsEvidence => { needs with indexedLegalCeilingLei := ceiling }
        | .outsideReviewedTaxYears => permitAnswer .outsideReviewedTaxYears
        | .invalidFact => permitAnswer .invalidInput
    | _, _, _ => needs

/-- `Art. 476(1)-(2)`: the document must match the ground. Council relief needs the decision of the
    competent council (in Bucharest the sector council, under the General Council's framework
    procedure), the `Art. 489^1` conditions, and the culture directorate's opinion for monuments and
    protected sites (`HG 1/2016 Titlul IX pct. 148`). A partial relief leaves the rest of the fee. -/
private def permitReliefCheck (f : Art473_476PermitAndGovernanceFacts) : Art473_476PermitAndGovernanceResult :=
  let documentOk : Option Bool :=
    match f.exemptionGroundArt476 with
    | none => none
    | some .mandatoryWorshipInfraPublicEduFoundationSocialCalamity_1cToF_hToK =>
        f.documentKindArt476.map (· != .otherCertificateEndorsementOrPermit)
    | some .mandatoryConcessionedMotorwayOrRailway_1g => f.documentKindArt476.map (· == .buildingPermit)
    | some _ => some true
  let councilGround : Bool :=
    f.exemptionGroundArt476 == some .optionalCouncilMonumentOrProtectionZone_2ab ||
    f.exemptionGroundArt476 == some .optionalCouncilSeismicOrRegeneration_2cd
  let needs := { permitAnswer .needsEvidence .pendingEvidence (art473_476MissingFacts f) with
    authorityCompetenceVerified := if councilGround then .pendingEvidence else .notApplicable }
  if anyRefuted [documentOk, f.beneficiaryAndWorksQualifyArt476] then permitAnswer .notEligibleOrNonCompliant
  else if f.exemptionGroundArt476.isNone || anyUnknown [documentOk, f.beneficiaryAndWorksQualifyArt476] then needs
  else if !councilGround then permitAnswer .exemptOrReducedArt476 (.determined 0)
  else
    let councilOk : Option Bool :=
      match f.decidingAuthorityArt475_4_476_2, f.isBucharestMunicipality with
      | some .otherAuthority, _ | some .bucharestGeneralCouncilCgmb, _ | some .bucharestSectorCouncil, some false => some false
      | some .localCouncilOutsideBucharest, inBucharest => inBucharest.map (!·)
      | some .bucharestSectorCouncil, some true => f.cgmbFrameworkProcedureAdoptedPct148_1
      | _, _ => none
    let cultureOk : Option Bool :=
      if f.cultureDirectorateOpinionRespectedPct148_2 == some true then some true
      else if f.exemptionGroundArt476 == some .optionalCouncilMonumentOrProtectionZone_2ab || f.protectedSitePct148_2 == some true then
        f.cultureDirectorateOpinionRespectedPct148_2
      else if f.protectedSitePct148_2 == some false then some true
      else none
    let badAmounts : Bool :=
      (match f.councilReductionRatePctArt476_2 with | some r => decide (r ≤ 0) || decide (100 < r) | none => false) ||
      (match f.feeBeforeReliefLeiArt476_2 with | some a => decide (a < 0) | none => false)
    let conditions := [f.councilResolutionAdoptedArt476_2, councilOk, cultureOk, f.art489_1ConditionsMetArt476_2]
    if badAmounts then permitAnswer .invalidInput
    else if anyRefuted conditions then
      { permitAnswer .notEligibleOrNonCompliant with authorityCompetenceVerified := .ofKnown councilOk }
    else if anyUnknown conditions then { needs with authorityCompetenceVerified := .ofKnown councilOk }
    else match f.councilReductionRatePctArt476_2, f.feeBeforeReliefLeiArt476_2 with
    | some rate, fee =>
        if rate == 100 then
          { permitAnswer .exemptOrReducedArt476 (.determined 0) with authorityCompetenceVerified := .yes }
        else match fee with
        | some base =>
            { permitAnswer .exemptOrReducedArt476 (.determined ((RoFiscal.Articles.TitleIX_Rem.roundClaimWithRelief base (1 - rate / 100) : Int) : Rat)) with
              authorityCompetenceVerified := .yes }
        | none => { needs with authorityCompetenceVerified := .yes }
    | none, _ => { needs with authorityCompetenceVerified := .yes }

/-- Evaluates the selected check of `Arts. 473-476`. Lei tariffs and ceilings are indexed under
    `Art. 491(1)` for 2016-2026 with any `Art. 489` percentage. Payable fees are whole lei
    (`HG 1/2016 Titlul IX pct. 11 lit. n)`). A tax year before `TitleIX_Rem.localFeeFirstCoveredYear` is
    before coverage, tested first. -/
def evalArt473To476PermitsDrillingHorecaAndGovernance
    (f : Art473_476PermitAndGovernanceFacts) : Verdict Art473_476PermitAndGovernanceResult :=
  if f.taxYear.any (· < RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear) then
    .blocked (.beforeCoverage (ymd RoFiscal.Articles.TitleIX_Rem.localFeeFirstCoveredYear 1 1)) else
  .value <|
  let ctx : Option RoFiscal.Articles.TitleIX_Rem.LocalTaxContext := f.taxYear.map fun year =>
    { fiscalYear := year
    , cumulativeIndexFactor := f.cumulativeIndexFactorArt491_1
    , hclAdoptedIndexation := f.councilAdoptedIndexationArt491_1
    , hclAdditionalQuotaRate := f.additionalQuotaPctArt489.map (· / 100) }
  match f.checkKind with
  | .buildingPermit1PctAndDeadlinesArt473_474_6_7 => buildingPermitCheck f
  | .drillingExcavationInitialAndRegArt474_10_11 => drillingCheck f ctx
  | .horecaGovernanceAndMayorArt475_3To5 => horecaCheck f ctx
  | .permitExemptionsArt476_1_2 => permitReliefCheck f

/-!
## 9. Universal Kernel-Checked Proofs & Concrete Regressions
-/

/-- Art. 453(b): wind turbine support towers and their foundations are ALWAYS buildings. -/
theorem art453_b_wind_turbine_tower_always_building
    (f : Art453_454DefinitionFacts)
    (hKind : f.queryKind = .buildingDefinitionAndUseArt453)
    (hWind : f.isWindTurbineTowerOrFoundationArt453_b = some true) :
    (evalArt453And454TitleIXDefinitionsAndScope f).qualifiesAsBuildingArt453_b = .yes := by
  simp [evalArt453And454TitleIXDefinitionsAndScope, buildingAnswer, hKind, hWind]

/-- Art. 453(b): a structure without walls and roof is not refused while it may be a wind turbine tower. -/
theorem art453_b_possible_wind_turbine_stays_open
    (f : Art453_454DefinitionFacts)
    (hKind : f.queryKind = .buildingDefinitionAndUseArt453)
    (hWalls : f.hasWallsAndRoofArt453_b = some false)
    (hWind : f.isWindTurbineTowerOrFoundationArt453_b = none) :
    (evalArt453And454TitleIXDefinitionsAndScope f).status = .needsEvidence := by
  simp [evalArt453And454TitleIXDefinitionsAndScope, buildingAnswer, anyRefuted, hKind, hWalls, hWind]

/-- Arts. 468(2), 471(1): a vehicle not registered on 31 December of the previous year owes 0 vehicle tax. -/
theorem art468_unregistered_owes_no_vehicle_tax
    (f : Art468_472VehicleGeneralAndPaymentFacts)
    (hYr : ¬ (f.taxYear < RoFiscal.Articles.TitleIX_Rem.storedTextFirstYear))
    (hUnreg : f.registeredInRomaniaOnPriorDec31Art471_1 = some false)
    (hTax : f.cumulativeSameBudgetVehicleTaxLei = none) :
    (evalArt468To472VehicleTaxLiabilityBudgetAndPayment f).map (·.status) = .value .noVehicleTaxDueArt468_1_2 := by
  cases hMust : f.mustBeRegisteredInRomaniaArt468_1 with
  | none =>
      simp [evalArt468To472VehicleTaxLiabilityBudgetAndPayment, noVehiclePayment, hYr, hTax, hMust, hUnreg, Core.Verdict.map]
  | some b =>
      cases b <;> simp [evalArt468To472VehicleTaxLiabilityBudgetAndPayment, noVehiclePayment, hYr, hTax, hMust, hUnreg, Core.Verdict.map]

/-- Art. 469(2^1)-(2^2): vehicles with engine capacity `≥ 2,000 cmc` NEVER qualify for disability reduction. -/
theorem art469_disability_ge_2000cmc_never_qualifies
    (f : Art469VehicleExemptionFacts)
    (hRoute : f.route = .disabilityAnnualUnder2000CmcArt469_2_1To2_3)
    (hYr : 2026 ≤ f.taxYear)
    (hRed : f.councilReductionRatePct = none)
    (hMonth : f.firstFilingMonthInCurrentYear = none)
    (hRes : f.councilResolutionYear = none)
    (hDur : f.councilReliefDurationYearsArt489_1_1 = none)
    (cmc : Nat)
    (hCmc : f.engineCapacityCmc = some cmc)
    (hGe : 2000 ≤ cmc) :
    evalArt469VehicleExemptionsAndDisabilityAnnual f = .value (vehicleReliefOfCoveredYear f) ∧
    (vehicleReliefOfCoveredYear f).status = .reliefNotApplicableOrDenied := by
  have hNew : ¬ (f.taxYear < vehicleReliefFirstCoveredYear) := by unfold vehicleReliefFirstCoveredYear; omega
  have hCap : ¬ (cmc < 2000) := by omega
  refine ⟨by simp [evalArt469VehicleExemptionsAndDisabilityAnnual, hNew], ?_⟩
  simp [vehicleReliefOfCoveredYear, vehicleReliefDenied, anyRefuted,
    hRoute, hRed, hMonth, hRes, hDur, hCmc, hCap]

/-- `Art. 469(1)(b), (1^1)`: vehicles of public transport whose documents were not filed in time. For 2026 the
    exemption is refused. For 2027 the rule asks whether the owner must file for the year: the exemption stays for
    an owner exempt before on documents still valid, and is refused for an owner who had to file or who filed no valid
    documents. Documents in time are enough on their own. -/
theorem art469_public_transport_follows_the_document_rule :
    let relief (year : Nat) (filing : Option RoFiscal.Articles.TitleIX_X.ExemptionDocumentFilingKind) (inTime : Bool) :=
      (evalArt469VehicleExemptionsAndDisabilityAnnual
        { route := .publicPassengerTransportArt469_1_b, taxYear := year
        , isLegalPersonOwner := some true, usedForUrbanOrSuburbanPublicTransport := some true
        , extraUrbanPublicTariffApplies := none, disabilityGrade := none, engineCapacityCmc := none
        , isChosenSingleVehicle := none, ownedByDisabledOrActiveLegalRep := none
        , validDocsOnPriorDec31 := some true, firstFilingMonthInCurrentYear := none, optionalGround := none
        , councilResolutionAdopted := none, councilResolutionYear := none, councilReductionRatePct := none
        , supportingDocsFiledTimely := some inTime, priorYearTaxPaidTimely := none
        , stateAidCompliantIfLegalPerson := none, costBenefitAnalysisAndCriteriaArt489_1_1 := none
        , councilReliefDurationYearsArt489_1_1 := none, secondYearReliefMaintainedArt489_1_1 := none
        , withinFivePercentCapOrExemptArt489_1_3_4 := none, documentFiling := filing }).map
          fun r => (r.annualTaxableMultiplier, r.missingFacts)
    relief 2026 none false = .value (.determined 1, []) ∧
    relief 2026 (some .coveredByEarlierExemption) false = .value (.determined 1, []) ∧
    relief 2027 none false = .value (.pendingEvidence, [FactKey.inputFact "f_document_filing" []]) ∧
    relief 2027 (some .coveredByEarlierExemption) false = .value (.determined 0, []) ∧
    relief 2027 (some .fileForTheYear) false = .value (.determined 1, []) ∧
    relief 2027 (some .noValidDocumentsFiled) false = .value (.determined 1, []) ∧
    relief 2027 (some .noValidDocumentsFiled) true = .value (.determined 1, []) ∧
    relief 2027 none true = .value (.determined 0, []) := by
  decide +kernel

/-- A tax year before `vehicleReliefFirstCoveredYear` is before coverage: no earlier year receives a multiplier. -/
theorem art469_before_first_covered_year_is_before_coverage
    (f : Art469VehicleExemptionFacts) (hYr : f.taxYear < vehicleReliefFirstCoveredYear) :
    evalArt469VehicleExemptionsAndDisabilityAnnual f =
      .blocked (.beforeCoverage (ymd vehicleReliefFirstCoveredYear 1 1)) := by
  simp [evalArt469VehicleExemptionsAndDisabilityAnnual, hYr]

private def vehiclePayment (totalLei : Rat) (paid : Option Bool) (ratePct : Option Rat) :=
  evalArt468To472VehicleTaxLiabilityBudgetAndPayment {
    taxYear := 2026
    mustBeRegisteredInRomaniaArt468_1 := some true
    registeredInRomaniaOnPriorDec31Art471_1 := some true
    underFinancialLeasingContractArt468_4 := some true
    taxpayerLocationBasisArt468_3 := some .legalPersonRegisteredOffice
    isBucharestMunicipality := some true
    cumulativeSameBudgetVehicleTaxLei := some totalLei
    paidInFullByMarch31 := paid
    councilBonusRatePct := ratePct
    bonusAdoptingAuthorityArt472_2 := some .bucharestGeneralCouncilCgmb }

private def noPermitFacts (check : Art473_476CheckKind) : Art473_476PermitAndGovernanceFacts :=
  { checkKind := check
  , taxYear := some 2026, cumulativeIndexFactorArt491_1 := some (3 / 2), councilAdoptedIndexationArt491_1 := some true
  , additionalQuotaPctArt489 := none
  , paidBeforeIssuanceToLocalDeptArt473 := none, authorizedWorksValueLei := none, worksValueIncludesInstallationsArt474_6 := none
  , worksCompletedDayArt474_7_c := none, permitExpiryDayArt474_7_c := none, finalValueFiledDayArt474_7_d := none
  , authorityAssessmentCommunicatedDayArt474_7_e := none
  , isProspectingOrExplorationHolderArt474_10 := none, authorizedAreaSqmArt474_10 := none
  , actualAffectedAreaSqmArt474_11 := none, drillingTariffLeiPerSqm := none, researchPhaseCompletedDayArt474_11 := none
  , caenGroupArt475_3 := none, activityAreaSqmArt475_3 := none, adoptedHorecaFeeLei := none, isBucharestMunicipality := none
  , decidingAuthorityArt475_4_476_2 := none, issuingMayorArt475_5 := none, legalConditionsMetArt475_5 := none
  , documentKindArt476 := none, exemptionGroundArt476 := none, beneficiaryAndWorksQualifyArt476 := none
  , councilResolutionAdoptedArt476_2 := none, councilReductionRatePctArt476_2 := none, feeBeforeReliefLeiArt476_2 := none
  , cgmbFrameworkProcedureAdoptedPct148_1 := none, protectedSitePct148_2 := none
  , cultureDirectorateOpinionRespectedPct148_2 := none, art489_1ConditionsMetArt476_2 := none }

/-- `Art. 472` and `HG 1/2016 Titlul IX pct. 11 lit. n)`: whole lei, the bonus within 10%, the odd leu
    in the first instalment, and no schedule while the bonus rate of a full payment is unknown. -/
theorem art472_whole_lei_payment_checks :
    (vehiclePayment 1000 (some true) (some 10)).map (·.firstInstalmentOrFullPayableLei) = .value (.determined 900) ∧
    (vehiclePayment 1000 (some true) (some 10)).map (·.liableDebtorArt468) = .value (.financialLeasingLesseeArt468_4) ∧
    (vehiclePayment 67 (some true) (some 10)).map (·.bonusDiscountLei) = .value (.determined 6) ∧
    (vehiclePayment 67 (some true) (some 10)).map (·.firstInstalmentOrFullPayableLei) = .value (.determined 61) ∧
    (vehiclePayment 71 (some true) (some 5)).map (·.bonusDiscountLei) = .value (.determined 4) ∧
    (vehiclePayment 101 none none).map (·.firstInstalmentOrFullPayableLei) = .value (.determined 51) ∧
    (vehiclePayment 101 none none).map (·.secondInstalmentPayableLei) = .value (.determined 50) ∧
    (vehiclePayment (252 / 5) none none).map (·.status) = .value (.singlePaymentDueMarch31Art472_3) ∧
    (vehiclePayment (101 / 2) none none).map (·.secondInstalmentPayableLei) = .value (.determined 25) ∧
    (vehiclePayment 0 none none).map (·.status) = .value (.noPaymentDueZeroTax) ∧
    (vehiclePayment 1000 (some true) none).map (·.status) = .value (.needsEvidence) ∧
    (vehiclePayment 1000 none (some 10)).map (·.status) = .value (.needsEvidence) ∧
    (vehiclePayment 1000 (some false) (some 15)).map (·.status) = .value (.twoEqualInstalmentsDueArt472_1) := by
  decide +kernel

/-- Table lookups of `Art. 470(5), (6), (8)` and their indexed yearly amounts. -/
theorem art470_table_and_indexation_checks :
    let heavy (cfg : Art470HeavyConfig) (mass : Rat) (susp : Option Art470DrivingAxleSuspension)
        (year : Option Nat) (approved : Option Rat) :=
      evalArt470HeavyFreightAndCombinationsTax ⟨cfg, mass, susp, some .vehicleIdentityCardCiv, year, approved, none⟩
    let vessel (cat : Art470WatercraftCategory) (sport : Option Rat) (tdw : Option Nat) (doc : Option Art470DocBasis)
        (year : Option Nat) (factor : Option Rat) :=
      evalArt470WatercraftAndDocBasisTax ⟨cat, sport, none, tdw, none, doc, year, factor, some true, none⟩
    (heavy .rigid4AxlesArt470_5 30 (some .pneumaticOrRecognizedEquivalent) none none).map (·.statutoryBaseAnnualTaxLei) = .value (.determined 1661) ∧
    (heavy .combo3Plus2AxlesArt470_6 42 (some .noSuspensionDocumentPct117) none none).map (·.statutoryBaseAnnualTaxLei) = .value (.determined 4262) ∧
    (heavy .combo2Plus1AxlesArt470_6 14 none (some 2026) none).map (·.indexedAnnualTaxLei) = .value (.determined 0) ∧
    (heavy .rigid4AxlesArt470_5 30 (some .otherSuspensionSystem) (some 2026) none).map (·.status) = .value .needsEvidence ∧
    (heavy .rigid4AxlesArt470_5 30 (some .otherSuspensionSystem) (some 2026) (some (5601 / 2))).map (·.indexedAnnualTaxLei) = .value (.determined 2801) ∧
    (heavy .rigid4AxlesArt470_5 30 (some .otherSuspensionSystem) (some 2027) (some (5601 / 2))).map (·.indexedAnnualTaxLei) = .value (.determined 2801) ∧
    (heavy .rigid4AxlesArt470_5 30 (some .otherSuspensionSystem) (some 2025) (some (5601 / 2))).map (·.indexedAnnualTaxLei) = .value (.determined 2801) ∧
    heavy .rigid4AxlesArt470_5 30 (some .otherSuspensionSystem) (some 2024) (some (5601 / 2)) = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    (vessel .shipPer1000Tdw_7 none (some 2500) (some .purchaseInvoice) none none).map (·.statutoryBaseAnnualTaxLei) = .value (.determined 546) ∧
    (vessel .motorBoat_3 none none none (some 2026) (some (3 / 2))).map (·.indexedAnnualTaxLei) = .value (.determined 315) ∧
    (vessel .sportAndLeisureVessel_4 (some 1500) none none (some 2026) (some (3 / 2))).map (·.indexedAnnualTaxLei) = .value (.determined 1500) ∧
    (vessel .sportAndLeisureVessel_4 (some 1500) none none (some 2026) none).map (·.status) = .value (.needsEvidence) ∧
    (vessel .sportAndLeisureVessel_4 (some 1500) none none (some 2025) none).map (·.status) = .value (.needsEvidence) ∧
    vessel .sportAndLeisureVessel_4 (some 1500) none none (some 2024) none =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- `Arts. 474-476`: free days, indexed ceilings, whole-leu fees and the fee left by a partial relief. -/
theorem art474_476_fee_and_deadline_checks :
    let permit := { noPermitFacts .buildingPermit1PctAndDeadlinesArt473_474_6_7 with
      paidBeforeIssuanceToLocalDeptArt473 := some true
      authorizedWorksValueLei := some 123456
      worksValueIncludesInstallationsArt474_6 := some true }
    let drilling := { noPermitFacts .drillingExcavationInitialAndRegArt474_10_11 with
      isProspectingOrExplorationHolderArt474_10 := some true
      authorizedAreaSqmArt474_10 := some 100
      actualAffectedAreaSqmArt474_11 := some 120
      drillingTariffLeiPerSqm := some 20
      researchPhaseCompletedDayArt474_11 := some (ymd 2026 6 1) }
    let horeca := { noPermitFacts .horecaGovernanceAndMayorArt475_3To5 with
      caenGroupArt475_3 := some .caen561Restaurants
      activityAreaSqmArt475_3 := some 500
      adoptedHorecaFeeLei := some 5000
      isBucharestMunicipality := some true
      decidingAuthorityArt475_4_476_2 := some .bucharestGeneralCouncilCgmb
      issuingMayorArt475_5 := some .mayorOfRegisteredOfficeOrWorkPoint
      legalConditionsMetArt475_5 := some true }
    let relief := { noPermitFacts .permitExemptionsArt476_1_2 with
      exemptionGroundArt476 := some .optionalCouncilMonumentOrProtectionZone_2ab
      beneficiaryAndWorksQualifyArt476 := some true
      isBucharestMunicipality := some false
      decidingAuthorityArt475_4_476_2 := some .localCouncilOutsideBucharest
      councilResolutionAdoptedArt476_2 := some true
      councilReductionRatePctArt476_2 := some 50
      feeBeforeReliefLeiArt476_2 := some 1000
      cultureDirectorateOpinionRespectedPct148_2 := some true
      art489_1ConditionsMetArt476_2 := some true }
    let eval := evalArt473To476PermitsDrillingHorecaAndGovernance
    (eval permit).map (·.feeLei) = .value (.determined 1235) ∧
    (eval { permit with worksCompletedDayArt474_7_c := some (ymd 2026 6 1), permitExpiryDayArt474_7_c := some (ymd 2026 9 1) }).map (·.applicableDeadline) = .value (.determined (ymd 2026 6 17)) ∧
    (eval { permit with worksCompletedDayArt474_7_c := some (ymd 2026 9 1), permitExpiryDayArt474_7_c := some (ymd 2026 6 1) }).map (·.applicableDeadline) = .value (.determined (ymd 2026 6 17)) ∧
    (eval { permit with finalValueFiledDayArt474_7_d := some (ymd 2026 6 1) }).map (·.applicableDeadline) = .value (.determined (ymd 2026 6 16)) ∧
    (eval { permit with paidBeforeIssuanceToLocalDeptArt473 := some false, authorizedWorksValueLei := none }).map (·.status) = .value (.notEligibleOrNonCompliant) ∧
    (eval drilling).map (·.feeLei) = .value (.determined 2000) ∧
    (eval drilling).map (·.regularizationDifferenceLei) = .value (.determined 400) ∧
    (eval drilling).map (·.applicableDeadline) = .value (.determined (ymd 2026 7 2)) ∧
    (eval { drilling with drillingTariffLeiPerSqm := some 50 }).map (·.status) = .value (.notEligibleOrNonCompliant) ∧
    (eval horeca).map (·.feeLei) = .value (.determined 5000) ∧
    (eval horeca).map (·.indexedLegalCeilingLei) = .value (.determined 6000) ∧
    -- OUG nr. 52/2026 art. II alin. (2): the 2027 level 4,292.492 is cut to 4,292.49
    (eval { horeca with
      taxYear := some 2027
      cumulativeIndexFactorArt491_1 := some (1073123 / 1000000)
      adoptedHorecaFeeLei := some 4000 }).map (·.indexedLegalCeilingLei) = .value (.determined (429249 / 100)) ∧
    (eval horeca).map (·.budgetDestinationArt475) = .value (.localBudgetBucharestSectorOfActivity) ∧
    (eval { horeca with cumulativeIndexFactorArt491_1 := none }).map (·.status) = .value (.needsEvidence) ∧
    (eval { horeca with
      taxYear := some 2027
      councilAdoptedIndexationArt491_1 := some false
      adoptedHorecaFeeLei := none
      decidingAuthorityArt475_4_476_2 := none }).map (·.authorityCompetenceVerified) = .value (.yes) ∧
    (eval relief).map (·.feeLei) = .value (.determined 500) ∧
    (eval { relief with councilReductionRatePctArt476_2 := some 100, feeBeforeReliefLeiArt476_2 := none }).map (·.feeLei) = .value (.determined 0) ∧
    (eval { relief with cultureDirectorateOpinionRespectedPct148_2 := none }).map (·.status) = .value (.needsEvidence) ∧
    eval { relief with taxYear := some 2024 } = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

theorem art453_476_missing_facts_checks :
    (evalArt453And454TitleIXDefinitionsAndScope
      { queryKind := .localTaxCatalogueArt454
      , hasWallsAndRoofArt453_b := none, hasRoomServingForShelterArt453_b := none
      , keptOnSiteAtLeastOneYearPct2 := none, isWindTurbineTowerOrFoundationArt453_b := none
      , locatedOutsideDwellingAsAnnexArt453_c := none, usedForResidentialLivingArt453_f := none
      , usedForNonResidentialPurposeArt453_de := none, vacantBuildingPermitDestinationPct5_6 := none
      , suppliesGoodsServicesOrWorksOnMarketArt453_a := none, publicInstitutionCoreActivityPct1 := none
      , landMatchesDomicileStreetAndPostalNumberArt453_h1 := none, localTaxCategoryArt454 := none }).missingFacts =
      [FactKey.inputFact "f_local_tax_category_art454" []] ∧
    (vehiclePayment 1000 (some true) none).map (·.missingFacts) =
      .value [FactKey.inputFact "f_council_bonus_rate_pct" []] ∧
    (evalArt470HeavyFreightAndCombinationsTax
      ⟨.rigid4AxlesArt470_5, 30, some .otherSuspensionSystem, some .vehicleIdentityCardCiv, some 2026, none, none⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_council_indexed_table_amount_lei_art491_3_lei" []] ∧
    (evalArt470WatercraftAndDocBasisTax
      ⟨.sportAndLeisureVessel_4, some 1500, none, none, none, none, some 2026, none, some true, none⟩).map (·.missingFacts) =
      .value [FactKey.inputFact "f_cumulative_index_factor_art491_1" []] ∧
    (evalArt469VehicleExemptionsAndDisabilityAnnual
      { route := .disabilityAnnualUnder2000CmcArt469_2_1To2_3, taxYear := 2026
      , isLegalPersonOwner := none, usedForUrbanOrSuburbanPublicTransport := none
      , extraUrbanPublicTariffApplies := none, disabilityGrade := some .severe50PctArt469_2_1
      , engineCapacityCmc := some 1600, isChosenSingleVehicle := some true
      , ownedByDisabledOrActiveLegalRep := some true, validDocsOnPriorDec31 := some false
      , firstFilingMonthInCurrentYear := none, optionalGround := none
      , councilResolutionAdopted := none, councilResolutionYear := none
      , councilReductionRatePct := none, supportingDocsFiledTimely := none
      , priorYearTaxPaidTimely := none, stateAidCompliantIfLegalPerson := none
      , costBenefitAnalysisAndCriteriaArt489_1_1 := none, councilReliefDurationYearsArt489_1_1 := none
      , secondYearReliefMaintainedArt489_1_1 := none, withinFivePercentCapOrExemptArt489_1_3_4 := none }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_first_filing_month_in_current_year" []] ∧
    (evalArt473To476PermitsDrillingHorecaAndGovernance
      { noPermitFacts .buildingPermit1PctAndDeadlinesArt473_474_6_7 with
        paidBeforeIssuanceToLocalDeptArt473 := some true
        authorizedWorksValueLei := some 100000
        worksValueIncludesInstallationsArt474_6 := some true
        worksCompletedDayArt474_7_c := some (ymd 2026 6 1) }).map (·.missingFacts) =
      .value [FactKey.inputFact "f_permit_expiry_day_art474_7_c_date" []] := by
  decide +kernel

end RoFiscal.Articles.Art453_476
