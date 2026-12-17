-- ABOUTME: Formalizes Romanian e-Factura, e-Transport and SAF-T D406 obligations and fines.
-- ABOUTME: Checks the consolidated source digests, calendar cutovers and statutory boundaries.

import RoFiscal.BatchC.Provenance
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.Compliance2026_SpecB_Astra

open RoFiscal.Core
open RoFiscal.BatchC.Provenance
open RoFiscal.L3.CPFBridge (holidayTableMinDay holidayTableMaxDay nextWorkingDayVerdict)

set_option autoImplicit false

/-- Raw act and normalized key-extract SHA-256 values, looked up by the legislative act ID. -/
def sourceHashes (id : String) : Option (Nat × Nat) :=
  (findBatchCLawPin id).map fun pin => (pin.rawSha256, pin.keyExtractSha256)

theorem pin_oug_120_2021_efactura :
    sourceHashes "oug_120_2021_efactura" = some
      (0xc2ac75c0febe61e797bc6ee99100ade75d15a7ca848cec3b4c9ed96913d7faf1,
       0x2ae5ef6f37de0cc6dee8fa64a5b30ca02ed6fde75442b4dc632f467524ee8d48) := by decide +kernel

theorem pin_oug_41_2022_etransport :
    sourceHashes "oug_41_2022_etransport" = some
      (0x33cf4a9042b37a17c19e62d1c9c4356a875681e63ecb8a814428fbc829acb595,
       0xc670a5463069df85fcaf01eb955245326aba14356692b54b32429edad6d0ec6f) := by decide +kernel

theorem pin_opanaf_1783_2021_saft :
    sourceHashes "opanaf_1783_2021_saft" = some
      (0xe17a85e5b89c90f1f81e834db28de4dd97a8a5c078f770e86d5940c61a72c307,
       0x75ec6cf9196bc85158cb32076b8b898dda7e2ea2efa2b20d35780a80adcbe088) := by decide +kernel

theorem pin_oug_129_2024 :
    sourceHashes "oug_129_2024" = some
      (0xb72bd73e9c2fdd871a5a370f80dc8f8498f750b83eedc49bfe768f201746a08b,
       0x63e19ac879b33142e09e80b33cd87c0777a0afb1dffddca991da5d23d3b4a5fe) := by decide +kernel

theorem pin_oug_29_2025 :
    sourceHashes "oug_29_2025" = some
      (0x91782f5d121e4c4e048cdc9d2a4921012db6249869eafb5a99d7633a6509e162,
       0xbe8e706767368629f018b3e36f14ee9cd73409e16be52e7d2849eb7ba8f2db5e) := by decide +kernel

theorem pin_legea_102_2025 :
    sourceHashes "legea_102_2025" = some
      (0x1afb24597e5dd476755a5a7a3a2b668427a733390572099e305c67deee88ff89,
       0x293ee6d2979fdb2c469e1af1842669d80a3f8b870914872894e78c1fa5473ab6) := by decide +kernel

theorem pin_opanaf_1337_2024_procedura :
    sourceHashes "opanaf_1337_2024_procedura" = some
      (0x37e1e767911ec0a81c05985bdf95ee4c6080e9f8147b3410a4caea50a51da7d7,
       0x2279e0c36c399ff567c9d50c7bc4990950c61ecc3db3aad63bd5d75fb5fcf994) := by decide +kernel

theorem pin_opanaf_1337_2024_order :
    sourceHashes "opanaf_1337_2024_order" = some
      (0x3046896cf23123598a02a36bb99d268f4f725718e10156ff364482c2aae8869c,
       0x9d18b1b45879b81c3859c362d315f84328ded04525452d5f450a49d1ffeaffb2) := by decide +kernel

theorem pin_legea_207_2015_cpf :
    sourceHashes "legea_207_2015_cpf" = some
      (0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff,
       0xa21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d) := by decide +kernel

/-! Civil months are validated at construction. Month arithmetic crosses December and
    chooses the last existing day for a leap-day anniversary. All lei ranges are inclusive. -/

structure CivilMonth where
  year : Int
  number : Nat
  valid : 1 ≤ number ∧ number ≤ 12
deriving DecidableEq, Repr

def CivilMonth.plus (m : CivilMonth) (n : Nat) : CivilMonth :=
  let index := m.number - 1 + n
  ⟨m.year + (index / 12 : Nat), index % 12 + 1, by omega⟩

def CivilMonth.lastDay (m : CivilMonth) : Day :=
  ymd m.year m.number (daysInMonth m.year m.number)

structure CivilDate where
  month : CivilMonth
  day : Nat
  valid : 1 ≤ day ∧ day ≤ daysInMonth month.year month.number
deriving DecidableEq, Repr

def CivilDate.toDay (d : CivilDate) : Day := ymd d.month.year d.month.number d.day

def CivilDate.anniversary (d : CivilDate) : Day :=
  ymd (d.month.year + 1) d.month.number (min d.day (daysInMonth (d.month.year + 1) d.month.number))

structure FineLei where
  minimum : Nat
  maximum : Nat
deriving DecidableEq, Repr

/-- Exact, unrounded minor units. A percentage of one ban can be fractional. -/
def percentageBani (pct baseBani : Nat) : Rat := (baseBani : Rat) * (pct : Rat) / 100

namespace EFactura

inductive Relationship where
  | b2bEstablished | b2bNonEstablishedRoVat | b2bOther
  | b2g | publicInstitutionArt9_1 | b2c
deriving DecidableEq, Repr

inductive Document where
  | invoice | qualifyingSimplifiedFiscalReceipt | otherSimplifiedInvoice
  | outsideVatOrBaseWithoutArt319IssueDuty
deriving DecidableEq, Repr

inductive Supply where
  | ordinary | exportGoods | intraEuGoods (otherMemberStateVatIdCommunicated : Bool)
deriving DecidableEq, Repr

inductive Registry where
  | neither | optional | mandatory
deriving DecidableEq, Repr

/-- Art. 10^6(1) enumerates OG 26/2000 associations and foundations, other nonprofits,
    political parties and religious denominations, all subject to the Art. 316 nonregistration test. -/
inductive NonprofitType where
  | associationOrFoundationOG26 | otherNonprofitAssociation | politicalParty | religiousDenomination
deriving DecidableEq, Repr

structure Party where
  art294jThroughNOrTreatyCulturalInstitute : Bool
  nonprofit : Option NonprofitType
  vatRegisteredArt316 : Bool
  naturalPersonFarmerArt315_1 : Bool
  registry : Registry
deriving DecidableEq, Repr

def Party.nonprofitArt10_6 (p : Party) : Bool := p.nonprofit.isSome && !p.vatRegisteredArt316

inductive IssuerRole where
  | supplier | enforcementOrganForSupplier
deriving DecidableEq, Repr

/-- The Art. IX note supplies the sunset of the temporary CNP derogation. Its
    applicability to a historical invoice is explicit when the commencement is needed. -/
inductive SupplierId where
  | other | cnp (temporaryOG6DerogationInForce : Bool)
deriving DecidableEq, Repr

structure Invoice where
  issued : Day
  relationship : Relationship
  issuerRole : IssuerRole
  issuerEstablished : Bool
  placeOfSupplyRo : Bool
  classifiedOrSpecialSecurityContract : Bool
  supplierId : SupplierId
  seller : Party
  buyer : Party
  document : Document
  supply : Supply
deriving DecidableEq, Repr

/-- The relationship includes the statutory taxable-person qualifications. An elected channel
    remains distinguishable from a statutory mandate. Historical means the previous wording
    required to decide this particular case is absent from the consolidated text. -/
inductive Scope where
  | mandatory | elective | elected | outside | historicalTextNeeded
deriving DecidableEq, Repr

def election (p : Party) : Scope := if p.registry = .optional then .elected else .elective

/-- Contract and territorial scope before the personal and documentary exceptions.
    Legea 139/2022 Art. II is reproduced in the notes to OUG 120/2021 Art. 2. -/
def relationshipScope (i : Invoice) : Scope :=
  match i.relationship with
  | .b2g =>
    if i.classifiedOrSpecialSecurityContract then .outside
    else if !i.issuerEstablished then election i.seller
    else if i.issued ≥ ymd 2022 7 1 then .mandatory else .historicalTextNeeded
  | .publicInstitutionArt9_1 =>
    if i.issued ≥ ymd 2024 7 1 && i.issuerEstablished && i.placeOfSupplyRo &&
        !i.classifiedOrSpecialSecurityContract then .mandatory else .outside
  | rel =>
    if !i.issuerEstablished then
      if rel = .b2c then .outside else election i.seller
    else if !i.placeOfSupplyRo then .outside
    else match rel with
      | .b2bEstablished => if i.issued ≥ ymd 2024 7 1 then .mandatory else .historicalTextNeeded
      | .b2bNonEstablishedRoVat => if i.issued ≥ eFacturaOug89EffDay then .mandatory else .outside
      | .b2c => if i.issued ≥ ymd 2025 1 1 then .mandatory
                else if i.issued ≥ ymd 2024 7 1 then .elective else .outside
      | _ => .outside

def nonprofitDeferral (d : Day) : Bool :=
  ymd 2024 7 1 ≤ d && d < ymd 2025 7 1

/-- Art. 10^6(4). The deadline for an entity already carrying on economic activity
    differs from that for one starting after 30 June 2025. -/
inductive RegistrationDuty where
  | none | byJulyFirst2025 | beforeEconomicStart (start : Day) (entryWithinWorkingDays : Nat)
deriving DecidableEq, Repr

def nonprofitRegistration (p : Party) (economicStart : Option Day) : RegistrationDuty :=
  if !p.nonprofitArt10_6 || p.registry = .optional then .none
  else match economicStart with
    | none => .none
    | some d => if d < ymd 2025 7 1 then .byJulyFirst2025 else .beforeEconomicStart d 3

def invoiceScope (i : Invoice) : Scope := Id.run do
  let base := relationshipScope i
  if base ≠ .mandatory then return base
  if i.document = .outsideVatOrBaseWithoutArt319IssueDuty then return .outside
  let b2b := i.relationship = .b2bEstablished || i.relationship = .b2bNonEstablishedRoVat
  if b2b || i.relationship = .b2c then
    if i.document = .qualifyingSimplifiedFiscalReceipt then return .outside
    if b2b && i.issued < ymd 2025 1 1 &&
        (i.document = .otherSimplifiedInvoice || i.supply = .intraEuGoods true) then
      return .historicalTextNeeded
    if b2b && i.supply = .intraEuGoods true then return .outside
  if i.issued ≥ ymd 2024 7 1 then
    if i.seller.art294jThroughNOrTreatyCulturalInstitute then return election i.seller
    if i.buyer.art294jThroughNOrTreatyCulturalInstitute && i.buyer.registry ≠ .optional then
      return .outside
    if i.seller.nonprofitArt10_6 && nonprofitDeferral i.issued then return election i.seller
    if i.buyer.nonprofitArt10_6 && !(i.buyer.registry = .optional ||
        (i.issued ≥ ymd 2025 7 1 && i.buyer.registry = .mandatory)) then return .outside
    if let .cnp temporary := i.supplierId then
      if i.relationship ≠ .b2bNonEstablishedRoVat then
        if i.issued ≥ ymd 2026 6 1 then return election i.seller
        if i.issued ≥ ymd 2026 1 30 && temporary then return .outside
        if i.issued ≥ ymd 2026 1 1 then return .historicalTextNeeded
    if i.seller.naturalPersonFarmerArt315_1 || i.buyer.naturalPersonFarmerArt315_1 then
      if i.issued < ymd 2026 6 1 then return .historicalTextNeeded
      if i.seller.naturalPersonFarmerArt315_1 then return election i.seller
      if i.buyer.registry ≠ .optional then return .outside
  return base

/-- Separate Art. 319 delivery to the customer, in addition to the system.
    Art. 10(1^2) and Art. 10^1(4), in their respective periods of application. -/
def separateArt319Delivery (rel : Relationship) (issued : Day) (buyerRegistry : Registry) : Bool :=
  match rel with
  | .b2bNonEstablishedRoVat => issued ≥ eFacturaOug89EffDay
  | .b2c => issued ≥ ymd 2024 7 1 && (issued < ymd 2026 6 1 || buyerRegistry ≠ .optional)
  | _ => false

private def andThen {α β : Type} (f : α → Verdict β) : Verdict α → Verdict β
  | .value x => f x
  | .blocked why => .blocked why
  | .ask q yes no => .ask q (andThen f yes) (andThen f no)

/-- Each increment excludes the anchor and skips weekends and Romanian holidays. Each roll
    uses the bridge's range guard, including the final roll across the end of 2032. -/
def workingDaysAfter (d : Day) (n : Nat) : Verdict Day :=
  if d < holidayTableMinDay || holidayTableMaxDay < d then .blocked (.missing [.historicalText 139 1])
  else match n with
    | 0 => .value d
    | k + 1 =>
      andThen (fun next => workingDaysAfter next k) (nextWorkingDayVerdict (d + 1))

/-- Arts. 10(7), 10^1(2^1). The caller supplies the Art. 319(16) latest issue day.
    Both caps use the regime of the issued invoice. Counting from the earlier anchor
    gives the earlier deadline. Calendar-day counting requires no holiday data. -/
def transmissionDeadline (issued latestLegalIssue : Day) : Verdict Day :=
  let anchor := min issued latestLegalIssue
  if issued < ymd 2024 7 1 then .blocked (.missing [.historicalText 10 7])
  else if issued < eFacturaOug89EffDay then .value (anchor + 5)
  else if holidayTableMaxDay < issued then .blocked (.missing [.historicalText 139 1])
  else workingDaysAfter anchor eFacturaWorkingDaysDeadline

/-- No transmission date is issued for exempt or optional cases. B2G obligations arise
    under different articles, outside the two deadline provisions formalized here. -/
def mandatoryDeadline (i : Invoice) (latestLegalIssue : Day) : Verdict (Option Day) :=
  match invoiceScope i with
  | .historicalTextNeeded => .blocked (.missing [.historicalText 10 1])
  | .mandatory =>
    match i.relationship with
    | .b2bEstablished | .b2bNonEstablishedRoVat | .b2c =>
      andThen (fun d => .value (some d)) (transmissionDeadline i.issued latestLegalIssue)
    | _ => .value none
  | _ => .value none

inductive Taxpayer where
  | largeLegalPerson | mediumLegalPerson | otherLegalPerson | naturalPerson
deriving DecidableEq, Repr

def lateBand : Taxpayer → FineLei
  | .largeLegalPerson => ⟨5000, 10000⟩
  | .mediumLegalPerson => ⟨2500, 5000⟩
  | .otherLegalPerson | .naturalPerson => ⟨1000, 2500⟩

/-- Art. 13^2(1)(a),(b) concern the two established parties under Art. 10(1).
    Receipt and recording are cumulative on the buyer's side. -/
inductive B2BConduct where
  | issuerFailedArt10_1 | buyerReceivedOutsideSystem (recorded : Bool)
deriving DecidableEq, Repr

def offSystemFineBani (i : Invoice) (conduct : B2BConduct) (totalBani : Nat)
    (constitutesCrime : Bool) : Verdict Rat :=
  if constitutesCrime || i.relationship ≠ .b2bEstablished || conduct = .buyerReceivedOutsideSystem false then .value 0
  else if i.issuerRole = .enforcementOrganForSupplier && conduct = .issuerFailedArt10_1 then .value 0
  else match invoiceScope i with
    | .mandatory => .value (percentageBani 15 totalBani)
    | .historicalTextNeeded => .blocked (.missing [.historicalText 10 1])
    | _ => .value 0

/-- One established issuer, one calendar month of due dates, one offence under the
    indicated letter even for several invoices. B2C letter (d) starts 1 July 2025. -/
inductive LateOffence where
  | b2bArt10_7 | b2cArt10_1
deriving DecidableEq, Repr

def lateFine (offence : LateOffence) (taxpayer : Taxpayer) (dueMonth : CivilMonth)
    (breachesInDueMonth : Nat) (constitutesCrime : Bool) : FineLei :=
  let start := if offence = .b2cArt10_1 then ymd 2025 7 1 else ymd 2024 7 1
  if constitutesCrime || breachesInDueMonth = 0 || dueMonth.lastDay < start then ⟨0, 0⟩
  else lateBand taxpayer

structure Transmission where
  invoice : Invoice
  latestLegalIssue : Day
  sent : Option Day
deriving DecidableEq, Repr

/-- Art. 13^2(1)(c),(d). Group by the month of the computed deadline. Each list
    belongs to one issuer. A proven breach fixes the monthly band. An unresolved
    deadline blocks assessment when no other entry establishes a breach. -/
def lateInMonth (o : LateOffence) (m : CivilMonth) (asOf : Day) (entry : Transmission) : Verdict Bool :=
  let i := entry.invoice
  let relevant := match o with
    | .b2bArt10_7 => i.relationship = .b2bEstablished || i.relationship = .b2bNonEstablishedRoVat
    | .b2cArt10_1 => i.relationship = .b2c
  if !relevant || i.issuerRole ≠ .supplier then .value false
  else andThen (fun due => .value (due.any fun d =>
    ymd m.year m.number 1 ≤ d && d ≤ m.lastDay && d < asOf && !(entry.sent.any fun sent => sent ≤ d)))
    (mandatoryDeadline i entry.latestLegalIssue)

def assessLateMonth (o : LateOffence) (p : Taxpayer) (m : CivilMonth) (asOf : Day)
    (entries : List Transmission) (constitutesCrime : Bool) : Verdict FineLei :=
  let band := lateFine o p m 1 constitutesCrime
  if band.maximum = 0 then .value band
  else
    entries.foldr (fun entry remaining =>
      if remaining = .value band then remaining
      else andThen (fun late => if late then .value band else remaining) (lateInMonth o m asOf entry))
      (.value ⟨0, 0⟩)

/-- Art. 10^2 transfers the duty to the enforcement organ issuing for the supplier.
    Counts are established violations in the applicable B2B/B2C class, per invoice. -/
def enforcementFine (rel : Relationship) (issued : Day) (violatingInvoices : Nat)
    (constitutesCrime : Bool) : FineLei :=
  if !constitutesCrime && ((rel = .b2bEstablished && issued ≥ ymd 2024 7 1) ||
      (rel = .b2c && issued ≥ ymd 2025 7 1)) then ⟨5000 * violatingInvoices, 10000 * violatingInvoices⟩
  else ⟨0, 0⟩

/-- Assessment for one established failure by the organ acting under Art. 10^2. -/
def fineForEnforcementBreach (i : Invoice) (constitutesCrime : Bool) : Verdict FineLei :=
  if i.issuerRole ≠ .enforcementOrganForSupplier || constitutesCrime then .value ⟨0, 0⟩
  else match invoiceScope i with
    | .mandatory => .value (enforcementFine i.relationship i.issued 1 false)
    | .historicalTextNeeded => .blocked (.missing [.historicalText 10 1])
    | _ => .value ⟨0, 0⟩

/-- Art. 13^3 refers to OG 2/2001. Applicability of the payment facility, including
    any overriding derogation, must be established separately. Monetary input is the
    statutory minimum in bani (including a fixed fine where legally eligible). -/
inductive PaymentFacility where
  | available | excluded | undetermined
deriving DecidableEq, Repr

def halfMinimumBani (facility : PaymentFacility) (minimumBani : Rat) (served paid : Day) :
    Verdict (Option Rat) :=
  if paid < served || served + 15 < paid then .value none
  else match facility with
    | .available => .value (some (minimumBani / 2))
    | .excluded => .value none
    | .undetermined => .blocked (.missing [.historicalText 28 1])

/-- Payment for a lei-denominated fine band uses its statutory minimum. -/
def halfMinimumForBand (facility : PaymentFacility) (fine : FineLei) (served paid : Day) :
    Verdict (Option Rat) :=
  if fine.maximum = 0 then .value none
  else halfMinimumBani facility ((fine.minimum * 100 : Nat) : Rat) served paid

end EFactura
namespace ETransport

inductive RoadMovement where
  | domesticHighFiscalRisk | domesticOrdinary | international | outsideRomanianPublicRoads
deriving DecidableEq, Repr

inductive Art16Exception where
  | diplomaticMilitaryOrProtectedContract | exciseUnderEmcs | postalParcel
deriving DecidableEq, Repr

/-- One indivisible consignment ("partida de bunuri"). Gross mass includes packaging.
    Value at declaration excludes VAT. Grams and bani retain both strict thresholds. -/
structure Consignment where
  movement : RoadMovement
  exception : Option Art16Exception
  grossGrams : Nat
  valueExVatBani : Nat
deriving DecidableEq, Repr

def meetsThresholds (mmtaKg grossGrams valueExVatBani : Nat) : Bool :=
  eTransportMmtaMinKg ≤ mmtaKg &&
    (1000 * eTransportWeightGtKg < grossGrams || 100 * eTransportValueGtLei < valueExVatBani)

def monitored (mmtaKg : Nat) (c : Consignment) : Bool :=
  (c.movement = .domesticHighFiscalRisk || c.movement = .international) &&
    c.exception.isNone && meetsThresholds mmtaKg c.grossGrams c.valueExVatBani

/-- Procedure Art. 3(5)-(7). Mixed loads report all goods of a qualifying consignment.
    Groupage generates one UIT per qualifying consignment on the vehicle. -/
def uitCount (mmtaKg : Nat) (consignments : List Consignment) : Nat :=
  (consignments.filter (monitored mmtaKg)).length

inductive Operation where
  | standard | intraEuAcquisition | transitInboundForStorageOrRegroupingArt2_9g
  | nonTransferOrCallOffStockArt2_9j
deriving DecidableEq, Repr

def validityDays : Operation → Nat
  | .standard => 5
  | .intraEuAcquisition | .transitInboundForStorageOrRegroupingArt2_9g
  | .nonTransferOrCallOffStockArt2_9j => 15

/-- Actual border presentation, import presentation or first movement, as applicable.
    The within-day ordinal preserves event order, including events in the same minute. -/
structure Instant where
  day : Day
  orderWithinDay : Nat
deriving DecidableEq, Repr

def Instant.noLater (x y : Instant) : Bool :=
  x.day < y.day || (x.day = y.day && x.orderWithinDay ≤ y.orderWithinDay)

def canDeclare (declaredStart : Day) (submission actualCutoff : Instant) : Bool :=
  declaredStart - 3 ≤ submission.day && submission.noLater actualCutoff

def expiresExclusive (op : Operation) (declaredStart : Day) : Day :=
  declaredStart + validityDays op

def usableOn (op : Operation) (declaredStart onDay : Day) : Bool :=
  declaredStart ≤ onDay && onDay < expiresExclusive op declaredStart

inductive EditField where
  | goodsName | characteristics | quantity | consideration | other
deriving DecidableEq, Repr

def correctionCutoff (finished : CivilDate) : Day :=
  let following := finished.month.plus 1
  ymd following.year following.number 25

/-- Art. 11(5), effective 11 November 2024. The 25th follows the completion
    month even when the code started or expired in a different month. -/
def postExpiryEdit (op : Operation) (declaredStart : Day) (finished : CivilDate)
    (field : EditField) (edit : Day) : Bool :=
  ymd 2024 11 11 ≤ edit && field ≠ .other && declaredStart ≤ finished.toDay &&
    finished.toDay ≤ edit && expiresExclusive op declaredStart ≤ edit && edit ≤ correctionCutoff finished

inductive Person where
  | natural | legal
deriving DecidableEq, Repr

def operatorFine : Person → FineLei
  | .natural => ⟨10000, 50000⟩
  | .legal => ⟨20000, 100000⟩

inductive Offence where
  | failureToDeclareArt9 | expiredUitArt11_2 | unlawfulUnloadingArt11_4   -- letter a
  | differentQuantity                                                    -- letter b
  | otherDataOrCommunication                                             -- letter c
  | driverGpsArt8_3 | driverDocumentsArt10_1                             -- letter d
  | operatorGpsArt8_2                                                    -- letter e
deriving DecidableEq, Repr

def qualifiesForConfiscation : Offence → Bool
  | .failureToDeclareArt9 | .expiredUitArt11_2 | .unlawfulUnloadingArt11_4 | .differentQuantity => true
  | _ => false

/-- OUG 129/2024 Art. II separately covered the operator through 31 March 2025.
    OUG 29/2025 covers the two GPS offences from publication through 31 December.
    The driver's obligation to present the transport documents is distinct. -/
def gpsSuspended (offence : Offence) (d : Day) : Bool :=
  (offence = .operatorGpsArt8_2 && ymd 2024 11 11 ≤ d && d ≤ ymd 2025 3 31) ||
    ((offence = .driverGpsArt8_3 || offence = .operatorGpsArt8_2) &&
      ymd 2025 4 24 ≤ d && d < ymd 2026 1 1)

structure AccountingEvidence where
  findingAfterCompletion : Bool
  supportingDocumentsInPeriod : Bool
  accountsInPeriodWhereApplicable : Bool
deriving DecidableEq, Repr

def accountingException (offence : Offence) (e : AccountingEvidence) : Bool :=
  offence = .failureToDeclareArt9 && e.findingAfterCompletion &&
    e.supportingDocumentsInPeriod && e.accountsInPeriodWhereApplicable

/-- Central register for the same operator, restricted to Art. 13^1(1)(a),(b).
    The clock starts on the first sanction date. The new event is the offence date. -/
inductive PriorSanctions where
  | none
  | series (firstSanction : CivilDate) (additionalSanctions : Nat)
deriving DecidableEq, Repr

/-- Count prior qualifying sanctions in the stipulated twelve-calendar-month series.
    Alin. (5) includes the anniversary, (8) restarts a late second offence;
    (6) and (7) state the rates for the third and subsequent offences. -/
def previousInWindow (prior : PriorSanctions) (offenceDay : Day) : Option Nat :=
  match prior with
  | .none => some 0
  | .series first additional =>
    if offenceDay < first.toDay then none
    else if offenceDay ≤ first.anniversary then some (additional + 1)
    else some 0

def confiscationPercent : Nat → Nat
  | 0 => 0
  | 1 => 15
  | 2 => 50
  | _ + 3 => 100

structure Sanction where
  fineLei : FineLei
  confiscatedBani : Rat
deriving DecidableEq, Repr

/-- Art. 13^1(2)-(9), in the progressive regime effective 21 November 2024.
    Legea 102/2025 approves OUG 129/2024. The accounting exception removes only confiscation for the Art. 9(2),(3) breach.
    The caller establishes the offence and applicability to the particular operator
    (including the delayed 2024 AEO commencement) before assessing a sanction. -/
def assess (p : Person) (offence : Offence) (offenceDay : Day) (prior : PriorSanctions)
    (e : AccountingEvidence) (undeclaredBani : Nat) (constitutesCrime : Bool) : Verdict Sanction :=
  if constitutesCrime || gpsSuspended offence offenceDay then .value ⟨⟨0, 0⟩, 0⟩
  else if offenceDay < ymd 2024 11 21 then .blocked (.missing [.historicalText 13 1])
  else if offence = .driverGpsArt8_3 || offence = .driverDocumentsArt10_1 then .value ⟨⟨5000, 10000⟩, 0⟩
  else if !qualifiesForConfiscation offence || accountingException offence e then .value ⟨operatorFine p, 0⟩
  else match previousInWindow prior offenceDay with
    | none => .blocked (.outOfScope 131)  -- inconsistent register chronology
    | some count => .value ⟨operatorFine p, percentageBani (confiscationPercent count) undeclaredBani⟩

end ETransport
namespace SAFT

/-- Annex 5 pts. 1.1, 1.2 and 5. Financial institutions in the specified large
    category have their own reference date. A validated election binds the former
    medium taxpayer from validation during its optional period. -/
inductive Cohort where
  | largeAlsoIn2021 | newLargeOnJan1_2022 | mediumAtEnd2021 | smallContinuing
  | nonresidentRoVatOnly | formerLargeNowMedium | formerLargeNowSmall
  | formerMedium (validatedElection : Option Day) | smallPromotedToMediumJan2023
  | largeFinancialInstitution
  | largeAsfAdministratorOrBroker (effective : Day) (afterReference : ymd 2023 1 1 < effective)
deriving DecidableEq, Repr

def referenceDay : Cohort → Day
  | .largeAlsoIn2021 => ymd 2022 1 1
  | .newLargeOnJan1_2022 => ymd 2022 7 1
  | .mediumAtEnd2021 | .formerLargeNowMedium | .smallPromotedToMediumJan2023
  | .largeFinancialInstitution => ymd 2023 1 1
  | .largeAsfAdministratorOrBroker d _ => d
  | .smallContinuing | .formerLargeNowSmall | .nonresidentRoVatOnly => ymd 2025 1 1
  | .formerMedium election =>
    match election with
    | some d => if ymd 2023 1 1 ≤ d && d < ymd 2025 1 1 then d else ymd 2025 1 1
    | none => ymd 2025 1 1

/-- Annex 5 pt. 4(a)-(l),(q), in the OPANAF 407/2025 consolidation. -/
inductive ExemptForm where
  | pfa | individualEnterprise | familyEnterprise | naturalPersonForProfit | familyAssociation
  | lawyerPartnershipOrSoleOffice | notarialPractice | individualMedicalOffice
  | insolvencyPractitioners | professionalSoleLimitedLiabilityEnterprise
  | publicInstitution | administrativeAuthority | otherRegulatedLiberalProfessionOrPractice
deriving DecidableEq, Repr

/-- Permanent and conditional categories in Annex 5 pts. 3-4. The classified-information
    exception requires that filing would reveal the protected information. Single-entry
    treatment ends when the entity elects to keep double-entry books. -/
inductive Filer where
  | listedPt3
  | exemptForm (form : ExemptForm)
  | holdsClassifiedInformation (filingWouldRevealIt : Bool)
  | nonprofitOrOtherEntity (keepsDoubleEntry : Bool)
  | otherLegalPerson (mustKeepDoubleEntry : Bool)
deriving DecidableEq, Repr

def coveredForm : Filer → Bool
  | .listedPt3 => true
  | .exemptForm _ => false
  | .holdsClassifiedInformation reveals => !reveals
  | .nonprofitOrOtherEntity doubleEntry | .otherLegalPerson doubleEntry => doubleEntry

inductive Suspension where
  | tradeRegister (interval : Window)
  | authorizingBody (interval : Window)
deriving DecidableEq, Repr

def Suspension.applies (s : Suspension) (d : Day) : Bool :=
  match s with
  | .tradeRegister w | .authorizingBody w => w.contains d

structure Taxpayer where
  form : Filer
  cohort : Cohort
  registrationDay : Day
  alreadyObligedSince : Option Day
  suspension : Option Suspension
deriving DecidableEq, Repr

/-- Annex 5 pts. 1.1(g), 2. New registrations enter on registration when later
    than the reference date. Subsequent reclassification preserves an existing duty. -/
def startDay (t : Taxpayer) : Day :=
  let cohortStart := referenceDay t.cohort
  max t.registrationDay (match t.alreadyObligedSince with
    | some prior => min prior cohortStart
    | none => cohortStart)

def requiredOn (t : Taxpayer) (d : Day) : Bool :=
  coveredForm t.form && startDay t ≤ d && !(t.suspension.any fun s => s.applies d)

inductive Cadence where
  | monthly | quarterly
deriving DecidableEq, Repr

inductive VatPeriod where
  | month | quarter | halfYear | year | unregistered
deriving DecidableEq, Repr

def cadence : VatPeriod → Cadence
  | .month => .monthly
  | .quarter | .halfYear | .year | .unregistered => .quarterly

inductive ReportingPeriod where
  | month (m : CivilMonth)
  | quarter (year : Int) (q : RoFiscal.L3.CPFBridge.Quarter)
deriving DecidableEq, Repr

def ReportingPeriod.endMonth : ReportingPeriod → CivilMonth
  | .month m => m
  | .quarter y q => ⟨y, 3 * q.toNat, by cases q <;> decide⟩

def ReportingPeriod.cadence : ReportingPeriod → Cadence
  | .month _ => .monthly
  | .quarter .. => .quarterly

def ReportingPeriod.due (p : ReportingPeriod) : Day := (p.endMonth.plus 1).lastDay

/-- Annex 4 pt. 5. The ordinal is one-based. -/
def graceMonths : Cadence → Nat → Nat
  | .monthly, 1 => 6
  | .monthly, 2 => 5
  | .monthly, 3 => 4
  | .monthly, 4 => 3
  | .monthly, 5 => 2
  | .quarterly, 1 => 3
  | _, _ => 0

def periodIndex (frequency : Cadence) (m : CivilMonth) : Int :=
  match frequency with
  | .monthly => 12 * m.year + (m.number - 1 : Nat)
  | .quarterly => 4 * m.year + ((m.number - 1) / 3 : Nat)

/-- Count reporting periods from the period in which liability first took effect.
    A late or missing return cannot create a fresh first reporting period. -/
def reportOrdinal (firstLiableMonth : CivilMonth) (p : ReportingPeriod) : Option Nat :=
  let delta := periodIndex p.cadence p.endMonth - periodIndex p.cadence firstLiableMonth
  if delta < 0 then none else some (delta.toNat + 1)

/-- Annex 4 pt. 5(2). Count calendar months from the close of the reporting period,
    using the close of the target month. The ordinary filing deadline stays in force. -/
def graceEnd (firstLiableMonth : CivilMonth) (p : ReportingPeriod) : Option Day := do
  let ordinal ← reportOrdinal firstLiableMonth p
  let months := graceMonths p.cadence ordinal
  if months = 0 then none else some (p.endMonth.plus months).lastDay

inductive Filing where
  | regular (firstLiableMonth : CivilMonth) (period : ReportingPeriod)
  | active (financialStatementsDeadline : Day)
  | stocuri (requestAndDeadline : Option (Day × Day))
deriving DecidableEq, Repr

structure FilingDates where
  ordinary : Day
  grace : Option Day
deriving DecidableEq, Repr

inductive FilingSchedule where
  | noFilingDue | dates (d : FilingDates) | inventoryRequestUnderThirtyDays
deriving DecidableEq, Repr

def filingSchedule : Filing → FilingSchedule
  | .regular first p =>
    if (reportOrdinal first p).isSome then .dates ⟨p.due, graceEnd first p⟩ else .noFilingDue
  | .active d => .dates ⟨d, none⟩
  | .stocuri none => .noFilingDue
  | .stocuri (some (requested, due)) =>
    if requested + 30 ≤ due then .dates ⟨due, none⟩ else .inventoryRequestUnderThirtyDays

inductive Breach where
  | nonFiling | incorrectOrIncomplete
deriving DecidableEq, Repr

def fineBand : Breach → FineLei
  | .nonFiling => ⟨1000, 5000⟩
  | .incorrectOrIncomplete => ⟨500, 1500⟩

/-- The first liable month used for grace must contain the actual start day, including
    any preserved duty under Annex 5 pt. 2. A later registration category cannot reset grace. -/
def matchesLiabilityStart (t : Taxpayer) : Filing → Bool
  | .regular first _ => ymd first.year first.number 1 ≤ startDay t && startDay t ≤ first.lastDay
  | _ => true

/-- CPF Art. 337^1 and Annex 4 pt. 5(3). A valid filing by the ordinary or grace
    deadline keeps its protection on subsequent inspection. A still-open grace
    period defers assessment even when no valid filing has yet been received.
    The input is an established breach of the indicated kind; statutory correction
    relief, when established, is supplied separately. -/
def assessFine (t : Taxpayer) (liabilityDay : Day) (filing : Filing) (breach : Breach)
    (assessed : Day) (validFiledOn : Option Day) (statutoryCorrectionRelief : Bool) : Verdict FineLei :=
  if !requiredOn t liabilityDay || statutoryCorrectionRelief then .value ⟨0, 0⟩
  else if !matchesLiabilityStart t filing then .blocked (.outOfScope 406)
  else match filingSchedule filing with
    | .noFilingDue => .value ⟨0, 0⟩
    | .inventoryRequestUnderThirtyDays => .blocked (.outOfScope 406)
    | .dates dates =>
      let limit := max dates.ordinary (dates.grace.getD dates.ordinary)
      if assessed ≤ limit || validFiledOn.any (fun d => d ≤ limit) then .value ⟨0, 0⟩
      else .value (fineBand breach)

end SAFT
/-! Universal properties of the computations and kernel-checked statutory boundary cases. -/

namespace EFactura

theorem calendarDeadline_eq (issued cap : Day)
    (fromJuly : ¬ issued < ymd 2024 7 1) (oldRegime : issued < eFacturaOug89EffDay) :
    transmissionDeadline issued cap = .value (min issued cap + 5) := by
  simp [transmissionDeadline, fromJuly, oldRegime]

theorem workingDeadline_eq (issued cap : Day) (fromJuly : ¬ issued < ymd 2024 7 1)
    (newRegime : ¬ issued < eFacturaOug89EffDay) (coveredIssue : ¬ holidayTableMaxDay < issued) :
    transmissionDeadline issued cap = workingDaysAfter (min issued cap) 5 := by
  simp [transmissionDeadline, fromJuly, newRegime, coveredIssue, eFacturaWorkingDaysDeadline]

theorem workingDays_block_outside (d : Day) (n : Nat)
    (h : d < holidayTableMinDay ∨ holidayTableMaxDay < d) :
    workingDaysAfter d n = .blocked (.missing [.historicalText 139 1]) := by
  cases n <;> rcases h with h | h <;> simp [workingDaysAfter, h]

theorem lateFine_monthly_unit (o : LateOffence) (p : Taxpayer) (m : CivilMonth) (n : Nat) :
    lateFine o p m (n + 1) false = lateFine o p m 1 false := by simp [lateFine]

theorem enforcement_per_b2b_invoice (d : Day) (n : Nat) (h : ymd 2024 7 1 ≤ d) :
    enforcementFine .b2bEstablished d n false = ⟨5000 * n, 10000 * n⟩ := by
  simp [enforcementFine, h]

theorem protectedPaymentExcluded (minimum : Rat) (service pay : Day) :
    halfMinimumBani .excluded minimum service pay = .value none := by
  simp [halfMinimumBani]

private def ordinaryParty : Party := ⟨false, none, true, false, .neither⟩

private def invoice (rel : Relationship) (d : Day) : Invoice :=
  ⟨d, rel, .supplier, true, true, false, .other, ordinaryParty, ordinaryParty, .invoice, .ordinary⟩

theorem invoiceMandates :
    invoiceScope (invoice .b2g (ymd 2022 7 1)) = .mandatory ∧
    invoiceScope {invoice .b2g (ymd 2026 1 1) with classifiedOrSpecialSecurityContract := true} = .outside ∧
    invoiceScope (invoice .b2c (ymd 2024 12 31)) = .elective ∧
    invoiceScope (invoice .b2c (ymd 2025 1 1)) = .mandatory ∧
    invoiceScope (invoice .b2bNonEstablishedRoVat (ymd 2025 12 31)) = .outside ∧
    invoiceScope (invoice .b2bNonEstablishedRoVat (ymd 2026 1 1)) = .mandatory := by decide +kernel

theorem art10DocumentAndSupplyTests :
    let i := invoice .b2bEstablished (ymd 2026 6 1)
    invoiceScope {i with document := .qualifyingSimplifiedFiscalReceipt} = .outside ∧
    invoiceScope {i with document := .otherSimplifiedInvoice} = .mandatory ∧
    invoiceScope {i with supply := .intraEuGoods true} = .outside ∧
    invoiceScope {i with supply := .intraEuGoods false} = .mandatory ∧
    invoiceScope {i with supply := .exportGoods, relationship := .b2bOther} = .outside ∧
    invoiceScope {i with supply := .exportGoods} = .mandatory ∧
    invoiceScope {i with placeOfSupplyRo := false} = .outside := by decide +kernel

theorem specialPartiesTests :
    let i := invoice .b2bEstablished (ymd 2026 6 1)
    let farmer := {ordinaryParty with naturalPersonFarmerArt315_1 := true}
    let mission := {ordinaryParty with art294jThroughNOrTreatyCulturalInstitute := true}
    invoiceScope {i with seller := farmer} = .elective ∧
    invoiceScope {i with buyer := farmer} = .outside ∧
    invoiceScope {i with buyer := {farmer with registry := .optional}} = .mandatory ∧
    invoiceScope {i with seller := mission} = .elective ∧
    invoiceScope {i with buyer := {mission with registry := .optional}} = .mandatory ∧
    invoiceScope {i with supplierId := .cnp false} = .elective ∧
    separateArt319Delivery .b2c i.issued .optional = false ∧
    separateArt319Delivery .b2bNonEstablishedRoVat i.issued .optional = true := by decide +kernel

theorem nonprofitBoundary :
    let ngo := {ordinaryParty with nonprofit := some .associationOrFoundationOG26, vatRegisteredArt316 := false}
    let i := invoice .b2bEstablished (ymd 2025 6 30)
    invoiceScope {i with seller := ngo} = .elective ∧
    invoiceScope {i with seller := ngo, issued := ymd 2025 7 1} = .mandatory ∧
    invoiceScope {i with seller := {ngo with vatRegisteredArt316 := true}} = .mandatory ∧
    invoiceScope {i with buyer := {ngo with registry := .mandatory}} = .outside ∧
    invoiceScope {i with buyer := {ngo with registry := .mandatory}, issued := ymd 2025 7 1} = .mandatory ∧
    nonprofitRegistration ngo (some (ymd 2025 6 30)) = .byJulyFirst2025 ∧
    nonprofitRegistration ngo (some (ymd 2025 7 1)) = .beforeEconomicStart (ymd 2025 7 1) 3 := by
  decide +kernel

theorem transmissionCutover :
    transmissionDeadline (ymd 2024 7 1) (ymd 2024 7 1) = .value (ymd 2024 7 6) ∧
    transmissionDeadline (ymd 2025 12 31) (ymd 2026 1 15) = .value (ymd 2026 1 5) ∧
    transmissionDeadline (ymd 2026 1 1) (ymd 2026 1 15) = .value (ymd 2026 1 13) ∧
    transmissionDeadline (ymd 2026 1 12) (ymd 2026 1 8) = .value (ymd 2026 1 15) := by decide +kernel

theorem uncoveredDeadlines :
    transmissionDeadline (ymd 2026 1 1) (ymd 2024 12 31) = .blocked (.missing [.historicalText 139 1]) ∧
    transmissionDeadline (ymd 2032 12 29) (ymd 2032 12 31) = .blocked (.missing [.historicalText 139 1]) ∧
    transmissionDeadline (ymd 2033 1 1) (ymd 2033 1 1) = .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

theorem scopeToMonthlyFine :
    let i := invoice .b2c (ymd 2026 1 1)
    let jan : CivilMonth := ⟨2026, 1, by decide⟩
    let due := ymd 2026 1 13
    let entry : Transmission := ⟨i, ymd 2026 1 15, none⟩
    mandatoryDeadline i entry.latestLegalIssue = .value (some due) ∧
    assessLateMonth .b2cArt10_1 .mediumLegalPerson jan due [entry] false = .value ⟨0, 0⟩ ∧
    assessLateMonth .b2cArt10_1 .mediumLegalPerson jan (due + 1)
      [{entry with sent := some due}] false = .value ⟨0, 0⟩ ∧
    assessLateMonth .b2cArt10_1 .mediumLegalPerson jan (due + 1)
      [entry, {entry with sent := some (due + 1)}] false = .value ⟨2500, 5000⟩ ∧
    assessLateMonth .b2cArt10_1 .mediumLegalPerson jan (due + 1)
      [{entry with invoice := {i with document := .qualifyingSimplifiedFiscalReceipt}}] false = .value ⟨0, 0⟩ := by
  decide +kernel

theorem b2bIssuerPercentage (i : Invoice) (total : Nat) (scope : invoiceScope i = .mandatory)
    (relation : i.relationship = .b2bEstablished) (role : i.issuerRole = .supplier) :
    offSystemFineBani i .issuerFailedArt10_1 total false = .value (percentageBani 15 total) := by
  simp [offSystemFineBani, relation, role, scope]

theorem invoiceSanctions :
    let i := invoice .b2bEstablished (ymd 2026 6 1)
    offSystemFineBani i .issuerFailedArt10_1 10001 false = .value ((30003 : Rat) / 20) ∧
    offSystemFineBani i (.buyerReceivedOutsideSystem true) 10001 false = .value ((30003 : Rat) / 20) ∧
    offSystemFineBani i (.buyerReceivedOutsideSystem false) 10001 false = .value 0 ∧
    offSystemFineBani {i with relationship := .b2bNonEstablishedRoVat} .issuerFailedArt10_1 10001 false =
      .value 0 ∧
    lateFine .b2cArt10_1 .largeLegalPerson ⟨2025, 6, by decide⟩ 4 false = ⟨0, 0⟩ ∧
    lateFine .b2cArt10_1 .largeLegalPerson ⟨2025, 7, by decide⟩ 4 false = ⟨5000, 10000⟩ ∧
    lateBand .mediumLegalPerson = ⟨2500, 5000⟩ ∧ lateBand .naturalPerson = ⟨1000, 2500⟩ ∧
    lateBand .otherLegalPerson = ⟨1000, 2500⟩ ∧
    enforcementFine .b2c i.issued 3 false = ⟨15000, 30000⟩ ∧
    fineForEnforcementBreach {i with issuerRole := .enforcementOrganForSupplier} false = .value ⟨5000, 10000⟩ ∧
    halfMinimumForBand .available (lateBand .mediumLegalPerson) 0 15 = .value (some 125000) ∧
    halfMinimumBani .available 250000 0 16 = .value none := by decide +kernel

end EFactura
namespace ETransport

theorem threshold_iff (mmta grams bani : Nat) :
    meetsThresholds mmta grams bani = true ↔
      2500 ≤ mmta ∧ (500000 < grams ∨ 1000000 < bani) := by
  change (decide (2500 ≤ mmta) && (decide (500000 < grams) || decide (1000000 < bani))) = true ↔ _
  simp

theorem exactGoodsThresholdsNeverSuffice (mmta : Nat) :
    meetsThresholds mmta 500000 1000000 = false := by simp [meetsThresholds, eTransportWeightGtKg,
      eTransportValueGtLei]

theorem expiryNeverUsable (op : Operation) (d : Day) :
    usableOn op d (expiresExclusive op d) = false := by simp [usableOn]

theorem editsAfterCutoffDenied (op : Operation) (d edit : Day) (finished : CivilDate) (f : EditField)
    (late : correctionCutoff finished < edit) : postExpiryEdit op d finished f edit = false := by
  simp [postExpiryEdit, late]

theorem lateSecondRestarts (first : CivilDate) (d : Day) (ordered : ¬ d < first.toDay)
    (late : first.anniversary < d) : previousInWindow (.series first 0) d = some 0 := by
  simp [previousInWindow, ordered, Int.not_le.mpr late]

theorem confiscationAtFourthOrLater (n : Nat) : confiscationPercent (n + 3) = 100 := rfl

theorem accountingPreservesFine (p : Person) (d : Day) (prior : PriorSanctions) (bani : Nat)
    (regime : ¬ d < ymd 2024 11 21) :
    assess p .failureToDeclareArt9 d prior ⟨true, true, true⟩ bani false = .value ⟨operatorFine p, 0⟩ := by
  simp [assess, regime, gpsSuspended, qualifiesForConfiscation, accountingException]

theorem qualifyingLoads :
    let load : Consignment := ⟨.international, none, 500000, 1000000⟩
    monitored 2500 load = false ∧
    monitored 2500 {load with grossGrams := 500001} = true ∧
    monitored 2500 {load with valueExVatBani := 1000001} = true ∧
    monitored 2499 {load with valueExVatBani := 1000001} = false ∧
    monitored 2500 {load with movement := .domesticHighFiscalRisk, grossGrams := 500001} = true ∧
    monitored 2500 {load with movement := .domesticOrdinary, grossGrams := 500001} = false ∧
    monitored 2500 {load with exception := some .postalParcel, grossGrams := 500001} = false ∧
    uitCount 2500 [load, load] = 0 ∧
    uitCount 2500 [{load with valueExVatBani := 1000001}, {load with grossGrams := 500001}] = 2 := by
  decide +kernel

theorem uitBoundaries :
    let d := ymd 2025 12 28
    let finish : CivilDate := ⟨⟨2026, 1, by decide⟩, 2, by decide⟩
    canDeclare d ⟨d - 4, 0⟩ ⟨d, 600⟩ = false ∧
    canDeclare d ⟨d - 3, 0⟩ ⟨d, 600⟩ = true ∧
    canDeclare d ⟨d, 600⟩ ⟨d, 600⟩ = true ∧ canDeclare d ⟨d, 601⟩ ⟨d, 600⟩ = false ∧
    usableOn .standard d (d - 1) = false ∧ usableOn .standard d (d + 4) = true ∧
    usableOn .standard d (d + 5) = false ∧ usableOn .intraEuAcquisition d (d + 14) = true ∧
    usableOn .intraEuAcquisition d (d + 15) = false ∧
    validityDays .transitInboundForStorageOrRegroupingArt2_9g = 15 ∧
    validityDays .nonTransferOrCallOffStockArt2_9j = 15 ∧
    postExpiryEdit .intraEuAcquisition d finish .quantity finish.toDay = false ∧
    postExpiryEdit .standard d finish .quantity (ymd 2026 2 25) = true ∧
    postExpiryEdit .standard d finish .other (ymd 2026 2 25) = false ∧
    postExpiryEdit .standard d finish .quantity (ymd 2026 2 26) = false := by decide +kernel

theorem confiscationScale :
    let first : CivilDate := ⟨⟨2025, 3, by decide⟩, 1, by decide⟩
    let d := ymd 2026 3 1
    let evidence : AccountingEvidence := ⟨true, true, true⟩
    assess .legal .differentQuantity d .none evidence 10003 false = .value ⟨⟨20000, 100000⟩, 0⟩ ∧
    assess .legal .differentQuantity d (.series first 0) evidence 10003 false =
      .value ⟨⟨20000, 100000⟩, (30009 : Rat) / 20⟩ ∧
    assess .natural .differentQuantity d (.series first 1) evidence 10003 false =
      .value ⟨⟨10000, 50000⟩, (10003 : Rat) / 2⟩ ∧
    assess .natural .differentQuantity d (.series first 2) evidence 10003 false =
      .value ⟨⟨10000, 50000⟩, 10003⟩ ∧
    assess .legal .failureToDeclareArt9 d (.series first 0) ⟨true, true, false⟩ 10003 false =
      .value ⟨⟨20000, 100000⟩, (30009 : Rat) / 20⟩ ∧
    assess .legal .failureToDeclareArt9 d (.series first 2) evidence 10003 false =
      .value ⟨⟨20000, 100000⟩, 0⟩ ∧
    assess .natural .differentQuantity (d + 1) (.series first 0) evidence 10003 false =
      .value ⟨⟨10000, 50000⟩, 0⟩ ∧
    (CivilDate.mk ⟨2024, 2, by decide⟩ 29 (by decide)).anniversary = ymd 2025 2 28 := by
  decide +kernel

theorem gpsAndDocuments :
    let before := ymd 2025 12 31
    let after := ymd 2026 1 1
    let fine (o : Offence) (d : Day) := assess .legal o d .none ⟨false, false, false⟩ 10000 false
    fine .driverGpsArt8_3 before = .value ⟨⟨0, 0⟩, 0⟩ ∧
    fine .operatorGpsArt8_2 before = .value ⟨⟨0, 0⟩, 0⟩ ∧
    fine .driverDocumentsArt10_1 before = .value ⟨⟨5000, 10000⟩, 0⟩ ∧
    fine .driverGpsArt8_3 after = .value ⟨⟨5000, 10000⟩, 0⟩ ∧
    fine .operatorGpsArt8_2 after = .value ⟨⟨20000, 100000⟩, 0⟩ := by decide +kernel

end ETransport
namespace SAFT

theorem exemptFormsNeverRequired (f : ExemptForm) (t : Taxpayer) (d : Day) :
    requiredOn {t with form := .exemptForm f} d = false := by simp [requiredOn, coveredForm]

theorem noGraceAfterFifthMonth (n : Nat) : graceMonths .monthly (n + 6) = 0 := by
  rfl

theorem noGraceAfterFirstQuarter (n : Nat) : graceMonths .quarterly (n + 2) = 0 := by
  rfl

theorem stockMinimum (requested due : Day) :
    filingSchedule (.stocuri (some (requested, due))) = .dates ⟨due, none⟩ ↔ requested + 30 ≤ due := by
  by_cases h : requested + 30 ≤ due <;> simp [filingSchedule, h]

theorem withinGraceNoFine (t : Taxpayer) (d assessed due grace : Day) (f : Filing) (b : Breach)
    (filed : Option Day) (liable : requiredOn t d = true) (start : matchesLiabilityStart t f = true)
    (schedule : filingSchedule f = .dates ⟨due, some grace⟩) (openPeriod : assessed ≤ grace) :
    assessFine t d f b assessed filed false = .value ⟨0, 0⟩ := by
  have withinLimit : assessed ≤ max due grace := Int.le_trans openPeriod (Int.le_max_right ..)
  simp [assessFine, liable, start, schedule, withinLimit]

theorem timelyCureKeepsGrace (t : Taxpayer) (d assessed due grace valid : Day) (f : Filing) (b : Breach)
    (liable : requiredOn t d = true) (start : matchesLiabilityStart t f = true)
    (schedule : filingSchedule f = .dates ⟨due, some grace⟩) (timely : valid ≤ grace) :
    assessFine t d f b assessed (some valid) false = .value ⟨0, 0⟩ := by
  have withinLimit : valid ≤ max due grace := Int.le_trans timely (Int.le_max_right ..)
  simp [assessFine, liable, start, schedule, withinLimit]

theorem rolloutAndForms :
    referenceDay .largeAlsoIn2021 = ymd 2022 1 1 ∧ referenceDay .newLargeOnJan1_2022 = ymd 2022 7 1 ∧
    referenceDay .mediumAtEnd2021 = ymd 2023 1 1 ∧ referenceDay .smallContinuing = ymd 2025 1 1 ∧
    referenceDay .nonresidentRoVatOnly = ymd 2025 1 1 ∧ referenceDay .largeFinancialInstitution = ymd 2023 1 1 ∧
    referenceDay (.formerMedium (some (ymd 2024 5 1))) = ymd 2024 5 1 ∧
    coveredForm (.holdsClassifiedInformation true) = false ∧ coveredForm (.holdsClassifiedInformation false) = true ∧
    coveredForm (.nonprofitOrOtherEntity false) = false ∧ coveredForm (.nonprofitOrOtherEntity true) = true ∧
    cadence .unregistered = .quarterly ∧ cadence .halfYear = .quarterly ∧ cadence .year = .quarterly := by
  decide +kernel

theorem referenceDateAndSuspension :
    let t : Taxpayer := ⟨.listedPt3, .smallContinuing, ymd 2025 3 12, none,
      some (.tradeRegister ⟨ymd 2025 5 1, some (ymd 2025 6 1)⟩)⟩
    requiredOn t (ymd 2025 3 11) = false ∧ requiredOn t (ymd 2025 3 12) = true ∧
    requiredOn t (ymd 2025 5 31) = false ∧ requiredOn t (ymd 2025 6 1) = true ∧
    startDay {t with registrationDay := ymd 2020 1 1, alreadyObligedSince := some (ymd 2023 1 1)} =
      ymd 2023 1 1 := by decide +kernel

theorem filingBoundaries :
    let first : CivilMonth := ⟨2025, 1, by decide⟩
    let feb : CivilMonth := ⟨2025, 2, by decide⟩
    let july := ymd 2025 7 31
    let quarter := ReportingPeriod.quarter 2025 .q1
    filingSchedule (.regular first (.month first)) = .dates ⟨ymd 2025 2 28, some july⟩ ∧
    filingSchedule (.regular first (.month feb)) = .dates ⟨ymd 2025 3 31, some july⟩ ∧
    (ReportingPeriod.month ⟨2024, 1, by decide⟩).due = ymd 2024 2 29 ∧
    (ReportingPeriod.quarter 2025 .q4).due = ymd 2026 1 31 ∧
    filingSchedule (.regular first quarter) = .dates ⟨ymd 2025 4 30, some (ymd 2025 6 30)⟩ ∧
    filingSchedule (.regular first (.quarter 2025 .q2)) = .dates ⟨july, none⟩ ∧
    graceMonths .monthly 1 = 6 ∧ graceMonths .monthly 2 = 5 ∧ graceMonths .monthly 3 = 4 ∧
    graceMonths .monthly 4 = 3 ∧ graceMonths .monthly 5 = 2 ∧ graceMonths .monthly 6 = 0 ∧
    filingSchedule (.active (ymd 2026 5 29)) = .dates ⟨ymd 2026 5 29, none⟩ ∧
    filingSchedule (.stocuri none) = .noFilingDue ∧
    filingSchedule (.stocuri (some (100, 129))) = .inventoryRequestUnderThirtyDays ∧
    filingSchedule (.stocuri (some (100, 130))) = .dates ⟨130, none⟩ ∧
    filingSchedule (.stocuri (some (100, 145))) = .dates ⟨145, none⟩ := by decide +kernel

theorem graceAndFines :
    let first : CivilMonth := ⟨2025, 1, by decide⟩
    let t : Taxpayer := ⟨.listedPt3, .smallContinuing, ymd 2022 1 1, none, none⟩
    let due := ymd 2025 7 31
    let f := Filing.regular first (.month first)
    let assess (b : Breach) (day : Day) (valid : Option Day) :=
      assessFine t first.lastDay f b day valid false
    assess .nonFiling due none = .value ⟨0, 0⟩ ∧
    assess .incorrectOrIncomplete due none = .value ⟨0, 0⟩ ∧
    assess .incorrectOrIncomplete (due + 20) (some due) = .value ⟨0, 0⟩ ∧
    assess .nonFiling (due + 1) none = .value ⟨1000, 5000⟩ ∧
    assess .incorrectOrIncomplete (due + 1) none = .value ⟨500, 1500⟩ ∧
    assess .nonFiling (due + 2) (some (due + 1)) = .value ⟨1000, 5000⟩ ∧
    assessFine t (ymd 2026 1 31) (.regular ⟨2026, 1, by decide⟩ (.quarter 2026 .q1))
      .nonFiling (ymd 2026 5 1) none false = .blocked (.outOfScope 406) := by decide +kernel

end SAFT

end RoFiscal.L2.Compliance2026_SpecB_Astra
