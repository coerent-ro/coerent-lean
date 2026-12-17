-- ABOUTME: Blind Lean 4 specification of Romanian Fiscal Code Title IX Arts. 473-483 (permit and certificate fees, advertising and display fees, shows tax).
-- ABOUTME: Self-contained core Lean 4.36.0; fixed-lei amounts pass an Art. 491 indexation guard, and kernel-checked theorems cover the rules.

namespace RoFiscal.BlindTitleIXRemOpus

/-!
# Title IX, Chapters V-VII: fees for certificates and permits, advertising, shows

Sources, and nothing else:
- `data/processed/fiscal_code_official.json`, snapshot 2026-12-10: Arts. 473-483, 489 and 491.
- `data/processed/tier1_article_manifest.json` (`lane_e_t9_rem`): all 11 articles are active, with no
  repealed paragraphs.
- `data/processed/batch_b_norme_tier1.json` (HG 1/2016, Titlul IX pct. 138-160).

Conventions:
- Money is `Int` bani (1 leu = 100 bani). Percentages are `Nat` basis points (1% = 100).
- `pct r x` is `max 0 x * r / 10000`, rounded down to whole bani. Title IX fixes no rounding; rounding
  down is this specification's choice, and the same holds for every other division below.
- Areas: certificate and drilling surfaces are whole square metres; the Art. 474 alin. (14) occupied
  surface and the Art. 478 display surface are in hundredths of a square metre, because Art. 478
  alin. (2) counts "fractiunii de metru patrat" and pct. 152 measures "23,38 mp".
- A result is a `Verdict`: an amount, an exemption with the provision that grants it, or a blocker
  naming the missing input. A fee is never computed from an input the law requires and the caller left out.

## The Art. 491 guard

Art. 491 alin. (1): "Pentru anul fiscal 2026, in cazul oricarui impozit sau oricarei taxe locale, care
consta intr-o anumita suma in lei sau care este stabilita pe baza unei anumite sume in lei, ... sumele
respective sunt cele corespunzatoare indexarii anuale, efectuate de catre consiliile locale ... Daca in
cursul anului 2025 nu s-a efectuat indexarea, ... se aplica ... nivelurile maxime prevazute de prezentul
cod, indexate anual."

Every lei amount of Arts. 474-478 (urbanism bands, the 0,01 lei/mp, the caps of 15, 8, 13, 9, 20, 80,
4.000, 8.000, 32 and 23 lei, the 0-15 lei/mp drilling band) therefore resolves only through
`resolveLevel`, which needs the cumulative indexation factor (`LocalContext.indexFactorBps`). The corpus
pins no Art. 491 inflation rate and no council decision, so the factor is an input. Without it the
result is `.blocked (.missingIndexationFactor _)`; the Code's base amounts are never returned as a
2026 final amount. Percentage rates (0,5%, 1%, 0,1%, 3%, 2%, 1-3%, 2%, 5%) are not lei amounts and are
not indexed.

Art. 489 alin. (1)-(2): the council may add "cote aditionale ... de pana la 100% fata de nivelurile
maxime". `LocalContext.additionalPct` (at most 100) raises every maximum a council level is checked
against. It does not change the Art. 491 fallback, which is the indexed maximum itself.
-/

/-! ## 1. Money, dates, provisions, verdicts -/

def lei (n : Int) : Int := n * 100

/-- `r` basis points of the non-negative part of `x`, rounded down to whole bani. -/
def pct (r : Nat) (x : Int) : Int := max 0 x * (r : Int) / 10000

structure Date where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

/-- Day number of a Gregorian date (H. Hinnant's days-from-civil, year 0 March 1 is day 0). Only
    differences and comparisons are used. -/
def Date.toDays (t : Date) : Nat :=
  let y := if t.m ≤ 2 then t.y - 1 else t.y
  let era := y / 400
  let yoe := y - era * 400
  let mp := (t.m + 9) % 12
  let doy := (153 * mp + 2) / 5 + t.d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- The 10th of the month after month `m` of year `y` (Art. 477 alin. (7), Art. 483 alin. (1)). -/
def tenthOfNextMonth (y m : Nat) : Date :=
  if m ≥ 12 then ⟨y + 1, 1, 10⟩ else ⟨y, m + 1, 10⟩

/-- A provision: article and paragraph (0 for an article without numbered paragraphs). -/
structure Cite where
  art : Nat
  para : Nat
deriving DecidableEq, Repr

inductive Blocker where
  /-- Art. 491 alin. (1): the provision's lei amount needs the year's indexation factor. -/
  | missingIndexationFactor (c : Cite)
  /-- The provision leaves the level or rate to the council, and none was given. -/
  | missingCouncilLevel (c : Cite)
  /-- The council level or rate lies outside the statutory band (indexed, plus any Art. 489 quota). -/
  | councilLevelOutOfBounds (c : Cite)
  /-- Art. 489 alin. (2): an additional quota above 100%. -/
  | additionalQuotaAbove100
deriving DecidableEq, Repr

inductive Verdict (α : Type) where
  | ok (v : α)
  | exempt (c : Cite)
  | blocked (b : Blocker)
deriving DecidableEq, Repr

def Verdict.map {α β : Type} (f : α → β) : Verdict α → Verdict β
  | .ok v => .ok (f v)
  | .exempt c => .exempt c
  | .blocked b => .blocked b

def Verdict.bind {α β : Type} (v : Verdict α) (f : α → Verdict β) : Verdict β :=
  match v with
  | .ok a => f a
  | .exempt c => .exempt c
  | .blocked b => .blocked b

/-! ## 2. Council levels and the Art. 491 indexation guard -/

/-- What a commune, town or municipality has in force for the year. -/
structure LocalContext where
  /-- Cumulative Art. 491 alin. (1) factor, in basis points, from the Code's lei amounts to this year's
      indexed maxima (10000 = no change). `none`: not established. -/
  indexFactorBps : Option Nat
  /-- Art. 489 alin. (1)-(2): additional quota over the maxima, in percent. -/
  additionalPct : Nat
deriving DecidableEq, Repr

/-- A fixed-lei level for the year. -/
inductive Level where
  /-- The level adopted by the council for the year (Art. 489^2 alin. (1), Art. 491 alin. (1), (4)). -/
  | council (amount : Int)
  /-- No indexation decision in 2025: the Code's maximum, indexed (Art. 491 alin. (1) last sentence). -/
  | statutoryMaximum
deriving DecidableEq, Repr

/-- A lei amount of the Code brought to the year by the factor, rounded down to whole bani. -/
def indexed (factorBps : Nat) (amount : Int) : Int := amount * (factorBps : Int) / 10000

/-- The highest level a council may adopt: the indexed maximum plus the Art. 489 quota. -/
def councilCeiling (ctx : LocalContext) (factorBps : Nat) (hi : Int) : Int :=
  indexed factorBps hi * (100 + ctx.additionalPct : Nat) / 100

/-- Resolve the year's level for a provision whose Code band is `lo`..`hi` lei amounts (in bani). -/
def resolveLevel (ctx : LocalContext) (c : Cite) (lo hi : Int) (lvl : Level) : Verdict Int :=
  if ctx.additionalPct > 100 then .blocked .additionalQuotaAbove100
  else match ctx.indexFactorBps with
    | none => .blocked (.missingIndexationFactor c)
    | some f =>
      match lvl with
      | .statutoryMaximum => .ok (indexed f hi)
      | .council a =>
        if indexed f lo ≤ a ∧ a ≤ councilCeiling ctx f hi then .ok a
        else .blocked (.councilLevelOutOfBounds c)

/-- A percentage rate set by the council within `lo`..`hi` basis points; Art. 489 raises the maximum.
    Percentages are not lei amounts, so Art. 491 does not apply. -/
def resolveRate (ctx : LocalContext) (c : Cite) (lo hi : Nat) (rate : Option Nat) : Verdict Nat :=
  if ctx.additionalPct > 100 then .blocked .additionalQuotaAbove100
  else match rate with
    | none => .blocked (.missingCouncilLevel c)
    | some r =>
      if lo ≤ r ∧ r ≤ hi * (100 + ctx.additionalPct) / 100 then .ok r
      else .blocked (.councilLevelOutOfBounds c)

/-! ## 3. Art. 473 and the documents of Chapter V -/

/-- Norme pct. 138 lit. a)-l) and the Art. 475 authorizations. Art. 473: the fee is paid "inainte de a i
    se elibera certificatul, avizul sau autorizatia". -/
inductive Document where
  | urbanismCert | urbanismExtension | urbanismEndorsement
  | buildingPermit | buildingPermitExtension | demolitionPermit | drillingPermit
  | siteOrganizationPermit | campingPermit | publicSpacePlacement | utilityConnection
  | streetAddressCert
  | sanitaryPermit | producerCert | horecaAuthorization
deriving DecidableEq, Repr

def Document.all : List Document :=
  [.urbanismCert, .urbanismExtension, .urbanismEndorsement, .buildingPermit, .buildingPermitExtension,
   .demolitionPermit, .drillingPermit, .siteOrganizationPermit, .campingPermit, .publicSpacePlacement,
   .utilityConnection, .streetAddressCert, .sanitaryPermit, .producerCert, .horecaAuthorization]

/-- Art. 473: the fee is due before the document is issued. -/
def feeDueBeforeIssue (_ : Document) : Bool := true

/-! ## 4. Art. 474: urbanism certificates, building and other permits -/

/-- Art. 474 alin. (1) lit. a)-e): the lei band for an urban certificate of `area` square metres, or
    `none` above 1.000 mp (lit. f)). Bands: "pana la 150 mp, inclusiv 5-6", "intre 151 si 250 mp,
    inclusiv 6-7", "intre 251 si 500 mp, inclusiv 7-9", "intre 501 si 750 mp, inclusiv 9-12",
    "intre 751 si 1.000 mp, inclusiv 12-14". -/
def urbanismBand (area : Nat) : Option (Int × Int) :=
  if area ≤ 150 then some (lei 5, lei 6)
  else if area ≤ 250 then some (lei 6, lei 7)
  else if area ≤ 500 then some (lei 7, lei 9)
  else if area ≤ 750 then some (lei 9, lei 12)
  else if area ≤ 1000 then some (lei 12, lei 14)
  else none

/-- Lit. f): "14 + 0,01 lei/mp, pentru fiecare mp care depaseste 1.000 mp". Both lei amounts are
    indexed (Art. 491); 0,01 lei is one ban, so the Code amount is 1.400 bani + 1 ban per excess mp,
    indexed in one step. -/
def urbanismAbove1000 (factorBps : Nat) (area : Nat) : Int :=
  indexed factorBps (lei 14 + ((area - 1000 : Nat) : Int))

/-- Alin. (1): urban certificate. Up to 1.000 mp the council level of the band applies (pct. 145
    alin. (3): "se stabilesc de catre consiliile locale ... intre limitele ... prevazute"). -/
def urbanismUrbanFee (ctx : LocalContext) (area : Nat) (lvl : Level) : Verdict Int :=
  let c : Cite := ⟨474, 1⟩
  match urbanismBand area with
  | some (lo, hi) => resolveLevel ctx c lo hi lvl
  | none =>
    if ctx.additionalPct > 100 then .blocked .additionalQuotaAbove100
    else match ctx.indexFactorBps with
      | none => .blocked (.missingIndexationFactor c)
      | some f => .ok (urbanismAbove1000 f area)

inductive Zone where
  | urban
  | rural
deriving DecidableEq, Repr

/-- Alin. (2): rural certificate "egala cu 50% din taxa stabilita conform alin. (1)". -/
def urbanismFee (ctx : LocalContext) (zone : Zone) (area : Nat) (lvl : Level) : Verdict Int :=
  (urbanismUrbanFee ctx area lvl).map fun fee =>
    match zone with
    | .urban => fee
    | .rural => pct 5000 fee

/-- Alin. (3) and alin. (8): extending a certificate or a building permit costs "30% din cuantumul
    taxei pentru eliberarea certificatului sau a autorizatiei initiale". -/
def extensionFee (initialFee : Int) : Int := pct 3000 initialFee

/-- Alin. (4): endorsement by the urbanism commission, "pana la 15 lei, inclusiv". -/
def urbanismEndorsementFee (ctx : LocalContext) (lvl : Level) : Verdict Int :=
  resolveLevel ctx ⟨474, 4⟩ 0 (lei 15) lvl

inductive BuildingUse where
  /-- Alin. (5): "cladire rezidentiala sau cladire-anexa". -/
  | residential
  /-- Alin. (6): "alte constructii decat cele mentionate la alin. (5)". -/
  | other
deriving DecidableEq, Repr

/-- Alin. (5): 0,5%; alin. (6): 1%. -/
def buildingPermitRateBps : BuildingUse → Nat
  | .residential => 50
  | .other => 100

/-- Alin. (7) lit. a): the declared value of the works (pct. 141 lit. a): including installations,
    excluding VAT). Lit. b) and pct. 141 lit. b): for a residential building the value is not below the
    Art. 457 taxable value. -/
def buildingPermitBase (use : BuildingUse) (worksValue taxableValue457 : Int) : Int :=
  match use with
  | .residential => max worksValue taxableValue457
  | .other => worksValue

def buildingPermitFee (use : BuildingUse) (declaredValue taxableValue457 : Int) : Int :=
  pct (buildingPermitRateBps use) (buildingPermitBase use declaredValue taxableValue457)

/-- Alin. (7) lit. d)-e): the fee on the real value of the works, less the fee paid at issuance.
    Positive: owed by the permit holder; negative: refunded by the local authority. -/
def buildingPermitRegularization (use : BuildingUse) (paidFee realValue taxableValue457 : Int) : Int :=
  buildingPermitFee use realValue taxableValue457 - paidFee

/-- Alin. (7) lit. c): the final-value declaration is due "in termen de 15 zile de la data finalizarii
    lucrarilor ..., dar nu mai tarziu de 15 zile de la data la care expira autorizatia". Day numbers. -/
def finalDeclarationDeadline (completion expiry : Date) : Nat :=
  min (completion.toDays + 15) (expiry.toDays + 15)

/-- Lit. d): the authority sets the fee "pana in cea de-a 15-a zi, inclusiv" from the filing; lit. e):
    the difference is paid or refunded by the 15th day from the communication. -/
def regularizationAssessmentDeadline (filing : Date) : Nat := filing.toDays + 15

def regularizationPaymentDeadline (communication : Date) : Nat := communication.toDays + 15

/-- Pct. 141 lit. d): works not started and the permit not extended: the fee is refunded on a request
    filed within 30 days from the permit's expiry. -/
def unusedPermitRefundDeadline (expiry : Date) : Nat := expiry.toDays + 30

/-- Alin. (9) and pct. 141 lit. e)-f): demolition, 0,1% of the taxable value of the demolished part
    (for works that are not buildings, the declared real value). -/
def demolitionFee (value : Int) : Int := pct 10 value

/-- Alin. (10): drilling and excavation, square metres actually affected times a council value
    "cuprinsa intre 0 si 15 lei". -/
def drillingFee (ctx : LocalContext) (affectedSqm : Nat) (lvl : Level) : Verdict Int :=
  (resolveLevel ctx ⟨474, 10⟩ 0 (lei 15) lvl).map fun perSqm => (affectedSqm : Int) * perSqm

/-- Alin. (11): within 30 days of finishing, the affected surface is declared and the fee
    regularized to that surface. Positive: owed; negative: refunded. -/
def drillingRegularization (ctx : LocalContext) (authorizedSqm actualSqm : Nat) (lvl : Level) : Verdict Int :=
  (drillingFee ctx actualSqm lvl).bind fun actual =>
    (drillingFee ctx authorizedSqm lvl).map fun authorized => actual - authorized

def drillingDeclarationDeadline (phasesCompleted : Date) : Nat := phasesCompleted.toDays + 30

/-- Alin. (12): site organization not covered by another building permit, 3% of its authorized value. -/
def siteOrganizationFee (authorizedValue : Int) : Int := pct 300 authorizedValue

/-- Alin. (13): tents, cabins, caravans or campsites, 2% of the authorized value of the works. -/
def campingFee (authorizedValue : Int) : Int := pct 200 authorizedValue

/-- Alin. (14): kiosks, containers, stalls, cabins, display spaces, panels, signs on public ways,
    "pana la 8 lei, inclusiv, pentru fiecare metru patrat". Surface in hundredths of a square metre. -/
def publicSpacePlacementFee (ctx : LocalContext) (surfaceCentiSqm : Nat) (lvl : Level) : Verdict Int :=
  (resolveLevel ctx ⟨474, 14⟩ 0 (lei 8) lvl).map fun perSqm => (surfaceCentiSqm : Int) * perSqm / 100

/-- Alin. (15) and pct. 145 alin. (1): "pana la 13 lei, inclusiv, pentru fiecare racord", owed by the
    utility provider for each installation/beneficiary. -/
def utilityConnectionFee (ctx : LocalContext) (connections : Nat) (lvl : Level) : Verdict Int :=
  (resolveLevel ctx ⟨474, 15⟩ 0 (lei 13) lvl).map fun perConnection => (connections : Int) * perConnection

/-- Alin. (16) and pct. 145 alin. (2): street address certificate, "pana la 9 lei, inclusiv", per certificate. -/
def streetAddressFee (ctx : LocalContext) (lvl : Level) : Verdict Int :=
  resolveLevel ctx ⟨474, 16⟩ 0 (lei 9) lvl

/-! ## 5. Art. 475: authorizations for activities -/

/-- Alin. (1) and pct. 146: sanitary operating permit, "pana la 20 lei, inclusiv", annual, paid in
    full before issuance whatever part of the year remains, not refunded on suspension. -/
def sanitaryPermitFee (ctx : LocalContext) (lvl : Level) : Verdict Int :=
  resolveLevel ctx ⟨475, 1⟩ 0 (lei 20) lvl

/-- Alin. (2) and pct. 147: producer certificate or sales booklet, "pana la 80 lei, inclusiv". -/
def producerCertFee (ctx : LocalContext) (lvl : Level) : Verdict Int :=
  resolveLevel ctx ⟨475, 2⟩ 0 (lei 80) lvl

/-- Alin. (3): CAEN groups 561, 563 and 932. -/
def horecaCaenGroups : List Nat := [561, 563, 932]

/-- Alin. (3) lit. a)-b): "pana la 4.000 lei, pentru o suprafata de pana la 500 mp, inclusiv" and "pana
    la 8.000 lei pentru o suprafata mai mare de 500 mp". `none` for other CAEN groups. -/
def horecaFee (ctx : LocalContext) (caenGroup : Nat) (areaSqm : Nat) (lvl : Level) : Option (Verdict Int) :=
  if caenGroup ∈ horecaCaenGroups then
    some (resolveLevel ctx ⟨475, 3⟩ 0 (if areaSqm ≤ 500 then lei 4000 else lei 8000) lvl)
  else none

/-! ## 6. Art. 476: exemptions -/

/-- Art. 476 alin. (1) lit. a)-k). -/
inductive MandatoryExemption where
  /-- a) war veterans, war widows, unremarried widows of war veterans. -/
  | warVeteran
  /-- b) persons under Decree-law 118/1990 art. 1 and OG 105/1999 art. 1. -/
  | persecutedPerson
  /-- c) places of worship or annex buildings. -/
  | placeOfWorship
  /-- d) state public-domain transport infrastructure. -/
  | stateTransportInfrastructure
  /-- e) works of national, county or local public interest. -/
  | publicInterestWorks
  /-- f) the beneficiary is a public institution. -/
  | publicInstitution
  /-- g) concessioned motorways and railways (building permits only). -/
  | concessionedMotorwayRailway
  /-- h) institutions coordinated by the education and youth-and-sport ministries. -/
  | educationOrSportInstitution
  /-- i) a testamentary foundation supporting national culture and humanitarian, social, cultural actions. -/
  | testamentaryFoundation
  /-- j) an organization whose only activity is free social services in specialized units. -/
  | freeSocialServices
  /-- k) a natural calamity. -/
  | naturalCalamity
deriving DecidableEq, Repr

def MandatoryExemption.all : List MandatoryExemption :=
  [.warVeteran, .persecutedPerson, .placeOfWorship, .stateTransportInfrastructure, .publicInterestWorks,
   .publicInstitution, .concessionedMotorwayRailway, .educationOrSportInstitution, .testamentaryFoundation,
   .freeSocialServices, .naturalCalamity]

def isUrbanismOrBuilding : Document → Bool
  | .urbanismCert | .urbanismExtension | .buildingPermit | .buildingPermitExtension => true
  | _ => false

def isBuilding : Document → Bool
  | .buildingPermit | .buildingPermitExtension => true
  | _ => false

/-- Which documents each exemption reaches. Lit. a)-b): "certificatele, avizele si autorizatiile";
    lit. g): "autorizatiile de construire"; the others: "certificatele de urbanism si autorizatiile de
    construire". Reading: an extension is the same certificate or permit, so it is covered too. -/
def MandatoryExemption.covers : MandatoryExemption → Document → Bool
  | .warVeteran, _ => true
  | .persecutedPerson, _ => true
  | .concessionedMotorwayRailway, doc => isBuilding doc
  | _, doc => isUrbanismOrBuilding doc

/-- Art. 476 alin. (2) lit. a)-d): grounds on which a council may exempt or reduce (pct. 148). -/
inductive OptionalReliefGround where
  | monumentWorksByOwner | monumentProtectionZone | seismicRiskReduction | urbanRegeneration
deriving DecidableEq, Repr

/-- A council relief under alin. (2): ground and reduction in percent (100 = exemption). -/
structure CouncilRelief where
  ground : OptionalReliefGround
  reductionPct : Nat
deriving DecidableEq, Repr

/-- Apply Art. 476 to a computed fee. A mandatory exemption wins; otherwise a council relief reduces
    the fee (capped at 100%). -/
def applyArt476 (doc : Document) (exemptions : List MandatoryExemption) (relief : Option CouncilRelief)
    (fee : Verdict Int) : Verdict Int :=
  if exemptions.any (fun e => e.covers doc) then .exempt ⟨476, 1⟩
  else match relief with
    | none => fee
    | some r =>
      if r.reductionPct ≥ 100 then .exempt ⟨476, 2⟩
      else fee.map fun f => f - pct (r.reductionPct * 100) f

/-! ## 7. Arts. 477-479: advertising -/

inductive AdvertisingChannel where
  /-- Art. 477 alin. (1)-(2): "ziare si alte tiparituri, ... radio, televiziune si internet". -/
  | massMedia
  | other
deriving DecidableEq, Repr

/-- Art. 477 alin. (6) and pct. 149: every payment for the service except VAT, including decoration
    and maintenance. -/
def advertisingValue (serviceExVat decorationAndMaintenance : Int) : Int :=
  serviceExVat + decorationAndMaintenance

/-- Art. 477 alin. (4)-(5): council rate "cuprinsa intre 1% si 3%" on the value. Art. 479 alin. (1):
    no tax for public institutions unless advertising an economic activity. -/
def advertisingServicesTax (ctx : LocalContext) (rate : Option Nat) (channel : AdvertisingChannel)
    (beneficiaryPublicInstitution advertisesEconomicActivity : Bool)
    (serviceExVat decorationAndMaintenance : Int) : Verdict Int :=
  match channel with
  | .massMedia => .exempt ⟨477, 1⟩
  | .other =>
    if beneficiaryPublicInstitution && !advertisesEconomicActivity then .exempt ⟨479, 1⟩
    else (resolveRate ctx ⟨477, 5⟩ 100 300 rate).map fun r =>
      pct r (advertisingValue serviceExVat decorationAndMaintenance)

/-- Art. 477 alin. (7) and pct. 150 alin. (2): declared and paid monthly, "pana la data de 10 a lunii
    urmatoare celei in care a intrat in vigoare contractul". -/
def advertisingDeadline (contractYear contractMonth : Nat) : Date :=
  tenthOfNextMonth contractYear contractMonth

inductive DisplayPlace where
  /-- Art. 478 alin. (2) lit. a) and pct. 152 alin. (2): where the person carries on an economic activity
      (a shop sign counts as a display). -/
  | economicActivitySite
  /-- Lit. b): any other panel, display or structure. -/
  | elsewhere
deriving DecidableEq, Repr

/-- Lit. a) "pana la 32 lei, inclusiv"; lit. b) "pana la 23 lei, inclusiv", per square metre. -/
def displayCap : DisplayPlace → Int
  | .economicActivitySite => lei 32
  | .elsewhere => lei 23

/-- Art. 479 alin. (1)-(5) and Art. 478 alin. (1). -/
inductive DisplayExemption where
  /-- Art. 479 alin. (1): public institution not advertising an economic activity. -/
  | publicInstitution
  /-- Alin. (2): the owner who rents the structure out; the tenant pays under Art. 477. -/
  | rentedToAnother
  /-- Alin. (3): inside buildings. -/
  | insideBuilding
  /-- Alin. (4): energy-installation identification, warning or traffic markings, public-utility and
      educational information. -/
  | publicUtilityMarking
  /-- Alin. (5): on vehicles not built for advertising. -/
  | ordinaryVehicle
  /-- Art. 478 alin. (1): the display falls under Art. 477. -/
  | coveredByArt477
deriving DecidableEq, Repr

def DisplayExemption.cite : DisplayExemption → Cite
  | .publicInstitution => ⟨479, 1⟩
  | .rentedToAnother => ⟨479, 2⟩
  | .insideBuilding => ⟨479, 3⟩
  | .publicUtilityMarking => ⟨479, 4⟩
  | .ordinaryVehicle => ⟨479, 5⟩
  | .coveredByArt477 => ⟨478, 1⟩

/-- Pct. 153: "Fractiunile mai mici de o luna se rotunjesc la luna": every calendar month touched,
    first to last (1-12), counts in full. -/
def displayMonths (firstMonth lastMonth : Nat) : Nat := lastMonth + 1 - firstMonth

/-- Art. 478 alin. (2)-(3) and pct. 151 alin. (3): surface (hundredths of m², pct. 152 alin. (1): the
    imaginary rectangle holding every element) times the council's indexed level per m², recalculated
    for the months displayed. -/
def displayTax (ctx : LocalContext) (place : DisplayPlace) (surfaceCentiSqm : Nat) (months : Nat)
    (lvl : Level) (exemption : Option DisplayExemption) : Verdict Int :=
  match exemption with
  | some e => .exempt e.cite
  | none =>
    (resolveLevel ctx ⟨478, 2⟩ 0 (displayCap place) lvl).map fun perSqm =>
      (surfaceCentiSqm : Int) * perSqm * (min months 12 : Nat) / (100 * 12)

/-- Art. 478 alin. (4): two equal instalments by 31 March and 30 September; a total up to 50 lei owed to
    the same budget is paid in full by the first date. The second instalment takes the odd ban. -/
def displayInstalments (year : Nat) (total : Int) : List (Date × Int) :=
  if total ≤ lei 50 then [(⟨year, 3, 31⟩, total)]
  else [(⟨year, 3, 31⟩, total / 2), (⟨year, 9, 30⟩, total - total / 2)]

/-- Art. 478 alin. (5): declaration within 30 days from placing the structure. -/
def displayDeclarationDeadline (placed : Date) : Nat := placed.toDays + 30

/-! ## 8. Arts. 480-483: shows tax -/

inductive ShowKind where
  /-- Art. 481 alin. (2) lit. a): theatre, ballet, opera, operetta, philharmonic concert or other musical
      event, cinema, circus, any domestic or international sports competition. -/
  | listedCultureOrSport
  /-- Lit. b): any other artistic event. -/
  | otherArtistic
deriving DecidableEq, Repr

/-- Lit. a) "pana la 2%"; lit. b) "pana la 5%". -/
def showRateCapBps : ShowKind → Nat
  | .listedCultureOrSport => 200
  | .otherArtistic => 500

/-- Art. 481 alin. (1), (3) and pct. 159: ticket and pass receipts without VAT, less the sums paid for
    charity under a written contract in force before ticket sales. -/
def showTaxBase (receiptsExVat charityUnderPriorContract : Int) : Int :=
  receiptsExVat - charityUnderPriorContract

/-- Art. 480 alin. (1), Art. 481 alin. (1)-(2), Art. 482: "Spectacolele organizate in scopuri umanitare
    sunt scutite". -/
def showTax (ctx : LocalContext) (kind : ShowKind) (rate : Option Nat) (humanitarian : Bool)
    (receiptsExVat charityUnderPriorContract : Int) : Verdict Int :=
  if humanitarian then .exempt ⟨482, 0⟩
  else (resolveRate ctx ⟨481, 2⟩ 0 (showRateCapBps kind) rate).map fun r =>
    pct r (showTaxBase receiptsExVat charityUnderPriorContract)

/-- Art. 483 alin. (1)-(2): paid and declared monthly "pana la data de 10, inclusiv, a lunii urmatoare
    celei in care a avut loc spectacolul". -/
def showTaxDeadline (showYear showMonth : Nat) : Date := tenthOfNextMonth showYear showMonth

/-! ## 9. Concrete theorems (kernel-checked) -/

section Concrete

/-- A context with an example cumulative factor of 1,25 (12500 bps) and no additional quota. The
    factor is illustrative: the corpus pins none. -/
def ctx125 : LocalContext := ⟨some 12500, 0⟩

def ctxNone : LocalContext := ⟨none, 0⟩

def ctxQuota50 : LocalContext := ⟨some 12500, 50⟩

-- Art. 491 guard: no factor, no fixed-lei fee.
theorem no_factor_blocks_every_fixed_fee :
    urbanismFee ctxNone .urban 120 .statutoryMaximum = .blocked (.missingIndexationFactor ⟨474, 1⟩) ∧
    urbanismFee ctxNone .urban 2000 (.council (lei 5)) = .blocked (.missingIndexationFactor ⟨474, 1⟩) ∧
    sanitaryPermitFee ctxNone .statutoryMaximum = .blocked (.missingIndexationFactor ⟨475, 1⟩) ∧
    horecaFee ctxNone 561 300 .statutoryMaximum = some (.blocked (.missingIndexationFactor ⟨475, 3⟩)) ∧
    displayTax ctxNone .elsewhere 1000 12 .statutoryMaximum none =
      .blocked (.missingIndexationFactor ⟨478, 2⟩) := by decide +kernel

-- Fallback without a council indexation decision: the indexed maximum, not the 2016 amount.
theorem fallback_is_indexed_maximum :
    sanitaryPermitFee ctx125 .statutoryMaximum = .ok (lei 25) ∧
    horecaFee ctx125 563 500 .statutoryMaximum = some (.ok (lei 5000)) ∧
    horecaFee ctx125 563 501 .statutoryMaximum = some (.ok (lei 10000)) ∧
    horecaFee ctx125 4711 501 .statutoryMaximum = none ∧
    streetAddressFee ctx125 .statutoryMaximum = .ok 1125 := by decide +kernel

-- Urbanism certificate bands, inclusive upper bounds; rural 50%; above 1.000 mp.
theorem urbanism_bands :
    urbanismFee ctx125 .urban 150 .statutoryMaximum = .ok 750 ∧
    urbanismFee ctx125 .urban 151 .statutoryMaximum = .ok 875 ∧
    urbanismFee ctx125 .urban 1000 .statutoryMaximum = .ok (lei 17 + 50) ∧
    urbanismFee ctx125 .rural 1000 .statutoryMaximum = .ok 875 ∧
    urbanismFee ctx125 .urban 3000 .statutoryMaximum = .ok (lei 42 + 50) := by decide +kernel

theorem urbanism_council_level_checked :
    urbanismFee ctx125 .urban 100 (.council 700) = .ok 700 ∧
    urbanismFee ctx125 .urban 100 (.council 600) = .blocked (.councilLevelOutOfBounds ⟨474, 1⟩) ∧
    urbanismFee ctx125 .urban 100 (.council 751) = .blocked (.councilLevelOutOfBounds ⟨474, 1⟩) ∧
    urbanismFee ctxQuota50 .urban 100 (.council 1125) = .ok 1125 := by decide +kernel

theorem extensions_30pct :
    extensionFee (lei 1000) = lei 300 ∧ extensionFee 875 = 262 := by decide +kernel

-- Building permits.
theorem building_permits :
    buildingPermitFee .residential (lei 400000) (lei 300000) = lei 2000 ∧
    buildingPermitFee .residential (lei 200000) (lei 300000) = lei 1500 ∧
    buildingPermitFee .other (lei 200000) (lei 300000) = lei 2000 ∧
    buildingPermitRegularization .residential (lei 2000) (lei 500000) (lei 300000) = lei 500 ∧
    buildingPermitRegularization .other (lei 2000) (lei 150000) 0 = lei (-500) := by decide +kernel

theorem building_permit_deadlines :
    finalDeclarationDeadline ⟨2026, 3, 1⟩ ⟨2026, 12, 31⟩ = (Date.toDays ⟨2026, 3, 16⟩) ∧
    finalDeclarationDeadline ⟨2027, 3, 1⟩ ⟨2026, 12, 31⟩ = (Date.toDays ⟨2027, 1, 15⟩) ∧
    regularizationPaymentDeadline ⟨2026, 2, 20⟩ = (Date.toDays ⟨2026, 3, 7⟩) ∧
    unusedPermitRefundDeadline ⟨2026, 12, 15⟩ = (Date.toDays ⟨2027, 1, 14⟩) := by decide +kernel

theorem percent_permits :
    demolitionFee (lei 300000) = lei 300 ∧ siteOrganizationFee (lei 10000) = lei 300 ∧
    campingFee (lei 10000) = lei 200 := by decide +kernel

theorem drilling :
    drillingFee ctx125 100 (.council (lei 10)) = .ok (lei 1000) ∧
    drillingFee ctx125 100 (.council (lei 19)) = .blocked (.councilLevelOutOfBounds ⟨474, 10⟩) ∧
    drillingRegularization ctx125 100 80 (.council (lei 10)) = .ok (lei (-200)) ∧
    drillingFee ctx125 100 (.council 0) = .ok 0 := by decide +kernel

theorem placement_connections :
    publicSpacePlacementFee ctx125 2338 .statutoryMaximum = .ok 23380 ∧
    utilityConnectionFee ctx125 3 .statutoryMaximum = .ok 4875 ∧
    urbanismEndorsementFee ctx125 .statutoryMaximum = .ok 1875 ∧
    producerCertFee ctx125 (.council (lei 50)) = .ok (lei 50) := by decide +kernel

-- Exemptions.
theorem art476_exemptions :
    applyArt476 .urbanismCert [.placeOfWorship] none (.ok (lei 10)) = .exempt ⟨476, 1⟩ ∧
    applyArt476 .sanitaryPermit [.placeOfWorship] none (.ok (lei 20)) = .ok (lei 20) ∧
    applyArt476 .sanitaryPermit [.warVeteran] none (.ok (lei 20)) = .exempt ⟨476, 1⟩ ∧
    applyArt476 .urbanismCert [.concessionedMotorwayRailway] none (.ok (lei 10)) = .ok (lei 10) ∧
    applyArt476 .buildingPermit [] (some ⟨.seismicRiskReduction, 40⟩) (.ok (lei 1000)) = .ok (lei 600) ∧
    applyArt476 .buildingPermit [] (some ⟨.urbanRegeneration, 100⟩) (.ok (lei 1000)) = .exempt ⟨476, 2⟩ := by
  decide +kernel

-- Advertising services.
theorem advertising_services :
    advertisingServicesTax ctx125 (some 300) .other false false (lei 10000) (lei 2000) = .ok (lei 360) ∧
    advertisingServicesTax ctx125 (some 50) .other false false (lei 10000) 0 =
      .blocked (.councilLevelOutOfBounds ⟨477, 5⟩) ∧
    advertisingServicesTax ctx125 (some 400) .other false false (lei 10000) 0 =
      .blocked (.councilLevelOutOfBounds ⟨477, 5⟩) ∧
    advertisingServicesTax ctx125 none .other false false (lei 10000) 0 =
      .blocked (.missingCouncilLevel ⟨477, 5⟩) ∧
    advertisingServicesTax ctx125 (some 300) .massMedia false false (lei 10000) 0 = .exempt ⟨477, 1⟩ ∧
    advertisingServicesTax ctx125 (some 300) .other true false (lei 10000) 0 = .exempt ⟨479, 1⟩ ∧
    advertisingServicesTax ctx125 (some 300) .other true true (lei 10000) 0 = .ok (lei 300) ∧
    advertisingServicesTax ctxNone (some 300) .other false false (lei 10000) 0 = .ok (lei 300) := by
  decide +kernel

theorem advertising_deadlines :
    advertisingDeadline 2026 5 = ⟨2026, 6, 10⟩ ∧ advertisingDeadline 2026 12 = ⟨2027, 1, 10⟩ := by
  decide +kernel

-- Display tax: pct. 152 example surface 23,38 mp.
theorem display_tax :
    displayTax ctx125 .economicActivitySite 2338 12 .statutoryMaximum none = .ok 93520 ∧
    displayTax ctx125 .elsewhere 2338 12 .statutoryMaximum none = .ok 67217 ∧
    displayTax ctx125 .economicActivitySite 2338 (displayMonths 4 9) .statutoryMaximum none = .ok 46760 ∧
    displayTax ctx125 .elsewhere 2338 12 (.council (lei 30)) none =
      .blocked (.councilLevelOutOfBounds ⟨478, 2⟩) ∧
    displayTax ctx125 .elsewhere 2338 12 .statutoryMaximum (some .insideBuilding) = .exempt ⟨479, 3⟩ := by
  decide +kernel

theorem display_instalments :
    displayInstalments 2026 (lei 50) = [(⟨2026, 3, 31⟩, lei 50)] ∧
    displayInstalments 2026 93521 = [(⟨2026, 3, 31⟩, 46760), (⟨2026, 9, 30⟩, 46761)] := by decide +kernel

-- Shows tax.
theorem shows_tax :
    showTax ctx125 .listedCultureOrSport (some 200) false (lei 100000) (lei 10000) = .ok (lei 1800) ∧
    showTax ctx125 .listedCultureOrSport (some 300) false (lei 100000) 0 =
      .blocked (.councilLevelOutOfBounds ⟨481, 2⟩) ∧
    showTax ctx125 .otherArtistic (some 500) false (lei 100000) 0 = .ok (lei 5000) ∧
    showTax ctx125 .otherArtistic (some 500) true (lei 100000) 0 = .exempt ⟨482, 0⟩ ∧
    showTaxDeadline 2026 12 = ⟨2027, 1, 10⟩ := by decide +kernel

end Concrete

/-! ## 10. Universal theorems -/

section Universal

/-- Art. 491 guard: without the factor, no fixed-lei level ever resolves to an amount. -/
theorem resolveLevel_needs_factor (ctx : LocalContext) (c : Cite) (lo hi : Int) (lvl : Level)
    (h : ctx.indexFactorBps = none) (hq : ctx.additionalPct ≤ 100) :
    resolveLevel ctx c lo hi lvl = .blocked (.missingIndexationFactor c) := by
  unfold resolveLevel
  rw [h]
  simp [Nat.not_lt.mpr hq]

/-- The fallback is the indexed maximum: with any factor above 1, a maximum of at least 100 lei
    resolves above the Code's amount. -/
theorem fallback_above_code_amount (ctx : LocalContext) (c : Cite) (lo hi : Int) (f : Nat)
    (hf : ctx.indexFactorBps = some f) (hq : ctx.additionalPct ≤ 100) (hgt : 10000 < f)
    (hhi : lei 100 ≤ hi) :
    ∃ v, resolveLevel ctx c lo hi .statutoryMaximum = .ok v ∧ hi < v := by
  refine ⟨indexed f hi, ?_, ?_⟩
  · unfold resolveLevel; rw [hf]; simp [Nat.not_lt.mpr hq]
  · unfold indexed lei at *
    have h1 : hi * (f : Int) ≥ hi * 10001 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- A resolved council level never exceeds the indexed maximum raised by the Art. 489 quota. -/
theorem council_level_within_ceiling (ctx : LocalContext) (c : Cite) (lo hi a v : Int) (f : Nat)
    (hf : ctx.indexFactorBps = some f) (h : resolveLevel ctx c lo hi (.council a) = .ok v) :
    v = a ∧ a ≤ councilCeiling ctx f hi := by
  unfold resolveLevel at h
  rw [hf] at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h; rename_i hb; exact ⟨rfl, hb.2⟩
    · cases h

/-- Every mandatory exemption reaches the urbanism certificate or the building permit, and only lit. a)-b)
    reach the Art. 475 authorizations. -/
theorem exemptions_reach_building_permits :
    ∀ e ∈ MandatoryExemption.all, e.covers .buildingPermit = true := by decide +kernel

theorem only_personal_exemptions_reach_art475 :
    ∀ e ∈ MandatoryExemption.all, ∀ doc ∈ [Document.sanitaryPermit, .producerCert, .horecaAuthorization],
      e.covers doc = true → (e = .warVeteran ∨ e = .persecutedPerson) := by decide +kernel

theorem fee_always_before_issue : ∀ doc ∈ Document.all, feeDueBeforeIssue doc = true := by decide +kernel

/-- The rural certificate never costs more than the urban one. -/
theorem rural_not_above_urban (ctx : LocalContext) (area : Nat) (lvl : Level) (u : Int)
    (hu : urbanismUrbanFee ctx area lvl = .ok u) (hpos : 0 ≤ u) :
    urbanismFee ctx .rural area lvl = .ok (pct 5000 u) ∧ pct 5000 u ≤ u := by
  refine ⟨by simp [urbanismFee, hu, Verdict.map], ?_⟩
  unfold pct; omega

/-- Residential permits never use a base below the Art. 457 taxable value. -/
theorem residential_base_floor (declared taxable : Int) :
    taxable ≤ buildingPermitBase .residential declared taxable := by
  simp [buildingPermitBase]; omega

/-- Advertising: a resolved rate lies between 1% and 3% (times the Art. 489 quota). -/
theorem advertising_rate_bounds (ctx : LocalContext) (r : Option Nat) (v : Nat)
    (h : resolveRate ctx ⟨477, 5⟩ 100 300 r = .ok v) :
    100 ≤ v ∧ v ≤ 300 * (100 + ctx.additionalPct) / 100 := by
  unfold resolveRate at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h; rename_i hb; exact hb
      · cases h

/-- Humanitarian shows are exempt whatever the rate and receipts. -/
theorem humanitarian_show_exempt (ctx : LocalContext) (kind : ShowKind) (rate : Option Nat) (x y : Int) :
    showTax ctx kind rate true x y = .exempt ⟨482, 0⟩ := by
  simp [showTax]

/-- The two display instalments add up to the annual tax. -/
theorem display_instalments_sum (year : Nat) (total : Int) :
    ((displayInstalments year total).map Prod.snd).foldl (· + ·) 0 = total := by
  unfold displayInstalments
  split <;> simp <;> omega

/-- Art. 481 alin. (2): no show rate cap exceeds 5%. -/
theorem show_rate_caps : ∀ k ∈ [ShowKind.listedCultureOrSport, .otherArtistic], showRateCapBps k ≤ 500 := by
  decide +kernel

/-- `pct` never returns a negative amount. -/
theorem pct_nonneg (r : Nat) (x : Int) : 0 ≤ pct r x := by
  unfold pct
  exact Int.ediv_nonneg (Int.mul_nonneg (Int.le_max_left 0 x) (Int.natCast_nonneg r)) (by decide)

end Universal

end RoFiscal.BlindTitleIXRemOpus
