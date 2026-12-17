-- ABOUTME: Blind SpecB of Legea nr. 207/2015 (Codul de procedura fiscala): inactivity, tax inspection, documentary check,
-- ABOUTME: classic and simplified rescheduling, forced execution and administrative appeals, pinned to the 2026-08-08 text.

import RoFiscal.Core.Time
import RoFiscal.Core.Verdict
import RoFiscal.BatchC.Provenance
import RoFiscal.L3.CPFBridge

namespace RoFiscal.L2.CPF_Full_SpecB_Opus

open RoFiscal.Core
open RoFiscal.BatchC.Provenance
  (findBatchCLawPin uniqueNats cpfInspectionMaxDaysLarge cpfInspectionMaxDaysMedium
   cpfInspectionMaxDaysOther cpfAppealDays)
open RoFiscal.L3.CPFBridge
  (nextWorkingDay nextWorkingDayVerdict roHolidays2025_2032 holidayTableMinDay holidayTableMaxDay
   unionLength mergeIntervals intervalsTotalLength cpfCites art174DailyRate)

/-!
# Lane J: Codul de procedura fiscala (Legea nr. 207/2015), full procedural layer

Sources, and nothing else:
- `data/processed/batch_c_laws.json`, act `legea_207_2015_cpf` (consolidated through `2026-08-08`,
  raw SHA-256 `48f87fb9...`, per-article `text_sha256` pinned in section 7);
- `data/processed/cpf_207_2015.json` (same article set, used to cross-check Arts. 75 and 174);
- `RoFiscal/Core/*`, `RoFiscal/BatchC/Provenance.lean`, `RoFiscal/L3/CPFBridge.lean`.

Quotes are ASCII-folded and otherwise verbatim; ` ... ` marks an elision.

Conventions:
- A `Day` is the Core civil day count. A `CivilDate` is used where a term runs in months.
- Money is integer bani (1 leu = 100 bani). Percentages are kept exact by returning amounts in a
  smaller unit, named in each function (`centi` = 1/100 ban, `milli` = 1/1000 ban, `E5` = 1/100000 ban).
- `.blocked (.disputed n)` marks a question the statute leaves open (section 0 lists the ids).
  `.blocked (.missing [.historicalText 139 1])` comes from the CPFBridge holiday table (2025-2032).

Time computation. Art. 75: "Termenele de orice fel ... se calculeaza potrivit dispozitiilor Codului de
procedura civila". The Codul de procedura civila is NOT in the pinned corpus. This file applies the
CPC rules that CPFBridge already relies on (Art. 181 alin. (1) pct. 2 and 3, alin. (2)):
- a term in days runs on free days: neither the start day nor the day the term is fulfilled counts,
  so the last day to act on an `n`-day term starting on `D` is `D + n + 1`;
- a term in months ends on the corresponding day of the last month, clamped to its last day;
- a last day that is not a working day moves to the next working day.
Authority-side waits (the organ "may act after the term") start the day after that last day.

Where the brief and the live text differ, this file follows the live text:
1. Art. 193 alin. (2) reads "Abrogat." There is no small-debt guarantee exemption threshold. The only
   exemption is by debtor category, Art. 193 alin. (3) (public institutions and similar bodies).
2. Classic maintenance (Art. 200 alin. (1)) is allowed "o singura data intr-un an calendaristic", once
   per calendar year, not twice. Simplified maintenance (Art. 209^10) is once per validity period.
3. Classic minimums include associations: 500 lei PF, 2.000 lei associations, 5.000 lei PJ
   (Art. 184 alin. (7)). The simplified form also has ceilings: 100.000 lei PF and associations,
   400.000 lei PJ (Art. 209^1 alin. (7)).
4. Cancellation of deferred late-payment penalties is Art. 208 alin. (3). Art. 197 alin. (3) is about
   communicating interest on late instalments.
5. The 5% late-instalment penalty exists in both forms (Art. 198 classic, Art. 209^8 simplified), and
   loss of validity costs a further 5% in both (Art. 199 alin. (3), Art. 209^9 alin. (3)).
6. Art. 165 has no withholding-tax priority. It ranks state-aid recoveries first (alin. (1^1)), then
   principal before accessories, each by age (alin. (1) lit. a)).
7. Art. 92: the 15-day wait is the Art. 107 alin. (1) term and applies to lit. a) only. Lit. f) and g)
   wait 30 days after a notification (alin. (3)).
8. Art. 126 alin. (1) lit. a) also covers taxpayers with secondary seats and non-residents (180 days).
9. Art. 230: execution also stops if, within the 15 days, the debtor notifies an intent to mediate.
10. Art. 272 sends central-authority appeals to the MFP structure, local ones to the local organ and
    other authorities' appeals to that authority.
-/

/-! ## 0. Calendar, terms and open questions -/

/-- Calendar date used for terms that run in months. -/
structure CivilDate where
  y : Int
  m : Nat
  d : Nat
deriving DecidableEq, Repr

def CivilDate.toDay (c : CivilDate) : Day := ymd c.y c.m c.d

/-- CPC Art. 181 alin. (1) pct. 3: a term of `k` months ends on the corresponding day of the last
    month, or on that month's last day when it has no corresponding day. Negative `k` counts back. -/
def addMonths (c : CivilDate) (k : Int) : Day :=
  let idx : Int := c.y * 12 + ((c.m : Int) - 1) + k
  let y' : Int := idx / 12
  let m' : Nat := (idx % 12).toNat + 1
  let maxD := daysInMonth y' m'
  ymd y' m' (if c.d ≤ maxD then c.d else maxD)

/-- CPC Art. 181 alin. (1) pct. 2 (free days): the last day to act on an `n`-day term from `start`. -/
def dayTermEnd (start : Day) (n : Nat) : Day := start + (n : Int) + 1

/-- Day term, moved to the next working day (CPC Art. 181 alin. (2) via CPFBridge). -/
def dayTermLastDay (start : Day) (n : Nat) : Verdict Day :=
  nextWorkingDayVerdict (dayTermEnd start n)

/-- Month term, moved to the next working day. -/
def monthTermLastDay (start : CivilDate) (k : Nat) : Verdict Day :=
  nextWorkingDayVerdict (addMonths start k)

/-- The `n`-th working day after `d` (`n = 0` returns `d`). -/
def addWorkingDays (holidays : List Day) : Day → Nat → Day
  | d, 0 => d
  | d, n + 1 => addWorkingDays holidays (nextWorkingDay (d + 1) holidays) n

/-- `addWorkingDays` on the 2025-2032 holiday table, blocked outside it. -/
def addWorkingDaysVerdict (d : Day) (n : Nat) : Verdict Day :=
  let r := addWorkingDays roHolidays2025_2032 d n
  if d < holidayTableMinDay || holidayTableMaxDay < r then .blocked (.missing [.historicalText 139 1])
  else .value r

def vmap (f : α → β) : Verdict α → Verdict β
  | .value x => .value (f x)
  | .ask q y n => .ask q (vmap f y) (vmap f n)
  | .blocked b => .blocked b

def vbind (v : Verdict α) (f : α → Verdict β) : Verdict β :=
  match v with
  | .value x => f x
  | .ask q y n => .ask q (vbind y f) (vbind n f)
  | .blocked b => .blocked b

/-- Art. 193 alin. (13): tiers end at "de la 37 la 48 de luni" and restart at "peste 49 de luni";
    a 49-month rescheduling has no listed percentage. -/
def gapArt193_13Month49 : Blocker := .disputed 1931349

/-- Art. 186 alin. (4): lit. b) covers guarantees "mai mica de 50%", lit. c) "mai mare de 50%";
    a guarantee of exactly 50% that is below the Art. 193 level falls under neither exception. -/
def gapArt186_4ExactlyHalf : Blocker := .disputed 1864050

/-! ## 1. Art. 92: inactivity and reactivation -/

/-- Art. 92 alin. (1) lit. a)-g) and alin. (1^2) lit. a)-b). -/
inductive InactivityGround where
  /-- (1) a) "nu isi indeplineste, pe parcursul unui semestru calendaristic, nicio obligatie declarativa" -/
  | a_noDeclarationInSemester
  /-- (1) b) "se sustrage controalelor ... prin declararea unor date de identificare a domiciliului fiscal
      care nu permit organului fiscal identificarea acestuia" -/
  | b_unidentifiableDomicile
  /-- (1) c) "nu functioneaza la domiciliul fiscal declarat" -/
  | c_notOperatingAtDomicile
  /-- (1) d) "inactivitatea temporara inscrisa la registrul comertului" -/
  | d_temporaryInactivityRegistered
  /-- (1) e) "durata de functionare a societatii este expirata" -/
  | e_durationExpired
  /-- (1) f) "societatea nu mai are organe statutare" -/
  | f_noStatutoryOrgans
  /-- (1) g) "durata detinerii spatiului cu destinatia de sediu social este expirata" -/
  | g_seatTitleExpired
  /-- (1^2) a) "nu are cont de plati in Romania sau un cont deschis la o unitate a Trezoreriei Statului" -/
  | p12a_noPaymentAccount
  /-- (1^2) b) "nu a depus situatiile financiare anuale in termen de 5 luni de la implinirea termenului legal" -/
  | p12b_financialStatementsLate
deriving DecidableEq, Repr

/-- Who may be declared inactive on a ground.
    (1) applies to a legal person "sau orice entitate fara personalitate juridica"; (1^2) to a legal person.
    (1^1): a debtor in simplified insolvency, bankruptcy or dissolution "este declarat inactiv doar daca se
    afla in situatia prevazuta la alin. (1) lit. a)". The exception derogates from alin. (1) only. -/
def groundApplies (g : InactivityGround) (isLegalPerson insolvencyBankruptcyOrDissolution : Bool) : Bool :=
  match g with
  | .a_noDeclarationInSemester => true
  | .p12a_noPaymentAccount | .p12b_financialStatementsLate => isLegalPerson
  | _ => !insolvencyBankruptcyOrDissolution

/-- Wait before declaring inactivity.
    (2) lit. a): "nu se poate face inainte de implinirea termenului de 15 zile prevazut la art. 107 alin. (1)";
    (3) lit. f), g): "dupa implinirea termenului de 30 de zile de la comunicarea ... unei notificari". -/
def inactivityWaitDays : InactivityGround → Option Nat
  | .a_noDeclarationInSemester => some 15
  | .f_noStatutoryOrgans | .g_seatTitleExpired => some 30
  | _ => none

/-- Whether the organ may issue the inactivity decision on `today`.
    `noticeComm` is the communication day of the Art. 107 notice (lit. a) or of the Art. 92(3)
    notification (lit. f, g); without it no waiting ground may be used. -/
def mayDeclareInactive (g : InactivityGround) (isLegalPerson insolvencyBankruptcyOrDissolution : Bool)
    (noticeComm : Option Day) (today : Day) : Verdict Bool :=
  if !groundApplies g isLegalPerson insolvencyBankruptcyOrDissolution then .value false
  else match inactivityWaitDays g, noticeComm with
    | none, _ => .value true
    | some _, none => .value false
    | some n, some c => vmap (fun last => decide (last < today)) (dayTermLastDay c n)

/-- Facts read when the organ decides on reactivation. -/
structure ReactivationFacts where
  /-- (5) a) "isi indeplineste toate obligatiile declarative prevazute de lege" -/
  allDeclarationsFiled : Bool
  /-- (7) lit. a) "se considera indeplinita si in cazul in care obligatiile fiscale au fost stabilite, prin decizie" -/
  missingDeclarationsAssessedByDecision : Bool
  /-- (5) b) "nu inregistreaza obligatii fiscale restante" -/
  noOverdueTaxes : Bool
  /-- (5^1) "organul fiscal central ... constata ca acesta functioneaza la domiciliul fiscal declarat" -/
  operatesAtDeclaredDomicile : Bool
  /-- (6), (7^1) still in the situation for which it was declared inactive -/
  stillInDeclaredSituation : Bool
  /-- (6), (7^1) "in nicio alta situatie din cele prevazute la alin. (1) lit. d)-g)" -/
  inAnotherDtoGSituation : Bool
  /-- (8) simplified insolvency, bankruptcy or dissolution -/
  insolvencyBankruptcyOrDissolution : Bool
  /-- (8) "la cererea acestora" -/
  requested : Bool
deriving DecidableEq, Repr

/-- Art. 92 alin. (5) with alin. (7). -/
def art92_5Met (f : ReactivationFacts) : Bool :=
  (f.allDeclarationsFiled || f.missingDeclarationsAssessedByDecision) && f.noOverdueTaxes

/-- Art. 92 alin. (5), (5^1), (6), (7^1), (8). -/
def reactivates (g : InactivityGround) (f : ReactivationFacts) : Bool :=
  if f.insolvencyBankruptcyOrDissolution then
    -- (8) "se reactiveaza ... la cererea acestora, dupa indeplinirea obligatiilor declarative"
    f.requested && f.allDeclarationsFiled
  else match g with
    | .a_noDeclarationInSemester => art92_5Met f
    | .b_unidentifiableDomicile | .c_notOperatingAtDomicile => art92_5Met f && f.operatesAtDeclaredDomicile
    | .d_temporaryInactivityRegistered | .e_durationExpired | .f_noStatutoryOrgans | .g_seatTitleExpired
    | .p12a_noPaymentAccount | .p12b_financialStatementsLate =>
        art92_5Met f && !f.stillInDeclaredSituation && !f.inAnotherDtoGSituation

/-- Art. 92 alin. (4^1): "nu se reactiveaza in termen de un an de la data la care a fost declarat in
    inactivitate, acesta se dizolva". True once the year has run without reactivation. -/
def dissolutionDue (declaredInactive : CivilDate) (reactivatedOn : Option Day) (today : Day) : Bool :=
  let yearEnd := addMonths declaredInactive 12
  match reactivatedOn with
  | some r => decide (yearEnd < r) && decide (yearEnd < today)
  | none => decide (yearEnd < today)

/-- Art. 92 alin. (12): entry in the register "in termen de cel mult 5 zile de la data comunicarii". -/
def registerEntryLastDay (decisionComm : Day) : Verdict Day := dayTermLastDay decisionComm 5

/-- Art. 92 alin. (13): "produce efecte fata de terti din ziua urmatoare datei inscrierii in registru". -/
def thirdPartyEffectDay (registeredOn : Day) : Day := registeredOn + 1

/-! ## 2. Arts. 113-133: tax inspection -/

inductive TaxpayerSize where
  | large
  | medium
  | other
deriving DecidableEq, Repr

structure InspectedTaxpayer where
  size : TaxpayerSize
  hasSecondarySeats : Bool
  nonResident : Bool
deriving DecidableEq, Repr

/-- Art. 126 alin. (1): "nu poate fi mai mare de: a) 180 de zile pentru contribuabilii mari, pentru
    contribuabilii/ platitorii care au sedii secundare, indiferent de marime, precum si pentru contribuabilii
    nerezidenti; b) 90 de zile pentru contribuabilii mijlocii; c) 45 de zile pentru ceilalti contribuabili." -/
def art126MaxDays (t : InspectedTaxpayer) : Nat :=
  match t.size, t.hasSecondarySeats || t.nonResident with
  | .large, _ => 180
  | _, true => 180
  | .medium, false => 90
  | .other, false => 45

/-- Art. 122 alin. (2): the notice is communicated "a) cu 30 de zile pentru marii contribuabili;
    b) cu 15 zile pentru ceilalti contribuabili/platitori". -/
def art122NoticeDays (size : TaxpayerSize) : Nat :=
  match size with
  | .large => 30
  | _ => 15

/-- Art. 122 alin. (4) lit. a)-e): the notice is communicated at the start of the inspection. -/
inductive NoticeAtStartCase where
  | insolvency
  | unannouncedControl
  | extensionToOtherPeriodsOrTaxes
  | redoAfterAppealDecision
  | taxpayerRequest
deriving DecidableEq, Repr

/-- Earliest start day. Free days put `n` whole days between communication and start: `comm + n + 1`.
    Alin. (3): "poate renunta la beneficiul perioadei de comunicare". -/
def earliestInspectionStart (size : TaxpayerSize) (atStart : Option NoticeAtStartCase) (waived : Bool)
    (noticeComm : Day) : Day :=
  match atStart with
  | some _ => noticeComm
  | none => if waived then noticeComm else noticeComm + (art122NoticeDays size : Int) + 1

/-- Art. 121^1 alin. (2): after a compliance notice, "in termen de 30 de zile ... organul de inspectie
    fiscala nu intreprinde nicio actiune in vederea selectarii". -/
def selectionAllowed (complianceNoticeComm : Option Day) (today : Day) : Verdict Bool :=
  match complianceNoticeComm with
  | none => .value true
  | some c => vmap (fun last => decide (last < today)) (dayTermLastDay c 30)

/-- Art. 127 alin. (1) lit. a)-j), alin. (3) and alin. (4). -/
inductive SuspensionGround where
  | a_crossChecks
  | b_measuresOrTransferPricingFile
  | c_centralFiscalCommission
  | d_expertise
  | e_specificResearch
  | f_informationRequest
  | g_otherControls
  | h_fiscalGroupMembers
  | i_urgentOtherTaxpayer
  | i1_judicialProcedureOrSeizedRecords
  | i2_advancePricingAgreement
  | j_otherJustified
  /-- alin. (3) "la cererea justificata a contribuabilului/platitorului" -/
  | taxpayerRequest
  /-- alin. (4) a pending appeal or administrative-court action that may influence the result -/
  | pendingAppealOrCourtAction
deriving DecidableEq, Repr

/-- Art. 127 alin. (2): "nu mai mult de 6 luni de la data suspendarii. Termenul de 6 luni nu opereaza in
    situatiile prevazute la alin. (1) lit. i^1) si i^2)"; alin. (3): "nu poate fi mai mare de 3 luni";
    alin. (4): resumes after the appeal decision or final judgment (no month cap). -/
def suspensionCapMonths : SuspensionGround → Option Nat
  | .i1_judicialProcedureOrSeizedRecords | .i2_advancePricingAgreement | .pendingAppealOrCourtAction => none
  | .taxpayerRequest => some 3
  | _ => some 6

/-- Latest end of a suspension that starts on `start`, if the ground has a cap. -/
def suspensionLatestEnd (g : SuspensionGround) (start : CivilDate) : Option Day :=
  (suspensionCapMonths g).map (fun k => addMonths start (k : Int))

/-- Art. 127 alin. (5): "Suspendarea incepe de la data prevazuta in decizie. In cazul in care in decizie nu
    este prevazuta o astfel de data suspendarea incepe de la data comunicarii deciziei de suspendare." -/
def suspensionStart (dateInDecision : Option Day) (decisionComm : Day) : Day :=
  dateInDecision.getD decisionComm

def clipInterval (lo hi : Day) (iv : Day × Day) : Day × Day := (max lo iv.1, min hi iv.2)

/-- Inspection days in `[start, endExcl)` minus the union of suspension intervals `[s, e)`.
    Art. 127 alin. (7): "Perioadele in care inspectia fiscala este suspendata nu sunt incluse in calculul
    duratei acesteia." Overlapping suspensions are counted once (CPFBridge `unionLength`). -/
def inspectionActiveDays (start endExcl : Day) (suspensions : List (Day × Day)) : Int :=
  (endExcl - start) - unionLength (suspensions.map (clipInterval start endExcl))

inductive InspectionStatus where
  | withinMaxDuration
  /-- Past the alin. (1) maximum but inside the double period of alin. (2). -/
  | pastMaxNotCeased
  /-- Art. 126 alin. (2): "inspectia fiscala inceteaza, fara a se emite raport de inspectie fiscala si
      decizie de impunere sau decizie de nemodificare a bazei de impunere" -/
  | ceasedWithoutDecision
deriving DecidableEq, Repr

/-- Art. 126 alin. (2): "nu se finalizeaza intr-o perioada reprezentand dublul perioadei prevazute la
    alin. (1) in care nu se includ perioadele de suspendare legala". -/
def inspectionStatus (t : InspectedTaxpayer) (activeDays : Int) : InspectionStatus :=
  if activeDays ≤ (art126MaxDays t : Int) then .withinMaxDuration
  else if activeDays ≤ 2 * (art126MaxDays t : Int) then .pastMaxNotCeased
  else .ceasedWithoutDecision

/-- A report and an assessment (or no-change) decision may be issued unless the inspection ceased. -/
def assessmentDecisionAllowed (s : InspectionStatus) : Bool :=
  s != .ceasedWithoutDecision

/-- Art. 126 alin. (2) second sentence. -/
structure ResumptionRequest where
  /-- earlier resumptions "pentru aceeasi perioada si aceleasi obligatii fiscale" -/
  priorResumptions : Nat
  /-- "cu aprobarea organului ierarhic superior celui care a aprobat inspectia fiscala initiala" -/
  superiorApproval : Bool
  /-- "cu respectarea prevederilor art. 117 alin. (1)": inside the prescription term -/
  withinPrescription : Bool
deriving DecidableEq, Repr

/-- "poate relua inspectia ... o singura data". -/
def resumptionAllowed (r : ResumptionRequest) : Bool :=
  r.priorResumptions == 0 && r.superiorApproval && r.withinPrescription

/-- Art. 126 alin. (3): when the inspection ceased under alin. (2), "prevederile art. 111 alin. (2)
    lit. b) nu sunt aplicabile" (the inspection does not suspend the prescription term). -/
def inspectionSuspendsPrescription (s : InspectionStatus) : Bool :=
  s != .ceasedWithoutDecision

/-! ### Arts. 148-149: documentary check -/

structure DocumentaryCheck where
  /-- Art. 149 alin. (1): communication of the findings notice -/
  noticeComm : Day
  /-- Art. 149 alin. (2): "organul fiscal poate aproba prelungirea termenului" (extra days, 0 if none) -/
  approvedExtensionDays : Nat
  documentsPresentedOn : Option Day
  /-- "documentele prezentate confirma diferentele identificate ... si/sau sunt incorecte sau incomplete" -/
  documentsConfirmDifferences : Bool
deriving DecidableEq, Repr

inductive DocumentaryCheckStep where
  | awaitingTaxpayer
  /-- Art. 149 alin. (2): "stabileste diferentele de creante fiscale datorate prin emiterea unei decizii
      de impunere"; alin. (3): "este o decizie sub rezerva verificarii ulterioare" -/
  | assessmentDecision
  | noAdjustment
deriving DecidableEq, Repr

/-- Art. 149 alin. (2): "nu au fost prezentate ... in termen de 30 de zile de la comunicarea instiintarii
    sau documentele prezentate confirma diferentele". -/
def documentaryCheckStep (c : DocumentaryCheck) (today : Day) : Verdict DocumentaryCheckStep :=
  vmap
    (fun last =>
      match c.documentsPresentedOn with
      | some p =>
          if p ≤ last then (if c.documentsConfirmDifferences then .assessmentDecision else .noAdjustment)
          else if last < today then .assessmentDecision else .awaitingTaxpayer
      | none => if last < today then .assessmentDecision else .awaitingTaxpayer)
    (dayTermLastDay c.noticeComm (30 + c.approvedExtensionDays))

/-- Art. 149 alin. (4): "emisa ... fara audierea contribuabilului/platitorului este nula, cu exceptia cazului
    in care contribuabilul/platitorul notifica organul fiscal, in scris, ca renunta la audiere". -/
def documentaryDecisionNull (hearingHeld writtenWaiver : Bool) : Bool :=
  !hearingHeld && !writtenWaiver

/-- Art. 149 alin. (5): written view "in termen de 5 zile lucratoare de la data audierii", extendable
    "cu cel mult 5 zile lucratoare". -/
def viewpointLastDay (hearing : Day) (extensionWorkingDays : Nat) : Verdict Day :=
  addWorkingDaysVerdict hearing (5 + min extensionWorkingDays 5)

/-- Art. 149 alin. (6): "se emite in termen de cel mult 25 de zile lucratoare de la data audierii". -/
def documentaryDecisionLastDay (hearing : Day) : Verdict Day :=
  addWorkingDaysVerdict hearing 25

/-! ## 3. Arts. 184-209 (classic) and 209^1-209^14 (simplified): rescheduling -/

inductive DebtorKind where
  | naturalPerson
  /-- Art. 184 alin. (2), Art. 209^1 alin. (2): "asocierile fara personalitate juridica ... sunt asimilate
      persoanelor juridice" -/
  | association
  | legalPerson
deriving DecidableEq, Repr

def leiToBani (lei : Nat) : Nat := lei * 100

/-- Art. 184 alin. (7): not granted "in suma totala mai mica de 500 lei in cazul persoanelor fizice,
    2.000 lei in cazul asocierilor fara personalitate juridica si 5.000 lei in cazul persoanelor juridice". -/
def classicMinimumLei : DebtorKind → Nat
  | .naturalPerson => 500
  | .association => 2000
  | .legalPerson => 5000

/-- Guarantee position under Art. 184 alin. (1), Art. 186 alin. (4) and Art. 193 alin. (3). -/
inductive GuaranteePosition where
  /-- Art. 193 alin. (3): public institutions and the other listed bodies "nu trebuie sa constituie garantii" -/
  | exemptCategory
  /-- guarantee at the Art. 193 alin. (13)-(15) level -/
  | full
  /-- Art. 186 alin. (4) lit. a): "nu detine in proprietate bunuri in vederea constituirii de garantii" -/
  | noAssets
  /-- Art. 186 alin. (4) lit. b)-c): guarantee below the Art. 193 level, against the overdue amount -/
  | insufficient (guaranteeBani overdueBani : Nat)
deriving DecidableEq, Repr

/-- Maximum classic period in months.
    Art. 184 alin. (1): "pe o perioada de cel mult 5 ani"; for debtors without assets or whose guarantee
    "este mai mic de 50% ... esalonarea se acorda pe cel mult 6 luni"; Art. 186 alin. (4) lit. c): above 50%
    "pe o perioada de cel mult 5 ani". -/
def classicMaxMonths : GuaranteePosition → Verdict Nat
  | .exemptCategory | .full => .value 60
  | .noAssets => .value 6
  | .insufficient g o =>
      if 2 * g < o then .value 6
      else if o < 2 * g then .value 60
      else .blocked gapArt186_4ExactlyHalf

/-- Art. 208 alin. (1) defers late-payment penalties; Art. 186 alin. (4) lit. a)-c): for debtors without
    assets or with an insufficient guarantee "penalitatile de intarziere ... nu se amana la plata si se
    includ in esalonare". -/
def latePenaltiesDeferred : GuaranteePosition → Bool
  | .exemptCategory | .full => true
  | .noAssets | .insufficient _ _ => false

/-- Classic application read by the organ. -/
structure ClassicApplication where
  kind : DebtorKind
  overdueBani : Nat
  requestedMonths : Nat
  guarantee : GuaranteePosition
  /-- Art. 186 alin. (1) lit. a) "dificultate generata de lipsa temporara de disponibilitati banesti si sa aiba
      capacitate financiara de plata" -/
  temporaryDifficultyWithCapacity : Bool
  /-- lit. c) insolvency not left before the decision -/
  inInsolvency : Bool
  /-- lit. c^1) surety contract under Art. 193^1 when one is required -/
  suretyContractIfRequired : Bool
  /-- lit. d) -/
  inDissolution : Bool
  /-- lit. f) insolvency-prevention procedures not left before the decision -/
  inInsolvencyPrevention : Bool
  /-- alin. (2)-(3): all returns filed, or the missing ones assessed by decision -/
  allReturnsFiled : Bool
deriving DecidableEq, Repr

/-- Longest period the organ may grant, or `none` when it must refuse.
    Art. 184 alin. (8): "nu poate fi mai mare decat perioada de esalonare la plata solicitata". -/
def classicMaxGrantableMonths (a : ClassicApplication) : Verdict (Option Nat) :=
  if a.overdueBani < leiToBani (classicMinimumLei a.kind) then .value none
  else if !a.temporaryDifficultyWithCapacity || a.inInsolvency || !a.suretyContractIfRequired ||
      a.inDissolution || a.inInsolvencyPrevention || !a.allReturnsFiled then .value none
  else vmap (fun cap => some (min cap a.requestedMonths)) (classicMaxMonths a.guarantee)

/-- Art. 193 alin. (6) lit. a)-d). -/
inductive GuaranteeForm where
  | treasuryCash
  | bankLetterOrInsurancePolicy
  | precautionarySeizure
  | thirdPartyMortgageOrPledge
deriving DecidableEq, Repr

/-- Art. 193 alin. (13): "plus un procent de pana la 16% ... a) pentru esalonari de la 13 la 24 de luni,
    procentul este de 4%; b) ... de la 25 la 36 de luni ... 8%; c) ... de la 37 la 48 de luni ... 12%;
    d) pentru esalonari de peste 49 de luni, procentul este de 16%." No tier is listed up to 12 months. -/
def art193SurchargePct (months : Nat) : Verdict Nat :=
  if months ≤ 12 then .value 0
  else if months ≤ 24 then .value 4
  else if months ≤ 36 then .value 8
  else if months ≤ 48 then .value 12
  else if months == 49 then .blocked gapArt193_13Month49
  else .value 16

/-- Required guarantee in centi-bani (1/100 ban).
    Alin. (13): rescheduled sums + interest for the period + the surcharge.
    Alin. (14): cash and bank/insurance guarantees "trebuie sa acopere sumele esalonate la plata, precum si
    dobanzile", with no surcharge. Art. 208 alin. (2): guarantees also cover the deferred penalties.
    Alin. (15)-(16): `encumbranceBani` is the prior mortgage value (seizure) or the guarantor's seized
    obligations (third-party mortgage). -/
def requiredGuaranteeCenti (form : GuaranteeForm) (months rescheduledBani interestBani deferredPenaltiesBani
    encumbranceBani : Nat) : Verdict Nat :=
  let base := 100 * (rescheduledBani + interestBani + deferredPenaltiesBani)
  match form with
  | .treasuryCash | .bankLetterOrInsurancePolicy => .value base
  | .precautionarySeizure | .thirdPartyMortgageOrPledge =>
      vmap (fun pct => base + 100 * encumbranceBani + pct * rescheduledBani) (art193SurchargePct months)

/-- Art. 193 alin. (17): a letter or policy must be valid "cu cel putin 3 luni mai mare decat scadenta
    ultimei rate". -/
def guaranteeLetterValidityOk (lastInstalment : CivilDate) (validUntil : Day) : Bool :=
  decide (addMonths lastInstalment 3 ≤ validUntil)

/-- Daily interest rate in units of 1/100000.
    Art. 197 alin. (1): interest "la nivelul stabilit potrivit art. 174 alin. (5)" (0,02%); "nivelul dobanzii
    este de 0,015% ... in situatia in care debitorul constituie intreaga garantie sub forma scrisorii de
    garantie si/sau politei de asigurare de garantie si/sau consemnarii de mijloace banesti". -/
def classicDailyRateE5 (wholeGuaranteeCashLetterOrPolicy : Bool) : Nat :=
  if wholeGuaranteeCashLetterOrPolicy then 15 else 20

/-- Art. 209^7 alin. (1): "Nivelul dobanzii este de 0,02% pentru fiecare zi de intarziere". -/
def simplifiedDailyRateE5 : Nat := 20

/-- Interest in units of 1/100000 ban. -/
def interestE5 (rateE5 principalBani days : Nat) : Nat := rateE5 * (principalBani * days)

/-- Art. 197 alin. (2), Art. 209^7 alin. (2): interest runs "incepand cu data emiterii deciziei de esalonare
    la plata si pana la termenul de plata din grafic sau pana la data achitarii ratei". Read as: the issue day
    counts and the end day does not (Art. 174 alin. (1) adds "inclusiv" where it means it). -/
def instalmentInterestDays (decisionIssued endDay : Day) : Nat := (endDay - decisionIssued).toNat

inductive InstalmentOutcome where
  | onTime
  /-- Art. 194 alin. (1) lit. d): validity is kept "daca rata de esalonare este achitata pana la urmatorul
      termen de plata din graficul de esalonare"; Art. 198 / Art. 209^8 then charge 5%. -/
  | lateWithPenalty
  /-- Art. 199 alin. (1) / Art. 209^9 alin. (1) -/
  | validityLost
deriving DecidableEq, Repr

/-- Instalment due on `due`, next scheduled term `nextDue` (use `due` for the last instalment). -/
def instalmentOutcome (due nextDue paidOn : Day) : InstalmentOutcome :=
  if paidOn ≤ due then .onTime
  else if paidOn ≤ nextDue then .lateWithPenalty
  else .validityLost

/-- Art. 198 alin. (2) / Art. 209^8 alin. (2): "5% din ... suma ramasa nestinsa din rata", in centi-bani. -/
def lateInstalmentPenaltyCenti (unpaidOfInstalmentBani : Nat) : Nat := 5 * unpaidOfInstalmentBani

/-- Art. 199 alin. (3)-(4) / Art. 209^9 alin. (3)-(4): 5% of what remains on loss of validity, except the
    principal for which the Art. 181 non-declaration penalty is owed. Centi-bani. -/
def lossOfValidityPenaltyCenti (remainingBani art181PrincipalBani : Nat) : Nat :=
  5 * (remainingBani - art181PrincipalBani)

inductive ReschedulingEnd where
  /-- Art. 194 alin. (3): all rescheduled sums paid and conditions kept -/
  | completed
  | validityLost
deriving DecidableEq, Repr

/-- Art. 208 alin. (3): on completion the deferred penalties "se anuleaza"; alin. (4): loss of validity
    "atrage pierderea valabilitatii amanarii la plata a penalitatilor de intarziere". -/
def deferredPenaltiesPayableBani (e : ReschedulingEnd) (deferredBani : Nat) : Nat :=
  match e with
  | .completed => 0
  | .validityLost => deferredBani

/-- Why a classic rescheduling lost validity (Art. 199 alin. (1)). Letters of Art. 194 alin. (1) follow
    the order of the source (the JSON does not carry their designations). -/
inductive ClassicLossCause where
  | art194 (letter : Char)
  | art195_10
  /-- Art. 200 alin. (2) obligations of an earlier maintenance -/
  | art200_2
deriving DecidableEq, Repr

structure ClassicMaintenanceRequest where
  cause : ClassicLossCause
  /-- "o singura data intr-un an calendaristic sau fractie de an calendaristic" -/
  maintenancesThisCalendarYear : Nat
  /-- state aid or de minimis owed under recovery decisions received before the maintenance decision -/
  stateAidOwed : Bool
  /-- "inainte de executarea garantiei ... sau inainte de stingerea tuturor obligatiilor fiscale" -/
  filedBeforeGuaranteeExecutionOrFullPayment : Bool
  /-- Art. 200 alin. (3): surety contract under Art. 193^1 -/
  suretyContractIfRequired : Bool
deriving DecidableEq, Repr

/-- Art. 200 alin. (1): maintenance of a rescheduling lost under "alin. (2) si ... art. 194 alin. (1), cu
    exceptia cazului in care esalonarea a fost pierduta ca urmare a nerespectarii conditiei prevazute la
    art. 194 alin. (1) lit. k) si p)-s)". -/
def classicMaintenanceAllowed (r : ClassicMaintenanceRequest) : Bool :=
  let causeOk :=
    match r.cause with
    | .art194 c => !(c == 'k' || c == 'p' || c == 'q' || c == 'r' || c == 's')
    | .art200_2 => true
    | .art195_10 => false
  causeOk && r.maintenancesThisCalendarYear == 0 && !r.stateAidOwed &&
    r.filedBeforeGuaranteeExecutionOrFullPayment && r.suretyContractIfRequired

/-- Art. 209^1 alin. (7): "a) ... persoanelor fizice ... intre 500-100.000 lei; b) ... asocierilor fara
    personalitate juridica ... intre 2.000-100.000 lei; c) ... persoanelor juridice ... intre 5.000-400.000 lei". -/
def simplifiedRangeLei : DebtorKind → Nat × Nat
  | .naturalPerson => (500, 100000)
  | .association => (2000, 100000)
  | .legalPerson => (5000, 400000)

/-- Simplified application read by the organ. The chapter sets no guarantee condition. -/
structure SimplifiedApplication where
  kind : DebtorKind
  filedOn : CivilDate
  overdueBani : Nat
  /-- due day of the oldest overdue obligation still unpaid at the certificate date -/
  oldestOverdueDue : Day
  /-- Art. 209^1 alin. (7^1): certified, liquid sums owed by public authorities -/
  certifiedPublicReceivablesBani : Nat
  requestedMonths : Nat
  /-- alin. (8) lit. b) -/
  inBankruptcy : Bool
  /-- alin. (8) lit. c) -/
  inDissolution : Bool
  /-- alin. (8) lit. g) -/
  inInsolvencyPrevention : Bool
  /-- alin. (8) lit. e): liability under insolvency law or Arts. 25-26 not final-and-paid -/
  openLiability : Bool
  /-- alin. (8) lit. f): incorporation date (persons other than natural persons) -/
  incorporatedOn : Option CivilDate
  /-- alin. (9)-(10) -/
  allReturnsFiled : Bool
  /-- alin. (6^1): obligations under alin. (6) lit. a) and f) paid before filing -/
  excludedObligationsPaid : Bool
deriving DecidableEq, Repr

/-- Art. 209^1 alin. (1): obligations "a caror vechime este de maximum 12 luni anterioare datei depunerii
    cererii"; alin. (8) lit. d): no overdue obligation older than that. -/
def simplifiedAgeOk (a : SimplifiedApplication) : Bool :=
  decide (addMonths a.filedOn (-12) ≤ a.oldestOverdueDue)

/-- Art. 209^1 alin. (8) lit. f): legal persons (and assimilated associations) "infiintate cu minimum
    12 luni anterior depunerii cererii". -/
def simplifiedSeniorityOk (a : SimplifiedApplication) : Bool :=
  match a.kind, a.incorporatedOn with
  | .naturalPerson, _ => true
  | _, some inc => decide (inc.toDay ≤ addMonths a.filedOn (-12))
  | _, none => false

/-- Amount that may be rescheduled. Above the ceiling, alin. (7^1) allows it "in limita acestor sume". -/
def simplifiedAmountBani (a : SimplifiedApplication) : Option Nat :=
  let lo := leiToBani (simplifiedRangeLei a.kind).1
  let hi := leiToBani (simplifiedRangeLei a.kind).2
  if a.overdueBani < lo then none
  else if a.overdueBani ≤ hi then some a.overdueBani
  else if a.certifiedPublicReceivablesBani == 0 then none
  else some (min a.overdueBani a.certifiedPublicReceivablesBani)

/-- `(amount, months)` granted, or `none`. Art. 209^1 alin. (1): "pe o perioada de cel mult 12 luni". -/
def simplifiedGrant (a : SimplifiedApplication) : Option (Nat × Nat) :=
  if !simplifiedAgeOk a || !simplifiedSeniorityOk a || a.inBankruptcy || a.inDissolution ||
      a.inInsolvencyPrevention || a.openLiability || !a.allReturnsFiled || !a.excludedObligationsPaid then none
  else (simplifiedAmountBani a).map (fun amt => (amt, min 12 a.requestedMonths))

/-- Art. 209^3 alin. (1): decided "in termen de 5 zile lucratoare de la data inregistrarii". -/
def simplifiedDecisionLastDay (registered : Day) : Verdict Day := addWorkingDaysVerdict registered 5

/-- Art. 209^10 alin. (1): maintenance for a loss under "alin. (2), precum si la art. 209^4 alin. (1)
    lit. a)-j) si l), o singura data pe perioada de valabilitate a esalonarii la plata", requested "inainte
    de stingerea in totalitate". The original period is kept. -/
def simplifiedMaintenanceAllowed (lossLetter : Char) (maintenancesThisRescheduling : Nat)
    (filedBeforeFullPayment : Bool) : Bool :=
  ((decide ('a' ≤ lossLetter) && decide (lossLetter ≤ 'j')) || lossLetter == 'l') &&
    maintenancesThisRescheduling == 0 && filedBeforeFullPayment

/-! ## 4. Arts. 165, 220-265: order of payment and forced execution -/

inductive ObligationKind where
  | principal
  | accessory
deriving DecidableEq, Repr

structure FiscalDebt where
  id : Nat
  kind : ObligationKind
  /-- Art. 165 alin. (3): age by due date (principal), communication date (assessed differences and
      accessories), rectification date, or receipt date of a title -/
  ageDay : Day
  amountBani : Nat
  /-- Art. 165 alin. (1^1): state-aid or de minimis recovery decisions -/
  stateAidRecovery : Bool
deriving DecidableEq, Repr

/-- Art. 165 alin. (1^1) first, then alin. (1) lit. a): "toate obligatiile fiscale principale, in ordinea
    vechimii, si apoi obligatiile fiscale accesorii, in ordinea vechimii". -/
def debtRank (o : FiscalDebt) : Nat :=
  if o.stateAidRecovery then 0
  else match o.kind with
    | .principal => 1
    | .accessory => 2

def paidBefore (a b : FiscalDebt) : Bool :=
  debtRank a < debtRank b || (debtRank a == debtRank b && decide (a.ageDay ≤ b.ageDay))

def insertDebt (o : FiscalDebt) : List FiscalDebt → List FiscalDebt
  | [] => [o]
  | x :: xs => if paidBefore o x then o :: x :: xs else x :: insertDebt o xs

def sortDebts : List FiscalDebt → List FiscalDebt
  | [] => []
  | x :: xs => insertDebt x (sortDebts xs)

/-- Apply `pay` bani to debts in list order: `(debt id, bani applied)` and what is left. -/
def allocateInOrder : Nat → List FiscalDebt → List (Nat × Nat) × Nat
  | pay, [] => ([], pay)
  | pay, o :: os =>
      let applied := min pay o.amountBani
      let r := allocateInOrder (pay - applied) os
      ((o.id, applied) :: r.1, r.2)

/-- Art. 165 alin. (1) "stingerea efectuandu-se, de drept" when the debtor names no obligation. -/
def allocatePayment (pay : Nat) (debts : List FiscalDebt) : List (Nat × Nat) × Nat :=
  allocateInOrder pay (sortDebts debts)

def sumApplied : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.2 + sumApplied xs

def sumDebts : List FiscalDebt → Nat
  | [] => 0
  | o :: os => o.amountBani + sumDebts os

/-- Art. 226 alin. (4): "Titlul de creanta devine titlu executoriu la data la care se implineste scadenta
    sau termenul de plata prevazut de lege." -/
def enforceable (dueDay today : Day) : Bool := decide (dueDay ≤ today)

/-- Art. 230 alin. (1): "Daca in termen de 15 zile de la comunicarea somatiei nu se stinge debitul sau nu
    se notifica organul fiscal cu privire la intentia de a demara procedura de mediere, se continua masurile
    de executare silita." -/
def summonsLastDay (summonsComm : Day) : Verdict Day := dayTermLastDay summonsComm 15

structure SummonsFacts where
  summonsComm : Day
  debtPaid : Bool
  /-- Art. 230^1 alin. (1): mediation notice "in termen de 15 zile de la primirea somatiei" -/
  mediationNoticeOn : Option Day
  /-- Art. 230^1 alin. (4): mediation minutes -/
  mediationEndedOn : Option Day
  /-- Art. 230^1 alin. (5): a payment facility was requested after mediation -/
  facilityRequested : Bool
deriving DecidableEq, Repr

/-- Whether enforcement measures (garnishment, seizure) may continue on `today`.
    Art. 230^1 alin. (6): "Procedura de executare silita nu incepe de la data la care debitorul notifica";
    alin. (5): it continues if "in termen de 15 zile de la finalizarea medierii nu se stinge debitul sau nu
    se solicita inlesnirea la plata". -/
def enforcementMayContinue (f : SummonsFacts) (today : Day) : Verdict Bool :=
  if f.debtPaid then .value false
  else vbind (summonsLastDay f.summonsComm) fun last =>
    match f.mediationNoticeOn with
    | some n =>
        if n ≤ last then
          match f.mediationEndedOn with
          | none => .value false
          | some e =>
              if f.facilityRequested then .value false
              else vmap (fun last2 => decide (last2 < today)) (dayTermLastDay e 15)
        else .value (decide (last < today))
    | none => .value (decide (last < today))

/-- Art. 236 alin. (9) lit. a): the garnishee pays "in termen de 3 zile lucratoare de la data infiintarii
    popririi". Alin. (6): "Poprirea nu este supusa validarii." -/
def garnisheePaymentLastDay (garnishmentEstablished : Day) : Verdict Day :=
  addWorkingDaysVerdict garnishmentEstablished 3

/-- Art. 236 alin. (10): a garnishee owing nothing says so "in termen de 5 zile de la primirea adresei". -/
def garnisheeNilReplyLastDay (received : Day) : Verdict Day := dayTermLastDay received 5

/-- Art. 235 alin. (1): a bank letter or insurance policy for the contested, unpaid amount suspends (or
    prevents) execution of the contested obligations; it must be valid "minimum 6 luni de la data emiterii". -/
def art235SuspendsExecution (guaranteeBani contestedUnpaidBani : Nat) (issued : CivilDate) (validUntil : Day) :
    Bool :=
  decide (contestedUnpaidBani ≤ guaranteeBani) && decide (addMonths issued 6 ≤ validUntil)

/-! ## 5. Arts. 268-281: administrative appeal -/

/-- Art. 270 alin. (1): "in termen de 45 de zile de la data comunicarii actului administrativ fiscal, sub
    sanctiunea decaderii"; alin. (4): if the act lacks the Art. 46 alin. (2) lit. i) elements ("posibilitatea
    de a fi contestat, termenul de depunere a contestatiei si organul fiscal la care se depune"), "in termen
    de 3 luni de la data comunicarii". -/
def appealLastDay (actComm : CivilDate) (actStatesAppealRoute : Bool) : Verdict Day :=
  if actStatesAppealRoute then dayTermLastDay actComm.toDay 45 else monthTermLastDay actComm 3

def appealTimely (actComm : CivilDate) (actStatesAppealRoute : Bool) (filedOn : Day) : Verdict Bool :=
  vmap (fun last => decide (filedOn ≤ last)) (appealLastDay actComm actStatesAppealRoute)

inductive IssuingAuthority where
  | centralFiscalOrgan
  | localFiscalOrgan
  | otherPublicAuthority
deriving DecidableEq, Repr

inductive AppealBody where
  /-- Art. 272 alin. (1)-(2): "structura specializata de solutionare a contestatiilor din cadrul Ministerului
      Finantelor Publice", central and territorial -/
  | mfpSpecializedStructure
  /-- alin. (4) -/
  | issuingLocalFiscalOrgan
  /-- alin. (5) -/
  | issuingAuthority
deriving DecidableEq, Repr

def art272AppealBody : IssuingAuthority → AppealBody
  | .centralFiscalOrgan => .mfpSpecializedStructure
  | .localFiscalOrgan => .issuingLocalFiscalOrgan
  | .otherPublicAuthority => .issuingAuthority

/-- Art. 278 alin. (1): "Introducerea contestatiei pe calea administrativa de atac nu suspenda executarea". -/
def administrativeAppealSuspendsExecution : Bool := false

/-- Art. 278 alin. (2), court deposit for suspension under Legea nr. 554/2004, in milli-bani (1/1000 ban):
    "a) de 10%, daca aceasta valoare este pana la 10.000 lei; b) de 1.000 lei plus 5% pentru ceea ce depaseste
    10.000 lei; c) de 5.500 lei plus 1% pentru ceea ce depaseste 100.000 lei; d) de 14.500 lei plus 0,1% pentru
    ceea ce depaseste 1.000.000 lei". -/
def art278DepositMilli (valueBani : Nat) : Nat :=
  if valueBani ≤ 1000000 then 100 * valueBani
  else if valueBani ≤ 10000000 then 100000000 + 50 * (valueBani - 1000000)
  else if valueBani ≤ 100000000 then 550000000 + 10 * (valueBani - 10000000)
  else 1450000000 + (valueBani - 100000000)

/-- Alin. (2) lit. e): "1.000 lei, daca obiectul contestatiei nu este evaluabil in bani". -/
def art278DepositMilliFor (valueBani : Option Nat) : Nat :=
  match valueBani with
  | some v => art278DepositMilli v
  | none => 100000000

/-- Art. 278 alin. (5): a suspension under Art. 14 of Legea 554/2004 "inceteaza de drept ... daca actiunea in
    anularea actului administrativ fiscal nu a fost introdusa in termen de 60 de zile de la data comunicarii
    deciziei de solutionare a contestatiei". -/
def art14SuspensionLapsed (appealDecisionComm : Day) (annulmentFiledOn : Option Day) (today : Day) :
    Verdict Bool :=
  vmap
    (fun last =>
      match annulmentFiledOn with
      | some f => decide (last < f) && decide (last < today)
      | none => decide (last < today))
    (dayTermLastDay appealDecisionComm 60)

/-- Art. 278 alin. (4): while a court suspension under Legea 554/2004 runs, "nu se datoreaza penalitati de
    intarziere sau penalitati de nedeclarare" (central claims). Days that accrue those penalties. -/
def penaltyAccrualDays (delayDays suspendedDays : Nat) : Nat := delayDays - suspendedDays

/-! ## 6. Universal theorems -/

/-- Art. 126 alin. (2): past twice the maximum, the inspection has ceased, whatever the timeline. -/
theorem double_duration_terminates (t : InspectedTaxpayer) (start endExcl : Day) (susp : List (Day × Day))
    (h : 2 * (art126MaxDays t : Int) < inspectionActiveDays start endExcl susp) :
    inspectionStatus t (inspectionActiveDays start endExcl susp) = .ceasedWithoutDecision := by
  unfold inspectionStatus
  have h0 : (0 : Int) ≤ (art126MaxDays t : Int) := Int.natCast_nonneg _
  split
  · omega
  · split
    · omega
    · rfl

/-- And only then: a ceased inspection has run more than twice the maximum. -/
theorem ceased_only_past_double (t : InspectedTaxpayer) (active : Int)
    (h : inspectionStatus t active = .ceasedWithoutDecision) : 2 * (art126MaxDays t : Int) < active := by
  unfold inspectionStatus at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

/-- No report or assessment decision after the inspection ceased. -/
theorem ceased_blocks_decision : assessmentDecisionAllowed .ceasedWithoutDecision = false := rfl

/-- "o singura data": a second resumption is never allowed. -/
theorem resumption_at_most_once (r : ResumptionRequest) (h : 1 ≤ r.priorResumptions) :
    resumptionAllowed r = false := by
  unfold resumptionAllowed
  have hne : (r.priorResumptions == 0) = false := by
    cases hp : r.priorResumptions with
    | zero => omega
    | succ n => rfl
  rw [hne]
  rfl

/-- Stated over `Int × Int` so that `omega` reads the comparisons (it ignores the `Day` alias). -/
private theorem foldl_length_nonneg : ∀ (ivs : List (Int × Int)) (acc : Int), 0 ≤ acc →
    0 ≤ ivs.foldl (fun acc iv => acc + (if iv.1 < iv.2 then iv.2 - iv.1 else 0)) acc
  | [], _, h => h
  | iv :: rest, acc, h => by
      simp only [List.foldl]
      apply foldl_length_nonneg rest
      split <;> omega

theorem unionLength_nonneg (ivs : List (Day × Day)) : 0 ≤ unionLength ivs := by
  unfold unionLength intervalsTotalLength
  exact foldl_length_nonneg _ 0 (Int.le_refl 0)

/-- Art. 127 alin. (7): suspensions only ever shorten the counted duration. -/
theorem suspensions_never_lengthen (start endExcl : Day) (susp : List (Day × Day)) :
    inspectionActiveDays start endExcl susp ≤ endExcl - start := by
  unfold inspectionActiveDays
  have := unionLength_nonneg (susp.map (clipInterval start endExcl))
  omega

/-- Without suspensions every calendar day counts. -/
theorem no_suspension_counts_all (start endExcl : Day) :
    inspectionActiveDays start endExcl [] = endExcl - start := by
  simp [inspectionActiveDays, unionLength, mergeIntervals, intervalsTotalLength,
    RoFiscal.L3.CPFBridge.sortIntervalsByStart]

/-- Interest grows with the number of days (Arts. 197, 209^7). -/
theorem interest_mono_days (r p d1 d2 : Nat) (h : d1 ≤ d2) : interestE5 r p d1 ≤ interestE5 r p d2 := by
  unfold interestE5
  exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left p h)

/-- Interest grows with the rescheduled principal. -/
theorem interest_mono_principal (r p1 p2 d : Nat) (h : p1 ≤ p2) : interestE5 r p1 d ≤ interestE5 r p2 d := by
  unfold interestE5
  exact Nat.mul_le_mul_left r (Nat.mul_le_mul_right d h)

/-- Art. 197 alin. (1): a whole cash/letter/policy guarantee cuts classic interest to exactly 3/4. -/
theorem guarantee_reduction_three_quarters (p d : Nat) :
    4 * interestE5 (classicDailyRateE5 true) p d = 3 * interestE5 (classicDailyRateE5 false) p d := by
  show 4 * (15 * (p * d)) = 3 * (20 * (p * d))
  omega

/-- ... and strictly lowers it whenever anything is owed for at least one day. -/
theorem guarantee_reduction_strict (p d : Nat) (hp : 0 < p) (hd : 0 < d) :
    interestE5 (classicDailyRateE5 true) p d < interestE5 (classicDailyRateE5 false) p d := by
  have hpd : 0 < p * d := Nat.mul_pos hp hd
  show 15 * (p * d) < 20 * (p * d)
  omega

/-- Simplified interest equals classic interest without the cash/letter/policy reduction. -/
theorem simplified_rate_is_classic_standard : simplifiedDailyRateE5 = classicDailyRateE5 false := rfl

/-- Art. 193 alin. (14): a cash or bank/insurance guarantee never needs more than a seizure or a mortgage. -/
theorem cash_guarantee_never_exceeds_lien (months r i dp enc g : Nat)
    (hlien : requiredGuaranteeCenti .precautionarySeizure months r i dp enc = .value g) :
    requiredGuaranteeCenti .treasuryCash months r i dp enc = .value (100 * (r + i + dp)) ∧
      100 * (r + i + dp) ≤ g := by
  refine ⟨rfl, ?_⟩
  simp only [requiredGuaranteeCenti, art193SurchargePct] at hlien
  repeat' split at hlien
  all_goals simp only [vmap, Verdict.value.injEq, reduceCtorEq] at hlien
  all_goals omega

/-- Art. 208 alin. (3): completing the rescheduling cancels every deferred penalty. -/
theorem completion_cancels_deferred (x : Nat) : deferredPenaltiesPayableBani .completed x = 0 := rfl

/-- Art. 184 alin. (1), (8): the period granted never exceeds the request or 5 years. -/
theorem classic_grant_bounded (a : ClassicApplication) (m : Nat)
    (h : classicMaxGrantableMonths a = .value (some m)) : m ≤ a.requestedMonths ∧ m ≤ 60 := by
  unfold classicMaxGrantableMonths at h
  split at h
  · cases h
  · split at h
    · cases h
    · unfold classicMaxMonths at h
      split at h
      all_goals first
        | (simp only [vmap, Verdict.value.injEq, Option.some.injEq] at h; omega)
        | (split at h
           all_goals first
             | (simp only [vmap, Verdict.value.injEq, Option.some.injEq] at h; omega)
             | (split at h
                all_goals simp only [vmap, Verdict.value.injEq, Option.some.injEq, reduceCtorEq] at h
                all_goals omega))

/-- Art. 209^1 alin. (1): a simplified rescheduling never exceeds 12 months or the overdue amount. -/
theorem simplified_grant_bounded (a : SimplifiedApplication) (amt m : Nat)
    (h : simplifiedGrant a = some (amt, m)) : m ≤ 12 ∧ amt ≤ a.overdueBani := by
  unfold simplifiedGrant at h
  split at h
  · cases h
  · cases hs : simplifiedAmountBani a with
    | none => simp [hs] at h
    | some x =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨Nat.min_le_left _ _, ?_⟩
        unfold simplifiedAmountBani at hs
        simp only at hs
        split at hs
        · cases hs
        · split at hs
          · cases hs; exact Nat.le_refl _
          · split at hs
            · cases hs
            · cases hs; exact Nat.min_le_left _ _

/-- Art. 165: a payment is fully accounted for, applied or left over. -/
theorem allocation_conserves (pay : Nat) (debts : List FiscalDebt) :
    sumApplied (allocateInOrder pay debts).1 + (allocateInOrder pay debts).2 = pay := by
  induction debts generalizing pay with
  | nil => simp [allocateInOrder, sumApplied]
  | cons o os ih =>
      simp only [allocateInOrder, sumApplied]
      have hrest := ih (pay - min pay o.amountBani)
      have hmin := Nat.min_le_left pay o.amountBani
      omega

/-- Art. 165: no debt receives more than it amounts to, so the total applied never exceeds the debt. -/
theorem allocation_never_overpays (pay : Nat) (debts : List FiscalDebt) :
    sumApplied (allocateInOrder pay debts).1 ≤ sumDebts debts := by
  induction debts generalizing pay with
  | nil => simp [allocateInOrder, sumApplied, sumDebts]
  | cons o os ih =>
      simp only [allocateInOrder, sumApplied, sumDebts]
      have hrest := ih (pay - min pay o.amountBani)
      have hmin := Nat.min_le_right pay o.amountBani
      omega

/-- Art. 278 alin. (2): the deposit grows with the value in dispute. -/
theorem deposit_mono (a b : Nat) (h : a ≤ b) : art278DepositMilli a ≤ art278DepositMilli b := by
  unfold art278DepositMilli
  repeat' split
  all_goals omega

/-- Art. 278 alin. (2): the deposit never exceeds 10% of the value in dispute (100 milli-bani per ban). -/
theorem deposit_at_most_ten_percent (v : Nat) : art278DepositMilli v ≤ 100 * v := by
  unfold art278DepositMilli
  repeat' split
  all_goals omega

/-- Art. 278 alin. (4): penalty days never exceed the delay. -/
theorem court_suspension_never_adds_penalty_days (d s : Nat) : penaltyAccrualDays d s ≤ d := by
  unfold penaltyAccrualDays
  omega

/-! ## 7. Provenance -/

/-- `legea_207_2015_cpf` in `batch_c_laws.json`: consolidated text through 2026-08-08. -/
def cpfConsolidatedThrough : CivilDate := ⟨2026, 8, 8⟩
def cpfBatchCRawSha256 : Nat := 0x48f87fb9c743482a1529df62739012a4ffda23ce7dadebe3510431a65c92c5ff
def cpfBatchCKeyExtractSha256 : Nat := 0xa21acd8143cd31d13ef6c3450674eb756ed61a6d8f2a8d5609665acb07fe997d

structure ArticlePin where
  art : String
  domId : String
  textSha256 : Nat
deriving DecidableEq, Repr

/-- `text_sha256` of every article formalized above. -/
def articlePins : List ArticlePin := [
  ⟨"75", "id_artA769", 0xefae75c3e0f3dfff614bcad839e7b4c28efd751f798795e8891363aab2ce4325⟩,
  ⟨"92", "id_artA910", 0x7bb4a00feb3d7b0d7858e4dec9d31b6e7d704708e0a7c904b00a7cd17a77e731⟩,
  ⟨"107", "id_artA1081", 0x6a9f707ae781de6cac8b55192e16254c605bee3a720907ab88e19ae76591d79f⟩,
  ⟨"121^1", "id_artA4634545", 0x35ff4c704f31452b77d4f899b3d793772c253afa9a4ec7abed364e30914bd8d1⟩,
  ⟨"122", "id_artA1216", 0x754a528296200fa0d577cd3b2abaddda63065c2cc6b68ff20493ab510b2d9f5d⟩,
  ⟨"123", "id_artA1237", 0x17b4ad2641efb53f946d6ed4c64f310d3f5ce94a35e88657a6abecc2e9ee93f5⟩,
  ⟨"126", "id_artA1256", 0xf034a169ed14f51e39b296eb150c7df7663ceffe69147093552fe2f1c0d58304⟩,
  ⟨"127", "id_artA1265", 0x58fb3d5b3b3844f6b4722d6ae2c2c1f0e35aaa0132e283938b19a840de008a9e⟩,
  ⟨"148", "id_artA1469", 0x2e3ddaa6a104442b8a6d24bed0c039fefe48c404260d22fce804be63f1a6f8b3⟩,
  ⟨"148^1", "id_artA8941580", 0xd5973e9dfe5d6059e8bc3f6eac962aca477dd7c380086a2c8cea6c1f3d5747fe⟩,
  ⟨"149", "id_artA1474", 0xa9f38db23c34613745f6010921e83a9409b928e7c76594e4d1da9f97ce584132⟩,
  ⟨"165", "id_artA1640", 0x79111e436cb6ec9158537357b6fa26631b8cea5b275f16ae5e53db782c64da75⟩,
  ⟨"174", "id_artA1766", 0x3a43086572b32763b07765a54682c01c0a1c49b283094b5d5bcfc428fa1641af⟩,
  ⟨"184", "id_artA1846", 0x8a42119bd212aa599a9ec1691b80c946bbe61b945c39aa13d7725e2bb6176d8a⟩,
  ⟨"186", "id_artA1879", 0x86fedf3f054aa5e4b80c0a891e4ec5a9b43c88f0bee73419609614f81875f727⟩,
  ⟨"193", "id_artA1934", 0xcfc50d5acdfb83f3f96b80aa0b524c7b57e0ad9870891937dc287618ef56b1e2⟩,
  ⟨"193^1", "id_artA99998181", 0x49dbced035c9d5d77c8770505addf3da69e00c45d2e0e467768a6ac6dae8f7d2⟩,
  ⟨"194", "id_artA1974", 0xa09a4b011849b7ce8f7dfa0141fc949351442f7dcda4a74451e884c9a7e770e5⟩,
  ⟨"197", "id_artA2026", 0x8be4bc1b1e075088a926117debc1daf2500138f8313eb6acf93c3c973ddb65ec⟩,
  ⟨"198", "id_artA2034", 0x89e89a7427aa4f36e489e8458922a326613b59facbc1c8ad21eb32ff92176b0a⟩,
  ⟨"199", "id_artA2042", 0x5bbbfb52589c37330de61c0fdd2f827b125ce97aed1d8974d11a8c58008b63ad⟩,
  ⟨"200", "id_artA99998215", 0xa120f08dfb3047e0d0791c8e41f7b6f6b22eb9e681172208bfc6c043427b55c9⟩,
  ⟨"201", "id_artA2053", 0xf7c1aa73a2e2f945ed936bf1cb5d18c2e76ec451bf999d409aacaa1e5f16de8f⟩,
  ⟨"208", "id_artA2113", 0xb5226685bc2112a8c63b85a80871bb9e71b045224b3880db3cf6bbf21247bac8⟩,
  ⟨"209^1", "id_artA77121395", 0x067e3274fe36f250960ac0ec18873d8790860b3535f1ed35fca3f0ca5b494c47⟩,
  ⟨"209^3", "id_artA41143337", 0xf143d947eaa615301e4b13832951d71b3d724533c250270c85d68cdb5c995a73⟩,
  ⟨"209^4", "id_artA36155660", 0x64d800035dbb329caf19b325d63c0d1dbd24ab82f24f6704c5e4ff2e6b46cbde⟩,
  ⟨"209^7", "id_artA7574979", 0xe3307ca329d24b0e164af5e1d5a63594375db283e0a251bed59b413aa243b573⟩,
  ⟨"209^8", "id_artA21711814", 0x10cf9852336342dce97d09d7fb60396dbf0aea20d38b8648c8378fe900a5bca9⟩,
  ⟨"209^9", "id_artA56337549", 0x83972df29e143f17749a372eab8f45673615020a12c6a94de344de224239c599⟩,
  ⟨"209^10", "id_artA96457201", 0x002cce81bd09b2e76d25bba1afe3c1d31b330fe374b7f7436eb82f2b123419fe⟩,
  ⟨"226", "id_artA2295", 0x63384eea85297bd86703a36f46e2bedd72c1accd65c62a6c9a3db1addf56d16a⟩,
  ⟨"230", "id_artA2337", 0xf4f7e0adebbfab3d6d5c28555faa2e7efa1102517e5f2dfa3b8cd4f9a5410daf⟩,
  ⟨"230^1", "id_artA2454462", 0xf2cfaa05ad34a66600443939e584b5cc6303900f05a490ee15cfdcc8aa494c01⟩,
  ⟨"235", "id_artA2388", 0xea530d092f9c4aa924c240f28f4c8b8321cdc809d28b1056b5948bdaaad6b655⟩,
  ⟨"236", "id_artA2409", 0xb614d37959f0e9d9c5cfc71aca9fedbe3c58fb4c84ea2a0e862b4c7cc9adb503⟩,
  ⟨"268", "id_artA2842", 0x1defef89e4a040e9f9fb84ee8a854852ead01204234d17de1114031f6f1db40d⟩,
  ⟨"270", "id_artA2863", 0xc393d844f9a4f20a7406f3e025b3cc9dba5ba9f7b8fd848aa0076e9f242c8706⟩,
  ⟨"272", "id_artA47784533", 0x90365210d5c39ff12f1f7cd4f3f5c4952ea368b1ae557437c4405bb4eba0c36a⟩,
  ⟨"278", "id_artA2967", 0x89ea526b38ca9f261deac84cf4237789fce3923a80641c372473b519b316dcd1⟩
]

def pinnedSha (art : String) : Option Nat :=
  (articlePins.find? (fun p => p.art == art)).map (·.textSha256)

theorem articlePins_count : articlePins.length = 40 := by decide +kernel

theorem articlePins_digests_unique : uniqueNats (articlePins.map (·.textSha256)) = true := by decide +kernel

theorem articlePins_digests_nonzero : articlePins.all (fun p => decide (p.textSha256 ≠ 0)) = true := by
  decide +kernel

/-- The act-level digests agree with the Batch C provenance pin. -/
theorem batchC_law_pin_agrees :
    (findBatchCLawPin "legea_207_2015_cpf").map (fun p => (p.rawSha256, p.keyExtractSha256)) =
      some (cpfBatchCRawSha256, cpfBatchCKeyExtractSha256) := by
  decide +kernel

/-- Arts. 75 and 174 have the same text digest here and in the CPFBridge snapshot. -/
theorem bridge_text_digests_agree :
    (cpfCites.find? (fun c => c.art == 75)).map (·.textSha) = pinnedSha "75" ∧
    (cpfCites.find? (fun c => c.art == 174)).map (·.textSha) = pinnedSha "174" := by
  decide +kernel

/-- The inspection and appeal constants recorded in Batch C provenance match the rules above. -/
theorem provenance_constants_agree :
    art126MaxDays ⟨.large, false, false⟩ = cpfInspectionMaxDaysLarge ∧
    art126MaxDays ⟨.medium, false, false⟩ = cpfInspectionMaxDaysMedium ∧
    art126MaxDays ⟨.other, false, false⟩ = cpfInspectionMaxDaysOther ∧
    dayTermEnd 0 cpfAppealDays = dayTermEnd 0 45 := by
  decide +kernel

/-- Classic standard interest equals the Art. 174 alin. (5) rate used by CPFBridge (0,02% per day). -/
theorem classic_rate_matches_art174 :
    ((classicDailyRateE5 false : Nat) : Rat) / 100000 = art174DailyRate.toRat := by
  decide +kernel

/-! ## 8. Kernel-checked cases -/

/-- Art. 126(1)-(2) caps and double periods: 180/360, 90/180, 45/90; secondary seats and non-residents 180. -/
theorem inspection_caps :
    (art126MaxDays ⟨.large, false, false⟩, 2 * art126MaxDays ⟨.large, false, false⟩) = (180, 360) ∧
    (art126MaxDays ⟨.medium, false, false⟩, 2 * art126MaxDays ⟨.medium, false, false⟩) = (90, 180) ∧
    (art126MaxDays ⟨.other, false, false⟩, 2 * art126MaxDays ⟨.other, false, false⟩) = (45, 90) ∧
    art126MaxDays ⟨.other, true, false⟩ = 180 ∧ art126MaxDays ⟨.medium, false, true⟩ = 180 := by
  decide +kernel

/-- Boundaries: day 360 of a large taxpayer's inspection is still open, day 361 ends it. -/
theorem large_inspection_boundaries :
    inspectionStatus ⟨.large, false, false⟩ 180 = .withinMaxDuration ∧
    inspectionStatus ⟨.large, false, false⟩ 181 = .pastMaxNotCeased ∧
    inspectionStatus ⟨.large, false, false⟩ 360 = .pastMaxNotCeased ∧
    inspectionStatus ⟨.large, false, false⟩ 361 = .ceasedWithoutDecision ∧
    inspectionStatus ⟨.other, false, false⟩ 91 = .ceasedWithoutDecision := by
  decide +kernel

/-- An other-taxpayer inspection from 2026-01-05 to 2026-05-05 (120 calendar days) with a 45-day
    suspension and an overlapping 20-day one counts 120 - 55 = 65 days: past 45, not yet ceased.
    Without the suspensions it would have ceased. -/
theorem suspension_keeps_inspection_alive :
    inspectionActiveDays (ymd 2026 1 5) (ymd 2026 5 5)
        [(ymd 2026 2 1, ymd 2026 3 18), (ymd 2026 3 8, ymd 2026 3 28)] = 65 ∧
    inspectionStatus ⟨.other, false, false⟩
        (inspectionActiveDays (ymd 2026 1 5) (ymd 2026 5 5)
          [(ymd 2026 2 1, ymd 2026 3 18), (ymd 2026 3 8, ymd 2026 3 28)]) = .pastMaxNotCeased ∧
    inspectionStatus ⟨.other, false, false⟩ (inspectionActiveDays (ymd 2026 1 5) (ymd 2026 5 5) []) =
      .ceasedWithoutDecision := by
  decide +kernel

/-- Art. 122(2): notice on 2026-03-02 lets a large taxpayer's inspection start on 2026-04-02 at the
    earliest, another taxpayer's on 2026-03-18; a waiver or an Art. 122(4) case allows the same day. -/
theorem notice_periods :
    earliestInspectionStart .large none false (ymd 2026 3 2) = ymd 2026 4 2 ∧
    earliestInspectionStart .medium none false (ymd 2026 3 2) = ymd 2026 3 18 ∧
    earliestInspectionStart .large none true (ymd 2026 3 2) = ymd 2026 3 2 ∧
    earliestInspectionStart .large (some .insolvency) false (ymd 2026 3 2) = ymd 2026 3 2 := by
  decide +kernel

/-- Art. 127: a 6-month suspension from 2026-08-31 ends by 2027-02-28; a taxpayer-requested one by
    2026-11-30; i^1), i^2) and pending appeals have no cap. -/
theorem suspension_caps :
    suspensionLatestEnd .f_informationRequest ⟨2026, 8, 31⟩ = some (ymd 2027 2 28) ∧
    suspensionLatestEnd .taxpayerRequest ⟨2026, 8, 31⟩ = some (ymd 2026 11 30) ∧
    suspensionLatestEnd .i1_judicialProcedureOrSeizedRecords ⟨2026, 8, 31⟩ = none ∧
    suspensionLatestEnd .pendingAppealOrCourtAction ⟨2026, 8, 31⟩ = none := by
  decide +kernel

theorem resumption_cases :
    resumptionAllowed ⟨0, true, true⟩ = true ∧
    resumptionAllowed ⟨1, true, true⟩ = false ∧
    resumptionAllowed ⟨0, false, true⟩ = false ∧
    resumptionAllowed ⟨0, true, false⟩ = false ∧
    inspectionSuspendsPrescription .ceasedWithoutDecision = false := by
  decide +kernel

/-- Art. 270(1): an act communicated on Wednesday 2026-03-25: the 45 free days run 26 March - 9 May, the
    term is fulfilled on Sunday 2026-05-10 and moves to Monday 2026-05-11. Filing on 2026-05-12 is late. -/
theorem appeal_45_days :
    dayTermEnd (ymd 2026 3 25) 45 = ymd 2026 5 10 ∧
    appealLastDay ⟨2026, 3, 25⟩ true = .value (ymd 2026 5 11) ∧
    appealTimely ⟨2026, 3, 25⟩ true (ymd 2026 5 11) = .value true ∧
    appealTimely ⟨2026, 3, 25⟩ true (ymd 2026 5 12) = .value false := by
  decide +kernel

/-- Art. 270(4): without appeal instructions the same act can be appealed through Thursday 2026-06-25, so a
    filing on 2026-05-12 is timely. -/
theorem appeal_three_month_fallback :
    appealLastDay ⟨2026, 3, 25⟩ false = .value (ymd 2026 6 25) ∧
    appealTimely ⟨2026, 3, 25⟩ false (ymd 2026 5 12) = .value true := by
  decide +kernel

/-- Art. 270(4) month-end clamp: communication on 2026-11-30 runs to 2027-02-28 (a Sunday), moved to Monday
    2027-03-01. -/
theorem appeal_month_end_clamp :
    appealLastDay ⟨2026, 11, 30⟩ false = .value (ymd 2027 3 1) := by
  decide +kernel

/-- Past the holiday table the deadline is blocked, not guessed. -/
theorem appeal_after_2032_blocked :
    appealLastDay ⟨2032, 12, 1⟩ true = .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

/-- Art. 230: summons communicated on Monday 2026-04-06; day 16 is 2026-04-22 (Wednesday), so measures may
    continue from 2026-04-23. A mediation notice inside the term stops them; after the mediation ends on
    2026-05-04 they may continue from 2026-05-21. -/
theorem summons_and_mediation :
    summonsLastDay (ymd 2026 4 6) = .value (ymd 2026 4 22) ∧
    enforcementMayContinue ⟨ymd 2026 4 6, false, none, none, false⟩ (ymd 2026 4 22) = .value false ∧
    enforcementMayContinue ⟨ymd 2026 4 6, false, none, none, false⟩ (ymd 2026 4 23) = .value true ∧
    enforcementMayContinue ⟨ymd 2026 4 6, false, some (ymd 2026 4 20), none, false⟩ (ymd 2026 4 30) =
      .value false ∧
    enforcementMayContinue ⟨ymd 2026 4 6, false, some (ymd 2026 4 20), some (ymd 2026 5 4), false⟩
      (ymd 2026 5 21) = .value true ∧
    enforcementMayContinue ⟨ymd 2026 4 6, false, some (ymd 2026 4 20), some (ymd 2026 5 4), true⟩
      (ymd 2026 5 21) = .value false := by
  decide +kernel

/-- Art. 236(9)(a): a garnishment set up on Friday 2026-12-18 is paid by Wednesday 2026-12-23 (three
    working days: 21, 22, 23 December). -/
theorem garnishee_three_working_days :
    garnisheePaymentLastDay (ymd 2026 12 18) = .value (ymd 2026 12 23) := by
  decide +kernel

/-- Art. 165: 1.000 lei paid against a 2025 accessory (300), a 2026 principal (500), a 2025 principal (400)
    and a state-aid recovery (150): state aid first, then principals oldest first, accessory last. -/
theorem order_of_extinguishment :
    allocatePayment 100000
      [⟨1, .accessory, ymd 2025 3 1, 30000, false⟩, ⟨2, .principal, ymd 2026 1 25, 50000, false⟩,
       ⟨3, .principal, ymd 2025 6 25, 40000, false⟩, ⟨4, .principal, ymd 2026 2 1, 15000, true⟩] =
      ([(4, 15000), (3, 40000), (2, 45000), (1, 0)], 0) := by
  decide +kernel

/-- Classic eligibility: 4.999 lei for a legal person is refused; 1.999 lei for an association is refused
    but 2.000 lei qualifies; no assets caps at 6 months; a guarantee of exactly half is an open question. -/
theorem classic_cases :
    classicMaxGrantableMonths ⟨.legalPerson, 499900, 36, .full, true, false, true, false, false, true⟩ =
      .value none ∧
    classicMaxGrantableMonths ⟨.association, 199900, 36, .full, true, false, true, false, false, true⟩ =
      .value none ∧
    classicMaxGrantableMonths ⟨.association, 200000, 36, .full, true, false, true, false, false, true⟩ =
      .value (some 36) ∧
    classicMaxGrantableMonths ⟨.legalPerson, 1000000, 36, .noAssets, true, false, true, false, false, true⟩ =
      .value (some 6) ∧
    classicMaxGrantableMonths
        ⟨.legalPerson, 1000000, 36, .insufficient 500000 1000000, true, false, true, false, false, true⟩ =
      .blocked gapArt186_4ExactlyHalf ∧
    classicMaxGrantableMonths ⟨.legalPerson, 1000000, 72, .full, true, false, true, false, false, true⟩ =
      .value (some 60) ∧
    classicMaxGrantableMonths ⟨.legalPerson, 1000000, 36, .full, true, true, true, false, false, true⟩ =
      .value none := by
  decide +kernel

/-- Art. 193(13)-(14): 100.000 lei over 30 months with 9.000 lei interest: a seizure needs 8% more
    (117.000 lei); a bank letter needs 109.000 lei. 49 months has no tier. -/
theorem guarantee_amounts :
    requiredGuaranteeCenti .precautionarySeizure 30 10000000 900000 0 0 = .value (100 * 11700000) ∧
    requiredGuaranteeCenti .bankLetterOrInsurancePolicy 30 10000000 900000 0 0 = .value (100 * 10900000) ∧
    requiredGuaranteeCenti .precautionarySeizure 49 10000000 900000 0 0 = .blocked gapArt193_13Month49 ∧
    requiredGuaranteeCenti .precautionarySeizure 50 10000000 0 0 0 = .value (100 * 11600000) ∧
    requiredGuaranteeCenti .thirdPartyMortgageOrPledge 12 10000000 0 0 0 = .value (100 * 10000000) := by
  decide +kernel

/-- Art. 197(1): 10.000 lei for 100 days costs 200 lei at 0,02% and 150 lei at 0,015%. -/
theorem classic_interest_cases :
    interestE5 (classicDailyRateE5 false) 1000000 100 = 20000 * 100000 ∧
    interestE5 (classicDailyRateE5 true) 1000000 100 = 15000 * 100000 ∧
    instalmentInterestDays (ymd 2026 3 1) (ymd 2026 4 1) = 31 := by
  decide +kernel

/-- Arts. 194(1)(d), 198, 199(3)-(4), 208: late instalment kept with 5%, missed past the next term lost. -/
theorem instalment_and_penalty_cases :
    instalmentOutcome (ymd 2026 3 25) (ymd 2026 4 25) (ymd 2026 3 25) = .onTime ∧
    instalmentOutcome (ymd 2026 3 25) (ymd 2026 4 25) (ymd 2026 4 25) = .lateWithPenalty ∧
    instalmentOutcome (ymd 2026 3 25) (ymd 2026 4 25) (ymd 2026 4 26) = .validityLost ∧
    lateInstalmentPenaltyCenti 200000 = 100 * 10000 ∧
    lossOfValidityPenaltyCenti 5000000 1000000 = 100 * 200000 ∧
    deferredPenaltiesPayableBani .validityLost 300000 = 300000 := by
  decide +kernel

/-- Art. 200(1): maintenance once per calendar year; never after a lit. k) or p)-s) loss. -/
theorem classic_maintenance_cases :
    classicMaintenanceAllowed ⟨.art194 'd', 0, false, true, true⟩ = true ∧
    classicMaintenanceAllowed ⟨.art194 'd', 1, false, true, true⟩ = false ∧
    classicMaintenanceAllowed ⟨.art194 'k', 0, false, true, true⟩ = false ∧
    classicMaintenanceAllowed ⟨.art194 'q', 0, false, true, true⟩ = false ∧
    classicMaintenanceAllowed ⟨.art194 't', 0, false, true, true⟩ = true ∧
    classicMaintenanceAllowed ⟨.art195_10, 0, false, true, true⟩ = false ∧
    classicMaintenanceAllowed ⟨.art194 'd', 0, true, true, true⟩ = false := by
  decide +kernel

theorem simplified_maintenance_cases :
    simplifiedMaintenanceAllowed 'd' 0 true = true ∧
    simplifiedMaintenanceAllowed 'l' 0 true = true ∧
    simplifiedMaintenanceAllowed 'k' 0 true = false ∧
    simplifiedMaintenanceAllowed 'd' 1 true = false ∧
    simplifiedMaintenanceAllowed 'd' 0 false = false := by
  decide +kernel

/-- A legal person filing on 2026-06-15, founded 2024-01-10, with 80.000 lei overdue since 2025-07-25. -/
def simplifiedBase : SimplifiedApplication :=
  ⟨.legalPerson, ⟨2026, 6, 15⟩, 8000000, ymd 2025 7 25, 0, 18, false, false, false, false,
    some ⟨2024, 1, 10⟩, true, true⟩

/-- Art. 209^1: granted for 12 months (18 requested). Debt older than 12 months, a company younger than
    12 months, 400.001 lei without certified receivables and 4.999 lei are refused; 500.000 lei with
    300.000 lei certified receivables is granted within those receivables. -/
theorem simplified_cases :
    simplifiedGrant simplifiedBase = some (8000000, 12) ∧
    simplifiedGrant { simplifiedBase with oldestOverdueDue := ymd 2025 6 14 } = none ∧
    simplifiedGrant { simplifiedBase with oldestOverdueDue := ymd 2025 6 15 } = some (8000000, 12) ∧
    simplifiedGrant { simplifiedBase with incorporatedOn := some ⟨2025, 7, 1⟩ } = none ∧
    simplifiedGrant { simplifiedBase with overdueBani := 40000100 } = none ∧
    simplifiedGrant { simplifiedBase with overdueBani := 499900 } = none ∧
    simplifiedGrant { simplifiedBase with overdueBani := 50000000, certifiedPublicReceivablesBani := 30000000 } =
      some (30000000, 12) ∧
    simplifiedGrant
        { simplifiedBase with
          kind := .naturalPerson
          overdueBani := 10000100
          incorporatedOn := none } = none := by
  decide +kernel

/-- Art. 278(2): deposit tiers are continuous at 10.000, 100.000 and 1.000.000 lei; 2.000.000 lei costs
    15.500 lei; a non-monetary object costs 1.000 lei. -/
theorem deposit_cases :
    art278DepositMilli 1000000 = 1000 * 100000 ∧
    art278DepositMilli 10000000 = 5500 * 100000 ∧
    art278DepositMilli 100000000 = 14500 * 100000 ∧
    art278DepositMilli 200000000 = 15500 * 100000 ∧
    art278DepositMilli 500000 = 500 * 100000 ∧
    art278DepositMilliFor none = 1000 * 100000 := by
  decide +kernel

theorem appeal_body_cases :
    art272AppealBody .centralFiscalOrgan = .mfpSpecializedStructure ∧
    art272AppealBody .localFiscalOrgan = .issuingLocalFiscalOrgan ∧
    administrativeAppealSuspendsExecution = false := by
  decide +kernel

/-- Art. 92: lit. a) waits for the Art. 107 term (notice 2026-03-02, last day 2026-03-18); lit. f) waits
    30 days; a company in bankruptcy cannot be declared inactive on lit. c); reactivation conditions. -/
theorem inactivity_cases :
    mayDeclareInactive .a_noDeclarationInSemester true false (some (ymd 2026 3 2)) (ymd 2026 3 18) =
      .value false ∧
    mayDeclareInactive .a_noDeclarationInSemester true false (some (ymd 2026 3 2)) (ymd 2026 3 19) =
      .value true ∧
    mayDeclareInactive .a_noDeclarationInSemester true false none (ymd 2026 3 19) = .value false ∧
    mayDeclareInactive .f_noStatutoryOrgans true false (some (ymd 2026 3 2)) (ymd 2026 4 2) = .value false ∧
    mayDeclareInactive .c_notOperatingAtDomicile true true none (ymd 2026 4 2) = .value false ∧
    mayDeclareInactive .a_noDeclarationInSemester true true (some (ymd 2026 3 2)) (ymd 2026 3 19) =
      .value true ∧
    mayDeclareInactive .p12a_noPaymentAccount false false none (ymd 2026 4 2) = .value false ∧
    reactivates .c_notOperatingAtDomicile ⟨true, false, true, false, false, false, false, false⟩ = false ∧
    reactivates .c_notOperatingAtDomicile ⟨true, false, true, true, false, false, false, false⟩ = true ∧
    reactivates .a_noDeclarationInSemester ⟨false, true, true, false, false, false, false, false⟩ = true ∧
    reactivates .g_seatTitleExpired ⟨true, false, true, false, true, false, false, false⟩ = false ∧
    reactivates .g_seatTitleExpired ⟨true, false, false, false, true, false, true, true⟩ = true ∧
    dissolutionDue ⟨2025, 6, 10⟩ none (ymd 2026 6 11) = true ∧
    dissolutionDue ⟨2025, 6, 10⟩ (some (ymd 2026 6 1)) (ymd 2026 6 11) = false ∧
    thirdPartyEffectDay (ymd 2026 3 31) = ymd 2026 4 1 := by
  decide +kernel

/-- Art. 149: notice 2026-02-02; documents due by 2026-03-05 (Thursday). Nothing by 2026-03-06 -> decision;
    documents on time that clear the differences -> no adjustment; a 15-day extension moves the term to
    2026-03-20. Decision null without hearing unless waived; issued within 25 working days. -/
theorem documentary_check_cases :
    documentaryCheckStep ⟨ymd 2026 2 2, 0, none, false⟩ (ymd 2026 3 5) = .value .awaitingTaxpayer ∧
    documentaryCheckStep ⟨ymd 2026 2 2, 0, none, false⟩ (ymd 2026 3 6) = .value .assessmentDecision ∧
    documentaryCheckStep ⟨ymd 2026 2 2, 0, some (ymd 2026 3 1), false⟩ (ymd 2026 3 6) = .value .noAdjustment ∧
    documentaryCheckStep ⟨ymd 2026 2 2, 0, some (ymd 2026 3 1), true⟩ (ymd 2026 3 6) =
      .value .assessmentDecision ∧
    documentaryCheckStep ⟨ymd 2026 2 2, 15, none, false⟩ (ymd 2026 3 20) = .value .awaitingTaxpayer ∧
    documentaryDecisionNull false false = true ∧
    documentaryDecisionNull false true = false ∧
    documentaryDecisionLastDay (ymd 2026 3 10) = .value (ymd 2026 4 16) := by
  decide +kernel

end RoFiscal.L2.CPF_Full_SpecB_Opus
