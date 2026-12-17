-- ABOUTME: Blind SpecB of Fiscal Code Title VII special regimes: Arts. 269(9), 305, 311, 312, 313, 314, 315, 315^1-315^3.
-- ABOUTME: Self-contained core Lean 4.36; each rule quotes the 2026-12-10 snapshot and pins its T08 normalize_v1 digest.

namespace RoFiscal.L2.VATSpecial_SpecB_Opus

/-!
# Lane F: VAT special regimes, fiscal group and capital-goods adjustment

Sources, and nothing else:
- `data/processed/batch_c_tier2_fc_manifest.json`, lane `lane_f_vat_special` (paragraph texts, SHA-256);
- `data/processed/fiscal_code_official.json` (consolidated text, snapshot 2026-12-10), for the
  cross-referenced Arts. 270(15)-(16), 278^1, 291(1) and 331;
- `RoFiscal/Generated/CF/T08.lean` (`T08.tree`): every digest in §9 equals the `ArtRec` digest there;
- `RoFiscal/L2/TitleVII_Gold.lean`: the standard rate is 19% from 2025-01-01 and 21% from 2025-08-01
  (`vatTransitionDay`), and nothing earlier is in the corpus.

Quotes are ASCII-folded (no diacritics) and otherwise verbatim; ` ... ` marks an elision.

Conventions:
- Money is integer bani (1 leu = 100 bani) or euro-cents; exact results are core `Rat`, never rounded:
  none of these articles prescribes a rounding rule.
- Rates are whole percent.
- Superscripts are `n * 100 + k`: Art. 315^2 is 31502, alin. (5^1) is 501.
- A fact the caller does not know is `none`; the rule then answers `.blocked (.missing art para)`,
  naming the paragraph whose condition needs it. No structure field has a default value.
- Where the Code says nothing, or sends the reader to the methodological norms, the answer is
  `.blocked (.gap g)`. The norms are not in the corpus.

Corrections to the brief, from the text:
- Art. 315^1 is the flat-rate scheme for farmers. The deemed supplier of an electronic interface is
  Art. 270(15)-(16); both are modelled.
- Art. 269(9) defines the single fiscal group only "in conditiile si in limitele prevazute in normele
  metodologice". The two-year minimum, the disregard of intra-group supplies and joint and several
  liability are not in the Code and are `.gap (.delegatedToNorms 269 9)`.
- Art. 305 has no 1,000 lei materiality rule. The rule is 1/5 or 1/20 per year, or the whole
  remaining period at once.
- Art. 311 and Art. 312 say nothing about a negative margin. Neither "zero VAT" nor the global
  method is in the Code, so a negative margin is `.gap (.negativeMargin art)`.
-/

/-! ## 0. Calendar -/

structure Date where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

/-- Lexicographic sort key. -/
def Date.key (x : Date) : Nat := x.y * 10000 + x.m * 100 + x.d

def Date.lt (a b : Date) : Bool := decide (a.key < b.key)

def Date.le (a b : Date) : Bool := decide (a.key ≤ b.key)

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A calendar month: `idx` 0..11 is January..December. -/
structure Month where
  year : Nat
  idx : Fin 12
deriving DecidableEq, Repr

def Month.num (p : Month) : Nat := p.idx.val + 1

def Month.next (p : Month) : Month :=
  if h : p.idx.val + 1 < 12 then ⟨p.year, ⟨p.idx.val + 1, h⟩⟩ else ⟨p.year + 1, ⟨0, by decide⟩⟩

def Month.lastDay (p : Month) : Date := ⟨p.year, p.num, daysInMonth p.year p.num⟩

def Month.day (p : Month) (d : Nat) : Date := ⟨p.year, p.num, d⟩

/-- A calendar quarter: `idx` 0..3 is trimestrul I..IV. -/
structure Quarter where
  year : Nat
  idx : Fin 4
deriving DecidableEq, Repr

def Quarter.lastMonth (q : Quarter) : Month :=
  ⟨q.year, ⟨3 * q.idx.val + 2, by have := q.idx.isLt; omega⟩⟩

/-- The same calendar day `n` years later; `none` when that day does not exist (29 February). -/
def Date.plusYears (x : Date) (n : Nat) : Option Date :=
  if x.d ≤ daysInMonth (x.y + n) x.m then some ⟨x.y + n, x.m, x.d⟩ else none

/-! ## 1. Verdicts -/

/-- Questions the Code leaves to judgment. -/
inductive Question where
  /-- Art. 269(9): "in relatii stranse una cu alta din punct de vedere organizatoric, financiar si economic". -/
  | closeLinksOrgFinEcon
deriving DecidableEq, Repr

/-- What the Code does not answer. -/
inductive Gap where
  /-- The paragraph sends the rule to the methodological norms, which are not in the corpus. -/
  | delegatedToNorms (art para : Nat)
  /-- Art. 311(4) and Art. 312(1)(g) define the margin as a difference and say nothing of a negative one. -/
  | negativeMargin (art : Nat)
  /-- Art. 311(5) exempts "partea serviciului unic ... aferenta operatiunilor realizate in afara Uniunii
      Europene" and gives no allocation key. -/
  | mixedTripAllocationKey
  /-- The corpus holds standard rates from 2025-01-01 only. -/
  | standardRateBefore2025
  /-- The corpus holds the 11% reduced rate from 2025-08-01 only. -/
  | reducedRateBeforeAug2025
  /-- "in termen de cel mult trei ani de la data la care trebuia depusa declaratia initiala": the Code
      does not say where a three-year term from 29 February ends. -/
  | termFrom29February
  /-- Art. 313(6) lets the intermediary opt if the principal opted "prevazuta la alin. (4)"; Art. 313(7)
      then extends it to the principal "care si-a exercitat optiunea prevazuta la alin. (5)". -/
  | intermediaryOptionCrossRef
  /-- Art. 315^1(2) gives percentages from 2017 only. -/
  | farmerCompensationBefore2017
  /-- Art. 305(5^1) reaches events from 2017-01-01; earlier wording is not in the corpus. -/
  | capitalGoodsEventBefore2017
deriving DecidableEq, Repr

inductive Blocker where
  /-- The fact the condition of Art. `art` alin. `para` needs. -/
  | missing (art para : Nat)
  | gap (g : Gap)
deriving DecidableEq, Repr

inductive Verdict (α : Type) where
  | value (x : α)
  | ask (q : Question) (yes no : Verdict α)
  | blocked (why : Blocker)
deriving DecidableEq, Repr

def Verdict.bind {α β : Type} : Verdict α → (α → Verdict β) → Verdict β
  | .value x, k => k x
  | .ask q y n, k => .ask q (y.bind k) (n.bind k)
  | .blocked b, _ => .blocked b

/-- Every leaf that is a value satisfies `P`. -/
def Verdict.all {α : Type} (P : α → Prop) : Verdict α → Prop
  | .value x => P x
  | .ask _ y n => y.all P ∧ n.all P
  | .blocked _ => True

/-- Continue with a known fact, or block on the paragraph that needs it. -/
def need {α β : Type} (o : Option α) (art para : Nat) (k : α → Verdict β) : Verdict β :=
  match o with
  | some x => k x
  | none => .blocked (.missing art para)

theorem Verdict.all_bind {α β : Type} {P : β → Prop} (v : Verdict α) (k : α → Verdict β)
    (h : ∀ x, (k x).all P) : (v.bind k).all P := by
  induction v with
  | value x => exact h x
  | ask _ _ _ ihy ihn => exact ⟨ihy, ihn⟩
  | blocked _ => trivial

theorem all_need {α β : Type} {P : β → Prop} (o : Option α) (art para : Nat) (k : α → Verdict β)
    (h : ∀ x, (k x).all P) : (need o art para k).all P := by
  cases o with
  | none => trivial
  | some x => exact h x

/-! ## 2. Rates (Art. 291(1), Legea 141/2025) -/

/-- First day of the corpus rate window (`TitleVII_Gold`: `vatRateMinValidDay`). -/
def rateWindowStart : Date := ⟨2025, 1, 1⟩

/-- Legea 141/2025: 21% from 1 August 2025 (`TitleVII_Gold`: `vatTransitionDay`). -/
def law141Day : Date := ⟨2025, 8, 1⟩

/-- Art. 291(1): "Cota standard se aplica ... iar nivelul acesteia este 21%." Before 2025-08-01 the
    standard rate was 19%; before 2025-01-01 the corpus has no rate. -/
def standardRatePct (d : Date) : Verdict Nat :=
  if d.lt rateWindowStart then .blocked (.gap .standardRateBefore2025)
  else if d.lt law141Day then .value 19
  else .value 21

/-- The rate a margin-scheme supply carries (Art. 312 taxes "la cota" of the goods supplied). -/
inductive RateTrack where
  | standard
  /-- Art. 291(2): "Cota redusa de 11%". -/
  | reduced11
deriving DecidableEq, Repr

def ratePct (t : RateTrack) (d : Date) : Verdict Nat :=
  match t with
  | .standard => standardRatePct d
  | .reduced11 => if d.lt law141Day then .blocked (.gap .reducedRateBeforeAug2025) else .value 11

/-- VAT contained in a VAT-inclusive amount `g` at `r` percent: `g * r / (100 + r)`. -/
def vatWithin (g : Int) (r : Nat) : Rat := (g : Rat) * (r : Rat) / (100 + (r : Rat))

/-- The same amount net of VAT: `g * 100 / (100 + r)`. -/
def netOfVat (g : Int) (r : Nat) : Rat := (g : Rat) * 100 / (100 + (r : Rat))

private theorem hundred_add_ne_zero (r : Nat) : (100 + (r : Rat)) ≠ 0 := by
  have : (0 : Rat) ≤ (r : Rat) := Rat.natCast_nonneg
  grind

/-- Net plus VAT gives back the VAT-inclusive amount. -/
theorem netOfVat_add_vatWithin (g : Int) (r : Nat) : netOfVat g r + vatWithin g r = (g : Rat) := by
  have := hundred_add_ne_zero r
  unfold netOfVat vatWithin
  grind

/-- Art. 311(4) defines the base "exclusiv taxa" from a price "fara taxa", so the base `B` is the fixed
    point `B + B * r / 100 = g`; `netOfVat` is that fixed point. -/
theorem netOfVat_fixed_point (g : Int) (r : Nat) :
    netOfVat g r + netOfVat g r * (r : Rat) / 100 = (g : Rat) := by
  have := hundred_add_ne_zero r
  unfold netOfVat
  grind

theorem vatWithin_nonneg (g : Int) (r : Nat) (h : 0 ≤ g) : 0 ≤ vatWithin g r := by
  have hg : (0 : Rat) ≤ (g : Rat) := by exact_mod_cast h
  have hr : (0 : Rat) ≤ (r : Rat) := Rat.natCast_nonneg
  have hpos : (0 : Rat) < 100 + (r : Rat) := by grind
  have hinv : (0 : Rat) < (100 + (r : Rat))⁻¹ := Rat.inv_pos.mpr hpos
  unfold vatWithin
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg hg hr) (Rat.le_of_lt hinv)

/-! ## 3. Travel agents: Art. 311 -/

/-- Art. 311(5): where the supplies "in beneficiul direct al clientului" are made. -/
inductive TripLocation where
  | insideEU
  | outsideEU
  | both
deriving DecidableEq, Repr

structure TomsFacts where
  /-- Art. 311(2): "actioneaza in nume propriu in beneficiul direct al calatorului". -/
  actsInOwnNameForTraveller : Option Bool
  /-- Art. 311(2): "utilizeaza livrari de bunuri si prestari de servicii efectuate de alte persoane". -/
  usesSuppliesOfOthers : Option Bool
  /-- Art. 311(9): acts as intermediary and Art. 286(4)(e) governs the base. -/
  intermediaryUnder286_4e : Option Bool
  /-- Art. 311(3): established or fixed establishment in Romania, and supplies through it. -/
  suppliesThroughRomanianEstablishment : Option Bool
  /-- Art. 311(10): opted for the normal regime. -/
  optedNormalRegime : Option Bool
  /-- Art. 311(10)(a): "calatorul este o persoana fizica". -/
  travellerIsNaturalPerson : Option Bool
  /-- Art. 311(10)(b): components whose place of supply is outside Romania. -/
  hasComponentsPlacedOutsideRomania : Option Bool
  location : Option TripLocation
  /-- Art. 311(4): "suma totala care va fi platita de calator". -/
  totalPaidByTravellerBani : Option Int
  /-- Art. 311(4): "costurile agentiei de turism, inclusiv taxa", for supplies by other taxable persons. -/
  costsInclVatBani : Option Int
  /-- Art. 311(5), second sentence: the share of the margin attributable to supplies outside the EU, as
      `(numerator, denominator)`. The Code gives no key, so the caller supplies it. -/
  outsideEuShare : Option (Nat × Nat)
  serviceDate : Date
deriving DecidableEq, Repr

/-- The VAT on a margin taxed under a special regime. -/
structure MarginTax where
  /-- VAT-inclusive margin before any exemption. -/
  grossMargin : Int
  /-- Part of the margin that is exempt (Art. 311(5)); it carries no VAT. -/
  exemptPart : Rat
  /-- Taxable base, net of VAT (Art. 311(4), Art. 312(4)). -/
  taxableBase : Rat
  vat : Rat
  ratePct : Nat
deriving DecidableEq, Repr

inductive TomsResult where
  /-- Art. 311(2) or (9) does not apply: the normal rules govern. -/
  | outsideScheme
  /-- Art. 311(3) does not place the single service in Romania. -/
  | notPlacedInRomania
  /-- Art. 311(10)-(11): the agency opted and no exception makes the special regime mandatory. -/
  | normalRegime
  | special (t : MarginTax)
deriving DecidableEq, Repr

/-- Art. 311(10): "poate opta ... cu urmatoarele exceptii, pentru care este obligatorie taxarea in regim
    special: a) cand calatorul este o persoana fizica; b) ... componente pentru care locul operatiunii se
    considera ca fiind in afara Romaniei." -/
def tomsNormalOptionEffective (f : TomsFacts) : Verdict Bool :=
  need f.optedNormalRegime 311 10 fun opted =>
    if !opted then .value false
    else need f.travellerIsNaturalPerson 311 10 fun natural =>
      if natural then .value false
      else need f.hasComponentsPlacedOutsideRomania 311 10 fun outside => .value !outside

/-- Split a VAT-inclusive margin `g` into an exempt part (share `s` of `g`) and a taxable rest. -/
def splitMargin (g : Int) (r : Nat) (s : Rat) : MarginTax :=
  let exempt := (g : Rat) * s
  let taxable := (g : Rat) - exempt
  { grossMargin := g, exemptPart := exempt
    taxableBase := taxable * 100 / (100 + (r : Rat))
    vat := taxable * (r : Rat) / (100 + (r : Rat))
    ratePct := r }

/-- Art. 311(4)-(5): the margin of the single service and its VAT. -/
def tomsMarginTax (f : TomsFacts) : Verdict MarginTax :=
  need f.totalPaidByTravellerBani 311 4 fun paid =>
  need f.costsInclVatBani 311 4 fun costs =>
  let g := paid - costs
  if g < 0 then .blocked (.gap (.negativeMargin 311))
  else need f.location 311 5 fun loc =>
  (standardRatePct f.serviceDate).bind fun r =>
  match loc with
  | .insideEU => .value (splitMargin g r 0)
  | .outsideEU => .value (splitMargin g r 1)
  | .both =>
      match f.outsideEuShare with
      | none => .blocked (.gap .mixedTripAllocationKey)
      | some (num, den) =>
          if den = 0 ∨ den < num then .blocked (.missing 311 5)
          else .value (splitMargin g r ((num : Rat) / (den : Rat)))

/-- Art. 311: who is in the scheme, where the service is placed, and the VAT on the margin. -/
def evalToms (f : TomsFacts) : Verdict TomsResult :=
  need f.intermediaryUnder286_4e 311 9 fun interm =>
  if interm then .value .outsideScheme
  else need f.actsInOwnNameForTraveller 311 2 fun own =>
  need f.usesSuppliesOfOthers 311 2 fun others =>
  if !(own && others) then .value .outsideScheme
  else need f.suppliesThroughRomanianEstablishment 311 3 fun ro =>
  if !ro then .value .notPlacedInRomania
  else (tomsNormalOptionEffective f).bind fun normal =>
  if normal then .value .normalRegime
  else (tomsMarginTax f).bind fun t => .value (.special t)

/-- Art. 311(6): "agentia de turism nu are dreptul la deducerea sau rambursarea taxei facturate ... pentru
    livrarile de bunuri si prestarile de servicii in beneficiul direct al calatorului". -/
def tomsInputVatDeductible (r : TomsResult) : Bool :=
  match r with
  | .special _ => false
  | _ => true

/-- Art. 311(8): the agency may not show VAT separately on documents sent to the traveller. -/
def tomsVatShownOnInvoice (r : TomsResult) : Bool :=
  match r with
  | .special _ => false
  | _ => true

theorem splitMargin_parts (g : Int) (r : Nat) (s : Rat) :
    (splitMargin g r s).exemptPart + (splitMargin g r s).taxableBase + (splitMargin g r s).vat = (g : Rat) := by
  have := hundred_add_ne_zero r
  unfold splitMargin
  dsimp only
  grind

/-- Art. 311(10)(a): with a natural-person traveller the option is void and the special regime applies. -/
theorem toms_natural_person_forces_special (f : TomsFacts) (hopt : f.optedNormalRegime = some true)
    (hnat : f.travellerIsNaturalPerson = some true) :
    tomsNormalOptionEffective f = .value false := by
  simp [tomsNormalOptionEffective, need, hopt, hnat]

/-- Art. 311(5): when every supply is outside the EU the whole margin is exempt and no VAT is due. -/
theorem toms_outside_eu_exempt (g : Int) (r : Nat) :
    (splitMargin g r 1).vat = 0 ∧ (splitMargin g r 1).exemptPart = (g : Rat) := by
  unfold splitMargin
  dsimp only
  constructor <;> grind

/-- A negative margin is never turned into a value (no negative or "zero" VAT is invented). -/
theorem toms_negative_margin_blocks (f : TomsFacts) (paid costs : Int) (hp : f.totalPaidByTravellerBani = some paid)
    (hc : f.costsInclVatBani = some costs) (hneg : paid < costs) :
    tomsMarginTax f = .blocked (.gap (.negativeMargin 311)) := by
  have : paid - costs < 0 := by omega
  simp [tomsMarginTax, need, hp, hc, this]

/-! ## 4. Second-hand goods, works of art, collectors' items, antiques: Art. 312 -/

/-- Art. 312(1)(a)-(d). -/
inductive MarginGoods where
  | secondHand
  | workOfArt
  | collectorsItem
  | antique
deriving DecidableEq, Repr

/-- Art. 312(1)(c): "obiectele ... cu o vechime mai mare de 100 de ani". -/
def isAntiqueAge (ageYears : Nat) : Bool := decide (100 < ageYears)

/-- From whom, or how, the taxable dealer got the goods (Art. 312(2)-(3)). -/
inductive Acquisition where
  /-- Art. 312(2)(a): "o persoana neimpozabila". -/
  | fromNonTaxablePerson
  /-- Art. 312(2)(b): supply exempt "conform art. 292 alin. (2) lit. g)". -/
  | fromExemptUnder292_2g
  /-- Art. 312(2)(c): "o intreprindere mica, in masura in care achizitia ... se refera la bunuri de capital". -/
  | fromSmallEnterpriseCapitalGood
  /-- Art. 312(2)(d): a taxable dealer whose supply was taxed under the special regime. -/
  | fromDealerUnderMarginScheme
  /-- Art. 312(3)(a): imported by the dealer. -/
  | importedByDealer (importBaseBani importVatBani : Int)
  /-- Art. 312(3)(b): from the author or the author's successors. -/
  | artFromAuthor
  /-- Art. 312(3)(c): from a taxable person other than a taxable dealer. -/
  | artFromOtherTaxablePerson
  /-- Any purchase not listed in Art. 312(2)-(3). -/
  | other
deriving DecidableEq, Repr

inductive MarginEligibility where
  /-- Art. 312(2): "va aplica regimul special", subject to the Art. 312(7) option. -/
  | mandatory
  /-- Art. 312(3): "poate opta". -/
  | optional
  | ineligible
deriving DecidableEq, Repr

def Acquisition.eligibility (g : MarginGoods) : Acquisition → MarginEligibility
  | .fromNonTaxablePerson | .fromExemptUnder292_2g | .fromSmallEnterpriseCapitalGood
  | .fromDealerUnderMarginScheme => .mandatory
  | .importedByDealer _ _ => if g = .secondHand then .ineligible else .optional
  | .artFromAuthor | .artFromOtherTaxablePerson => if g = .workOfArt then .optional else .ineligible
  | .other => .ineligible

structure MarginFacts where
  goods : MarginGoods
  acquisition : Acquisition
  /-- Art. 312(1)(e): buys or imports such goods "in scopul revanzarii". -/
  isTaxableDealer : Option Bool
  /-- Art. 312(2): the Art. 312(2) goods were bought "din interiorul Uniunii Europene". -/
  boughtInsideEU : Option Bool
  /-- Art. 312(11)(a): the seller had an exemption under Art. 293(1)(a),(e)-(h) or 294(1)(h)-(n), or a refund. -/
  priorExemptionOrRefund : Option Bool
  /-- Art. 312(11)(b): exempt intra-Community supply of new means of transport (Art. 294(2)(b)). -/
  isExemptIcsOfNewMeansOfTransport : Option Bool
  /-- Art. 312(7): the dealer applies the normal regime to an eligible supply. -/
  optedNormal : Option Bool
  /-- Art. 312(3): the dealer opted for the special regime. -/
  optedSpecial : Option Bool
  /-- Art. 312(1)(g) pct. 1: everything obtained from the buyer or a third party, less price reductions. -/
  salePriceBani : Option Int
  /-- Art. 312(1)(g) pct. 2: everything the supplier obtained from the dealer. -/
  purchasePriceBani : Option Int
  rate : RateTrack
  supplyDate : Date
deriving DecidableEq, Repr

inductive MarginRegime where
  | marginScheme
  | normalRegime
deriving DecidableEq, Repr

/-- Art. 312(2),(3),(7),(11): which regime governs the supply. -/
def evalMarginRegime (f : MarginFacts) : Verdict MarginRegime :=
  need f.isTaxableDealer 312 1 fun dealer =>
  if !dealer then .value .normalRegime
  else need f.isExemptIcsOfNewMeansOfTransport 312 11 fun ics =>
  if ics then .value .normalRegime
  else need f.priorExemptionOrRefund 312 11 fun prior =>
  if prior then .value .normalRegime
  else match f.acquisition.eligibility f.goods with
    | .ineligible => .value .normalRegime
    | .mandatory =>
        need f.boughtInsideEU 312 2 fun eu =>
        if !eu then .value .normalRegime
        else need f.optedNormal 312 7 fun n => .value (if n then .normalRegime else .marginScheme)
    | .optional =>
        need f.optedSpecial 312 3 fun s =>
        if !s then .value .normalRegime
        else need f.optedNormal 312 7 fun n => .value (if n then .normalRegime else .marginScheme)

/-- Art. 312(4): purchase price for the margin; for goods the dealer imported, "baza de impozitare la import
    ... plus taxa datorata sau achitata la import". -/
def marginPurchasePrice (f : MarginFacts) : Option Int :=
  match f.acquisition with
  | .importedByDealer base vat => some (base + vat)
  | _ => f.purchasePriceBani

/-- Art. 312(1)(g), (4): "baza de impozitare este marja profitului ... exclusiv valoarea taxei aferente". -/
def marginSchemeTax (f : MarginFacts) : Verdict MarginTax :=
  need f.salePriceBani 312 1 fun sale =>
  need (marginPurchasePrice f) 312 4 fun purchase =>
  let g := sale - purchase
  if g < 0 then .blocked (.gap (.negativeMargin 312))
  else (ratePct f.rate f.supplyDate).bind fun r => .value (splitMargin g r 0)

/-- Art. 312(6): the dealer does not deduct VAT on goods it supplies under the special regime. -/
def dealerDeductsInputVat (regime : MarginRegime) : Bool := regime == .normalRegime

/-- Art. 312(10): the buyer does not deduct VAT on goods supplied under the special regime. -/
def buyerDeductsVat (regime : MarginRegime) : Bool := regime == .normalRegime

/-- Art. 312(8): a dealer who could opt under Art. 312(3) and applies the normal regime deducts VAT on
    "a) importul de opere de arta, obiecte de colectie sau antichitati; b) opere de arta achizitionate de la
    autorii acestora". Art. 312(3)(c) acquisitions are not listed. -/
def normalRegimeOptionalDeduction (a : Acquisition) : Bool :=
  match a with
  | .importedByDealer _ _ | .artFromAuthor => true
  | _ => false

theorem margin_scheme_never_deductible :
    dealerDeductsInputVat .marginScheme = false ∧ buyerDeductsVat .marginScheme = false := by decide +kernel

/-- Art. 312(3)(a) covers art, collectors' items and antiques only: imported second-hand goods never
    reach the margin scheme. -/
theorem imported_second_hand_normal (f : MarginFacts) (b v : Int) (hg : f.goods = .secondHand)
    (ha : f.acquisition = .importedByDealer b v) (hd : f.isTaxableDealer = some true)
    (hi : f.isExemptIcsOfNewMeansOfTransport = some false) (hp : f.priorExemptionOrRefund = some false) :
    evalMarginRegime f = .value .normalRegime := by
  simp [evalMarginRegime, need, hd, hi, hp, ha, hg, Acquisition.eligibility]

theorem splitMargin_zero_vat (g : Int) (r : Nat) : (splitMargin g r 0).vat = vatWithin g r := by
  unfold splitMargin vatWithin
  dsimp only
  grind

/-- A margin-scheme value never carries negative VAT. -/
theorem marginSchemeTax_vat_nonneg (f : MarginFacts) :
    (marginSchemeTax f).all (fun t => 0 ≤ t.vat) := by
  unfold marginSchemeTax
  apply all_need; intro s
  apply all_need; intro p
  dsimp only
  split
  · trivial
  · apply Verdict.all_bind; intro r
    show 0 ≤ (splitMargin (s - p) r 0).vat
    rw [splitMargin_zero_vat]
    exact vatWithin_nonneg _ _ (by omega)

/-! ## 5. Investment gold: Art. 313 and Art. 331(2)(h) -/

/-- Art. 313(1). Weights in milligrams, purity and fineness per mille. -/
inductive GoldItem where
  /-- Art. 313(1)(a): bars or wafers "acceptate/cotate pe pietele de metale pretioase". -/
  | barOrWafer (purityPerMille weightMg : Nat) (acceptedOnBullionMarkets : Bool)
  /-- Art. 313(1)(b). -/
  | coin (finenessPerMille mintYear : Nat) (legalTenderInOrigin : Bool) (priceBani goldValueBani : Nat)
  | otherGold
deriving DecidableEq, Repr

/-- Art. 313(1): "a) ... avand puritatea minima de 995 la mie ... cu exceptia lingourilor sau plachetelor cu
    greutatea de cel mult 1 g; b) monedele ... 1. au titlul mai mare sau egal cu 900 la mie; 2. sunt
    reconfectionate dupa anul 1800; 3. sunt sau au constituit moneda legala de schimb ...; 4. sunt vandute ...
    la un pret care nu depaseste valoarea de piata libera a aurului continut ... cu mai mult de 80%." -/
def GoldItem.isInvestmentGold : GoldItem → Bool
  | .barOrWafer purity mg accepted => decide (995 ≤ purity) && decide (1000 < mg) && accepted
  | .coin fine year tender price value =>
      decide (900 ≤ fine) && decide (1800 < year) && tender && decide (10 * price ≤ 18 * value)
  | .otherGold => false

def GoldItem.isBarOrWafer : GoldItem → Bool
  | .barOrWafer _ _ _ => true
  | _ => false

/-- Who supplies (Art. 313(4)-(5)). -/
inductive GoldSupplier where
  /-- Art. 313(4): "produce aurul de investitii sau transforma orice aur in aur de investitii". -/
  | producerOrTransformer
  /-- Art. 313(5): "livreaza in mod curent aur in scopuri industriale". -/
  | industrialGoldTrader
  | other
deriving DecidableEq, Repr

/-- Art. 313(4)-(5): the option exists only for supplies "catre alta persoana impozabila"; under (5) only
    for gold "prevazut la alin. (1) lit. a)". -/
def goldOptionAvailable (s : GoldSupplier) (item : GoldItem) (buyerTaxable : Bool) : Bool :=
  buyerTaxable &&
  match s with
  | .producerOrTransformer => true
  | .industrialGoldTrader => item.isBarOrWafer
  | .other => false

structure GoldFacts where
  item : GoldItem
  supplier : GoldSupplier
  buyerIsTaxablePerson : Option Bool
  /-- Art. 313(7): the day the option notice was registered or posted; `some none` = never notified. -/
  optionNoticeDay : Option (Option Date)
  /-- Art. 331(1): "atat furnizorul, cat si beneficiarul sa fie inregistrati in scopuri de TVA conform art. 316". -/
  bothRegisteredArt316 : Option Bool
  supplyDate : Date
deriving DecidableEq, Repr

inductive GoldTreatment where
  | notInvestmentGold
  /-- Art. 313(3)(a): exempt; the deduction rights are those of Art. 313(8)-(9). -/
  | exempt
  /-- Taxed by option; `reverseCharge` per Art. 331(2)(h) and (1). -/
  | taxedByOption (reverseCharge : Bool)
deriving DecidableEq, Repr

/-- Art. 313(3)-(7) and Art. 331(2)(h): "livrarile de aur de investitii efectuate de persoane impozabile care
    si-au exercitat optiunea de taxare ... catre cumparatori persoane impozabile". -/
def evalGoldSupply (f : GoldFacts) : Verdict GoldTreatment :=
  if !f.item.isInvestmentGold then .value .notInvestmentGold
  else need f.buyerIsTaxablePerson 313 4 fun buyerTaxable =>
  if !goldOptionAvailable f.supplier f.item buyerTaxable then .value .exempt
  else need f.optionNoticeDay 313 7 fun notice =>
  match notice with
  | none => .value .exempt
  | some day =>
      if f.supplyDate.lt day then .value .exempt
      else need f.bothRegisteredArt316 331 1 fun both => .value (.taxedByOption both)

/-- Art. 313(6)-(7): which option of the principal lets the intermediary opt. -/
inductive PrincipalOption where
  | underAlin4
  | underAlin5
  | none
deriving DecidableEq, Repr

/-- Art. 313(6): "poate opta pentru taxare, daca mandantul si-a exercitat optiunea prevazuta la alin. (4)".
    A principal who opted under alin. (5) meets Art. 313(7) but not Art. 313(6). -/
def intermediaryMayOpt (p : PrincipalOption) : Verdict Bool :=
  match p with
  | .underAlin4 => .value true
  | .underAlin5 => .blocked (.gap .intermediaryOptionCrossRef)
  | .none => .value false

/-- Art. 313(10): records kept "minimum 5 ani de la sfarsitul anului in care operatiunile au fost efectuate";
    the last calendar year they must still be kept. -/
def goldRecordsKeptThroughYear (operationYear : Nat) : Nat := operationYear + 5

/-- Art. 313(1)(a): a 1 g bar is excluded; anything heavier at 995 qualifies. -/
theorem gold_bar_one_gram_boundary :
    (GoldItem.barOrWafer 995 1000 true).isInvestmentGold = false ∧
    (GoldItem.barOrWafer 995 1001 true).isInvestmentGold = true ∧
    (GoldItem.barOrWafer 994 5000 true).isInvestmentGold = false := by decide +kernel

/-- Art. 313(1)(b): 900 per mille, minted after 1800, premium of at most 80%. -/
theorem gold_coin_boundaries :
    (GoldItem.coin 900 1801 true 180 100).isInvestmentGold = true ∧
    (GoldItem.coin 900 1800 true 180 100).isInvestmentGold = false ∧
    (GoldItem.coin 900 1801 true 181 100).isInvestmentGold = false ∧
    (GoldItem.coin 899 1900 true 100 100).isInvestmentGold = false := by decide +kernel

/-- Art. 313(7): the option "se aplica tuturor livrarilor de aur de investitii efectuate de la data respectiva"
    and "persoanele impozabile nu pot reveni la regimul special": every supply on or after the notice day is
    taxed. -/
theorem gold_option_applies_from_notice (f : GoldFacts) (n : Date) (both : Bool)
    (hgold : f.item.isInvestmentGold = true) (hbuyer : f.buyerIsTaxablePerson = some true)
    (hopt : goldOptionAvailable f.supplier f.item true = true)
    (hnotice : f.optionNoticeDay = some (some n)) (hafter : n.key ≤ f.supplyDate.key)
    (hreg : f.bothRegisteredArt316 = some both) :
    evalGoldSupply f = .value (.taxedByOption both) := by
  have hnot : f.supplyDate.lt n = false := by simp [Date.lt]; omega
  simp [evalGoldSupply, need, hgold, hbuyer, hopt, hnotice, hnot, hreg]

/-! ## 6. One-stop shops, import scheme, deemed suppliers: Arts. 270(15)-(16), 278^1, 314-315^3 -/

/-- Art. 278^1(1)(c): "10.000 euro"; in euro-cents. -/
def ossThresholdEurCents : Nat := 1000000

/-- Art. 278^1(5): "Pentru Romania, valoarea echivalenta in moneda nationala este de 46.337 lei." -/
def ossThresholdRonBani : Nat := 4633700

inductive DistanceSalePlace where
  /-- Art. 278^1(1): Art. 275(2) and 278(5)(h) do not apply; the supplier's state taxes. -/
  | supplierState
  /-- Art. 275(2) / 278(5)(h): taxed where the goods arrive or the customer is. -/
  | consumptionState
deriving DecidableEq, Repr

structure OssThresholdFacts where
  /-- Art. 278^1(1)(a): established, or resident, in a single member state. -/
  inSingleMemberState : Option Bool
  /-- Art. 278^1(1)(c): prior calendar year total, net of VAT, euro-cents. -/
  priorYearEurCents : Option Nat
  /-- Art. 278^1(1)(c),(2): current-year total including this supply, net of VAT, euro-cents. -/
  currentYearInclThisEurCents : Option Nat
  /-- Art. 278^1(3): opted for taxation in the consumption state (binds two calendar years). -/
  optedConsumptionState : Option Bool
deriving DecidableEq, Repr

/-- Art. 278^1(1)-(3). The threshold is crossed "de la momentul depasirii pragului": a supply that brings
    the year's total over EUR 10,000 is already taxed in the consumption state. -/
def evalDistanceSalePlace (f : OssThresholdFacts) : Verdict DistanceSalePlace :=
  need f.inSingleMemberState 278 1 fun single =>
  if !single then .value .consumptionState
  else need f.priorYearEurCents 278 1 fun prior =>
  if ossThresholdEurCents < prior then .value .consumptionState
  else need f.currentYearInclThisEurCents 278 2 fun cur =>
  if ossThresholdEurCents < cur then .value .consumptionState
  else need f.optedConsumptionState 278 3 fun opted =>
  .value (if opted then .consumptionState else .supplierState)

/-- Art. 278^1(3): "Optiunea se aplica pentru cel putin doi ani calendaristici." -/
def ossOptionBindsThroughYear (optionYear : Nat) : Nat := optionYear + 1

/-- Art. 315^2(1) and Art. 315^3(1): goods "cu exceptia produselor care fac obiectul accizelor, in loturi cu
    o valoare intrinseca de maximum 150 euro". -/
def iossCeilingEurCents : Nat := 15000

def isLowValueConsignment (intrinsicEurCents : Nat) (exciseGoods : Bool) : Bool :=
  !exciseGoods && decide (intrinsicEurCents ≤ iossCeilingEurCents)

/-- Art. 270(15)-(16): the interface "se considera ca ... a primit si a livrat ea insasi bunurile". -/
inductive InterfaceSupply where
  /-- Art. 270(15): distance sales of goods imported, consignment intrinsic value in euro-cents. -/
  | importedDistanceSale (intrinsicEurCents : Nat)
  /-- Art. 270(16): supply inside the EU by a seller not established in the EU. -/
  | intraEuSupply (sellerEstablishedInEU customerTaxable : Bool)
deriving DecidableEq, Repr

/-- Art. 270(15) states no excise exclusion, unlike Art. 315^2(1). -/
def interfaceIsDeemedSupplier : InterfaceSupply → Bool
  | .importedDistanceSale v => decide (v ≤ iossCeilingEurCents)
  | .intraEuSupply sellerEU customerTaxable => !sellerEU && !customerTaxable

/-- Art. 314(1)(a)-(2): non-Union scheme, services to non-taxable persons in the EU. -/
def nonUnionSchemeAvailable (seatInEU fixedEstablishmentInEU servicesToNonTaxableInEU : Bool) : Bool :=
  !seatInEU && !fixedEstablishmentInEU && servicesToNonTaxableInEU

/-- Art. 315(2)(a)-(c): the operations the Union scheme covers. -/
inductive UnionSchemeOperation where
  | intraCommunityDistanceSale
  /-- Art. 315(2)(b): interface supplies under Art. 270(16) beginning and ending in one member state. -/
  | interfaceDomesticSupply (sameMemberState : Bool)
  /-- Art. 315(2)(c): services to a non-taxable person where the supplier is not established in that state. -/
  | serviceToNonTaxable (establishedInConsumptionState : Bool)
deriving DecidableEq, Repr

def unionSchemeCovers : UnionSchemeOperation → Bool
  | .intraCommunityDistanceSale => true
  | .interfaceDomesticSupply same => same
  | .serviceToNonTaxable est => !est

/-- Art. 315(1)(b): the member state of registration binds "in anul calendaristic in cauza si in urmatorii
    2 ani calendaristici". -/
def unionRegistrationBindsThroughYear (choiceYear : Nat) : Nat := choiceYear + 2

/-- Art. 314(7),(7^1) and (11); Art. 315(6),(6^1) and (13): quarterly return and payment are due "pana la
    sfarsitul urmatoarei luni dupa incheierea fiecarui trimestru calendaristic", which is "ultima zi
    calendaristica a respectivei luni, chiar daca aceasta este o zi nelucratoare". -/
def ossDueDate (q : Quarter) : Date := q.lastMonth.next.lastDay

/-- Art. 315^2(18),(18^1) and (23): monthly return and payment, due the last calendar day of the next month. -/
def iossDueDate (p : Month) : Date := p.next.lastDay

/-- Art. 315^3(6): "cel tarziu in a saisprezecea zi a lunii urmatoare lunii calendaristice de raportare". -/
def importSchemeDueDate (p : Month) : Date := p.next.day 16

/-- Art. 314(9), Art. 315(11), Art. 315^2(21): corrections go into a later return "in termen de cel mult
    trei ani de la data la care trebuia depusa declaratia initiala". -/
def correctionInTime (originalDue correctionDay : Date) : Verdict Bool :=
  match originalDue.plusYears 3 with
  | none => .blocked (.gap .termFrom29February)
  | some limit => .value (correctionDay.le limit)

/-- Art. 314(13), 315(15), 315^2(26), 315^3(7): records kept "10 ani de la incheierea anului". -/
def ossRecordsKeptThroughYear (operationYear : Nat) : Nat := operationYear + 10

/-- Art. 315^2(4): "nicio persoana impozabila nu poate numi mai multi intermediari in acelasi timp." -/
def intermediaryAppointmentValid (intermediariesAtOnce : Nat) : Bool := decide (intermediariesAtOnce ≤ 1)

/-- Art. 315^2(16)(a): an intermediary is removed after "doua trimestre calendaristice consecutive" without
    acting for anyone. The list says, oldest quarter first, whether the intermediary acted in that quarter. -/
def intermediaryRemovedForInactivity : List Bool → Bool
  | false :: false :: _ => true
  | _ :: rest => intermediaryRemovedForInactivity rest
  | [] => false

structure ImportSchemeFacts where
  intrinsicEurCents : Nat
  exciseGoods : Bool
  /-- Art. 315^3(1): "nu se utilizeaza regimul special prevazut la art. 315^2". -/
  iossUsed : Option Bool
  /-- Art. 315^3(1): "expedierea sau transportul se incheie in Romania". -/
  transportEndsInRomania : Option Bool
  /-- Art. 315^3(1): "pe baza autorizatiei ... si sub rezerva constituirii unei garantii". -/
  authorisedWithGuarantee : Option Bool
deriving DecidableEq, Repr

/-- Art. 315^3(1): whether the person presenting the goods may use the special import mechanism. -/
def importSchemeAvailable (f : ImportSchemeFacts) : Verdict Bool :=
  if !isLowValueConsignment f.intrinsicEurCents f.exciseGoods then .value false
  else need f.iossUsed 31503 1 fun ioss =>
  if ioss then .value false
  else need f.transportEndsInRomania 31503 1 fun ends =>
  if !ends then .value false
  else need f.authorisedWithGuarantee 31503 1 fun auth => .value auth

/-- Art. 315^3(4): "Prin exceptie de la art. 291 alin. (2) si (3) ... este aplicabila cota standard". -/
def importSchemeRatePct (importDay : Date) : Verdict Nat := standardRatePct importDay

/-- Art. 315^2(5): under IOSS the tax becomes chargeable when the payment is accepted. -/
def iossChargeableDay (paymentAcceptedDay : Date) : Date := paymentAcceptedDay

theorem ioss_ceiling_boundary :
    isLowValueConsignment 15000 false = true ∧ isLowValueConsignment 15001 false = false ∧
    isLowValueConsignment 100 true = false := by decide +kernel

theorem oss_due_dates :
    ossDueDate ⟨2026, 0⟩ = ⟨2026, 4, 30⟩ ∧ ossDueDate ⟨2026, 3⟩ = ⟨2027, 1, 31⟩ ∧
    iossDueDate ⟨2028, 0⟩ = ⟨2028, 2, 29⟩ ∧ iossDueDate ⟨2026, 11⟩ = ⟨2027, 1, 31⟩ ∧
    importSchemeDueDate ⟨2026, 11⟩ = ⟨2027, 1, 16⟩ := by decide +kernel

/-- The January-2028 IOSS return is due 2028-02-29 (alin. (18^1)); three years on there is no 29 February. -/
theorem ioss_correction_from_leap_day_blocks :
    correctionInTime (iossDueDate ⟨2028, 0⟩) ⟨2031, 2, 28⟩ = .blocked (.gap .termFrom29February) := by decide +kernel

theorem oss_correction_window :
    correctionInTime ⟨2026, 4, 30⟩ ⟨2029, 4, 30⟩ = .value true ∧
    correctionInTime ⟨2026, 4, 30⟩ ⟨2029, 5, 1⟩ = .value false := by decide +kernel

theorem oss_threshold_crossing_supply :
    evalDistanceSalePlace ⟨some true, some 900000, some 1000000, some false⟩ = .value .supplierState ∧
    evalDistanceSalePlace ⟨some true, some 900000, some 1000001, none⟩ = .value .consumptionState ∧
    evalDistanceSalePlace ⟨some true, some 1000001, none, none⟩ = .value .consumptionState := by decide +kernel

/-- Two idle quarters in a row remove the intermediary; idle quarters apart do not. -/
theorem intermediary_inactivity :
    intermediaryRemovedForInactivity [true, false, false] = true ∧
    intermediaryRemovedForInactivity [false, true, false, true] = false := by decide +kernel

/-! ## 7. Farmers: Art. 315^1 -/

/-- Art. 315^1(2): "1% pentru anul 2017, 4% pentru anul 2018 si 8% incepand cu anul 2019". -/
def farmerCompensationPct (year : Nat) : Verdict Nat :=
  if year < 2017 then .blocked (.gap .farmerCompensationBefore2017)
  else if year = 2017 then .value 1
  else if year = 2018 then .value 4
  else .value 8

/-- Art. 315^1(1)(h): the percentage applied to the price "exclusiv taxa". -/
def farmerCompensation (year : Nat) (priceExclVatBani : Int) : Verdict Rat :=
  (farmerCompensationPct year).bind fun p => .value ((priceExclVatBani : Rat) * (p : Rat) / 100)

/-- Art. 315^1(9): intra-Community acquisitions are not taxable while neither the current nor the prior
    year's total exceeds "plafonul de 10.000 euro". -/
def farmerIcaTaxable (optedGeneral : Bool) (priorYearEurCents currentYearEurCents : Nat) : Bool :=
  optedGeneral || decide (1000000 < priorYearEurCents) || decide (1000000 < currentYearEurCents)

/-- Art. 315^1(15): after opting out, no return to the scheme "pentru o perioada de cel putin 2 ani de la
    data inregistrarii in scopuri de TVA". -/
def farmerMayRejoin (registrationDay requestDay : Date) : Verdict Bool :=
  match registrationDay.plusYears 2 with
  | none => .blocked (.gap .termFrom29February)
  | some d => .value (d.le requestDay)

theorem farmer_compensation_values :
    farmerCompensation 2026 1000000 = .value 80000 ∧ farmerCompensation 2018 100 = .value 4 ∧
    farmerCompensation 2016 100 = .blocked (.gap .farmerCompensationBefore2017) := by decide +kernel

/-! ## 8. Fiscal group (Art. 269(9)) and capital goods (Art. 305) -/

structure FiscalGroupFacts where
  /-- Art. 269(9): "persoane impozabile stabilite in Romania"; one entry per member. -/
  membersEstablishedInRomania : List (Option Bool)
  /-- Art. 269(9): "independente fiind din punct de vedere juridic". -/
  legallyIndependent : Option Bool
deriving DecidableEq, Repr

/-- Art. 269(9). A member not established in Romania rules the group out whatever else is unknown; a
    group that passes every condition the Code states still depends on the norms. -/
def evalFiscalGroup (f : FiscalGroupFacts) : Verdict Bool :=
  if f.membersEstablishedInRomania.length < 2 then .value false
  else if f.membersEstablishedInRomania.contains (some false) then .value false
  else if f.membersEstablishedInRomania.contains none then .blocked (.missing 269 9)
  else need f.legallyIndependent 269 9 fun indep =>
  if !indep then .value false
  else .ask .closeLinksOrgFinEcon (.blocked (.gap (.delegatedToNorms 269 9))) (.value false)

/-- The group effects the brief lists. -/
inductive FiscalGroupEffect where
  | minimumTwoYearPeriod
  | intraGroupSuppliesDisregarded
  | jointAndSeveralLiability
deriving DecidableEq, Repr

/-- None of them is in the Code. -/
def fiscalGroupEffect (_ : FiscalGroupEffect) : Verdict Bool := .blocked (.gap (.delegatedToNorms 269 9))

theorem fiscal_group_foreign_member_short_circuits (indep : Option Bool) :
    evalFiscalGroup ⟨[some true, some false, none], indep⟩ = .value false := by
  simp [evalFiscalGroup]

/-- Art. 305(2). -/
inductive CapitalGood where
  /-- Art. 305(2)(a): "pe o perioada de 5 ani". -/
  | movable
  /-- Art. 305(2)(b): "pe o perioada de 20 de ani, pentru constructia sau achizitia unui bun imobil". -/
  | immovable
  /-- Art. 305(1)(a), (2)(b): a transformation counts if it is "de cel putin 20% din valoarea ... dupa
      transformare". -/
  | transformation (valueBani valueAfterBani : Nat)
deriving DecidableEq, Repr

/-- Adjustment period in years; `none` if a transformation is below 20%, so not a capital good. -/
def CapitalGood.periodYears : CapitalGood → Option Nat
  | .movable => some 5
  | .immovable => some 20
  | .transformation v after => if 0 < after && after ≤ 5 * v then some 20 else none

/-- Years left in the period, counting the event year ("incluzand anul in care apare ..."). -/
def yearsRemaining (startYear periodYears eventYear : Nat) : Nat :=
  if eventYear < startYear then 0 else periodYears - (eventYear - startYear)

/-- Art. 305(4)(d) exceptions. -/
inductive CessationCause where
  /-- pct. 1: supplied, or self-supplied, with deductible tax. -/
  | taxableSupply
  /-- pct. 2: "pierdut, distrus sau furat", duly shown. -/
  | lostDestroyedOrStolen
  /-- pct. 3: Art. 270(8). -/
  | art270_8
  /-- pct. 4: "casarii unui bun de capital". -/
  | scrapped
  | other
deriving DecidableEq, Repr

inductive AdjustmentEvent where
  /-- Art. 305(4)(a), (5)(a): use for non-economic purposes or for operations without (full) deduction. -/
  | useTowardNonDeductible
  /-- Art. 305(4)(c), (5)(c): a good with limited deduction is used for deductible operations. -/
  | useTowardDeductible
  /-- Art. 305(5)(a), by way of exception: to the Art. 310 small-enterprise regime, or an exempt supply under
      Art. 292. -/
  | toSmallEnterpriseOrExemptSupply
  /-- Art. 305(5)(c), by way of exception: from the Art. 310 regime to the normal regime. -/
  | toNormalRegime
  /-- Art. 305(4)(c), (5)(c): a taxed supply of the good, with the output VAT collected on it. -/
  | taxedSupply (outputVatBani : Option Int)
  /-- Art. 305(4)(b), (5)(b): change in the elements of the pro-rata. -/
  | proRataChange
  /-- Art. 305(4)(d), (5)(d). -/
  | cessation (cause : CessationCause)
deriving DecidableEq, Repr

structure CapitalGoodFacts where
  good : CapitalGood
  /-- Art. 305(3): the year the period starts on 1 January of. -/
  startYear : Nat
  /-- Art. 305(5)(a),(d): "taxa dedusa initial". -/
  deductedBani : Int
  /-- Art. 305(5)(c): "taxa nededusa initial". -/
  notDeductedBani : Int
  event : AdjustmentEvent
  eventDate : Date
deriving DecidableEq, Repr

/-- Art. 305(5). The result is signed: negative is repaid to the state, positive is extra deduction. A
    transformation below 20% is not a capital good, so Art. 305 adjusts nothing. Every event is gated at
    2017-01-01, the start of the Art. 305(5^1) wording the corpus holds. -/
def evalCapitalGoodAdjustment (f : CapitalGoodFacts) : Verdict Rat :=
  match f.good.periodYears with
  | none => .value 0
  | some n =>
  if f.eventDate.lt ⟨2017, 1, 1⟩ then .blocked (.gap .capitalGoodsEventBefore2017)
  else
  let rem : Rat := (yearsRemaining f.startYear n f.eventDate.y : Nat)
  let open_ : Bool := 0 < yearsRemaining f.startYear n f.eventDate.y
  let ded : Rat := (f.deductedBani : Rat) / (n : Rat)
  let notDed : Rat := (f.notDeductedBani : Rat) / (n : Rat)
  match f.event with
  | .useTowardNonDeductible => .value (if open_ then -ded else 0)
  | .useTowardDeductible => .value (if open_ then notDed else 0)
  | .toSmallEnterpriseOrExemptSupply => .value (-(rem * ded))
  | .toNormalRegime => .value (rem * notDed)
  | .taxedSupply out =>
      need out 305 4 fun cap =>
      let raw := rem * notDed
      .value (if (cap : Rat) < raw then (cap : Rat) else raw)
  | .proRataChange => .blocked (.gap (.delegatedToNorms 305 6))
  | .cessation c =>
      match c with
      | .other => .value (-(rem * ded))
      | _ => .value 0

theorem yearsRemaining_le (s n e : Nat) : yearsRemaining s n e ≤ n := by
  unfold yearsRemaining; split <;> omega

theorem yearsRemaining_after_period (s n e : Nat) (h : s + n ≤ e) : yearsRemaining s n e = 0 := by
  unfold yearsRemaining; split <;> omega

/-- Over a whole period the annual fifths (or twentieths) add back to the tax deducted. -/
theorem annual_shares_sum (n : Nat) (hn : 0 < n) (x : Int) : (n : Rat) * ((x : Rat) / (n : Rat)) = x := by
  have : (n : Rat) ≠ 0 := by
    have : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
    grind
  grind

/-- Art. 305(4)(c), second sentence: "valoarea suplimentara a taxei de dedus se limiteaza la valoarea taxei
    colectate pentru livrarea bunului respectiv." -/
theorem taxed_supply_capped (f : CapitalGoodFacts) (out : Int) (hev : f.event = .taxedSupply (some out))
    (hout : 0 ≤ out) : (evalCapitalGoodAdjustment f).all (fun x => x ≤ (out : Rat)) := by
  have hq : (0 : Rat) ≤ (out : Rat) := by exact_mod_cast hout
  unfold evalCapitalGoodAdjustment
  split
  · exact hq
  · split
    · trivial
    · rw [hev]
      simp only [need, Verdict.all]
      split <;> grind

/-- A movable good bought in 2023 with 1,000 lei deducted, put to exempt use in 2026: 200 lei repaid that year;
    moved to the small-enterprise regime in 2026 instead: 2026 and 2027 at once, 400 lei. -/
theorem capital_good_examples :
    evalCapitalGoodAdjustment ⟨.movable, 2023, 100000, 0, .useTowardNonDeductible, ⟨2026, 3, 1⟩⟩ = .value (-20000) ∧
    evalCapitalGoodAdjustment ⟨.movable, 2023, 100000, 0, .toSmallEnterpriseOrExemptSupply, ⟨2026, 3, 1⟩⟩ =
      .value (-40000) ∧
    evalCapitalGoodAdjustment ⟨.movable, 2023, 100000, 0, .useTowardNonDeductible, ⟨2028, 3, 1⟩⟩ = .value 0 ∧
    evalCapitalGoodAdjustment ⟨.immovable, 2020, 0, 2000000, .taxedSupply (some 500000), ⟨2026, 6, 1⟩⟩ =
      .value 500000 ∧
    evalCapitalGoodAdjustment ⟨.transformation 19 100, 2024, 100000, 0, .cessation .other, ⟨2026, 1, 1⟩⟩ =
      .value 0 ∧
    evalCapitalGoodAdjustment ⟨.movable, 2023, 100000, 0, .cessation .scrapped, ⟨2026, 1, 1⟩⟩ = .value 0 := by
  decide +kernel

/-! ## 9. Concrete cases -/

/-- A package sold in Romania to a company for 1,210 lei; the agency paid 605 lei to hotels and carriers. -/
def tomsCase : TomsFacts :=
  { actsInOwnNameForTraveller := some true, usesSuppliesOfOthers := some true
    intermediaryUnder286_4e := some false, suppliesThroughRomanianEstablishment := some true
    optedNormalRegime := some false, travellerIsNaturalPerson := some false
    hasComponentsPlacedOutsideRomania := some false, location := some .insideEU
    totalPaidByTravellerBani := some 121000, costsInclVatBani := some 60500
    outsideEuShare := none, serviceDate := ⟨2026, 3, 1⟩ }

/-- Margin 605 lei: 105 lei VAT at 21% on a 500 lei base; at 19% (June 2025) 119 lei holds 19 lei. -/
theorem toms_cases :
    evalToms tomsCase = .value (.special ⟨60500, 0, 50000, 10500, 21⟩) ∧
    evalToms { tomsCase with totalPaidByTravellerBani := some 72400, serviceDate := ⟨2025, 6, 1⟩ } =
      .value (.special ⟨11900, 0, 10000, 1900, 19⟩) ∧
    evalToms { tomsCase with location := some .both, outsideEuShare := some (1, 4) } =
      .value (.special ⟨60500, 15125, 37500, 7875, 21⟩) ∧
    evalToms { tomsCase with location := some .outsideEU } =
      .value (.special ⟨60500, 60500, 0, 0, 21⟩) ∧
    evalToms { tomsCase with location := some .both } = .blocked (.gap .mixedTripAllocationKey) ∧
    evalToms { tomsCase with optedNormalRegime := some true } = .value .normalRegime ∧
    evalToms { tomsCase with optedNormalRegime := some true, travellerIsNaturalPerson := some true } =
      .value (.special ⟨60500, 0, 50000, 10500, 21⟩) ∧
    evalToms { tomsCase with intermediaryUnder286_4e := some true } = .value .outsideScheme ∧
    evalToms { tomsCase with costsInclVatBani := some 130000 } = .blocked (.gap (.negativeMargin 311)) ∧
    evalToms { tomsCase with serviceDate := ⟨2024, 12, 31⟩ } = .blocked (.gap .standardRateBefore2025) := by
  decide +kernel

/-- A used car bought from a private person for 1,790 lei and sold for 3,000 lei. -/
def marginCase : MarginFacts :=
  { goods := .secondHand, acquisition := .fromNonTaxablePerson, isTaxableDealer := some true
    boughtInsideEU := some true, priorExemptionOrRefund := some false
    isExemptIcsOfNewMeansOfTransport := some false, optedNormal := some false, optedSpecial := none
    salePriceBani := some 300000, purchasePriceBani := some 179000, rate := .standard
    supplyDate := ⟨2026, 3, 1⟩ }

/-- The same dealer with a painting it imported: import base 1,000 lei, import VAT 210 lei. -/
def importedArtCase : MarginFacts :=
  { marginCase with goods := .workOfArt, acquisition := .importedByDealer 100000 21000 }

/-- Margin 1,210 lei holds 210 lei VAT. An imported painting needs the Art. 312(3) option, and its
    purchase price is the import base plus import VAT. -/
theorem margin_cases :
    evalMarginRegime marginCase = .value .marginScheme ∧
    marginSchemeTax marginCase = .value ⟨121000, 0, 100000, 21000, 21⟩ ∧
    marginSchemeTax { marginCase with salePriceBani := some 170000 } = .blocked (.gap (.negativeMargin 312)) ∧
    evalMarginRegime { marginCase with optedNormal := some true } = .value .normalRegime ∧
    evalMarginRegime { marginCase with priorExemptionOrRefund := some true } = .value .normalRegime ∧
    evalMarginRegime importedArtCase = .blocked (.missing 312 3) ∧
    evalMarginRegime { importedArtCase with optedSpecial := some true } = .value .marginScheme ∧
    marginSchemeTax { importedArtCase with salePriceBani := some 242000, purchasePriceBani := none } =
      .value ⟨121000, 0, 100000, 21000, 21⟩ := by
  decide +kernel

/-- A 100 g bar at 999.9 per mille, sold by a refiner to a registered jeweller. -/
def goldCase : GoldFacts :=
  { item := .barOrWafer 999 100000 true, supplier := .producerOrTransformer
    buyerIsTaxablePerson := some true, optionNoticeDay := some (some ⟨2026, 1, 10⟩)
    bothRegisteredArt316 := some true, supplyDate := ⟨2026, 3, 1⟩ }

theorem gold_cases :
    evalGoldSupply goldCase = .value (.taxedByOption true) ∧
    evalGoldSupply { goldCase with supplyDate := ⟨2026, 1, 9⟩ } = .value .exempt ∧
    evalGoldSupply { goldCase with optionNoticeDay := some none } = .value .exempt ∧
    evalGoldSupply { goldCase with supplier := .other } = .value .exempt ∧
    evalGoldSupply { goldCase with buyerIsTaxablePerson := some false } = .value .exempt ∧
    evalGoldSupply { goldCase with buyerIsTaxablePerson := none } = .blocked (.missing 313 4) ∧
    evalGoldSupply { goldCase with supplier := .industrialGoldTrader, item := .coin 916 1990 true 100 100 } =
      .value .exempt ∧
    evalGoldSupply { goldCase with item := .barOrWafer 999 1000 true } = .value .notInvestmentGold ∧
    intermediaryMayOpt .underAlin5 = .blocked (.gap .intermediaryOptionCrossRef) := by
  decide +kernel

theorem import_scheme_and_group_cases :
    importSchemeAvailable ⟨12000, false, some false, some true, some true⟩ = .value true ∧
    importSchemeAvailable ⟨12000, false, some true, none, none⟩ = .value false ∧
    importSchemeAvailable ⟨15001, false, none, none, none⟩ = .value false ∧
    importSchemeAvailable ⟨12000, false, some false, some true, none⟩ = .blocked (.missing 31503 1) ∧
    importSchemeRatePct ⟨2026, 3, 1⟩ = .value 21 ∧
    interfaceIsDeemedSupplier (.importedDistanceSale 15000) = true ∧
    interfaceIsDeemedSupplier (.intraEuSupply false false) = true ∧
    interfaceIsDeemedSupplier (.intraEuSupply true false) = false ∧
    evalFiscalGroup ⟨[some true, some true], some true⟩ =
      .ask .closeLinksOrgFinEcon (.blocked (.gap (.delegatedToNorms 269 9))) (.value false) ∧
    evalFiscalGroup ⟨[some true, none], some true⟩ = .blocked (.missing 269 9) ∧
    fiscalGroupEffect .minimumTwoYearPeriod = .blocked (.gap (.delegatedToNorms 269 9)) := by
  decide +kernel

/-! ## 10. Pinned citations (`normalize_v1` SHA-256, equal to the `T08.tree` digests) -/

structure Cite where
  art : Nat
  para : Nat
  textSha : Nat
deriving DecidableEq, Repr

/-- The 143 active nodes of the ten core articles, then the 11 cross-referenced Title VII nodes. -/
def laneFCites : List Cite := [
  ⟨26900, 100, 0x2a9723440475d740e7b6ebf1540a993c03dffa7a909653fcd824bf5214d83dba⟩, -- Art. 269(1)
  ⟨26900, 200, 0x76012b9314ff0674529749aa7ac6610d05e2443f45cb7cfac9d7dc5f277f3ba8⟩, -- Art. 269(2)
  ⟨26900, 300, 0xd1168d5a818677d9778c42a41107b9f9ffcb6921fbe3350c2e72056d889375ed⟩, -- Art. 269(3)
  ⟨26900, 400, 0x4b2e7f9bea7366176094301a039af4e2c05a11fd84f3bad9bc75f5a7312d21ea⟩, -- Art. 269(4)
  ⟨26900, 500, 0xf87cf9bfc79c15fa3521886eeb6f47c9a57dda6d80efe828fbc711a7d61863b6⟩, -- Art. 269(5)
  ⟨26900, 600, 0xce9f6af325c7110d59fa07595ed8163e0ee26a6852bc4b994fbb3a7c7379c018⟩, -- Art. 269(6)
  ⟨26900, 700, 0x9c58bfc635568fcebb31014263e9b8a53ad8fb1731be4bffcdde0cc9b938255a⟩, -- Art. 269(7)
  ⟨26900, 800, 0x7da91dbaa48b75082ef07d5ecfe80fe9e820cb12c0889eea4589265e1adf9d6e⟩, -- Art. 269(8)
  ⟨26900, 900, 0x84aba619a5f2bfcdcce2e6143da8c1b14ac19467e6cb93346d340ef11bec5b44⟩, -- Art. 269(9)
  ⟨26900, 1000, 0x2ae7f8f3962d93273ad20532ec1992d0e700e9d5da1091a7440273c98d31d9ab⟩, -- Art. 269(10)
  ⟨26900, 1100, 0x08bc21b8f17d2bf969ed338681325e69f22624e39d61dc954e1d2f8ffc869115⟩, -- Art. 269(11)
  ⟨30500, 100, 0xcbd03e8ba8e3d05b35a3adc55f4dd8cf013d5dc7bf32f68501b33a505b682fc3⟩, -- Art. 305(1)
  ⟨30500, 200, 0x4a29203b9e9a12375a5c377ebc3c72e1fb3dc06813e98c1924705d014caeefdf⟩, -- Art. 305(2)
  ⟨30500, 300, 0x6703ca9c681b4650e9b6e8bc6507daad9e1a8bfe31ce0259d4b45a7cea7dd2e7⟩, -- Art. 305(3)
  ⟨30500, 400, 0xfe3433d610a197f7fae18788077f4889e1c76e39d96ca71de2e8e1c30fcb0327⟩, -- Art. 305(4)
  ⟨30500, 500, 0x00bf3491f30257679c2de29f5dc58ac567fbbb2c4759b7786aa55a224a367512⟩, -- Art. 305(5)
  ⟨30500, 501, 0x0073e361963afe6e8c3c2b0d6a258a1c5438186722e80bf955aa57f75da6600d⟩, -- Art. 305(5^1)
  ⟨30500, 600, 0xe1b9f5e75385a449798abd243e1fb94d76ebe3ff32b11dbd54be0da7ac2f57d0⟩, -- Art. 305(6)
  ⟨30500, 700, 0xa1041fbe64d97e816b0892bb052b4fc54322e448ded307ae743a2035a62d84dc⟩, -- Art. 305(7)
  ⟨30500, 800, 0xe8e8bfa8f2117541374bf0e7a15ef72acb6417eca264141d605e1a456d0eed03⟩, -- Art. 305(8)
  ⟨31100, 100, 0x550cad01b7fa66ed446e256f75f7eeec8499ef36458f292683ff7df9e5c02387⟩, -- Art. 311(1)
  ⟨31100, 200, 0x4b42e9199c6dde9065f4bda3ae053966a981658adfe04bf8a5151d0f3abe1fba⟩, -- Art. 311(2)
  ⟨31100, 300, 0xa671e9138c3f4734d54c267bd911c803b068a78b1cd1e3969b69859b271522d9⟩, -- Art. 311(3)
  ⟨31100, 400, 0x0c00dfc3a73131f2b2a3cb239c59eaed36bdfbdc05e527703f3f44f8bef20c6d⟩, -- Art. 311(4)
  ⟨31100, 500, 0x67a9485213fff098948143c341a6460e7d50e096cef0605a15b57100d95130c5⟩, -- Art. 311(5)
  ⟨31100, 600, 0x94dffd26e930336baa9257775dde4180ddfa9064808c9bad1d4030cdb3f63181⟩, -- Art. 311(6)
  ⟨31100, 700, 0x2cf147235ec8a8fb4dce7d9f18039a312e0674988e5f9ec9b1d18ff601cd7b32⟩, -- Art. 311(7)
  ⟨31100, 800, 0x9064f4e01063bffb1dbc4c29b0cdc35ad4c90f532d53674cf241543181ccbe49⟩, -- Art. 311(8)
  ⟨31100, 900, 0x75fe916598a7e65ec40e14de001e3f4284aa9907b1b86c8c2bb9d948adaa8e90⟩, -- Art. 311(9)
  ⟨31100, 1000, 0x71106ee62f615f2c3c0c12dcfe37f3821c86448ae1a398f5582c9057c04938ec⟩, -- Art. 311(10)
  ⟨31100, 1100, 0x0ee62ed964d0b8657fd3948bc00d3009db41c27d93577639afe213f2729fbb63⟩, -- Art. 311(11)
  ⟨31100, 1200, 0x24fc397732370590ba53c84a3232110170b1d0e7804e08f28477cd798a33a733⟩, -- Art. 311(12)
  ⟨31200, 100, 0x7c5ebeacb6ca311b5645b0d2c98ad73273245f94d9b7e4549250b70fc928d3ab⟩, -- Art. 312(1)
  ⟨31200, 200, 0x7f650c570eefbae7d39e85a3290aeadad52f0f105a8ff151e19a2da13f139fe5⟩, -- Art. 312(2)
  ⟨31200, 300, 0x41443e037c87abd0c33355484a9fa2b542f85ba51ca418a3c5f75caf3d243a0c⟩, -- Art. 312(3)
  ⟨31200, 400, 0x3b332aeeb794f047c8592ccb6210470190878eaeed06cec34154423f6059be5f⟩, -- Art. 312(4)
  ⟨31200, 500, 0x5eeb624b06c8487fe8b0eca1b61c35cd49007c372ea9a706f17e0875682d0a13⟩, -- Art. 312(5)
  ⟨31200, 600, 0x22f390b7918a0dacbb8534610137700c099784ab5bd6bd25dd3119fcf8f05375⟩, -- Art. 312(6)
  ⟨31200, 700, 0x6563570ef237baa0c17a648432e9beaaf4fa80da40c779ca067a04e8f05a251a⟩, -- Art. 312(7)
  ⟨31200, 800, 0xd3a19d58318061c47c9dd1a227addc5d5ea052ace6a00ab1e196c5223a41fbbe⟩, -- Art. 312(8)
  ⟨31200, 900, 0xe8d317a7540a85d3f3065d314aa8351d3079582bcc7e8c3a6119d17f45adbb63⟩, -- Art. 312(9)
  ⟨31200, 1000, 0xaef24008c46361f09ed46bb336354f8ab28bd6a52fae8b821145f94538b9ef9e⟩, -- Art. 312(10)
  ⟨31200, 1100, 0x563d4cada604486da8a74bc1195992538ee0d84afdb567e287407efd0887ee58⟩, -- Art. 312(11)
  ⟨31200, 1200, 0xae606015846979ae127b68bd1df0b926f50df31f1ade2dccd2ee020cffcb55da⟩, -- Art. 312(12)
  ⟨31200, 1300, 0xe451ee69af25e937c687db9103720579aa4eb34bf4d33b9741b67cc781b00359⟩, -- Art. 312(13)
  ⟨31200, 1400, 0xfcea58c70bb66421fd793d4a5470463686343a50fe45b842cb9e907726b1447c⟩, -- Art. 312(14)
  ⟨31200, 1500, 0x920934dc92252031d26bad5f951bb8e970665e15641a4884b7c7143f0b8def95⟩, -- Art. 312(15)
  ⟨31300, 100, 0x2ade9f89f0587e39aad432f93f1e1562515f6e249870cf9d960ea782afae7a62⟩, -- Art. 313(1)
  ⟨31300, 200, 0x35b980b3d21f40877b7b09a9bbd610e246128f50fe5a6a098f60fddbef5f9d93⟩, -- Art. 313(2)
  ⟨31300, 300, 0xa0f0d5f0f946a590039e106234b5052ed32ae1a6deaf005e644d313a453dd1eb⟩, -- Art. 313(3)
  ⟨31300, 400, 0x02a9adb98f9633ed3016206f8dab1f988bb077799e565e6f2d83506bd0fd9b3a⟩, -- Art. 313(4)
  ⟨31300, 500, 0x7a045df795ea22cdce244e2e9f0c95570a6b1c6725446526f8ede7d0514d811d⟩, -- Art. 313(5)
  ⟨31300, 600, 0xf304deba8e7be3e111d1797d322715e7763ed5822ca29d684e9bb11d42ed3335⟩, -- Art. 313(6)
  ⟨31300, 700, 0x88af6c7da33dde84819de03a326e707547e0b518ef2286d051cacfb8dc9b74e3⟩, -- Art. 313(7)
  ⟨31300, 800, 0x2ac5677688521a9e10d355fd0258dc4e5892dd1126c52d39859d28c56808c24c⟩, -- Art. 313(8)
  ⟨31300, 900, 0xa8e399eb6e34b3acc29cc896251098766d00be8451e709e248f55158522d529a⟩, -- Art. 313(9)
  ⟨31300, 1000, 0x01efc9e614243cd8099e3a947e7580df7f4fd5c851ed934ff86f945a37d94d5d⟩, -- Art. 313(10)
  ⟨31400, 100, 0xda9a837150de8f4d1efc407caa8e4d1d0f27ffdda07350b9310e32bc5e0c302f⟩, -- Art. 314(1)
  ⟨31400, 200, 0x3cbf67f922da63fa37447faa26872104e6804a56c341ff48f23ae4dcf9099d7d⟩, -- Art. 314(2)
  ⟨31400, 300, 0xae8d2c6ed3a33898a2d6673d512800ce38eca9ff8bc21d2ff62e4599206323ea⟩, -- Art. 314(3)
  ⟨31400, 400, 0xd9b3b06961f8191ad765511a7240ff89bfd21549f6e9aef3942aec84ce36f32c⟩, -- Art. 314(4)
  ⟨31400, 500, 0xf913430abce3a698731eac0d68fc2fa228446cb0b5cea0919c9845412772509e⟩, -- Art. 314(5)
  ⟨31400, 600, 0x5f942e03737531c3fa7cf78ca37d50ca43a0178bbf68642e8a5c6aa951e71d34⟩, -- Art. 314(6)
  ⟨31400, 700, 0xb83d30ea4b75de3f56b131ea03bcb34a856d74f100e55af29c6c05442d6adb8f⟩, -- Art. 314(7)
  ⟨31400, 701, 0x73e69c7ac0bbf176e6eefe2525efc3d8e553b6049676739b6daf72bd39fe5b89⟩, -- Art. 314(7^1)
  ⟨31400, 800, 0xfe6fe03d9755d84d67b54c24cd9cbaa0e9dd4c264f5e2ab0157d47cc9f40d853⟩, -- Art. 314(8)
  ⟨31400, 900, 0x0bd27dafe4f39c207ce086fafccf54c283e7070b418a32231e0c3523da22ab10⟩, -- Art. 314(9)
  ⟨31400, 1000, 0x54b2556189ededc7e04ba269bd33e736733de9d66848bfd8362b9011ef041e14⟩, -- Art. 314(10)
  ⟨31400, 1100, 0xfff10d6fdad4c65866b4654ef1ed3e57b211f21ab4db2aacb91777a113e22392⟩, -- Art. 314(11)
  ⟨31400, 1200, 0x7bd5ce5a681ddc0ba6b6d16a16337e9b51af36870cd8423a5f9c21c29dee1864⟩, -- Art. 314(12)
  ⟨31400, 1300, 0x1d1e2ab52f6e143241847fc5a1a747018b8157c87f6f90fc588af063b84c03b1⟩, -- Art. 314(13)
  ⟨31400, 1400, 0xa47b45180fa9d19912f91a8ab7c2f91f28780f3d9f4e60368f9d69f8ecd68163⟩, -- Art. 314(14)
  ⟨31500, 100, 0xdddf5b63f74c007c0933b9a0f3b5ab0386ba79c15f36168f6ca16feb47cd3954⟩, -- Art. 315(1)
  ⟨31500, 200, 0xd99d2c279989ec2b93857035dd3495b3aeab569bacad6611c0fb40e6332f49bf⟩, -- Art. 315(2)
  ⟨31500, 201, 0xed9fcbf8a15a47b58aba327c22382c5f99cd64e175d96b9ffe1e7bd48ddb69c4⟩, -- Art. 315(2^1)
  ⟨31500, 300, 0x4b120a71f6cfbb28172655626b7ff38baee44baf716d5a24a5b42b060fd72977⟩, -- Art. 315(3)
  ⟨31500, 400, 0xf0b7c9c5eb34fb138a5fc615cd0bcabef129f6fef15fa404dfe787e54a5c4cc1⟩, -- Art. 315(4)
  ⟨31500, 500, 0x876fd833a63779747dbe8521b23353d354d88d786eeade4f21b24d8d558cc7f8⟩, -- Art. 315(5)
  ⟨31500, 600, 0x2de09409234fccd2826e936ee3f00ebb83c038e77dee2448c4d491d2c06172d0⟩, -- Art. 315(6)
  ⟨31500, 601, 0x718eca6d3911c4e23fa470b16960c3e65dce39957537852c6305a7d4e8f73f70⟩, -- Art. 315(6^1)
  ⟨31500, 700, 0x3ec7a5f79c47145c1ac38bf6e907d2d6ac903dd8b0f7c113dcf2969826d96f1e⟩, -- Art. 315(7)
  ⟨31500, 800, 0xb4e8400214a1285fda22b891e1a43bcf3cfaa98002c63ee93aa4d30f501a44e1⟩, -- Art. 315(8)
  ⟨31500, 900, 0x4079ef6e84835466850ad0610158c743098992bd3bbc954909b7ee040d4cd696⟩, -- Art. 315(9)
  ⟨31500, 1000, 0xfa8cb2217dfdd90ecd2c4ec0798430e5551188619cb0fcaa7152b0145be7a7ed⟩, -- Art. 315(10)
  ⟨31500, 1100, 0xc40c92e8dbb7da4187bc4737afaeab98aed150a9d285737c520ac767a5c31236⟩, -- Art. 315(11)
  ⟨31500, 1200, 0x53782c566f58b3f0b28e983955399ac74097a2f237ab499c2e2f10116584846b⟩, -- Art. 315(12)
  ⟨31500, 1300, 0xda93160b2a00f294602d38733dfbf77c13ec770cfff7e8192cefd39de4ae5b7a⟩, -- Art. 315(13)
  ⟨31500, 1400, 0x05e3c60b6de119f94473dda5519ed0a8407671db0c132bb3df8a48fa855fd494⟩, -- Art. 315(14)
  ⟨31500, 1500, 0x3f2a2f64d7dbc4f57267a1e60892c5a4549ad2c08826299cc54dbd9228f8920c⟩, -- Art. 315(15)
  ⟨31500, 1600, 0x667a5cb69180e75af01e86fa4bd9e89286ad8bf1eaf5d6164cec1b97f32e371e⟩, -- Art. 315(16)
  ⟨31501, 100, 0xd37da1bc24efab710a784df406ffc67adacad70458431449086b60d2d2405e4b⟩, -- Art. 315^1(1)
  ⟨31501, 200, 0x82f51deffb60b74cbdf77b636dad19c92fa4347b672cd4df52332a145caf4630⟩, -- Art. 315^1(2)
  ⟨31501, 300, 0xb15dd38bed40cabbdcea285e51cfac812658aebbb2ca1ba1cf72e153b303b357⟩, -- Art. 315^1(3)
  ⟨31501, 400, 0x3caf5763e0f44bd31873de5ae37e13d0191d9f52943725a28f147dd35931b8d4⟩, -- Art. 315^1(4)
  ⟨31501, 500, 0xe3f8bdc93c98718437de07a0e8528f8010cfa8e83dda75c444a3ba2de3f4e384⟩, -- Art. 315^1(5)
  ⟨31501, 600, 0x75732beae8c4aa40a1ab2e0aceedb4e6b8adf627d821a5778586c90ceea2bc75⟩, -- Art. 315^1(6)
  ⟨31501, 700, 0x3b81ac3c41bf585261b362dc909e8736a16061e4c5ac7d4be93f89338d6e4ced⟩, -- Art. 315^1(7)
  ⟨31501, 800, 0x31f5bb7ac27f1c8d28a443896c34d94006e9820722fb8eb8b74a1eed5f9088a0⟩, -- Art. 315^1(8)
  ⟨31501, 900, 0xcfa0637ba448f841b59e145b356feea9de4c388449b1f3177393b8e8c56f140c⟩, -- Art. 315^1(9)
  ⟨31501, 1000, 0x66660da614a09824d9541f59c907220d6a966d40e93f9bca860f24e1eb39cfdd⟩, -- Art. 315^1(10)
  ⟨31501, 1100, 0x83b22546c3917b7b0a29ef72f47eb83146b2fa6efbd43e5f0672956c68d1614b⟩, -- Art. 315^1(11)
  ⟨31501, 1200, 0x7450de9dcfd1e55b5793867371f3057da722addb66834299276affe5f59e74ca⟩, -- Art. 315^1(12)
  ⟨31501, 1300, 0x011aa17c067cd8034781baa411033bf5ac8e7b8e07ed1b553723858300befb21⟩, -- Art. 315^1(13)
  ⟨31501, 1400, 0x25ed68d40d70849acceaa76dc1926c2cd4600cf31397eba2dc288a87fac21609⟩, -- Art. 315^1(14)
  ⟨31501, 1500, 0x370b741cb5a55a56ec219f2e15c2482537a96f51479cab1266efc08af982a636⟩, -- Art. 315^1(15)
  ⟨31501, 1600, 0xf53421843b0f9590694a54bef46d686fd8c3f065a49a0443f2e24e3b3b5ef835⟩, -- Art. 315^1(16)
  ⟨31501, 1700, 0x56d36ef122de878d56b12c65e922052a14f7087a41206cdb84d314d2d1b6137e⟩, -- Art. 315^1(17)
  ⟨31501, 1800, 0x7e10e0539d6a6ea6068346710e09f0504081bfabd59cfa1a4ac6454cf551ddb2⟩, -- Art. 315^1(18)
  ⟨31502, 100, 0xf5ea28a7022c57357d6a4bb390f05bea8d0640fdcec732e3ab14c4ce9f9bf605⟩, -- Art. 315^2(1)
  ⟨31502, 200, 0xfe1aa047ffe8012c2b7fb10880e54d28979f50115c6da9fcaa0acc03f5708092⟩, -- Art. 315^2(2)
  ⟨31502, 300, 0x47eb29cc791ba289884c2d1da835791561c68ca0a1b4b3bb4c34031bd67c9f0e⟩, -- Art. 315^2(3)
  ⟨31502, 400, 0x4abf457c0045e8a641614199c1bc3232e62b5c6277cb6b6cbf41239fc306a676⟩, -- Art. 315^2(4)
  ⟨31502, 500, 0x92e31ded29a230afc36138625c4c10a82e052fa95481aaee5a1e4601b713f374⟩, -- Art. 315^2(5)
  ⟨31502, 600, 0xf4e0f7cc76ca2a73a2231e922c0bc8842cf30b5de4524a6395e1ed797855e30d⟩, -- Art. 315^2(6)
  ⟨31502, 700, 0x8216b7fbcaea51f391dc54000f038481f9cf7b6c81f266d5c249680a87f5a3e3⟩, -- Art. 315^2(7)
  ⟨31502, 800, 0xa3c9dc8674f523086f6b06a830497c6706458a0420ac913bb94eb98b79bb2f94⟩, -- Art. 315^2(8)
  ⟨31502, 900, 0xc548b81e9c2c94504494c1bae11564ae2a630954fce73e86965c12b9a15de4ed⟩, -- Art. 315^2(9)
  ⟨31502, 1000, 0x390ac290a37fa287ee26074345c3c189c6b78c943f0ed120d17669766a5d2293⟩, -- Art. 315^2(10)
  ⟨31502, 1100, 0xf95f8600ba7f0b8f03e31c304fee054979bd7a4131b7d20790494c5086fe5455⟩, -- Art. 315^2(11)
  ⟨31502, 1200, 0xe0c0f8385f79326f4e538190428479a362c5c12445cabf29fb05bb3b968cfed0⟩, -- Art. 315^2(12)
  ⟨31502, 1300, 0xe7137c108f00eaca8f407c864cd872622b2caacdf3b6b43e254cfab4d5f4dd2f⟩, -- Art. 315^2(13)
  ⟨31502, 1400, 0x3c2b932e9b7a72e7597e3872ede44ae3a9c4c37ab9984d9e6bc318599ab20330⟩, -- Art. 315^2(14)
  ⟨31502, 1500, 0xd0c45f15018a022f766b7489da3ed13f64ef1f414b487a8f76c554c532020fa5⟩, -- Art. 315^2(15)
  ⟨31502, 1600, 0xe182b65b0d7ab7f5f76bc49f4e30881acfc82e1e3747455a0ab265aea4df96c3⟩, -- Art. 315^2(16)
  ⟨31502, 1700, 0x3c484f83837b8e2f837e7ba0fde58a5dab35c3e2bc8787d098f88c074530ef48⟩, -- Art. 315^2(17)
  ⟨31502, 1800, 0xabf40bc0996683ba1e014bb281787532b4a10141a0627d12ecc41c50120fc303⟩, -- Art. 315^2(18)
  ⟨31502, 1801, 0x8e1ea59a374818f5a202cb30b96f7d97d02cbde2966d0ecf9d079d7dd6342af0⟩, -- Art. 315^2(18^1)
  ⟨31502, 1900, 0x13451a861a2fe65091b4f84980e6106aca5d0fe09694c5ca96d116593f2911fe⟩, -- Art. 315^2(19)
  ⟨31502, 2000, 0x4c48b7ceddcc3229a6e5ec33569e477b5f84016104f09893fcc07040aa21d608⟩, -- Art. 315^2(20)
  ⟨31502, 2100, 0xe1a4137a878eaf5b3997645087305a1f7340b442ef8b4089706e4dd79b92ebcc⟩, -- Art. 315^2(21)
  ⟨31502, 2200, 0xf626f82bd159ad2c61e7280f4589b80ea55014d339938829c9b5b4e43cf6247c⟩, -- Art. 315^2(22)
  ⟨31502, 2300, 0x4f774f125922f1c32ae55c03b595c16d868e6b32a78b66e779522ff2a91ecfbe⟩, -- Art. 315^2(23)
  ⟨31502, 2400, 0x5c9bd60b7318b199753273adfe96dcf1df6a0c4d24e7471fcb76034188ad105b⟩, -- Art. 315^2(24)
  ⟨31502, 2500, 0xb65dae05657e5807433f8fab0d8fbf93ed7206463fce21529542774c326a319d⟩, -- Art. 315^2(25)
  ⟨31502, 2600, 0x990253b1861a26357f6be276683866286f89bc0ae202364cb4820dfaa48ce528⟩, -- Art. 315^2(26)
  ⟨31502, 2700, 0xa4057bf8d65afaa6c8c6730e10fbaadaa393a73b96081b0df97992b5e5711c4d⟩, -- Art. 315^2(27)
  ⟨31503, 100, 0x07e9f5a64bda0e57c86f5c4192f73d65a6df14e5a15418383b39791c90cb92d3⟩, -- Art. 315^3(1)
  ⟨31503, 200, 0x302cdc4455b24df020150b8d36a3dfec205727a2e9ab597071fe7509931ea6a8⟩, -- Art. 315^3(2)
  ⟨31503, 300, 0xc738a276c933a3010e746e261c14dd76233fb1b993bd4b3fd82db1f6f9f002cb⟩, -- Art. 315^3(3)
  ⟨31503, 400, 0x9c223bcca979946e05d38c6e7a4d7792c61c9f2c1d81369d3e7df8f173bd55a4⟩, -- Art. 315^3(4)
  ⟨31503, 500, 0xe47e31f0c9b30cb5171938f7d60477f018e52f72f0557372ced42aff8f57eb6f⟩, -- Art. 315^3(5)
  ⟨31503, 600, 0xf2c16edce5b4d8f982727a2807a965c06f72e6b312054d450b2e82867253084a⟩, -- Art. 315^3(6)
  ⟨31503, 700, 0x8432cb72035dbbb692ff80d6ee7d99b0a87686085667036e290c0e565c215c8a⟩, -- Art. 315^3(7)
  ⟨27000, 1500, 0x6b5d1fc07b61f7b0cd4110ddf1dd7f506a44c381f48a6cca85b55cc4f7672458⟩, -- Art. 270(15)
  ⟨27000, 1600, 0xa74234a3b6b38d6cebc23c34b0b75497afe82a91cdffc87256530351e0515d92⟩, -- Art. 270(16)
  ⟨27801, 100, 0x8f17f815a0a91d40c3dc97f51837ecc6f3ed3d61df9dc5d625ed6ed5bb76b249⟩, -- Art. 278^1(1)
  ⟨27801, 200, 0xc5fee5dbe33f84ba7ea7c20b3b5189a47240ee6cc7689dae96135bf95e108637⟩, -- Art. 278^1(2)
  ⟨27801, 300, 0x5cb8bfbb5acfd7c759b2021b8c45e193422f59a05f82b163a21bf2fc3c12edec⟩, -- Art. 278^1(3)
  ⟨27801, 500, 0xaf6eb4affdbd9c7234670457ac39ce5a908549fbe9f4f2b6ffa9554b774d98f8⟩, -- Art. 278^1(5)
  ⟨29100, 100, 0x5fa4dc1742015689e2cf33e1fa07c156ade55aeaf0ae64af0db72236df69824c⟩, -- Art. 291(1)
  ⟨33100, 100, 0x7c8ca79124e69080c690d19940250ed888ba9a7cef95d439ed40a3f2c8110dd2⟩, -- Art. 331(1)
  ⟨33100, 200, 0xd21bb771b154663e082c15b647bdf1b63f076eb1056e761e960198fb9bd9f231⟩, -- Art. 331(2)
  ⟨33100, 500, 0x0e23c4a8e23c46c209abb523b3b191615f89feff9860ce3ae5950e65e3eba30b⟩, -- Art. 331(5)
  ⟨33100, 600, 0x6dcf6e25736ff34ef59060bcc9acabdceb80d1745c441577c94d591726629e93⟩ -- Art. 331(6)
]

theorem laneFCites_count : laneFCites.length = 154 := by decide +kernel

theorem laneFCites_keys_distinct : (laneFCites.map (fun c => (c.art, c.para))).Nodup := by decide +kernel

theorem laneFCites_shas_distinct : (laneFCites.map (·.textSha)).Nodup := by decide +kernel

theorem laneFCites_per_article :
    (laneFCites.filter (·.art == 26900)).length = 11 ∧ (laneFCites.filter (·.art == 30500)).length = 9 ∧
    (laneFCites.filter (·.art == 31100)).length = 12 ∧ (laneFCites.filter (·.art == 31200)).length = 15 ∧
    (laneFCites.filter (·.art == 31300)).length = 10 ∧ (laneFCites.filter (·.art == 31400)).length = 15 ∧
    (laneFCites.filter (·.art == 31500)).length = 18 ∧ (laneFCites.filter (·.art == 31501)).length = 18 ∧
    (laneFCites.filter (·.art == 31502)).length = 28 ∧ (laneFCites.filter (·.art == 31503)).length = 7 := by
  decide +kernel

end RoFiscal.L2.VATSpecial_SpecB_Opus
