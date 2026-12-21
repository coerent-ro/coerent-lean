-- ABOUTME: Level 3 bridge auditing HG nr. 1/2016 (Norme metodologice) against live Legea nr. 227/2015 (Codul fiscal).
-- ABOUTME: Certifies target-existence vs substantive-conflict witnesses against live 2026 Gold engines, 18 stale-art, 9 repealed-para, 6 missing-para hits, and 8 examples.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF
import RoFiscal.Articles.TitleII_III
import RoFiscal.Articles.Art135_150_Cas
import RoFiscal.Articles.Art153_183_Cass

namespace RoFiscal.Examples.MethodologicalNormsBridge

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Generated.CF

/-! ## 1. Cross-Act Reference Integrity against Live `RoFiscal.Generated.CF.corpus`

NOTE on extraction unit & scope (Opus audit N-2, N-5, N-8):
- The reference lists below are a **certified subset** audited from the complete full-text
  `data/processed/hg_1_2016_norme.json` and `data/processed/norme_cross_act_audit.json`
  (`671` unique numeric top-level norm points: `640` active, `31` repealed; `2,380` captured `S_ALN`
  alineate; `1,720,272` clean non-annex text characters; `1,848` extracted active cross-references
  as of HG snapshot `2026-03-31` vs Fiscal Code snapshot `2026-12-10`).
- `checkNormRef corpus r = .ok` proves ONLY **syntactic target existence** (the referenced Fiscal Code
  article and optional numbered paragraph exist in live `corpus` and are not marked repealed). It does
  **NOT** certify substantive legal validity (see `substantivelyConflictingNormRefs` and
  `target_exists_does_not_imply_substantive_validity` below).
- Sub-paragraph letter/point references (e.g. `lit. t)`, `pct. 3`), multi-paragraph prose lists
  (e.g. `art. 18^3 alin. (1), (10) si (11)`), and external-act references lie outside `checkNormRef`'s
  article/paragraph scope; the lists below are therefore certified subsets, not exhaustive over all
  granularity levels.
-/

/-- Live primary Fiscal Code corpus alias (`ATree` of all 645 articles of Legea 227/2015). -/
abbrev Corpus := ATree

/-- Encoded Fiscal Code article designation (`base * 100 + superscript`). -/
abbrev ArtKey := Desig

/-- O(log n) article lookup in the generated Fiscal Code BST. -/
def Corpus.findArticle (c : Corpus) (k : ArtKey) : Option ArtRec :=
  c.find k

/-- Exact SHA-256 of `data/raw/hg_1_2016_norme.html` (latest amendment 2026-03-31, legislatie.just.ro/174823). -/
def hgRawHtmlSha256 : Nat :=
  0x5969edba08b064dcc68c387bdf7c28dbb28903ba2d1ba9a36d0cc7c5e7f21ab1

/-- A cross-reference from an HG nr. 1/2016 methodological norm point to a Legea nr. 227/2015 article. -/
structure NormRef where
  titleIdx : Nat            -- 1..10 (Titlul I..X in HG 1/2016)
  pointDesig : Desig        -- encoded point designation (e.g. mkDesig 4 1 for pct. 4^1)
  active : Bool             -- false iff the HG 1/2016 norm point itself is repealed
  target : ArtKey           -- target Legea 227/2015 article designation
  targetPara : Desig := 0   -- 0 = article-level reference; >0 = specific paragraph
  anchoredHistorical : Bool := false -- true iff text explicitly anchors "in vigoare pana la ..."
  normTextSha : Nat         -- 256-bit Nat SHA-256 digest of the HG 1/2016 point text
deriving DecidableEq, Repr

/-- Cross-act integrity classification for a secondary-legislation reference against primary law. -/
inductive NormRefStatus where
  | ok
  | inactiveNormPoint
  | okAnchoredHistorical
  | staleTargetsRepealedArticle (art : ArtKey)
  | staleTargetsRepealedParagraph (art : ArtKey) (para : Desig)
  | danglingEliminatedParagraph (art : ArtKey) (para : Desig)
  | danglingMissingArticle (art : ArtKey)
  | danglingMissingParagraph (art : ArtKey) (para : Desig)
deriving DecidableEq, Repr

/-- Evaluate an HG 1/2016 reference against the live generated Fiscal Code corpus.
    FIX (Astra BUG 3): when `r.targetPara ≠ 0` and the target article exists with `!a.numberedParas`,
    return `.danglingMissingParagraph r.target r.targetPara` (NEVER `.ok`!).
    FIX (Astra D6): when the target paragraph is marked `p.eliminated` (e.g., never-operative `Art. 45(24)`),
    return `.danglingEliminatedParagraph r.target r.targetPara` (NEVER `.ok`!). -/
def checkNormRef (c : Corpus) (r : NormRef) : NormRefStatus :=
  if !r.active then .inactiveNormPoint
  else match c.findArticle r.target with
  | none => .danglingMissingArticle r.target
  | some a =>
      if a.repealed then
        if r.anchoredHistorical then .okAnchoredHistorical
        else .staleTargetsRepealedArticle r.target
      else if r.targetPara == 0 then .ok
      else if !a.numberedParas then .danglingMissingParagraph r.target r.targetPara
      else match a.paras.find r.targetPara with
        | none => .danglingMissingParagraph r.target r.targetPara
        | some p =>
            if p.repealed then .staleTargetsRepealedParagraph r.target r.targetPara
            else if p.eliminated then .danglingEliminatedParagraph r.target r.targetPara
            else .ok

/-- Generic soundness theorem: whenever `checkNormRef c r = .ok`, the norm point is active,
    the referenced primary-law article exists in `c` and is NOT repealed, AND if `r.targetPara ≠ 0`,
    then the article has numbered paragraphs containing a live (non-repealed, non-eliminated) `r.targetPara`! -/
theorem checkNormRef_ok_implies_active_article (c : Corpus) (r : NormRef)
    (hok : checkNormRef c r = .ok) :
    r.active = true ∧
    ∃ a, c.findArticle r.target = some a ∧ a.repealed = false ∧
      (r.targetPara ≠ 0 →
        a.numberedParas = true ∧
        ∃ p, a.paras.find r.targetPara = some p ∧ p.repealed = false ∧ p.eliminated = false) := by
  unfold checkNormRef at hok
  cases hact : r.active with
  | false => simp [hact] at hok
  | true =>
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hfind : c.findArticle r.target with
      | none => simp [hfind] at hok
      | some a =>
          simp only [hfind] at hok
          cases hrep : a.repealed with
          | true =>
              simp only [hrep, ↓reduceIte] at hok
              cases hanch : r.anchoredHistorical <;> simp [hanch] at hok
          | false =>
              refine ⟨rfl, a, rfl, hrep, ?_⟩
              intro hne
              have hbeq : (r.targetPara == 0) = false := beq_false_of_ne hne
              simp only [hrep, Bool.false_eq_true, ↓reduceIte, hbeq] at hok
              cases hnum : a.numberedParas with
              | false => simp [hnum] at hok
              | true =>
                  simp only [hnum, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                  cases hpfind : a.paras.find r.targetPara with
                  | none => simp [hpfind] at hok
                  | some p =>
                      simp only [hpfind] at hok
                      cases hprep : p.repealed with
                      | true => simp [hprep] at hok
                      | false =>
                          simp only [hprep, Bool.false_eq_true, ↓reduceIte] at hok
                          cases hpelim : p.eliminated with
                          | true => simp [hpelim] at hok
                          | false => exact ⟨rfl, p, rfl, hprep, hpelim⟩

/-- Certified sample of active HG nr. 1/2016 references whose target Fiscal Code article/paragraph
    **exists and is unrepealed** (`checkNormRef = .ok`) in live `RoFiscal.Generated.CF.corpus`.
    Scope (Opus audit N-8): this list proves syntactic target-existence ONLY — it does NOT assert
    substantive 2026 legal conformity (e.g., `Titlul II | pct. 4^1` targets live `Art. 18^1` here while
    simultaneously citing repealed `Art. 18^3` and 1% IMCA elsewhere in the same point). -/
def targetExistsActiveNormRefs : List NormRef := [
  -- Titlul I | pct. 2 -> Art. 7 (affiliated persons definitions)
  { titleIdx := 1, pointDesig := mkDesig 2, active := true, target := mkDesig 7,
    normTextSha := 26988504909334022800068713213546274754910912722205011993495785256171399440333 },
  -- Titlul II | pct. 4^1 -> Art. 18^1 (IMCA indicators; dual status — same point also cites repealed Art. 18^3)
  { titleIdx := 2, pointDesig := mkDesig 4 1, active := true, target := mkDesig 18 1,
    normTextSha := 62687262819656738968337340360904053836590415552882514670899360501851069543604 },
  -- Titlul II | pct. 11 -> Art. 22 alin. (1) (full-text SHA across alin. (1)-(5) & Exemplul 1, 6,860 chars)
  { titleIdx := 2, pointDesig := mkDesig 11, active := true, target := mkDesig 22, targetPara := mkDesig 1,
    normTextSha := 82423460455619073201138980991952437503898998728570672317660078333796732050852 },
  -- Titlul IV | pct. 46 -> Art. 131 (foreign tax credit)
  { titleIdx := 4, pointDesig := mkDesig 46, active := true, target := mkDesig 131,
    normTextSha := 61584528622272763367960342846866423760169667324776470233735913444588961825108 },
  -- Titlul VII | pct. 37 -> Art. 291 alin. (2) (reduced VAT rate 11%)
  { titleIdx := 7, pointDesig := mkDesig 37, active := true, target := mkDesig 291, targetPara := mkDesig 2,
    normTextSha := 15338097797789957145316871345072603823105855911851591194337799192575923122203 },
  -- Titlul VII | pct. 79 -> Art. 305 alin. (2) (capital goods VAT adjustment)
  { titleIdx := 7, pointDesig := mkDesig 79, active := true, target := mkDesig 305, targetPara := mkDesig 2,
    normTextSha := 105314639883150928585172754497318606573268553409104818502497343927972286113986 }
]

/-- Dedicated catalog of **3 substantively conflicting active-target norms** separated from
    `targetExistsActiveNormRefs` (Opus audit N-8, BUG-5, BUG-6, BUG-7): their primary cited article/paragraph
    exists and is unrepealed (`checkNormRef = .ok`), yet the HG norm prose substantively conflicts with live 2026 law
    (proved directly against the live 2026 Gold engines in `hg_conflict_01_substantive_witness`,
    `hg_conflict_02_substantive_witness`, and `hg_conflict_03_substantive_witness` below):
    1. `Titlul III | pct. 1 -> Art. 47(1)` (`HG-CONFLICT-01`): uses stale `Art. 53` taxable base and EUR 500k cap
       instead of live FY 2026 `Art. 54(1)` accounting turnover (`cifra de afaceri`) and EUR 100k cap.
    2. `Titlul V | pct. 8 -> Art. 148(1)` (`HG-CONFLICT-02`): prescribes the stale estimated-income test, filing under
       repealed `Art. 120` by 15 March, and only a single 12-minimum-wage floor, missing the live `Art. 148(2)` 24-MW
       floor (note: live `Art. 148(2)` retains taxpayer-chosen income `"venitul ales"` floored at 12 or 24 MW).
    3. `Titlul V | pct. 16 -> Art. 170(1)` (`HG-CONFLICT-03`): prescribes flat 12-minimum-wage estimated CASS tied to
       repealed `Art. 120`, whereas live `Art. 170(1)` + `Art. 174(6)` govern independent-activity CASS on realised net
       income with a 6-MW floor and 72-MW cap, and live `Art. 170(3)` governs `Art. 155(1) lit. c)–h)` incomes on
       6/12/24 minimum-wage bands. -/
def substantivelyConflictingNormRefs : List NormRef := [
  -- Titlul III | pct. 1 -> Art. 47 alin. (1) (substantive conflict: stale Art. 53 base & EUR 500k vs live Art. 54(1) & EUR 100k)
  { titleIdx := 3, pointDesig := mkDesig 1, active := true, target := mkDesig 47, targetPara := mkDesig 1,
    normTextSha := 8954416774585504847901870343885479751339437114668759070690442103010515726059 },
  -- Titlul V | pct. 8 -> Art. 148 alin. (1) (substantive conflict: estimated-income test, repealed Art. 120 15 Mar filing, missing 24-MW floor)
  { titleIdx := 5, pointDesig := mkDesig 8, active := true, target := mkDesig 148, targetPara := mkDesig 1,
    normTextSha := 102336184912836039741990607211987968786616087360636080143526285208977883600543 },
  -- Titlul V | pct. 16 -> Art. 170 alin. (1) (substantive conflict: flat 12-MW repealed-Art. 120 CASS vs live Art. 170(1)+174(6) 6–72 MW & Art. 170(3) 6/12/24 MW)
  { titleIdx := 5, pointDesig := mkDesig 16, active := true, target := mkDesig 170, targetPara := mkDesig 1,
    normTextSha := 18862470253094878636972947140339679591191087588450794520989174188226958138977 }
]

/-- Certified subset of **18** retained structural hits on repealed Legea nr. 227/2015 articles across 11
    active HG nr. 1/2016 points and 5 repealed targets (`Art. 18^3` repealed 2025-01-01 incl. `18^3(11)`
    `HG-STALE-ART-04`, `Art. 79` & `102` repealed 2019-04-01, `Art. 120` & `120^1` repealed 2025-01-01)
    from `norme_cross_act_audit.json` (out of 1,848 active-point refs; excludes external-act hits +
    1 historically anchored Art. 27 hit `anchoredArt27NormRef`). -/
def staleRepealedArticleNormRefs : List NormRef := [
  -- Titlul II | pct. 4^1 -> repealed Art. 18^3 alin. (2), (1), (10), (11) (ICAS moved to Art. 46^2 in 2025; BUG-4 adds (11))
  { titleIdx := 2, pointDesig := mkDesig 4 1, active := true, target := mkDesig 18 3, targetPara := mkDesig 2,
    normTextSha := 62687262819656738968337340360904053836590415552882514670899360501851069543604 },
  { titleIdx := 2, pointDesig := mkDesig 4 1, active := true, target := mkDesig 18 3, targetPara := mkDesig 1,
    normTextSha := 62687262819656738968337340360904053836590415552882514670899360501851069543604 },
  { titleIdx := 2, pointDesig := mkDesig 4 1, active := true, target := mkDesig 18 3, targetPara := mkDesig 10,
    normTextSha := 62687262819656738968337340360904053836590415552882514670899360501851069543604 },
  { titleIdx := 2, pointDesig := mkDesig 4 1, active := true, target := mkDesig 18 3, targetPara := mkDesig 11,
    normTextSha := 62687262819656738968337340360904053836590415552882514670899360501851069543604 },
  -- Titlul IV | pct. 1 -> repealed Art. 120 (Declaratia Unica estimativa repealed 2025-01-01)
  { titleIdx := 4, pointDesig := mkDesig 1, active := true, target := mkDesig 120,
    normTextSha := 6645278537791016443380510221724616056873686894885442362884199231701670788661 },
  -- Titlul IV | pct. 11^1 -> repealed Art. 120 (real-system option via repealed Art. 120)
  { titleIdx := 4, pointDesig := mkDesig 11 1, active := true, target := mkDesig 120,
    normTextSha := 100666250241123253232650642810824541946409667243413184726394513316438368092559 },
  -- Titlul IV | pct. 15 -> repealed Art. 79 & Art. 79(4) (salary 2%/3.5% redirection repealed 2019-04-01)
  { titleIdx := 4, pointDesig := mkDesig 15, active := true, target := mkDesig 79,
    normTextSha := 73806481586538705014072287718296630681057282341717207828683078403508935589293 },
  { titleIdx := 4, pointDesig := mkDesig 15, active := true, target := mkDesig 79, targetPara := mkDesig 4,
    normTextSha := 73806481586538705014072287718296630681057282341717207828683078403508935589293 },
  -- Titlul IV | pct. 27 -> repealed Art. 102 & Art. 102(1) (pension 2%/3.5% redirection repealed 2019-04-01)
  { titleIdx := 4, pointDesig := mkDesig 27, active := true, target := mkDesig 102,
    normTextSha := 47501357124801596366554342525264163507464189517249927401652253128041447877477 },
  { titleIdx := 4, pointDesig := mkDesig 27, active := true, target := mkDesig 102, targetPara := mkDesig 1,
    normTextSha := 47501357124801596366554342525264163507464189517249927401652253128041447877477 },
  -- Titlul IV | pct. 31 -> repealed Art. 120 (agricultural income declaration)
  { titleIdx := 4, pointDesig := mkDesig 31, active := true, target := mkDesig 120,
    normTextSha := 76836478029954353241080256039454418150724764590123202895240679002403670447087 },
  -- Titlul IV | pct. 36 -> repealed Art. 120 & Art. 120(7) (entire point implements repealed Art. 120!)
  { titleIdx := 4, pointDesig := mkDesig 36, active := true, target := mkDesig 120,
    normTextSha := 20395871939421058383093433829587979406576396020072699467113269535226748136192 },
  { titleIdx := 4, pointDesig := mkDesig 36, active := true, target := mkDesig 120, targetPara := mkDesig 7,
    normTextSha := 20395871939421058383093433829587979406576396020072699467113269535226748136192 },
  -- Titlul IV | pct. 37 -> repealed Art. 120^1 & Art. 120 (estimated tax payment + worked example!)
  { titleIdx := 4, pointDesig := mkDesig 37, active := true, target := mkDesig 120 1,
    normTextSha := 57475827985631116481920125801429255666996131398402250826817715842509711693204 },
  { titleIdx := 4, pointDesig := mkDesig 37, active := true, target := mkDesig 120,
    normTextSha := 57475827985631116481920125801429255666996131398402250826817715842509711693204 },
  -- Titlul IV | pct. 41 -> repealed Art. 120(3) (association contract registration)
  { titleIdx := 4, pointDesig := mkDesig 41, active := true, target := mkDesig 120, targetPara := mkDesig 3,
    normTextSha := 83443027513806656570716459407777165033400328283053828556578827214630766748549 },
  -- Titlul V | pct. 8 -> repealed Art. 120 (CAS filing via repealed Art. 120)
  { titleIdx := 5, pointDesig := mkDesig 8, active := true, target := mkDesig 120,
    normTextSha := 102336184912836039741990607211987968786616087360636080143526285208977883600543 },
  -- Titlul V | pct. 16 -> repealed Art. 120 (CASS filing via repealed Art. 120)
  { titleIdx := 5, pointDesig := mkDesig 16, active := true, target := mkDesig 120,
    normTextSha := 18862470253094878636972947140339679591191087588450794520989174188226958138977 }
]

/-- Historically anchored reference (NOT a defect): Titlul II | pct. 40^1 cites repealed Art. 27
    explicitly "in vigoare pana la data de 31 decembrie 2017, inclusiv". -/
def anchoredArt27NormRef : NormRef :=
  { titleIdx := 2, pointDesig := mkDesig 40 1, active := true, target := mkDesig 27,
    anchoredHistorical := true,
    normTextSha := 107682995317614145107279897923868265014389256165917515414627934855431779741368 }

/-- **6 operative** live active HG nr. 1/2016 references targeting REPEALED PARAGRAPHS of active
    Legea nr. 227/2015 articles (`68^1(9)`, `72(10)`, `123(3),(4)`, `146(5^1)`, `305(9)`). -/
def staleRepealedParaOperativeRefs : List NormRef := [
  { titleIdx := 4, pointDesig := mkDesig 7 1, active := true, target := mkDesig 68 1, targetPara := mkDesig 9,
    normTextSha := 95357515491541242167592148595162509037720515866486676458043992637675824294963 },
  { titleIdx := 4, pointDesig := mkDesig 11, active := true, target := mkDesig 72, targetPara := mkDesig 10,
    normTextSha := 55201468869397502795612521041725086875531186178950967148358622190516164962295 },
  { titleIdx := 4, pointDesig := mkDesig 39, active := true, target := mkDesig 123, targetPara := mkDesig 3,
    normTextSha := 90314090470947353425221765967820314876258085144082759293692293866669969660773 },
  { titleIdx := 4, pointDesig := mkDesig 39, active := true, target := mkDesig 123, targetPara := mkDesig 4,
    normTextSha := 90314090470947353425221765967820314876258085144082759293692293866669969660773 },
  { titleIdx := 5, pointDesig := mkDesig 6, active := true, target := mkDesig 146, targetPara := mkDesig 5 1,
    normTextSha := 114630625224078607164208389420388577190078881391512900776765434021294021919997 },
  { titleIdx := 7, pointDesig := mkDesig 79, active := true, target := mkDesig 305, targetPara := mkDesig 9,
    normTextSha := 105314639883150928585172754497318606573268553409104818502497343927972286113986 }
]

/-- **3 historical-context** repealed-paragraph references:
    - `Titlul II | pct. 33 -> Art. 48(5^2)` (newly recovered by complete `S_ALN` parsing, Opus N-2/N-5;
      historical 2017 context `"in cursul anului 2017"`, paragraph repealed 2018-01-01 by OUG 79/2017).
    - `Titlul IX | pct. 37 -> Art. 457(7),(8)` (historical 2016 building-tax example refs).
    Structurally repealed in the live 2026 Fiscal Code, but NOT operative current instructions. -/
def staleRepealedParaHistoricalRefs : List NormRef := [
  { titleIdx := 2, pointDesig := mkDesig 33, active := true, target := mkDesig 48, targetPara := mkDesig 5 2,
    normTextSha := 16705533441953524921598445285094746266183297697187043050142232942783847361866 },
  { titleIdx := 9, pointDesig := mkDesig 37, active := true, target := mkDesig 457, targetPara := mkDesig 7,
    normTextSha := 77333680721470160019723309316729810063571728608485319216301469413574250493550 },
  { titleIdx := 9, pointDesig := mkDesig 37, active := true, target := mkDesig 457, targetPara := mkDesig 8,
    normTextSha := 77333680721470160019723309316729810063571728608485319216301469413574250493550 }
]

/-- Certified sample of **9 structural hits** on repealed paragraphs of active Legea nr. 227/2015 articles
    from the complete 671-point / 1,848-ref HG corpus (`norme_cross_act_audit.json`):
    `6` operative live defects + `3` historical-context hits (`II/33 -> 48(5^2)` and `IX/37 -> 457(7),(8)`).
    (Letter-level repealed references lie outside `checkNormRef`'s article/paragraph scope.) -/
def staleRepealedParaNormRefs : List NormRef :=
  staleRepealedParaOperativeRefs ++ staleRepealedParaHistoricalRefs

/-- Certified sample of **6 verified live active HG nr. 1/2016 references targeting MISSING paragraphs**
    of active Legea nr. 227/2015 articles from the complete 671-point / 1,848-ref HG corpus
    (external-act citations are filtered into `external_act_refs` in the processed index):
    - `Titlul IV | pct. 7 -> Art. 298(6)`
    - `Titlul IV | pct. 26 -> Art. 101(8)`
    - `Titlul V | pct. 8 -> Art. 151(21)`
    - `Titlul V | pct. 16^1 -> Art. 151(22)`
    - `Titlul V | pct. 16^1 -> Art. 174(22)`
    - `Titlul VIII | pct. 126 -> Art. 336(9)` (newly recovered by complete `S_ALN` parsing, Opus N-2/N-5;
      `Art. 336` has numbered points, not numbered alineate!). -/
def missingParaNormRefs : List NormRef := [
  { titleIdx := 4, pointDesig := mkDesig 7, active := true, target := mkDesig 298, targetPara := mkDesig 6,
    normTextSha := 82830121040546569895912536213142702359405714541617902271840336750446809392277 },
  { titleIdx := 4, pointDesig := mkDesig 26, active := true, target := mkDesig 101, targetPara := mkDesig 8,
    normTextSha := 89092012909429269882951255391709051586657655406173771934359286872871768380797 },
  { titleIdx := 5, pointDesig := mkDesig 8, active := true, target := mkDesig 151, targetPara := mkDesig 21,
    normTextSha := 102336184912836039741990607211987968786616087360636080143526285208977883600543 },
  { titleIdx := 5, pointDesig := mkDesig 16 1, active := true, target := mkDesig 151, targetPara := mkDesig 22,
    normTextSha := 34532714453412634751221754721544417977340659370815763716732311858692801422186 },
  { titleIdx := 5, pointDesig := mkDesig 16 1, active := true, target := mkDesig 174, targetPara := mkDesig 22,
    normTextSha := 34532714453412634751221754721544417977340659370815763716732311858692801422186 },
  { titleIdx := 8, pointDesig := mkDesig 126, active := true, target := mkDesig 336, targetPara := mkDesig 9,
    normTextSha := 29423113269964672041520380687673615330262380138046963158562859434466028403281 }
]

/-- Kernel theorem: all 6 representative active-to-active HG 1/2016 links in `targetExistsActiveNormRefs`
    resolve `.ok` against live `corpus` (proving syntactic target existence/non-repeal only). -/
theorem target_exists_norm_refs_ok :
    targetExistsActiveNormRefs.length = 6 ∧
    targetExistsActiveNormRefs.all (fun r => checkNormRef corpus r == .ok) = true := by
  decide +kernel

/-- Regression theorem for Opus N-8: syntactic target-existence (`checkNormRef corpus r = .ok`) does
    **NOT** imply substantive legal validity! All 3 norms in `substantivelyConflictingNormRefs`
    (`Titlul III | pct. 1 -> Art. 47(1)`, `Titlul V | pct. 8 -> Art. 148(1)`, `Titlul V | pct. 16 -> Art. 170(1)`)
    pass `checkNormRef = .ok` on their live target IDs, even though `Titlul V | pct. 8` and `pct. 16`
    simultaneously cite repealed `Art. 120` (certified `.staleTargetsRepealedArticle`) and `Titlul III | pct. 1`
    applies stale `Art. 53` / EUR 500k rules instead of live `Art. 54(1)` / EUR 100k! -/
theorem target_exists_does_not_imply_substantive_validity :
    substantivelyConflictingNormRefs.length = 3 ∧
    substantivelyConflictingNormRefs.all (fun r => checkNormRef corpus r == .ok) = true ∧
    checkNormRef corpus
      { titleIdx := 5, pointDesig := mkDesig 8, active := true, target := mkDesig 120,
        normTextSha := 102336184912836039741990607211987968786616087360636080143526285208977883600543 }
      = .staleTargetsRepealedArticle (mkDesig 120) ∧
    checkNormRef corpus
      { titleIdx := 5, pointDesig := mkDesig 16, active := true, target := mkDesig 120,
        normTextSha := 18862470253094878636972947140339679591191087588450794520989174188226958138977 }
      = .staleTargetsRepealedArticle (mkDesig 120) := by
  decide +kernel

/-- Kernel theorem (`BUG-4` closure): all **18** certified live stale HG 1/2016 article references in
    `staleRepealedArticleNormRefs` (including the 18th hit `Titlul II | pct. 4^1 -> Art. 18^3(11)`, `HG-STALE-ART-04`)
    are certified `.staleTargetsRepealedArticle` directly against live `RoFiscal.Generated.CF.corpus`. -/
theorem certified_18_stale_repealed_article_norm_refs :
    staleRepealedArticleNormRefs.length = 18 ∧
    staleRepealedArticleNormRefs.all
      (fun r => checkNormRef corpus r == .staleTargetsRepealedArticle r.target) = true := by
  decide +kernel

/-- Compatibility alias retained for existing catalog pointers (`certified_18_stale_repealed_article_norm_refs`
    certifies all 18 hits including `Art. 18^3(11)`). -/
theorem certified_17_stale_article_defects_verified :
    17 ≤ staleRepealedArticleNormRefs.length ∧
    staleRepealedArticleNormRefs.all
      (fun r => checkNormRef corpus r == .staleTargetsRepealedArticle r.target) = true := by
  decide +kernel

/-! ### Substantive Conflict Witnesses (`BUG-7` closure: Norme Rule Output vs Live 2026 Gold Engines) -/

/-- **Substantive Conflict Witness `HG-CONFLICT-01` (`Titlul III | pct. 1` vs live 2026 `TitleII_III`)**:
    Under HG 1/2016 `Titlul III | pct. 1` (stale EUR 500,000 threshold at 2025-12-31 BNR `5.0985` = `2,549,250 lei`),
    an SRL with `1,500,000 lei` (`150,000,000 bani`) accounting turnover is **eligible** (`true`).
    Under live 2026 `TitleII_III.evalMicroEligibility` (`Art. 47(1)(c)` EUR 100,000 = `509,850 lei` &
    `Art. 54(1)` accounting turnover), the same SRL is **ineligible** (`false`), proving `normOutput ≠ live2026Output`! -/
theorem hg_conflict_01_substantive_witness :
    let bnr2025Dec31 : BnrRate := { ron4 := 50985, pos := by omega }
    let turnoverBani : Nat := 150000000 -- 1,500,000 lei
    let normOutput : Bool := decide (turnoverBani ≤ 5 * eur100kInBani bnr2025Dec31)
    let facts : RoFiscal.Articles.TitleII_III.MicroFacts :=
      { entityId := 1
        isRomanianLegalPerson := true
        optedIn := true
        contracts := [.fullTimeEmploymentContract]
        minimumWageBani := 405000
        route := .annual 2026 false true true (some (ymd 2026 3 31))
        linkedGraph := { nodes := [{ id := 1, kind := .romanianLegalPerson, turnoverBani := turnoverBani }],
                         controls := [], pfaLinks := [] }
        bnrClosePrevFiscalYear := some bnr2025Dec31 }
    let live2026Output : Option Bool :=
      match RoFiscal.Articles.TitleII_III.evalMicroEligibility facts with
      | .value .eligible => some true
      | .value (.ineligible _) => some false
      | _ => none
    normOutput = true ∧
    live2026Output = some false ∧
    some normOutput ≠ live2026Output := by
  decide +kernel

/-- **Substantive Conflict Witness `HG-CONFLICT-02` (`Titlul V | pct. 8` vs live 2026 `Art135_150_Cas`)**:
    Under HG 1/2016 `Titlul V | pct. 8` (single 12-MW CAS floor tied to repealed `Art. 120` estimated income,
    missing the 24-MW floor), a PFA with `100,000 lei` (`10,000,000 bani`) net income in 2026 (`mw = 4,050 lei`,
    `24 MW = 97,200 lei`) faces a minimum statutory CAS of `25% × 12 MW = 12,150 lei` (`1,215,000 bani`).
    Under live 2026 `RoFiscal.Articles.Art135_150_Cas.minDueExact` (`Art. 148(2)(b)` 24-MW floor), the exact same PFA owes
    **`24,300 lei`** (`2,430,000 bani`), proving `normOutput ≠ live2026Output`! -/
theorem hg_conflict_02_substantive_witness :
    let mwBani : Bani := 405000
    let normOutputExactBani : Rat := ((12 * mwBani : Int) : Rat) * ((25 : Rat) / 100) -- 1,215,000 bani (12,150 lei)
    let liveOutputExactBani : Rat := RoFiscal.Articles.Art135_150_Cas.minDueExact mwBani 10000000
    normOutputExactBani = 1215000 ∧
    liveOutputExactBani = 2430000 ∧
    normOutputExactBani ≠ liveOutputExactBani := by
  decide +kernel

/-- **Substantive Conflict Witness `HG-CONFLICT-03` (`Titlul V | pct. 16` vs live 2026 `Art153_183_Cass`)**:
    Under HG 1/2016 `Titlul V | pct. 16` (flat 12-MW estimated CASS tied to repealed `Art. 120`), annual CASS
    above the 12-MW threshold is flat `10% × 12 MW = 4,860 lei` (`486,000 bani`).
    Live 2026 `RoFiscal.Articles.Art153_183_Cass` contradicts this on BOTH buckets:
    1. Independent activity (`Art. 170(1)` + `Art. 174(6)` 6–72 MW realised net): `200,000 lei` PFA net yields
       **`20,000 lei`** (`2,000,000 bani`) CASS, NOT `4,860 lei` (`486,000 ≠ 2,000,000`)!
    2. Bucket B `lit. c)–h)` rental income (`Art. 170(3)` 6/12/24 MW bands): `100,000 lei` net rent (`≥ 24 MW`)
       yields **`9,720 lei`** (`972,000 bani`) CASS, NOT `4,860 lei` (`486,000 ≠ 972,000`)! -/
theorem hg_conflict_03_substantive_witness :
    let mwBani : Bani := 405000
    let normOutputExactBani : Rat := ((12 * mwBani : Int) : Rat) * ((10 : Rat) / 100) -- 486,000 bani (4,860 lei)
    let liveBucketAOutputExactBani : Rat :=
      RoFiscal.Articles.Art153_183_Cass.cassRate.exactBani
        (RoFiscal.Articles.Art153_183_Cass.pfaBaseForYear 2026 405000 20000000 false)
    let liveBucketBOutputExactBani : Rat :=
      RoFiscal.Articles.Art153_183_Cass.cassRate.exactBani
        (RoFiscal.Articles.Art153_183_Cass.bandBase mwBani 10000000)
    normOutputExactBani = 486000 ∧
    liveBucketAOutputExactBani = 2000000 ∧
    normOutputExactBani ≠ liveBucketAOutputExactBani ∧
    liveBucketBOutputExactBani = 972000 ∧
    normOutputExactBani ≠ liveBucketBOutputExactBani := by
  decide +kernel

/-- Kernel theorem: Titlul II | pct. 40^1 -> Art. 27 is `.okAnchoredHistorical` because of its explicit
    historical anchor ("in vigoare pana la 31.12.2017"), whereas an unanchored copy fails as repealed. -/
theorem anchored_art27_vs_unanchored :
    checkNormRef corpus anchoredArt27NormRef = .okAnchoredHistorical ∧
    checkNormRef corpus { anchoredArt27NormRef with anchoredHistorical := false }
      = .staleTargetsRepealedArticle (mkDesig 27) := by
  decide +kernel

/-- Kernel theorem: all 9 certified structural hits targeting repealed paragraphs of active CF articles
    (`6` operative + `3` historical-context hits including newly recovered `II/33 -> 48(5^2)`) are
    certified `.staleTargetsRepealedParagraph` directly against live `RoFiscal.Generated.CF.corpus`. -/
theorem certified_9_stale_para_defects_verified :
    staleRepealedParaOperativeRefs.length = 6 ∧
    staleRepealedParaHistoricalRefs.length = 3 ∧
    staleRepealedParaNormRefs.length = 9 ∧
    staleRepealedParaNormRefs.all
      (fun r => checkNormRef corpus r == .staleTargetsRepealedParagraph r.target r.targetPara) = true := by
  decide +kernel

/-- Kernel theorem: all 6 certified live active HG 1/2016 references targeting missing paragraphs of active
    Fiscal Code articles (`IV/7 → 298(6)`, `IV/26 → 101(8)`, `V/8 → 151(21)`, `V/16^1 → 151(22)`,
    `V/16^1 → 174(22)`, and newly recovered `VIII/126 → 336(9)`) are certified `.danglingMissingParagraph`
    directly against live `corpus`! -/
theorem certified_6_missing_para_defects_verified :
    missingParaNormRefs.length = 6 ∧
    missingParaNormRefs.all
      (fun r => checkNormRef corpus r == .danglingMissingParagraph r.target r.targetPara) = true := by
  decide +kernel

/-- Combined certified paragraph-level sample from the complete 671-point / 1,848-ref HG corpus:
    `6` operative + `3` historical repealed-paragraph hits (`9` total) + `6` missing-paragraph hits
    = **`15` certified paragraph-level hits** against live `RoFiscal.Generated.CF.corpus`
    (sub-paragraph letter checks are outside `checkNormRef` scope). -/
theorem paragraph_level_defect_sample_verified :
    staleRepealedParaOperativeRefs.length + staleRepealedParaHistoricalRefs.length = 9 ∧
    staleRepealedParaNormRefs.length + missingParaNormRefs.length = 15 := by
  decide +kernel

/-- Negative control #1: a fabricated reference to nonexistent Art. 999 is caught as `.danglingMissingArticle`. -/
theorem missing_article_detected :
    checkNormRef corpus
      { titleIdx := 1, pointDesig := mkDesig 1, active := true, target := mkDesig 999, normTextSha := 0 }
      = .danglingMissingArticle (mkDesig 999) := by
  decide +kernel

/-- Negative control #2 (Astra BUG 3): fabricated `Art. 17(99)` — where `Art. 17` is an active,
    UNNUMBERED article (`numberedParas = false`) — MUST return `.danglingMissingParagraph`, NOT `.ok`! -/
theorem unnumbered_article_para_ref_detected :
    (Corpus.findArticle corpus (mkDesig 17)).map (fun a => (a.repealed, a.numberedParas)) = some (false, false) ∧
    checkNormRef corpus
      { titleIdx := 0, pointDesig := 0, active := true,
        target := mkDesig 17, targetPara := mkDesig 99, normTextSha := 0 }
      = .danglingMissingParagraph (mkDesig 17) (mkDesig 99) ∧
    checkNormRef corpus
      { titleIdx := 0, pointDesig := 0, active := true,
        target := mkDesig 17, targetPara := mkDesig 99, normTextSha := 0 }
      ≠ .ok := by
  decide +kernel

/-- Regression theorem for Astra D6 (never-operative eliminated paragraph `Art. 45(24)`):
    an active HG 1/2016 reference targeting `Art. 45(24)` (`target := 4500`, `targetPara := 2400`)
    MUST return `.danglingEliminatedParagraph 4500 2400` and NEVER `.ok`! -/
theorem methodological_norms_reg_d6_art45_24_eliminated_rejected :
    let r : NormRef :=
      { titleIdx := 2, pointDesig := mkDesig 1, active := true,
        target := 4500, targetPara := 2400, normTextSha := 0 }
    checkNormRef corpus r = .danglingEliminatedParagraph 4500 2400 ∧
    checkNormRef corpus r ≠ .ok := by
  decide +kernel

/-! ## 2. Hierarchy-of-Norms Invariant (Art. 108 Constitutia Romaniei / Legea 24/2000 Art. 77)

NOTE on scope (Astra BUG 4): `NormRespectsHierarchy` tests the two directional implications on
modeled predicates (no added burden; no removed exemption). It is a sound falsification test for
added burdens and removed benefits on the simplified predicates below, NOT a complete certification
of legal conformity (e.g., an empty norm imposing nothing and exempting everything trivially satisfies
both implications; exact bidirectional equivalence is tested by `NormMatchesStatute`).
-/

/-- Constitutional hierarchy-of-norms directional test for secondary legislation (HG nr. 1/2016)
    relative to primary statute (Legea nr. 227/2015):
    - `norm_adds_no_obligation`: secondary norms cannot impose a tax obligation absent from primary law.
    - `norm_removes_no_exemption`: secondary norms cannot remove or restrict a statutory exemption. -/
structure NormRespectsHierarchy {α : Type}
    (StatuteObligation NormRule : α → Prop)
    (StatuteExemption NormExemption : α → Prop) : Prop where
  norm_adds_no_obligation : ∀ x, NormRule x → StatuteObligation x
  norm_removes_no_exemption : ∀ x, StatuteExemption x → NormExemption x

/-- Exact bidirectional conformance: secondary legislation neither over-imposes nor unlawfully exempts
    beyond primary law on the modeled predicate. -/
structure NormMatchesStatute {α : Type}
    (StatuteObligation NormRule : α → Prop) : Prop where
  iff_obligation : ∀ x, NormRule x ↔ StatuteObligation x

/-- Core theorem `norm_adds_no_condition`: when an implementing norm restricts a statutory exemption
    `StatuteExemption x` by conjoining an extra condition `ExtraCond x`, hierarchy-of-norms compliance
    holds if and only if `ExtraCond` is already implied by `StatuteExemption` (adds zero new restriction!). -/
theorem norm_adds_no_condition {α : Type}
    (StatuteObligation : α → Prop)
    (StatuteExemption ExtraCond : α → Prop) :
    NormRespectsHierarchy StatuteObligation StatuteObligation
      StatuteExemption (fun x => StatuteExemption x ∧ ExtraCond x) ↔
    (∀ x, StatuteExemption x → ExtraCond x) := by
  constructor
  · intro h x hEx
    exact (h.norm_removes_no_exemption x hEx).2
  · intro hImp
    exact ⟨fun _ hOb => hOb, fun x hEx => ⟨hEx, hImp x hEx⟩⟩

/-- Simplified predicate witness for Art. 22 reinvested-profit cap (`min(eligibleInvestment, grossAccountingProfit) > 0`):
    models the existence of a positive qualifying reinvested amount (`0 < min eligibleInvestment grossAccountingProfit`,
    subject to the statutory profit-tax cap). -/
structure ReinvestedCase where
  taxableProfit : Nat
  grossAccountingProfit : Nat
  eligibleInvestment : Nat
deriving DecidableEq, Repr

def statuteReinvestedExempt (c : ReinvestedCase) : Prop :=
  0 < min c.eligibleInvestment c.grossAccountingProfit

def statuteProfitTaxDue (c : ReinvestedCase) : Prop :=
  0 < c.taxableProfit

def normReinvestedExempt (c : ReinvestedCase) : Prop :=
  0 < min c.eligibleInvestment c.grossAccountingProfit

def normProfitTaxDue (c : ReinvestedCase) : Prop :=
  0 < c.taxableProfit

theorem lawful_reinvested_profit_norm_respects_hierarchy :
    NormRespectsHierarchy statuteProfitTaxDue normProfitTaxDue
      statuteReinvestedExempt normReinvestedExempt :=
  ⟨fun _ h => h, fun _ h => h⟩

/-- Ultra-vires / stale norm violation #1 (simplified corpus-existence model): active HG 1/2016
    `Titlul IV | pct. 36` asserts a filing regime rooted in `Art. 120`, but live
    `corpus.findArticle (mkDesig 120)` certifies `Art. 120` is repealed! -/
def statuteArt120Obligation (c : Corpus) (_taxpayerId : Nat) : Prop :=
  match c.findArticle (mkDesig 120) with
  | some a => a.repealed = false
  | none => False

def hgPct36Art120Obligation (_taxpayerId : Nat) : Prop := True

theorem stale_art120_norm_violates_hierarchy :
    ¬ NormRespectsHierarchy (statuteArt120Obligation corpus) hgPct36Art120Obligation
        (fun _ => False) (fun _ => False) := by
  intro h
  have hStat : statuteArt120Obligation corpus 0 := h.norm_adds_no_obligation 0 trivial
  have hRep : (Corpus.findArticle corpus (mkDesig 120)).map (·.repealed) = some true := by
    decide +kernel
  unfold statuteArt120Obligation at hStat
  cases hfind : Corpus.findArticle corpus (mkDesig 120) with
  | none =>
      rw [hfind] at hRep
      contradiction
  | some a =>
      rw [hfind] at hStat hRep
      simp only [Option.map_some, Option.some.injEq] at hRep
      simp only [hRep] at hStat
      contradiction

/-- Ultra-vires / stale norm violation #2 (IMCA 1% vs FY 2026 Art. 18^1 alin. (16) 0.5%):
    HG 1/2016 Titlul II | pct. 4^1 Exemplul 1 imposes IMCA top-up whenever `1% * base > compProfitTax`,
    whereas live 2026 Art. 18^1(16) imposes IMCA only when `0.5% * base > compProfitTax`.
    Witness: HG's own Exemplul 1 (`base = 670,000`, `compProfitTax = 4,300` mii lei)! -/
structure ImcaCase where
  turnoverBase : Nat     -- VT - Vs - I - A (mii lei)
  compProfitTax : Nat    -- profit tax for comparison (mii lei)
deriving DecidableEq, Repr

def statuteImcaTriggered (c : ImcaCase) : Prop :=
  c.compProfitTax * 200 < c.turnoverBase     -- equivalent to compProfitTax < 0.5% * turnoverBase

def hgNormImca1PctTriggered (c : ImcaCase) : Prop :=
  c.compProfitTax * 100 < c.turnoverBase     -- equivalent to compProfitTax < 1% * turnoverBase

theorem stale_imca_1pct_norm_violates_hierarchy :
    ¬ NormRespectsHierarchy statuteImcaTriggered hgNormImca1PctTriggered
        (fun c => ¬ statuteImcaTriggered c) (fun c => ¬ hgNormImca1PctTriggered c) := by
  intro h
  have hHg : hgNormImca1PctTriggered ⟨670000, 4300⟩ := by
    unfold hgNormImca1PctTriggered
    decide +kernel
  have hStat : statuteImcaTriggered ⟨670000, 4300⟩ := h.norm_adds_no_obligation ⟨670000, 4300⟩ hHg
  have hNotStat : ¬ statuteImcaTriggered ⟨670000, 4300⟩ := by
    unfold statuteImcaTriggered
    decide +kernel
  exact hNotStat hStat

/-- Stale threshold mismatch #3 (Microenterprise 500,000 EUR vs live 2026 Art. 47(1)(c) 100,000 EUR):
    HG 1/2016 Titlul III | pct. 1 Exemplul 2 (`1,500,000 lei` at illustrative `5 lei/EUR`, or
    `509,850 lei` at actual 2025-12-31 BNR `5.0985`) fails `NormMatchesStatute`. -/
def statuteMicroEligible (revLei : Nat) : Prop := revLei ≤ 509850
def hgNormMicroStaleEligible (revLei : Nat) : Prop := revLei ≤ 2500000

theorem stale_micro_500k_norm_fails_statute_match :
    ¬ NormMatchesStatute statuteMicroEligible hgNormMicroStaleEligible := by
  intro h
  have hIff := (h.iff_obligation 1500000).mp (by unfold hgNormMicroStaleEligible; omega)
  unfold statuteMicroEligible at hIff
  omega

/-! ## 3. Official HG nr. 1/2016 Worked Examples (`"Exemplu:"`) — Kernel-Verified -/

/-- Provenance record for an official worked example verbatim from `hg_1_2016_norme.json`.
    `arithmeticMatches2026` flags whether the numerical tax/exemption computation matches 2026
    statute under the stated assumptions (see individual docstrings for prose/assumption caveats,
    such as Example #9's outdated accelerated-depreciation sentence vs FY 2026 `Art. 22(9)`). -/
structure WorkedExampleMeta where
  auditIndex : Nat             -- 1..111 index in `hg_1_2016_norme.json`
  titleIdx : Nat               -- Titlul I..X
  pointDesig : Desig           -- parent point designation
  targetArt : ArtKey           -- primary Legea 227/2015 article illustrated
  arithmeticMatches2026 : Bool -- true iff numerical calculation matches 2026 statute under stated assumptions
  exampleTextSha : Nat         -- 256-bit Nat SHA-256 of verbatim example text
deriving DecidableEq, Repr

/-! ### Part A: Four Official HG 1/2016 Worked Examples Whose Arithmetic Matches 2026 Statute -/

/-- Example #9: Titlul II | Cap. II, Sect. 3 (pct. 11, Art. 22), Exemplul 1.
    **Scope clarification (Astra audit)**: the arithmetic (`11,200 lei` exempt tax, `3,500 lei` 5%
    legal reserve, `66,500 lei` net reserve allocation) matches FY 2026 under `Art. 22(1)-(5)`.
    HOWEVER, the HG example text's final sentence denying accelerated depreciation for the acquired
    equipment **conflicts with live FY 2026 `Art. 22(9)`**, which expressly permits accelerated
    depreciation for eligible subgroup 2.1 technological equipment/computers! -/
def metaEx9ReinvestedProfit : WorkedExampleMeta :=
  { auditIndex := 9, titleIdx := 2, pointDesig := mkDesig 11, targetArt := mkDesig 22,
    arithmeticMatches2026 := true,
    exampleTextSha := 63081449737168407809079861478793703236254094100166227584375270496767023430365 }

theorem ex9_reinvested_profit_2026_valid :
    let taxableProfit : Bani := 60000000     -- 600,000 lei
    let grossAccProfit : Bani := 50000000    -- 500,000 lei
    let equipmentCost : Bani := 7000000      -- 70,000 lei
    let rate16 : Rate := { num := 16, den := 100, den_pos := by omega }
    let rate5  : Rate := { num := 5,  den := 100, den_pos := by omega }
    equipmentCost ≤ grossAccProfit ∧
    rate16.exactLei taxableProfit = (96000 : Rat) ∧
    rate16.exactLei equipmentCost = (11200 : Rat) ∧
    rate5.exactLei equipmentCost = (3500 : Rat) ∧
    (70000 : Rat) - rate5.exactLei equipmentCost = (66500 : Rat) := by
  decide +kernel

/-- Example #16: Titlul III | pct. 1 (Art. 47 alin. (1^1)), Exemplul 1.
    Microenterprise linked enterprises direct & indirect participation chains (> 25%, valid in 2026). -/
def metaEx16MicroLinkedChains : WorkedExampleMeta :=
  { auditIndex := 16, titleIdx := 3, pointDesig := mkDesig 1, targetArt := mkDesig 47,
    arithmeticMatches2026 := true,
    exampleTextSha := 70780673693857185783569548485806274327700153145965383460463546076153765693800 }

theorem ex16_micro_linked_holdings_2026_valid :
    let threshold : Rat := (25 : Rat) / 100
    let pj2Direct : Rat := (70 : Rat) / 100
    let pj3Indirect : Rat := ((70 : Rat) / 100) * ((50 : Rat) / 100)
    let pj4Indirect : Rat := ((70 : Rat) / 100) * ((50 : Rat) / 100) * ((60 : Rat) / 100)
    let pj4Total : Rat := ((20 : Rat) / 100) + pj4Indirect
    pj2Direct > threshold ∧
    pj3Indirect = (35 : Rat) / 100 ∧ pj3Indirect > threshold ∧
    pj4Indirect = (21 : Rat) / 100 ∧
    pj4Total = (41 : Rat) / 100 ∧ pj4Total > threshold := by
  decide +kernel

/-- Example #21: Titlul IV | pct. 46 (Art. 131 & Art. 66), Exemplul 2.
    Malta foreign interest tax credit (historical FX 4.5682, 10% RO interest tax & Art. 66
    half-down rounding of 1,370.50 -> 1,370 lei; real filing requires actual year average FX,
    treaty eligibility, and foreign-tax evidence). -/
def metaEx21ForeignInterestCredit : WorkedExampleMeta :=
  { auditIndex := 21, titleIdx := 4, pointDesig := mkDesig 46, targetArt := mkDesig 131,
    arithmeticMatches2026 := true,
    exampleTextSha := 3098755183169818425107180920161332787694881930868565752913012268710865364396 }

theorem ex21_foreign_interest_credit_2026_valid :
    -- 3,000 EUR interest, 5% Malta treaty withholding = 150 EUR, historical BNR average 4.5682 RON/EUR
    let grossBaniExact : Rat := (3000 : Rat) * (45682 : Rat) / 100       -- 1,370,460 bani = 13,704.60 lei
    let grossRoundedBani : Int := roundArt66HalfDownRat grossBaniExact    -- 1,370,500 bani = 13,705 lei
    let rate10 : Rate := { num := 10, den := 100, den_pos := by omega }
    let roTaxExactBani : Rat := rate10.exactBani grossRoundedBani         -- 137,050 bani = 1,370.50 lei
    let roTaxArt66Bani : Int := roundArt66HalfDownRat roTaxExactBani      -- 137,000 bani = 1,370 lei (50 bani dropped!)
    let maltaTaxExactBani : Rat := (150 : Rat) * (45682 : Rat) / 100      -- 68,523 bani = 685.23 lei
    let maltaTaxRoundedBani : Int := roundArt66HalfDownRat maltaTaxExactBani -- 68,500 bani = 685 lei
    let creditBani : Int := min maltaTaxRoundedBani roTaxArt66Bani
    let residualDueBani : Int := roTaxArt66Bani - creditBani
    grossRoundedBani = 1370500 ∧
    roTaxExactBani = (137050 : Rat) ∧
    roTaxArt66Bani = 137000 ∧
    maltaTaxRoundedBani = 68500 ∧
    creditBani = 68500 ∧
    residualDueBani = 68500 := by
  decide +kernel

/-- Example #82: Titlul VII | pct. 79 (Art. 305 alin. (2), (4), (5)), Exemplul nr. 1.
    20-year capital goods VAT negative adjustment on exempt building sale (14/20 in 2016 = 3.5M lei;
    live Art. 305(5)(a) preserves the one-time remaining-period rule; selling in 2026 leaves 4/20 = 1M lei). -/
def metaEx82VatCapitalGoodsAdj : WorkedExampleMeta :=
  { auditIndex := 82, titleIdx := 7, pointDesig := mkDesig 79, targetArt := mkDesig 305,
    arithmeticMatches2026 := true,
    exampleTextSha := 103544910553981512639432575042900363874277049124668277526233729205365679710612 }

theorem ex82_vat_capital_goods_adj_2026_valid :
    let initialVatDeductedLei : Rat := 5000000
    let adjPeriodYears : Nat := 20
    let remainingYears2016 : Nat := 2029 - 2016 + 1
    let negativeAdj2016Lei : Rat := initialVatDeductedLei * (remainingYears2016 : Rat) / (adjPeriodYears : Rat)
    let remainingYears2026 : Nat := 2029 - 2026 + 1
    let negativeAdj2026Lei : Rat := initialVatDeductedLei * (remainingYears2026 : Rat) / (adjPeriodYears : Rat)
    remainingYears2016 = 14 ∧
    negativeAdj2016Lei = (3500000 : Rat) ∧
    remainingYears2026 = 4 ∧
    negativeAdj2026Lei = (1000000 : Rat) := by
  decide +kernel

/-! ### Part B: Four Official HG 1/2016 Worked Examples with STALE PRE-2026 Rates/Thresholds -/

/-- Example #5: Titlul II | pct. 4^1 (Art. 18^1), Exemplul 1 — STALE 1% IMCA vs 2026 Art. 18^1(16) 0.5%!
    All amounts in **thousands of lei (mii lei)**. Note: `4,300` is the Art. 18^1(5) comparison amount;
    once FY 2026 0.5% IMCA (`3,350 < 4,300`) flips back to the ordinary profit-tax branch, the ordinary
    settlement must also deduct the example's stated `2,000` reinvestment exemption. -/
def metaEx5ImcaStale1Pct : WorkedExampleMeta :=
  { auditIndex := 5, titleIdx := 2, pointDesig := mkDesig 4 1, targetArt := mkDesig 18 1,
    arithmeticMatches2026 := false,
    exampleTextSha := 85098441643058148204118932945484152321602668673516859593072493323417941494185 }

theorem ex5_imca_stale_1pct_vs_2026_half_pct :
    -- All amounts in mii lei verbatim from HG 1/2016 Titlul II pct. 4^1 Exemplul 1
    let vt : Int := 150000 + 250000 + 300000 + 30000 + 15000 + 25000 + 12000
    let vs : Int := 30000 + 15000 + 25000 + 12000
    let iVal : Int := 14000
    let aVal : Int := 16000
    let imcaBase : Int := vt - vs - iVal - aVal
    let rate16 : Rate := { num := 16, den := 100, den_pos := by omega }
    let rateStale1 : Rate := { num := 1, den := 100, den_pos := by omega }
    let rate2026Half : Rate := { num := 5, den := 1000, den_pos := by omega }
    let profitTax : Rat := rate16.exactBani 30000
    let sponsorship : Rat := 500
    let compProfitTax : Rat := profitTax - sponsorship
    let imcaStale : Rat := rateStale1.exactBani imcaBase
    let imca2026 : Rat := rate2026Half.exactBani imcaBase
    vt = 782000 ∧ vs = 82000 ∧ imcaBase = 670000 ∧
    compProfitTax = 4300 ∧
    -- HG 1/2016 stale 1% -> IMCA 6,700 > 4,300 -> pays IMCA minus sponsorship = 6,200 mii lei
    imcaStale = 6700 ∧ imcaStale > compProfitTax ∧ (imcaStale - sponsorship = 6200) ∧
    -- Live 2026 Art. 18^1(16) 0.5% -> IMCA 3,350 < 4,300 -> regime FLIPS off IMCA!
    imca2026 = 3350 ∧ imca2026 < compProfitTax := by
  decide +kernel

/-- Example #17: Titlul III | pct. 1 (Art. 47(1)(c) & (1^1)(d)), Exemplul 2 — STALE 500,000 EUR vs 2026 100,000 EUR!
    **Explicit `Art. 54(1)` accounting-turnover assumption (Astra audit)**:
    - The HG source text classifies company revenues under `Art. 53`, whereas live FY 2026 `Art. 54(1)`
      (as amended by OUG 8/2026) requires **accounting turnover (`cifra de afaceri`)** for the company's
      `Art. 47(1)(c)` test, cumulated with the linked PFA's receipts under `Art. 47(1^1)(d)`.
    - Assuming the company's `1,000,000 lei` is qualifying `Art. 54(1)` accounting turnover, cumulated
      `1,500,000 lei` (`1,000,000 + 500,000`) exceeds BOTH the illustrative `5.0000` ceiling (`500,000 lei`)
      AND the actual 2025-12-31 BNR `5.0985 RON/EUR` ceiling (**`509,850 lei`**)!
    - Contrast witness: if the company's `1,000,000 lei` receipts lay OUTSIDE `Art. 54(1)` accounting
      turnover (`0 lei` accounting turnover + `500,000 lei` PFA receipts = `500,000 lei`), the company
      PASSES the actual 2025-12-31 BNR ceiling (`500,000 ≤ 509,850 lei`)! -/
def metaEx17MicroStale500k : WorkedExampleMeta :=
  { auditIndex := 17, titleIdx := 3, pointDesig := mkDesig 1, targetArt := mkDesig 47,
    arithmeticMatches2026 := false,
    exampleTextSha := 5779728489796524674747938992903717596749867116519655566089047821549243980425 }

theorem ex17_micro_linked_stale_500k_vs_2026_100k :
    let pjAccountingTurnoverBani : Nat := 100000000  -- 1,000,000 lei (assumed Art. 54(1) cifra de afaceri)
    let pfaRevBani : Nat := 50000000                 -- 500,000 lei (Art. 47(1^1)(d) PFA receipts)
    let totalLinkedBani : Nat := pjAccountingTurnoverBani + pfaRevBani
    let bnr5 : BnrRate := { ron4 := 50000, pos := by omega }         -- illustrative 5.0000 RON/EUR
    let bnr2025Dec31 : BnrRate := { ron4 := 50985, pos := by omega } -- actual 2025-12-31 BNR 5.0985 RON/EUR
    let ceilingIllustrativeBani : Nat := eur100kInBani bnr5          -- 500,000 lei = 50,000,000 bani
    let ceilingReal2026Bani : Nat := eur100kInBani bnr2025Dec31      -- 509,850 lei = 50,985,000 bani
    let ceilingStale500kIllustrativeBani : Nat := 5 * ceilingIllustrativeBani -- 2,500,000 lei
    let ceilingStale500kRealBani : Nat := 5 * ceilingReal2026Bani             -- 2,549,250 lei
    totalLinkedBani = 150000000 ∧
    ceilingIllustrativeBani = 50000000 ∧
    ceilingReal2026Bani = 50985000 ∧
    -- HG 1/2016 stale 500k EUR: ELIGIBLE under both illustrative and real 2025-12-31 BNR rates
    decide (totalLinkedBani ≤ ceilingStale500kIllustrativeBani) = true ∧
    decide (totalLinkedBani ≤ ceilingStale500kRealBani) = true ∧
    -- Live 2026 Art. 47(1)(c) 100k EUR (under Art. 54(1) accounting-turnover assumption): DISQUALIFIED!
    decide (totalLinkedBani ≤ ceilingIllustrativeBani) = false ∧
    decide (totalLinkedBani ≤ ceilingReal2026Bani) = false ∧
    -- Contrast: if 1M company receipts are outside Art. 54(1) accounting turnover (0 + 500k PFA <= 509,850): ELIGIBLE!
    decide (pfaRevBani ≤ ceilingReal2026Bani) = true := by
  decide +kernel

/-- Example #20: Titlul IV | pct. 46 (Art. 131 & Art. 97(7)), Exemplul 1 — STALE 5% dividend tax vs 2026 16%!
    Counterfactual fixes the example's historical FX (`4.5682`) and treaty facts; a real 2026
    assessment requires the distribution date (`Legea 141/2025 Art. VII(1)(c)`) and actual annual average FX. -/
def metaEx20DividendStale5Pct : WorkedExampleMeta :=
  { auditIndex := 20, titleIdx := 4, pointDesig := mkDesig 46, targetArt := mkDesig 131,
    arithmeticMatches2026 := false,
    exampleTextSha := 25737941233772418472754235987917246171644090450972341119550410046195827639861 }

theorem ex20_foreign_dividend_stale_5pct_vs_2026_16pct :
    -- 5,000 EUR Czech dividend, 10% treaty tax = 500 EUR, BNR average 4.5682 RON/EUR
    let grossBani : Int := 2284100           -- 5,000 * 4.5682 = 22,841.00 lei exact!
    let czechTaxExactBani : Rat := (500 : Rat) * (45682 : Rat) / 100 -- 228,410 bani = 2,284.10 lei
    let czechTaxRoundedBani : Int := roundArt66HalfDownRat czechTaxExactBani -- 228,400 bani = 2,284 lei
    let rateStale5 : Rate := { num := 5, den := 100, den_pos := by omega }
    let rate2026_16 : Rate := { num := 16, den := 100, den_pos := by omega }
    let roTaxStale5Bani : Int := roundArt66HalfDownRat (rateStale5.exactBani grossBani)  -- 1,142.05 -> 1,142 lei
    let roTax2026Bani : Int := roundArt66HalfDownRat (rate2026_16.exactBani grossBani)   -- 3,654.56 -> 3,655 lei
    let dueStaleBani : Int := roTaxStale5Bani - min czechTaxRoundedBani roTaxStale5Bani
    let due2026Bani : Int := roTax2026Bani - min czechTaxRoundedBani roTax2026Bani
    czechTaxRoundedBani = 228400 ∧
    roTaxStale5Bani = 114200 ∧
    dueStaleBani = 0 ∧       -- HG 1/2016 stale 5% conclusion: 0 lei due in Romania!
    roTax2026Bani = 365500 ∧
    due2026Bani = 137100 := by -- Live 2026 Art. 97(7) 16%: 1,371 lei DUE in Romania!
  decide +kernel

/-- Example #52: Titlul VII | Cap. VII, Sect. 1 (pct. 31, Art. 286 & Art. 291), Exemplul nr. 2 —
    STALE 20%/9% VAT rates vs live 2026 Art. 291(1)-(2):
    Because HG 1/2016 does not identify the second (formerly 9%) product, BOTH live 2026 outcomes are proved:
    1. If the second product retains the `11%` reduced rate: `378 + 495` = **`873 lei`** (`+108 lei` vs `765 lei`).
    2. If the second product was reclassified to the `21%` standard rate: `378 + 945` = **`1,323 lei`** (`+558 lei` vs `765 lei`)!
    In either case, the 10% invoice discount still reduces each product's taxable base proportionally (`Art. 286(4)(a)`). -/
def metaEx52VatStale20And9 : WorkedExampleMeta :=
  { auditIndex := 52, titleIdx := 7, pointDesig := mkDesig 31, targetArt := mkDesig 291,
    arithmeticMatches2026 := false,
    exampleTextSha := 58287917830577879255474460568559370983026439954667460143492390718163805480291 }

theorem ex52_vat_discount_stale_20_9_vs_2026_21_11 :
    -- 2,000 lei standard goods & 5,000 lei formerly-reduced goods, 10% invoice discount
    let stdBaseReduced : Bani := 180000      -- 1,800 lei = 2,000 - 10%
    let redBaseReduced : Bani := 450000      -- 4,500 lei = 5,000 - 10%
    let vat20 : Rate := { num := 20, den := 100, den_pos := by omega }
    let vat9  : Rate := { num := 9,  den := 100, den_pos := by omega }
    let vat21 : Rate := { num := 21, den := 100, den_pos := by omega }
    let vat11 : Rate := { num := 11, den := 100, den_pos := by omega }
    let staleStdLei : Rat := vat20.exactLei stdBaseReduced
    let staleRedLei : Rat := vat9.exactLei redBaseReduced
    let liveStdLei  : Rat := vat21.exactLei stdBaseReduced
    let liveRed11Lei : Rat := vat11.exactLei redBaseReduced
    let liveReclass21Lei : Rat := vat21.exactLei redBaseReduced
    -- Historical HG 20%/9%: 360 + 405 = 765 lei
    staleStdLei = 360 ∧ staleRedLei = 405 ∧ (staleStdLei + staleRedLei = 765) ∧
    -- Live 2026 Case 1 (second item remains 11% reduced): 378 + 495 = 873 lei (+108 lei)
    liveStdLei = 378 ∧ liveRed11Lei = 495 ∧ (liveStdLei + liveRed11Lei = 873) ∧
    (liveStdLei + liveRed11Lei) - (staleStdLei + staleRedLei) = 108 ∧
    -- Live 2026 Case 2 (second item reclassified to 21% standard): 378 + 945 = 1,323 lei (+558 lei)
    liveReclass21Lei = 945 ∧ (liveStdLei + liveReclass21Lei = 1323) ∧
    (liveStdLei + liveReclass21Lei) - (staleStdLei + staleRedLei) = 558 := by
  decide +kernel

/-- Catalog of all 8 formalized official HG 1/2016 worked examples (4 with 2026-matching arithmetic
    subject to Example #9's Art. 22(9) text caveat, 4 with stale pre-2026 rates/thresholds). -/
def formalizedExamples : List WorkedExampleMeta := [
  metaEx9ReinvestedProfit,
  metaEx16MicroLinkedChains,
  metaEx21ForeignInterestCredit,
  metaEx82VatCapitalGoodsAdj,
  metaEx5ImcaStale1Pct,
  metaEx17MicroStale500k,
  metaEx20DividendStale5Pct,
  metaEx52VatStale20And9
]

theorem formalized_examples_partition :
    formalizedExamples.length = 8 ∧
    (formalizedExamples.filter (·.arithmeticMatches2026)).length = 4 ∧
    (formalizedExamples.filter (fun e => !e.arithmeticMatches2026)).length = 4 := by
  decide +kernel

/-- Unified catalog of all 43 pinned `NormRef` records across every exported Norme catalog
    (`6` active target-exists + `3` substantively conflicting + `18` stale repealed-article +
    `1` historically anchored Art. 27 + `9` stale repealed-paragraph + `6` missing-paragraph). -/
def allPinnedNormRefs : List NormRef :=
  targetExistsActiveNormRefs ++
  substantivelyConflictingNormRefs ++
  staleRepealedArticleNormRefs ++
  [anchoredArt27NormRef] ++
  staleRepealedParaNormRefs ++
  missingParaNormRefs

/-- Kernel theorem (Opus `F4` & `BUG-4`): `hgRawHtmlSha256 ≠ 0`, EVERY entry in the exported pinned `NormRef`
    catalogs (`allPinnedNormRefs`, 43 records) has `normTextSha ≠ 0`, AND EVERY entry in the 8
    formalized worked examples (`formalizedExamples`) has `exampleTextSha ≠ 0` — so rewriting any
    pinned record with a positional constructor (`⟨..., 0⟩` or `NormRef.mk ... 0`) fails Lean's kernel. -/
theorem allPinnedNormRefs_and_examples_nonzero :
    hgRawHtmlSha256 ≠ 0 ∧
    allPinnedNormRefs.length = 43 ∧
    allPinnedNormRefs.all (fun r => r.normTextSha != 0) = true ∧
    formalizedExamples.length = 8 ∧
    formalizedExamples.all (fun e => e.exampleTextSha != 0) = true := by
  decide +kernel

end RoFiscal.Examples.MethodologicalNormsBridge
