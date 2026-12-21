-- ABOUTME: Level 3 EU VAT Directive (2006/112/EC) compliance bridge for Romanian Fiscal Code Title VII (TVA).
-- ABOUTME: Proves Art. 96-98(1) numeric floors, Art. 284(6) ECB 2018-01-18 SME cap, Art. 310^2 eligibility, and 4-track 2025-08-01 transitions.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Parameters.Vat
import RoFiscal.Parameters.ExchangeRates

namespace RoFiscal.OtherActs.VatDirectiveBridge

open RoFiscal.Core

/-!
## 1. Pinned Statutory & Directive Source Digests

All digests below are pinned directly from the processed corpus snapshots:
- `data/processed/eu_vat_directive_2006_112.json` (CELEX `02006L0112-20250414`, incorporating Dir. (EU) 2020/285 from 2025-01-01)
- `data/processed/fiscal_code_official.json` (live `legislatie.just.ro` snapshot `2026-12-10`)
- `data/processed/historical_2025_regimes.json` (Git-versioned 2025 Art. 291 history: `Legea nr. 254/2024` vs `Legea nr. 141/2025`)

Note: external SHA-256 verification against the corpus files on disk is performed by the ingestion pipeline;
the Lean theorem below checks internal metadata format invariants only.
-/

structure SourceDigestPin where
  corpus : String
  provision : String
  identifier : String
  sha256 : String
deriving DecidableEq, Repr

/-- Raw XHTML snapshot digest of Council Directive 2006/112/EC (CELEX 02006L0112-20250414). -/
def euDirectiveRawSha256 : String :=
  "8c6ef16ededd16f2cb7ae09d9a79ceb38e95bb017e1cd1f75c6b57f56f2811b6"

/-- Raw snapshot digest of live Romanian Fiscal Code (`legislatie.just.ro`, 2026-12-10). -/
def roFiscalCodeRawSha256 : String :=
  "d61055e7bd9d2efb8bfb8fe77b584ea10e47e576bc6d8fbb8ac2548b8a630a23"

/-- Pre-rename Git tree SHA of `github.com/lexifina/romania-law` used for 2025 Art. 291 history. -/
def historicalTreeSha : String :=
  "e010c422ad094950e369c46830a7a4906a628f95"

/-- Pinned article-level SHA-256 digests across EU Directive 2006/112/EC, live RO Fiscal Code, and 2025 history. -/
def pinnedSources : List SourceDigestPin := [
  -- EU Council Directive 2006/112/EC (CELEX 02006L0112-20250414)
  { corpus := "eu_vat_directive_2006_112", provision := "Art. 96",
    identifier := "art_96",
    sha256 := "60a89edf50c6c9dd5d27e6ce121fa6115cbe7ec02c18d810943aedc4623dc272" },
  { corpus := "eu_vat_directive_2006_112", provision := "Art. 97",
    identifier := "art_97",
    sha256 := "976df517f5b283aaf0a79e515ad4a2a617cc32e79c25c121d41d258d2694cb86" },
  { corpus := "eu_vat_directive_2006_112", provision := "Art. 98",
    identifier := "art_98",
    sha256 := "a1e437d93eab8d0d1e2a61db761871b00f1a6946fd09a644b1b835beeef046a0" },
  { corpus := "eu_vat_directive_2006_112", provision := "Art. 284",
    identifier := "art_284",
    sha256 := "9026c916ee5a0e61bbec0e2bb4042684c606f58b4b1dcf518a99cb76c8f5365a" },
  { corpus := "eu_vat_directive_2006_112", provision := "Art. 284a",
    identifier := "art_284a",
    sha256 := "25d5d3938807934ebbff01c1e899c503aeae431b313574e56db1e466b44d5eed" },
  { corpus := "eu_vat_directive_2006_112", provision := "Art. 288",
    identifier := "art_288",
    sha256 := "f4bcecd0746b98c62f5aa2a584d44ab639ca15a47a7d70899559e81d73cdb775" },
  -- Romanian Fiscal Code (Legea nr. 227/2015, Title VII, snapshot 2026-12-10)
  { corpus := "fiscal_code_official", provision := "Art. 280",
    identifier := "id_artA5146",
    sha256 := "82e729edccab32086256f196be623c48740f2ee49d70440b9831e372280be720" },
  { corpus := "fiscal_code_official", provision := "Art. 281",
    identifier := "id_artA5158",
    sha256 := "34ee2f4bd560b27be49bec6f68c29f3f1157317b321385d9149ddfb281a7ace6" },
  { corpus := "fiscal_code_official", provision := "Art. 282",
    identifier := "id_artA5178",
    sha256 := "ea2f85325dffc20b34b95bdf5fc801bdb3508b9cab9ac7b43c06041e267a1651" },
  { corpus := "fiscal_code_official", provision := "Art. 291",
    identifier := "id_artA5318",
    sha256 := "8ee990e9c845878a37b55625dc5263dab1c0ac57c6640afad517ff034f21e6bd" },
  { corpus := "fiscal_code_official", provision := "Art. 310",
    identifier := "id_artA5865",
    sha256 := "8905c9fa540a653afe2346bd84128eda73b0a7a0151d68a9f3a8fa3f0d372f2e" },
  { corpus := "fiscal_code_official", provision := "Art. 310^1",
    identifier := "id_artA1000506882",
    sha256 := "cbb251b06bd2d523ec6398e3ec5b8bb364272cc6f749239704fedf6e509afd3a" },
  { corpus := "fiscal_code_official", provision := "Art. 310^2",
    identifier := "id_artA1000506923",
    sha256 := "4e0aca02f4c3e2d5842903ae485eafc70c95cdca68f2dba33b9bcb5265d89c7d" },
  -- Historical 2025 Art. 291 snapshots (normalize_v1 SHA-256)
  { corpus := "historical_2025_regimes", provision := "Art. 291 (2025-01-01, Legea 254/2024)",
    identifier := "b6ad01d9ea4d07c7aeea66580d51899e94f9f57a",
    sha256 := "2a7c857eb0e0ca7a6e470c7cbcdf3189656758e0c3c4391c117e9cd5394316cd" },
  { corpus := "historical_2025_regimes", provision := "Art. 291 (2025-08-01, Legea 141/2025)",
    identifier := "2205aa91acd0c7b1361477b376c5b0f3dbdfb137",
    sha256 := "d5d2e32aaf4842fe027b784cf690b1f497afeff2f7cfaf9f9fe86013a67a8ba1" }
]

/-- Internal metadata format check: pinned digest strings have exact SHA-256 hex length (64 characters).
    (Does not substitute for external hash comparison against corpus files on disk.) -/
theorem pinnedSources_valid_sha256_len :
    euDirectiveRawSha256.length = 64 ∧
    roFiscalCodeRawSha256.length = 64 ∧
    pinnedSources.length = 15 ∧
    pinnedSources.all (fun p => p.sha256.length == 64) = true := by
  decide +kernel

/-!
## 2. Ordinary Numeric VAT Rate Floor & Count Checks (Directive Arts. 96, 97, 98(1) vs RO Art. 291)

Scope:
- Models ONLY the ordinary numeric rate-floor and reduced-rate-count constraints of Council Directive 2006/112/EC:
  - Art. 96: a single standard VAT rate for goods and services.
  - Art. 97: standard rate `≥ 15%`.
  - Art. 98(1): at most 2 distinct ordinary reduced rates, each `≥ 5%`.
- Explicitly OUT OF SCOPE for `EUCompliantRateSchedule`:
  - Annex III supply-category eligibility and the 24-point Annex III limit,
  - Art. 98(3) restrictions on electronically supplied services,
  - Art. 98(2) super-reduced (`< 5%`) and zero-rate-with-deduction derogations (up to 7 Annex III points).
  (Romania does not enact an Art. 98(2) super-reduced rate in Art. 291.)
-/

def euStandardRateMinPct : Nat := 15
def euReducedRateMinPct : Nat := 5
def euReducedRateMaxCount : Nat := 2

/-- Core-Lean duplicate-freedom predicate for lists (core Lean only). -/
def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- Executable Boolean duplicate-freedom checker for `List Nat`. -/
def noDupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupBool xs

private theorem list_contains_eq_false_iff_not_mem (x : Nat) :
    ∀ (xs : List Nat), xs.contains x = false ↔ x ∉ xs
  | [] => by simp
  | y :: ys => by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        List.mem_cons, not_or]
      rw [list_contains_eq_false_iff_not_mem x ys]

theorem noDupBool_iff_NoDup : ∀ (xs : List Nat), noDupBool xs = true ↔ NoDup xs
  | [] => by simp [noDupBool, NoDup]
  | x :: xs => by
      simp only [noDupBool, NoDup, Bool.and_eq_true, Bool.not_eq_true',
        list_contains_eq_false_iff_not_mem]
      rw [noDupBool_iff_NoDup xs]

/-- A Member State's ordinary domestic VAT rate schedule under Directive Arts. 96, 97, and 98(1). -/
structure VatRateSchedule where
  standardPct : Nat
  reducedRatesPct : List Nat
deriving DecidableEq, Repr

/-- Scoped numeric-floor & count compliance predicate for Directive Arts. 96, 97, and 98(1) ONLY:
    - standard rate `≥ 15%` (Art. 97),
    - at most 2 distinct ordinary reduced rates (Art. 98(1) + `NoDup`),
    - every ordinary reduced rate `≥ 5%` (Art. 98(1)).
    Does NOT adjudicate Annex III item eligibility, the 24-point limit, Art. 98(3) e-services rules,
    or Art. 98(2) sub-5% / zero-rate derogations. -/
def EUCompliantRateSchedule (s : VatRateSchedule) : Prop :=
  euStandardRateMinPct ≤ s.standardPct ∧
  s.reducedRatesPct.length ≤ euReducedRateMaxCount ∧
  NoDup s.reducedRatesPct ∧
  ∀ r ∈ s.reducedRatesPct, euReducedRateMinPct ≤ r

/-- Executable Boolean checker for the scoped Directive Arts. 96-98(1) ordinary numeric-floor & count rules. -/
def isEUCompliantRateSchedule (s : VatRateSchedule) : Bool :=
  decide (euStandardRateMinPct ≤ s.standardPct) &&
  decide (s.reducedRatesPct.length ≤ euReducedRateMaxCount) &&
  noDupBool s.reducedRatesPct &&
  s.reducedRatesPct.all (fun r => decide (euReducedRateMinPct ≤ r))

/-- Soundness and completeness of `isEUCompliantRateSchedule` against `EUCompliantRateSchedule`. -/
theorem isEUCompliantRateSchedule_iff (s : VatRateSchedule) :
    isEUCompliantRateSchedule s = true ↔ EUCompliantRateSchedule s := by
  unfold isEUCompliantRateSchedule EUCompliantRateSchedule
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, noDupBool_iff_NoDup]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Romania's pre-August 2025 VAT schedule (Art. 291 as amended by Legea nr. 254/2024):
    19% standard (Art. 291(1)(b)), distinct 9% (Art. 291(2)) and 5% (Art. 291(3)) reduced rates. -/
def roScheduleBeforeLaw141 : VatRateSchedule :=
  { standardPct := 19, reducedRatesPct := [9, 5] }

/-- Romania's post-2025-08-01 and 2026 VAT schedule (Art. 291 as amended by Legea nr. 141/2025,
    retained in live 2026-12-10 snapshot with Art. 291(3) repealed):
    21% standard (Art. 291(1)), 11% reduced (Art. 291(2)). -/
def roScheduleFromLaw141 : VatRateSchedule :=
  { standardPct := 21, reducedRatesPct := [11] }

/-- Transitional schedule if the external Legea 141/2025 Art. III 9% housing sunset clause
    (valid 2025-08-01..2026-07-31 for qualifying pre-contracts) is counted as a second distinct reduced rate. -/
def roScheduleTransitionalHousing : VatRateSchedule :=
  { standardPct := 21, reducedRatesPct := [11, 9] }

/-- Romania's pre-2025-08-01 schedule (19% standard, distinct `[9%, 5%]` reduced) satisfies Arts. 96-98(1) numeric rules. -/
theorem roSchedule2025PreAug_compliant : EUCompliantRateSchedule roScheduleBeforeLaw141 := by
  rw [← isEUCompliantRateSchedule_iff]
  decide +kernel

/-- Romania's post-2025-08-01 / 2026 schedule (21% standard, `[11%]` reduced) satisfies Arts. 96-98(1) numeric rules. -/
theorem roSchedule2025PostAug_compliant : EUCompliantRateSchedule roScheduleFromLaw141 := by
  rw [← isEUCompliantRateSchedule_iff]
  decide +kernel

/-- Counting the external transitional 9% housing rate alongside 11% still satisfies Arts. 96-98(1) numeric rules. -/
theorem roScheduleTransitionalHousing_compliant :
    EUCompliantRateSchedule roScheduleTransitionalHousing := by
  rw [← isEUCompliantRateSchedule_iff]
  decide +kernel

/-- Exact Directive Arts. 97 & 98(1) lower-bound witness: 15% standard with distinct reduced rates `[5%, 6%]` (or `[5%]`). -/
theorem eu_rate_floor_tight_witness :
    EUCompliantRateSchedule { standardPct := 15, reducedRatesPct := [5] } ∧
    EUCompliantRateSchedule { standardPct := 15, reducedRatesPct := [5, 6] } := by
  rw [← isEUCompliantRateSchedule_iff, ← isEUCompliantRateSchedule_iff]
  decide +kernel

/-- Duplicate-rate rejection: duplicate reduced rates (`[5, 5]`, `[11, 11]`) fail `NoDup`! -/
theorem duplicate_reduced_rates_rejected :
    ¬ EUCompliantRateSchedule { standardPct := 15, reducedRatesPct := [5, 5] } ∧
    ¬ EUCompliantRateSchedule { standardPct := 21, reducedRatesPct := [11, 11] } := by
  rw [← isEUCompliantRateSchedule_iff, ← isEUCompliantRateSchedule_iff]
  decide +kernel

/-- Adversarial boundary 1 (Art. 97): a 14% standard VAT rate violates Directive Art. 97 for ANY reduced-rate list. -/
theorem standard_14_violates_art97 (reds : List Nat) :
    ¬ EUCompliantRateSchedule { standardPct := 14, reducedRatesPct := reds } := by
  intro ⟨hStd, _, _, _⟩
  dsimp only [euStandardRateMinPct] at hStd
  omega

/-- Adversarial boundary 2 (ordinary Art. 98(1) floor — excluding Art. 98(2) sub-5% derogations):
    a 4% ordinary reduced VAT rate fails `EUCompliantRateSchedule` for ANY standard rate. -/
theorem reduced_4_violates_art98 (std : Nat) :
    ¬ EUCompliantRateSchedule { standardPct := std, reducedRatesPct := [4] } := by
  intro ⟨_, _, _, hRed⟩
  have h4 := hRed 4 (by simp)
  unfold euReducedRateMinPct at h4
  omega

/-- Generalization of ordinary Art. 98(1) floor violation: any schedule containing a reduced rate `< 5%`
    fails the ordinary numeric check (Art. 98(2) derogations are outside this predicate). -/
theorem reduced_below_5_violates_art98 (s : VatRateSchedule) (r : Nat)
    (hMem : r ∈ s.reducedRatesPct) (hLt : r < 5) :
    ¬ EUCompliantRateSchedule s := by
  intro ⟨_, _, _, hRed⟩
  have hGe := hRed r hMem
  unfold euReducedRateMinPct at hGe
  omega

/-- Adversarial boundary 3 (Art. 98(1)): three reduced rates `[11%, 9%, 5%]` violate the maximum-two-rates rule. -/
theorem three_reduced_rates_violate_art98 (std : Nat) :
    ¬ EUCompliantRateSchedule { standardPct := std, reducedRatesPct := [11, 9, 5] } := by
  intro ⟨_, hLen, _, _⟩
  unfold euReducedRateMaxCount at hLen
  simp at hLen

/-!
## 3. EU SME Exemption Ceiling (Directive Art. 284 vs RO Arts. 310, 310^1, 310^2)

Statutory legal premise:
- Directive Art. 284(1) (as amended by Dir. (EU) 2020/285, effective 2025-01-01):
  domestic Member State annual turnover threshold `≤ EUR 85,000` (or national-currency equivalent).
- Directive Art. 284(2)-(5), 284a, 288a: Union-wide cross-border SME annual turnover threshold `≤ EUR 100,000`
  in BOTH the preceding and current calendar years, PLUS prior notification and confirmed `-EX` identifier.
- **Directive Art. 284(6) statutory FX authority**: conversion into national currency for non-euro Member States
  uses the **ECB reference exchange rate published on 18 January 2018** (`EXR.D.RON.EUR.SP00.A` on `2018-01-18` =
  **`4.6480` RON/EUR**, i.e. `ecbRate2018_01_18_ron4 = 46480`).
  - `EUR 85,000 × 4.6480 = 395,080.00 RON`, leaving exact **`80.00 RON` headroom** above Romania's `395,000 RON`!
  - Note: neither the 17 January 2018 ECB observation (`4.6571`) nor 2025/2026 BNR rates supply the Art. 284(6)
    legal conversion rate; 2025/2026 BNR observations below are labeled solely as illustrative FX sensitivity checks.
- **Romanian commencement & turnover scope (OG 22/2025 & Art. 310(2),(6))**:
  - Romania's `395,000 lei` flat domestic threshold entered into force on **`2025-09-01`** (`roSmallEnterprise395kEffectiveDay`),
    with OG 22/2025 special transition rules for August 2025 (including the `2025-09-10` registration/application date
    in the specified double-threshold case).
  - Under live Art. 310(2),(6), qualifying turnover excludes specified asset disposals and normal VAT liability begins
    with the transaction that crosses the threshold (raw gross receipts alone cannot decide exemption).
-/

def euSmallEnterpriseDomesticCapEur : Nat := 85000
def euSmallEnterpriseUnionCapEur : Nat := 100000
def euSmallEnterpriseUnionCapEurCents : Nat := 10000000  -- EUR 100,000.00 in exact euro-cents
def roSmallEnterpriseThresholdRon : Nat := 395000
def roSmallEnterpriseThresholdBani : Nat := 39500000     -- RON 395,000.00 in exact bani

/-- Effective date of Romania's 395,000 RON domestic SME threshold under OG 22/2025 (2025-09-01). -/
def roSmallEnterprise395kEffectiveDay : Day := ymd 2025 9 1

/-- Pins OG 22/2025 Art. II commencement of Romania's 395,000 RON domestic SME ceiling on 2025-09-01. -/
theorem ro_small_enterprise_395k_effective_day_is_2025_09_01 :
    roSmallEnterprise395kEffectiveDay = ymd 2025 9 1 := by
  decide +kernel

/-- Official ECB daily reference rate (`EXR.D.RON.EUR.SP00.A`) published on **18 January 2018**:
    `4.6480 RON/EUR` (`46480` in `10^-4 RON/EUR` units), mandated by Council Directive 2006/112/EC Art. 284(6),
    grounded directly in the pinned Batch A ECB CSV & SDMX XML provenance archives. -/
def ecbRate2018_01_18_ron4 : Nat := RoFiscal.Corpus.BatchAProvenance.ecb2018Jan18EurRon4

/-- Exact integer cross-multiplied compliance condition: Romania's 395,000 RON threshold
    does not exceed EUR 85,000 at 4-decimal exchange rate `ron4` (`ron4 / 10000` RON/EUR). -/
def roSmallEnterpriseCompliesAtRate (ron4 : Nat) : Prop :=
  roSmallEnterpriseThresholdRon * 10000 ≤ euSmallEnterpriseDomesticCapEur * ron4

/-- Universal exact-integer characterization: Romania's RON 395,000 SME ceiling complies with
    EU Directive Art. 284(1)'s EUR 85,000 cap if and only if `ron4 ≥ 46471` (`≥ 4.6471` RON/EUR). -/
theorem ro_small_enterprise_threshold_iff_fx_ge_46471 (ron4 : Nat) :
    roSmallEnterpriseCompliesAtRate ron4 ↔ 46471 ≤ ron4 := by
  unfold roSmallEnterpriseCompliesAtRate roSmallEnterpriseThresholdRon euSmallEnterpriseDomesticCapEur
  omega

/-- BLOCKER 1 statutory proof (Directive Art. 284(6), ECB `EXR.D.RON.EUR.SP00.A` on `2018-01-18` = `4.6480`):
    Romania's `395,000 RON` domestic threshold complies with the EUR `85,000` Directive ceiling at the
    statutory 18 January 2018 ECB rate: `85,000 × 4.6480 = 395,080.00 RON`, giving exact **`80.00 RON` headroom**
    (`800,000` in units of `10^-4 RON`). -/
theorem ro_small_enterprise_complies_at_ecb_2018_01_18 :
    roSmallEnterpriseCompliesAtRate ecbRate2018_01_18_ron4 ∧
    euSmallEnterpriseDomesticCapEur * ecbRate2018_01_18_ron4 = 3950800000 ∧
    euSmallEnterpriseDomesticCapEur * ecbRate2018_01_18_ron4 - roSmallEnterpriseThresholdRon * 10000 = 800000 := by
  unfold roSmallEnterpriseCompliesAtRate ecbRate2018_01_18_ron4 RoFiscal.Corpus.BatchAProvenance.ecb2018Jan18EurRon4
    roSmallEnterpriseThresholdRon euSmallEnterpriseDomesticCapEur
  omega

/-- Exact boundary failure witness at `ron4 = 46470` (4.6470 RON/EUR):
    `85,000 * 4.6470 = 394,995.00 RON < 395,000.00 RON`, breaching EUR 85,000 by exactly `5.00 RON`
    (`50,000` in units of `10^-4 RON`). -/
theorem ro_small_enterprise_boundary_46470_breaches :
    ¬ roSmallEnterpriseCompliesAtRate 46470 ∧
    roSmallEnterpriseThresholdRon * 10000 - euSmallEnterpriseDomesticCapEur * 46470 = 50000 := by
  unfold roSmallEnterpriseCompliesAtRate roSmallEnterpriseThresholdRon euSmallEnterpriseDomesticCapEur
  omega

/-- Exact boundary compliance witness at `ron4 = 46471` (4.6471 RON/EUR):
    `85,000 * 4.6471 = 395,003.50 RON ≥ 395,000.00 RON`, complying with an exact margin of `3.50 RON`
    (`35,000` in units of `10^-4 RON`). -/
theorem ro_small_enterprise_boundary_46471_complies :
    roSmallEnterpriseCompliesAtRate 46471 ∧
    euSmallEnterpriseDomesticCapEur * 46471 - roSmallEnterpriseThresholdRon * 10000 = 35000 := by
  unfold roSmallEnterpriseCompliesAtRate roSmallEnterpriseThresholdRon euSmallEnterpriseDomesticCapEur
  omega

/-- Illustrative FX sensitivity check ONLY (NOT the Directive Art. 284(6) legal premise — that is ECB 2018-01-18 `4.6480` above):
    shows that at illustrative 2025-2026 BNR market rates (`≥ 4.9700 RON/EUR`), 395,000 RON would also remain below EUR 85,000. -/
theorem ro_small_enterprise_illustrative_fx_sensitivity_bnr_ge_49700 (ron4 : Nat) (h : 49700 ≤ ron4) :
    roSmallEnterpriseCompliesAtRate ron4 := by
  rw [ro_small_enterprise_threshold_iff_fx_ge_46471]
  omega

/-- Illustrative FX sensitivity witnesses at `4.9700` and `5.1000` RON/EUR (NOT the Art. 284(6) statutory rate). -/
theorem ro_small_enterprise_illustrative_bnr_sensitivity_witnesses :
    roSmallEnterpriseCompliesAtRate 49700 ∧
    euSmallEnterpriseDomesticCapEur * 49700 - roSmallEnterpriseThresholdRon * 10000 = 274500000 ∧
    roSmallEnterpriseCompliesAtRate 51000 ∧
    euSmallEnterpriseDomesticCapEur * 51000 - roSmallEnterpriseThresholdRon * 10000 = 385000000 := by
  unfold roSmallEnterpriseCompliesAtRate roSmallEnterpriseThresholdRon euSmallEnterpriseDomesticCapEur
  omega

/-- Cross-border SME eligibility predicate transposing Directive Arts. 284(2)-(5) & 284a into Romanian Art. 310^2(1)-(2):
    uses exact minor units (`euro-cents` and `bani`) and requires ALL FIVE statutory conditions:
    1. Prior calendar year Union qualifying turnover `≤ EUR 100,000.00` (`10_000_000` euro-cents),
    2. Current calendar year Union qualifying turnover `≤ EUR 100,000.00` (`10_000_000` euro-cents),
    3. Prior calendar year Romanian qualifying turnover `≤ RON 395,000.00` (`39_500_000` bani),
    4. Current calendar year Romanian qualifying turnover `≤ RON 395,000.00` (`39_500_000` bani),
    5. Prior notification and confirmed/communicated `-EX` individual identification number currently valid
       and unwithdrawn for Romania on the transaction date (`hasConfirmedExIdentifier = true`, Art. 310^2(1)-(2), (7)-(8)).
    (Caller supplies Art. 310(2)/Art. 288 qualifying turnover excluding non-qualifying asset disposals, and asserts
    current unwithdrawn Romanian `-EX` status via `hasConfirmedExIdentifier`.) -/
def roCrossBorderSmallEnterpriseEligible
    (priorYearUnionCents currentYearUnionCents : Nat)
    (priorYearRoBani currentYearRoBani : Nat)
    (hasConfirmedExIdentifier : Bool) : Bool :=
  hasConfirmedExIdentifier &&
  decide (priorYearUnionCents ≤ euSmallEnterpriseUnionCapEurCents) &&
  decide (currentYearUnionCents ≤ euSmallEnterpriseUnionCapEurCents) &&
  decide (priorYearRoBani ≤ roSmallEnterpriseThresholdBani) &&
  decide (currentYearRoBani ≤ roSmallEnterpriseThresholdBani)

/-- Any taxpayer eligible under Romanian Art. 310^2(1)-(2) automatically has a confirmed `-EX` identifier,
    satisfies Directive Art. 284(2)(a) (`≤ EUR 100,000.00` Union turnover in BOTH prior & current years),
    and stays within Directive Art. 284(1)'s EUR 85,000 domestic ceiling at the statutory 2018-01-18 ECB rate
    `4.6480` (and at every `ron4 ≥ 46471`). -/
theorem ro_cross_border_small_enterprise_satisfies_art284_2
    (priorUnionCents currUnionCents priorRoBani currRoBani ron4 : Nat)
    (hasEx : Bool)
    (hElig : roCrossBorderSmallEnterpriseEligible priorUnionCents currUnionCents priorRoBani currRoBani hasEx = true)
    (hFx : 46471 ≤ ron4) :
    hasEx = true ∧
    priorUnionCents ≤ euSmallEnterpriseUnionCapEurCents ∧
    currUnionCents ≤ euSmallEnterpriseUnionCapEurCents ∧
    priorRoBani * 100 ≤ euSmallEnterpriseDomesticCapEur * ron4 ∧
    currRoBani * 100 ≤ euSmallEnterpriseDomesticCapEur * ron4 := by
  unfold roCrossBorderSmallEnterpriseEligible roSmallEnterpriseThresholdBani at hElig
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hElig
  obtain ⟨⟨⟨⟨hEx, hPU⟩, hCU⟩, hPR⟩, hCR⟩ := hElig
  have hCap : roSmallEnterpriseThresholdRon * 10000 ≤ euSmallEnterpriseDomesticCapEur * ron4 :=
    (ro_small_enterprise_threshold_iff_fx_ge_46471 ron4).2 hFx
  have hPR' : priorRoBani * 100 ≤ euSmallEnterpriseDomesticCapEur * ron4 := by
    have h1 : priorRoBani * 100 ≤ roSmallEnterpriseThresholdRon * 10000 := Nat.mul_le_mul_right 100 hPR
    exact Nat.le_trans h1 hCap
  have hCR' : currRoBani * 100 ≤ euSmallEnterpriseDomesticCapEur * ron4 := by
    have h1 : currRoBani * 100 ≤ roSmallEnterpriseThresholdRon * 10000 := Nat.mul_le_mul_right 100 hCR
    exact Nat.le_trans h1 hCap
  exact ⟨hEx, hPU, hCU, hPR', hCR'⟩

/-- Specialized soundness at the statutory Directive Art. 284(6) ECB rate (`2018-01-18`: `4.6480`). -/
theorem ro_cross_border_small_enterprise_satisfies_art284_at_ecb_2018
    (priorUnionCents currUnionCents priorRoBani currRoBani : Nat)
    (hasEx : Bool)
    (hElig : roCrossBorderSmallEnterpriseEligible priorUnionCents currUnionCents priorRoBani currRoBani hasEx = true) :
    hasEx = true ∧
    priorUnionCents ≤ euSmallEnterpriseUnionCapEurCents ∧
    currUnionCents ≤ euSmallEnterpriseUnionCapEurCents ∧
    priorRoBani * 100 ≤ euSmallEnterpriseDomesticCapEur * ecbRate2018_01_18_ron4 ∧
    currRoBani * 100 ≤ euSmallEnterpriseDomesticCapEur * ecbRate2018_01_18_ron4 :=
  ro_cross_border_small_enterprise_satisfies_art284_2
    priorUnionCents currUnionCents priorRoBani currRoBani ecbRate2018_01_18_ron4 hasEx hElig (by decide +kernel)

/-- BLOCKER 2 adversarial regression 1: prior-year Union turnover of `EUR 100,000.01` (`10_000_001` euro-cents)
    is REJECTED (`false`), even if current-year turnovers are zero and `-EX` is confirmed. -/
theorem ro_cross_border_small_enterprise_rejects_prior_union_over_one_cent :
    roCrossBorderSmallEnterpriseEligible 10000001 0 0 0 true = false := by
  simp [roCrossBorderSmallEnterpriseEligible, euSmallEnterpriseUnionCapEurCents, roSmallEnterpriseThresholdBani]

/-- BLOCKER 2 adversarial regression 2: missing confirmed `-EX` identifier (`false`) is REJECTED (`false`),
    even when all four turnover figures are zero! -/
theorem ro_cross_border_small_enterprise_rejects_missing_ex_identifier :
    roCrossBorderSmallEnterpriseEligible 0 0 0 0 false = false := by
  simp [roCrossBorderSmallEnterpriseEligible]

/-- BLOCKER 2 adversarial regression 3: exact statutory boundary (`EUR 100,000.00` both years,
    `RON 395,000.00` both years, confirmed `-EX` identifier) is ACCEPTED (`true`), while exceeding
    ANY single limit by 1 euro-cent or 1 ban is REJECTED (`false`). -/
theorem ro_cross_border_small_enterprise_exact_boundary_and_one_unit_over :
    roCrossBorderSmallEnterpriseEligible 10000000 10000000 39500000 39500000 true = true ∧
    roCrossBorderSmallEnterpriseEligible 10000000 10000001 39500000 39500000 true = false ∧
    roCrossBorderSmallEnterpriseEligible 10000000 10000000 39500001 39500000 true = false ∧
    roCrossBorderSmallEnterpriseEligible 10000000 10000000 39500000 39500001 true = false := by
  simp [roCrossBorderSmallEnterpriseEligible, euSmallEnterpriseUnionCapEurCents, roSmallEnterpriseThresholdBani]

/-- The ceilings of `roCrossBorderSmallEnterpriseEligible` are the scheduled ceilings on every day from `2025-09-01`:
    `395,000 lei` of `Art. 310(1)` and `100,000 euro` of `Art. 310^1(1)(a)`. -/
theorem cross_border_small_enterprise_ceilings_are_the_scheduled_ceilings (d : Day) (hInForce : roSmallEnterprise395kEffectiveDay ≤ d) :
    RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.eval d = .value roSmallEnterpriseThresholdBani ∧
    RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling.eval d = .value euSmallEnterpriseUnionCapEur := by
  have h1 : ymd 2025 9 1 ≤ d := hInForce
  have h2 : ¬ d < ymd 2025 9 1 := Int.not_lt.mpr h1
  have h3 : ¬ d < ymd 2025 1 1 := Int.not_lt.mpr (Int.le_trans (by decide +kernel) h1)
  unfold Schedule.eval Schedule.on Schedule.stepOn
  simp [RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling,
    RoFiscal.Parameters.Vat.euSmallEnterpriseTurnoverCeiling, roSmallEnterpriseThresholdBani, euSmallEnterpriseUnionCapEur, h1, h2, h3]

/-- Date-guarded cross-border EU SME VAT exemption verdict (Art. 310^2 & OG 22/2025):
    - A day before the first day the stored text of `Art. 310` governs is blocked as before coverage.
    - Before `2025-09-01` (`roSmallEnterprise395kEffectiveDay`), blocks on the pre-OG-22/2025 300,000 lei ceiling
      and August 2025 transition rules (`historicalText 310 1`, `transitionalAct 222025`).
    - From `2025-09-01` onward, evaluates `roCrossBorderSmallEnterpriseEligible` under the 395,000 lei ceiling. -/
def crossBorderSmallEnterpriseVerdict
    (evalDay : Day)
    (priorYearUnionCents currentYearUnionCents : Nat)
    (priorYearRoBani currentYearRoBani : Nat)
    (hasConfirmedExIdentifier : Bool) : Verdict Bool :=
  if evalDay < RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first then
    .blocked (.beforeCoverage RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first)
  else if evalDay < roSmallEnterprise395kEffectiveDay then
    .blocked (.missing [.historicalText 310 1, .transitionalAct 222025])
  else
    .value (roCrossBorderSmallEnterpriseEligible
      priorYearUnionCents currentYearUnionCents priorYearRoBani currentYearRoBani hasConfirmedExIdentifier)

/-- Regression theorem for Opus M-5: pins `crossBorderSmallEnterpriseVerdict` across the `2025-09-01` OG 22/2025 boundary.
    `2025-08-31` is blocked; `2025-09-01` returns `.value true` at the exact caps and `.value false` over cap or without `-EX`. -/
theorem cross_border_small_enterprise_verdict_sep1_2025_boundary :
    crossBorderSmallEnterpriseVerdict (ymd 2024 12 31) 10000000 10000000 39500000 39500000 true =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    crossBorderSmallEnterpriseVerdict (ymd 2025 8 31) 10000000 10000000 39500000 39500000 true =
      .blocked (.missing [.historicalText 310 1, .transitionalAct 222025]) ∧
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000000 39500000 39500000 true = .value true ∧
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000001 10000000 39500000 39500000 true = .value false ∧
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000000 39500001 39500000 true = .value false ∧
    crossBorderSmallEnterpriseVerdict (ymd 2025 9 1) 10000000 10000000 39500000 39500000 false = .value false := by
  decide +kernel

/-!
## 4. 2025-08-01 Rate Transition & Chargeable-Event Temporal Mechanics
    (Art. 280(7), Art. 281(1), Art. 282(1)-(2), Art. 291(4)-(6))

- `Art. 280(7)`: In the case of VAT rate changes, `Art. 291(4)` and `Art. 291(6)` govern.
- `Art. 281(1)`: The chargeable event (`faptul generator`) occurs on the date of supply of goods
  or performance of services.
- `Art. 282(1)`: Tax becomes chargeable (`exigibilitatea`) on the date of the chargeable event.
- `Art. 282(2)(a)-(b)`: By exception, tax becomes chargeable earlier on the date an invoice is
  issued before delivery or an advance payment is collected before delivery.
- `Art. 291(4)`: Applicable rate is the rate in force on the chargeable-event date (except Art. 282(2)
  early invoice/advance, which initially applies the rate in force on the early chargeability date).
- `Art. 291(6)`: When the VAT rate changes between an Art. 282(2) early invoice/advance (or Art. 291(5)
  cash-accounting advance) and delivery, **regularization is mandatory** so that the rate in force
  on the delivery / service-completion date governs the entire supply.

All FOUR real 2025-08-01 Legea nr. 141/2025 transition tracks are modeled in `VatSupplyCategory`:
1. `standard`: `19% → 21%` (`+2 pp`)
2. `reduced9to11`: `9% → 11%` (`+2 pp`, e.g., food, human medicines, HoReCa, water/sewerage)
3. `former5to11`: `5% → 11%` (`+6 pp`, e.g., books, firewood, thermal energy, cultural access)
4. `reclassified9to21`: `9% → 21%` (`+12 pp`, e.g., veterinary medicines, solar panels, non-transitional housing)

Scope caveat on exact `Rat` vs rounded invoice lines:
The zero-penny-drift conservation theorems below hold identically in exact rational arithmetic (`Rat`)
before per-document invoice-line rounding. When separate invoices round each line independently to the
nearest ban (e.g., 2-ban advance + 2-ban balance at 21%: `round(0.42) + round(0.42) = 0 + 0` vs
`round(0.84) = 1` ban on the combined base), document-level rounding policy must be applied separately.
-/

/-- Effective date of Legea nr. 141/2025 VAT rate increase (2025-08-01). -/
def vatTransitionDay : Day := ymd 2025 8 1

/-- Pre-transition 2025 validity window `[2025-01-01, 2025-08-01)` under Legea nr. 254/2024. -/
def preLaw141Window : Window :=
  { first := ymd 2025 1 1, stop := some vatTransitionDay }

/-- Post-transition validity window `[2025-08-01, ∞)` under Legea nr. 141/2025. -/
def postLaw141Window : Window :=
  { first := vatTransitionDay, stop := none }

/-- Window boundary proof: 2025-07-31 belongs strictly to pre-Aug, 2025-08-01 strictly to post-Aug. -/
theorem vat_transition_window_boundary :
    preLaw141Window.contains (ymd 2025 7 31) = true ∧
    postLaw141Window.contains (ymd 2025 7 31) = false ∧
    preLaw141Window.contains (ymd 2025 8 1) = false ∧
    postLaw141Window.contains (ymd 2025 8 1) = true := by
  decide +kernel

/-- Complete 4-track supply category taxonomy for Romania's 2025-08-01 VAT transition (Legea nr. 141/2025). -/
inductive VatSupplyCategory where
  | standard          -- 19% → 21% (+2 pp): standard goods & services
  | reduced9to11      -- 9% → 11% (+2 pp): food, human medicines, HoReCa, water/sewerage
  | former5to11       -- 5% → 11% (+6 pp): books, newspapers, firewood, thermal energy, cultural access
  | reclassified9to21 -- 9% → 21% (+12 pp): items reclassified from 9% to 21% (e.g. veterinary medicines)
deriving DecidableEq, Repr

/-- Exact percentage-point delta across the 2025-08-01 transition for each supply category. -/
def transitionDeltaPct : VatSupplyCategory → Nat
  | .standard => 2
  | .reduced9to11 => 2
  | .former5to11 => 6
  | .reclassified9to21 => 12

/-- Exact percentage rate `n / 100`. -/
def pctRate (n : Nat) : Rate :=
  { num := n, den := 100, den_pos := by omega }

/-- Decidable equality for `Rate` (the `den_pos` proof field is proof-irrelevant). -/
instance : DecidableEq Rate := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (by cases a; cases b; cases h.1; cases h.2; rfl)
  else
    isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)

/-- First day the stored text of `Art. 291` governs (`2025-01-01`). An earlier day is before coverage. -/
def vatRateMinValidDay : Day := ymd 2025 1 1

/-- A scheduled rate written as whole percent over 100. -/
def wholePercent (rate : Rate) : Rate := pctRate (rate.num * 100 / rate.den)

/-- VAT rate of a supply category on a day (`Art. 291`), read from the dated schedules of the standard
    rate of alin. (1), the reduced rate of alin. (2) and the second reduced rate of alin. (3):
    - `standard` reads the standard rate, `reduced9to11` the reduced rate of alin. (2);
    - `former5to11` reads the rate of alin. (3) while it has one, and the rate of alin. (2) from the day
      `Legea nr. 141/2025` art. II pct. 43 repealed alin. (3);
    - `reclassified9to21` reads the rate of alin. (2) before `Legea nr. 141/2025` art. II pct. 42 took the
      supply out of that list, and the standard rate from then on.
    A day before the first step of the schedule it reads is blocked as before coverage. -/
def vatRateOnVerdict (cat : VatSupplyCategory) (d : Day) : Verdict Rate :=
  Verdict.map wholePercent
    (match cat with
     | .standard => RoFiscal.Parameters.Vat.standardVatRate.eval d
     | .reduced9to11 => RoFiscal.Parameters.Vat.reducedVatRate.eval d
     | .former5to11 =>
         (RoFiscal.Parameters.Vat.secondReducedVatRate.eval d).bind (fun second =>
           match second with
           | some rate => .value rate
           | none => RoFiscal.Parameters.Vat.reducedVatRate.eval d)
     | .reclassified9to21 =>
         if d < vatTransitionDay then RoFiscal.Parameters.Vat.reducedVatRate.eval d
         else RoFiscal.Parameters.Vat.standardVatRate.eval d)

/-- The rate of `vatRateOnVerdict`, or `none` on a day without one. -/
def vatRateOn (cat : VatSupplyCategory) (d : Day) : Option Rate :=
  match vatRateOnVerdict cat d with
  | .value rate => some rate
  | _ => none

/-- The schedules give, for every day:
    - `d < 2025-01-01`: before coverage, first covered day `2025-01-01`;
    - `2025-01-01 ≤ d < 2025-08-01`: `standard = 19%`, `reduced9to11 = 9%`, `former5to11 = 5%`,
      `reclassified9to21 = 9%`;
    - `d ≥ 2025-08-01` (`Legea nr. 141/2025`): `standard = 21%`, `reduced9to11 = 11%`,
      `former5to11 = 11%`, `reclassified9to21 = 21%`. -/
theorem vatRateOnVerdict_eq (cat : VatSupplyCategory) (d : Day) :
    vatRateOnVerdict cat d =
      if d < vatRateMinValidDay then .blocked (.beforeCoverage vatRateMinValidDay)
      else if d < vatTransitionDay then
        match cat with
        | .standard          => .value (pctRate 19)
        | .reduced9to11      => .value (pctRate 9)
        | .former5to11       => .value (pctRate 5)
        | .reclassified9to21 => .value (pctRate 9)
      else
        match cat with
        | .standard          => .value (pctRate 21)
        | .reduced9to11      => .value (pctRate 11)
        | .former5to11       => .value (pctRate 11)
        | .reclassified9to21 => .value (pctRate 21) := by
  unfold vatRateOnVerdict Schedule.eval Schedule.on Schedule.stepOn
  simp only [RoFiscal.Parameters.Vat.standardVatRate, RoFiscal.Parameters.Vat.reducedVatRate,
    RoFiscal.Parameters.Vat.secondReducedVatRate, List.foldl, vatRateMinValidDay, vatTransitionDay,
    Option.any_none, Bool.false_eq_true, ite_false]
  by_cases h1 : d < ymd 2025 1 1
  · have h2 : d < ymd 2025 8 1 := Int.lt_trans h1 (by decide +kernel)
    cases cat <;> simp [h1, h2, Verdict.map, Verdict.bind]
  · by_cases h2 : d < ymd 2025 8 1
    · have h3 : ¬ ymd 2025 8 1 ≤ d := Int.not_le.mpr h2
      cases cat <;> simp [h1, h2, h3, Verdict.map, Verdict.bind, wholePercent, pctRate]
    · have h3 : ymd 2025 8 1 ≤ d := Int.not_lt.mp h2
      cases cat <;> simp [h1, h2, h3, Verdict.map, Verdict.bind, wholePercent, pctRate]

/-- `vatRateOn` in the same three windows: `none` before `2025-01-01`, then the rate of the window. -/
theorem vatRateOn_eq (cat : VatSupplyCategory) (d : Day) :
    vatRateOn cat d =
      if d < vatRateMinValidDay then none
      else if d < vatTransitionDay then
        match cat with
        | .standard          => some (pctRate 19)
        | .reduced9to11      => some (pctRate 9)
        | .former5to11       => some (pctRate 5)
        | .reclassified9to21 => some (pctRate 9)
      else
        match cat with
        | .standard          => some (pctRate 21)
        | .reduced9to11      => some (pctRate 11)
        | .former5to11       => some (pctRate 11)
        | .reclassified9to21 => some (pctRate 21) := by
  unfold vatRateOn
  rw [vatRateOnVerdict_eq]
  by_cases h1 : d < vatRateMinValidDay
  · simp [h1]
  · by_cases h2 : d < vatTransitionDay <;> cases cat <;> simp [h1, h2]

/-- VAT rate of a supply category on a day, in whole percent. -/
def vatRatePctOn (cat : VatSupplyCategory) (d : Day) : Verdict Nat :=
  (vatRateOnVerdict cat d).map (·.num)

/-- Every day before `2025-01-01` returns `none` for any supply category. -/
theorem vatRateOn_pre2025_none (cat : VatSupplyCategory) (d : Day) (h : d < vatRateMinValidDay) :
    vatRateOn cat d = none := by
  rw [vatRateOn_eq]
  simp [h]

/-- `2016-06-01` (when the standard VAT rate was 20%, not 19%) is before coverage. -/
theorem vat_reg_v6_2016_06_01_rejected :
    vatRateOn .standard (ymd 2016 6 1) = none ∧
    vatRateOnVerdict .standard (ymd 2016 6 1) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- `2023-06-01` (when qualifying housing was 5%, not 9%) is before coverage on `.reclassified9to21`. -/
theorem vat_reg_v6_2023_06_01_housing_rejected :
    vatRateOn .reclassified9to21 (ymd 2023 6 1) = none ∧
    vatRateOnVerdict .reclassified9to21 (ymd 2023 6 1) = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- Regression theorem for Opus V-6: `2025-01-01` (first day of pinned Law 254/2024 window) returns 19%. -/
theorem vat_reg_v6_2025_01_01_valid :
    vatRateOn .standard (ymd 2025 1 1) = some (pctRate 19) ∧
    vatRateOnVerdict .standard (ymd 2025 1 1) = .value (pctRate 19) := by
  decide +kernel

/-- Statutory rate applicable to a supply without prior advance/early invoice (Art. 281(1), Art. 282(1), Art. 291(4)):
    depends ONLY on `chargeableEventDay` (delivery/service completion), NOT on a later Art. 319 invoice date! -/
def supplyVatRate (chargeableEventDay _invoiceDay : Day) (c : VatSupplyCategory) : Option Rate :=
  vatRateOn c chargeableEventDay

/-- Exact `Rat` VAT in bani charged when an advance is collected/invoiced on `advDay` (Art. 282(2)(a)-(b), Art. 291(4)). -/
def advanceVat (advDay : Day) (c : VatSupplyCategory) (advBaseBani : Bani) : Option Rat :=
  (vatRateOn c advDay).map (·.exactBani advBaseBani)

/-- Exact `Rat` final VAT in bani due on `baseBani` at the chargeable-event date `deliveryDay` (Art. 291(4), (6)). -/
def finalVat (deliveryDay : Day) (c : VatSupplyCategory) (baseBani : Bani) : Option Rat :=
  (vatRateOn c deliveryDay).map (·.exactBani baseBani)

/-- Exact `Rat` regularization adjustment required by Art. 291(6) on an advance base when the rate changes
    between advance chargeability (`advDay`) and delivery (`deliveryDay`).
    Returns `none` if chronology is reversed (`deliveryDay < advDay`, Astra M1) or either day is pre-2025. -/
def evalRegularizationDelta (advDay deliveryDay : Day) (c : VatSupplyCategory) (advBaseBani : Bani) : Option Rat :=
  if deliveryDay < advDay then none
  else
    match finalVat deliveryDay c advBaseBani, advanceVat advDay c advBaseBani with
    | some f, some a => some (f - a)
    | _, _ => none

/-- Exact `Rat` VAT due at delivery on a supply with total base `totalBaseBani` and prior advance `advBaseBani`:
    VAT on remaining balance at delivery rate PLUS Art. 291(6) regularization on the advance.
    Returns `none` if chronology is reversed (`deliveryDay < advDay`, Astra M1) or either day is pre-2025. -/
def evalDeliverySettlementVat (advDay deliveryDay : Day) (c : VatSupplyCategory)
    (totalBaseBani advBaseBani : Bani) : Option Rat :=
  if deliveryDay < advDay then none
  else
    match vatRateOn c deliveryDay, evalRegularizationDelta advDay deliveryDay c advBaseBani with
    | some r, some delta => some (r.exactBani (totalBaseBani - advBaseBani) + delta)
    | _, _ => none

/-- Witness 1 (Art. 281(1) + Art. 291(4) + Art. 319):
    A supply delivered on `2025-07-31` and invoiced on `2025-08-05` (within Art. 319 deadline, no prior advance)
    takes the `19%` rate in force on `2025-07-31`, NOT `21%`.
    On a `10,000.00 RON` (`1_000_000` bani) base, exact VAT is `1,900.00 RON` (`190_000` bani). -/
theorem witness_july31_delivery_aug5_invoice_is_19pct :
    (supplyVatRate (ymd 2025 7 31) (ymd 2025 8 5) .standard).map Rate.toRat = some ((19 : Rat) / 100) ∧
    (vatRateOn .standard (ymd 2025 8 5)).map Rate.toRat = some ((21 : Rat) / 100) ∧
    (supplyVatRate (ymd 2025 7 31) (ymd 2025 8 5) .standard).map (fun r => r.exactBani 1000000) = some 190000 := by
  decide +kernel

/-- Witness 2 (All 4 real 2025-08-01 transition tracks on `1,000.00 RON` = `100_000` bani base,
    advance `2025-07-15` -> delivery `2025-08-10`):
    - `standard` (`19% → 21%`): advance `190 lei`, delta **`+20 lei`** (`2_000` bani), final `210 lei`;
    - `reduced9to11` (`9% → 11%`): advance `90 lei`, delta **`+20 lei`** (`2_000` bani), final `110 lei`;
    - `former5to11` (`5% → 11%`, books/firewood): advance `50 lei`, delta **`+60 lei`** (`6_000` bani), final `110 lei`;
    - `reclassified9to21` (`9% → 21%`, veterinary medicines): advance `90 lei`, delta **`+120 lei`** (`12_000` bani), final `210 lei`. -/
theorem witness_all_four_2025_08_01_transitions_on_1000_lei :
    -- 1. standard: 19% -> 21% (+20 lei)
    advanceVat (ymd 2025 7 15) .standard 100000 = some 19000 ∧
    evalRegularizationDelta (ymd 2025 7 15) (ymd 2025 8 10) .standard 100000 = some 2000 ∧
    finalVat (ymd 2025 8 10) .standard 100000 = some 21000 ∧
    -- 2. reduced9to11: 9% -> 11% (+20 lei)
    advanceVat (ymd 2025 7 15) .reduced9to11 100000 = some 9000 ∧
    evalRegularizationDelta (ymd 2025 7 15) (ymd 2025 8 10) .reduced9to11 100000 = some 2000 ∧
    finalVat (ymd 2025 8 10) .reduced9to11 100000 = some 11000 ∧
    -- 3. former5to11: 5% -> 11% (+60 lei)
    advanceVat (ymd 2025 7 15) .former5to11 100000 = some 5000 ∧
    evalRegularizationDelta (ymd 2025 7 15) (ymd 2025 8 10) .former5to11 100000 = some 6000 ∧
    finalVat (ymd 2025 8 10) .former5to11 100000 = some 11000 ∧
    -- 4. reclassified9to21: 9% -> 21% (+120 lei)
    advanceVat (ymd 2025 7 15) .reclassified9to21 100000 = some 9000 ∧
    evalRegularizationDelta (ymd 2025 7 15) (ymd 2025 8 10) .reclassified9to21 100000 = some 12000 ∧
    finalVat (ymd 2025 8 10) .reclassified9to21 100000 = some 21000 := by
  decide +kernel

/-- Universal exact-`Rat` regularization delta across the 2025-08-01 transition for ALL 4 supply categories
    (`standard`: `+2%`, `reduced9to11`: `+2%`, `former5to11`: `+6%`, `reclassified9to21`: `+12%`) and ANY base `baseBani`
    with `advDay ∈ [2025-01-01, 2025-08-01)` and `deliveryDay ≥ 2025-08-01`! -/
theorem regularization_delta_across_transition
    (advDay deliveryDay : Day) (c : VatSupplyCategory) (baseBani : Bani)
    (hAdvMin : vatRateMinValidDay ≤ advDay)
    (hAdv : advDay < vatTransitionDay) (hDel : vatTransitionDay ≤ deliveryDay) :
    evalRegularizationDelta advDay deliveryDay c baseBani =
      some ((baseBani : Rat) * ((transitionDeltaPct c : Nat) : Rat) / 100) := by
  have hMinLtTrans : vatRateMinValidDay < vatTransitionDay := by decide +kernel
  have hChrono : ¬ (deliveryDay < advDay) := Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hAdv) hDel)
  have hNotAdvPre : ¬ (advDay < vatRateMinValidDay) := Int.not_lt.mpr hAdvMin
  have hNotDelPre : ¬ (deliveryDay < vatRateMinValidDay) :=
    Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hMinLtTrans) hDel)
  have hNotDel : ¬ (deliveryDay < vatTransitionDay) := Int.not_lt.mpr hDel
  unfold evalRegularizationDelta finalVat advanceVat
  simp only [vatRateOn_eq]
  unfold pctRate Rate.exactBani Rate.toRat transitionDeltaPct
  simp only [hChrono, hNotAdvPre, hNotDelPre, hAdv, hNotDel, ↓reduceIte]
  cases c <;> simp only [Option.map_some] <;> congr 1 <;> grind

/-- Universal exact-`Rat` zero-penny-drift identity (pre-document-rounding):
    whenever advance and delivery fall in the valid domain (`≥ 2025-01-01`) with valid chronology,
    `advanceVat + evalRegularizationDelta = finalVat` identically! -/
theorem advance_plus_regularization_eq_final
    (advDay deliveryDay : Day) (c : VatSupplyCategory) (baseBani : Bani)
    (a delta : Rat)
    (hAdv : advanceVat advDay c baseBani = some a)
    (hReg : evalRegularizationDelta advDay deliveryDay c baseBani = some delta) :
    finalVat deliveryDay c baseBani = some (a + delta) := by
  unfold evalRegularizationDelta at hReg
  split at hReg
  · cases hReg
  · rw [hAdv] at hReg
    cases hF : finalVat deliveryDay c baseBani with
    | none => rw [hF] at hReg; cases hReg
    | some f =>
        rw [hF] at hReg
        cases hReg
        congr 1
        grind

/-- Specialized exact-`Rat` zero-penny-drift theorem across the 2025-08-01 transition
    (with explicit category-specific `transitionDeltaPct c`!). -/
theorem transition_zero_penny_drift
    (advDay deliveryDay : Day) (c : VatSupplyCategory) (baseBani : Bani)
    (hAdvMin : vatRateMinValidDay ≤ advDay)
    (hAdv : advDay < vatTransitionDay) (hDel : vatTransitionDay ≤ deliveryDay) :
    ∃ a delta f,
      advanceVat advDay c baseBani = some a ∧
      evalRegularizationDelta advDay deliveryDay c baseBani = some delta ∧
      finalVat deliveryDay c baseBani = some f ∧
      a + delta = f ∧
      delta = (baseBani : Rat) * ((transitionDeltaPct c : Nat) : Rat) / 100 := by
  have hReg := regularization_delta_across_transition advDay deliveryDay c baseBani hAdvMin hAdv hDel
  have hNotAdvPre : ¬ (advDay < vatRateMinValidDay) := Int.not_lt.mpr hAdvMin
  cases hA : advanceVat advDay c baseBani with
  | none =>
      unfold advanceVat at hA
      simp only [vatRateOn_eq] at hA
      simp only [hNotAdvPre, hAdv, ↓reduceIte] at hA
      cases c <;> simp at hA
  | some a =>
      have hF := advance_plus_regularization_eq_final advDay deliveryDay c baseBani a
        ((baseBani : Rat) * ((transitionDeltaPct c : Nat) : Rat) / 100) hA hReg
      exact ⟨a, (baseBani : Rat) * ((transitionDeltaPct c : Nat) : Rat) / 100,
        a + (baseBani : Rat) * ((transitionDeltaPct c : Nat) : Rat) / 100,
        rfl, hReg, hF, rfl, rfl⟩

/-- Universal split-advance conservation theorem (exact `Rat`, pre-document-rounding):
    collecting VAT on an advance portion `advBaseBani` on `advDay`, then collecting VAT on the
    remaining balance `(totalBaseBani - advBaseBani)` plus the Art. 291(6) regularization delta
    at delivery, ALWAYS sums to exact `finalVat` on `totalBaseBani` with zero drift! -/
theorem split_advance_plus_settlement_eq_total_final
    (advDay deliveryDay : Day) (c : VatSupplyCategory) (totalBaseBani advBaseBani : Bani)
    (a settle : Rat)
    (hAdv : advanceVat advDay c advBaseBani = some a)
    (hSettle : evalDeliverySettlementVat advDay deliveryDay c totalBaseBani advBaseBani = some settle) :
    finalVat deliveryDay c totalBaseBani = some (a + settle) := by
  unfold evalDeliverySettlementVat evalRegularizationDelta finalVat advanceVat at hSettle
  by_cases hChrono : deliveryDay < advDay
  · simp [hChrono] at hSettle
  · simp only [hChrono, ↓reduceIte] at hSettle
    unfold advanceVat at hAdv
    unfold finalVat
    cases hDelRate : vatRateOn c deliveryDay with
    | none => rw [hDelRate] at hSettle; cases hSettle
    | some rDel =>
        cases hAdvRate : vatRateOn c advDay with
        | none => rw [hAdvRate] at hAdv; cases hAdv
        | some rAdv =>
            rw [hAdvRate] at hAdv
            rw [hDelRate, hAdvRate] at hSettle
            simp only [Option.map_some, Option.some.injEq] at hAdv hSettle ⊢
            subst hAdv
            subst hSettle
            unfold Rate.exactBani
            have hSubInt : ((totalBaseBani - advBaseBani : Int) : Rat) =
                (totalBaseBani : Rat) - (advBaseBani : Rat) := by
              grind
            grind

/-- Same-regime invariance: when advance and delivery fall on the same side of `2025-08-01`
    within the valid domain (`≥ 2025-01-01`) with valid chronology (`advDay ≤ deliveryDay`),
    the Art. 291(6) regularization delta is identically `some 0`. -/
theorem regularization_delta_zero_same_regime
    (advDay deliveryDay : Day) (c : VatSupplyCategory) (baseBani : Bani)
    (hChrono : advDay ≤ deliveryDay)
    (hSame : (vatRateMinValidDay ≤ advDay ∧ advDay < vatTransitionDay ∧
              vatRateMinValidDay ≤ deliveryDay ∧ deliveryDay < vatTransitionDay) ∨
             (vatTransitionDay ≤ advDay ∧ vatTransitionDay ≤ deliveryDay)) :
    evalRegularizationDelta advDay deliveryDay c baseBani = some 0 := by
  have hMinLtTrans : vatRateMinValidDay < vatTransitionDay := by decide +kernel
  have hNotRev : ¬ (deliveryDay < advDay) := Int.not_lt.mpr hChrono
  unfold evalRegularizationDelta finalVat advanceVat
  simp only [vatRateOn_eq]
  rcases hSame with ⟨hAMin, hA, hDMin, hD⟩ | ⟨hA, hD⟩
  · have hNAPre : ¬ (advDay < vatRateMinValidDay) := Int.not_lt.mpr hAMin
    have hNDPre : ¬ (deliveryDay < vatRateMinValidDay) := Int.not_lt.mpr hDMin
    simp only [hNotRev, hNAPre, hNDPre, hA, hD, ↓reduceIte]
    cases c <;> simp only [Option.map_some] <;> congr 1 <;> grind
  · have hNAPre : ¬ (advDay < vatRateMinValidDay) :=
      Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hMinLtTrans) hA)
    have hNDPre : ¬ (deliveryDay < vatRateMinValidDay) :=
      Int.not_lt.mpr (Int.le_trans (Int.le_of_lt hMinLtTrans) hD)
    have hNA : ¬ (advDay < vatTransitionDay) := Int.not_lt.mpr hA
    have hND : ¬ (deliveryDay < vatTransitionDay) := Int.not_lt.mpr hD
    simp only [hNotRev, hNAPre, hNDPre, hNA, hND, ↓reduceIte]
    cases c <;> simp only [Option.map_some] <;> congr 1 <;> grind

/-!
## 5. Statutory Edge Case: External Transitional Housing Clauses
    (Legea nr. 141/2025 Art. III & Legea nr. 161/2026)

In the live `fiscal_code_official.json` snapshot of Art. 291:
- `Art. 291(2) lit. l)` restricts the 11% institutional social-housing reduced rate to nursing homes and
  children's/rehabilitation centers (`pct. 1` and `pct. 2` only); individual private residential housing
  (`≤ 120 mp`, `≤ 600,000 lei`) was removed from Art. 291(2) effective `2025-08-01`.
- Residual paragraphs `Art. 291(3^5)` and `Art. 291(3^8)` remain in the live text with broken internal
  references to repealed `alin. (3) lit. c) pct. 3` and shifted `alin. (2) lit. m) pct. 3`
  (where `lit. m)` is now hotel accommodation).
- Before `2025-08-01` (scoped to 2024–2025 under the 9% regime), a private residential home qualified for 9%
  ONLY if it met the statutory area, value (`≤ 120 mp`, `≤ 600,000 lei`), livability, and prior-acquisition
  criteria (`meetsPreAug2025Criteria = true`); a home above those limits took the 19% standard rate.
- From `2025-08-01` through `2026-07-31` (`[2025-08-01, 2026-08-01)`), the temporary 9% transitional rate
  for qualifying pre-Aug 2025 advance contracts (including the 20% advance requirement for contracts concluded
  3–31 July 2025 and separate municipal rules) lives in archived external `Legea nr. 141/2025 Art. III`, so
  eligible pre-contracts return `.blocked (.missing [.transitionalAct 1412025])` (indicating missing
  transaction-level transitional evidence required by that act: notarized pre-contract date, 20% advance proof,
  and first-purchase verification).
- From `2026-08-01` through `2026-09-30` inclusive (`[2026-08-01, 2026-10-01)`), **`Legea nr. 161/2026`**
  (MO 642 / `2026-08-04`, entry into force `2026-08-07` under Art. 78 Constitution) extends the 9%
  transitional residential housing VAT regime from entry into force through `2026-09-30` inclusive (Art. I(1)),
  grants an Art. II(1)/(4) refund right for standard 21% VAT paid between `2026-08-01` and `2026-08-06`
  (before entry into force, claimable from `2026-10-01` under Art. II(5)), and restores 9% for qualifying
  municipal deliveries from `2026-08-07` until `2026-10-01` exclusive (`2026-08-07 .. 2026-09-30`, Art. I(4)).
  Consequently, qualifying pre-Aug 2025 contracts delivered in `[2026-08-01, 2026-10-01)` MUST return
  `.blocked (.missing [.transitionalAct 1612026])` (missing transaction-level transitional/first-purchase
  evidence under the archived act; NEVER final `.value 21`), returning `.value 21` only
  from `2026-10-01` onward!
-/

def evalResidentialHousingRate
    (deliveryDay : Day)
    (meetsPreAug2025Criteria : Bool)
    (hasPreAug2025AdvanceContract : Bool) : Verdict Nat :=
  if deliveryDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if deliveryDay < vatTransitionDay then
    vatRatePctOn (if meetsPreAug2025Criteria then .reclassified9to21 else .standard) deliveryDay
  else if !meetsPreAug2025Criteria then
    vatRatePctOn .standard deliveryDay
  else if hasPreAug2025AdvanceContract && deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart then
    .blocked (.missing [.transitionalAct 1412025])
  else if hasPreAug2025AdvanceContract && deliveryDay ≤ RoFiscal.Corpus.BatchAProvenance.law161HousingVatEndDay then
    .blocked (.missing [.transitionalAct 1612026])
  else
    vatRatePctOn .standard deliveryDay

/-- The scheduled rates give, for every delivery day: before coverage before `2025-01-01`, `9%` or `19%`
    before `2025-08-01`, and `21%` from then on outside the two transitional acts. -/
theorem evalResidentialHousingRate_eq
    (deliveryDay : Day) (meetsPreAug2025Criteria hasPreAug2025AdvanceContract : Bool) :
    evalResidentialHousingRate deliveryDay meetsPreAug2025Criteria hasPreAug2025AdvanceContract =
      if deliveryDay < vatRateMinValidDay then
        .blocked (.beforeCoverage vatRateMinValidDay)
      else if deliveryDay < vatTransitionDay then
        if meetsPreAug2025Criteria then .value 9 else .value 19
      else if !meetsPreAug2025Criteria then
        .value 21
      else if hasPreAug2025AdvanceContract &&
          deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart then
        .blocked (.missing [.transitionalAct 1412025])
      else if hasPreAug2025AdvanceContract &&
          deliveryDay ≤ RoFiscal.Corpus.BatchAProvenance.law161HousingVatEndDay then
        .blocked (.missing [.transitionalAct 1612026])
      else
        .value 21 := by
  unfold evalResidentialHousingRate vatRatePctOn
  simp only [vatRateOnVerdict_eq]
  by_cases h1 : deliveryDay < vatRateMinValidDay
  · simp [h1]
  · by_cases h2 : deliveryDay < vatTransitionDay <;>
      cases meetsPreAug2025Criteria <;> simp [h1, h2, Verdict.map, pctRate]

theorem residential_housing_transitional_blocked :
    evalResidentialHousingRate (ymd 2023 6 1) true false = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalResidentialHousingRate (ymd 2025 7 31) true false = .value 9 ∧
    evalResidentialHousingRate (ymd 2025 7 31) false false = .value 19 ∧
    evalResidentialHousingRate (ymd 2026 3 15) true true = .blocked (.missing [.transitionalAct 1412025]) ∧
    evalResidentialHousingRate (ymd 2026 3 15) true false = .value 21 ∧
    evalResidentialHousingRate (ymd 2026 8 1) true true = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalResidentialHousingRate (ymd 2026 8 20) true true = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalResidentialHousingRate (ymd 2026 9 30) true true = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalResidentialHousingRate (ymd 2026 9 30) true false = .value 21 ∧
    evalResidentialHousingRate (ymd 2026 10 1) true true = .value 21 := by
  decide +kernel

/-- Regression theorem for Opus V-1 (`Legea nr. 161/2026`, MO 642 / 2026-08-04):
    qualifying pre-Aug 2025 housing contracts delivered on `2026-08-20` or `2026-09-30` (and `2026-08-01`
    under Art. II refund window) are blocked on `.transitionalAct 1612026`, while delivery on `2026-10-01`
    takes the standard `21%` VAT rate. -/
theorem vat_reg_v1_law_161_2026_extension :
    evalResidentialHousingRate (ymd 2026 8 1) true true = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalResidentialHousingRate (ymd 2026 8 20) true true = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalResidentialHousingRate (ymd 2026 9 30) true true = .blocked (.missing [.transitionalAct 1612026]) ∧
    evalResidentialHousingRate (ymd 2026 10 1) true true = .value 21 := by
  decide +kernel

/-- Statutory refund rate percentage-point spread under `Legea nr. 161/2026` Art. II (`21% - 9% = 12%`). -/
def law161ArtIIRefundRatePct : Nat := 21 - 9

/-- `Legea nr. 161/2026` Art. II(1)-(3) gap-window refund eligibility (caller-asserted boolean helper):
    covers the 6-day statutory gap `[2026-08-01, 2026-08-07)` between `Legea nr. 141/2025` Art. III expiry
    on `2026-07-31` and `Legea nr. 161/2026` entry into force on `2026-08-07` (Art. 78 Constitution 3-day rule
    after MO nr. 642 publication on `2026-08-04`), where standard 21% VAT was paid on a qualifying home
    and the `21% - 9% = 12%` difference is refundable from `2026-10-01` (Art. II(5)).
    Under Art. II(3), `isFirstQualifyingPurchase` MUST be supplied explicitly (no silent `true` default);
    for unknown buyer purchase history, use the safe public Verdict entrypoint `law161ArtIIRefundEligibleVerdict`. -/
def law161ArtIIRefundEligible
    (deliveryDay : Day)
    (paidStandard21 : Bool)
    (housingQualifies : Bool)
    (isFirstQualifyingPurchase : Bool) : Bool :=
  decide (RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart ≤ deliveryDay) &&
  decide (deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay) &&
  paidStandard21 &&
  housingQualifies &&
  isFirstQualifyingPurchase

/-- Art. II(1)–(3) requires evidence of standard VAT and a first qualifying purchase.
    A known disqualifier rules out relief even when another fact is unavailable. -/
def law161ArtIIRefundEligibleVerdict
    (deliveryDay : Day)
    (meetsPreAug2025Criteria hasPreAug2025AdvanceContract : Bool)
    (paidStandard21 isFirstQualifyingPurchase : Option Bool) : Verdict Bool :=
  if !hasPreAug2025AdvanceContract || !meetsPreAug2025Criteria ||
      deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart ||
      deliveryDay ≥ RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay then
    .value false
  else
    match paidStandard21, isFirstQualifyingPurchase with
    | some false, _ | _, some false => .value false
    | some true, some true => .value true
    | _, _ => .blocked (.missing [.transitionalAct 1612026])

/-- `Legea nr. 161/2026` Art. II(5): refund claims may be filed starting `2026-10-01`. -/
def law161ArtIIRefundClaimableOn (claimDay : Day) : Bool :=
  decide (RoFiscal.Corpus.BatchAProvenance.law161RefundClaimStart ≤ claimDay)

/-- `Legea nr. 141/2025` Art. III(4): 9% VAT window for qualifying municipal social-housing deliveries
    ("Până la data de 1 august 2026", exclusive): `[2025-08-01, 2026-08-01)` (`2025-08-01 .. 2026-07-31`). -/
def law141Municipality9PctWindow
    (deliveryDay : Day)
    (isQualifyingMunicipality : Bool) : Bool :=
  isQualifyingMunicipality &&
  decide (ymd 2025 8 1 ≤ deliveryDay) &&
  decide (deliveryDay < ymd 2026 8 1)

/-- `Legea nr. 161/2026` Art. II(4): municipal gap-window refund eligibility for deliveries in the 6-day
    statutory gap `[2026-08-01, 2026-08-07)` (`2026-08-01 .. 2026-08-06`) when standard 21% VAT was paid
    before `Legea nr. 161/2026` entered into force; the `21% - 9% = 12%` difference is claimable from `2026-10-01` (Art. II(5)). -/
def law161MunicipalityGapRefundEligible
    (deliveryDay : Day)
    (paidStandard21 : Bool)
    (isQualifyingMunicipality hasPreAug2025AdvanceContract : Bool) : Bool :=
  hasPreAug2025AdvanceContract && paidStandard21 &&
  isQualifyingMunicipality &&
  decide (RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart ≤ deliveryDay) &&
  decide (deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay)

/-- `Legea nr. 161/2026` Art. I(4): direct 9% VAT window for qualifying municipal deliveries
    ("Până la data de 1 octombrie 2026", exclusive per Art. I(1)(d) & Art. II(4) usage):
    applies ONLY from entry into force (`2026-08-07`) until `2026-10-01` exclusive (`2026-08-07 .. 2026-09-30`). -/
def law161Municipality9PctWindow
    (deliveryDay : Day)
    (isQualifyingMunicipality : Bool) : Bool :=
  isQualifyingMunicipality &&
  decide (RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay ≤ deliveryDay) &&
  decide (deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161MunicipalityVatEndDay)

/-- Pre-`2025-08-01` Art. 291(2) lit. m) pct. 4 (Legea nr. 254/2024): direct 9% VAT window
    for deliveries of buildings to municipalities for subsidised rent in `[2025-01-01, 2025-08-01)`,
    without any area, value, prior-purchase, or advance-contract restriction. -/
def preLaw141Municipality9PctWindow
    (deliveryDay : Day)
    (isQualifyingMunicipality : Bool) : Bool :=
  isQualifyingMunicipality &&
  decide (vatRateMinValidDay ≤ deliveryDay) &&
  decide (deliveryDay < vatTransitionDay)

/-- True whenever ANY statutory 9% municipal social-housing VAT window applies on `deliveryDay`:
    - `[2025-01-01, 2025-08-01)` (Art. 291(2)(m) pct. 4, no advance contract required),
    - `[2025-08-01, 2026-08-01)` (Legea 141/2025 Art. III(4), requires pre-Aug 2025 advance contract), or
    - `[2026-08-07, 2026-10-01)` (Legea 161/2026 Art. I(4), requires pre-Aug 2025 advance contract). -/
def municipality9PctWindowActive
    (deliveryDay : Day)
    (isQualifyingMunicipality : Bool)
    (hasPreAug2025AdvanceContract : Bool) : Bool :=
  preLaw141Municipality9PctWindow deliveryDay isQualifyingMunicipality ||
  (hasPreAug2025AdvanceContract &&
    (law141Municipality9PctWindow deliveryDay isQualifyingMunicipality ||
     law161Municipality9PctWindow deliveryDay isQualifyingMunicipality))

/-- Complete residential housing & municipal social-housing VAT rate evaluator (closes Opus BUG-1 & BUG-2):
    - `deliveryDay < 2025-01-01`: `.blocked (.beforeCoverage 2025-01-01)`.
    - `2025-01-01 ≤ deliveryDay < 2025-08-01` (Art. 291(2) lit. m) pct. 3–4, Legea nr. 254/2024):
      - Qualifying municipality (`isQualifyingMunicipality = true`): `.value 9` (pct. 4, independent of private buyer area/price/history);
      - Individual buyer: `.value 9` iff `meetsPreAug2025Criteria && noPriorReduced` (pct. 3 single-dwelling rule since 2024-01-01), else `.value 19`.
    - `deliveryDay ≥ 2025-08-01` (Legea nr. 141/2025 Art. III & Legea nr. 161/2026 Art. I):
      - Qualifying municipality: `.value 9` if `municipality9PctWindowActive`, else `.value 21`;
      - Individual buyer: delegates to `evalResidentialHousingRate`. -/
def evalResidentialHousingRateForBuyer
    (deliveryDay : Day)
    (meetsPreAug2025Criteria : Bool)
    (hasPreAug2025AdvanceContract : Bool)
    (noPriorReduced : Bool)
    (isQualifyingMunicipality : Bool) : Verdict Nat :=
  if deliveryDay < vatRateMinValidDay then
    .blocked (.beforeCoverage vatRateMinValidDay)
  else if deliveryDay < vatTransitionDay then
    vatRatePctOn
      (if isQualifyingMunicipality || (meetsPreAug2025Criteria && noPriorReduced) then .reclassified9to21
       else .standard) deliveryDay
  else if isQualifyingMunicipality then
    if hasPreAug2025AdvanceContract &&
      (law141Municipality9PctWindow deliveryDay true ||
       law161Municipality9PctWindow deliveryDay true) then .value 9
    else vatRatePctOn .standard deliveryDay
  else
    evalResidentialHousingRate deliveryDay meetsPreAug2025Criteria hasPreAug2025AdvanceContract

/-- The scheduled rates give, for every delivery day: before coverage before `2025-01-01`, `9%` or `19%`
    before `2025-08-01`, and for a municipality from then on `9%` inside the windows of
    `Legea nr. 141/2025` art. III alin. (4) and `Legea nr. 161/2026` art. I alin. (4), else `21%`. -/
theorem evalResidentialHousingRateForBuyer_eq
    (deliveryDay : Day)
    (meetsPreAug2025Criteria hasPreAug2025AdvanceContract noPriorReduced isQualifyingMunicipality : Bool) :
    evalResidentialHousingRateForBuyer deliveryDay meetsPreAug2025Criteria hasPreAug2025AdvanceContract
        noPriorReduced isQualifyingMunicipality =
      if deliveryDay < vatRateMinValidDay then
        .blocked (.beforeCoverage vatRateMinValidDay)
      else if deliveryDay < vatTransitionDay then
        if isQualifyingMunicipality then .value 9
        else if meetsPreAug2025Criteria && noPriorReduced then .value 9
        else .value 19
      else if isQualifyingMunicipality then
        .value (if hasPreAug2025AdvanceContract &&
          (law141Municipality9PctWindow deliveryDay true ||
           law161Municipality9PctWindow deliveryDay true) then 9 else 21)
      else
        evalResidentialHousingRate deliveryDay meetsPreAug2025Criteria hasPreAug2025AdvanceContract := by
  unfold evalResidentialHousingRateForBuyer vatRatePctOn
  simp only [vatRateOnVerdict_eq]
  by_cases h1 : deliveryDay < vatRateMinValidDay
  · simp [h1]
  · by_cases h2 : deliveryDay < vatTransitionDay
    · cases isQualifyingMunicipality <;> cases meetsPreAug2025Criteria <;> cases noPriorReduced <;>
        simp [h1, h2, Verdict.map, pctRate]
    · cases isQualifyingMunicipality
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        split <;> simp [Verdict.map, pctRate]

/-- Regression theorem for Opus BUG-1, BUG-2, and M-7:
    - BUG-1 (`2025-03-01`): individual with `meetsPreAug2025Criteria = true` and `noPriorReduced = false`
      returns `.value 19` (standard rate), while `noPriorReduced = true` returns `.value 9`;
    - BUG-2 (`2025-05-01`): qualifying municipality returns `.value 9` under Art. 291(2)(m) pct. 4 even
      with `meetsPreAug2025Criteria = false`, `hasPreAug2025AdvanceContract = false`, `noPriorReduced = false`;
    - M-7: `municipality9PctWindowActive` agrees with the 9% rate across all three windows (`2025-05-01`,
      `2026-07-31`, `2026-08-07`, `2026-09-30`) and is `false` in the `2026-08-01..2026-08-06` gap and from `2026-10-01`. -/
theorem vat_bug1_bug2_m7_verified :
    evalResidentialHousingRateForBuyer (ymd 2024 12 31) true false true false =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalResidentialHousingRateForBuyer (ymd 2024 12 31) false false false true =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalResidentialHousingRateForBuyer (ymd 2025 3 1) true false false false = .value 19 ∧
    evalResidentialHousingRateForBuyer (ymd 2025 3 1) true false true false = .value 9 ∧
    evalResidentialHousingRateForBuyer (ymd 2025 3 1) false false true false = .value 19 ∧
    evalResidentialHousingRateForBuyer (ymd 2025 5 1) false false false true = .value 9 ∧
    municipality9PctWindowActive (ymd 2025 5 1) true false = true ∧
    evalResidentialHousingRateForBuyer (ymd 2026 7 31) false true false true = .value 9 ∧
    municipality9PctWindowActive (ymd 2026 7 31) true true = true ∧
    law161Municipality9PctWindow (ymd 2026 7 31) true = false ∧
    evalResidentialHousingRateForBuyer (ymd 2026 7 31) false false false true = .value 21 ∧
    municipality9PctWindowActive (ymd 2026 7 31) true false = false ∧
    evalResidentialHousingRateForBuyer (ymd 2026 8 3) false true false true = .value 21 ∧
    municipality9PctWindowActive (ymd 2026 8 3) true true = false ∧
    evalResidentialHousingRateForBuyer (ymd 2026 8 7) false true false true = .value 9 ∧
    municipality9PctWindowActive (ymd 2026 8 7) true true = true ∧
    evalResidentialHousingRateForBuyer (ymd 2026 9 30) false true false true = .value 9 ∧
    municipality9PctWindowActive (ymd 2026 9 30) true true = true ∧
    evalResidentialHousingRateForBuyer (ymd 2026 10 1) false true false true = .value 21 ∧
    municipality9PctWindowActive (ymd 2026 10 1) true true = false := by
  decide +kernel

/-- Grounded verification of the `Legea nr. 161/2026` Art. II gap-window refund (`2026-08-01..2026-08-06`),
    12 pp spread, `2026-10-01` claim start, and Art. I(4) municipal direct-9% window (`2026-08-07..2026-09-30`):
    - `2026-08-03` (inside gap before MO publication) IS refund-eligible and NOT in the direct-9% window;
    - `2026-08-07` (entry into force) is NOT in the gap window because 9% is back in force under Art. I(1) & I(4);
    - `2026-10-01` is exclusive (`false`) for Art. I(4) direct 9% and `true` for Art. II(5) refund claim start. -/
theorem law161_artII_refund_window_verified :
    law161ArtIIRefundEligible (ymd 2026 7 31) true true true = false ∧
    law161ArtIIRefundEligible (ymd 2026 8 1) true true true = true ∧
    law161ArtIIRefundEligible (ymd 2026 8 3) true true true = true ∧
    law161ArtIIRefundEligible (ymd 2026 8 6) true true true = true ∧
    law161ArtIIRefundEligible (ymd 2026 8 7) true true true = false ∧
    law161ArtIIRefundEligible (ymd 2026 8 3) false true true = false ∧
    law161ArtIIRefundEligible (ymd 2026 8 3) true false true = false ∧
    law161ArtIIRefundRatePct = 12 ∧
    law161ArtIIRefundClaimableOn (ymd 2026 9 30) = false ∧
    law161ArtIIRefundClaimableOn (ymd 2026 10 1) = true ∧
    law161Municipality9PctWindow (ymd 2026 8 6) true = false ∧
    law161Municipality9PctWindow (ymd 2026 8 7) true = true ∧
    law161Municipality9PctWindow (ymd 2026 9 30) true = true ∧
    law161Municipality9PctWindow (ymd 2026 10 1) true = false := by
  decide +kernel

/-- Regression theorem for Astra #3 & Opus V-7 (`Legea nr. 141/2025` Art. III(4) vs `Legea nr. 161/2026` Art. I(4) & Art. II(4)-(5)):
    verifies every municipal transition boundary across:
    - `2026-07-31`: `Legea 141/2025` direct 9% (`true`), `Legea 161/2026` direct 9% (`false`), gap refund (`false`);
    - `2026-08-01`, `2026-08-03`, `2026-08-06`: NO direct 9% regime (`false`/`false`), Art. II(4) gap refund (`true`);
    - `2026-08-07`, `2026-09-30`: `Legea 161/2026` Art. I(4) direct 9% (`true`), gap refund (`false`);
    - `2026-10-01`: Art. I(4) direct 9% expired (`false`), Art. II(5) refund claims open (`true`). -/
theorem vat_reg_v7_municipal_window_and_gap_verified :
    law141Municipality9PctWindow (ymd 2026 7 31) true = true ∧
    law161Municipality9PctWindow (ymd 2026 7 31) true = false ∧
    law161MunicipalityGapRefundEligible (ymd 2026 7 31) true true true = false ∧
    law141Municipality9PctWindow (ymd 2026 8 1) true = false ∧
    law161Municipality9PctWindow (ymd 2026 8 1) true = false ∧
    law161MunicipalityGapRefundEligible (ymd 2026 8 1) true true true = true ∧
    law141Municipality9PctWindow (ymd 2026 8 3) true = false ∧
    law161Municipality9PctWindow (ymd 2026 8 3) true = false ∧
    law161MunicipalityGapRefundEligible (ymd 2026 8 3) true true true = true ∧
    law141Municipality9PctWindow (ymd 2026 8 6) true = false ∧
    law161Municipality9PctWindow (ymd 2026 8 6) true = false ∧
    law161MunicipalityGapRefundEligible (ymd 2026 8 6) true true true = true ∧
    law161Municipality9PctWindow (ymd 2026 8 7) true = true ∧
    law161MunicipalityGapRefundEligible (ymd 2026 8 7) true true true = false ∧
    law161Municipality9PctWindow (ymd 2026 9 30) true = true ∧
    law161MunicipalityGapRefundEligible (ymd 2026 9 30) true true true = false ∧
    law161Municipality9PctWindow (ymd 2026 10 1) true = false ∧
    law161ArtIIRefundClaimableOn (ymd 2026 10 1) = true := by
  decide +kernel

/-- Universal disjointness theorem (Astra #3 & Opus V-7):
    for EVERY civil day `d` and municipality flag `m`, the `Legea nr. 161/2026` Art. I(4) direct-9% window
    (`2026-08-07 ≤ d < 2026-10-01`) and the Art. II(4) gap-refund window (`2026-08-01 ≤ d < 2026-08-07`)
    are strictly disjoint. -/
theorem law161_municipality_window_gap_disjoint (d : Day) (m : Bool) :
    ¬(law161Municipality9PctWindow d m = true ∧
      law161MunicipalityGapRefundEligible d true m true = true) := by
  unfold law161Municipality9PctWindow law161MunicipalityGapRefundEligible
  rintro ⟨h1, h2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact Int.not_lt.mpr h1.1.2 h2.2

/-- Regression theorem for BLOCKER-L3-04, Astra D5, and Astra M1:
    1. `BLOCKER-L3-04`: A non-qualifying luxury home (`meetsPreAug2025Criteria = false`, e.g., `300 mp / 2M lei`)
       unconditionally returns `.value 21` from `2025-08-01` onward even with `hasPreAug2025AdvanceContract = true`
       (including `2026-03-15`, `2026-08-01`, `2026-08-20`, `2026-09-30`), while pre-Aug-2025 (`2025-07-31`) remains `.value 19`.
    2. `Astra D5` (`Legea 161/2026` Art. II(1)-(3)): buyer's first gap purchase on `2026-08-02` qualifies (`true`),
       while a second gap purchase on `2026-08-05` (`isFirstQualifyingPurchase = false`) is rejected (`false`).
    3. `Astra M1`: reversed chronology (`advDay = 2025-08-01 > deliveryDay = 2025-07-31`) returns `none` on
       BOTH `evalRegularizationDelta` and `evalDeliverySettlementVat`. -/
theorem vat_reg_l3_04_luxury_21_first_purchase_and_chrono :
    evalResidentialHousingRate (ymd 2025 7 31) false true = .value 19 ∧
    evalResidentialHousingRate (ymd 2026 3 15) false true = .value 21 ∧
    evalResidentialHousingRate (ymd 2026 8 1) false true = .value 21 ∧
    evalResidentialHousingRate (ymd 2026 8 20) false true = .value 21 ∧
    evalResidentialHousingRate (ymd 2026 9 30) false true = .value 21 ∧
    law161ArtIIRefundEligible (ymd 2026 8 2) true true true = true ∧
    law161ArtIIRefundEligible (ymd 2026 8 5) true true false = false ∧
    evalRegularizationDelta (ymd 2025 8 1) (ymd 2025 7 31) .standard 100000 = none ∧
    evalDeliverySettlementVat (ymd 2025 8 1) (ymd 2025 7 31) .standard 100000 100000 = none := by
  decide +kernel

/-- **Regression Astra `D5` & Opus `R29` (`Legea nr. 161/2026` Art. II(3) First-Purchase Verdict API):**
    - Confirmed first purchase (`some true`) on `2026-08-02` -> `.value true`.
    - Confirmed second purchase (`some false`) on `2026-08-05` -> `.value false`.
    - Unknown buyer history (`none`, including omitted default) on `2026-08-05` ->
      `.blocked (.missing [.transitionalAct 1612026])` (NEVER silently approves a second 48,000 lei refund!).
    - Outside gap window (`2026-07-31`, `2026-08-07`), failed criteria (`false`), or no pre-Aug-2025 advance
      contract (`false`) -> `.value false` even when `isFirstQualifyingPurchase = none`. -/
theorem vat_reg_d5_r29_law161_first_purchase_verdict :
    law161MunicipalityGapRefundEligible (ymd 2026 8 2) true true false = false ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 2) true true (some false) (some true) = .value false ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 2) true true none (some true) =
      .blocked (.missing [.transitionalAct 1612026]) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 2) true true (some true) (some true) = .value true ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 5) true true (some true) (some false) = .value false ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 5) true true (some true) none =
      .blocked (.missing [.transitionalAct 1612026]) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 5) true true none none =
      .blocked (.missing [.transitionalAct 1612026]) ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 7 31) true true (some true) none = .value false ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 7) true true (some true) none = .value false ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 5) false true (some true) none = .value false ∧
    law161ArtIIRefundEligibleVerdict (ymd 2026 8 5) true false (some true) none = .value false := by
  decide +kernel

/-- Art. III(1)(c)-(d), (2) of Legea 141/2025 and Arts. I and II of Legea 161/2026.
    The registry check starts in January 2023. Only the July 3-31 cohort must provide
    proof of a 20% advance paid in full by July 31. -/
def privateHousingEvidence (act : FactKey) (contractDay : Option Day)
    (noPriorSince2023 julyAdvanceProof : Option Bool) : Verdict Bool :=
  match contractDay, noPriorSince2023 with
  | _, some false => .value false
  | some day, some true =>
    if day < ymd 2025 7 3 then .value true
    else if day < ymd 2025 8 1 then
      match julyAdvanceProof with
      | some paid => .value paid
      | none => .blocked (.missing [act])
    else .value false
  | _, _ => .blocked (.missing [act])

/-- Resolve the private buyer's transitional rate only during the two delivery windows.
    The August 1-6 refund depends separately on the VAT actually paid. -/
def evalResidentialHousingRateForBuyerWithEvidence (deliveryDay : Day)
    (meetsCriteria hasAdvance noPriorSince2024 municipality : Bool)
    (contractDay : Option Day) (noPriorSince2023 julyAdvanceProof : Option Bool) : Verdict Nat :=
  let base := evalResidentialHousingRateForBuyer deliveryDay meetsCriteria hasAdvance noPriorSince2024 municipality
  let first := vatTransitionDay ≤ deliveryDay ∧ deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart
  let extended := RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay ≤ deliveryDay ∧
                  deliveryDay ≤ RoFiscal.Corpus.BatchAProvenance.law161HousingVatEndDay
  if meetsCriteria && hasAdvance && !municipality && decide (first ∨ extended) then
    let key := if first then FactKey.transitionalAct 1412025 else FactKey.transitionalAct 1612026
    match privateHousingEvidence key contractDay noPriorSince2023 julyAdvanceProof with
    | .value ok => .value (if ok then 9 else 21)
    | _ => base
  else base

theorem housingDeliveryEvidenceWindows :
    let rate := fun d => evalResidentialHousingRateForBuyerWithEvidence d true true true false
    rate (ymd 2025 8 1) (some (ymd 2025 7 2)) (some true) none = .value 9 ∧
    rate (ymd 2026 7 31) (some (ymd 2025 7 3)) (some true) none = .blocked (.missing [.transitionalAct 1412025]) ∧
    rate (ymd 2026 7 31) (some (ymd 2025 7 3)) (some true) (some false) = .value 21 ∧
    rate (ymd 2026 8 6) (some (ymd 2025 7 2)) (some true) none = .blocked (.missing [.transitionalAct 1612026]) ∧
    rate (ymd 2026 8 7) (some (ymd 2025 7 31)) (some true) (some true) = .value 9 ∧
    rate (ymd 2026 9 30) (some (ymd 2025 7 2)) (some false) none = .value 21 ∧
    rate (ymd 2026 10 1) (some (ymd 2025 7 2)) (some true) none = .value 21 := by
  decide +kernel

/-!
## 6. Combined Single-Call Calculations (Housing VAT, Law 161/2026 Refund, EU Small-Enterprise Headroom & Cross-Border)
-/

/-- Input facts for Directive 2006/112/EC Art. 284(1),(6) vs Art. 310(1) small-enterprise ceiling headroom. -/
structure EuSmallEnterpriseHeadroomFacts where
  ecbEurRon4 : Nat
deriving DecidableEq, Repr

/-- Certified result for Directive Art. 284(1),(6) domestic small-enterprise ceiling headroom. -/
structure EuSmallEnterpriseHeadroomResult where
  complies : Bool
  euDomesticCapEur : Nat
  euCapRon4 : Nat
  roThresholdRon4 : Nat
  headroomRon4 : Int
  euCapExactBani : Rat
  roThresholdBani : Bani
  headroomExactBani : Rat
  statutoryMinimumFxRon4 : Nat
deriving DecidableEq, Repr

/-- Evaluates EU Directive Art. 284(1),(6) domestic small-enterprise ceiling compliance and headroom
    at the statutory 18 January 2018 ECB reference rate (`4.6480 RON/EUR`). -/
def evalEuSmallEnterpriseHeadroom (facts : EuSmallEnterpriseHeadroomFacts) :
    Verdict EuSmallEnterpriseHeadroomResult :=
  if facts.ecbEurRon4 != ecbRate2018_01_18_ron4 then
    .blocked (.conflict 284061 284061)
  else
    let euCapRon4 : Nat := euSmallEnterpriseDomesticCapEur * facts.ecbEurRon4
    let roThresholdRon4 : Nat := roSmallEnterpriseThresholdRon * 10000
    let headroomRon4 : Int := (euCapRon4 : Int) - (roThresholdRon4 : Int)
    .value {
      complies := decide (roThresholdRon4 ≤ euCapRon4)
      euDomesticCapEur := euSmallEnterpriseDomesticCapEur
      euCapRon4 := euCapRon4
      roThresholdRon4 := roThresholdRon4
      headroomRon4 := headroomRon4
      euCapExactBani := (euCapRon4 : Rat) / 100
      roThresholdBani := roSmallEnterpriseThresholdBani
      headroomExactBani := (headroomRon4 : Rat) / 100
      statutoryMinimumFxRon4 := 46471
    }

/-- Upper bound on the calendar-year opening RON/EUR rate (ten-thousandths of a RON per EUR)
    for `Art. 310^1(15)` / Directive Art. 284c turnover consistency. Uses an explicit opening
    ECB rate when supplied, or the published year-end BNR rate from `Parameters.ExchangeRates`
    with a realistic FX tolerance band (+10% for published years, +25% for pre-table/projected years). -/
private def openingEurUpperRateRon4 (calYear : Int) (explicitRateRon4 : Option Nat) : Option Nat :=
  match explicitRateRon4 with
  | some r => if r == 0 then none else some r
  | none =>
      let closingDay := ymd (calYear - 1) 12 31
      match RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.on closingDay with
      | .inForce bnrRon4 _ => some (bnrRon4 * 110 / 100)
      | _ =>
          let fallbackRon4 := (RoFiscal.Parameters.ExchangeRates.bnrYearEndEurRate.stepOn closingDay).value
          some (fallbackRon4 * 125 / 100)

private def roTurnoverExceedsUnion (calYear : Int) (roBani unionEurCents : Nat)
    (explicitRateRon4 : Option Nat := none) : Bool :=
  if roBani == 0 then
    false
  else if unionEurCents == 0 then
    true
  else
    match openingEurUpperRateRon4 calYear explicitRateRon4 with
    | none => true
    | some upperRon4 => decide (roBani * 10000 > (unionEurCents + 1) * upperRon4)

/-- Input facts for Art. 310^2 cross-border EU small-enterprise exemption eligibility. -/
structure CrossBorderSmallEnterpriseFacts where
  evalDay : Day
  priorYearUnionEurCents : Nat
  currentYearUnionEurCents : Nat
  priorYearRoBani : Nat
  currentYearRoBani : Nat
  hasConfirmedExIdentifier : Bool
  priorOpeningYearEurRateRon4 : Option Nat := none
  currentOpeningYearEurRateRon4 : Option Nat := none
deriving DecidableEq, Repr

/-- Certified result for Art. 310^2 cross-border EU small-enterprise exemption eligibility. -/
structure CrossBorderSmallEnterpriseResult where
  eligible : Bool
  unionCapEurCents : Nat
  roCapBani : Nat
  roThresholdEffectiveDay : Day
  hasConfirmedExIdentifier : Bool
deriving DecidableEq, Repr

/-- Evaluates Art. 310^2 cross-border EU small-enterprise exemption eligibility, enforcing coverage,
    Art. 310^1(15) / Directive Art. 284c turnover sign consistency (actual turnover uses the
    calendar-year opening ECB rate, not the fixed 2018-01-18 ceiling rate), and OG 22/2025 transition. -/
def evalCrossBorderSmallEnterprise (facts : CrossBorderSmallEnterpriseFacts) :
    Verdict CrossBorderSmallEnterpriseResult :=
  let evalYear := yearOfDay facts.evalDay
  if facts.evalDay < RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first then
    .blocked (.beforeCoverage RoFiscal.Parameters.Vat.smallEnterpriseVatExemptionCeiling.earliest.first)
  else if roSmallEnterprise395kEffectiveDay ≤ facts.evalDay &&
      (roTurnoverExceedsUnion (evalYear - 1) facts.priorYearRoBani facts.priorYearUnionEurCents
          facts.priorOpeningYearEurRateRon4 ||
       roTurnoverExceedsUnion evalYear facts.currentYearRoBani facts.currentYearUnionEurCents
          facts.currentOpeningYearEurRateRon4) then
    .blocked (.conflict 310021 310021)
  else
    (crossBorderSmallEnterpriseVerdict facts.evalDay
      facts.priorYearUnionEurCents facts.currentYearUnionEurCents
      facts.priorYearRoBani facts.currentYearRoBani
      facts.hasConfirmedExIdentifier).map fun eligible =>
      {
        eligible := eligible
        unionCapEurCents := euSmallEnterpriseUnionCapEurCents
        roCapBani := roSmallEnterpriseThresholdBani
        roThresholdEffectiveDay := roSmallEnterprise395kEffectiveDay
        hasConfirmedExIdentifier := facts.hasConfirmedExIdentifier
      }

/-- Input facts for residential and municipal social-housing VAT rate and transitional windows. -/
structure ResidentialHousingVatFacts where
  deliveryDay : Day
  meetsCriteria : Bool
  hasPreTransitionAdvanceContract : Bool
  isQualifyingMunicipality : Bool
  noPriorReducedPurchaseArt291 : Option Bool
  noPriorReducedPurchaseTransitional : Option Bool
  advanceContractDay : Option Day
  julyAdvanceProof : Option Bool
  paidStandardVat : Option Bool
deriving DecidableEq, Repr

/-- Certified result combining residential housing VAT rate and municipal transitional/gap-refund flags. -/
structure ResidentialHousingVatResult where
  vatRatePct : Nat
  municipalityReducedWindowActive : Bool
  law161_2026MunicipalityWindowActive : Bool
  municipalityGapRefundEligible : Bool
deriving DecidableEq, Repr

private def validateHousingSharedFacts
    (deliveryDay : Day)
    (hasPreTransitionAdvanceContract isQualifyingMunicipality : Bool)
    (noPriorReducedPurchaseArt291 noPriorReducedPurchaseTransitional : Option Bool)
    (advanceContractDay : Option Day)
    (paidStandardVat : Option Bool) : Option Blocker :=
  if deliveryDay < vatRateMinValidDay then
    some (.beforeCoverage vatRateMinValidDay)
  else if noPriorReducedPurchaseTransitional == some true && noPriorReducedPurchaseArt291 == some false then
    some (.conflict 291021 291021)
  else if advanceContractDay.any (fun d => decide (d < vatTransitionDay) != hasPreTransitionAdvanceContract) then
    some (.conflict 291022 291022)
  else if isQualifyingMunicipality &&
      RoFiscal.Corpus.BatchAProvenance.law161RefundWindowStart ≤ deliveryDay &&
      deliveryDay < RoFiscal.Corpus.BatchAProvenance.law161EntryIntoForceDay &&
      paidStandardVat.isNone then
    some (.disputed 161021)
  else
    none

/-- Evaluates residential and municipal housing VAT rate together with all transitional window and
    Law 161/2026 municipal gap-refund flags in a single call. -/
def evalResidentialHousingVat (facts : ResidentialHousingVatFacts) : Verdict ResidentialHousingVatResult :=
  match validateHousingSharedFacts facts.deliveryDay facts.hasPreTransitionAdvanceContract
      facts.isQualifyingMunicipality facts.noPriorReducedPurchaseArt291
      facts.noPriorReducedPurchaseTransitional facts.advanceContractDay facts.paidStandardVat with
  | some blocker => .blocked blocker
  | none =>
      if facts.deliveryDay < vatTransitionDay && !facts.isQualifyingMunicipality &&
          facts.meetsCriteria && facts.noPriorReducedPurchaseArt291.isNone &&
          facts.noPriorReducedPurchaseTransitional != some true then
        .blocked (.disputed 291023)
      else
        let effNoPriorArt291 : Bool :=
          match facts.noPriorReducedPurchaseArt291 with
          | some b => b
          | none => facts.noPriorReducedPurchaseTransitional.getD false
        let effNoPriorTransitional : Option Bool :=
          if facts.noPriorReducedPurchaseArt291 == some false then some false
          else facts.noPriorReducedPurchaseTransitional
        let rateVerdict := evalResidentialHousingRateForBuyerWithEvidence
          facts.deliveryDay facts.meetsCriteria facts.hasPreTransitionAdvanceContract
          effNoPriorArt291 facts.isQualifyingMunicipality
          facts.advanceContractDay effNoPriorTransitional facts.julyAdvanceProof
        let muniWindow := municipality9PctWindowActive
          facts.deliveryDay facts.isQualifyingMunicipality facts.hasPreTransitionAdvanceContract
        let law161MuniWindow :=
          law161Municipality9PctWindow facts.deliveryDay facts.isQualifyingMunicipality &&
          facts.hasPreTransitionAdvanceContract
        let muniGapRefund := law161MunicipalityGapRefundEligible
          facts.deliveryDay (facts.paidStandardVat.getD false)
          facts.isQualifyingMunicipality facts.hasPreTransitionAdvanceContract
        rateVerdict.map fun ratePct =>
          {
            vatRatePct := ratePct
            municipalityReducedWindowActive := muniWindow
            law161_2026MunicipalityWindowActive := law161MuniWindow
            municipalityGapRefundEligible := muniGapRefund
          }

/-- Input facts for Law 161/2026 Art. II 12 pp housing VAT gap-window refund eligibility and claim window. -/
structure Law161_2026HousingRefundFacts where
  deliveryDay : Day
  meetsCriteria : Bool
  hasPreTransitionAdvanceContract : Bool
  isQualifyingMunicipality : Bool
  noPriorReducedPurchaseArt291 : Option Bool
  noPriorReducedPurchaseTransitional : Option Bool
  advanceContractDay : Option Day
  julyAdvanceProof : Option Bool
  paidStandardVat : Option Bool
  isFirstQualifyingPurchase : Option Bool
  claimDay : Option Day
deriving DecidableEq, Repr

/-- Certified result for Law 161/2026 Art. II 12 pp housing VAT refund eligibility and claim window. -/
structure Law161_2026HousingRefundResult where
  refundEligible : Bool
  refundSpreadPct : Nat
  filingWindowOpenOnClaimDay : Option Bool
  claimableOnClaimDay : Option Bool
  municipalityGapRefundEligible : Bool
deriving DecidableEq, Repr

/-- Evaluates Law 161/2026 Art. II housing VAT refund eligibility, 12 pp spread, and claim-window status
    for both private buyers (with Art. III/Art. II evidence) and municipalities in one call. -/
def evalLaw161_2026HousingRefund (facts : Law161_2026HousingRefundFacts) :
    Verdict Law161_2026HousingRefundResult :=
  match validateHousingSharedFacts facts.deliveryDay facts.hasPreTransitionAdvanceContract
      facts.isQualifyingMunicipality facts.noPriorReducedPurchaseArt291
      facts.noPriorReducedPurchaseTransitional facts.advanceContractDay facts.paidStandardVat with
  | some blocker => .blocked blocker
  | none =>
      let effNoPriorTransitional : Option Bool :=
        if facts.noPriorReducedPurchaseArt291 == some false then some false
        else facts.noPriorReducedPurchaseTransitional
      let muniGapRefund := law161MunicipalityGapRefundEligible
        facts.deliveryDay (facts.paidStandardVat.getD false)
        facts.isQualifyingMunicipality facts.hasPreTransitionAdvanceContract
      let refundVerdict : Verdict Bool :=
        if facts.isQualifyingMunicipality then
          .value muniGapRefund
        else
          match law161ArtIIRefundEligibleVerdict facts.deliveryDay facts.meetsCriteria
              facts.hasPreTransitionAdvanceContract facts.paidStandardVat
              facts.isFirstQualifyingPurchase with
          | .value true =>
              privateHousingEvidence (.transitionalAct 1612026)
                facts.advanceContractDay effNoPriorTransitional facts.julyAdvanceProof
          | other => other
      let windowOpen : Option Bool := facts.claimDay.map law161ArtIIRefundClaimableOn
      refundVerdict.map fun eligible =>
        {
          refundEligible := eligible
          refundSpreadPct := law161ArtIIRefundRatePct
          filingWindowOpenOnClaimDay := windowOpen
          claimableOnClaimDay := windowOpen.map (fun openNow => eligible && openNow)
          municipalityGapRefundEligible := muniGapRefund
        }

theorem eu_small_enterprise_headroom_verified :
    evalEuSmallEnterpriseHeadroom { ecbEurRon4 := 46480 } =
      .value {
        complies := true
        euDomesticCapEur := 85000
        euCapRon4 := 3950800000
        roThresholdRon4 := 3950000000
        headroomRon4 := 800000
        euCapExactBani := 39508000
        roThresholdBani := 39500000
        headroomExactBani := 8000
        statutoryMinimumFxRon4 := 46471
      } ∧
    evalEuSmallEnterpriseHeadroom { ecbEurRon4 := 49700 } = .blocked (.conflict 284061 284061) := by
  decide +kernel

theorem cross_border_small_enterprise_verified :
    evalCrossBorderSmallEnterprise {
      evalDay := ymd 2025 9 1
      priorYearUnionEurCents := 10000000
      currentYearUnionEurCents := 10000000
      priorYearRoBani := 39500000
      currentYearRoBani := 39500000
      hasConfirmedExIdentifier := true
    } = .value {
      eligible := true
      unionCapEurCents := 10000000
      roCapBani := 39500000
      roThresholdEffectiveDay := ymd 2025 9 1
      hasConfirmedExIdentifier := true
    } ∧
    evalCrossBorderSmallEnterprise {
      evalDay := ymd 2026 3 15
      priorYearUnionEurCents := 2000000
      currentYearUnionEurCents := 2000000
      priorYearRoBani := 9600000
      currentYearRoBani := 9600000
      hasConfirmedExIdentifier := true
    } = .value {
      eligible := true
      unionCapEurCents := 10000000
      roCapBani := 39500000
      roThresholdEffectiveDay := ymd 2025 9 1
      hasConfirmedExIdentifier := true
    } ∧
    evalCrossBorderSmallEnterprise {
      evalDay := ymd 2026 3 15
      priorYearUnionEurCents := 100
      currentYearUnionEurCents := 100
      priorYearRoBani := 30000000
      currentYearRoBani := 30000000
      hasConfirmedExIdentifier := true
    } = .blocked (.conflict 310021 310021) ∧
    evalCrossBorderSmallEnterprise {
      evalDay := ymd 2025 9 1
      priorYearUnionEurCents := 0
      currentYearUnionEurCents := 1000000
      priorYearRoBani := 5000000
      currentYearRoBani := 0
      hasConfirmedExIdentifier := true
    } = .blocked (.conflict 310021 310021) := by
  decide +kernel

theorem residential_housing_and_refund_verified :
    evalResidentialHousingVat {
      deliveryDay := ymd 2026 8 7
      meetsCriteria := true
      hasPreTransitionAdvanceContract := true
      isQualifyingMunicipality := false
      noPriorReducedPurchaseArt291 := some true
      noPriorReducedPurchaseTransitional := some true
      advanceContractDay := some (ymd 2025 7 31)
      julyAdvanceProof := some true
      paidStandardVat := none
    } = .value {
      vatRatePct := 9
      municipalityReducedWindowActive := false
      law161_2026MunicipalityWindowActive := false
      municipalityGapRefundEligible := false
    } ∧
    evalResidentialHousingVat {
      deliveryDay := ymd 2025 3 1
      meetsCriteria := true
      hasPreTransitionAdvanceContract := false
      isQualifyingMunicipality := false
      noPriorReducedPurchaseArt291 := none
      noPriorReducedPurchaseTransitional := none
      advanceContractDay := none
      julyAdvanceProof := none
      paidStandardVat := none
    } = .blocked (.disputed 291023) ∧
    evalLaw161_2026HousingRefund {
      deliveryDay := ymd 2026 8 3
      meetsCriteria := true
      hasPreTransitionAdvanceContract := true
      isQualifyingMunicipality := false
      noPriorReducedPurchaseArt291 := some true
      noPriorReducedPurchaseTransitional := some true
      advanceContractDay := some (ymd 2025 7 2)
      julyAdvanceProof := none
      paidStandardVat := some true
      isFirstQualifyingPurchase := some true
      claimDay := some (ymd 2026 10 1)
    } = .value {
      refundEligible := true
      refundSpreadPct := 12
      filingWindowOpenOnClaimDay := some true
      claimableOnClaimDay := some true
      municipalityGapRefundEligible := false
    } ∧
    evalLaw161_2026HousingRefund {
      deliveryDay := ymd 2026 8 3
      meetsCriteria := false
      hasPreTransitionAdvanceContract := true
      isQualifyingMunicipality := true
      noPriorReducedPurchaseArt291 := none
      noPriorReducedPurchaseTransitional := none
      advanceContractDay := none
      julyAdvanceProof := none
      paidStandardVat := none
      isFirstQualifyingPurchase := none
      claimDay := some (ymd 2026 10 1)
    } = .blocked (.disputed 161021) := by
  decide +kernel

end RoFiscal.OtherActs.VatDirectiveBridge
