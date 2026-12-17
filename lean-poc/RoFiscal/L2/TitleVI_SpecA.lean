-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title VI (Non-Residents Withholding Tax, Arts. 221-264).
-- ABOUTME: Uses core Lean 4.36.0 with exact Rat arithmetic, Verdict uncertainty/blocking, gross-up & FX exactness, and SHA-256 citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T07

namespace RoFiscal.L2.TitleVI_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `fiscal_code_official.json`)

Every operational Title VI statutory node formalized in this module (Arts. 221–231 and Cap. V
Arts. 255–264) is pinned below and kernel-verified fresh against `RoFiscal.Generated.CF.T07.tree`.
-/

/-- Exact active Title VI statutory nodes formalized in this module (55 nodes). -/
def titleVI_cites : List Cite := [
  { art := 22100, para := 0,    textSha := 0x558c28fdd74b4e4326a47ac23287b7542f641054ae6bdf86dd825ef241384b4b }, -- Art. 221
  { art := 22200, para := 0,    textSha := 0x51002115bfcc091786683e3909f211175a261e5de5bbe6f727f603da98c3df1a }, -- Art. 222
  { art := 22300, para :=  100, textSha := 0x7325b5a1cab7283082484d70c2d61f22b0baa6cd3c8226b9bc9c0ccf27ab1c84 }, -- Art. 223(1)
  { art := 22300, para :=  200, textSha := 0x660e175809a8face1645d00538f027ed949ff947de1b7749640a29a2dc3e08bc }, -- Art. 223(2)
  { art := 22300, para :=  300, textSha := 0x972e37acd92367f1741b08aeb92502e13caceb38b8ce67e5a94213be3304933b }, -- Art. 223(3)
  { art := 22300, para :=  400, textSha := 0x331f344234d5f91b3a1492161855f619b7af308a99a94824628dc06b26ab1c4e }, -- Art. 223(4)
  { art := 22400, para :=  100, textSha := 0xaeda626682507ed894e76d8dca197461f44bd8b2c5e0b81c9fe13def8c1f4ece }, -- Art. 224(1)
  { art := 22400, para :=  200, textSha := 0x66959d1974dcc72a674b119d63f871fe906a23de172440a3d3f5fed2785a1267 }, -- Art. 224(2)
  { art := 22400, para :=  300, textSha := 0xab5a2c39398ce16d99e632bf38d7b9bfb223bce270250ea477f541ae72ce6728 }, -- Art. 224(3)
  { art := 22400, para :=  400, textSha := 0xfd70b24895532f752a0102bb071172ed5805c4ec8139bd3742992a6dfb5c208f }, -- Art. 224(4)
  { art := 22400, para :=  500, textSha := 0xb5b37859dc75a65fe2ec48d18c1d6e5c8236af50daec536e98b09657ed1ca90a }, -- Art. 224(5)
  { art := 22400, para :=  600, textSha := 0x91ae1086d2b97dcb08e48f0c7092ebb64f18ef9a422a1e59d4c8de80f532d533 }, -- Art. 224(6)
  { art := 22400, para :=  800, textSha := 0x5c46817e94439c944c3e9d6331fea692a3d097f1c373461150bd3efa89b4eef3 }, -- Art. 224(8)
  { art := 22400, para :=  900, textSha := 0x5a24ddadd419d72116e43c30b75d4a406499ab0d86c3ea794390d417c0950828 }, -- Art. 224(9)
  { art := 22500, para :=  100, textSha := 0x25bab7912d6308c956ec29f86823598fe530d1dce5eb8f53121cbb258a916574 }, -- Art. 225(1)
  { art := 22500, para :=  200, textSha := 0xbbeb5fc2517be8a39104920c6646bff1608b0850d86505e65e691cee476da7df }, -- Art. 225(2)
  { art := 22500, para :=  300, textSha := 0x3f0c158ff51f771784e1892d8f581873e6228d8647bbd3a71001321266649ef3 }, -- Art. 225(3)
  { art := 22500, para :=  400, textSha := 0x727a3d4143529cea23453841e92c59b88723cd37d3b109f58b5b7047678667b7 }, -- Art. 225(4)
  { art := 22600, para :=  100, textSha := 0x438d6e7198309894d3546cfb4f1e658d5fec4c64d3b8c4af965c99c8a563eaf7 }, -- Art. 226(1)
  { art := 22600, para :=  200, textSha := 0xf0782322dc99c7bb5d22d410e3b8c626b7d7b0f9d1eed48a054c5318d42eaa2d }, -- Art. 226(2)
  { art := 22600, para :=  300, textSha := 0x0bf7e841004d8c28b90b5265f4a1cf77cbb6d2bc44517176a47dfce57b8c7990 }, -- Art. 226(3)
  { art := 22600, para :=  400, textSha := 0xe7959ee9158ab303b8b4f4c48037d87fd561087bb1cc063a6b441d086b808e7f }, -- Art. 226(4)
  { art := 22700, para :=  100, textSha := 0x9b5a63329a0f9aaf3b1fe4025fa1f03a96182af7795cc89258f748ee9afe98f9 }, -- Art. 227(1)
  { art := 22700, para :=  200, textSha := 0x84a09c88f17cd8269ae0007d054a75609b08b79612415c0698d03e21649da1a5 }, -- Art. 227(2)
  { art := 22700, para :=  300, textSha := 0x3df8c9b358a858e12bc8ce58cecc1ce5748e8072b486eeae7d2938f6e10a6dc5 }, -- Art. 227(3)
  { art := 22800, para :=  100, textSha := 0xf5106b934693d9e801fa86923d1079f58d38438430816580bc3e74ed88423f81 }, -- Art. 228(1)
  { art := 22800, para :=  200, textSha := 0x240879f335aa8fab7ee2a2f8836294ea7919f73185d851e6480742d211513337 }, -- Art. 228(2)
  { art := 22900, para :=  100, textSha := 0x486ca319b80a77d157a24d3e931afbe75504b31c0a32206be0bc30cfc1caba97 }, -- Art. 229(1)
  { art := 22900, para :=  200, textSha := 0x9669386603968c4f5ad5a56da806bc42d372ecb9bf5391837f86ddb17a24dc54 }, -- Art. 229(2)
  { art := 23000, para :=  100, textSha := 0x9454031a7130a19d7b0b899fc0d338c83431aaa8203608fa71ce38cae4d5d2de }, -- Art. 230(1)
  { art := 23000, para :=  200, textSha := 0x1a820750071a8f6778a908fd7aa049c3402a81ace6aaf941bfe0be95dc1233e7 }, -- Art. 230(2)
  { art := 23000, para :=  201, textSha := 0x560de91c79dd70fc917c80db38280a49da66771b2b2f493d2599434c85fc8922 }, -- Art. 230(2^1)
  { art := 23000, para :=  400, textSha := 0x57bb77c320188583fb8c3141e6c5d41b884996216a02ffd8649a63af1be56980 }, -- Art. 230(4)
  { art := 23000, para :=  500, textSha := 0x3c4e4e6ab024a1b26dcbb017dd32e365100df6cdb8ad41b001e440e8b124c2aa }, -- Art. 230(5)
  { art := 23100, para :=  100, textSha := 0x4138b2d2be0119aac39aa4d5a7f201afaa03e0e649c49e699dd21fb3fb7fadd1 }, -- Art. 231(1)
  { art := 23100, para :=  101, textSha := 0xddc74340de89a50cf168e36752204651d3f579d2a9f73383f69d5324523591d4 }, -- Art. 231(1^1)
  { art := 25500, para :=  100, textSha := 0x1b0f23dcfed165674f738ec5e2b5374cd6541063a1755902c5e25403f9c8b646 }, -- Art. 255(1)
  { art := 25500, para :=  200, textSha := 0x0d3593e25390e01f05753f9698b57a45d20176a8aa08679ff42a5bd9231b7c7a }, -- Art. 255(2)
  { art := 25500, para :=  300, textSha := 0x262a27d80fdabb0280505007efb82db04471cb902861febac6e5bafcd6ffd746 }, -- Art. 255(3)
  { art := 25500, para :=  400, textSha := 0xc0f60faea00cb8d10784502064efe83a82cff08a9449a7a90158b0a980d0366b }, -- Art. 255(4)
  { art := 25500, para :=  500, textSha := 0xb4c907461bb75913858ee7e7187790a9d80500c014cda6c7a51fe788269bee53 }, -- Art. 255(5)
  { art := 25500, para :=  700, textSha := 0xbab68d77cc147c5759cf2d226fa1abccb91625f9da8702cde5508c5ae53ffd87 }, -- Art. 255(7)
  { art := 25500, para :=  800, textSha := 0xc8b31df8ce3669d4daa1e47fefb38e550a9e3d1275f1db416e025b70ce97c083 }, -- Art. 255(8)
  { art := 25500, para := 1000, textSha := 0xac7dd28ce8c06e3073f0e21c84429cd6c03f44d0cff056778fdb6a7ec7225331 }, -- Art. 255(10)
  { art := 25500, para := 1100, textSha := 0xa3d2bb07c6de8a72e08d95ac512880f705d566ee3b6a1eb3324458f1bf404570 }, -- Art. 255(11)
  { art := 25500, para := 1200, textSha := 0x143cdb6619b42b7d9168d69325fc8ceb93168626219df19ba9e9467da014b53b }, -- Art. 255(12)
  { art := 25500, para := 1400, textSha := 0x96e2ffb8e9850c195da76daa2bfe3d2454782e29cb0dc7f411254b9e7083b59d }, -- Art. 255(14)
  { art := 25600, para := 0,    textSha := 0x6eaeb9270a57a8f2103298ebb537e0247c5ebdd560b490cbb4c82435980f5734 }, -- Art. 256
  { art := 25700, para := 0,    textSha := 0x983b7a536ab7b9620aea40722b58e96ecfbb1c49db1c33c2d54bc03641b83518 }, -- Art. 257
  { art := 25800, para := 0,    textSha := 0x7803ba75f193072ca45186b37cc539e5883b21a3e6034fa517f4f94f948062bc }, -- Art. 258
  { art := 25900, para :=  100, textSha := 0x5fa3dd168fae9440af66f60d8a6309ae54669a5f77407fc39626e804c34160d0 }, -- Art. 259(1)
  { art := 25900, para :=  200, textSha := 0x13adbd86b236a9492c3904d14ddfd7462b25bbbd98b584bf8fa0bf783a77e309 }, -- Art. 259(2)
  { art := 26000, para :=  100, textSha := 0x54451b0f617a47dcfcb7227aa0bd014d974b2e2fce91324147fb4ce946cab7d5 }, -- Art. 260(1)
  { art := 26000, para :=  200, textSha := 0xd24ed22ba2546a46b71ba7d209b0653bc9a67ed59e599d6bec61ed3cbfe98703 }, -- Art. 260(2)
  { art := 26400, para := 0,    textSha := 0x4bbb6b011dab08de4ad08940e0ad8813928a413121ae9bf95141a59ca8185606 }  -- Art. 264
]

/-- Check that a pinned `Cite` exists, is active (not repealed/eliminated), and matches the SHA-256 digest in `t`. -/
def citeMatchesTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

theorem titleVI_cites_count : titleVI_cites.length = 55 := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 55 Title VI statutory nodes is live and byte-identical
    (after `normalize_v1`) to `RoFiscal.Generated.CF.T07.tree` from official `legislatie.just.ro`! -/
theorem titleVI_cites_fresh :
    titleVI_cites.all (citeMatchesTree RoFiscal.Generated.CF.T07.tree) = true := by
  decide +kernel

/-- Negative control: mutating any single digit of a cited SHA-256 hash immediately fails `citeMatchesTree`. -/
theorem titleVI_cites_catches_mutation :
    citeMatchesTree RoFiscal.Generated.CF.T07.tree { art := 22400, para := 400, textSha := 12345 } = false := by
  decide +kernel

/-- Corpus sentinel: `Art. 231(2)` and repealed Cap. III/IV `Arts. 238–254` are confirmed repealed in `T07.tree`. -/
theorem titleVI_repealed_sentinels :
    (match RoFiscal.Generated.CF.T07.tree.find 23100 with
     | some a => match a.paras.find 200 with | some p => p.repealed | none => false
     | none => false) = true ∧
    (match RoFiscal.Generated.CF.T07.tree.find 23800 with
     | some a => a.repealed | none => false) = true ∧
    (match RoFiscal.Generated.CF.T07.tree.find 25400 with
     | some a => a.repealed | none => false) = true := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers, Statutory Rates, and Typed `FactKey` Aliases
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact statutory WHT rates under Title VI (`Art. 224(4)`, `OUG 156/2024`, `Legea 141/2025`). -/
def rate0Pct  : Rat := 0
def rate8Pct  : Rat := (8 : Rat) / 100
def rate10Pct : Rat := (10 : Rat) / 100
def rate16Pct : Rat := (16 : Rat) / 100
def rate50Pct : Rat := (50 : Rat) / 100

/-- Named `FactKey` aliases for Title VI missing-evidence blockers (reusing `RoFiscal.Core.FactKey`). -/
def fkTaxResidencyCert              : FactKey := .historicalText 230 2
def fkHoldingPeriodParentSub        : FactKey := .historicalText 229 1
def fkParentSubDeclaration          : FactKey := .historicalText 230 201
def fkHoldingPeriodInterestRoyalty  : FactKey := .historicalText 255 10
def fkInterestRoyaltyAttestation    : FactKey := .historicalText 255 11
def fkBnrPaymentDayRate             : FactKey := .historicalText 224 5
def fkDividendTransitionalRule      : FactKey := .transitionalAct 1412025

private theorem rat_one_sub_pos {r : Rat} (hr : r < 1) : (0 : Rat) < 1 - r := by
  have h : r + (-r) < 1 + (-r) := Rat.add_lt_add_right.mpr hr
  rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h
  exact h

private theorem rat_ne_zero_of_pos {a : Rat} (ha : (0 : Rat) < a) : a ≠ 0 := by
  intro h; rw [h] at ha; exact absurd ha (by decide +kernel)

private theorem rat_inv_pos_of_pos {a : Rat} (ha : (0 : Rat) < a) : (0 : Rat) < a⁻¹ := by
  have hne : a ≠ 0 := rat_ne_zero_of_pos ha
  by_cases hle : a⁻¹ ≤ 0
  · exfalso
    have hnonpos : a⁻¹ * a ≤ 0 * a := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt ha)
    rw [Rat.inv_mul_cancel _ hne, Rat.zero_mul] at hnonpos
    exact absurd hnonpos (by decide +kernel)
  · exact Rat.not_le.mp hle

private theorem rat_div_nonneg_of_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (rat_inv_pos_of_pos hb))

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_of_lt (Rat.not_le.mp h)

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin
  split
  · next h => exact h
  · exact Rat.le_refl

theorem ratMin_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ratMin a b := by
  unfold ratMin
  split <;> assumption

theorem ratMin_lt_one_of_left {a b : Rat} (ha : a < 1) : ratMin a b < 1 := by
  unfold ratMin
  split
  · exact ha
  · next h =>
      have hba : b < a := Rat.not_le.mp h
      by_cases h1 : 1 ≤ b
      · exfalso
        have h1a : 1 ≤ a := Rat.le_trans h1 (Rat.le_of_lt hba)
        exact Rat.not_le.mpr ha h1a
      · exact Rat.not_le.mp h1

/-!
## 3. Income Taxonomy (`Art. 223(1)`, `Art. 223(2)`, `Art. 228`)
-/

/-- Statutory routing of an income category under Title VI. -/
inductive TaxScope where
  | titleVICapI         -- Withholding tax under Title VI Cap. I (Art. 223(1) & Art. 224)
  | routedToTitleIIOrIV -- Excluded from Title VI Cap. I; taxed under Title II or Title IV (Art. 223(2), 223(4))
  | nonTaxableInRomania -- Non-taxable in Romania (Art. 228, Art. 223(1)(k) international transport carve-out)
deriving DecidableEq, Repr

/-- Complete verbatim taxonomy of non-resident Romanian-source income (`Arts. 223, 228`). -/
inductive IncomeKind where
  -- Art. 223(1) Title VI Cap. I taxable categories:
  | dividends                        -- Art. 223(1)(a): dividends from a resident
  | interestResident                 -- Art. 223(1)(b): interest from a resident
  | interestForeignPE                -- Art. 223(1)(c): interest from non-resident's Romanian PE (PE expense)
  | royaltiesResident                -- Art. 223(1)(d): royalties from a resident
  | royaltiesForeignPE               -- Art. 223(1)(e): royalties from non-resident's Romanian PE (PE expense)
  | commissionsResident              -- Art. 223(1)(f): commissions from a resident
  | commissionsForeignPE             -- Art. 223(1)(g): commissions from non-resident's Romanian PE (PE expense)
  | sportsEntertainment              -- Art. 223(1)(h): sports & entertainment activities performed in Romania
  | managementConsultancy            -- Art. 223(1)(i): management or consultancy services (anywhere performed, from RO resident/PE)
  | foreignLegalPersonDirector       -- Art. 223(1)(j): remuneration to foreign LEGAL PERSON as admin/founder/board member
  | servicesInRomania                -- Art. 223(1)(k): services performed in Romania (excl. international transport)
  | independentProfessionsInRomania  -- Art. 223(1)(l): independent professions in Romania (no PE or <= 183 days / 12m)
  | prizesContestsInRomania          -- Art. 223(1)(m): prizes from contests organized in Romania
  -- Note: Art. 223(1)(n) is REPEALED (abrogată); gambling is routed to Title IV via Art. 223(2)(i)!
  | liquidationProceeds              -- Art. 223(1)(o): liquidation proceeds & non-contribution capital reduction (excess over contribution)
  | fiduciaryTransfer                -- Art. 223(1)(p): fiduciary estate transfer to non-resident beneficiary (not settlor)
  -- Art. 223(2) exclusions (taxed under Title II or Title IV, NOT Title VI Cap. I):
  | attributableToRomanianPE         -- Art. 223(2)(a): income attributable to a Romanian PE
  | foreignLegalPersonRealEstateOrShares -- Art. 223(2)(b): foreign legal person real estate / resources / shares -> Title II
  | individualDependentActivity      -- Art. 223(2)(d): non-resident individual employment in Romania -> Title IV
  | individualDirectorRemuneration   -- Art. 223(2)(e): non-resident INDIVIDUAL admin/founder/board remuneration -> Title IV
  | pensionsAboveCeiling             -- Art. 223(2)(f): pensions above Art. 100 ceiling -> Title IV
  | individualRealEstateOrSecurities -- Art. 223(2)(g): non-resident individual real estate / securities -> Title IV
  | gamblingInRomania                -- Art. 223(2)(i): gambling practiced in Romania (Art. 108(3)) -> Title IV (NOT Title VI!)
  -- Non-taxable in Romania (Art. 228 & Art. 223(1)(k) carve-out):
  | internationalTransportAndAccessory -- Art. 223(1)(k) explicit exclusion
  | foreignCapitalMarketSecurities   -- Art. 228(1)(b): transfer of RO shares/securities on foreign capital markets
  | fiduciaryTransferToSettlor       -- Art. 228(1)(c): fiduciary transfer back to non-resident settlor
  | digitalNomadSalaryUnder183Days   -- Art. 228(1)(d): digital nomad remote salary (<= 183 days / 12m)
  | securitiesLendingTransfer        -- Art. 228(2): securities lending & collateral transfer/return
deriving DecidableEq, Repr

/-- Statutory scope classification of each `IncomeKind`. -/
def IncomeKind.scope : IncomeKind → TaxScope
  | .dividends
  | .interestResident
  | .interestForeignPE
  | .royaltiesResident
  | .royaltiesForeignPE
  | .commissionsResident
  | .commissionsForeignPE
  | .sportsEntertainment
  | .managementConsultancy
  | .foreignLegalPersonDirector
  | .servicesInRomania
  | .independentProfessionsInRomania
  | .prizesContestsInRomania
  | .liquidationProceeds
  | .fiduciaryTransfer => .titleVICapI
  | .attributableToRomanianPE
  | .foreignLegalPersonRealEstateOrShares
  | .individualDependentActivity
  | .individualDirectorRemuneration
  | .pensionsAboveCeiling
  | .individualRealEstateOrSecurities
  | .gamblingInRomania => .routedToTitleIIOrIV
  | .internationalTransportAndAccessory
  | .foreignCapitalMarketSecurities
  | .fiduciaryTransferToSettlor
  | .digitalNomadSalaryUnder183Days
  | .securitiesLendingTransfer => .nonTaxableInRomania

/-- Exact verbatim `Art. 224(4) lit. c)` scope for the 50% punitive rate:
    ONLY `Art. 223(1) lit. b)-g), i), k), l), o)`.
    Crucially EXCLUDES `a)` dividends, `h)` sports/entertainment, `j)` foreign legal-person directors,
    `m)` prizes, and `p)` fiduciary transfers! -/
def IncomeKind.eligibleFor50PctAntiHaven : IncomeKind → Bool
  | .interestResident
  | .interestForeignPE
  | .royaltiesResident
  | .royaltiesForeignPE
  | .commissionsResident
  | .commissionsForeignPE
  | .managementConsultancy
  | .servicesInRomania
  | .independentProfessionsInRomania
  | .liquidationProceeds => true
  | _ => false

/-- Exact verbatim `Art. 224(4) lit. c^1)` scope for the 10% EU/DTT individual rate:
    `Art. 223(1) lit. b)-i)` and `k)-p)` (all Title VI Cap. I categories except `a)` dividends and `j)` legal-person directors). -/
def IncomeKind.eligibleFor10PctIndividualEUOrDTT : IncomeKind → Bool
  | .interestResident
  | .interestForeignPE
  | .royaltiesResident
  | .royaltiesForeignPE
  | .commissionsResident
  | .commissionsForeignPE
  | .sportsEntertainment
  | .managementConsultancy
  | .servicesInRomania
  | .independentProfessionsInRomania
  | .prizesContestsInRomania
  | .liquidationProceeds
  | .fiduciaryTransfer => true
  | _ => false

def IncomeKind.isInterest : IncomeKind → Bool
  | .interestResident | .interestForeignPE => true
  | _ => false

def IncomeKind.isRoyalty : IncomeKind → Bool
  | .royaltiesResident | .royaltiesForeignPE => true
  | _ => false

def IncomeKind.isInterestOrRoyalty (k : IncomeKind) : Bool :=
  k.isInterest || k.isRoyalty

/-- Taxable excess base for liquidation / capital reduction (`Art. 223(1)(o)`):
    only the excess of distributions over capital contribution / fiscal value of securities is taxable. -/
def liquidationTaxableExcessMinor (distributionMinor contributionMinor : Nat) : Nat :=
  distributionMinor - contributionMinor

/-!
## 4. Beneficiary, Residency, Tax Residency Certificate (`Art. 230(2)`), and Dividend Timing
-/

inductive BeneficiaryKind where
  | naturalPerson
  | legalPerson
deriving DecidableEq, Repr

inductive ResidencyZone where
  | euMemberState        -- EU Member State (eligible for EU Directives & Art. 224(4)(c^1))
  | eeaNonEU             -- Iceland, Liechtenstein, Norway (Art. 229(1)(c^1), Art. 225, Art. 226)
  | thirdCountry         -- Non-EU, non-EEA third state
deriving DecidableEq, Repr

/-- Tax Residency Certificate evidence (`Art. 230(2)` & `HG 1/2016 pct. 19`).
    Includes the verbatim 60-day calendar carryover rule: a certificate issued for year `Y`
    remains valid during the first 60 calendar days of year `Y + 1` unless residency changed. -/
structure TaxResidencyEvidence where
  presented : Option Bool                     -- `none` = unknown; `some false` = not presented; `some true` = presented
  certYear : Option Nat := none               -- `none` = explicitly asserted valid for payment date; `some y` = issued for year `y`
  residencyUnchanged : Bool := true           -- Required for 60-day carryover into `y + 1`
  hasAuthorizedRoTranslation : Bool := true   -- Art. 230(2): original/legalized/electronic + authorized Romanian translation
deriving DecidableEq, Repr

/-- Exact validity of a Tax Residency Certificate on `(paymentYear, paymentDay)` under `Art. 230(2)`.
    First 60 calendar days of year `Y` are `[ymd Y 1 1, ymd Y 1 1 + 60)`:
    day 60 is March 1 in non-leap years and Feb 29 in leap years. -/
def TaxResidencyEvidence.validOn (ev : TaxResidencyEvidence) (paymentYear : Nat) (paymentDay : Day) : Option Bool :=
  match ev.presented with
  | none => none
  | some false => some false
  | some true =>
      if !ev.hasAuthorizedRoTranslation then
        some false
      else
        match ev.certYear with
        | none => some true
        | some cy =>
            let sameYear : Bool := cy == paymentYear
            let jan1 : Day := ymd (paymentYear : Int) 1 1
            let inFirst60DaysNextYear : Bool :=
              cy + 1 == paymentYear &&
              ev.residencyUnchanged &&
              decide (jan1 ≤ paymentDay) &&
              decide (paymentDay < jan1 + 60)
            some (sameYear || inFirst60DaysNextYear)

/-- Dividend distribution timing (`Art. 224(4)(b)`, `OUG 156/2024 Art. LXV(4)-(5)`,
    `Legea 141/2025 Art. VII(1)(h)` & `Art. VII(2)`). -/
structure DividendTiming where
  distributionDay : Day
  payerFY : FiscalYear := calendarFY 2026
  isInterimDistribution : Bool := false
  interimFYStartYear : Option Nat := none
  firstDayOfModifiedFYStarting2026 : Option Day := none
deriving DecidableEq, Repr

/-- Domestic non-resident dividend WHT rate (`Art. 224(4)(b)` + transitional acts):
    - Interim dividends prepared on 2024 calendar/modified FY statements: locked at `8%` (`OUG 156/2024 Art. LXV(5)`).
    - Interim dividends prepared on 2025 calendar/modified FY statements: locked at `10%` (`Legea 141/2025 Art. VII(2)`).
    - Calendar FY distributions: `8%` in 2024, `10%` in 2025, `16%` from `2026-01-01` (`Legea 141/2025 Art. VII(1)(h)`).
    - Modified FY (`Art. 16(5)`) distributions: `16%` starts on the FIRST DAY of the modified FY beginning in 2026
      (`Legea 141/2025 Art. VII(1)(h)`); earlier 2026 distributions inside a modified FY begun in 2025 stay at `10%`! -/
def dividendDomesticRate (dt : DividendTiming) : Verdict Rat :=
  if dt.isInterimDistribution then
    match dt.interimFYStartYear with
    | none => .blocked (.missing [fkDividendTransitionalRule])
    | some y =>
        if y < 2024 then .blocked (.outOfScope 22401)
        else if y == 2024 then .value rate8Pct
        else if y == 2025 then .value rate10Pct
        else .value rate16Pct
  else
    let d2024 := ymd 2024 1 1
    let d2025 := ymd 2025 1 1
    let d2026 := ymd 2026 1 1
    if dt.distributionDay < d2024 then
      .blocked (.outOfScope 22401)
    else if dt.distributionDay < d2025 then
      .value rate8Pct
    else if !dt.payerFY.isModified then
      if dt.distributionDay < d2026 then .value rate10Pct
      else .value rate16Pct
    else
      -- Modified FY (Art. 16(5)): 16% starts on first day of the modified FY starting in 2026
      if dt.payerFY.startYear ≥ 2026 then
        .value rate16Pct
      else
        match dt.firstDayOfModifiedFYStarting2026 with
        | some cutoff =>
            if dt.distributionDay < cutoff then .value rate10Pct
            else .value rate16Pct
        | none =>
            if dt.distributionDay < d2026 then .value rate10Pct
            else .blocked (.missing [fkDividendTransitionalRule])

/-!
## 5. EU Directive & Statutory Exemptions (`Art. 229(1)-(2)` & `Cap. V Arts. 255–264`)
-/

/-- Parent-Subsidiary Dividend Exemption inputs (`Art. 229(1)(c)` EU, `Art. 229(1)(c^1)` EEA non-EU, `Art. 229(2)` GAAR). -/
structure ParentSubInfo where
  claimed : Bool := false
  shareNum : Nat := 0
  shareDen : Nat := 100
  shareDen_pos : 0 < shareDen := by omega
  continuousHoldingDays : Option Nat := none         -- Must be ≥ 365 (1 uninterrupted year ending on payment/FY-end date)
  qualifyingLegalForm : Bool := false                -- Annex 1 Title II / Art. 43(4)(a)(ii),(b)(i)
  beneficiarySubjectToCorpTax : Bool := false        -- Annex 2 Title II / equivalent without option or exemption
  beneficiaryNotThirdStateResident : Bool := true    -- Not deemed non-EU resident under third-state DTT
  payerSubjectToProfitTax : Bool := false            -- Art. 229(1)(c)(3)(ii): RO payer pays Title II profit tax (or substitute)
  beneficiarySelfDeclaration : Option Bool := none   -- Art. 230(2) cumulative-conditions declaration
  isGenuineArrangement : Option Bool := some true    -- Art. 229(2) GAAR: `some false` = non-genuine; `none` = ask
deriving Repr

/-- Exact ≥ 10% participation test without integer truncation (`shareNum / shareDen ≥ 1 / 10`). -/
def ParentSubInfo.meets10Pct (ps : ParentSubInfo) : Bool :=
  decide (ps.shareNum * 10 ≥ ps.shareDen)

/-- Evaluate Parent-Subsidiary Dividend Exemption (`Art. 229(1)(c), (c^1)` & `Art. 229(2)`).
    Hard disqualifiers short-circuit missing evidence; unknown holding period, cert, or declaration blocks `.missing`. -/
def evalParentSubExempt (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (certValid : Option Bool) (ps : ParentSubInfo) (txnId : Nat) : Verdict Bool :=
  if kind != .dividends || bKind != .legalPerson ||
     !(zone == .euMemberState || zone == .eeaNonEU) || !ps.claimed then
    .value false
  else if !ps.meets10Pct || !ps.qualifyingLegalForm || !ps.beneficiarySubjectToCorpTax ||
          !ps.beneficiaryNotThirdStateResident || !ps.payerSubjectToProfitTax ||
          ps.isGenuineArrangement == some false then
    .value false
  else
    match ps.continuousHoldingDays with
    | some d =>
        if d < 365 then .value false
        else
          match certValid with
          | some false => .value false
          | none => .blocked (.missing [fkTaxResidencyCert])
          | some true =>
              match ps.beneficiarySelfDeclaration with
              | some false => .value false
              | none => .blocked (.missing [fkParentSubDeclaration])
              | some true =>
                  match ps.isGenuineArrangement with
                  | some true => .value true
                  | some false => .value false
                  | none => .ask (.artificialTransaction txnId) (.value false) (.value true)
    | none =>
        -- Short-circuit if cert or self-declaration is already known false
        if certValid == some false || ps.beneficiarySelfDeclaration == some false then
          .value false
        else
          .blocked (.missing [fkHoldingPeriodParentSub])

/-- Association direction between EU companies under `Art. 258 lit. b)`. -/
inductive AssociationDirection where
  | payerHoldsBeneficiary   -- Art. 258(b)(i): payer holds ≥25% direct in beneficiary
  | beneficiaryHoldsPayer   -- Art. 258(b)(ii): beneficiary holds ≥25% direct in payer
  | thirdEUCompanyHoldsBoth -- Art. 258(b)(iii): third EU-resident company holds ≥25% direct in both
deriving DecidableEq, Repr

/-- Interest & Royalties Directive Exemption inputs (`Art. 229(1)(g)` & `Arts. 255–264`). -/
structure InterestRoyaltiesInfo where
  claimed : Bool := false
  directShareNum : Nat := 0                          -- Direct holding numerator (for sister companies, min of both direct stakes)
  directShareDen : Nat := 100
  directShareDen_pos : 0 < directShareDen := by omega
  direction : AssociationDirection := .beneficiaryHoldsPayer
  continuousHoldingDays : Option Nat := none         -- Art. 255(10): ≥ 730 days (2 uninterrupted years)
  isBeneficialOwner : Bool := false                  -- Art. 255(4)-(5): own benefit, not conduit/agent/trustee
  bothEUCompaniesAnnexFormAndTax : Bool := false     -- Art. 258(a) & Art. 263
  noThirdStatePEInvolved : Bool := true              -- Art. 255(8): neither payer nor beneficiary via third-country PE
  attestationValidAtPayment : Option Bool := none    -- Art. 255(11)-(12): 1-year valid attestation presented at payment
  excludedHybridOrOver50Yr : Bool := false           -- Art. 259(1): profit-sharing/convertible/>50yr maturity
  noFraudOrAbuse : Option Bool := some true          -- Art. 260: fraud/evasion/abuse
  armsLengthLimitMinor : Option Nat := none          -- Art. 259(2): if `some lim`, exemption applies ONLY up to `lim`!
deriving Repr

/-- Exact ≥ 25% direct holding test (`directShareNum / directShareDen ≥ 1 / 4`). -/
def InterestRoyaltiesInfo.meets25PctDirect (ir : InterestRoyaltiesInfo) : Bool :=
  decide (ir.directShareNum * 4 ≥ ir.directShareDen)

/-- Evaluate Interest & Royalties Directive Exemption (`Art. 229(1)(g)` & `Arts. 255–264`).
    Applies strictly to EU Member State legal persons (not EEA non-EU) on interest/royalties. -/
def evalInterestRoyaltiesExempt (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (certValid : Option Bool) (ir : InterestRoyaltiesInfo) (txnId : Nat) : Verdict Bool :=
  if !kind.isInterestOrRoyalty || bKind != .legalPerson ||
     zone != .euMemberState || !ir.claimed then
    .value false
  else if !ir.meets25PctDirect || !ir.isBeneficialOwner || !ir.bothEUCompaniesAnnexFormAndTax ||
          !ir.noThirdStatePEInvolved || ir.excludedHybridOrOver50Yr ||
          ir.noFraudOrAbuse == some false then
    .value false
  else
    match ir.continuousHoldingDays with
    | some d =>
        if d < 730 then .value false
        else
          match certValid with
          | some false => .value false
          | none => .blocked (.missing [fkTaxResidencyCert])
          | some true =>
              match ir.attestationValidAtPayment with
              | some false => .value false
              | none => .blocked (.missing [fkInterestRoyaltyAttestation])
              | some true =>
                  match ir.noFraudOrAbuse with
                  | some true => .value true
                  | some false => .value false
                  | none => .ask (.artificialTransaction txnId) (.value false) (.value true)
    | none =>
        if certValid == some false || ir.attestationValidAtPayment == some false then
          .value false
        else
          .blocked (.missing [fkHoldingPeriodInterestRoyalty])

/-- Other specific exemptions under `Art. 229(1)` (`lit. a), b), d), e), f), h)`). -/
inductive SpecificArt229Exemption where
  | none
  | publicDebtOrBnrInterest                           -- Art. 229(1)(a)
  | prospectusCorporateBondInterest (isAffiliated : Bool) -- Art. 229(1)(b): exempt iff NOT affiliated
  | publicFundedFestivalPrize                         -- Art. 229(1)(d): natural person
  | publicFundedStudentPrize                          -- Art. 229(1)(e): natural person
  | gratuitousAgreementConsultancy                    -- Art. 229(1)(f): foreign legal person
  | euEeaPensionFundInterest (hasEOI : Bool)          -- Art. 229(1)(h): EU/EEA pension fund with EOI instrument
deriving DecidableEq, Repr

def SpecificArt229Exemption.applies (ex : SpecificArt229Exemption)
    (kind : IncomeKind) (bKind : BeneficiaryKind) (zone : ResidencyZone) : Bool :=
  match ex with
  | .none => false
  | .publicDebtOrBnrInterest => kind.isInterest
  | .prospectusCorporateBondInterest isAff => kind.isInterest && !isAff
  | .publicFundedFestivalPrize => kind == .prizesContestsInRomania && bKind == .naturalPerson
  | .publicFundedStudentPrize => kind == .prizesContestsInRomania && bKind == .naturalPerson
  | .gratuitousAgreementConsultancy => kind == .managementConsultancy && bKind == .legalPerson
  | .euEeaPensionFundInterest hasEOI =>
      kind.isInterest && (zone == .euMemberState || zone == .eeaNonEU) && hasEOI

/-!
## 6. Gross-Up (`Art. 224(5)` / `Art. 231(1^1)`), FX Conversion (`Art. 224(5)`), and Deadlines (`Art. 224(5)`, `Art. 231`)
-/

inductive PaymentCurrency where
  | RON
  | EUR
  | USD
  | otherFCY
deriving DecidableEq, Repr

/-- Exact rational gross-up tax when Romanian payer bears the WHT (`payerBearsTax = true`):
    `tax = net * rate / (1 - rate)` so that `tax / (net + tax) = rate` identically! -/
def grossUpTax (net rate : Rat) : Rat :=
  net * rate / (1 - rate)

/-- Exact rational grossed-up income when payer bears WHT: `gross = net + tax`. -/
def grossUpGross (net rate : Rat) : Rat :=
  net + grossUpTax net rate

/-- Exact conversion of foreign-currency minor units (e.g. euro-cents) to RON minor units (bani)
    at the BNR exchange rate valid for the payment day (communicated on the preceding banking day,
    stored with 4 decimals `ron4`, e.g., `49750` = `4.9750 RON/FCY`).
    Since 1 FCY = 100 cents and 1 RON = 100 bani, `cents * (ron4 / 10000)` is exact in bani! -/
def convertFcyMinorToRonBani (amountFcyMinor : Rat) (bnr : BnrRate) : Rat :=
  amountFcyMinor * (bnr.ron4 : Rat) / 10000

/-- Monthly D100 declaration and payment deadline (`Art. 224(5)` & `Art. 227(1)`):
    25th inclusive of the month following the payment month. -/
def d100DeadlinePaid (payYear : Int) (payMonth : Nat) : Day :=
  if payMonth < 12 then ymd payYear (payMonth + 1) 25
  else ymd (payYear + 1) 1 25

/-- Deadline for distributed-but-unpaid dividends by FY-end (`Art. 224(5)` sentence 3):
    - Calendar FY: January 25 of the following year.
    - Modified FY (`Art. 16(5)`): 25th of the first month of the following modified FY. -/
def d100DeadlineUnpaidDividend (fy : FiscalYear) (nextModFYFirstYear : Int) (nextModFYFirstMonth : Nat) : Day :=
  if !fy.isModified then
    ymd ((fy.endYear + 1 : Nat) : Int) 1 25
  else
    ymd nextModFYFirstYear nextModFYFirstMonth 25

/-- Annual Informative Return D207 deadline (`Art. 231(1)`):
    last day of February inclusive of the year following the income year
    (Feb 28 in non-leap years, Feb 29 in leap years). -/
def d207AnnualDeadline (incomeYear : Int) : Day :=
  let nextY : Int := incomeYear + 1
  ymd nextY 2 (daysInMonth nextY 2)

/-- Whether annual D207 filing is mandatory (`Art. 231(1)`, `Art. 231(1^1)`, `HG 1/2016 pct. 22(1)`):
    mandatory for all Title VI Cap. I withholding-scope incomes, INCLUDING when the payer bears
    the tax (`Art. 231(1^1)`) and when exempt at 0%. -/
def d207Required (kind : IncomeKind) (_payerBearsTax : Bool) : Bool :=
  kind.scope == .titleVICapI

/-- Whether the non-resident may opt for annual net-basis regularization under Title II or IV
    (`Art. 225`, `Art. 226`, `Art. 227` — EU/EEA interest, EU/EEA independent professions, EU/DTT artists/athletes). -/
def canOptForNetRegularization (kind : IncomeKind) (bKind : BeneficiaryKind)
    (zone : ResidencyZone) (hasDTT : Bool) (hasEOI : Bool) : Bool :=
  let isEUorEEA := zone == .euMemberState || zone == .eeaNonEU
  if kind.isInterest && bKind == .legalPerson && isEUorEEA then
    hasDTT || hasEOI -- Art. 225(2) & (4)
  else if kind == .independentProfessionsInRomania && bKind == .naturalPerson && isEUorEEA then
    hasDTT || hasEOI -- Art. 226(2) & (4)
  else if kind == .sportsEntertainment && (zone == .euMemberState || hasDTT) then
    true             -- Art. 227(2) & (3)
  else
    false

/-!
## 7. Unified Title VI Withholding Engine (`evalTitleVI`)
-/

/-- Legal basis that determined the final effective rate. -/
inductive AppliedRegime where
  | nonTaxableArt228
  | antiHaven50PctArt224_4_c
  | exemptSpecificArt229_1
  | exemptParentSubArt229_1_c
  | exemptParentSubEeaArt229_1_c1
  | exemptInterestRoyaltiesCapV
  | partialInterestRoyaltiesArmsLengthCap -- Art. 259(2): arm's-length slice exempt, excess taxed
  | dttMostFavorableArt230
  | domesticDividendArt224_4_b
  | domesticIndividual10PctArt224_4_c1
  | domesticStandard16PctArt224_4_d
deriving DecidableEq, Repr

/-- Complete input record for a Title VI non-resident payment evaluation. -/
structure TitleVIFacts where
  txnId : Nat := 1
  incomeKind : IncomeKind
  beneficiaryKind : BeneficiaryKind
  residencyZone : ResidencyZone
  hasDTTWithRomania : Bool := false
  paymentAccountHasEOI : Bool := true         -- State of the BANK ACCOUNT receiving payment (Art. 224(4)(c))
  isArtificialTxn : Option Bool := some false -- Art. 11(3) cross-border artificial transaction (`none` -> `Verdict.ask`)
  payerIsInForeignState : Bool := false       -- Art. 223(4): foreign payer for RO artist/sportsperson -> Title II/IV
  paymentYear : Nat := 2026
  paymentMonth : Nat := 3
  paymentDay : Day := ymd 2026 3 15
  paymentCurrency : PaymentCurrency := .RON
  agreedAmountMinor : Nat                     -- Gross if `payerBearsTax = false`, net if `payerBearsTax = true`
  payerBearsTax : Bool := false               -- Gross-up ("suta mărită") when Romanian payer bears WHT
  bnrRatePrevDayRon4 : Option BnrRate := none -- BNR rate valid for payment day (communicated preceding banking day)
  taxResidencyCert : TaxResidencyEvidence := { presented := some false }
  treatyRate : Option Rat := none             -- Claimed DTT cap rate as fraction (e.g., `5/100` for 5%)
  dividendTiming : DividendTiming := { distributionDay := ymd 2026 3 1 }
  parentSub : ParentSubInfo := {}
  interestRoyalties : InterestRoyaltiesInfo := {}
  specificExemption : SpecificArt229Exemption := .none
deriving Repr

/-- Exact output of a Title VI non-resident withholding computation. -/
structure TitleVIResult where
  appliedRegime : AppliedRegime
  effectiveRate : Rat                         -- Effective rate applied to taxable portion (`0 ≤ r < 1`)
  exemptBaseFcyMinor : Rat                    -- Exempt slice in payment currency (nonzero for Art. 259(2) partial cap or full exemption)
  grossFcyMinor : Rat                         -- Gross income in payment currency (equals `net + tax` under gross-up)
  netFcyMinor : Rat                           -- Net income paid to non-resident in payment currency
  taxFcyMinor : Rat                           -- Exact WHT in payment currency minor units
  taxRonExactBani : Rat                       -- Exact WHT in RON bani (at `bnrRatePrevDayRon4` for FCY)
  taxRonWholeLeuBani : Bani                   -- Standard half-up whole-leu rounded WHT in bani
  d100Deadline : Day                          -- Monthly D100 & payment deadline (Art. 224(5))
  d207Deadline : Day                          -- Annual D207 informative return deadline (Art. 231(1))
  d207FilingRequired : Bool                   -- Mandatory even when payer bears tax (Art. 231(1^1))
  canRegularizeNet : Bool                     -- Optional Title II/IV net regularization eligibility (Arts. 225–227)
deriving DecidableEq, Repr

/-- Build monetary `TitleVIResult` from a resolved `(regime, rate, exemptPortionMinor)`.
    Enforces exact `Rat` gross-up when `payerBearsTax = true` and exact BNR FX conversion for FCY. -/
def buildResult (f : TitleVIFacts) (regime : AppliedRegime) (rate : Rat)
    (exemptPortionMinor : Nat := 0) : Verdict TitleVIResult :=
  if !(0 ≤ rate && rate < 1) then
    .blocked (.outOfScope 22404)
  else
    let totalAgreed := f.agreedAmountMinor
    let cappedExempt := Nat.min exemptPortionMinor totalAgreed
    let taxableAgreed := totalAgreed - cappedExempt
    let exemptRat : Rat := (cappedExempt : Rat)
    let taxableAgreedRat : Rat := (taxableAgreed : Rat)
    let taxFcy : Rat :=
      if f.payerBearsTax then grossUpTax taxableAgreedRat rate
      else taxableAgreedRat * rate
    let taxableGross : Rat :=
      if f.payerBearsTax then taxableAgreedRat + taxFcy else taxableAgreedRat
    let taxableNet : Rat :=
      if f.payerBearsTax then taxableAgreedRat else taxableAgreedRat - taxFcy
    let grossFcy := exemptRat + taxableGross
    let netFcy := exemptRat + taxableNet
    let d100 := d100DeadlinePaid (f.paymentYear : Int) f.paymentMonth
    let d207 := d207AnnualDeadline (f.paymentYear : Int)
    let d207Req := d207Required f.incomeKind f.payerBearsTax
    let canReg := canOptForNetRegularization f.incomeKind f.beneficiaryKind f.residencyZone
                    f.hasDTTWithRomania f.paymentAccountHasEOI
    match f.paymentCurrency with
    | .RON =>
        .value {
          appliedRegime := regime
          effectiveRate := rate
          exemptBaseFcyMinor := exemptRat
          grossFcyMinor := grossFcy
          netFcyMinor := netFcy
          taxFcyMinor := taxFcy
          taxRonExactBani := taxFcy
          taxRonWholeLeuBani := roundHalfUpRat taxFcy
          d100Deadline := d100
          d207Deadline := d207
          d207FilingRequired := d207Req
          canRegularizeNet := canReg
        }
    | .EUR | .USD | .otherFCY =>
        if taxFcy == 0 then
          .value {
            appliedRegime := regime
            effectiveRate := rate
            exemptBaseFcyMinor := exemptRat
            grossFcyMinor := grossFcy
            netFcyMinor := netFcy
            taxFcyMinor := 0
            taxRonExactBani := 0
            taxRonWholeLeuBani := 0
            d100Deadline := d100
            d207Deadline := d207
            d207FilingRequired := d207Req
            canRegularizeNet := canReg
          }
        else
          match f.bnrRatePrevDayRon4 with
          | none => .blocked (.missing [fkBnrPaymentDayRate])
          | some bnr =>
              let taxRon := convertFcyMinorToRonBani taxFcy bnr
              .value {
                appliedRegime := regime
                effectiveRate := rate
                exemptBaseFcyMinor := exemptRat
                grossFcyMinor := grossFcy
                netFcyMinor := netFcy
                taxFcyMinor := taxFcy
                taxRonExactBani := taxRon
                taxRonWholeLeuBani := roundHalfUpRat taxRon
                d100Deadline := d100
                d207Deadline := d207
                d207FilingRequired := d207Req
                canRegularizeNet := canReg
              }

/-- Compute non-anti-haven domestic rate & regime (`Art. 224(4)(b), (c^1), (d)`). -/
def evalDomesticRate (f : TitleVIFacts) (certValid : Option Bool) : Verdict (AppliedRegime × Rat) :=
  if f.incomeKind == .dividends then
    match dividendDomesticRate f.dividendTiming with
    | .value r => .value (.domesticDividendArt224_4_b, r)
    | .blocked b => .blocked b
    | .ask q y n =>
        .ask q
          (match y with | .value r => .value (.domesticDividendArt224_4_b, r) | .blocked b => .blocked b | _ => .blocked (.disputed 224))
          (match n with | .value r => .value (.domesticDividendArt224_4_b, r) | .blocked b => .blocked b | _ => .blocked (.disputed 224))
  else if f.beneficiaryKind == .naturalPerson &&
          f.incomeKind.eligibleFor10PctIndividualEUOrDTT &&
          (f.residencyZone == .euMemberState || f.hasDTTWithRomania) then
    match certValid with
    | some true => .value (.domesticIndividual10PctArt224_4_c1, rate10Pct)
    | some false => .value (.domesticStandard16PctArt224_4_d, rate16Pct)
    | none => .blocked (.missing [fkTaxResidencyCert])
  else
    .value (.domesticStandard16PctArt224_4_d, rate16Pct)

/-- Apply DTT most-favorable-rate comparison (`Art. 230(1)-(2)`) to a resolved domestic `(regime, rate)`. -/
def applyDTT (f : TitleVIFacts) (certValid : Option Bool)
    (domRegime : AppliedRegime) (domRate : Rat) : Verdict (AppliedRegime × Rat) :=
  match f.treatyRate with
  | none => .value (domRegime, domRate)
  | some tr =>
      if !(0 ≤ tr && tr < 1) then
        .blocked (.outOfScope 23001)
      else if !f.hasDTTWithRomania then
        .value (domRegime, domRate)
      else
        match certValid with
        | none => .blocked (.missing [fkTaxResidencyCert])
        | some false => .value (domRegime, domRate) -- Art. 230(2): no cert at payment -> domestic rate!
        | some true =>
            let eff := ratMin domRate tr
            if tr < domRate then .value (.dttMostFavorableArt230, eff)
            else .value (domRegime, eff)

/-- Evaluate the non-anti-haven path (specific exemptions -> EU Directives -> DTT -> domestic). -/
def evalNormalTitleVI (f : TitleVIFacts) : Verdict TitleVIResult :=
  let certValid := f.taxResidencyCert.validOn f.paymentYear f.paymentDay
  if f.specificExemption.applies f.incomeKind f.beneficiaryKind f.residencyZone then
    buildResult f .exemptSpecificArt229_1 rate0Pct f.agreedAmountMinor
  else
    let fallbackRateAndBuild : Verdict TitleVIResult :=
      match evalDomesticRate f certValid with
      | .blocked b => .blocked b
      | .ask _ _ _ => .blocked (.disputed 224)
      | .value (domReg, domRate) =>
          match applyDTT { f with hasDTTWithRomania := f.hasDTTWithRomania && f.isArtificialTxn != some true } certValid domReg domRate with
          | .blocked b => .blocked b
          | .ask _ _ _ => .blocked (.disputed 230)
          | .value (finalReg, finalRate) => buildResult f finalReg finalRate 0
    if f.incomeKind == .dividends && f.parentSub.claimed then
      let psReg :=
        if f.residencyZone == .eeaNonEU then AppliedRegime.exemptParentSubEeaArt229_1_c1
        else AppliedRegime.exemptParentSubArt229_1_c
      match evalParentSubExempt f.incomeKind f.beneficiaryKind f.residencyZone certValid f.parentSub f.txnId with
      | .blocked b => .blocked b
      | .value true => buildResult f psReg rate0Pct f.agreedAmountMinor
      | .value false => fallbackRateAndBuild
      | .ask q _ _ =>
          -- `yes` = artificial/non-genuine (no exemption -> fallback); `no` = genuine (exempt 0%)
          (Verdict.ask q fallbackRateAndBuild (buildResult f psReg rate0Pct f.agreedAmountMinor)).collapse
    else if f.incomeKind.isInterestOrRoyalty && f.interestRoyalties.claimed then
      let buildIRResult : Verdict TitleVIResult :=
        match f.interestRoyalties.armsLengthLimitMinor with
        | none => buildResult f .exemptInterestRoyaltiesCapV rate0Pct f.agreedAmountMinor
        | some lim =>
            if f.agreedAmountMinor ≤ lim then
              buildResult f .exemptInterestRoyaltiesCapV rate0Pct f.agreedAmountMinor
            else
              -- Art. 259(2). The excess requires a distinct relief basis.
              match evalDomesticRate f certValid with
              | .blocked b => .blocked b
              | .ask _ _ _ => .blocked (.disputed 224)
              | .value (_, domRate) =>
                  buildResult f .partialInterestRoyaltiesArmsLengthCap domRate lim
      match evalInterestRoyaltiesExempt f.incomeKind f.beneficiaryKind f.residencyZone certValid f.interestRoyalties f.txnId with
      | .blocked b => .blocked b
      | .value true => buildIRResult
      | .value false => fallbackRateAndBuild
      | .ask q _ _ =>
          (Verdict.ask q fallbackRateAndBuild buildIRResult).collapse
    else
      fallbackRateAndBuild

/-- Master Title VI evaluator (`Arts. 221–231, 255–264`):
    1. Scope gate (`Art. 223(1)-(2), (4)`, `Art. 228`).
    2. 50% anti-haven / artificial-transaction override (`Art. 224(4)(c)` & `HG 1/2016 pct. 8(1)`).
    3. Specific `Art. 229(1)` exemptions -> EU Directives (`Art. 229(1)(c),(c^1),(g)` & `Cap. V`)
       -> DTT most-favorable-rate (`Art. 230`) -> Domestic (`Art. 224(4)(b),(c^1),(d)`).
    4. Exact `Rat` gross-up (`payerBearsTax = true`), BNR FX conversion (`Art. 224(5)`), and D100/D207 deadlines. -/
def evalTitleVI (f : TitleVIFacts) : Verdict TitleVIResult :=
  match f.incomeKind.scope with
  | .nonTaxableInRomania =>
      buildResult f .nonTaxableArt228 rate0Pct f.agreedAmountMinor
  | .routedToTitleIIOrIV =>
      .blocked (.outOfScope 22302)
  | .titleVICapI =>
      if f.incomeKind == .sportsEntertainment && f.payerIsInForeignState then
        .blocked (.outOfScope 22304) -- Art. 223(4): foreign payer -> self-assessed under Title II/IV
      else if f.incomeKind.eligibleFor50PctAntiHaven && !f.paymentAccountHasEOI then
        match f.isArtificialTxn with
        | some true => buildResult f .antiHaven50PctArt224_4_c rate50Pct 0
        | some false => evalNormalTitleVI f
        | none =>
            (Verdict.ask (.artificialTransaction f.txnId)
              (buildResult f .antiHaven50PctArt224_4_c rate50Pct 0)
              (evalNormalTitleVI f)).collapse
      else
        evalNormalTitleVI f

/-- Distributed-but-unpaid dividend year-end rule (`Art. 224(5)` sentences 3–4):
    if on the last day of the calendar/modified FY the foreign legal person satisfies
    `Art. 229(1)(c)` or `(c^1)`, NO dividend tax is calculated, withheld, or paid;
    otherwise tax is due by `d100DeadlineUnpaidDividend` (Jan 25 or 25th of 1st month of next modified FY). -/
def evalUnpaidDividendYearEnd (f : TitleVIFacts) (fy : FiscalYear)
    (nextModFYFirstYear : Int) (nextModFYFirstMonth : Nat) : Verdict (Rat × Day) :=
  if f.incomeKind != .dividends then
    .blocked (.outOfScope 22405)
  else
    let certValid := f.taxResidencyCert.validOn f.paymentYear f.paymentDay
    let deadline := d100DeadlineUnpaidDividend fy nextModFYFirstYear nextModFYFirstMonth
    let computeDue : Verdict (Rat × Day) :=
      match evalTitleVI f with
      | .value res => .value (res.taxRonExactBani, deadline)
      | .blocked b => .blocked b
      | .ask q y n =>
          (Verdict.ask q
            (match y with | .value r => .value (r.taxRonExactBani, deadline) | .blocked b => .blocked b | _ => .blocked (.disputed 224))
            (match n with | .value r => .value (r.taxRonExactBani, deadline) | .blocked b => .blocked b | _ => .blocked (.disputed 224))).collapse
    if f.parentSub.claimed then
      match evalParentSubExempt .dividends f.beneficiaryKind f.residencyZone certValid f.parentSub f.txnId with
      | .value true => .value (0, deadline)
      | .value false => computeDue
      | .blocked b => .blocked b
      | .ask q _ _ => (Verdict.ask q computeDue (.value (0, deadline))).collapse
    else
      computeDue

/-!
## 8. Universal Algebraic & Structural Theorems (Gross-Up, DTT Precedence, Regimes, Boundaries)
-/

/-- Universal gross-up gross identity: for ANY `net` and ANY `r < 1`,
    `net + grossUpTax net r = net / (1 - r)` identically in `Rat`. -/
theorem grossUp_gross_eq_net_div_one_minus_rate (net r : Rat) (hr1 : r < 1) :
    grossUpGross net r = net / (1 - r) := by
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos (rat_one_sub_pos hr1)
  unfold grossUpGross grossUpTax
  have h1 : net = (net * (1 - r)) / (1 - r) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ h1r_ne, Rat.mul_one]
  conv => lhs; arg 1; rw [h1]
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.mul_add]
  have h2 : (1 - r) + r = 1 := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
  rw [h2, Rat.mul_one, ← Rat.div_def]

/-- Master universal gross-up exactness theorem:
    for ANY strictly positive contractual net `net > 0` and ANY tax rate `r < 1`,
    the exact rational ratio `tax / (net + tax)` equals `r` EXACTLY! -/
theorem grossUp_tax_over_total_eq_rate (net r : Rat) (hnet : 0 < net) (hr1 : r < 1) :
    grossUpTax net r / (net + grossUpTax net r) = r := by
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos (rat_one_sub_pos hr1)
  have hnet_ne : net ≠ 0 := rat_ne_zero_of_pos hnet
  have hgross : net + grossUpTax net r = net / (1 - r) :=
    grossUp_gross_eq_net_div_one_minus_rate net r hr1
  rw [hgross]
  unfold grossUpTax
  have hden_ne : net / (1 - r) ≠ 0 := by
    intro h0
    have hmul : (net / (1 - r)) * (1 - r) = 0 := by rw [h0, Rat.zero_mul]
    rw [Rat.div_mul_cancel h1r_ne] at hmul
    exact hnet_ne hmul
  have hcancel : (net * r / (1 - r)) / (net / (1 - r)) * (net / (1 - r)) = r * (net / (1 - r)) := by
    rw [Rat.div_mul_cancel hden_ne, Rat.div_def, Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm net r, Rat.mul_assoc]
  have hfin := congrArg (fun x => x * (net / (1 - r))⁻¹) hcancel
  change ((net * r / (1 - r)) / (net / (1 - r)) * (net / (1 - r))) * (net / (1 - r))⁻¹ =
         (r * (net / (1 - r))) * (net / (1 - r))⁻¹ at hfin
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one] at hfin
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one] at hfin
  exact hfin

/-- Universal anti-underpayment theorem: whenever `net > 0` and `0 < r < 1`,
    the exact gross-up tax `net * r / (1 - r)` STRICTLY EXCEEDS naive `net * r`! -/
theorem grossUp_strictly_exceeds_naive (net r : Rat) (hnet : 0 < net) (hr0 : 0 < r) (hr1 : r < 1) :
    net * r < grossUpTax net r := by
  have h1r_pos : (0 : Rat) < 1 - r := rat_one_sub_pos hr1
  have h1r_ne : (1 - r) ≠ 0 := rat_ne_zero_of_pos h1r_pos
  have hnr_pos : (0 : Rat) < net * r := Rat.mul_pos hnet hr0
  have hlt1 : 1 - r < 1 := by
    have h2 : (1 - r) + r = 1 := by rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have h3 : (1 - r) + 0 < (1 - r) + r := Rat.add_lt_add_left.mpr hr0
    rw [Rat.add_zero, h2] at h3
    exact h3
  have hmul : (net * r) * (1 - r) < (net * r) * 1 := Rat.mul_lt_mul_of_pos_left hlt1 hnr_pos
  rw [Rat.mul_one] at hmul
  have hinv_pos : (0 : Rat) < (1 - r)⁻¹ := rat_inv_pos_of_pos h1r_pos
  have hstep := Rat.mul_lt_mul_of_pos_right hmul hinv_pos
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h1r_ne, Rat.mul_one, ← Rat.div_def] at hstep
  exact hstep

/-- Universal gross-up non-negativity for `net ≥ 0` and `0 ≤ r < 1`. -/
theorem grossUp_nonneg (net r : Rat) (hnet : 0 ≤ net) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ grossUpTax net r := by
  unfold grossUpTax
  exact rat_div_nonneg_of_pos (Rat.mul_nonneg hnet hr0) (rat_one_sub_pos hr1)

/-- Universal DTT most-favorable-rate theorem (`Art. 230(1)`):
    with a valid Tax Residency Certificate and valid `treatyRate`, the effective rate returned
    by `applyDTT` NEVER exceeds EITHER `domRate` OR `treatyRate`! -/
theorem dtt_most_favorable_rate_universal (f : TitleVIFacts) (domReg : AppliedRegime) (domRate tr : Rat)
    (hdtt : f.hasDTTWithRomania = true) (htr : f.treatyRate = some tr)
    (htr0 : 0 ≤ tr) (htr1 : tr < 1) (reg : AppliedRegime) (eff : Rat)
    (hres : applyDTT f (some true) domReg domRate = .value (reg, eff)) :
    eff ≤ domRate ∧ eff ≤ tr := by
  unfold applyDTT at hres
  rw [htr, hdtt] at hres
  have hvalid : (0 ≤ tr && tr < 1) = true := by
    simp [htr0, htr1]
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  split at hres <;> cases hres <;> exact ⟨ratMin_le_left domRate tr, ratMin_le_right domRate tr⟩

/-- Universal theorem (`Art. 230(2)`): without a Tax Residency Certificate (`certValid = some false`),
    `applyDTT` ALWAYS preserves the domestic rate even when a lower treaty rate is claimed! -/
theorem dtt_without_cert_uses_domestic_universal (f : TitleVIFacts) (domReg : AppliedRegime) (domRate tr : Rat)
    (hdtt : f.hasDTTWithRomania = true) (htr : f.treatyRate = some tr)
    (htr0 : 0 ≤ tr) (htr1 : tr < 1) :
    applyDTT f (some false) domReg domRate = .value (domReg, domRate) := by
  unfold applyDTT
  rw [htr, hdtt]
  have hvalid : (0 ≤ tr && tr < 1) = true := by simp [htr0, htr1]
  simp [hvalid]

/-- Universal theorem (`Art. 230(2)`): when a treaty rate is claimed for a DTT country and
    certificate presentation is unknown (`certValid = none`), `applyDTT` ALWAYS blocks `.missing`. -/
theorem dtt_unknown_cert_blocks_universal (f : TitleVIFacts) (domReg : AppliedRegime) (domRate tr : Rat)
    (hdtt : f.hasDTTWithRomania = true) (htr : f.treatyRate = some tr)
    (htr0 : 0 ≤ tr) (htr1 : tr < 1) :
    applyDTT f none domReg domRate = .blocked (.missing [fkTaxResidencyCert]) := by
  unfold applyDTT
  rw [htr, hdtt]
  have hvalid : (0 ≤ tr && tr < 1) = true := by simp [htr0, htr1]
  simp [hvalid]

/-- Universal theorem (`Legea 141/2025 Art. VII(2)`): ANY dividend distributed on 2025 interim
    financial statements (calendar OR modified FY starting in 2025) is ALWAYS locked at 10%,
    regardless of distribution/regularization date! -/
theorem dividend_interim_2025_universal (dt : DividendTiming)
    (hInt : dt.isInterimDistribution = true) (hYr : dt.interimFYStartYear = some 2025) :
    dividendDomesticRate dt = .value rate10Pct := by
  unfold dividendDomesticRate
  simp [hInt, hYr]

/-- Universal theorem (`OUG 156/2024 Art. LXV(5)`): ANY dividend distributed on 2024 interim
    financial statements (calendar OR modified FY starting in 2024) is ALWAYS locked at 8%! -/
theorem dividend_interim_2024_universal (dt : DividendTiming)
    (hInt : dt.isInterimDistribution = true) (hYr : dt.interimFYStartYear = some 2024) :
    dividendDomesticRate dt = .value rate8Pct := by
  unfold dividendDomesticRate
  simp [hInt, hYr]

/-- Universal theorem (`Legea 141/2025 Art. VII(1)(h)`): for ANY calendar-FY payer and ANY
    non-interim distribution on or after `2026-01-01`, the domestic dividend rate is ALWAYS `16%`. -/
theorem dividend_calendar_2026_onwards_universal (dt : DividendTiming)
    (hNonInt : dt.isInterimDistribution = false)
    (hCal : dt.payerFY.isModified = false)
    (hDay : ymd 2026 1 1 ≤ dt.distributionDay) :
    dividendDomesticRate dt = .value rate16Pct := by
  unfold dividendDomesticRate
  have h24 : (ymd 2024 1 1 : Int) < (ymd 2026 1 1 : Int) := by decide +kernel
  have h25 : (ymd 2025 1 1 : Int) < (ymd 2026 1 1 : Int) := by decide +kernel
  have hDayInt : (ymd 2026 1 1 : Int) ≤ (dt.distributionDay : Int) := hDay
  have h1 : ¬ (dt.distributionDay < ymd 2024 1 1) :=
    Int.not_lt.mpr (Int.le_trans (Int.le_of_lt h24) hDayInt)
  have h2 : ¬ (dt.distributionDay < ymd 2025 1 1) :=
    Int.not_lt.mpr (Int.le_trans (Int.le_of_lt h25) hDayInt)
  have h3 : ¬ (dt.distributionDay < ymd 2026 1 1) :=
    Int.not_lt.mpr hDayInt
  simp [hNonInt, hCal, h1, h2, h3]

/-- Universal disqualifier short-circuit theorem (`Art. 229(1)(c)`):
    a holding strictly below `10%` ALWAYS returns `.value false` even when holding period,
    residency certificate, and self-declaration are ALL missing (`none`)! -/
theorem parentSub_below_10pct_short_circuits_missing (bKind : BeneficiaryKind) (zone : ResidencyZone)
    (ps : ParentSubInfo) (txnId : Nat) (hlt : ps.shareNum * 10 < ps.shareDen) :
    evalParentSubExempt .dividends bKind zone none ps txnId = .value false := by
  unfold evalParentSubExempt ParentSubInfo.meets10Pct
  have hf : decide (ps.shareNum * 10 ≥ ps.shareDen) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp [hf]

/-- Universal disqualifier short-circuit theorem (`Art. 258(b)`):
    a direct holding strictly below `25%` ALWAYS returns `.value false` even when holding period,
    residency certificate, and attestation are ALL missing (`none`)! -/
theorem interestRoyalties_below_25pct_short_circuits_missing (kind : IncomeKind) (bKind : BeneficiaryKind)
    (zone : ResidencyZone) (ir : InterestRoyaltiesInfo) (txnId : Nat)
    (hlt : ir.directShareNum * 4 < ir.directShareDen) :
    evalInterestRoyaltiesExempt kind bKind zone none ir txnId = .value false := by
  unfold evalInterestRoyaltiesExempt InterestRoyaltiesInfo.meets25PctDirect
  have hf : decide (ir.directShareNum * 4 ≥ ir.directShareDen) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp [hf]

/-- Universal theorem (`Art. 224(4)(c)`): dividends (`Art. 223(1)(a)`) are NEVER eligible for
    the 50% anti-haven rate, even when paid to a non-EOI account in an artificial transaction! -/
theorem antiHaven_never_applies_to_dividends (f : TitleVIFacts)
    (hDiv : f.incomeKind = .dividends) :
    evalTitleVI f = evalNormalTitleVI f := by
  unfold evalTitleVI
  rw [hDiv]
  rfl

/-- Universal theorem (`Art. 224(5)`): for any `buildResult` yielding `.value res`,
    the effective rate is strictly in `[0, 1)` AND both `taxFcyMinor` and `taxRonExactBani` are `≥ 0`! -/
theorem buildResult_safety_invariants (f : TitleVIFacts) (regime : AppliedRegime) (rate : Rat)
    (ex : Nat) (res : TitleVIResult)
    (h : buildResult f regime rate ex = .value res) :
    0 ≤ res.effectiveRate ∧ res.effectiveRate < 1 ∧ 0 ≤ res.taxFcyMinor ∧ 0 ≤ res.taxRonExactBani := by
  unfold buildResult at h
  by_cases hvalid : (0 ≤ rate && rate < 1) = true
  · have hbounds : 0 ≤ rate ∧ rate < 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid
    have hr0 : 0 ≤ rate := hbounds.1
    have hr1 : rate < 1 := hbounds.2
    have htax_nonneg : 0 ≤ (if f.payerBearsTax then
        grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
      else
        ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) := by
      cases f.payerBearsTax with
      | true =>
          simp only [↓reduceIte]
          exact grossUp_nonneg _ rate Rat.natCast_nonneg hr0 hr1
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Rat.mul_nonneg Rat.natCast_nonneg hr0
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hcur : f.paymentCurrency <;> simp only [hcur] at h
    · cases h
      exact ⟨hr0, hr1, htax_nonneg, htax_nonneg⟩
    · by_cases hz : ((if f.payerBearsTax = true then grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
                      else ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact ⟨hr0, hr1, Rat.le_refl, Rat.le_refl⟩
      · simp only [hz] at h
        cases hbnr : f.bnrRatePrevDayRon4 with
        | none => simp [hbnr] at h
        | some bnr =>
            simp only [hbnr] at h; cases h
            refine ⟨hr0, hr1, htax_nonneg, ?_⟩
            unfold convertFcyMinorToRonBani
            exact rat_div_nonneg_of_pos (Rat.mul_nonneg htax_nonneg Rat.natCast_nonneg) (by decide +kernel)
    · by_cases hz : ((if f.payerBearsTax = true then grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
                      else ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact ⟨hr0, hr1, Rat.le_refl, Rat.le_refl⟩
      · simp only [hz] at h
        cases hbnr : f.bnrRatePrevDayRon4 with
        | none => simp [hbnr] at h
        | some bnr =>
            simp only [hbnr] at h; cases h
            refine ⟨hr0, hr1, htax_nonneg, ?_⟩
            unfold convertFcyMinorToRonBani
            exact rat_div_nonneg_of_pos (Rat.mul_nonneg htax_nonneg Rat.natCast_nonneg) (by decide +kernel)
    · by_cases hz : ((if f.payerBearsTax = true then grossUpTax ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) rate
                      else ((f.agreedAmountMinor - Nat.min ex f.agreedAmountMinor : Nat) : Rat) * rate) == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact ⟨hr0, hr1, Rat.le_refl, Rat.le_refl⟩
      · simp only [hz] at h
        cases hbnr : f.bnrRatePrevDayRon4 with
        | none => simp [hbnr] at h
        | some bnr =>
            simp only [hbnr] at h; cases h
            refine ⟨hr0, hr1, htax_nonneg, ?_⟩
            unfold convertFcyMinorToRonBani
            exact rat_div_nonneg_of_pos (Rat.mul_nonneg htax_nonneg Rat.natCast_nonneg) (by decide +kernel)
  · simp [hvalid] at h

/-- Universal D207 rule (`Art. 231(1^1)`): annual D207 filing is ALWAYS required for Title VI
    Cap. I income whether `payerBearsTax` is `false` OR `true`! -/
theorem d207_required_independent_of_payerBearsTax (k : IncomeKind) (hk : k.scope = .titleVICapI)
    (b : Bool) : d207Required k b = true := by
  unfold d207Required
  simp [hk]

/-- Universal end-to-end gross-up theorem on `buildResult`: for ANY payment currency (`RON` or FCY),
    ANY strictly positive contractual net `agreedAmountMinor > 0`, and ANY valid rate `0 ≤ r < 1`,
    whenever `payerBearsTax = true` and `exemptPortion = 0`, the computed result satisfies
    `res.taxFcyMinor / (res.netFcyMinor + res.taxFcyMinor) = res.effectiveRate` EXACTLY! -/
theorem buildResult_grossUp_ratio_eq_rate (f : TitleVIFacts) (regime : AppliedRegime) (rate : Rat)
    (res : TitleVIResult)
    (hBear : f.payerBearsTax = true)
    (hPos : 0 < f.agreedAmountMinor)
    (h : buildResult f regime rate 0 = .value res) :
    res.taxFcyMinor / (res.netFcyMinor + res.taxFcyMinor) = res.effectiveRate := by
  unfold buildResult at h
  by_cases hvalid : (0 ≤ rate && rate < 1) = true
  · have hbounds : 0 ≤ rate ∧ rate < 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid
    have hr1 : rate < 1 := hbounds.2
    have hnet_pos : (0 : Rat) < (f.agreedAmountMinor : Rat) := Rat.natCast_lt_natCast.mpr hPos
    have hratio : grossUpTax (f.agreedAmountMinor : Rat) rate /
        ((f.agreedAmountMinor : Rat) + grossUpTax (f.agreedAmountMinor : Rat) rate) = rate :=
      grossUp_tax_over_total_eq_rate (f.agreedAmountMinor : Rat) rate hnet_pos hr1
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBear,
               Nat.zero_min, Nat.sub_zero, h0, Rat.zero_add] at h
    have hzero_case :
        (grossUpTax (f.agreedAmountMinor : Rat) rate == 0) = true →
        (0 : Rat) / ((f.agreedAmountMinor : Rat) + 0) = rate := by
      intro hz
      have ht0 : grossUpTax (f.agreedAmountMinor : Rat) rate = 0 := beq_iff_eq.mp hz
      rw [ht0] at hratio
      exact hratio
    cases hcur : f.paymentCurrency <;> simp only [hcur] at h
    · cases h; exact hratio
    · by_cases hz : (grossUpTax (f.agreedAmountMinor : Rat) rate == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact hzero_case hz
      · simp only [hz] at h
        cases hbnr : f.bnrRatePrevDayRon4 with
        | none => simp [hbnr] at h
        | some bnr => simp only [hbnr] at h; cases h; exact hratio
    · by_cases hz : (grossUpTax (f.agreedAmountMinor : Rat) rate == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact hzero_case hz
      · simp only [hz] at h
        cases hbnr : f.bnrRatePrevDayRon4 with
        | none => simp [hbnr] at h
        | some bnr => simp only [hbnr] at h; cases h; exact hratio
    · by_cases hz : (grossUpTax (f.agreedAmountMinor : Rat) rate == 0) = true
      · simp only [hz, ↓reduceIte] at h; cases h; exact hzero_case hz
      · simp only [hz] at h
        cases hbnr : f.bnrRatePrevDayRon4 with
        | none => simp [hbnr] at h
        | some bnr => simp only [hbnr] at h; cases h; exact hratio
  · simp [hvalid] at h

/-- Universal theorem (`Art. 223(2)`): ANY income routed to Title II or Title IV (including
    Romanian PE income, gambling, individual employment/directors, real estate) ALWAYS blocks
    `.outOfScope 22302` under Title VI Cap. I! -/
theorem routedToTitleIIOrIV_blocked_outOfScope (f : TitleVIFacts)
    (hScope : f.incomeKind.scope = .routedToTitleIIOrIV) :
    evalTitleVI f = .blocked (.outOfScope 22302) := by
  unfold evalTitleVI
  simp [hScope]

/-- Universal theorem (`Art. 228` & `Art. 223(1)(k)`): ANY non-taxable income short-circuits
    missing FX and missing Tax Residency Certificate to `0` tax (`effectiveRate = 0`). -/
theorem nonTaxable_short_circuits_to_zero (f : TitleVIFacts)
    (hScope : f.incomeKind.scope = .nonTaxableInRomania) :
    ∃ res, evalTitleVI f = .value res ∧
      res.appliedRegime = .nonTaxableArt228 ∧
      res.effectiveRate = 0 ∧
      res.taxRonExactBani = 0 := by
  unfold evalTitleVI
  rw [hScope]
  unfold buildResult rate0Pct grossUpTax
  have h01 : (0 : Rat) < 1 := by decide +kernel
  have hdiv0 : (0 : Rat) / (1 - 0) = 0 := by decide +kernel
  cases f.paymentCurrency <;> cases f.payerBearsTax <;>
    simp [h01, hdiv0]

/-- Universal theorem (`Art. 223(1)(o)`): liquidation/capital-reduction proceeds that do not
    exceed the shareholder's capital contribution / fiscal value yield `0` taxable base. -/
theorem liquidation_excess_zero_when_le_contribution (dist contrib : Nat) (hle : dist ≤ contrib) :
    liquidationTaxableExcessMinor dist contrib = 0 := by
  unfold liquidationTaxableExcessMinor
  omega

/-- Specific `Art. 229(1)` statutory exemptions & `Art. 224(4)(c^1)` vs `(d)` individual residency proof:
    - Public debt interest (`Art. 229(1)(a)`): 0% exempt.
    - Prospectus corporate bond interest (`Art. 229(1)(b)`): 0% for non-affiliated, 16% for affiliated!
    - EU/EEA pension fund interest (`Art. 229(1)(h)`): 0% with EOI, 16% without EOI!
    - EU individual without Tax Residency Certificate (`HG 1/2016 pct. 9`): 16% (`lit. d)`), NOT 10% (`lit. c^1)`)! -/
theorem specific_art229_exemptions_and_individual_cert_fallback :
    let bondBase : TitleVIFacts := {
      incomeKind := .interestResident
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      agreedAmountMinor := 1000000
      specificExemption := .prospectusCorporateBondInterest false
    }
    let pensionBase : TitleVIFacts := {
      incomeKind := .interestResident
      beneficiaryKind := .legalPerson
      residencyZone := .eeaNonEU
      agreedAmountMinor := 1000000
      specificExemption := .euEeaPensionFundInterest true
    }
    let euIndivNoCert : TitleVIFacts := {
      incomeKind := .servicesInRomania
      beneficiaryKind := .naturalPerson
      residencyZone := .euMemberState
      agreedAmountMinor := 1000000
      taxResidencyCert := { presented := some false }
    }
    (match evalTitleVI bondBase with
     | .value r => r.appliedRegime == .exemptSpecificArt229_1 && r.taxRonExactBani == 0
     | _ => false) = true ∧
    (match evalTitleVI { bondBase with specificExemption := .prospectusCorporateBondInterest true } with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.taxRonExactBani == 160000
     | _ => false) = true ∧
    (match evalTitleVI pensionBase with
     | .value r => r.appliedRegime == .exemptSpecificArt229_1 && r.taxRonExactBani == 0
     | _ => false) = true ∧
    (match evalTitleVI { pensionBase with specificExemption := .euEeaPensionFundInterest false } with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.taxRonExactBani == 160000
     | _ => false) = true ∧
    (match evalTitleVI euIndivNoCert with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct
     | _ => false) = true := by
  decide +kernel

/-!
## 9. Boundary & Regime Kernel Theorems (`by decide +kernel`)
-/

/-- Verbatim `Art. 223(1)-(2)` taxonomy & `Art. 224(4)(c)/(c^1)` scope verification:
    - Gambling (`Art. 223(2)(i)`) is routed to Title IV, NOT Title VI Cap. I (`Art. 223(1)(n)` repealed!).
    - Foreign legal-person director (`j`) is Title VI Cap. I; individual director (`223(2)(e)`) is Title IV!
    - 50% rate (`Art. 224(4)(c)`) excludes `dividends (a)`, `sportsEntertainment (h)`, `foreignLegalPersonDirector (j)`,
      `prizesContestsInRomania (m)`, `fiduciaryTransfer (p)` and includes `b..g, i, k, l, o`!
    - 10% individual EU/DTT rate (`Art. 224(4)(c^1)`) includes `b..i, k..p` and excludes `a, j`! -/
theorem taxonomy_and_rate_scope_exact :
    IncomeKind.gamblingInRomania.scope = .routedToTitleIIOrIV ∧
    IncomeKind.attributableToRomanianPE.scope = .routedToTitleIIOrIV ∧
    IncomeKind.individualDirectorRemuneration.scope = .routedToTitleIIOrIV ∧
    IncomeKind.foreignLegalPersonDirector.scope = .titleVICapI ∧
    IncomeKind.internationalTransportAndAccessory.scope = .nonTaxableInRomania ∧
    IncomeKind.fiduciaryTransferToSettlor.scope = .nonTaxableInRomania ∧
    IncomeKind.dividends.eligibleFor50PctAntiHaven = false ∧
    IncomeKind.sportsEntertainment.eligibleFor50PctAntiHaven = false ∧
    IncomeKind.foreignLegalPersonDirector.eligibleFor50PctAntiHaven = false ∧
    IncomeKind.prizesContestsInRomania.eligibleFor50PctAntiHaven = false ∧
    IncomeKind.fiduciaryTransfer.eligibleFor50PctAntiHaven = false ∧
    IncomeKind.interestResident.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.royaltiesResident.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.commissionsResident.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.managementConsultancy.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.servicesInRomania.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.independentProfessionsInRomania.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.liquidationProceeds.eligibleFor50PctAntiHaven = true ∧
    IncomeKind.dividends.eligibleFor10PctIndividualEUOrDTT = false ∧
    IncomeKind.foreignLegalPersonDirector.eligibleFor10PctIndividualEUOrDTT = false ∧
    IncomeKind.sportsEntertainment.eligibleFor10PctIndividualEUOrDTT = true ∧
    IncomeKind.managementConsultancy.eligibleFor10PctIndividualEUOrDTT = true ∧
    IncomeKind.fiduciaryTransfer.eligibleFor10PctIndividualEUOrDTT = true := by
  decide +kernel

/-- Exact dividend rate transition boundaries (`OUG 156/2024 Art. LXV` & `Legea 141/2025 Art. VII`):
    - Calendar FY: `2024-12-31` -> 8%, `2025-01-01` -> 10%, `2025-12-31` -> 10%, `2026-01-01` -> 16%.
    - Modified FY (`2025-07-01..2026-06-30`): `2026-06-30` -> 10%, `2026-07-01` -> 16% (`Art. VII(1)(h)`).
    - 2025 interim dividend regularized in 2026 -> locked at 10% (`Art. VII(2)`).
    - 2024 interim dividend regularized in 2025 -> locked at 8% (`OUG 156/2024 Art. LXV(5)`). -/
theorem dividend_transition_and_modified_fy_boundaries :
    let mod25 := modifiedFY 2025 7 1 2026 7 1
    dividendDomesticRate { distributionDay := ymd 2024 12 31, payerFY := calendarFY 2024 } = .value rate8Pct ∧
    dividendDomesticRate { distributionDay := ymd 2025 1 1,   payerFY := calendarFY 2025 } = .value rate10Pct ∧
    dividendDomesticRate { distributionDay := ymd 2025 12 31, payerFY := calendarFY 2025 } = .value rate10Pct ∧
    dividendDomesticRate { distributionDay := ymd 2026 1 1,   payerFY := calendarFY 2026 } = .value rate16Pct ∧
    dividendDomesticRate { distributionDay := ymd 2026 6 30, payerFY := mod25,
                           firstDayOfModifiedFYStarting2026 := some (ymd 2026 7 1) } = .value rate10Pct ∧
    dividendDomesticRate { distributionDay := ymd 2026 7 1,  payerFY := mod25,
                           firstDayOfModifiedFYStarting2026 := some (ymd 2026 7 1) } = .value rate16Pct ∧
    dividendDomesticRate { distributionDay := ymd 2026 4 15, payerFY := mod25,
                           isInterimDistribution := true, interimFYStartYear := some 2025 } = .value rate10Pct ∧
    dividendDomesticRate { distributionDay := ymd 2025 4 15, payerFY := calendarFY 2025,
                           isInterimDistribution := true, interimFYStartYear := some 2024 } = .value rate8Pct := by
  decide +kernel

/-- 50% anti-haven rate (`Art. 224(4)(c)` & `HG 1/2016 pct. 8(1)`):
    - Requires BOTH non-EOI payment account AND `Art. 11(3)` artificial transaction!
    - Overrides even a valid 5% DTT certificate when both conditions hold!
    - Non-EOI account with `isArtificialTxn = some false` falls back to normal rate (5% DTT / 16% domestic)!
    - EOI account with `isArtificialTxn = some true` does NOT trigger 50%!
    - Non-EOI account with `isArtificialTxn = none` returns `Verdict.ask (Question.artificialTransaction 77)`! -/
theorem antiHaven_50pct_conditions_and_dtt_override :
    let base : TitleVIFacts := {
      txnId := 77
      incomeKind := .managementConsultancy
      beneficiaryKind := .legalPerson
      residencyZone := .euMemberState
      hasDTTWithRomania := true
      paymentAccountHasEOI := false
      isArtificialTxn := some true
      paymentCurrency := .RON
      agreedAmountMinor := 1000000 -- 10,000 RON
      taxResidencyCert := { presented := some true }
      treatyRate := some ((5 : Rat) / 100)
    }
    -- 1. Both non-EOI & artificial -> 50% overrides 5% DTT!
    (match evalTitleVI base with
     | .value r => r.appliedRegime == .antiHaven50PctArt224_4_c && r.effectiveRate == rate50Pct && r.taxRonExactBani == 500000
     | _ => false) = true ∧
    -- 2. Non-EOI but NOT artificial -> 5% DTT applies!
    (match evalTitleVI { base with isArtificialTxn := some false } with
     | .value r => r.appliedRegime == .dttMostFavorableArt230 && r.effectiveRate == (5 : Rat) / 100 && r.taxRonExactBani == 50000
     | _ => false) = true ∧
    -- 3. EOI account even if artificial -> NOT 50%!
    (match evalTitleVI { base with paymentAccountHasEOI := true } with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct
     | _ => false) = true ∧
    -- 4. Unknown artificiality on non-EOI account -> asks `Question.artificialTransaction 77`!
    (evalTitleVI { base with isArtificialTxn := none }).questions = [.artificialTransaction 77] := by
  decide +kernel

/-- Parent-Subsidiary Dividend Exemption boundaries (`Art. 229(1)(c)` EU & `Art. 229(1)(c^1)` EEA):
    - Exact 10% (`10/100`) & 365 days -> 0% exempt!
    - 9.99% (`999/10000`) or 364 days -> NOT exempt -> 16% in 2026!
    - Missing holding period -> `.blocked (.missing [fkHoldingPeriodParentSub])`!
    - Missing Tax Residency Certificate -> `.blocked (.missing [fkTaxResidencyCert])`!
    - Norway (`eeaNonEU`) meeting conditions -> 0% exempt under `Art. 229(1)(c^1)`! -/
theorem parentSub_eu_and_eea_boundaries :
    let goodPS : ParentSubInfo := {
      claimed := true
      shareNum := 10
      shareDen := 100
      continuousHoldingDays := some 365
      qualifyingLegalForm := true
      beneficiarySubjectToCorpTax := true
      beneficiaryNotThirdStateResident := true
      payerSubjectToProfitTax := true
      beneficiarySelfDeclaration := some true
      isGenuineArrangement := some true
    }
    let f : TitleVIFacts := {
      incomeKind := .dividends
      beneficiaryKind := .legalPerson
      residencyZone := .euMemberState
      hasDTTWithRomania := true
      agreedAmountMinor := 10000000 -- 100,000 RON
      taxResidencyCert := { presented := some true }
      dividendTiming := { distributionDay := ymd 2026 3 1 }
      parentSub := goodPS
    }
    (match evalTitleVI f with
     | .value r => r.appliedRegime == .exemptParentSubArt229_1_c && r.effectiveRate == 0 && r.taxRonExactBani == 0
     | _ => false) = true ∧
    (match evalTitleVI { f with parentSub := { goodPS with shareNum := 999, shareDen := 10000, shareDen_pos := by omega } } with
     | .value r => r.appliedRegime == .domesticDividendArt224_4_b && r.effectiveRate == rate16Pct && r.taxRonExactBani == 1600000
     | _ => false) = true ∧
    (match evalTitleVI { f with parentSub := { goodPS with continuousHoldingDays := some 364 } } with
     | .value r => r.appliedRegime == .domesticDividendArt224_4_b && r.effectiveRate == rate16Pct
     | _ => false) = true ∧
    evalTitleVI { f with parentSub := { goodPS with continuousHoldingDays := none } } =
      .blocked (.missing [fkHoldingPeriodParentSub]) ∧
    evalTitleVI { f with taxResidencyCert := { presented := none } } =
      .blocked (.missing [fkTaxResidencyCert]) ∧
    (match evalTitleVI { f with residencyZone := .eeaNonEU } with
     | .value r => r.appliedRegime == .exemptParentSubEeaArt229_1_c1 && r.effectiveRate == 0
     | _ => false) = true := by
  decide +kernel

/-- Interest & Royalties Directive boundaries (`Art. 229(1)(g)` & `Arts. 255–264`):
    - Exact 25% direct (`1/4`) & 730 days (including sister companies via 3rd EU company!) -> 0% exempt!
    - 24.99% (`2499/10000`) or 729 days -> NOT exempt -> 16% domestic (or DTT)!
    - Missing holding period -> `.blocked (.missing [fkHoldingPeriodInterestRoyalty])`!
    - `Art. 259(2)` arm's-length cap: 100,000 RON royalty with 80,000 RON arm's-length cap ->
      80,000 RON exempt and 20,000 RON excess taxed at 16% absent a separate relief basis. -/
theorem interestRoyalties_directive_and_arms_length_boundaries :
    let goodIR : InterestRoyaltiesInfo := {
      claimed := true
      directShareNum := 25
      directShareDen := 100
      direction := .thirdEUCompanyHoldsBoth
      continuousHoldingDays := some 730
      isBeneficialOwner := true
      bothEUCompaniesAnnexFormAndTax := true
      noThirdStatePEInvolved := true
      attestationValidAtPayment := some true
      excludedHybridOrOver50Yr := false
      noFraudOrAbuse := some true
    }
    let f : TitleVIFacts := {
      incomeKind := .royaltiesResident
      beneficiaryKind := .legalPerson
      residencyZone := .euMemberState
      hasDTTWithRomania := true
      agreedAmountMinor := 10000000 -- 100,000 RON
      taxResidencyCert := { presented := some true }
      treatyRate := some ((5 : Rat) / 100)
      interestRoyalties := goodIR
    }
    (match evalTitleVI f with
     | .value r => r.appliedRegime == .exemptInterestRoyaltiesCapV && r.effectiveRate == 0 && r.taxRonExactBani == 0
     | _ => false) = true ∧
    (match evalTitleVI { f with interestRoyalties := { goodIR with directShareNum := 2499, directShareDen := 10000, directShareDen_pos := by omega } } with
     | .value r => r.appliedRegime == .dttMostFavorableArt230 && r.effectiveRate == (5 : Rat) / 100 && r.taxRonExactBani == 500000
     | _ => false) = true ∧
    (match evalTitleVI { f with interestRoyalties := { goodIR with continuousHoldingDays := some 729 } } with
     | .value r => r.appliedRegime == .dttMostFavorableArt230 && r.effectiveRate == (5 : Rat) / 100
     | _ => false) = true ∧
    evalTitleVI { f with interestRoyalties := { goodIR with continuousHoldingDays := none } } =
      .blocked (.missing [fkHoldingPeriodInterestRoyalty]) ∧
    (match evalTitleVI { f with interestRoyalties := { goodIR with armsLengthLimitMinor := some 8000000 } } with
     | .value r =>
         r.appliedRegime == .partialInterestRoyaltiesArmsLengthCap &&
         r.exemptBaseFcyMinor == 8000000 &&
         r.taxRonExactBani == 320000 -- 16% of RON 20,000.
     | _ => false) = true := by
  decide +kernel

/-- DTT most-favorable-rate & 60-day Tax Residency Certificate carryover (`Art. 230(1)-(2)`):
    - EU individual with valid cert: domestic `10%` (`Art. 224(4)(c^1)`) beats `15%` DTT -> `10%`!
    - Foreign legal person with valid cert: `5%` DTT beats `16%` domestic -> `5%`!
    - Claimed `5%` DTT WITHOUT cert -> `16%` domestic applies!
    - 2025 cert is valid on `2026-03-01` (60th calendar day of non-leap 2026) and INVALID on `2026-03-02` (day 61)!
    - 2027 cert is valid on `2028-02-29` (60th calendar day of leap 2028) and INVALID on `2028-03-01` (day 61)! -/
theorem dtt_precedence_and_60day_cert_carryover :
    let cert2025 : TaxResidencyEvidence := { presented := some true, certYear := some 2025 }
    let cert2027 : TaxResidencyEvidence := { presented := some true, certYear := some 2027 }
    let euIndiv : TitleVIFacts := {
      incomeKind := .royaltiesResident
      beneficiaryKind := .naturalPerson
      residencyZone := .euMemberState
      hasDTTWithRomania := true
      agreedAmountMinor := 1000000
      taxResidencyCert := { presented := some true }
      treatyRate := some ((15 : Rat) / 100)
    }
    let legalWithDTT : TitleVIFacts := {
      incomeKind := .royaltiesResident
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      hasDTTWithRomania := true
      agreedAmountMinor := 1000000
      taxResidencyCert := { presented := some true }
      treatyRate := some ((5 : Rat) / 100)
    }
    -- Domestic 10% beats 15% DTT
    (match evalTitleVI euIndiv with
     | .value r => r.appliedRegime == .domesticIndividual10PctArt224_4_c1 && r.effectiveRate == rate10Pct
     | _ => false) = true ∧
    -- 5% DTT beats 16% domestic
    (match evalTitleVI legalWithDTT with
     | .value r => r.appliedRegime == .dttMostFavorableArt230 && r.effectiveRate == (5 : Rat) / 100
     | _ => false) = true ∧
    -- Missing cert (`some false`) falls back to 16% domestic
    (match evalTitleVI { legalWithDTT with taxResidencyCert := { presented := some false } } with
     | .value r => r.appliedRegime == .domesticStandard16PctArt224_4_d && r.effectiveRate == rate16Pct
     | _ => false) = true ∧
    -- 60-day carryover exact boundary: non-leap 2026 (Mar 1 = day 60, Mar 2 = day 61)
    cert2025.validOn 2026 (ymd 2026 3 1) = some true ∧
    cert2025.validOn 2026 (ymd 2026 3 2) = some false ∧
    -- 60-day carryover exact boundary: leap 2028 (Feb 29 = day 60, Mar 1 = day 61)
    cert2027.validOn 2028 (ymd 2028 2 29) = some true ∧
    cert2027.validOn 2028 (ymd 2028 3 1) = some false := by
  decide +kernel

/-- Concrete gross-up & BNR FX conversion verification (`Art. 224(5)` & `Art. 231(1^1)`):
    - Net 10,000.00 EUR (`1,000,000` cents) at 16% with `payerBearsTax = true` and BNR `4.9750 RON/EUR`:
      - Exact EUR tax = `1,000,000 * (16/100) / (84/100) = 4,000,000 / 21` cents (`1,904.7619...` EUR, NOT 1,600 EUR!).
      - Exact ratio `taxFcyMinor / (netFcyMinor + taxFcyMinor) = 16 / 100`!
      - Exact RON tax = `(4,000,000 / 21) * 49750 / 10000 = 19,900,000 / 21` bani (`9,476.1904...` RON)!
      - Whole-leu rounded WHT = `9,476.00 RON` (`947,600` bani)!
      - Annual D207 still required (`Art. 231(1^1)`)!
    - At 50% gross-up on 10,000 RON net -> exact tax = 10,000 RON (`10,000 / 20,000 = 50%`)!
    - Foreign-currency taxable payment with `bnrRatePrevDayRon4 = none` blocks `.missing [fkBnrPaymentDayRate]`!
    - RON payment with `bnrRatePrevDayRon4 = none` succeeds without blocking! -/
theorem grossUp_and_fx_exact_witnesses :
    let bnr : BnrRate := { ron4 := 49750, pos := by omega }
    let fEur : TitleVIFacts := {
      incomeKind := .managementConsultancy
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      hasDTTWithRomania := false
      paymentYear := 2026
      paymentMonth := 3
      paymentDay := ymd 2026 3 15
      paymentCurrency := .EUR
      agreedAmountMinor := 1000000 -- 10,000.00 EUR net
      payerBearsTax := true
      bnrRatePrevDayRon4 := some bnr
    }
    let fRon50 : TitleVIFacts := {
      incomeKind := .managementConsultancy
      beneficiaryKind := .legalPerson
      residencyZone := .thirdCountry
      paymentAccountHasEOI := false
      isArtificialTxn := some true
      paymentCurrency := .RON
      agreedAmountMinor := 1000000 -- 10,000.00 RON net
      payerBearsTax := true
      bnrRatePrevDayRon4 := none
    }
    (match evalTitleVI fEur with
     | .value r =>
         r.effectiveRate == rate16Pct &&
         r.taxFcyMinor == (4000000 : Rat) / 21 &&
         r.taxFcyMinor / (r.netFcyMinor + r.taxFcyMinor) == rate16Pct &&
         r.taxRonExactBani == (19900000 : Rat) / 21 &&
         r.taxRonWholeLeuBani == 947600 &&
         r.d207FilingRequired == true
     | _ => false) = true ∧
    evalTitleVI { fEur with bnrRatePrevDayRon4 := none } = .blocked (.missing [fkBnrPaymentDayRate]) ∧
    (match evalTitleVI fRon50 with
     | .value r =>
         r.effectiveRate == rate50Pct &&
         r.taxRonExactBani == 1000000 &&
         r.grossFcyMinor == 2000000 &&
         r.taxFcyMinor / (r.netFcyMinor + r.taxFcyMinor) == rate50Pct
     | _ => false) = true := by
  decide +kernel

/-- Filing & payment deadline boundaries (`Art. 224(5)` D100 & `Art. 231(1)` D207):
    - Monthly D100: March 2026 -> `2026-04-25`; December 2026 -> `2027-01-25`.
    - Unpaid dividends: Calendar FY 2026 -> `2027-01-25`; Modified FY ending `2026-06-30` -> `2026-07-25`.
    - Unpaid dividends exempt at year-end (`Art. 224(5)` sentence 4): tax = 0!
    - Annual D207: 2025 -> `2026-02-28`, 2026 -> `2027-02-28`, 2027 -> `2028-02-29` (leap year)! -/
theorem deadlines_d100_d207_and_unpaid_dividends :
    let mod25 := modifiedFY 2025 7 1 2026 7 1
    let exemptDiv : TitleVIFacts := {
      incomeKind := .dividends
      beneficiaryKind := .legalPerson
      residencyZone := .euMemberState
      agreedAmountMinor := 5000000
      taxResidencyCert := { presented := some true }
      dividendTiming := { distributionDay := ymd 2026 3 1 }
      parentSub := {
        claimed := true, shareNum := 10, shareDen := 100,
        continuousHoldingDays := some 365, qualifyingLegalForm := true,
        beneficiarySubjectToCorpTax := true, payerSubjectToProfitTax := true,
        beneficiarySelfDeclaration := some true, isGenuineArrangement := some true
      }
    }
    d100DeadlinePaid 2026 3 = ymd 2026 4 25 ∧
    d100DeadlinePaid 2026 12 = ymd 2027 1 25 ∧
    d100DeadlineUnpaidDividend (calendarFY 2026) 0 0 = ymd 2027 1 25 ∧
    d100DeadlineUnpaidDividend mod25 2026 7 = ymd 2026 7 25 ∧
    d207AnnualDeadline 2025 = ymd 2026 2 28 ∧
    d207AnnualDeadline 2026 = ymd 2027 2 28 ∧
    d207AnnualDeadline 2027 = ymd 2028 2 29 ∧
    evalUnpaidDividendYearEnd exemptDiv (calendarFY 2026) 0 0 = .value (0, ymd 2027 1 25) := by
  decide +kernel

/-- Optional annual net-basis regularization eligibility (`Arts. 225, 226, 227`):
    - EU/EEA legal person interest with DTT or EOI -> eligible (`Art. 225(2),(4)`).
    - EU/EEA individual independent professions with DTT or EOI -> eligible (`Art. 226(2),(4)`).
    - EU or DTT artist/sportsperson (individual or legal person) -> eligible (`Art. 227(2),(3)`).
    - Third-country legal person consultancy -> NOT eligible (final WHT under `Art. 224(9)`). -/
theorem net_regularization_eligibility_arts_225_226_227 :
    canOptForNetRegularization .interestResident .legalPerson .eeaNonEU false true = true ∧
    canOptForNetRegularization .interestResident .legalPerson .eeaNonEU false false = false ∧
    canOptForNetRegularization .independentProfessionsInRomania .naturalPerson .euMemberState true true = true ∧
    canOptForNetRegularization .sportsEntertainment .legalPerson .thirdCountry true true = true ∧
    canOptForNetRegularization .managementConsultancy .legalPerson .thirdCountry true true = false := by
  decide +kernel

end RoFiscal.L2.TitleVI_SpecA
