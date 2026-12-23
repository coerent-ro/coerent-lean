-- ABOUTME: Canonical Gold engine for Legea nr. 227/2015 Title II^1 (Arts. 46^1-46^2 + Art. 45(21)-(23)) and Title X^1 (Arts. 500^1-500^3).
-- ABOUTME: Integrates all 12 arbitrated SpecA-vs-SpecB resolutions with zero fact-asserting defaults, 50 live SHA-256 cites, and Ask RoFiscal entrypoints.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.RatUtil
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Corpus.CF.T02
import RoFiscal.Corpus.CF.T03
import RoFiscal.Corpus.CF.T12
import RoFiscal.Resolve.Resolve
import RoFiscal.Articles.Art46s2
import RoFiscal.Procedure.CpfBridge
import RoFiscal.Corpus.BatchAProvenance
import RoFiscal.Parameters.Companies
import RoFiscal.Parameters.Profit

namespace RoFiscal.Articles.TitleIIs1_Xs1

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.Resolve
open RoFiscal.Articles.Art46s2 (icasQualifyingCaenCodes icasAncillaryExemptionCaenCodes isIcasQualifyingCaen isIcasAncillaryCaen)
open RoFiscal.Procedure.CpfBridge
open RoFiscal.Corpus.BatchAProvenance

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `fiscal_code_official.json`)

Pins 100% of `T03.tree` (`Title II^1 Arts. 46^1–46^2`, 37 active paragraphs), 100% of `T12.tree`
(`Title X^1 Arts. 500^1–500^3`, 7 active paragraphs + 1 unnumbered whole article `Art. 500^2`),
and all 5 active `Title II` bridge paragraphs (`Art. 45(21), (21^1), (21^2), (22), (23)` in `T02.tree`),
totaling **50 active Lane D statutory nodes** plus supporting citation `Art. 25(4) lit. v)` (CIT non-deductibility).
-/

/-- Exact 50 active Lane D statutory nodes (`49` numbered paragraphs + `1` unnumbered whole article `Art. 500^2`). -/
def titleIIs1_Xs1_cites : List Cite := [
  -- Title II bridge rules for Title II^1 (T02.tree, Art. 45(21)-(23))
  { art := 4500, para := 2100, textSha := 0xb582e12b0400bf7262a4214b914e53ff6dddbd886687641c6103932ee62013e5 }, -- Art. 45(21)
  { art := 4500, para := 2101, textSha := 0x60147f466b220648e01d4949acd6d9abed4f6ca7f846a70280ef06fa1feb9d93 }, -- Art. 45(21^1)
  { art := 4500, para := 2102, textSha := 0xc0a3081979ddccf1e1c939febb800f0dcc11b52a8a65632575a0b1f3027c17c9 }, -- Art. 45(21^2)
  { art := 4500, para := 2200, textSha := 0x2685a1ec6abd104634e3575f1e05b4b66705d8eb481f12a53238aee148e2e2e9 }, -- Art. 45(22)
  { art := 4500, para := 2300, textSha := 0x70794ebe22ef6ecebb56acf8365ebf6fe347d3ae160a0987b22aed92b78a8590 }, -- Art. 45(23)
  -- Title II^1: Credit institutions additional turnover tax (T03.tree, Art. 46^1(1)-(6))
  { art := 4601, para :=  100, textSha := 0x994084344da9223e98961f5d62e0e03f15f9592dfdb435d022b904e6994fd834 }, -- Art. 46^1(1)
  { art := 4601, para :=  200, textSha := 0x98263486a96f8e1213b9ff1755a76c2ad6013bfc39e1ec6c322bfd2083b1dff7 }, -- Art. 46^1(2)
  { art := 4601, para :=  300, textSha := 0x1db5dfbb852a925df2008677854a420c69f2ab98a8233e522e7e5f8fcbb141a1 }, -- Art. 46^1(3)
  { art := 4601, para :=  400, textSha := 0xd593ef875438c1105873f64621c5ce4434cdbfabd2a90119619677112de2ed63 }, -- Art. 46^1(4)
  { art := 4601, para :=  401, textSha := 0x5f88dd9a28b10bb9351eb06c5d6774a8d5753bb9e4d7e8a3fd092e3538f0b11a }, -- Art. 46^1(4^1)
  { art := 4601, para :=  402, textSha := 0x9aff93dfa30b533553631d45e15344b45c5870fd010d0bdc03f886de99c164a8 }, -- Art. 46^1(4^2)
  { art := 4601, para :=  403, textSha := 0x37b59edc2168c87f1b47e2af35a85e10ae61f278f93495ddc81e00ec73f1bdff }, -- Art. 46^1(4^3)
  { art := 4601, para :=  500, textSha := 0x80351400695a0e0c6cf9f720f97f2ccff6c5ed1adda668ea4985ee03e9497149 }, -- Art. 46^1(5)
  { art := 4601, para :=  600, textSha := 0xfac32abfca60bacfa0aa5e9b04e5223ee9dacbfb56f5d0490540217513682a56 }, -- Art. 46^1(6)
  -- Title II^1: Oil & gas ICAS turnover tax (T03.tree, Art. 46^2(1)-(22))
  { art := 4602, para :=  100, textSha := 0xd77947c2aa0c3a12e797e97f471535e1a78d8ea171f396b683a824803a34c8b0 }, -- Art. 46^2(1)
  { art := 4602, para :=  101, textSha := 0x1db21b1ee71a3a86da8ea9933917d7c9e0afca706c0a23964cf3dcf514ebf4bb }, -- Art. 46^2(1^1)
  { art := 4602, para :=  102, textSha := 0xcc749400af6726cfc9a2a4d41822bad924390adbe410c2f252490e8c820877d0 }, -- Art. 46^2(1^2)
  { art := 4602, para :=  103, textSha := 0xdc1413d184ef7a3ff6063f4cc70765c48a45bb7331675df673e314fb18c91b0c }, -- Art. 46^2(1^3)
  { art := 4602, para :=  104, textSha := 0x1ccc23bcb337e536fc2bf7f90d2248022ebcfaf7eaa209b15d8678fb5d366743 }, -- Art. 46^2(1^4)
  { art := 4602, para :=  105, textSha := 0x829158f412d9e13f1f826696f3a0148db7dcd125309216869eddafc35aee1af6 }, -- Art. 46^2(1^5)
  { art := 4602, para :=  200, textSha := 0x8fcb969bae70c52dfaf9db81c434e843764da3a94180f364adbe72992d3de321 }, -- Art. 46^2(2)
  { art := 4602, para :=  300, textSha := 0x8c8acde8dfd14cf6af46ec0c1deb130f9b49e365b6e6fc5e33525fdfe307fff0 }, -- Art. 46^2(3)
  { art := 4602, para :=  301, textSha := 0xdaeb5115016b4a43f11acfb7fd44370b2873fc429fe4147244f4cf5f0abee9f4 }, -- Art. 46^2(3^1)
  { art := 4602, para :=  400, textSha := 0x0fbaf86c844c2b7ce7bfb5910c66fadd47d9126747343a66751a8211d31b9c5e }, -- Art. 46^2(4)
  { art := 4602, para :=  500, textSha := 0xb3ce4f1618fbf3c48e6aad1b1ce4d60615471261db9ec09f8ec3cd22abeba91a }, -- Art. 46^2(5)
  { art := 4602, para :=  600, textSha := 0x8b673c11164a9e16bb30572c1a31d0a86c5820c612b7368ef6976a92db2e46e8 }, -- Art. 46^2(6)
  { art := 4602, para :=  700, textSha := 0x04e1323db85830bdb48f0cbfd25432d6b3f50190fb5214572cb634cf745e970f }, -- Art. 46^2(7)
  { art := 4602, para :=  800, textSha := 0x8b836ac8c168543795eda3931f8bb847061bcdfb66f4505c0008462fdc7f3e07 }, -- Art. 46^2(8)
  { art := 4602, para :=  900, textSha := 0x373d702667fea8c1f16afc02607db7da92a4fcf9aa09fe6b84ddab7181696078 }, -- Art. 46^2(9)
  { art := 4602, para := 1000, textSha := 0x5456855f9ec4a639dd0f6ae15a23ebd83d94d060d910f81cb9d26ef8861f2b32 }, -- Art. 46^2(10)
  { art := 4602, para := 1100, textSha := 0x98c865b4507304cbff30c695fca2325bc70911ecaf3921a981d06a2e5eeba991 }, -- Art. 46^2(11)
  { art := 4602, para := 1200, textSha := 0x44446a1a4acbe1e50204a32026110f941f73575f0407876b2b4acb649698af9a }, -- Art. 46^2(12)
  { art := 4602, para := 1300, textSha := 0x91d773e6b517588cd1e8144f21ef2785df7c57deddbd757130819629dacdf35b }, -- Art. 46^2(13)
  { art := 4602, para := 1400, textSha := 0x85d47255ddf8ffcb8e9f594b0a3f2eb81a80b531b0de540ba389845c13b0a3b2 }, -- Art. 46^2(14)
  { art := 4602, para := 1500, textSha := 0x4ec5a133e2132002df6257fda6a48672325c9a0d3093e604f023a270500326c1 }, -- Art. 46^2(15)
  { art := 4602, para := 1600, textSha := 0x06ecf6a4cdcd38f19eb45a8a6e475477715f308fb270dbdf3c3269557a5be1f2 }, -- Art. 46^2(16)
  { art := 4602, para := 1700, textSha := 0x5ea25b99a363b690e438d8d7250cfd7d405ceeda0d01dddffdefa809d7ebede2 }, -- Art. 46^2(17)
  { art := 4602, para := 1800, textSha := 0xf2f39e21e00e9d61394227c1b0bfdcdbacfe56a55e0bf30eec49eb3c886e5af2 }, -- Art. 46^2(18)
  { art := 4602, para := 1900, textSha := 0x531cd63abd74d783329c2ca99aff94acb9daaf9af3c12ce65f252338d3c43585 }, -- Art. 46^2(19)
  { art := 4602, para := 2000, textSha := 0x8e784c8f99a877b53c3b2d56a434fd082b88721978a35c9f79fea5b706f80c1b }, -- Art. 46^2(20)
  { art := 4602, para := 2100, textSha := 0x5aed5718bd1f3c65423b8ac7e1e8029074017ba1b3b5128295db43334adbb3b4 }, -- Art. 46^2(21)
  { art := 4602, para := 2200, textSha := 0x09a0d0dc419ac119abdc463fb348af7dff6c441774007fd9ed1b965213c05a5b }, -- Art. 46^2(22)
  -- Title X^1: Special tax on high-value immovable & movable goods (T12.tree, Arts. 500^1-500^3)
  { art := 50001, para := 100, textSha := 0x49ca733aa38e26e6319edd6462aa419f35834e96244ab71147c25c672602b0f5 }, -- Art. 500^1(1)
  { art := 50001, para := 200, textSha := 0xfa40bb842f694197b681a25a6f11cf1bc85d16cc8461687ea56058115fdea60b }, -- Art. 500^1(2)
  { art := 50002, para :=   0, textSha := 0x379155e8684d80424462427552c68879fd9bb5b3806753459c12128e7c68a0a1 }, -- Art. 500^2 (whole art.)
  { art := 50003, para := 100, textSha := 0x8454f1ca818313e5e82ba6b491980d2b15ca5cefedea8fbdcc55a1b74ba12697 }, -- Art. 500^3(1)
  { art := 50003, para := 200, textSha := 0x6083aaa57d314d4e6882d181bafcae54fb7a0127c59ddd4098f167607426d410 }, -- Art. 500^3(2)
  { art := 50003, para := 300, textSha := 0x4a08d6768c650680c491cfc8b7c1b94dc920b1db8cd4b71d364b0b44e168b19c }, -- Art. 500^3(3)
  { art := 50003, para := 400, textSha := 0x92acafe2ce5d093c98a0c31b5f7cc818932ce47cb15b43ef2cfa0f127d0b5f9c }, -- Art. 500^3(4)
  { art := 50003, para := 500, textSha := 0x01d1f5ba67b943caf0fa9fa7810c409545ab6cfb93a3c3c21449a702dad1c2c5 }  -- Art. 500^3(5)
]

/-- Supporting Title II citation (`Art. 25(4) lit. v)`): non-deductibility of `Art. 46^1` and `Art. 46^2` taxes for CIT. -/
def titleIIs1_supporting_cites : List Cite := [
  { art := 2500, para := 400, textSha := 0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead } -- Art. 25(4) lit. v)
]

/-- Dispatch each Lane D citation to `RoFiscal.Resolve.citeFresh` on its title tree (`T02`, `T03`, `T12`). -/
def citeFreshLaneD (c : Cite) : Bool :=
  if c.art < 4600 then citeFresh RoFiscal.Generated.CF.T02.tree c
  else if c.art < 4700 then citeFresh RoFiscal.Generated.CF.T03.tree c
  else citeFresh RoFiscal.Generated.CF.T12.tree c

private def uniqueCiteKeys : List Cite → Bool
  | [] => true
  | c :: cs =>
      !(cs.any (fun d => d.art == c.art && d.para == c.para)) && uniqueCiteKeys cs

private def uniqueCiteShas : List Cite → Bool
  | [] => true
  | c :: cs =>
      !(cs.any (fun d => d.textSha == c.textSha)) && uniqueCiteShas cs

/-- Extract every active `(art, para)` node from an `ATree` (`para = 0` for unnumbered whole articles). -/
def activeTreeNodes (t : ATree) : List (Desig × Desig) :=
  t.toList.flatMap fun a =>
    if a.repealed then []
    else if !a.numberedParas then [(a.desig, 0)]
    else (a.paras.toList.filter fun p => !p.repealed && !p.eliminated).map fun p => (a.desig, p.desig)

/-- Exact count & per-article breakdown of all 50 active Lane D Gold citations. -/
theorem titleIIs1_Xs1_cites_count :
    titleIIs1_Xs1_cites.length = 50 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.para != 0)).length = 49 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.para == 0)).length = 1 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.art == 4500)).length = 5 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.art == 4601)).length = 9 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.art == 4602)).length = 28 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.art == 50001)).length = 2 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.art == 50002)).length = 1 ∧
    (titleIIs1_Xs1_cites.filter (fun c => c.art == 50003)).length = 5 := by
  decide +kernel

/-- Legislative CI freshness proof: ALL 50 Lane D Gold citations and supporting `Art. 25(4)` are live,
    unrepealed, pairwise unique in `(art, para)` and `textSha`, and byte-identical to `T02.tree`, `T03.tree`, `T12.tree`! -/
theorem titleIIs1_Xs1_cites_fresh :
    titleIIs1_Xs1_cites.all citeFreshLaneD = true ∧
    titleIIs1_supporting_cites.all citeFreshLaneD = true ∧
    uniqueCiteKeys titleIIs1_Xs1_cites = true ∧
    uniqueCiteShas titleIIs1_Xs1_cites = true := by
  decide +kernel

/-- 100% corpus completeness: EVERY active article/paragraph of `T03.tree` (Title II^1) and
    `T12.tree` (Title X^1) is pinned inside `titleIIs1_Xs1_cites`! -/
theorem titleIIs1_Xs1_cites_complete_T03_T12 :
    (activeTreeNodes RoFiscal.Generated.CF.T03.tree).all
      (fun ap => titleIIs1_Xs1_cites.any (fun c => c.art == ap.1 && c.para == ap.2)) = true ∧
    (activeTreeNodes RoFiscal.Generated.CF.T12.tree).all
      (fun ap => titleIIs1_Xs1_cites.any (fun c => c.art == ap.1 && c.para == ap.2)) = true := by
  decide +kernel

/-- Single-bit mutation rejection across all 3 title trees (`T02`, `T03`, `T12`): flipping the least
    significant bit (`^^^ 1`) of any pinned SHA-256 digest immediately fails `citeFreshLaneD`! -/
theorem titleIIs1_Xs1_cites_rejects_single_bit_mutation :
    citeFreshLaneD { art := 4500, para := 2100, textSha := 0xb582e12b0400bf7262a4214b914e53ff6dddbd886687641c6103932ee62013e5 ^^^ 1 } = false ∧
    citeFreshLaneD { art := 4601, para :=  100, textSha := 0x994084344da9223e98961f5d62e0e03f15f9592dfdb435d022b904e6994fd834 ^^^ 1 } = false ∧
    citeFreshLaneD { art := 4602, para :=  200, textSha := 0x8fcb969bae70c52dfaf9db81c434e843764da3a94180f364adbe72992d3de321 ^^^ 1 } = false ∧
    citeFreshLaneD { art := 50002, para :=   0, textSha := 0x379155e8684d80424462427552c68879fd9bb5b3806753459c12128e7c68a0a1 ^^^ 1 } = false ∧
    citeFreshLaneD { art := 50003, para := 500, textSha := 0x01d1f5ba67b943caf0fa9fa7810c409545ab6cfb93a3c3c21449a702dad1c2c5 ^^^ 1 } = false := by
  decide +kernel

/-- Applicability and legislative-act provenance sentinels verified against `T02`/`T03`/`T12` and `Corpus.BatchAProvenance`. -/
theorem titleIIs1_Xs1_corpus_sentinels :
    RoFiscal.Generated.CF.T03.a_4601.app = .untilEnd 2028 2028 ∧
    RoFiscal.Generated.CF.T03.a_4602.app = .startingFromUntilEnd 2025 2028 2029 ∧
    RoFiscal.Generated.CF.T12.a_50001.app = .always ∧
    RoFiscal.Generated.CF.T12.a_50002.app = .always ∧
    RoFiscal.Generated.CF.T12.a_50003.app = .always ∧
    (match RoFiscal.Generated.CF.T02.a_4500.paras.find 2400 with
     | some p => p.eliminated && (p.eliminatedOn == some (ymd 2026 1 1))
     | none => false) = true ∧
    (findBatchAActPin "legea_141_2025").isSome = true ∧
    (findBatchAActPin "og_3_2025").isSome = true ∧
    (findBatchAActPin "legea_239_2025").isSome = true ∧
    (findBatchAActPin "oug_89_2025").isSome = true ∧
    (findBatchAActPin "oug_153_2020").isSome = true := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers, Shared Types & Administration Metadata
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat := RatUtil.minRat a b

/-- Non-negative clamp `max(0, a)` in exact rational arithmetic. -/
def ratNonNeg (a : Rat) : Rat := RatUtil.clampNonneg a

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := RatUtil.minRat_le_left a b

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := RatUtil.minRat_le_right a b

theorem ratNonNeg_nonneg (a : Rat) : 0 ≤ ratNonNeg a := RatUtil.clampNonneg_nonneg a

theorem ratNonNeg_of_le_zero (a : Rat) (ha : a ≤ 0) : ratNonNeg a = 0 := by
  unfold ratNonNeg RatUtil.clampNonneg; split
  · next h => exact Rat.le_antisymm ha h
  · rfl

theorem ratNonNeg_of_nonneg (a : Rat) (ha : 0 ≤ a) : ratNonNeg a = a := by
  simp [ratNonNeg, RatUtil.clampNonneg, ha]

theorem ratNonNeg_mono {a b : Rat} (h : a ≤ b) : ratNonNeg a ≤ ratNonNeg b := by
  unfold ratNonNeg RatUtil.clampNonneg
  split
  · next ha =>
      have hb : 0 ≤ b := Rat.le_trans ha h
      simp [hb, h]
  · split
    · next hb => exact hb
    · exact Rat.le_refl

private theorem rat_inv_nonneg_of_pos (a : Rat) (ha : 0 < a) : 0 ≤ a⁻¹ := by
  have hne : a ≠ 0 := by
    intro h0; rw [h0] at ha; exact absurd ha (by decide +kernel)
  have h1 : (0 : Rat) * a ≤ a⁻¹ * a := by
    rw [Rat.zero_mul, Rat.mul_comm, Rat.mul_inv_cancel a hne]
    decide +kernel
  exact Rat.le_of_mul_le_mul_right h1 ha

private theorem rat_div_nonneg_of_pos (a b : Rat) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (rat_inv_nonneg_of_pos b hb)

theorem rate_toRat_nonneg (r : Rate) : 0 ≤ r.toRat := by
  unfold Rate.toRat
  have hnum : (0 : Rat) ≤ (r.num : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le r.num)
  have hden : (0 : Rat) < (r.den : Rat) := Rat.natCast_lt_natCast.mpr r.den_pos
  exact rat_div_nonneg_of_pos (r.num : Rat) (r.den : Rat) hnum hden

theorem rat_mul_le_mul_of_nonneg_left {c a b : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by grind
  have hprod : 0 ≤ c * (b - a) := Rat.mul_nonneg hc hdiff
  grind

/-- Decidable equality for `Rate` (proof irrelevance on `den_pos`), enabling kernel checks on `Verdict Rate`. -/
private instance : DecidableEq Rate := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (by cases a; cases b; simp only at h; rcases h with ⟨rfl, rfl⟩; rfl)
  else
    isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)

/-- Fiscal quarter selector (`Q1..Q4`). -/
inductive Quarter where
  | q1
  | q2
  | q3
  | q4
deriving DecidableEq, Repr

def Quarter.toNat : Quarter → Nat
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3
  | .q4 => 4

/-- Monadic bind on `Verdict`, propagating `.blocked` and distributing over `.ask` branches. -/
def verdictBind {α β : Type} (v : Verdict α) (f : α → Verdict β) : Verdict β := Core.Verdict.bind v f

/-- Shift `(y, m)` forward by `k` calendar months, returning `(y', m')` with `1 ≤ m' ≤ 12`. -/
def addMonthsYM (y : Int) (m k : Nat) : Int × Nat :=
  let total0 := (m - 1) + k
  (y + (total0 / 12 : Nat), (total0 % 12) + 1)

/-- 25th day of the calendar month immediately following civil day `d`. -/
def nextMonth25 (d : Day) : Day :=
  let (y, m, _) := Core.dayToYmd d
  let (ny, nm) := addMonthsYM y m 1
  ymd ny nm 25

-- Shared deadline operators (`CPF Art. 155(2)` central-budget Dec 25 -> Dec 21 roll and
-- `CPF Art. 75` + `CPC Art. 181` free-day roll), owned by `RoFiscal.Procedure.CpfBridge`.
export RoFiscal.Procedure.CpfBridge (centralBudgetEffectiveDeadline freeDaysDeadline)

/-- Exact inclusive `(startDay, endDay)` civil-day bounds of quarter `q` within fiscal year `fiscalYear`. -/
def fiscalYearQuarterBounds (fiscalYear : FiscalYear) (q : Quarter) : Day × Day :=
  let (sy, sm, sd) := Core.dayToYmd fiscalYear.startDay
  let shiftDay (months : Nat) : Day :=
    let (y', m') := addMonthsYM sy sm months
    ymd y' m' (min sd (daysInMonth y' m'))
  match q with
  | .q1 => (fiscalYear.startDay, shiftDay 3 - 1)
  | .q2 => (shiftDay 3, shiftDay 6 - 1)
  | .q3 => (shiftDay 6, shiftDay 9 - 1)
  | .q4 => (shiftDay 9, fiscalYear.endDayExcl - 1)

/-- True iff civil day `d` falls within `[fy.startDay, fy.endDayExcl)`. -/
def dayInFiscalYear (fiscalYear : FiscalYear) (d : Day) : Bool :=
  decide (fiscalYear.startDay ≤ d ∧ d < fiscalYear.endDayExcl)

/-- True iff civil day `d` falls within quarter `q` of fiscal year `fiscalYear`. -/
def dayInQuarter (fiscalYear : FiscalYear) (q : Quarter) (d : Day) : Bool :=
  let (qStart, qEnd) := fiscalYearQuarterBounds fiscalYear q
  decide (qStart ≤ d ∧ d ≤ qEnd)

/-- Budget recipient & tax administrator metadata (`Art. 46^1(6)`, `Art. 46^2(6)`, `Art. 500^3(4)`). -/
structure TaxAdministration where
  stateBudgetRevenue : Bool
  administeredByAnaf : Bool
  procedureLawNo : Nat
  procedureLawYear : Nat
deriving DecidableEq, Repr

/-- Unified State Budget / ANAF / `Legea nr. 207/2015` administration record shared by `Art. 46^1(6)`,
    `Art. 46^2(6)`, and `Art. 500^3(4)`. -/
def stateBudgetAnafAdmin : TaxAdministration :=
  { stateBudgetRevenue := true, administeredByAnaf := true, procedureLawNo := 207, procedureLawYear := 2015 }

/-- `Art. 25(4) lit. v)`: Both `Art. 46^1` and `Art. 46^2` turnover taxes are strictly non-deductible for CIT. -/
def titleIIs1DeductibleForCit : Bool := false

/-!
## 3. Title II^1 — Credit Institutions Additional Turnover Tax (`Art. 46^1`, `T03.tree`)

Adjudicated resolutions integrated:
- **Div 1**: Non-negative turnover base floor (`max(0, base) ≥ 0`) — never returns negative tax; H2 2025 `4%` base
  is strictly isolated from H1 2025 (`Art. 46^1(4^1)`).
- **Div 8**: Strict `.untilEnd 2028 2028` sunset matching `T03.a_4601.app` (no extension for a modified FY).
- **Div 9**: Strict `Art. 46^1(4^2)` & `(4^3)` statutory scope guards combined with exact `2%` recalculation delta.
- **Zero fact-asserting defaults**: `evalBankTurnoverTax` requires `priorYearObs` directly (blocking in H2 2025 / FY 2026
  when missing/degenerate, while short-circuiting to `2%` in H1 2025 and `0` for non-credit institutions).
-/

/-- Statutory taxpayer classification under `Art. 46^1(1)`. -/
inductive BankEntityKind where
  | roCreditInstitution
  | foreignCreditInstitutionBranch
  | nonCreditInstitution
deriving DecidableEq, Repr

def BankEntityKind.inScope : BankEntityKind → Bool
  | .roCreditInstitution => true
  | .foreignCreditInstitutionBranch => true
  | .nonCreditInstitution => false

/-- Strict calendar applicability of `Art. 46^1` (matches `T03.a_4601.app = .untilEnd 2028 2028`, per
    `OUG nr. 54/2026 art. 10 alin. (1) pct. 1`). -/
def bankTaxApplicability : Applicability := .untilEnd 2028 2028

/-- Inclusive start and end of the verbatim `Art. 46^1(1)` calendar window (`2025-01-01 .. 2028-12-31`,
    `OUG nr. 54/2026 art. 10 alin. (1) pct. 1`). -/
def bankWindowStart : Day := ymd 2025 1 1
def bankWindowEndIncl : Day := ymd 2028 12 31

/-- `Legea nr. 82/1991 art. 27 alin. (3)-(4)` gives the choice of a financial year other than the calendar year, on which
    the modified fiscal year of `Art. 16(5)` rests, but not to credit institutions ("Prevederile alin. (3) nu se
    aplică: instituțiilor de credit"). `true` for a taxpayer of `Art. 46^1` with a modified fiscal year or one that runs over
    1 January. -/
def isBankWithNonCalendarFiscalYear (entity : BankEntityKind) (fiscalYear : FiscalYear) : Bool :=
  entity.inScope &&
    (fiscalYear.isModified || yearOfDay fiscalYear.startDay != yearOfDay (fiscalYear.endDayExcl - 1))

/-- True iff civil day `d` lies inside the verbatim `Art. 46^1(1)` window `[2025-01-01, 2028-12-31]`. -/
def dayInBankWindow (d : Day) : Bool :=
  decide (bankWindowStart ≤ d ∧ d ≤ bankWindowEndIncl)

/-- The `2%` bank turnover tax rate of `Art. 46^1(1) lit. a)` for the first half of 2025, as
    `creditInstitutionTurnoverTaxRate` holds it. -/
def bankRate2Pct : Rate := (Parameters.Companies.creditInstitutionTurnoverTaxRate.stepOn bankWindowStart).value

/-- The `4%` bank turnover tax rate of `Art. 46^1(1) lit. a)` from 1 July 2025, as
    `creditInstitutionTurnoverTaxRate` holds it. -/
def bankRate4Pct : Rate := (Parameters.Companies.creditInstitutionTurnoverTaxRate.stepOn (ymd 2025 7 1)).value

/-- Statutory small-bank market-share ceiling under `Art. 46^1(1) lit. c)`: strictly `< 0.2%` (`2 / 1000`). -/
def bankSmallShareThreshold : Rat := (2 : Rat) / 1000

/-- One prior-year net-asset observation for `Art. 46^1(1) lit. c)` market-share computation. -/
structure MarketShareObservation where
  bankNetAssetsBani : Nat
  sectorTotalNetAssetsBani : Nat
deriving DecidableEq, Repr

/-- Exact sum of per-observation market-share ratios (`bankNetAssets / sectorTotalNetAssets`). -/
def sumMarketShareRatios : List MarketShareObservation → Option Rat
  | [] => some 0
  | o :: os =>
      if o.sectorTotalNetAssetsBani == 0 then none
      else match sumMarketShareRatios os with
        | none => none
        | some rest =>
            some (((o.bankNetAssetsBani : Rat) / (o.sectorTotalNetAssetsBani : Rat)) + rest)

/-- Exact prior-year arithmetic-mean market share (`Art. 46^1(1) lit. c)`).
    Blocks cleanly with `.missing [.transitionalAct 4601]` when observations are absent or degenerate. -/
def bankPriorYearMarketShareAvg (obs : List MarketShareObservation) : Verdict Rat :=
  match obs with
  | [] => .blocked (.missing [.transitionalAct 4601])
  | _ =>
      match sumMarketShareRatios obs with
      | none => .blocked (.missing [.transitionalAct 4601])
      | some total => .value (total / (obs.length : Rat))

/-- Exact `Art. 46^1(1) lit. c)` test: prior-year arithmetic-mean market share strictly below `0.2%`. -/
def isSmallMarketShareBank (obs : List MarketShareObservation) : Verdict Bool :=
  match bankPriorYearMarketShareAvg obs with
  | .value avg => .value (decide (avg < bankSmallShareThreshold))
  | .blocked b => .blocked b
  | .ask _ _ _ => .blocked (.outOfScope 4601)

/-- The `Art. 46^1(1)` rate on calendar day `d`, read from `creditInstitutionTurnoverTaxRate` (lit. a) and b))
    and, for a bank whose prior-year market share is below `0.2%`, `smallCreditInstitutionTurnoverTaxRate`
    (lit. c)):
    - before 1 January 2025 the day is before coverage;
    - before the first day of lit. c) the rate of lit. a) applies whatever the market share;
    - from 1 January 2029 no stored act sets a rate, so the day waits for one (`pendingAct`). Whether the tax
      goes on after 31 December 2028 is not settled by the stored text, so a rate the user gives is not used. -/
def bankTaxRateByDay (d : Day) (priorYearObs : List MarketShareObservation) : Verdict Rate :=
  let small := Parameters.Companies.smallCreditInstitutionTurnoverTaxRate
  (Parameters.Companies.creditInstitutionTurnoverTaxRate.eval d).bind fun rate =>
    if d < small.earliest.first then .value rate
    else match isSmallMarketShareBank priorYearObs with
      | .value true => small.eval d
      | .value false => .value rate
      | .blocked b => .blocked b
      | .ask _ _ _ => .blocked (.outOfScope 4601)

/-- Fiscal-year-bound `Art. 46^1(1)` rate selector (D1 resolution):
    - A reference day before `bankWindowStart` is before coverage, whatever the other facts say.
    - Rejects any reference day outside `[fy.startDay, fy.endDayExcl)` as `.blocked (.conflict 4601 16)`.
    - Reads the rate of `d` with `bankTaxRateByDay` (so within modified FY `2028-07-01..2029-06-30`, `2028-09-30`
      has a rate while `2029-03-31` waits for an act). -/
def bankTaxRateForFiscalYear (fiscalYear : FiscalYear) (d : Day) (priorYearObs : List MarketShareObservation) : Verdict Rate :=
  if d < bankWindowStart then
    .blocked (.beforeCoverage bankWindowStart)
  else if !dayInFiscalYear fiscalYear d then
    .blocked (.conflict 4601 16)
  else
    bankTaxRateByDay d priorYearObs

/-- Exact 11 statutory components of bank turnover under `Art. 46^1(2) lit. a)-k)` (in signed `Bani : Int`). -/
structure BankTurnoverComponents where
  interestIncome : Bani               -- lit. a)
  dividendIncome : Bani               -- lit. b)
  feeCommissionIncome : Bani          -- lit. c)
  derecognitionNonFvtplNet : Bani     -- lit. d)
  heldForTradingNet : Bani            -- lit. e)
  mandatorilyFvtplNet : Bani          -- lit. f)
  designatedFvtplNet : Bani           -- lit. g)
  hedgeAccountingNet : Bani           -- lit. h)
  fxDifferencesNet : Bani             -- lit. i)
  nonFinancialDerecognitionNet : Bani -- lit. j)
  otherOperatingIncome : Bani         -- lit. k)
deriving DecidableEq, Repr

/-- Zero bank turnover record (`0` across all 11 `Art. 46^1(2)` components). -/
def zeroBankTurnover : BankTurnoverComponents :=
  { interestIncome := 0, dividendIncome := 0, feeCommissionIncome := 0,
    derecognitionNonFvtplNet := 0, heldForTradingNet := 0, mandatorilyFvtplNet := 0,
    designatedFvtplNet := 0, hedgeAccountingNet := 0, fxDifferencesNet := 0,
    nonFinancialDerecognitionNet := 0, otherOperatingIncome := 0 }

/-- Signed sum of all 11 `Art. 46^1(2) lit. a)-k)` components. -/
def bankTurnoverRawBani (c : BankTurnoverComponents) : Bani :=
  c.interestIncome + c.dividendIncome + c.feeCommissionIncome +
  c.derecognitionNonFvtplNet + c.heldForTradingNet + c.mandatorilyFvtplNet +
  c.designatedFvtplNet + c.hedgeAccountingNet + c.fxDifferencesNet +
  c.nonFinancialDerecognitionNet + c.otherOperatingIncome

/-- Non-negative bank turnover base (`max(0, raw)`): operational non-refundability modeling choice
    (verbatim `Art. 46^1(2)` contains signed net components without an explicit floor sentence). -/
def bankTurnoverBaseExactBani (c : BankTurnoverComponents) : Rat :=
  RatUtil.clampNonneg ((bankTurnoverRawBani c : Int) : Rat)

/-- Exact bank turnover tax (`rate * max(0, turnover)`) in `Rat` bani (`Art. 46^1(1)-(2)`). -/
def bankTurnoverTax (r : Rate) (c : BankTurnoverComponents) : Rat :=
  r.toRat * bankTurnoverBaseExactBani c

/-- Standard cumulative quarterly due amount (`Art. 46^1(4)`): cumulative YTD minus prior cumulative owed. -/
def bankQuarterlyDue (cumCurrentExactBani cumPriorExactBani : Rat) : Rat :=
  cumCurrentExactBani - cumPriorExactBani

/-- `Art. 46^1(4^1)` split-base annual 2025 tax for a `4%` H2 bank:
    `2% * max(0, H1) + 4% * max(0, H2)` (Div 1: H2 `4%` applies ONLY to H2 turnover; negative H1 cannot erode H2). -/
def bankSplitBaseAnnualTax (h1Components h2Components : BankTurnoverComponents) : Rat :=
  bankTurnoverTax bankRate2Pct h1Components + bankTurnoverTax bankRate4Pct h2Components

/-- `Art. 46^1(4^2)` guarded H1 2025 rectificative adjustment (Div 9 resolution):
    Applies ONLY when `paysFourPercentLitA = true`, `2025-07-01 ≤ operationDay ≤ 2025-12-31`, and
    `affectsH1Elements = true`, returning the exact `2%` recalculation delta (`some delta`) or `none` if out of scope. -/
def evalBankH1Adjustment (paysFourPercentLitA : Bool) (operationDay : Day)
    (affectsH1Elements : Bool) (h1Original h1Adjusted : BankTurnoverComponents) : Option Rat :=
  if paysFourPercentLitA && affectsH1Elements &&
     decide (ymd 2025 7 1 ≤ operationDay ∧ operationDay ≤ ymd 2025 12 31) then
    some (bankTurnoverTax bankRate2Pct h1Adjusted - bankTurnoverTax bankRate2Pct h1Original)
  else
    none

/-- `Art. 46^1(4^3)` prior-year accounting error attribution record. -/
structure PriorYearErrorAttribution where
  discoveryYear : Nat
  affectedPriorYear : Nat
  requiresRectificative : Bool
  attributedTurnoverDeltaBani : Bani
deriving DecidableEq, Repr

/-- `Art. 46^1(4^3)` guarded prior-year retained-earnings error attribution (Div 9 resolution):
    Triggers ONLY when `viaRetainedEarnings = true` AND `affectedPriorYear < discoveryYear`;
    returns `none` for current-year errors or errors not corrected through retained earnings! -/
def evalBankPriorYearError (discoveryYear affectedPriorYear : Nat)
    (viaRetainedEarnings : Bool) (deltaBani : Bani) : Option PriorYearErrorAttribution :=
  if viaRetainedEarnings && decide (affectedPriorYear < discoveryYear) then
    some { discoveryYear := discoveryYear
           affectedPriorYear := affectedPriorYear
           requiresRectificative := true
           attributedTurnoverDeltaBani := deltaBani }
  else
    none

/-- Nominal quarterly filing & payment deadline under `Art. 46^1(3)` for a calendar year. -/
def bankTaxNominalDeadline (year : Nat) : Quarter → Day
  | .q1 => ymd (year : Int) 4 25
  | .q2 => ymd (year : Int) 7 25
  | .q3 => ymd (year : Int) 10 25
  | .q4 => ymd ((year + 1 : Nat) : Int) 3 25

/-- Nominal quarterly filing & payment deadline under verbatim `Art. 46^1(3)` for any calendar or modified FY:
    - `lit. a)` Q1–Q3: 25th of the calendar month following the quarter end.
    - `lit. b)` Q4: 25 March of the year following the year in which the fiscal year ends
      (verbatim `"până la data de 25 martie inclusiv a anului următor"`, with no 3-month substitution). -/
def bankTaxNominalDeadlineForFiscalYear (fiscalYear : FiscalYear) (q : Quarter) : Day :=
  if !fiscalYear.isModified then bankTaxNominalDeadline fiscalYear.startYear q
  else match q with
    | .q1 | .q2 | .q3 => nextMonth25 (fiscalYearQuarterBounds fiscalYear q).2
    | .q4 =>
        let (ey, _, _) := Core.dayToYmd (fiscalYear.endDayExcl - 1)
        ymd (ey + 1) 3 25

/-- Effective bank turnover tax deadline rolled via `centralBudgetEffectiveDeadline`
    (`CPF Art. 155(2)` Dec 25 -> Dec 21 pullback + `CpfBridge.evalNextWorkingDayVerdict`). A quarter after the last
    day of `Art. 46^1(1)` has no rate and so no deadline: it waits for the act that sets one (`pendingAct`). -/
def evalBankTaxEffectiveDeadline (year : Nat) (q : Quarter)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  let quarterEnd := (fiscalYearQuarterBounds (mkCalendarFiscalYear year) q).2
  if quarterEnd < bankWindowStart then .blocked (.beforeCoverage bankWindowStart)
  else (Parameters.Companies.creditInstitutionTurnoverTaxRate.eval quarterEnd).bind fun _ =>
    centralBudgetEffectiveDeadline (bankTaxNominalDeadline year q) holidays

/-- Effective bank turnover tax deadline for any calendar or modified FY
    (`CPF Art. 155(2)` Dec 25 -> Dec 21 pullback + `CpfBridge.evalNextWorkingDayVerdict`). -/
def bankTaxEffectiveDeadlineForFiscalYear (fiscalYear : FiscalYear) (q : Quarter)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  if (fiscalYearQuarterBounds fiscalYear q).2 < bankWindowStart then .blocked (.beforeCoverage bankWindowStart)
  else centralBudgetEffectiveDeadline (bankTaxNominalDeadlineForFiscalYear fiscalYear q) holidays

/-- End-to-end single-period `Art. 46^1` evaluator. A reference day before `bankWindowStart` is before
    coverage, whatever the other facts say. A credit institution has no modified fiscal year
    (`isBankWithNonCalendarFiscalYear`). -/
def evalBankTurnoverTax (entity : BankEntityKind) (fiscalYear : FiscalYear) (refDay : Day)
    (priorYearObs : List MarketShareObservation) (c : BankTurnoverComponents) : Verdict Rat :=
  if refDay < bankWindowStart then .blocked (.beforeCoverage bankWindowStart)
  else if !entity.inScope then .value 0
  else if isBankWithNonCalendarFiscalYear entity fiscalYear then .blocked (.outOfScope 46102)
  else match bankTaxRateForFiscalYear fiscalYear refDay priorYearObs with
    | .value r => .value (bankTurnoverTax r c)
    | .blocked (.missing [.transitionalAct 4601]) => .blocked (.missing [.inputFact "prior_year_obs" []])
    | .blocked b => .blocked b
    | .ask _ _ _ => .blocked (.outOfScope 4601)

/-- Structured quarterly cumulative result for `Art. 46^1(1), (4), (4^1)` evaluation. -/
structure BankQuarterlyResult where
  appliedRate : Option Rate
  taxableBaseExactBani : Rat
  cumulativeTaxExactBani : Rat
  taxDueExactBani : Rat
deriving DecidableEq

/-- End-to-end quarterly `Art. 46^1(1), (4), (4^1)` evaluator (B1 & D1 resolution):
    - A reference day before `bankWindowStart` is before coverage, whatever the other facts say.
    - Rejects mismatched `(fy, q, refDay)` as `.blocked (.conflict 4601 q.toNat)`.
    - Applies `Art. 46^1(1)` calendar window `[2025-01-01, 2028-12-31]` to `refDay`.
    - When the taxed part of a modified fiscal year began before 1 January of the calendar year of `refDay`,
      assigns rates by calendar sub-period using EACH calendar year's preceding-year average market share
      (`Art. 46^1(1) lit. c)`, `"în anul anterior"`):
      - `2025-01-01 .. 2025-06-30`: `2%` unconditional (`cumOrH1Turnover`, when `fy.startDay < 2025-07-01`)
      - up to 31 December: the rate of that day by `priorCalendarYearObs` (`h2_2025Turnover` if
        `fy.startDay < 2025-07-01`, else `cumOrH1Turnover`)
      - 1 January `.. refDay`: the rate of `refDay` by `priorYearObs` (`followingYearTurnover`)
      blocking cleanly if `followingYearTurnover`, `priorCalendarYearObs`, or (when `fy.startDay < 2025-07-01`)
      `h2_2025Turnover` is missing.
    - Rejects a fiscal year whose taxed part covers two 1 Januaries by `refDay` as `.blocked (.outOfScope 46102)`:
      the facts hold the turnover of two calendar years, not three.
    - Within calendar year `2025` (`fy.startDay < 2025-07-01 ∧ 2025-07-01 ≤ refDay < 2026-01-01`), enforces
      `Art. 46^1(4^1)` split-base (`2%` H1 + `4%` H2) for `4%` banks, blocking `.missing [.transitionalAct 460141]`
      if `h2_2025Turnover` is omitted.
    - Uses `0` prior tax in `Q1`, and requires explicit `priorQuartersTaxBani = some _` in `Q2–Q4`
      (blocking `.missing [.transitionalAct 460104]` on `none`, per `Art. 46^1(4)`!). -/
def evalBankQuarterlyTax (entity : BankEntityKind) (fiscalYear : FiscalYear) (q : Quarter) (refDay : Day)
    (priorYearObs : List MarketShareObservation)
    (cumOrH1Turnover : BankTurnoverComponents)
    (h2_2025Turnover : Option BankTurnoverComponents := none)
    (priorQuartersTaxBani : Option Rat := none)
    (followingYearTurnover : Option BankTurnoverComponents := none)
    (priorCalendarYearObs : Option (List MarketShareObservation) := none) : Verdict BankQuarterlyResult :=
  if refDay < bankWindowStart then
    .blocked (.beforeCoverage bankWindowStart)
  else if !dayInQuarter fiscalYear q refDay then
    .blocked (.conflict 4601 q.toNat)
  else if !entity.inScope then
    .value { appliedRate := none, taxableBaseExactBani := 0, cumulativeTaxExactBani := 0, taxDueExactBani := 0 }
  else match bankTaxRateForFiscalYear fiscalYear refDay priorYearObs with
    | .blocked b => .blocked b
    | .ask _ _ _ => .blocked (.outOfScope 4601)
    | .value r =>
        let priorTaxVerdict : Verdict Rat :=
          match q with
          | .q1 => .value 0
          | .q2 | .q3 | .q4 =>
              match priorQuartersTaxBani with
              | some p => .value p
              | none => .blocked (.missing [.transitionalAct 460104])
        let refYear := yearOfDay refDay
        let taxedFrom : Day := max fiscalYear.startDay bankWindowStart
        let crossesCalendarYear := decide (taxedFrom < ymd refYear 1 1)
        let isPostJul2025SplitPeriod :=
          decide (fiscalYear.startDay < ymd 2025 7 1 ∧ ymd 2025 7 1 ≤ refDay)
        let cumBaseTax : Verdict (Rate × Rat × Rat) :=
          if taxedFrom < ymd (refYear - 1) 1 1 then .blocked (.outOfScope 46102)
          else if crossesCalendarYear then
            match followingYearTurnover with
            | none => .blocked (.missing [.transitionalAct 460101])
            | some tFollowing =>
                match priorCalendarYearObs with
                | none => .blocked (.missing [.transitionalAct 4601])
                | some obsPrior =>
                    match bankTaxRateByDay (ymd refYear 1 1 - 1) obsPrior with
                    | .blocked b => .blocked b
                    | .ask _ _ _ => .blocked (.outOfScope 4601)
                    | .value rPrior =>
                        if fiscalYear.startDay < ymd 2025 7 1 then
                          match h2_2025Turnover with
                          | none => .blocked (.missing [.transitionalAct 460141])
                          | some tH2 =>
                              .value (r,
                                      bankTurnoverBaseExactBani cumOrH1Turnover +
                                        bankTurnoverBaseExactBani tH2 +
                                        bankTurnoverBaseExactBani tFollowing,
                                      bankTurnoverTax bankRate2Pct cumOrH1Turnover +
                                        bankTurnoverTax rPrior tH2 +
                                        bankTurnoverTax r tFollowing)
                        else
                          .value (r,
                                  bankTurnoverBaseExactBani cumOrH1Turnover +
                                    bankTurnoverBaseExactBani tFollowing,
                                  bankTurnoverTax rPrior cumOrH1Turnover +
                                    bankTurnoverTax r tFollowing)
          else if isPostJul2025SplitPeriod && r == bankRate4Pct then
            match h2_2025Turnover with
            | none => .blocked (.missing [.transitionalAct 460141])
            | some h2 =>
                .value (bankRate4Pct,
                        bankTurnoverBaseExactBani cumOrH1Turnover + bankTurnoverBaseExactBani h2,
                        bankSplitBaseAnnualTax cumOrH1Turnover h2)
          else if isPostJul2025SplitPeriod then
            let base := match h2_2025Turnover with
              | none => bankTurnoverBaseExactBani cumOrH1Turnover
              | some h2 =>
                  RatUtil.clampNonneg (((bankTurnoverRawBani cumOrH1Turnover + bankTurnoverRawBani h2 : Int) : Rat))
            .value (r, base, r.toRat * base)
          else
            .value (r, bankTurnoverBaseExactBani cumOrH1Turnover, bankTurnoverTax r cumOrH1Turnover)
        match cumBaseTax, priorTaxVerdict with
        | .blocked b, _ => .blocked b
        | _, .blocked b => .blocked b
        | .value (appliedR, base, cumTax), .value priorTax =>
            .value {
              appliedRate := some appliedR,
              taxableBaseExactBani := base,
              cumulativeTaxExactBani := cumTax,
              taxDueExactBani := bankQuarterlyDue cumTax priorTax }
        | _, _ => .blocked (.outOfScope 4601)

/-!
## 4. Title II^1 — Oil & Gas ICAS Turnover Tax (`Art. 46^2`, `T03.tree` & `OG nr. 3/2025 Art. IV`)

Adjudicated resolutions integrated:
- **Div 2**: Explicit `NegativeBasePolicy` (`.floorAtZero` vs `.flagStatutoryGap` -> `.blocked (.disputed 460202)`).
- **Div 3**: Explicit territorial supply nexus `suppliesInOrFromRomania : Option Bool` for foreign entities (blocks when `none`!).
- **Div 4**: Quarter-indexed `Para1s3SalesStatus` (blocking `.disputed 460213` on mixed petrol+lubricant 4730 sales without policy),
  zero fact-asserting defaults, and mandatory ANRE carve-out guard (blocks `.missing [.transitionalAct 460208]` if mixed ANRE entity omits carve-out!).
- **Div 5**: Full itemised engine (`foreignVt`, `iaCutoffDay`, `eligibleByOmfOrder`, `!includedInIndicatorI`, `!energyRegulated`).
- **Div 6**: Modified FY `2024..2025` surfaces `.ask .priorScopeOg3` grounded in pinned `OG nr. 3/2025 Art. IV`!
- **Div 7**: Parameterized Q4 general deadline (`Option Day` with calendar FY helper) + `CpfBridge` rolling!
- **Div 10**: Granular `AssetDisposalReason` (`.stolen (judicialEvidence : Bool)`) + verbatim `Art. 46^2(11)` vs `Art. 45(21^1)` consequence asymmetry + exact `0.5%` clawback principal!
- **Div 12**: Derived statutory representative joint liability + `Option BnrRate` missing-fixing guard + exact 30-day execution predicate & `GuaranteeSanction`!
-/

/-- Applicability of `Art. 46^2` (matches `T03.a_4602.app`): from fiscal year 2025 (`OG nr. 3/2025 art. III alin. (2)`) to
    the last years of `Art. 46^2(10)`, as changed by `OUG nr. 54/2026 art. 10 alin. (1) pct. 2`. -/
def icasApplicability : Applicability := .startingFromUntilEnd 2025 2028 2029

/-- Statutory `0.5%` ICAS rate (`5 / 1000`, `Art. 46^2(2)`). -/
def icasRate : Rate := { num := 5, den := 1000, den_pos := by omega }

/-- Legal & residency status of a potential ICAS taxpayer (`Art. 46^2(1)` & `(1^1)`).
    Div 3 resolution: foreign entities carry `suppliesInOrFromRomania : Option Bool` (never silently assumed `true`!). -/
inductive IcasEntityStatus where
  | roLegalPerson (isArt15Exempt : Bool)
  | foreignWithPermanentEstablishment (suppliesInOrFromRomania : Option Bool)
  | foreignWithoutPermanentEstablishment (establishedInEU : Bool) (suppliesInOrFromRomania : Option Bool)
deriving DecidableEq, Repr

/-- ANRE regulatory status under `Art. 46^2(8)` and `(9)` (no silent default!). -/
inductive AnreRegulatedStatus where
  | unregulated
  | mixedRegulated        -- Art. 46^2(8): must carve out ANRE electricity/gas dist/supply/transport elements
  | exclusivelyRegulated  -- Art. 46^2(9): completely exempt from Art. 46^2
deriving DecidableEq, Repr

/-- Quarter-indexed `Art. 46^2(1^3)` ancillary sales status (Div 4 resolution). -/
inductive Para1s3SalesStatus where
  | noListedAncillaryRevenue
  | onlyListedAncillaryRevenue       -- sells ONLY listed products (solid fuels, naphthalene, heating oil, kerosene, H2, lubricants/coolants)
  | mixedListedAndMotorFuelRevenue   -- sells BOTH listed products AND motor fuels (petrol/diesel) under 4671/4681/4730
deriving DecidableEq, Repr

/-- Explicit interpretation policy for `mixedListedAndMotorFuelRevenue` under `Art. 46^2(1^3)`
    (since verbatim `(1^3)` omits the word `"exclusiv"`, unlike `(9)`). -/
inductive Para1s3MixedPolicy where
  | literalAnyListedExempt   -- literal reading: obtaining listed revenue suffices for exemption
  | strictOnlyListedExempt   -- purposive reading: motor-fuel sales defeat the ancillary exemption
deriving DecidableEq, Repr

/-- Policy for negative `VT - Vs - I - A < 0` under `Art. 46^2(2)` (Div 2 resolution). -/
inductive NegativeBasePolicy where
  | floorAtZero        -- standard operational / OPANAF D100 / Art. 18^1(3) analogy: max(0, base)
  | flagStatutoryGap   -- strict-literal: surfaces `.blocked (.disputed 460202)` on negative bracket
deriving DecidableEq, Repr

/-- Prior-quarter qualifying ICAS activity state for `Art. 46^2(1^5)` cessation tracking (D2 resolution):
    distinguishes qualifying liability actively conducted in the immediately preceding quarter (making
    the current inactive quarter the sole ceasing quarter still subject to ICAS) from cessation that
    already occurred in the prior or an earlier quarter (so liability has ended and current quarter owes `0`). -/
inductive PriorQuarterActivityStatus where
  | neverHadQualifyingActivity
  | conductedQualifyingActivityInPriorQuarter
  | ceasedQualifyingActivityInPriorOrEarlierQuarter
deriving DecidableEq, Repr

/-- Advance `PriorQuarterActivityStatus` from quarter `q` to `q + 1` given whether qualifying
    (non-exempt) CAEN activity was actually conducted in quarter `q` and whether that activity
    ceased during quarter `q` (`Art. 46^2(1^5)`): if activity stopped mid-quarter (e.g. 15 May in Q2),
    quarter `q` itself is already the cessation quarter, so quarter `q + 1` enters
    `.ceasedQualifyingActivityInPriorOrEarlierQuarter` with no extra quarter of ICAS! -/
def evalAdvanceIcasActivityState (prior : PriorQuarterActivityStatus)
    (conductedNonExemptQualifyingInQuarter : Bool)
    (ceasedDuringQuarter : Bool := false) : PriorQuarterActivityStatus :=
  if conductedNonExemptQualifyingInQuarter then
    if ceasedDuringQuarter then
      .ceasedQualifyingActivityInPriorOrEarlierQuarter
    else
      .conductedQualifyingActivityInPriorQuarter
  else match prior with
    | .neverHadQualifyingActivity => .neverHadQualifyingActivity
    | .conductedQualifyingActivityInPriorQuarter => .ceasedQualifyingActivityInPriorOrEarlierQuarter
    | .ceasedQualifyingActivityInPriorOrEarlierQuarter => .ceasedQualifyingActivityInPriorOrEarlierQuarter

/-- Explicit quarterly ICAS activity & regulatory profile (ZERO fact-asserting defaults!).
    - `secondaryCaens`: registered/constitutive-act secondary CAENs (may include dormant codes).
    - `activeCaensInQuarter`: CAEN codes actually conducted during this quarter (`Art. 46^2(1^2)-(1^5)`).
    - `priorQuarterActivity`: required (`some _`) when no qualifying CAEN is active in this quarter so
      `Art. 46^2(1^5)` ceasing-quarter liability (`.conductedQualifyingActivityInPriorQuarter`) is strictly
      distinguished from second/subsequent inactive quarters (`.ceasedQualifyingActivityInPriorOrEarlierQuarter`)
      and never-liable entities (`.neverHadQualifyingActivity`) (D2). -/
structure IcasQuarterProfile where
  principalCaen : Nat
  secondaryCaens : List Nat
  activeCaensInQuarter : List Nat
  anreStatus : AnreRegulatedStatus
  para1_sup3_Sales : Para1s3SalesStatus
  priorQuarterActivity : Option PriorQuarterActivityStatus := none
  ceasedDuringPriorQuarter : Option Bool := none
deriving DecidableEq, Repr

/-- Temporal statutory regime resolved by `Art. 46^2(10)` & pinned `OG nr. 3/2025 Art. IV` (`BatchA`). -/
inductive IcasTemporalRegime where
  | art46s2
  | art18s3ThroughFiscalYearEndOg3
  | neitherThroughFiscalYearEndOg3
deriving DecidableEq, Repr

/-- First day of `Art. 46^2` (`OUG nr. 156/2024`), which is also the first day of law text the corpus holds.
    A fiscal year or a period before it is answered with `beforeCoverage`. -/
def icasFirstCoveredDay : Day := ymd 2025 1 1

/-- Exact `Art. 46^2(10)` & `OG nr. 3/2025 Art. III(2), IV` temporal applicability verdict (Div 6 & D5 resolution):
    - Modified FY starting `2024` and ending in `2025` or later: `Art. 46^2` applies "începând cu anul fiscal 2025/anul
      fiscal modificat care începe în anul 2025" (`OG 3/2025 Art. III(2)`), so not to this year. Asks `.priorScopeOg3`:
      - `yes` -> `.value .art18s3ThroughFiscalYearEndOg3` (preserves `Art. 18^3` through FY end per `OG 3/2025 Art. IV`)
      - `no` -> `.value .neitherThroughFiscalYearEndOg3` (neither tax is owed for the year).
    - Calendar FY `2025..2028` or modified FY starting from `2025` and ending `≤ 2029` -> `.value .art46s2`.
    - Any other FY starting before `2025` -> `.blocked (.beforeCoverage icasFirstCoveredDay)`.
    - Post-sunset FYs (`Art. 46^2(10)`) -> `.blocked (.outOfScope 4602)`. -/
private abbrev icasFirstCoveredYear : Nat := 2025

def icasTemporalApplicability (fiscalYear : FiscalYear) : Verdict IcasTemporalRegime :=
  if fiscalYear.isModified && fiscalYear.startYear == 2024 && 2025 ≤ fiscalYear.endYear then -- statutory-date: OG nr. 3/2025 Art. III(2), IV
    .ask .priorScopeOg3 (.value .art18s3ThroughFiscalYearEndOg3) (.value .neitherThroughFiscalYearEndOg3)
  else if fiscalYear.startYear < icasFirstCoveredYear then
    .blocked (.beforeCoverage icasFirstCoveredDay)
  else if !icasApplicability.matches fiscalYear fiscalYear.startYear then
    .blocked (.outOfScope 4602)
  else
    .value .art46s2

/-- Exact `Art. 46^2(1^3)` exemption verdict for a quarter profile (Div 4 & D2 resolution):
    checks ONLY actually conducted activities (`activeCaensInQuarter`), so dormant secondary CAENs listed
    in the constitutive act (`secondaryCaens`) do NOT defeat the `(1^3)` ancillary retail exemption! -/
def evalPara1s3Exemption (prof : IcasQuarterProfile)
    (mixedPolicy : Option Para1s3MixedPolicy := none) : Verdict Bool :=
  let structuralEligible :=
    !isIcasQualifyingCaen prof.principalCaen &&
    prof.activeCaensInQuarter.any isIcasAncillaryCaen &&
    !(prof.activeCaensInQuarter.any (fun c => isIcasQualifyingCaen c && !isIcasAncillaryCaen c))
  if !structuralEligible then .value false
  else match prof.para1_sup3_Sales with
    | .noListedAncillaryRevenue => .value false
    | .onlyListedAncillaryRevenue => .value true
    | .mixedListedAndMotorFuelRevenue =>
        match mixedPolicy with
        | some .literalAnyListedExempt => .value true
        | some .strictOnlyListedExempt => .value false
        | none => .blocked (.disputed 460213)

/-- Statutory ICAS liability regime (`Art. 46^2(1)`, `(1^1)`, and `OG nr. 3/2025 Art. IV` `Art. 18^3`). -/
inductive IcasRegime where
  | general
  | foreignWithoutPermanentEstablishment
  | priorArt18s3Og3
deriving DecidableEq, Repr

/-- Exact `Art. 46^2(1)-(1^5), (9), (10)` & `OG 3/2025 Art. IV` liability verdict (D2 & D5 resolution):
    - Returns `some .priorArt18s3Og3` on the `yes` branch of `OG 3/2025 Art. IV` (preserving `Art. 18^3` through FY end).
    - Returns `none` on the `no` branch: a fiscal year that began in 2024 owes no `Art. 46^2` tax (`OG 3/2025 Art. III(2)`).
    - When `activeCaensInQuarter` has no qualifying CAEN: blocks `.missing [.transitionalAct 460215]` if
      `priorQuarterActivity = none`, remains liable in the ceasing quarter ONLY if
      `some .conductedQualifyingActivityInPriorQuarter` (`Art. 46^2(1^5)`), and returns exempt (`none`)
      if `some .ceasedQualifyingActivityInPriorOrEarlierQuarter` or `some .neverHadQualifyingActivity`! -/
def evalIcasLiability (st : IcasEntityStatus) (prof : IcasQuarterProfile) (fiscalYear : FiscalYear)
    (mixedPolicy : Option Para1s3MixedPolicy := none) : Verdict (Option IcasRegime) :=
  Core.Verdict.bind (icasTemporalApplicability fiscalYear) fun temporal =>
    match temporal with
    | .art18s3ThroughFiscalYearEndOg3 => .value (some .priorArt18s3Og3)
    | .neitherThroughFiscalYearEndOg3 => .value none
    | .art46s2 =>
        if prof.anreStatus == .exclusivelyRegulated then .value none -- Art. 46^2(9)
        else match st with
          | .roLegalPerson true => .value none -- Art. 15 exempt entity excluded by Art. 46^2(1)
          | .foreignWithPermanentEstablishment none => .blocked (.missing [.transitionalAct 460201])
          | .foreignWithoutPermanentEstablishment _ none => .blocked (.missing [.transitionalAct 460201])
          | .foreignWithPermanentEstablishment (some false) => .value none
          | .foreignWithoutPermanentEstablishment _ (some false) => .value none
          | _ =>
              if !prof.activeCaensInQuarter.any isIcasQualifyingCaen then
                match prof.priorQuarterActivity with
                | none => .blocked (.missing [.transitionalAct 460215]) -- Art. 46^2(1^5)
                | some .neverHadQualifyingActivity => .value none
                | some .ceasedQualifyingActivityInPriorOrEarlierQuarter => .value none
                | some .conductedQualifyingActivityInPriorQuarter =>
                    match prof.ceasedDuringPriorQuarter with
                    | none => .blocked (.missing [.transitionalAct 460215]) -- Art. 46^2(1^5): establish whether activity ceased during prior quarter
                    | some true => .value none -- ceased during prior quarter (e.g. mid-Q2 on 15 May) -> Q3 is NOT due!
                    | some false =>
                        match st with
                        | .foreignWithoutPermanentEstablishment _ (some true) => .value (some .foreignWithoutPermanentEstablishment)
                        | _ => .value (some .general)
              else match evalPara1s3Exemption prof mixedPolicy with
                | .blocked b => .blocked b
                | .ask _ _ _ => .blocked (.disputed 460213)
                | .value true => .value none -- Art. 46^2(1^3)
                | .value false =>
                    match st with
                    | .foreignWithoutPermanentEstablishment _ (some true) => .value (some .foreignWithoutPermanentEstablishment)
                    | _ => .value (some .general)

/-- Exact 7 statutory `Vs` exclusion categories under `Art. 46^2(2) (i)-(vii)`. -/
inductive IcasVsKind where
  | nonTaxableArt23_24       -- (i)
  | productInventoryCostRev  -- (ii)
  | wipServicesCostRev       -- (iii)
  | selfConstructedAssetRev  -- (iv)
  | subsidyRev               -- (v)
  | insuranceIndemnityRev    -- (vi)
  | exciseOffsetRev          -- (vii)
deriving DecidableEq, Repr

/-- Itemised `VT` revenue line (`energyRegulated = true` automatically carved out under `Art. 46^2(8)`). -/
structure IcasVtLine where
  amountBani : Bani
  energyRegulated : Bool
deriving DecidableEq, Repr

/-- Itemised `Vs` revenue-exclusion line (`Art. 46^2(2) (i)-(vii)` & `(8)`). -/
structure IcasVsLine where
  kind : IcasVsKind
  amountBani : Bani
  energyRegulated : Bool
deriving DecidableEq, Repr

/-- Itemised `I`/`A` asset record (`Art. 46^2(2), (7), (8)` — Div 5 resolution). -/
structure IcasAssetRecord where
  recordedOrAcquiredDay : Day
  eligibleByOmfOrder : Bool
  energyRegulated : Bool
  underConstructionBani : Bani
  depreciationBani : Bani
  includedInIndicatorI : Bool
deriving DecidableEq, Repr

/-- Non-resident without PE supply record (`Art. 46^2(1^1)` & `(8)` — Div 5 & D3 resolution):
    explicitly flags `isAnreRegulated` so licensed electricity/gas distribution/supply/transport is carved out of `VT`. -/
structure ForeignSupplyRecord where
  caen : Nat
  documentedValueBani : Bani
  onRomanianTerritory : Bool
  removesGoodsFromRomania : Bool
  isAnreRegulated : Bool
deriving DecidableEq, Repr

/-- Exact `Art. 46^2(1^1)` & `(8)` `VT` computation for non-residents without PE: sums documented values of
    non-ANRE listed-CAEN supplies on Romanian territory or removing goods from Romania. -/
def foreignNonPermanentEstablishmentVtBani (supplies : List ForeignSupplyRecord) : Bani :=
  (supplies.filter fun s =>
    isIcasQualifyingCaen s.caen &&
    (s.onRomanianTerritory || s.removesGoodsFromRomania) &&
    !s.isAnreRegulated).foldr
      (fun s acc => s.documentedValueBani + acc) 0

/-- Statutory `I`/`A` commencement cutoff day (`Art. 46^2(2)`): assets count "începând cu data de 1 ianuarie 2025/prima zi
    a anului fiscal modificat care începe în anul 2025".
    - Calendar FY -> `2025-01-01`
    - Modified FY starting in `2025` -> `fiscalYear.startDay`
    - Later modified FY -> explicitly supplied `modFy2025StartDay` (blocking if omitted!), which must be a day of 2025:
      the opening day of a later year is refused as `.conflict 4602 460202`. -/
def icasIaCutoffDay (fiscalYear : FiscalYear) (modFiscalYear2025StartDay : Option Day := none) : Verdict Day :=
  if !fiscalYear.isModified then .value (ymd 2025 1 1)
  else if fiscalYear.startYear == 2025 then .value fiscalYear.startDay -- statutory-date: Legea nr. 290/2024 Art. I pct. 5 (Art. 46^2(2))
  else match modFiscalYear2025StartDay with
    | some d =>
        if ymd 2025 1 1 ≤ d && d ≤ ymd 2025 12 31 then .value d -- statutory-date: Legea nr. 290/2024 Art. I pct. 5 (Art. 46^2(2))
        else .blocked (.conflict 4602 460202)
    | none => .blocked (.missing [.transitionalAct 460202])

/-- Sum non-ANRE `VT` lines (`Art. 46^2(8)`). -/
def sumVtLines (ls : List IcasVtLine) : Bani :=
  (ls.filter fun l => !l.energyRegulated).foldr (fun l acc => l.amountBani + acc) 0

/-- Sum non-ANRE `Vs` lines (`Art. 46^2(2), (8)`). -/
def sumVsLines (ls : List IcasVsLine) : Bani :=
  (ls.filter fun l => !l.energyRegulated).foldr (fun l acc => l.amountBani + acc) 0

/-- Whether an asset record falls inside `[cutoffDay, periodEndDay]`, is OMF-eligible (`Art. 46^2(7)`),
    and is not ANRE-regulated (`Art. 46^2(8)`) (D4 resolution: enforces BOTH lower cutoff and upper period end!). -/
def assetCountsForIA (cutoffDay periodEndDay : Day) (a : IcasAssetRecord) : Bool :=
  decide (cutoffDay ≤ a.recordedOrAcquiredDay ∧ a.recordedOrAcquiredDay ≤ periodEndDay) &&
  a.eligibleByOmfOrder && !a.energyRegulated

/-- Exact indicator `I` from itemised assets (`Art. 46^2(2), (7), (8)` — D4 resolution):
    ONLY counts assets flagged `includedInIndicatorI = true` (strictly mutually exclusive with indicator `A`!). -/
def computeIndicatorI (cutoffDay periodEndDay : Day) (assets : List IcasAssetRecord) : Bani :=
  (assets.filter fun a => assetCountsForIA cutoffDay periodEndDay a && a.includedInIndicatorI).foldr
    (fun a acc => a.underConstructionBani + acc) 0

/-- Exact indicator `A` from itemised assets (`Art. 46^2(2), (7), (8)` — D4 resolution):
    strictly excludes depreciation of assets already included in indicator `I` (`!a.includedInIndicatorI`)! -/
def computeIndicatorA (cutoffDay periodEndDay : Day) (assets : List IcasAssetRecord) : Bani :=
  (assets.filter fun a => assetCountsForIA cutoffDay periodEndDay a && !a.includedInIndicatorI).foldr
    (fun a acc => a.depreciationBani + acc) 0

/-- Aggregated 7-component `Vs` structure (`Art. 46^2(2) (i)-(vii)`). -/
structure IcasVsComponents where
  nonTaxableArt23_24 : Bani
  productInventoryCostRev : Bani
  wipServicesCostRev : Bani
  selfConstructedAssetRev : Bani
  subsidyRev : Bani
  insuranceIndemnityRev : Bani
  exciseOffsetRev : Bani
deriving DecidableEq, Repr

def icasVsTotal (vs : IcasVsComponents) : Bani :=
  vs.nonTaxableArt23_24 + vs.productInventoryCostRev + vs.wipServicesCostRev +
  vs.selfConstructedAssetRev + vs.subsidyRev + vs.insuranceIndemnityRev + vs.exciseOffsetRev

/-- Pre-aggregated cumulative `VT`, `Vs`, `I`, `A` indicators (`Art. 46^2(2)`). -/
structure IcasIndicators where
  vtBani : Bani
  vs : IcasVsComponents
  iAssetsInProgressBani : Bani
  aDepreciationPost2025Bani : Bani
deriving DecidableEq, Repr

def zeroIcasVs : IcasVsComponents :=
  { nonTaxableArt23_24 := 0, productInventoryCostRev := 0, wipServicesCostRev := 0,
    selfConstructedAssetRev := 0, subsidyRev := 0, insuranceIndemnityRev := 0, exciseOffsetRev := 0 }

def zeroIcasIndicators : IcasIndicators :=
  { vtBani := 0, vs := zeroIcasVs, iAssetsInProgressBani := 0, aDepreciationPost2025Bani := 0 }

/-- Subtract ANRE-regulated electricity/gas distribution, supply & transport elements (`Art. 46^2(8)`). -/
def applyAnreCarveOut (total anreElements : IcasIndicators) : IcasIndicators :=
  { vtBani := total.vtBani - anreElements.vtBani
    vs := {
      nonTaxableArt23_24 := total.vs.nonTaxableArt23_24 - anreElements.vs.nonTaxableArt23_24
      productInventoryCostRev := total.vs.productInventoryCostRev - anreElements.vs.productInventoryCostRev
      wipServicesCostRev := total.vs.wipServicesCostRev - anreElements.vs.wipServicesCostRev
      selfConstructedAssetRev := total.vs.selfConstructedAssetRev - anreElements.vs.selfConstructedAssetRev
      subsidyRev := total.vs.subsidyRev - anreElements.vs.subsidyRev
      insuranceIndemnityRev := total.vs.insuranceIndemnityRev - anreElements.vs.insuranceIndemnityRev
      exciseOffsetRev := total.vs.exciseOffsetRev - anreElements.vs.exciseOffsetRev
    }
    iAssetsInProgressBani := total.iAssetsInProgressBani - anreElements.iAssetsInProgressBani
    aDepreciationPost2025Bani := total.aDepreciationPost2025Bani - anreElements.aDepreciationPost2025Bani }

/-- Raw signed `VT - Vs - I - A` expression (`Art. 46^2(2)`). -/
def icasRawBaseBani (ind : IcasIndicators) : Bani :=
  ind.vtBani - icasVsTotal ind.vs - ind.iAssetsInProgressBani - ind.aDepreciationPost2025Bani

/-- Compute ICAS from a raw signed base under the selected `NegativeBasePolicy` (Div 2 resolution). -/
def icasFromRawBase (rawBase : Bani) (negPolicy : NegativeBasePolicy := .floorAtZero) : Verdict Rat :=
  if rawBase < 0 then
    match negPolicy with
    | .floorAtZero => .value 0
    | .flagStatutoryGap => .blocked (.disputed 460202)
  else
    .value (icasRate.toRat * ((rawBase : Int) : Rat))

/-- Exact cumulative ICAS (`0.5% * max(0, VT - Vs - I - A)`) in `Rat` bani (`Art. 46^2(2)`). -/
def evalIcasCumulativeTaxExactBani (ind : IcasIndicators) : Rat :=
  icasRate.toRat * RatUtil.clampNonneg ((icasRawBaseBani ind : Int) : Rat)

/-- Quarterly ICAS payable (`Art. 46^2(4)`): cumulative YTD minus prior cumulative owed. -/
def icasQuarterlyDue (cumCurrentExactBani cumPriorExactBani : Rat) : Rat :=
  cumCurrentExactBani - cumPriorExactBani

/-- End-to-end ICAS evaluator on pre-aggregated indicators (`Art. 46^2(1)-(2), (8)-(10)` & `OG 3/2025 Art. IV`).
    - Div 4 fix: if `prof.anreStatus == .mixedRegulated` and `anreCarveOut = none`, cleanly BLOCKS
      with `.blocked (.missing [.transitionalAct 460208])` instead of silently taxing ANRE revenues!
    - D5 fix: on the `OG 3/2025 Art. IV` `priorArt18s3Og3` branch, blocks with `.missing [.historicalText 1803 0]`
      (repealed historical `Art. 18^3` text unpinned), and the `no` branch owes `0`. -/
private def mapIcasLiabilityMissing (st : IcasEntityStatus) (prof : IcasQuarterProfile)
    (v : Verdict (Option IcasRegime)) : Verdict (Option IcasRegime) :=
  match v with
  | .blocked (.missing [.transitionalAct 460201]) =>
      match st with
      | .foreignWithPermanentEstablishment none =>
          .blocked (.missing [.inputFact "st_foreign_with_permanent_establishment_supplies_in_or_from_romania" []])
      | .foreignWithoutPermanentEstablishment _ none =>
          .blocked (.missing [.inputFact "st_foreign_without_permanent_establishment_supplies_in_or_from_romania" []])
      | _ => v
  | .blocked (.missing [.transitionalAct 460215]) =>
      let key :=
        if prof.priorQuarterActivity.isNone then "prof_prior_quarter_activity"
        else "prof_ceased_during_prior_quarter"
      .blocked (.missing [.inputFact key []])
  | other => other

def evalIcasCumulativeTax (st : IcasEntityStatus) (prof : IcasQuarterProfile) (fiscalYear : FiscalYear)
    (ind : IcasIndicators) (anreCarveOut : Option IcasIndicators := none)
    (mixedPolicy : Option Para1s3MixedPolicy := none)
    (negPolicy : NegativeBasePolicy := .floorAtZero) : Verdict Rat :=
  Core.Verdict.bind (mapIcasLiabilityMissing st prof (evalIcasLiability st prof fiscalYear mixedPolicy)) fun regOpt =>
    match regOpt with
    | none => .value 0
    | some .priorArt18s3Og3 => .blocked (.missing [.historicalText 1803 0])
    | some _ =>
        match prof.anreStatus with
        | .mixedRegulated =>
            match anreCarveOut with
            | none =>
                .blocked (.missing [
                  .inputFact "anre_carve_out_vt_lei" [],
                  .inputFact "anre_carve_out_vs_non_taxable_art23_24_lei" [],
                  .inputFact "anre_carve_out_vs_product_inventory_cost_rev_lei" [],
                  .inputFact "anre_carve_out_vs_wip_services_cost_rev_lei" [],
                  .inputFact "anre_carve_out_vs_self_constructed_asset_rev_lei" [],
                  .inputFact "anre_carve_out_vs_subsidy_rev_lei" [],
                  .inputFact "anre_carve_out_vs_insurance_indemnity_rev_lei" [],
                  .inputFact "anre_carve_out_vs_excise_offset_rev_lei" [],
                  .inputFact "anre_carve_out_i_assets_in_progress_lei" [],
                  .inputFact "anre_carve_out_a_depreciation_post2025_lei" []
                ])
            | some carve => icasFromRawBase (icasRawBaseBani (applyAnreCarveOut ind carve)) negPolicy
        | _ => icasFromRawBase (icasRawBaseBani ind) negPolicy

/-- End-to-end itemised ICAS evaluator enforcing `Art. 46^2(1^1), (2), (7), (8)` in-engine (Div 5, B4, D3–D5):
    - A quarter that ends before `icasFirstCoveredDay` is before coverage, whatever the other facts say.
    - Requires `foreignSupplies = some _` for `.foreignWithoutPermanentEstablishment` (blocks `.missing [.inputFact "foreign_supplies" []]` on `none`, B4!).
    - Excludes ANRE-regulated foreign supplies (`!s.isAnreRegulated`, D3) and line-level `energyRegulated` items.
    - Filters assets by `[cutoff, quarterEnd]`, `eligibleByOmfOrder`, and mutually exclusive `includedInIndicatorI` (D4).
    - On `OG 3/2025 Art. IV` straddling FY: `yes` blocks `.missing [.historicalText 1803 0]`; `no` owes `0` (D5). -/
def evalIcasFromItems (st : IcasEntityStatus) (prof : IcasQuarterProfile) (fiscalYear : FiscalYear) (q : Quarter)
    (vtLines : List IcasVtLine) (vsLines : List IcasVsLine) (assets : List IcasAssetRecord)
    (foreignSupplies : Option (List ForeignSupplyRecord) := none)
    (modFiscalYear2025StartDay : Option Day := none)
    (mixedPolicy : Option Para1s3MixedPolicy := none)
    (negPolicy : NegativeBasePolicy := .floorAtZero) : Verdict Rat :=
  let periodEndDay := (fiscalYearQuarterBounds fiscalYear q).2
  if periodEndDay < icasFirstCoveredDay then .blocked (.beforeCoverage icasFirstCoveredDay) else
  Core.Verdict.bind (mapIcasLiabilityMissing st prof (evalIcasLiability st prof fiscalYear mixedPolicy)) fun regOpt =>
    match regOpt with
    | none => .value 0
    | some .priorArt18s3Og3 => .blocked (.missing [.historicalText 1803 0])
    | some regime =>
        match icasIaCutoffDay fiscalYear modFiscalYear2025StartDay with
          | .blocked (.missing [.transitionalAct 460202]) =>
              .blocked (.missing [.inputFact "mod_fiscal_year2025_start_date" []])
          | .blocked b => .blocked b
          | .ask _ _ _ => .blocked (.outOfScope 4602)
          | .value cutoff =>
              match regime with
              | .foreignWithoutPermanentEstablishment =>
                  match foreignSupplies with
                  | none => .blocked (.missing [.inputFact "foreign_supplies" []])
                  | some supplies =>
                      let vt := foreignNonPermanentEstablishmentVtBani supplies
                      let vs := sumVsLines vsLines
                      let iVal := computeIndicatorI cutoff periodEndDay assets
                      let aVal := computeIndicatorA cutoff periodEndDay assets
                      icasFromRawBase (vt - vs - iVal - aVal) negPolicy
              | .general =>
                  let vt := sumVtLines vtLines
                  let vs := sumVsLines vsLines
                  let iVal := computeIndicatorI cutoff periodEndDay assets
                  let aVal := computeIndicatorA cutoff periodEndDay assets
                  icasFromRawBase (vt - vs - iVal - aVal) negPolicy
              | .priorArt18s3Og3 => .blocked (.missing [.historicalText 1803 0])

/-- Verified calendar-year annual CIT filing deadline (B3 resolution):
    - FY 2025: `2026-06-25` (`OUG nr. 153/2020 Art. I(13)`)
    - FY 2026+: `June 25` of `year + 1` (verbatim `Art. 42(1)` & `Art. 45(21^4)` in `fiscal_code_official.json`!). -/
def calendarAnnualCitReturnDay (year : Nat) : Day :=
  if 2025 ≤ year then ymd ((year + 1 : Nat) : Int) 6 25 -- statutory-date: OUG nr. 153/2020 Art. I(13), OUG nr. 8/2026 Art. 6 pct. 12 (Art. 42(1))
  else ymd ((year + 1 : Nat) : Int) 3 25

/-- The last day on which the annual profit tax return can be in time: `calendarAnnualCitReturnDay` for a calendar year and
    the 25th of the sixth month after the closing of a modified year (`Art. 42(2)`). A modified year that returns to the
    calendar year ends earlier, on 25 March, which `evalArt46s2DeadlinesAndFiling` tells apart. -/
def lastAnnualCitReturnDay (fiscalYear : FiscalYear) : Day :=
  if !fiscalYear.isModified then calendarAnnualCitReturnDay fiscalYear.startYear
  else
    let (y, m, _) := Core.dayToYmd (fiscalYear.endDayExcl - 1)
    let (dueYear, dueMonth) := addMonthsYM y m 6
    ymd dueYear dueMonth 25

/-- Nominal ICAS quarterly filing & payment deadline (`Art. 46^2(3)` & `(3^1)`, Div 7 & B3 resolution):
    - Q1–Q3: 25th of the calendar month following the actual quarter end of `fiscalYear`
      (e.g., calendar FY -> `Apr 25`, `Jul 25`, `Oct 25`; modified `Jul 2026–Jun 2027` -> `Oct 25 2026`, `Jan 25 2027`, `Apr 25 2027`!).
    - Q4 non-resident without PE (`(3^1)`): 25th of the calendar month following Q4 end (`Jan 25` for calendar FY; `Jul 25` for `Jul–Jun`).
    - Q4 general (`(3) lit. b)`): uses explicit `annualCitReturnDay` if supplied, but no later day than
      `lastAnnualCitReturnDay`, because a late return does not move the deadline; for calendar FY uses
      verbatim `Art. 42(1)` `calendarAnnualCitReturnDay fy.startYear` (`2027-06-25` for FY 2026!);
      for modified FY blocks with `.missing [.transitionalAct 4202]` when `annualCitReturnDay = none`. -/
def icasNominalDeadlineVerdict (regime : IcasRegime) (fiscalYear : FiscalYear) (q : Quarter)
    (annualCitReturnDay : Option Day := none) : Verdict Day :=
  if (fiscalYearQuarterBounds fiscalYear q).2 < icasFirstCoveredDay then .blocked (.beforeCoverage icasFirstCoveredDay) else
  match regime with
  | .priorArt18s3Og3 => .blocked (.missing [.historicalText 1803 0])
  | .foreignWithoutPermanentEstablishment =>
      .value (nextMonth25 (fiscalYearQuarterBounds fiscalYear q).2)
  | .general =>
      match q with
      | .q1 | .q2 | .q3 => .value (nextMonth25 (fiscalYearQuarterBounds fiscalYear q).2)
      | .q4 =>
          match annualCitReturnDay with
          | some d =>
              let lastDay := lastAnnualCitReturnDay fiscalYear
              let isInTime := match centralBudgetEffectiveDeadline lastDay with
                | .value lastEffectiveDay => decide (d < lastDay ∧ d ≤ lastEffectiveDay)
                | _ => decide (d < lastDay)
              .value (if isInTime then d else lastDay)
          | none =>
              if !fiscalYear.isModified then .value (calendarAnnualCitReturnDay fiscalYear.startYear)
              else .blocked (.missing [.transitionalAct 4202])

/-- Effective ICAS deadline rolled via `centralBudgetEffectiveDeadline`
    (`CPF Art. 155(2)` Dec 25 -> Dec 21 pullback + `CpfBridge.evalNextWorkingDayVerdict`). -/
def icasEffectiveDeadline (regime : IcasRegime) (fiscalYear : FiscalYear) (q : Quarter)
    (annualCitReturnDay : Option Day := none)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  if (fiscalYearQuarterBounds fiscalYear q).2 < icasFirstCoveredDay then .blocked (.beforeCoverage icasFirstCoveredDay) else
  match icasNominalDeadlineVerdict regime fiscalYear q annualCitReturnDay with
  | .value d => centralBudgetEffectiveDeadline d holidays
  | .blocked b => .blocked b
  | .ask _ _ _ => .blocked (.outOfScope 4602)

/-! ### 4.1 Asset Retention & Clawback (`Art. 46^2(11)` & `Art. 45(21^1)` — Div 10 Resolution) -/

/-- Granular asset disposal reason (`Art. 46^2(11) lit. a)-d)` & `Art. 45(21^1) lit. a)-d)`):
    explicitly separates theft requiring judicial proof (`lit. c)` second sentence) from destruction/loss/replacement! -/
inductive AssetDisposalReason where
  | voluntaryDisposal
  | reorganization                                 -- lit. a)
  | liquidationOrBankruptcy                        -- lit. b)
  | destroyedLostOrDefectiveReplaced (demonstrated : Bool) -- lit. c) first sentence
  | stolen (judicialEvidence : Bool)               -- lit. c) second sentence (judicial organs)
  | legalObligation                                -- lit. d)
deriving DecidableEq, Repr

def AssetDisposalReason.isSafeHarbor : AssetDisposalReason → Bool
  | .voluntaryDisposal => false
  | .reorganization => true
  | .liquidationOrBankruptcy => true
  | .destroyedLostOrDefectiveReplaced demonstrated => demonstrated
  | .stolen judicialEvidence => judicialEvidence
  | .legalObligation => true

/-- Minimum statutory retention period in months (`min(usefulLifeMonths / 2, 60)`). -/
def evalIcasMinRetentionMonths (usefulLifeMonths : Nat) : Rat :=
  RatUtil.minRat ((usefulLifeMonths : Rat) / 2) 60

/-- Whether the holding obligation (`min(usefulLife/2, 5 years)`) was breached. -/
def icasHoldingBreached (usefulLifeMonths heldMonths : Nat) (reason : AssetDisposalReason) : Bool :=
  !reason.isSafeHarbor && decide (2 * heldMonths < min usefulLifeMonths 120)

/-- Statutory consequence of an early-disposal breach (`Art. 46^2(11)` vs `Art. 45(21^1)` — Div 10 resolution). -/
structure RetentionBreachConsequence where
  recomputeTax : Bool
  accessoriesAlways : Bool
  rectifyingReturnAlways : Bool
deriving DecidableEq, Repr

/-- `Art. 46^2(11)`: accessories unconditional, rectificative return `"dupa caz"`. -/
def art46s2Para11Consequence : RetentionBreachConsequence :=
  { recomputeTax := true, accessoriesAlways := true, rectifyingReturnAlways := false }

/-- `Art. 45(21^1)` (post-sunset survival): accessories `"dupa caz"`, rectificative return unconditional. -/
def art45Para21s1Consequence : RetentionBreachConsequence :=
  { recomputeTax := true, accessoriesAlways := false, rectifyingReturnAlways := true }

/-- Exact ICAS early-disposal clawback principal (`Art. 46^2(11)` & `Art. 45(21^1)` — D6 resolution):
    recomputes the original quarter's ICAS with vs without the disallowed deduction
    (`icasFromRawBase (originalRawBase + deducted) - icasFromRawBase originalRawBase`),
    so restoring a deduction that keeps the original base ≤ 0 yields `0` clawback under `.floorAtZero`! -/
def icasAssetRetentionClawback (usefulLifeMonths heldMonths : Nat)
    (originalRawBaseBani : Bani) (deductedBani : Nat)
    (reason : AssetDisposalReason)
    (negPolicy : NegativeBasePolicy := .floorAtZero) : Verdict Rat :=
  if !icasHoldingBreached usefulLifeMonths heldMonths reason then
    .value 0
  else
    match icasFromRawBase originalRawBaseBani negPolicy,
          icasFromRawBase (originalRawBaseBani + (deductedBani : Int)) negPolicy with
    | .value origTax, .value recompTax => .value (recompTax - origTax)
    | .blocked b, _ => .blocked b
    | _, .blocked b => .blocked b
    | _, _ => .blocked (.disputed 460202)

/-- Combined early-disposal recalculation & statutory consequence record (`Art. 46^2(11)` vs surviving `Art. 45(21^1)`). -/
structure RetentionClawbackResult where
  breached : Bool
  clawbackExactBani : Rat
  consequence : Option RetentionBreachConsequence
deriving DecidableEq, Repr

/-- Evaluates early-disposal recalculation and attaches the exact verbatim consequence
    (`art46s2Para11Consequence` in-force vs `art45Para21s1Consequence` post-sunset survival). -/
def evalRetentionClawback (postSunsetArt45_21_sup1 : Bool) (usefulLifeMonths heldMonths : Nat)
    (originalRawBaseBani : Bani) (deductedBani : Nat)
    (reason : AssetDisposalReason)
    (negPolicy : NegativeBasePolicy := .floorAtZero) : Verdict RetentionClawbackResult :=
  let breached := icasHoldingBreached usefulLifeMonths heldMonths reason
  if !breached then
    .value { breached := false, clawbackExactBani := 0, consequence := none }
  else
    Core.Verdict.bind (icasAssetRetentionClawback usefulLifeMonths heldMonths originalRawBaseBani deductedBani reason negPolicy)
      fun claw =>
        .value {
          breached := true,
          clawbackExactBani := claw,
          consequence := some (if postSunsetArt45_21_sup1 then art45Para21s1Consequence else art46s2Para11Consequence) }

/-! ### 4.2 Non-Residents Without PE: DTT, Representative, `1,000,000 EUR` Guarantee & Sanctions (`Art. 46^2(12)-(22)`) -/

/-- `Art. 46^2(12)`: ICAS is strictly outside Double Taxation Treaties (DTTs). -/
def icasCoveredByDoubleTaxTreaty : Bool := false

/-- `Art. 46^2(13)`: Non-EU non-residents without PE MUST appoint a fiscal representative (`some true`);
    EU non-residents without PE may comply directly (`some false`); others `none`. The duty binds "persoanele juridice
    străine prevăzute la alin. (1^1)", so a company without supplies in or from Romania is not among them, and a non-EU
    company is asked about them. An EU company has no duty either way. -/
def evalIcasRequiresFiscalRepresentative : IcasEntityStatus → Verdict (Option Bool)
  | .foreignWithoutPermanentEstablishment _ (some false) => .value none
  | .foreignWithoutPermanentEstablishment false none =>
      .blocked (.missing [.inputFact "a_foreign_without_permanent_establishment_supplies_in_or_from_romania" []])
  | .foreignWithoutPermanentEstablishment eu _ => .value (some (!eu))
  | _ => .value none

/-- `Art. 46^2(14)-(15)` representative record (Div 12 resolution: joint & several liability is a DERIVED
    statutory consequence, never an input flag!). -/
structure IcasFiscalRepresentative where
  isRoLegalPerson : Bool
  hasRoFiscalDomicile : Bool
  acceptedByAnaf : Bool
deriving DecidableEq, Repr

def IcasFiscalRepresentative.eligible (rep : IcasFiscalRepresentative) : Bool :=
  rep.isRoLegalPerson && rep.hasRoFiscalDomicile

/-- Statutory consequence under `Art. 46^2(14)-(15)`: bound & jointly and severally liable once eligible and accepted. -/
def IcasFiscalRepresentative.isBoundAndJointlyLiable (rep : IcasFiscalRepresentative) : Bool :=
  rep.eligible && rep.acceptedByAnaf

/-- `Art. 46^2(16)`: Acceptable forms of guarantee. -/
inductive GuaranteeForm where
  | bankGuaranteeLetter  -- Art. 211 lit. b) Legea 207/2015 (Art. 46^2(17))
  | treasuryDeposit
deriving DecidableEq, Repr

/-- `Art. 46^2(16)`: Statutory `1,000,000 EUR` guarantee quantum. -/
def evalIcasGuaranteeEur : Nat := 1000000

/-- Exact RON equivalent (in bani) of `1,000,000 EUR` at the BNR rate on constitution day (`Art. 46^2(16)`).
    Blocks cleanly with `.missing [.bnrFixingCloseFiscalYear]` when the BNR fixing is missing (Div 12 resolution). -/
def evalIcasGuaranteeBaniVerdict (bnrOnConstitutionDay : Option BnrRate) : Verdict Nat :=
  match bnrOnConstitutionDay with
  | none => .blocked (.missing [.bnrFixingCloseFiscalYear])
  | some rate => .value (10000 * rate.ron4)

/-- `Art. 46^2(18)`: Guarantee constitution deadline (15 free days from registration under
    `CPF Art. 75` + `CPC Art. 181(1) pct. 2`, rolled to next working day). A registration after the last day on which
    a fiscal year under `Art. 46^2` can end (`Art. 46^2(10)`, 31 December 2029) brings no guarantee. -/
def evalIcasGuaranteeConstitutionDeadline (registrationDay : Day)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  if Art46s2.art46s2LastModifiedCloseDay < registrationDay then .blocked (.outOfScope 4602)
  else freeDaysDeadline registrationDay 15 holidays

/-- `Art. 46^2(19)`: Last timely payment day before guarantee execution (30 free days from
    `statutoryDueDay` under `CPF Art. 75` + `CPC Art. 181(1) pct. 2`, rolled to next working day). -/
def icasGuaranteeExecutionGraceLastDay (statutoryDueDay : Day)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  freeDaysDeadline statutoryDueDay 30 holidays

/-- `Art. 46^2(19)`: Whether ANAF executes the guarantee as of evaluation day `evalDay` (D7 + CPC Art. 181):
    computes the 30-free-day working-day-rolled `graceLastDay` (`icasGuaranteeExecutionGraceLastDay`) and
    returns `.value true` ONLY when `declaredUnpaidTaxBani > 0`, `graceLastDay < evalDay` on BOTH the
    unpaid and paid branches, AND no timely payment occurred on or before `graceLastDay`
    (`paidOn = none` or `graceLastDay < p`); blocks cleanly outside holiday calendar coverage. -/
def evalIcasGuaranteeExecuted (statutoryDueDay evalDay : Day) (declaredUnpaidTaxBani : Nat)
    (paidOn : Option Day) (holidays : List Day := roHolidaysFullSpan) : Verdict Bool :=
  Core.Verdict.bind (icasGuaranteeExecutionGraceLastDay statutoryDueDay holidays) fun graceLastDay =>
    .value (
      decide (0 < declaredUnpaidTaxBani) &&
      decide (graceLastDay < evalDay) &&
      match paidOn with
      | none => true
      | some p => decide (graceLastDay < p))

/-- `Art. 46^2(20)`: Guarantee replenishment deadline (15 free days from replenishment decision
    communication under `CPF Art. 75` + `CPC Art. 181(1) pct. 2`, rolled to next working day). -/
def evalIcasGuaranteeReplenishDeadline (decisionCommDay : Day)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  freeDaysDeadline decisionCommDay 15 holidays

/-- `Art. 46^2(21)-(22)`: Non-compliance sanction prohibiting customs/excise formalities & notifying customs. -/
structure GuaranteeSanction where
  customsAndExciseBlocked : Bool
  customsAuthorityNotified : Bool
deriving DecidableEq, Repr

def evalGuaranteeSanction (compliedWithParas16To20 : Bool) : GuaranteeSanction :=
  { customsAndExciseBlocked := !compliedWithParas16To20
    customsAuthorityNotified := !compliedWithParas16To20 }

/-!
## 5. Title II Bridge Rules (`Art. 45(21), (21^2), (22), (23)` & `Art. 25(4) lit. v)`)
-/

/-- `Art. 45(21)`: Exact IMCA mutual-exclusion predicate respecting `Art. 46^1` (`[2025-01-01, 2028-12-31]`)
    and `Art. 46^2` (`.startingFromUntilEnd 2025 2028 2029`) distinct sunsets (Div 8 & D1 resolution):
    - When `refDay = some d`: checks whether `d` falls in `fiscalYear` and inside the active statutory window
      (so for modified FY `Jul 2028–Jun 2029`, a bank IS IMCA-exempt on `2028-09-30` and NOT exempt on `2029-03-31`!).
    - When `refDay = none`: checks whole-FY applicability (`.untilEnd 2028 2028` vs `.startingFromUntilEnd 2025 2028 2029`).
    The predicate says only whether `Art. 46^1` or `Art. 46^2` applies. The minimum turnover tax itself ends earlier,
    by `Art. 18^1(17)`: 31 December 2026 or the last day of the modified FY that ends in 2027. -/
def isExemptFromImcaArt45_21 (bank : BankEntityKind) (oilGasLiableInFiscalYear : Bool) (fiscalYear : FiscalYear)
    (refDay : Option Day := none) : Bool :=
  match refDay with
  | some d =>
      let bankActive := bank.inScope && dayInFiscalYear fiscalYear d && dayInBankWindow d
      let icasActive :=
        oilGasLiableInFiscalYear && dayInFiscalYear fiscalYear d && decide (ymd 2025 1 1 ≤ d) &&
        icasApplicability.matches fiscalYear fiscalYear.startYear
      bankActive || icasActive
  | none =>
      let bankActive := bank.inScope && bankTaxApplicability.matches fiscalYear fiscalYear.startYear && decide (2025 ≤ fiscalYear.startYear) -- statutory-date: Legea nr. 227/2015 Art. 46^1(1)
      let icasActive := oilGasLiableInFiscalYear && icasApplicability.matches fiscalYear fiscalYear.startYear && decide (2025 ≤ fiscalYear.startYear) -- statutory-date: Legea nr. 290/2024 Art. I pct. 5 (Art. 46^2)
      bankActive || icasActive

/-- `Art. 45(21)` IMCA applicability filter: any taxpayer under `Art. 46^1` OR `Art. 46^2` is exempt from IMCA. -/
def isImcaApplicableWithTitleIIs1 (subjectTo46_sup1 subjectTo46_sup2 imcaOtherwiseApplicable : Bool) : Bool :=
  !(subjectTo46_sup1 || subjectTo46_sup2) && imcaOtherwiseApplicable

/-- `Art. 45(21^2)`: Deductible ATAD ceiling (`1,000,000 EUR`) under `Art. 40^2(4)` to which excess borrowing
    costs financing `I`/`A` assets are allocated in subsequent fiscal years. -/
def evalArt45Para21s2AtadCapEur : Nat := 1000000

/-- Remaining `Art. 40^2(4)` ceiling after allocating `I`/`A`-related excess borrowing costs (`Art. 45(21^2)`). -/
def evalArt40s2CeilingRemaining (ceilingAmount iaRelatedExcessCosts : Nat) : Nat :=
  ceilingAmount - iaRelatedExcessCosts

/-- `Art. 45(22)`: Individual member evaluation inside a corporate profit-tax fiscal group (never consolidated). -/
def evalFiscalGroupIndividual {α β : Type} (assess : α → β) (members : List α) : List β :=
  members.map assess

/-- `Art. 45(23)` statutory redirection: from FY 2025 / modified FY starting in 2025, `Art. 40^2` references
    to `Art. 18^3(2)` and `(9)` redirect to `Art. 46^2(2)` and `Art. 46^2(7)` respectively (NOT `(9) -> (9)`!). -/
def redirectArt18s3InArt40s2 (fiscalYear : FiscalYear) (refPara : Desig) : Option NodePath :=
  if fiscalYear.startYear < 2025 then none -- statutory-date: OUG nr. 138/2024 Art. VI pct. 2 (Art. 45(23))
  else if refPara == 200 then some { art := 4602, para := 200 }
  else if refPara == 900 then some { art := 4602, para := 700 }
  else none

/-!
## 6. Title X^1 — Special Tax on High-Value Immovable & Movable Goods (`Arts. 500^1–500^3`, `T12.tree`)

Adjudicated resolutions integrated:
- **Div 11**: a tax year before `titleXs1FirstCoveredYear` ALWAYS returns `.blocked titleXs1BeforeCoverage`,
  because the corpus holds no `Art. 500^2` wording before 1 January 2025. The rate of a covered year comes from
  the schedule `highValueGoodsTaxRate`: `0.3%` for 2025 and `0.9%` from 2026 (`Legea 239/2025 Art. XII pct. 51`).
- **Div 12**: A co-owner of a residential building (`0 < shareNum < shareDen`) owes its share of the tax on the
  building's excess over 2,500,000 lei (`Art. 500^2(a)`), and `shareNum = 0` -> `.value 0`.
- **Div 7**: Expose BOTH nominal deadlines (`May 30`, `Sep 30`, `Dec 31`) AND `CpfBridge` rolled effective deadlines!
-/

def evalBuildingLuxuryThresholdLei : Nat := 2500000
def buildingLuxuryThresholdBani : Nat := 250000000
def evalCarLuxuryThresholdLei : Nat := 375000
def carLuxuryThresholdBani : Nat := 37500000
def carLuxuryPeriodYears : Nat := 5

/-- First tax year whose `Art. 500^2` wording the corpus holds. The rules compare the year number with it,
    so a statement about every later year needs no calendar arithmetic. -/
def titleXs1FirstCoveredYear : Nat := 2025

/-- The answer for a tax year before `titleXs1FirstCoveredYear`. -/
def titleXs1BeforeCoverage : Blocker := .beforeCoverage (ymd titleXs1FirstCoveredYear 1 1)

/-- Title X^1 rate of a tax year (`Art. 500^2`), read from the schedule `highValueGoodsTaxRate` on 1 January
    of that year: `0.3%` for 2025 and `0.9%` from 2026 (`Legea nr. 239/2025 Art. XII pct. 51`). A tax year
    before the schedule starts is blocked with `beforeCoverage`. -/
def titleXs1RateForYear (taxYear : Nat) : Verdict Rate :=
  Parameters.Profit.highValueGoodsTaxRate.eval (ymd taxYear 1 1)

/-- The first covered tax year is the year the rate schedule starts. -/
theorem titleXs1_coverage_starts_with_the_rate_schedule :
    ymd titleXs1FirstCoveredYear 1 1 = Parameters.Profit.highValueGoodsTaxRate.earliest.first := by
  decide +kernel

/-- Taxpayer legal personality for Title X^1 (`Art. 500^1(1) lit. a)` vs `lit. b)`). -/
inductive TitleXs1TaxpayerKind where
  | individual
  | legalPerson
deriving DecidableEq, Repr

/-- Mandatory 5-element local tax authority notification (`Art. 500^1(1) lit. a) pct. 1-5` & `(2)`). -/
structure LocalBuildingNotification where
  hasIssuingAuthorityName : Bool
  hasTaxpayerIdentification : Bool
  hasNotificationSubject : Bool
  communicatedTaxableValueBani : Nat
  hasAuthorizedSignatureAndStamp : Bool
  communicatedDay : Day
  transmittedToAnaf : Bool
deriving DecidableEq, Repr

/-- Formal contents under Art. 500^1(1)(a). Delivery and reporting are separate questions. -/
def evalLocalBuildingNotice (hasIssuingAuthorityName hasTaxpayerIdentification hasNotificationSubject : Bool)
    (communicatedTaxableValueBani : Nat) (hasAuthorizedSignatureAndStamp : Bool) : Bool :=
  hasIssuingAuthorityName &&
  hasTaxpayerIdentification &&
  hasNotificationSubject &&
  decide (buildingLuxuryThresholdBani < communicatedTaxableValueBani) &&
  hasAuthorizedSignatureAndStamp

def LocalBuildingNotification.isFormallyValid (n : LocalBuildingNotification) : Bool :=
  evalLocalBuildingNotice n.hasIssuingAuthorityName n.hasTaxpayerIdentification n.hasNotificationSubject
    n.communicatedTaxableValueBani n.hasAuthorizedSignatureAndStamp

theorem formalNoticeIndependentOfDelivery (n : LocalBuildingNotification) :
    evalLocalBuildingNotice n.hasIssuingAuthorityName n.hasTaxpayerIdentification n.hasNotificationSubject
      n.communicatedTaxableValueBani n.hasAuthorizedSignatureAndStamp = n.isFormallyValid := rfl

/-- Blocker returned when a local tax authority notification omits one or more mandatory formal elements
    under `Art. 500^1(1) lit. a) pct. 1–5` (issuing authority name, taxpayer identification, notification subject,
    above-threshold communicated taxable value, or authorized signature and stamp) (`G15` closure). -/
def blockerInvalidLocalTaxNotification : Blocker := .disputed 50001

/-- Residential building record (`Art. 500^1(1) lit. a)` & `Art. 500^2(a)` — D8 & G15 resolutions).
    Separates raw `taxableValueArt457Bani` (scope trigger under `Art. 500^1(1)(a)`) from
    `communicatedTaxableValueBani` (mandatory base communicated by local authority under `Art. 500^2(a)`!),
    and records `localNotificationInvalid` when a formally defective notice was attached via `withNotification`. -/
structure HighValueBuilding where
  ownerKind : TitleXs1TaxpayerKind
  locatedInRomania : Bool
  isResidentialArt453f : Bool
  ownedOnDec31PriorYear : Bool
  taxableValueArt457Bani : Nat
  communicatedTaxableValueBani : Option Nat := none
  shareNum : Nat
  shareDen : Nat
  shareDen_pos : 0 < shareDen
  share_le_one : shareNum ≤ shareDen
  localNotificationInvalid : Bool
deriving DecidableEq, Repr

/-- Attach a local tax authority notification's communicated taxable value to a building record (`Art. 500^1(1)(a)`
    items 1–5 & `Art. 500^2(a)`, `G15` closure):
    - If `n.isFormallyValid = true`: records `communicatedTaxableValueBani := some n.communicatedTaxableValueBani`
      and clears `localNotificationInvalid`.
    - If `n.isFormallyValid = false` (missing issuer name, taxpayer identity, subject, above-threshold value,
      or authorized signature and stamp): does NOT trust its value (`communicatedTaxableValueBani := none`)
      and flags `localNotificationInvalid := true` so evaluators block with `blockerInvalidLocalTaxNotification`! -/
def HighValueBuilding.withNotification (b : HighValueBuilding) (n : LocalBuildingNotification) : HighValueBuilding :=
  if n.isFormallyValid then
    { b with communicatedTaxableValueBani := some n.communicatedTaxableValueBani, localNotificationInvalid := false }
  else
    { b with communicatedTaxableValueBani := none, localNotificationInvalid := true }

/-- Helper constructor for a sole-owned (`1/1`) residential building. -/
def evalSoleOwnedBuilding (ownerKind : TitleXs1TaxpayerKind) (locatedInRomania isResidentialArt453f
    ownedOnDec31PriorYear : Bool) (taxableValueArt457Bani : Nat)
    (communicatedTaxableValueBani : Option Nat := none) : HighValueBuilding :=
  { ownerKind := ownerKind
    locatedInRomania := locatedInRomania
    isResidentialArt453f := isResidentialArt453f
    ownedOnDec31PriorYear := ownedOnDec31PriorYear
    taxableValueArt457Bani := taxableValueArt457Bani
    communicatedTaxableValueBani := communicatedTaxableValueBani
    shareNum := 1
    shareDen := 1
    shareDen_pos := by omega
    share_le_one := by omega
    localNotificationInvalid := false }

def HighValueBuilding.shareRat (b : HighValueBuilding) : Rat :=
  (b.shareNum : Rat) / (b.shareDen : Rat)

def buildingExcessExactBani (taxableValueBani : Nat) : Rat :=
  RatUtil.clampNonneg ((taxableValueBani : Rat) - (buildingLuxuryThresholdBani : Rat))

/-- Exact Gold evaluator for residential building special tax (`Arts. 500^1(1)(a), 500^2(a), 500^3(1)` — D8):
    - `taxYear < titleXs1FirstCoveredYear`: `.blocked titleXs1BeforeCoverage`, before any other fact.
    - Definite non-taxpayer (legal person, non-residential, foreign, not owned Dec 31, `shareNum = 0`,
      or Art. 457 `V ≤ 2,500,000 lei`): `.value 0` (even without notice!).
    - In-scope building with `communicatedTaxableValueBani = none`: cleanly BLOCKS with
      `.blocked (.missing [.transitionalAct 50002])` (per verbatim `Art. 500^2(a)` communicated value!).
    - In-scope building with `some commVal`: computes `rate * max(0, commVal - 2,500,000 lei)`, and for a
      co-owner (`proprietate comună`, `Art. 500^1(1) lit. a)`) its share of that amount: `Art. 500^2(a)` taxes
      "diferenței dintre valoarea impozabilă a clădirii comunicată ... și plafonul de 2.500.000 lei". -/
def evalBuildingSpecialTax (taxYear : Nat) (b : HighValueBuilding)
    (communicatedTaxableValueBani : Option Nat := b.communicatedTaxableValueBani) : Verdict Rat :=
  if taxYear < titleXs1FirstCoveredYear then
    .blocked titleXs1BeforeCoverage
  else match b.ownerKind with
    | .legalPerson => .value 0
    | .individual =>
        if !b.locatedInRomania || !b.isResidentialArt453f || !b.ownedOnDec31PriorYear || b.shareNum == 0 then
          .value 0
        else if b.taxableValueArt457Bani ≤ buildingLuxuryThresholdBani then
          .value 0
        else if b.localNotificationInvalid then
          .blocked blockerInvalidLocalTaxNotification
        else match communicatedTaxableValueBani with
          | none => .blocked (.missing [.transitionalAct 50002])
          | some commVal =>
              if commVal ≤ buildingLuxuryThresholdBani then
                .value 0
              else match titleXs1RateForYear taxYear with
                | .blocked why => .blocked why
                | .ask _ _ _ => .blocked (.outOfScope 50002)
                | .value r =>
                    if b.shareNum == b.shareDen then
                      .value (r.toRat * buildingExcessExactBani commVal)
                    else
                      .value (r.toRat * (buildingExcessExactBani commVal * b.shareRat))

/-- Passenger car record (`Art. 500^1(1) lit. b)`). -/
structure HighValueCar where
  ownerKind : TitleXs1TaxpayerKind -- BOTH individuals and legal persons are subject!
  registeredInRomania : Bool
  acquisitionValueBani : Nat
  handoverYear : Nat
deriving DecidableEq, Repr

/-- Exact 5-year statutory liability window (`handoverYear ≤ taxYear < handoverYear + 5`). -/
def carWithinFiveYearWindow (handoverYear taxYear : Nat) : Bool :=
  decide (handoverYear ≤ taxYear ∧ taxYear < handoverYear + carLuxuryPeriodYears)

def carExcessExactBani (acquisitionValueBani : Nat) : Rat :=
  RatUtil.clampNonneg ((acquisitionValueBani : Rat) - (carLuxuryThresholdBani : Rat))

/-- Exact Gold evaluator for luxury passenger car special tax (`Arts. 500^1(1)(b), 500^2(b), 500^3(1)`). -/
def evalCarSpecialTax (taxYear : Nat) (c : HighValueCar) : Verdict Rat :=
  if taxYear < titleXs1FirstCoveredYear then
    .blocked titleXs1BeforeCoverage
  else if !c.registeredInRomania then .value 0
  else if !carWithinFiveYearWindow c.handoverYear taxYear then .value 0
  else if c.acquisitionValueBani ≤ carLuxuryThresholdBani then .value 0
  else match titleXs1RateForYear taxYear with
    | .blocked why => .blocked why
    | .ask _ _ _ => .blocked (.outOfScope 50002)
    | .value r => .value (r.toRat * carExcessExactBani c.acquisitionValueBani)

/-- Portfolio total across multiple cars (each car tested individually against `375,000 lei`). -/
def evalCarPortfolioSpecialTax (taxYear : Nat) (cars : List HighValueCar) : Verdict Rat :=
  if taxYear < titleXs1FirstCoveredYear then .blocked titleXs1BeforeCoverage
  else
    let rec go : List HighValueCar → Verdict Rat
      | [] => .value 0
      | c :: cs =>
          match evalCarSpecialTax taxYear c, go cs with
          | .value t1, .value tRest => .value (t1 + tRest)
          | .blocked b, _ => .blocked b
          | _, .blocked b => .blocked b
          | _, _ => .blocked (.outOfScope 50002)
    go cars

/-- Nominal Title X^1 deadlines (`Art. 500^1(1)(a)` May 30; `Art. 500^3(2)-(3)` Sep 30 / Dec 31). -/
def localAuthorityNoticeNominalDeadline (taxYear : Nat) : Day := ymd (taxYear : Int) 5 30
def buildingSpecialTaxNominalDeadline (taxYear : Nat) : Day := ymd (taxYear : Int) 9 30
def carSpecialTaxNominalDeadline (taxYear : Nat) : Day := ymd (taxYear : Int) 12 31

/-- Effective Title X^1 deadlines rolled via `CpfBridge.evalNextWorkingDayVerdict` (Div 7 resolution). -/
def evalLocalAuthorityNoticeEffectiveDeadline (taxYear : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  evalNextWorkingDayVerdict (localAuthorityNoticeNominalDeadline taxYear) holidays

def buildingSpecialTaxEffectiveDeadline (taxYear : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  evalNextWorkingDayVerdict (buildingSpecialTaxNominalDeadline taxYear) holidays

def carSpecialTaxEffectiveDeadline (taxYear : Nat)
    (holidays : List Day := roHolidaysFullSpan) : Verdict Day :=
  evalNextWorkingDayVerdict (carSpecialTaxNominalDeadline taxYear) holidays

/-!
## 7. Public `Ask RoFiscal` Entrypoints (Structured Legal Verdicts)
-/

/-- Structured output for `Ask RoFiscal` bank turnover tax queries (`Art. 46^1`). -/
structure BankTaxQuote where
  appliedRate : Option Rate
  taxableBaseExactBani : Rat
  cumulativeTaxExactBani : Rat
  taxDueExactBani : Rat
  nominalDeadline : Option Day
  effectiveDeadline : Option Day
  imcaExemptArt45_21 : Bool
  citDeductible : Bool
  administration : TaxAdministration
deriving DecidableEq

/-- Public `Ask RoFiscal` entrypoint for `Art. 46^1` credit-institution additional turnover tax (B1 & D1 resolution):
    - Enforces `(fy, q, refDay)` consistency (`.conflict` on mismatch) and calendar window `[2025-01-01, 2028-12-31]`.
    - For modified FYs whose taxed part began before 1 January of the calendar year of `refDay`, assigns
      calendar-period rates using EACH calendar year's preceding-year average market share (`priorCalendarYearObs`
      up to 31 December and `priorYearObs` from 1 January), requiring `followingYearTurnover`,
      `priorCalendarYearObs`, and (when `fy.startDay < 2025-07-01`) `h2_2025Turnover`.
    - Enforces `Art. 46^1(4^1)` split-base within `2025` and requires explicit `priorQuartersTaxBani` for `Q2–Q4`
      (`Art. 46^1(4)`).
    - Gives no declaration and payment day to an entity outside `Art. 46^1(1)`. -/
def evalBankTurnoverTaxQuote (entity : BankEntityKind) (fiscalYear : FiscalYear) (q : Quarter) (refDay : Day)
    (priorYearObs : List MarketShareObservation)
    (cumOrH1Turnover : BankTurnoverComponents)
    (h2_2025Turnover : Option BankTurnoverComponents := none)
    (priorQuartersTaxBani : Option Rat := none)
    (followingYearTurnover : Option BankTurnoverComponents := none)
    (priorCalendarYearObs : Option (List MarketShareObservation) := none)
    (holidays : List Day := roHolidaysFullSpan) : Verdict BankTaxQuote :=
  match evalBankQuarterlyTax entity fiscalYear q refDay priorYearObs cumOrH1Turnover h2_2025Turnover
      priorQuartersTaxBani followingYearTurnover priorCalendarYearObs with
  | .blocked b => .blocked b
  | .ask _ _ _ => .blocked (.outOfScope 4601)
  | .value res =>
      let quote := fun (nominal effective : Option Day) => {
        appliedRate := res.appliedRate,
        taxableBaseExactBani := res.taxableBaseExactBani,
        cumulativeTaxExactBani := res.cumulativeTaxExactBani,
        taxDueExactBani := res.taxDueExactBani,
        nominalDeadline := nominal,
        effectiveDeadline := effective,
        imcaExemptArt45_21 := isExemptFromImcaArt45_21 entity false fiscalYear (some refDay),
        citDeductible := titleIIs1DeductibleForCit,
        administration := stateBudgetAnafAdmin }
      if !entity.inScope then .value (quote none none)
      else match bankTaxEffectiveDeadlineForFiscalYear fiscalYear q holidays with
      | .blocked b => .blocked b
      | .ask _ _ _ => .blocked (.outOfScope 4601)
      | .value eff => .value (quote (some (bankTaxNominalDeadlineForFiscalYear fiscalYear q)) (some eff))

/-- Structured output for `Ask RoFiscal` oil & gas ICAS queries (`Art. 46^2`). -/
structure IcasTaxQuote where
  regime : Option IcasRegime
  cumulativeTaxExactBani : Rat
  taxDueExactBani : Rat
  nominalDeadline : Option Day
  effectiveDeadline : Option Day
  imcaExemptArt45_21 : Bool
  coveredByDoubleTaxTreaty : Bool
  citDeductible : Bool
  administration : TaxAdministration
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint for `Art. 46^2` oil & gas ICAS turnover tax (itemised engine, B2–B4 & D2–D5):
    - A quarter that ends before `icasFirstCoveredDay` is before coverage, whatever the other facts say.
    - Uses `0` prior tax in `Q1`, and requires explicit `priorQuartersTaxBani = some _` in `Q2–Q4`
      (blocking `.missing [.transitionalAct 460204]` on `none`, per `Art. 46^2(4)`, B2!).
    - Computes deadlines from actual modified-FY quarter ends and verbatim `Art. 42(1)` `25 June 2027` Q4 (B3!).
    - Blocks on `foreignSupplies = none` for non-residents without PE (`Art. 46^2(1^1)`, B4!). -/
def evalIcasTurnoverTaxQuote (st : IcasEntityStatus) (prof : IcasQuarterProfile) (fiscalYear : FiscalYear) (q : Quarter)
    (vtLines : List IcasVtLine) (vsLines : List IcasVsLine) (assets : List IcasAssetRecord)
    (foreignSupplies : Option (List ForeignSupplyRecord) := none)
    (priorQuartersTaxBani : Option Rat := none)
    (annualCitReturnDay : Option Day := none)
    (modFiscalYear2025StartDay : Option Day := none)
    (mixedPolicy : Option Para1s3MixedPolicy := none)
    (negPolicy : NegativeBasePolicy := .floorAtZero)
    (holidays : List Day := roHolidaysFullSpan) : Verdict IcasTaxQuote :=
  let periodEndDay := (fiscalYearQuarterBounds fiscalYear q).2
  if periodEndDay < icasFirstCoveredDay then .blocked (.beforeCoverage icasFirstCoveredDay) else
  Core.Verdict.bind (evalIcasLiability st prof fiscalYear mixedPolicy) fun regOpt =>
    match regOpt with
    | none =>
        .value {
          regime := none, cumulativeTaxExactBani := 0, taxDueExactBani := 0,
          nominalDeadline := none, effectiveDeadline := none,
          imcaExemptArt45_21 := false, coveredByDoubleTaxTreaty := icasCoveredByDoubleTaxTreaty,
          citDeductible := titleIIs1DeductibleForCit, administration := stateBudgetAnafAdmin }
    | some .priorArt18s3Og3 =>
        .blocked (.missing [.historicalText 1803 0])
    | some reg =>
          let priorTaxVerdict : Verdict Rat :=
            match q with
            | .q1 => .value 0
            | .q2 | .q3 | .q4 =>
                match priorQuartersTaxBani with
                | some p => .value p
                | none => .blocked (.missing [.transitionalAct 460204])
          let taxVerdict : Verdict Rat :=
            match icasIaCutoffDay fiscalYear modFiscalYear2025StartDay with
            | .blocked b => .blocked b
            | .ask _ _ _ => .blocked (.outOfScope 4602)
            | .value cutoff =>
                match reg with
                | .foreignWithoutPermanentEstablishment =>
                    match foreignSupplies with
                    | none => .blocked (.missing [.transitionalAct 460201])
                    | some supplies =>
                        let vt := foreignNonPermanentEstablishmentVtBani supplies
                        let vs := sumVsLines vsLines
                        let iVal := computeIndicatorI cutoff periodEndDay assets
                        let aVal := computeIndicatorA cutoff periodEndDay assets
                        icasFromRawBase (vt - vs - iVal - aVal) negPolicy
                | .general =>
                    let vt := sumVtLines vtLines
                    let vs := sumVsLines vsLines
                    let iVal := computeIndicatorI cutoff periodEndDay assets
                    let aVal := computeIndicatorA cutoff periodEndDay assets
                    icasFromRawBase (vt - vs - iVal - aVal) negPolicy
                | .priorArt18s3Og3 => .blocked (.missing [.historicalText 1803 0])
          match taxVerdict,
                priorTaxVerdict,
                icasNominalDeadlineVerdict reg fiscalYear q annualCitReturnDay,
                icasEffectiveDeadline reg fiscalYear q annualCitReturnDay holidays with
          | .value cumTax, .value priorTax, .value nom, .value eff =>
              .value {
                regime := some reg,
                cumulativeTaxExactBani := cumTax,
                taxDueExactBani := icasQuarterlyDue cumTax priorTax,
                nominalDeadline := some nom,
                effectiveDeadline := some eff,
                imcaExemptArt45_21 := isExemptFromImcaArt45_21 .nonCreditInstitution true fiscalYear (some periodEndDay),
                coveredByDoubleTaxTreaty := icasCoveredByDoubleTaxTreaty,
                citDeductible := titleIIs1DeductibleForCit,
                administration := stateBudgetAnafAdmin }
          | .blocked b, _, _, _ => .blocked b
          | _, .blocked b, _, _ => .blocked b
          | _, _, .blocked b, _ => .blocked b
          | _, _, _, .blocked b => .blocked b
          | _, _, _, _ => .blocked (.outOfScope 4602)

/-- Structured output for `Ask RoFiscal` Title X^1 luxury property queries (`Arts. 500^1–500^3`). -/
structure LuxuryTaxQuote where
  taxDueExactBani : Rat
  nominalDeadline : Day
  effectiveDeadline : Day
  administration : TaxAdministration
deriving DecidableEq, Repr

/-- Public `Ask RoFiscal` entrypoint for `Arts. 500^1–500^3` high-value residential building special tax (D8):
    uses `communicatedTaxableValueBani` (per verbatim `Art. 500^2(a)`), blocking if `none` for in-scope buildings! -/
def evalBuildingSpecialTaxQuote (taxYear : Nat) (b : HighValueBuilding)
    (communicatedTaxableValueBani : Option Nat := b.communicatedTaxableValueBani)
    (holidays : List Day := roHolidaysFullSpan) : Verdict LuxuryTaxQuote :=
  match evalBuildingSpecialTax taxYear b communicatedTaxableValueBani,
        buildingSpecialTaxEffectiveDeadline taxYear holidays with
  | .value tax, .value eff =>
      .value {
        taxDueExactBani := tax,
        nominalDeadline := buildingSpecialTaxNominalDeadline taxYear,
        effectiveDeadline := eff,
        administration := stateBudgetAnafAdmin }
  | .blocked why, _ => .blocked why
  | _, .blocked why => .blocked why
  | _, _ => .blocked (.outOfScope 50002)

/-- Public `Ask RoFiscal` entrypoint for `Arts. 500^1–500^3` high-value passenger car special tax. -/
def evalCarSpecialTaxQuote (taxYear : Nat) (c : HighValueCar)
    (holidays : List Day := roHolidaysFullSpan) : Verdict LuxuryTaxQuote :=
  match evalCarSpecialTax taxYear c, carSpecialTaxEffectiveDeadline taxYear holidays with
  | .value tax, .value eff =>
      .value {
        taxDueExactBani := tax,
        nominalDeadline := carSpecialTaxNominalDeadline taxYear,
        effectiveDeadline := eff,
        administration := stateBudgetAnafAdmin }
  | .blocked why, _ => .blocked why
  | _, .blocked why => .blocked why
  | _, _ => .blocked (.outOfScope 50002)

/-!
## 8. Universal Algebraic, Monotonicity, Sunset, IMCA-Exclusion & Tripling Theorems
-/

/-- Bank turnover tax is always non-negative (`Art. 46^1(1)-(2)`). -/
theorem bankTurnoverTax_nonneg (r : Rate) (c : BankTurnoverComponents) :
    0 ≤ bankTurnoverTax r c := by
  unfold bankTurnoverTax bankTurnoverBaseExactBani
  exact Rat.mul_nonneg (rate_toRat_nonneg r) (RatUtil.clampNonneg_nonneg _)

/-- Bank turnover tax is monotone in raw turnover (`Art. 46^1(2)`). -/
theorem bankTurnoverTax_mono (r : Rate) (c1 c2 : BankTurnoverComponents)
    (h : bankTurnoverRawBani c1 ≤ bankTurnoverRawBani c2) :
    bankTurnoverTax r c1 ≤ bankTurnoverTax r c2 := by
  unfold bankTurnoverTax bankTurnoverBaseExactBani
  apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
  apply ratNonNeg_mono
  exact Rat.intCast_le_intCast.mpr h

/-- In H1 2025 (`2025-01-01..2025-06-30`), `Art. 46^1(1) lit. a)` unconditionally yields `2%`
    even when prior-year market-share observations are absent! -/
theorem bankRate_2025H1_always_2pct (d : Day) (obs : List MarketShareObservation)
    (hlo : ymd 2025 1 1 ≤ d) (hhi : d ≤ ymd 2025 6 30) :
    bankTaxRateByDay d obs = .value bankRate2Pct := by
  have h1 : ¬(d < ymd 2025 1 1) := Int.not_lt.mpr hlo
  have h2 : ¬(ymd 2025 7 1 ≤ d) := Int.not_le.mpr (Int.lt_of_le_of_lt hhi (by decide +kernel))
  have h3 : ¬(ymd 2026 1 1 ≤ d) := fun h => h2 (Int.le_trans (by decide +kernel) h)
  have h4 : ¬(ymd 2027 1 1 ≤ d) := fun h => h2 (Int.le_trans (by decide +kernel) h)
  have h5 : ¬(ymd 2029 1 1 ≤ d) := fun h => h2 (Int.le_trans (by decide +kernel) h)
  have h6 : d < ymd 2025 7 1 := Int.lt_of_not_ge h2
  have h7 : ¬(ymd 2027 1 1 ≤ ymd 2025 1 1) := by decide +kernel
  have h8 : ¬(ymd 2026 1 1 ≤ ymd 2025 1 1) := by decide +kernel
  have h9 : ¬(ymd 2025 7 1 ≤ ymd 2025 1 1) := by decide +kernel
  simp [bankTaxRateByDay, bankRate2Pct, bankWindowStart, Schedule.eval, Schedule.on, Schedule.stepOn,
    Parameters.Companies.creditInstitutionTurnoverTaxRate, Parameters.Companies.smallCreditInstitutionTurnoverTaxRate,
    Verdict.bind, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- `Art. 46^1(1)` sets no rate after 31 December 2028: EVERY day `d ≥ 2029-01-01` waits for the act that
    would set one. -/
theorem bankRate_after_window_waits_for_an_act (d : Day) (obs : List MarketShareObservation)
    (h : ymd 2029 1 1 ≤ d) :
    bankTaxRateByDay d obs = .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) := by
  have hpending := eval_pending Parameters.Companies.creditInstitutionTurnoverTaxRate d (ymd 2029 1 1)
    (Int.le_trans (by decide +kernel) h) rfl h
  unfold bankTaxRateByDay
  rw [hpending]
  rfl

/-- `Art. 46^1(1) lit. b)-c)` around its two boundary days (`OUG nr. 54/2026 art. 10 alin. (1) pct. 1`): a bank with a
    market share of `0.5%` pays `4%` and a bank with `0.1%` pays `2%` on 31 December 2026, 1 January 2027 and
    31 December 2028; `0.2%` is not below the threshold; from 1 January 2029 both wait for an act. -/
theorem bankRate_holds_until_end_of_window :
    let large : List MarketShareObservation := [⟨500, 100000⟩]
    let atThreshold : List MarketShareObservation := [⟨200, 100000⟩]
    let small : List MarketShareObservation := [⟨100, 100000⟩]
    bankTaxRateByDay (ymd 2026 12 31) large = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2027 1 1) large = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2028 12 31) large = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2028 12 31) atThreshold = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2026 12 31) small = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2027 1 1) small = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2028 12 31) small = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2029 1 1) large =
      .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) ∧
    bankTaxRateByDay (ymd 2029 1 1) small =
      .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) := by
  decide +kernel

/-- A day or a fiscal year before 1 January 2025 is before coverage for the bank tax and for ICAS, whatever
    the other facts say. -/
theorem bank_and_icas_before_2025_are_before_coverage (st : IcasEntityStatus) (prof : IcasQuarterProfile)
    (ind : IcasIndicators) :
    bankTaxRateByDay (ymd 2024 12 31) [] = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalBankTurnoverTax .nonCreditInstitution (mkCalendarFiscalYear 2024) (ymd 2024 9 30) [] zeroBankTurnover =
      .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalIcasCumulativeTax st prof (mkCalendarFiscalYear 2024) ind = .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold evalIcasCumulativeTax evalIcasLiability icasTemporalApplicability mkCalendarFiscalYear
  simp [mapIcasLiabilityMissing, Core.Verdict.bind, icasFirstCoveredDay]

/-- A bank or ICAS quarter that ends before 1 January 2025 has no deadline the stored law sets: the fourth
    quarter of 2024 is before coverage, while the first quarter of 2025 and a 2025 quarter of a modified fiscal
    year that began in 2024 have their deadlines. -/
theorem bank_and_icas_deadlines_start_with_coverage :
    let mod24 := mkModifiedFiscalYear 2024 7 1 2025 7 1
    evalBankTaxEffectiveDeadline 2024 .q4 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    bankTaxEffectiveDeadlineForFiscalYear mod24 .q2 = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    bankTaxEffectiveDeadlineForFiscalYear mod24 .q3 = .value (ymd 2025 4 25) ∧
    icasEffectiveDeadline .general (mkCalendarFiscalYear 2024) .q4 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    icasNominalDeadlineVerdict .general mod24 .q2 none = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    icasNominalDeadlineVerdict .general mod24 .q3 none = .value (ymd 2025 4 25) := by
  decide +kernel

/-- Within any fiscal year `fy` (including modified FYs ending in `2029`), EVERY day `d ≥ 2029-01-01`
    inside `fy` waits for the act that would set the `Art. 46^1(1)` rate, while days outside `fy` block with
    `.conflict 4601 16`! -/
theorem bankRate_fiscal_year_day_after_window_waits_for_an_act (fy : FiscalYear) (d : Day)
    (obs : List MarketShareObservation) (hin : dayInFiscalYear fy d = true) (h29 : ymd 2029 1 1 ≤ d) :
    bankTaxRateForFiscalYear fy d obs = .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) := by
  have hcov : ¬ d < bankWindowStart :=
    Int.not_lt.mpr (Int.le_trans (show bankWindowStart ≤ ymd 2029 1 1 by decide +kernel) h29)
  unfold bankTaxRateForFiscalYear
  simp only [hcov, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact bankRate_after_window_waits_for_an_act d obs h29

/-- Quarterly telescoping identity (`Art. 46^1(4)` & `Art. 46^2(4)`). -/
theorem quarterly_telescopes (t1 t2 t3 t4 : Rat) :
    bankQuarterlyDue t1 0 + bankQuarterlyDue t2 t1 + bankQuarterlyDue t3 t2 + bankQuarterlyDue t4 t3 = t4 ∧
    icasQuarterlyDue t1 0 + icasQuarterlyDue t2 t1 + icasQuarterlyDue t3 t2 + icasQuarterlyDue t4 t3 = t4 := by
  unfold bankQuarterlyDue icasQuarterlyDue
  exact ⟨by grind, by grind⟩

/-- `Art. 46^1(4^1)` split-base protection: `2% * H1 + 4% * H2` saves exactly `2% * H1` vs retroactive `4%`. -/
theorem bankTax_2025_split_savings (h1 h2 : BankTurnoverComponents) :
    bankSplitBaseAnnualTax h1 h2 + bankTurnoverTax bankRate2Pct h1 =
      bankTurnoverTax bankRate4Pct h1 + bankTurnoverTax bankRate4Pct h2 := by
  have h2 : bankRate2Pct = { num := 1, den := 50, den_pos := by decide } := by decide +kernel
  have h4 : bankRate4Pct = { num := 1, den := 25, den_pos := by decide } := by decide +kernel
  rw [h2, h4]
  unfold bankSplitBaseAnnualTax bankTurnoverTax Rate.toRat
  rw [h2, h4]
  have h24 : ((1 : Nat) : Rat) / (50 : Rat) + ((1 : Nat) : Rat) / (50 : Rat) = ((1 : Nat) : Rat) / (25 : Rat) := by
    decide +kernel
  grind

/-- Cumulative ICAS is always non-negative (`Art. 46^2(2)`). -/
theorem icasCumulativeTax_nonneg (ind : IcasIndicators) :
    0 ≤ evalIcasCumulativeTaxExactBani ind := by
  unfold evalIcasCumulativeTaxExactBani
  exact Rat.mul_nonneg (rate_toRat_nonneg icasRate) (RatUtil.clampNonneg_nonneg _)

/-- Cumulative ICAS is monotone in `VT` and antitone in `I` and `A` (`Art. 46^2(2)`). -/
theorem icasCumulativeTax_mono_vt_antitone_IA (ind : IcasIndicators) (vt' i' a' : Bani)
    (hvt : ind.vtBani ≤ vt') (hi : ind.iAssetsInProgressBani ≤ i')
    (ha : ind.aDepreciationPost2025Bani ≤ a') :
    evalIcasCumulativeTaxExactBani ind ≤ evalIcasCumulativeTaxExactBani { ind with vtBani := vt' } ∧
    evalIcasCumulativeTaxExactBani { ind with iAssetsInProgressBani := i', aDepreciationPost2025Bani := a' } ≤
      evalIcasCumulativeTaxExactBani ind := by
  constructor
  · unfold evalIcasCumulativeTaxExactBani icasRawBaseBani
    apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg icasRate)
    apply ratNonNeg_mono
    apply Rat.intCast_le_intCast.mpr
    dsimp only [Bani] at hvt ⊢; omega
  · unfold evalIcasCumulativeTaxExactBani icasRawBaseBani
    apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg icasRate)
    apply ratNonNeg_mono
    apply Rat.intCast_le_intCast.mpr
    dsimp only [Bani] at hi ha ⊢; omega

/-- `Art. 46^2(8)` ANRE carve-out exact linearity on `icasRawBaseBani`. -/
theorem icas_anre_carveout_exact_base (tot anre : IcasIndicators) :
    icasRawBaseBani (applyAnreCarveOut tot anre) = icasRawBaseBani tot - icasRawBaseBani anre := by
  unfold icasRawBaseBani applyAnreCarveOut icasVsTotal
  dsimp only [Bani]; omega

/-- Universal `Art. 46^2(10)` sunset theorem: any calendar FY `≥ 2029` blocks `evalIcasCumulativeTax`. -/
theorem icas_calendar_fiscal_year_after_window_blocked (st : IcasEntityStatus) (prof : IcasQuarterProfile)
    (y : Nat) (hy : 2029 ≤ y) (ind : IcasIndicators) :
    evalIcasCumulativeTax st prof (mkCalendarFiscalYear y) ind = .blocked (.outOfScope 4602) := by
  unfold evalIcasCumulativeTax evalIcasLiability icasTemporalApplicability
    icasApplicability Applicability.matches mkCalendarFiscalYear
  have hnot : ¬(y ≤ 2028) := by omega
  have hcovered : ¬(y < 2025) := by omega
  simp [hnot, hcovered, mapIcasLiabilityMissing, Core.Verdict.bind]

/-- `Art. 46^2(10)` on both sides of its end (`OUG nr. 54/2026 art. 10 alin. (1) pct. 2`): the calendar years 2026 to 2028
    and the modified years that end in 2027 to 2029 owe the tax; the calendar year 2029 and the modified year that
    ends in 2030 do not. -/
theorem icas_applies_until_end_of_window :
    let mod := fun y => icasTemporalApplicability (mkModifiedFiscalYear y 7 1 (y + 1) 7 1)
    (∀ y ∈ [2026, 2027, 2028], icasTemporalApplicability (mkCalendarFiscalYear y) = .value .art46s2) ∧
    (∀ y ∈ [2026, 2027, 2028], mod y = .value .art46s2) ∧
    icasTemporalApplicability (mkCalendarFiscalYear 2029) = .blocked (.outOfScope 4602) ∧
    mod 2029 = .blocked (.outOfScope 4602) := by
  decide +kernel

/-- Universal `Art. 46^2(2)` mutual exclusion (D4): no single asset record can contribute to BOTH
    indicator `I` and indicator `A`! -/
theorem icas_asset_mutually_exclusive_I_and_A (cutoff periodEnd : Day) (a : IcasAssetRecord) :
    computeIndicatorI cutoff periodEnd [a] = 0 ∨ computeIndicatorA cutoff periodEnd [a] = 0 := by
  unfold computeIndicatorI computeIndicatorA
  cases h : a.includedInIndicatorI with
  | false => left; simp [h]
  | true => right; simp [h]

/-- Universal `Art. 46^2(11)` & `Art. 45(21^1)` retention cap: holding `≥ 60` months (5 years)
    OR qualifying for any safe harbor ALWAYS yields `.value 0` clawback (for any original base & policy)! -/
theorem icas_retention_safe_or_five_years_zero (ul held ded : Nat) (origBase : Bani)
    (reason : AssetDisposalReason) (negPolicy : NegativeBasePolicy)
    (h : reason.isSafeHarbor = true ∨ 60 ≤ held) :
    icasAssetRetentionClawback ul held origBase ded reason negPolicy = .value 0 := by
  unfold icasAssetRetentionClawback icasHoldingBreached
  rcases h with hs | h60
  · simp [hs]
  · have hnot : ¬(2 * held < min ul 120) := by omega
    simp [hnot]

private theorem icasFromRawBase_floor_zero_of_nonpos (raw : Bani) (h : raw ≤ 0) :
    icasFromRawBase raw .floorAtZero = .value 0 := by
  unfold icasFromRawBase
  by_cases hlt : raw < 0
  · simp [hlt]
  · have heq : raw = 0 := by dsimp only [Bani] at h hlt ⊢; omega
    simp [heq]

/-- Universal `Art. 46^2(11)` & `Art. 45(21^1)` zero-floor clawback preservation (D6):
    if restoring `ded` still leaves the original base `≤ 0`, clawback under `.floorAtZero` is ALWAYS `.value 0`! -/
theorem icas_retention_clawback_zero_when_recomputed_nonpos (ul held ded : Nat) (origBase : Bani)
    (reason : AssetDisposalReason) (hle : origBase + (ded : Int) ≤ 0) :
    icasAssetRetentionClawback ul held origBase ded reason .floorAtZero = .value 0 := by
  unfold icasAssetRetentionClawback
  split
  · rfl
  · have horig : origBase ≤ 0 := by dsimp only [Bani] at hle ⊢; omega
    rw [icasFromRawBase_floor_zero_of_nonpos origBase horig,
        icasFromRawBase_floor_zero_of_nonpos (origBase + (ded : Int)) hle]
    decide +kernel

/-- Universal `Art. 45(21)` IMCA mutual exclusion: ANY taxpayer subject to `Art. 46^1` OR `Art. 46^2`
    is strictly EXEMPT from `Art. 18^1` IMCA! -/
theorem titleIIs1_imca_mutual_exclusion (s46_sup1 s46_sup2 imcaFlag : Bool)
    (h : s46_sup1 = true ∨ s46_sup2 = true) :
    isImcaApplicableWithTitleIIs1 s46_sup1 s46_sup2 imcaFlag = false := by
  unfold isImcaApplicableWithTitleIIs1
  rcases h with rfl | rfl <;> simp

/-- `Art. 45(22)` fiscal-group individual isolation: each member's outcome depends ONLY on itself. -/
theorem fiscal_group_individual_isolation {α β : Type} (assess : α → β)
    (pre post : List α) (m : α) :
    (evalFiscalGroupIndividual assess (pre ++ m :: post))[pre.length]? = some (assess m) := by
  simp [evalFiscalGroupIndividual]

/-- `Art. 45(23)` redirection exactness for ALL FYs starting `≥ 2025`. -/
theorem art45_23_redirect_exact (fy : FiscalYear) (h2025 : 2025 ≤ fy.startYear) :
    redirectArt18s3InArt40s2 fy 200 = some { art := 4602, para := 200 } ∧
    redirectArt18s3InArt40s2 fy 900 = some { art := 4602, para := 700 } ∧
    redirectArt18s3InArt40s2 fy 900 ≠ some { art := 4602, para := 900 } := by
  unfold redirectArt18s3InArt40s2
  have hnot : ¬(fy.startYear < 2025) := by omega
  simp [hnot]

/-- `Art. 500^2` exact rate tripling (`Legea nr. 239/2025`): the rate of 2026 is three times the rate of 2025. -/
theorem titleXs1_rate_tripled_2026 :
    ∃ r25 r26 : Rate, titleXs1RateForYear 2025 = .value r25 ∧ titleXs1RateForYear 2026 = .value r26 ∧
      r26.toRat = 3 * r25.toRat :=
  ⟨⟨3, 1000, by decide⟩, ⟨9, 1000, by decide⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Universal 2026-vs-2025 exact tripling theorem for sole-owned residential buildings with a communicated
    local-authority value (`Legea nr. 239/2025`, `Art. 500^2(a)`). -/
theorem buildingSpecialTax_sole_tripled_2026_vs_2025 (b : HighValueBuilding) (commVal : Nat)
    (hsole : b.shareNum = b.shareDen) (hValidNotice : b.localNotificationInvalid = false) :
    match evalBuildingSpecialTax 2025 b (some commVal),
          evalBuildingSpecialTax 2026 b (some commVal) with
    | .value t25, .value t26 => t26 = 3 * t25
    | _, _ => False := by
  obtain ⟨r25, r26, hr25, hr26, htripled⟩ := titleXs1_rate_tripled_2026
  have h25 : ¬(2025 < titleXs1FirstCoveredYear) := by decide
  have h26 : ¬(2026 < titleXs1FirstCoveredYear) := by decide
  unfold evalBuildingSpecialTax
  simp only [h25, h26, ↓reduceIte]
  cases b.ownerKind with
  | legalPerson => simp
  | individual =>
      by_cases h1 : (!b.locatedInRomania || !b.isResidentialArt453f || !b.ownedOnDec31PriorYear || b.shareNum == 0) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : b.taxableValueArt457Bani ≤ buildingLuxuryThresholdBani
        · simp [h2]
        · simp only [h2, hValidNotice, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : commVal ≤ buildingLuxuryThresholdBani
          · simp [h3]
          · simp only [h3, ↓reduceIte, hsole, beq_self_eq_true, hr25, hr26]
            rw [htripled]
            exact Rat.mul_assoc 3 r25.toRat (buildingExcessExactBani commVal)

/-- Universal 2026-vs-2025 exact tripling theorem for luxury cars within their 5-year window (`Legea nr. 239/2025`). -/
theorem carSpecialTax_tripled_2026_vs_2025 (c : HighValueCar)
    (hw25 : carWithinFiveYearWindow c.handoverYear 2025 = true)
    (hw26 : carWithinFiveYearWindow c.handoverYear 2026 = true) :
    match evalCarSpecialTax 2025 c, evalCarSpecialTax 2026 c with
    | .value t25, .value t26 => t26 = 3 * t25
    | _, _ => False := by
  obtain ⟨r25, r26, hr25, hr26, htripled⟩ := titleXs1_rate_tripled_2026
  have h25 : ¬(2025 < titleXs1FirstCoveredYear) := by decide
  have h26 : ¬(2026 < titleXs1FirstCoveredYear) := by decide
  unfold evalCarSpecialTax
  simp only [h25, h26, ↓reduceIte]
  by_cases hreg : c.registeredInRomania = false
  · simp [hreg]
  · simp only [Bool.not_eq_false] at hreg
    simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw25, hw26]
    by_cases hval : c.acquisitionValueBani ≤ carLuxuryThresholdBani
    · simp [hval]
    · simp only [hval, ↓reduceIte, hr25, hr26]
      rw [htripled]
      exact Rat.mul_assoc 3 r25.toRat (carExcessExactBani c.acquisitionValueBani)

/-- Monotonicity and non-negativity of Title X^1 building and car excess taxes (`Art. 500^2`). -/
theorem titleXs1_excess_nonneg_and_mono (r : Rate) (v1 v2 : Nat) (h : v1 ≤ v2) :
    (0 ≤ r.toRat * buildingExcessExactBani v1 ∧ r.toRat * buildingExcessExactBani v1 ≤ r.toRat * buildingExcessExactBani v2) ∧
    (0 ≤ r.toRat * carExcessExactBani v1 ∧ r.toRat * carExcessExactBani v1 ≤ r.toRat * carExcessExactBani v2) := by
  have hv : (v1 : Rat) ≤ (v2 : Rat) := Rat.natCast_le_natCast.mpr h
  refine ⟨⟨Rat.mul_nonneg (rate_toRat_nonneg r) (RatUtil.clampNonneg_nonneg _), ?_⟩,
          ⟨Rat.mul_nonneg (rate_toRat_nonneg r) (RatUtil.clampNonneg_nonneg _), ?_⟩⟩
  · apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
    apply ratNonNeg_mono; grind
  · apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
    apply ratNonNeg_mono; grind

/-- After the 5-year handover window (`taxYear ≥ handoverYear + 5`), car tax is `0` in every covered tax year.
    The year is compared with `titleXs1FirstCoveredYear`, not with a day of the rate schedule. -/
theorem carSpecialTax_after_five_years_zero (taxYear : Nat) (c : HighValueCar)
    (h24 : titleXs1FirstCoveredYear ≤ taxYear) (h5 : c.handoverYear + 5 ≤ taxYear) :
    evalCarSpecialTax taxYear c = .value 0 := by
  unfold evalCarSpecialTax carWithinFiveYearWindow carLuxuryPeriodYears
  have hnot24 : ¬(taxYear < titleXs1FirstCoveredYear) := by omega
  have hnotWin : ¬(c.handoverYear ≤ taxYear ∧ taxYear < c.handoverYear + 5) := by omega
  simp only [hnot24, ↓reduceIte]
  split
  · rfl
  · simp [hnotWin]

/-!
## 9. Regression Proofs for ALL 12 Adjudicated SpecA-vs-SpecB Divergences & End-to-End `Ask RoFiscal` Tests
-/

/-- **Regression Div 1**: Negative bank turnover NEVER yields negative tax, and H1 negative turnover
    cannot reduce H2 `4%` tax under `Art. 46^1(4^1)`. -/
theorem check_div_01_bank_nonneg_and_split :
    let negC : BankTurnoverComponents :=
      { interestIncome := 100, dividendIncome := 0, feeCommissionIncome := 0,
        derecognitionNonFvtplNet := 0, heldForTradingNet := -200, mandatorilyFvtplNet := 0,
        designatedFvtplNet := 0, hedgeAccountingNet := 0, fxDifferencesNet := 0,
        nonFinancialDerecognitionNet := 0, otherOperatingIncome := 0 }
    let posC : BankTurnoverComponents := { negC with interestIncome := 400 }
    let largeObs : List MarketShareObservation := [⟨500, 100000⟩]
    evalBankTurnoverTax .roCreditInstitution (mkCalendarFiscalYear 2026) (ymd 2026 12 31) largeObs negC = .value 0 ∧
    bankSplitBaseAnnualTax negC posC = (8 : Rat) ∧
    evalBankTurnoverTax .roCreditInstitution (mkCalendarFiscalYear 2026) (ymd 2026 12 31) [] posC =
      .blocked (.missing [.inputFact "prior_year_obs" []]) := by
  decide +kernel

/-- **Regression Div 2**: Negative ICAS base (`VT - Vs - I - A < 0`) yields `0` under `.floorAtZero`
    and cleanly surfaces `.blocked (.disputed 460202)` under `.flagStatutoryGap`. -/
theorem check_div_02_icas_negative_base_policy :
    let prof : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let indNeg : IcasIndicators :=
      { vtBani := 100, vs := zeroIcasVs, iAssetsInProgressBani := 200, aDepreciationPost2025Bani := 0 }
    evalIcasCumulativeTax (.roLegalPerson false) prof (mkCalendarFiscalYear 2026) indNeg none none .floorAtZero = .value 0 ∧
    evalIcasCumulativeTax (.roLegalPerson false) prof (mkCalendarFiscalYear 2026) indNeg none none .flagStatutoryGap =
      .blocked (.disputed 460202) := by
  decide +kernel

/-- **Regression Div 3**: Foreign legal person territorial nexus (`Art. 46^2(1),(1^1)`):
    `some false` -> exempt (`0`), `none` -> blocks cleanly, `some true` -> liable! -/
theorem check_div_03_icas_foreign_nexus :
    let prof : IcasQuarterProfile :=
      { principalCaen := 4671, secondaryCaens := [], activeCaensInQuarter := [4671],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let ind : IcasIndicators := { zeroIcasIndicators with vtBani := 100000 }
    evalIcasCumulativeTax (.foreignWithoutPermanentEstablishment false (some false)) prof (mkCalendarFiscalYear 2026) ind = .value 0 ∧
    evalIcasCumulativeTax (.foreignWithoutPermanentEstablishment false none) prof (mkCalendarFiscalYear 2026) ind =
      .blocked (.missing [.inputFact "st_foreign_without_permanent_establishment_supplies_in_or_from_romania" []]) ∧
    evalIcasCumulativeTax (.foreignWithoutPermanentEstablishment false (some true)) prof (mkCalendarFiscalYear 2026) ind = .value (500 : Rat) := by
  decide +kernel

/-- **Regression Div 4**: Mixed ANRE entity missing carve-out BLOCKS (never silently taxes ANRE revenues!),
    and mixed petrol+lubricants under `Art. 46^2(1^3)` BLOCKS `.disputed 460213` without explicit policy! -/
theorem check_div_04_anre_carveout_and_para1_3 :
    let mixedAnreProf : IcasQuarterProfile :=
      { principalCaen := 3522, secondaryCaens := [], activeCaensInQuarter := [3522],
        anreStatus := .mixedRegulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let ind : IcasIndicators := { zeroIcasIndicators with vtBani := 100000 }
    let supMixed : IcasQuarterProfile :=
      { principalCaen := 4711, secondaryCaens := [4730], activeCaensInQuarter := [4730],
        anreStatus := .unregulated, para1_sup3_Sales := .mixedListedAndMotorFuelRevenue }
    let supOnlyAnc : IcasQuarterProfile := { supMixed with para1_sup3_Sales := .onlyListedAncillaryRevenue }
    evalIcasCumulativeTax (.roLegalPerson false) mixedAnreProf (mkCalendarFiscalYear 2026) ind none =
      .blocked (.missing [
        .inputFact "anre_carve_out_vt_lei" [],
        .inputFact "anre_carve_out_vs_non_taxable_art23_24_lei" [],
        .inputFact "anre_carve_out_vs_product_inventory_cost_rev_lei" [],
        .inputFact "anre_carve_out_vs_wip_services_cost_rev_lei" [],
        .inputFact "anre_carve_out_vs_self_constructed_asset_rev_lei" [],
        .inputFact "anre_carve_out_vs_subsidy_rev_lei" [],
        .inputFact "anre_carve_out_vs_insurance_indemnity_rev_lei" [],
        .inputFact "anre_carve_out_vs_excise_offset_rev_lei" [],
        .inputFact "anre_carve_out_i_assets_in_progress_lei" [],
        .inputFact "anre_carve_out_a_depreciation_post2025_lei" []
      ]) ∧
    evalIcasCumulativeTax (.roLegalPerson false) mixedAnreProf (mkCalendarFiscalYear 2026) ind (some ind) = .value 0 ∧
    evalIcasCumulativeTax (.roLegalPerson false) supMixed (mkCalendarFiscalYear 2026) ind none none =
      .blocked (.disputed 460213) ∧
    evalIcasCumulativeTax (.roLegalPerson false) supMixed (mkCalendarFiscalYear 2026) ind none (some .literalAnyListedExempt) =
      .value 0 ∧
    evalIcasCumulativeTax (.roLegalPerson false) supMixed (mkCalendarFiscalYear 2026) ind none (some .strictOnlyListedExempt) =
      .value (500 : Rat) ∧
    evalIcasCumulativeTax (.roLegalPerson false) supOnlyAnc (mkCalendarFiscalYear 2026) ind = .value 0 := by
  decide +kernel

/-- **Regression Div 5**: Itemised ICAS engine enforces `iaCutoff` (`2025-01-01`), period-end upper bound,
    OMF eligibility, mutually exclusive `includedInIndicatorI`, line-level ANRE exclusion, and `Art. 46^2(1^1)` `foreignNonPermanentEstablishmentVtBani`! -/
theorem check_div_05_icas_itemised_filters :
    let prof : IcasQuarterProfile :=
      { principalCaen := 1920, secondaryCaens := [], activeCaensInQuarter := [1920],
        anreStatus := .mixedRegulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let vtLs : List IcasVtLine := [⟨100000000000, false⟩, ⟨7777, true⟩]
    let vsLs : List IcasVsLine := [⟨.productInventoryCostRev, 20000000000, false⟩, ⟨.subsidyRev, 1000000000, true⟩]
    let assets : List IcasAssetRecord :=
      [⟨ymd 2025 3 1, true, false, 5000000000, 99999, true⟩,   -- counts in I, excluded from A!
       ⟨ymd 2025 2 1, true, false, 0, 5000000000, false⟩,      -- counts in A, excluded from I!
       ⟨ymd 2024 12 31, true, false, 9999, 9999, false⟩,       -- pre-2025 ignored!
       ⟨ymd 2025 6 1, false, false, 9999, 9999, false⟩]        -- non-OMF ignored!
    let fSupplies : List ForeignSupplyRecord :=
      [⟨4671, 100000, false, true, false⟩, ⟨4671, 50000, false, false, false⟩, ⟨4711, 70000, true, false, false⟩]
    evalIcasFromItems (.roLegalPerson false) prof (mkCalendarFiscalYear 2026) .q4 vtLs vsLs assets =
      .value (350000000 : Rat) ∧
    foreignNonPermanentEstablishmentVtBani fSupplies = 100000 := by
  decide +kernel

/-- **Regression Div 6**: Modified FY `2024-07-01..2025-06-30` surfaces `Core.Verdict.Question.priorScopeOg3`
    grounded in pinned `OG nr. 3/2025 Art. IV`: `yes` identifies `Art. 18^3` through FY end (blocking only on
    missing historical `Art. 18^3` text if calculation is requested), `no` owes nothing, because `Art. 46^2` begins with
    the modified fiscal year that starts in 2025 (`OG 3/2025 Art. III(2)`). -/
theorem check_div_06_og3_2025_straddling_modified_fiscal_year :
    let prof : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let mod24 := mkModifiedFiscalYear 2024 7 1 2025 7 1
    evalIcasLiability (.roLegalPerson false) prof mod24 =
      .ask .priorScopeOg3 (.value (some .priorArt18s3Og3)) (.value none) ∧
    evalIcasFromItems (.roLegalPerson false) prof mod24 .q3 [⟨100000, false⟩] [] [] =
      .ask .priorScopeOg3 (.blocked (.missing [.historicalText 1803 0])) (.value (0 : Rat)) ∧
    evalIcasFromItems (.roLegalPerson false) prof mod24 .q2 [⟨100000, false⟩] [] [] =
      .blocked (.beforeCoverage (ymd 2025 1 1)) := by
  decide +kernel

/-- **Regression Div 7**: Parameterized Q4 ICAS deadline (blocking when omitted for modified FY!),
    verbatim `Art. 42(1)` `25 June 2027` for calendar FY 2026 Q4, actual modified-FY Q1–Q3 ends,
    AND `CpfBridge.evalNextWorkingDayVerdict` weekend/holiday rolling across all Lane D taxes! -/
theorem check_div_07_deadlines_and_cpf_rolling :
    let mod26 := mkModifiedFiscalYear 2026 7 1 2027 7 1
    icasEffectiveDeadline .general mod26 .q4 none = .blocked (.missing [.transitionalAct 4202]) ∧
    icasEffectiveDeadline .general mod26 .q4 (some (ymd 2027 9 25)) = .value (ymd 2027 9 27) ∧
    icasNominalDeadlineVerdict .general mod26 .q1 none = .value (ymd 2026 10 25) ∧
    icasEffectiveDeadline .general (mkCalendarFiscalYear 2025) .q4 none = .value (ymd 2026 6 25) ∧
    icasEffectiveDeadline .general (mkCalendarFiscalYear 2026) .q4 none = .value (ymd 2027 6 25) ∧
    icasEffectiveDeadline .foreignWithoutPermanentEstablishment (mkCalendarFiscalYear 2025) .q4 none = .value (ymd 2026 1 26) ∧
    evalBankTaxEffectiveDeadline 2026 .q1 = .value (ymd 2026 4 27) ∧
    evalLocalAuthorityNoticeEffectiveDeadline 2026 = .value (ymd 2026 6 2) ∧
    buildingSpecialTaxEffectiveDeadline 2026 = .value (ymd 2026 9 30) ∧
    carSpecialTaxEffectiveDeadline 2026 = .value (ymd 2026 12 31) := by
  decide +kernel

/-- **Regression Div 8**: `Art. 45(21)` IMCA exemption enforces `Art. 46^1` (`[2025-01-01, 2028-12-31]`)
    vs `Art. 46^2` (`.startingFromUntilEnd 2025 2028 2029`) distinct sunsets on modified FY `2028-07..2029-06`! -/
theorem check_div_08_imca_sunset_asymmetry :
    let mod26 := mkModifiedFiscalYear 2026 7 1 2027 7 1
    let mod28 := mkModifiedFiscalYear 2028 7 1 2029 7 1
    isExemptFromImcaArt45_21 .roCreditInstitution false (mkCalendarFiscalYear 2026) = true ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod26 none = true ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod26 (some (ymd 2027 3 31)) = true ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false (mkCalendarFiscalYear 2028) = true ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false (mkCalendarFiscalYear 2029) = false ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod28 none = false ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod28 (some (ymd 2028 9 30)) = true ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod28 (some (ymd 2029 3 31)) = false ∧
    isExemptFromImcaArt45_21 .nonCreditInstitution true mod28 = true ∧
    isExemptFromImcaArt45_21 .nonCreditInstitution true (mkCalendarFiscalYear 2028) = true ∧
    isExemptFromImcaArt45_21 .nonCreditInstitution true (mkCalendarFiscalYear 2029) = false := by
  decide +kernel

/-- **Regression Div 9**: Guarded `Art. 46^1(4^2)` H1 2025 adjustment and `Art. 46^1(4^3)` prior-year
    retained-earnings error rules reject out-of-scope dates, 2% small banks, and current-year errors! -/
theorem check_div_09_bank_46_1_4_2_and_4_3 :
    let c1 : BankTurnoverComponents :=
      { interestIncome := 100000, dividendIncome := 0, feeCommissionIncome := 0,
        derecognitionNonFvtplNet := 0, heldForTradingNet := 0, mandatorilyFvtplNet := 0,
        designatedFvtplNet := 0, hedgeAccountingNet := 0, fxDifferencesNet := 0,
        nonFinancialDerecognitionNet := 0, otherOperatingIncome := 0 }
    let c2 : BankTurnoverComponents := { c1 with interestIncome := 150000 }
    evalBankH1Adjustment true (ymd 2025 12 15) true c1 c2 = some (1000 : Rat) ∧
    evalBankH1Adjustment true (ymd 2026 1 15) true c1 c2 = none ∧
    evalBankH1Adjustment false (ymd 2025 12 15) true c1 c2 = none ∧
    evalBankPriorYearError 2026 2026 true 5000 = none ∧
    evalBankPriorYearError 2026 2024 false 5000 = none ∧
    (evalBankPriorYearError 2026 2024 true 5000).isSome = true := by
  decide +kernel

/-- **Regression Div 10**: Granular `.stolen (judicialEvidence)` disposal, `Art. 46^2(11)` vs `Art. 45(21^1)`
    consequence asymmetry, and exact recomputed `0.5%` clawback principal! -/
theorem check_div_10_retention_granularity_and_asymmetry :
    art46s2Para11Consequence.accessoriesAlways = true ∧
    art46s2Para11Consequence.rectifyingReturnAlways = false ∧
    art45Para21s1Consequence.accessoriesAlways = false ∧
    art45Para21s1Consequence.rectifyingReturnAlways = true ∧
    icasAssetRetentionClawback 96 36 0 1000000000 (.stolen false) = .value (5000000 : Rat) ∧
    icasAssetRetentionClawback 96 36 0 1000000000 (.stolen true) = .value 0 ∧
    icasAssetRetentionClawback 96 48 0 1000000000 .voluntaryDisposal = .value 0 := by
  decide +kernel

/-- **Regression Div 11**: a Title X^1 tax year before 2025 is before coverage for every owner and asset,
    2025 uses `0.3%` and 2026 uses `0.9%`. -/
theorem check_div_11_titleXs1_2024_and_pre2024 :
    let homeInd := evalSoleOwnedBuilding .individual true true true 350000000 (some 350000000)
    let homeSrl := evalSoleOwnedBuilding .legalPerson true true true 350000000
    let car := HighValueCar.mk .legalPerson true 57500000 2024
    evalBuildingSpecialTax 2023 homeSrl = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalBuildingSpecialTax 2024 homeSrl = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalBuildingSpecialTax 2024 homeInd = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalBuildingSpecialTax 2025 homeInd = .value (300000 : Rat) ∧
    evalBuildingSpecialTax 2026 homeInd = .value (900000 : Rat) ∧
    evalCarSpecialTax 2023 car = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalCarSpecialTax 2024 car = .blocked (.beforeCoverage (ymd 2025 1 1)) ∧
    evalCarSpecialTax 2025 car = .value (60000 : Rat) ∧
    evalCarSpecialTax 2026 car = .value (180000 : Rat) := by
  decide +kernel

/-- **Regression Div 12**: a half owner of a 4,000,000 lei building owes 0.9% of half the 1,500,000 lei excess,
    zero-share returns `0`, representative joint liability is derived, BNR `none` blocks, and
    exact `+30` day guarantee execution boundary holds! -/
theorem check_div_12_coownership_rep_and_bnr :
    let coHome : HighValueBuilding :=
      { ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
        ownedOnDec31PriorYear := true, taxableValueArt457Bani := 400000000,
        communicatedTaxableValueBani := some 400000000,
        shareNum := 1, shareDen := 2, shareDen_pos := by omega, share_le_one := by omega,
        localNotificationInvalid := false }
    let zeroShareHome : HighValueBuilding :=
      { coHome with shareNum := 0, share_le_one := by omega }
    let bnr2025 : BnrRate := { ron4 := bnrPriorYearEndEurRon4, pos := by decide +kernel }
    evalBuildingSpecialTax 2026 coHome = .value (675000 : Rat) ∧
    evalBuildingSpecialTax 2026 zeroShareHome = .value 0 ∧
    IcasFiscalRepresentative.isBoundAndJointlyLiable ⟨true, true, true⟩ = true ∧
    IcasFiscalRepresentative.isBoundAndJointlyLiable ⟨true, true, false⟩ = false ∧
    evalIcasGuaranteeBaniVerdict none = .blocked (.missing [.bnrFixingCloseFiscalYear]) ∧
    evalIcasGuaranteeBaniVerdict (some bnr2025) = .value 509850000 ∧
    evalIcasGuaranteeExecuted (ymd 2026 7 25) (ymd 2026 8 25) 50000 (some (ymd 2026 8 25)) = .value false ∧
    evalIcasGuaranteeExecuted (ymd 2026 7 25) (ymd 2026 8 26) 50000 (some (ymd 2026 8 26)) = .value true ∧
    evalGuaranteeSanction false = ⟨true, true⟩ := by
  decide +kernel

/-- End-to-end `Ask RoFiscal` public Gold entrypoint smoke proofs covering all 4 entrypoints! -/
theorem ask_rofiscal_entrypoints_verified :
    let largeObs : List MarketShareObservation := [⟨500, 100000⟩]
    let bankRev : BankTurnoverComponents :=
      { interestIncome := 10000000000, dividendIncome := 0, feeCommissionIncome := 0,
        derecognitionNonFvtplNet := 0, heldForTradingNet := 0, mandatorilyFvtplNet := 0,
        designatedFvtplNet := 0, hedgeAccountingNet := 0, fxDifferencesNet := 0,
        nonFinancialDerecognitionNet := 0, otherOperatingIncome := 0 }
    let oilProf : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let homeInd := evalSoleOwnedBuilding .individual true true true 350000000 (some 350000000)
    let car24 := HighValueCar.mk .legalPerson true 57500000 2024
    evalBankTurnoverTaxQuote .roCreditInstitution (mkCalendarFiscalYear 2026) .q1 (ymd 2026 3 31) largeObs bankRev =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 10000000000,
               cumulativeTaxExactBani := 400000000, taxDueExactBani := 400000000,
               nominalDeadline := some (ymd 2026 4 25), effectiveDeadline := some (ymd 2026 4 27),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalIcasTurnoverTaxQuote (.roLegalPerson false) oilProf (mkCalendarFiscalYear 2026) .q4
        [⟨50000000000, false⟩] [⟨.exciseOffsetRev, 10000000000, false⟩] [] none (some 0) =
      .value { regime := some .general, cumulativeTaxExactBani := 200000000, taxDueExactBani := 200000000,
               nominalDeadline := some (ymd 2027 6 25), effectiveDeadline := some (ymd 2027 6 25),
               imcaExemptArt45_21 := true, coveredByDoubleTaxTreaty := false,
               citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBuildingSpecialTaxQuote 2026 homeInd =
      .value { taxDueExactBani := 900000, nominalDeadline := ymd 2026 9 30,
               effectiveDeadline := ymd 2026 9 30, administration := stateBudgetAnafAdmin } ∧
    evalCarSpecialTaxQuote 2026 car24 =
      .value { taxDueExactBani := 180000, nominalDeadline := ymd 2026 12 31,
               effectiveDeadline := ymd 2026 12 31, administration := stateBudgetAnafAdmin } := by
  decide +kernel

/-!
## 10. Wave 3 Adversarial Audit Closure Regressions (`B1–B4` BLOCKERs & `D1–D8` BUGs, `decide +kernel`)
-/

/-- **Audit Closure `B1` (`Art. 46^1(4), (4^1)`)**: Q3 2025 bank at exactly `0.2%` market share with
    `100,000` H1 + `50,000` H2 (`150,000` YTD) and `2,000` prior H1 tax -> `4,000` cumulative, **Q3 due `2,000`**
    (NOT `6,000`!); omitting H2 split blocks instead of misapplying `4%` to YTD! -/
theorem check_B1_bank_q3_2025_split_base_and_prior_tax :
    let obsExact02Pct : List MarketShareObservation := [⟨200, 100000⟩]
    let h1 := { zeroBankTurnover with interestIncome := 100000 }
    let h2 := { zeroBankTurnover with interestIncome := 50000 }
    evalBankTurnoverTaxQuote .roCreditInstitution (mkCalendarFiscalYear 2025) .q3 (ymd 2025 9 30)
        obsExact02Pct h1 (some h2) (some 2000) =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 150000,
               cumulativeTaxExactBani := 4000, taxDueExactBani := 2000,
               nominalDeadline := some (ymd 2025 10 25), effectiveDeadline := some (ymd 2025 10 27),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBankTurnoverTaxQuote .roCreditInstitution (mkCalendarFiscalYear 2025) .q3 (ymd 2025 9 30)
        obsExact02Pct { zeroBankTurnover with interestIncome := 150000 } none (some 2000) =
      .blocked (.missing [.transitionalAct 460141]) := by
  decide +kernel

/-- **Audit Closure `B2` (`Art. 46^2(2), (4)`)**: Q2 ICAS on `300,000` cumulative base with `1,000`
    prior Q1 tax -> `1,500` cumulative, **Q2 due `500`** (NOT `1,500`!). -/
theorem check_B2_icas_q2_cumulative_subtraction :
    let prof : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    evalIcasTurnoverTaxQuote (.roLegalPerson false) prof (mkCalendarFiscalYear 2026) .q2
        [⟨300000, false⟩] [] [] none (some 1000) =
      .value { regime := some .general, cumulativeTaxExactBani := 1500, taxDueExactBani := 500,
               nominalDeadline := some (ymd 2026 7 25), effectiveDeadline := some (ymd 2026 7 27),
               imcaExemptArt45_21 := true, coveredByDoubleTaxTreaty := false,
               citDeductible := false, administration := stateBudgetAnafAdmin } := by
  decide +kernel

/-- **Audit Closure `B3` (`Art. 42(1)` & `Art. 46^2(3)`)**: Ordinary calendar FY 2026 Q4 ICAS deadline
    is verbatim **25 June 2027** (NOT 25 March 2027!), and modified FY `Jul 2026–Jun 2027` Q1 ends
    `2026-09-30` giving nominal **25 October 2026** (effective Monday `2026-10-26`, NOT 25 April 2026!). -/
theorem check_B3_icas_fiscal_year2026_q4_june_and_modified_fiscal_year_q1 :
    let mod26 := mkModifiedFiscalYear 2026 7 1 2027 7 1
    icasNominalDeadlineVerdict .general (mkCalendarFiscalYear 2026) .q4 none = .value (ymd 2027 6 25) ∧
    icasEffectiveDeadline .general (mkCalendarFiscalYear 2026) .q4 none = .value (ymd 2027 6 25) ∧
    icasNominalDeadlineVerdict .general mod26 .q1 none = .value (ymd 2026 10 25) ∧
    icasEffectiveDeadline .general mod26 .q1 none = .value (ymd 2026 10 26) ∧
    icasNominalDeadlineVerdict .general mod26 .q2 none = .value (ymd 2027 1 25) ∧
    icasNominalDeadlineVerdict .general mod26 .q3 none = .value (ymd 2027 4 25) ∧
    icasNominalDeadlineVerdict .foreignWithoutPermanentEstablishment mod26 .q4 none = .value (ymd 2027 7 25) := by
  decide +kernel

/-- **Audit Closure `B4` (`Art. 46^2(1^1)`)**: Active foreign non-PE supplier with confirmed Romanian nexus:
    - Omitting `foreignSupplies` (`none`) BLOCKS with `.missing [.transitionalAct 460201]` (NEVER quotes `0`!)
    - Explicitly documented empty ledger (`some []`) yields `0`
    - Qualifying `100,000` delivery (`some [...]`) yields `500`! -/
theorem check_B4_foreign_non_permanent_establishment_missing_vs_empty_ledger :
    let prof : IcasQuarterProfile :=
      { principalCaen := 4671, secondaryCaens := [], activeCaensInQuarter := [4671],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let st := IcasEntityStatus.foreignWithoutPermanentEstablishment true (some true)
    let supply : ForeignSupplyRecord := ⟨4671, 100000, true, false, false⟩
    evalIcasTurnoverTaxQuote st prof (mkCalendarFiscalYear 2026) .q1 [⟨999999, false⟩] [] [] none =
      .blocked (.missing [.transitionalAct 460201]) ∧
    evalIcasFromItems st prof (mkCalendarFiscalYear 2026) .q1 [⟨999999, false⟩] [] [] (some []) = .value 0 ∧
    evalIcasFromItems st prof (mkCalendarFiscalYear 2026) .q1 [] [] [] (some [supply]) = .value (500 : Rat) := by
  decide +kernel

/-- **Audit Closure `D1` (`Art. 46^1(1)` & `Art. 45(21)`)**:
    - Q3 FY 2026 bank quote with mismatched June 2025 reference date is rejected as `.conflict`!
    - Within modified FY `Jul 2028–Jun 2029`, September 2028 (Q1) IS inside `[2025-01-01, 2028-12-31]`
      and IMCA-exempt under `Art. 45(21)`, whereas March 2029 (Q3) waits for the act that would set a rate and
      is NOT IMCA-exempt! -/
theorem check_D1_bank_period_binding_and_modified_fiscal_year_window :
    let largeObs : List MarketShareObservation := [⟨500, 100000⟩]
    let rev := { zeroBankTurnover with interestIncome := 100000 }
    let mod28 := mkModifiedFiscalYear 2028 7 1 2029 7 1
    evalBankTurnoverTaxQuote .roCreditInstitution (mkCalendarFiscalYear 2026) .q3 (ymd 2025 6 30) largeObs rev =
      .blocked (.conflict 4601 3) ∧
    evalBankTurnoverTaxQuote .roCreditInstitution mod28 .q1 (ymd 2028 9 30) largeObs rev =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 100000,
               cumulativeTaxExactBani := 4000, taxDueExactBani := 4000,
               nominalDeadline := some (ymd 2028 10 25), effectiveDeadline := some (ymd 2028 10 25),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBankTurnoverTaxQuote .roCreditInstitution mod28 .q3 (ymd 2029 3 31) largeObs rev =
      .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod28 (some (ymd 2028 9 30)) = true ∧
    isExemptFromImcaArt45_21 .roCreditInstitution false mod28 (some (ymd 2029 3 31)) = false := by
  decide +kernel

/-- **Audit Closure `D2` (`Art. 46^2(1^5)` & `(1^3)`)**:
    - Empty active-CAEN list blocks when `priorQuarterActivity = none`, stays LIABLE ONLY in the ceasing
      quarter when `some .conductedQualifyingActivityInPriorQuarter` (`Art. 46^2(1^5)`), and exits (`none`)
      when `some .ceasedQualifyingActivityInPriorOrEarlierQuarter` or `some .neverHadQualifyingActivity`!
    - Listed-but-dormant secondary CAEN `0610` does NOT defeat `(1^3)` ancillary `4730` lubricant exemption! -/
theorem check_D2_icas_ceasing_quarter_and_dormant_secondary_caen :
    let emptyUnknown : IcasQuarterProfile :=
      { principalCaen := 4711, secondaryCaens := [], activeCaensInQuarter := [],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue,
        priorQuarterActivity := none }
    let emptyCeasing : IcasQuarterProfile :=
      { emptyUnknown with
          priorQuarterActivity := some .conductedQualifyingActivityInPriorQuarter,
          ceasedDuringPriorQuarter := some false }
    let emptySecondInactive : IcasQuarterProfile :=
      { emptyUnknown with priorQuarterActivity := some .ceasedQualifyingActivityInPriorOrEarlierQuarter }
    let emptyNeverLiable : IcasQuarterProfile :=
      { emptyUnknown with priorQuarterActivity := some .neverHadQualifyingActivity }
    let dormant0610 : IcasQuarterProfile :=
      { principalCaen := 4711, secondaryCaens := [4730, 610], activeCaensInQuarter := [4730],
        anreStatus := .unregulated, para1_sup3_Sales := .onlyListedAncillaryRevenue }
    let active0610 : IcasQuarterProfile := { dormant0610 with activeCaensInQuarter := [4730, 610] }
    evalIcasLiability (.roLegalPerson false) emptyUnknown (mkCalendarFiscalYear 2026) =
      .blocked (.missing [.transitionalAct 460215]) ∧
    evalIcasLiability (.roLegalPerson false) emptyCeasing (mkCalendarFiscalYear 2026) = .value (some .general) ∧
    evalIcasLiability (.roLegalPerson false) emptySecondInactive (mkCalendarFiscalYear 2026) = .value none ∧
    evalIcasLiability (.roLegalPerson false) emptyNeverLiable (mkCalendarFiscalYear 2026) = .value none ∧
    evalIcasLiability (.roLegalPerson false) dormant0610 (mkCalendarFiscalYear 2026) = .value none ∧
    evalIcasLiability (.roLegalPerson false) active0610 (mkCalendarFiscalYear 2026) = .value (some .general) := by
  decide +kernel

theorem check_D2_mid_quarter_cessation_no_extra_quarter :
    let stateAfterQ2MidStop := evalAdvanceIcasActivityState .neverHadQualifyingActivity true true
    let q3AfterMidQ2Stop : IcasQuarterProfile :=
      { principalCaen := 4711, secondaryCaens := [], activeCaensInQuarter := [],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue,
        priorQuarterActivity := some stateAfterQ2MidStop }
    let q3DirectOmitted : IcasQuarterProfile :=
      { q3AfterMidQ2Stop with
          priorQuarterActivity := some .conductedQualifyingActivityInPriorQuarter,
          ceasedDuringPriorQuarter := none }
    let q3DirectMidStop : IcasQuarterProfile :=
      { q3DirectOmitted with ceasedDuringPriorQuarter := some true }
    let q3DirectStillActiveThroughPrior : IcasQuarterProfile :=
      { q3DirectOmitted with ceasedDuringPriorQuarter := some false }
    stateAfterQ2MidStop = .ceasedQualifyingActivityInPriorOrEarlierQuarter ∧
    evalIcasLiability (.roLegalPerson false) q3AfterMidQ2Stop (mkCalendarFiscalYear 2026) = .value none ∧
    evalIcasCumulativeTax (.roLegalPerson false) q3AfterMidQ2Stop (mkCalendarFiscalYear 2026)
      ⟨100000, zeroIcasVs, 0, 0⟩ = .value 0 ∧
    evalIcasCumulativeTax (.roLegalPerson false) q3DirectOmitted (mkCalendarFiscalYear 2026)
      ⟨100000, zeroIcasVs, 0, 0⟩ = .blocked (.missing [.inputFact "prof_ceased_during_prior_quarter" []]) ∧
    evalIcasCumulativeTax (.roLegalPerson false) q3DirectMidStop (mkCalendarFiscalYear 2026)
      ⟨100000, zeroIcasVs, 0, 0⟩ = .value 0 ∧
    evalIcasCumulativeTax (.roLegalPerson false) q3DirectStillActiveThroughPrior (mkCalendarFiscalYear 2026)
      ⟨100000, zeroIcasVs, 0, 0⟩ = .value 500 ∧
    evalIcasFromItems (.roLegalPerson false) q3DirectOmitted (mkCalendarFiscalYear 2026) .q3
      [⟨100000, false⟩] [] [] = .blocked (.missing [.inputFact "prof_ceased_during_prior_quarter" []]) ∧
    evalIcasFromItems (.roLegalPerson false) q3DirectMidStop (mkCalendarFiscalYear 2026) .q3
      [⟨100000, false⟩] [] [] = .value 0 ∧
    evalIcasFromItems (.roLegalPerson false) q3DirectStillActiveThroughPrior (mkCalendarFiscalYear 2026) .q3
      [⟨100000, false⟩] [] [] = .value 500 := by
  decide +kernel

/-- **Audit Closure `D3` (`Art. 46^2(8)`)**: Mixed non-PE foreign supplier with `100,000` refining (`1920`)
    and `100,000` ANRE-licensed gas distribution (`3522`, `isAnreRegulated = true`) pays **500** (NOT `1,000`!). -/
theorem check_D3_foreign_anre_regulated_exclusion :
    let prof : IcasQuarterProfile :=
      { principalCaen := 1920, secondaryCaens := [3522], activeCaensInQuarter := [1920, 3522],
        anreStatus := .mixedRegulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let st := IcasEntityStatus.foreignWithoutPermanentEstablishment true (some true)
    let supplies : List ForeignSupplyRecord :=
      [⟨1920, 100000, true, false, false⟩, ⟨3522, 100000, true, false, true⟩]
    evalIcasFromItems st prof (mkCalendarFiscalYear 2026) .q1 [] [] [] (some supplies) = .value (500 : Rat) := by
  decide +kernel

/-- **Audit Closure `D4` (`Art. 46^2(2), (7)`)**:
    - An asset with `includedInIndicatorI = false` contributes ONLY to `A` (`20,000`), NEVER also to `I` (`100,000`)!
    - A January 2027 asset CANNOT be deducted in Q1 2026 (`recordedOrAcquiredDay ≤ periodEndDay`)! -/
theorem check_D4_asset_mutual_exclusion_and_period_end :
    let prof : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let dualFlagAsset : IcasAssetRecord := ⟨ymd 2025 3 1, true, false, 100000, 20000, false⟩
    let jan2027Asset : IcasAssetRecord := ⟨ymd 2027 1 15, true, false, 500000, 0, true⟩
    computeIndicatorI (ymd 2025 1 1) (ymd 2026 3 31) [dualFlagAsset] = 0 ∧
    computeIndicatorA (ymd 2025 1 1) (ymd 2026 3 31) [dualFlagAsset] = 20000 ∧
    evalIcasFromItems (.roLegalPerson false) prof (mkCalendarFiscalYear 2026) .q1
        [⟨200000, false⟩] [] [dualFlagAsset] = .value (900 : Rat) ∧
    evalIcasFromItems (.roLegalPerson false) prof (mkCalendarFiscalYear 2026) .q1
        [⟨200000, false⟩] [] [jan2027Asset] = .value (1000 : Rat) := by
  decide +kernel

/-- **Audit Closure `D5` (`OG nr. 3/2025 Art. III(2), IV`)**: Straddling modified FY `2024-07-01..2025-06-30`:
    - `priorScopeOg3 = yes` identifies governing regime `Art. 18^3` through FY end (`some .priorArt18s3Og3`),
      blocking calculation ONLY on `.missing [.historicalText 1803 0]` (NOT `.outOfScope 1803`!).
    - `priorScopeOg3 = no` owes no tax and has no deadline (NEVER claims `og_3_2025` is missing!), also in a year that
      began in 2024 and was extended into 2026. The modified year that starts on 1 July 2025 owes `Art. 46^2`. -/
theorem check_D5_og3_2025_straddling_transition :
    let prof : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let mod24 := mkModifiedFiscalYear 2024 7 1 2025 7 1
    evalIcasLiability (.roLegalPerson false) prof mod24 =
      .ask .priorScopeOg3 (.value (some .priorArt18s3Og3)) (.value none) ∧
    evalIcasTurnoverTaxQuote (.roLegalPerson false) prof mod24 .q3 [⟨100000, false⟩] [] [] none (some 0) =
      .ask .priorScopeOg3
        (.blocked (.missing [.historicalText 1803 0]))
        (.value { regime := none, cumulativeTaxExactBani := 0, taxDueExactBani := 0,
                  nominalDeadline := none, effectiveDeadline := none,
                  imcaExemptArt45_21 := false, coveredByDoubleTaxTreaty := false,
                  citDeductible := false, administration := stateBudgetAnafAdmin }) ∧
    evalIcasLiability (.roLegalPerson false) prof (mkModifiedFiscalYear 2024 7 1 2026 2 1) =
      .ask .priorScopeOg3 (.value (some .priorArt18s3Og3)) (.value none) ∧
    evalIcasLiability (.roLegalPerson false) prof (mkModifiedFiscalYear 2025 7 1 2026 7 1) =
      .value (some .general) := by
  decide +kernel

/-- **Audit Closure `D6` (`Art. 46^2(11)` & `Art. 45(21^1)`)**: Early voluntary disposal of an asset with
    `10,000` deducted when original raw base was `-12,000` (restoring moves it to `-2,000`) yields **0**
    clawback under `.floorAtZero` (NOT `50`!) for BOTH `Art. 46^2(11)` and surviving `Art. 45(21^1)`! -/
theorem check_D6_retention_clawback_recalculation :
    icasAssetRetentionClawback 96 12 (-12000) 10000 .voluntaryDisposal .floorAtZero = .value 0 ∧
    icasAssetRetentionClawback 96 12 (-5000) 10000 .voluntaryDisposal .floorAtZero = .value (25 : Rat) ∧
    icasAssetRetentionClawback 96 12 20000 10000 .voluntaryDisposal .floorAtZero = .value (50 : Rat) ∧
    evalRetentionClawback true 96 12 (-12000) 10000 .voluntaryDisposal .floorAtZero =
      .value { breached := true, clawbackExactBani := 0, consequence := some art45Para21s1Consequence } := by
  decide +kernel

/-- **Audit Closure `D7` (`Art. 46^2(19)` + `CPF Art. 75` + `CPC Art. 181`)**: Guarantee execution
    requires BOTH `declaredUnpaidTaxBani > 0` AND strict expiry of the 30-free-day working-day-rolled
    grace period (`due = 2026-07-25` -> `graceLastDay = 2026-08-25 = due + 31`):
    NEVER `true` on `dueDay`, on `graceLastDay` (`due + 31`), or when `declaredUnpaidTaxBani = 0`! -/
theorem check_D7_guarantee_execution_30_day_grace :
    let due := ymd 2026 7 25
    icasGuaranteeExecutionGraceLastDay due = .value (due + 31) ∧
    evalIcasGuaranteeExecuted due due 50000 none = .value false ∧
    evalIcasGuaranteeExecuted due (due + 31) 50000 none = .value false ∧
    evalIcasGuaranteeExecuted due (due + 32) 50000 none = .value true ∧
    evalIcasGuaranteeExecuted due (due + 32) 0 none = .value false ∧
    evalIcasGuaranteeExecuted due (due + 40) 50000 (some (due + 31)) = .value false ∧
    evalIcasGuaranteeExecuted due (due + 40) 50000 (some (due + 32)) = .value true := by
  decide +kernel

/-- **Audit Closure `D8` (`Art. 500^2(a)`)**: Building special tax uses the local tax authority's
    *communicated* taxable value (`3.0M` communicated vs `3.1M` Art. 457 -> **450,000** bani, NOT `540,000`!),
    and cleanly BLOCKS with `.missing [.transitionalAct 50002]` when the communicated value is absent! -/
theorem check_D8_building_communicated_notice_value :
    let rawBuilding := evalSoleOwnedBuilding .individual true true true 310000000 none
    let notice : LocalBuildingNotification :=
      { hasIssuingAuthorityName := true, hasTaxpayerIdentification := true,
        hasNotificationSubject := true, communicatedTaxableValueBani := 300000000,
        hasAuthorizedSignatureAndStamp := true, communicatedDay := ymd 2026 5 15,
        transmittedToAnaf := true }
    let notifiedBuilding := rawBuilding.withNotification notice
    evalBuildingSpecialTaxQuote 2026 rawBuilding = .blocked (.missing [.transitionalAct 50002]) ∧
    evalBuildingSpecialTaxQuote 2026 notifiedBuilding =
      .value { taxDueExactBani := 450000, nominalDeadline := ymd 2026 9 30,
               effectiveDeadline := ymd 2026 9 30, administration := stateBudgetAnafAdmin } ∧
    evalBuildingSpecialTaxQuote 2026 rawBuilding (some 300000000) =
      .value { taxDueExactBani := 450000, nominalDeadline := ymd 2026 9 30,
               effectiveDeadline := ymd 2026 9 30, administration := stateBudgetAnafAdmin } := by
  decide +kernel

/-- **Wave 3 V2 Final Closure (`B1`, `B2`, `D2`, `D7`, Bank Q4 deadline)**: verifies ALL 5 Astra recheck
    counterexamples simultaneously in the Lean kernel:
    - **`B1` (missing prior & modified FY split across New Year)**: Q3 2025 omitting `priorQuartersTaxBani`
      blocks `.missing [.transitionalAct 460104]`; April 2025–March 2026 modified FY in Q4 (`2026-03-31`)
      with `100,000` Apr–Jun (`2%`) + `100,000` Jul–Mar (`4%`, i.e. `50k` Jul–Dec + `50k` Jan–Mar) and
      `some 4000` prior tax yields `6,000` cumulative and `2,000` due (NOT `8,000 / 4,000`!).
    - **`B2` (ICAS Q2–Q4 missing prior)**: Q2 ICAS omitting `priorQuartersTaxBani` blocks
      `.missing [.transitionalAct 460204]`; explicit `some 0` computes `1,500` due; `some 1000` gives `500` due.
    - **`D2` (consecutive inactive quarters)**: Q1 active -> Q2 ceasing quarter (`500` due) -> Q3 second
      consecutive inactive quarter (`evalAdvanceIcasActivityState`) yields `regime := none` and **`0` due** (NOT `500`!).
    - **`D7` (historical guarantee execution)**: recorded payment on `due + 31` evaluated on `due` or
      `due + 30` returns `false`; evaluated on `due + 31` returns `true`!
    - **Bank Q4 deadline (`Art. 46^1(3)(b)`)**: July 2025–June 2026 modified FY Q4 gives verbatim
      `25 March 2027` (NOT `25 September 2026`!). -/
theorem check_case2_B1_B2_D2_D7_bankQ4_closed :
    let obsExact02Pct : List MarketShareObservation := [⟨200, 100000⟩]
    let h1 := { zeroBankTurnover with interestIncome := 100000 }
    let h2Q3 := { zeroBankTurnover with interestIncome := 50000 }
    let t2026Q4 := { zeroBankTurnover with interestIncome := 50000 }
    let modApr25 := mkModifiedFiscalYear 2025 4 1 2026 4 1
    let modJul25 := mkModifiedFiscalYear 2025 7 1 2026 7 1
    let activeOilProf : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let stateAfterQ1 := evalAdvanceIcasActivityState .neverHadQualifyingActivity true
    let stateAfterQ2 := evalAdvanceIcasActivityState stateAfterQ1 false
    let q2CeasingProf : IcasQuarterProfile :=
      { principalCaen := 4711, secondaryCaens := [], activeCaensInQuarter := [],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue,
        priorQuarterActivity := some stateAfterQ1,
        ceasedDuringPriorQuarter := some false }
    let q3SecondInactiveProf : IcasQuarterProfile :=
      { q2CeasingProf with priorQuarterActivity := some stateAfterQ2 }
    let due := ymd 2026 7 25
    -- B1: Q3 missing prior blocks; Apr 2025–Mar 2026 Q4 retains calendar-period split -> 6,000 cumulative, 2,000 due
    evalBankTurnoverTaxQuote .roCreditInstitution (mkCalendarFiscalYear 2025) .q3 (ymd 2025 9 30)
        obsExact02Pct h1 (some h2Q3) none =
      .blocked (.missing [.transitionalAct 460104]) ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obsExact02Pct h1 (some h2Q3) (some 4000) (some t2026Q4) (some obsExact02Pct) =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 200000,
               cumulativeTaxExactBani := 6000, taxDueExactBani := 2000,
               nominalDeadline := some (ymd 2027 3 25), effectiveDeadline := some (ymd 2027 3 25),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obsExact02Pct { zeroBankTurnover with interestIncome := 200000 } none (some 4000)
        (some t2026Q4) (some obsExact02Pct) =
      .blocked (.missing [.transitionalAct 460141]) ∧
    -- B2: ICAS Q2 omitting prior blocks; explicit `some 0` computes cleanly
    evalIcasTurnoverTaxQuote (.roLegalPerson false) activeOilProf (mkCalendarFiscalYear 2026) .q2
        [⟨300000, false⟩] [] [] none none =
      .blocked (.missing [.transitionalAct 460204]) ∧
    evalIcasTurnoverTaxQuote (.roLegalPerson false) activeOilProf (mkCalendarFiscalYear 2026) .q2
        [⟨300000, false⟩] [] [] none (some 0) =
      .value { regime := some .general, cumulativeTaxExactBani := 1500, taxDueExactBani := 1500,
               nominalDeadline := some (ymd 2026 7 25), effectiveDeadline := some (ymd 2026 7 27),
               imcaExemptArt45_21 := true, coveredByDoubleTaxTreaty := false,
               citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    -- D2: Q2 ceasing quarter -> 500 due; Q3 second consecutive inactive quarter -> 0 due!
    evalIcasTurnoverTaxQuote (.roLegalPerson false) q2CeasingProf (mkCalendarFiscalYear 2026) .q2
        [⟨100000, false⟩] [] [] none (some 0) =
      .value { regime := some .general, cumulativeTaxExactBani := 500, taxDueExactBani := 500,
               nominalDeadline := some (ymd 2026 7 25), effectiveDeadline := some (ymd 2026 7 27),
               imcaExemptArt45_21 := true, coveredByDoubleTaxTreaty := false,
               citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalIcasTurnoverTaxQuote (.roLegalPerson false) q3SecondInactiveProf (mkCalendarFiscalYear 2026) .q3
        [⟨100000, false⟩] [] [] none (some 500) =
      .value { regime := none, cumulativeTaxExactBani := 0, taxDueExactBani := 0,
               nominalDeadline := none, effectiveDeadline := none,
               imcaExemptArt45_21 := false, coveredByDoubleTaxTreaty := false,
               citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    -- D7: Payment recorded on day 32 (after 30-free-day grace day 31) evaluated historically on dueDay / day 31 -> false; on day 32 -> true
    evalIcasGuaranteeExecuted due due 50000 (some (due + 32)) = .value false ∧
    evalIcasGuaranteeExecuted due (due + 31) 50000 (some (due + 32)) = .value false ∧
    evalIcasGuaranteeExecuted due (due + 32) 50000 (some (due + 32)) = .value true ∧
    -- Bank Q4 deadline: verbatim Art. 46^1(3)(b) 25 March of year following FY end (NOT 25 Sep 2026!)
    bankTaxNominalDeadlineForFiscalYear modJul25 .q4 = ymd 2027 3 25 ∧
    bankTaxNominalDeadlineForFiscalYear modJul25 .q4 ≠ ymd 2026 9 25 ∧
    bankTaxEffectiveDeadlineForFiscalYear modJul25 .q4 = .value (ymd 2027 3 25) := by
  decide +kernel

/-- **Wave 3 V3 Final Closure (`B1` — Cross-Year Modified FY `2025 -> 2026` Market-Share Switch)**:
    Verifies ALL Astra V2 counterexamples on April 2025–March 2026 (`100k` Apr–Jun, `50k` Jul–Dec, `50k` Jan–Mar)
    and July 2025–June 2026 (`50k` Jul–Dec, `50k` Jan–Mar) in the Lean kernel:
    1. `0.20% (2024) -> 0.10% (2025)`: Dec Q3 cumulative `4,000` -> Mar Q4 **`5,000` cumulative, `1,000` Q4 due**
    2. `0.10% (2024) -> 0.20% (2025)`: Dec Q3 cumulative `3,000` -> Mar Q4 **`5,000` cumulative, `2,000` Q4 due**
    3. `0.20% (2024) -> 0.20% (2025)`: Dec Q3 cumulative `4,000` -> Mar Q4 **`6,000` cumulative, `2,000` Q4 due**
    4. Missing `followingYearTurnover`, `priorCalendarYearObs` (`none` or `some []`), or `h2_2025Turnover` blocks cleanly!
    5. July 2025–June 2026 Q3 (`2026-03-31`) splits `H2 2025` (`priorCalendarYearObs`) + `2026` (`priorYearObs`) without needing `h2_2025Turnover`! -/
theorem check_case3_bank_cross_year_market_share_switch :
    let obs020 : List MarketShareObservation := [⟨200, 100000⟩] -- 0.20% (>= 0.2% -> 4%)
    let obs010 : List MarketShareObservation := [⟨100, 100000⟩] -- 0.10% (<  0.2% -> 2%)
    let tH1 := { zeroBankTurnover with interestIncome := 100000 }
    let tH2 := { zeroBankTurnover with interestIncome := 50000 }
    let t26 := { zeroBankTurnover with interestIncome := 50000 }
    let modApr25 := mkModifiedFiscalYear 2025 4 1 2026 4 1
    let modJul25 := mkModifiedFiscalYear 2025 7 1 2026 7 1
    -- December Q3 cumulative checks feeding into March Q4:
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q3 (ymd 2025 12 31)
        obs020 tH1 (some tH2) (some 2000) =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 150000,
               cumulativeTaxExactBani := 4000, taxDueExactBani := 2000,
               nominalDeadline := some (ymd 2026 1 25), effectiveDeadline := some (ymd 2026 1 26),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q3 (ymd 2025 12 31)
        obs010 tH1 (some tH2) (some 2000) =
      .value { appliedRate := some bankRate2Pct, taxableBaseExactBani := 150000,
               cumulativeTaxExactBani := 3000, taxDueExactBani := 1000,
               nominalDeadline := some (ymd 2026 1 25), effectiveDeadline := some (ymd 2026 1 26),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    -- Case 1: 0.20% (2024) -> 0.10% (2025), prior 4,000 -> 5,000 cumulative, 1,000 Q4 due
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs010 tH1 (some tH2) (some 4000) (some t26) (some obs020) =
      .value { appliedRate := some bankRate2Pct, taxableBaseExactBani := 200000,
               cumulativeTaxExactBani := 5000, taxDueExactBani := 1000,
               nominalDeadline := some (ymd 2027 3 25), effectiveDeadline := some (ymd 2027 3 25),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    -- Case 2: 0.10% (2024) -> 0.20% (2025), prior 3,000 -> 5,000 cumulative, 2,000 Q4 due
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs020 tH1 (some tH2) (some 3000) (some t26) (some obs010) =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 200000,
               cumulativeTaxExactBani := 5000, taxDueExactBani := 2000,
               nominalDeadline := some (ymd 2027 3 25), effectiveDeadline := some (ymd 2027 3 25),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    -- Case 3: 0.20% (2024) -> 0.20% (2025), prior 4,000 -> 6,000 cumulative, 2,000 Q4 due
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs020 tH1 (some tH2) (some 4000) (some t26) (some obs020) =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 200000,
               cumulativeTaxExactBani := 6000, taxDueExactBani := 2000,
               nominalDeadline := some (ymd 2027 3 25), effectiveDeadline := some (ymd 2027 3 25),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    -- Case 4: Missing followingYearTurnover, priorCalendarYearObs (none / empty), or h2_2025Turnover -> .blocked
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs010 tH1 (some tH2) (some 4000) none (some obs020) =
      .blocked (.missing [.transitionalAct 460101]) ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs010 tH1 (some tH2) (some 4000) (some t26) none =
      .blocked (.missing [.transitionalAct 4601]) ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs010 tH1 (some tH2) (some 4000) (some t26) (some []) =
      .blocked (.missing [.transitionalAct 4601]) ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modApr25 .q4 (ymd 2026 3 31)
        obs010 tH1 none (some 4000) (some t26) (some obs020) =
      .blocked (.missing [.transitionalAct 460141]) ∧
    -- Case 5: July 2025–June 2026 Q3 (H2 2025 + 2026 only, no H1 2025 split needed):
    evalBankTurnoverTaxQuote .roCreditInstitution modJul25 .q3 (ymd 2026 3 31)
        obs010 tH2 none (some 2000) (some t26) (some obs020) =
      .value { appliedRate := some bankRate2Pct, taxableBaseExactBani := 100000,
               cumulativeTaxExactBani := 3000, taxDueExactBani := 1000,
               nominalDeadline := some (ymd 2026 4 25), effectiveDeadline := some (ymd 2026 4 27),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modJul25 .q3 (ymd 2026 3 31)
        obs020 tH2 none (some 1000) (some t26) (some obs010) =
      .value { appliedRate := some bankRate4Pct, taxableBaseExactBani := 100000,
               cumulativeTaxExactBani := 3000, taxDueExactBani := 2000,
               nominalDeadline := some (ymd 2026 4 25), effectiveDeadline := some (ymd 2026 4 27),
               imcaExemptArt45_21 := true, citDeductible := false, administration := stateBudgetAnafAdmin } ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modJul25 .q3 (ymd 2026 3 31)
        obs020 tH2 none (some 1000) none (some obs010) =
      .blocked (.missing [.transitionalAct 460101]) ∧
    evalBankTurnoverTaxQuote .roCreditInstitution modJul25 .q3 (ymd 2026 3 31)
        obs020 tH2 none (some 1000) (some t26) none =
      .blocked (.missing [.transitionalAct 4601]) := by
  decide +kernel

/-- `Art. 46^1(1) lit. b)-c)` in a modified fiscal year that runs over 1 January 2027 or 1 January 2028: each calendar
    year keeps the rate of its own preceding-year market share.
    - July 2026–June 2027, `50,000` bani in 2026 and `100,000` bani in 2027, share `0.20%` in 2025 and `0.10%` in 2026: `4%`
      of the 2026 turnover and `2%` of the 2027 turnover (`2,000 + 2,000`); with `0.10%` and then `0.20%`, `2%` and then
      `4%` (`1,000 + 4,000`). The two amounts differ, so exchanged rates would give other totals.
    - The turnover of the second calendar year and the market share of the first are asked for.
    - A fiscal year whose taxed part covers two 1 Januaries is outside the rule. -/
theorem bankTax_cross_year_reads_market_share_of_each_calendar_year :
    let obs020 : List MarketShareObservation := [⟨200, 100000⟩]
    let obs010 : List MarketShareObservation := [⟨100, 100000⟩]
    let half := { zeroBankTurnover with interestIncome := 50000 }
    let full := { zeroBankTurnover with interestIncome := 100000 }
    let mod26 := mkModifiedFiscalYear 2026 7 1 2027 7 1
    let mod27 := mkModifiedFiscalYear 2027 7 1 2028 7 1
    let marchTax := fun fy day obs following prior =>
      (evalBankQuarterlyTax .roCreditInstitution fy .q3 day obs half none (some 0) following prior).map
        (·.cumulativeTaxExactBani)
    marchTax mod26 (ymd 2027 3 31) obs010 (some full) (some obs020) = .value 4000 ∧
    marchTax mod26 (ymd 2027 3 31) obs020 (some full) (some obs010) = .value 5000 ∧
    marchTax mod26 (ymd 2027 3 31) obs020 (some full) (some obs020) = .value 6000 ∧
    marchTax mod27 (ymd 2028 3 31) obs010 (some full) (some obs010) = .value 3000 ∧
    marchTax mod26 (ymd 2027 3 31) obs020 none (some obs020) = .blocked (.missing [.transitionalAct 460101]) ∧
    marchTax mod26 (ymd 2027 3 31) obs020 (some half) none = .blocked (.missing [.transitionalAct 4601]) ∧
    evalBankQuarterlyTax .roCreditInstitution (mkModifiedFiscalYear 2025 7 1 2027 7 1) .q4 (ymd 2027 6 30) obs020
      half none (some 0) (some half) (some obs020) = .blocked (.outOfScope 46102) := by
  decide +kernel

/-- **Merged-Estate Audit Closure BLOCKER 2 (`CPF Art. 155(2)` — December 25 Central-Tax Pullback to Dec 21)**:
    For modified FY `Sep 2026 – Aug 2027`, Q1 ends `2026-11-30` with nominal due date `2026-12-25`.
    Because both `Art. 46^1` bank turnover tax and `Art. 46^2` ICAS are central-budget liabilities
    administered by ANAF, `CPF Art. 155(2)` pulls any 25-December due date BACK to `prevWorkingDay (ymd y 12 21)`:
    - `Sep 2026 – Aug 2027` Q1: returns **`2026-12-21`** (Monday, NOT `2026-12-28`!) for BOTH Bank and ICAS
      (direct deadline functions AND `evalBankTurnoverTaxQuote` / `evalIcasTurnoverTaxQuote`).
    - `Sep 2025 – Aug 2026` Q1 (`2025-12-21` is Sunday): pulls back to Friday **`2025-12-19`**!
    - Modified FY Q4 with `annualCitReturnDay = some (ymd 2026 12 25)`: pulls back to **`2026-12-21`**! -/
theorem merged_dec25_pullback_dec21 :
    let modSep26 := mkModifiedFiscalYear 2026 9 1 2027 9 1
    let modSep25 := mkModifiedFiscalYear 2025 9 1 2026 9 1
    let obs020 : List MarketShareObservation := [⟨200, 100000⟩]
    let rev := { zeroBankTurnover with interestIncome := 100000 }
    let oilProf : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    bankTaxNominalDeadlineForFiscalYear modSep26 .q1 = ymd 2026 12 25 ∧
    bankTaxEffectiveDeadlineForFiscalYear modSep26 .q1 = .value (ymd 2026 12 21) ∧
    bankTaxEffectiveDeadlineForFiscalYear modSep26 .q1 ≠ .value (ymd 2026 12 28) ∧
    icasNominalDeadlineVerdict .general modSep26 .q1 none = .value (ymd 2026 12 25) ∧
    icasEffectiveDeadline .general modSep26 .q1 none = .value (ymd 2026 12 21) ∧
    icasEffectiveDeadline .general modSep26 .q1 none ≠ .value (ymd 2026 12 28) ∧
    icasEffectiveDeadline .foreignWithoutPermanentEstablishment modSep26 .q1 none = .value (ymd 2026 12 21) ∧
    bankTaxEffectiveDeadlineForFiscalYear modSep25 .q1 = .value (ymd 2025 12 19) ∧
    icasEffectiveDeadline .general modSep25 .q1 none = .value (ymd 2025 12 19) ∧
    icasEffectiveDeadline .general (mkModifiedFiscalYear 2025 7 1 2026 7 1) .q4 (some (ymd 2026 12 25)) =
      .value (ymd 2026 12 21) ∧
    verdictBind (evalBankTurnoverTaxQuote .roCreditInstitution modSep26 .q1 (ymd 2026 11 30) obs020 rev)
      (fun q => .value (q.nominalDeadline, q.effectiveDeadline)) =
      .value (ymd 2026 12 25, ymd 2026 12 21) ∧
    verdictBind (evalIcasTurnoverTaxQuote (.roLegalPerson false) oilProf modSep26 .q1
        [⟨100000, false⟩] [] [] none none none (some (ymd 2025 9 1)))
      (fun q => .value (q.nominalDeadline, q.effectiveDeadline)) =
      .value (some (ymd 2026 12 25), some (ymd 2026 12 21)) := by
  decide +kernel

/-- **Merged-Estate Audit Closure BLOCKER 3 (`CPF Art. 75` + `CPC Art. 181(1) pct. 2` — ICAS Guarantee Free Days)**:
    Starting `2026-03-02`, under `CPF Art. 75` + `CPC Art. 181(1) pct. 2` & `(2)` free-day calculation
    (`base + (n + 1)` rolled via `CpfBridge.evalNextWorkingDayVerdict`):
    - Both 15-day guarantee obligations (`Art. 46^2(18)` constitution & `Art. 46^2(20)` replenishment)
      expire on **`2026-03-18`** (NOT `2026-03-17`!).
    - The 30-day nonpayment grace period (`Art. 46^2(19)`) expires on **`2026-04-02`**: payment on
      `2026-04-02` is STILL TIMELY (`evalIcasGuaranteeExecuted = .value false`), and guarantee execution is
      permitted starting **`2026-04-03`** (`evalIcasGuaranteeExecuted = .value true`)!
    - A free-day deadline landing on a weekend (`2026-03-05 + 16 = Sat 2026-03-21`) rolls forward to
      Monday **`2026-03-23`**, and dates outside `2025–2032` holiday coverage block cleanly!
    - A registration on 31 December 2029, the last possible day of `Art. 46^2`, still has its deadline
      (`2030-01-16`), and one on 1 January 2030 or later has none. -/
theorem merged_icas_guarantee_cpc_free_days :
    let start := ymd 2026 3 2
    evalIcasGuaranteeConstitutionDeadline start = .value (ymd 2026 3 18) ∧
    evalIcasGuaranteeConstitutionDeadline start ≠ .value (ymd 2026 3 17) ∧
    evalIcasGuaranteeReplenishDeadline start = .value (ymd 2026 3 18) ∧
    evalIcasGuaranteeReplenishDeadline start ≠ .value (ymd 2026 3 17) ∧
    icasGuaranteeExecutionGraceLastDay start = .value (ymd 2026 4 2) ∧
    icasGuaranteeExecutionGraceLastDay start ≠ .value (ymd 2026 4 1) ∧
    evalIcasGuaranteeExecuted start (ymd 2026 4 2) 50000 none = .value false ∧
    evalIcasGuaranteeExecuted start (ymd 2026 4 2) 50000 (some (ymd 2026 4 2)) = .value false ∧
    evalIcasGuaranteeExecuted start (ymd 2026 4 3) 50000 (some (ymd 2026 4 2)) = .value false ∧
    evalIcasGuaranteeExecuted start (ymd 2026 4 3) 50000 none = .value true ∧
    evalIcasGuaranteeExecuted start (ymd 2026 4 3) 50000 (some (ymd 2026 4 3)) = .value true ∧
    evalIcasGuaranteeConstitutionDeadline (ymd 2026 3 5) = .value (ymd 2026 3 23) ∧
    evalIcasGuaranteeConstitutionDeadline (ymd 2029 12 31) = .value (ymd 2030 1 16) ∧
    evalIcasGuaranteeConstitutionDeadline (ymd 2030 1 1) = .blocked (.outOfScope 4602) ∧
    evalIcasGuaranteeConstitutionDeadline (ymd 2030 3 4) = .blocked (.outOfScope 4602) ∧
    evalIcasGuaranteeReplenishDeadline (ymd 2033 1 1) = .blocked (.missing [.historicalText 139 1]) ∧
    evalIcasGuaranteeExecuted (ymd 2033 1 1) (ymd 2033 3 1) 50000 none =
      .blocked (.missing [.historicalText 139 1]) := by
  decide +kernel

/-- **G15 Closure (`Art. 500^1(1) lit. a)` items 1–5 & `Art. 500^2(a)`)**:
    A formally defective local tax notification (`!note.isFormallyValid` — missing issuing authority name,
    taxpayer identity, subject, or signature/stamp) attached via `withNotification` MUST NOT strip the
    missing-evidence block or certify `4,500 lei` (`450,000` bani):
    - `evalBuildingSpecialTax` and `evalBuildingSpecialTaxQuote` block with `blockerInvalidLocalTaxNotification`
    - Missing any single mandatory element (issuer, identity, subject, or signature) blocks cleanly
    - A formally valid notification (`isFormallyValid = true`) still certifies `450,000` bani (`4,500 lei`). -/
theorem check_G15_defective_local_tax_notification_rejected :
    let home := evalSoleOwnedBuilding .individual true true true 300000000
    let defectiveAll : LocalBuildingNotification := ⟨false, false, false, 300000000, false, ymd 2026 4 1, false⟩
    let validNote : LocalBuildingNotification := ⟨true, true, true, 300000000, true, ymd 2026 4 1, true⟩
    let missingSig : LocalBuildingNotification := { validNote with hasAuthorizedSignatureAndStamp := false }
    let missingIssuer : LocalBuildingNotification := { validNote with hasIssuingAuthorityName := false }
    defectiveAll.isFormallyValid = false ∧
    evalBuildingSpecialTax 2026 home = .blocked (.missing [.transitionalAct 50002]) ∧
    evalBuildingSpecialTax 2026 (home.withNotification defectiveAll) = .blocked blockerInvalidLocalTaxNotification ∧
    evalBuildingSpecialTaxQuote 2026 (home.withNotification defectiveAll) = .blocked blockerInvalidLocalTaxNotification ∧
    evalBuildingSpecialTax 2026 (home.withNotification missingSig) = .blocked blockerInvalidLocalTaxNotification ∧
    evalBuildingSpecialTax 2026 (home.withNotification missingIssuer) = .blocked blockerInvalidLocalTaxNotification ∧
    validNote.isFormallyValid = true ∧
    evalBuildingSpecialTax 2026 (home.withNotification validNote) = .value 450000 ∧
    -- G15 V2 closure: supplying defective notice's 3m value as optional override STILL blocks!
    -- Only a replacement formally valid notification clears `localNotificationInvalid`.
    evalBuildingSpecialTax 2026 (home.withNotification defectiveAll) (some defectiveAll.communicatedTaxableValueBani) =
      .blocked blockerInvalidLocalTaxNotification ∧
    evalBuildingSpecialTaxQuote 2026 (home.withNotification defectiveAll) (some defectiveAll.communicatedTaxableValueBani) =
      .blocked blockerInvalidLocalTaxNotification ∧
    evalBuildingSpecialTax 2026 ((home.withNotification defectiveAll).withNotification validNote) = .value 450000 := by
  decide +kernel

/-! ## 9. Single-Record Certified Calculations (Art. 46^1, Art. 46^2, Title X^1) -/

/-- Input record for `Art. 46^1` bank turnover tax calculation (zero defaults). -/
structure Art46s1BankTurnoverFacts where
  entity : BankEntityKind
  fiscalYear : FiscalYear
  quarter : Quarter
  referenceDay : Day
  priorYearObservations : List MarketShareObservation
  completePriorYearMean : Option Bool
  turnover : BankTurnoverComponents
  secondHalfSplitTurnover : Option BankTurnoverComponents
  priorQuartersTaxExactBani : Option Rat
  followingYearTurnover : Option BankTurnoverComponents
  priorCalendarYearObservations : Option (List MarketShareObservation)
deriving DecidableEq, Repr

/-- Single-record `Art. 46^1` bank turnover tax calculation refusing a modified fiscal year of a credit institution
    (`isBankWithNonCalendarFiscalYear`) and enforcing quarter-end reference dates, observation bounds, complete-mean confirmation, and split-base period consistency before delegating
    to `evalBankTurnoverTaxQuote`. -/
def evalArt46s1BankTurnoverTax (f : Art46s1BankTurnoverFacts) : Verdict BankTaxQuote :=
  let qEnd := (fiscalYearQuarterBounds f.fiscalYear f.quarter).2
  if f.referenceDay < bankWindowStart || qEnd < bankWindowStart then
    .blocked (.beforeCoverage bankWindowStart)
  else if isBankWithNonCalendarFiscalYear f.entity f.fiscalYear then
    .blocked (.outOfScope 46102)
  else if f.referenceDay != qEnd then
    .blocked (.conflict 4601 46013)
  else
    let allObs := f.priorYearObservations ++ f.priorCalendarYearObservations.getD []
    let badObs : Bool :=
      allObs.any (fun o => o.sectorTotalNetAssetsBani == 0 || o.sectorTotalNetAssetsBani < o.bankNetAssetsBani)
    let isSplitPeriod : Bool :=
      decide (f.fiscalYear.startDay < ymd 2025 7 1 ∧ ymd 2025 7 1 ≤ f.referenceDay)
    let needsMarketShare : Bool := f.entity.inScope && decide (ymd 2025 7 1 ≤ f.referenceDay)
    if badObs then
      .blocked (.conflict 4601 4601)
    else if f.secondHalfSplitTurnover.isSome && !isSplitPeriod then
      .blocked (.conflict 4601 460141)
    else if needsMarketShare && f.completePriorYearMean.isNone then
      let missing : List FactKey :=
        (if f.priorYearObservations.isEmpty then [.inputFact "f_prior_year_observations" []] else []) ++
        [.inputFact "f_complete_prior_year_mean" []]
      .blocked (.missing missing)
    else if needsMarketShare && f.completePriorYearMean == some false then
      .blocked (.missing [.transitionalAct 4601])
    else
      match evalBankTurnoverTaxQuote f.entity f.fiscalYear f.quarter f.referenceDay f.priorYearObservations
        f.turnover f.secondHalfSplitTurnover f.priorQuartersTaxExactBani f.followingYearTurnover
        f.priorCalendarYearObservations with
      | .blocked (.missing [.transitionalAct 4601]) =>
          let key :=
            if f.priorYearObservations.isEmpty then "f_prior_year_observations"
            else "f_prior_calendar_year_observations"
          .blocked (.missing [.inputFact key []])
      | .blocked (.missing [.transitionalAct 460104]) =>
          .blocked (.missing [.inputFact "f_prior_quarters_tax_lei" []])
      | .blocked (.missing [.transitionalAct 460101]) =>
          .blocked (.missing [
            .inputFact "f_following_year_turnover_interest_income_lei" [],
            .inputFact "f_following_year_turnover_dividend_income_lei" [],
            .inputFact "f_following_year_turnover_fee_commission_income_lei" [],
            .inputFact "f_following_year_turnover_derecognition_non_fvtpl_net_lei" [],
            .inputFact "f_following_year_turnover_held_for_trading_net_lei" [],
            .inputFact "f_following_year_turnover_mandatorily_fvtpl_net_lei" [],
            .inputFact "f_following_year_turnover_designated_fvtpl_net_lei" [],
            .inputFact "f_following_year_turnover_hedge_accounting_net_lei" [],
            .inputFact "f_following_year_turnover_fx_differences_net_lei" [],
            .inputFact "f_following_year_turnover_non_financial_derecognition_net_lei" [],
            .inputFact "f_following_year_turnover_other_operating_income_lei" []
          ])
      | .blocked (.missing [.transitionalAct 460141]) =>
          .blocked (.missing [
            .inputFact "f_second_half_split_turnover_interest_income_lei" [],
            .inputFact "f_second_half_split_turnover_dividend_income_lei" [],
            .inputFact "f_second_half_split_turnover_fee_commission_income_lei" [],
            .inputFact "f_second_half_split_turnover_derecognition_non_fvtpl_net_lei" [],
            .inputFact "f_second_half_split_turnover_held_for_trading_net_lei" [],
            .inputFact "f_second_half_split_turnover_mandatorily_fvtpl_net_lei" [],
            .inputFact "f_second_half_split_turnover_designated_fvtpl_net_lei" [],
            .inputFact "f_second_half_split_turnover_hedge_accounting_net_lei" [],
            .inputFact "f_second_half_split_turnover_fx_differences_net_lei" [],
            .inputFact "f_second_half_split_turnover_non_financial_derecognition_net_lei" [],
            .inputFact "f_second_half_split_turnover_other_operating_income_lei" []
          ])
      | other => other

/-- Input record for `Art. 46^2` ICAS oil & gas turnover tax calculation (zero defaults). -/
structure Art46s2IcasTurnoverFacts where
  entityStatus : IcasEntityStatus
  profile : IcasQuarterProfile
  fiscalYear : FiscalYear
  quarter : Quarter
  vtLines : List IcasVtLine
  vsLines : List IcasVsLine
  assets : List IcasAssetRecord
  foreignSupplies : Option (List ForeignSupplyRecord)
  priorQuartersTaxExactBani : Option Rat
  annualCitReturnDay : Option Day
  modifiedFiscalYearStartDay : Option Day
  mixedPolicy : Option Para1s3MixedPolicy
  negativeBasePolicy : NegativeBasePolicy
deriving DecidableEq, Repr

/-- Single-record `Art. 46^2` ICAS turnover tax calculation enforcing ANRE regulated-vs-unregulated
    revenue consistency (an entity declared unregulated has no regulated revenue, while `Art. 46^2(8)` asks a mixed entity
    only to leave out the regulated elements it has, not to have revenue of both kinds) and `Vs ≤ VT` exclusion bounds before delegating to `evalIcasTurnoverTaxQuote`. -/
def evalArt46s2IcasTurnoverTax (f : Art46s2IcasTurnoverFacts) : Verdict IcasTaxQuote :=
  let periodEndDay := (fiscalYearQuarterBounds f.fiscalYear f.quarter).2
  if periodEndDay < icasFirstCoveredDay then
    .blocked (.beforeCoverage icasFirstCoveredDay)
  else
    let hasPosReg : Bool := f.vtLines.any (fun l => l.energyRegulated && 0 < l.amountBani)
    let badAnre : Bool :=
      match f.profile.anreStatus with
      | .unregulated => hasPosReg
      | .mixedRegulated | .exclusivelyRegulated => false
    let hasNegativeLine : Bool :=
      f.vtLines.any (fun l => decide (l.amountBani < 0)) ||
      f.vsLines.any (fun l => decide (l.amountBani < 0))
    let unregVt : Bani :=
      match f.entityStatus, f.foreignSupplies with
      | .foreignWithoutPermanentEstablishment _ _, some supplies => foreignNonPermanentEstablishmentVtBani supplies
      | _, _ => sumVtLines f.vtLines
    let unregVs : Bani := sumVsLines f.vsLines
    let regVt : Bani := (f.vtLines.filter (·.energyRegulated)).foldr (fun l acc => l.amountBani + acc) 0
    let regVs : Bani := (f.vsLines.filter (·.energyRegulated)).foldr (fun l acc => l.amountBani + acc) 0
    let unregVsExceedsVt : Bool :=
      match f.entityStatus, f.foreignSupplies with
      | .foreignWithoutPermanentEstablishment _ _, none => false
      | _, _ => decide (unregVt < unregVs)
    let badVsExceedsVt : Bool := hasNegativeLine || unregVsExceedsVt || decide (regVt < regVs)
    if badAnre then
      .blocked (.conflict 4602 4602)
    else if badVsExceedsVt then
      .blocked (.conflict 4602 46022)
    else
      match evalIcasTurnoverTaxQuote f.entityStatus f.profile f.fiscalYear f.quarter
        f.vtLines f.vsLines f.assets f.foreignSupplies f.priorQuartersTaxExactBani
        f.annualCitReturnDay f.modifiedFiscalYearStartDay f.mixedPolicy f.negativeBasePolicy with
      | .blocked (.missing [.transitionalAct 460201]) =>
          let key :=
            match f.entityStatus with
            | .foreignWithPermanentEstablishment none =>
                "f_entity_status_foreign_with_permanent_establishment_supplies_in_or_from_romania"
            | .foreignWithoutPermanentEstablishment _ none =>
                "f_entity_status_foreign_without_permanent_establishment_supplies_in_or_from_romania"
            | _ => "f_foreign_supplies"
          .blocked (.missing [.inputFact key []])
      | .blocked (.missing [.transitionalAct 460215]) =>
          let key :=
            if f.profile.priorQuarterActivity.isNone then "f_profile_prior_quarter_activity"
            else "f_profile_ceased_during_prior_quarter"
          .blocked (.missing [.inputFact key []])
      | .blocked (.missing [.transitionalAct 460202]) =>
          .blocked (.missing [.inputFact "f_modified_fiscal_year_start_date" []])
      | .blocked (.missing [.transitionalAct 460204]) =>
          .blocked (.missing [.inputFact "f_prior_quarters_tax_lei" []])
      | .blocked (.missing [.transitionalAct 4202]) =>
          .blocked (.missing [.inputFact "f_annual_cit_return_date" []])
      | other => other

/-- Input record for `Arts. 500^1-500^3` high-value residential building special tax (no proof fields, zero defaults). -/
structure Art500s1BuildingTaxFacts where
  taxYear : Nat
  ownerKind : TitleXs1TaxpayerKind
  locatedInRomania : Bool
  isResidentialArt453f : Bool
  ownedOnDec31PriorYear : Bool
  taxableValueArt457Bani : Nat
  communicatedTaxableValueBani : Option Nat
  noticeValid : Option Bool
  shareNum : Nat
  shareDen : Nat
deriving DecidableEq, Repr

/-- Certified output for `Arts. 500^1-500^3` high-value residential building special tax. -/
structure Art500s1BuildingTaxResult where
  appliedRate : Option Rat
  thresholdBani : Nat
  taxDueExactBani : Rat
  nominalDeadline : Day
  effectiveDeadline : Day
  administration : TaxAdministration
deriving DecidableEq, Repr

/-- Single-record `Arts. 500^1-500^3` high-value building special tax calculation:
    validates ownership share bounds (`0 < shareDen`, `shareNum ≤ shareDen`), assessed-vs-communicated
    value consistency, and local-notice verification before certifying `appliedRate` and `thresholdBani`. -/
def evalArt500s1BuildingTax (f : Art500s1BuildingTaxFacts) : Verdict Art500s1BuildingTaxResult :=
  if f.taxYear < titleXs1FirstCoveredYear then
    .blocked titleXs1BeforeCoverage
  else if hShare : 0 < f.shareDen ∧ f.shareNum ≤ f.shareDen then
    let rateOpt : Option Rat :=
      match titleXs1RateForYear f.taxYear with
      | .value r => some r.toRat
      | _ => none
    match f.ownerKind with
    | .legalPerson =>
        let b : HighValueBuilding := {
          ownerKind := .legalPerson
          locatedInRomania := f.locatedInRomania
          isResidentialArt453f := f.isResidentialArt453f
          ownedOnDec31PriorYear := f.ownedOnDec31PriorYear
          taxableValueArt457Bani := f.taxableValueArt457Bani
          communicatedTaxableValueBani := f.communicatedTaxableValueBani
          shareNum := f.shareNum
          shareDen := f.shareDen
          shareDen_pos := hShare.1
          share_le_one := hShare.2
          localNotificationInvalid := false }
        (evalBuildingSpecialTaxQuote f.taxYear b).map fun q =>
          { appliedRate := rateOpt
            thresholdBani := buildingLuxuryThresholdBani
            taxDueExactBani := q.taxDueExactBani
            nominalDeadline := q.nominalDeadline
            effectiveDeadline := q.effectiveDeadline
            administration := q.administration }
    | .individual =>
        let inScopeCandidate : Bool :=
          f.locatedInRomania && f.isResidentialArt453f && f.ownedOnDec31PriorYear && 0 < f.shareNum
        let aboveThresholdHint : Bool :=
          decide (buildingLuxuryThresholdBani < f.taxableValueArt457Bani) ||
          f.communicatedTaxableValueBani.any (fun v => decide (buildingLuxuryThresholdBani < v))
        let noticeConflict : Option Blocker :=
          match f.noticeValid, f.communicatedTaxableValueBani with
          | some true, none => some (.missing [.inputFact "f_communicated_taxable_value_lei" []])
          | some true, some commVal =>
              if f.taxableValueArt457Bani > 0 && f.taxableValueArt457Bani != commVal then
                some (.conflict 50001 50002)
              else none
          | none, some commVal =>
              if f.taxableValueArt457Bani > 0 && f.taxableValueArt457Bani != commVal then
                some (.conflict 50001 50002)
              else if inScopeCandidate && aboveThresholdHint then
                some (.missing [.inputFact "f_notice_valid" []])
              else none
          | none, none =>
              if inScopeCandidate && aboveThresholdHint then
                some (.missing [.inputFact "f_communicated_taxable_value_lei" [], .inputFact "f_notice_valid" []])
              else none
          | some false, _ => none
        match noticeConflict with
        | some b => .blocked b
        | none =>
            let assessed :=
              match f.noticeValid, f.communicatedTaxableValueBani with
              | some true, some commVal => commVal
              | _, _ => f.taxableValueArt457Bani
            let b : HighValueBuilding := {
              ownerKind := .individual
              locatedInRomania := f.locatedInRomania
              isResidentialArt453f := f.isResidentialArt453f
              ownedOnDec31PriorYear := f.ownedOnDec31PriorYear
              taxableValueArt457Bani := assessed
              communicatedTaxableValueBani := f.communicatedTaxableValueBani
              shareNum := f.shareNum
              shareDen := f.shareDen
              shareDen_pos := hShare.1
              share_le_one := hShare.2
              localNotificationInvalid := f.noticeValid == some false }
            match evalBuildingSpecialTaxQuote f.taxYear b with
            | .blocked (.missing [.transitionalAct 50002]) =>
                .blocked (.missing [.inputFact "f_communicated_taxable_value_lei" []])
            | v =>
                v.map fun q =>
                  { appliedRate := rateOpt
                    thresholdBani := buildingLuxuryThresholdBani
                    taxDueExactBani := q.taxDueExactBani
                    nominalDeadline := q.nominalDeadline
                    effectiveDeadline := q.effectiveDeadline
                    administration := q.administration }
  else
    .blocked (.conflict 50001 50003)

/-- Input record for `Arts. 500^1-500^3` high-value passenger car special tax (zero defaults). -/
structure Art500s1CarTaxFacts where
  taxYear : Nat
  car : HighValueCar
deriving DecidableEq, Repr

/-- Certified output for `Arts. 500^1-500^3` high-value passenger car special tax. -/
structure Art500s1CarTaxResult where
  withinFiveYearWindow : Bool
  appliedRate : Option Rat
  thresholdBani : Nat
  taxDueExactBani : Rat
  nominalDeadline : Day
  effectiveDeadline : Day
  administration : TaxAdministration
deriving DecidableEq, Repr

/-- Single-record `Arts. 500^1-500^3` high-value passenger car special tax calculation certifying
    the 5-year handover window, applied rate, statutory threshold, tax due, and deadlines. -/
def evalArt500s1CarTax (f : Art500s1CarTaxFacts) : Verdict Art500s1CarTaxResult :=
  let rateOpt : Option Rat :=
    match titleXs1RateForYear f.taxYear with
    | .value r => some r.toRat
    | _ => none
  (evalCarSpecialTaxQuote f.taxYear f.car).map fun q =>
    { withinFiveYearWindow := carWithinFiveYearWindow f.car.handoverYear f.taxYear
      appliedRate := rateOpt
      thresholdBani := carLuxuryThresholdBani
      taxDueExactBani := q.taxDueExactBani
      nominalDeadline := q.nominalDeadline
      effectiveDeadline := q.effectiveDeadline
      administration := q.administration }

theorem banks_icas_luxury_wrappers_sanity :
    let bankBase : Art46s1BankTurnoverFacts := {
      entity := .roCreditInstitution, fiscalYear := mkCalendarFiscalYear 2026,
      quarter := .q1, referenceDay := ymd 2026 3 31,
      priorYearObservations := [{ bankNetAssetsBani := 100, sectorTotalNetAssetsBani := 1000 }],
      completePriorYearMean := some true, turnover := zeroBankTurnover,
      secondHalfSplitTurnover := none, priorQuartersTaxExactBani := none,
      followingYearTurnover := none, priorCalendarYearObservations := none
    }
    let bldgBase : Art500s1BuildingTaxFacts := {
      taxYear := 2026, ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
      ownedOnDec31PriorYear := true, taxableValueArt457Bani := 300000000,
      communicatedTaxableValueBani := some 300000000, noticeValid := some true,
      shareNum := 1, shareDen := 1
    }
    evalArt500s1BuildingTax { bldgBase with shareNum := 3, shareDen := 2 } =
      .blocked (.conflict 50001 50003) ∧
    evalArt500s1BuildingTax { bldgBase with
      taxableValueArt457Bani := 200000000, communicatedTaxableValueBani := some 350000000,
      noticeValid := none } = .blocked (.conflict 50001 50002) ∧
    evalArt500s1BuildingTax { bldgBase with
      taxableValueArt457Bani := 0, communicatedTaxableValueBani := some 350000000,
      noticeValid := none } = .blocked (.missing [.inputFact "f_notice_valid" []]) ∧
    (evalArt500s1BuildingTax bldgBase).map (fun r => (r.thresholdBani, r.taxDueExactBani)) =
      .value (250000000, 450000) ∧
    (evalArt500s1CarTax {
      taxYear := 2026
      car := { ownerKind := .individual, registeredInRomania := true,
               acquisitionValueBani := 47500000, handoverYear := 2025 }
    }).map (fun r => (r.withinFiveYearWindow, r.thresholdBani, r.taxDueExactBani)) =
      .value (true, 37500000, 90000) ∧
    evalArt46s1BankTurnoverTax { bankBase with referenceDay := ymd 2026 3 15 } =
      .blocked (.conflict 4601 46013) ∧
    evalArt46s1BankTurnoverTax { bankBase with
      priorYearObservations := [{ bankNetAssetsBani := 200, sectorTotalNetAssetsBani := 100 }] } =
      .blocked (.conflict 4601 4601) ∧
    let icasProf : IcasQuarterProfile := {
      principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
      anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue,
      priorQuarterActivity := some .conductedQualifyingActivityInPriorQuarter
    }
    evalArt46s2IcasTurnoverTax {
      entityStatus := .roLegalPerson false
      profile := icasProf
      fiscalYear := mkCalendarFiscalYear 2026, quarter := .q1
      vtLines := [{ amountBani := 100000, energyRegulated := false }]
      vsLines := [{ kind := .nonTaxableArt23_24, amountBani := 150000, energyRegulated := false }]
      assets := [], foreignSupplies := none, priorQuartersTaxExactBani := none
      annualCitReturnDay := none, modifiedFiscalYearStartDay := none
      mixedPolicy := none, negativeBasePolicy := .floorAtZero
    } = .blocked (.conflict 4602 46022) := by
  decide +kernel

/-- The public calculations of `Art. 46^1` and `Art. 46^2` around the last days of `OUG nr. 54/2026 art. 10 alin. (1)
    pct. 1-2`: the first quarters of 2027 and 2028 are taxed (`4%` and `2%` of 1,000 lei, `0.5%` of 1,000 lei); the first
    quarter of 2029 has no bank rate, no bank deadline and is outside `Art. 46^2`. -/
theorem bank_and_icas_turnover_taxes_follow_the_last_day_of_the_law :
    let turnover := { zeroBankTurnover with interestIncome := 100000 }
    let bank := fun (y : Nat) (netAssets : Nat) => (evalArt46s1BankTurnoverTax {
      entity := .roCreditInstitution, fiscalYear := mkCalendarFiscalYear y,
      quarter := .q1, referenceDay := ymd y 3 31,
      priorYearObservations := [⟨netAssets, 100000⟩], completePriorYearMean := some true, turnover := turnover,
      secondHalfSplitTurnover := none, priorQuartersTaxExactBani := none,
      followingYearTurnover := none, priorCalendarYearObservations := none }).map (·.taxDueExactBani)
    let icas := fun (y : Nat) => (evalArt46s2IcasTurnoverTax {
      entityStatus := .roLegalPerson false
      profile := { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
                   anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
      fiscalYear := mkCalendarFiscalYear y, quarter := .q1
      vtLines := [{ amountBani := 100000, energyRegulated := false }], vsLines := []
      assets := [], foreignSupplies := none, priorQuartersTaxExactBani := none
      annualCitReturnDay := none, modifiedFiscalYearStartDay := none
      mixedPolicy := none, negativeBasePolicy := .floorAtZero }).map (·.taxDueExactBani)
    bank 2026 500 = .value 4000 ∧ bank 2027 500 = .value 4000 ∧ bank 2028 500 = .value 4000 ∧
    bank 2026 100 = .value 2000 ∧ bank 2027 100 = .value 2000 ∧ bank 2028 100 = .value 2000 ∧
    bank 2029 500 = .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) ∧
    bank 2029 100 = .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) ∧
    evalBankTaxEffectiveDeadline 2028 .q4 = .value (ymd 2029 3 26) ∧
    evalBankTaxEffectiveDeadline 2029 .q1 =
      .blocked (.pendingAct "creditInstitutionTurnoverTaxRate" (ymd 2029 1 1)) ∧
    icas 2026 = .value 500 ∧ icas 2027 = .value 500 ∧ icas 2028 = .value 500 ∧
    icas 2029 = .blocked (.outOfScope 4602) := by
  decide +kernel

/-- A credit institution cannot choose a financial year other than the calendar year (`Legea nr. 82/1991 art. 27
    alin. (3)-(4)`): whatever its figures are, a modified fiscal year is refused. -/
theorem creditInstitution_modifiedFiscalYear_refused (entity : BankEntityKind) (fiscalYear : FiscalYear) (refDay : Day)
    (obs : List MarketShareObservation) (c : BankTurnoverComponents)
    (hScope : entity.inScope = true) (hModified : fiscalYear.isModified = true) (hCovered : bankWindowStart ≤ refDay) :
    evalBankTurnoverTax entity fiscalYear refDay obs c = .blocked (.outOfScope 46102) := by
  have h : ¬ refDay < bankWindowStart := Int.not_lt.mpr hCovered
  simp [evalBankTurnoverTax, isBankWithNonCalendarFiscalYear, hScope, hModified, h]

/-- The public bank tax on both sides of its limits: the turnover of April-June 2028 belongs to the second calendar
    quarter and is due on 25 July 2028, the same turnover in a fiscal year July 2027-June 2028 is refused, and a company
    that is no credit institution owes nothing and has no declaration day, whatever its fiscal year is. -/
theorem bankTurnoverTax_calendar_years_and_scope :
    let turnover := { zeroBankTurnover with interestIncome := 10000000 }
    let bank := fun (entity : BankEntityKind) (fiscalYear : FiscalYear) (quarter : Quarter) =>
      evalArt46s1BankTurnoverTax {
        entity := entity, fiscalYear := fiscalYear, quarter := quarter, referenceDay := ymd 2028 6 30,
        priorYearObservations := [⟨200, 100000⟩], completePriorYearMean := some true, turnover := turnover,
        secondHalfSplitTurnover := none, priorQuartersTaxExactBani := some 0,
        followingYearTurnover := some turnover, priorCalendarYearObservations := some [⟨200, 100000⟩] }
    let modified := mkModifiedFiscalYear 2027 7 1 2028 7 1
    (bank .roCreditInstitution (mkCalendarFiscalYear 2028) .q2).map
        (fun q => (q.taxDueExactBani, q.nominalDeadline, q.effectiveDeadline)) =
      .value (400000, some (ymd 2028 7 25), some (ymd 2028 7 25)) ∧
    bank .roCreditInstitution modified .q4 = .blocked (.outOfScope 46102) ∧
    bank .foreignCreditInstitutionBranch modified .q4 = .blocked (.outOfScope 46102) ∧
    (bank .nonCreditInstitution (mkCalendarFiscalYear 2028) .q2).map
        (fun q => (q.appliedRate, q.taxDueExactBani, q.nominalDeadline, q.effectiveDeadline)) =
      .value (none, 0, none, none) ∧
    (bank .nonCreditInstitution modified .q4).map
        (fun q => (q.appliedRate, q.taxDueExactBani, q.nominalDeadline, q.effectiveDeadline)) =
      .value (none, 0, none, none) := by
  decide +kernel

/-- The public oil and gas tax at the limits of its facts:
    - a modified year that closes on 31 December 2029 is taxed and one that closes in January 2030 is not
      (`Art. 46^2(10)`);
    - depreciation counts for assets bought from the first day of the modified year that started in 2025: with 1 July 2025
      an asset of August 2026 lowers 500 lei to 450 lei, and the opening day of a later year is refused (`Art. 46^2(2)`);
    - a mixed operator leaves out the regulated elements it has, here an investment, without regulated revenue
      (`Art. 46^2(8)`), and an operator declared unregulated has no regulated revenue. -/
theorem icasTurnoverTax_closing_day_cutoff_and_mixed_operator :
    let profile : IcasQuarterProfile :=
      { principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
        anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue }
    let facts : Art46s2IcasTurnoverFacts := {
      entityStatus := .roLegalPerson false, profile := profile
      fiscalYear := mkModifiedFiscalYear 2028 7 1 2029 7 1, quarter := .q1
      vtLines := [⟨10000000, false⟩], vsLines := [], assets := [], foreignSupplies := none
      priorQuartersTaxExactBani := none, annualCitReturnDay := none, modifiedFiscalYearStartDay := some (ymd 2025 7 1)
      mixedPolicy := none, negativeBasePolicy := .floorAtZero }
    let due := fun f => (evalArt46s2IcasTurnoverTax f).map (·.taxDueExactBani)
    let machine : IcasAssetRecord := ⟨ymd 2026 8 1, true, false, 0, 1000000, false⟩
    let mixed : Art46s2IcasTurnoverFacts := { facts with
      fiscalYear := mkCalendarFiscalYear 2027
      profile := { profile with activeCaensInQuarter := [610, 3522], anreStatus := .mixedRegulated } }
    due { facts with fiscalYear := mkModifiedFiscalYear 2028 7 1 2030 1 1 } = .value 50000 ∧
    due { facts with fiscalYear := mkModifiedFiscalYear 2028 7 1 2030 2 1 } = .blocked (.outOfScope 4602) ∧
    due { facts with assets := [machine] } = .value 45000 ∧
    due { facts with assets := [machine], modifiedFiscalYearStartDay := some (ymd 2028 7 1) } =
      .blocked (.conflict 4602 460202) ∧
    icasIaCutoffDay (mkModifiedFiscalYear 2028 7 1 2029 7 1) (some (ymd 2025 12 31)) = .value (ymd 2025 12 31) ∧
    icasIaCutoffDay (mkModifiedFiscalYear 2028 7 1 2029 7 1) (some (ymd 2026 1 1)) = .blocked (.conflict 4602 460202) ∧
    icasIaCutoffDay (mkModifiedFiscalYear 2028 7 1 2029 7 1) (some (ymd 2024 12 31)) = .blocked (.conflict 4602 460202) ∧
    due { mixed with assets := [⟨ymd 2027 2 1, true, true, 1000000, 0, true⟩] } = .value 50000 ∧
    due { mixed with vtLines := [⟨10000000, false⟩, ⟨4000000, true⟩] } = .value 50000 ∧
    due { mixed with vtLines := [⟨4000000, true⟩] } = .value 0 ∧
    due { mixed with profile := profile, vtLines := [⟨10000000, false⟩, ⟨4000000, true⟩] } =
      .blocked (.conflict 4602 4602) := by
  decide +kernel

/-- `Art. 46^2(3) lit. b)`: the fourth quarter is due on the day of the annual return and no later than the last day of
    that return. Calendar 2028: 15 March 2029 stays, 28 September 2029 becomes 25 June. Fiscal year July 2026-June 2027:
    a return of 23 December 2027 is after the 21 December of `CPF Art. 155(2)` and does not move it. -/
theorem icas_fourth_quarter_ends_with_the_annual_return :
    let due := fun (fiscalYear : FiscalYear) (filed : Day) =>
      icasEffectiveDeadline .general fiscalYear .q4 (some filed)
    let modified := mkModifiedFiscalYear 2026 7 1 2027 7 1
    due (mkCalendarFiscalYear 2028) (ymd 2029 3 15) = .value (ymd 2029 3 15) ∧
    due (mkCalendarFiscalYear 2028) (ymd 2029 6 25) = .value (ymd 2029 6 25) ∧
    due (mkCalendarFiscalYear 2028) (ymd 2029 9 28) = .value (ymd 2029 6 25) ∧
    due modified (ymd 2027 12 20) = .value (ymd 2027 12 20) ∧
    due modified (ymd 2027 12 21) = .value (ymd 2027 12 21) ∧
    due modified (ymd 2027 12 23) = .value (ymd 2027 12 21) := by
  decide +kernel

/-- `Art. 46^2(13)` binds the companies of `(1^1)`, which make supplies in or from Romania. -/
theorem icas_fiscal_representative_needs_supplies_in_romania :
    let answer := evalIcasRequiresFiscalRepresentative
    answer (.foreignWithoutPermanentEstablishment false (some true)) = .value (some true) ∧
    answer (.foreignWithoutPermanentEstablishment false (some false)) = .value none ∧
    answer (.foreignWithoutPermanentEstablishment false none) = .blocked (.missing
      [.inputFact "a_foreign_without_permanent_establishment_supplies_in_or_from_romania" []]) ∧
    answer (.foreignWithoutPermanentEstablishment true (some true)) = .value (some false) ∧
    answer (.foreignWithoutPermanentEstablishment true (some false)) = .value none ∧
    answer (.foreignWithoutPermanentEstablishment true none) = .value (some false) ∧
    answer (.foreignWithPermanentEstablishment none) = .value none ∧
    answer (.roLegalPerson false) = .value none := by
  decide

theorem title_iis1_xs1_missing_facts_examples :
    let bankBase : Art46s1BankTurnoverFacts := {
      entity := .roCreditInstitution, fiscalYear := mkCalendarFiscalYear 2026,
      quarter := .q2, referenceDay := ymd 2026 6 30,
      priorYearObservations := [{ bankNetAssetsBani := 100, sectorTotalNetAssetsBani := 1000 }],
      completePriorYearMean := none, turnover := zeroBankTurnover,
      secondHalfSplitTurnover := none, priorQuartersTaxExactBani := none,
      followingYearTurnover := none, priorCalendarYearObservations := none }
    let icasProf : IcasQuarterProfile := {
      principalCaen := 610, secondaryCaens := [], activeCaensInQuarter := [610],
      anreStatus := .unregulated, para1_sup3_Sales := .noListedAncillaryRevenue,
      priorQuarterActivity := some .conductedQualifyingActivityInPriorQuarter }
    let bldgBase : Art500s1BuildingTaxFacts := {
      taxYear := 2026, ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
      ownedOnDec31PriorYear := true, taxableValueArt457Bani := 300000000,
      communicatedTaxableValueBani := none, noticeValid := none, shareNum := 1, shareDen := 1 }
    evalArt46s1BankTurnoverTax bankBase =
      .blocked (.missing [.inputFact "f_complete_prior_year_mean" []]) ∧
    evalArt46s1BankTurnoverTax { bankBase with priorYearObservations := [] } =
      .blocked (.missing [.inputFact "f_prior_year_observations" [], .inputFact "f_complete_prior_year_mean" []]) ∧
    evalArt46s1BankTurnoverTax { bankBase with completePriorYearMean := some false } =
      .blocked (.missing [.transitionalAct 4601]) ∧
    evalArt46s1BankTurnoverTax { bankBase with completePriorYearMean := some true } =
      .blocked (.missing [.inputFact "f_prior_quarters_tax_lei" []]) ∧
    evalArt46s2IcasTurnoverTax {
      entityStatus := .roLegalPerson false, profile := icasProf,
      fiscalYear := mkCalendarFiscalYear 2026, quarter := .q2,
      vtLines := [{ amountBani := 100000, energyRegulated := false }], vsLines := [],
      assets := [], foreignSupplies := none, priorQuartersTaxExactBani := none,
      annualCitReturnDay := none, modifiedFiscalYearStartDay := none,
      mixedPolicy := none, negativeBasePolicy := .floorAtZero
    } = .blocked (.missing [.inputFact "f_prior_quarters_tax_lei" []]) ∧
    evalArt500s1BuildingTax bldgBase =
      .blocked (.missing [.inputFact "f_communicated_taxable_value_lei" [], .inputFact "f_notice_valid" []]) := by
  decide +kernel

end RoFiscal.Articles.TitleIIs1_Xs1
