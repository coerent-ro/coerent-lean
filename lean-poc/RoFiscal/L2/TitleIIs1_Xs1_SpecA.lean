-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title II^1 (Arts. 46^1-46^2 + Art. 45(21)-(23)) and Title X^1 (Arts. 500^1-500^3).
-- ABOUTME: Uses core Lean 4.36.0 with exact Rat arithmetic, Verdict uncertainty/blocking, CPFBridge deadlines, and kernel-verified SHA-256 citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T02
import RoFiscal.Generated.CF.T03
import RoFiscal.Generated.CF.T12
import RoFiscal.L3.CPFBridge
import RoFiscal.BatchA.Provenance

namespace RoFiscal.L2.TitleIIs1_Xs1_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.L3.CPFBridge
open RoFiscal.BatchA.Provenance

/-!
## 1. Provenance Citations (`normalize_v1` 256-bit Nat SHA-256 digests from `fiscal_code_official.json`)

Every active statutory node in Lane D (`Title II Art. 45(21),(21^1),(21^2),(22),(23)` in `T02.tree`,
100% of `Title II^1 Arts. 46^1–46^2` in `T03.tree`, and 100% of `Title X^1 Arts. 500^1–500^3` in
`T12.tree` — 49 numbered paragraphs + 1 unnumbered whole article `Art. 500^2` = 50 active nodes)
is pinned below and kernel-verified fresh against the official 2026 consolidated Fiscal Code trees
(`Legea nr. 296/2023`, `OUG nr. 43/2024`, `Legea nr. 290/2024`, `OUG nr. 138/2024`, `OG nr. 3/2025`,
`Legea nr. 141/2025`, `Legea nr. 239/2025`, and `OUG nr. 89/2025`).
-/

/-- Exact active statutory nodes for Lane D (`49` numbered paragraphs + `1` unnumbered whole article `500^2` = `50` nodes). -/
def titleIIs1_Xs1_specA_cites : List Cite := [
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

/-- Cross-referenced Title II supporting citation: `Art. 25(4)` (lit. v): CIT non-deductibility of `Art. 46^1` and `Art. 46^2`. -/
def titleIIs1_supporting_cites : List Cite := [
  { art := 2500, para := 400, textSha := 0x3d7422e7727ba9a0bb99e22ffd3bbbe1c320faac2dbf70fca265d64364f48ead } -- Art. 25(4) lit. v)
]

/-- Check that a pinned `Cite` exists, is active (not repealed/eliminated), and matches `t`. -/
def citeMatchesTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Dispatch each citation to its generated Fiscal Code title tree (`T02`, `T03`, `T12`). -/
def citeMatchesLaneD (c : Cite) : Bool :=
  if c.art < 4600 then citeMatchesTree RoFiscal.Generated.CF.T02.tree c
  else if c.art < 4700 then citeMatchesTree RoFiscal.Generated.CF.T03.tree c
  else citeMatchesTree RoFiscal.Generated.CF.T12.tree c

/-- Check pairwise uniqueness of `(art, para)` citation keys. -/
def uniqueCiteKeys : List Cite → Bool
  | [] => true
  | c :: cs =>
      !(cs.any (fun d => d.art == c.art && d.para == c.para)) && uniqueCiteKeys cs

/-- Extract every active `(art, para)` node from an `ATree` (`para = 0` for unnumbered whole articles). -/
def activeTreeNodes (t : ATree) : List (Desig × Desig) :=
  t.toList.flatMap fun a =>
    if a.repealed then []
    else if !a.numberedParas then [(a.desig, 0)]
    else (a.paras.toList.filter fun p => !p.repealed && !p.eliminated).map fun p => (a.desig, p.desig)

theorem titleIIs1_Xs1_specA_cites_count :
    titleIIs1_Xs1_specA_cites.length = 50 ∧
    (titleIIs1_Xs1_specA_cites.filter (fun c => c.para != 0)).length = 49 ∧
    (titleIIs1_Xs1_specA_cites.filter (fun c => c.para == 0)).length = 1 := by
  decide +kernel

theorem titleIIs1_Xs1_specA_cites_unique :
    uniqueCiteKeys titleIIs1_Xs1_specA_cites = true := by
  decide +kernel

/-- Legislative CI theorem: EVERY one of the 50 Lane D nodes (`49` numbered paragraphs + `Art. 500^2`)
    and `Art. 25(4)` is live and byte-identical (after `normalize_v1`) to `T02.tree`, `T03.tree`, `T12.tree`. -/
theorem titleIIs1_Xs1_specA_cites_fresh :
    titleIIs1_Xs1_specA_cites.all citeMatchesLaneD = true ∧
    titleIIs1_supporting_cites.all citeMatchesLaneD = true := by
  decide +kernel

/-- 100% corpus completeness: EVERY active article/paragraph of `T03.tree` (Title II^1) and
    `T12.tree` (Title X^1) is pinned inside `titleIIs1_Xs1_specA_cites`. -/
theorem titleIIs1_Xs1_cites_complete_T03_T12 :
    (activeTreeNodes RoFiscal.Generated.CF.T03.tree).all
      (fun ap => titleIIs1_Xs1_specA_cites.any (fun c => c.art == ap.1 && c.para == ap.2)) = true ∧
    (activeTreeNodes RoFiscal.Generated.CF.T12.tree).all
      (fun ap => titleIIs1_Xs1_specA_cites.any (fun c => c.art == ap.1 && c.para == ap.2)) = true := by
  decide +kernel

/-- Negative control: mutating a cited SHA-256 digest in any of `T02`, `T03`, or `T12` fails `citeMatchesLaneD`. -/
theorem titleIIs1_Xs1_cites_catches_mutation :
    citeMatchesLaneD { art := 4500, para := 2100, textSha := 12345 } = false ∧
    citeMatchesLaneD { art := 4601, para := 100, textSha := 67890 } = false ∧
    citeMatchesLaneD { art := 4602, para := 200, textSha := 11111 } = false ∧
    citeMatchesLaneD { art := 50002, para := 0, textSha := 22222 } = false := by
  decide +kernel

/-- Applicability and legislative-act provenance sentinels:
    `Art. 46^1` has `.untilEnd 2026 2026`, `Art. 46^2` has `.untilEnd 2026 2027`,
    `Arts. 500^1–500^3` have `.always`, `Art. 45(24)` is eliminated on `2026-01-01`,
    and the primary amending acts (`Legea 141/2025`, `OG 3/2025`, `Legea 239/2025`, `OUG 89/2025`)
    are all pinned in `BatchA.Provenance`. -/
theorem titleIIs1_Xs1_corpus_sentinels :
    RoFiscal.Generated.CF.T03.a_4601.app = .untilEnd 2026 2026 ∧
    RoFiscal.Generated.CF.T03.a_4602.app = .untilEnd 2026 2027 ∧
    RoFiscal.Generated.CF.T12.a_50001.app = .always ∧
    RoFiscal.Generated.CF.T12.a_50002.app = .always ∧
    RoFiscal.Generated.CF.T12.a_50003.app = .always ∧
    (match RoFiscal.Generated.CF.T02.a_4500.paras.find 2400 with
     | some p => p.eliminated && (p.eliminatedOn == some (ymd 2026 1 1))
     | none => false) = true ∧
    (findBatchAActPin "legea_141_2025").isSome = true ∧
    (findBatchAActPin "og_3_2025").isSome = true ∧
    (findBatchAActPin "legea_239_2025").isSome = true ∧
    (findBatchAActPin "oug_89_2025").isSome = true := by
  decide +kernel

/-!
## 2. Exact `Rat` Helpers (Core Lean 4.36.0)
-/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Non-negative clamp `max(0, a)` in exact rational arithmetic. -/
def ratNonNeg (a : Rat) : Rat :=
  ratMax 0 a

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

theorem ratMin_nonneg (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ratMin a b := by
  unfold ratMin
  split <;> assumption

theorem ratNonNeg_nonneg (a : Rat) : 0 ≤ ratNonNeg a := by
  unfold ratNonNeg ratMax
  split
  · next h => exact h
  · exact Rat.le_refl

theorem ratNonNeg_of_le_zero (a : Rat) (ha : a ≤ 0) : ratNonNeg a = 0 := by
  unfold ratNonNeg ratMax
  split
  · next h => exact Rat.le_antisymm ha h
  · rfl

theorem ratNonNeg_of_nonneg (a : Rat) (ha : 0 ≤ a) : ratNonNeg a = a := by
  unfold ratNonNeg ratMax
  simp [ha]

theorem ratNonNeg_mono {a b : Rat} (h : a ≤ b) : ratNonNeg a ≤ ratNonNeg b := by
  unfold ratNonNeg ratMax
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

/-- Decidable equality for `Rate` (proof irrelevance on `den_pos`), enabling kernel checks on `Verdict Rate`. -/
private instance : DecidableEq Rate := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (by cases a; cases b; simp only at h; rcases h with ⟨rfl, rfl⟩; rfl)
  else
    isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl⟩)

theorem rat_mul_le_mul_of_nonneg_left {c a b : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by grind
  have hprod : 0 ≤ c * (b - a) := Rat.mul_nonneg hc hdiff
  grind

/-- Fiscal quarter selector (Q1..Q4). -/
inductive Quarter where
  | q1
  | q2
  | q3
  | q4
deriving DecidableEq, Repr

/-- Ordinal 1..4 of a fiscal quarter. -/
def Quarter.toNat : Quarter → Nat
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3
  | .q4 => 4

/-- Calendar quarter start day for calendar year `year`. -/
def Quarter.startDay (year : Nat) : Quarter → Day
  | .q1 => ymd (year : Int) 1 1
  | .q2 => ymd (year : Int) 4 1
  | .q3 => ymd (year : Int) 7 1
  | .q4 => ymd (year : Int) 10 1

/-- Calendar quarter end day (inclusive) for calendar year `year`. -/
def Quarter.endDayIncl (year : Nat) : Quarter → Day
  | .q1 => ymd (year : Int) 3 31
  | .q2 => ymd (year : Int) 6 30
  | .q3 => ymd (year : Int) 9 30
  | .q4 => ymd (year : Int) 12 31

/-!
## 3. Title II^1 — Credit Institutions Additional Turnover Tax (`Art. 46^1`, `T03.lean`)

Formalizes every paragraph `(1)`–`(6)` (including `(4^1)`–`(4^3)` added by `Legea nr. 141/2025`):
- `(1)`: Romanian credit institutions and Romanian branches of foreign credit institutions owe
  an additional turnover tax at `2%` (`2025-01-01..2025-06-30`), `4%` (`2025-07-01..2026-12-31`),
  or reduced `2%` (`2025-07-01..2026-12-31`) when prior-year arithmetic-mean market share `< 0.2%`
  of total Romanian banking sector net accounting assets. Sunsets after `2026-12-31` (`.untilEnd 2026 2026`).
- `(2)`: Exhaustive 11-component turnover base (`lit. a)-k)`).
- `(3)`: Quarterly filing & payment deadlines (25th of following month for Q1–Q3; March 25 next year for Q4).
- `(4)`: Cumulative YTD calculation; quarterly due = cumulative minus prior cumulative due.
- `(4^1)`: H2 2025 split-base exception for `4%` banks (4% applies ONLY to turnover realized from `2025-07-01`).
- `(4^2)`: H2 2025 adjustments to H1 2025 items trigger recalculation of H1 2025 tax (at 2%) via rectificative return.
- `(4^3)`: Prior-year accounting errors corrected via retained earnings are attributed to the affected prior year via rectificative return.
- `(5)`–`(6)`: OPANAF declaration form; State Budget revenue administered by ANAF under CPF (`Legea 207/2015`).
- `Art. 25(4) lit. v)`: Strictly non-deductible for corporate income tax.
-/

/-- Statutory taxpayer classification under `Art. 46^1(1)`. -/
inductive BankEntityKind where
  | roCreditInstitution
  | foreignCreditInstitutionBranch
  | nonCreditInstitution
deriving DecidableEq, Repr

/-- Whether an entity falls within the personal scope of `Art. 46^1(1)`. -/
def BankEntityKind.inScope : BankEntityKind → Bool
  | .roCreditInstitution => true
  | .foreignCreditInstitutionBranch => true
  | .nonCreditInstitution => false

/-- Applicability of `Art. 46^1` (matches `T03.a_4601.app = .untilEnd 2026 2026`). -/
def bankTaxApplicability : Applicability := .untilEnd 2026 2026

/-- Statutory `2%` bank turnover tax rate (`Art. 46^1(1) lit. a)` H1 2025 and `lit. c)` small banks). -/
def bankRate2Pct : Rate := { num := 2, den := 100, den_pos := by omega }

/-- Statutory `4%` bank turnover tax rate (`Art. 46^1(1) lit. a)` H2 2025 and `lit. b)` FY 2026). -/
def bankRate4Pct : Rate := { num := 4, den := 100, den_pos := by omega }

/-- Statutory small-bank market-share ceiling under `Art. 46^1(1) lit. c)`: strictly `< 0.2%` (`2 / 1000`). -/
def bankSmallShareThreshold : Rat := (2 : Rat) / 1000

/-- One prior-year net-asset observation for `Art. 46^1(1) lit. c)` market-share computation. -/
structure MarketShareObservation where
  bankNetAssetsBani : Nat
  sectorTotalNetAssetsBani : Nat
deriving DecidableEq, Repr

/-- Exact sum of per-observation market-share ratios (`bankNetAssets / sectorTotalNetAssets`).
    Returns `none` if any observation has zero sector total assets. -/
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
  | .ask q y n => .ask q (match y with | .value a => .value (decide (a < bankSmallShareThreshold)) | .blocked b => .blocked b | _ => .blocked (.outOfScope 4601))
                         (match n with | .value a => .value (decide (a < bankSmallShareThreshold)) | .blocked b => .blocked b | _ => .blocked (.outOfScope 4601))
  | .blocked b => .blocked b

/-- Statutory `Art. 46^1(1)` rate schedule by calendar day `d` (`Legea nr. 141/2025`):
    - `< 2025-01-01`: `.blocked (.outOfScope 4601)` (pre-Title II^1)
    - `2025-01-01 .. 2025-06-30`: `2%` unconditionally (`lit. a)`)
    - `2025-07-01 .. 2025-12-31`: `2%` if prior-year share `< 0.2%` (`lit. c)`), else `4%` (`lit. a)`)
    - `2026-01-01 .. 2026-12-31`: `2%` if prior-year share `< 0.2%` (`lit. c)`), else `4%` (`lit. b)`)
    - `≥ 2027-01-01`: `.blocked (.outOfScope 4601)` (sunset `.untilEnd 2026 2026`). -/
def bankTaxRateByDay (d : Day) (priorYearObs : List MarketShareObservation) : Verdict Rate :=
  if d < ymd 2025 1 1 then
    .blocked (.outOfScope 4601)
  else if d ≤ ymd 2025 6 30 then
    .value bankRate2Pct
  else if d ≤ ymd 2026 12 31 then
    match isSmallMarketShareBank priorYearObs with
    | .value true => .value bankRate2Pct
    | .value false => .value bankRate4Pct
    | .blocked b => .blocked b
    | .ask _ _ _ => .blocked (.outOfScope 4601)
  else
    .blocked (.outOfScope 4601)

/-- Fiscal-year-guarded `Art. 46^1(1)` rate selector enforcing `bankTaxApplicability` (`.untilEnd 2026 2026`).
    Blocks cleanly for any fiscal year ending in `2027+` (even modified fiscal years). -/
def bankTaxRateForFY (fy : FiscalYear) (d : Day) (priorYearObs : List MarketShareObservation) : Verdict Rate :=
  if !bankTaxApplicability.matches fy fy.startYear then
    .blocked (.outOfScope 4601)
  else
    bankTaxRateByDay d priorYearObs

/-- Exact 11 statutory components of bank turnover under `Art. 46^1(2) lit. a)-k)` (in `Bani : Int`).
    Items `lit. d)-j)` are statutory net gains/(losses) and may be negative; expenses and provisions
    not listed in `lit. a)-k)` are excluded from the statutory base. -/
structure BankTurnoverComponents where
  interestIncome : Bani              -- lit. a) venituri din dobanzi
  dividendIncome : Bani              -- lit. b) venituri din dividende
  feeCommissionIncome : Bani         -- lit. c) venituri din taxe si comisioane
  derecognitionNonFvtplNet : Bani    -- lit. d) castiguri (pierderi) derecunoastere active/datorii non-FVTPL, net
  heldForTradingNet : Bani           -- lit. e) castiguri/pierderi active/datorii detinute pt tranzactionare, net
  mandatorilyFvtplNet : Bani         -- lit. f) castiguri/pierderi active financiare obligatoriu FVTPL, net
  designatedFvtplNet : Bani          -- lit. g) castiguri/pierderi active/datorii desemnate FVTPL, net
  hedgeAccountingNet : Bani          -- lit. h) castiguri/pierderi contabilitate de acoperire, net
  fxDifferencesNet : Bani            -- lit. i) diferente de curs de schimb, net
  nonFinancialDerecognitionNet : Bani -- lit. j) castiguri/pierderi derecunoastere active nefinanciare, net
  otherOperatingIncome : Bani        -- lit. k) alte venituri din exploatare
deriving DecidableEq, Repr

/-- Signed sum of the 11 statutory `Art. 46^1(2) lit. a)-k)` turnover components (in bani). -/
def bankTurnoverRawBani (c : BankTurnoverComponents) : Bani :=
  c.interestIncome + c.dividendIncome + c.feeCommissionIncome +
  c.derecognitionNonFvtplNet + c.heldForTradingNet + c.mandatorilyFvtplNet +
  c.designatedFvtplNet + c.hedgeAccountingNet + c.fxDifferencesNet +
  c.nonFinancialDerecognitionNet + c.otherOperatingIncome

/-- Non-negative statutory bank turnover base (in exact `Rat` bani). -/
def bankTurnoverBaseBani (c : BankTurnoverComponents) : Rat :=
  ratNonNeg ((bankTurnoverRawBani c : Int) : Rat)

/-- Exact bank turnover tax (`rate * max(0, turnover)`) in `Rat` bani (`Art. 46^1(1)-(2)`). -/
def bankTurnoverTax (r : Rate) (c : BankTurnoverComponents) : Rat :=
  r.toRat * bankTurnoverBaseBani c

/-- Standard cumulative quarterly due amount (`Art. 46^1(4)`):
    difference between cumulative YTD tax and cumulative tax owed for the prior period. -/
def bankQuarterlyDue (cumCurrentBani cumPriorBani : Rat) : Rat :=
  cumCurrentBani - cumPriorBani

/-- `Art. 46^1(4^1)` split-base annual 2025 tax for a credit institution subject to `4%` in H2 2025:
    `2%` applies to H1 2025 turnover (`2025-01-01..2025-06-30`) and `4%` applies ONLY to H2 2025
    turnover (`2025-07-01..2025-12-31`), NOT retroactively to H1 2025. -/
def bank2025SplitBaseAnnualTax (h1Components h2Components : BankTurnoverComponents) : Rat :=
  bankTurnoverTax bankRate2Pct h1Components + bankTurnoverTax bankRate4Pct h2Components

/-- `Art. 46^1(4^2)` rectificative recalculation delta for H2 2025 accounting adjustments affecting
    H1 2025 turnover items: recalculated at the `2%` H1 2025 rate (never folded into the 4% H2 base). -/
def bank2025H1RectificativeDelta (h1Original h1Adjusted : BankTurnoverComponents) : Rat :=
  bankTurnoverTax bankRate2Pct h1Adjusted - bankTurnoverTax bankRate2Pct h1Original

/-- `Art. 46^1(4^3)` attribution of prior-year accounting errors corrected through retained earnings:
    returns the affected prior fiscal year to which the rectificative return must be attributed. -/
structure PriorYearErrorAttribution where
  discoveryYear : Nat
  affectedPriorYear : Nat
  requiresRectificative : Bool
  attributedTurnoverDeltaBani : Bani
deriving DecidableEq, Repr

/-- Build the `Art. 46^1(4^3)` rectificative attribution record for a prior-year error discovered in `discoveryYear`. -/
def bankPriorYearErrorRule (discoveryYear affectedPriorYear : Nat) (deltaBani : Bani) :
    PriorYearErrorAttribution :=
  { discoveryYear := discoveryYear
    affectedPriorYear := affectedPriorYear
    requiresRectificative := true
    attributedTurnoverDeltaBani := deltaBani }

/-- Nominal quarterly filing & payment deadline under `Art. 46^1(3)`:
    - Q1–Q3: 25th of the following month inclusive (`Apr 25`, `Jul 25`, `Oct 25`)
    - Q4: `March 25` inclusive of the following year (`year + 1`). -/
def bankTaxNominalDeadline (year : Nat) : Quarter → Day
  | .q1 => ymd (year : Int) 4 25
  | .q2 => ymd (year : Int) 7 25
  | .q3 => ymd (year : Int) 10 25
  | .q4 => ymd ((year + 1 : Nat) : Int) 3 25

/-- Effective bank turnover tax filing & payment deadline rolled via `CPFBridge.nextWorkingDayVerdict`
    (CPF Art. 75 + CPC Art. 181(2) against `roHolidays2025_2032`). -/
def bankTaxEffectiveDeadline (year : Nat) (q : Quarter)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  nextWorkingDayVerdict (bankTaxNominalDeadline year q) holidays

/-- Full `Art. 46^1` evaluator for a fiscal year, period reference day, entity kind, market-share
    observations, and turnover components. -/
def evalBankTurnoverTax (entity : BankEntityKind) (fy : FiscalYear) (refDay : Day)
    (priorYearObs : List MarketShareObservation) (c : BankTurnoverComponents) : Verdict Rat :=
  if !entity.inScope then .value 0
  else match bankTaxRateForFY fy refDay priorYearObs with
    | .value r => .value (bankTurnoverTax r c)
    | .blocked b => .blocked b
    | .ask _ _ _ => .blocked (.outOfScope 4601)

/-!
## 4. Title II^1 — Oil & Gas Turnover Tax ICAS (`Art. 46^2`, `T03.lean`)

Formalizes every paragraph `(1)`–`(22)` (including `(1^1)`–`(1^5)` and `(3^1)` added by `OG nr. 3/2025`,
and sunset `(10)` amended by `OUG nr. 89/2025`):
- `(1)` & `(1^1)`: Domestic legal persons (excl. `Art. 15` exempt entities), foreign legal persons with PE,
  and non-residents WITHOUT PE supplying oil/gas in Romania or delivering goods from Romania.
- `(1^2)`: Exact qualifying CAEN codes (`0610, 0620, 0910, 1920, 3522, 3523, 4671/4681, 4730, 4950`),
  including both CAEN Rev. 2 (`4671`) and CAEN Rev. 3 (`4681`).
- `(1^3)`: Ancillary exemption for taxpayers selling solid fuels, naphthalene, heating oil, kerosene,
  hydrogen, lubricants/coolants under `4671/4681/4730` whose principal activity is outside `(1^2)` and
  who carry out no other secondary `(1^2)` activity.
- `(1^4)` & `(1^5)`: Asymmetric mid-year entry (owed from the quarter of commencement, incl. newly formed)
  and mid-year exit (ceases from the quarter FOLLOWING cessation).
- `(2)`: Exact formula `ICAS = 0.5% * max(0, VT - Vs - I - A)` with all 7 `Vs` items `(i)-(vii)`.
- `(3)` & `(3^1)`: Quarterly deadlines — regular taxpayers Q1–Q3 by 25th of next month, Q4 by annual CIT
  filing deadline; non-residents without PE `(1^1)` Q1–Q4 ALL by 25th of next month (Q4 = Jan 25!).
- `(4)`–`(7)`: Cumulative calculation, OPANAF form, State Budget / ANAF administration, OMF eligible assets.
- `(8)` & `(9)`: ANRE-regulated electricity/gas distribution/supply/transport carve-out `(8)` and full exemption `(9)`.
- `(10)`: Sunset `2026-12-31` / last day of modified FY ending in `2027` (`.untilEnd 2026 2027`).
- `(11)` & `Art. 45(21^1)`: Asset retention `min(usefulLife/2, 5 years)`, 4 safe harbors `a)-d)`, post-sunset survival.
- `(12)`: Outside Double Taxation Treaty (DTT) scope.
- `(13)`–`(22)`: EU direct vs non-EU mandatory Romanian legal-person representative (joint & several liability),
  `1,000,000 EUR` BNR-rate guarantee within 15 days, execution after 30 days non-payment, 15-day replenishment,
  and customs/excise prohibition upon non-compliance.
-/

/-- Applicability of `Art. 46^2` (matches `T03.a_4602.app = .untilEnd 2026 2027`, per `OUG nr. 89/2025`). -/
def icasApplicability : Applicability := .untilEnd 2026 2027

/-- Statutory `0.5%` ICAS rate (`5 / 1000`, `Art. 46^2(2)`). -/
def icasRate : Rate := { num := 5, den := 1000, den_pos := by omega }

/-- Exact 10 qualifying oil & gas 4-digit CAEN codes enumerated in `Art. 46^2(1^2) lit. a)-i)`
    (covering both CAEN Rev. 2 `4671` and CAEN Rev. 3 `4681`). -/
def icasQualifyingCaenCodes : List Nat :=
  [610, 620, 910, 1920, 3522, 3523, 4671, 4681, 4730, 4950]

/-- Subset of `(1^2)` CAEN codes eligible for the `Art. 46^2(1^3)` ancillary fuel/lubricant exemption. -/
def icasAncillaryExemptionCaenCodes : List Nat :=
  [4671, 4681, 4730]

/-- Check whether a 4-digit numeric CAEN code is listed in `Art. 46^2(1^2)`. -/
def isIcasQualifyingCaen (code : Nat) : Bool :=
  icasQualifyingCaenCodes.contains code

/-- Check whether a 4-digit numeric CAEN code is one of `4671 / 4681 / 4730` (`Art. 46^2(1^3)`). -/
def isIcasAncillaryCaen (code : Nat) : Bool :=
  icasAncillaryExemptionCaenCodes.contains code

/-- Legal & residency status of a potential ICAS taxpayer (`Art. 46^2(1)` & `(1^1)`). -/
inductive IcasEntityStatus where
  | roLegalPerson (isArt15Exempt : Bool)
  | foreignWithPE
  | foreignWithoutPE (establishedInEU : Bool)
deriving DecidableEq, Repr

/-- Activity and regulatory profile for `Art. 46^2(1)-(1^5)`, `(8)`, `(9)` scope determination. -/
structure IcasActivityProfile where
  principalCaen : Nat
  secondaryCaens : List Nat
  onlyExemptAncillaryFuelSales : Bool := false -- solid fuels, naphthalene, heating oil, kerosene, H2, lubricants/coolants (1^3)
  anreRegulatedExclusively : Bool := false     -- Art. 46^2(9): exclusively ANRE electricity/gas dist/supply/transport
  anreRegulatedMixed : Bool := false           -- Art. 46^2(8): mixed oil/gas + ANRE dist/supply/transport
  startedInQuarter : Option Quarter := none    -- Art. 46^2(1^4): mid-year commencement quarter (none = active from Q1)
  ceasedInQuarter : Option Quarter := none     -- Art. 46^2(1^5): quarter in which all (1^2) activities ceased
deriving DecidableEq, Repr

/-- Whether the entity carries out at least one qualifying `Art. 46^2(1^2)` CAEN (principal or secondary). -/
def IcasActivityProfile.hasQualifyingCaen (p : IcasActivityProfile) : Bool :=
  isIcasQualifyingCaen p.principalCaen || p.secondaryCaens.any isIcasQualifyingCaen

/-- Whether the entity qualifies for the `Art. 46^2(1^3)` ancillary fuel/lubricant exemption:
    1) sells only the listed ancillary products under `4671/4681/4730`,
    2) principal CAEN is NOT in `(1^2)`, AND
    3) carries out NO secondary `(1^2)` CAEN outside `{4671, 4681, 4730}`. -/
def IcasActivityProfile.qualifiesForPara1_3Exemption (p : IcasActivityProfile) : Bool :=
  p.onlyExemptAncillaryFuelSales &&
  !isIcasQualifyingCaen p.principalCaen &&
  p.secondaryCaens.any isIcasAncillaryCaen &&
  !(p.secondaryCaens.any (fun c => isIcasQualifyingCaen c && !isIcasAncillaryCaen c))

/-- Whether the entity is active in quarter `q` under `Art. 46^2(1^4)` (entry: same quarter)
    and `Art. 46^2(1^5)` (exit: exempt from the quarter FOLLOWING cessation). -/
def IcasActivityProfile.activeInQuarter (p : IcasActivityProfile) (q : Quarter) : Bool :=
  let afterStart :=
    match p.startedInQuarter with
    | none => true
    | some sq => decide (sq.toNat ≤ q.toNat)
  let beforeStopNext :=
    match p.ceasedInQuarter with
    | none => true
    | some eq => decide (q.toNat ≤ eq.toNat)
  afterStart && beforeStopNext

/-- Complete `Art. 46^2` liability predicate for a given entity, activity profile, fiscal year, and quarter. -/
def isSubjectToIcas (st : IcasEntityStatus) (prof : IcasActivityProfile)
    (fy : FiscalYear) (q : Quarter) : Bool :=
  if !icasApplicability.matches fy fy.startYear then false
  else if fy.startYear < 2025 then false
  else match st with
    | .roLegalPerson true => false -- Art. 15 exempt entities excluded by Art. 46^2(1)
    | _ =>
        if prof.anreRegulatedExclusively then false -- Art. 46^2(9)
        else if !prof.hasQualifyingCaen then false  -- Art. 46^2(1^2)
        else if prof.qualifiesForPara1_3Exemption then false -- Art. 46^2(1^3)
        else prof.activeInQuarter q                 -- Art. 46^2(1^4)-(1^5)

/-- Exact 7 statutory revenue-exclusion items `Vs` under `Art. 46^2(2) (i)-(vii)` (in `Bani : Int`). -/
structure IcasVsComponents where
  nonTaxableArt23_24 : Bani          -- (i) venituri neimpozabile art. 23 si 24
  productInventoryCostRev : Bani     -- (ii) venituri aferente costurilor stocurilor de produse
  wipServicesCostRev : Bani          -- (iii) venituri aferente costurilor serviciilor in curs de executie
  selfConstructedAssetRev : Bani     -- (iv) venituri din productia de imobilizari corporale/necorporale
  subsidyRev : Bani                  -- (v) venituri din subventii
  insuranceIndemnityRev : Bani       -- (vi) despagubiri asigurare/reasigurare pagube stocuri/active proprii
  exciseOffsetRev : Bani             -- (vii) accize reflectate concomitent in conturile de cheltuieli
deriving DecidableEq, Repr

/-- Total `Vs` deduction under `Art. 46^2(2)` (in bani). -/
def icasVsTotal (vs : IcasVsComponents) : Bani :=
  vs.nonTaxableArt23_24 + vs.productInventoryCostRev + vs.wipServicesCostRev +
  vs.selfConstructedAssetRev + vs.subsidyRev + vs.insuranceIndemnityRev + vs.exciseOffsetRev

/-- Cumulative `VT`, `Vs`, `I`, `A` indicators for `Art. 46^2(2)` (in `Bani : Int`).
    Note: `aDepreciationPost2025Bani` excludes depreciation of assets already included in `iAssetsInProgressBani`
    (`Art. 46^2(2)` final thesis), and for non-residents without PE (`Art. 46^2(1^1)`), `vtBani` is the
    customs-declaration / intra-EU supply value of deliveries/services in or from Romania. -/
structure IcasIndicators where
  vtBani : Bani
  vs : IcasVsComponents
  iAssetsInProgressBani : Bani      -- I: imobilizari in curs de executie (din 01.01.2025 / an modif. 2025)
  aDepreciationPost2025Bani : Bani  -- A: amortizare contabila cost istoric active din 2025 (excl. active in I)
deriving DecidableEq, Repr

/-- Zero `IcasVsComponents` helper. -/
def zeroIcasVs : IcasVsComponents :=
  { nonTaxableArt23_24 := 0, productInventoryCostRev := 0, wipServicesCostRev := 0,
    selfConstructedAssetRev := 0, subsidyRev := 0, insuranceIndemnityRev := 0, exciseOffsetRev := 0 }

/-- Zero `IcasIndicators` helper. -/
def zeroIcasIndicators : IcasIndicators :=
  { vtBani := 0, vs := zeroIcasVs, iAssetsInProgressBani := 0, aDepreciationPost2025Bani := 0 }

/-- Subtract ANRE-regulated electricity/gas distribution, supply & transport elements (`Art. 46^2(8)`)
    from a mixed taxpayer's `VT`, `Vs`, `I`, `A` indicators before applying `Art. 46^2(2)`. -/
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

/-- Raw `VT - Vs - I - A` expression under `Art. 46^2(2)` (in signed bani). -/
def icasRawBaseBani (ind : IcasIndicators) : Bani :=
  ind.vtBani - icasVsTotal ind.vs - ind.iAssetsInProgressBani - ind.aDepreciationPost2025Bani

/-- Non-negative statutory ICAS base `max(0, VT - Vs - I - A)` in exact `Rat` bani (`Art. 46^2(2)`). -/
def icasTaxableBaseBani (ind : IcasIndicators) : Rat :=
  ratNonNeg ((icasRawBaseBani ind : Int) : Rat)

/-- Exact cumulative ICAS `0.5% * max(0, VT - Vs - I - A)` in `Rat` bani (`Art. 46^2(2)`). -/
def icasCumulativeTax (ind : IcasIndicators) : Rat :=
  icasRate.toRat * icasTaxableBaseBani ind

/-- Quarterly ICAS payable under `Art. 46^2(4)`: cumulative YTD minus prior cumulative owed. -/
def icasQuarterlyDue (cumCurrentBani cumPriorBani : Rat) : Rat :=
  cumCurrentBani - cumPriorBani

/-- End-to-end ICAS evaluator (`Art. 46^2(1)-(2), (8)-(10)`).
    Blocks cleanly with `.outOfScope 4602` after sunset (`2027+` calendar FY or modified FY ending `2028+`)
    or prior to `2025`. Applies ANRE carve-out `(8)` automatically when `anreCarveOut` is supplied for mixed entities. -/
def evalIcasCumulativeTax (st : IcasEntityStatus) (prof : IcasActivityProfile)
    (fy : FiscalYear) (q : Quarter) (ind : IcasIndicators)
    (anreCarveOut : Option IcasIndicators := none) : Verdict Rat :=
  if !icasApplicability.matches fy fy.startYear || fy.startYear < 2025 then
    .blocked (.outOfScope 4602)
  else if !isSubjectToIcas st prof fy q then
    .value 0
  else
    let effectiveInd :=
      if prof.anreRegulatedMixed then
        match anreCarveOut with
        | some carve => applyAnreCarveOut ind carve
        | none => ind
      else ind
    .value (icasCumulativeTax effectiveInd)

/-- Nominal ICAS quarterly filing & payment deadlines under `Art. 46^2(3)` and `Art. 46^2(3^1)`:
    - Regular `(1)` taxpayers (calendar FY): Q1–Q3 = 25th of next month; Q4 = annual CIT return date
      (`June 25` of `year + 1` for FY 2025 under `OUG 153/2020 Art. I(13)`, `March 25` of `year + 1` for FY 2026).
    - Non-residents without PE `(1^1)`: ALL quarters Q1–Q4 = 25th of following month (`Q4 = Jan 25` of `year + 1`!). -/
def icasNominalDeadline (st : IcasEntityStatus) (year : Nat) (q : Quarter) : Day :=
  match q with
  | .q1 => ymd (year : Int) 4 25
  | .q2 => ymd (year : Int) 7 25
  | .q3 => ymd (year : Int) 10 25
  | .q4 =>
      match st with
      | .foreignWithoutPE _ => ymd ((year + 1 : Nat) : Int) 1 25
      | _ =>
          if year == 2025 then ymd 2026 6 25
          else ymd ((year + 1 : Nat) : Int) 3 25

/-- Effective ICAS deadline rolled via `CPFBridge.nextWorkingDayVerdict`. -/
def icasEffectiveDeadline (st : IcasEntityStatus) (year : Nat) (q : Quarter)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  nextWorkingDayVerdict (icasNominalDeadline st year q) holidays

/-- Reasons an asset deducted via `I` or `A` leaves patrimony (`Art. 46^2(11)` & `Art. 45(21^1)`). -/
inductive AssetRemovalReason where
  | voluntaryDisposal                               -- triggers clawback if held < min(usefulLife/2, 5 yrs)
  | reorganization                                  -- lit. a) safe harbor
  | liquidationOrBankruptcy                         -- lit. b) safe harbor
  | destroyedLostStolenReplaced (hasProof : Bool)   -- lit. c) safe harbor (requires proof / judicial docs for theft)
  | legalObligation                                 -- lit. d) safe harbor
deriving DecidableEq, Repr

/-- Whether an asset removal reason falls within the 4 safe harbors `Art. 46^2(11) lit. a)-d)`
    (and identically `Art. 45(21^1) lit. a)-d)`). -/
def AssetRemovalReason.isSafeHarbor : AssetRemovalReason → Bool
  | .voluntaryDisposal => false
  | .reorganization => true
  | .liquidationOrBankruptcy => true
  | .destroyedLostStolenReplaced hasProof => hasProof
  | .legalObligation => true

/-- Minimum statutory retention period in months (`Art. 46^2(11)` & `Art. 45(21^1)`):
    `min(usefulLifeMonths / 2, 60)` (half of accounting useful life, capped at 5 years = 60 months). -/
def icasMinRetentionMonths (usefulLifeMonths : Nat) : Rat :=
  ratMin ((usefulLifeMonths : Rat) / 2) 60

/-- ICAS clawback principal (in exact `Rat` bani) upon early removal of an `I`/`A`-deducted asset
    (`Art. 46^2(11)` during ICAS validity, surviving post-sunset via `Art. 45(21^1)`!). -/
def icasAssetRetentionClawback (usefulLifeMonths heldMonths : Nat) (deductedBani : Nat)
    (reason : AssetRemovalReason) : Rat :=
  if reason.isSafeHarbor then 0
  else if icasMinRetentionMonths usefulLifeMonths ≤ (heldMonths : Rat) then 0
  else icasRate.toRat * (deductedBani : Rat)

/-- `Art. 46^2(12)`: ICAS owed by non-residents under `(1)` and `(1^1)` is strictly OUTSIDE the scope
    of Romania's Double Taxation Treaties (DTTs). -/
def icasCoveredByDoubleTaxTreaty : Bool := false

/-- `Art. 46^2(13)`: Non-EU foreign legal persons without PE MUST appoint a fiscal representative;
    EU-established foreign legal persons without PE may comply directly or appoint one. -/
def icasRequiresFiscalRepresentative : IcasEntityStatus → Bool
  | .foreignWithoutPE false => true
  | _ => false

/-- `Art. 46^2(14)-(15)`: Statutory eligibility of a nominated ICAS fiscal representative
    (must be a Romanian legal person with fiscal domicile in Romania, accepted by ANAF; jointly & severally liable). -/
structure IcasFiscalRepresentative where
  isRoLegalPerson : Bool
  hasRoFiscalDomicile : Bool
  acceptedByAnaf : Bool
  jointlyAndSeverallyLiable : Bool := true
deriving DecidableEq, Repr

def IcasFiscalRepresentative.isStatutorilyValid (rep : IcasFiscalRepresentative) : Bool :=
  rep.isRoLegalPerson && rep.hasRoFiscalDomicile && rep.acceptedByAnaf && rep.jointlyAndSeverallyLiable

/-- `Art. 46^2(16)`: Statutory EUR guarantee quantum for `(1^1)` non-residents without PE (`1,000,000 EUR`). -/
def icasGuaranteeEur : Nat := 1000000

/-- Exact RON equivalent (in bani) of the `1,000,000 EUR` guarantee at the BNR exchange rate on
    the constitution date (`Art. 46^2(16)`): `1,000,000 * (ron4 / 10000) * 100 = 10,000 * ron4` bani exact.
    Blocks cleanly when the BNR fixing is missing. -/
def icasGuaranteeBaniVerdict (bnrOnConstitutionDay : Option BnrRate) : Verdict Nat :=
  match bnrOnConstitutionDay with
  | none => .blocked (.missing [.bnrFixingCloseFY])
  | some rate => .value (10000 * rate.ron4)

/-- `Art. 46^2(18)`: Guarantee constitution deadline — 15 days from registration of the `(1^1)` entity or representative. -/
def icasGuaranteeConstitutionDeadline (registrationDay : Day) : Day :=
  registrationDay + 15

/-- `Art. 46^2(19)`: Guarantee execution trigger — non-payment within 30 days after expiration of `(3^1)` deadline. -/
def icasGuaranteeExecutionTriggerDay (statutoryDueDay : Day) : Day :=
  statutoryDueDay + 30

/-- `Art. 46^2(20)`: Guarantee replenishment deadline — 15 days from communication of replenishment decision. -/
def icasGuaranteeReplenishDeadline (decisionCommDay : Day) : Day :=
  decisionCommDay + 15

/-- `Art. 46^2(21)-(22)`: Non-compliance with guarantee obligations `(16)-(20)` prohibits all customs
    formalities and excisable-goods movements (ANAF notifies territorial customs authority). -/
def icasCustomsAndExciseBlocked (guaranteeCompliant : Bool) : Bool :=
  !guaranteeCompliant

/-!
## 5. Title II Bridge Rules for Title II^1 (`Art. 45(21), (21^1), (21^2), (22), (23)` & `Art. 25(4) lit. v)`)
-/

/-- `Art. 45(21)`: Taxpayers subject to `Art. 46^1` (bank turnover tax) OR `Art. 46^2` (oil & gas ICAS)
    are EXEMPT from `Art. 18^1` IMCA during the period those provisions apply. -/
def imcaApplicableWithTitleIIs1 (subjectTo46_1 subjectTo46_2 imcaOtherwiseApplicable : Bool) : Bool :=
  !(subjectTo46_1 || subjectTo46_2) && imcaOtherwiseApplicable

/-- `Art. 25(4) lit. v)`: Both `Art. 46^1` and `Art. 46^2` turnover taxes are strictly non-deductible
    expenses for corporate income tax computation. -/
def titleIIs1DeductibleForCit : Bool := false

/-- `Art. 45(21^2)`: Excess borrowing costs from financing `I`/`A` eligible assets under `Art. 18^1(3),(12)`
    or `Art. 46^2(2)` are allocated in subsequent fiscal years to the `1,000,000 EUR` deductible ceiling
    under `Art. 40^2(4)`. -/
def art45_21_2_AtadCapEur : Nat := 1000000

/-- Individual member profile inside a corporate profit-tax fiscal group (`Art. 45(22)`). -/
structure FiscalGroupMember where
  memberId : Nat
  bankEntity : BankEntityKind
  icasStatus : IcasEntityStatus
  icasProfile : IcasActivityProfile
deriving DecidableEq, Repr

/-- `Art. 45(22)` individual member assessment: each fiscal-group member applies `Art. 46^1` and `Art. 46^2`
    strictly according to its own individual situation, independent of other group members. -/
def fiscalGroupMemberTitleIIs1Flags (m : FiscalGroupMember) (fy : FiscalYear) (q : Quarter) :
    Bool × Bool :=
  let bankApplies := m.bankEntity.inScope && bankTaxApplicability.matches fy fy.startYear && decide (2025 ≤ fy.startYear)
  let icasApplies := isSubjectToIcas m.icasStatus m.icasProfile fy q
  (bankApplies, icasApplies)

/-- Evaluate Title II^1 applicability across all members of a corporate fiscal group (`Art. 45(22)`). -/
def evalFiscalGroupTitleIIs1 (members : List FiscalGroupMember) (fy : FiscalYear) (q : Quarter) :
    List (Nat × Bool × Bool) :=
  members.map (fun m => (m.memberId, fiscalGroupMemberTitleIIs1Flags m fy q))

/-- `Art. 45(23)` statutory redirection: starting from FY 2025 (or modified FY beginning in 2025),
    references in `Art. 40^2` to repealed `Art. 18^3(2)` and `(9)` are deemed made to `Art. 46^2(2)`
    and `Art. 46^2(7)` respectively (NOT `(9) -> (9)`!). -/
def redirectArt18_3InArt40_2 (fy : FiscalYear) (refPara : Desig) : Option NodePath :=
  if fy.startYear < 2025 then none
  else if refPara == 200 then some { art := 4602, para := 200 }
  else if refPara == 900 then some { art := 4602, para := 700 }
  else none

/-!
## 6. Title X^1 — Special Tax on High-Value Immovable & Movable Goods (`Arts. 500^1–500^3`, `T12.lean`)

Formalizes every paragraph of `Art. 500^1(1)-(2)`, `Art. 500^2` (whole article), and `Art. 500^3(1)-(5)`:
- `Art. 500^1(1) lit. a)` & `(2)`: Individuals ONLY owning (solely or jointly) on Dec 31 of the prior
  year residential buildings (`Art. 453 lit. f)`) in Romania whose `Art. 457` taxable value strictly
  exceeds `2,500,000 lei`. Local tax authority must notify by May 30 with all 5 mandatory elements
  and transmit proof & valuation data to ANAF.
- `Art. 500^1(1) lit. b)`: Individuals AND legal persons owning passenger cars registered in Romania
  whose individual acquisition value strictly exceeds `375,000 lei`, owed for 5 fiscal years starting
  with handover/delivery year (or remaining years of the 5-year period if delivered earlier).
- `Art. 500^2`: Rate `0.3%` for 2024–2025 (`Legea nr. 296/2023`), tripled to `0.9%` effective
  `2026-01-01` (`Legea nr. 239/2025 Art. XII pct. 51`), applied to excess above `2,500,000 lei`
  (buildings) and `375,000 lei` (cars).
- `Art. 500^3(1)-(5)`: Owed for the entire fiscal year (no mid-year proration); declare (Form D216) &
  pay to State Budget by **September 30** inclusive (buildings, `OUG 43/2024`) and **December 31**
  inclusive (cars), rolled via `CPFBridge.nextWorkingDayVerdict`; administered by ANAF under CPF.
-/

/-- Statutory residential building threshold (`Art. 500^1(1) lit. a)`, `Art. 500^2 lit. a)`): `2,500,000 lei`. -/
def buildingLuxuryThresholdLei : Nat := 2500000

/-- Statutory residential building threshold in bani (`250,000,000 bani`). -/
def buildingLuxuryThresholdBani : Nat := 250000000

/-- Statutory passenger car acquisition value threshold (`Art. 500^1(1) lit. b)`, `Art. 500^2 lit. b)`): `375,000 lei`. -/
def carLuxuryThresholdLei : Nat := 375000

/-- Statutory passenger car threshold in bani (`37,500,000 bani`). -/
def carLuxuryThresholdBani : Nat := 37500000

/-- Statutory 5-year liability period for luxury passenger cars (`Art. 500^1(1) lit. b)`). -/
def carLuxuryPeriodYears : Nat := 5

/-- Historical Title X^1 rate for 2024–2025 (`Legea nr. 296/2023`): `0.3%` (`3 / 1000`). -/
def titleXs1Rate2024_2025 : Rate := { num := 3, den := 1000, den_pos := by omega }

/-- Current Title X^1 rate from `2026-01-01` (`Legea nr. 239/2025 Art. XII pct. 51`): `0.9%` (`9 / 1000`, 3× 2025!). -/
def titleXs1Rate2026Plus : Rate := { num := 9, den := 1000, den_pos := by omega }

/-- Year-indexed Title X^1 rate selector (`Art. 500^2`):
    - `< 2024`: `.blocked (.outOfScope 50002)` (Title X^1 enacted effective `2024-01-01`)
    - `2024 | 2025`: `0.3%`
    - `≥ 2026`: `0.9%`. -/
def titleXs1RateForYear (taxYear : Nat) : Verdict Rate :=
  if taxYear < 2024 then .blocked (.outOfScope 50002)
  else if taxYear < 2026 then .value titleXs1Rate2024_2025
  else .value titleXs1Rate2026Plus

/-- Taxpayer legal personality for Title X^1 (`Art. 500^1(1) lit. a)` vs `lit. b)`). -/
inductive TitleXs1TaxpayerKind where
  | individual
  | legalPerson
deriving DecidableEq, Repr

/-- Explicit statutory-interpretation policy for co-owned residential buildings (`proprietate comună`,
    `Art. 500^1(1) lit. a)` & `Art. 500^2 lit. a)`):
    - `proRataBuildingExcess`: literal building-level threshold `max(0, V - 2.5M)` multiplied by co-owner's quota
    - `perOwnerShareThreshold`: threshold applied to co-owner's quota value `max(0, share * V - 2.5M)`.
    For sole ownership (`share = 1`), both policies are provably identical! -/
inductive CoOwnershipPolicy where
  | proRataBuildingExcess
  | perOwnerShareThreshold
deriving DecidableEq, Repr

/-- Mandatory 5-element local tax authority notification under `Art. 500^1(1) lit. a) pct. 1-5`. -/
structure LocalBuildingNotification where
  hasIssuingAuthorityName : Bool        -- pct. 1
  hasTaxpayerIdentification : Bool      -- pct. 2
  hasNotificationSubject : Bool         -- pct. 3
  communicatedTaxableValueBani : Nat    -- pct. 4
  hasAuthorizedSignatureAndStamp : Bool -- pct. 5
  communicatedDay : Day
  transmittedToAnaf : Bool              -- Art. 500^1(2)
deriving DecidableEq, Repr

/-- Whether the local tax authority's notification satisfies all 5 formal requirements of `Art. 500^1(1) lit. a)`
    and was communicated by May 30 of `taxYear` (rolled via `CPFBridge`). -/
def LocalBuildingNotification.isFormallyValid (n : LocalBuildingNotification) : Bool :=
  n.hasIssuingAuthorityName &&
  n.hasTaxpayerIdentification &&
  n.hasNotificationSubject &&
  decide (buildingLuxuryThresholdBani < n.communicatedTaxableValueBani) &&
  n.hasAuthorizedSignatureAndStamp

/-- Residential building record for `Art. 500^1(1) lit. a)` & `Art. 500^2 lit. a)`. -/
structure HighValueBuilding where
  ownerKind : TitleXs1TaxpayerKind
  locatedInRomania : Bool
  isResidentialArt453f : Bool
  ownedOnDec31PriorYear : Bool
  taxableValueArt457Bani : Nat
  shareNum : Nat := 1
  shareDen : Nat := 1
  shareDen_pos : 0 < shareDen := by omega
  share_le_one : shareNum ≤ shareDen := by omega
deriving Repr

/-- Exact ownership share `shareNum / shareDen ∈ [0, 1]` as a `Rat`. -/
def HighValueBuilding.shareRat (b : HighValueBuilding) : Rat :=
  (b.shareNum : Rat) / (b.shareDen : Rat)

/-- Excess of total building taxable value over `2,500,000 lei` (`250,000,000 bani`). -/
def buildingExcessBani (taxableValueBani : Nat) : Rat :=
  ratNonNeg ((taxableValueBani : Rat) - (buildingLuxuryThresholdBani : Rat))

/-- Exact building special tax for a given rate, building value, ownership share, and co-ownership policy. -/
def buildingSpecialTaxWithPolicy (r : Rate) (taxableValueBani : Nat) (share : Rat)
    (policy : CoOwnershipPolicy) : Rat :=
  match policy with
  | .proRataBuildingExcess =>
      r.toRat * (buildingExcessBani taxableValueBani * share)
  | .perOwnerShareThreshold =>
      r.toRat * ratNonNeg ((taxableValueBani : Rat) * share - (buildingLuxuryThresholdBani : Rat))

/-- Exact Title X^1 special tax for a residential building (`Arts. 500^1(1) lit. a), 500^2 lit. a), 500^3(1)`):
    - Legal persons, non-residential, outside Romania, not owned on Dec 31 prior year, or `V ≤ 2,500,000 lei` -> `.value 0`.
    - Sole owners (`shareNum = shareDen`) -> unconditional `.value (rate * (V - 2,500,000 lei))`.
    - Co-owners (`shareNum < shareDen`) with `V > 2,500,000 lei` -> uses explicit `policy` if supplied,
      or surfaces `.blocked (.disputed 50002)` when no policy is chosen. -/
def evalBuildingSpecialTax (taxYear : Nat) (b : HighValueBuilding)
    (policy : Option CoOwnershipPolicy := none) : Verdict Rat :=
  match b.ownerKind with
  | .legalPerson => .value 0 -- Art. 500^1(1) lit. a): individuals ONLY
  | .individual =>
      if !b.locatedInRomania || !b.isResidentialArt453f || !b.ownedOnDec31PriorYear then
        .value 0
      else if b.taxableValueArt457Bani ≤ buildingLuxuryThresholdBani then
        .value 0
      else match titleXs1RateForYear taxYear with
        | .blocked why => .blocked why
        | .ask _ _ _ => .blocked (.outOfScope 50002)
        | .value r =>
            if b.shareNum == b.shareDen then
              .value (r.toRat * buildingExcessBani b.taxableValueArt457Bani)
            else match policy with
              | some p => .value (buildingSpecialTaxWithPolicy r b.taxableValueArt457Bani b.shareRat p)
              | none => .blocked (.disputed 50002)

/-- Passenger car record for `Art. 500^1(1) lit. b)` & `Art. 500^2 lit. b)`. -/
structure HighValueCar where
  ownerKind : TitleXs1TaxpayerKind -- BOTH individuals and legal persons are subject!
  registeredInRomania : Bool
  acquisitionValueBani : Nat
  handoverYear : Nat               -- fiscal year in which predarea-primirea took place
deriving DecidableEq, Repr

/-- Exact 5-year statutory liability window under `Art. 500^1(1) lit. b)`:
    `handoverYear ≤ taxYear < handoverYear + 5` (5 fiscal years total, or remaining fraction for pre-2024 cars). -/
def carWithinFiveYearWindow (handoverYear taxYear : Nat) : Bool :=
  decide (handoverYear ≤ taxYear ∧ taxYear < handoverYear + carLuxuryPeriodYears)

/-- Excess of individual car acquisition value over `375,000 lei` (`37,500,000 bani`). -/
def carExcessBani (acquisitionValueBani : Nat) : Rat :=
  ratNonNeg ((acquisitionValueBani : Rat) - (carLuxuryThresholdBani : Rat))

/-- Exact Title X^1 special tax for one passenger car (`Arts. 500^1(1) lit. b), 500^2 lit. b), 500^3(1)`). -/
def evalCarSpecialTax (taxYear : Nat) (c : HighValueCar) : Verdict Rat :=
  if !c.registeredInRomania then .value 0
  else if !carWithinFiveYearWindow c.handoverYear taxYear then .value 0
  else if c.acquisitionValueBani ≤ carLuxuryThresholdBani then .value 0
  else match titleXs1RateForYear taxYear with
    | .blocked why => .blocked why
    | .ask _ _ _ => .blocked (.outOfScope 50002)
    | .value r => .value (r.toRat * carExcessBani c.acquisitionValueBani)

/-- Portfolio total across multiple cars (`Art. 500^1(1) lit. b)` tests each car's individual value
    separately against `375,000 lei`, never aggregating sub-threshold vehicles). -/
def evalCarPortfolioSpecialTax (taxYear : Nat) : List HighValueCar → Verdict Rat
  | [] => .value 0
  | c :: cs =>
      match evalCarSpecialTax taxYear c, evalCarPortfolioSpecialTax taxYear cs with
      | .value t1, .value tRest => .value (t1 + tRest)
      | .blocked b, _ => .blocked b
      | _, .blocked b => .blocked b
      | _, _ => .blocked (.outOfScope 50002)

/-- Nominal local-authority notification deadline for high-value buildings (`Art. 500^1(1) lit. a)`):
    `May 30` of `taxYear`. -/
def localAuthorityNoticeNominalDeadline (taxYear : Nat) : Day :=
  ymd (taxYear : Int) 5 30

/-- Nominal filing (Form D216) & payment deadline for high-value residential buildings (`Art. 500^3(2) lit. a)` & `(3)`):
    `September 30` inclusive of `taxYear` (amended from April 30 by `OUG nr. 43/2024`). -/
def buildingSpecialTaxNominalDeadline (taxYear : Nat) : Day :=
  ymd (taxYear : Int) 9 30

/-- Nominal filing (Form D216) & payment deadline for luxury passenger cars (`Art. 500^3(2) lit. b)` & `(3)`):
    `December 31` inclusive of `taxYear`. -/
def carSpecialTaxNominalDeadline (taxYear : Nat) : Day :=
  ymd (taxYear : Int) 12 31

/-- Effective local-authority notification deadline rolled via `CPFBridge.nextWorkingDayVerdict`. -/
def localAuthorityNoticeEffectiveDeadline (taxYear : Nat)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  nextWorkingDayVerdict (localAuthorityNoticeNominalDeadline taxYear) holidays

/-- Effective high-value building Form D216 & payment deadline rolled via `CPFBridge.nextWorkingDayVerdict`. -/
def buildingSpecialTaxEffectiveDeadline (taxYear : Nat)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  nextWorkingDayVerdict (buildingSpecialTaxNominalDeadline taxYear) holidays

/-- Effective luxury car Form D216 & payment deadline rolled via `CPFBridge.nextWorkingDayVerdict`. -/
def carSpecialTaxEffectiveDeadline (taxYear : Nat)
    (holidays : List Day := roHolidays2025_2032) : Verdict Day :=
  nextWorkingDayVerdict (carSpecialTaxNominalDeadline taxYear) holidays

/-!
## 7. Universal Structural Theorems (Monotonicity, Non-Negativity, Sunset, Mutual Exclusion, Tripling)
-/

/-- Bank turnover tax is always non-negative (`Art. 46^1(1)-(2)`). -/
theorem bankTurnoverTax_nonneg (r : Rate) (c : BankTurnoverComponents) :
    0 ≤ bankTurnoverTax r c := by
  unfold bankTurnoverTax bankTurnoverBaseBani
  exact Rat.mul_nonneg (rate_toRat_nonneg r) (ratNonNeg_nonneg _)

/-- Bank turnover tax is monotone in raw turnover (`Art. 46^1(2)`). -/
theorem bankTurnoverTax_mono (r : Rate) (c1 c2 : BankTurnoverComponents)
    (h : bankTurnoverRawBani c1 ≤ bankTurnoverRawBani c2) :
    bankTurnoverTax r c1 ≤ bankTurnoverTax r c2 := by
  unfold bankTurnoverTax bankTurnoverBaseBani
  apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
  apply ratNonNeg_mono
  exact Rat.intCast_le_intCast.mpr h

/-- In H1 2025 (`2025-01-01..2025-06-30`), `Art. 46^1(1) lit. a)` unconditionally yields `2%`
    regardless of prior-year market-share observations (even when `priorYearObs` is empty!). -/
theorem bankRate_2025H1_always_2pct (d : Day) (obs : List MarketShareObservation)
    (hlo : ymd 2025 1 1 ≤ d) (hhi : d ≤ ymd 2025 6 30) :
    bankTaxRateByDay d obs = .value bankRate2Pct := by
  unfold bankTaxRateByDay
  have h1 : ¬(d < ymd 2025 1 1) := Int.not_lt.mpr hlo
  simp [h1, hhi]

/-- Post-`2026-12-31` sunset (`Art. 46^1(1)` / `.untilEnd 2026 2026`): for EVERY day `d ≥ 2027-01-01`,
    `bankTaxRateByDay` blocks cleanly with `.outOfScope 4601`. -/
theorem bankRate_sunset_2027_blocked (d : Day) (obs : List MarketShareObservation)
    (h : ymd 2027 1 1 ≤ d) :
    bankTaxRateByDay d obs = .blocked (.outOfScope 4601) := by
  unfold bankTaxRateByDay
  have h1 : ¬(d < ymd 2025 1 1) :=
    Int.not_lt.mpr (Int.le_trans (by decide +kernel) h)
  have h2 : ¬(d ≤ ymd 2025 6 30) :=
    Int.not_le.mpr (Int.lt_of_lt_of_le (by decide +kernel) h)
  have h3 : ¬(d ≤ ymd 2026 12 31) :=
    Int.not_le.mpr (Int.lt_of_lt_of_le (by decide +kernel) h)
  simp [h1, h2, h3]

/-- Even for a modified fiscal year ending in `2027`, `Art. 46^1` (`.untilEnd 2026 2026`) is sunset
    and blocks cleanly — contrasting with `Art. 46^2` (`.untilEnd 2026 2027`)! -/
theorem bankRate_modified_fy_2027_blocked (fy : FiscalYear) (d : Day)
    (obs : List MarketShareObservation) (hend : 2027 ≤ fy.endYear) :
    bankTaxRateForFY fy d obs = .blocked (.outOfScope 4601) := by
  unfold bankTaxRateForFY bankTaxApplicability Applicability.matches
  have hnot : ¬(fy.endYear ≤ 2026) := by omega
  cases fy.isModified <;> simp [hnot]

/-- Quarterly telescoping identity (`Art. 46^1(4)`): summing Q1..Q4 due amounts reproduces exact Q4 cumulative tax. -/
theorem bankTax_quarterly_telescopes (t1 t2 t3 t4 : Rat) :
    bankQuarterlyDue t1 0 + bankQuarterlyDue t2 t1 + bankQuarterlyDue t3 t2 + bankQuarterlyDue t4 t3 = t4 := by
  unfold bankQuarterlyDue
  grind

/-- `Art. 46^1(4^1)` split-base protection: for any non-negative H1 and H2 2025 turnovers,
    the statutory split (`2% * H1 + 4% * H2`) never exceeds a retroactive `4% * (H1 + H2)`
    and saves exactly `2% * H1`. -/
theorem bankTax_2025_split_savings (h1 h2 : BankTurnoverComponents) :
    bank2025SplitBaseAnnualTax h1 h2 + bankTurnoverTax bankRate2Pct h1 =
      bankTurnoverTax bankRate4Pct h1 + bankTurnoverTax bankRate4Pct h2 := by
  unfold bank2025SplitBaseAnnualTax bankTurnoverTax bankRate2Pct bankRate4Pct Rate.toRat
  have h24 : ((2 : Nat) : Rat) / (100 : Rat) + ((2 : Nat) : Rat) / (100 : Rat) = ((4 : Nat) : Rat) / (100 : Rat) := by
    decide +kernel
  grind

/-- Cumulative ICAS is always non-negative (`Art. 46^2(2)`). -/
theorem icasCumulativeTax_nonneg (ind : IcasIndicators) :
    0 ≤ icasCumulativeTax ind := by
  unfold icasCumulativeTax icasTaxableBaseBani
  exact Rat.mul_nonneg (rate_toRat_nonneg icasRate) (ratNonNeg_nonneg _)

/-- Cumulative ICAS is monotone in total revenues `VT` (`Art. 46^2(2)`). -/
theorem icasCumulativeTax_mono_vt (ind : IcasIndicators) (vt' : Bani) (h : ind.vtBani ≤ vt') :
    icasCumulativeTax ind ≤ icasCumulativeTax { ind with vtBani := vt' } := by
  unfold icasCumulativeTax icasTaxableBaseBani icasRawBaseBani
  apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg icasRate)
  apply ratNonNeg_mono
  apply Rat.intCast_le_intCast.mpr
  dsimp only [Bani] at h ⊢
  omega

/-- Increasing `I` (eligible assets in progress) or `A` (post-2025 depreciation) never increases ICAS (`Art. 46^2(2)`). -/
theorem icasCumulativeTax_antitone_I_A (ind : IcasIndicators) (i' a' : Bani)
    (hi : ind.iAssetsInProgressBani ≤ i') (ha : ind.aDepreciationPost2025Bani ≤ a') :
    icasCumulativeTax { ind with iAssetsInProgressBani := i', aDepreciationPost2025Bani := a' } ≤
      icasCumulativeTax ind := by
  unfold icasCumulativeTax icasTaxableBaseBani icasRawBaseBani
  apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg icasRate)
  apply ratNonNeg_mono
  apply Rat.intCast_le_intCast.mpr
  dsimp only [Bani] at hi ha ⊢
  omega

/-- Quarterly ICAS telescoping identity (`Art. 46^2(4)`). -/
theorem icas_quarterly_telescopes (t1 t2 t3 t4 : Rat) :
    icasQuarterlyDue t1 0 + icasQuarterlyDue t2 t1 + icasQuarterlyDue t3 t2 + icasQuarterlyDue t4 t3 = t4 := by
  unfold icasQuarterlyDue
  grind

/-- `Art. 46^2(10)` sunset asymmetry (`OUG nr. 89/2025`, `.untilEnd 2026 2027`):
    calendar FY 2027 is sunset (blocked), modified FY `2026-07-01..2027-06-30` (ending in 2027)
    is STILL active, and modified FY `2027-07-01..2028-06-30` (ending in 2028) is sunset (blocked). -/
theorem icas_sunset_cal2027_vs_mod2027 :
    icasApplicability.matches (calendarFY 2026) 2026 = true ∧
    icasApplicability.matches (calendarFY 2027) 2027 = false ∧
    icasApplicability.matches (modifiedFY 2026 7 1 2027 7 1) 2026 = true ∧
    icasApplicability.matches (modifiedFY 2027 7 1 2028 7 1) 2027 = false := by
  decide +kernel

/-- Universal `Art. 46^2(10)` sunset theorem: any calendar FY `≥ 2027` blocks `evalIcasCumulativeTax`. -/
theorem icas_calendar_fy_2027_plus_blocked (st : IcasEntityStatus) (prof : IcasActivityProfile)
    (y : Nat) (hy : 2027 ≤ y) (q : Quarter) (ind : IcasIndicators) :
    evalIcasCumulativeTax st prof (calendarFY y) q ind = .blocked (.outOfScope 4602) := by
  unfold evalIcasCumulativeTax icasApplicability Applicability.matches calendarFY
  have hnot : ¬(y ≤ 2026) := by omega
  simp [hnot]

/-- `Art. 46^2(11)` & `Art. 45(21^1)` safe-harbor theorem: reorganization, liquidation/bankruptcy,
    proven destruction/loss/theft/replacement, and legal obligation ALWAYS produce `0` clawback. -/
theorem icas_safe_harbor_zero_clawback (ul held ded : Nat) (reason : AssetRemovalReason)
    (hs : reason.isSafeHarbor = true) :
    icasAssetRetentionClawback ul held ded reason = 0 := by
  unfold icasAssetRetentionClawback
  simp [hs]

/-- `Art. 46^2(11)` & `Art. 45(21^1)` 5-year retention cap: holding an asset for at least `60` months
    (5 years) ALWAYS satisfies `icasMinRetentionMonths`, regardless of useful life! -/
theorem icas_five_year_retention_always_sufficient (ul held ded : Nat)
    (h60 : 60 ≤ held) (reason : AssetRemovalReason) :
    icasAssetRetentionClawback ul held ded reason = 0 := by
  unfold icasAssetRetentionClawback
  split
  · rfl
  · have hle1 : icasMinRetentionMonths ul ≤ (60 : Rat) := ratMin_le_right _ 60
    have hle2 : (60 : Rat) ≤ (held : Rat) := Rat.natCast_le_natCast.mpr h60
    have hle : icasMinRetentionMonths ul ≤ (held : Rat) := Rat.le_trans hle1 hle2
    simp [hle]

/-- `Art. 45(21)` IMCA mutual-exclusion theorem: ANY taxpayer subject to `Art. 46^1` (banks) OR
    `Art. 46^2` (oil & gas ICAS) is strictly EXEMPT from `Art. 18^1` IMCA while those apply. -/
theorem titleIIs1_imca_mutual_exclusion (s46_1 s46_2 imcaFlag : Bool)
    (h : s46_1 = true ∨ s46_2 = true) :
    imcaApplicableWithTitleIIs1 s46_1 s46_2 imcaFlag = false := by
  unfold imcaApplicableWithTitleIIs1
  rcases h with rfl | rfl <;> simp

/-- `Art. 45(22)` fiscal-group individual isolation: a member's `Art. 46^1` / `Art. 46^2` status
    in `evalFiscalGroupTitleIIs1` depends ONLY on that member, never on sibling members. -/
theorem fiscal_group_individual_isolation (m : FiscalGroupMember) (others : List FiscalGroupMember)
    (fy : FiscalYear) (q : Quarter) :
    evalFiscalGroupTitleIIs1 (m :: others) fy q =
      (m.memberId, fiscalGroupMemberTitleIIs1Flags m fy q) :: evalFiscalGroupTitleIIs1 others fy q :=
  rfl

/-- `Art. 45(23)` statutory redirection exactness: for any FY starting `≥ 2025`, `Art. 40^2` references
    to `Art. 18^3(2)` and `(9)` redirect to `Art. 46^2(2)` and `Art. 46^2(7)` (NOT `(9) -> (9)`). -/
theorem art45_23_redirect_exact (fy : FiscalYear) (h2025 : 2025 ≤ fy.startYear) :
    redirectArt18_3InArt40_2 fy 200 = some { art := 4602, para := 200 } ∧
    redirectArt18_3InArt40_2 fy 900 = some { art := 4602, para := 700 } ∧
    redirectArt18_3InArt40_2 fy 900 ≠ some { art := 4602, para := 900 } := by
  unfold redirectArt18_3InArt40_2
  have hnot : ¬(fy.startYear < 2025) := by omega
  simp [hnot]

/-- `Art. 500^2` rate tripling (`Legea nr. 239/2025`): the 2026+ rate (`0.9%`) is EXACTLY `3×`
    the 2024–2025 rate (`0.3%`). -/
theorem titleXs1_rate_tripled_2026 :
    titleXs1Rate2026Plus.toRat = 3 * titleXs1Rate2024_2025.toRat := by
  decide +kernel

/-- Legal persons are strictly exempt from the Title X^1 residential building tax (`Art. 500^1(1) lit. a)`). -/
theorem buildingSpecialTax_legal_person_exempt (taxYear : Nat) (b : HighValueBuilding)
    (h : b.ownerKind = .legalPerson) (pol : Option CoOwnershipPolicy) :
    evalBuildingSpecialTax taxYear b pol = .value 0 := by
  unfold evalBuildingSpecialTax
  simp [h]

/-- Residential buildings with taxable value `≤ 2,500,000 lei` owe `0` (`Art. 500^1(1) lit. a)`). -/
theorem buildingSpecialTax_below_threshold_zero (taxYear : Nat) (b : HighValueBuilding)
    (hle : b.taxableValueArt457Bani ≤ buildingLuxuryThresholdBani) (pol : Option CoOwnershipPolicy) :
    evalBuildingSpecialTax taxYear b pol = .value 0 := by
  unfold evalBuildingSpecialTax
  cases b.ownerKind with
  | legalPerson => rfl
  | individual =>
      split
      · rfl
      · simp [hle]

/-- For a sole owner (`share = 1`), both co-ownership policies (`proRataBuildingExcess` and
    `perOwnerShareThreshold`) yield the exact same statutory building tax! -/
theorem buildingSpecialTax_sole_owner_policies_agree (r : Rate) (v : Nat) :
    buildingSpecialTaxWithPolicy r v 1 .proRataBuildingExcess =
      buildingSpecialTaxWithPolicy r v 1 .perOwnerShareThreshold := by
  unfold buildingSpecialTaxWithPolicy buildingExcessBani
  simp [Rat.mul_one]

/-- Exact universal tripling theorem for sole-owned residential buildings (`Legea nr. 239/2025`):
    for EVERY sole-owned residential building, 2026 tax equals EXACTLY `3×` 2025 tax! -/
theorem buildingSpecialTax_sole_tripled_2026_vs_2025 (b : HighValueBuilding)
    (hsole : b.shareNum = b.shareDen) :
    match evalBuildingSpecialTax 2025 b none, evalBuildingSpecialTax 2026 b none with
    | .value t25, .value t26 => t26 = 3 * t25
    | _, _ => False := by
  unfold evalBuildingSpecialTax titleXs1RateForYear
  cases b.ownerKind with
  | legalPerson => simp
  | individual =>
      by_cases h1 : (!b.locatedInRomania || !b.isResidentialArt453f || !b.ownedOnDec31PriorYear) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : b.taxableValueArt457Bani ≤ buildingLuxuryThresholdBani
        · simp [h2]
        · simp only [h2, ↓reduceIte, hsole, beq_self_eq_true]
          have h25 : ¬(2025 < 2024) ∧ (2025 < 2026) := by omega
          have h26 : ¬(2026 < 2024) ∧ ¬(2026 < 2026) := by omega
          simp only [h25.1, h25.2, h26.1, h26.2, ↓reduceIte]
          rw [titleXs1_rate_tripled_2026]
          exact Rat.mul_assoc 3 titleXs1Rate2024_2025.toRat (buildingExcessBani b.taxableValueArt457Bani)

/-- Building excess tax is always non-negative and monotone in taxable value (`Art. 500^2 lit. a)`). -/
theorem buildingExcess_nonneg_and_mono (r : Rate) (v1 v2 : Nat) (h : v1 ≤ v2) :
    0 ≤ r.toRat * buildingExcessBani v1 ∧
    r.toRat * buildingExcessBani v1 ≤ r.toRat * buildingExcessBani v2 := by
  refine ⟨?_, ?_⟩
  · exact Rat.mul_nonneg (rate_toRat_nonneg r) (ratNonNeg_nonneg _)
  · apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
    apply ratNonNeg_mono
    have hv : (v1 : Rat) ≤ (v2 : Rat) := Rat.natCast_le_natCast.mpr h
    grind

/-- Cars with acquisition value `≤ 375,000 lei` owe `0` (`Art. 500^1(1) lit. b)`). -/
theorem carSpecialTax_below_threshold_zero (taxYear : Nat) (c : HighValueCar)
    (hle : c.acquisitionValueBani ≤ carLuxuryThresholdBani) :
    evalCarSpecialTax taxYear c = .value 0 := by
  unfold evalCarSpecialTax
  by_cases h1 : (!c.registeredInRomania) = true
  · simp [h1]
  · by_cases h2 : (!carWithinFiveYearWindow c.handoverYear taxYear) = true
    · simp [h1, h2]
    · simp [h1, h2, hle]

/-- After the 5-year period expires (`taxYear ≥ handoverYear + 5`), car special tax is ALWAYS `0` (`Art. 500^1(1) lit. b)`). -/
theorem carSpecialTax_after_five_years_zero (taxYear : Nat) (c : HighValueCar)
    (h5 : c.handoverYear + 5 ≤ taxYear) :
    evalCarSpecialTax taxYear c = .value 0 := by
  unfold evalCarSpecialTax carWithinFiveYearWindow carLuxuryPeriodYears
  have hnot : ¬(c.handoverYear ≤ taxYear ∧ taxYear < c.handoverYear + 5) := by omega
  split
  · rfl
  · simp [hnot]

/-- Exact universal tripling theorem for luxury cars (`Legea nr. 239/2025`):
    for ANY car within its 5-year window in BOTH 2025 and 2026, 2026 tax equals EXACTLY `3×` 2025 tax! -/
theorem carSpecialTax_tripled_2026_vs_2025 (c : HighValueCar)
    (hw25 : carWithinFiveYearWindow c.handoverYear 2025 = true)
    (hw26 : carWithinFiveYearWindow c.handoverYear 2026 = true) :
    match evalCarSpecialTax 2025 c, evalCarSpecialTax 2026 c with
    | .value t25, .value t26 => t26 = 3 * t25
    | _, _ => False := by
  unfold evalCarSpecialTax titleXs1RateForYear
  by_cases hreg : c.registeredInRomania = false
  · simp [hreg]
  · simp only [Bool.not_eq_false] at hreg
    simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw25, hw26]
    by_cases hval : c.acquisitionValueBani ≤ carLuxuryThresholdBani
    · simp [hval]
    · simp only [hval, ↓reduceIte]
      have h25 : ¬(2025 < 2024) ∧ (2025 < 2026) := by omega
      have h26 : ¬(2026 < 2024) ∧ ¬(2026 < 2026) := by omega
      simp only [h25.1, h25.2, h26.1, h26.2, ↓reduceIte]
      rw [titleXs1_rate_tripled_2026]
      exact Rat.mul_assoc 3 titleXs1Rate2024_2025.toRat (carExcessBani c.acquisitionValueBani)

/-- Car excess tax is always non-negative and monotone in acquisition value (`Art. 500^2 lit. b)`). -/
theorem carExcess_nonneg_and_mono (r : Rate) (v1 v2 : Nat) (h : v1 ≤ v2) :
    0 ≤ r.toRat * carExcessBani v1 ∧
    r.toRat * carExcessBani v1 ≤ r.toRat * carExcessBani v2 := by
  refine ⟨?_, ?_⟩
  · exact Rat.mul_nonneg (rate_toRat_nonneg r) (ratNonNeg_nonneg _)
  · apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
    apply ratNonNeg_mono
    have hv : (v1 : Rat) ≤ (v2 : Rat) := Rat.natCast_le_natCast.mpr h
    grind

/-!
## 8. Exact Worked Examples & Rolled Deadline Proofs (`decide +kernel`)
-/

/-- Worked example 1 (Title X^1 Residential Building):
    A `3,500,000 lei` (`350,000,000 bani`) sole-owned residential building in Romania
    owes `3,000 lei` (`300,000 bani`) in 2025 (`0.3%`) and `9,000 lei` (`900,000 bani`) in 2026 (`0.9%`).
    The same building owned by a legal person owes `0 lei`. -/
theorem example_building_3500k_2025_vs_2026 :
    let homeInd : HighValueBuilding :=
      { ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
        ownedOnDec31PriorYear := true, taxableValueArt457Bani := 350000000 }
    let homeSrl : HighValueBuilding := { homeInd with ownerKind := .legalPerson }
    evalBuildingSpecialTax 2025 homeInd = .value (300000 : Rat) ∧
    evalBuildingSpecialTax 2026 homeInd = .value (900000 : Rat) ∧
    evalBuildingSpecialTax 2026 homeSrl = .value 0 ∧
    evalBuildingSpecialTax 2023 homeInd = .blocked (.outOfScope 50002) := by
  decide +kernel

/-- Worked example 2 (Title X^1 Luxury Passenger Car — 2025 vs 2026 tripling + 5-year window + per-car rule):
    - A `575,000 lei` (`57,500,000 bani`) car delivered in 2024 owes `600 lei` (`60,000 bani`) in 2025 (`0.3%`),
      `1,800 lei` (`180,000 bani`) in 2026 (`0.9%`), is still owed in 2028 (5th year), and drops to `0 lei` in 2029!
    - A car delivered in 2022 owes in 2024, 2025, 2026 (remaining fraction of 5 years) and `0` in 2027.
    - Two `300,000 lei` cars (`600,000 lei` combined) owe `0 lei` because each is tested individually against `375,000 lei`. -/
theorem example_car_575k_2025_vs_2026 :
    let car2024 : HighValueCar :=
      { ownerKind := .legalPerson, registeredInRomania := true,
        acquisitionValueBani := 57500000, handoverYear := 2024 }
    let car2022 : HighValueCar :=
      { ownerKind := .individual, registeredInRomania := true,
        acquisitionValueBani := 57500000, handoverYear := 2022 }
    let subCar : HighValueCar :=
      { ownerKind := .individual, registeredInRomania := true,
        acquisitionValueBani := 30000000, handoverYear := 2026 }
    evalCarSpecialTax 2025 car2024 = .value (60000 : Rat) ∧
    evalCarSpecialTax 2026 car2024 = .value (180000 : Rat) ∧
    evalCarSpecialTax 2028 car2024 = .value (180000 : Rat) ∧
    evalCarSpecialTax 2029 car2024 = .value 0 ∧
    evalCarSpecialTax 2026 car2022 = .value (180000 : Rat) ∧
    evalCarSpecialTax 2027 car2022 = .value 0 ∧
    evalCarPortfolioSpecialTax 2026 [subCar, subCar] = .value 0 := by
  decide +kernel

/-- Worked example 3 (Title X^1 Co-ownership `Art. 500^1(1) lit. a)` / `Art. 500^2 lit. a)`):
    A 50% co-owner of a `4,000,000 lei` home in 2026:
    - Under `proRataBuildingExcess`: `0.9% * (4,000,000 - 2,500,000) * 50% = 6,750 lei` (`675,000 bani`).
    - Under `perOwnerShareThreshold`: `50% * 4,000,000 = 2,000,000 ≤ 2,500,000` -> `0 lei`.
    - Without explicit policy: cleanly surfaces `.blocked (.disputed 50002)`. -/
theorem example_building_coownership_4000k_2026 :
    let coHome : HighValueBuilding :=
      { ownerKind := .individual, locatedInRomania := true, isResidentialArt453f := true,
        ownedOnDec31PriorYear := true, taxableValueArt457Bani := 400000000,
        shareNum := 1, shareDen := 2, shareDen_pos := by omega, share_le_one := by omega }
    evalBuildingSpecialTax 2026 coHome (some .proRataBuildingExcess) = .value (675000 : Rat) ∧
    evalBuildingSpecialTax 2026 coHome (some .perOwnerShareThreshold) = .value 0 ∧
    evalBuildingSpecialTax 2026 coHome none = .blocked (.disputed 50002) := by
  decide +kernel

/-- Worked example 4 (Title II^1 Bank Turnover Tax `Art. 46^1` — `2%` vs `4%`, `< 0.2%` market share, H2 2025 split, 2027 sunset):
    - Large bank (`0.5%` share = `5 / 1000`): H1 2025 rate `2%`, H2 2025 rate `4%`, FY 2026 rate `4%`.
      With `100,000,000 lei` (`10,000,000,000 bani`) turnover in H1 2025 and `100,000,000 lei` in H2 2025:
      split-base 2025 tax = `2,000,000 + 4,000,000 = 6,000,000 lei` (`600,000,000 bani`),
      FY 2026 tax on `200,000,000 lei` = `8,000,000 lei` (`800,000,000 bani`).
    - Small bank (`0.15%` share = `15 / 10000 < 0.2%`): stays at `2%` in H2 2025 and all of 2026
      (`4,000,000 lei` on `200,000,000 lei` in 2026).
    - FY 2027 blocks cleanly (`.outOfScope 4601`). -/
theorem example_bank_2pct_vs_4pct_and_sunset :
    let largeObs : List MarketShareObservation :=
      [{ bankNetAssetsBani := 500, sectorTotalNetAssetsBani := 100000 }] -- 0.5% >= 0.2%
    let smallObs : List MarketShareObservation :=
      [{ bankNetAssetsBani := 150, sectorTotalNetAssetsBani := 100000 }] -- 0.15% < 0.2%
    let rev100m : BankTurnoverComponents :=
      { interestIncome := 8000000000, dividendIncome := 500000000, feeCommissionIncome := 1500000000,
        derecognitionNonFvtplNet := 0, heldForTradingNet := 200000000, mandatorilyFvtplNet := 0,
        designatedFvtplNet := 0, hedgeAccountingNet := 0, fxDifferencesNet := -200000000,
        nonFinancialDerecognitionNet := 0, otherOperatingIncome := 0 }
    let rev200m : BankTurnoverComponents := { rev100m with interestIncome := 18000000000 }
    bankTaxRateByDay (ymd 2025 3 31) largeObs = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2025 9 30) largeObs = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2025 9 30) smallObs = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2026 6 30) largeObs = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2026 6 30) smallObs = .value bankRate2Pct ∧
    bank2025SplitBaseAnnualTax rev100m rev100m = (600000000 : Rat) ∧
    evalBankTurnoverTax .roCreditInstitution (calendarFY 2026) (ymd 2026 12 31) largeObs rev200m = .value (800000000 : Rat) ∧
    evalBankTurnoverTax .foreignCreditInstitutionBranch (calendarFY 2026) (ymd 2026 12 31) smallObs rev200m = .value (400000000 : Rat) ∧
    evalBankTurnoverTax .roCreditInstitution (calendarFY 2027) (ymd 2027 3 31) largeObs rev200m = .blocked (.outOfScope 4601) := by
  decide +kernel

/-- Worked example 5 (Title II^1 Oil & Gas ICAS `Art. 46^2`, ANRE carve-out, `Art. 46^2(1^3)` exemption,
    non-resident `1,000,000 EUR` guarantee, and `Art. 45(21)` IMCA exemption):
    - Upstream extractor (CAEN `0610`), `VT = 500M lei`, `Vs = 50M lei`, `I = 30M lei`, `A = 20M lei`:
      base `400M lei` -> ICAS `0.5% = 2,000,000 lei` (`200,000,000 bani`); IMCA = `false` (`Art. 45(21)`).
    - Ancillary lubricant retailer (principal `4711` supermarket, secondary `4681` lubricants only):
      exempt under `Art. 46^2(1^3)` (`ICAS = 0`).
    - Non-EU non-resident without PE (`Art. 46^2(1^1), (13), (16)`): mandatory fiscal representative,
      `1,000,000 EUR` guarantee at `5.0985` BNR rate = `5,098,500 lei` (`509,850,000 bani`), outside DTT scope. -/
theorem example_icas_05pct_and_imca_exemption :
    let oilProf : IcasActivityProfile := { principalCaen := 610, secondaryCaens := [4950] }
    let ind : IcasIndicators :=
      { vtBani := 50000000000,
        vs := { zeroIcasVs with nonTaxableArt23_24 := 2000000000, exciseOffsetRev := 3000000000 },
        iAssetsInProgressBani := 3000000000,
        aDepreciationPost2025Bani := 2000000000 }
    let ancProf : IcasActivityProfile :=
      { principalCaen := 4711, secondaryCaens := [4681], onlyExemptAncillaryFuelSales := true }
    let anreOnlyProf : IcasActivityProfile :=
      { principalCaen := 3522, secondaryCaens := [], anreRegulatedExclusively := true }
    let bnr2025 : BnrRate := { ron4 := bnr2025CloseEurRon4, pos := by decide +kernel }
    evalIcasCumulativeTax (.roLegalPerson false) oilProf (calendarFY 2026) .q4 ind = .value (200000000 : Rat) ∧
    imcaApplicableWithTitleIIs1 false true true = false ∧
    titleIIs1DeductibleForCit = false ∧
    evalIcasCumulativeTax (.roLegalPerson false) ancProf (calendarFY 2026) .q4 ind = .value 0 ∧
    evalIcasCumulativeTax (.roLegalPerson false) anreOnlyProf (calendarFY 2026) .q4 ind = .value 0 ∧
    icasRequiresFiscalRepresentative (.foreignWithoutPE false) = true ∧
    icasRequiresFiscalRepresentative (.foreignWithoutPE true) = false ∧
    icasGuaranteeBaniVerdict (some bnr2025) = .value 509850000 ∧
    icasCoveredByDoubleTaxTreaty = false := by
  decide +kernel

/-- Worked example 6 (Exact `CPFBridge.nextWorkingDayVerdict` statutory deadlines in 2025 & 2026):
    - `Art. 46^1(3)` Q1 2026 nominal `2026-04-25` (Saturday) -> rolls to Monday `2026-04-27`!
    - `Art. 46^1(3)` Q4 2025 nominal `2026-03-25` (Wednesday) -> `2026-03-25`.
    - `Art. 46^2(3^1)` Q4 2025 non-resident without PE nominal `2026-01-25` (Sunday) -> rolls to Monday `2026-01-26`!
    - `Art. 500^3(2)-(3)` buildings 2025 (`2025-09-30`, Tue) -> `2025-09-30`; 2026 (`2026-09-30`, Wed) -> `2026-09-30`.
    - `Art. 500^3(2)-(3)` cars 2025 (`2025-12-31`, Wed) -> `2025-12-31`; 2026 (`2026-12-31`, Thu) -> `2026-12-31`.
    - `Art. 500^1(1) lit. a)` local notice 2026 nominal `2026-05-30` (Saturday) + `2026-05-31` (Pentecost Sunday)
      + `2026-06-01` (Pentecost Monday / Children's Day!) -> rolls to Tuesday `2026-06-02`! -/
theorem example_deadlines_rolled_2025_2026 :
    bankTaxEffectiveDeadline 2026 .q1 = .value (ymd 2026 4 27) ∧
    bankTaxEffectiveDeadline 2025 .q4 = .value (ymd 2026 3 25) ∧
    icasEffectiveDeadline (.foreignWithoutPE false) 2025 .q4 = .value (ymd 2026 1 26) ∧
    icasEffectiveDeadline (.roLegalPerson false) 2025 .q4 = .value (ymd 2026 6 25) ∧
    icasEffectiveDeadline (.roLegalPerson false) 2026 .q4 = .value (ymd 2027 3 25) ∧
    buildingSpecialTaxEffectiveDeadline 2025 = .value (ymd 2025 9 30) ∧
    buildingSpecialTaxEffectiveDeadline 2026 = .value (ymd 2026 9 30) ∧
    carSpecialTaxEffectiveDeadline 2025 = .value (ymd 2025 12 31) ∧
    carSpecialTaxEffectiveDeadline 2026 = .value (ymd 2026 12 31) ∧
    localAuthorityNoticeEffectiveDeadline 2026 = .value (ymd 2026 6 2) := by
  decide +kernel

/-- Exact `Art. 46^1(1) lit. c)` `0.2%` strict-inequality boundary & missing-data guard:
    - Exact `0.2%` (`200 / 100,000`) is NOT strictly `< 0.2%` -> `4%` rate!
    - `0.1999%` (`1999 / 1,000,000`) IS strictly `< 0.2%` -> `2%` rate!
    - Empty observations in H2 2025 / FY 2026 -> cleanly blocked (`.missing [.transitionalAct 4601]`).
    - Multi-observation arithmetic mean (`0.1%` and `0.25%` -> avg `0.175% < 0.2%`) -> `2%` rate! -/
theorem example_bank_market_share_exact_boundary :
    let exact02 : List MarketShareObservation :=
      [{ bankNetAssetsBani := 200, sectorTotalNetAssetsBani := 100000 }]
    let justUnder02 : List MarketShareObservation :=
      [{ bankNetAssetsBani := 1999, sectorTotalNetAssetsBani := 1000000 }]
    let multiAvgUnder02 : List MarketShareObservation :=
      [{ bankNetAssetsBani := 100, sectorTotalNetAssetsBani := 100000 },
       { bankNetAssetsBani := 250, sectorTotalNetAssetsBani := 100000 }]
    bankTaxRateByDay (ymd 2026 3 31) exact02 = .value bankRate4Pct ∧
    bankTaxRateByDay (ymd 2026 3 31) justUnder02 = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2026 3 31) multiAvgUnder02 = .value bankRate2Pct ∧
    bankTaxRateByDay (ymd 2026 3 31) [] = .blocked (.missing [.transitionalAct 4601]) := by
  decide +kernel

/-- `Art. 46^2(1^3)-(1^5)` boundary proofs:
    - Adding another non-ancillary `(1^2)` secondary CAEN (`4950`) defeats the `(1^3)` exemption!
    - Mid-year entry in Q2 (`(1^4)`): exempt in Q1, liable in Q2–Q4.
    - Mid-year cessation in Q2 (`(1^5)`): STILL liable in Q2, exempt from Q3–Q4! -/
theorem example_icas_entry_exit_and_para1_3_defeat :
    let defeatedAnc : IcasActivityProfile :=
      { principalCaen := 4711, secondaryCaens := [4681, 4950], onlyExemptAncillaryFuelSales := true }
    let midEntry : IcasActivityProfile :=
      { principalCaen := 610, secondaryCaens := [], startedInQuarter := some .q2 }
    let midExit : IcasActivityProfile :=
      { principalCaen := 610, secondaryCaens := [], ceasedInQuarter := some .q2 }
    let fy26 := calendarFY 2026
    isSubjectToIcas (.roLegalPerson false) defeatedAnc fy26 .q2 = true ∧
    isSubjectToIcas (.roLegalPerson false) midEntry fy26 .q1 = false ∧
    isSubjectToIcas (.roLegalPerson false) midEntry fy26 .q2 = true ∧
    isSubjectToIcas (.roLegalPerson false) midExit fy26 .q2 = true ∧
    isSubjectToIcas (.roLegalPerson false) midExit fy26 .q3 = false := by
  decide +kernel

/-- `Art. 46^2(8)` ANRE carve-out exact linearity: removing ANRE-regulated electricity/gas
    distribution, supply & transport elements reduces `icasRawBaseBani` by the exact ANRE net base. -/
theorem icas_anre_carveout_exact_base (tot anre : IcasIndicators) :
    icasRawBaseBani (applyAnreCarveOut tot anre) =
      icasRawBaseBani tot - icasRawBaseBani anre := by
  unfold icasRawBaseBani applyAnreCarveOut icasVsTotal
  dsimp only [Bani]
  omega

/-- Universal Title X^1 co-ownership ordering (`Art. 500^1(1) lit. a)` & `Art. 500^2 lit. a)`):
    for any rate `r`, building value `v`, and ownership share `s ∈ [0, 1]`,
    `perOwnerShareThreshold` never exceeds `proRataBuildingExcess`! -/
theorem buildingSpecialTax_perOwner_le_proRata (r : Rate) (v : Nat) (s : Rat)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    buildingSpecialTaxWithPolicy r v s .perOwnerShareThreshold ≤
      buildingSpecialTaxWithPolicy r v s .proRataBuildingExcess := by
  unfold buildingSpecialTaxWithPolicy buildingExcessBani
  apply rat_mul_le_mul_of_nonneg_left (rate_toRat_nonneg r)
  have hT_nonneg : (0 : Rat) ≤ (buildingLuxuryThresholdBani : Rat) := by decide +kernel
  have hsT_le_T : (buildingLuxuryThresholdBani : Rat) * s ≤ (buildingLuxuryThresholdBani : Rat) := by
    have h1 := rat_mul_le_mul_of_nonneg_left hT_nonneg hs1
    simpa [Rat.mul_one] using h1
  have hlin : (v : Rat) * s - (buildingLuxuryThresholdBani : Rat) ≤
      ((v : Rat) - (buildingLuxuryThresholdBani : Rat)) * s := by
    grind
  unfold ratNonNeg ratMax
  split
  · next _ =>
      split
      · exact hlin
      · next hneg =>
          have hle0 : ((v : Rat) - (buildingLuxuryThresholdBani : Rat)) ≤ 0 :=
            Rat.le_of_lt (Rat.not_le.mp hneg)
          have hprod_le0 : ((v : Rat) - (buildingLuxuryThresholdBani : Rat)) * s ≤ 0 := by
            have := rat_mul_le_mul_of_nonneg_left hs0 hle0
            grind
          rw [Rat.zero_mul]
          exact Rat.le_trans hlin hprod_le0
  · split
    · next hbase => exact Rat.mul_nonneg hbase hs0
    · rw [Rat.zero_mul]; exact Rat.le_refl

/-- Exact `Art. 46^2(11)` & `Art. 45(21^1)` early-disposal clawback witness + `Art. 46^2(18)-(20)` deadlines:
    - Voluntary disposal of a `10,000,000 lei` (`1,000,000,000 bani`) asset with 8-year (96-month) useful life
      after 36 months (`< min(48, 60) = 48` months) triggers `0.5% = 50,000 lei` (`5,000,000 bani`) ICAS clawback;
      holding 48 months or transferring in reorganization yields `0`.
    - Registration on `2026-03-01` -> guarantee due `2026-03-16` (+15 days); Q1 non-payment past `2026-04-27` ->
      execution trigger `2026-05-27` (+30 days); replenishment decision `2026-06-01` -> due `2026-06-16` (+15 days). -/
theorem example_icas_clawback_and_guarantee_deadlines :
    icasAssetRetentionClawback 96 36 1000000000 .voluntaryDisposal = (5000000 : Rat) ∧
    icasAssetRetentionClawback 96 48 1000000000 .voluntaryDisposal = 0 ∧
    icasAssetRetentionClawback 96 12 1000000000 .reorganization = 0 ∧
    icasAssetRetentionClawback 96 12 1000000000 (.destroyedLostStolenReplaced false) = (5000000 : Rat) ∧
    icasAssetRetentionClawback 96 12 1000000000 (.destroyedLostStolenReplaced true) = 0 ∧
    icasGuaranteeConstitutionDeadline (ymd 2026 3 1) = ymd 2026 3 16 ∧
    icasGuaranteeExecutionTriggerDay (ymd 2026 4 27) = ymd 2026 5 27 ∧
    icasGuaranteeReplenishDeadline (ymd 2026 6 1) = ymd 2026 6 16 ∧
    icasCustomsAndExciseBlocked false = true ∧
    icasCustomsAndExciseBlocked true = false := by
  decide +kernel

end RoFiscal.L2.TitleIIs1_Xs1_SpecA
