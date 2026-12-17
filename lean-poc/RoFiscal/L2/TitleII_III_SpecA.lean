-- ABOUTME: Blind Formalizer A specification of Legea 227/2015 Title II (Profit Tax & IMCA) and Title III (Microenterprise).
-- ABOUTME: Uses core Lean 4.36.0 with exact Rat arithmetic, Verdict uncertainty handling, cycle-safe linked graphs, and SHA-256 citations.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model

namespace RoFiscal.L2.TitleII_III_SpecA

open RoFiscal.Core
open RoFiscal.Corpus

/-! ## 1. Provenance Citations (normalize_v1 256-bit Nat SHA-256 digests from fiscal_code_official.json) -/

/-- Exact statutory nodes formalized in this module, pinned to the 2026 official Fiscal Code snapshot. -/
def titleII_III_cites : List Cite := [
  { art := 1100, para := 100, textSha := 0xaa479bb6bb44401409f963294afce3264c49299eb314093cea35916603d884f5 }, -- Art. 11(1)
  { art := 1600, para := 100, textSha := 0xc935edb40d003e920a36eb45d5116ce5b698ad2347adb1624c528daec2157bed }, -- Art. 16(1)
  { art := 1600, para := 200, textSha := 0x3feb9b0db86b11fc8ebc5ff92c283e546c0f769ca0d7fb3797237282a530b241 }, -- Art. 16(2)
  { art := 1600, para := 500, textSha := 0xde0a9b0f2677036cc4b20e7f5590dfd82a7afa90f468d63dca2566e120ddb6e2 }, -- Art. 16(5)
  { art := 1600, para := 501, textSha := 0x0951951374b90d4da1bdcc1e8ab7a4c2cddc06e0f7650aeb16e8433419df8885 }, -- Art. 16(5^1)
  { art := 1600, para := 600, textSha := 0x2e8f0caf3886f80fe0d122c339f94300c4eb5708e9f7c4e2f622353593a5e121 }, -- Art. 16(6)
  { art := 1700, para := 0,   textSha := 0x3b5bcc9aa6e464d3cb84c2c77c7f53031c5af0dd4d9d8f75d9287c0012effe2b }, -- Art. 17
  { art := 1801, para := 100, textSha := 0x435e699766308f4b6309cc663507c933123714184881c9bd24c74c91f879d98c }, -- Art. 18^1(1)
  { art := 1801, para := 200, textSha := 0xa0eaa4876da3119fe1c1c5571442c10dc7dbbff11a74e3eba4b7f6065aa269b4 }, -- Art. 18^1(2)
  { art := 1801, para := 300, textSha := 0x09d999c17263163b4ec98761f04069efeaf9d6b744e3bcec059eb64309375acf }, -- Art. 18^1(3)
  { art := 1801, para := 400, textSha := 0xd69e2e8fccd26bde2165b46774aec9cbf915059171b8ea4320c5b8d6726af8ce }, -- Art. 18^1(4)
  { art := 1801, para := 500, textSha := 0xad709429ce26a0619918c0c53e39bf8c28221785ab7c4c282c2d11be416d896e }, -- Art. 18^1(5)
  { art := 1801, para := 900, textSha := 0x5d758bf3c7aa19f041d7a8fe7e9fef4307fc726bc322663506f6082c016770d9 }, -- Art. 18^1(9)
  { art := 1801, para := 1000, textSha := 0xad7a8f5dae9cfd8ccf24970c4ebe2b2b3ec5d51afa3401ac0621b1358fe9950b }, -- Art. 18^1(10)
  { art := 1801, para := 1101, textSha := 0xb94c568a9bbca7b32397ec05f55e9b306fd71cbfc4bc7a44aabbb6ae3966de53 }, -- Art. 18^1(11^1)
  { art := 1801, para := 1300, textSha := 0x5e6fad7d8732f0f56aa32015b1a1c539efdc092cebfe3343c3bb5e32c7b9725f }, -- Art. 18^1(13)
  { art := 1801, para := 1400, textSha := 0x7fcb0b8faa296eb1a09b7ba33a02b55c5cfc91df23e50eddd5b4bd461a5445e4 }, -- Art. 18^1(14)
  { art := 1801, para := 1600, textSha := 0x5b744f34b7cfedac851fef4ad2bd2871960c44dc3b8c2f70ebb8c97a04faff5b }, -- Art. 18^1(16)
  { art := 1801, para := 1700, textSha := 0xf24a10348147cc147329ad0b2d9842c591c2cbace8b2d96b82d8fb55775e4002 }, -- Art. 18^1(17)
  { art := 1900, para := 100, textSha := 0x7ab98f8d3d96ea9c681521a195bf4c365e93228d8c07215735cee88123c0911a }, -- Art. 19(1)
  { art := 1900, para := 200, textSha := 0xc03e225a1ce6cdf36b1084bf373cca095b15312859ccaa300ccdcfc62772534a }, -- Art. 19(2)
  { art := 3100, para := 100, textSha := 0x611b5208db716edceac3488f1e78485890d1027fddb991782cb5ff5a2236a902 }, -- Art. 31(1)
  { art := 3100, para := 500, textSha := 0xad016f892d55231a1820c6d3a1b55d9e356cfeaef125b1c161a8af93bbfb4f5b }, -- Art. 31(5)
  { art := 3100, para := 700, textSha := 0x45b547a9f88b454c78f75feab8fcf289a47a9baf622498a2ea30b6f5ff955e53 }, -- Art. 31(7)
  { art := 3100, para := 800, textSha := 0x83760b106b85ac7bf8c5132d58b54a6c3ef20c23f584e73b426963411852dd89 }, -- Art. 31(8)
  { art := 4700, para := 100, textSha := 0x857149ed27b06de64beee27ac58ff2c06ac1f89303b746f1e4c2d3707401293d }, -- Art. 47(1)
  { art := 4700, para := 101, textSha := 0x3a3a018924b05a705a1ee5b4e1042890e8bd230c382d1ff998bf3c34c1cab00f }, -- Art. 47(1^1)
  { art := 4700, para := 300, textSha := 0x16546c90e1708dbf612d6223c81c2bd05922adb5b67c9d349d880fc7ff2a1011 }, -- Art. 47(3)
  { art := 4700, para := 400, textSha := 0x1d3e9126ab7ed4392a8226a78821d78df84b4f11145b7b670c1495e601a08112 }, -- Art. 47(4)
  { art := 4800, para := 100, textSha := 0x07a5e6db6275560354ebc16de48f87f540e529e333eede30f3bace8ee8159593 }, -- Art. 48(1)
  { art := 4800, para := 200, textSha := 0xb830ce861da29bb1925d3542cd39e53614d96beb4b65d63117be18f3979f3c5a }, -- Art. 48(2)
  { art := 4800, para := 201, textSha := 0x33627e15790f9a78c313f50df30541303acd1a1668ef1f16c3f559c51d081985 }, -- Art. 48(2^1)
  { art := 4800, para := 202, textSha := 0x2bccb0552f603e4699cff19cbe781ee250c31f70891ce94b9b408f26b7a64670 }, -- Art. 48(2^2)
  { art := 4800, para := 203, textSha := 0x32740256de299d97e6191387167d48ebbccef3176c5c68df72dd2cdc7399880a }, -- Art. 48(2^3)
  { art := 4800, para := 300, textSha := 0x181a69269ec194f650d17b6b6e4004c6faa2572ad15473801f3623d9558d8f23 }, -- Art. 48(3)
  { art := 4800, para := 301, textSha := 0x14fc7608129eebfe53fdf9146af8a39a5947381857b621aea9ddc4217b9b1258 }, -- Art. 48(3^1)
  { art := 4800, para := 302, textSha := 0xf19f7e6c0148aa4f6e49bf12cd11e05c626a8bbc60775af0d4d64dba4523b458 }, -- Art. 48(3^2)
  { art := 4800, para := 303, textSha := 0x019100ed13753e271a4448e697add48638d253a4cc104a0599c0ec10dbae64e1 }, -- Art. 48(3^3)
  { art := 4900, para := 0,   textSha := 0x939785710be99e469c3ecadbf90490dc1947e0d2088da330c2183b1db416a66e }, -- Art. 49
  { art := 5000, para := 100, textSha := 0xc0fe44330b67d1ca554c3798979e29ae55d0bc70861b4f1e41570380a4d50cf1 }, -- Art. 50(1)
  { art := 5000, para := 200, textSha := 0x79ca42dc9c79b8a44115c50021483d16bca35ab8faf5b9d529f275edc939c47c }, -- Art. 50(2)
  { art := 5100, para := 100, textSha := 0x32fb3b913a1e461915d8ecf211b12a7b540b5c77b3364ecc20d7ee5dba30ae26 }, -- Art. 51(1)
  { art := 5100, para := 400, textSha := 0x6934e14d9c3b608331613b80e41865cf306750559a8af1ee7edd5299c9258d82 }, -- Art. 51(4)
  { art := 5200, para := 100, textSha := 0x597fe0c5f5f88fbec4c9ff404fb85fb01d91fcb37dc8b439e6c0bd8c923328c9 }, -- Art. 52(1)
  { art := 5200, para := 200, textSha := 0x8c588294e25c3212dfb17f5df1c8bbfd0a51eb2d97d3ea3a7bcb3938876348d6 }, -- Art. 52(2)
  { art := 5200, para := 300, textSha := 0x254b4b8897541e462db55baf276f2023e6248961566589517a4351719cecb71d }, -- Art. 52(3)
  { art := 5200, para := 400, textSha := 0xb05d25df15fc2d37d3fc9f444206440785d1e78c5faa41f9444a0aad746efd67 }, -- Art. 52(4)
  { art := 5200, para := 500, textSha := 0xc06169862512243ca4edeed6b70b7fcc9ce46f88a83f8a06edf0292bc26dd04f }, -- Art. 52(5)
  { art := 5200, para := 501, textSha := 0xe4a236417b4d344a2c8ce4d2fa62f4f026c5bae44da15f5fc3241484545a2fca }, -- Art. 52(5^1)
  { art := 5200, para := 502, textSha := 0xc49b42adcc1465deccd46fefe83c8d70182e0e9ea73010aaf6e948fa404d679d }, -- Art. 52(5^2)
  { art := 5200, para := 600, textSha := 0xb39554b1925795be2ccd42e8c54f83f9433cec979a1f1b7c7a4266a19c9b6ab5 }, -- Art. 52(6)
  { art := 5200, para := 700, textSha := 0xd2c8ffbd7cadc7c53ab087235ef7b181ef11a9c7bb880a033ff6325c6a95c74b }, -- Art. 52(7)
  { art := 5300, para := 100, textSha := 0x4e31e4eba9e54fea368ddf8812a015fee7d8410e0d77fe5a8a5bfc2788165521 }, -- Art. 53(1)
  { art := 5300, para := 200, textSha := 0x1278610732b364b33b7a3698ab0abd96ffefaac588e3b2306095aea0a950bb31 }, -- Art. 53(2)
  { art := 5400, para := 100, textSha := 0x3790f7a22f09b781b44004ef4e1853e5c50d98f7866c7fc4785e2b7b039f5687 }, -- Art. 54(1)
  { art := 5400, para := 300, textSha := 0x6ee73d4031ffeeace93ba3da7eb8892beb931d027876c46215043a37449577c4 }, -- Art. 54(3)
  { art := 5500, para := 200, textSha := 0xb39bec637481bd04975920f963cd9cb205c055c6ccbe57761610ecd90b3e19db }, -- Art. 55(2)
  { art := 5500, para := 500, textSha := 0x42bacefb202616a36f2092bca2eb5d35dcf07373ea0957a6bc5b9a144f0c5bea }, -- Art. 55(5)
  { art := 5600, para := 100, textSha := 0xd6d57e91d7d9cbd2cd02383bff472932c4c851cd42ba40571ce18c4a9f0de44b }  -- Art. 56(1)
]

theorem titleII_III_cites_count : titleII_III_cites.length = 59 := by
  decide +kernel

/-! ## 2. Exact Rat Helpers (Core Lean 4.36.0) -/

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Non-negative clamp for exact rational values. -/
def ratNonNeg (a : Rat) : Rat :=
  ratMax 0 a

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

private theorem rat_natCast_pos_of_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  have h : ((0 : Nat) : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr hn
  exact h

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

theorem ratMax_nonneg_left (a : Rat) : 0 ≤ ratNonNeg a := by
  unfold ratNonNeg ratMax
  split
  · next h => exact h
  · exact Rat.le_refl

/-! ## 3. Title III — Linked Enterprise Graph (Art. 47 alin. (1^1)) -/

/-- Unique identifier for a legal person, shareholder/controller, or unincorporated economic form. -/
abbrev EntityId := Nat

/-- Legal form classification relevant to Art. 47 alin. (1^1) lit. a)-d). -/
inductive EntityKind where
  | romanianLegalPerson      -- persoana juridica romana (SRL, SA, etc.)
  | pfaUnincorporated        -- PFA / II / IF / other unincorporated economic form (lit. d)
  | naturalOrForeignPerson   -- common controller under lit. c)/d) whose own income is not cumulated directly
deriving DecidableEq, Repr

/-- Node in the Art. 47(1^1) enterprise graph.
    For a Romanian legal person, `turnoverBani` is its accounting `cifra de afaceri` (Art. 54(1)).
    For a PFA/II/IF under lit. d), `turnoverBani` is its accounting revenues or annual income norm. -/
structure EntityNode where
  id : EntityId
  kind : EntityKind
  turnoverBani : Nat
  isIncomeNormPfa : Bool := false
deriving DecidableEq, Repr

/-- Direct or indirect ownership/voting or board appointment link between `holder` and `target`.
    Per Art. 47(1^1), control triggers at STRICTLY OVER 25% (`shareNum / shareDen > 1 / 4`)
    or right to appoint/revoke the administrator or majority of board/management/supervisory body. -/
structure ControlEdge where
  holder : EntityId
  target : EntityId
  shareNum : Nat
  shareDen : Nat
  shareDen_pos : 0 < shareDen
  canAppointBoard : Bool := false
deriving Repr

/-- Exact check `shareNum / shareDen > 25%` without floating point or integer truncation. -/
def ControlEdge.exceeds25Pct (e : ControlEdge) : Bool :=
  decide (e.shareNum * 4 > e.shareDen)

/-- Qualifying control link for Art. 47(1^1) lit. a), b), c): >25% stake/votes OR board appointment right. -/
def ControlEdge.isQualifyingControl (e : ControlEdge) : Bool :=
  e.exceeds25Pct || e.canAppointBoard

/-- Finite enterprise graph representing SRL-to-SRL and shareholder-to-PFA links under Art. 47(1^1).
    Cycles in `controls` are permitted and never cause non-termination or double counting. -/
structure LinkedEntityGraph where
  nodes : List EntityNode
  controls : List ControlEdge
  pfaLinks : List (EntityId × EntityId) -- (shareholderId, pfaEntityId) for Art. 47(1^1) lit. d)
deriving Repr

/-- Deduplicate nodes by `EntityId` (preserving first occurrence) so cyclic graphs never double-count. -/
def dedupNodesAux (seen : List EntityId) : List EntityNode → List EntityNode
  | [] => []
  | n :: rest =>
      if seen.contains n.id then dedupNodesAux seen rest
      else n :: dedupNodesAux (n.id :: seen) rest

def dedupNodes (nodes : List EntityNode) : List EntityNode :=
  dedupNodesAux [] nodes

def LinkedEntityGraph.isRoLegal (g : LinkedEntityGraph) (id : EntityId) : Bool :=
  g.nodes.any (fun n => n.id == id && n.kind == .romanianLegalPerson)

def LinkedEntityGraph.isPfa (g : LinkedEntityGraph) (id : EntityId) : Bool :=
  g.nodes.any (fun n => n.id == id && n.kind == .pfaUnincorporated)

def LinkedEntityGraph.hasControl (g : LinkedEntityGraph) (h t : EntityId) : Bool :=
  g.controls.any (fun e => e.holder == h && e.target == t && e.isQualifyingControl)

def LinkedEntityGraph.hasOver25Share (g : LinkedEntityGraph) (h t : EntityId) : Bool :=
  g.controls.any (fun e => e.holder == h && e.target == t && e.exceeds25Pct)

/-- Art. 47(1^1) lit. a): Romanian LP `x` holds >25% or board appointment right in Romanian LP `y`. -/
def LinkedEntityGraph.linkedLitA (g : LinkedEntityGraph) (x y : EntityId) : Bool :=
  g.isRoLegal x && g.isRoLegal y && g.hasControl x y

/-- Art. 47(1^1) lit. b): Romanian LP `y` holds >25% or board appointment right in Romanian LP `x`. -/
def LinkedEntityGraph.linkedLitB (g : LinkedEntityGraph) (x y : EntityId) : Bool :=
  g.isRoLegal x && g.isRoLegal y && g.hasControl y x

/-- Art. 47(1^1) lit. c): Some common person `p` (natural or legal, Romanian or foreign) holds >25%
    or board appointment right in both Romanian LP `x` and Romanian LP `y`.
    If `p` is itself a Romanian LP, `linkedLitB` also captures `p`'s own revenues as mandated by lit. c) sentence 2. -/
def LinkedEntityGraph.linkedLitC (g : LinkedEntityGraph) (x y : EntityId) : Bool :=
  g.isRoLegal x && g.isRoLegal y &&
    g.controls.any (fun e => e.target == x && e.isQualifyingControl && g.hasControl e.holder y)

/-- Art. 47(1^1) lit. d): Some shareholder `p` holding >25% of Romanian LP `x` also operates
    PFA/II/IF/unincorporated form `pfaId`. (Lit. d specifies >25% stake/votes, not board appointment.) -/
def LinkedEntityGraph.linkedLitD (g : LinkedEntityGraph) (x pfaId : EntityId) : Bool :=
  g.isRoLegal x && g.isPfa pfaId &&
    g.pfaLinks.any (fun pair => pair.2 == pfaId && g.hasOver25Share pair.1 x)

/-- Direct 1-hop statutory linkage under Art. 47(1^1) lit. a)-d). -/
def LinkedEntityGraph.directlyLinked (g : LinkedEntityGraph) (x y : EntityId) : Bool :=
  g.linkedLitA x y || g.linkedLitB x y || g.linkedLitC x y || g.linkedLitD x y

/-- One-hop linked predicate for `root`: includes `root` itself plus every directly linked entity. -/
def LinkedEntityGraph.inOneHopGroup (g : LinkedEntityGraph) (root y : EntityId) : Bool :=
  (y == root) || g.directlyLinked root y

/-- Structurally terminating fuel-bounded transitive step over `g.nodes` (handles arbitrary cycles). -/
def LinkedEntityGraph.expandStep (g : LinkedEntityGraph) (visited : List EntityId) : List EntityId :=
  let nextIds := g.nodes.filterMap fun n =>
    if visited.contains n.id then none
    else if visited.any (fun u => g.isRoLegal u && g.directlyLinked u n.id) then some n.id
    else none
  visited ++ nextIds

def LinkedEntityGraph.expandFuel (g : LinkedEntityGraph) : Nat → List EntityId → List EntityId
  | 0, visited => visited
  | k + 1, visited => g.expandFuel k (g.expandStep visited)

/-- Cycle-safe transitive closure of linked entities starting from `root` (bounded by `g.nodes.length`). -/
def LinkedEntityGraph.linkedClosureIds (g : LinkedEntityGraph) (root : EntityId) : List EntityId :=
  g.expandFuel g.nodes.length [root]

def LinkedEntityGraph.inClosureGroup (g : LinkedEntityGraph) (root y : EntityId) : Bool :=
  (g.linkedClosureIds root).contains y

/-- Sum turnover of deduplicated nodes matching `keep`. -/
def sumFilteredNodes (nodes : List EntityNode) (keep : EntityId → Bool) : Nat :=
  match nodes with
  | [] => 0
  | n :: rest => (if keep n.id then n.turnoverBani else 0) + sumFilteredNodes rest keep

/-- Cumulated turnover for Art. 47(1)(c) under 1-hop Art. 47(1^1) linkage (zero double-counting). -/
def LinkedEntityGraph.cumulatedTurnoverOneHop (g : LinkedEntityGraph) (root : EntityId) : Nat :=
  sumFilteredNodes (dedupNodes g.nodes) (g.inOneHopGroup root)

/-- Cumulated turnover for Art. 47(1)(c) under transitive closure linkage (cycle-safe, zero double-counting). -/
def LinkedEntityGraph.cumulatedTurnoverClosure (g : LinkedEntityGraph) (root : EntityId) : Nat :=
  sumFilteredNodes (dedupNodes g.nodes) (g.inClosureGroup root)

/-- Generic monotonicity of `sumFilteredNodes` under pointwise strengthening of the inclusion predicate. -/
theorem sumFilteredNodes_monotone_pred (nodes : List EntityNode) (p q : EntityId → Bool)
    (hpq : ∀ id, p id = true → q id = true) :
    sumFilteredNodes nodes p ≤ sumFilteredNodes nodes q := by
  induction nodes with
  | nil => simp [sumFilteredNodes]
  | cons n rest ih =>
      simp only [sumFilteredNodes]
      cases hp : p n.id with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      | true =>
          have hq : q n.id = true := hpq n.id hp
          simp only [hq, ↓reduceIte]
          omega

/-- Monotonicity of `sumFilteredNodes` under pointwise non-decreasing turnover updates. -/
def sumFilteredNodesWith (nodes : List EntityNode) (keep : EntityId → Bool) (revOf : EntityNode → Nat) : Nat :=
  match nodes with
  | [] => 0
  | n :: rest => (if keep n.id then revOf n else 0) + sumFilteredNodesWith rest keep revOf

theorem sumFilteredNodesWith_monotone_rev (nodes : List EntityNode) (keep : EntityId → Bool)
    (r₁ r₂ : EntityNode → Nat) (hle : ∀ n, r₁ n ≤ r₂ n) :
    sumFilteredNodesWith nodes keep r₁ ≤ sumFilteredNodesWith nodes keep r₂ := by
  induction nodes with
  | nil => simp [sumFilteredNodesWith]
  | cons n rest ih =>
      simp only [sumFilteredNodesWith]
      cases hk : keep n.id with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      | true =>
          simp only [↓reduceIte]
          have h := hle n
          omega

private theorem any_monotone_append {α : Type} (xs ys : List α) (f : α → Bool)
    (h : xs.any f = true) : (xs ++ ys).any f = true := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
      simp only [List.cons_append, List.any_cons, Bool.or_eq_true] at h ⊢
      rcases h with ha | ht
      · exact Or.inl ha
      · exact Or.inr (ih ht)

/-- Invariant: Adding control edges or PFA links to a `LinkedEntityGraph` (keeping `nodes` fixed)
    monotonically preserves or increases `cumulatedTurnoverOneHop`! -/
theorem linked_graph_cumulation_monotone (g : LinkedEntityGraph)
    (extraControls : List ControlEdge) (extraPfaLinks : List (EntityId × EntityId)) (root : EntityId) :
    g.cumulatedTurnoverOneHop root ≤
      ({ nodes := g.nodes
         controls := g.controls ++ extraControls
         pfaLinks := g.pfaLinks ++ extraPfaLinks : LinkedEntityGraph }).cumulatedTurnoverOneHop root := by
  let g' : LinkedEntityGraph :=
    { nodes := g.nodes
      controls := g.controls ++ extraControls
      pfaLinks := g.pfaLinks ++ extraPfaLinks }
  change sumFilteredNodes (dedupNodes g.nodes) (g.inOneHopGroup root) ≤
         sumFilteredNodes (dedupNodes g.nodes) (g'.inOneHopGroup root)
  apply sumFilteredNodes_monotone_pred
  intro y hy
  have hCtrl : ∀ h t, g.hasControl h t = true → g'.hasControl h t = true := fun h t hc =>
    any_monotone_append g.controls extraControls _ hc
  have hShare : ∀ h t, g.hasOver25Share h t = true → g'.hasOver25Share h t = true := fun h t hs =>
    any_monotone_append g.controls extraControls _ hs
  simp only [LinkedEntityGraph.inOneHopGroup, Bool.or_eq_true] at hy ⊢
  rcases hy with hself | hdir
  · exact Or.inl hself
  · right
    simp only [LinkedEntityGraph.directlyLinked, Bool.or_eq_true] at hdir ⊢
    rcases hdir with ((hA | hB) | hC) | hD
    · left; left; left
      simp only [LinkedEntityGraph.linkedLitA, Bool.and_eq_true] at hA ⊢
      exact ⟨hA.1, hCtrl root y hA.2⟩
    · left; left; right
      simp only [LinkedEntityGraph.linkedLitB, Bool.and_eq_true] at hB ⊢
      exact ⟨hB.1, hCtrl y root hB.2⟩
    · left; right
      simp only [LinkedEntityGraph.linkedLitC, Bool.and_eq_true] at hC ⊢
      refine ⟨hC.1, ?_⟩
      rcases List.any_eq_true.mp hC.2 with ⟨e, heMem, heCond⟩
      simp only [Bool.and_eq_true] at heCond
      apply List.any_eq_true.mpr
      refine ⟨e, List.mem_append_left extraControls heMem, ?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨heCond.1, hCtrl e.holder y heCond.2⟩
    · right
      simp only [LinkedEntityGraph.linkedLitD, Bool.and_eq_true] at hD ⊢
      refine ⟨hD.1, ?_⟩
      rcases List.any_eq_true.mp hD.2 with ⟨pair, hpMem, hpCond⟩
      simp only [Bool.and_eq_true] at hpCond
      apply List.any_eq_true.mpr
      refine ⟨pair, List.mem_append_left extraPfaLinks hpMem, ?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨hpCond.1, hShare pair.1 root hpCond.2⟩

/-- Sanity check on a 2-entity cyclic graph `1 ↔ 2` (each holds 50% of the other): terminates and
    counts each entity's turnover exactly once (300,000 + 250,000 = 550,000 RON in bani). -/
theorem linked_cycle_no_double_count :
    let g : LinkedEntityGraph := {
      nodes := [
        { id := 1, kind := .romanianLegalPerson, turnoverBani := 30000000 },
        { id := 2, kind := .romanianLegalPerson, turnoverBani := 25000000 }
      ]
      controls := [
        { holder := 1, target := 2, shareNum := 50, shareDen := 100, shareDen_pos := by omega },
        { holder := 2, target := 1, shareNum := 50, shareDen := 100, shareDen_pos := by omega }
      ]
      pfaLinks := []
    }
    g.cumulatedTurnoverClosure 1 = 55000000 ∧ g.cumulatedTurnoverOneHop 1 = 55000000 := by
  decide +kernel

/-! ## 4. Title III — Employee Condition, Excluded Sectors, Eligibility, Exit, and Base -/

/-- Microenterprise flat tax rate for FY 2026: 1% (Art. 51 alin. (1); 3% rate repealed). -/
def microRate2026 : Rate :=
  { num := 1, den := 100, den_pos := by omega }

/-- Fiscal quarters of a calendar year (Art. 50 alin. (1): micro fiscal year is always the calendar year). -/
inductive Quarter where
  | q1 | q2 | q3 | q4
deriving DecidableEq, Repr

def Quarter.toNat : Quarter → Nat
  | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4

/-- Following quarter within the same calendar year (`none` for Q4, meaning next fiscal year). -/
def Quarter.next : Quarter → Option Quarter
  | .q1 => some .q2
  | .q2 => some .q3
  | .q3 => some .q4
  | .q4 => none

/-- Qualifying labor/mandate contracts under Art. 51 alin. (4). -/
inductive EmploymentContract where
  | fullTimeCIM
  | partTimeCIM (hoursPerWeek : Nat) (fullNormHours : Nat) (hpos : 0 < fullNormHours)
  | mandateContract (grossRemunerationBani : Nat)
deriving Repr

/-- Exact FTE fraction of a single contract (used for summing part-time norms under Art. 51(4)(a)). -/
def partTimeFraction : EmploymentContract → Rat
  | .partTimeCIM h n _ => (h : Rat) / (n : Rat)
  | _ => 0

def partTimeFteSum (contracts : List EmploymentContract) : Rat :=
  contracts.foldl (fun acc c => acc + partTimeFraction c) 0

/-- Art. 51 alin. (4): satisfies "at least one employee" via full-time CIM, part-time sum ≥ 1 FTE,
    or administration/mandate contract remunerated at ≥ gross national minimum wage. -/
def hasActiveEmployee (contracts : List EmploymentContract) (minWageBani : Nat) : Bool :=
  contracts.any (fun c => match c with | .fullTimeCIM => true | _ => false) ||
  decide (1 ≤ partTimeFteSum contracts) ||
  contracts.any (fun c => match c with
    | .mandateContract rem => decide (minWageBani ≤ rem)
    | _ => false)

/-- Statutory grace periods and suspension exceptions for Art. 47(1)(g). -/
inductive EmployeeGraceStatus where
  | none
  | newlyIncorporated (daysSinceRegistration : Nat)              -- Art. 48(3): ≤ 90 days inclusive
  | resumedFromInactivity (daysSinceMention : Nat)               -- Art. 48(3^2): ≤ 30 days inclusive
  | suspended (suspensionDays : Nat) (firstOccurrenceInYear : Bool) -- Art. 48(3^1): < 30 days & 1st time
  | medicalLeave (cumulatedDaysInYear : Nat)                     -- Art. 48(3^3): ≤ 30 days cumulated
  | singleEmployeeReplaced (daysToReplace : Nat) (indefiniteOrMin12Mo : Bool) -- Art. 52(3): ≤ 30 days
deriving DecidableEq, Repr

def EmployeeGraceStatus.satisfiesEmployeeRule : EmployeeGraceStatus → Bool
  | .none => false
  | .newlyIncorporated d => decide (d ≤ 90)
  | .resumedFromInactivity d => decide (d ≤ 30)
  | .suspended d first => first && decide (d < 30)
  | .medicalLeave d => decide (d ≤ 30)
  | .singleEmployeeReplaced d okType => okType && decide (d ≤ 30)

/-- Excluded legal forms and sectors under Art. 47 alin. (3) lit. a)-i). -/
inductive ExcludedSector where
  | none
  | depositGuaranteeFund                              -- lit. a)
  | investorCompensationFund                          -- lit. b)
  | privatePensionGuaranteeFund                       -- lit. c)
  | policyholderGuaranteeFund                         -- lit. d)
  | fiscallyTransparentEntity                         -- lit. e)
  | banking                                           -- lit. f)
  | insuranceOrCapitalMarkets                         -- lit. g) general
  | secondaryInsuranceIntermediary (distRevBani totalRevBani : Nat) -- lit. g) exception if ≤ 15% inclusive
  | gambling                                          -- lit. h)
  | oilAndGas                                         -- lit. i)
deriving DecidableEq, Repr

/-- Exact check for Art. 47(3) exclusion (including exact ≤ 15% test for secondary insurance intermediaries). -/
def isExcludedMicroSector : ExcludedSector → Bool
  | .none => false
  | .secondaryInsuranceIntermediary distRev totalRev =>
      -- Exception applies if distribution revenues ≤ 15% inclusive of total revenues:
      -- `distRev / totalRev ≤ 15 / 100 ↔ distRev * 100 ≤ totalRev * 15`.
      !(decide (distRev * 100 ≤ totalRev * 15))
  | _ => true

/-- Reasons a legal person fails microenterprise eligibility under Art. 47 / Art. 48. -/
inductive MicroDisqualifier where
  | notRomanianLegalPerson           -- Art. 47(1) chapeau
  | didNotOptIn                      -- Art. 48(1)
  | excludedSector                   -- Art. 47(3)
  | stateOrUatCapital                -- Art. 47(1)(d)
  | dissolutionWithLiquidation       -- Art. 47(1)(e)
  | noQualifyingEmployee             -- Art. 47(1)(g) & Art. 51(4)
  | shareholderMultiMicroNotSelected -- Art. 47(1)(h) & Art. 47(4)
  | lateAnnualFinancialStatements    -- Art. 47(1)(i) & Art. 48(2) (31.03.2026 for FY 2026)
  | turnoverOver100kEur              -- Art. 47(1)(c) & Art. 47(1^1)
  | artificialFragmentationArt11     -- Art. 11(1) reclassification
deriving DecidableEq, Repr

/-- Eligibility verdict payload for Title III. -/
inductive MicroEligibility where
  | eligible
  | ineligible (reasons : List MicroDisqualifier)
deriving DecidableEq, Repr

/-- Complete typed fact record for evaluating microenterprise eligibility (Art. 47 & Art. 48). -/
structure MicroFacts where
  entityId : EntityId
  taxYear : Nat
  isRomanianLegalPerson : Bool
  optedIn : Bool
  inTemporaryInactivity : Bool := false         -- Art. 48(2^3): preserves existing micro status
  isExistingMicro : Bool := false
  isNewlyIncorporated : Bool := false           -- Art. 48(3): first year entry rule
  excludedSector : ExcludedSector := .none      -- Art. 47(3)
  heldByStateOrUAT : Bool := false              -- Art. 47(1)(d)
  inDissolutionWithLiquidation : Bool := false  -- Art. 47(1)(e)
  contracts : List EmploymentContract := []     -- Art. 51(4)
  minWageBani : Nat                             -- Art. 51(4)(b)
  employeeGrace : EmployeeGraceStatus := .none  -- Art. 48(3)/(3^1)/(3^2)/(3^3)
  otherEligibleMicrosOfOver25Shareholder : Nat := 0 -- Art. 47(1)(h) & Art. 47(4)
  designatedAsSoleMicroByMar31 : Bool := true   -- Art. 47(4)
  hasFilingObligation : Bool := true
  annualStatementsFiledOnTime : Bool := true    -- Art. 47(1)(i) & Art. 48(2)
  linkedGraph : LinkedEntityGraph
  useTransitiveLinkedClosure : Bool := false
  bnrClosePrevFY : Option BnrRate               -- Art. 47(1)(c) BNR rate at close of preceding FY
  artificialSplitTxnId : Option Nat := none     -- Art. 11(1) open-textured anti-abuse check
deriving Repr

/-- Cumulated Art. 47(1^1) turnover in bani for `f`. -/
def MicroFacts.cumulatedTurnoverBani (f : MicroFacts) : Nat :=
  if f.useTransitiveLinkedClosure then
    f.linkedGraph.cumulatedTurnoverClosure f.entityId
  else
    f.linkedGraph.cumulatedTurnoverOneHop f.entityId

/-- Independent non-BNR disqualifiers checked prior to BNR FX lookup (enables short-circuiting). -/
def nonBnrMicroDisqualifiers (f : MicroFacts) : List MicroDisqualifier :=
  let ds : List MicroDisqualifier := []
  let ds := if !f.isRomanianLegalPerson then ds ++ [.notRomanianLegalPerson] else ds
  let ds := if !f.optedIn then ds ++ [.didNotOptIn] else ds
  let ds := if isExcludedMicroSector f.excludedSector then ds ++ [.excludedSector] else ds
  let ds := if f.heldByStateOrUAT then ds ++ [.stateOrUatCapital] else ds
  let ds := if !f.isNewlyIncorporated && f.inDissolutionWithLiquidation then ds ++ [.dissolutionWithLiquidation] else ds
  let empOk := hasActiveEmployee f.contracts f.minWageBani || f.employeeGrace.satisfiesEmployeeRule
  let ds := if !empOk then ds ++ [.noQualifyingEmployee] else ds
  let soleMicroOk := f.otherEligibleMicrosOfOver25Shareholder == 0 || f.designatedAsSoleMicroByMar31
  let ds := if !soleMicroOk then ds ++ [.shareholderMultiMicroNotSelected] else ds
  let filingOk := f.isNewlyIncorporated || !f.hasFilingObligation || f.annualStatementsFiledOnTime
  let ds := if !filingOk then ds ++ [.lateAnnualFinancialStatements] else ds
  ds

/-- Core eligibility evaluation (without Art. 11 wrapper). Short-circuits to `ineligible` on any
    independent non-BNR disqualifier even when the BNR closing rate is missing. -/
def evalMicroEligibilityCore (f : MicroFacts) : Verdict MicroEligibility :=
  if f.isExistingMicro && f.inTemporaryInactivity then
    -- Art. 48(2^3): exception from Art. 47(1), Art. 47(4), and Art. 52 during Trade Register inactivity.
    .value .eligible
  else
    let ds := nonBnrMicroDisqualifiers f
    if !ds.isEmpty then
      .value (.ineligible ds)
    else if f.isNewlyIncorporated then
      -- Art. 48(3): newly incorporated entities have no prior-year turnover cap check.
      .value .eligible
    else
      match f.bnrClosePrevFY with
      | none => .blocked (.missing [.bnrFixingCloseFY])
      | some rate =>
          if f.cumulatedTurnoverBani ≤ eur100kInBani rate then
            .value .eligible
          else
            .value (.ineligible [.turnoverOver100kEur])

/-- Full microenterprise eligibility evaluation with Art. 11(1) artificial-split decision tree and collapse. -/
def evalMicroEligibility (f : MicroFacts) : Verdict MicroEligibility :=
  let base := evalMicroEligibilityCore f
  match f.artificialSplitTxnId with
  | none => base
  | some tid =>
      (Verdict.ask (.artificialTransaction tid)
        (.value (.ineligible [.artificialFragmentationArt11]))
        base).collapse

private theorem mem_append_if {α : Type} (c : Bool) (xs : List α) (x y : α) (hx : x ∈ xs) :
    x ∈ (if c then xs ++ [y] else xs) := by
  cases c with
  | false => exact hx
  | true => exact List.mem_append_left [y] hx

/-- Invariant: An excluded sector (e.g. banking, Art. 47(3)(f)) short-circuits to `.value (.ineligible ...)`
    even when `bnrClosePrevFY = none` (never falsely blocks on missing FX!). -/
theorem micro_disqualifier_short_circuits_missing_bnr (f : MicroFacts)
    (hNotInactive : !(f.isExistingMicro && f.inTemporaryInactivity))
    (hExcl : isExcludedMicroSector f.excludedSector = true)
    (_hNoBnr : f.bnrClosePrevFY = none)
    (hNoArt11 : f.artificialSplitTxnId = none) :
    ∃ rs, evalMicroEligibility f = .value (.ineligible rs) ∧ MicroDisqualifier.excludedSector ∈ rs := by
  have hmem : MicroDisqualifier.excludedSector ∈ nonBnrMicroDisqualifiers f := by
    unfold nonBnrMicroDisqualifiers
    dsimp only
    apply mem_append_if
    apply mem_append_if
    apply mem_append_if
    apply mem_append_if
    apply mem_append_if
    simp only [hExcl, ↓reduceIte]
    exact List.mem_append_right _ (by simp)
  have hne : (nonBnrMicroDisqualifiers f).isEmpty = false := by
    cases hds : nonBnrMicroDisqualifiers f with
    | nil => simp [hds] at hmem
    | cons _ _ => rfl
  refine ⟨nonBnrMicroDisqualifiers f, ?_, hmem⟩
  simp only [evalMicroEligibility, hNoArt11, evalMicroEligibilityCore]
  have hni : (f.isExistingMicro && f.inTemporaryInactivity) = false := by
    cases h : (f.isExistingMicro && f.inTemporaryInactivity)
    · rfl
    · simp [h] at hNotInactive
  simp [hni, hne]

/-! ## 5. Title III — Art. 47/54 Turnover Cap vs Art. 53 Taxable Base (Strict Separation) -/

/-- Art. 47(1)(c) & Art. 54(1) turnover measure (`cifra de afaceri`) used ONLY for the 100,000 EUR threshold.
    Distinct from the Art. 53 taxable base! -/
structure Art47Turnover where
  accountingTurnoverBani : Nat             -- cifra de afaceri per accounting regulations (OMFP 1802)
  linkedEntitiesTurnoverBani : Nat := 0    -- Art. 47(1^1) linked enterprises turnover
  extraMultiAssetLandTransferBani : Nat := 0 -- Art. 54(1) sentence 2: only for Art. 52(1) mid-year cap
deriving DecidableEq, Repr

/-- Turnover tested against 100,000 EUR at year-end entry (Art. 47(1)(c) & Art. 54(1) sentence 1). -/
def Art47Turnover.forEntryCap (t : Art47Turnover) : Nat :=
  t.accountingTurnoverBani + t.linkedEntitiesTurnoverBani

/-- Turnover tested against 100,000 EUR during the fiscal year (Art. 52(1), (5^1) & Art. 54(1) sentence 2). -/
def Art47Turnover.forMidYearCap (t : Art47Turnover) : Nat :=
  t.accountingTurnoverBani + t.linkedEntitiesTurnoverBani + t.extraMultiAssetLandTransferBani

/-- Art. 53 taxable base components (`venituri din orice sursa` minus Art. 53(1)(a)-(p), plus Art. 53(2)(a)-(d)).
    Structurally distinct from `Art47Turnover`! -/
structure Art53Base where
  totalRevenuesAnySource : Bani
  -- Art. 53(1) deductions:
  d_a_productInventory : Nat := 0          -- lit. a)
  d_b_servicesInProgress : Nat := 0        -- lit. b)
  d_c_ownFixedAssetProd : Nat := 0         -- lit. c)
  d_d_subsidies : Nat := 0                 -- lit. d)
  d_e_provisionsImpairment : Nat := 0      -- lit. e)
  d_f_interestPenaltyRefund : Nat := 0     -- lit. f)
  d_g_insuranceIndemnities : Nat := 0      -- lit. g)
  d_h_fxGainRevenues : Nat := 0            -- lit. h)
  d_i_fxIndexedFinancialRev : Nat := 0     -- lit. i)
  d_j_discountsGranted709 : Nat := 0       -- lit. j)
  d_k_anrpTitles : Nat := 0                -- lit. k)
  d_l_echrDamages : Nat := 0               -- lit. l)
  d_m_foreignTreatyTaxed : Nat := 0        -- lit. m)
  d_n_romanianDividends : Nat := 0         -- lit. n)
  d_o_euSubsidiaryDividends : Nat := 0     -- lit. o) (prevails over lit. m)
  d_p_fiscalBonus : Nat := 0               -- lit. p)
  -- Art. 53(2) additions:
  a_a_discountsReceived609 : Nat := 0      -- lit. a)
  a_b_q4OrFinalNetFxFav : Nat := 0         -- lit. b) added ONLY in Q4 or final quarter of existence
  a_c_reducedTaxedReserves : Nat := 0      -- lit. c)
  a_d_usedFacilityReserves : Nat := 0      -- lit. d)
deriving DecidableEq, Repr

def Art53Base.deductionsTotal (b : Art53Base) : Nat :=
  b.d_a_productInventory + b.d_b_servicesInProgress + b.d_c_ownFixedAssetProd +
  b.d_d_subsidies + b.d_e_provisionsImpairment + b.d_f_interestPenaltyRefund +
  b.d_g_insuranceIndemnities + b.d_h_fxGainRevenues + b.d_i_fxIndexedFinancialRev +
  b.d_j_discountsGranted709 + b.d_k_anrpTitles + b.d_l_echrDamages +
  b.d_m_foreignTreatyTaxed + b.d_n_romanianDividends + b.d_o_euSubsidiaryDividends +
  b.d_p_fiscalBonus

def Art53Base.additionsTotal (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Nat :=
  b.a_a_discountsReceived609 +
  (if isQ4OrFinalQuarter then b.a_b_q4OrFinalNetFxFav else 0) +
  b.a_c_reducedTaxedReserves + b.a_d_usedFacilityReserves

/-- Net Art. 53 taxable base in bani (floored at 0). -/
def Art53Base.taxableBaseBani (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Bani :=
  let raw : Bani :=
    b.totalRevenuesAnySource - (b.deductionsTotal : Int) + (b.additionsTotal isQ4OrFinalQuarter : Int)
  if raw ≤ 0 then 0 else raw

/-- Exact 1% quarterly microenterprise tax in bani as a core `Rat` (Art. 49 & Art. 51(1)). -/
def microTaxDueRat (b : Art53Base) (isQ4OrFinalQuarter : Bool) : Rat :=
  microRate2026.exactBani (b.taxableBaseBani isQ4OrFinalQuarter)

/-- Witness theorem: Art. 53 taxable base and Art. 47/54 turnover cap are genuinely distinct quantities
    (e.g., ct. 609 commercial discounts received & Q4 net FX gains increase Art. 53 base but not turnover,
    while linked-entity turnover increases Art. 47 cap but not Art. 53 base). -/
theorem art53_base_distinct_from_art47_turnover :
    let t : Art47Turnover := { accountingTurnoverBani := 10000000, linkedEntitiesTurnoverBani := 4000000 }
    let b : Art53Base := {
      totalRevenuesAnySource := 12000000 -- 100k RON turnover + 20k RON Romanian dividends
      d_n_romanianDividends := 2000000   -- excluded from Art. 53 base
      a_a_discountsReceived609 := 500000 -- added to Art. 53 base (ct. 609)
      a_b_q4OrFinalNetFxFav := 300000    -- added in Q4
    }
    (t.forEntryCap : Int) ≠ b.taxableBaseBani true ∧
    b.taxableBaseBani true = 10800000 ∧
    b.taxableBaseBani false = 10500000 ∧
    t.forEntryCap = 14000000 := by
  decide +kernel

/-! ## 6. Title III — Mid-Year Exit to Profit Tax (Art. 52 & Art. 48(3)) -/

/-- Statutory mid-year exit triggers in Title III. -/
inductive MicroExitTrigger where
  | turnoverOver100k_52_1          -- Art. 52(1): exit from SAME quarter
  | lateFinancialStatements_52_2   -- Art. 52(2): exit from SAME quarter
  | employeeLost_52_3              -- Art. 52(3): exit from FOLLOWING quarter
  | newEntityMissed90Days_48_3     -- Art. 48(3): exit from FOLLOWING quarter
  | excludedActivityFI_52_4        -- Art. 52(4): exit from SAME quarter
  | multiMicroShareholder_52_7     -- Art. 52(7): exit from SAME quarter
deriving DecidableEq, Repr

/-- Mid-year exit outcome for a microenterprise in a given quarter. -/
inductive MicroQuarterExit where
  | staysMicro
  | switchToProfitFrom (startQuarter : Quarter) (trigger : MicroExitTrigger)
  | switchToProfitNextYear (trigger : MicroExitTrigger)
deriving DecidableEq, Repr

/-- Events observed during a single quarter for Art. 52 exit analysis. -/
structure MicroQuarterEvents where
  quarter : Quarter
  cumulatedTurnover : Art47Turnover       -- cumulated from start of fiscal year (Art. 52(5), (5^1), 54(1))
  linkedNormPfaAnnualBani : Nat := 0      -- Art. 52(5^2): 1/4 of current-year PFA income norm added
  failedAnnualStatementsDeadline : Bool := false -- Art. 52(2)
  employeeLostUnreplaced : Bool := false  -- Art. 52(3) (unreplaced >30d or excess suspension/medical leave)
  newEntity90DayExpiredNoEmp : Bool := false -- Art. 48(3)
  startedExcludedActivityFI : Bool := false  -- Art. 52(4) (Art. 47(3) lit. f)-i))
  designatedExitMultiMicro : Bool := false   -- Art. 52(7)
deriving DecidableEq, Repr

/-- Exact Art. 52(1) + (5) + (5^1) + (5^2) turnover check:
    `cumulatedTurnover.forMidYearCap + linkedNormPfaAnnualBani / 4 > eur100kInBani rate`. -/
def breachesMidYear100kCap (ev : MicroQuarterEvents) (rate : BnrRate) : Bool :=
  let totalRat : Rat := (ev.cumulatedTurnover.forMidYearCap : Rat) + (ev.linkedNormPfaAnnualBani : Rat) / 4
  decide (totalRat > (eur100kInBani rate : Rat))

/-- Evaluate mid-year exit to profit tax in `ev.quarter` under Art. 52 and Art. 48(2^3)/(3).
    Same-quarter triggers (`52(1), (2), (4), (7)`) take precedence over next-quarter triggers (`52(3), 48(3)`).
    Non-BNR same-quarter triggers short-circuit missing BNR fixing. -/
def evalMicroQuarterExit (inTempInactivity : Bool) (bnrClosePrevFY : Option BnrRate)
    (ev : MicroQuarterEvents) : Verdict MicroQuarterExit :=
  if inTempInactivity then
    -- Art. 48(2^3): temporary inactivity in Trade Register shields against Art. 52 exit.
    .value .staysMicro
  else if ev.startedExcludedActivityFI then
    .value (.switchToProfitFrom ev.quarter .excludedActivityFI_52_4)
  else if ev.failedAnnualStatementsDeadline then
    .value (.switchToProfitFrom ev.quarter .lateFinancialStatements_52_2)
  else if ev.designatedExitMultiMicro then
    .value (.switchToProfitFrom ev.quarter .multiMicroShareholder_52_7)
  else
    match bnrClosePrevFY with
    | none => .blocked (.missing [.bnrFixingCloseFY])
    | some rate =>
        if breachesMidYear100kCap ev rate then
          .value (.switchToProfitFrom ev.quarter .turnoverOver100k_52_1)
        else if ev.employeeLostUnreplaced then
          match ev.quarter.next with
          | some nextQ => .value (.switchToProfitFrom nextQ .employeeLost_52_3)
          | none => .value (.switchToProfitNextYear .employeeLost_52_3)
        else if ev.newEntity90DayExpiredNoEmp then
          match ev.quarter.next with
          | some nextQ => .value (.switchToProfitFrom nextQ .newEntityMissed90Days_48_3)
          | none => .value (.switchToProfitNextYear .newEntityMissed90Days_48_3)
        else
          .value .staysMicro

/-- Invariant (`micro_exit_quarter_sound`):
    1. Every same-quarter trigger (`52(1), 52(2), 52(4), 52(7)`) switches to profit tax in `ev.quarter` itself.
    2. Every following-quarter trigger (`52(3), 48(3)`) switches to `ev.quarter.next` (or next FY when in Q4).
    3. Trade Register temporary inactivity (`48(2^3)`) always preserves `.staysMicro`. -/
theorem micro_exit_quarter_sound (inTempInactivity : Bool) (bnr : Option BnrRate)
    (ev : MicroQuarterEvents) (q : Quarter) (trig : MicroExitTrigger)
    (h : evalMicroQuarterExit inTempInactivity bnr ev = .value (.switchToProfitFrom q trig)) :
    (inTempInactivity = false) ∧
    match trig with
    | .turnoverOver100k_52_1 | .lateFinancialStatements_52_2
    | .excludedActivityFI_52_4 | .multiMicroShareholder_52_7 => q = ev.quarter
    | .employeeLost_52_3 | .newEntityMissed90Days_48_3 => ev.quarter.next = some q := by
  unfold evalMicroQuarterExit at h
  cases inTempInactivity with
  | true => simp at h
  | false =>
      refine ⟨rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : ev.startedExcludedActivityFI = true
      · simp only [h1, ↓reduceIte] at h; cases h; rfl
      · simp only [h1] at h
        by_cases h2 : ev.failedAnnualStatementsDeadline = true
        · simp only [h2, ↓reduceIte] at h; cases h; rfl
        · simp only [h2] at h
          by_cases h3 : ev.designatedExitMultiMicro = true
          · simp only [h3, ↓reduceIte] at h; cases h; rfl
          · simp only [h3] at h
            cases bnr with
            | none => simp at h
            | some rate =>
                simp only at h
                by_cases h4 : breachesMidYear100kCap ev rate = true
                · simp only [h4, ↓reduceIte] at h; cases h; rfl
                · simp only [h4] at h
                  by_cases h5 : ev.employeeLostUnreplaced = true
                  · simp only [h5, ↓reduceIte] at h
                    cases hNext : ev.quarter.next with
                    | none => simp [hNext] at h
                    | some nq =>
                        simp only [hNext] at h
                        cases h
                        rfl
                  · simp only [h5] at h
                    by_cases h6 : ev.newEntity90DayExpiredNoEmp = true
                    · simp only [h6, ↓reduceIte] at h
                      cases hNext : ev.quarter.next with
                      | none => simp [hNext] at h
                      | some nq =>
                          simp only [hNext] at h
                          cases h
                          rfl
                    · simp only [h6] at h; cases h

/-! ## 7. Title II — Profit Tax (Art. 16, 17, 19, 31) & IMCA (Art. 18^1) -/

/-- Standard profit tax rate: 16% (Art. 17). -/
def profitTaxRate : Rate :=
  { num := 16, den := 100, den_pos := by omega }

/-- Standard IMCA rate for FY 2024–2025: 1% (Art. 18^1 alin. (3)). -/
def imcaRateStandard : Rate :=
  { num := 1, den := 100, den_pos := by omega }

/-- Reduced IMCA rate for FY 2026 / modified FY starting in 2026: 0.5% (Art. 18^1 alin. (16)). -/
def imcaRate2026 : Rate :=
  { num := 5, den := 1000, den_pos := by omega }

/-- IMCA applicability window per Art. 18^1 alin. (13) (start ≥ 2024) and alin. (17)
    (sunset 31.12.2026 / last day of modified FY ending in 2027). -/
def imcaApplicability : Applicability :=
  .untilEnd 2026 2027

/-- Applicable IMCA rate for a given `FiscalYear` (calendar or modified per Art. 16(1)/(5)).
    Returns `none` before FY 2024 or after the Art. 18^1(17) sunset. -/
def imcaRateForFY (fy : FiscalYear) : Option Rate :=
  if decide (2024 ≤ fy.startYear) && imcaApplicability.matches fy 0 then
    if fy.startYear == 2026 then some imcaRate2026
    else some imcaRateStandard
  else
    none

/-- Exact RON equivalent in bani of EUR 50,000,000 at 4-decimal BNR rate `ron4`:
    `50,000,000 * (ron4 / 10,000) * 100 = 500,000 * ron4` bani with zero rounding! -/
def eur50mInBani (rate : BnrRate) : Nat :=
  rate.ron4 * 500000

/-- Invariant (`imca_rate_2026_is_half_percent`): For both calendar FY 2026 and any modified FY
    starting in 2026 and ending in 2027, the IMCA rate is strictly 0.5% (`1 / 200`) per Art. 18^1(16). -/
theorem imca_rate_2026_is_half_percent (sm sd em ed : Nat) :
    (imcaRateForFY (calendarFY 2026)).map Rate.toRat = some ((1 : Rat) / 200) ∧
    (imcaRateForFY (modifiedFY 2026 sm sd 2027 em ed)).map Rate.toRat = some ((1 : Rat) / 200) := by
  constructor
  · decide +kernel
  · have hRate : imcaRateForFY (modifiedFY 2026 sm sd 2027 em ed) = some imcaRate2026 := by
      simp [imcaRateForFY, modifiedFY, imcaApplicability, Applicability.matches]
    rw [hRate]
    decide +kernel

/-- Sunset invariants per Art. 18^1(17): IMCA does not apply in calendar FY 2027 or modified FY ending in 2028. -/
theorem imca_sunset_after_2026 (sm sd em ed : Nat) :
    imcaRateForFY (calendarFY 2027) = none ∧
    imcaRateForFY (modifiedFY 2027 sm sd 2028 em ed) = none := by
  constructor
  · decide +kernel
  · simp [imcaRateForFY, modifiedFY, imcaApplicability, Applicability.matches]

/-! ### Art. 19 — Fiscal Result -/

/-- Components of the Art. 19 alin. (1) fiscal result formula (in bani). -/
structure FiscalResultInputs where
  accountingRevenues : Bani
  accountingExpenses : Bani
  nonDeductibleExpenses : Bani := 0    -- cheltuieli nedeductibile (+)
  nonTaxableRevenues : Bani := 0       -- venituri neimpozabile (-)
  taxDeductions : Bani := 0            -- deduceri fiscale (-)
  revenueLikeItems : Bani := 0         -- elemente similare veniturilor (+)
  expenseLikeItems : Bani := 0         -- elemente similare cheltuielilor (-)
deriving DecidableEq, Repr

/-- Accounting profit/loss before fiscal adjustments. -/
def accountingResult (inp : FiscalResultInputs) : Bani :=
  inp.accountingRevenues - inp.accountingExpenses

/-- Art. 19 alin. (1) gross fiscal result (before Art. 31 loss carryforward):
    `accountingResult + nonDeductibleExpenses - nonTaxableRevenues - taxDeductions + revenueLike - expenseLike`. -/
def fiscalResult (inp : FiscalResultInputs) : Bani :=
  accountingResult inp + inp.nonDeductibleExpenses - inp.nonTaxableRevenues -
    inp.taxDeductions + inp.revenueLikeItems - inp.expenseLikeItems

/-! ### Art. 31 — Fiscal Loss Carryforward (70% Cap, 5 Consecutive Years Post-2024 / 7 Years Pre-2024) -/

/-- A prior-year annual fiscal loss tranche tracked for FIFO recovery under Art. 31. -/
structure LossEntry where
  originYear : Nat
  amountBani : Nat
deriving DecidableEq, Repr

/-- Carryforward horizon per Art. 31(1) (5 consecutive years starting FY 2024) and Art. 31(7) (7 years pre-2024). -/
def lossCarryforwardYears (originYear : Nat) : Nat :=
  if 2024 ≤ originYear then 5 else 7

/-- Whether a prior loss entry from `e.originYear` is still within its carryforward window in `currentYear`. -/
def isLossEligibleInYear (currentYear : Nat) (e : LossEntry) : Bool :=
  decide (e.originYear < currentYear ∧ currentYear ≤ e.originYear + lossCarryforwardYears e.originYear)

/-- Total eligible carryforward loss available in `currentYear` (Art. 31(1), (7), (8): cumulated for the 70% cap). -/
def eligibleAvailableLossBani (currentYear : Nat) (losses : List LossEntry) : Nat :=
  (losses.filter (isLossEligibleInYear currentYear)).foldl (fun acc e => acc + e.amountBani) 0

/-- Exact 70% cap on positive taxable profit (0 if fiscal result is non-positive). -/
def lossCap70Rat (profitBani : Bani) : Rat :=
  if profitBani ≤ 0 then 0 else ((profitBani : Rat) * 70) / 100

/-- Art. 31(1) & (7)-(8) exact fiscal loss recovered in bani as a core `Rat`:
    capped at 70% of positive taxable profit and at the available eligible loss. -/
def lossCarryforward70 (profitBani : Bani) (availableLossBani : Nat) : Rat :=
  ratMin (lossCap70Rat profitBani) (availableLossBani : Rat)

/-- FIFO loss consumption in chronological order of recording (Art. 31(1) sentence 2).
    Returns `(recoveredRat, updatedRemainingEntries)` (in bani as exact `Rat`). -/
def consumeLossesFIFO (currentYear : Nat) (remainingCap : Rat) :
    List LossEntry → Rat × List (Nat × Rat)
  | [] => (0, [])
  | e :: rest =>
      if isLossEligibleInYear currentYear e then
        let avail : Rat := (e.amountBani : Rat)
        let used := ratMin remainingCap avail
        let left := avail - used
        let (recRest, remRest) := consumeLossesFIFO currentYear (remainingCap - used) rest
        (used + recRest, (e.originYear, left) :: remRest)
      else
        -- Expired or future-year tranche cannot be recovered in `currentYear`.
        consumeLossesFIFO currentYear remainingCap rest

/-- Invariant: `lossCarryforward70` is always non-negative. -/
theorem lossCarryforward70_nonneg (profitBani : Bani) (avail : Nat) :
    0 ≤ lossCarryforward70 profitBani avail := by
  unfold lossCarryforward70 lossCap70Rat
  apply ratMin_nonneg
  · by_cases h : profitBani ≤ 0
    · simp only [h, ↓reduceIte]; exact Rat.le_refl
    · simp only [h, ↓reduceIte]
      have hpInt : (0 : Int) ≤ profitBani := by unfold Bani at *; omega
      have hpRat : (0 : Rat) ≤ (profitBani : Rat) := Rat.intCast_nonneg.mpr hpInt
      have h70 : (0 : Rat) ≤ (70 : Rat) := by decide +kernel
      have h100 : (0 : Rat) < (100 : Rat) := by decide +kernel
      exact rat_div_nonneg_of_pos ((profitBani : Rat) * 70) 100 (Rat.mul_nonneg hpRat h70) h100
  · exact Rat.natCast_nonneg

/-- Invariant: `lossCarryforward70` never exceeds the available loss. -/
theorem lossCarryforward70_le_avail (profitBani : Bani) (avail : Nat) :
    lossCarryforward70 profitBani avail ≤ (avail : Rat) :=
  ratMin_le_right _ _

/-- Invariant: `lossCarryforward70` never exceeds 70% of positive taxable profit. -/
theorem lossCarryforward70_le_cap70 (profitBani : Bani) (avail : Nat) (hp : 0 < profitBani) :
    lossCarryforward70 profitBani avail ≤ ((profitBani : Rat) * 70) / 100 := by
  have hnotle : ¬ (profitBani ≤ 0) := by unfold Bani at *; omega
  unfold lossCarryforward70
  have hcap : lossCap70Rat profitBani = ((profitBani : Rat) * 70) / 100 := by
    simp [lossCap70Rat, hnotle]
  rw [← hcap]
  exact ratMin_le_left _ _

/-- Invariant: After Art. 31 70% loss recovery on positive profit, at least 30% of positive profit remains taxable. -/
theorem lossCarryforward70_leaves_at_least_30pct (profitBani : Bani) (avail : Nat) (hp : 0 < profitBani) :
    ((profitBani : Rat) * 30) / 100 ≤ (profitBani : Rat) - lossCarryforward70 profitBani avail := by
  have hle70 := lossCarryforward70_le_cap70 profitBani avail hp
  have hsplit : ((profitBani : Rat) * 30) / 100 + ((profitBani : Rat) * 70) / 100 = (profitBani : Rat) := by
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.mul_add]
    have h100 : (30 : Rat) + 70 = 100 := by decide +kernel
    rw [h100, Rat.mul_assoc, Rat.mul_inv_cancel 100 (by decide +kernel), Rat.mul_one]
  have hle : ((profitBani : Rat) * 30) / 100 + lossCarryforward70 profitBani avail ≤ (profitBani : Rat) := by
    calc ((profitBani : Rat) * 30) / 100 + lossCarryforward70 profitBani avail
      _ ≤ ((profitBani : Rat) * 30) / 100 + ((profitBani : Rat) * 70) / 100 := Rat.add_le_add_left.mpr hle70
      _ = (profitBani : Rat) := hsplit
  have hsub := Rat.add_le_add_right (c := -lossCarryforward70 profitBani avail) |>.mpr hle
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hsub
  exact hsub

/-- Invariant: On zero or negative fiscal result, no prior loss is recovered. -/
theorem lossCarryforward70_zero_of_nonpos (profitBani : Bani) (avail : Nat) (hnp : profitBani ≤ 0) :
    lossCarryforward70 profitBani avail = 0 := by
  unfold lossCarryforward70 lossCap70Rat
  simp only [hnp, ↓reduceIte, ratMin]
  have ha : (0 : Rat) ≤ (avail : Rat) := Rat.natCast_nonneg
  simp [ha]

/-- Invariant: Art. 31(1) 5-year window applies to FY 2024+ losses; Art. 31(7) 7-year window applies pre-2024. -/
theorem loss_window_boundaries (y : Nat) :
    (2024 ≤ y → lossCarryforwardYears y = 5) ∧ (y < 2024 → lossCarryforwardYears y = 7) := by
  constructor
  · intro h; simp [lossCarryforwardYears, h]
  · intro h
    have hnot : ¬ (2024 ≤ y) := by omega
    simp [lossCarryforwardYears, hnot]

/-! ### Art. 18^1 — IMCA & Final Profit Tax Computation -/

/-- Art. 18^1 alin. (3) indicators (in bani, cumulated from start of fiscal year / modified FY). -/
structure ImcaIndicators where
  vtBani : Bani                    -- VT: total revenues
  vsNonTaxable23_24 : Nat := 0     -- Vs (i): Art. 23 & 24 non-taxable revenues
  vsProductInventory : Nat := 0    -- Vs (ii): product inventory cost revenues
  vsServicesInProgress : Nat := 0  -- Vs (iii): services in progress revenues
  vsOwnFixedAssetProd : Nat := 0   -- Vs (iv): fixed asset production revenues
  vsSubsidies : Nat := 0           -- Vs (v): subsidies
  vsInsuranceIndemnities : Nat := 0 -- Vs (vi): insurance indemnities for own stock/tangible assets
  vsExcisesInExpenses : Nat := 0   -- Vs (vii): excises simultaneously reflected in expense accounts
  iWipAssetsBani : Nat := 0        -- I: eligible WIP fixed assets from 01.01.2024
  aDepreciationBani : Nat := 0     -- A: historical-cost depreciation of eligible post-2024 assets (excl. I)
deriving DecidableEq, Repr

def ImcaIndicators.vsTotalBani (ind : ImcaIndicators) : Nat :=
  ind.vsNonTaxable23_24 + ind.vsProductInventory + ind.vsServicesInProgress +
  ind.vsOwnFixedAssetProd + ind.vsSubsidies + ind.vsInsuranceIndemnities +
  ind.vsExcisesInExpenses

/-- Art. 18^1(1) turnover definition (`VT - Vs`). -/
def ImcaIndicators.turnoverBani (ind : ImcaIndicators) : Bani :=
  ind.vtBani - (ind.vsTotalBani : Int)

/-- Art. 18^1(3) raw base `VT - Vs - I - A`. -/
def ImcaIndicators.rawBaseBani (ind : ImcaIndicators) : Bani :=
  ind.vtBani - (ind.vsTotalBani : Int) - (ind.iWipAssetsBani : Int) - (ind.aDepreciationBani : Int)

/-- Complete typed fact record for Title II profit tax & IMCA computation. -/
structure ProfitFacts where
  fy : FiscalYear
  isArt15ExemptEntity : Bool := false         -- Art. 18^1(1) exclusion (nonprofits, religious, etc.)
  isAnreRegulatedOver95Pct : Bool := false    -- Art. 18^1(14) exclusion (energy/gas >95% regulated)
  prevYearImcaTurnoverBani : Bani             -- Art. 18^1(1): prior year `VT - Vs`
  bnrClosePrevFY : Option BnrRate             -- Art. 18^1(1): BNR rate at close of preceding FY
  resultInputs : FiscalResultInputs           -- Art. 19(1)
  priorLosses : List LossEntry := []          -- Art. 31(1), (7), (8)
  imcaIndicators : ImcaIndicators             -- Art. 18^1(3)
  accountingTurnoverBani : Nat := 0           -- Art. 18^1(10)(a): accounting turnover for 0.75% sponsorship cap
  sponsorshipActualBani : Nat := 0            -- Art. 18^1(5) & (10) (registered beneficiary per (11))
  otherSpecialLawDeductionsBani : Nat := 0    -- Art. 18^1(5) subtracted for comparison, disallowed under IMCA per (9)
  foreignTaxCreditBani : Nat := 0             -- Art. 18^1(5) NOT subtracted for comparison
  art22ReinvestedExemptionBani : Nat := 0     -- Art. 18^1(5) NOT subtracted for comparison, disallowed under IMCA (9)
  rdExtraDeduction50PctBani : Nat := 0        -- Art. 18^1(11^1): 16% of 50% R&D extra deduction deductible from IMCA
  artificialTxnId : Option Nat := none        -- Art. 11(1) open-textured anti-abuse check
  artificialAdjustmentBani : Bani := 0        -- added to non-deductible expenses if Art. 11(1) applies
deriving Repr

/-- Gross IMCA determination under Art. 18^1(1), (3), (4), (13), (14), (16), (17).
    Returns `some rat` if taxpayer is in IMCA scope (floored at 0 per alin. (4)), `none` if out of scope.
    Short-circuits to `.value none` when past sunset or exempt (Art. 15 / ANRE) even if BNR rate is missing! -/
def imcaDue (f : ProfitFacts) : Verdict (Option Rat) :=
  if f.isArt15ExemptEntity || f.isAnreRegulatedOver95Pct then
    .value none
  else
    match imcaRateForFY f.fy with
    | none => .value none
    | some imcaRate =>
        match f.bnrClosePrevFY with
        | none => .blocked (.missing [.bnrFixingCloseFY])
        | some bnr =>
            -- Art. 18^1(1): strictly greater than 50,000,000 EUR (`peste 50.000.000 euro`).
            if f.prevYearImcaTurnoverBani > (eur50mInBani bnr : Int) then
              let rawBase := f.imcaIndicators.rawBaseBani
              -- Art. 18^1(4): negative formula result yields IMCA = 0.
              let grossImca : Rat := if rawBase ≤ 0 then 0 else imcaRate.exactBani rawBase
              .value (some grossImca)
            else
              .value none

/-- Structured Title II profit tax + IMCA outcome (all monetary charges in exact bani `Rat`). -/
structure ProfitTaxOutcome where
  grossFiscalResultBani : Bani
  lossRecoveredRat : Rat
  netTaxableProfitRat : Rat
  standardProfitTaxBeforeCreditsRat : Rat
  comparisonProfitTaxRat : Rat     -- Art. 18^1(5)
  imcaGrossRat : Option Rat        -- Art. 18^1(3), (4), (16)
  imcaApplied : Bool
  finalTaxDueRat : Rat
deriving DecidableEq, Repr

/-- Core profit tax + IMCA computation (without Art. 11(1) branching). -/
def profitTaxDueCore (f : ProfitFacts) : Verdict ProfitTaxOutcome :=
  let grossRes := fiscalResult f.resultInputs
  let availLoss := eligibleAvailableLossBani f.fy.startYear f.priorLosses
  let recLoss := lossCarryforward70 grossRes availLoss
  let netProfit : Rat := if grossRes ≤ 0 then 0 else (grossRes : Rat) - recLoss
  -- Art. 17: 16% profit tax before credits/deductions.
  let stdTaxBeforeCredits : Rat := netProfit * profitTaxRate.toRat
  -- Art. 18^1(5) comparison figure: subtract sponsorship and special-law deductions;
  -- do NOT subtract foreign tax credit, Art. 22 exemption, Law 566/2004, or R&D tax credit.
  let sponsorshipCapStd : Rat :=
    ratMin (((f.accountingTurnoverBani : Rat) * 75) / 10000) ((stdTaxBeforeCredits * 20) / 100)
  let sponsorshipUsed : Rat := ratMin (f.sponsorshipActualBani : Rat) sponsorshipCapStd
  let cmpTax : Rat :=
    ratNonNeg (stdTaxBeforeCredits - sponsorshipUsed - (f.otherSpecialLawDeductionsBani : Rat))
  -- Standard final tax if IMCA does not apply:
  let rdCredit : Rat := ((f.rdExtraDeduction50PctBani : Rat) * 16) / 100
  let stdFinalTax : Rat :=
    ratNonNeg (cmpTax - (f.foreignTaxCreditBani : Rat) - (f.art22ReinvestedExemptionBani : Rat) - rdCredit)
  match imcaDue f with
  | .blocked b => .blocked b
  | .ask q _ _ => .ask q (.blocked (.disputed 0)) (.blocked (.disputed 0)) -- unreachable for imcaDue
  | .value none =>
      .value {
        grossFiscalResultBani := grossRes
        lossRecoveredRat := recLoss
        netTaxableProfitRat := netProfit
        standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
        comparisonProfitTaxRat := cmpTax
        imcaGrossRat := none
        imcaApplied := false
        finalTaxDueRat := stdFinalTax
      }
  | .value (some grossImca) =>
      if cmpTax < grossImca then
        -- Taxpayer owes IMCA (Art. 18^1(1)):
        -- Per Art. 18^1(9), general exemptions/OUG 153/2020 are NOT deducted from IMCA.
        -- Per Art. 18^1(10), sponsorship deducted up to min(0.75% * turnover, 20% * profit tax).
        -- Per Art. 18^1(11^1), 16% of 50% R&D extra deduction deducted up to IMCA due.
        let imcaAfterCredits : Rat := ratNonNeg (grossImca - sponsorshipUsed - rdCredit)
        .value {
          grossFiscalResultBani := grossRes
          lossRecoveredRat := recLoss
          netTaxableProfitRat := netProfit
          standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
          comparisonProfitTaxRat := cmpTax
          imcaGrossRat := some grossImca
          imcaApplied := true
          finalTaxDueRat := imcaAfterCredits
        }
      else
        .value {
          grossFiscalResultBani := grossRes
          lossRecoveredRat := recLoss
          netTaxableProfitRat := netProfit
          standardProfitTaxBeforeCreditsRat := stdTaxBeforeCredits
          comparisonProfitTaxRat := cmpTax
          imcaGrossRat := some grossImca
          imcaApplied := false
          finalTaxDueRat := stdFinalTax
        }

/-- Full Title II profit tax + IMCA evaluation with Art. 11(1) artificial-transaction decision tree. -/
def profitTaxDue (f : ProfitFacts) : Verdict ProfitTaxOutcome :=
  let normal := profitTaxDueCore f
  match f.artificialTxnId with
  | none => normal
  | some tid =>
      let adjusted : ProfitFacts := {
        f with
        resultInputs := {
          f.resultInputs with
          nonDeductibleExpenses := f.resultInputs.nonDeductibleExpenses + f.artificialAdjustmentBani
        }
      }
      (Verdict.ask (.artificialTransaction tid) (profitTaxDueCore adjusted) normal).collapse

/-- Invariant: Past the Art. 18^1(17) sunset (e.g. calendar FY 2027), `imcaDue` short-circuits to `.value none`
    even when `bnrClosePrevFY = none`. -/
theorem imca_sunset_short_circuits_missing_bnr (f : ProfitFacts)
    (hFy : f.fy = calendarFY 2027) (_hNoBnr : f.bnrClosePrevFY = none) :
    imcaDue f = .value none := by
  unfold imcaDue
  cases f.isArt15ExemptEntity || f.isAnreRegulatedOver95Pct with
  | true => simp
  | false =>
      have hRate : imcaRateForFY f.fy = none := by
        rw [hFy]
        exact (imca_sunset_after_2026 1 1 1 1).1
      simp [hRate]

/-- Invariant: Gross IMCA computed by `imcaDue` is always non-negative (Art. 18^1(4) floor at 0). -/
theorem imcaDue_nonneg (f : ProfitFacts) (q : Rat) (h : imcaDue f = .value (some q)) :
    0 ≤ q := by
  unfold imcaDue at h
  split at h
  · cases h
  · cases hRate : imcaRateForFY f.fy with
    | none => simp [hRate] at h
    | some imcaRate =>
        simp only [hRate] at h
        cases hBnr : f.bnrClosePrevFY with
        | none => simp [hBnr] at h
        | some bnr =>
            simp only [hBnr] at h
            split at h
            · cases h
              by_cases hNonPos : f.imcaIndicators.rawBaseBani ≤ 0
              · simp only [hNonPos, ↓reduceIte]; exact Rat.le_refl
              · simp only [hNonPos, ↓reduceIte]
                unfold Rate.exactBani Rate.toRat
                have hbInt : (0 : Int) ≤ f.imcaIndicators.rawBaseBani := by
                  unfold Bani at *; omega
                have hb : (0 : Rat) ≤ (f.imcaIndicators.rawBaseBani : Rat) :=
                  Rat.intCast_nonneg.mpr hbInt
                have hr : (0 : Rat) ≤ (imcaRate.num : Rat) / (imcaRate.den : Rat) :=
                  rat_div_nonneg_of_pos (imcaRate.num : Rat) (imcaRate.den : Rat)
                    Rat.natCast_nonneg (rat_natCast_pos_of_pos imcaRate.den_pos)
                exact Rat.mul_nonneg hb hr
            · cases h

/-- End-to-end 2026 IMCA sanity test:
    Prior turnover 60M EUR > 50M EUR at 5.0000 RON/EUR; FY 2026 rate 0.5%;
    VT - Vs - I - A = 300,000,000 RON (30,000,000,000 bani) → gross IMCA = 1,500,000 RON (150,000,000 bani);
    accounting loss → profit tax = 0 < IMCA → IMCA applies! -/
theorem imca_2026_sanity_example :
    let bnr5 : BnrRate := { ron4 := 50000, pos := by omega }
    let facts : ProfitFacts := {
      fy := calendarFY 2026
      prevYearImcaTurnoverBani := 30000000000 -- 300M RON = 60M EUR > 50M EUR
      bnrClosePrevFY := some bnr5
      resultInputs := { accountingRevenues := 30000000000, accountingExpenses := 31000000000 }
      imcaIndicators := { vtBani := 30000000000 }
    }
    imcaDue facts = .value (some (150000000 : Rat)) := by
  decide +kernel

end RoFiscal.L2.TitleII_III_SpecA
