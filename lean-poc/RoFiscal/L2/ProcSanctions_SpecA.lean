-- ABOUTME: Blind SpecA formalization for Tier 3 Lane S (ProcSanctions): CPF computational residue, FC Title VIII & IX residual articles, Legea 137/2026, and all 7 Batch D compliance laws.
-- ABOUTME: Pure Core Lean 4.36.0 executable statutory model with 49 kernel-verified FC citations, 36 CPF article pins, BatchC/BatchD provenance checks, exact Rat math, and zero struct defaults.

import RoFiscal.Core.Time
import RoFiscal.Core.Money
import RoFiscal.Core.Verdict
import RoFiscal.Corpus.Model
import RoFiscal.Generated.CF.T09
import RoFiscal.Generated.CF.T10
import RoFiscal.BatchC.Provenance
import RoFiscal.BatchD.Provenance

namespace RoFiscal.L2.ProcSanctions_SpecA

open RoFiscal.Core
open RoFiscal.Corpus
open RoFiscal.BatchC.Provenance
open RoFiscal.BatchD.Provenance

/-!
## 1. Cryptographic Provenance Pins (`T09`, `T10`, `cpf_207_2015.json`, `BatchC`, `BatchD`)

Pins EVERY active statutory node of the 9 covered Fiscal Code articles (`Arts. 412, 413, 414,
414^1, 418, 419, 449` in `T09.tree`; `Arts. 486, 487` in `T10.tree`), all 36 covered CPF
articles (`Legea nr. 207/2015`, consolidated `2026-08-08`), relevant Batch C 2025-2026
supplemental acts (`OG 22/2025`, `OUG 7/2026`, `OUG 13/2026`, `Legea 137/2026`, `OUG 43/2026`),
and all 9 Batch D documents (7 compliance laws + 2025-09-01 historical RO e-TVA snapshot).
-/

/-- Local kernel freshness checker matching `ATree` active-node digest verification. -/
def citeFreshInTree (t : ATree) (c : Cite) : Bool :=
  match t.find c.art with
  | none => false
  | some a =>
      if a.repealed then false
      else if c.para == 0 then a.textSha == c.textSha
      else match a.paras.find c.para with
        | none => false
        | some p => !p.repealed && !p.eliminated && p.textSha == c.textSha

/-- Executable uniqueness checker for `(Desig × Desig)` citation keys. -/
private def uniqueCiteKeys : List (Desig × Desig) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && uniqueCiteKeys xs

/-- All 42 active Title VIII (`T09`) statutory nodes across `Arts. 412, 413, 414, 414^1, 418, 419, 449`. -/
def procSanctions_specA_t09_cites : List Cite := [
  -- Art. 412 (9 active paragraphs)
  { art := 41200, para := 100, textSha := 0xb09958058c1b32e32bd6cd4539854ffb87210c5b68ee45c11fc86c4389f6ea95 },
  { art := 41200, para := 200, textSha := 0x7bfcf2a26343fc296c8de7e9a5aa8d7e8c025224868cec17e35f50ceeb6025af },
  { art := 41200, para := 300, textSha := 0x75a958335107c43142c3ead74e797af2880e0716cff7c9014db0a61f172a5369 },
  { art := 41200, para := 400, textSha := 0x03f504df6f89f32d91d46acc886d5384341fdb687427bfdbaf1834e21e50120f },
  { art := 41200, para := 500, textSha := 0x53b1fc1094c7b87dfe73c247ea1910018a806359f67dd97176d5a61865f2284c },
  { art := 41200, para := 600, textSha := 0xfebd94367def89baed566ce85b75b031685a28aa809031d45629dc10790786c9 },
  { art := 41200, para := 700, textSha := 0xdaaef15948c40f469a636fb2b407ed4b90f10b239d94856c9e2f8e4c71a7d0b7 },
  { art := 41200, para := 800, textSha := 0x5160b613e0f6db096bb73a66254cba252437786cce931b9b2e10c3649ba2f96c },
  { art := 41200, para := 900, textSha := 0x9eb105c5fd21cfb857b6efaefab62ef9cbcf058fde76aa71c41c0bce75f9c669 },
  -- Art. 413 (7 active paragraphs)
  { art := 41300, para := 100, textSha := 0xf65f7242bc82aa99956a97470e28c123f97d05ad95027d06e6fc174574eb06e7 },
  { art := 41300, para := 101, textSha := 0xa0f62f221dcc565d04006a231c7f2ec29a70224c4a1aeca6a9ee8a40bc94db79 },
  { art := 41300, para := 200, textSha := 0x1d190ec831c5d2acba32f9e6c3c669270287e2bbae4c17dab8b3be634397e7d7 },
  { art := 41300, para := 201, textSha := 0x571b964a8bb881fe8b283715f3e203044273cc11d1191a01224c726ce3b620d4 },
  { art := 41300, para := 300, textSha := 0xd85731e4c53dde5a42a6b945a01a061ecc12924785cbc4a944b69c7f1ab5d7eb },
  { art := 41300, para := 400, textSha := 0x0a18cf36107f1b20c1acea093ac8a88d1a9776c3a5182edec14fdbf4649352f3 },
  { art := 41300, para := 500, textSha := 0x0039da0975703b23e57674d7824f3bc2f6e7a6a33c73168500d9a99014c9db33 },
  -- Art. 414 (7 active paragraphs)
  { art := 41400, para := 100, textSha := 0x6354ee28aae8435c943cebb1be846e06f4c646b38eea4a122c718f65f4d126e7 },
  { art := 41400, para := 200, textSha := 0x2bc1fff1c1b0a12c1b02a45e03e340a119418f44afdeb78d1f241b0cff91d5ca },
  { art := 41400, para := 300, textSha := 0xc58ef6126af5be3a4e16baaf02c98de9395052a977be8d47e3ee84907068c08f },
  { art := 41400, para := 400, textSha := 0xab368ad4760ba7629720d9a15890ba6b95d6a59f0effba3b5c89f6dc320b3075 },
  { art := 41400, para := 500, textSha := 0x146e5bd85e92160e8735babf06440d37c5a2e15d8644ae7797a289ad01776d00 },
  { art := 41400, para := 600, textSha := 0x5bcc4b814f8e26071cfbe227814d076288f9924196c271be85aac234aecbc550 },
  { art := 41400, para := 700, textSha := 0x19d030b8e4ca10e50441387cbd1fe662fe0144f87475734920c4558acd6a9921 },
  -- Art. 414^1 (3 active paragraphs)
  { art := 41401, para := 100, textSha := 0x91074af381927e19d727508e0c88c63e69539aeb535ff29016b8e9e21ab63b24 },
  { art := 41401, para := 200, textSha := 0x4ed6996cf23dcc6f3927e318814d6fa65639f6246ea2c658586ba8fbdb2e18f2 },
  { art := 41401, para := 300, textSha := 0x07e31f5d925590cc2665979e3180c5ab65132f62c6b6ad34eccdda5d297928cf },
  -- Art. 418 (5 active paragraphs)
  { art := 41800, para := 100, textSha := 0x369d491e2157a9f34bafcb00683a223e99459e51638804de2623a7637775e3c5 },
  { art := 41800, para := 200, textSha := 0x15f8984912253d5e545931d012a257c7812cdd8f1bfc2c18883044750828c2ae },
  { art := 41800, para := 300, textSha := 0x625ddfe5679b0c69005a101dce3966259e93177934eee6ba4b5cd8b32b6c0d91 },
  { art := 41800, para := 400, textSha := 0xdfffde1c6f9f87ec974a6157703410fade54a48a94d8b4204841e75e685778ac },
  { art := 41800, para := 500, textSha := 0x4ac6e5495eb42840e7fc1747e67920fb78bb568003fc5f8edabb8b4d7265b5dc },
  -- Art. 419 (6 active paragraphs)
  { art := 41900, para := 100, textSha := 0xa49887138f083be1e4ac1d6b9429c40bca28621b91168f8d9dd955703b438570 },
  { art := 41900, para := 200, textSha := 0xacf937f3016c9405ef276368b8bd0f75aa1fbc39ab8c7a5a69c59f1176d87cfd },
  { art := 41900, para := 300, textSha := 0xee6ad4ea1c12c61cdf2609eeeedd2cbca06b1fa3f441109e4d2e39abdf10db7e },
  { art := 41900, para := 400, textSha := 0xb13cc72ce40fb6b66351e3e9246a445f65bbae90288a3711d1960390aca3ef63 },
  { art := 41900, para := 500, textSha := 0x0d39463068738265ff5700c140d8a2f6673f1933be8c7eb2db9a6011d8aed7b0 },
  { art := 41900, para := 600, textSha := 0xd4a4ea9069ecbfffd139e26a2778d39c2ec4829690decd46c785b408eb450604 },
  -- Art. 449 (5 active paragraphs)
  { art := 44900, para := 100, textSha := 0xea08c5ffe61103342ce8dd422e2e3b25bca2f36e566e94e7bc85dc1e54baf304 },
  { art := 44900, para := 200, textSha := 0x1e617064bccdb608520f1c832298b34e4b5adf5dc693f36630c66cb10c353a44 },
  { art := 44900, para := 300, textSha := 0xd46a1f6f5a3e7d2cc9c1e8fb56404a3439ed1c3454b175f10d4c72d99799ceb6 },
  { art := 44900, para := 400, textSha := 0xf4506a83ebe14f4cb623470b16c6f58de89b756d7ab2dc7072c3cb4614b9526f },
  { art := 44900, para := 500, textSha := 0x57e0bf015b124475307077ec9771f6f6f95449012e180dc1237b85c7542be766 }
]

/-- All 7 active Title IX (`T10`) statutory nodes across `Arts. 486, 487`. -/
def procSanctions_specA_t10_cites : List Cite := [
  -- Art. 486 (6 active paragraphs)
  { art := 48600, para := 100, textSha := 0x483eaf5884a9f8f5e222ae52badea455e15b70979d15e29224749e3d2b7d49ae },
  { art := 48600, para := 200, textSha := 0xc41ead40354449683bb7d85269bd1b40b768afd660fd2447818f73978c80bdb2 },
  { art := 48600, para := 300, textSha := 0x0e66a9239a6e65d2595f0ee8f2fa6c5c3a90b6603897e9bc838aa6bdd0adbe63 },
  { art := 48600, para := 400, textSha := 0xbccb88ede96b8172999a27a4993bd1eb7d02bb87d842029de031759cc7c63174 },
  { art := 48600, para := 500, textSha := 0x00f9c9326aae0827a767ab7768206567df18462ce6408df703ca1c0a322ca90b },
  { art := 48600, para := 600, textSha := 0x81041c81a47bbe24254ba980d0b6aa2959a80ae08f889b0cfa39974decd8d72c },
  -- Art. 487 (unnumbered whole article)
  { art := 48700, para :=   0, textSha := 0x568cd341d8f2535d1114d4f0e7e9cd8212d2fcdf69322aa044373ca80d5252a2 }
]

/-- Combined list of all 49 active Fiscal Code nodes pinned across `T09` and `T10`. -/
def procSanctions_specA_fc_cites : List Cite :=
  procSanctions_specA_t09_cites ++ procSanctions_specA_t10_cites

/-- Exact count of pinned active Fiscal Code nodes (42 in `T09` + 7 in `T10` = 49). -/
theorem procSanctions_specA_fc_cites_count :
    procSanctions_specA_t09_cites.length = 42 ∧
    procSanctions_specA_t10_cites.length = 7 ∧
    procSanctions_specA_fc_cites.length = 49 := by
  decide +kernel

/-- Kernel freshness proof: every one of the 49 pinned FC citations is live, unrepealed,
    non-eliminated, and byte-identical (after `normalize_v1`) to `T09.tree` / `T10.tree`,
    with pairwise distinct `(art, para)` keys. -/
theorem procSanctions_specA_fc_cites_fresh :
    procSanctions_specA_t09_cites.all (citeFreshInTree RoFiscal.Generated.CF.T09.tree) = true ∧
    procSanctions_specA_t10_cites.all (citeFreshInTree RoFiscal.Generated.CF.T10.tree) = true ∧
    uniqueCiteKeys (procSanctions_specA_fc_cites.map (fun c => (c.art, c.para))) = true := by
  decide +kernel

/-- Negative mutation control: mutating any pinned SHA-256 digest in `T09` or `T10` fails `citeFreshInTree`. -/
theorem procSanctions_specA_fc_cites_catches_mutation :
    citeFreshInTree RoFiscal.Generated.CF.T09.tree
      { art := 41300, para := 300, textSha := 123456789 } = false ∧
    citeFreshInTree RoFiscal.Generated.CF.T10.tree
      { art := 48600, para := 400, textSha := 123456789 } = false := by
  decide +kernel

/-- Provenance record pinning a consolidated CPF article (`data/processed/cpf_207_2015.json`, 2026-08-08). -/
structure CPFResiduePin where
  art : String
  domId : String
  textSha : Nat
deriving DecidableEq, Repr

/-- Exact SHA-256 of raw `data/raw/legea_207_2015_cpf.html` recorded in `cpf_207_2015.json`. -/
def cpfJsonRawSha256 : Nat :=
  0x9f414d06315940faf30c1058bf45f482327b1f7108188d9b6a58c47679ab9ab0

/-- All 36 covered CPF computational-residue articles pinned to `cpf_207_2015.json`. -/
def cpfResidueArticlePins : List CPFResiduePin := [
  { art := "76",    domId := "id_artA773",      textSha := 0xd9c3d1e91124d12bef88bbf605021a5cddfbed1bc5be22704337aa842ac5aa9c },
  { art := "77",    domId := "id_artA777",      textSha := 0x6d30cca12bb66b8e2c3ab0243089526e2298143dd04c9ae429279802c3aa5054 },
  { art := "103",   domId := "id_artA1038",     textSha := 0xf342869c6f8ca00e33176802f6e1c6a3f6f56d14bdbc811e8807960a133f9efd },
  { art := "105",   domId := "id_artA1055",     textSha := 0x8863c9961c8c265247d6708f79f69900004791bd1ff88818ddebbd79e2d9893a },
  { art := "112",   domId := "id_artA1134",     textSha := 0x7cea8bc8c67a19023ac5cfdeaef5eaf15678696e5dba736bc2d4d7e1426486d1 },
  { art := "167",   domId := "id_artA1671",     textSha := 0x11bae3348daafc83d011497351edfcf468616f5558093718e69aa8bebb0d80a2 },
  { art := "168",   domId := "id_artA1705",     textSha := 0x124e1612a4add357b36dbddbdfc053866961df4a611bd13104770816f877974c },
  { art := "170",   domId := "id_artA1735",     textSha := 0x75a1d9d52442007eb2b9d0efc17fb94582a576e5629d112566388074f3077069 },
  { art := "170^1", domId := "id_artA8608911",  textSha := 0xe8d0032529a187795e57f08ce9d5f4d36f070c1a426b265ea6546b32890e6dd0 },
  { art := "173",   domId := "id_artA1757",     textSha := 0xcfc5ffded49b194c70ead7bbed1580daa7e57909cce44bb4910ac965e30a6b31 },
  { art := "177",   domId := "id_artA1793",     textSha := 0x2deab46079c43f792a34a57fb72697cc0cec7cd504ab6ce547938bc808833cab },
  { art := "178",   domId := "id_artA1798",     textSha := 0x048be981a14e9592d770fa2f7de4d9dbdadd298eca37a744f418098eeaf131b9 },
  { art := "179",   domId := "id_artA97872549", textSha := 0x292ec2a3d7af0c03a4aeac72677a62a8bc5c350f9d6d12887495bfed5e6804e8 },
  { art := "180",   domId := "id_artA1806",     textSha := 0x315afc2480ac2745bea3670a7fc921cbe9859b43dce4438ed381f61b91c575a8 },
  { art := "182",   domId := "id_artA1827",     textSha := 0x9e9dae224eb764b5a3753aeab649c32ec136f77af1dfef4ea131d5b571a44048 },
  { art := "183",   domId := "id_artA1834",     textSha := 0x8f62ba76eddebe9ed83f4001df84b5a267b9cab8b01401c35caaf3b686b9c7ab },
  { art := "215",   domId := "id_artA2183",     textSha := 0x514bddc42a91094906a13d82d6708057245c419059edd78630e3007aa35e80c0 },
  { art := "216",   domId := "id_artA2188",     textSha := 0xba7125311d349735b960ba572ebd12d1d796996ea6d45af7505f381a2585c745 },
  { art := "217",   domId := "id_artA2197",     textSha := 0x1311eb91b55cb7d62ff38005e9932b37e77419a1abbb8cbdfd072fbb0140b0a5 },
  { art := "218",   domId := "id_artA2206",     textSha := 0xc861c2ace405e1b4bd61a928c571786d45568701d3151a075beff053a4398294 },
  { art := "219",   domId := "id_artA2211",     textSha := 0xda242469634c20ab15659e24c4e749a898c536e0b6035949c39d2e76ea463a53 },
  { art := "291",   domId := "id_artA3101",     textSha := 0x23ebed9f9f8b3f2f3b6c3628dd029eee240568d7ccd5e5657170e9a7abf3221d },
  { art := "291^1", domId := "id_artA64289318", textSha := 0x69934dff70902418fb5684c01df8306e6465eaee54073f108f4f773e5f4f23c7 },
  { art := "291^2", domId := "id_artA99998502", textSha := 0x7a12fddddc31afd4728dcc00ad653b5ea99c8414ab5060383de0396c4b75eea4 },
  { art := "291^3", domId := "id_artA46940919", textSha := 0xbb056a59989e9febb7e7b1a2d6c6ec8e6f8a3c436638ac96af5ec48a82384f03 },
  { art := "291^4", domId := "id_artA4310969",  textSha := 0xf98865a9670e5205200722b98ba3db4b11b9b36c882ef58468a247dfc74244a6 },
  { art := "291^5", domId := "id_artA46895288", textSha := 0x6f8481f2c72ec852900029a61b0214da2cc3baac2922a433ae538427ef00a70a },
  { art := "291^6", domId := "id_artA99997424", textSha := 0x83d685f4b049e6bb121659f27505cafea0a08a7079303b96485fc76ad442a645 },
  { art := "291^7", domId := "id_artA99998510", textSha := 0x79760b4d8afd82406e5251d3352e46d9cc30ed263b0fb80e3e20ea1c1a7659a3 },
  { art := "291^8", domId := "id_artA99998525", textSha := 0x27d4e2c2ec898eba87bbb3c58424b48685c7164bbf367d12d45747ac39493474 },
  { art := "291^9", domId := "id_artA99998533", textSha := 0xffdfdc3803ed2811ec8b617792bd9da13d062e53327a4f2876543091a1712636 },
  { art := "336",   domId := "id_artA3485",     textSha := 0x16019e9d467da86bfeedc7f821fbd33ab35b111dcd08cec450bf0a781c7596aa },
  { art := "337",   domId := "id_artA3529",     textSha := 0x3f50954637e8abed1a3bf700c97df9988fa722ba6ecbf27a461459cec66c02d7 },
  { art := "337^1", domId := "id_artA86549",    textSha := 0x69557f7946351162ce8889762148ca8ba098ce3b25cd29901102f08ebe587f0d },
  { art := "338",   domId := "id_artA3541",     textSha := 0xe60fefb8e2ed5d5129290e9b336cad844b31f196234a10c975d1a4aa0120f670 },
  { art := "347",   domId := "id_artA3590",     textSha := 0xf15505329ced2d5dcb21c79ce2b133ad8cce9d2639f8e3a1337396bb6e3ff956 }
]

/-- Supplemental 2025-2026 Batch C act IDs grounding Lane S amendments. -/
def procSanctionsSuppActIds : List String := [
  "og_22_2025",
  "oug_7_2026",
  "oug_13_2026",
  "legea_137_2026",
  "oug_43_2026"
]

/-- All 9 Batch D document IDs grounding the 7 supporting compliance laws. -/
def procSanctionsBatchDActIds : List String := [
  "oug_70_2024_etva",
  "oug_70_2024_etva_hist_2025_09_01",
  "legea_70_2015_numerar",
  "oug_28_1999_amef",
  "legea_82_1991_contabilitate",
  "omfp_1802_2014_ordin",
  "omfp_1802_2014_reglementari",
  "legea_448_2006_handicap",
  "og_2_2001_contraventii"
]

/-- All 36 CPF pins, 5 Batch C supplemental acts, and 9 Batch D documents are verified well-formed and unique. -/
theorem procSanctions_provenance_verified :
    cpfResidueArticlePins.length = 36 ∧
    0 < cpfJsonRawSha256 ∧
    cpfResidueArticlePins.all (fun p => decide (0 < p.textSha)) = true ∧
    BatchD.Provenance.uniqueStrings (cpfResidueArticlePins.map (·.art)) = true ∧
    BatchD.Provenance.uniqueNats (cpfResidueArticlePins.map (·.textSha)) = true ∧
    (findBatchCLawPin "legea_207_2015_cpf").isSome = true ∧
    procSanctionsSuppActIds.all (fun id => (findBatchCSuppActPin id).isSome) = true ∧
    procSanctionsBatchDActIds.all (fun id => (findBatchDLawPin id).isSome) = true ∧
    batchDArticlePins.length = 39 := by
  decide +kernel

/-!
## 2. Core Calendar, Working-Day Rollover, Exact `Rat`, & Shared Fine Primitives
-/

/-- Exact fine range `[minLei, maxLei]` in whole RON (lei). -/
structure FineRangeLei where
  minLei : Nat
  maxLei : Nat
deriving DecidableEq, Repr

/-- Exact rational minimum. -/
def ratMin (a b : Rat) : Rat :=
  if a ≤ b then a else b

/-- Exact rational maximum. -/
def ratMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

/-- Clamp rational to nonnegative. -/
def ratNonneg (x : Rat) : Rat :=
  ratMax 0 x

/-- Exact absolute value of a rational. -/
def ratAbs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

/-- Day of week derived from civil `Day` count since 1970-01-01 (Thursday). -/
inductive DayOfWeek where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday
deriving DecidableEq, Repr

def dayOfWeek (d : Day) : DayOfWeek :=
  match Int.emod (d + 3) 7 with
  | 0 => .monday
  | 1 => .tuesday
  | 2 => .wednesday
  | 3 => .thursday
  | 4 => .friday
  | 5 => .saturday
  | _ => .sunday

def isWeekend (d : Day) : Bool :=
  dayOfWeek d == .saturday || dayOfWeek d == .sunday

def isNonWorkingDay (d : Day) (holidays : List Day) : Bool :=
  isWeekend d || holidays.contains d

/-- Statutory Romanian public holidays for 2025 (`Legea 53/2003` Art. 139(1)). -/
def roHolidays2025 : List Day := [
  ymd 2025 1 1, ymd 2025 1 2, ymd 2025 1 6, ymd 2025 1 7, ymd 2025 1 24,
  ymd 2025 4 18, ymd 2025 4 20, ymd 2025 4 21, ymd 2025 5 1, ymd 2025 6 1,
  ymd 2025 6 8, ymd 2025 6 9, ymd 2025 8 15, ymd 2025 11 30, ymd 2025 12 1,
  ymd 2025 12 25, ymd 2025 12 26
]

/-- Statutory Romanian public holidays for 2026 (`Legea 53/2003` Art. 139(1)). -/
def roHolidays2026 : List Day := [
  ymd 2026 1 1, ymd 2026 1 2, ymd 2026 1 6, ymd 2026 1 7, ymd 2026 1 24,
  ymd 2026 4 10, ymd 2026 4 12, ymd 2026 4 13, ymd 2026 5 1, ymd 2026 5 31,
  ymd 2026 6 1, ymd 2026 8 15, ymd 2026 11 30, ymd 2026 12 1,
  ymd 2026 12 25, ymd 2026 12 26
]

/-- Statutory Romanian public holidays for 2027 (`Legea 53/2003` Art. 139(1)). -/
def roHolidays2027 : List Day := [
  ymd 2027 1 1, ymd 2027 1 2, ymd 2027 1 6, ymd 2027 1 7, ymd 2027 1 24,
  ymd 2027 4 30, ymd 2027 5 1, ymd 2027 5 2, ymd 2027 5 3, ymd 2027 6 1,
  ymd 2027 6 20, ymd 2027 6 21, ymd 2027 8 15, ymd 2027 11 30, ymd 2027 12 1,
  ymd 2027 12 25, ymd 2027 12 26
]

/-- Combined 2025-2027 Romanian statutory holiday table. -/
def roHolidays2025_2027 : List Day :=
  roHolidays2025 ++ roHolidays2026 ++ roHolidays2027

/-- Roll `d` forward to the first working day (CPF Art. 75 / CPC Art. 181(2) / Legea 82/1991 Art. 36(1^1)). -/
def nextWorkingDayAux : Nat → Day → List Day → Day
  | 0, d, _ => d
  | fuel + 1, d, hols =>
      if isNonWorkingDay d hols then nextWorkingDayAux fuel (d + 1) hols else d

def nextWorkingDay (d : Day) (hols : List Day) : Day :=
  nextWorkingDayAux 20 d hols

/-- Add `n` working days strictly after `startDay`. -/
def addWorkingDaysAux : Nat → Nat → Day → List Day → Day
  | 0, _, d, _ => d
  | _, 0, d, _ => d
  | fuel + 1, rem + 1, d, hols =>
      let nxt := d + 1
      if isNonWorkingDay nxt hols then addWorkingDaysAux fuel (rem + 1) nxt hols
      else addWorkingDaysAux fuel rem nxt hols

def addWorkingDays (startDay : Day) (n : Nat) (hols : List Day) : Day :=
  addWorkingDaysAux (n * 4 + 30) n startDay hols

/-- Add `months` calendar months to `(y, m, d)`, clamping day to end of target month (CPC Art. 181(1) pct. 3). -/
def addCalendarMonths (y : Int) (m d : Nat) (months : Nat) : Day :=
  let totalMonths : Nat := (m - 1) + months
  let targetY : Int := y + (totalMonths / 12 : Nat)
  let targetM : Nat := (totalMonths % 12) + 1
  let maxD : Nat := daysInMonth targetY targetM
  let targetD : Nat := if d ≤ maxD then d else maxD
  ymd targetY targetM targetD

/-- Exact day count between `startDay` and `endDay` clamped at 0. -/
def daysBetweenClamped (startDay endDay : Day) : Nat :=
  if endDay ≤ startDay then 0 else (endDay - startDay).toNat

/-!
## 3. CPF Computational Residue (`Legea nr. 207/2015`, 36 Articles)

Covers:
- Deadlines, extensions & transitional timing (`Arts. 76, 77, 347`)
- Filing & correcting tax declarations (`Arts. 103, 105`)
- Prescription: assessment effect, collection limitation & refund limitation (`Arts. 112, 215–219`)
- Compensation & restitution/refunds (`Arts. 167, 168, 170, 170^1`)
- Special interest/penalty cases, restitution interest & local surcharge (`Arts. 173, 177–180, 182, 183`, plus `Arts. 174, 176, 181` rate/reduction/evasion rules)
- DAC1–DAC9 automatic exchange deadlines (`Arts. 291–291^9`)
- CPF contraventions & exact fine bands (`Arts. 336, 337, 337^1, 338`)
-/

/-! ### 3.1 Deadlines, Extensions & Transitional Rules (CPF Arts. 76, 77, 347) -/

/-- Source of supplemental evidence under `CPF Art. 77(2)`. -/
inductive EvidenceSource where
  | noneNeeded
  | taxpayerApplicant     -- Art. 77(2)(a): max 2 months (extendable at taxpayer request per Art. 77(4))
  | romanianAuthorityOr3P -- Art. 77(2)(b): max 3 months (notice required per Art. 77(3))
  | foreignTaxAuthority   -- Art. 77(2)(c): max 6 months (notice required per Art. 77(3))
deriving DecidableEq, Repr

/-- `CPF Art. 77(2)`: statutory maximum extension in months for supplemental evidence administration. -/
def cpfArt77EvidenceMaxMonths : EvidenceSource → Nat
  | .noneNeeded => 0
  | .taxpayerApplicant => 2
  | .romanianAuthorityOr3P => 3
  | .foreignTaxAuthority => 6

/-- `CPF Art. 77(3)`: fiscal organ must notify taxpayer when extending for third-party / foreign probes. -/
def cpfArt77RequiresExtensionNotice : EvidenceSource → Bool
  | .romanianAuthorityOr3P | .foreignTaxAuthority => true
  | .noneNeeded | .taxpayerApplicant => false

/-- Input for `CPF Art. 77` taxpayer request resolution deadline calculation. -/
structure RequestResolutionInput where
  registrationDay : Day
  requiresTaxInspection : Bool       -- Art. 77(5): 90 days instead of 45 days
  evidenceWaitDays : Nat             -- actual days between evidence request and receipt
  evidenceMaxDays : Nat              -- calendar-day cap corresponding to 2m / 3m / 6m (Art. 77(2))
  inspectionSuspendedDays : Nat      -- Art. 77(6): Art. 127 suspension days excluded from 90-day clock
  art127Suspended : Bool             -- Art. 77(6): when suspended, Art. 77(2) extensions do not apply
  mfOrderExtensionDays : Nat         -- Art. 76(2): MF Order extension if any
deriving DecidableEq, Repr

/-- `CPF Art. 77(1), (2), (5), (6)` + `Art. 76(2)`: exact statutory deadline day to resolve a taxpayer request. -/
def cpfArt77ResolutionDeadline (inp : RequestResolutionInput) : Day :=
  let baseDays : Nat := if inp.requiresTaxInspection then 90 else 45
  let extraDays : Nat :=
    if inp.requiresTaxInspection && inp.art127Suspended then
      inp.inspectionSuspendedDays
    else
      Nat.min inp.evidenceWaitDays inp.evidenceMaxDays
  inp.registrationDay + (baseDays : Int) + (extraDays : Int) + (inp.mfOrderExtensionDays : Int)

/-- `CPF Art. 77(5)`: notification deadline when risk analysis triggers a tax inspection (5 days). -/
def cpfArt77InspectionNoticeDeadline (riskAnalysisFinishDay : Day) : Day :=
  riskAnalysisFinishDay + 5

/-- `CPF Art. 347(1)-(2)`: governing statutory regime for running deadlines and prescription causes. -/
inductive GoverningLawRegime where
  | priorCodeOG92_2003
  | currentCodeLegea207_2015
deriving DecidableEq, Repr

def cpfEntryIntoForceDay : Day := ymd 2016 1 1

/-- `CPF Art. 347(1)`: deadlines running on `2016-01-01` follow the law in force when they started. -/
def cpfArt347DeadlineRegime (deadlineStartDay : Day) : GoverningLawRegime :=
  if deadlineStartDay < cpfEntryIntoForceDay then .priorCodeOG92_2003
  else .currentCodeLegea207_2015

/-- `CPF Art. 347(2)`: suspension/interruption causes follow the law in force on the day the cause occurred. -/
def cpfArt347PrescriptionCauseRegime (causeOccurredDay : Day) : GoverningLawRegime :=
  if causeOccurredDay < cpfEntryIntoForceDay then .priorCodeOG92_2003
  else .currentCodeLegea207_2015

/-! ### 3.2 Tax Declaration Filing & Correction (CPF Arts. 103, 105) -/

inductive FilingChannel where
  | registryOrPost
  | electronicPortal
  | incompetentOrganRegistry
deriving DecidableEq, Repr

/-- Input for `CPF Art. 103(3)-(6)` effective tax declaration filing date. -/
structure DeclarationFilingInput where
  channel : FilingChannel
  initialSubmitDay : Day
  legalDeadlineDay : Day
  legalDeadlineMonthEndDay : Day     -- last calendar day of the month in which `legalDeadlineDay` falls
  initialValidated : Bool
  subsequentValidSubmitDay : Option Day
deriving DecidableEq, Repr

/-- `CPF Art. 103(3)-(6)`: determines the legal filing date of a tax declaration.
    Under `Art. 103(5)`, an electronic return filed on/before `legalDeadlineDay` that fails
    validation retains `initialSubmitDay` if a valid return is filed by `legalDeadlineMonthEndDay`. -/
def cpfArt103EffectiveFilingDay (inp : DeclarationFilingInput) : Option Day :=
  match inp.channel with
  | .registryOrPost => some inp.initialSubmitDay
  | .incompetentOrganRegistry => some inp.initialSubmitDay
  | .electronicPortal =>
      if inp.initialValidated then some inp.initialSubmitDay
      else match inp.subsequentValidSubmitDay with
        | none => none
        | some validDay =>
            if inp.initialSubmitDay ≤ inp.legalDeadlineDay &&
               validDay ≤ inp.legalDeadlineMonthEndDay then
              some inp.initialSubmitDay
            else
              some validDay

/-- `CPF Art. 103(6)`: forwarding deadline for an incompetent fiscal organ (5 working days). -/
def cpfArt103ForwardingDeadline (registrationDay : Day) (hols : List Day) : Day :=
  addWorkingDays registrationDay 5 hols

/-- Declaration kind for `CPF Art. 105` correction admissibility. -/
inductive DeclarationKind where
  | taxAssessmentReturn   -- declaratie de impunere
  | informativeReturn     -- declaratie informativa (Art. 105(2))
  | vatReturn             -- decont TVA (Art. 105(4): Fiscal Code / ANAF Order)
deriving DecidableEq, Repr

/-- Post-verification exception ground under `CPF Art. 105(6)`. -/
inductive PostVerificationGround where
  | none
  | statutoryConditionChange   -- Art. 105(6)(a)
  | finalCourtJudgment         -- Art. 105(6)(b)
deriving DecidableEq, Repr

structure DeclarationCorrectionInput where
  kind : DeclarationKind
  withinAssessmentPrescription : Bool
  reserveLifted : Bool
  postVerificationGround : PostVerificationGround
  legalBasisStated : Bool      -- Art. 105(7)
  duringTaxInspectionForScope : Bool  -- Art. 105(8)
deriving DecidableEq, Repr

inductive CorrectionOutcome where
  | accepted
  | routedToVatProcedure       -- Art. 105(4)
  | disregardedDuringInspection -- Art. 105(8)
  | barredReserveLifted        -- Art. 105(5)
  | barredMissingLegalBasis    -- Art. 105(7)
  | barredPrescribed           -- Art. 105(1)
deriving DecidableEq, Repr

/-- `CPF Art. 105(1)-(8)`: exact correction admissibility evaluator. -/
def cpfArt105EvalCorrection (inp : DeclarationCorrectionInput) : CorrectionOutcome :=
  match inp.kind with
  | .informativeReturn => .accepted
  | .vatReturn => .routedToVatProcedure
  | .taxAssessmentReturn =>
      if inp.duringTaxInspectionForScope then .disregardedDuringInspection
      else if !inp.withinAssessmentPrescription then .barredPrescribed
      else if !inp.reserveLifted then .accepted
      else match inp.postVerificationGround with
        | .none => .barredReserveLifted
        | .statutoryConditionChange | .finalCourtJudgment =>
            if inp.legalBasisStated then .accepted else .barredMissingLegalBasis

/-! ### 3.3 Assessment Prescription Effect, Collection Limitation & Refund Limitation (CPF Arts. 112, 215–219) -/

/-- `CPF Art. 112`: effect of assessment prescription expiry on tax-claim title issuance. -/
inductive AssessmentPrescriptionEffect where
  | mayIssueTitle
  | ceaseTitleIssuance
deriving DecidableEq, Repr

def cpfArt112Effect (assessmentPrescribed : Bool) : AssessmentPrescriptionEffect :=
  if assessmentPrescribed then .ceaseTitleIssuance else .mayIssueTitle

/-- `CPF Art. 215(1)`: 5-year collection limitation starts 1 January of the year following birth of enforcement right. -/
def cpfArt215StartDay (enforcementRightBirthYear : Int) : Day :=
  ymd (enforcementRightBirthYear + 1) 1 1

/-- `CPF Art. 215(1)`: baseline 5-year collection limitation expiry (exclusive first prescribed day, before suspension/interruption). -/
def cpfArt215BaseExpiryDay (enforcementRightBirthYear : Int) : Day :=
  ymd (enforcementRightBirthYear + 6) 1 1

/-- Interruption cause under `CPF Art. 217(1)-(2)`. -/
inductive CollectionInterruptCause where
  | civilActionInterrupt       -- Art. 217(1)(a)
  | voluntaryPaymentOrAck      -- Art. 217(1)(b)
  | enforcementActFirstSomatie -- Art. 217(1)(c) & (2): FIRST somatie interrupts
  | enforcementActRepeatSomatie -- Art. 217(2): subsequent somatie on SAME title does NOT interrupt!
  | enforcementActOther        -- Art. 217(1)(c): garnishment / seizure / etc.
  | insolvencyMinutesComm      -- Art. 217(1)(d)
  | otherStatutoryInterrupt    -- Art. 217(1)(e)
deriving DecidableEq, Repr

/-- `CPF Art. 217(1)-(2)`: whether a given event legally interrupts the 5-year collection prescription. -/
def cpfArt217Interrupts : CollectionInterruptCause → Bool
  | .enforcementActRepeatSomatie => false
  | _ => true

/-- Collection limitation evaluation incorporating `Art. 215` (5 years), `Art. 216` (suspension days),
    and `Art. 217` (interruption resetting a fresh 5-year period from interruption date). -/
structure CollectionPrescriptionState where
  enforcementRightBirthYear : Int
  isContraventionFine : Bool        -- Art. 215(2): same 5-year rule applies!
  suspendedDays : Nat               -- Art. 216
  lastValidInterruptDay : Option (Int × Nat × Nat) -- (y, m, d) if interrupted under Art. 217
deriving DecidableEq, Repr

/-- Compute the first day on which enforcement right is prescribed under `CPF Arts. 215-217`. -/
def cpfCollectionExpiryDay (st : CollectionPrescriptionState) : Day :=
  let baseEnd : Day :=
    match st.lastValidInterruptDay with
    | none => cpfArt215BaseExpiryDay st.enforcementRightBirthYear
    | some (y, m, d) => addCalendarMonths y m d 60
  baseEnd + (st.suspendedDays : Int)

def cpfIsCollectionPrescribed (st : CollectionPrescriptionState) (evalDay : Day) : Bool :=
  decide (cpfCollectionExpiryDay st ≤ evalDay)

/-- `CPF Art. 218(1)-(2)`: effects of collection prescription expiry.
    Payment made voluntarily after expiry is NOT refunded (`Art. 218(2)`). -/
structure CollectionPrescriptionEffects where
  ceaseEnforcementAndWriteOff : Bool
  voluntaryPostExpiryPaymentRefundable : Bool
deriving DecidableEq, Repr

def cpfArt218Effects (prescribed : Bool) : CollectionPrescriptionEffects :=
  { ceaseEnforcementAndWriteOff := prescribed
    voluntaryPostExpiryPaymentRefundable := false }

/-- `CPF Art. 219(1)`: 5-year taxpayer refund-claim limitation starts 1 Jan of year following birth of refund right. -/
def cpfArt219StartDay (refundRightBirthYear : Int) : Day :=
  ymd (refundRightBirthYear + 1) 1 1

/-- `CPF Art. 219(1)`: first day on which taxpayer's right to claim a refund is prescribed (without suspension/interruption). -/
def cpfArt219ExpiryDay (refundRightBirthYear : Int) : Day :=
  ymd (refundRightBirthYear + 6) 1 1

/-- `CPF Art. 219(1)-(2)`: whether taxpayer refund claim is timely or written off (unless `Art. 167` compensation operated). -/
def cpfArt219CanClaimRefund (refundRightBirthYear : Int) (claimDay : Day) : Bool :=
  decide (claimDay < cpfArt219ExpiryDay refundRightBirthYear)

def cpfArt219WriteOffUnclaimed (refundRightBirthYear : Int) (evalDay : Day)
    (compensatedUnderArt167 : Bool) : Bool :=
  decide (cpfArt219ExpiryDay refundRightBirthYear ≤ evalDay) && !compensatedUnderArt167

/-! ### 3.4 Compensation & Restitution / Refunds (CPF Arts. 167, 168, 170, 170^1) -/

/-- Exigibility trigger categories under `CPF Art. 167(5)`. -/
inductive CompExigibilityKind where
  | statutoryDueDate         -- Art. 167(5)(a): Arts. 154/155
  | vatRefundReturnDeadline  -- Art. 167(5)(b): legal deadline of negative VAT return with refund option
  | exciseOrVatRefundClaim   -- Art. 167(5)(c): filing date of excise/VAT refund request
  | assessmentDecisionComm   -- Art. 167(5)(d): communication date of fiscal decision
  | rectifyingReturnFiling   -- Art. 167(5)(e): filing date of rectifying return
  | budgetPayActComm         -- Art. 167(5)(f): communication date of individualization act
  | externalTitleReceipt     -- Art. 167(5)(g): receipt of enforceable title from other institution
  | overpaymentPaymentDate   -- Art. 167(5)(h)(1): date of excess payment
  | citAnnualReturnDeadline  -- Art. 167(5)(h)(2): legal deadline of annual CIT return
  | pitAnnualDecisionIssue   -- Art. 167(5)(h)(3): issue date of annual PIT decision
  | distributionMinutesDate  -- Art. 167(5)(h)(4): Art. 258 distribution minutes date
  | art170ReturnDeadline     -- Art. 167(5)(h)(5): Art. 170 regularization return deadline
  | otherRefundClaimDate     -- Art. 167(5)(h)(6): filing date of refund claim
  | notifiedAssignmentDate   -- Art. 167(6): Art. 28 assignment notification date
deriving DecidableEq, Repr

/-- Input for `CPF Art. 167` reciprocal compensation computation. -/
structure CompensationInput where
  samePublicAuthority : Bool     -- Art. 167(1) mandatory prerequisite
  stateClaimSameBudgetBani : Nat
  stateClaimOtherBudgetBani : Nat
  debtorRefundClaimBani : Nat
  stateExigibleDay : Day
  debtorExigibleDay : Day
  operationDay : Day
deriving DecidableEq, Repr

/-- Output of `CPF Art. 167(1), (2), (4), (8)` compensation evaluation. -/
structure CompensationResult where
  operates : Bool
  compensatedSameBudgetBani : Nat
  compensatedOtherBudgetBani : Nat
  totalCompensatedBani : Nat
  remainingDebtorRefundBani : Nat
  effectiveDeDreptDay : Day          -- Art. 167(4): max(stateExigibleDay, debtorExigibleDay)
  noticeDeadlineDay : Day            -- Art. 167(8): operationDay + 7 days
deriving DecidableEq, Repr

/-- `CPF Art. 167(1), (2), (4), (8)`: exact statutory compensation allocation (same budget first,
    then other budgets from remainder, effective de drept on the later exigibility date). -/
def cpfArt167Compensate (inp : CompensationInput) : CompensationResult :=
  let effDay : Day := if inp.stateExigibleDay ≤ inp.debtorExigibleDay then inp.debtorExigibleDay else inp.stateExigibleDay
  let noticeDay : Day := inp.operationDay + 7
  if !inp.samePublicAuthority then
    { operates := false
      compensatedSameBudgetBani := 0
      compensatedOtherBudgetBani := 0
      totalCompensatedBani := 0
      remainingDebtorRefundBani := inp.debtorRefundClaimBani
      effectiveDeDreptDay := effDay
      noticeDeadlineDay := noticeDay }
  else
    let compSame := Nat.min inp.debtorRefundClaimBani inp.stateClaimSameBudgetBani
    let afterSame := inp.debtorRefundClaimBani - compSame
    let compOther := Nat.min afterSame inp.stateClaimOtherBudgetBani
    let totalComp := compSame + compOther
    { operates := decide (0 < totalComp)
      compensatedSameBudgetBani := compSame
      compensatedOtherBudgetBani := compOther
      totalCompensatedBani := totalComp
      remainingDebtorRefundBani := inp.debtorRefundClaimBani - totalComp
      effectiveDeDreptDay := effDay
      noticeDeadlineDay := noticeDay }

/-- `CPF Art. 168`: refund channel & statutory deadline classification. -/
inductive RefundChannel where
  | onTaxpayerRequest        -- Art. 168(1) + Art. 77(1): 45 days
  | exOfficioAnnualPitDiff   -- Art. 168(4)(a): max 60 days from decision communication
  | exOfficioExcessPoprire   -- Art. 168(4)(b): max 5 working days from collection
deriving DecidableEq, Repr

/-- `CPF Art. 168(4) & Art. 77(1)`: baseline statutory refund deadline day. -/
def cpfArt168RefundDeadline (ch : RefundChannel) (triggerDay : Day) (hols : List Day) : Day :=
  match ch with
  | .onTaxpayerRequest => triggerDay + 45
  | .exOfficioAnnualPitDiff => triggerDay + 60
  | .exOfficioExcessPoprire => addWorkingDays triggerDay 5 hols

/-- `CPF Art. 168(5)-(6), (8)-(10), (12)`: net refund payout after mandatory arrears offset
    (with `Art. 168(12)` bank-error grant exemption and `< 10 lei` income/social retention rule). -/
structure RefundPayoutInput where
  grossRefundBani : Nat
  arrearsBani : Nat
  isGrantOrArt729BankError : Bool   -- Art. 168(12): bypasses Art. 168(8) offset!
  isPitOrSocialDiff : Bool          -- Art. 168(5): < 10 lei (1000 bani) held for future offset
  cashRequestedByTaxpayer : Bool    -- Art. 168(6): cash payout override for < 10 lei
deriving DecidableEq, Repr

structure RefundPayoutResult where
  offsetAgainstArrearsBani : Nat
  netCashRefundBani : Nat
  retainedInLedgerForFutureOffsetBani : Nat
deriving DecidableEq, Repr

def cpfArt168NetRefund (inp : RefundPayoutInput) : RefundPayoutResult :=
  let offset := if inp.isGrantOrArt729BankError then 0 else Nat.min inp.grossRefundBani inp.arrearsBani
  let netAfterOffset := inp.grossRefundBani - offset
  if inp.isPitOrSocialDiff && netAfterOffset < 1000 && !inp.cashRequestedByTaxpayer then
    { offsetAgainstArrearsBani := offset
      netCashRefundBani := 0
      retainedInLedgerForFutureOffsetBani := netAfterOffset }
  else
    { offsetAgainstArrearsBani := offset
      netCashRefundBani := netAfterOffset
      retainedInLedgerForFutureOffsetBani := 0 }

/-- `CPF Art. 170(1), (3), (5)`: who refunds over-withheld income tax. -/
inductive WithholdingRefundPayer where
  | incomePayerWithRegularization  -- Art. 170(1)-(2): payer refunds & regularizes (no rectifying return per Art. 170(4))
  | centralFiscalOrganDirectly     -- Art. 170(5): payer dissolved or insolvent under Law 85/2014
  | barredPrescribed               -- outside Art. 219 5-year limitation
deriving DecidableEq, Repr

def cpfArt170RefundRoute (withinArt219 : Bool) (payerExistsAndSolvent : Bool) : WithholdingRefundPayer :=
  if !withinArt219 then .barredPrescribed
  else if payerExistsAndSolvent then .incomePayerWithRegularization
  else .centralFiscalOrganDirectly

/-- `CPF Art. 170^1(1)`: dividend tax refund eligibility after interim-dividend annual regularization. -/
def cpfArt170_1Eligible (withinArt219 : Bool) (associatesReturnedPaidOrAnnualFsApproved : Bool) : Bool :=
  withinArt219 && associatesReturnedPaidOrAnnualFsApproved

/-! ### 3.5 Interest, Late Penalties, Non-Declaration Penalty, Restitution Interest & Local Surcharge
    (CPF Arts. 173, 174, 176, 177–180, 181, 182, 183) -/

/-- Daily central interest rate (`CPF Art. 174(5)`): `0.02%/day = 2 / 10000`. -/
def cpfCentralInterestRate : Rate :=
  { num := 2, den := 10000, den_pos := by omega }

/-- Daily central late-payment penalty rate (`CPF Art. 176(2)`): `0.01%/day = 1 / 10000`. -/
def cpfCentralLatePenaltyRate : Rate :=
  { num := 1, den := 10000, den_pos := by omega }

/-- Daily central non-declaration penalty rate (`CPF Art. 181(1)`): `0.08%/day = 8 / 10000`. -/
def cpfNonDeclPenaltyRate : Rate :=
  { num := 8, den := 10000, den_pos := by omega }

/-- Monthly local-budget late surcharge rate (`CPF Art. 183(2)`): `1% per month or fraction of month`. -/
def cpfLocalMonthlySurchargeRate : Rate :=
  { num := 1, den := 100, den_pos := by omega }

/-- Claim category for `CPF Art. 173(2)` accessory exemption check. -/
inductive FiscalClaimCategory where
  | principalTaxOrContrib
  | fineOrAccessoryOrCostOrConfiscation  -- Art. 173(2): ZERO interest & ZERO penalty!
deriving DecidableEq, Repr

/-- Taxpayer status affecting accrual under `CPF Arts. 177–180`. -/
inductive AccrualSpecialCase where
  | standard
  | bankUnsettledAfterDebit (debitDay settlementDay : Day) (threeWorkDayCutoff : Day) -- Art. 177(1)
  | extinguishedByCompensation (compDeDreptDay : Day)  -- Art. 178 -> Art. 167(4)
  | insolvencyOpened (insolvencyOpenDay : Day)         -- Art. 179 (governed by Law 85/2014)
  | dissolutionRegistered (regDay : Day) (annulledFinalDay : Option Day) -- Art. 180(1)-(2)
deriving DecidableEq, Repr

/-- Exact billable delay days under `CPF Arts. 173, 177, 178, 180` (from day after `dueDay` through stop day inclusive). -/
def cpfCentralAccrualDays (claimCat : FiscalClaimCategory) (dueDay settleDay : Day)
    (priorUnallocatedPayDay : Option Day) (special : AccrualSpecialCase) : Verdict Nat :=
  match claimCat with
  | .fineOrAccessoryOrCostOrConfiscation => .value 0
  | .principalTaxOrContrib =>
      let effectiveSettle :=
        match priorUnallocatedPayDay with
        | some pDay => if pDay < settleDay then pDay else settleDay  -- Art. 173(3)
        | none => settleDay
      match special with
      | .standard => .value (daysBetweenClamped dueDay effectiveSettle)
      | .bankUnsettledAfterDebit _ bankSettleDay threeWdCutoff =>
          -- Art. 177(1): accrues after the 3-working-day bank settlement window expires
          let startAccrual := if dueDay < threeWdCutoff then threeWdCutoff else dueDay
          .value (daysBetweenClamped startAccrual bankSettleDay)
      | .extinguishedByCompensation compDay =>
          -- Art. 178: accrues only up to Art. 167(4) de-drept compensation date
          let stopDay := if compDay < effectiveSettle then compDay else effectiveSettle
          .value (daysBetweenClamped dueDay stopDay)
      | .insolvencyOpened _ =>
          -- Art. 179: governed by special insolvency statute (Legea 85/2014)
          .blocked (.outOfScope 179)
      | .dissolutionRegistered regDay annulledOpt =>
          match annulledOpt with
          | none =>
              -- Art. 180(1): no accrual from dissolution registration date onwards
              let stopDay := if regDay - 1 < effectiveSettle then regDay - 1 else effectiveSettle
              .value (daysBetweenClamped dueDay stopDay)
          | some annulFinalDay =>
              -- Art. 180(2): accrual resumes between regDay and final annulment judgment day
              let preDays := daysBetweenClamped dueDay (if regDay - 1 < effectiveSettle then regDay - 1 else effectiveSettle)
              let revivedEnd := if annulFinalDay < effectiveSettle then annulFinalDay else effectiveSettle
              let revivedDays := daysBetweenClamped (if dueDay < regDay then regDay - 1 else dueDay) revivedEnd
              .value (preDays + revivedDays)

/-- Exact central interest (`0.02%/day`) in `Rat` bani (`CPF Art. 174(5)`). -/
def cpfCentralInterestExactBani (principalBani : Bani) (delayDays : Nat) : Rat :=
  cpfCentralInterestRate.exactBani principalBani * (delayDays : Rat)

/-- Exact central late-payment penalty (`0.01%/day`) in `Rat` bani (`CPF Art. 176(2)`). -/
def cpfCentralLatePenaltyExactBani (principalBani : Bani) (delayDays : Nat) : Rat :=
  cpfCentralLatePenaltyRate.exactBani principalBani * (delayDays : Rat)

/-- Non-declaration penalty modifier under `CPF Art. 181(2)-(3), (12)`. -/
inductive NonDeclModifier where
  | standard            -- 100% of 0.08%/day, capped at 100% of principal (Art. 181(12))
  | paidWithinDeadline  -- Art. 181(2): reduced by 75% (i.e. 25% payable), capped
  | taxEvasionFinding   -- Art. 181(3): increased by +100% (i.e. 200% payable), Art. 181(12) cap lifted
deriving DecidableEq, Repr

/-- Exact `CPF Art. 181` non-declaration penalty in `Rat` bani (`0.08%/day` with 75% reduction,
    +100% evasion doubling, and `Art. 181(12)` 100%-of-principal cap for non-evasion). -/
def cpfArt181NonDeclPenaltyExactBani (undeclaredPrincipalBani : Nat) (delayDays : Nat)
    (mod : NonDeclModifier) : Rat :=
  let raw : Rat := cpfNonDeclPenaltyRate.exactBani (undeclaredPrincipalBani : Bani) * (delayDays : Rat)
  let cap : Rat := (undeclaredPrincipalBani : Rat)
  match mod with
  | .standard => ratMin raw cap
  | .paidWithinDeadline => ratMin (raw * (1 : Rat) / 4) cap
  | .taxEvasionFinding => raw * 2

/-- `CPF Art. 182(1), (2), (4)`: taxpayer restitution/refund interest at `0.02%/day` from day
    following refund deadline expiry (45-day Art. 77 / 60-day / 5-working-day Art. 168(4)) or
    from extinguishment date for annulled assessment decisions (`Art. 182(2)`). -/
structure RestitutionInterestInput where
  refundPrincipalBani : Nat
  deadlineOrExtinguishDay : Day  -- refund deadline (Art. 182(1)) or extinguishment day (Art. 182(2))
  actualSettlementDay : Day
  isAnnulledActCase : Bool       -- Art. 182(2): starts ON extinguishDay (not day after!)
  claimedLaw554Damages : Bool    -- Art. 182(2) exclusion
  art107_5Excluded : Bool        -- Art. 182(2) exclusion
deriving DecidableEq, Repr

def cpfArt182RestitutionInterestExactBani (inp : RestitutionInterestInput) : Rat :=
  if inp.isAnnulledActCase && (inp.claimedLaw554Damages || inp.art107_5Excluded) then 0
  else
    let days : Nat :=
      if inp.isAnnulledActCase then
        if inp.actualSettlementDay < inp.deadlineOrExtinguishDay then 0
        else (inp.actualSettlementDay - inp.deadlineOrExtinguishDay).toNat
      else
        daysBetweenClamped inp.deadlineOrExtinguishDay inp.actualSettlementDay
    cpfCentralInterestRate.exactBani (inp.refundPrincipalBani : Bani) * (days : Rat)

/-- `CPF Art. 182(5)`: 5-year prescription of taxpayer's right to claim restitution interest. -/
def cpfArt182InterestClaimExpiryDay (settlementOrFinalityYear : Int) : Day :=
  ymd (settlementOrFinalityYear + 6) 1 1

/-- `CPF Art. 183(2), (4)`: local budget late surcharge (`1%` for each month or fraction of month). -/
def cpfArt183LocalSurchargeExactBani (principalBani : Nat) (monthsOrFractions : Nat) : Rat :=
  cpfLocalMonthlySurchargeRate.exactBani (principalBani : Bani) * (monthsOrFractions : Rat)

/-! ### 3.6 DAC1–DAC9 Automatic Exchange Deadlines (CPF Arts. 291–291^9) -/

inductive DACExchangeKind where
  | dac1IncomeCapital            -- Art. 291(6)(a): 6 months from FY end
  | dac2CrsFinancialAccounts     -- Art. 291(6)(b): 9 months from calendar/reporting year end
  | dac3CrossBorderRulingsApa    -- Art. 291^1(7)(a): 3 months from end of calendar half-year
  | dac4CbcrEntityFiling         -- Art. 291^3(1): 12 months from last day of MNE reporting FY
  | dac4CbcrAnafExchange         -- Art. 291^3(4): 15 months from last day of MNE reporting FY
  | dac6ArrangementFiling        -- Art. 291^4(1),(10): 30 days from earliest trigger
  | dac6MarketableQuarterly      -- Art. 291^4(4): every 3 months
  | dac6AnafExchange             -- Art. 291^4(21): 1 month from end of quarter
  | dac7PlatformFilingAndNotice  -- Art. 291^5 + Annex 5: 31 January of following year
  | dac7AnafExchange             -- Art. 291^5(5): 2 months from end of reporting period
  | dac8CryptoAnafExchange       -- Art. 291^6(5): 9 months from calendar year end (from 2026-01-01)
  | dac9Pillar2AnafExchangeStd   -- Art. 291^7(4): 90 days from filing deadline (or late receipt)
  | dac9Pillar2AnafExchangeFirst -- Art. 291^8(4)-(5): 180 days from Art. 48(9) deadline, not before 2026-12-01
deriving DecidableEq, Repr

/-- Statutory numeric period unit for DAC1–DAC9 automatic exchange reporting (`CPF Arts. 291–291^9`). -/
inductive DACDeadlineSpec where
  | days (n : Nat)
  | months (n : Nat)
  | fixedMonthDayFollowingYear (month day : Nat)
  | daysWithEarliestFloor (n : Nat) (earliestDay : Day)
deriving DecidableEq, Repr

def cpfDacDeadlineSpec : DACExchangeKind → DACDeadlineSpec
  | .dac1IncomeCapital            => .months 6
  | .dac2CrsFinancialAccounts     => .months 9
  | .dac3CrossBorderRulingsApa    => .months 3
  | .dac4CbcrEntityFiling         => .months 12
  | .dac4CbcrAnafExchange         => .months 15
  | .dac6ArrangementFiling        => .days 30
  | .dac6MarketableQuarterly      => .months 3
  | .dac6AnafExchange             => .months 1
  | .dac7PlatformFilingAndNotice  => .fixedMonthDayFollowingYear 1 31
  | .dac7AnafExchange             => .months 2
  | .dac8CryptoAnafExchange       => .months 9
  | .dac9Pillar2AnafExchangeStd   => .days 90
  | .dac9Pillar2AnafExchangeFirst => .daysWithEarliestFloor 180 (ymd 2026 12 1)

/-- `CPF Art. 291^4(2), (10)`: DAC6 30-day filing deadline from earliest of made-available, ready, or first step. -/
def cpfDac6FilingDeadline (triggerDay : Day) : Day :=
  triggerDay + 30

/-- `CPF Art. 291^5` + Annex 5: DAC7 platform operator reporting deadline (`31 January` of year following `reportingYear`). -/
def cpfDac7FilingDeadline (reportingYear : Int) : Day :=
  ymd (reportingYear + 1) 1 31

/-- `CPF Art. 291^3(1)`: CbCR filing deadline (12 months from last day of MNE reporting FY). -/
def cpfDac4CbcrFilingDeadline (fyEndY : Int) (fyEndM fyEndD : Nat) : Day :=
  addCalendarMonths fyEndY fyEndM fyEndD 12

/-- `CPF Art. 291^1(6)`: natural-person cross-border tax ruling exchangeability from `2026-01-01`
    (`> 1,500,000 EUR` transaction value or determines tax residence, excluding employment/director/pension WHT). -/
def cpfDac3PfRulingExchangeable (issueDay : Day) (txnValueEur : Nat) (determinesTaxResidence : Bool)
    (isEmploymentDirectorOrPensionWht : Bool) : Bool :=
  decide (ymd 2026 1 1 ≤ issueDay) &&
  !isEmploymentDirectorOrPensionWht &&
  (decide (1500000 < txnValueEur) || determinesTaxResidence)

/-- `CPF Art. 291^5(6)` & `Art. 291^6(6)`: seller/crypto-user non-cooperation minimum waiting period (60 days + 2 reminders). -/
def cpfDac7Dac8NonCoopWaitDays : Nat := 60
/-- `CPF Art. 291^5(17)-(18)` & `Art. 291^6(20)-(21)`: ISP website/app blocking & unblocking deadline (24 hours). -/
def cpfDac7Dac8IspBlockHours : Nat := 24
/-- `CPF Art. 291^5(7)` & `Art. 291^6(7)`: record-keeping bounds (minimum 5 years, maximum 10 years). -/
def cpfDac7Dac8RetentionMinYears : Nat := 5
def cpfDac7Dac8RetentionMaxYears : Nat := 10

/-! ### 3.7 CPF Contraventions & Exact Fine Bands (CPF Arts. 336, 337, 337^1, 338) -/

/-- Taxpayer tier under `CPF Art. 336(2), (3^2), (4)`.
    Per `Art. 336(4)`, unincorporated associations receive the natural-person band. -/
inductive CPFTaxpayerTier where
  | largeOrMediumPJ
  | smallOrOtherPJ
  | naturalPerson
  | unincorporatedAssoc  -- Art. 336(4): sanctioned with naturalPerson fine band
deriving DecidableEq, Repr

def CPFTaxpayerTier.isLargeOrMedium : CPFTaxpayerTier → Bool
  | .largeOrMediumPJ => true
  | .smallOrOtherPJ | .naturalPerson | .unincorporatedAssoc => false

def CPFTaxpayerTier.isLegalEntity : CPFTaxpayerTier → Bool
  | .largeOrMediumPJ | .smallOrOtherPJ => true
  | .naturalPerson | .unincorporatedAssoc => false

/-- Complete catalog of computational contravention categories under `CPF Arts. 336, 337, 337^1`. -/
inductive CPFContravention where
  | art336_1_c_recordsAccess           -- Art. 336(2)(a): 25k-27k / 6k-8k
  | art336_1_d_inspectionDuties        -- Art. 336(2)(b): 5k-7k / 1k-1.5k
  | art336_1_e_to_h_tpFileMeasures     -- Art. 336(2)(c): 12k-14k / 2k-3.5k
  | art336_1_ab_im_regDeclInfo         -- Art. 336(2)(d): 1k-5k / 500-1k
  | art336_1_nr_refusalInfo            -- Art. 336(2)(e): 4k-10k / 2k-5k
  | art336_1_op_withholding (evadedLei : Nat) -- Art. 336(2)(f)-(h): tiered by 50k & 100k lei!
  | art336_1_s_patrimonyDecl           -- Art. 336(2)(i): 10k-50k
  | art336_1_st_roiOrAdminAct          -- Art. 336(2)(j)-(k): 1k-5k
  | art336_1_t_crsLateOrWrong (accounts : Nat) -- Art. 336(2)(k^1): 2k-5k per account
  | art336_1_t1_crsDueDiligence (accounts : Nat) -- Art. 336(2)(k^2): 5k-10k per account
  | art336_1_t2_t4_crsNonReport        -- Art. 336(2)(k^3): 20k-100k
  | art336_1_t5_art62_1Report          -- Art. 336(2)(k^5): 20k-100k PJ / 10k-50k PF
  | art336_1_u_cbcrLateOrWrong         -- Art. 336(2)(l): 30k-50k
  | art336_1_v_cbcrNonFiling           -- Art. 336(2)(m): 70k-100k
  | art336_1_w_dac6NonOrLateReport     -- Art. 336(2)(n): 20k-100k
  | art336_1_x_dac6NoPrivilegeNotice   -- Art. 336(2)(o): 5k-30k
  | art336_1_dac7ReportOrDiligence     -- Art. 336(2)(p),(q): 20k-100k
  | art336_1_cc_dac7NoRegistration     -- Art. 336(2)(r): 20k-50k (s: 20k-100k after 30d)
  | art336_1_z1_localOrganData         -- Art. 336(2)(t): 2k-10k
  | art336_1_z2_centralOrganData       -- Art. 336(2)(t^1): 1k-5k
  | art336_1_dac8CryptoReportDiligence -- Art. 336(2)(u): 50k-150k
  | art336_1_dac8CryptoRecordsOrReg    -- Art. 336(2)(v): 20k-100k
  | art336_1_pp_dac9WrongForm          -- Art. 336(2)(w): 10k-30k
  | art336_3_pfIncomeOrD212Late        -- Art. 336(3): 50-500 lei
  | art336_3_1_residenceQuestionnaire  -- Art. 336(3^1): 50-100 lei
  | art336_3_2_guarantee45Days         -- Art. 336(3^2): 2.5k-5k / 500-1k
  | art337_d390NonFiling               -- Art. 337(2)(a): 1k-5k
  | art337_d390Incorrect (correctedBeforeNext : Bool) (detectedBeforeCorr : Bool) (nonImputable : Bool)
  | art337_1_saftNonFiling             -- Art. 337^1(2)(a): 1k-5k
  | art337_1_saftIncorrect (correctedBeforeNext : Bool) (nonImputable : Bool)
deriving DecidableEq, Repr

/-- Exact statutory fine band in RON under `CPF Arts. 336, 337, 337^1`.
    Returns `none` when a statutory correction safe harbor (`Art. 337(3)` / `Art. 337^1(3)`) applies. -/
def cpfContraventionFine (c : CPFContravention) (tier : CPFTaxpayerTier) : Option FineRangeLei :=
  let lm := tier.isLargeOrMedium
  match c with
  | .art336_1_c_recordsAccess =>
      some (if lm then { minLei := 25000, maxLei := 27000 } else { minLei := 6000, maxLei := 8000 })
  | .art336_1_d_inspectionDuties =>
      some (if lm then { minLei := 5000, maxLei := 7000 } else { minLei := 1000, maxLei := 1500 })
  | .art336_1_e_to_h_tpFileMeasures =>
      some (if lm then { minLei := 12000, maxLei := 14000 } else { minLei := 2000, maxLei := 3500 })
  | .art336_1_ab_im_regDeclInfo =>
      some (if lm then { minLei := 1000, maxLei := 5000 } else { minLei := 500, maxLei := 1000 })
  | .art336_1_nr_refusalInfo =>
      some (if lm then { minLei := 4000, maxLei := 10000 } else { minLei := 2000, maxLei := 5000 })
  | .art336_1_op_withholding evadedLei =>
      if evadedLei ≤ 50000 then
        some (if lm then { minLei := 4000, maxLei := 6000 } else { minLei := 1000, maxLei := 1500 })
      else if evadedLei ≤ 100000 then
        some (if lm then { minLei := 12000, maxLei := 14000 } else { minLei := 4000, maxLei := 6000 })
      else
        some (if lm then { minLei := 25000, maxLei := 27000 } else { minLei := 6000, maxLei := 8000 })
  | .art336_1_s_patrimonyDecl => some { minLei := 10000, maxLei := 50000 }
  | .art336_1_st_roiOrAdminAct => some { minLei := 1000, maxLei := 5000 }
  | .art336_1_t_crsLateOrWrong n => some { minLei := 2000 * n, maxLei := 5000 * n }
  | .art336_1_t1_crsDueDiligence n => some { minLei := 5000 * n, maxLei := 10000 * n }
  | .art336_1_t2_t4_crsNonReport => some { minLei := 20000, maxLei := 100000 }
  | .art336_1_t5_art62_1Report =>
      some (if tier.isLegalEntity then { minLei := 20000, maxLei := 100000 } else { minLei := 10000, maxLei := 50000 })
  | .art336_1_u_cbcrLateOrWrong => some { minLei := 30000, maxLei := 50000 }
  | .art336_1_v_cbcrNonFiling => some { minLei := 70000, maxLei := 100000 }
  | .art336_1_w_dac6NonOrLateReport => some { minLei := 20000, maxLei := 100000 }
  | .art336_1_x_dac6NoPrivilegeNotice => some { minLei := 5000, maxLei := 30000 }
  | .art336_1_dac7ReportOrDiligence => some { minLei := 20000, maxLei := 100000 }
  | .art336_1_cc_dac7NoRegistration => some { minLei := 20000, maxLei := 50000 }
  | .art336_1_z1_localOrganData => some { minLei := 2000, maxLei := 10000 }
  | .art336_1_z2_centralOrganData => some { minLei := 1000, maxLei := 5000 }
  | .art336_1_dac8CryptoReportDiligence => some { minLei := 50000, maxLei := 150000 }
  | .art336_1_dac8CryptoRecordsOrReg => some { minLei := 20000, maxLei := 100000 }
  | .art336_1_pp_dac9WrongForm => some { minLei := 10000, maxLei := 30000 }
  | .art336_3_pfIncomeOrD212Late => some { minLei := 50, maxLei := 500 }
  | .art336_3_1_residenceQuestionnaire => some { minLei := 50, maxLei := 100 }
  | .art336_3_2_guarantee45Days =>
      some (if lm then { minLei := 2500, maxLei := 5000 } else { minLei := 500, maxLei := 1000 })
  | .art337_d390NonFiling => some { minLei := 1000, maxLei := 5000 }
  | .art337_d390Incorrect corrNext detBefore nonImp =>
      if (corrNext && !detBefore) || nonImp then none
      else some { minLei := 500, maxLei := 1500 }
  | .art337_1_saftNonFiling => some { minLei := 1000, maxLei := 5000 }
  | .art337_1_saftIncorrect corrNext nonImp =>
      if corrNext || nonImp then none
      else some { minLei := 500, maxLei := 1500 }

/-- `CPF Art. 338(2)`: sanctioned subject for CPF contraventions (unincorporated entity -> its representative). -/
inductive SanctionedSubject where
  | naturalPersonDirectly
  | legalEntityDirectly
  | associationRepresentative  -- Art. 338(2)
deriving DecidableEq, Repr

def cpfArt338SanctionedSubject : CPFTaxpayerTier → SanctionedSubject
  | .largeOrMediumPJ | .smallOrOtherPJ => .legalEntityDirectly
  | .naturalPerson => .naturalPersonDirectly
  | .unincorporatedAssoc => .associationRepresentative

/-!
## 4. Fiscal Code Residual Title VIII & Title IX Articles + `Legea nr. 137/2026`

Covers:
- Title VIII: `Arts. 412, 413, 414, 414^1, 418, 419, 449`
- Title IX: `Arts. 486, 487` + `Legea nr. 137/2026` (MO 574/13.07.2026, eff. `2027-01-01`)
-/

/-! ### 4.1 Title VIII Guide Quantities, Intra-EU Movements, Losses, Irregularities & Sanctions -/

/-- `FC Art. 413(3)` exact guide quantities for occasional personal-use intra-EU acquisitions by natural persons. -/
def fcArt413MaxCigarettes : Nat := 800
def fcArt413MaxCigarillos : Nat := 400       -- max 3g per piece
def fcArt413MaxCigars : Nat := 200
def fcArt413MaxSmokingTobaccoGrams : Nat := 1000 -- 1 kg
def fcArt413MaxSpiritsLitres : Nat := 10
def fcArt413MaxIntermediateLitres : Nat := 20
def fcArt413MaxWineTotalLitres : Nat := 90
def fcArt413MaxSparklingWineLitres : Nat := 60   -- sub-cap within the 90L wine cap
def fcArt413MaxBeerLitres : Nat := 110

/-- Quantities transported personally by a natural person from another EU Member State (`FC Art. 413`). -/
structure PersonalExciseCarry where
  isOccasionalNonRepetitive : Bool  -- Art. 413(1^1)
  cigarettes : Nat
  cigarillosMax3g : Nat
  cigars : Nat
  smokingTobaccoGrams : Nat
  spiritsLitres : Nat
  intermediateLitres : Nat
  totalWineLitres : Nat
  sparklingWineLitres : Nat
  beerLitres : Nat
  atypicalEnergyTransport : Bool    -- Art. 413(5): fuel outside tank/canisters or heating oil outside commercial tanker
deriving DecidableEq, Repr

/-- `FC Art. 413(1)-(5)`: whether Romanian excise is due on a natural person's EU acquisition.
    Returns `false` (excise due ONLY in purchase MS) iff transport is occasional, NOT atypical energy
    transport, and every quantity is within the `Art. 413(3)` guide limits. -/
def fcArt413WithinPersonalLimits (c : PersonalExciseCarry) : Bool :=
  c.cigarettes ≤ fcArt413MaxCigarettes &&
  c.cigarillosMax3g ≤ fcArt413MaxCigarillos &&
  c.cigars ≤ fcArt413MaxCigars &&
  c.smokingTobaccoGrams ≤ fcArt413MaxSmokingTobaccoGrams &&
  c.spiritsLitres ≤ fcArt413MaxSpiritsLitres &&
  c.intermediateLitres ≤ fcArt413MaxIntermediateLitres &&
  c.totalWineLitres ≤ fcArt413MaxWineTotalLitres &&
  c.sparklingWineLitres ≤ fcArt413MaxSparklingWineLitres &&
  c.beerLitres ≤ fcArt413MaxBeerLitres

def fcArt413RomanianExciseDue (c : PersonalExciseCarry) : Bool :=
  !c.isOccasionalNonRepetitive || c.atypicalEnergyTransport || !fcArt413WithinPersonalLimits c

/-- `FC Art. 412` (suspensive) & `Art. 419` (duty-paid) irregularity timing constants. -/
def fcArt412ProofMonths : Nat := 4          -- Art. 412(5): 4 months from dispatch start
def fcArt412UnawareGuarantorMonths : Nat := 1 -- Art. 412(6): 1 month from authority notice
def fcArt412Art419ReallocYears : Nat := 3   -- Art. 412(7) & Art. 419(2): 3 years reallocation window

/-- Suspensive movement irregularity state (`FC Art. 412`). -/
inductive SuspensiveIrregCase where
  | withinMetrologyTolerance              -- Art. 412(9): HG 711/2015 precision class -> NOT irregularity
  | knownMemberState (msId : Nat)         -- Art. 412(1): excise due in MS where occurred
  | detectedUnknownPlace (detectMsId : Nat) (actualMsWithin3Yr : Option Nat) -- Art. 412(2),(7)
  | nonArrivalNoDetection (dispatchMsId : Nat) (proofIn4Months : Bool) (unawareProofIn1Month : Bool)
      (actualMsWithin3Yr : Option Nat)    -- Art. 412(4)-(7)
deriving DecidableEq, Repr

/-- `FC Art. 412(1)-(9)`: determines the Member State where excise becomes chargeable (or `none` if no irregularity). -/
def fcArt412ChargeableMs : SuspensiveIrregCase → Option Nat
  | .withinMetrologyTolerance => none
  | .knownMemberState ms => some ms
  | .detectedUnknownPlace detectMs actualOpt =>
      match actualOpt with
      | some actualMs => some actualMs
      | none => some detectMs
  | .nonArrivalNoDetection dispatchMs proof4m proof1m actualOpt =>
      if proof4m || proof1m then none
      else match actualOpt with
        | some actualMs => some actualMs
        | none => some dispatchMs

/-- `FC Art. 414 & Art. 414^1`: duty-paid intra-EU commercial movement liability & certification check. -/
structure DutyPaidMovementInput where
  certifiedConsignor : Bool
  certifiedConsignee : Bool
  boardStoreNotForSale : Bool     -- Art. 414^1(3): exempt on ship/aircraft
  deliveredToRomania : Bool
  irregularityOccurred : Bool     -- Art. 419 overrides Art. 414^1(1)
deriving DecidableEq, Repr

inductive DutyPaidOutcome where
  | exemptBoardStore              -- Art. 414^1(3)
  | chargeableToCertifiedConsignee -- Art. 414^1(1)
  | irregularityJointLiability    -- Art. 414^1(2) & Art. 419(3),(6)
  | notYetChargeableInRo
deriving DecidableEq, Repr

def fcArt414_414_1Eval (inp : DutyPaidMovementInput) : DutyPaidOutcome :=
  if inp.boardStoreNotForSale then .exemptBoardStore
  else if inp.irregularityOccurred || !inp.certifiedConsignor || !inp.certifiedConsignee then
    .irregularityJointLiability
  else if inp.deliveredToRomania then .chargeableToCertifiedConsignee
  else .notYetChargeableInRo

/-- `FC Art. 418(1)-(4)`: destruction & natural fractional loss relief during duty-paid intra-EU transit. -/
inductive TransitLossKind where
  | totalDestructionForceMajeureOrAuthorized (proven : Bool) -- Art. 418(1),(3)-(4)
  | naturalFractionalLoss (lossQty thresholdQty : Rat) (fraudSuspected : Bool) -- Art. 418(2)
  | unexcusedShortage
deriving DecidableEq, Repr

def fcArt418ExciseRelieved : TransitLossKind → Bool
  | .totalDestructionForceMajeureOrAuthorized proven => proven
  | .naturalFractionalLoss lossQty thresholdQty fraudSuspected =>
      !fraudSuspected && decide (lossQty ≤ thresholdQty)
  | .unexcusedShortage => false

/-- `FC Art. 419(1)-(4)`: duty-paid movement irregularity Member State attribution (with 3-year reallocation). -/
def fcArt419ChargeableMs (detectMs : Nat) (knownPlaceMs : Option Nat)
    (identifiedWithin3YearsMs : Option Nat) : Nat :=
  match knownPlaceMs with
  | some ms => ms
  | none =>
      match identifiedWithin3YearsMs with
      | some actualMs => actualMs
      | none => detectMs

/-- `FC Art. 449(1)-(5)`: excise contravention tiers & complementary sanctions. -/
inductive ExciseContraventionTier where
  | art449_1_minor                -- 2,000 - 5,000 lei
  | art449_2_majorWithConfiscation -- 20,000 - 100,000 lei + confiscation of goods/proceeds (Art. 449(3)(a),(a^1),(f))
  | art449_2_majorWithVehicleConfiscation -- Art. 449(2)(i),(k) -> + tanker/vehicle confiscation (Art. 449(3)(b))
  | art449_2_majorWithTradeSuspension -- Art. 449(2)(k),(o),(s-cedilla) -> + 1-3 month suspension (Art. 449(3)(c),(e))
  | art449_2_majorExcessCigaretteDiff (exciseDiffBani : Nat) -- Art. 449(2)(a^1) -> + excise diff payment (Art. 449(3)(a^2))
deriving DecidableEq, Repr

structure ExciseSanctionResult where
  fineRange : FineRangeLei
  confiscateGoodsOrProceeds : Bool
  confiscateTransportMeans : Bool
  tradeSuspensionMonths : Option (Nat × Nat)
  extraExciseDiffBani : Nat
deriving DecidableEq, Repr

def fcArt449Sanction : ExciseContraventionTier → ExciseSanctionResult
  | .art449_1_minor =>
      { fineRange := { minLei := 2000, maxLei := 5000 }
        confiscateGoodsOrProceeds := false
        confiscateTransportMeans := false
        tradeSuspensionMonths := none
        extraExciseDiffBani := 0 }
  | .art449_2_majorWithConfiscation =>
      { fineRange := { minLei := 20000, maxLei := 100000 }
        confiscateGoodsOrProceeds := true
        confiscateTransportMeans := false
        tradeSuspensionMonths := none
        extraExciseDiffBani := 0 }
  | .art449_2_majorWithVehicleConfiscation =>
      { fineRange := { minLei := 20000, maxLei := 100000 }
        confiscateGoodsOrProceeds := true
        confiscateTransportMeans := true
        tradeSuspensionMonths := none
        extraExciseDiffBani := 0 }
  | .art449_2_majorWithTradeSuspension =>
      { fineRange := { minLei := 20000, maxLei := 100000 }
        confiscateGoodsOrProceeds := true
        confiscateTransportMeans := false
        tradeSuspensionMonths := some (1, 3)
        extraExciseDiffBani := 0 }
  | .art449_2_majorExcessCigaretteDiff diffBani =>
      { fineRange := { minLei := 20000, maxLei := 100000 }
        confiscateGoodsOrProceeds := false
        confiscateTransportMeans := false
        tradeSuspensionMonths := none
        extraExciseDiffBani := diffBani }

/-! ### 4.2 Title IX Other Local Taxes & Exemptions (`FC Arts. 486, 487`) + `Legea nr. 137/2026` -/

/-- `FC Art. 486(4)`: administrative divorce fee (`500 lei` base, local council may increase by up to `50%` -> max `750 lei`). -/
def fcArt486DivorceBaseLei : Nat := 500
def fcArt486DivorceMaxSurchargePct : Nat := 50

def fcArt486DivorceFeeExactLei (localSurchargePct : Nat) : Option Rat :=
  if localSurchargePct ≤ fcArt486DivorceMaxSurchargePct then
    some ((fcArt486DivorceBaseLei : Rat) * (100 + localSurchargePct : Rat) / 100)
  else none

/-- `FC Art. 486(5)`: heliographic cadastral plan copy fee (`≤ 32 lei` inclusive). -/
def fcArt486HeliographicMaxLei : Nat := 32

def fcArt486HeliographicFeeValid (feeLei : Nat) : Bool :=
  decide (feeLei ≤ fcArt486HeliographicMaxLei)

/-- Eligible beneficiary categories for discretionary `Art. 486` exemptions/reductions under `FC Art. 487`. -/
inductive Art487Beneficiary where
  | warVeteranOrUnremarriedWidow         -- Art. 487(a)
  | decreeLaw118_1990Person              -- Art. 487(b)
  | educationOrSportUnit (economicSpace : Bool) -- Art. 487(c): exempt unless space used for economic activity
  | testamentaryCulturalFoundation       -- Art. 487(d)
  | freeSocialServicesOrg                -- Art. 487(e)
  | otherTaxpayer
deriving DecidableEq, Repr

def fcArt487EligibleForDeliberativeExemption : Art487Beneficiary → Bool
  | .warVeteranOrUnremarriedWidow => true
  | .decreeLaw118_1990Person => true
  | .educationOrSportUnit economicSpace => !economicSpace
  | .testamentaryCulturalFoundation => true
  | .freeSocialServicesOrg => true
  | .otherTaxpayer => false

/-- `Legea nr. 137/2026` (MO 574/13.07.2026, entry into force `2027-01-01` per Art. 10):
    local tax exemption for 13-15 June 1990 Bucharest events victims holding SSRML certificate (`Art. 8(1)(f)`). -/
def legea137_2026EffDay : Day := ymd 2027 1 1
def legea137_2026MonthlyIndemnityLei : Nat := 5000

structure Legea137LocalTaxExemptionInput where
  evalDay : Day
  hasSsrmlCertificate : Bool       -- Art. 6(1)
  hasArt3Disqualifier : Bool       -- Art. 3(a)-(e)
  ownedOrSpouseCoOwned : Bool      -- Art. 8(1)(f)
  isSingleDwellingAndLand : Bool   -- 1 dwelling + appurtenant land
  isSingleHycomatOrHydramatCar : Bool -- 1 hycomat/hydramat car (or mototriciclu)
deriving DecidableEq, Repr

/-- `Legea nr. 137/2026` Art. 8(1)(f) & Art. 10: statutory local-tax exemption by derogation from Fiscal Code. -/
def legea137LocalTaxExempt (inp : Legea137LocalTaxExemptionInput) : Bool :=
  decide (legea137_2026EffDay ≤ inp.evalDay) &&
  inp.hasSsrmlCertificate &&
  !inp.hasArt3Disqualifier &&
  inp.ownedOrSpouseCoOwned &&
  (inp.isSingleDwellingAndLand || inp.isSingleHycomatOrHydramatCar)

/-!
## 5. All 7 Batch D Supporting Romanian Fiscal & Compliance Laws

Grounded in `RoFiscal.BatchD.Provenance` (9 pinned documents, 39 article/point digests):
1. `OUG nr. 70/2024` (RO e-TVA) + `OG 22/2025` + `OUG 89/2025` + `OUG 13/2026`
2. `Legea nr. 70/2015` (Cash operations) + `Legea 239/2025` + `ICCJ HP 51/2026`
3. `OUG nr. 28/1999` (AMEF cash registers) + `OUG 68/2025` + `OUG 43/2026`
4. `Legea nr. 82/1991` (Accounting Law) + `OMFP nr. 1802/2014` (`OMF 4164/2024`)
5. `Legea nr. 448/2006` Art. 78 (Disability quota, `Legea 153/2025`)
6. `OG nr. 2/2001` (Contraventions regime, `OUG 7/2026`)
-/

/-! ### 5.1 OUG nr. 70/2024 (RO e-TVA) — Active Art. 3 & Exact 2024–2026 Repeal Timeline -/

/-- Exact statutory phase of `OUG nr. 70/2024` (RO e-TVA) on evaluation day `d`. -/
inductive ETvaRegimePhase where
  | preImplementation              -- < 2024-08-01
  | activeSuspendedSanctions2024_25 -- [2024-08-01, 2026-01-01): Art. 3 active; Art. 5(8)-(10), 7, 8 suspended through 2025-12-31 (OG 22/2025 Art. V)
  | art7RepealedNoticeOnly2026     -- [2026-01-01, 2026-03-09): Art. 7 repealed (OUG 89/2025); Arts. 5 & 8 still in force
  | arts5_7_8_16Repealed2026Plus   -- >= 2026-03-09: Arts. 5, 8, 16 repealed (OUG 13/2026); only Art. 3 pre-populated return active
deriving DecidableEq, Repr

def eTvaPhaseOn (d : Day) : ETvaRegimePhase :=
  if d < eTvaImplementationDay then .preImplementation
  else if d < eTvaArt7RepealDay then .activeSuspendedSanctions2024_25
  else if d < eTvaArts5_8_16RepealDay then .art7RepealedNoticeOnly2026
  else .arts5_7_8_16Repealed2026Plus

/-- `OUG 70/2024` Art. 3(2)-(3), (5): pre-populated RO e-TVA return transmission deadline (5th inclusive
    of month following VAT return legal deadline + technical downtime days). NEVER a `titlu de creanta`! -/
structure ETvaReturnStatus where
  transmitDeadlineDay : Day
  isTitluDeCreanta : Bool          -- Art. 3(5): ALWAYS false!
  conformityNoticeEnforceable : Bool
  art7FineEnforceable : Bool
deriving DecidableEq, Repr

def eTvaReturnStatusOn (d : Day) (nextMonthYear : Int) (nextMonth : Nat)
    (downtimeDays : Nat) : ETvaReturnStatus :=
  let phase := eTvaPhaseOn d
  { transmitDeadlineDay := ymd nextMonthYear nextMonth eTvaTransmitDayOfMonth + (downtimeDays : Int)
    isTitluDeCreanta := false
    conformityNoticeEnforceable := (phase == .art7RepealedNoticeOnly2026)
    art7FineEnforceable := false }  -- suspended through 2025-12-31 by OG 22/2025, repealed 2026-01-01 by OUG 89/2025!

/-- Historical `OUG 70/2024` Art. 5(1)-(3) significant difference test (`≥ 20%` AND `≥ 5,000 lei`
    cumulatively, excluding regularization rows). Exact `Rat` comparison with zero truncation. -/
def eTvaHistoricalSignificantDiff (declaredBani prefilledBani : Bani) (isRegularizationRow : Bool) : Bool :=
  if isRegularizationRow then false
  else
    let diff : Rat := ratAbs ((declaredBani : Rat) - (prefilledBani : Rat))
    let minAbsBani : Rat := (eTvaHistThresholdLei * 100 : Rat) -- 500,000 bani = 5,000 lei
    let baseAbs : Rat := ratAbs (prefilledBani : Rat)
    decide (minAbsBani ≤ diff) && decide (baseAbs * (eTvaHistThresholdPct : Rat) ≤ diff * 100)

/-- Historical pre-repeal `OUG 70/2024` Art. 7(1) fine bands (applicable ONLY as historical reference;
    suspended through `2025-12-31` and repealed `2026-01-01`). -/
inductive ETvaTaxpayerSize where
  | large
  | medium
  | otherPJOrPF
deriving DecidableEq, Repr

def eTvaHistoricalArt7Fine : ETvaTaxpayerSize → FineRangeLei
  | .large => { minLei := 5000, maxLei := 10000 }
  | .medium => { minLei := 2500, maxLei := 5000 }
  | .otherPJOrPF => { minLei := 1000, maxLei := 2500 }

/-- Historical `OUG 70/2024` Art. 5(8) conformity notice response deadline (20 days from receipt). -/
def eTvaHistoricalResponseDeadline (noticeReceiptDay : Day) : Day :=
  noticeReceiptDay + (eTvaHistResponseDays : Int)

/-! ### 5.2 Legea nr. 70/2015 (Cash Operations) + `Legea 239/2025` + `ICCJ HP 51/2026` -/

/-- Cash operation type under `Legea nr. 70/2015` Arts. 3, 4, 4^2, 5, 10. -/
inductive CashOpKind where
  | b2bReceiptPerPerson           -- Art. 3(1)(a): 5,000 lei/day
  | b2bCashCarryReceiptPerPerson  -- Art. 3(1)(b): 10,000 lei/day
  | b2bPaymentPerPerson           -- Art. 3(1)(c): 5,000 lei/person/day
  | b2bPaymentDailyTotal          -- Art. 3(1)(c): 10,000 lei total/day
  | b2bPaymentToCashCarryTotal    -- Art. 3(1)(d): 10,000 lei total/day
  | settlementAdvancePerPerson    -- Art. 3(1)(e): 5,000 lei/person/day
  | b2cReceiptOrPaymentPerPerson  -- Art. 4(1): 10,000 lei/person/day
  | entityPfLoanOrFinancing       -- Art. 4(4) + ICCJ HP 51/2026: 0 lei cash ceiling!
  | tillEndOfDayGeneral           -- Art. 4^2(1): 50,000 lei
  | tillEndOfDayLargeRetail       -- Art. 4^2(1): 500,000 lei (cash&carry / supermarket / hypermarket)
  | p2pTransaction                -- Art. 10: 50,000 lei/transaction
  | art5ExemptOperation           -- Art. 5(a)-(f): bank deposit, travel, budget tax, salary withdrawal, etc.
deriving DecidableEq, Repr

/-- Exact statutory cash ceiling in lei (`none` = exempt under `Art. 5`). -/
def cashCeilingLei : CashOpKind → Option Nat
  | .b2bReceiptPerPerson          => some cashB2BPerPersonLei
  | .b2bCashCarryReceiptPerPerson => some cashB2BTotalOrCashCarryLei
  | .b2bPaymentPerPerson          => some cashB2BPerPersonLei
  | .b2bPaymentDailyTotal         => some cashB2BTotalOrCashCarryLei
  | .b2bPaymentToCashCarryTotal   => some cashB2BTotalOrCashCarryLei
  | .settlementAdvancePerPerson   => some cashB2BPerPersonLei
  | .b2cReceiptOrPaymentPerPerson => some cashB2CPerPersonLei
  | .entityPfLoanOrFinancing      => some 0
  | .tillEndOfDayGeneral          => some cashTillCeilingGeneralLei
  | .tillEndOfDayLargeRetail      => some cashTillCeilingRetailLei
  | .p2pTransaction               => some 50000
  | .art5ExemptOperation          => none

/-- `Legea 70/2015` Art. 4^2(1)-(2): cash-in-till bank deposit grace period (2 working days general;
    3 working days for salary / personal rights / PF payment sums from scheduled payment date). -/
def cashTillDepositDeadline (excessDay : Day) (isSalaryOrPfPaymentSum : Bool) (hols : List Day) : Day :=
  addWorkingDays excessDay (if isSalaryOrPfPaymentSum then 3 else 2) hols

/-- `Legea 70/2015` Art. 12(1) & (3) + `ICCJ HP 51/2026`: exact fine in `Rat` bani (`25%` of excess
    or `25%` of aggregate same-resolution loan cash, minimum `500 lei = 50,000 bani`, derogating from
    `OG 2/2001` Art. 8 and per `ICCJ HP 51/2026` derogating from `OG 2/2001` Art. 10). -/
def cashExcessFineExactBani (op : CashOpKind) (cashAmountBani : Nat) : Rat :=
  match cashCeilingLei op with
  | none => 0
  | some capLei =>
      let capBani : Nat := capLei * 100
      if cashAmountBani ≤ capBani then 0
      else
        let excessBani : Nat := cashAmountBani - capBani
        let pct25 : Rat := (excessBani : Rat) * (cashExcessFinePct : Rat) / 100
        let floorBani : Rat := (cashExcessFineMinLei * 100 : Rat)
        ratMax floorBani pct25

/-- `ICCJ HP 51/2026` (MO 434/22.05.2026) r/w `Legea 70/2015` Art. 4(4) & Art. 12(3):
    for multiple cash loan/financing operations under the same contravention resolution,
    the 25% fine base is the SUM of all such cash operations (min 500 lei once, not separate per tranche). -/
def cashAssociateLoanAggregateFineExactBani (sameResolutionCashOpsBani : List Nat) : Rat :=
  let totalBani : Nat := sameResolutionCashOpsBani.foldl (· + ·) 0
  cashExcessFineExactBani .entityPfLoanOrFinancing totalBani

/-- `Legea 70/2015` Art. 1(1^2)-(1^3) & Art. 12(4) (inserted by `Legea 239/2025`, eff. `2026-01-01`):
    mandatory payment account in Romania or State Treasury; new legal entities get `60 working days`
    from incorporation; non-compliance fine `3,000–10,000 lei`. -/
def cashMandatoryAccountEffDay : Day := ymd 2026 1 1

def cashNewEntityAccountDeadline (incorporationDay : Day) (hols : List Day) : Day :=
  addWorkingDays incorporationDay cashNewEntityAccountWorkingDays hols

def cashMandatoryAccountFine (evalDay : Day) (hasPaymentAccount : Bool)
    (isNewEntityWithin60WorkingDays : Bool) : Option FineRangeLei :=
  if evalDay < cashMandatoryAccountEffDay then none
  else if hasPaymentAccount || isNewEntityWithin60WorkingDays then none
  else some { minLei := 3000, maxLei := 10000 }

/-! ### 5.3 OUG nr. 28/1999 (AMEF Cash Registers) + `OUG 68/2025` + `OUG 43/2026` -/

/-- `OUG 28/1999` Art. 1(2) & (2^1): whether printing/handing a fiscal receipt is mandatory.
    For credit/debit card payments, printing/handing is NOT mandatory unless client explicitly requests it! -/
def amefReceiptPrintMandatory (paidByCard : Bool) (clientRequestedReceipt : Bool)
    (deviceLacksPrinterArt3_2_1 : Bool) : Bool :=
  if deviceLacksPrinterArt3_2_1 then false
  else if paidByCard then clientRequestedReceipt
  else true

/-- `OUG 28/1999` Art. 11(1)(e)(i)-(vi): exact 6-tier unjustified cash base fine in RON.
    Uses exact `Rat` comparison against `3%` of registered daily/control-time turnover (`unjust * 100 ≤ 3 * regTotal`). -/
def amefUnjustifiedBaseFineLei (unjustifiedBani : Nat) (registeredTotalBani : Nat) : Nat :=
  if unjustifiedBani == 0 then 0
  else
    let tier1Bani : Nat := amefUnjustifiedTier1MaxLei * 100  -- 30,000 bani = 300 lei
    let tier2Bani : Nat := amefUnjustifiedTier2MaxLei * 100  -- 100,000 bani = 1,000 lei
    let le3Pct : Bool := decide (unjustifiedBani * 100 ≤ registeredTotalBani * amefUnjustifiedPctThreshold)
    if unjustifiedBani ≤ tier1Bani then
      if le3Pct then 2000 else 5000
    else if unjustifiedBani ≤ tier2Bani then
      if le3Pct then 6000 else 12000
    else
      if le3Pct then 15000 else 30000

/-- Recidivism count within 12 months for `OUG 28/1999` Art. 11(5)-(6), (8). -/
inductive AmefUnjustifiedRepeat where
  | firstOffense         -- 1x base fine + confiscation
  | secondIn12Months     -- Art. 11(5): 2x base fine + confiscation
  | thirdOrMoreIn12Months -- Art. 11(6),(8): 3x base fine + confiscation + 15-day suspension
deriving DecidableEq, Repr

structure AmefUnjustifiedSanction where
  fineLei : Nat
  confiscateUnjustifiedBani : Nat
  suspendActivityDays : Nat
  earlyLiftTotalPaymentBani : Option Nat  -- Art. 11(8): fine + 5x fine + 5x confiscated sum -> lifts in 24h
deriving DecidableEq, Repr

def amefUnjustifiedSanction (unjustifiedBani registeredTotalBani : Nat)
    (rep : AmefUnjustifiedRepeat) : AmefUnjustifiedSanction :=
  let base := amefUnjustifiedBaseFineLei unjustifiedBani registeredTotalBani
  if base == 0 then
    { fineLei := 0, confiscateUnjustifiedBani := 0, suspendActivityDays := 0, earlyLiftTotalPaymentBani := none }
  else match rep with
    | .firstOffense =>
        { fineLei := base, confiscateUnjustifiedBani := unjustifiedBani,
          suspendActivityDays := 0, earlyLiftTotalPaymentBani := none }
    | .secondIn12Months =>
        { fineLei := base * 2, confiscateUnjustifiedBani := unjustifiedBani,
          suspendActivityDays := 0, earlyLiftTotalPaymentBani := none }
    | .thirdOrMoreIn12Months =>
        let f := base * 3
        let liftBani := f * 100 + 5 * (f * 100) + 5 * unjustifiedBani
        { fineLei := f, confiscateUnjustifiedBani := unjustifiedBani,
          suspendActivityDays := 15, earlyLiftTotalPaymentBani := some liftBani }

/-- `OUG 28/1999` Art. 11(1)(d), (h), (l): non-endowment (`10k–20k` + suspension), ANAF connection (`8k–10k`),
    and QR/receipt-ID omission (`2k–4k`, suspended by `OUG 68/2025` through `2026-10-31` and extended by
    `OUG 43/2026` Art. III through `2027-10-31` inclusive!). -/
def amefOug68_2025SuspensionEndIncl : Day := ymd 2026 10 31
def amefOug43_2026SuspensionEndIncl : Day := ymd 2027 10 31
def amefOug43_2026EffDay : Day := ymd 2026 10 30

def amefNonEndowmentFine : FineRangeLei := { minLei := 10000, maxLei := 20000 }
def amefAnafConnectionFine : FineRangeLei := { minLei := 8000, maxLei := 10000 }

/-- `OUG 28/1999` Art. 10(f) / Art. 11(1)(h) sanction for missing beneficiary CIF / receipt ID / Art. 4(2^1) QR code,
    evaluated with exact `OUG 68/2025` & `OUG 43/2026` suspension windows. -/
def amefQrAndIdOmissionFine (offenseDay : Day) (asOfKnowledgeDay : Day) : Option FineRangeLei :=
  let suspendedEnd : Day :=
    if amefOug43_2026EffDay ≤ asOfKnowledgeDay then amefOug43_2026SuspensionEndIncl
    else amefOug68_2025SuspensionEndIncl
  if offenseDay ≤ suspendedEnd then none
  else some { minLei := 2000, maxLei := 4000 }

/-! ### 5.4 Legea nr. 82/1991 (Accounting Law) + `OMFP nr. 1802/2014` (`OMF 4164/2024`) -/

/-- Balance-sheet size metrics for a single financial year (`OMFP 1802/2014` pct. 9, 10, 563). -/
structure EntityMetrics where
  totalAssetsLei : Nat
  netTurnoverLei : Nat
  avgEmployees : Nat
deriving DecidableEq, Repr

/-- Count how many of the 3 statutory criteria `(assets, turnover, employees)` are STRICTLY exceeded. -/
def criteriaExceededCount (m : EntityMetrics) (limAssets limTurnover limEmployees : Nat) : Nat :=
  (if limAssets < m.totalAssetsLei then 1 else 0) +
  (if limTurnover < m.netTurnoverLei then 1 else 0) +
  (if limEmployees < m.avgEmployees then 1 else 0)

inductive AccountingEntitySize where
  | micro
  | small
  | mediumOrLarge
deriving DecidableEq, Repr

/-- Single-year raw size bracket under `OMFP 1802/2014` pct. 9(2)-(4) (`OMF 4164/2024` thresholds). -/
def omfp1802SingleYearSize (m : EntityMetrics) : AccountingEntitySize :=
  if criteriaExceededCount m omfp1802MicroAssetsLei omfp1802MicroTurnoverLei omfp1802MicroEmployees < 2 then
    .micro
  else if criteriaExceededCount m omfp1802SmallAssetsLei omfp1802SmallTurnoverLei omfp1802SmallEmployees < 2 then
    .small
  else
    .mediumOrLarge

/-- `OMFP 1802/2014` pct. 12(1) & pct. 13(2)-(3): 2-consecutive-FY transition rule.
    An entity changes category ONLY if both `priorFY` and `currentFY` fall into the new size tier. -/
def omfp1802ClassifyEntity (prevAssigned : AccountingEntitySize)
    (priorFY currentFY : EntityMetrics) : AccountingEntitySize :=
  let s1 := omfp1802SingleYearSize priorFY
  let s2 := omfp1802SingleYearSize currentFY
  if s1 == s2 then s2 else prevAssigned

/-- `OMFP 1802/2014` pct. 563(1)-(2): mandatory statutory audit test.
    Applies automatically to medium/large entities and state/national companies (`563(1)`),
    or to entities exceeding at least 2 of `(16M, 32M, 50)` in 2 consecutive FYs (`563(2)`),
    releasing only after 2 consecutive FYs below at least 2 of those limits. -/
def omfp1802ExceedsAuditLimits (m : EntityMetrics) : Bool :=
  decide (2 ≤ criteriaExceededCount m omfp1802AuditAssetsLei omfp1802AuditTurnoverLei omfp1802AuditEmployees)

def omfp1802RequiresStatutoryAudit (isMediumOrLargeOrStateOwned : Bool)
    (wasAuditedPriorYear : Bool) (priorFY currentFY : EntityMetrics) : Bool :=
  if isMediumOrLargeOrStateOwned then true
  else
    let e1 := omfp1802ExceedsAuditLimits priorFY
    let e2 := omfp1802ExceedsAuditLimits currentFY
    if e1 && e2 then true
    else if !e1 && !e2 then false
    else wasAuditedPriorYear

/-- `OMFP 1802/2014` pct. 10(2)-(3): large consolidated group test (`125M / 250M / 250`). -/
def omfp1802IsLargeGroup (consolidatedMetrics : EntityMetrics) : Bool :=
  decide (2 ≤ criteriaExceededCount consolidatedMetrics
    omfp1802GroupAssetsLei omfp1802GroupTurnoverLei omfp1802GroupEmployees)

/-- `Legea 82/1991` Art. 36(1)-(1^4), (2), (3): annual financial statement filing deadline with working-day rollover. -/
inductive AccountingFilingEntity where
  | companyLaw31OrBranch          -- Art. 36(1)(a): 31 May (calendar) / 150 days (non-calendar)
  | otherLegalPerson              -- Art. 36(1)(b): 30 April (calendar) / 120 days (non-calendar)
deriving DecidableEq, Repr

def accountingAnnualFsDeadline (ent : AccountingFilingEntity) (isCalendarFY : Bool)
    (fyEndYear : Int) (fyEndDay : Day) (hols : List Day) : Day :=
  let rawDay : Day :=
    if isCalendarFY then
      match ent with
      | .companyLaw31OrBranch => ymd (fyEndYear + 1) 5 31
      | .otherLegalPerson => ymd (fyEndYear + 1) 4 30
    else
      match ent with
      | .companyLaw31OrBranch => fyEndDay + (accountingNonCalCompaniesDays : Int)
      | .otherLegalPerson => fyEndDay + (accountingNonCalOtherDays : Int)
  nextWorkingDay rawDay hols

/-- `Legea 82/1991` Art. 41 & Art. 42(1): tiered late-filing, non-filing, and statutory-audit fines. -/
inductive AccountingViolation where
  | lateAnnualFs (workingDaysLate : Nat)         -- Art. 42(1)(e): 300-1k / 1k-3k / 1.5k-4.5k
  | prepareOrSignFsFailure                       -- Art. 42(1)(e): 2k-3k
  | lateMgmtOrAuditReport (workingDaysLate : Nat) -- Art. 42(1)(f): 1k-3k / 2k-4k / 3k-5k
  | nonFilingAnnualFs                            -- Art. 42(1)(o): 2k-5k
  | missingStatutoryAudit                        -- Art. 42(1)(n): 30k-40k
  | inactivityDeclLate                           -- Art. 42(1)(h): 1k-1.5k
deriving DecidableEq, Repr

def accountingViolationFine : AccountingViolation → Option FineRangeLei
  | .lateAnnualFs wd =>
      if wd == 0 then none
      else if wd ≤ 15 then some { minLei := 300, maxLei := 1000 }
      else if wd ≤ 30 then some { minLei := 1000, maxLei := 3000 }
      else some { minLei := 1500, maxLei := 4500 }
  | .prepareOrSignFsFailure => some { minLei := 2000, maxLei := 3000 }
  | .lateMgmtOrAuditReport wd =>
      if wd == 0 then none
      else if wd ≤ 15 then some { minLei := 1000, maxLei := 3000 }
      else if wd ≤ 30 then some { minLei := 2000, maxLei := 4000 }
      else some { minLei := 3000, maxLei := 5000 }
  | .nonFilingAnnualFs => some { minLei := 2000, maxLei := 5000 }
  | .missingStatutoryAudit =>
      some { minLei := accountingAuditFailureFineMinLei, maxLei := accountingAuditFailureFineMaxLei }
  | .inactivityDeclLate => some { minLei := 1000, maxLei := 1500 }

/-! ### 5.5 Legea nr. 448/2006 Art. 78 (Disability Quota, amended by `Legea 153/2025`) -/

inductive DisabilityQuotaOption where
  | optionA_fullBudgetContribution                                -- Art. 78(3)(a): 100% * MW * unfilled
  | optionB_halfBudgetPlusProtectedUnits (protectedPurchasesBani : Nat) -- Art. 78(3)(b): >= 50% * MW * unfilled + UPA purchases
deriving DecidableEq, Repr

structure DisabilityQuotaInput where
  totalEmployees : Nat
  personalAssistantsOfSevereDisabled : Nat  -- Art. 78(2^1): excluded from headcount base
  employedDisabledPersons : Nat
  isDefenseOrPublicOrderInstitution : Bool  -- Art. 78(4): exempt
  minGrossWageBani : Nat                    -- national gross minimum wage in bani
  option : DisabilityQuotaOption
deriving DecidableEq, Repr

structure DisabilityQuotaResult where
  eligibleEmployees : Nat
  quotaRequired : Rat
  unfilledPositions : Rat
  budgetContributionBani : Rat
  creditedProtectedPurchasesBani : Rat
deriving DecidableEq, Repr

/-- `Legea 448/2006` Art. 78(2), (2^1), (3)(a)-(b), (4): exact `Rat` disability quota and monthly contribution. -/
def disabilityQuotaEval (inp : DisabilityQuotaInput) : DisabilityQuotaResult :=
  let eligible : Nat := inp.totalEmployees - inp.personalAssistantsOfSevereDisabled
  if inp.isDefenseOrPublicOrderInstitution || eligible < disabilityMinEmployees then
    { eligibleEmployees := eligible
      quotaRequired := 0
      unfilledPositions := 0
      budgetContributionBani := 0
      creditedProtectedPurchasesBani := 0 }
  else
    let quota : Rat := (eligible : Rat) * (disabilityQuotaPct : Rat) / 100
    let unfilled : Rat := ratNonneg (quota - (inp.employedDisabledPersons : Rat))
    let optATotal : Rat := unfilled * (inp.minGrossWageBani : Rat)
    match inp.option with
    | .optionA_fullBudgetContribution =>
        { eligibleEmployees := eligible
          quotaRequired := quota
          unfilledPositions := unfilled
          budgetContributionBani := optATotal
          creditedProtectedPurchasesBani := 0 }
    | .optionB_halfBudgetPlusProtectedUnits purchasesBani =>
        let minBudget : Rat := optATotal * (disabilityOptionBMinMwPct : Rat) / 100
        let maxCreditable : Rat := optATotal - minBudget
        let credited : Rat := ratMin (purchasesBani : Rat) maxCreditable
        let budgetDue : Rat := optATotal - credited
        { eligibleEmployees := eligible
          quotaRequired := quota
          unfilledPositions := unfilled
          budgetContributionBani := budgetDue
          creditedProtectedPurchasesBani := credited }

/-- `Legea 448/2006` Art. 78(2^4): annual report deadline to ANPDPD & ANOFM (`31 January` for prior year). -/
def disabilityAnnualReportDeadline (forYear : Int) : Day :=
  ymd (forYear + 1) 1 31

/-! ### 5.6 OG nr. 2/2001 (General Contravention Regime, amended by `OUG 7/2026`) -/

inductive NormativeActRank where
  | lawOrOrdinance        -- Art. 8(2)(a): max 100,000 lei
  | governmentDecision    -- Art. 8(2)(b): max 50,000 lei
  | countyOrCgmbDecision  -- Art. 8(2)(c) via OUG 7/2026: max 10,000 lei
  | localCouncilDecision  -- Art. 8(2)(d) via OUG 7/2026: max 5,000 lei
deriving DecidableEq, Repr

/-- `OG 2/2001` Art. 8(2) (as amended by `OUG 7/2026` Art. IX): statutory fine bounds by normative act rank. -/
def og2FineLimits (rank : NormativeActRank) : FineRangeLei :=
  let maxCap : Nat :=
    match rank with
    | .lawOrOrdinance => og2FineMaxLawLei
    | .governmentDecision => 50000
    | .countyOrCgmbDecision => 10000
    | .localCouncilDecision => 5000
  { minLei := og2FineMinLei, maxLei := maxCap }

/-- `OG 2/2001` Art. 13(1)-(3): prescription of sanction application (6 months from commission/cessation;
    if initially prosecuted as criminal offense within 6 months, 1-year hard cap). -/
def og2ApplicationPrescriptionDay (commitOrCessationY : Int) (commitOrCessationM commitOrCessationD : Nat)
    (pursuedAsCriminalWithin6Months : Bool) : Day :=
  if pursuedAsCriminalWithin6Months then
    addCalendarMonths commitOrCessationY commitOrCessationM commitOrCessationD 12
  else
    addCalendarMonths commitOrCessationY commitOrCessationM commitOrCessationD og2LimitationMonths

/-- `OG 2/2001` Art. 14(1): execution prescription if minutes not communicated within 2 months of sanctioning. -/
def og2ExecutionCommLimitDay (sanctionY : Int) (sanctionM sanctionD : Nat) : Day :=
  addCalendarMonths sanctionY sanctionM sanctionD og2CommLimitationMonths

def og2ExecutionPrescribed (sanctionY : Int) (sanctionM sanctionD : Nat)
    (commDay : Option Day) (evalDay : Day) : Bool :=
  let limitDay := og2ExecutionCommLimitDay sanctionY sanctionM sanctionD
  match commDay with
  | none => decide (limitDay < evalDay)
  | some cDay => decide (limitDay < cDay)

/-- `OG 2/2001` Art. 28(1) & (1^1): half-minimum early payment within 15 days of delivery/communication
    (returns exact payable amount in `Rat` lei). -/
def og2HalfMinEarlyPaymentDeadline (commDay : Day) : Day :=
  commDay + (og2HalfMinPayDays : Int)

def og2PayableFineExactLei (statutoryMinLei appliedFineLei : Nat) (commDay payDay : Day)
    (halfOfAppliedDerogation : Bool) : Rat :=
  if payDay ≤ og2HalfMinEarlyPaymentDeadline commDay then
    if halfOfAppliedDerogation then (appliedFineLei : Rat) / 2
    else (statutoryMinLei : Rat) / 2
  else
    (appliedFineLei : Rat)

/-- `OG 2/2001` Art. 31(1): 15-day court complaint (`plangere contraventionala`) deadline. -/
def og2CourtAppealDeadline (commDay : Day) : Day :=
  commDay + (og2AppealDays : Int)

/-!
## 6. Kernel-Checked Statutory Invariants & Scenario Proofs
-/

/-- `CPF Art. 77`: base 45 days, inspection 90 days, probe caps `2 < 3 < 6` months, 5-day inspection notice. -/
theorem cpf_art77_invariants :
    cpfArt77ResolutionDeadline
      { registrationDay := ymd 2026 3 1, requiresTaxInspection := false,
        evidenceWaitDays := 0, evidenceMaxDays := 0, inspectionSuspendedDays := 0,
        art127Suspended := false, mfOrderExtensionDays := 0 } = ymd 2026 4 15 ∧
    cpfArt77ResolutionDeadline
      { registrationDay := ymd 2026 3 1, requiresTaxInspection := true,
        evidenceWaitDays := 40, evidenceMaxDays := 61, inspectionSuspendedDays := 20,
        art127Suspended := true, mfOrderExtensionDays := 0 } = ymd 2026 3 1 + 110 ∧
    cpfArt77EvidenceMaxMonths .taxpayerApplicant = 2 ∧
    cpfArt77EvidenceMaxMonths .romanianAuthorityOr3P = 3 ∧
    cpfArt77EvidenceMaxMonths .foreignTaxAuthority = 6 ∧
    cpfArt77RequiresExtensionNotice .taxpayerApplicant = false ∧
    cpfArt77RequiresExtensionNotice .foreignTaxAuthority = true ∧
    cpfArt77InspectionNoticeDeadline (ymd 2026 5 10) = ymd 2026 5 15 := by
  decide +kernel

/-- `CPF Art. 103(5)` & `Art. 105(6),(8)`: last-day-of-month validation grace preserves initial filing date,
    and filing/correcting during tax inspection is disregarded. -/
theorem cpf_art103_105_invariants :
    cpfArt103EffectiveFilingDay
      { channel := .electronicPortal, initialSubmitDay := ymd 2026 3 25,
        legalDeadlineDay := ymd 2026 3 25, legalDeadlineMonthEndDay := ymd 2026 3 31,
        initialValidated := false, subsequentValidSubmitDay := some (ymd 2026 3 30) } =
      some (ymd 2026 3 25) ∧
    cpfArt103EffectiveFilingDay
      { channel := .electronicPortal, initialSubmitDay := ymd 2026 3 25,
        legalDeadlineDay := ymd 2026 3 25, legalDeadlineMonthEndDay := ymd 2026 3 31,
        initialValidated := false, subsequentValidSubmitDay := some (ymd 2026 4 2) } =
      some (ymd 2026 4 2) ∧
    cpfArt105EvalCorrection
      { kind := .taxAssessmentReturn, withinAssessmentPrescription := true,
        reserveLifted := false, postVerificationGround := .none,
        legalBasisStated := false, duringTaxInspectionForScope := true } = .disregardedDuringInspection ∧
    cpfArt105EvalCorrection
      { kind := .taxAssessmentReturn, withinAssessmentPrescription := true,
        reserveLifted := true, postVerificationGround := .finalCourtJudgment,
        legalBasisStated := true, duringTaxInspectionForScope := false } = .accepted := by
  decide +kernel

/-- `CPF Arts. 215–219`: 5-year collection & refund limitation, first-vs-repeat summons (`Art. 217(2)`),
    and non-refundability of post-prescription payment (`Art. 218(2)`). -/
theorem cpf_prescription_215_219_invariants :
    cpfArt215StartDay 2021 = ymd 2022 1 1 ∧
    cpfArt215BaseExpiryDay 2021 = ymd 2027 1 1 ∧
    cpfArt217Interrupts .enforcementActFirstSomatie = true ∧
    cpfArt217Interrupts .enforcementActRepeatSomatie = false ∧
    (cpfArt218Effects true).ceaseEnforcementAndWriteOff = true ∧
    (cpfArt218Effects true).voluntaryPostExpiryPaymentRefundable = false ∧
    cpfArt219CanClaimRefund 2021 (ymd 2026 12 31) = true ∧
    cpfArt219CanClaimRefund 2021 (ymd 2027 1 1) = false := by
  decide +kernel

/-- `CPF Art. 167`: compensation never exceeds debtor refund claim and respects same-budget priority. -/
theorem cpf_art167_conservation (inp : CompensationInput) :
    let r := cpfArt167Compensate inp
    r.totalCompensatedBani + r.remainingDebtorRefundBani = inp.debtorRefundClaimBani := by
  unfold cpfArt167Compensate
  dsimp only
  split
  · dsimp only; omega
  · dsimp only
    have h1 : Nat.min inp.debtorRefundClaimBani inp.stateClaimSameBudgetBani ≤ inp.debtorRefundClaimBani :=
      Nat.min_le_left _ _
    have h2 : Nat.min (inp.debtorRefundClaimBani - Nat.min inp.debtorRefundClaimBani inp.stateClaimSameBudgetBani)
        inp.stateClaimOtherBudgetBani ≤
        inp.debtorRefundClaimBani - Nat.min inp.debtorRefundClaimBani inp.stateClaimSameBudgetBani :=
      Nat.min_le_left _ _
    omega

/-- General algebraic theorem: `CPF Art. 168` conserves every ban of the gross refund across
    arrears offset, net cash payout, and `< 10 lei` ledger retention. -/
theorem cpf_art168_refund_conservation (inp : RefundPayoutInput) :
    let r := cpfArt168NetRefund inp
    r.offsetAgainstArrearsBani + r.netCashRefundBani + r.retainedInLedgerForFutureOffsetBani =
      inp.grossRefundBani := by
  unfold cpfArt168NetRefund
  dsimp only
  cases inp.isGrantOrArt729BankError <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> dsimp only <;> grind

/-- `CPF Arts. 167, 168, 173, 181, 182, 183`: exact interest/penalty/surcharge rates and restitution interest. -/
theorem cpf_accessories_and_refunds_verified :
    -- Art. 173(2): fines accrue ZERO interest/penalty
    cpfCentralAccrualDays .fineOrAccessoryOrCostOrConfiscation (ymd 2026 1 25) (ymd 2026 6 25) none .standard = .value 0 ∧
    -- Art. 178: compensation stops accrual on de-drept date
    cpfCentralAccrualDays .principalTaxOrContrib (ymd 2026 1 25) (ymd 2026 5 1) none
      (.extinguishedByCompensation (ymd 2026 2 4)) = .value 10 ∧
    -- Art. 174(5): 0.02%/day on 10,000 lei (1,000,000 bani) for 10 days = 20 lei (2,000 bani)
    cpfCentralInterestExactBani 1000000 10 = 2000 ∧
    -- Art. 176(2): 0.01%/day on 10,000 lei for 10 days = 10 lei (1,000 bani)
    cpfCentralLatePenaltyExactBani 1000000 10 = 1000 ∧
    -- Art. 181: 0.08%/day on 10,000 lei for 100 days = 800 lei (80,000 bani), 75% reduction = 200 lei, evasion = 1,600 lei
    cpfArt181NonDeclPenaltyExactBani 1000000 100 .standard = 80000 ∧
    cpfArt181NonDeclPenaltyExactBani 1000000 100 .paidWithinDeadline = 20000 ∧
    cpfArt181NonDeclPenaltyExactBani 1000000 100 .taxEvasionFinding = 160000 ∧
    -- Art. 182: taxpayer restitution interest at 0.02%/day after 45-day deadline (20 days late on 50,000 lei = 200 lei)
    cpfArt182RestitutionInterestExactBani
      { refundPrincipalBani := 5000000, deadlineOrExtinguishDay := ymd 2026 4 15,
        actualSettlementDay := ymd 2026 5 5, isAnnulledActCase := false,
        claimedLaw554Damages := false, art107_5Excluded := false } = 20000 ∧
    -- Art. 183: local budget 1%/month surcharge on 10,000 lei for 3 months/fractions = 300 lei (30,000 bani)
    cpfArt183LocalSurchargeExactBani 1000000 3 = 30000 := by
  decide +kernel

/-- `CPF Arts. 291–291^9` (DAC1–DAC9) & `Arts. 336–337^1` fine bands & safe harbors verified. -/
theorem cpf_dac_and_fines_verified :
    cpfDac6FilingDeadline (ymd 2026 6 1) = ymd 2026 7 1 ∧
    cpfDac7FilingDeadline 2025 = ymd 2026 1 31 ∧
    cpfDac4CbcrFilingDeadline 2025 12 31 = ymd 2026 12 31 ∧
    cpfDac3PfRulingExchangeable (ymd 2026 2 1) 2000000 false false = true ∧
    cpfDac3PfRulingExchangeable (ymd 2026 2 1) 1500000 false false = false ∧
    cpfContraventionFine .art336_1_ab_im_regDeclInfo .largeOrMediumPJ = some { minLei := 1000, maxLei := 5000 } ∧
    cpfContraventionFine .art336_1_ab_im_regDeclInfo .naturalPerson = some { minLei := 500, maxLei := 1000 } ∧
    cpfContraventionFine .art336_1_ab_im_regDeclInfo .unincorporatedAssoc = some { minLei := 500, maxLei := 1000 } ∧
    cpfContraventionFine (.art336_1_op_withholding 100001) .largeOrMediumPJ = some { minLei := 25000, maxLei := 27000 } ∧
    cpfContraventionFine (.art337_d390Incorrect true true false) .smallOrOtherPJ = some { minLei := 500, maxLei := 1500 } ∧
    cpfContraventionFine (.art337_1_saftIncorrect true false) .smallOrOtherPJ = none := by
  decide +kernel

/-- `FC Arts. 412, 413, 418, 449, 486, 487` & `Legea 137/2026`: guide quantities, sanctions, divorce cap, & 2027 exemption. -/
theorem fc_residual_and_legea137_verified :
    -- Art. 413(3): exact guide limits pass, +1 cigarette triggers Romanian excise
    fcArt413RomanianExciseDue
      { isOccasionalNonRepetitive := true, cigarettes := 800, cigarillosMax3g := 400,
        cigars := 200, smokingTobaccoGrams := 1000, spiritsLitres := 10,
        intermediateLitres := 20, totalWineLitres := 90, sparklingWineLitres := 60,
        beerLitres := 110, atypicalEnergyTransport := false } = false ∧
    fcArt413RomanianExciseDue
      { isOccasionalNonRepetitive := true, cigarettes := 801, cigarillosMax3g := 0,
        cigars := 0, smokingTobaccoGrams := 0, spiritsLitres := 0,
        intermediateLitres := 0, totalWineLitres := 0, sparklingWineLitres := 0,
        beerLitres := 0, atypicalEnergyTransport := false } = true ∧
    -- Art. 412(9) metrology tolerance is not an irregularity
    fcArt412ChargeableMs .withinMetrologyTolerance = none ∧
    -- Art. 449 fine bands
    (fcArt449Sanction .art449_1_minor).fineRange = { minLei := 2000, maxLei := 5000 } ∧
    (fcArt449Sanction .art449_2_majorWithVehicleConfiscation).fineRange = { minLei := 20000, maxLei := 100000 } ∧
    (fcArt449Sanction .art449_2_majorWithVehicleConfiscation).confiscateTransportMeans = true ∧
    -- Art. 486(4): 500 lei divorce fee + max 50% = 750 lei; 51% rejected
    fcArt486DivorceFeeExactLei 50 = some 750 ∧
    fcArt486DivorceFeeExactLei 51 = none ∧
    -- Legea 137/2026: inactive in 2026, active from 2027-01-01
    legea137LocalTaxExempt
      { evalDay := ymd 2026 12 31, hasSsrmlCertificate := true, hasArt3Disqualifier := false,
        ownedOrSpouseCoOwned := true, isSingleDwellingAndLand := true,
        isSingleHycomatOrHydramatCar := false } = false ∧
    legea137LocalTaxExempt
      { evalDay := ymd 2027 1 1, hasSsrmlCertificate := true, hasArt3Disqualifier := false,
        ownedOrSpouseCoOwned := true, isSingleDwellingAndLand := true,
        isSingleHycomatOrHydramatCar := false } = true := by
  decide +kernel

/-- `OUG 70/2024` (RO e-TVA): exact 2024–2026 timeline, non-title status, and cumulative 20% & 5,000 lei rule. -/
theorem batchD_etva_verified :
    eTvaPhaseOn (ymd 2025 12 31) = .activeSuspendedSanctions2024_25 ∧
    eTvaPhaseOn (ymd 2026 1 1) = .art7RepealedNoticeOnly2026 ∧
    eTvaPhaseOn (ymd 2026 3 9) = .arts5_7_8_16Repealed2026Plus ∧
    (eTvaReturnStatusOn (ymd 2026 4 1) 2026 4 0).isTitluDeCreanta = false ∧
    (eTvaReturnStatusOn (ymd 2026 4 1) 2026 4 0).art7FineEnforceable = false ∧
    (eTvaReturnStatusOn (ymd 2026 4 1) 2026 4 0).conformityNoticeEnforceable = false ∧
    -- Cumulative test: 5,000 lei on 25,000 lei = 20% (significant); 5,000 lei on 30,000 lei = 16.67% (NOT significant)
    eTvaHistoricalSignificantDiff 3000000 2500000 false = true ∧
    eTvaHistoricalSignificantDiff 3500000 3000000 false = false ∧
    eTvaHistoricalSignificantDiff 3000000 2500000 true = false := by
  decide +kernel

/-- `Legea 70/2015` (Cash) + `ICCJ HP 51/2026` + `Legea 239/2025`: ceilings, 25% min 500 lei, 0-lei loans, & 2026 account. -/
theorem batchD_cash_verified :
    -- Within 5,000 lei B2B ceiling -> 0 fine; 6,000 lei (1,000 excess) -> 25% = 250 < 500 -> floor 500 lei (50,000 bani)
    cashExcessFineExactBani .b2bReceiptPerPerson 500000 = 0 ∧
    cashExcessFineExactBani .b2bReceiptPerPerson 600000 = 50000 ∧
    -- 15,000 lei B2B (10,000 excess) -> 25% = 2,500 lei (250,000 bani)
    cashExcessFineExactBani .b2bReceiptPerPerson 1500000 = 250000 ∧
    -- ICCJ HP 51/2026: two cash associate-loan tranches (1,000 + 3,000 = 4,000 lei) under same resolution -> 25% = 1,000 lei
    cashAssociateLoanAggregateFineExactBani [100000, 300000] = 100000 ∧
    -- 2026-01-01 mandatory payment account fine
    cashMandatoryAccountFine (ymd 2025 12 31) false false = none ∧
    cashMandatoryAccountFine (ymd 2026 1 1) false false = some { minLei := 3000, maxLei := 10000 } ∧
    cashMandatoryAccountFine (ymd 2026 1 1) false true = none := by
  decide +kernel

/-- `OUG 28/1999` (AMEF) + `OUG 68/2025` + `OUG 43/2026`: card exception, all 6 unjustified-cash tiers, & QR suspension windows. -/
theorem batchD_amef_verified :
    amefReceiptPrintMandatory true false false = false ∧
    amefReceiptPrintMandatory true true false = true ∧
    amefReceiptPrintMandatory false false false = true ∧
    -- All 6 tiers of Art. 11(1)(e)(i)-(vi): 2k / 5k / 6k / 12k / 15k / 30k
    amefUnjustifiedBaseFineLei  20000 1000000 =  2000 ∧  -- 200 lei, 2% <= 3%
    amefUnjustifiedBaseFineLei  20000  500000 =  5000 ∧  -- 200 lei, 4% > 3%
    amefUnjustifiedBaseFineLei  50000 2000000 =  6000 ∧  -- 500 lei, 2.5% <= 3%
    amefUnjustifiedBaseFineLei  50000 1000000 = 12000 ∧  -- 500 lei, 5% > 3%
    amefUnjustifiedBaseFineLei 200000 8000000 = 15000 ∧  -- 2,000 lei, 2.5% <= 3%
    amefUnjustifiedBaseFineLei 200000 5000000 = 30000 ∧  -- 2,000 lei, 4% > 3%
    -- OUG 68/2025 vs OUG 43/2026 QR suspension windows
    amefQrAndIdOmissionFine (ymd 2026 11 1) (ymd 2026 10 15) = some { minLei := 2000, maxLei := 4000 } ∧
    amefQrAndIdOmissionFine (ymd 2026 11 1) (ymd 2026 11 1) = none ∧
    amefQrAndIdOmissionFine (ymd 2027 10 31) (ymd 2026 11 1) = none ∧
    amefQrAndIdOmissionFine (ymd 2027 11 1) (ymd 2026 11 1) = some { minLei := 2000, maxLei := 4000 } := by
  decide +kernel

/-- `Legea 82/1991` + `OMFP 1802/2014`: 2-consecutive-FY classification, audit obligation, 2026 May 31 rollover, & tiered fines. -/
theorem batchD_accounting_verified :
    -- 2026-05-31 is Sunday AND 2026-06-01 is public holiday (Rusalii/Ziua Copilului) -> rolls to Tuesday 2026-06-02!
    accountingAnnualFsDeadline .companyLaw31OrBranch true 2025 (ymd 2025 12 31) roHolidays2025_2027 = ymd 2026 6 2 ∧
    -- 2026-04-30 is Thursday (working day) -> stays 2026-04-30
    accountingAnnualFsDeadline .otherLegalPerson true 2025 (ymd 2025 12 31) roHolidays2025_2027 = ymd 2026 4 30 ∧
    -- Single-year spike from micro to small does NOT reclassify without 2 consecutive FYs
    omfp1802ClassifyEntity .micro
      { totalAssetsLei := 1000000, netTurnoverLei := 2000000, avgEmployees := 5 }
      { totalAssetsLei := 5000000, netTurnoverLei := 10000000, avgEmployees := 15 } = .micro ∧
    omfp1802ClassifyEntity .micro
      { totalAssetsLei := 5000000, netTurnoverLei := 10000000, avgEmployees := 15 }
      { totalAssetsLei := 5000000, netTurnoverLei := 10000000, avgEmployees := 15 } = .small ∧
    -- Statutory audit triggers at 2 consecutive FYs > (16M, 32M, 50)
    omfp1802RequiresStatutoryAudit false false
      { totalAssetsLei := 17000000, netTurnoverLei := 33000000, avgEmployees := 40 }
      { totalAssetsLei := 17000000, netTurnoverLei := 33000000, avgEmployees := 40 } = true ∧
    -- Tiered late-filing & audit fines
    accountingViolationFine (.lateAnnualFs 15) = some { minLei := 300, maxLei := 1000 } ∧
    accountingViolationFine (.lateAnnualFs 16) = some { minLei := 1000, maxLei := 3000 } ∧
    accountingViolationFine (.lateAnnualFs 31) = some { minLei := 1500, maxLei := 4500 } ∧
    accountingViolationFine .nonFilingAnnualFs = some { minLei := 2000, maxLei := 5000 } ∧
    accountingViolationFine .missingStatutoryAudit = some { minLei := 30000, maxLei := 40000 } := by
  decide +kernel

/-- `Legea 448/2006` Art. 78 & `OG 2/2001` (`OUG 7/2026`): disability Option (a)/(b) conservation & 15-day half-minimum fine. -/
theorem batchD_disability_and_og2_verified :
    -- 100 eligible employees (105 total - 5 personal assistants) -> 4% = 4 slots; 1 employed -> 3 unfilled; MW = 4,050 lei
    (disabilityQuotaEval
      { totalEmployees := 105, personalAssistantsOfSevereDisabled := 5,
        employedDisabledPersons := 1, isDefenseOrPublicOrderInstitution := false,
        minGrossWageBani := 405000, option := .optionA_fullBudgetContribution }).budgetContributionBani = 1215000 ∧
    (disabilityQuotaEval
      { totalEmployees := 105, personalAssistantsOfSevereDisabled := 5,
        employedDisabledPersons := 1, isDefenseOrPublicOrderInstitution := false,
        minGrossWageBani := 405000,
        option := .optionB_halfBudgetPlusProtectedUnits 607500 }).budgetContributionBani = 607500 ∧
    -- Option (b) caps credited protected-unit purchases at 50% (cannot reduce budget payment below 50%)
    (disabilityQuotaEval
      { totalEmployees := 105, personalAssistantsOfSevereDisabled := 5,
        employedDisabledPersons := 1, isDefenseOrPublicOrderInstitution := false,
        minGrossWageBani := 405000,
        option := .optionB_halfBudgetPlusProtectedUnits 900000 }).budgetContributionBani = 607500 ∧
    -- OG 2/2001 Art. 8(2) OUG 7/2026 caps & Art. 28(1) half-minimum within 15 days
    og2FineLimits .countyOrCgmbDecision = { minLei := 25, maxLei := 10000 } ∧
    og2FineLimits .localCouncilDecision = { minLei := 25, maxLei := 5000 } ∧
    og2PayableFineExactLei 1000 5000 (ymd 2026 3 1) (ymd 2026 3 16) false = 500 ∧
    og2PayableFineExactLei 1000 5000 (ymd 2026 3 1) (ymd 2026 3 17) false = 5000 ∧
    og2CourtAppealDeadline (ymd 2026 3 1) = ymd 2026 3 16 := by
  decide +kernel

/-- General algebraic theorem: for `OUG 70/2024` (RO e-TVA), the pre-populated return is NEVER a `titlu de creanta`
    on any civil day `d`. -/
theorem eTva_never_titlu_de_creanta (d : Day) (y : Int) (m down : Nat) :
    (eTvaReturnStatusOn d y m down).isTitluDeCreanta = false := by
  rfl

/-- General algebraic theorem: `CPF Art. 173(2)` guarantees zero accessory accrual days for fines/confiscations
    for any due date, settlement date, and special case. -/
theorem cpf_art173_2_fines_zero_accessories (dueDay settleDay : Day)
    (priorPay : Option Day) (sp : AccrualSpecialCase) :
    cpfCentralAccrualDays .fineOrAccessoryOrCostOrConfiscation dueDay settleDay priorPay sp = .value 0 := by
  rfl

/-- General algebraic theorem: `CPF Art. 218(2)` guarantees voluntary post-prescription payments are never refundable. -/
theorem cpf_art218_2_post_prescription_nonrefundable (prescribed : Bool) :
    (cpfArt218Effects prescribed).voluntaryPostExpiryPaymentRefundable = false := by
  rfl

/-- General algebraic theorem: `Legea 70/2015` Art. 5 exempt operations always incur zero cash-ceiling fine. -/
theorem cash_art5_exempt_zero_fine (amountBani : Nat) :
    cashExcessFineExactBani .art5ExemptOperation amountBani = 0 := by
  rfl

/-- General algebraic theorem: `OG 2/2001` Art. 28(1) early payment on the communication day itself
    always equals half the statutory minimum fine (when no applied-fine derogation holds). -/
theorem og2_art28_same_day_half_min (minLei appliedLei : Nat) (commDay : Day) :
    og2PayableFineExactLei minLei appliedLei commDay commDay false = (minLei : Rat) / 2 := by
  unfold og2PayableFineExactLei og2HalfMinEarlyPaymentDeadline og2HalfMinPayDays
  grind

/-- General algebraic theorem: `FC Art. 413(5)` atypical energy transport ALWAYS triggers Romanian excise. -/
theorem fc_art413_atypical_energy_always_due (c : PersonalExciseCarry)
    (h : c.atypicalEnergyTransport = true) :
    fcArt413RomanianExciseDue c = true := by
  unfold fcArt413RomanianExciseDue
  simp [h]

/-- General algebraic theorem: `OUG 28/1999` Art. 11(1)(e) imposes zero unjustified-cash fine when
    unjustified cash is 0. -/
theorem amef_unjustified_zero_is_zero (regTotal : Nat) :
    amefUnjustifiedBaseFineLei 0 regTotal = 0 := by
  rfl

/-- General algebraic theorem: `Legea 82/1991` Art. 42(1)(e) imposes no late-filing fine at 0 days late. -/
theorem accounting_late_fs_zero_none :
    accountingViolationFine (.lateAnnualFs 0) = none := by
  rfl

/-- General algebraic theorem: `Legea 448/2006` Art. 78(4) exempts defense/public-order public institutions
    from the 4% disability quota and monthly contribution regardless of headcount. -/
theorem disability_art78_4_defense_exempt (inp : DisabilityQuotaInput)
    (h : inp.isDefenseOrPublicOrderInstitution = true) :
    (disabilityQuotaEval inp).budgetContributionBani = 0 := by
  unfold disabilityQuotaEval
  simp [h]

end RoFiscal.L2.ProcSanctions_SpecA
